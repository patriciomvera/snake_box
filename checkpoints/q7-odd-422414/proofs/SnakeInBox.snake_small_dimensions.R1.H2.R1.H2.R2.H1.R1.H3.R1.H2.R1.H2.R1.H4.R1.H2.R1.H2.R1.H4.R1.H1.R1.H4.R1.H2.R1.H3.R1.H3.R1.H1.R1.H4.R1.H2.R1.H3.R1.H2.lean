import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2564976 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825761358) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 6241755211) (lf 16712114419)) (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 16309199059) (lf 3440927)) (node (lf 47830433718279) (lf 12685058227) (lf 9150593986187843240088) (lf 3424599)) (node (lf 157232243326990) (lf 581699) (lf 9150666052579048063176) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 1504245711217672206) (lf 1761463)) (node (node (lf 96217938911367) (lf 128657893703776) (lf 96217938911367) (lf 96217938911367)) (lf 96768768655502) (lf 14295916693) (lf 3440943)) (node (lf 118207768879239) (lf 828762948696850582) (lf 15101264032) (lf 3342691)) (node (lf 6509830175) (lf 47834057990151) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 62128917192777) (lf 207815348928570)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14430134423) (lf 3375425)) (node (lf 7969822190145161576584) (lf 1116994424628641944) (lf 1941733) (lf 3482023)) (node (lf 88521223381137) (lf 7047028807) (lf 1657386792527724592) (lf 117658213859356))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 129204361715851) (lf 132506252353737) (lf 3514795)) (node (lf 1237139) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3162443)) (node (lf 1532051) (lf 11658617006051033448476) (lf 1908841) (lf 3219847)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 7718330451) (lf 123155906297886)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 7315628109) (lf 16712114357)) (node (node (lf 87420906365067) (lf 136353267253326) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 16309182611) (lf 3178789)) (node (lf 47832446984211) (lf 12416622741) (lf 1720522) (lf 3211609)) (node (lf 10671546511) (lf 696397) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 114363102445710) (lf 1693419988130267224)) (node (node (lf 7600770206283894702214) (lf 15435874405) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288719401) (lf 1098997070630109332) (lf 3162419)) (node (lf 118209782145159) (lf 3825655833) (lf 1859683) (lf 3506535)) (node (lf 53328528777233) (lf 118211393167559) (lf 132507057873101) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 128655075131446) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 123709085573325) (lf 1999036)) (node (node (lf 7674638256168252850312) (lf 133057014022256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 66526426882133) (lf 3506497)) (node (lf 12550660253) (lf 3959840811) (lf 1612345848116297798) (lf 3195253)) (node (lf 725166411895472272) (lf 7047159881) (lf 132507057660081) (lf 128653330300956))) (node (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 8633913991695749628042) (lf 8855446076609906966728) (lf 3326217)) (node (lf 1728659) (lf 133603213631667) (lf 123709622509721) (lf 3359055)) (node (lf 51131384569877) (lf 12685107373) (lf 66527500754985) (lf 3342715)) (node (lf 1417385) (lf 58829174300683) (lf 16443662547) (lf 128653464518686)))) (node (node (node (node (lf 89070240874630) (lf 15704809578) (lf 89070240874630) (lf 89070240874630)) (lf 127005338443943) (lf 15906480331) (lf 2040039)) (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 6241820755) (lf 3309861)) (node (lf 47832446984199) (lf 16443154581) (lf 1843297) (lf 3440993)) (node (lf 18144022470673) (lf 1876169) (lf 7181459531) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 128654538260526) (lf 11208417415) (lf 11208417415)) (lf 7046766601) (lf 62127843434573) (lf 16712114409)) (node (node (lf 82209907429036952849072140) (lf 16108003440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702993) (lf 1540279456911474710) (lf 3359031)) (node (lf 48929945346057) (lf 8120639529) (lf 1089997568963535010) (lf 3309929)) (node (lf 6509830169) (lf 127008023109831) (lf 16175177933) (lf 136349643374616))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 132505178595529) (lf 3187075)) (node (lf 5570207763) (lf 1080961228892078224) (lf 66526426882121) (lf 3195205)) (node (lf 12550643851) (lf 12550824107) (lf 15638257891) (lf 3375481)) (node (lf 352291) (lf 14564270279) (lf 132506990543024) (lf 10603487262))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 8855446076609906933904) (lf 3277077)) (node (lf 86321931657363) (lf 1482805) (lf 136904298930389) (lf 3539279)) (node (lf 10537312397) (lf 851282596235411612) (lf 108807751456828358694338600) (lf 85771570872336)) (node (lf 1876141) (lf 15772262603) (lf 16309313747) (lf 11677319203)))) (node (node (node (node (lf 4764803079) (lf 16241680498) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 1695823) (lf 1990871)) (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 7852499029) (lf 3326247)) (node (lf 87421443301511) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3539297)) (node (lf 2214846489) (lf 1630279) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 9740205152083120300038) (lf 102266795671606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 62128917192783) (lf 1121530463204868280)) (node (node (lf 114909770817679) (lf 16644874360) (lf 114909770817679) (lf 114909770817679)) (lf 7583703081) (lf 119311441748119) (lf 3522871)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 893029) (lf 3285391)) (node (lf 123705863954589) (lf 1035945575462789254) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 1171595) (lf 12483076154) (lf 1171595) (lf 1171595)) (lf 129204361732267) (lf 132505178595473) (lf 3326211)) (node (lf 10134659219) (lf 32439284424723) (lf 66526963769369) (lf 3162439)) (node (lf 1302675) (lf 4094124077) (lf 15504007367) (lf 3506553)) (node (lf 1400995) (lf 15638077641) (lf 7852679267) (lf 102265185058846))) (node (node (node (lf 43433863553039) (lf 117661569302606) (lf 43433863553039) (lf 43433863553039)) (lf 7315234829) (lf 47834460741651) (lf 3490073)) (node (lf 1237015) (lf 4094107701) (lf 123709622395033) (lf 3195219)) (node (lf 1302559) (lf 175925887434800) (lf 136905372803273) (lf 100065222246416)) (node (lf 30239724216359) (lf 129206509461643) (lf 2007157) (lf 12482723875))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 7315497035) (lf 16443662549)) (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 14295916691) (lf 3473695)) (node (lf 47832447000599) (lf 12148170901) (lf 9150562459341049888920) (lf 3473751)) (node (lf 10805829783) (lf 614467) (lf 8855486620552901755048) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 114363102478534) (lf 1117025763931635894)) (node (node (lf 113810124955783) (lf 131956428636256) (lf 113810124955783) (lf 113810124955783)) (lf 96218677297294) (lf 16443449557) (lf 3457327)) (node (lf 118208171532435) (lf 1515577) (lf 15101198496) (lf 3359079)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 62128917192721) (lf 16443613373)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 972895731106496662) (lf 3408193)) (node (lf 7969822190145161560200) (lf 1531963) (lf 2007269) (lf 3506545)) (node (lf 123705863938201) (lf 4899528713) (lf 1657386792259289136) (lf 123155772080156))) (node (node (node (lf 15944059559947) (lf 133053390143546) (lf 15944059559947) (lf 15944059559947)) (lf 6862972516324592599178) (lf 123709085524113) (lf 3547567)) (node (lf 12013723795) (lf 102816619602099) (lf 119311441764505) (lf 3293515)) (node (lf 1532043) (lf 103916399665309) (lf 66528037642343) (lf 3244411)) (node (lf 1384611) (lf 8560262142083443769480) (lf 7718330419) (lf 10604027934)))) (node (node (node (node (lf 1204363) (lf 15435874339) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 7315496973) (lf 16443416757)) (node (node (lf 96216999387275) (lf 123159664394326) (lf 96216999387275) (lf 96216999387275)) (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3195173)) (node (lf 30238650327047) (lf 16443187381) (lf 53332555767837) (lf 3244381)) (node (lf 87971601760398) (lf 11953940565911115726914) (lf 7315742819) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 113813011087502) (lf 1693419988130267192)) (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 1761367) (lf 3277107)) (node (lf 7896026202252887867526) (lf 8120639543) (lf 106994141370980030466244642) (lf 3539303)) (node (lf 6509830173) (lf 127007486189767) (lf 132507057873069) (lf 128653061865496))) (node (node (node (lf 110512261243017) (lf 131953610063926) (lf 110512261243017) (lf 110512261243017)) (lf 58827026571307) (lf 132505178595533) (lf 1933500)) (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 53332287348809) (lf 3522881)) (node (lf 1302685) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3309941)) (node (lf 1008894837821505688) (lf 5973286921) (lf 132506789224625) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 8265082710607389065360) (lf 3211535)) (node (lf 46731190542357) (lf 133603213598867) (lf 136903762043081) (lf 3440975)) (node (lf 10478020867438799912972) (lf 12685107357) (lf 66528037642313) (lf 3416479)) (node (lf 1482921) (lf 12175328511995280900106) (lf 16443662515) (lf 131951999451166)))) (node (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 13758980237) (lf 2040023)) (node (node (lf 113809185431687) (lf 128657222615126) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417102) (lf 7852433491) (lf 3326245)) (node (lf 84023517438318590189256710) (lf 1499191) (lf 53332555800657) (lf 3473761)) (node (lf 2214846493) (lf 1745101) (lf 7181459499) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 44535523155985) (lf 16712114393)) (node (node (lf 82209907429036952849072136) (lf 16241279077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7583703085) (lf 1540279456911376406) (lf 3424567)) (node (lf 48929945329673) (lf 8120639513) (lf 1089999767986790562) (lf 3342697)) (node (lf 6509830161) (lf 118211393151111) (lf 16175177901) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 114912858284177) (lf 3195139)) (node (lf 3422740499) (lf 1466419) (lf 66526426882073) (lf 3227973)) (node (lf 1286283) (lf 103366643826858) (lf 128108608643271) (lf 3424633)) (node (lf 417827) (lf 15638012103) (lf 132506722107568) (lf 10940039198))) (node (node (node (lf 17043571204107) (lf 16107044931) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 8855446076609772716176) (lf 3326229)) (node (lf 99516339658901) (lf 3825639475) (lf 123709622493337) (lf 3211601)) (node (lf 12684861589) (lf 4094107697) (lf 108807751488355205353373736) (lf 86871082516496)) (node (lf 1876149) (lf 13758980235) (lf 16309313715) (lf 11678277678)))) (node (node (node (node (lf 1543626759) (lf 16643981347) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 1504246261309063238) (lf 1990839)) (node (node (lf 96217938911371) (lf 15033213024) (lf 96217938911371) (lf 96217938911371)) (lf 96768768688294) (lf 7852433429) (lf 3162411)) (node (lf 100615985504407) (lf 1396146674501730326) (lf 1585320401323032608) (lf 3162467)) (node (lf 53328528793625) (lf 47834058006599) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 9740205152083657170950) (lf 12214362166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416589993) (lf 53331750412305) (lf 942187)) (node (node (lf 114910844559501) (lf 128658296356966) (lf 114910844559501) (lf 114910844559501)) (lf 7583703057) (lf 14564384967) (lf 3522875)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 958565) (lf 3375473)) (node (lf 88521357598865) (lf 1646665) (lf 62129454063665) (lf 102265050841116))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 132506252353741) (lf 3350935)) (node (lf 1220755) (lf 63225878470707) (lf 103971162662587912732344344) (lf 3211591)) (node (lf 12550660235) (lf 4094124061) (lf 15504007335) (lf 3539321)) (node (lf 1466531) (lf 14027399305) (lf 7852679251) (lf 10603749406))) (node (node (node (lf 25840603750411) (lf 123159127523406) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 63227757748243) (lf 3522841)) (node (lf 17044108140563) (lf 7852204085) (lf 136904298930329) (lf 3293523)) (node (lf 157232310509590) (lf 175925887434784) (lf 136905372803241) (lf 102264245534736)) (node (lf 56628003282983) (lf 15772246155) (lf 66528306159701) (lf 12483584058))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 6241787981) (lf 16443662517)) (node (node (lf 43433863667727) (lf 131955220676686) (lf 43433863667727) (lf 43433863667727)) (lf 15906250925) (lf 16309215443) (lf 3490079)) (node (lf 30238650327059) (lf 16443154611) (lf 9150593986187843141784) (lf 3490135)) (node (lf 10805829775) (lf 680003) (lf 9150634525732254580904) (lf 9664503824))) (node (node (node (lf 10134560903) (lf 113261375242286) (lf 10134560903) (lf 10134560903)) (lf 3825541159) (lf 936862535504150670) (lf 2039929)) (node (node (lf 113811198697607) (lf 133055940280416) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 14564368533) (lf 3506479)) (node (lf 100615985488007) (lf 3825655861) (lf 123709555343520) (lf 3424615)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 13429720636300764741676) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 1999084)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 1777753) (lf 3440961)) (node (lf 10671595667) (lf 4094124083) (lf 1892455) (lf 3539313)) (node (lf 123705863938193) (lf 5973352521) (lf 132507057856721) (lf 15369207836))) (node (node (node (lf 24740957888523) (lf 136351925076026) (lf 24740957888523) (lf 24740957888523)) (lf 8633859947400709554314) (lf 132505178546321) (lf 3383707)) (node (lf 14161207443) (lf 133603213615283) (lf 123709622509769) (lf 3342667)) (node (lf 837756402579685514) (lf 12685107381) (lf 62129454243913) (lf 3277179)) (node (lf 1417379) (lf 1663051) (lf 7718199347) (lf 15369224222)))) (node (node (node (node (lf 1335435) (lf 15436374118) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 100344827939109294114947084) (lf 9150688575524852891828)) (node (node (lf 113809185431691) (lf 14362124374) (lf 113809185431691) (lf 113809185431691)) (lf 1433647) (lf 1744981) (lf 3227941)) (node (lf 47830836371463) (lf 12685058197) (lf 53332555702301) (lf 3318163)) (node (lf 1318945) (lf 1679561) (lf 7315742795) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 3825541129) (lf 1712209) (lf 1693419988130136120)) (node (node (lf 44533509398543) (lf 15705350250) (lf 44533509398543) (lf 44533509398543)) (lf 7583703087) (lf 48934106488855) (lf 3309875)) (node (lf 7896026205551422750854) (lf 66524279136281) (lf 133606435250403) (lf 3178857)) (node (lf 2214797329) (lf 113812943986823) (lf 15906726093) (lf 131951596797976))) (node (node (node (lf 900812294115631238) (lf 133053121708086) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 114912858316945) (lf 16376496316)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 66526963769431) (lf 3547567)) (node (lf 12550643859) (lf 12685107379) (lf 1612345848116068390) (lf 3342709)) (node (lf 1008894837821505680) (lf 7047028745) (lf 132506990739664) (lf 133051376877596))) (node (node (node (lf 918820095555379338) (lf 1876035) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288703019) (lf 8855378520966094717072) (lf 3457297)) (node (lf 10182981059645284720658) (lf 6863008549520194945170) (lf 119311441666201) (lf 3457359)) (node (lf 10805813397) (lf 12685058205) (lf 66528037642281) (lf 3383707)) (node (lf 1876137) (lf 13893214411) (lf 134706483716307) (lf 133051511095326)))) (node (node (node (node (lf 1543577607) (lf 16107462768) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 15906513101) (lf 2039991)) (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899384334) (lf 6241853525) (lf 3162407)) (node (lf 87421443301523) (lf 31339772698647) (lf 53332555800609) (lf 3490145)) (node (lf 53328528793629) (lf 1876173) (lf 130307900334283) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 53331750412361) (lf 16712114361)) (node (node (lf 82209907429036952849055752) (lf 16242221170) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672337) (lf 1540278906820018198) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 827491) (lf 3244397)) (node (lf 88521357631641) (lf 127007486173319) (lf 15906480301) (lf 10940022812))) (node (node (node (lf 9597722763) (lf 117660227125306) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 132506252353743) (lf 3285391)) (node (lf 5570224147) (lf 32439284441139) (lf 66526963769429) (lf 3293509)) (node (lf 1532061) (lf 1548349) (lf 128108608643239) (lf 3449251)) (node (lf 811043) (lf 13490512009) (lf 1085497268139327664) (lf 95668115193886))) (node (node (node (lf 25840603766799) (lf 16241279043) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 1728595) (lf 3162391)) (node (lf 117108525703317) (lf 4094074931) (lf 136903762026649) (lf 3244369)) (node (lf 12684861581) (lf 3825606689) (lf 132506789404841) (lf 10939924496)) (node (lf 1026919682631073954) (lf 15772278987) (lf 16309182643) (lf 12214255651)))) (node (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 1504246261309063182) (lf 1892567)) (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 14564368595) (lf 3309867)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 1585320401054597152) (lf 3228003)) (node (lf 2214846481) (lf 56630687899719) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 113261912113206) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 62127843434513) (lf 942139)) (node (node (lf 97317584773257) (lf 131956831289446) (lf 97317584773257) (lf 97317584773257)) (lf 97318524526737) (lf 14430134471) (lf 3277117)) (node (lf 7969822190145161576596) (lf 1116994424628740264) (lf 1876195) (lf 3441009)) (node (lf 123705863954585) (lf 5436416071) (lf 1657386792527921232) (lf 10469531676))) (node (node (node (lf 1400971) (lf 126456320278586) (lf 1400971) (lf 1400971)) (lf 102816082649227) (lf 123709085556881) (lf 3449251)) (node (lf 12013707411) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3293511)) (node (lf 1302667) (lf 4094074909) (lf 15503777959) (lf 3162491)) (node (lf 1859747) (lf 15638143177) (lf 7852679219) (lf 113260301500446))) (node (node (node (lf 43432789794827) (lf 13825253454) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 12470512450370236071954) (lf 3391773)) (node (lf 30238650343447) (lf 7852236853) (lf 136903761928345) (lf 3342675)) (node (lf 157232310509582) (lf 175925887369248) (lf 132506789159081) (lf 9664225296)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 66528306159669) (lf 1335363))))) (node (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 7315529805) (lf 16712114389)) (node (node (lf 81605370651179753903570950) (lf 133054732320846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 14430134419) (lf 3522847)) (node (lf 47830836371475) (lf 12685090997) (lf 1728715) (lf 3539287)) (node (lf 88521357582479) (lf 811075) (lf 9150666052578913616040) (lf 15369109520))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 2751782921) (lf 114363102478478) (lf 66527500640313)) (node (node (lf 113811198828687) (lf 136354475212896) (lf 113811198828687) (lf 113811198828687)) (lf 3288719405) (lf 16443416725) (lf 3522863)) (node (lf 118208171532423) (lf 3825655849) (lf 123709555343520) (lf 3457383)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 16175177963) (lf 15369175064))) (node (node (node (lf 110512261111943) (lf 126456051843126) (lf 110512261111943) (lf 110512261111943)) (lf 1400875) (lf 101553901283135817486237712) (lf 16376496316)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 53332287348821) (lf 3473729)) (node (lf 10671595659) (lf 4094124075) (lf 57731273252903) (lf 3178869)) (node (lf 123705863905425) (lf 7047094345) (lf 132507057856689) (lf 126454307012636))) (node (node (node (lf 24740957921293) (lf 13825065027) (lf 24740957921293) (lf 24740957921293)) (lf 8633913990596238000266) (lf 132506252353681) (lf 3211529)) (node (lf 1466515) (lf 102816619585683) (lf 136904298930391) (lf 3375437)) (node (lf 1286173) (lf 103916399599773) (lf 62129454243881) (lf 3309947)) (node (lf 1482915) (lf 43435877294091) (lf 16443662563) (lf 126454441230366)))) (node (node (node (node (lf 1335443) (lf 15704342563) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 14027432139) (lf 2040051)) (node (node (lf 87420906365063) (lf 15369683030) (lf 87420906365063) (lf 87420906365063)) (lf 26941189316623) (lf 5973385299) (lf 3260709)) (node (lf 47832447049751) (lf 16443220149) (lf 1567303803253391388) (lf 3375457)) (node (lf 18144022470681) (lf 1745097) (lf 7315742763) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 53331750412365) (lf 1693419987324829752)) (node (node (lf 44533509398537) (lf 16107044965) (lf 44533509398537) (lf 44533509398537)) (lf 62125695688721) (lf 1540279456911474758) (lf 3326259)) (node (lf 1253401) (lf 8120639541) (lf 1053968771944571042) (lf 3211625)) (node (lf 53328528744465) (lf 118210990497927) (lf 15906726061) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 123709085573321) (lf 3162371)) (node (lf 3422724115) (lf 1080961229026295952) (lf 53332287348761) (lf 3178821)) (node (lf 1286291) (lf 12685107371) (lf 1612345298024710182) (lf 3252619)) (node (lf 319523) (lf 14027399367) (lf 132506990739632) (lf 136349911810076))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 8855446076609906966672) (lf 3490065)) (node (lf 10182981059645553156114) (lf 8929043885775664726162) (lf 136903762043033) (lf 3490127)) (node (lf 12684894365) (lf 12684992669) (lf 108807456308923179341512744) (lf 83572547584016)) (node (lf 1482925) (lf 129206509478091) (lf 134706483585203) (lf 136350046027806)))) (node (node (node (node (lf 2617319431) (lf 16241279011) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 15906480269) (lf 1990887)) (node (node (lf 113810124972175) (lf 133055269191766) (lf 113810124972175) (lf 113810124972175)) (lf 1360112928808026126) (lf 7852466261) (lf 3211559)) (node (lf 118207768879251) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3514795)) (node (lf 18144022437905) (lf 125358554317000) (lf 130307900137643) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 136351119769646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 44535523123217) (lf 136905641238745)) (node (node (lf 97317584773263) (lf 16643981413) (lf 97317584773263) (lf 97317584773263)) (lf 3288670225) (lf 14564384979) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 860261) (lf 3342701)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 95667980976156))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 123709085573265) (lf 3293443)) (node (lf 5570453523) (lf 63225610018867) (lf 66526963769417) (lf 3342661)) (node (lf 12550660243) (lf 4094124085) (lf 128108608413863) (lf 3473785)) (node (lf 1368227) (lf 14564335817) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 63227757764691) (lf 3424537)) (node (lf 954862087519248530) (lf 7852171315) (lf 136904298930377) (lf 3162451)) (node (lf 846764701413179532) (lf 1441184869865881632) (lf 136904835915977) (lf 95667175669776)) (node (lf 1368103) (lf 13893197963) (lf 1099011914909499570) (lf 12215148598)))) (node (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 1504246261309030414) (lf 1892535)) (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688270) (lf 16443416787) (lf 3359023)) (node (lf 100615582834823) (lf 12416639155) (lf 15101264080) (lf 3309923)) (node (lf 53328528793617) (lf 56630687948871) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 62128917192781) (lf 876603)) (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849709) (lf 118211661586583) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1116994424628740248) (lf 1908965) (lf 3457393)) (node (lf 123705863954577) (lf 5973286983) (lf 1657386792527921200) (lf 113260167282716))) (node (node (node (lf 1663115) (lf 128655343566906) (lf 1663115) (lf 1663115)) (lf 129205167055019) (lf 132505178579089) (lf 3482023)) (node (lf 14161191059) (lf 92487031301390908245950482) (lf 123709622509781) (lf 3342663)) (node (lf 1532063) (lf 4094009373) (lf 1044962122311188646) (lf 3187075)) (node (lf 434221) (lf 14564270217) (lf 64329148424243) (lf 117658348077086))) (node (node (node (lf 43433863536651) (lf 15369617486) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 14430150867) (lf 3359007)) (node (lf 47830836387863) (lf 12416622771) (lf 9150593986187843240136) (lf 3359063)) (node (lf 1288047087694561294) (lf 175925618933792) (lf 136904835670185) (lf 113259361976336)) (node (lf 30239724199943) (lf 1679437) (lf 13724904574675183108148) (lf 13825064995))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dda467c5390b49 0x106a468c2bb055a 0xf5c1cb48d38872 0x10ac1e7842691ab) (w 0x236646885c291af 0x1c8a46dc0750525 0x1db433f48dd8eda 0x5ec470c6c111bf)) (q (w 0x23963aa86a091c7 0x158c45348e78e4a 0x13643d448e9913e 0x23b63b686c091d7) (w 0x232c45184d90f59 0x23c6226842691df 0xdfc479c6630d95 0x1c943aa868091eb))) (q (q (w 0x2304475889e91ef 0xdfc33086c891d7 0x17b428448f98d0a 0x1d543a948fb8b36) (w 0x18ac47fc6c511fb 0x1cf2481c37f1203 0xe5a482c7530eaa 0x1db434f44ed89da)) (q (w 0x1d4c3aa8710920f 0x18b4485c51d1213 0x243e0d0851c921b 0x1c3a488c5630c51) (w 0x1db43a8491391be 0x19743a9862c922b 0x246646e8750922f 0x246e3f584430ee5)))) (q (q (q (w 0x78436a870d0d21 0x23fc1bf491d8716 0x197c393491f8c5a 0x1a7e476869e9243) (w 0x166a476c9150d61 0xfd4284492387ea 0x249e2428508924b 0x10a446ac40f11a9)) (q (w 0x24ae3b6873a9253 0x11362268453072d 0x1cd2343c6630d0d 0x1694346892d8e9e) (w 0x24b4369492f83c2 0x19ba2d2c38b0b4a 0x24b63a1866f8e2e 0xa42498c25f0545))) (q (q (w 0x17b42cd49338402 0x24de483873a926b 0x1a0a49cc2ad06fd 0x10aa49dc6a30e82) (w 0xd6c3e5493d8732 0x250608c818a927f 0x2362494c9290855 0x6743c148d98ac6)) (q (w 0xbac00849438342 0x115c214494583b6 0x25260df818a928f 0x1a24354c75f0d51) (w 0xc5a16fc1e105be 0x155c2c2494b8656 0x24ac391455787a6 0x5f24a6c5bd0e47))))) (q (q (q (q (w 0x9fc323494f9276 0x169c2e6495184fa 0x25563a786d292a7 0x5fa4abc5a70b35) (w 0x424acc37d11c2 0x29c41e495b900a 0xc8c0a1495d903e 0x258619b813892bf)) (q (w 0x1b244b1c7170e29 0x259e3a086ec92cb 0x1a944b4c7170ddd 0x25b632e86b292d7) (w 0x424b7c9130a35 0x1fec4b8c14f02a6 0x2024008497382aa 0x1fee3fd80109013))) (q (q (w 0x148a4bac3b10845 0x13e427983970892 0x138c27649778a42 0x13b64bb887889c7) (w 0xa54351c65f0d45 0x11241cb49798d8e 0x25f63b686b092f7 0x1b024bfc8ff0c59)) (q (w 0x260e18d898192fa 0xe2c38487610da1 0x198435b44db89b6 0x261e342831b130b) (w 0x26262a085430c89 0x262e291850911aa 0x1a044c6c7550e01 0x1bfa4c8c4b3131f)))) (q (q (q (w 0x26563a889938eda 0x1a0233fc92b0cfd 0x198c3a2499792da 0x261418e49998b86) (w 0x384096499b8d0a 0x12d43318706933b 0x1fdc00846cb8d96 0x267e33186a68fef)) (q (w 0x107c259898d0dd5 0x20fc19588989343 0x20fc266884e9347 0x264c38749a59082) (w 0x19863308684934f 0x1a16420832b114d 0x424d4c0a7053d 0x195435549ab82b6))) (q (q (w 0x7d232ac68f05c2 0xe2a4d6c88f100a 0x150c32349af8d9e 0x196c34949b18a82) (w 0x20144d5465b83c2 0x201602e83528d27 0xa6a4d5c96506f9 0x97c2cf49b384be)) (q (w 0x26de296859c936b 0x424dcc97906f9 0x1db437449bb82b2 0x107c4dfc70f137b) (w 0x270e4b386829383 0x248438149c5883e 0x1ace47286b2938f 0x1f5441289c502fd)))))) (q (q (q (q (q (w 0x27164c8817e91cb 0x1f724e4c7d5104e 0x14224d0c7df1342 0x85c15149cb87ee) (w 0x21741ad87c6939b 0x1f341ad8862939f 0x274e2b1854c93a3 0x21e24eac8f902fd)) (q (w 0x1c0437684b3083e 0x1a04341865d0cbe 0x4232ec9a102fe 0x200400849a18fe6) (w 0x275e18180f69003 0x5fa4ecc25d053d 0x16124edc2951276 0x27762e885cf07b2))) (q (q (w 0x277e1eb83dd0ba5 0x14ca4f0c65f0e7d 0x20da4f1c05f0b3e 0x167a4f2c827099a) (w 0x11ca4f3c27d050e 0x10a24f4c38f0726 0x7ac19f49eb876a 0xaac1bf433f8682)) (q (w 0x27b649b85be8683 0x27be0f481ef0679 0xda4f8c2350439 0x11fc1cb49f38766) (w 0x27de169835293eb 0x424fcc3b30855 0x10a24fdc1270246 0x186445f49fd885a)))) (q (q (q (w 0x185c44b49ff8c3a 0x27fe4ff8a019122 0x193a501c6b3052d 0xc3448a058ebe) (w 0x92c1288a0783c2 0x9462b0862a8497 0x1dea504c5fb0c59 0x282e42987d9012e)) (q (w 0x3da506c4d90c59 0xf7c02644a5894a 0x2846360837c941f 0x284e3078613112d) (w 0x284c46686191131 0x20fc30d8896942b 0x188430c884c942f 0x1a7c1be4a17942e))) (q (q (w 0x193c0014a198526 0xf3c1dc464f8ca2 0x199435883188ca3 0x1ac601984288ccb) (w 0x18ba50dc1591011 0x109a50ec31b11da 0x99a328c42b0ca2 0xa8c1508a1f84f6)) (q (w 0x75c0ec82a29443 0x1ec2510ca211447 0x872512c3290656 0xcac40f421d83ae) (w 0x25c40528262944f 0xe5a4b8c05b02aa 0x198c35d4a2988a2 0x1aee196862c8cc7))))) (q (q (q (q (w 0x28ae43c86131111 0x153a506c32d1419 0x14f42984a2d8402 0x28c0c54a2f83ba) (w 0x28ce32f86b49463 0x17451ac05f0b41 0x28e62d1859c946f 0x11aa51dc3f50855)) (q (w 0x28f62e785d107b2 0xdfc51fc9811295 0x290e195837e9483 0x1672522c5630c5d) (w 0x24ac3744a478b4e 0x1b1a524c5c31257 0x17e4322465f8cbe 0x293601a82a09497))) (q (q (w 0x27ce119823d13e5 0xdfc32fc65f0e7d 0x293e1aa86488e7f 0x169c3224a518bf2) (w 0x1844307853094a7 0x186c30f853094ab 0x109c1d4847294af 0x27b41494a598856)) (q (w 0x7bc306895093db 0x2976251860c94b7 0xdec52fc9810631 0x138c08b84c294c3) (w 0x298e2d18a4a822f 0x191252dca5b04c9 0xa7a532c64b061e 0xa7a533c27f050a)))) (q (q (q (w 0x192c534c27d0502 0x8cc14f4a6b94ce 0x8cc018821e94db 0x1c9a537c29f0546) (w 0x168c32247279466 0x168c2fc86469467 0x29ce240850894e3 0x105428485e90c89)) (q (w 0xbb253aca73072e 0x186c32485f70602 0x29e624f848a94ef 0x16da53dc4510851) (w 0xb041504a7d8b92 0x2a062d1864a94ff 0x24dc1494a8386aa 0x1bde3af86f6950b))) (q (q (w 0x1522543c5f90c59 0x1d7c3704a898ac2 0x2a2e22a851e8dc3 0x2a3605180a71341) (w 0x1e324a0c0a31281 0xab4547c8330556 0x23445474a91851a 0x2a4e4c9873a951f)) (q (w 0x10aa392c7550e49 0x24543744a958762 0xb4248ac62d0dd3 0x8fc2c24a9783de) (w 0xe5a2c2c5cd0ba2 0xe5a54cc4a307be 0xdc254dc4df09ca 0x1acc1484a9d8502))))))) (q (q (q (q (q (q (w 0x2a7e27b83968d67 0x18b2543c751150d 0x7a41664aa189a6 0x158412242cd859e) (w 0x2a8e4be873a859f 0x1c9e2a687270635 0xa8a552c5f90c55 0x113c4bd4aa784c2)) (q (w 0x2a1654285c092f7 0x42353c9990d4d 0x25b418c47978f2e 0xc50286ce9333) (w 0xb6450346cf8716 0x78c0084a0585aa 0x2aa6230839683c7 0x2aae29183d70a41))) (q (q (w 0x1e62556c4a30c89 0x14ba557c81f0652 0x26ac28c452f8a7a 0x2ac6221851c9357) (w 0x2364559c7170e85 0xfd421146ef8dde 0x2ade2678518956b 0x78255cc0750ef1)) (q (w 0xbdc2ee86558caa 0x5ec4c784b09577 0x247613c891c957b 0x2afe073834d02c9) (w 0x14c2560c0ff02f5 0xff2298c6190c3a 0x5fa561c50900be 0x1832562c319132e)))) (q (q (q (w 0xdea563c3050bde 0x714236497f92fe 0xe4c1c7851f0a42 0x2b2e4d3851c9593) (w 0x255437a4acd8966 0xe5a222c4450716 0x174a37ac4f909e6 0xdfc31782a50ac2)) (q (w 0x13c454f49558666 0x2aa622d8aa8953f 0x2b3e182830f06a5 0x5f4568c9130a39) (w 0x2b5603b843b15a7 0x158c26c890b0c5d 0x29b653682a29217 0x2b5e02f8059084d))) (q (q (w 0x62a56cc5ad0b35 0x2acc38a4adb8376 0x159422085bc8e2b 0x14744df841a8acb) (w 0x26164c287049567 0x5ec56ec9970631 0x2b46568817a95bf 0x5ea570c4390b79)) (q (w 0x1eda4c8c10f1322 0x10d428e4ae38356 0x2b9e0ca87b695cb 0x1f52574c36b0f6d) (w 0x1b5c1c54aeb8342 0x554573817a8daf 0x152448c862e95cf 0x2bb641788330ac6))))) (q (q (q (q (w 0x2b324a6c94d0a91 0x2532577c1030362 0x1c124a6c5630872 0x43c47247058e2e) (w 0x10b43bb87d500ee 0x147c0c681c7037a 0x16f2578c8250a42 0x158c4888af3920a)) (q (w 0x18ba57ac82f1066 0x1b3435c4af7944e 0x2be657887988d73 0x4430180e70bed) (w 0x1fcc284859507f6 0x109c017842295f7 0x20cc21c8af495fb 0x16f438a851695eb))) (q (q (w 0x234c49585bc95ff 0x6342914b018872 0x1a042de817b085a 0x1c043b687550e76) (w 0x134c57c46ff8dfe 0x1bfc2594701898a 0x57c53b46ff821e 0x20a438086ff0faa)) (q (w 0x1fcc41985631602 0x20dc30d881f0b46 0x209c412839f0c1e 0x16541fa85a70c32) (w 0x1c3018a7307ca 0x1bfe30b882f15f6 0x1db63bb80970fa9 0x29ce2118afd0771)))) (q (q (q (w 0x142253bc4390b81 0x1bfc1cb8af98822 0x2a4c25746ff905a 0x2bee087817a9527) (w 0x18ba581c4150a3d 0xe5a582c7510666 0x1c343a54b078902 0x2c261c585ff0daa)) (q (w 0xe2a585c5630a91 0x16b458346d38da6 0x191237fc6ff105a 0xfc42844b0d8c02) (w 0x12cc07f8798961f 0x1b5636a838a9623 0x18a2589c2750b49 0x289c1bd4b159212))) (q (q (w 0x6840d9876c962f 0x51404780108edb 0x1ddc0a389fb0316 0x6ac0d987d50f6e) (w 0x1fce3f9818d0342 0x1bb43a0868302f9 0x27ee03b841f0ddb 0x2b324e0c9c10a39)) (q (w 0xc6258cc0ff0336 0x1ba44884b1b821e 0x2c2c41946e991a6 0x23fc1bd4b1d905e) (w 0x180c3224b1f8c5e 0x2c8e21685c29643 0xe5a592c6ff0c89 0x115c46c4b27961e)))))) (q (q (q (q (q (w 0x2ca62168833105e 0x2ca4412839f0835 0x1d4c3aa86eb0e7a 0x147c2168a270c56) (w 0x20cc2b185f90946 0x186c4168b27105e 0xf943078837104e 0x186459285e70b36)) (q (w 0x245420d473d8dfe 0x20941cf8a270e02 0x1cf42c2842d08aa 0x186c40f882f105a) (w 0x17e43078837104e 0x2c942f3859b07ca 0x234a380c6ff0c32 0xfd4412473d873e))) (q (q (w 0x1d4c3aa86eb0e7a 0x1d4e1f285f91222 0x16142078603072d 0x20a44f287531066) (w 0x2c942f3859b0e02 0x209c41786ff105a 0x185c30c860f106e 0x1d4e0fb854a8e03)) (q (w 0x25fa48ac995095d 0x1dc0be4b258666 0x2ca6194837e964f 0x275a595c0770eed) (w 0x77429740dd81ba 0x18362a1860c8a5f 0xbba299c1dd0a65 0x76413142ef83b6)))) (q (q (q (w 0x99e0ec826684c7 0x87a132c1d904c9 0x14fc2ab421f83ae 0xbb60ed82ec8aaf) (w 0x16da134c1d904d1 0x14fc2c045b78a82 0x160e29f85828b03 0x2a322c3c53f0b0d)) (q (w 0x75c4f849d7813a 0x2a362a18a9893e3 0x295252ec54314b9 0x76450f4a5583ba) (w 0x295e0ee8a56943f 0x14c254cc543158d 0x14dc2b7453183ba 0x17fe29d85fe8adf))) (q (q (w 0xfaa1d3c381074d 0x74412943eb8706 0x15c629b857084a7 0xb822b9c5370ae5) (w 0x73c10342e183a6 0x11f61c2847c840f 0x822105c1cf0415 0xe041d24209839e)) (q (w 0xe8e1c083a2874b 0x29f2295c1d50a55 0x26c5534a7d8a82 0x288e5118a6e954f) (w 0xb7a4ddc81d1375 0x7644b842df83a6 0x29be29d8aba92e3 0x92a4f1c1dd13c5))))) (q (q (q (q (w 0x76452d424b83a2 0x2aee2678aee94b7 0xa32bc6570005 0x194c00146598cb2) (w 0x194e34481e08007 0x782344c68b03c1 0x1a3c0f0468b8d1a 0x78634881e08d1b)) (q (w 0x10321c5c6d10715 0x1d8c320440d8dce 0x1a463b286408d1f 0x1902368c7670c81) (w 0x1d7432046e78ed2 0x19f63b5867c8c83 0x19b233bc7550ced 0x1c5c33c466d8e82))) (q (q (w 0x19ee366867a8cf3 0x1b62366c75f0e35 0x1d7c33a46d98ebe 0x1a563af86948ceb) (w 0x190234dc75f0d35 0x1d8437c46418ebe 0x1c5e3b087488df3 0x1a22001c7610005)) (q (w 0x1d841c546898ec2 0x1c6e3a7871c8717 0x1b4a345c74f0d15 0x1ce434646d38e9e) (w 0x1b7638686dc8d1b 0x1bea371c70d0dc5 0x1c3432b46fb8e1a 0x1b5638686d48caf)))) (q (q (q (w 0x19ca334c6bf0cd1 0x1afc34c46738d7e 0x1abe35f86ae8d33 0x4232cc6bf0cb1) (w 0x79c00841d783ae 0x7760ee801083cf 0x420ecc1d90021 0x79400841db83b6)) (q (w 0x1afe3fe801083cb 0x42386c7d30021 0x2064008471d901a 0x1d0640a80108e73) (w 0x423a4c7b50021 0x2044008474f903a 0x463ba80108eab 0x7d2004c00903e9))) (q (q (w 0x3c0fa400d801a 0x14d41c3852a801f 0x14ae29e853283eb 0x2a62299c2390aad) (w 0x105453e4535893e 0x1d760e98a6e8aaf 0x2b523afc05d13c5 0x20b45834761833e)) (q (w 0x132436a47638e02 0x2454488476589a2 0x1da61f8859a8ecf 0x1c0437f87630be2) (w 0x1c0651985bc8dff 0xdcc31547638ac6 0x3400481da8ed7 0x1ed61ad837a8eeb)))))))) (q (q (q (q (q (q (q (w 0x9923e9c2a506f9 0x23cc1be47fd80ba 0x204632f85c0901b 0x1dc4e4481586fa) (w 0x18b44ca84b09033 0x245631f8820903b 0x7824e4c3ed14e5 0x234439f49e38eca)) (q (w 0x29be0c68a2711b2 0xb4c3a286b90631 0x17dc3b18103065a 0x148427984a30f32) (w 0x115422b883314de 0x1bfc297882f085a 0x1864413861b103e 0x1d8e240860f106e))) (q (q (w 0x18bc2b189551065 0x25b44be86c50ea2 0x17dc08182d30632 0x131427984a30f32) (w 0x148c28f818d144e 0x209c297882f0ec6 0x2b0c30788370c32 0x20b41cb84810dfe)) (q (w 0x16123b1c61b103e 0x103c53a4a6f8b62 0x43c40c4a75905a 0x6f40e387d50eee) (w 0x6342628503073e 0x2724291851f104a 0x209c3b1839314ea 0x186c30c860f103e)))) (q (q (q (w 0x1bb42104763905e 0x29d60be87d49033 0x16da3b1c6170ec5 0x29f63228649050e) (w 0x10b422b88d10b81 0x2b1e1998b1e9533 0x10b42338b2b0839 0x2bbe4f085c095ab)) (q (w 0x1174583c1c50a45 0x2cb602d82649657 0xdfc597c8ff0c5d 0x173415285611663) (w 0x244d04b338ba2 0x107259ac00d001e 0x1dc21e8b378dda 0x2cee038817c9673))) (q (q (w 0x16342e04b3d91be 0x26f403b843d083a 0x2cfe36389e10d82 0x192c2fc835512fd) (w 0x1edc0a587d49683 0x2d160d181991687 0x20725a3c0ff1579 0x23841bd481d8206)) (q (w 0x16f4495841a9693 0x2d362d1859a9697 0x12bc38189e10e01 0x75a380c563073e) (w 0xcb440e4b4f805a 0x1cc636a8730903b 0x18b25a8c61f105d 0x1d445a9c37b14a2))))) (q (q (q (q (w 0x1c1c4c988f316ab 0x1cbe397856e96af 0x3f440f4b598d12 0x2d76047818a96b7) (w 0x24945afc63b1061 0x1b1c4f08a9896c3 0x19141aa85a306fa 0x11b45b0849f0c92)) (q (w 0x134c3cc81c711a2 0x1d8c41a882d072e 0x18aa54cc18d1066 0x25b447e83190bba) (w 0x207c07e817b0d02 0x1e6441786210ac6 0x11b40df81c70faa 0x147c4198763106a))) (q (q (w 0x289c5b08521031a 0xe5c23f861d0c42 0x2d8e3b18835105a 0x2d1c34085db122d) (w 0x2d5c25849179582 0x2d9e199891696cb 0x6fc0e387d50f32 0x6343b1883508da)) (q (w 0x147c5b188271532 0x1c42154b698a42 0x264c257839902fa 0x16dc36083f511be) (w 0x19141aa828706fa 0x6f446887d50c92 0x2d8423a8457031a 0xe6451d4b6b9066)))) (q (q (q (w 0xa1c25785b716db 0xccc324864516ae 0x1e645a387d513ae 0x11d424f848316d6) (w 0x209c54c8b6916c2 0x148428f818d16c6 0x1d8c41a882d072e 0x2b5c57e89a09533)) (q (w 0x2a6441b4b638a0e 0x1a0c4b38ad49533 0x289a56ac07702fa 0x134c5924b5196a2) (w 0x63456a4b258f32 0x2c925b4c4670eee 0x17e45b487d5037a 0x169c325864506aa))) (q (q (w 0x20942848ac307ca 0x147c290818d1516 0x19142d38b5e964b 0x20b41cb8b25093e) (w 0x2c9a592c763106a 0x2b543bb4b699386 0x18f44104ad588ce 0x2b545b5c7d502be)) (q (w 0x209c23f850907ca 0x147c412818d164a 0xe5c54c8a8b0a42 0x1d8c41a8837105a) (w 0x2d1448b8b6a9533 0x65c5604ad58666 0x1e642628ad4832f 0x2a6426f84f3104e)))))) (q (q (q (q (q (w 0x20d441b882d072e 0x3e40c54a998ec6 0x5740ac89a095ab 0x2a642788520964b) (w 0x29f25a2c82d072e 0x181c3224b6f8c0e 0x11d41f2850896e3 0xdec2f286ca96e7)) (q (w 0x19241aa8aaf14c2 0x2bc43cc81030c0e 0x20bc2788825073e 0x209c30a881f0c22) (w 0xd3c13146cb8c26 0xfd42d08a37155f 0x192432282870b6e 0x29543658a8b0c0e))) (q (q (w 0x1d8c41a8b45031a 0x20b41cb8a9909e2 0x2a662d585ce8d97 0x2d161bf865f0b85) (w 0x18325bac30f0c95 0x2dde322864b061e 0x26aa59ac82d1669 0x741d34b798356)) (q (w 0x2dee04186ce803b 0x2df61bd88f30de1 0x2dfe0d0818b0fa9 0xdea5c0caad16ed) (w 0xe2c3974b838362 0xf4c1e785cc8e5f 0x17441ec85ce970b 0x107400e841a970f)))) (q (q (q (w 0x2e26152837e803b 0xe84259801b0841 0x18bc17d85fe8743 0x100420d42fb8c52) (w 0x6c32c4b8b880a 0x2e3620f841b00a6 0x12bc25980d508f9 0x11f45c686fc971f)) (q (w 0x35625784b301aa 0x143a1fec41107f9 0x1da2287c6d30e16 0x14c1f546d38b52) (w 0x2c4a385c41f0836 0x158c2de85c30812 0x9f41fd8aae8ed3 0x2abe325859b0b3a))) (q (q (w 0x16243b488330b4e 0x28bc41b88231056 0x196c3994b138a8a 0xdec4b285188e67) (w 0xd3c13e82629723 0x28bc5574b938c96 0x193a557c5a70c3a 0x1f432c4b95809e)) (q (w 0xe6c34386d702fa 0x2b445598719020e 0x14340ca80130a3a 0x1edc3ea89a10a16) (w 0xfec0aa815f02c2 0x208c415850907ca 0x176c4884b978fe2 0x1c444c988fd095e))))) (q (q (q (q (w 0x182c5bb4b998e1e 0x2e6e2ba82c7166a 0x2e763858b8d0dc9 0x17425cfc3050c19) (w 0x169c52989531736 0x10e421d88330eee 0x6ac4bf4b9b885a 0xd541b587b7144e)) (q (w 0x1f525d0c64b1496 0x2e825d1c15f15f6 0x57c3ea4ba18b4e 0x10725d3c90f174b) (w 0x43c5d24ba987ca 0x57c57387d4974b 0x2e9c38c8687174a 0x209c30f881f1736))) (q (q (w 0x20c431e882113ca 0x2dda5cdc8350c76 0x20cc2d38585071e 0x2e96416842d0872) (w 0x2e9e2d38b930b39 0x11d438085f90ecd 0x20cc5cc8517172e 0x279441b8163174e)) (q (w 0x209c417839f145e 0x18ec4188b9b174a 0x1c0641a863d1042 0x19223b3c68702f5) (w 0x185c3804b97869a 0x179e2f3859c9733 0xfec2d38a531726 0x298c5a54b938a12)))) (q (q (q (w 0x20cc21c85630dd2 0x20bc28483e51726 0xe7c410863f1062 0x264440f46e9905e) (w 0x1edc3ea81950c36 0x20bc1cf815502be 0x27943808b990dd2 0x2442374c837104e)) (q (w 0x23f406a84af0926 0x1c3c38889bd1326 0x2e4e1cf84390a2e 0x254a5bcc35b16f1) (w 0x24d45294b9b9512 0x1b8c38549358b4e 0x2e4c0fa8b8b0e3e 0x24d44198b1d0872))) (q (q (w 0x1fc441188310a0e 0x1c0c49089670bae 0x20bc1cf8475095e 0x2c7603e86ce926b) (w 0x5f45c5850b086a 0x65408385190a3a 0x1edc3ea801315ce 0x58c0aa815f1342)) (q (w 0x20ac49a863f1042 0x1a1c24487f11046 0x1c4438189670e0e 0xe7c23a84af131a) (w 0x1ba43808837105e 0x1ba64138b9913ca 0x1c064168531174d 0x138c3108b5b0f31))))))) (q (q (q (q (q (q (w 0x2b441cc80f90986 0x1edc3ea81951566 0x5540af83e507e2 0x147249ac82d0a12) (w 0x19244b1836b15c6 0x2bd42de85f90e86 0x158c21c8b770b46 0x187441b8833105e)) (q (w 0x20cc21c893508fe 0x18f441081630e02 0x1ba441a863b1062 0x1cec589851a926b) (w 0x106c4b389bd0e26 0x65409084c30732 0x20bc3db87d51342 0x5540af816107ca))) (q (q (w 0x20cc21c85090c3a 0x1b3a571c1630e02 0x14540be807d0a1a 0x14540ca851a8a2b) (w 0x55457387b7020a 0x188440f815f0faa 0x1d143a1868712c6 0x208c41585a30b7a)) (q (w 0x268400984390fe2 0x20d431e882102c6 0x1874417856316ee 0x1e64571848708fe) (w 0x131426b84d509b2 0x58c3808833126a 0x18f431d88211062 0x18643748837106a)))) (q (q (q (w 0x25bc0bd45158dd2 0xf5c1ee89528dd3 0x1c0647e82fa87bb 0x122a49ac90106f5) (w 0xe4c5878ae381d2 0x2d6e554852295eb 0x2c4626284f91621 0x12ba5c5c39f095d)) (q (w 0x14825c9c99308ea 0x1b2a5cccb5b09be 0x2e9628f846108b6 0x1b2c20a839316ed) (w 0x14544148aab0a46 0x2ddc2d68b5e974f 0x20a43658393106a 0x2c9c3ea4bab8a2a))) (q (q (w 0xdfc1998799037a 0x17043a288f30d0e 0x1454414883711a2 0x118c5d6c777031a) (w 0x2e9428f8833085a 0x20a45bb85a3174e 0x2ebe5d5838f0a2a 0x2eb25d8cae31585)) (q (w 0x1f540df8777087a 0x168c0c68333122e 0x13e43cc838f16ee 0x131428a88291756) (w 0x20d441b8ba7175e 0x2ddc5d885a71066 0x2eac1c7838d0832 0x168c5d64917904e))))) (q (q (q (q (w 0x10b41c78ba716ee 0x147c2318ba51066 0x20a45d5891709ca 0x2aac3b149178a2a) (w 0x2e9e28a8829122e 0xae40818101040d 0xdfc259854d0d32 0x23cc4c988dd0e42)) (q (w 0x2bb43ad875103ea 0x158c0d183330c5e 0x3da080c833105e 0x3660a0814301b2) (w 0xdea080c4d30201 0x2d1c3ea420794a2 0x2084561847502be 0x209c3cc88310c7e))) (q (q (w 0x131427284f907ba 0x1d8c1c68419174a 0x63428a8829122e 0x4043cc4699974e) (w 0x4060dc81bd0f6e 0x1f5403b86ef083d 0x185c417839f0202 0x2e9c2eb88370b12)) (q (w 0x1ddc21686991066 0x20a448b876308c6 0x186c51341018a2a 0x57c3ea8b3f06fe) (w 0x20c431f882111a2 0x147c23187770202 0x20a448b8763106e 0x20cc5d3818d0a2a)))) (q (q (q (w 0x186441341018d32 0x1702080c9170202 0x23f44f0862d14c6 0xccc1bf86c50d8e) (w 0x6fc3bb88d1087a 0x264c58246ef831a 0x1f542b1839f1622 0x1a6441984c50dde)) (q (w 0x13944138837174e 0x1d8c08084f90f32 0x40628a8829122e 0x245c0808617105d) (w 0x145632d874c8203 0xdea34cc07d140d 0x1f4c5c346ef8646 0x181c1aa83f1072e))) (q (q (w 0x169c529864b0b36 0x1b844d747d3905a 0x2ba413149178e16 0x16741fd827d0356) (w 0x29462d3864b0b36 0x1912574c57912a5 0x127c5294aed8b62 0x2c465b58834960b)) (q (w 0x2cfe23d81070969 0x11dc21a842f1639 0x2cfc257841b0842 0xe5a1d0c39f0742) (w 0xe5a270c4eb09c2 0x2dae27e8b1d89ea 0x1084263807d16f5 0x10d41cf8b3f0742)))))) (q (q (q (q (q (w 0x16a42e643a1885e 0x2b8e571850896f7 0x2e962d789e70c95 0x1f4a5d3c5ad072d) (w 0xe8420d47d394a2 0xe861cf870512d2 0x192a528c3f115b1 0x192256cc5af06d2)) (q (w 0x2eb63048bab86ca 0xe825d7c6110201 0x1f4c2cd86c907ca 0x1fc4411882b0b4e) (w 0x2aec40f43a18202 0xce619d83390f32 0x11a41b5806f0189 0x18c42bf823f0c92))) (q (q (w 0x1bc43438ae68fa7 0x181c57183e50e7a 0x1e6402487d30c72 0x1c403b84cf0eee) (w 0x207c08788e5159a 0x106430a816314a2 0x20cc21c833902f2 0xe7c41a8a2f0742)) (q (w 0x2cd44138baf105e 0x20a44188ad9175a 0x208441481a10202 0xd4c07382ee8673) (w 0x40430983388fa7 0x2c4441a863d0c76 0x13f45288b1c8673 0x20cc21c8b190f32)))) (q (q (q (w 0x20bc517839f0742 0x20d44168827175e 0x40430984c50202 0x2c4431d88310672) (w 0x2b8a19cc8351052 0x1b2c20d838f07ca 0xe864138af5073e 0x1f404186590dc9)) (q (w 0xe7c59f841f0e16 0x57c0cb87d489fb 0x2bc437887990d0e 0x20bc40f83a1073e) (w 0x118c3bb86110c2a 0x10644138af50d96 0x18ec418863d1042 0x40441a851f085a))) (q (q (w 0x1dc4ea43a18672 0x40430983a08f33 0x139c57a8b5e8743 0x20b419c83a1153e) (w 0x2d3219cc8350202 0xdbc32543a187ca 0x502573c5af11cb 0xe4c3654af18092)) (q (w 0x2aa44a946cb871e 0x2c765548b7a9623 0x14723f9c7f30a35 0xa1c3244b3592ca) (w 0x2d3607e817a967f 0x30257fc5a315fd 0x5543db4b7b80d6 0x16cc3234baf8356))))) (q (q (q (q (w 0x40430783389767 0xce636686528203 0x29d25dac49d1249 0x2b8a4ebc07113ae) (w 0xfbc1cb4bb787da 0x1c45928a749773 0x98a53ac42715fa 0x2344d04b2584fe)) (q (w 0xc1c1b84bbb8126 0x2efe24f8924977b 0x2eda5b7cb6f072d 0x2dc41cb4bb78726) (w 0xcc014813e96e3 0xe3c57143b98772 0x17025e0c3f514e6 0x2f1628d8bc38e2a))) (q (q (w 0x181c5e3c34f0c91 0x6cc5e24bc9872e 0x2f24229877711a2 0x20d4419863d1042) (w 0x105421685a10b46 0x40441283f50b36 0x2f042d3882d14aa 0x40441283f50b36)) (q (w 0x20b452a86130c22 0x2f0641a8b5f1052 0x12c4257801f0749 0xe5c2d68b76978b) (w 0x2f2e02d84269793 0x13fa5e6c3f90b42 0x2f3e2d383dd155a 0x27a42578bbb1279)))) (q (q (q (w 0x24945e4847501d2 0x275a5e8c3f5105a 0x26825e9c925090e 0x2f3457e826302c2) (w 0xfd42cd85a104fe 0x2d8e0748b62979b 0x275c49e4bd5924a 0x249423a80e9095e)) (q (w 0x242428c493d87ea 0x248e2d389229213 0x2f5e15982b90cb5 0x258c3f94bd986fe) (w 0x10b42d185bd0e86 0x158c1fa8bcd0b36 0x14c408088251066 0x2abc30e882f105a))) (q (q (w 0x1fce5e088371052 0x15a62b481fd0a95 0x1fce41a87f316bd 0x5fa2efc5df0631) (w 0x289c41b4aaf821e 0x24445a84bcd8c3e 0x1c4447e88330c5a 0xad43444b51906e)) (q (w 0x18bc1bf86db0ada 0x20ac2a28bcd074a 0x23f447988330fe2 0x114c3bb83bb0e22) (w 0x264c1fa8a7517a2 0x209438c86870e1e 0x20d45a885fd0202 0x2bfc2cd42b5906e))))))))) (q (q (q (q (q (q (q (q (w 0xad44178a2f0ac6 0x176c25784b1003e 0x20dc53a842d16a2 0x2f043f989e5104e) (w 0x18ec41883f51052 0x20cc0808825106a 0x1c3c4c987190d0e 0x18f44108829175e)) (q (w 0x2ebc28c42b5906a 0x2f043f989e5056a 0x20d431e88211052 0x166c52b8ba0856b) (w 0x20c41fa82b50b4e 0x279431e863b1042 0x20d45e088370fe6 0x20a40808825105a))) (q (q (w 0x1fc60b089d6856b 0x1f540ca814f0f6d 0x2dfa3f9cbbb012e 0x108a415c18d01f2) (w 0xfe42134a7587a6 0xeb45dd89a115ff 0x114e5dd84530852 0xe5c478c3ef11e1)) (q (w 0x114e41684531776 0x28a24d0c4110b99 0x2ab41cb4a298896 0x1c625a8c5a707ba) (w 0xe4c27f4b7f91ea 0xc041764ba1871a 0x20ac1cc84b2975f 0x258c28c87f30852)))) (q (q (q (w 0x18bc3a887591326 0x10b42218777144e 0x209c30d8101104a 0x20cc2b1861913ca) (w 0x183c41b8617105e 0x1c4447e8af68eef 0x158c3bb85170fe7 0x185c417861b1066)) (q (w 0x183c41b861913ca 0x15843f985188eef 0x114421485cd0eda 0x186c2d386ff170a) (w 0x183c41b861913ca 0x19241a685f68dff 0x27223b6c6030902 0x1fce3b683970896))) (q (q (w 0x2082415c355162d 0x1c6431f86871746 0x209c30d881f0a32 0x20c4307861913ca) (w 0x40441287770dfe 0x6840d58b428dff 0xad641482b50dfe 0x147237fc6d50e95)) (q (w 0x20ce2de87778e2a 0x27f257bc4cd0a39 0x147403889fd8732 0x264c4b1817f0966) (w 0x1d6c3a887590d0e 0x1a1c4c9893c962f 0x20a428e87190e1e 0x4044128bd5085a))))) (q (q (q (q (w 0x2c5658a851c927b 0x2d0e1c985b116ed 0x20a449e861113c9 0x1f525c2c61d104e) (w 0x1c44eb817d02b2 0x20d45c28b5e93af 0x4045b08824970b 0x1a1c3f84b61906a)) (q (w 0x12f438c82630856 0x1684413851d146e 0xfd449e8ba5085a 0x404412882917aa) (w 0x2d7c5b08b85145e 0x19fc5e947f1906a 0x184c1dd8a591626 0x2efc53c839708a6))) (q (q (w 0x169c131834f0c92 0x16842cd8a3701d2 0x24941fa8a51174a 0x20bc0808825105a) (w 0x20a42898b85145e 0xad615a87f1092a 0x2d7a229c415072d 0x2af215ac835056a)) (q (w 0xe4c2db4513821e 0x1fc630c82b48cff 0x20be1f68b630a11 0x20ba52cc6170569) (w 0xd345d7482f882a 0x186c5b185f701ce 0x2c4e3248101104a 0x2c4c22887f31229)))) (q (q (q (w 0x1924143882f0b6e 0x404412882d0c8a 0xad449e88310a5e 0x1fce52c87f1104e) (w 0x1f54316810f162d 0x18fc410815f144e 0x2094414861b103e 0x209c49e88310202)) (q (w 0x180441b85f90fe2 0x170a3eac2b50fe6 0x1fce2218ab10e2a 0x1fc43ea860f13c9) (w 0x2baa15ac829056a 0x1edc41482b50296 0xad641482b50356 0x2f54418863b1069))) (q (q (w 0xad441686cb12f6 0x19223dbc101104a 0x18b441587d58bf2 0x1a0446f88fd0d82) (w 0x131430d8a2713ae 0x13dc41b8523031a 0x1edc3b183d10852 0xad4365897b0a3e)) (q (w 0x4064168101104a 0x16c432286370b99 0x110c5e18ab0856b 0x18de08d818a89ef) (w 0x1fda365c1f50a91 0x57c41c4763828a 0x1fc6199884e8f6f 0x208636089bd083d)))))) (q (q (q (q (q (w 0x10aa414c52d0b41 0x51c3b1482b8a0e 0x20b60d387b88ec7 0x109a417c3f7084d) (w 0xccc5c8483187ea 0xaa4329483789b2 0xaa40f04915854e 0x343fb493d854e)) (q (w 0x1de24ebc845001e 0x73409c49e58876 0x275e00489d6944f 0xa8252cc36b0c95) (w 0x28bc2d04aeb8122 0x2c5e15f829e9627 0xa8a5afc09f0855 0x19225b0ca6d043e))) (q (q (w 0xd41514b638602 0x2e460748508970b 0x10a24e2c0ff1389 0x17dc3114ba3814e) (w 0x14542ff4ba58a5e 0x56c0ab87f68a2b 0x26fe4df841c975f 0x1406280838f0a09)) (q (w 0x275a17dc6ff05f5 0x115c2914505908a 0x275e04c82a08dff 0x2cc615685631661) (w 0x246631789190a99 0xa143254bbb8ac6 0x8e410f4bc18502 0x24c04687f69787)))) (q (q (q (w 0x2f46108829a979b 0x27925e9c0e706a5 0x257640f895d012a 0x27962f4849f0c19) (w 0x2f5617b874b0bfd 0x10c420d84030b79 0x237439d872912d2 0x2f6e18282ee8863)) (q (w 0x152a5eec5a30b81 0xafc4ee4bdf8e46 0x1a9c14a4be183d2 0x2f8e207846a8d4f) (w 0x20224c1c98306fd 0x38c0ed4be5824e 0x2f9e1378a0681c7 0x2fa60ec81d70545))) (q (q (w 0x62a4c1c3291305 0x69c1be4beb824e 0x57450d4bed86b6 0x1684592859a9437) (w 0x1e8c0918796964b 0x2fc61fa85a097df 0x80e10181fb140d 0x194a5f9c5a30b3d)) (q (w 0xb6c18b4bf58d36 0x2ca61568b2885b7 0xc5a34fc69f0521 0x2fca5fbc6c112fa) (w 0x10b42e04bf3848e 0x2fee100889e97f3 0x27aa53dc3ad14f5 0x19c5034bfd8146))))) (q (q (q (q (w 0x15e42e6406380c6 0x167420885a080cf 0x2ffe21e89fa940f 0x3006429877b0fb2) (w 0x1dca4f6c2ad13d9 0x1dfa601c079010a 0x301660187dd00ea 0x170a603c39f083d)) (q (w 0x10e44194c09887a 0x2fee5fd88409067 0x10e44dfc9bf0a39 0x30361cf89c49817) (w 0x1e8a607c10f0961 0x8044c14c119652 0x3f44ea4c13855a 0x305e2d5859c982b))) (q (q (w 0x1cf260cc10f1589 0x1fac3f387dd16fa 0x10e420e4b7d8fbe 0x22f41cf84209837) (w 0x17842a44c1d910a 0x264c46e84af0bc3 0x2439c4c1f873e 0x1fea610c8b5001a)) (q (w 0x308e42d800d0012 0x464612c0a10315 0x7640eb829a984f 0x2d3a614c00d0012) (w 0x2d3e14f829b00b2 0x2d3a611c00f1845 0x3c6144c2b97a6 0x24006870c9853)))) (q (q (q (w 0x30b63f2800f0fca 0xa8412b80a103b1 0x18b212bc2bf0536 0xed401b49099212) (w 0x16741438352985f 0x30c612d8a57063e 0xa6a619c30706a5 0x2d7261ac23b046a)) (q (w 0xda43e94c378376 0x2cfe59f86449873 0x30ee15182591441 0x167261ec5b317c1) (w 0x310612c8c3f8b5e 0x221217fc2ff1865 0x62a619c43b0886 0x110c4854c43837a))) (q (q (w 0x26f420e41af835e 0x311e2d385ce988b 0x28404a809b0021 0x312621d851c8023) (w 0x211a625c39f1079 0x129409c4c4d873e 0x129608c80430282 0x1682627c36506a5)) (q (w 0x185c5d24c5184be 0x314e10c82a0974b 0xa6262ac20f15d5 0xa66160820f0122) (w 0xe5a62bcbf706f1 0xa8222ec45d08c6 0x30b262cc02b0062 0xea62dc2c3057e))))))) (q (q (q (q (q (q (w 0x11c200bc3cb002e 0x11aa237c46f071a 0x24c38644718726 0x10e428d4c5d811a) (w 0xa8402d826698bf 0x8ec11a81e9186a 0x318e2b185be98c3 0xb246164c65855a)) (q (w 0x2a0c2e04c67858e 0xea635c37d18d3 0x147420f83cb0032 0x294a00cc43b0166) (w 0x1fb25bac5a716ea 0x17c0b24c6d8c7a 0x18241b2864698df 0x183c31d87ec98e3))) (q (q (w 0x31c42d38c738fd2 0x31de31d87e898eb 0x311c6394c7992a6 0x2aa428f4c738af6) (w 0x31e663c87ec98f7 0x3641cf8abb0f29 0x28a452c87dd039a 0x1f8463c842d0b92)) (q (w 0x8f431c860718f6 0x1f946398c670476 0x18543eb860f0af6 0x18443f386130fbe) (w 0x18cc5298c7694b3 0x296630787ed14b2 0x30b2639cc770fd9 0x31b252ccc7514b2)))) (q (q (q (w 0x296652c87d90c1e 0x191263ac5a70c8d 0x11941cb45c58b8a 0x23d615288f488cb) (w 0xa5263bc36d0c91 0x134c40e496b92d6 0x2194269879c903b 0x1e6c31087a298f3)) (q (w 0x213c269879a98fb 0x161e1ec858698ff 0x32063cb84d30e9d 0x320e26684d30f49) (w 0x320c3d884cf114d 0x222c26c87a29907 0x321e26c8794990b 0x32261c7839308d9))) (q (q (w 0x322e0ac815d03ad 0x32166418c851131 0x1eaa646c62112b5 0xa6a647c8a1099e) (w 0x10b428f405b80b6 0x16e02d82a09923 0xa82649c6170fd9 0x2d3264ac23f0472)) (q (w 0x6cc3f0418f831e 0x2b3a4a1c9430ee6 0x2a042e04b4d84be 0x212c21c883c992f) (w 0x326e02b806e9933 0x20f264eca9b0a49 0x10e428e4c9f810a 0x328e30583969943))))) (q (q (q (q (w 0x295a52ac53d14a9 0x14f42984a578a7a 0x155e14285568a63 0x317200bc227002d) (w 0x3c3ba4c5d812e 0x2f562ee8bd48eeb 0x30da652c45100cd 0x7c461e4c378232)) (q (w 0x1d7e29e875e987b 0x2c62618c1f11861 0x7ac2524b19899e 0x27261c689c8894b) (w 0x2f82101c1cf0405 0x1c2524be183e2 0x20de0d88836894b 0x2e7a653c27f0b6d))) (q (q (w 0x216c6114b9f8bd6 0x1400381649847 0x32ae13f82669953 0x1532656c59700c2) (w 0x16c6554caf91ba 0xe7c2a64cab8536 0x32ce39081f49963 0x173a657c561195d)) (q (w 0x194265ac53f0a82 0x11b428f4cb780c2 0x98a65cc38f0726 0x32ee2ce859b00c2) (w 0x29ea2b8c7330ae1 0xfd451047338146 0x1e0c21e887a9443 0x252604a8948997b)))) (q (q (q (w 0x32fe45f85631199 0x1d3a660c00f17d1 0x22e4004800d001e 0x141fc86509987) (w 0x2f764f08bdc998b 0x30aa4d0c40f1341 0x105c0374cc784be 0x332604c80c4882f)) (q (w 0x14ce15085330851 0x18aa665c5b30c95 0x1b41454af395e6 0xa2e49680b280db) (w 0x24006800f03b9 0xb8c3ba492d8a7a 0x333e00781d6999b 0x33463c7843d110d))) (q (q (w 0x10aa35ec68d0d79 0x160a526c0a5149a 0x334e31c851f07b2 0x29d266acc7f107d) (w 0x18aa53ac58307b2 0x84c1904cd78ac6 0x336e04882a299b3 0x1b5a66ec2e906a5)) (q (w 0x19fc3064cdf97ae 0x12d233fc6490c96 0x8541514ce1873e 0x339620086d499c7) (w 0x2d3a673c5630a95 0xe7c3ee4ce982c2 0x3561cf80d499d7 0xcb426981031439)))))) (q (q (q (q (q (w 0xbfc61a892c99db 0x12ac0938bee99df 0x34004875497df 0x762678c8ad001e) (w 0x2002679c00f0012 0x21fc007800d0012 0x2204100883c99eb 0x239e473829499ef)) (q (w 0x1b22b9c7310ae5 0x1e4443406d84d2 0x18f431d885e84d3 0x43c07e87a28e63) (w 0x1c9e100872690bf 0x3400780091011 0xb4133829e99f3 0x3fc42a4cfb800a))) (q (q (w 0x20fa67ec79d0fb2 0x33fe42f879b01fe 0x308267cc89d19f1 0x8044604c21801e) (w 0x11642e94d01909e 0x341604284209a07 0x43c18d4d07873e 0xa440288be69a13)) (q (w 0x1a7c1bc4be7852a 0x18ac2ec854a9a17 0x1cfe39f8c088bb3 0x206261fc25b187d) (w 0xab41be4d0d873e 0xca40cc837a9a1f 0x344e042887a9a23 0x229268ac08513b5)))) (q (q (q (w 0x1d44ea4d178c7a 0x1abc3a64d198556 0xca452f8b288d5f 0x346e251850294bf) (w 0x1f7a68ec20f0541 0xfd443c4d1f80ea 0x2e0e1998b829a43 0x348e31788ff06f1)) (q (w 0x3496613814712b5 0x94a693c7690a35 0xb044d64d2980a2 0x34a414a4d2b857a) (w 0x135c5724d298522 0x34b64d1837a95cb 0x20c2697c63b112d 0x21e43c08d318132))) (q (q (w 0x34ce21684390886 0x256a69ac0711061 0x3e40bd4d379722 0x34ee04989ea9a73) (w 0x225a2d2c4090b49 0x22c4ec4d3d8c7a 0x34fe1fa8b9093b3 0x2bf26a0c3e51835)) (q (w 0x8541504d439452 0xfd457e4d45814a 0x352635c83169a8f 0x26b2417c08d105d) (w 0x167a6a5c2c3057e 0x167a6a6c5a907de 0x35462d48d4f87e2 0x2cac6a9c6f50a41))))) (q (q (q (q (w 0x222c3c087c11aab 0x6340d0819d0326 0x355e0cc87a3111e 0x302251cc5291471) (w 0x5143e04d598576 0x26c3c0895b034e 0x256a6adc0950142 0x38414f8c5900ba)) (q (w 0x1e8c69287c09abb 0x62c07081ad034e 0x2722692cd5b031a 0x183c4d14d5b8892) (w 0x3586085864e9abf 0x358e1b6836f1359 0x311a6b2cd5f06f5 0x10242874d678aea))) (q (q (w 0x2ac42e0849509ae 0x258c22188990a36 0x1b2444a860f13c2 0x358c1be82c30d8e) (w 0x59c446886906aa 0x18143244d69854a 0x35ae15f82c3135a 0x35b636389e1192d)) (q (w 0x110c6b68d5f06fd 0x35a46b588951adf 0x17e41284d69854a 0x173c44c89a31ae3) (w 0x224a6b9cb0d0c8a 0x35de2d38d758c7e 0x143a6bcc8551ae6 0x146c20483c9092a)))) (q (q (q (w 0x110c55885c10b86 0x258c6bc88950576 0x1b1c36488fd13c2 0x21a41aa8d650d8a) (w 0x192a6bcc167111a 0x35e442a8d7b9aee 0x222c0e087811ad2 0xaec6b74d7d8386)) (q (w 0x35a46bc8d7d112a 0x70c0e0888b0f02 0x35be2b189fe9ad3 0x13b44454d798c56) (w 0x13b64478443087a 0x17e42768a330b81 0x1b1c47e89e11af2 0x22644d18d650d8a))) (q (q (w 0xb0444a860f0f02 0x175c1aa8d630586 0x13b42e04d7d854a 0xb04363878113c2) (w 0xa144d189ad06fe 0x192c30086050b46 0x13b644a82a50c92 0x35f66be8d7f9ad6)) (q (w 0x117c0a08c590151 0x28a4554839709fe 0x3254121860300b6 0x191458682410472) (w 0x223c2e885cf170e 0x16e6b188551aee 0xdec36288fd1af1 0x2c342fc88991346)))))))) (q (q (q (q (q (q (q (w 0x16f211cc5d70c8a 0x27844498d331ade 0x268c1bd86c70c7e 0x354a120c5d71132) (w 0x354e31f88930b5a 0x168c30782411116 0xd5442a888f0472 0x35a46be805b112a)) (q (w 0x50c078812c80b7 0x277c0258cfb0282 0xe5c4d68cab18c2 0x180c30285b10b4e) (w 0x223c66586490c96 0x8e62d78d7481e3 0x16f26b1c5d713fd 0x18ac3ab89e11a66))) (q (q (w 0x222c2d18d630ac6 0x8dc4ce81409adf 0x31846558ba119f6 0x8e44d68d6f0b6e) (w 0x192c2fc86011132 0x19243028855112a 0x158c2168af2846f 0x16b437a8d630a4e)) (q (w 0x8dc6ba85a3111e 0x192c2fc86011132 0x268c3248855112a 0x337a11bc6490c02) (w 0x3c411b4239887e 0x16e6b48d7d00b6 0x35d2078cb751ae9 0x8de262890f1a66)))) (q (q (q (w 0x258c0bd80f9027e 0x222c36086c911be 0xb440e380bd06fa 0xc1c18680f1112a) (w 0xd6c140837103d6 0xa9442a87df0f82 0x149e30b8890817b 0x168c44c85bf0ac6)) (q (w 0xa94324864b0c02 0x22541be86c713c2 0x1f041ad80bd1ad6 0x2f6152885500b6) (w 0x4f409c8027141d 0x287a4cec307061a 0x1341518b75000a 0x4f409c899d07be))) (q (q (w 0x5ec0be80f900e2 0xd6c1be86c111be 0xc3418382a510aa 0x1363ef82c503d6) (w 0x5ec07c82370279 0x258c36088df1116 0x8de1ad837d0d92 0x18fc32285ad1125)) (q (w 0x5ec07c813d0dea 0xdf436088df046e 0xc34302804d112a 0x223c1408371060e) (w 0x1f0405e82a506b6 0x13642a87df00b6 0x26b43028d770c8d 0x13427682bf0586))))) (q (q (q (q (w 0x35d2026c855017a 0x8de42a80bd94a6 0xdc42e880b914d1 0x73411b86050c86) (w 0x190c55485d089db 0x13b444782370c06 0x168c3078240846f 0x21543e0835b0c8a)) (q (w 0x349c4484241912a 0x27844b189b71a66 0x135436386c91126 0xdec13e863f09ae) (w 0x22644d1837112fe 0x17e430086050c86 0x1f041ad888d10d2 0x906120888b10aa))) (q (q (w 0x13411b88951116 0xf1426d44ed80b6 0x16fc2e18497080e 0x158c4d1862b1a46) (w 0x185c448860f142a 0x1b1436388fd13c2 0x71c3c082bb06fa 0x8dc44a84ed0a22)) (q (w 0x4bc2eb888d10d2 0x16c3e0835b009a 0x35bc449423790aa 0x180444c89a30c7e) (w 0x2254324864b0bf2 0xb45e143c59af6 0x14cc2d38cab09b7 0x115430785d30ba2)))) (q (q (q (w 0x1b046b244ed8c2e 0x13b443c8b2711be 0x16fa276c1c70f02 0x158c4d1862b14e2) (w 0x185c448860f142a 0x1b1436388fd13c2 0x13b444a82bb1aca 0x8dc1e281c70f02)) (q (w 0x16c3e0835b0bae 0x13602688550fbe 0x224c11bcb7506e1 0x5f4038863f14d2) (w 0x357c1bd86c111be 0x13b642a87c106b6 0x222c27682411129 0x13b64478d528483))) (q (q (w 0x1b02299c8550c8a 0xdc41bd8a69167a 0xd6c30086051346 0x90429988550f82) (w 0x16e02687df00b6 0x16c1e284ed0c95 0x16fa026c855009a 0x16e2b1862b14c6)) (q (w 0x33fc120c8e306f5 0x20fc3d183290fbe 0x1a041a28998878b 0xca41e284ed82f6) (w 0x1e8c3ef8cff107e 0x3442026c855009a 0xf160c788df0d82 0x2252299c4150de9)))))) (q (q (q (q (q (w 0x25ec28f49999af6 0xcec2bd8638933b 0x283e69e8854936f 0x13642a804d1a79) (w 0x13250fc60f1a79 0x52c026c7df1aae 0x2bce2fc8a5294e3 0xb4259ecd5d0315)) (q (w 0xdc40f5830f017a 0x2f642a8a710502 0x22542d184430b81 0x2f44458d7b0c96) (w 0x1e045f686c713c2 0x1340de82a50376 0x2f0e53887c110aa 0x318c44a82c50179))) (q (q (w 0x183c44885a31132 0x1b1c4f086170c8a 0x1f041ad837d017b 0xdc418782a510aa) (w 0x18f444b828114e2 0xb0c44a4c6190aa 0x225c6308d7e99bf 0x2f0e42a8bc30c7a)) (q (w 0x148429184f308b9 0x1e04691c88b18c3 0x2f0c0c68d250356 0x29c43e0804d111e) (w 0xca405e83769787 0x2f0c3d181a3107e 0xa9442a87c106b6 0xa045388371061e)))) (q (q (q (w 0x337a05ec8551a7a 0xa1444c89ad18c6 0x224430086050b46 0xa9430b86490c96) (w 0x1b1c4f080bd1a7a 0x68c41f832906ee 0x1f041ad8bc30f46 0x2f6152885514e2)) (q (w 0x27842e185631429 0x110c15d837d0d8e 0x3c41b8437786b6 0xddc44a860f187a) (w 0x1f042eb86171122 0x6f4445885514e2 0x34f402681bb0f02 0x7ac10f40f190aa))) (q (q (w 0xa1c6558cfb06e2 0x2f45388d730b4e 0x34cc4858a1486ef 0x175c445863f1126) (w 0x16c30788989787 0x2f0c0df87810576 0x185c4488377112a 0x278436288fd009a)) (q (w 0x1e8c194837b0d8e 0x1f041ad883f01e2 0x215469e885514e2 0x183c4798d2c81e3) (w 0x1f041ad83770eb6 0xdde30b885514e2 0x28543c082bb00b5 0x22442eb8b3d012a))))) (q (q (q (q (w 0x1b1c47e89e10c2e 0x183c4d1837b0d8a 0xd6c0268377112a 0x2f442a8a710f82) (w 0x16e42a8d3d01e2 0x23f431585631331 0x22644d1837b0d8a 0x192444885f90c02)) (q (w 0x29c43e0835b0c2e 0x215469e805b10aa 0x2f6300864880b7 0x6ac3c08d230f45) (w 0x16c0c68d250346 0x29c43e0804d111e 0x16e21c890a809b 0xa5c2a7824f03e9))) (q (q (w 0x19d4089801b003e 0xb5416c89150d9a 0x80418b831b05b6 0x44e47e825081e3) (w 0x194c0fa822b0a95 0x20432c864f0e42 0x804148829700f6 0x9460828d60849f)) (q (w 0x9340ff81f91409 0x1c414a41ff8492 0x1964659856885b7 0xa421bbc2d9140a) (w 0xb641a4824f054e 0x25f446e894b05aa 0x18fc31e86c1120e 0x93e10081a106f6)))) (q (q (q (w 0x3c444a8af31419 0x237447e8291055a 0x1b04362890712fa 0x93c31f88930402) (w 0x2234401888b10d2 0x6ac0a587c081e3 0xd244a5456986f6 0x15a436080f112fa)) (q (w 0x22644d1824f0fbe 0x222c401888d10d2 0x2252078c83f0402 0x183c44b424f988e) (w 0x209c50f80f08ad3 0x27fa078c855009a 0x3c607888550c7a 0x252a33ac6071451))) (q (q (w 0x1b361008c651546 0x27fa359c6b31295 0x168c2d388950d9a 0x18f41a288930c96) (w 0x209c41f88990c7e 0x21540788355009a 0x192430088968d9b 0x3c41aa86cd0c7a)) (q (w 0x158c12740f190aa 0xa542a682a50ac2 0x195a00fc01b003e 0x1922127c08100f6) (w 0x169c2e846cd8c06 0x22543c08467122b 0x266615282ad0556 0x23741bb801f0635))))))) (q (q (q (q (q (q (w 0x934124890712fa 0x26641bc8d0b0d82 0x200c44688691126 0x119c291401f8402) (w 0x1f7a126c1bf0493 0x131428f437799fe 0x14842998b80940b 0x11542e945338a46)) (q (w 0x225c00f8526943f 0x149a00fc63f0c7a 0x134413883f0402 0x149e42a863d112e) (w 0x224c4cc801f18ad 0xd1c359401f8c7e 0x268c293801f068a 0x224c4cc883f1132))) (q (q (w 0x209c07888550c7e 0x215431e8a13009a 0x13649d8292803f 0x1372078c05d0b41) (w 0x119226ec38b0e12 0x31644ad445f88be 0x215431e8a1688cb 0x2dc2293c01f0626)) (q (w 0x35d442a46b38da6 0x18bc24b85fe8e13 0x15f41cb44978c56 0x158c3b58c629333) (w 0x29c654f85208ed7 0x3182551c1c50f81 0x1e41494b3d838e 0xcac1bd4bc38556)))) (q (q (q (w 0x318619587b898af 0x3422521c2ab1485 0x24ec14b4997932e 0x10b4062493b82fe) (w 0xa82659c2a51957 0x23840be4cdf814a 0xe041c284b499f7 0x348e12f81009a17)) (q (w 0xa3c692c2a10201 0xa3e152807103ee 0x314a693c8f30681 0x2d3c0804c53814a) (w 0x34ce15b837e9a5b 0x2b7457d4d53864e 0x1af41b04add821e 0x1af603a895886c3))) (q (q (w 0x28b26abc3251279 0x97c66d4d5d873e 0x132c21a8acc99b7 0x29415144358736) (w 0x1af615586bc9ac3 0x1e326b1c4cd0a31 0x3596619877f0872 0x35a6194810314c1)) (q (w 0x11642bd82c90ba5 0x95415e829e9ad7 0x327e64f87d69adf 0x1fc651287f10f35) (w 0x12ac67f81030f29 0x305e12d8c169ae7 0x3fc6bac08502fd 0xb0410682a09aef))))) (q (q (q (q (w 0x33ce0068cf29af3 0x35ee024833b027d 0x2e9e5d38bb90b35 0xcc4197835f03c1) (w 0x2ee6156893906fa 0x35f616382c90ee9 0x35fe3c685a70f15 0x3606441863b110d)) (q (w 0x20161a9880504c9 0x230c6c1c63b1191 0x308645a8c209b0b 0x28626c3ccf10c76) (w 0x1de26c4c2ab00f2 0x1a0a6c5c7910656 0x165c1fe4aef95de 0xab453b43fd80c2))) (q (q (w 0x36361fd859e94ef 0x22826c7c63b1185 0x18ec3aa4d918c76 0x359a6cac7391b27) (w 0x18ec4564d978592 0x22fc31d88ba915b 0x36c25380f69b33 0x366e25380dc81b7)) (q (w 0xbe4137822506c1 0x143428586d686c3 0x367e1ae837a9b3b 0x15326d0c63b1125) (w 0x25ac60348e791ce 0x14dc314496b8402 0x260468446298a76 0x368e0d0837f1303)))) (q (q (q (w 0x47c049821b185d 0x5844004c2f807a 0x18f44434da582c6 0x36a603880c09b4f) (w 0x2bc2079c0f30271 0x355c1bd4af1866e 0x280e501831c9aaf 0x36ae0d581b30ee1)) (q (w 0x3526d6cbad05dd 0x32c26d7c9bd1326 0x13343174cb18402 0xe7c2a74db18656) (w 0x318663087ce9b67 0x36d641e832b1111 0x308a6dbc0f50285 0x1d026dcc36f06da))) (q (q (w 0x36ee0068009001e 0xc726dec1ab0f7d 0x11dc3674dbf85a6 0x1b3e13d8cf288ef) (w 0x3706611863f19e1 0x1cc4431863f1189 0x37166d088969b87 0x371e429863f1105)) (q (w 0x21744308cd710c9 0x219431f88c69b93 0x1fa431f87d89b97 0x20e431f88488fd3) (w 0x214c04287d89b9b 0x37460ca817a9b9f 0x374e6ce86690031 0x2a1612385a31509)))))) (q (q (q (q (q (w 0x1e526eac3fb03c5 0x1e4a6ebc1a10362 0x1eca0cac19b032a 0x6560ca8795034a) (w 0x22f26ddc8b11b75 0x13644444dd9873e 0x13644324ddb8f42 0x11643c74ddd8f3a)) (q (w 0x378631f88609bbf 0x169c65d4de39186 0x30360428c0c9977 0x22ee42e863f1175) (w 0x1e3a6f2c42d12e9 0x302a6f3c8870876 0x246674de9810a 0x158c4404ccf801a))) (q (q (w 0x147460f870e9bd7 0xabc3f94c1f8872 0x37b60ec85a08fe7 0x35924a7c94f0525) (w 0x224a6f7c42d0852 0x133c42a4c8f991e 0x4945ae4df18f3a 0x9a6134878e9be7)) (q (w 0x36a144c289082d 0x4745f740db8622 0x2fbe1898d72882f 0x2c726b9c36b1b71) (w 0x32d44ee4b1d872a 0x15c629b857093bb 0x169265ac49d1971 0x74c0ff45a58a72)))) (q (q (q (w 0x32e60e08d5483ff 0x346235ec19d0d79 0x18a417d4d19833a 0x35563018a7c85f7) (w 0x11c26dcc43b0839 0x9fc6794471871e 0x37de30686489beb 0x7cc3248b431945)) (q (w 0x37e613d82649947 0x2eca675cceb0fcd 0x2efc6444bb38bf2 0x192452e860d0a3e) (w 0x37f631e877a9bf7 0x24944434dff8f1e 0x380e31e879c9c03 0x18fc3ce4e058f5e))) (q (q (w 0xe7c4444e078f56 0xc7e18f83529c13 0x2152518c1251461 0x23545714c7998f2) (w 0x13cc5ad4e0b8a46 0x10f46034e0d8a42 0x384668588689c1f 0x384e44984d30f55)) (q (w 0x241663189051221 0xc8270ac2e703b5 0x133442b4e17823e 0x134c3d44e1990aa) (w 0x2e4439c4e1b9122 0x369e6d388529c3b 0x3082636cc6d0fb1 0x217270fcc230c7a))))) (q (q (q (q (w 0x388e45f8e218c7a 0x28ea68bcd1710ad 0x18f44304e2580e2 0x228a714c8c91c4f) (w 0x38ae4658895099a 0x2334716c63d10c9 0x133469e8e189c5f 0x219269ecd171c5e)) (q (w 0x18fc7094e319c32 0x2282719cc791b96 0x38de42b8e358c7e 0x301a71cc8fd05f5) (w 0xccc5984e3b8872 0x1c743a087971c7b 0x390619987969c7f 0x42721c2ad0521))) (q (q (w 0x6c43cb4e458366 0x39260d8879c9c8f 0x63408d8e450315 0x393604a8ada9c97) (w 0x2842727c5a30c99 0xe7c5594a1186aa 0x1c412389ec9ca3 0x166c32885a10b46)) (q (w 0x307c4008d9307ea 0x186c64686210e72 0x5840ee871d0ac6 0x167a60fc10102c6) (w 0x22b445a4bdd97ba 0x58c0b08c8c915b 0x1eca60fcc1f099a 0x1d220a8c15b02a2)))) (q (q (q (w 0x1c32646c1570292 0x54464687b3029a 0x53660f81ab0342 0x1d020a8c69f06f9) (w 0x307e0b1869f82c2 0x1ddc2e1414d829a 0x2360468afe8eef 0x364e26686210a4d)) (q (w 0x4e2729cde91101 0x186c70f4e558382 0x395e0f181e503ce 0x370c72cc3f51649) (w 0x221a72dc61b145e 0x109c429863d0c36 0x158c3bb842d0872 0x53402c805f055a))) (q (q (w 0x2144404e5d8202 0x121446f8cc502fa 0xdf428488bf0d82 0x22ec3f389cf0c7a) (w 0x17c1568e5d10ba 0x53402c815302ba 0x39760a68d930202 0xdf42858e390d89)) (q (w 0x1efc31e835b16f2 0x158c72d885310ce 0x2de40a78e5696f3 0x1ddc21c843f0882) (w 0x394a5bcc2ad0ac6 0x2e4449287e707ca 0x1c7445d80e902b2 0x39746c9810116f2)))))))))) (q (q (q (q (q (w 0x46c3c94b79829a 0x54c3d9411b828e 0x16408d818a9c73 0x5643a4411b9c72) (w 0x53c3d94e398296 0x6c408d8e390e1a 0x2de40c681ab0342 0x18f430d88c88237)) (q (w 0x53408d8b7990c2 0x317c5eb8d9c8237 0x18f430d88be829b 0x98451a4e3990ba) (w 0x10e456b8880946b 0x186c6e14e53885a 0x14a45ef85be9cb7 0x396c2cf85a10b46))) (q (q (w 0x2d3c15182a503ee 0x16402f800b0ac6 0x2f7e08d816300ba 0x168c4e782a51029) (w 0x394c2cf8153169e 0x1740b18bdf1176 0x2f7e08d800b00be 0x394e3d5863b0f5d)) (q (w 0xe7c41983a11565 0x18f44294e5b8872 0x34fc72d8da69cbb 0xfd46d24e5f945e) (w 0x1d5412f8e5b0b42 0x133430d87390c76 0x395c2b181dd12b6 0x149a72bc71d0c42)))) (q (q (q (w 0x186c3108dc31cbe 0x58471c8d930ac6 0x2f7e08d8bdf1cae 0x364e0d581a10f65) (w 0x1e4a71cc1a10fcd 0x392c0a381ab0362 0x6843864e578016 0x5647258e469cb7)) (q (w 0x53c72d4e479cae 0x2f7c7238d9302a6 0x186c6c1411b8236 0xd543774bdf9186) (w 0x46c60f8b788ddf 0x55c0ad874e8237 0x360e0b1874e983f 0x38ba723c11b02c2))) (q (q (w 0x46e08d8e470c36 0x312030c0611795 0xcc46994bcb8092 0x29be53783969a67) (w 0x32ec523827d1995 0xe4c2258a6e9c8f 0xb0c106829a8897 0x291c13e8cba9c97)) (q (w 0x1e3c5e587ae9caf 0x28a42be85d29797 0x11fc5144e5f872e 0x2d8e1828b629cc3) (w 0xf561e883d5027d 0x398e0f281e31b81 0x36545238a3703b1 0x46c517816102c6))))) (q (w 0x17c02c86509ccb 0x39a67328dc29ccf 0x2dd4325814f06e1 0x391c51b8be103b2) (w 0x399473485a7148e 0x2f8630d811b145e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,788217355763310608),(11,1188999232510689289),(12,3925385817382702699704222881551757502893400078),(14,827042477460455760500823244872),(15,117660227911766),(38,1292559484488859662),(45,299615645461932311582263738393),(48,114363102224523),(49,16616688715103144019930474951534026758),(51,1121528814205796553),(54,321265438430319699119964784956359499186314),(70,1058460275534078091),(94,16712097980),(106,465561775529117575319551556915063255744546),(108,534854176828936409132123234440),(109,16442949781),(110,116560246309013),(113,98416425255046),(120,129207784521867),(121,55617266144289887205113992),(128,1425454),(137,1896143544348737592),(139,68916704763853643288092819),(141,9150666050926625734753),(166,3925084979188555473755063791684960530970443805),(168,2213825487468602114080),(199,1288059732078338073),(202,711654513232846881),(203,1288077324264349713),(215,36574175471427282584936465),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194621209395299),(255,247607957310063223079140941863),(257,2089335797133173826439968242941962),(259,175929712640032),(260,10847144907794660253702),(261,10847144912192706764806),(270,1035927981531660455),(271,1035927981128999046),(283,8892389093356768428188),(284,18777373921608059924081185396179214370),(288,270246766115545110),(292,132506251952273),(293,2170465435547780508135207559380998),(294,132506251944081),(295,122406174417886809864421391),(296,117570471175457090184601610),(297,10994736881380184383498),(299,8892118868581690892434),(305,837765199746654346),(306,1053937981860438154),(307,1053944578930204810),(308,8929151952371149299727),(324,130302598029450),(325,111526358554691710335696904),(327,3288653839),(332,788223404620783751),(346,1121528812930728141),(358,131953275027600),(359,6789194545579405934697),(365,1360165705768886310),(367,282280554095039643588122443794),(368,11289920815357093109778),(374,837769598330101906),(375,1089971177462849682),(381,7626485626920758319577906935300162),(383,102816753819818),(399,846779546699489450),(412,13097638680886774136866),(415,136351858475160),(416,1441182670238515217),(432,247606446115904219445924741148),(443,7896026205551489368087),(453,14499591248083033849922),(464,129207783759947),(465,12027664488512367419398),(466,12027736546106405347334),(467,12027736550504451858438),(476,569517707961641409315949715604),(482,270246216292605977),(490,7416487435122425118868),(494,132506923507913),(501,1486246156249423882),(510,130305953980587),(518,124523344331401877609070604),(523,968361341193633816),(536,13245271208861257801798),(538,3579060206902842753046),(546,2028478670243140771177216585777168),(549,74962293182703809349656776),(550,1026937277300465809),(553,1067478470241165512),(558,1026944424327389329),(559,1085492868750647441),(562,64684025391509564325707862),(567,1080987069898670224),(568,1008923428546789520),(571,156546505898354161178027518096747805097990),(574,1522279351851835410),(587,113652751966364216383176756),(594,55616823422433217888854151),(621,1049465169229701263),(622,2434136767347830231678982132613144),(624,1121521666105204940),(625,1026940026482163865),(630,18438295717155610491609110),(635,34156139337730741036646417),(638,3813882065300745560857892824355396323750723615),(640,1117015867454570648),(642,819754099772031030),(647,30226576963107594317611036),(649,3247018815224130306079),(650,289712427268365146958739079202),(659,14362820694),(661,16242262243),(663,15705358563),(664,1859799),(665,9150675057029187633305),(666,136355885244595),(683,130307833077937),(690,13577312604388663763017),(692,136903559888982),(695,13282160193960348811304),(696,297137347494716228791800496162),(697,2434166482744992868098160277864488),(704,1117024664621465800),(705,1080992019110232232),(706,74962293209726508034818248),(707,1117024664621293736),(722,32947139713123221101887532),(731,1080994218401956012),(738,134156593733841),(748,931039112868091513011654033446),(751,93696068076206599713513494),(752,13208386727914704101446),(755,1103515515208163498),(767,1675403390463148084),(774,1117027414004367540),(788,206716307021912),(795,824246703410585742),(800,213862662881338),(807,14351864145614343323654),(808,8486466158039661658246),(809,14315123789751604543522),(810,2312442300355490579888528234397714),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,4340945734233459909459250740641806),(815,3023169),(816,3514655),(817,3547451),(818,1860017436120989718),(820,3350793),(822,3481873),(823,3514641),(825,3350805),(826,9187582063122516156623),(827,3449113),(828,3514649),(829,3547417),(830,3416349),(831,74962330121231250302075052),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,217710953578554),(840,219909976834106),(841,7896048724098979774550),(842,3186983),(844,136126074233601554334350604022784301588486),(845,3186987),(847,1080966724168237168),(849,3481903),(851,34155991687194967395319822),(852,3186995),(855,3055923),(856,936862532081139847),(857,75264524664632914107711688),(860,3547447),(861,13872496542762075086873),(862,270241818246037521),(863,80273610948675),(869,108211921663782136115421254),(870,16309199036),(871,1026919682966642856),(872,222109000089658),(873,132506923581645),(874,14942313105852063088706),(875,15052993570294320398402),(876,3187015),(878,3318087),(880,3187019),(881,3318091),(883,224308023345210),(884,3579082725447983947798),(886,184170345390094),(887,175934545535008),(890,1026944424662892697),(891,3187027),(892,3219795),(893,3318099),(895,123708950970513),(896,127253167437028794598883412),(898,3514711),(900,128657223270486),(901,100957481266335730660638790),(902,711649014735487006),(906,3023201),(907,3219829),(909,3252579),(910,1035908187906162790),(913,3023207),(914,3449191),(915,31435871654542306642878486),(919,2271889873848535144671761798807592),(920,15704998003),(921,1085481323139948679),(924,1089951383434608754),(926,100949475365906288218857546),(927,34155991682695765881520145),(928,1080944184179867760),(932,702641815480746012),(935,1116972981198831736),(937,1612380482799722594),(938,1053922586415644778),(942,4316799350066922192914),(943,133056746512523),(944,436897547668414481),(945,819742553893027894),(946,122408203798455938494070850),(947,238046415151126),(948,500915750973232424705161973518060919259202),(949,931042135182645058132356423741),(950,133605831123131),(954,1026919683100868776),(955,34155991763778153507848224),(971,684627416971264024),(972,23878351188915558050611217),(986,1441184320109936669),(987,100066228912182),(1001,8929070911221921120426),(1002,1540213),(1012,128655343992862),(1016,136351656902713),(1017,34155991763778151293124625),(1019,819735405792378934),(1021,837749804301860922),(1022,128654538801323),(1024,927821796849270862),(1026,8633923006042299809964),(1028,1008886590141939808),(1030,238048294338592),(1032,1445717610041311280),(1034,4169450593402606714912),(1036,2914918868503589281806),(1038,4464634531228745654297),(1040,1445699466153213966),(1044,1094503917571096746),(1045,116012369887374),(1046,819740897712545809),(1047,114363102011531),(1048,129206576603278),(1049,34156139369260888915304480),(1051,544988887400284185),(1071,963853886832238615),(1110,16242262245),(1117,128658297012326),(1127,1639370194860736556),(1128,95667176218673),(1129,12322934001327489499206),(1130,1026940026280878283),(1131,113813011112078),(1132,111227595520068409375907920),(1133,11142049619144025038865),(1134,3383655),(1135,3383583),(1136,2629919),(1137,176473763995670),(1138,15839109277),(1139,31435871654537908059422734),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,3088695),(1143,9150666047626010296409),(1144,1058459725644046478),(1145,3547457),(1146,238056146141216),(1147,2941215),(1148,157783677075488),(1149,1103515515208163530),(1150,3449209),(1151,3088705),(1152,1445722008624889912),(1153,4464634540572849602592),(1154,36574286196933771584536624),(1155,3383599),(1156,36574286124867380446691360),(1157,299615645461932312132019552281),(1158,36574286124865180886564896),(1159,1585320401054597151),(1160,13872496542763753201752),(1161,2892063),(1162,132506923434160),(1163,55497419007051623021921723318199173186),(1164,36573843430029008950460454),(1165,8855148803293056737310),(1166,18112759891526742782501742838389424141),(1167,4464634531776756580384),(1168,3481959),(1169,132506923581647),(1170,15772303567),(1171,16309215434),(1172,8412692695292820635790),(1173,3023183),(1174,124806650757288),(1175,269902968788123804504984715298),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,4464634540573118103584),(1179,3023151),(1180,1441214006924009504),(1181,14206428078128464511811598),(1182,14905419600110645796898),(1183,1080949679992578107),(1184,932333094467477639),(1185,123155906691105),(1186,1094477525801844870),(1187,1013423728900579470),(1188,1013406134097330321),(1189,1396182408629731366),(1190,299615645646426784365235789894),(1191,1771099123350495289358),(1192,16375980203),(1193,132506923630800),(1194,931027632500442595834974175257),(1195,132506923581642),(1196,2213825479221526577166),(1197,963850593868234838),(1198,55011991501149145550733358),(1199,7969714099905478328377),(1200,55314591967526261657600136),(1201,3514721),(1202,2892097),(1203,3481935),(1204,3514703),(1205,255041945181199821217651351566),(1206,3449143),(1207,1292586425543950368),(1208,932339692342583439),(1209,10537189434),(1210,1040449725382910154),(1211,1026944423991443609),(1212,1445681871819423758),(1213,1026944424327389391),(1214,3383607),(1215,4464634531777025081376),(1216,11843201539279130247199),(1217,2029358041783033077782),(1218,2810167),(1219,1292563883072208918),(1220,229),(1221,1013429227398774944),(1222,3449175),(1223,2810143),(1224,3247018808627060539423),(1225,3383639),(1226,3088727),(1227,10588822942266880737311),(1228,8892380107599735521449),(1229,1292563332980850710),(1230,1026944424595849423),(1231,3547439),(1232,132506722083019),(1233,1117010367546572857),(1234,9150593984536427307062),(1235,2892119),(1236,932341891634380959),(1237,3579082729847909646368),(1238,963869287847886934),(1239,14315123807345938333762),(1240,1876156),(1241,1058448728581857446),(1242,1062978718233223343),(1243,9187577559522083152025),(1244,2213825487468333629454),(1245,1116980128024412280),(1246,3383631),(1247,29319698112943136232964110),(1248,29319698112943135964528654),(1249,2744607),(1250,26599578080260235488075790),(1251,2941271),(1252,1035945575999725773),(1253,14094557323),(1254,1040432130981970062),(1255,1035930179346415677),(1256,1089973374874959933),(1257,13208413754460270542886),(1258,2066251526631850164238),(1259,932341891634348177),(1260,842269899086766219),(1261,14508844000472858901004302),(1262,9150670557827942449320),(1263,132505715417264),(1264,3481969),(1265,20106601897586841678289148997976522786),(1266,136355885244596),(1267,129206173802669),(1268,1080987070167130256),(1269,1040445877024571527),(1270,4169450606595873783822),(1271,136351858475181),(1272,1035929631336022183),(1273,64987400553562886739443847),(1274,1026938926702100680),(1275,103366643761203),(1276,968387732895285383),(1277,2951834874649145237521),(1278,113808983597127),(1279,7651246166),(1280,117655395418198),(1281,16624574905800796888285198),(1282,15101198425),(1283,129207784546474),(1284,13872496542212319518776),(1285,6862832853051513225232),(1286,13872496542762679066649),(1287,133055269781590),(1288,226512079290400),(1289,16711041110),(1290,8053997654),(1291,7651115062),(1292,2213825487468602064910),(1293,123155973718112),(1294,36573843362457421347078166),(1295,1085495068646301872),(1296,62569401380916734968578186),(1297,8486322025257252348046),(1298,136349642858551),(1299,4543715360910757142967413239840904),(1300,1085492868750647503),(1301,113257751429198),(1302,13208332681418425950255),(1303,16242229475),(1304,932345738918355079),(1305,1998957),(1306,129207784300683),(1307,15772434571),(1308,129204025663587),(1309,129206509420686),(1310,72846488503903778604712080),(1311,1445722004530806822),(1312,36572072326404258522251296),(1313,11806461172968749006865),(1314,13872496541113814548536),(1315,132506923581610),(1316,1508768004556062768),(1317,1933429),(1318,932356185352691847),(1319,1998909),(1320,15772434637),(1321,16376537323),(1322,2040035),(1323,1859767),(1324,1121528809910419486),(1325,614091408131738465186056855690),(1326,1117027414004408500),(1327,34154183771167204275593238),(1328,2213861520664204410902),(1329,958573),(1330,1933493),(1331,130303873360014),(1332,103915594293390),(1333,11745468558),(1334,96218677321870),(1335,74962293182703809685225672),(1336,1121521666641985696),(1337,8486466158589753508040),(1338,8855486620551492485288),(1339,13577312604388260962351),(1340,1103514963975757970),(1341,1085481323139809415),(1342,134156526633164),(1343,788222854663643278),(1344,1540205),(1345,892989),(1346,71635164107590728847581198),(1347,1855617744771940408),(1348,1612416766616289350),(1349,132506252411087),(1350,134704738697353),(1351,131953073455153),(1352,131951059410991),(1353,1661876646850478150),(1354,1040449725315760270),(1355,1080963428250878096),(1356,1085496718383251629),(1357,1026944424662982860),(1358,851282596235452572),(1359,1121521666642092236),(1360,13872496542762007986201),(1361,8301998692009973039132),(1362,1693488158186733624),(1363,1058442130840871051),(1364,1085492869623087313),(1365,15101141152),(1366,15839469781),(1367,10551929453568162258958),(1368,12987016787981636993041),(1369,29319698112943136233275424),(1370,129206576603334),(1371,12986944727638752886809),(1372,6715263390866586460175),(1373,3579060207452397428761),(1374,3247018815222586794006),(1375,851278746468188298),(1376,1288077324331507737),(1377,128656954998988),(1378,16926990841650492131688462),(1379,4464580488581496438809),(1380,8855450584058294812829),(1381,1544788004408262688),(1382,29319698144468883111936022),(1383,134702725243050),(1384,3579064711049474465814),(1385,3579064711049474465806),(1386,87971601694743),(1387,13960339595),(1388,15772115117),(1389,716156463458951310),(1390,3209985700644520198175),(1391,2066283061724913590294),(1392,13577312604388730871887),(1393,133055269994698),(1394,12987052816778052313120),(1395,15772000413),(1396,1121528814138687689),(1397,792729752825897095),(1398,16376537293),(1399,1292595222710714416),(1400,65288746528717261354746001),(1401,16175161461),(1402,133056679297229),(1403,12987052816778589241376),(1404,15906521293),(1405,1288077325875019807),(1406,114363102478471),(1407,1058460275534053515),(1408,34156139369260888311283782),(1409,130307229155533),(1410,132506923475155),(1411,123709018054801),(1412,289712427268365160154757873716),(1413,13208413754460270772294),(1414,16712098028),(1415,15772303565),(1416,8892389116999087431892),(1417,1090000317876617386),(1418,36574286156395326617550880),(1419,1085463729074946190),(1420,3579060207452397232153),(1421,11437373169657520209951),(1422,8892389116998885998797),(1423,4464580488581496635424),(1424,16309387477),(1425,1657439569421598768),(1426,8670987639222433071242),(1427,1288072926284996625),(1428,11806425144171730042905),(1429,123708816728209),(1430,1053937981860438159),(1431,1445722007819452472),(1432,36574175471422334782791712),(1433,72846488431799447536992288),(1434,1445708812606111776),(1435,2951834876848168493070),(1436,4169319985712998899729),(1437,157239759601695),(1438,125359426314385),(1439,1999021),(1440,9039967512156099248160),(1441,136355684163789),(1442,4169432579003828797472),(1443,3247018815222586794009),(1444,157783945576480),(1445,34156139369251542462447686),(1446,1103511113872875695),(1447,96768768688274),(1448,1085496718115152076),(1449,13873392761836700893216),(1450,15201558335143788609568),(1451,1544801198547599392),(1452,2271889873848535090615370251567138),(1453,1085492869623087264),(1454,720663361621205127),(1455,932356186829086859),(1456,8486322025257252274310),(1457,1482931),(1458,36573253062157756732276758),(1459,36574249190844083843883033),(1460,1508749308026150929),(1461,1121521666105114777),(1462,129206508961863),(1463,9187559541276088565960),(1464,1121526064889823432),(1465,680011),(1466,16175161525),(1467,136355684122836),(1468,131953879081072),(1469,53199119357155448965939336),(1470,326709291889925475489977531412964343808030),(1471,194067560792096),(1472,136355684122841),(1473,1441218407722090521),(1474,896312544523829383),(1475,132506990485680),(1476,175933739171872),(1477,12618036865563303231567),(1478,8296332496021207130562548075782162),(1479,103375628089503363965288518),(1480,1654931),(1481,1860102650487038022),(1482,14352192925980401221638),(1483,16376094899),(1484,1085492869623111840),(1485,108207753244613107694452806),(1486,55497418957532510145617503549334413330),(1487,136355885252787),(1488,1117015867454570701),(1489,936862535235526815),(1490,614092012926716688527107997874),(1491,8670996659617572446408),(1492,1504313881341321230),(1493,16376094901),(1494,16711639221),(1495,842273196547817526),(1496,8929278091650200617164),(1497,132503769030773),(1498,129207180632271),(1499,133055269953741),(1500,8194885798074592952539619394846749),(1501,36574175471422335722389542),(1502,851282596570955932),(1503,134705946730703),(1504,1450157),(1505,1360130521329647633),(1506,846849518089030855946956030024),(1507,16376094891),(1508,9150675060877680083144),(1509,4908858160339018662918310913572880),(1510,7637771781922016583734),(1511,9150670557277784318166),(1512,1040428282691272873),(1513,103366643761299),(1514,222109201236019),(1515,15089945614031377539106),(1516,1012731670370424786612371341344),(1517,1103514961828012178),(1518,128457039213589584102948912),(1519,131957100306544),(1520,1117019163707097185),(1521,8265082710607321956496),(1522,67707778714526292569571424),(1523,3367548648892260790728930442054176270729756678),(1524,788210208669253766),(1525,968361891486351495),(1526,1441184319573041169),(1527,711652309847171095),(1528,129207784562858),(1529,129206173147179),(1530,11031603344631304355874),(1531,1445686270402904102),(1532,1657439569421631536),(1533,8486511180284925698087),(1534,1040445877024710791),(1535,4169319983513975644177),(1536,510087517066008461280727744544),(1537,711647911263723535),(1538,927828394320977935),(1539,12322888959833724805134),(1540,13577312602188029493265),(1541,34155733468823776722681870),(1542,255042247670909137507758366745),(1543,12617969311018801094687),(1544,792346308282311911044574208032),(1545,34155954681116278529400854),(1546,16926990832643292876972046),(1547,1085496717980688557),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1550,827016490278240978391219650574),(1551,1116995522596487288),(1552,1089970077414260850),(1553,837768498281513018),(1554,788217906391597191),(1555,788217906391621767),(1556,8412526042313250930856),(1557,846779546095444138),(1558,810742502202261534),(1559,8523328107792261324935),(1560,1058448729185902765),(1561,1080977166776803345),(1562,101716571013289),(1563,87421443252359),(1564,8929066404873380405418),(1565,6862977020473640075402),(1566,1117025214175502509),(1567,129207784399021),(1568,129207784300717),(1569,1013397337601654926),(1570,1860030631871332366),(1571,132506923630768),(1572,12986944725439192760337),(1573,7600878270131204579382),(1574,8486321976872633163830),(1575,102816485359786),(1576,1058470170803527855),(1577,1040445325188653191),(1578,792729753027223687),(1579,1441218405239021600),(1580,96768768532615),(1581,8892141388779454971934),(1582,932325396946477086),(1583,12987016787981905813536),(1584,1116992773615460380),(1585,13577348635934797389872),(1586,13577348635934797389871),(1587,8892141388778314014750),(1588,1657386790648520752),(1589,13578244852258764619808),(1590,133053390503966),(1591,914332989542072466),(1592,136905036882101),(1593,133056611729438),(1594,134156593750204),(1595,16376045725),(1596,9150548933144977547322),(1597,1085492869623120084),(1598,83568655515672),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,1117015863091470423),(1602,1117015867252736089),(1603,5829855740962542395422),(1604,1080981022584717456),(1605,11208482950),(1606,842260550754811932),(1607,8634085150470546735193),(1608,15101263953),(1609,127004197142558),(1610,128104850071694),(1611,1657428024549310512),(1612,8855364996965891448886),(1613,918845935957803149),(1614,8412728725739174199456),(1615,7600878300365559554063),(1616,12987016787981637378080),(1617,9150675064174335721653),(1618,1121528814205788361),(1619,1080994218401956011),(1620,102265185861767),(1621,6493907013966452818001),(1622,130305752514731),(1623,1860114746121437222),(1624,108202698242195238399959087),(1625,5350195369497797992497),(1626,8855450582408893153424),(1627,69521130766643865874161798),(1628,1026944420635943057),(1629,8892389113697733558444),(1630,8265069165717538734161),(1631,9150675058121249792105),(1632,564555066033151200969620537478),(1633,1116991675178483832),(1634,8671005660219421343883),(1635,1058449279075877039),(1636,62871780364736984255660168),(1637,16174776493),(1638,8412557571359201657000),(1639,1026919682631073959),(1640,8929151952371149840465),(1641,616567892894588976283856076968),(1642,9150548930945954291766),(1643,13872496542763753201720),(1644,6789226075724801294471),(1645,8670811983992216232071),(1646,1094478076094898346),(1647,932341891634348167),(1648,12618036865013211848726),(1649,824254950485901447),(1650,122407429003676895716900930),(1651,13208413754460270772262),(1652,102816149790890),(1653,8486430102296889712670),(1654,4464580488031405129753),(1655,8375664084311025746090),(1656,1053941280395296874),(1657,1026919682631098536),(1658,927840490828922958),(1659,8486430115490425069607),(1660,1008905284121591904),(1661,176473763995662),(1662,7896044219949998620695),(1663,963870386016215063),(1664,9150620988537844391975),(1665,1085495067438088337),(1666,12322780866295170981919),(1667,100949106358957323512569887),(1668,11437373169657520111647),(1669,188022327369750),(1670,31133049944370581350899726),(1671,1441214007192444960),(1672,1441184869798633497),(1673,8265069139324829949967),(1674,23878056036510077672480790),(1675,133055940870240),(1676,252227419736555537),(1677,9150688561780017922200),(1678,792729753027199111),(1679,7895918079570966880271),(1680,1058463573800042574),(1681,129205167022126),(1682,96768164479022),(1683,1950089428131381265),(1684,747805852612901954708832616486),(1685,7896017208799139078230),(1686,96768432947246),(1687,133055269134422),(1688,1058460275534323857),(1689,1441218403963764753),(1690,129206576603151),(1691,963881380193812566),(1692,157240296472607),(1693,1040445877024596103),(1694,9150675054829426393177),(1695,15772278931),(1696,12323339334091253866510),(1697,8892357580805170086023),(1698,932345739992227975),(1699,129206576603271),(1700,1950089428668399654),(1701,8892294512816187367510),(1702,1085496716705767594),(1703,129758144340138),(1704,132506923409578),(1705,1441182120080048145),(1706,1094506666551582924),(1707,8194885791725776842030120167555104),(1708,1657386792259280913),(1709,1035951623716331725),(1710,108202661326189092844003375),(1711,1094492369409720377),(1712,932341341542989959),(1713,12987052816778924843040),(1714,1080977169931051089),(1715,1085496718316142761),(1716,3210003715043029680153),(1717,1121528812259319953),(1718,1445758842062897200),(1719,842269349196734606),(1720,1693488165703065656),(1721,103915124400186),(1722,10551893420373096783894),(1723,86441406191725022686732313),(1724,824254950418817166),(1725,75263602025642968384438417),(1726,8892357563211104788625),(1727,1067432284041068560),(1728,133056612122702),(1729,1116995521724072056),(1730,133057015005296),(1731,1089999764765114536),(1732,2914855805465093472273),(1733,1116992772810154000),(1734,129758144053387),(1735,131957099749488),(1736,128657893777504),(1737,86871888371745),(1738,1089999762483134598),(1739,1085496718316085393),(1740,133056612319334),(1741,134702188167317),(1742,123314123386407213708361757),(1743,1441182670641168413),(1744,128657222688854),(1745,29319661111355401872654367),(1746,113262248116302),(1747,133054732910670),(1748,6493974569610130817039),(1749,85771571437601),(1750,9187568522633732841618),(1751,68623707732133345900019043124610875426),(1752,13872496536165609562167),(1753,13208332681419566997542),(1754,1117005969499996217),(1755,65289853400915678606860424),(1756,12322861933837510909966),(1757,1080962878159519856),(1758,927827291655487521),(1759,1396214294466838550),(1760,1053944579467083944),(1761,16242262202),(1762,133056612188246),(1763,128656686399566),(1764,931005871798895159290219675704),(1765,136355146842232),(1766,128655344189494),(1767,7600896314764337471503),(1768,1288082821822521366),(1769,17678366104435189346673272208154565777410110947572537050144782),(1770,1058457524204880006),(1771,86871619936289),(1772,8855473044873370263623),(1773,9150512885652569923662),(1774,9150422813660022513722),(1775,8929309614098476843024),(1776,131953878499435),(1777,131957100331120),(1778,1040449725315760209),(1779,8929151952371149709393),(1780,279803768576604378913216659487),(1781,8486430081957669707854),(1782,8670987639219748421766),(1783,8855328947281171587153),(1784,7896044216647773003834),(1785,824246703410520199),(1786,1067478468093370536),(1787,1117025762723463348),(1788,1053939631262097546),(1789,614091408353130926415728246928),(1790,102264246001680),(1791,133053390389264),(1792,1090000316533719118),(1793,102264782872600),(1794,133053390454808),(1795,128655343943704),(1796,9150512868060786516039),(1797,73148424815411904158269600),(1798,1085492869622661273),(1799,100949475365900790123339790),(1800,188030850195478),(1801,8634040080387332194393),(1802,842273747645841542),(1803,6789226075724599992455),(1804,8265105217604838694970),(1805,8486466127797655748697),(1806,1089982169760186482),(1807,1089973376486047912),(1808,126456320385126),(1809,133056343523430),(1810,129206509420559),(1811,131953878524016),(1812,133057014612080),(1813,9150666047630171045977),(1814,136351925076083),(1815,136355683713144),(1816,9150593984536695742522),(1817,9150639020532969963609),(1818,128657893621819),(1819,128657894359136),(1820,1035914782559707169),(1821,100949475365906288218857486),(1822,36574175471422334178689049),(1823,39881505204134218898388170430679998496),(1824,5608467799828595679289),(1825,1360149213027319846),(1826,6457076578413041164321),(1827,1085496717980680366),(1828,837753100084658209),(1829,1085468127255675049),(1830,788217356233130129),(1831,16376103021),(1832,255044967790932805512935850016),(1833,133056611680280),(1834,55616380669045303128760456),(1835,8892389113697934983342),(1836,8670987641971212140682),(1837,5829828728713110102049),(1838,113262180851790),(1839,72846193301955953479254185),(1840,8892357582454706020559),(1841,8633913994992606593158),(1843,1035945575932059782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564976,get4 s2564976 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564976 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39960d981b10edd 0x32360ad81ab1919 0x1f92046c4590119 0x11ec23b4e698342) (w 0x11ee22c882e88ef 0xc82417c44f0a3d 0xed45174e6b860e 0x141fa8a3b164a)) (q (w 0x39be0b786489cdb 0x2f1e1fa8bc70b41 0x39c63f58e3d0f29 0x1912739c1990f41) (w 0x29c5f44e758b5a 0xfce1f985089cef 0x39e61c9841115c5 0x14fe29f85410b99))) (q (q (w 0x39ee49c82ad12f1 0x2b0a04ec09d15fd 0xab42df43f387e6 0x2b0c1fd850895ff) (w 0x2a6c20a8b809cfb 0x168c40a4e7f89ce 0x2a6c25b8b0e9d03 0x3a1615d8b449d07)) (q (w 0x2a6a1f7c3ef1535 0xfbc4ba85850b52 0xdda1f7ca8b09ca 0x35544bd437797de) (w 0x25d622a85a98892 0x2d725f7c1a70edd 0x12145874b5d824e 0x137c4c48bc91536)))) (q (q (q (w 0x3a2608e8e4c9d0f 0x3a2e1c984811585 0x1dc2746c4d30f41 0x1e4a747c1a3035a) (w 0x23cc3da4bef97de 0x324141806e9d23 0x356442542838186 0x2d12749c83d0ef2)) (q (w 0x9745b04e95854a 0x22c645883969d2f 0x2c3274cc65f06f1 0x113c5b74e9b882a) (w 0x3a7e1da8a3a9d3b 0x14f629e85410b35 0x3a86325834f0b39 0x1eea5f7ce8f17dd))) (q (q (w 0x1dc2747c79d0346 0x1e62751c19d0326 0x1dec15d80fd0652 0x6340e181c50f3a) (w 0x3a960d088a08f33 0x3a9e43d81b30efd 0x238a754c1990f25 0x1e0a471cd1101fa)) (q (w 0x399673287a5035a 0x25be21d896f164d 0x167a754c1931d51 0x71c292426384c6) (w 0x6743bf4eab88c6 0x64c3f04ead8fba 0xa82757cd930f86 0x261c0bd4eb1858a))))) (q (q (q (q (w 0x3ad62d38b869d67 0x3ade3ee84390fd5 0xde275cc32f0ca5 0xd6c1204ebb855a) (w 0x3afe3f8837e9d7b 0x3aa43ca81a30f65 0x3b063f8837a9d53 0x1b02761c247129d)) (q (w 0x8044dc4c45988a 0x2bae10c8aea9d8b 0x3b1e16382c91845 0x35d2764c33b0285) (w 0x14a45924ecb81fa 0xa941aa8c2a964b 0x8044254ecd86f6 0x3b461568ecf917a))) (q (q (w 0x1cfa4c3c9871ae9 0xaec4ea4ed38576 0x162c6314ed580ee 0x3b5e07e89868b17) (w 0x3b663d981a70ee5 0xdfa08ec11d15b5 0x36f443d4adb9d9a 0x1f2c0d588a29b7b)) (q (w 0x229c0d087ee9d9b 0x21040d087d69db7 0x2ffe5ff87789dbb 0x192a76fc7d71096) (w 0x23846874ee18b4e 0x2d261998b489dc7 0xa72751cea31db1 0xc6c152807103ee)))) (q (q (q (w 0x1a1c35c837f02fe 0xac6714ed991e6 0x3b9615a8a9e99c7 0x1f5a773c29f0201) (w 0x12d21bbccff06ee 0x8c1f14ee9931e 0xb410f4eeb805e 0xa6c26d829e9ddb)) (q (w 0x347e68f878089b7 0x402777c07702fd 0xaec4ac4ef19c9a 0x2fb277ac0771de7) (w 0x10242e04ef799f6 0x10fc387873b0a36 0x3bee0e580c09df3 0x2ca77ec085083d))) (q (q (w 0xaec3c74eff8886 0x3c0e6b6837e9e03 0x2752782c0990f1d 0x1340bf4f078666) (w 0x3c26343817c809b 0x214785c8df02f9 0x1e3c69387189e1b 0x2cd41a04d278a3a)) (q (w 0x15c611785709e1f 0x1ce207dc0fb02f5 0x1e3c0a38c37028a 0x1ebc0d587cd0366) (w 0x51e0d087ed0362 0x22604780890e71 0x2cf205dc0bb02ed 0x5de0a388a5116a)))))) (q (q (q (q (q (w 0x3c463f6814b0f99 0x5dc3c7819d034e 0x6640d18f1082ef 0x2b02788c1770f5e) (w 0x233444b83551692 0x13c426f86490f5e 0x285a5a4c4a309e6 0x3c445608f1381fa)) (q (w 0x1cf410c88be9e2b 0x138c01e8897006e 0x1a1c4de8f150f5e 0x1c6438780f90732) (w 0x40428e8ad11566 0x302c6f4843900e2 0x2ce43c78b49114a 0x294c1fa88c9110e))) (q (q (w 0x52c6e187390fda 0x14240aa814f07ca 0xe4c2628f11116a 0x32fa5a4c49d0946) (w 0x10fc44382fb1a76 0x1e3c21684390882 0x23f43878ab10a3a 0x3c4443a868111be)) (q (w 0x97c5364d3b919a 0x192a78ac1011bd3 0x10e459a427f84fe 0x22944668b83166b) (w 0x138c54d84e10f5e 0x213278bc4c5116a 0x1a1c45f861f15f6 0x14745598719073e)))) (q (q (q (w 0x221c5a888c90872 0x22d46e183f507e2 0x5541f284c51e22 0x229444b814b0fda) (w 0x255477288cc9e33 0x1b0420e8cd11192 0x1a0c46f88fd12ce 0x221c03b8eef0d02)) (q (w 0x3fc3c784c5116a 0x1b041038aa09dcb 0xccc34088df11fa 0x2a7c4668197040f) (w 0x1e3c3d78ee5176e 0x3c6429181c50386 0x52c3f68f11112e 0x2d2445a88d507ca))) (q (q (w 0x2356788817a832f 0x237c47e86c116a5 0x1b045aa4b538d02 0x2d4c78988d496ab) (w 0x1fb42628f110666 0x1ebc46684ab0296 0x22d45c0841109c6 0xfc46e148d5832e)) (q (w 0x1384208864b06d6 0x65e0cb88b511aa 0xa541bf836106f9 0x1a0c46f86a30d82) (w 0xab4042817d129e 0x142425b8ae286c3 0x65e0a98b49032e 0x278420d83a10b81))))) (q (q (q (q (w 0x2fb436086c7137a 0x221c3c78cd10576 0x11fc528839691ab 0x22925a4c8b50a12) (w 0x234c78b8ee58a3e 0x181c2c24f179e22 0x3c5c4648a530b4e 0xe5c1f2841b085a)) (q (w 0x370c5178b4907e2 0x154c4ee4f17916a 0x7a4140859d0b9e 0x181c325837104fa) (w 0x154e52985a716ea 0x184c4798c371d81 0x235465486f10c42 0x187451783b71e2e))) (q (q (w 0x1f344e885531192 0x221c78888630732 0xe5c23f8dc3124a 0x182c3224553916a) (w 0xa8c16085971842 0x2143c788350542 0x2064017803500ee 0x52c0a787ed0e72)) (q (w 0x1424788839915ce 0x370c4928e7d110e 0x235645a839708fe 0x24c440c80851069) (w 0x142456187ed07ca 0x3b0620c8f1102be 0x14241f288d50aa5 0xd401783991d82)))) (q (q (q (w 0x3b922a9c419076e 0x284246ac42d0872 0x17042d1864d1e1a 0x1d1424e849f11aa) (w 0xab478880851e12 0x2314761859e9423 0x168c1f28f110b1a 0x3b9678487449d83)) (q (w 0x10747888ec10b82 0x270621c89c09d83 0xdf453b83551c9d 0x1c6438988f313c2) (w 0x393e21c82ad0a3a 0x1abc1704f0d828e 0x187445f46af8bfe 0x131446685011c7a))) (q (q (w 0x1c043624f17825e 0x30bc3a58bb9197e 0x1d4426824f0f1e 0x5f444b810f020e) (w 0x1fb42718d3b02f6 0x57c3e687af0e72 0x65c4668f1702c2 0x2ed44e58b6f1b86)) (q (w 0x205c43a88b3116a 0x12742468393071e 0x3c3444385110b72 0x51e0a384c50946) (w 0x148c6bb81bf0fd9 0x17042168cd11e22 0x1b0436388df13c2 0xd54199888706f2))))))) (q (q (q (q (q (q (w 0x23343d78bb50b46 0x29f45c08649112e 0x229454d84f109e6 0x22d42dc82ad028e) (w 0x1fb20a3c4a30726 0x2d4c6e1815f1582 0x23343d78f110666 0x2a6c27884f3112e)) (q (w 0x294c1c984c5116a 0x13c625181471192 0x57c3f688e3142d 0x6c428084ab1b86) (w 0x19241aa8a53025e 0x229425181471192 0x3672380c62509e2 0x147428c8659078e))) (q (q (w 0x258c083807b0c5e 0x1b240bd817d11fa 0x30be1bd8b530d8a 0xcac426811f19b1) (w 0x1ce40098c2f0646 0x1f3461089cb069a 0x65c1b281611586 0x205c43a88b31b86)) (q (w 0xa1c529849d098a 0x232432483550c8a 0x5dc45284a3028e 0x1ebc271889709e2) (w 0x5de45a83930e02 0x1fb4278c15f1b85 0x51c4648a5302ee 0x3fc35e41778946)))) (q (q (q (w 0x57c6b587ed0f1e 0x370c1b28c211586 0x19141438a53093a 0x51c464864906aa) (w 0x22d427088970946 0x233427a87af0726 0x19044d7414782ee 0xf5c1e88ab482ef)) (q (w 0x1af615788da89eb 0x22d46108ccd189d 0x236e10a89308e03 0x30be6b0809f03b5) (w 0xc8266cc92b0839 0x3ba40c047538ea6 0x2c742ba8a6e9a77 0x2c761c6839308b6))) (q (q (w 0x19224ccc9991621 0x29643f74d6b860e 0x149c5d689ac9e1b 0x106c4e18afa9e2f) (w 0x330278cc50907ca 0x2c5a006c00d0012 0x75a58bc00d04b2 0x15c1444cc184ba)) (q (w 0x32da02bc427018a 0x2cb61328b2d000a 0x32de2bd823b0ba5 0x18e278dc1eb05a1) (w 0x29ea65bc57b196e 0xddc0bd4eeb9dd6 0x17dc52b8ba49e3b 0x3c7e22e8522974b))))) (q (q (q (q (w 0x6646bb4f21837e 0x3c960e285209e47 0x402793c1bf0a41 0x18246b54f299262) (w 0x3cb607b813a9e57 0x2b0a797c1b90a41 0x1072798c5b10b4e 0xf9459b4b6996d2)) (q (w 0x2dcc2104f338a12 0x1a0c4c68967096a 0x3cd6557810f0d02 0x3cde28483e51031) (w 0x1082359c5a70d65 0x16cc4724f3987ca 0x18246b5863891cb 0x17162e286389ad7))) (q (q (w 0x182428f8649060e 0x3cf63e98dc29e77 0x370a652cca516e1 0x169c29f8009175a) (w 0x3cfe2d98607196e 0xc340f384830951 0x32dc79f8d870907 0xe5c1fb86070c92)) (q (w 0x16cc2d3860f14e6 0x14fc30989c9194a 0x190c65b8d8694e7 0x3cf265bc5a70b66) (w 0x365400782c3165a 0x183c29f8ad7196e 0x16cc30a85a70c26 0x15e47758d6b0ba6)))) (q (q (q (w 0x184c4e48ca514e6 0x1922539c53f0c22 0x36444524ca58c0e 0x19d62a18674996f) (w 0x133c729833b1b0d 0xdec3648963121e 0x184c65b83231b8a 0x10b459f8a590c1e)) (q (w 0x294c22c84551286 0x19242e2830706aa 0x13c265bca730cea 0x19d45294d6b8c1e) (w 0x19d65398cb71ad6 0x29ce43f86b31b01 0x192a65bcf310c89 0x33dc0a88d6b86aa))) (q (q (w 0x214c753825f104a 0x18f458882a508be 0xe3c2bc8eb500ce 0x291c5398887048e) (w 0x29542d3887f0c1e 0x19e30886750c2a 0x19d4033860f1b01 0x3f40cc898282a3)) (q (w 0x21fe3098ae2904b 0x64c03d825102f5 0x238e0cc88e294e7 0x12c2588c2ad1109) (w 0x17026c3c4d301fe 0x6645604d918576 0x3cfe04281809e7b 0x2844ad81570a4d)))))) (q (q (q (q (q (w 0xfd46e24f418136 0x3d160be87de9e87 0x168c4da4f4791be 0x3d2e22c85d09e93) (w 0xa6a7a6c61b1abd 0x5f27a7c5cb0aaa 0x26b27a8c7df1a3e 0xa6c5e885551532)) (q (w 0x1a4a2aac25f1a96 0x1f7c349c157186e 0x68c3d185270326 0x3d4e0aa85269533) (w 0x149a54cca990f82 0x6743ef41498292 0x52654c87810292 0x1e040a481a70f81))) (q (q (w 0x47c4b041499532 0xac09d49618086 0xf406580c902e2 0x23e647c817c82e3) (w 0x18bc1bf85bb0a39 0x237c47e86c10e1e 0xcc1f145bb8d02 0x1b046ab895887c7)) (q (w 0x3cb254cc17f11be 0x1af26abc38f07ae 0x278435185c10b1e 0x2c9a35ec2af0d06) (w 0x3bb414d4f2d91be 0xab44124eed853e 0x3d5e0af801e9eab 0x34a418b81df05c1)))) (q (q (q (w 0x24e4360890712fa 0x15941d141df855a 0xe8e2c9858f0a9e 0x77c1fa85d71625) (w 0x1ab436d83a31126 0x41412780030d3a 0x2784148831b048e 0x1b1c483897d11ba)) (q (w 0x21a440189390d82 0x1ec10085450292 0xab404288790102 0x142425083b883bf) (w 0x28ec5b588d7089a 0x223c47883f51062 0x1e8c2a285d71b8a 0x268c2b482011eaa))) (q (q (w 0x1c441f834303be 0x1f7c04288791a3e 0xe8e00f88271eae 0x347a2b2c1bd12ed) (w 0x3e44c1456982be 0x6fc349818b0f46 0x268c59845938292 0x149426284fb1132)) (q (w 0x21e43d18457038e 0x164c3ef80851eaa 0xe8c44582ad0ad2 0x8040a4801f00e2) (w 0x3d121d1c827107e 0x1e8c33086930292 0x39ec14a83290d4a 0x8040a4801f055a))))) (q (q (q (q (w 0xe8c2b4c827107e 0x8c41e6803a8b27 0x19bc2218eff0d4e 0xee15782950d4a) (w 0xa5435286611ea1 0x1e0415783a30402 0x20fc0a488270b26 0x1a760e185228d27)) (q (w 0x13ec21e88d91131 0x8c4a0814110f2 0x55c621805912b6 0x5246088781037a) (w 0x1b5a356c0f9104e 0x4c424a803b0cd2 0x1a9c28d8015079a 0x110c77c8eff1562))) (q (q (w 0x21a444686ad1116 0x1a944b1866f0292 0xa54483873b0d82 0x209c1008781055e) (w 0xf3424a891c802b 0x170428d80b10462 0x3be477f8ab10d4e 0x1a944b1866f0886)) (q (w 0xabc14a89070e76 0x233c3078d2e8077 0x9e444c868b0e6a 0x1a9c2e085630816) (w 0x241c39d8803111a 0x2c41168201052a 0xa54352866f0166 0x2c60a48201055e)))) (q (q (q (w 0x223c0a485651821 0x222c058843d10f2 0xc6c18e82f30076 0x25b43608693002a) (w 0xabc14a86a1120e 0x8041d185930f02 0x21a4401888d003e 0x56413883f0292)) (q (w 0x268c01dccfb1271 0x3d5c3ef81490c22 0x2c600a8891104e 0x28ec1fa83b51a6d) (w 0x21e40b18dc50263 0x209c0588071010a 0x185c00f8f570fbe 0x146a00ac0151122))) (q (q (w 0x237c7a840b18886 0x5419189390d82 0x7c0af8149104e 0x8c60e38976845b) (w 0xc6c042837710f2 0x223c41f82010ad2 0xc8c49c86c112fa 0x8b40a48827002a)) (q (w 0xcfa13ccf570fbe 0x544478611167a 0xe8e27c8eaa85e7 0x8b413c82f31121) (w 0x20fc0ef856884f3 0x54191801f0686 0x222c50081df904e 0x8b47ab87df04f2)))))))) (q (q (q (q (q (q (q (w 0x102e0a4803a85e7 0x1c4042813110f1 0x175c6e281630816 0x54191882705e6) (w 0x9e444581df1122 0x7c1168f570fbe 0xdec17a8654802b 0x1d74315875b11e6)) (q (w 0x152a098c2b90566 0x1b1c46e89e10b16 0x158c098837f0d82 0x2234069860f1132) (w 0x77e44b81491006 0x8b62b18aa50c91 0x77e44881df1125 0x4c42a58a3918c5))) (q (q (w 0x1b1c2b188dd13c2 0x97c56d8a150d82 0xc5c18d80d303be 0x200c0a483431122) (w 0x97c56d4131911a 0xd541168a1483bf 0x1b043a8822d86f6 0x22440a4813112fa)) (q (w 0x13ec650888a8263 0x4c213cc149098a 0x20fc44b86171e9a 0x26d2098c01f002a) (w 0x1672179c5ad07e2 0x8cc78b440b94aa 0x7c12f8931053e 0x1074648888a8ad3)))) (q (q (q (w 0xf942b480711836 0x102c2d78a550b42 0x371412f82f316d6 0x268c2eb8015111e) (w 0x26f441f83290f46 0x29545f8458b803e 0x21e400f801504be 0x175c6e289a30b16)) (q (w 0x33cc10889c88b17 0x264150829f1ade 0x1e042168bad1a56 0x222c43c8ab10a3a) (w 0x131427d8b6b04f2 0x7c00a888f0292 0x2cfc05285688423 0xe3c303895b16de))) (q (q (w 0x16e44478ae31722 0x7c5db8163002a 0x233a13cc5d71e86 0x9d45eb87370c76) (w 0x13741e48ae10b86 0x9e443c84390a3a 0x200c446850b0a1a 0xc94195814910d2)) (q (w 0x4c42c5870f0e76 0x9d64d1883f0652 0x1e0404c88311b41 0x146c0588879085a) (w 0x524445827518be 0x4c42c5870f002a 0x10f464b42758f82 0x181c4bd42798576))))) (q (q (q (q (w 0x21e426ec51f0c92 0xaec1be835504f2 0x52413a8b3d0f02 0x84439d86c1111e) (w 0x1e8c098858b0e1e 0x3d4c4d1883f0652 0xc5c12f89f68423 0x371213ac97d1b8a)) (q (w 0x8440a486c103be 0x7c00a81310bae 0x5f4038893084f3 0x57c67487df0466) (w 0x97c1b48365135a 0x9e446f8dc504ea 0x7c00a883f0292 0x4c610881310bae))) (q (q (w 0x2cf2108c2191ac1 0x2541504275911e 0x9e609881f7002a 0x20fc13c818f0fbd) (w 0x9d613a87a3054a 0x9e62fc85a30ed5 0x185c4488d5f0459 0x1b043a8863b1b8a)) (q (w 0x148a116c5890292 0x8b446f82751546 0x5241bf82bb0f02 0x16f4570842d1116) (w 0x275c43c864b0b46 0xdfc15282bb0f02 0xd5400a813103ee 0x1d5c4f0814906f6)))) (q (q (q (w 0xd5432485f90c56 0x22442b1814906f6 0x8b62c48dc50c2e 0x168c5818ae11115) (w 0x9d62dc864514fa 0x191453e84151391 0x131413a88790ad3 0x2784315862f0bf2)) (q (w 0x8b436286c711fa 0x185c44885630b72 0x18ec50a85891b8a 0x8b62c48dc51abe) (w 0xdf43608f411e8d 0x2eb430787d306aa 0xa9449880710292 0x7dc00f825f0536))) (q (q (w 0x5411688930262 0x256c05087de84eb 0x24c4038805902fa 0x1b0446f813103ee) (w 0x224c13a89a303be 0x7c0a48015045a 0x5240ab8f448b17 0x7dc49880710b16)) (q (w 0x77c36088df0262 0x8b444982751346 0x5600f8149002a 0x4c61b28acf0c8d) (w 0x10aa0abc25f148d 0x8ac5ac422d8aba 0x7c0ab8dc484eb 0x38322c5c015112a)))))) (q (q (q (q (q (w 0x169c09845938386 0x14ac517855504be 0x5444a801f0b16 0x1b6400e8d208aab) (w 0x18ac1e4856f0e5a 0x268c57983e50c5a 0x18444de88fd1132 0x10b41be86c10d8a)) (q (w 0x359c1aa8953054a 0x26b43e982210aea 0x15140a481311872 0x169c00f859f145e) (w 0x15be00a88950a56 0x173415285611205 0x3b8444a458b8ba2 0x3b8429545cd802a))) (q (q (w 0x28a45df8a528c8f 0xd546c488790cab 0xb244a987810c8e 0x14ac44781490aea) (w 0xd942e64575945e 0x359a2e6c01f135a 0x155441385cd0aea 0x91c5178015112a)) (q (w 0x14ac00f856f04b6 0x44e08986c484b7 0x181c32486ef0b89 0x7c1a7864a8a57) (w 0x291c00a88950b4e 0x96c00a88951b8a 0xf6c0e68d5684b7 0x5540af816108ca)))) (q (q (q (w 0x10b422f890d190a 0x15f463d85d31116 0x5242d8839713be 0x180c2fc8899111e) (w 0x18146a58c2b04ba 0x192430289ad0c96 0x225400f825b1346 0x119612d860f002a)) (q (w 0x1e04593815f0fbd 0x174c514845f10f2 0x14bc3b683970afa 0x223c5298aed0c2e) (w 0x1b0446f83651a96 0x96c30789a306f6 0xd5400f8015112a 0x44c1bd45558292))) (q (q (w 0x190c44c89a30b9e 0x352c2aa85f90c02 0x11941aa8365135a 0x5444a8149003e) (w 0x19a46ce411384b6 0x146c5068dd288cb 0x222c03c8ae50556 0x19b44b188790f02)) (q (w 0x117c55489bd11fa 0x1b1c364842d1452 0x1f042c586c10d8a 0xd541b5864306f6) (w 0x223c0a48869111a 0x2cb41a945558bf2 0x185c2f485eb1586 0x155432585b10b4e))))) (q (q (q (q (w 0x180430188991346 0x96c00a8895107e 0x8840898827003e 0x174c11d813e8aab) (w 0x1e8c262842d0096 0x52441b85190a36 0xaac00c456f8afa 0x117c43c878100f2)) (q (w 0x4fc11d85d31452 0x28342628c850096 0x1b543348bd50c5a 0x15bc286850b1b3a) (w 0x223c434888d1116 0x1b1447e89bd0442 0x1b244b186c70cda 0x5241bd86c10c4a))) (q (q (w 0xdda00cc57d0776 0x31ec37a856f82be 0xe5c07b80f90032 0x8043b6894b0636) (w 0x185c0b088910a5e 0x5444a888f107e 0x25f43e0801f04b6 0x2bb40a4837b0d82)) (q (w 0xd541b5882714a6 0x7c00a88950c92 0x357c12d85d7142a 0x44c12d89ad0aaa) (w 0xd942e688048033 0x96c00c81eb05ca 0x175200cc113003e 0xda4665411388be)))) (q (q (q (w 0x7c00a88950032 0x6601a8a3a802b 0x192c1b283691851 0xd9c1b18c28803f) (w 0xd8e30b8a6e84b7 0x1b5a1b3c63d1099 0x2da22aac4c70996 0x2914423457580ee)) (q (w 0x1d444aa458b909e 0x176c5c745cd8d82 0x175637e84af0926 0x1216243848505dd) (w 0x157c2e58c950b0d 0x57c51045878c22 0xc4019842b014e 0x26922e5c005014e))) (q (q (w 0x2134307848112f6 0x264c23a84af0c7a 0x21145f686c10a12 0xecc05f8779002a) (w 0x28ec41887b90732 0xa9441c83f50296 0x172c0c582a11262 0x37340538019014e)) (q (w 0x1574151401982be 0x37322aec0a716c2 0xb422e5c019175e 0x1fdc070818b017e) (w 0x16741fc8a670b92 0x15742ad842b1746 0x26a45b082a314da 0xfe62e58019014e))))))) (q (q (q (q (q (q (w 0x9842aec1590fed 0x6600c85cb07f2 0xfe60ac815d0fed 0x172e1cf8617108d) (w 0x18f42598647909a 0x1b044c98521098a 0x1ee441c835b06fa 0x6441e81a302be)) (q (w 0x49c00a818301f2 0x316415281190f36 0x162a1fcc7b907f2 0x185c3078cd50fe2) (w 0x18f447e884d0c32 0x20e415d8bed0d8a 0x2dd41b8864a8cd3 0x19a442585a70cdf))) (q (q (w 0x3472334c7b914d6 0x19a46e6468b8586 0xfe44a487791886 0x26c2ae43f982be) (w 0x20e21fcc3f90142 0x52c1fc455d8c7a 0x19a631e87b687f3 0x2a9a349c5a716ed)) (q (w 0x56461387f71916 0x1ab60508bea8d4f 0x1a9c3dc81a50f35 0x3734566818d0296) (w 0x183c4d2815f1082 0x211c1cf83f90c32 0x6441e884d0c2e 0x24520d2c669142e)))) (q (q (q (w 0x10e43bc884b058a 0x37340d2842d0876 0xfe44208019107a 0x7dc65741a582be) (w 0x1e6c15085d30b9a 0x212c0c681bb058a 0x10ec21c818b0ef2 0x2104146842d12ba)) (q (w 0x186430789a5109e 0x185c423839f07f2 0x285c00c883d109a 0x1a9e0d280f90cd2) (w 0x1fc43dc8e910e31 0x62c0c681b70a3a 0x269442080951c9a 0x19a442686190c1e))) (q (q (w 0x3e40af883907f2 0x2e7236dc6a7034a 0x36bc257838908f2 0x1c3c31f89bd1326) (w 0x1d8a23cc39f0a3a 0x6a40c587b90142 0x1b6c3bc8479031a 0x20e40d280f90d4e)) (q (w 0x183c42389a502be 0x213450b86190c2e 0x20f41fc88410cd2 0x663fa883b0032) (w 0xdec15882b71d71 0x139474341a586fa 0xfe663785088563 0x1d02334c1a11145))))) (q (q (q (q (w 0x8545e986a782c6 0x1b6c12e869e8db7 0xda46dd469f842a 0x1a7e106869f06ca) (w 0x97434f80590545 0x30d41408dba84bb 0xc8236dc3070536 0x26cc6c7431f863e)) (q (w 0x67468646ef9192 0x2941f287eb110a 0x97c2d080710142 0x28bc45e8d851262) (w 0x1bbe37782c10f1a 0xa6c142859d1b09 0x22543778dbb04aa 0x186c30f8a2f0c42))) (q (q (w 0xb9c3a082e30d3e 0x1b6c18f425d84ba 0x97634f825d0642 0x97418fc25f17bd) (w 0x1a7e26989c484bb 0xa8c67180590e81 0x85435346db84ba 0xc7c12e80e10db6)) (q (w 0xc7e195886484bb 0x2aba353c1930f9d 0x1b6e42687ed1e22 0x2134466832b1271) (w 0x1cb631f88568ddf 0x1cd60f485b313b9 0x19a39bc2c317a1 0x20c46e1406796a2)))) (q (q (q (w 0x12d4247847c8ed7 0x197c53b47a38966 0xdf41a389328cbf 0x225a3dbc8f3133e) (w 0xd5c0f047c18c3a 0x209e08787c09007 0xd1c41fccfb06f9 0x1ba446c085129e)) (q (w 0x12406480cb00aa 0xbc5c881e280ab 0x2ad441883f515ae 0x223e156888c8197) (w 0x3b8a078c3f501e1 0xab44a7817d068e 0x10241e486d69127 0x17042e1890f092a))) (q (q (w 0x2cf445284390a36 0x20c082878f0cb2 0x5f40bd8b2700fa 0x1ebc46f89e112c6) (w 0x238c36086c70d92 0x22cc43a881706fa 0x1702467cf11116a 0xc246fb490399b2)) (q (w 0x184c0a0813b02e6 0x3c4a184c121008a 0x136450a491d8956 0x221a4aacf1115a2) (w 0x25542168439156a 0xebc18487af123a 0x22d4255847f072e 0x22942d388c90b5a)))))) (q (q (q (q (q (w 0x12c24aac1970a42 0x1dc481495b9596 0x20d414c878f0576 0xdb44318e1f111e) (w 0x55457385a30b2e 0xf9478886450c92 0xfd44438a531192 0x197e32f8d0e911f)) (q (w 0x257644b8d3d0a25 0x2e4453c861d1625 0x21324d1cdc30a12 0x28bc308861f12ba) (w 0x5bc29089550b42 0x370c2cf89a30c92 0x52c3f681971e22 0x142423a8b910e72))) (q (q (w 0x2134290895c9347 0x1844324861f02de 0x1eba4aec1971e22 0x188c69e8961168e) (w 0x10c76449a9912e 0x185442688e30f5e 0x5bc6fa85211352 0x1924322835506da)) (q (w 0x268c0cb8f11116a 0x29e44ae848b0942 0x1fb439c850908ea 0x10aa4aecb910296) (w 0x11409f497192e2 0x1d1407e87669353 0x23544d485bd0f5e 0x32fc1858971110e)))) (q (q (q (w 0x184c50b86490c1a 0x25540b7816d0982 0xebc2d185a71192 0x3c445178b490b36) (w 0x1ce40a587ed032e 0x11fc57384ab1722 0x370c4d1850912ba 0x238a0b6c95d0c3a)) (q (w 0x1a044b68319068a 0x1d9e07e832d02f6 0x48426183af0aa5 0x285450b87670f5e) (w 0x52c28387ed0c3a 0x218c25581971e22 0x5b41fa888707e2 0x53c39c45539b86))) (q (q (w 0x2ba434945538aa6 0xe3c21688d51192 0x21341cf8f188d27 0x3c443088615117e) (w 0x22fc10b884c8ecf 0x165c1cf810f0546 0x34f45bb8ab315a2 0x20d479288a50ece)) (q (w 0x15d403880850f1e 0x65c7888693166e 0x370c1fa888707ca 0x29fa349c38f112e) (w 0x1e3c41a8e1f041e 0x15d403880850c16 0xf947888f33111e 0xe5c57383f5110e))))) (q (q (q (q (w 0x1d9e6e183f1116a 0x24546f382c91c3d 0x147c46488a516ea 0x2b9c3b3842d11aa) (w 0x141c3f687390d26 0x221c2a9814b029e 0x370c0cb816d07ea 0x2dd4763891482db)) (q (w 0x2c1c68b843910c2 0x147a0cbc42d1b86 0x10f468b886116a2 0x370c0cb8dff0876) (w 0x2b8a0cbc42d10b6 0xfc452885538a62 0x35cc32446938726 0x65c4298bbf0196))) (q (q (w 0x370c3498397085a 0xb04060419790b6 0x11cc049803f1cda 0x5d46b98afd0a42) (w 0x294c324897302de 0xe5c1fa8bbf176a 0x3cf2239c85b0d26 0x31b40cc8767840e)) (q (w 0x38140a58a0f1c5e 0x2b2459e8a9b153e 0xe5c52984691912 0x370c239885b0d26) (w 0xfc6d48f32911f 0x11a423581a11d8e 0x5bc0ba85211a2e 0x128c2398853032e)))) (q (q (q (w 0x127c0a58c6d12e6 0x370c3498397111e 0x11a2235c1eb10b6 0x11ac70f44699592) (w 0x128c234860b1dc2 0x1a4c1cb8ae7111e 0x11ae6e1847310b6 0x223e48a823f12a5)) (q (w 0x38146ee83331219 0x31b40a181a112ab 0x129c717814b02de 0x8f411d85f90c0e) (w 0x6346db495d9ae6 0x23cc5c1837d1c0a 0x168c71785c10e8a 0x345c4ae86450c72))) (q (q (w 0x223c43083550a3e 0x8f411d82a51b86 0x243a4aecd73047e 0x148c3a18d1712c6) (w 0x52c0b785c118da 0x25742628aad0b46 0x35cc4478861054a 0xd84080495d9b86)) (q (w 0x165c68b8b4f0342 0x5bc2848c6d0a46 0x2ab424e814b029e 0x214c3fc885902ce) (w 0x35cc447886108e6 0xe5c0cb846b12ba 0x25c642d8dc30d26 0x4ec6ff8df10ec1))))))))) (q (q (q (q (q (q (q (q (w 0x316415080230122 0x11fc1b08101041e 0x5cc63684a90342 0x21640b389730296) (w 0x223c43086430ff2 0x5b431e8dc31ae6 0x1c40638dfe86c3 0x31b40d08f331672)) (q (w 0x14240a5817507ca 0x214c1b08645093e 0x35cc447886108e6 0x1a4c1cb819712ba) (w 0x147c68b885b1b86 0x5b431e846b12e2 0x684799417582de 0x214c5a781011b9e))) (q (q (w 0x12a6151810086c3 0x8cc4818071010a 0x165c68b8361054a 0x147c4308c6d07ca) (w 0x52c0a785091c3e 0x182c25185a30b4e 0x5d4324864b093e 0x65c239885308d6)) (q (w 0x370c5738693072e 0x5d60b6863d10b6 0x38120cbc20f0539 0x18540a1883911c6) (w 0x19145bb86350c66 0x5cc0b7804718da 0x5d41c789730296 0x5b431e8d7306aa)))) (q (q (q (w 0x35e44718838808f 0xd8630a88388287 0x122c07280df027d 0x12c5b5833b0c26) (w 0x243a06fc38f071a 0x38146ee8b8312ca 0x2554717446b9c5e 0x11e023864a88e7)) (q (w 0x2b446ff80f91ca9 0x48409f46938ec2 0x2bf24aac4c51a7a 0x214c4d483f507ae) (w 0x370c568869301f2 0x351c4294693808a 0x2554349842d0872 0x14440d08973008a))) (q (q (w 0x1a4e0a58c6d1b86 0x345a4aac1c31555 0x169c43089550d26 0x11c0b6863d1b86) (w 0xe3c30683110616 0xfd446b469382ea 0x5f4429807112bb 0xccc23985bb0872)) (q (w 0x66c6ee8e2f1b86 0x21840a58c6d1c0a 0x17e40b6863d0b4e 0x1a4c0ba8dc3008e) (w 0x372430e88548337 0x1b1446f88fd1582 0xaec199837f0d82 0x2aac0e2818d1bfe))))) (q (q (q (q (w 0x1a4c702819b1a2e 0x5d4717814b18da 0x18f46e185a710c2 0x66e02385f902da) (w 0x214c63687991071 0x2a7c26e81b90c2a 0x11ce1c6885b1556 0x2c641cf861110b9)) (q (w 0x21fa26ec613141e 0x1372349c38f07ea 0x370c2d388610872 0x1a4c4298e050c7a) (w 0x190c0cd84731a2e 0x11c2d3886102ea 0x13760b6863d1b86 0x13743ccc14b18d9))) (q (q (w 0xe7c0d08f1889bb 0x217441c8a0f18da 0x184430a86130296 0x214c21c84dd01be) (w 0x387c2398d170d26 0x216c321819b0c12 0x169c430817515ce 0x5b431e8dc3008e)) (q (w 0xc220cdc64901bf 0xc261c7838d09c6 0xacc19583250ae1 0x1cf4570837d06f6) (w 0x214c4f089670d82 0xf941fa868311be 0xc245078ae315f6 0x5cc0b789611072)))) (q (q (q (w 0x1fe442d8dc312e6 0x35cc1aa83bb071e 0x66c4aa8d170342 0x169c43085a302ea) (w 0x5b431e8dc3008e 0x2824202850e82e7 0x21646ee883708d6 0x1b1447e863d10a2)) (q (w 0x664717833306f6 0xaec5fc419b9c0a 0x7142728dff0a3e 0x27840cd8d171556) (w 0x38bc199837b0d8e 0x6641dd81670c26 0x237c56041679c0a 0x66e0cc837d0d82))) (q (q (w 0xd820a1c0710285 0x81c3608e2f1a22 0x4040a1817f11be 0x3bd46ff819b055a) (w 0x2b8c67e83f510a6 0x35cc0cc8167141e 0x168c0ba838f06aa 0x370c02385a710c2)) (q (w 0x38140bc816d0c7a 0x1e6406f864902e6 0x317c7848718808f 0xca460a40df810a) (w 0x59e05386da8287 0x3d220b6c075129d 0x1bc4760417387ca 0x5d678880851e12)))))) (q (q (q (q (q (w 0x29020cdc32b11f1 0x32fc2e143098656 0x7bc0f5870086c3 0x11ce2b18b4488d7) (w 0x5f226ecec306a5 0xab426e83551dc6 0xf0c232801689bb 0x107c059851b0a3a)) (q (w 0x26f43368963052a 0x1b0436386c9120e 0x13e45e440178876 0x179440e40b389e6) (w 0x2fc05d43c38bba 0x1196194831a8177 0xaac03a89790681 0x1e663a285c28d27))) (q (q (w 0x1766395875b0bb1 0x20de0878ee9155d 0x1dd242ac19d1de9 0x392c14d885b857e) (w 0x30243b9487f85c6 0x6643f049558fd6 0x29c24b8cdd70f4a 0x326a4bccb2b038a)) (q (w 0x270c68244138826 0x2143f349a39aea 0x2276734889c935b 0x270e6b28cbd1145) (w 0x34e24e4c25f0b39 0x10f420f49d791be 0x15c61e385709403 0x133c504c1030965)))) (q (q (q (w 0x29c070818a899f 0x28e60028e669443 0x2906215840f0851 0x10a2533c4550a45) (w 0x39cc3ee4a718132 0x2a7c4178bb094ef 0x1af40be482f872e 0x1e3c2148075085a)) (q (w 0xee409f803d0046 0x240449c46bd9e22 0x1ebc08f86bc9203 0x3c4448083230666) (w 0xa8c1a7867e8d7b 0x404052821514d6 0x57c39c8c730d7a 0x182c25384a302c2))) (q (q (w 0x232453e8cbf0bf2 0x23345db8163118a 0x187c1c784ab0c2a 0x337c0f1467f9b86) (w 0x30840b0820d0586 0x29453d420d8c16 0x1af61cb81610e72 0x8360b18bb7041a)) (q (w 0x2d0c561849f1761 0x188461e820d1547 0x8366e188ad0c3e 0x1364552cb53031d) (w 0x1f3419589a91ca6 0x554452873918e6 0xe5c63d805d02be 0x121c1858acf0622))))) (q (q (q (q (w 0x279424f84c1096e 0x22b45a18ac31546 0x21344668dc31e22 0x184567420d841a) (w 0x1863068a290d7a 0x294535868b0019 0x127c0b089cb0e72 0x8345a180610c16)) (q (w 0x2ec2030cdc3115a 0x54420c8ae31342 0x184c31986310c0e 0xd3c61a406180c2) (w 0x32dc5d8849d0b8a 0x174c57686490c26 0x33a2106c57b0586 0xd3c39b4311869e))) (q (q (w 0x30841618310896f 0x370c030864906d2 0x182e5a98afa8b8b 0x1922319c4cd0656) (w 0x370c2e2836500c2 0x45e243811680c3 0x10c3928a890489 0x1ebc2c88681066e)) (q (w 0x214606881902fa 0x36041cf815f18e6 0x2e5a2e2c8c51b86 0xe5c0a3813f1b36) (w 0x47c19082450afa 0x15a35ec3370086 0x1e3c22c8f4b0126 0x18bc3ad88f30682)))) (q (q (q (w 0x349a02bc5610486 0x174c68188a5085a 0x394c1998057143e 0x1c042e28bb70d7a) (w 0x366439a81550ffa 0x22b430f8621142e 0x370c18980610202 0x1ff438040578c4a)) (q (w 0x187c02b87350426 0x15e6e180610c4a 0x1c045a182130d79 0x55426987fd0f5e) (w 0x15c30f8a170e6a 0xc4c0308101115a 0x15e30a88cd1b86 0x360421686ed180d))) (q (q (w 0x1e3c545851f00ea 0x4044568b3d0dea 0x1d9c729424380c2 0x187c6cc8c730486) (w 0x285c4528b4302be 0x3c4402b861f17c2 0x370c1898615119a 0xd3c665826480af)) (q (w 0x7bc61c426582c6 0x201418287d28b8b 0x31ea35ec5c50c92 0x1af24d0c39713be) (w 0x370c030805704ca 0x2f2c6ef8d8084cb 0x1bc038808500ea 0x370c0b188e302fa))))))) (q (q (q (q (q (q (w 0x1b0446f80610202 0xdac610832b06f6 0x9941aa836506d2 0x370c5a1815f18e6) (w 0x23347888057109a 0x11443098bb080af 0x237c6bb4451871e 0x26dc3608a131ca6)) (q (w 0xe5c0a3852b02a2 0x173c20a864308a2 0xda4610857b0ba6 0x57c6398bad04ca) (w 0x370c4568f1100ae 0x213202bc0610202 0x15c1528f110286 0x23341cf869e84cb))) (q (q (w 0x187c30a8a171b32 0x40404282650626 0x3c1a228c0611e22 0x185450b88cd01fe) (w 0xa9478882650626 0x1844651426580ae 0x20941008d990756 0x30841b2846b109a)) (q (w 0xb1c16484291bf2 0x1d43c7845908f6 0x11446c0826500e2 0x15c15281011b86) (w 0x8046d1426580c2 0xeac1d48d991b8a 0x4044668ca30656 0xeae6e1836500c2)))) (q (q (q (w 0x21341d58b6b02a1 0x37e461083ed08d6 0xb244528429084e 0x2cf422c847b058e) (w 0x21403a8d810f1e 0x4046e188ad00e2 0x1ebc0308057054a 0x13bc5db43ab84ca)) (q (w 0x22b46c0815116d6 0x34540878a1288a3 0x11443088d990402 0x15c1528f110202) (w 0x213413287af00c2 0xa5410089fe88f7 0x2754360810f120e 0x3c44080832b06fe))) (q (q (w 0xeac0308057054a 0xeae23d88cd109a 0x50409c814701ed 0x8ec003811f039a) (w 0x11ac5f082c9047a 0x90c3fe88a50e02 0x5546cc8b431782 0xc4c30f8615142e)) (q (w 0x5e413287af0756 0x15c78881011b86 0x57c3f6405780c2 0x15e6e1805700c3) (w 0x90e5a189f51585 0x2dda132c2ad13b5 0x284c52d85c50b6e 0xe3c1c68005021e))))) (q (q (q (q (w 0x184437743ab8626 0x366478880571192 0x99446f82010d82 0xc4c78888c902fe) (w 0x370c02b828d0756 0x1334488417f915a 0xeb422684288757 0x21403a8d810f1e)) (q (w 0xe3c456817f00e2 0x329c321835282ff 0xe3453e8b7717b6 0x17142db446b871e) (w 0x284c235447b994e 0xc4c6e18057000e 0xd3c5368c208a57 0x2ec432580a506d2))) (q (q (w 0x5fc080847b18e2 0x370c02b838d0626 0x11ac1c7852b0956 0x1c02b8dc30626) (w 0xa94216836082ff 0x29415084290c3e 0x163c6324361842a 0x7dc10d8e431b32)) (q (w 0x278402b88c9118a 0x2e7c53e421b8d46 0xccc3d7811f0642 0x23341c7838d0646) (w 0x1c4022803688d7 0x5ec0be87af01f2 0x24e436088df1582 0x14ae02b88c908d6)))) (q (q (q (w 0x5ec0be8107049d 0x86c36386831772 0x22cc43a88170a56 0x86e46680571192) (w 0x11ac15088f50e89 0x40410a80a506c2 0x5541d687cd0436 0x23246e286151762)) (q (w 0xe3c1c68f1100ae 0x18846e1817f109a 0x370c030817f109a 0x1b046b5837a82ff) (w 0x57c6398afb11be 0x2dbc23d88cd0656 0x22b40bf8f1100ae 0x86e6e18dc5109a))) (q (q (w 0xda41a782991841 0x31c4235c64b06c3 0x31cc59c878f16ee 0x2b8c6c0815f07ca) (w 0x86c1c98bb71cf2 0x3c4402b88c91b86 0x2146b589588437 0x57c63982ad021e)) (q (w 0x370c5db8e791b02 0x371478880571192 0x237c36086ee8a57 0x2dbc0af8c7315f6) (w 0x371410d81010a56 0x3c4402b88c91b86 0x86e42688ad02fe 0x51c36089d70985)))))) (q (q (q (q (q (w 0x11fc56186ef0766 0x15c464839716de 0x86c456817f1e22 0x370c0af8c730202) (w 0xecc1f684248a57 0x1d46c0878f089a 0xe4c4568071010a 0x1bbc6d684dc8d3f)) (q (w 0x1b0402b88c91b86 0x14ac34f817d11be 0x40410d80071e22 0x14ae6e1815f18e6) (w 0xae415981050d31 0x1a1c1bf817b02fa 0x17e4315875b11e6 0xcac30e8649197e))) (q (q (w 0xbc41b28bad119a 0x23244598875102e 0x21340098f1100ae 0x370c0af8c730436) (w 0x3c0446746999b02 0x1834324835506c2 0x14ac42680571192 0x370c0af8c730726)) (q (w 0x86c30986991b02 0x2941d98a4086c3 0x14ac10d83610d33 0xa9468e801e86c3) (w 0x10a465f842d168a 0x2941d9861d0656 0x11ec23f88cd1586 0x14ac1b0839716de)))) (q (q (q (w 0x23246e1884d0436 0x22b40bf8f1100ae 0x188433f8dc4803f 0x22b402b83970437) (w 0xd8434c8bb686c3 0x7a1b0c01f02fe 0x2994235452b8c42 0xf946398b390f1e)) (q (w 0x14ac73c8ae302be 0x3c4402b88c90726 0x11ae1b08d811b86 0x2b0c23f8a7914f9) (w 0x5fc0038057072e 0xd862358361115a 0xd34235c08509b9 0x39e40af864b18e6))) (q (q (w 0x15c4648d810c42 0x4046e1801f1e22 0x18845db452b86c2 0x31ca295c01f0a56) (w 0x3604561815f1422 0xd8408088c91b86 0x22b40bf852b072e 0x14ac1cb821b00ae)) (q (w 0x15c456817f003e 0x58c0b08738803f 0x7e6e1801f00af 0x24e20bfc3691841) (w 0x39e4417421b97ee 0xd8632486070c96 0x3c22295c2c50ba5 0x18446cc467f810a))))) (q (q (q (q (w 0x2abc3418967180e 0x230c089878a8d3f 0x2d1a089c2ad0556 0x31cc199897f0bb6) (w 0x47c0928e531c26 0x18ec30a88c706aa 0x1af63108dc5003e 0x84c35e834d0641)) (q (w 0xda4678816103c6 0x370c1b2801f0c76 0x1bbe0af8c728d7b 0x18ec1b587c90326) (w 0x1af2380cdc3003e 0x1af66e1870102c6 0x2a842ed8d870ddd 0x394c00f8dc31b8a))) (q (q (w 0x1b144c988fd0c42 0x394c0d1837b0d82 0xd5435e8323066e 0x1f241b2836919e2) (w 0x18544638dc306d6 0x3a7235ec01f0c76 0x147c4418151176e 0x57c4718c728e03)) (q (w 0x7c31d86bd1092 0x2b0a3fecdc306aa 0x18746cc482f88fe 0x43c4a58201002a) (w 0x17743608a6112fa 0xd540c9897f06f6 0x2124195836b0f92 0x370c00f863b0d7a)))) (q (q (q (w 0x23166e181010dde 0x6340d585331141 0x147c2ab8310919f 0x5aa47ac4e90c8a) (w 0x196c32c80ed00ca 0x14641e38d9d0ce6 0x5447a88a1121e 0x42c082810f0c5e)) (q (w 0x298433e88fd12c6 0x1b0c36286c918e6 0x17e42ee85fd0bf6 0x233c4bf837b09e2) (w 0x22b4463832b118a 0xd54438880f1156 0x33c4110836b0f92 0x21246e1836506d2))) (q (q (w 0x18ec3fe87ab0d7a 0xa941884065803e 0x1c6447980ed86fa 0x3322085cdc306aa) (w 0xb04024816300de 0x10b43c58883176e 0x42c28e8ab11942 0xd941b48cf11186)) (q (w 0x184c1b587c90356 0x7c31d87fd0f56 0x832085c0651b86 0x11442e784190c86) (w 0x33c4085857b0586 0x1eac6e1836506d2 0x19400f863b0ffa 0x57c4c88c728217)))))))) (q (q (q (q (q (w 0x37143088d99073e 0x1af442484510c26 0xdac3e481ab00ca 0x18ec3fe87ab1b86) (w 0x29cc0be420d803e 0x14746398441135e 0x143446f896302be 0x26ac36086c90a16)) (q (w 0x83446182ad1a1e 0x22ac0d5810b0202 0x1f241aa8871101e 0x1af44248dc306d6) (w 0x3b12085c01f0c76 0x1972106c2ab00ea 0x43c20c839f00ee 0x31cc3098dc50e02))) (q (q (w 0x36640c681bd085a 0x1844290851f0f16 0x42c45084fb167a 0x1af442488ad00ca) (w 0x7c31d87fd0f56 0x42e1cf8f3480cb 0x18341c782431911 0x42c00a88f50c26)) (q (w 0x370c1b288ad0832 0x1ff43d586bd1092 0x131428f801f0c76 0xcac239424380ca) (w 0x16dc5b882bb118e 0x2a2c224844f1186 0x147c21682431106 0x21246e18369115a)))) (q (q (q (w 0x1e2c03284c50d7a 0xdea121c01f0c76 0x1a7a224c32b19f6 0xaec46184510876) (w 0x184c6e2810f12b2 0x90c4508449118e 0x1af442483550f16 0x7c31d87fd0f56)) (q (w 0x113e2bd85d28487 0x230c5eb843f0aa9 0x203c455842d089e 0x2f5c461443f90e2) (w 0x146c34f8d9d02a2 0x1c3c1bd8325087e 0x2abc4ac88df0d82 0x184c6e284cb021e))) (q (q (w 0xd54438880f1156 0x1f241b2836919e2 0x1af44248dc306d6 0x18ec4508065098a) (w 0x1124463443f803e 0x1af44248355087e 0x18ec1b48cf10582 0x2cf46e18365003e)) (q (w 0x18ec3fe87ab115a 0x43c779443f803e 0x187425b8dc51186 0xd941b48cf106aa) (w 0x1e2c6e186bd1092 0x90c6cc801f0c76 0xd3c5364243887e 0x18ec1b2836919e2))))) (q (q (q (q (w 0x90c0388dc3003e 0x1e2a121cdc30dde 0x6ac0d388a1167a 0x1d441f443f8f92) (w 0x1e2c639844f8556 0x4041aa8b3d02be 0x1ff43d5843f0486 0x7c31d8dc306d6)) (q (w 0x1d42244473915a 0x212412181010dde 0x1ff43d5843f0d7a 0x22b400f863b06d6) (w 0x146a224cdc306aa 0x14344f9806f1956 0x3e44d7888307fe 0x29cc3aa8071010a))) (q (q (w 0x5840b1817d02f6 0x1f24438880f1156 0x90c08086bd1092 0x124456836b087e) (w 0x370c1b2836919e2 0x7c31d87fd0f56 0x11243c5815f18e6 0x1b0436488df12c6)) (q (w 0x135c26a837b002a 0x21241aa832b099a 0x10fc23988a10d7a 0xdac3fe87ab00ca) (w 0x22b400f863b1b86 0x12de30988c68893 0x13c600f863b0892 0x2dba2aac16101ed)))) (w 0xe3c1c98607136e 0xaf7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,788217355763310608),(10,14362787926),(11,3579405733429425312275255603168833065829146638),(12,100067303481398),(14,827042477460455760500823244872),(15,16242262130),(29,4169216388078162403342),(35,133053390495882),(38,14508844018487257410486286),(42,4219246330294658387534535309074577),(43,133053457416306),(45,299615645461932311582263738393),(48,133053457252382),(49,16616688715103144019930474951534026758),(50,133056611983448),(51,9187564045425471750222),(54,321265438430319699119964784956359499186314),(68,8928940284290255675506),(70,1085496716705276043),(78,1058460275534192779),(88,12987016787981905428497),(89,74962330098709956113670297),(93,7711585796857854591121),(94,16712097980),(101,129206576603305),(106,465561775529117575319551556915063255744546),(108,534854176828936409132123234440),(109,16442949781),(110,116560246309013),(111,34155733486838173420224543),(113,98416425255046),(118,11806767490319767797792),(120,129207784562827),(121,55617266144289887205113992),(125,1288047087694585875),(128,1425454),(133,31133049944360135990435854),(137,4787228092526289985826192921862191),(139,8412683683694915035283),(141,9150666050926625734753),(142,968361341327909006),(152,129754922918058),(161,2029358038484431085582),(163,1089990421130395695),(164,14362001441),(166,3925084979188555473755063791684960530970443805),(168,136905372663886),(171,1085496717980688559),(179,5801368372192018433410412634103822),(182,1771099123350495289361),(184,534852967607878815681579458695),(185,1058448728514207819),(186,599197437569307562045134463007),(187,282282369181013649247013716026),(191,8929075414821414174834),(199,1288059732078338073),(202,711654513232846881),(203,6494042137350382928007),(205,4464359790207643672590),(210,960738189015586722443776229393),(215,36574175471427282584936465),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,11806974655902626807840),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194621209395299),(255,247607957310063223079140941863),(257,2089335797133173826439968242941962),(259,1292599619347546137),(260,10847144907794660253702),(261,10847144912192706764806),(262,31132053712089366571245585),(264,1040445325121503367),(269,34154220687175000105730080),(270,1035927981531660455),(271,1035927981128999046),(278,1040445326933418126),(280,1026944423991386257),(283,8892389093356768428188),(284,18777373921608059924081185396179214370),(288,270246766115545110),(289,1089999765369118752),(292,132506251952273),(293,2170465435547780508135207559380998),(294,132506251944081),(295,122406174417886809864421391),(296,117570471175457090184601610),(297,10994736881380184383498),(299,8892118868581690892434),(301,68915745429563624255717533),(302,1080966727188471920),(305,71335294236807155785498762),(306,34153888569210582989979662),(307,1053944578930204810),(308,8929151952371149299727),(314,2271889873848535090615370587144226),(316,931042139757982528365619109949),(319,12617883819),(321,515044717463179285298995609736),(324,130302598029450),(325,111526358554691710335696904),(327,3288653839),(332,788223404620783751),(344,1117021915305418967),(346,1121528812930728141),(358,131953275027600),(359,6789194545579405934697),(365,1360165705768886310),(367,282280554095039643588122443794),(368,11289920815357093109778),(374,837769598330101906),(375,1089971177462849682),(377,129206375112879),(381,7626485626920758319577906935300162),(383,102816753819818),(388,4464359791308229099552),(392,103916399624367),(399,1116994966062047287),(412,13097638680886774136866),(415,136351858475160),(416,1441182670238515217),(432,75264561549110013779951804),(433,74962367019219700424507592),(435,133053121257526),(443,963870386419859479),(453,14499591248083033849922),(464,129207783759947),(465,123708548259985),(466,12027736546106405347334),(467,12027736550504451858438),(469,113643491678320666228826199),(476,569517707961641409315949715604),(481,4464630027627306311705),(482,270246216292605977),(490,7416487435122425118868),(494,132506923507913),(497,70125667467947568205463687),(501,1486246156249423882),(503,614091105937177056825759629519),(505,128656954998923),(508,945858186933665938),(510,130305953980587),(517,136905037275306),(518,124523344331401877609070604),(521,111611974221965),(523,968361341193633816),(536,13245271208861257801798),(538,3579060206902842753046),(543,8634103132983286120481),(546,2028478670243140771177216585777168),(548,133056611983481),(549,74962293182703809349656776),(550,1026937277300465809),(551,270241818313220113),(552,9187568552324036239438),(553,1067478470241165512),(558,1026944424327389329),(559,1085492868750647441),(562,1396146123604959254),(564,594276508710496062912792690845),(565,56523849616824346274431007),(567,1080987069898670224),(568,1008923428546789520),(569,133056612278461),(571,19109680895795185690677187267669344262),(572,1271282688770091462077457424766480533688680471),(573,73148867591322213893497014),(574,1522279351851835410),(577,73752444949302858809950342),(578,968389930576674995),(587,113652751966364216383176756),(594,55616823422433217888854151),(596,93469629595694),(603,128657289838698),(615,12618009843414642122777),(621,8597218666330316988586),(622,56523849616806753081745422),(624,1121521666105204940),(625,1026940026482163865),(630,18438295717155610491609110),(632,133056612196541),(634,129207180583113),(635,34156139337730741036646417),(638,3813882065300745560857892824355396323750723615),(640,1117015867454570648),(642,819754099772031030),(647,30226576963107594317611036),(649,3247018815224130306079),(650,289712427268365146958739079202),(659,14362820694),(661,1085495067505189009),(663,15705358563),(664,1859799),(665,9150675057029187633305),(666,136355885244595),(670,15772459210),(671,16175112400),(681,133056142409930),(682,954865937420615829),(683,130307833077937),(686,102266796138550),(690,1026944423991435417),(692,9003092100539127349455),(695,963873136809541655),(696,297137347494756763937762803746),(697,2434166482744992868098160277864488),(698,2951834876848168493073),(701,75264266374176638787461273),(704,1117024664621465800),(705,1080992019110232232),(706,74962293209726508034818248),(707,571996610170284746407102693518),(709,931005871429744064899861381174),(713,1085492869622636697),(722,32947139713123221101887532),(724,73451099032711775179645135),(731,1080994218401956012),(733,86744892178375571109511200),(738,1089973926376087722),(741,8965937322789081505846),(742,124528251687765581851000857),(746,15054083459546891345990),(748,130568453148416927244681254),(751,93696068076206599713513494),(752,13208386727914704101446),(755,1103515515208163498),(767,1675403390463148084),(773,36573253062143463014006815),(774,1117027414004367540),(788,206716307021912),(793,4464548962834013487135),(795,824246703410585742),(800,213862662881338),(803,6715128301021855014966),(807,14351864145614343323654),(808,8486466158039661658246),(809,14315123789751604543522),(810,1085496718115086543),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,34156139337725794039750688),(816,3514655),(817,3547451),(818,1860017436120989718),(820,1080987063387693087),(822,3481873),(823,8892393622245163237532),(826,136905372664015),(827,3449113),(828,3514649),(829,3547417),(830,3416349),(831,1950102072515100703),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,1085463728806281351),(838,14794739135668052885538),(839,217710953578554),(840,219909976834106),(841,2066247026330824859665),(842,3186983),(844,968387733096882311),(845,3186987),(846,123709018054809),(849,3481903),(851,1116978477548183583),(852,3186995),(854,968370137890807943),(855,35365286459710967164330002),(856,936862532081139847),(857,9187564045425471930568),(860,3547447),(861,13872496542762075086873),(862,133056611983543),(863,80273610948675),(869,108211921663782136115421254),(870,16309199036),(871,1026919682966642856),(872,222109000089658),(873,132506923581645),(874,14942313105852063088706),(875,15052993570294320398402),(876,3187015),(877,86447125146319662665621518),(878,3318087),(880,3187019),(881,3318091),(883,224308023345210),(884,3579082725447983947798),(886,184170345390094),(890,1026944424662892697),(891,3187027),(892,3219795),(893,3318099),(895,123708950970513),(898,3514711),(900,128657223270486),(901,100957481266335730660638790),(902,711649014735487006),(906,3023201),(907,3219829),(909,3252579),(910,1035908187906162790),(913,3023207),(914,3449191),(915,31435871654542306642878486),(918,123157785436256),(919,2271889873848535144671761798807592),(920,15704998003),(921,1085481323139948679),(922,1117025214175510701),(923,1085494515534741673),(924,1089951383434608754),(926,100949475365906288218857546),(927,34155991682695765881520145),(928,1080944184179867760),(932,702641815480746012),(935,1116972981198831736),(937,886420685468344603951529517154),(938,1053922586415644778),(942,4316799350066922192914),(943,133056746512523),(944,436897547668414481),(945,819742553893027894),(946,122408203798455938494070850),(947,544983385815375897),(948,500915750973232424705161973518060919259202),(949,1089985472926007438),(950,133605831123131),(954,1026919683100868776),(955,34155991763778153507848224),(971,684627416971264024),(972,1945617168411000880),(977,103375628089502813068115986),(986,1441184320109936669),(987,130870020268305410135810080),(992,133056410042454),(1001,8929070911221921120426),(1002,1540213),(1012,128655343992862),(1016,136351656902713),(1017,34155991763778151293124625),(1019,819735405792378934),(1021,837749804301860922),(1022,133056611983385),(1024,927821796849270862),(1025,122105197404644304371384354),(1026,8633923006042299809964),(1028,1008886590141939808),(1030,238048294338592),(1032,1445717610041311280),(1034,4169450593402606714912),(1036,2914918868503589281806),(1038,4464634531228745654297),(1040,1445699466153213966),(1042,247724370334834713),(1043,8929264525865199591447),(1044,1094503917571096746),(1045,116012369887374),(1046,819740897712545809),(1047,1053960524600557772),(1048,129206576603278),(1049,34156139369260888915304480),(1051,26297162157928485549760526),(1055,270242368069033998),(1066,4169319978016350322705),(1069,72846193157825370428661928),(1071,963853886832238615),(1087,596756014607177867081553363110),(1094,2914851302415557459999),(1095,132506923434153),(1097,4169229898877044514830),(1102,125909115060257),(1110,16242262245),(1112,1080980472493310064),(1117,128658297012326),(1128,95667176218673),(1129,12322934001327489499206),(1130,8929196971874681757775),(1131,113813011112078),(1132,111227595520068409375907920),(1133,8670811988390866698375),(1134,3383655),(1135,3383583),(1136,2629919),(1137,32989040074777),(1138,16174653597),(1139,31435871654537908059422734),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,3088695),(1143,9150666047626010296409),(1144,1058459725644046478),(1145,3547457),(1147,2941215),(1148,252227969559552014),(1149,1103515515208163530),(1150,3449209),(1151,3088705),(1152,36574286196931569406828576),(1153,34156139261164601313984526),(1154,36574286196933771584536624),(1155,3383599),(1156,36574286124867380446691360),(1157,299615645461932312132019552281),(1158,36574286124865180886564896),(1160,13872496542763753201752),(1161,2892063),(1162,132506923434160),(1163,55497419007051623021921723318199173186),(1164,36573843430029008950460454),(1165,8855148803293056737310),(1166,968336594128019479),(1167,4464634531776756580384),(1168,3481959),(1169,132506923581647),(1170,15772303567),(1171,16309215434),(1172,8412692695292820635790),(1173,3023183),(1174,124806650757288),(1175,269902968788123804504984715298),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,4464634540573118103584),(1179,3023151),(1180,1441214006924009504),(1181,14206428078128464511811598),(1182,14905419600110645796898),(1183,1080949679992578107),(1184,932333094467477639),(1185,123155906691105),(1186,1094477525801844870),(1187,1013423728900579470),(1188,1013406134097330321),(1189,1396182408629731366),(1190,299615645646426784365235789894),(1191,1771099123350495289358),(1192,16375980203),(1193,132506923630800),(1194,911196410293036462894704099358),(1195,132506923581642),(1196,2213825479221526577166),(1197,29319698144469983294652438),(1198,129206509445262),(1199,7969714099905478328377),(1200,6752269527285920596103),(1201,3514721),(1202,2892097),(1203,3481935),(1204,3514703),(1205,255041945181199821217651351566),(1206,3449143),(1207,3579082724898228133905),(1208,123155906756641),(1209,10537189434),(1210,8966171587495073554639),(1211,1026944423991443609),(1212,1121521666641600657),(1213,1026944424327389391),(1214,3383607),(1215,4464634531777025081376),(1216,11843201539279130247199),(1217,2029358041783033077782),(1218,2810167),(1219,195611453197918226425913270294),(1220,229),(1221,1013429227398774944),(1222,3449175),(1223,2810143),(1224,3247018808627060539423),(1225,3383639),(1226,3088727),(1227,10588822942266880737311),(1228,72846451628440475592655017),(1229,1292563332980850710),(1230,1026944424595849423),(1231,3547439),(1232,8892357587952331227312),(1233,23879015370789649801011222),(1234,9150593984536427307062),(1235,2892119),(1236,65289410679054060817121415),(1237,3579082729847909646368),(1238,8486213898727913283599),(1239,14315123807345938333762),(1240,1876156),(1241,1058448728581857446),(1242,1062978718233223343),(1244,2213825487468333629454),(1245,1116980128024412280),(1246,3383631),(1247,29319698112943136232964110),(1248,34155733468823776454246414),(1249,1080987069696835665),(1250,26599578080260235488075790),(1251,2941271),(1252,1062978719843836079),(1253,14094557323),(1254,1040432130981970062),(1255,1035930179346415677),(1256,1089973374874959933),(1257,13208413754460270542886),(1258,2066251526631850164238),(1260,842269899086766219),(1261,14508844000472858901004302),(1262,9150670557827942449320),(1264,3481969),(1265,20106601897586841678289148997976522786),(1266,136355885244596),(1267,129206173802669),(1268,1080987070167130256),(1269,1040445877024571527),(1270,4169450606595873783822),(1271,136351858475181),(1272,1035929631336022183),(1274,1026938926702100680),(1275,103366643761203),(1276,968387732895285383),(1277,2951834874649145237521),(1278,113808983597127),(1279,7651246166),(1280,12322933991431280402446),(1281,16624574905800796888285198),(1282,15101198425),(1283,129207784546474),(1284,12617969311017995788313),(1285,6862832853051513225232),(1286,13872496542762679066649),(1287,133055269781590),(1289,16711041110),(1290,8053997654),(1291,7651115062),(1292,2213825487468602064910),(1293,123155973718112),(1294,36573843362457421347078166),(1295,1085495068646301872),(1296,932341340871843987),(1297,8486322025257252348046),(1298,136349642858551),(1299,4543715360910757142967413239840904),(1300,1085492868750647503),(1301,113257751429198),(1302,13208332681418425950255),(1303,16242229475),(1304,932345738918355079),(1305,1998957),(1306,129207784300683),(1307,15772434571),(1308,126458200187019),(1309,129206509420686),(1310,72846488503903778604712080),(1311,1445722004530806822),(1313,11806461172968749006865),(1314,13872496541113814548536),(1315,132506923581610),(1316,1508768004556062768),(1317,1933429),(1318,932356185352691847),(1319,1998909),(1320,15772434637),(1321,16376537323),(1322,2040035),(1323,1859767),(1324,1121528809910419486),(1326,1117027414004408500),(1327,34154183771167204275593238),(1329,958573),(1330,1933493),(1331,132506252337312),(1332,103915594293390),(1334,96218677321870),(1335,74962293182703809685225672),(1336,936862535235526801),(1338,8855486620551492485288),(1339,927828394858102817),(1340,1103514963975757970),(1341,1085481323139809415),(1342,134156526633164),(1343,788222854663643278),(1344,1540205),(1345,892989),(1346,71635164107590728847581198),(1347,1855617744771940408),(1349,132506252411087),(1350,134704738697353),(1351,131953073455153),(1352,131951059410991),(1353,1661876646850478150),(1354,1040449725315760270),(1355,1080963428250878096),(1356,67128042176668045927097068318628167694),(1357,1026944424662982860),(1358,851282596235452572),(1359,1121521666642092236),(1360,13872496542762007986201),(1362,299608087941376600196673413145),(1363,1058442130840871051),(1364,1085492869623087313),(1365,15101141152),(1366,15839469781),(1367,10551929453568162258958),(1368,12987016787981636993041),(1369,29319698112943136233275424),(1370,129206576603334),(1371,12986944727638752886809),(1372,6715263390866586460175),(1373,3579060207452397428761),(1374,3247018815222586794006),(1375,851278746468188298),(1377,128656954998988),(1378,16926990841650492131688462),(1379,4464580488581496438809),(1381,1544788004408262688),(1382,29319698144468883111936022),(1384,3579064711049474465814),(1385,3579064711049474465806),(1386,87971601694743),(1387,13960339595),(1388,15772115117),(1390,3209985700644520198175),(1391,2066283061724913590294),(1392,13577312604388730871887),(1393,133055269994698),(1394,12987052816778052313120),(1395,15772000413),(1397,1040428282691068039),(1398,16376537293),(1399,1292595222710714416),(1400,65288746528717261354746001),(1401,16175161461),(1402,133056679297229),(1403,12987052816778589241376),(1404,15906521293),(1405,1288077325875019807),(1406,114363102478471),(1407,1657386792527921199),(1408,34156139369260888311283782),(1409,130307229155533),(1410,132506923475155),(1412,289712427268365160154757873716),(1413,13208413754460270772294),(1414,16712098028),(1415,15772303565),(1416,1080977165501472815),(1418,36574286156395326617550880),(1419,72846451628415734097707150),(1421,11437373169657520209951),(1422,74962293205221808694468777),(1423,4464580488581496635424),(1424,16309387477),(1425,1657439569421598768),(1426,8670879544034477555811),(1427,1288072926284996625),(1428,11806425144171730042905),(1429,123708816728209),(1431,1445722007819452472),(1432,36574175471422334782791712),(1433,72846488431799447536992288),(1434,11843318655411645177888),(1435,2951834876848168493070),(1436,4169319985712998899729),(1437,157239759601695),(1438,125359426314385),(1439,1999021),(1440,9039967512156099248160),(1441,136355684163789),(1442,4169432579003828797472),(1444,73148683074331435402330226),(1445,34156139369251542462447686),(1446,1103511113872875695),(1447,96768768688274),(1448,1085496718115152076),(1449,1292599619414851616),(1450,1855549572836163616),(1451,1544801198547599392),(1453,1085492869623087264),(1454,968361891486376071),(1455,932356186829086859),(1456,8486322025257252274310),(1457,1482931),(1458,36573253062157756732276758),(1459,36574249190844083843883033),(1461,1121521666105114777),(1462,129206508961863),(1464,1121526064889823432),(1465,680011),(1466,16175161525),(1467,136355684122836),(1468,131953879081072),(1469,53199119357155448965939336),(1470,326709291889925475489977531412964343808030),(1471,194067560792096),(1472,136355684122841),(1473,1441218407722090521),(1474,896312544523829383),(1475,132506990485680),(1476,175933739171872),(1477,12618036865563303231567),(1478,8296332496021207130562548075782162),(1479,103375628089503363965288518),(1480,1654931),(1481,1860102650487038022),(1482,14352192925980401221638),(1484,1085492869623111840),(1485,108207753244613107694452806),(1488,1117015867454570701),(1489,936862535235526815),(1490,74962403921718345767469234),(1491,8670996659617572446408),(1492,1504313881341321230),(1493,16376094901),(1494,16711639221),(1496,8929278091650200617164),(1497,132503769030773),(1498,129207180632271),(1499,133055269953741),(1501,36574175471422335722389542),(1502,851282596570955932),(1503,134705946730703),(1504,1450157),(1505,1360130521329647633),(1506,846849518089030855946956030024),(1507,1099007516862963899),(1508,9150675060877680083144),(1510,7637771781922016583734),(1511,9150670557277784318166),(1512,1040428282691272873),(1513,103366643761299),(1514,222109201236019),(1515,15089945614031377539106),(1516,1012731670370424786612371341344),(1517,1103514961828012178),(1518,128457039213589584102948912),(1520,1117019163707097185),(1521,8265082710607321956496),(1522,67707778714526292569571424),(1523,3367548648892260790728930442054176270729756678),(1524,788210208669253766),(1526,1441184319573041169),(1527,85772108693537),(1528,129207784562858),(1529,129206173147179),(1530,11031603344631304355874),(1533,8486511180284925698087),(1534,1040445877024710791),(1535,450653699798704530229022687263),(1536,510087517066008461280727744544),(1537,711647911263723535),(1538,927828394320977935),(1539,12322888959833724805134),(1540,13577312602188029493265),(1541,34155733468823776722681870),(1543,12617969311018801094687),(1545,34155954681116278529400854),(1547,1085496717980688557),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1550,827016490278240978391219650574),(1551,1116995522596487288),(1552,1089970077414260850),(1553,837768498281513018),(1554,788217906391597191),(1555,788217906391621767),(1557,846779546095444138),(1558,810742502202261534),(1559,62568515887658852229988495),(1560,1058448729185902765),(1561,1080977166776803345),(1562,101716571013289),(1563,87421443252359),(1565,6862977020473640075402),(1566,1117025214175502509),(1567,129207784399021),(1568,129207784300717),(1569,1013397337601654926),(1570,1445699466153246734),(1571,132506923630768),(1572,12986944725439192760337),(1573,7600878270131204579382),(1574,8486321976872633163830),(1575,102816485359786),(1576,1058470170803527855),(1577,1040445325188653191),(1578,792729753027223687),(1579,1441218405239021600),(1580,96768768532615),(1581,8892141388779454971934),(1582,932325396946477086),(1583,12987016787981905813536),(1584,1116992773615460380),(1585,13577348635934797389872),(1586,13577348635934797389871),(1587,8892141388778314014750),(1588,1657386790648520752),(1589,13578244852258764619808),(1590,133053390503966),(1593,133056611729438),(1594,134156593750204),(1595,16376045725),(1596,9150548933144977547322),(1597,1085492869623120084),(1598,83568655515672),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,1117015863091470423),(1602,1117015867252736089),(1603,5829855740962542395422),(1604,1080981022584717456),(1605,11208482950),(1606,842260550486073377),(1607,8634085150470546735193),(1608,15101263953),(1609,127004197142558),(1610,128104850071694),(1612,8855364996965891448886),(1614,8412728725739174199456),(1615,7600878300365559554063),(1616,12987016787981637378080),(1618,16711852220),(1620,102265185861767),(1622,130305752514731),(1624,108202698242195238399959087),(1625,5350195369497797992497),(1626,8855450582408893153424),(1628,1026944420635943057),(1629,8892389113697733558444),(1631,9150675058121249792105),(1632,6899870507521614692486),(1633,1116991675178483832),(1634,8671005660219421343883),(1635,1058449279075877039),(1637,16174776493),(1638,8412557571359201657000),(1639,1026919682631073959),(1640,8929151952371149840465),(1641,616567892894588976283856076968),(1642,9150548930945954291766),(1643,13872496542763753201720),(1645,8670811983992216232071),(1646,1094478076094898346),(1648,12618036865013211848726),(1650,122407429003676895716900930),(1651,13208413754460270772262),(1652,102816149790890),(1653,8486430102296889712670),(1654,4464580488031405129753),(1655,8375664084311025746090),(1656,1053941280395296874),(1658,927840490828922958),(1659,8486430115490425069607),(1660,1008905284121591904),(1663,963870386016215063),(1664,9150620988537844391975),(1666,12322780866295170981919),(1667,100949106358957323512569887),(1668,11437373169657520111647),(1669,188022327369750),(1671,1441214007192444960),(1673,8265069139324829949967),(1674,23878056036510077672480790),(1675,133055940870240),(1676,252227419736555537),(1677,9150688561780017922200),(1678,792729753027199111),(1681,129205167022126),(1682,96768164479022),(1684,747805852612901954708832616486),(1686,96768432947246),(1688,1058460275534323857),(1689,1441218403963764753),(1690,129206576603151),(1693,3210102802479893889038),(1694,9150675054829426393177),(1695,15772278931),(1696,12323339334091253866510),(1697,8892357580805170086023),(1698,932345739992227975),(1699,129206576603271),(1700,1950089428668399654),(1702,1085496716705767594),(1703,129758144340138),(1704,132506923409578),(1705,1441182120080048145),(1706,1094506666551582924),(1708,1657386792259280913),(1709,1035951623716331725),(1710,108202661326189092844003375),(1712,932341341542989959),(1713,12987052816778924843040),(1715,1085496718316142761),(1716,3210003715043029680153),(1718,1445758842062897200),(1719,842269349196734606),(1720,1693488165703065656),(1722,10551893420373096783894),(1725,75263602025642968384438417),(1726,8892357563211104788625),(1727,1067432284041068560),(1728,133056612122702),(1729,1116995521724072056),(1732,2914855805465093472273),(1733,1116992772810154000),(1734,129758144053387),(1736,1657386792527724561),(1737,86871888371745),(1738,1089999762483134598),(1739,1085496718316085393),(1740,133056612319334),(1741,134702188167317),(1742,123314123386407213708361757),(1743,1441182670641168413),(1745,29319661111355401872654367),(1746,113262248116302),(1747,133054732910670),(1749,85771571437601),(1751,68623707732133345900019043124610875426),(1752,13872496536165609562167),(1753,13208332681419566997542),(1754,1117005969499996217),(1756,12322861933837510909966),(1758,1008919576698273825),(1759,1396214294466838550),(1760,1053944579467083944),(1761,16242262202),(1762,133056612188246),(1763,128656686399566),(1764,931005871798895159290219675704),(1765,136355146842232),(1766,128655344189494),(1767,7600896314764337471503),(1768,1288082821822521366),(1770,1058457524204880006),(1771,86871619936289),(1772,8855473044873370263623),(1773,9150512885652569923662),(1776,131953878499435),(1777,131957100331120),(1778,1040449725315760209),(1779,8929151952371149709393),(1780,1058448728514699406),(1781,8486430081957669707854),(1782,8670987639219748421766),(1783,8855328947281171587153),(1785,824246703410520199),(1786,1067478468093370536),(1789,614091408353130926415728246928),(1790,102264246001680),(1791,133053390389264),(1792,1090000316533719118),(1793,102264782872600),(1794,133053390454808),(1795,128655343943704),(1796,9150512868060786516039),(1797,73148424815411904158269600),(1798,1085492869622661273),(1799,100949475365900790123339790),(1800,188030850195478),(1801,8634040080387332194393),(1802,842273747645841542),(1803,6789226075724599992455),(1804,8265105217604838694970),(1805,8486466127797655748697),(1806,1089982169760186482),(1807,1089973376486047912),(1808,126456320385126),(1809,133056343523430),(1810,129206509420559),(1811,131953878524016),(1812,133057014612080),(1813,9150666047630171045977),(1814,136351925076083),(1815,136355683713144),(1816,9150593984536695742522),(1817,9150639020532969963609),(1818,128657893621819),(1819,128657894359136),(1820,1035914782559707169),(1821,100949475365906288218857486),(1822,36574175471422334178689049),(1823,39881505204134218898388170430679998496),(1824,5608467799828595679289),(1825,1360149213027319846),(1826,6457076578413041164321),(1827,1085496717980680366),(1828,837753100084658209),(1829,1085468127255675049),(1830,788217356233130129),(1831,73748644397550585684287520),(1832,255044967790932805512935850016),(1833,133056611680280),(1835,8892389113697934983342),(1836,8670987641971212140682),(1837,5829828728713110102049),(1838,113262180851790),(1839,72846193301955953479254185),(1840,8892357582454706020559),(1841,8633913994992606593158),(1842,123155504037921),(1845,6973693518111768363158),(1846,73148682988747097684164743),(1847,16375881885),(1848,4868169539872460803255098067386398),(1850,16376488141),(1851,7637740263871517638790),(1852,133056813514957),(1853,4169216388078565064718),(1854,115462547013771),(1855,8929251076100085965009),(1856,8744265641680712368160),(1857,1058471271858905303),(1858,4169432579003828666385),(1860,968370137823649937),(1861,133606367994062),(1862,7600743172038122463310),(1863,837755302798901281),(1864,1950091078002802717),(1865,111230030769542853118722102),(1866,6530656366031047950368),(1867,69520134529876093897367686),(1868,202863922315312),(1869,136905506824397),(1871,1058472919917772935),(1872,129758144512187),(1873,86871888756769),(1874,1053965465220816927),(1875,1008919575892967457),(1876,86871888822305),(1878,927828394321231905),(1879,123155906789409),(1880,1085463728604979342),(1881,2066283055127843823638),(1882,132506923376816),(1883,8855364983771751915550),(1885,1441214007192518703),(1886,2176968019871126495254),(1887,11807033199947459985440),(1891,8892168412026620747834),(1893,86441110935733452277014553),(1894,1080987066341130273),(1895,8855473083357954695207),(1896,8855473083353726836775),(1897,4169432578454072852497),(1898,34155069241896093693952017),(1899,195611453197918226425913270297),(1900,1072108970797892674968132771862),(1901,1117015863494377505),(1902,1008906382692761633),(1903,594266230811594686652995780640),(1904,16175161532),(1906,202862043062286),(1907,96768432914478),(1909,72846340893923491622494343),(1910,8486322025807343861928),(1911,10551893412126692392977),(1912,716156463458951214),(1915,17833426870879088896253966),(1917,4543695553870128572376666044727432),(1918,12322785372643577421855),(1921,6936484722456907874336),(1922,8929156473015153606672),(1924,238046415151118),(1925,227051298873358),(1926,1085462078800461854),(1927,29319698112930490037305361),(1928,16241279009),(1930,1058448728111824942),(1933,1080963428250910864),(1934,86446092128651537480417311),(1935,1026944424326987921),(1936,1026944424326979729),(1937,10551929466763308425241),(1938,123709554925713),(1939,123709554942097),(1940,1058448727910498350),(1941,16711622837),(1942,1860030078961049617),(1943,123709554942109),(1944,132507057668302),(1945,7747992842361058353166),(1947,7747988333813628657678),(1948,1504313881274138638),(1949,1121528813467664565),(1950,157236001497113),(1951,1288072927291629590),(1959,72846377854976078946623658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564976 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ec09e815f0399 0x21454c465d8676 0x2edc63986d51b02 0x22ac1cb815f07fe) (w 0x21241aa8871101e 0x371426384cb0202 0x155432e80f91142 0x112446384f10af6)) (q (w 0x131421f824308e6 0x1af43fe87ab00ca 0xdac1b2836919e2 0x22b46e1801f0c76) (w 0x11341f18d948487 0x2ec40b081cd07ee 0x12c06c815f15c6 0x1974121838d0afe))) (q (q (w 0xcec278857b0aaa 0x13142398449118e 0x33c43fe87ab00ca 0x370c1b5836506d2) (w 0x196456801f0c76 0x18ec7298e1316cd 0x370c0af8c73003e 0xcd470b42439b8a)) (q (w 0x188430a88c70486 0x1d540f78805042a 0x370c032816302c2 0xc8219dc01f0c76) (w 0xcde08f8213066e 0xd4c19b8df50c95 0xcde0b181610eaa 0xf8e3108243118d)))) (q (q (q (w 0x19419d83370c2a 0x22b46e1801f0c76 0x4d40b4837a866f 0x231a21fcab70677) (w 0x18ec1f144498c2a 0x7321f1c615003e 0x297409f813d007a 0xc8c30a86491b36)) (q (w 0x47c19b82e300ca 0x11ce6e1815507c6 0x10b43c5803d0189 0x147415280ad00e2) (w 0x1a04388837f02fa 0x1f5431640ad8d8a 0x2b42aac8fd09e3 0x18ec463864b0512))) (q (q (w 0x18540028065003e 0x7c31d88a108e6 0x5e46e1815507c6 0x11ce15d8904815b) (w 0x2a2c30f88c31b32 0x2974463878b1586 0x39e42d185f90a6a 0x192c3248361167a)) (q (w 0x7c31d88ad015a 0x370c19b82e300ca 0x1d477240ad87c6 0x3664615810111b2) (w 0x2b0c545861f1186 0x231c3c5842d0aae 0x2cf4581851f0a6a 0x22b4325864906c2))))) (q (q (q (q (w 0xf8c032801f0c76 0x131419b8dc306a2 0x133422443e3815a 0x18ec05683e31142) (w 0x31cc3108dc5003e 0x1d52056cdc302be 0xcdc17380ad02c6 0x2b600f863b1b86)) (q (w 0x31cc0c981550f91 0x18ec6e180ad02be 0x39fc70540ad803e 0xb9e29085230946) (w 0x394c3f88aa5118d 0x131427484e7066f 0x1f240c980ad1092 0x31cc00f863b02aa))) (q (q (w 0x20ba1f1cdc302be 0x2b0a224c45d08ae 0x11ea251c4c30766 0x484251847f18f6) (w 0x2c0c28f84490392 0x5540af80ad07c6 0x192c0b081630eaa 0x19432482e71b86)) (q (w 0xb9e456801f0c76 0x1e2c54582bb1185 0x1b0459e86f506fe 0x2b0c46f82430656) (w 0x29e473c8afb118e 0x22b41738dc506c2 0x64c0b080ad1092 0x7c31d81550f92)))) (q (q (q (w 0x370c325815f18e6 0x370a121c0650c92 0xca421f42e788f6 0xb9c2288e53191e) (w 0x106433b86c10e1e 0x2b0c463868111be 0x39e4319810f15f6 0x2b44248dc514f2)) (q (w 0x5543e4819302c2 0x370c325815f18e6 0x90c45080650c92 0x19d2173c01f0c76) (w 0x3984261436189c2 0x1eac2b081210ba6 0x21244568a0d0c56 0xecc00f863b015a))) (q (q (w 0x1c441584c287c7 0x10fe0bd817d01f2 0x23f43608b8907c5 0x64c21f868111be) (w 0x57c63981550f92 0x228403286490bf2 0x58c3aa83b30486 0xcac1738dc302c2)) (q (w 0x7c31d80ad1092 0x2d4c0c78e5287c7 0xcac1f184c509c6 0x21244568361118e) (w 0x5543e48193015a 0x57c639801f0c76 0xcda1b0c2e71b86 0x22b426284eb09c6)))))) (q (q (q (q (q (w 0x1f240c980ad1092 0x31cc00f863b02aa 0xcde1738dc302be 0xc2c3d581211351) (w 0x17e4463860d141a 0x1eac07c89a887c7 0x1d6c343818f02f6 0x184c30683e30616)) (q (w 0x3cc423f8397066e 0x2b442488ad06c2 0x64c0b081630eaa 0x192c0af8c730f92) (w 0x554032864901b6 0x18ec12188a11b86 0x2b423d82e7003e 0xc2e6e180650c96))) (q (q (w 0x31c062803d0395 0xaec5778b26818f 0x3c0c19584b6866f 0x1e2c04880c7054a) (w 0x1a646c08439066e 0x10542d888c3100a 0x2284173830b0b6a 0x168c1448bdb0486)) (q (w 0x2124032864b0c92 0x5840b18755015a 0x18ec0aa87c90326 0x370c0af8c73003e) (w 0x1960498a7a803f 0x38c2056cb7d0fc1 0x6f429042439c6a 0x149c266824285cf)))) (q (q (q (w 0x66455e42438c4a 0x3784089430b81fe 0x6843964113855a 0x18fc3c543619d4a) (w 0x24e408043e38ef6 0x12bc7848706887f 0x11462d98de28893 0x1c2471b824312b5)) (q (w 0x128e30d801e88f7 0x180c24084df1749 0x279432244b7803e 0x262c1cb841514ca) (w 0x26242908aab096e 0x12dc74d8a9e896f 0x12de00f85211312 0x2e92275c60f003d))) (q (q (w 0x7c30184810c32 0x155e0d983e28a6b 0x262453e857b88be 0x364703460d882a) (w 0x6340a589ef0362 0x19ce1b087e88cbb 0x18142bd85b70cba 0xe5c1eb83db0c1a)) (q (w 0x262471b801f082a 0x117c08981008af7 0xa9425880f91c9a 0x264c561837908ea) (w 0x1d6c3a8844d11e6 0x6cc3168e0707c6 0xd843f4832b0362 0xf6430c8015099a))))) (q (q (q (q (w 0x38dc6e6801f072e 0x17e432583551312 0x12419e41138c8a 0x12c407c813b027a) (w 0xcac31687511326 0x2074703814b01ee 0x6343398dcb1b9a 0x155c6e58e37099a)) (q (w 0x2e4400a84ff08ea 0xe3420789270a12 0x299432285f90226 0x372c71b801f0af6) (w 0x12dc25184eb0a6a 0x18fc3e44049831a 0x52c3f441138f76 0x6ac089851106c2))) (q (q (w 0x4f42918e36827b 0x3aba024c18d0092 0x2cf4751413d82be 0x4f44c4815f1d52) (w 0x3552024c04902aa 0x272c1f9413d8726 0xfce4e58e7c86c3 0x1a4a0a1c1990285)) (q (w 0x14fc2c24557833a 0xfbe22a83ee8a7f 0x26620cfc19f12dd 0xe5458e457b83da) (w 0x16160c98ef6872b 0x5c213ac53704e9 0x13ec05941718382 0x8360ce820c8167)))) (q (q (q (w 0x11da241c30f0905 0xe3c2344477870a 0xcde21e833688d3 0x37a19dc1a30675) (w 0x68431940df8342 0x5e03c80168c1b 0x18ce22b8097084d 0x2f8232ec25f053d)) (q (w 0x67476a46738c4a 0xac627382b08ceb 0xcda234c39308d1 0x6a400b4337833a) (w 0x6a630c8014802f 0x7a33bc0850201 0x1dc41b46938c2e 0x33c3574699873e))) (q (q (w 0x4d418c82f70936 0x134c081832d0d76 0x1d4438386b90cf6 0x185c44f469f9326) (w 0x4fc26284f08d5f 0x52c08c800701ee 0x1af60a5837089e3 0xdfc36288fd09e2)) (q (w 0x7a46e582a50476 0x1af60f486bc89e3 0x1b246e389631891 0xf8c01b8a430146) (w 0x2e8427f805507a2 0x372c08c85231c6e 0x8d4613810103d2 0x13fa02ac4c5094a))))))) (q (q (q (q (q (q (w 0x4ec02a84b707ae 0x4642518dcd0092 0x2840cb40558a6a 0x290c2aa86c48277) (w 0x90c1f1813b0202 0x3dc02a81bd0376 0x99c27886bd0296 0x1c002804903d2)) (q (w 0x37346e5832b0a6a 0x2ac422840558946 0x1b245d0896300da 0xf8c07b8a43027e) (w 0x6ec0da8e370486 0x4640038005037a 0x3da036c28d1b96 0x1b409c813b8296))) (q (q (w 0x18b2036c119000e 0x23f426281979496 0xdec07b86c5027e 0x8d61aa836f050e) (w 0x30f41cf8bbb1bc5 0x7dc10c8dc71176 0xf541eb80371746 0x3dc121813f09fe)) (q (w 0x12ac050814b1886 0xa1e6e58119000e 0x13141668bb30c59 0x4ec09c813f0376) (w 0xa941bf86c511fa 0x8d4143810100da 0x12402a833d1b82 0x14d408c80070956)))) (q (q (q (w 0x57c6e68dcb0656 0x23f40cb40558946 0xb9c121406d8d8a 0x95c6f14139898a) (w 0x290c1bf81010576 0x7c41cb85b500da 0xf402183e31b82 0x12402a8027008a)) (q (w 0x37341958535000e 0x57c6e581390946 0x1b41bd40558956 0x7c302864d06aa) (w 0x4ee0de852280db 0x393c45d8bfd1b8d 0xb445a741979662 0x38dc0cb81011c9a))) (q (q (w 0x378c03684150276 0x1c024839715da 0x128c6e6832b0232 0x7c30281f303d6) (w 0x1b600281ef04ce 0xe7c0cbc6171175 0x12ac09c8b57095e 0x16dc3998dc7003e)) (q (w 0x19120f7c38d03de 0x1b40f7801f0c0a 0x1543028ba508ea 0x372c29a832b0272) (w 0x37342558049003e 0x7c307815f0946 0x1aac6a9868c80ab 0x1d6c42c82e111e6))))) (q (q (q (q (w 0x25fc1ae835f06b6 0x52c2fc81131542 0xc645d281cf01ae 0x25f41f184750636) (w 0x2d5c5aa8f210962 0x12400f85d71312 0x373470383290206 0x38cc29a8dcb0946)) (q (w 0x12ac02a815f09d6 0xcec0a5811280db 0x24243ad88f30cf6 0x4e619481031542) (w 0x1ae41bd83450631 0x12c4383869f11e6 0x4e42fc8ba508ea 0x372c719806d1c6e))) (q (q (w 0x381c081832909d6 0x12400f85d700aa 0x128c0af8dcd0956 0x78442886d480ab) (w 0xbd42028499078e 0x18bc0e78223068a 0xc6428c86290c5a 0x1ae438787510636)) (q (w 0x11ec25887071326 0x9cc26685110956 0x4e65ca865280db 0x1d520f7c7f90ff6) (w 0x7bc31f880f0272 0xaa477883e28273 0x54c08941ef856e 0x8d61ab835d0ff6)))) (q (q (q (w 0x95e455863f10b1 0x23cc1bd806d06fd 0x133419584b10e0e 0x99e31f885080db) (w 0x1264584428790e2 0x146428e83bd080a 0x23f44b184af0c5a 0x1b0436286c91326)) (q (w 0x7bc09c42b7899a 0xadc1bd837f04e6 0xa1c12b801f0bae 0x18bc2a381968273) (w 0x264c47e8317095e 0x1b0436282f712fa 0x4e411a837b12fe 0x40c08481111c0e))) (q (q (w 0x11d4244806d01f2 0x4e6266832b003e 0x564089835b0ff5 0x17e44bf83610296) (w 0x7c2668139174a 0xcac02a84ab0092 0x128c0af8dcd1b96 0x18140ac8e628227)) (q (w 0x4e600f8ba506c2 0x65e0de84b70275 0x381c719810316c9 0x38dc09c8475032e) (w 0x1246e5832b0226 0x57c2518dcd0956 0x15600f860f00aa 0x2422089c4b70a45)))))) (q (q (q (q (q (w 0x134c1854139899a 0x25ec33a8dc6832f 0x131463d851f1bc6 0x381c0e383e316ca) (w 0x38dc0898989032e 0x7c23a848100da 0x1543f4810f0092 0x1b62518dcd0656)) (q (w 0x147c207897b1585 0x150c26282430a12 0x12ac0368ba50c06 0x2bea089c01f0c4a) (w 0x18b43ad81ef8d0e 0x2e942fc8113046b 0x7c312832b00da 0x1543f484ab0092))) (q (q (w 0x372a036c4a31b9a 0x1b600f806d0c1e 0x44e1b483651259 0x20dc3c8807114fd) (w 0x397a121c39f0d32 0x95e2b48aed0586 0x83c1198cc1053d 0x2224085824300e2)) (q (w 0x22e423a84ab04ae 0x230400f84810912 0x19241b483651986 0x12d42158e088487) (w 0x4fc4c6802b0066 0x1ec43408323007e 0x238c57d8eb30e9e 0x8343c881630a0e)))) (q (q (q (w 0x3dc12181010402 0xd541b483651986 0x185c0aa88c10c92 0x43c23a806d0092) (w 0x128c42780550fde 0x131427584810912 0x83600f85e9003e 0x128c3f78513109d)) (q (w 0x83423a80550092 0xdfa106c01f0c1e 0x2b4415d8c8512be 0x229c46581cd0f22) (w 0x28a422683d707b6 0x1fbc45c842d12f6 0x340415589da839b 0x29404981010f22))) (q (q (w 0xeb40e6842900e2 0x22e428483ed072e 0xe3456141cd8fde 0xd3c14c8cc28487) (w 0x192c080879106d2 0x3cdc57c808500ee 0x22241cf8243072e 0x1d3c46f86c1039a)) (q (w 0x58c0b080db15f6 0x180c30b81551182 0x213c5d2810f0c0a 0x83430788b90fde) (w 0x12ac02484a3003e 0x30720e6c06d00aa 0x185c20c80851a1e 0x8340768100841b))))) (q (q (q (q (w 0xf94207835514de 0x185c57c85090c96 0x237c360868312ce 0xa6433b40ed82f6) (w 0x2ce41cf87791e6e 0x212c42385050fee 0xd3c53780ed021e 0x192c1f2840f06d2)) (q (w 0x18941cb8af90a12 0x90c0b081630c2e 0x150c20c80490946 0x12ac5d286030c0a) (w 0x1b400f81cd0c4a 0x25fc50280ac81db 0x103c3258a6f06aa 0x14241c68af907ca))) (q (q (w 0x3b43eb832b1586 0x15402484a30c2e 0x180c2a185f90832 0x73431284ab174a) (w 0xcac3eb40ad803e 0xf2417a827481db 0x1b04315862d06f6 0x73c15382ad11fa)) (q (w 0x275460c868111be 0x43c0428d75130e 0x90e1538274841b 0x12ba12bc10f19c1) (w 0xcee4c9830b8b96 0x9cc29d82fd13c5 0x2144ea820d06f6 0x1b044c381f9039e)))) (q (q (q (w 0x8360878d7511be 0x1c5c1c58537092d 0xffc10682090d2e 0xd5417a89b1072e) (w 0xdec010839f0446 0x342458d84b506fe 0x23f44b6898d0d82 0x43c57d868111be)) (q (w 0x8628984d10992 0x20dc03b8b3d0ef9 0xe04436879f10d6 0x144c26984cd0042) (w 0x11d40e680490bae 0x8600f80ad0902 0x31fc63d8b3d1dbd 0x211425584c5134a))) (q (q (w 0x8345ab84ae841b 0x128c01085cb0c4a 0x11d40e680550092 0x8600f80ad0902) (w 0x12400f8b570615 0x128c0568475039a 0xdfc2568820841b 0x212c15d867500ee)) (q (w 0x147c63d8779085a 0x13144d28c7f167a 0x12ac02484a3041a 0x2b424081cd0c4a) (w 0x8360108391003e 0x2b400f85e914f9 0x1aba185c021071a 0x7bc383433d873e)))))))) (q (q (q (q (q (q (q (w 0x31ec19e8357896a 0x120423a80490616 0x841c8801f015a 0x1334262820d021e) (w 0x1241068513039a 0x1f82010c0ad08ea 0x185c675420d9942 0x10645aa8993095e)) (q (w 0x185c3f3430b88ea 0x10b415d8b450ac6 0x2cf428f87eb0ee6 0x13343ca87e118f6) (w 0x1f9418584c509a6 0x73402a80490042 0x8600f80ad0902 0x3a4c3a28687164d))) (q (q (w 0x13144d2862718f6 0xcac42284190956 0x1122185c6251b16 0x362c18580770b96) (w 0x31a185c32b0c4a 0xb143fb85d10512 0x1c4042810102c6 0x185c423839f0892)) (q (w 0x1204244847508be 0xcec38740c7908a 0x554063884b1942 0x3b41858b3d1082) (w 0x1b423a848100aa 0x1fc4422801f0092 0x8419580ad0c4a 0x2cf44d284a3039a)))) (q (q (q (w 0x12419588450616 0x2b424084750956 0x3b431287f1003e 0x128c02a81cd0042) (w 0x2a2c2d4851e8043 0x31e2a383a4815b 0xb8406380d70969 0x1b743a686a9092e)) (q (w 0x88c0f0865b0ca6 0xdec1bf82f506be 0x4c47e898d0d82 0x20243e1868111be) (w 0x55457d8add1d66 0x2694342810f02c6 0x128c056889b100e 0xd0c25580490bae))) (q (q (w 0x133426280210c4a 0x1b40b081cd09a2 0x185c6f540c7803e 0x1dfc44282bb168a) (w 0x2cf4745842d1552 0x21ec3d08db50a3e 0x134c2668989018e 0x124251801f098a)) (q (w 0x31e01081cd0c4a 0x182a06bc60d0399 0x124251883d1b6a 0x31c01081cd0c4a) (w 0x2e942fc823483c3 0x12400f851308ea 0x31c0e686250956 0x36744798bd88447))))) (q (q (q (q (w 0x4e43ad835d0882 0x4e6316897f121a 0x196c3ad835f1019 0x110436b82fb17ae) (w 0x358c28e84050a16 0x24442fc8568846b 0x158c11a871111fa 0x12400f85d7108e)) (q (w 0x3184198832f0956 0x20ec312806d02aa 0x128c42588430fea 0x31c30b81cd0656) (w 0x113a11ac01f03c2 0x29432d810106be 0x19453d8d9d1b16 0x12045d242e18776))) (q (q (w 0x1894255801f0c06 0x105457e42fb839a 0x8d409c430b8c8a 0x20ec06380491096) (w 0x5543dc88430fea 0x18343fb830b0bf2 0x1b40b08163039a 0x350c0f083ed0946)) (q (w 0xfb40b1860d0fee 0x58417d81cd0946 0xc2e4c4806d03c2 0x2d4c17c833105c1) (w 0x1c646b1817d089e 0x1c405281011e12 0x1fdc0328a7b0ef2 0x26243128a2915ae)))) (q (q (q (w 0xb8642187f51076 0x8d453e85f90271 0x210c3dc82e11096 0x124251883b0fea) (w 0x5540b080c7039a 0xbec185839700da 0x35e06b81e11312 0x4e60e6832b0445)) (q (w 0x14241f686f51e39 0xfb459d84248447 0x12c41cc8cff0dea 0x2d4c1118475095e) (w 0x1fda111c4ab16ae 0x1bd41f6816315fa 0x2b44bd82230fe2 0x35c4c481391082))) (q (q (w 0x7c06381e102c2 0x1b402a80490946 0x31e17d81cd0c4a 0xbdc2a38a3f06f5) (w 0x2e3c2ff8bc506ba 0x1b6437b874b08ea 0x26bc36a850f174a 0x101424c83c70bf2)) (q (w 0x358c28e862f0c5a 0x175c38387190eb6 0x18942558049003e 0x1f8c3ed87d70042) (w 0x128c02a80c701da 0x111a06bc1cd099a 0x2f5c32d86f31aa6 0x142c2028d9d0716)))))) (q (q (q (q (q (w 0x11041b187ea8273 0x147421681390776 0x1f443f286251ac6 0x4e626687e30fb6) (w 0x4242a3875d1295 0x11d41e084b1178a 0x196c5d286df0baa 0x18bc316822b0bf2)) (q (w 0x1c3c388899311fa 0x12ac00f835d0272 0xbec312806d0686 0x843f187d10fae) (w 0xdfc13986b9099a 0x3b406b88f306f6 0x128c02a81cd018e 0x317449440498092))) (q (q (w 0x1bd41cb81c907a2 0x148c30b87e51ab6 0x1f84056897b02c2 0x1f740aa87b30092) (w 0x8417d80c70fca 0x1b402a84ab003e 0x126155816c8043 0x15646b8453084d)) (q (w 0x7c25180210351 0x12745a88ac280db 0x148c4c48b5b08b6 0x35e7248856818f) (w 0x227a09ccb630ee9 0xccc432416d9c72 0x2c05441a98f3a 0x19a43f541cd800e)))) (q (q (q (w 0x3b607687ee83c3 0x232a111c31f1071 0x242a11ac84b0656 0x39c43f742e18666) (w 0xaec3b942f78fce 0x344c3f042fb8fd6 0x22246ed8e3c8617 0xc7e44088850f42)) (q (w 0xcee3f580851109 0x31da02dc32d00b5 0xb0c42d433d8c0a 0xa8e61782a286c3) (w 0x252c195897d16a9 0xdbe240801e86c7 0x1f9a1c5cdd91109 0x38121c8c847021e))) (q (q (w 0x13145b584b30206 0xd9e1b38838874b 0x345c4b388d31c51 0xe945a88a9f0e06) (w 0xf941b38a5514a2 0x7c1fa8da7073e 0x388c30a8613002a 0x7c470f43c18c22)) (q (w 0x2b320f6c1f303da 0x381421c81031c92 0x218454f8b6b1a2e 0x169c1b38a51098a) (w 0x29540f683c10b36 0x184c00a839f003e 0x7c63088e230c2a 0x345c4c9870f1941))))) (q (q (q (q (w 0x23247888a9f074a 0x7c61cf81f10c7a 0x184c00f8bb515c5 0x369a0f9c1ed0782) (w 0x166c2d381f303e2 0x29447118367002a 0x185452a86130782 0x13140f6801f0c22)) (q (w 0x9f4023837083e3 0x167c3258a6500ba 0x7ce00f83f10b5a 0x1eea1d2c153008d) (w 0xe94788863d0356 0xf1e30486488783 0x369c0a883f514e9 0x18440f581f1003e))) (q (q (w 0xf5e2bc86b287ab 0x2f5c38584031029 0x1c7c39086e30e7a 0x26f446e854903ea) (w 0xdf21ffc439073e 0x536360870f029a 0x205c45987cd07fe 0xffe00f858910ea)) (q (w 0x264c46e85e10969 0x381409f80f9029a 0x214442c87bb1576 0xf841ff863d0ff2) (w 0x38a42c184390776 0x15841ea839f07ae 0xd5418683070c72 0x7b400f83c1078e)))) (q (q (q (w 0x182417881eb074a 0x29540f8861506ce 0x184c50786111c46 0x3cac79d8cd2829b) (w 0x1824308814d1a2e 0xdc20a6c1f103d6 0xe5c5b88ca50b5e 0xe940f981ed003e)) (q (w 0x25442ce43bb829a 0x28bc70f85af0c62 0x7c1dd85770afe 0x9f432543bb829a) (w 0x7c0a68e1f0b5e 0x106c6488d168783 0x369c1cf83e50e7a 0x102a1e3c01f07ea))) (q (q (w 0x7c70f85af0782 0x18d432443c1829a 0xf041d281e9177a 0x4fc0c18c6c87ab) (w 0x36406d818d15f6 0x1bc434383a50096 0x7cc1cb8ae3078e 0xf0430a836703da)) (q (w 0x388c31c8607029a 0xf543098a0f0c22 0x12e0f88e290776 0xdc594820f0201) (w 0x5640c181851baa 0xf3c6ff8eef18da 0x147c231818d07b6 0x40c2678d171556))))))) (q (q (q (q (q (q (w 0x1a1c4c6804b1c0a 0x1bc4375839f11e6 0x2b8c1fa83c71b4e 0x181c7118a0f072e) (w 0xf5431c86110c26 0xeec1e0861506ce 0x7c40f6801f1c52 0xb0c65d404b83e6)) (q (w 0x295420586cf04f6 0x12c2d38b71170e 0x7c0f681f3029a 0x211c08187a88097) (w 0x1e0a06ccb8b0962 0x5366d587c3034e 0x250a0f8c43910c1 0xe0c48b420f8582))) (q (q (w 0x343a13dc41b0802 0x183c025436791e6 0xade15b837a8097 0x12bc6078c4b0721) (w 0xeee2578ceb0962 0x10e44408c631111 0x269c5c543c18b82 0x1c8c58543c79942)) (q (w 0xccc3f743d598c6 0x186429343d78f2a 0xdac75443db899a 0xffe3f28b3c87c3) (w 0x115c22e846708d1 0x100e5958c9d1536 0x10162b18a49180d 0x102e3f281930f89)))) (q (q (q (w 0x103e1cf810f0e4d 0x25aa223ccd50b15 0xdfa224c079055e 0x77c21f444f8326) (w 0x134c2e6443f8f5a 0x169c590857a88a3 0x116e0ce877888a7 0x1f2a234c2c31acd)) (q (w 0x170223dc7eb0326 0x10f46c844899d32 0x129615685c08933 0x3372256cad9003d) (w 0x9fe1b484ad04fe 0x12b63f784d30f29 0x1ec43c88b3d114d 0x22e40d181a70356))) (q (q (w 0x229c0d98790896f 0x144e741851e89e3 0x1b229ac6f505cd 0x169229dc01f05ca) (w 0xa2c2e145438792 0x1e92145c3c90796 0x1f821e5c7930356 0x2d422a3c84115ba)) (q (w 0x13d41cb45559686 0x14c42d044f5976a 0x245444782ca8ad3 0x15e62c486928aef) (w 0x15ee22b84551521 0x15fe0a6814b1285 0x160e2cd8a850b41 0x16a63c6819d0fd5))))) (q (q (q (q (w 0x164a22dc45b0fad 0x6640ce876f0f0e 0x333c62a89448b5f 0xa84036801f0a76) (w 0x16d64ec865d1ade 0x16de0c68a3112e1 0x236a2e5c4811249 0x173630d801f014a)) (q (w 0x1e3c2eac0751e11 0x41c10145e18fda 0x267c3438e4302f6 0x1d1403d835d06be) (w 0x23442e084dd102a 0x1e043b887891afe 0x168c08087850efa 0x168412383510092))) (q (q (w 0x16240808a2f0b36 0x5547518afd085a 0x2efc5e3404987ea 0x1fac2c1807100aa) (w 0x1243b982ab0caa 0x187c517859b0a82 0x128c1fa8afd085a 0x57c30d85cd0202)) (q (w 0xd3c5df86488093 0x166c2d0854100aa 0x186c1fa861f145e 0x3cf43d745418126) (w 0x4e22e6c7ed112e 0x150400f41399312 0x12ba024c0490c36 0x28c44a14541899a)))) (q (q (q (w 0x2bdc44f45e9831a 0x1fba2ffc8911182 0x1ac2303c7b10332 0xcd407946098056) (w 0x113407a80ba81e7 0x2dec03582810186 0x3d41d684fe80d7 0x84c4b08af1006e)) (q (w 0x2274079806b0012 0xf43108a311d5e 0x18540c685e90126 0x14f432a406b823e) (w 0x98a05dc3f515fa 0x2ec25140c393ce 0x3ce53681008177 0x40207ac2ad0eed))) (q (q (w 0x170c07a82a51a8a 0x98e28e871313c2 0x2052035c06b0b6d 0x14841aa85a3031a) (w 0x2ed415d86490c8a 0x25ec4928dff093e 0x388a19ac42d08ae 0x34f413185630c3e)) (q (w 0x185471780bb1c52 0xcd43108d1700d6 0x2ec216861b1c52 0x2cbc49c406b8946) (w 0xdc205dc33309a6 0x351a131c649167e 0x122035c4a300d6 0x14f2035c06b0c42)))))) (q (q (q (q (q (w 0x1ae251806b07ea 0x14f62d0816103b9 0x14f629e816103b1 0x186c00f83f502c6) (w 0x187c33945b780d6 0xfd45c881d88bd3 0x1ae30d806b003e 0x1fec31f8bf10ea9)) (q (w 0x187c517460b83ba 0x186c00f83f50b42 0x264c257406b80d6 0x129469e8a928c1b) (w 0x149c1cc8101066a 0x28ec4e685a31c52 0x1d7c21686550c3a 0x11d456b805d00b2))) (q (q (w 0x7b40788a2f0a12 0xfdc2db804b003e 0x182a035c61b00d6 0x27c74b41ed83b2) (w 0xafc14d4335800a 0x1d222dbc21504aa 0x49465446298326 0x18c662c8100824b)) (q (w 0x3a1231ac1eb152d 0x2cd449c463f8ac6 0x1a4e4958c088cd3 0x21043d28ced114d) (w 0x100e0e284028d33 0x1aa65ea86fb08f9 0x15d434183e517b9 0x6444438cd1164e)))) (q (q (q (w 0x15c3f687cd0422 0x64612f815f02aa 0x1aae050809b0e71 0xabe03a82af129d) (w 0x1ce2357c0f11cb1 0x2504358c15902ba 0x1af626687c08d67 0xfd470e46dd919a)) (q (w 0x1b7e4438d4715ae 0x258c28e8ca1085a 0x24e4364801f0dc7 0x136419981b1106a) (w 0xfd46a38e1c8ddf 0x169c5a08a528de7 0xd5463a46f7803e 0x1bdc46446fb8bf2))) (q (q (w 0x6c419984d90dde 0x17e463a46ef8f5e 0x213237bc355003e 0x116437947018c2a) (w 0x3b5c0304709910e 0x1c2e30888be80c3 0x6c441a80610402 0x1c24030c8cd0652)) (q (w 0x2134025801f02c6 0x1ebc37788cd0c2a 0x1fb40c787cc8e13 0x237c0c7c15f02aa) (w 0x1c244648b290d82 0x23340258615109a 0x1ebc0d888350dde 0xccc26c8f0e8ddf))))) (q (q (q (q (w 0x63c02544d98362 0x1b0446f84d9119a 0x20d40d883290682 0x8041d888be831f) (w 0x1c42678295112e 0x10b455a88310732 0x1b044838993031e 0x1ac42683290682)) (q (w 0x1ebc0d88887003e 0x20d4377878f0556 0x2334030804a831f 0x1c0441a843b09b2) (w 0x1e3c21d84d9119a 0x1ebc377818f106a 0x20c410082da80c3 0x184445f8615109a))) (q (q (w 0xd0436089070556 0x28120c7c78f106a 0xb6e03088a508aa 0x16ac50f80cb0595) (w 0xb6c3178b330ac2 0x1b1447e818f119a 0x1e3c0d688350682 0x18445284550f5e)) (q (w 0x63e035884c8197 0x1ebc06582db8652 0x1c42ac842a8197 0x166c1238a2f0526) (w 0xfd425285a30b3e 0x1b04363890713c2 0x32c46482db0682 0x1e3c0d688350556)))) (q (q (q (w 0x169c46440cb8f5e 0xf942cf85a3094a 0x2784149841d048e 0x1b043638907137a) (w 0xb6e41a82ab0682 0xccc42686151199 0x9a416d83b18652 0x6b441a80cb110e)) (q (w 0x1eba065c7af0f1e 0x27437942db8762 0x213403881430fda 0x10b4155806b1062) (w 0x1e3c41a87af0196 0x18bc249872e813b 0x134c35d81030962 0x184430e88cd112e))) (q (q (w 0x21d40fc8201117e 0x23f436089931166 0x20d40d683410d8a 0x3ce42d044d98f1e) (w 0x285c52b88bf073e 0x91c26c884d0c3e 0x10cc21b8293052a 0x2744438cd104d2)) (q (w 0xd043608907137a 0xaac0d680cb05b6 0x2763d788350f1e 0x285c26985a71665) (w 0x1ebc1898615119a 0x184452809d08ce 0x3b2c12687ec8197 0x1b0446f80cb109a))))))))) (q (q (q (q (q (q (q (q (w 0x18445287af06fe 0x1bca065c835013a 0x32c443824d811a 0x229404e84671e22) (w 0xa9448a40cb80c2 0x18445284670196 0x247444b40cb813a 0x1b0446f8f231aea)) (q (w 0x20d406588c91272 0x1ce2134c7af1e22 0xb6e0ae815916ba 0xa0c22e81471e4d) (w 0x1ce40a5818b004a 0xb6c57a81590112 0x9a43f681bf02ba 0x229441a809d116a))) (q (q (w 0x50c3f6408980c2 0x20c4426863300e2 0x221c22b806b07ea 0x32c46482ad0112) (w 0x1ebc03088a5106a 0x7c3d783b1013a 0x226059801e80c3 0x142423f8a7914a5)) (q (w 0x10b420e83e51722 0x2a2c28f8c7b110e 0x1bc403a8089003e 0x1e3c0de87ed0baa) (w 0x18445a8e0d038e 0x191204ec8351e22 0x221c2d1897b177e 0x10b43a28175094a)))) (q (q (q (w 0xb9c28f87ed0bc2 0x27446482ad167a 0x224788801f106a 0x5d204ec8b500c2) (w 0xab404e88a50872 0x20dc44b40cb906a 0x16ec4138dd08287 0x2334517832b0dba)) (q (w 0x3c44452804b0d5e 0x1ac426801f013a 0x368a0a3c0cb110e 0xee444b82010646) (w 0xed41d984a1117e 0x13d41cb8057124a 0x22d44ae88f11476 0xab4030809d114a))) (q (q (w 0x1ac426801f106a 0x5d60a380cb110e 0x51c0ba809300ad 0xe92065c0cb110e) (w 0x32e06587cd02aa 0x23220a3c61f1099 0x5d600f80cb049a 0x291c36783650c95)) (q (w 0x245444785a71c8e 0x232400f8a2f116a 0x1334259424d8196 0x9d43154269873e) (w 0xdfc37b82f5054e 0x205c1958ac506f6 0x151404280cb1192 0x1b0434088fd049a))))) (q (q (q (q (w 0x35d446f870f15ca 0x5d444388a5106a 0x9340a3809d1e22 0x213408789fe82eb) (w 0x9342a281750c3e 0x2145828f3282eb 0x10b422c845f110e 0x3c4441a88b502ea)) (q (w 0x5d600f80cb1192 0x22cc43a850b02ed 0x30820bbc01f0b12 0x245444782c7175a) (w 0x20d40428f33085a 0x233400f804b1e22 0x93606588c902ea 0x221c22c8d4700ad))) (q (q (w 0x7c06588c9049a 0x9360ba88cd0096 0x1ce41cc84870285 0x20c46a38ab500e2) (w 0x21347888459011a 0x5d4466801f0c2a 0x93423a80cb1192 0x20dc1cf870a811b)) (q (w 0x18544268f11142a 0x93423a8175119a 0x20d40468887010a 0xefc24a8ce4811b) (w 0x107c28e851b0da2 0x175437887191b72 0x22cc43a8655110e 0x27478888a5116a)))) (q (q (q (w 0x20d4046878f00ea 0x32e1a18589085a 0x218c2c283a50f99 0x1e3c03a82ab0196) (w 0x160a065c835011a 0x11bc4f483f50aa6 0x27421680cb1192 0x2343c780750556)) (q (w 0xaba065c01f106a 0xa2c24a85a504e2 0x110c55880b1094a 0x192a0a1c0750556) (w 0x169c48a85770502 0x50c46480cb02eb 0x16242ea87190e8a 0x3c44046878f003e))) (q (q (w 0x21d441a809d114a 0x18461b86b0811b 0x2fb2065c08d0fda 0x218c3e68143802e) (w 0x1acc443815f0296 0x229409788b310ea 0x2343f68061013a 0x20d4065878f0556)) (q (w 0x50e1558142849b 0x221c0a1815f10c5 0x229409788b310ea 0x20d4065878f013a) (w 0x1fb412681b50f9a 0x27420a1c061011a 0xa2e04687ed02be 0x20542d185530b35)))))) (q (q (q (q (q (w 0xfd446489e90516 0x22d40a1801f0caa 0xaac216809d1e22 0x6d441a80cb0f1e) (w 0x18404687ed049a 0x143c00b86de8287 0x2ac420484950792 0x110c40a80b10b86)) (q (w 0x258c00f81751192 0xdf436386c913c2 0x21d4065878f0556 0x18409788351166) (w 0x50c04e8f11114a 0x125413b8542802f 0x2c455884a50b86 0x110c15587190e8a))) (q (q (w 0xfd4224888680c3 0x185457188bf109a 0x184c3088ca51426 0x110c1aa8627119a) (w 0x232403088f30682 0x5c2c4814302ea 0x2747888875114a 0x936065878f106a)) (q (w 0x13dc13b8409125d 0xaac4598817049a 0x23cc1a0822f05f2 0x50c0ba88c900c2) (w 0x21d445280170b12 0x1e3c41a809d1e22 0xe944e8424d8196 0x196c37383430517)))) (q (q (q (w 0x1c4c4f084a504ee 0x205c117824d0a36 0xd0417c84431166 0x5d4464806111e6) (w 0x21d445285890286 0x1e3c41a809d1e22 0x285a126c0170196 0x22944668a43099a)) (q (w 0x20d43c7809d1e22 0x57c02542af91e6 0x18412687f3055e 0x21d42c481751192) (w 0x1fb404e8f11114a 0x1e3c00b8143011a 0x15ca00bc8350196 0x18611783c90c4e))) (q (q (w 0x31a200bc017003d 0x11c4e8408d8e76 0x11c0ad828a808f 0x16642c3404782be) (w 0x86410889eb0856 0x2760528c53076a 0x1e3c4e882bb0321 0x22d44bb8b3d0386)) (q (w 0x3c4456840cb802e 0x34c43c74143914a 0x1af40a1842d0886 0x184446680cb114a) (w 0x2b42065c10f002e 0x19d20a1c4cd0872 0x229459e878f0656 0x43c06588870286))))) (q (q (q (q (w 0x18444668f11116a 0x11c3f688c9028e 0x194a065c54513fe 0xd7c47e84970ada) (w 0x1f34362874706ba 0xd0c0aa81df0c82 0x32c3d783330516 0x22cc40b8611119a)) (q (w 0x3c444648589002e 0x7dc1938d488197 0x16fc66d884d0e8a 0x8842b3878f199a) (w 0xd7c4438653066e 0xb4c2d183f506ba 0x190415280570f9a 0x5541a989c918a2))) (q (q (w 0xa2c1a1825f198e 0x162445a88b3102e 0x232400b8c4106aa 0x28bc45f80470fda) (w 0x101c49740478196 0x51e00280568287 0x24c20adc2c51191 0x1ce20c8c0310056)) (q (w 0x51c00f819101c2 0xcb418d4147802e 0x8be37c86968443 0x1b0400f804706f5) (w 0xcb42dc8f1112fa 0x11f41178208849b 0x4dc25880eb044e 0x188c2698545026a)))) (q (q (q (w 0x1ce40098127112e 0x1c140bd87ed154e 0x5c14686790cc2 0x3ae0fb88cd01f2) (w 0x1f3407586c906f5 0x3c4400f83a5008e 0xc4c3d785b9028e 0xc6416c831b01c2)) (q (w 0x1ebc19680f9049a 0x3ae0a38863119a 0x5fa104c4d31411 0x168c532417f86ca) (w 0xa9445f88c918c6 0x2784529804b119a 0x2a74187837d0d8e 0x5bc1aa818d054a))) (q (q (w 0x7d43a9884c844f 0x233465f87210656 0xdec1be804b17ae 0x1a0446f87250d82) (w 0x1fb40b2817d01c2 0x22cc40b8071030a 0x22fc0b78355031a 0x8540668738845f)) (q (w 0xd2c195884d05be 0x1cac479866306f6 0xae439081f50a96 0x22cc40b8bd70566) (w 0x2f22126c1f7002e 0x31424688d507be 0x1c7c4438cd10daa 0x7d421684071476))))))) (q (q (q (q (q (q (w 0x318c2e18399077a 0x23744f089d30a96 0x9341be86c10d8e 0x7dc02588cd197e) (w 0x8bc14f82a1048e 0xc3c1808a531192 0x22d4459887505e2 0x218c1aa818d0b12)) (q (w 0x29440378bbd117e 0x5c5178c41146e 0x31041b8822702de 0x5be0b78017145e) (w 0xdc2113c5a70c96 0x9360f4822f874a 0x3084620827d1e9d 0x3b845ba824d13ba))) (q (q (w 0x169c00b8c47122a 0x3082126c04b003e 0x93415f82c316ea 0xabe1a18017003e) (w 0x299216dc0990ed5 0xabc46480471d02 0x225c10385cc85bf 0x7cc54d87af037e)) (q (w 0x229428f8b3d0a46 0xb6c44382df0872 0xabc4648017116a 0xb6e1a1804b119a) (w 0x7c16d842d05bd 0xa9415782d11842 0x11c1be42db9782 0xb7e46484431ada)))) (q (q (q (w 0xb7c17cc3a51539 0x1e3c0f582a5114a 0xb7e1a180170582 0x12c16f82f91bf5) (w 0xb040f582af0686 0xb6e00f801705b6 0xcb40d78f0512b9 0xfd446686231692)) (q (w 0x22fc00b801f0096 0xdf20d7c84d145e 0x3082046c6c1011a 0xaf600b82bd0582) (w 0x85e10a82170ce5 0x59e00b807102cd 0x59c311822d0541 0x34f428e87190d0e))) (q (q (w 0x5c2888f11112e 0x59e025801f07ea 0x1ebc39c83cf022d 0x14c40d78a351692) (w 0x22d421681670c3a 0x5c00f83f5149a 0x41f5411783e6 0x1b6437083a7003a)) (q (w 0x14343b489af122e 0x147428d8ae509aa 0x1b244de89e112c6 0x7621c86c10d8e) (w 0x3c443da832b142d 0xea45a441678956 0xfd408b8531156a 0x59c00e888700d6))))) (q (q (q (q (w 0xe9402587cd119a 0x3c44459887510c6 0x45e255801f0b12 0x45c0b3c25f19d1) (w 0x7a08bc017003e 0x2324126801702ce 0x302c4434117822e 0x279c03883e507ea)) (q (w 0x5c00f8f1114d2 0x221c1e388be835f 0xcac426806b0c3e 0x3c444598875056e) (w 0x85c70b85e8845b 0x2e0c19587af109a 0xb7e78880170f6a 0x258c17ccca11c01))) (q (q (w 0x8b423a82df0d92 0xdc41788301060e 0x3c4412688c9035e 0x218c1458897003e) (w 0x34f446683a50f9a 0x6be28881170096 0xbc600f8f1105f1 0x39c1a58247169d)) (q (w 0x23cc33182df05a6 0x8b423a82f10e32 0xa2c00b824d1192 0x23341d287cd10c6) (w 0x258c178422d8096 0xdec15b86c908ea 0x22cc43a822d0646 0x12c466828b1e22)))) (q (q (q (w 0xdec37186c8845b 0x3b84464822d065e 0x12c4668d3d035e 0x7c2888f110516) (w 0x7c0b38117112e 0x10e40ad4117802e 0x56e20c80171bce 0x59e08b83650579)) (q (w 0x26d20d7c2811e35 0x2342d189bd1a82 0x30846f48071102a 0x3c4400b85b9035e) (w 0xa041aa82a5003e 0x59e08b815b02ce 0x59c46482c302fd 0x15a0b3c117002e))) (q (q (w 0xfd46288a2f0422 0x7c12f8167110e 0x3cb40464167802e 0x1244648c33110e) (w 0xaf41b087d30f1e 0x45c1528f11116a 0x57c3f6805706a6 0x5c00f825f02ce)) (q (w 0x10d42008176811b 0x221c6f3841d033e 0x336c15180710f1e 0x259c18e81f71262) (w 0x2bec340868312da 0x234171884d021e 0x2f4c1a18f110956 0x1fb41a982d300ae)))))) (q (q (q (q (q (w 0x5543e6825f02be 0x23600b801f02ce 0x1d8428683bf02ed 0xd0c788819f13f6) (w 0x5543e6815f0fda 0x4fa0adc11702b6 0xc243d788cd09de 0x336c0fb8027104a)) (q (w 0x7c78880170f1e 0x10aa0bbc147054a 0x6be1fa83b3014a 0xbfc18181771099) (w 0x56c3c782bd05c6 0x23444b81af110e 0x57c02b82d30fda 0x5c12f816706a6))) (q (q (w 0xb6a046c117003e 0x23443181171e22 0x12cc4fe851c811b 0x1a0446f898d0e1e) (w 0x56e10c8cda822f 0x2f220b3c54513fd 0x18441c9838d116a 0x25fc531848882ef)) (q (w 0x25243c78cd10576 0x1ebc07584d3065a 0x3c4400b88b50a6a 0x3ae04688a5119a) (w 0x1ebc59e88550f1d 0x23445288b511c6 0x221c07587ed021e 0x3c42ac8b5e81d7)))) (q (q (q (w 0x2741fa8b910e72 0x187c065884d01d6 0x59c00b81770096 0x27402b40eb9192) (w 0x311202bc01701d6 0x1c4195837b19a2 0xd945e88de9057a 0x32c12f8f1102fe)) (q (w 0x2334075861f109a 0x15c44380170c22 0xc1432440f19192 0x3c40bbc3530fa6) (w 0x187c00b825f07ca 0x97c0bb40f181d6 0x334440a4177802e 0xa940bb817f0582))) (q (q (w 0x26d42ad85a31366 0x187c02b80f118a2 0x232478880170196 0x40c3d7405781d6) (w 0x25f43558c430632 0xdfc56e86c10fda 0x2f4c15282d30656 0x22947888cc706a6)) (q (w 0x5c12f8147011a 0x1cdc466884d02fe 0x5c12f86110c3e 0x1482065c05702ce) (w 0x15a075cb4316a2 0x15e0658863055e 0x1e8a065c61101d5 0x15c00f40eb8dfa))))) (q (q (q (q (w 0x12c2d18b7680af 0x11c15d881501e3 0x7c3c788c91e22 0x11c15d881482cf) (w 0x1e3c0b389c90b46 0x10b423084631192 0x2344528f11002e 0xe3c00f8057145e)) (q (w 0x334451a86f282cf 0x5c3c782bb102a 0x5de02b8a2f1e22 0x25243d788e30fd9) (w 0x168c02381770746 0x28bc00b81471392 0x7c464816700ae 0x1f320a3c08d114a))) (q (q (w 0x7143d787ed078a 0x23445283a3037e 0x5fc078817682ff 0x23240b3838f008e) (w 0x31ea078c147003e 0x3c40a3c38f07ba 0x7c04688a5116a 0x23445281670a46)) (q (w 0x16d40b7864881e3 0x335c05f80b90bf2 0x148449288fd08da 0x137c23f85130d8a) (w 0x2f24528862306f6 0x28bc45f8f11008e 0x22d4312801700ae 0x2e6464808d114a)))) (q (q (q (w 0x15d43f6815f044d 0x10b423383e50f1e 0xfbc28f8509110e 0x188c26f847f1732) (w 0xcac05c86d3072e 0x229478888b50c4a 0xc4c02b8a2f011a 0x1b6a05cc0f1003e)) (q (w 0x6f43c787ed00ee 0x77c19487af038e 0x106c37888f30d0e 0x147c290839f085a) (w 0x2fc41f28a9f110e 0x97c6288a15140e 0x22fc78888b50096 0x7c1898057145e))) (q (q (w 0x229405c88cd002e 0x171c26d40b9811a 0x51c30a853e81e3 0x2e40c741478b4e) (w 0x3b845ba822e82cf 0x5c61e801f02ae 0x213430a8057145e 0x36bc5aa40178172)) (q (w 0x2cf43d7833309a6 0x205c1cb846d091a 0x22fc78888b510ea 0x10b40b3888700ae) (w 0x5c30a88cd142e 0x7c04688a515ea 0x5be05c884d0c42 0x2b8c2d183e51695)))))))) (q (q (q (q (w 0x10b40b7838f16ee 0x22fc50b839f0c42 0x232465f8167110e 0x213430a8057002e) (w 0x16c429f40178172 0x158c5634167871a 0x13143d788c9008e 0x147c37a8147119a)) (q (w 0x5c00f8a510c2a 0x2344528f11116a 0x213402b8a2f117e 0x1a4c50040178172) (w 0x18643d38bc8808f 0x15e27384df09ca 0x121457c834d0c95 0x1b4703853b05d2))) (q (q (w 0x7c3d380571536 0x1e9c63d805780ae 0x1dc23f8f32811b 0x10b4290818d0f2a) (w 0x119c3b78a8b0f42 0x2e602b808d0a3e 0x391c5ba868b162d 0x57c56181850f2e)) (q (w 0x148423f83f302b2 0xe4c30c8a2f0f4e 0x2e402b808d1516 0x25b46df40578c3a) (w 0x57c30c8e04811b 0x18f40aa879c8173 0x7a0a3c619002e 0x5be46f86c1087e)))) (q (w 0x23cc5a2828f0bb1 0x7c289843f085a 0x51c754816f02fa 0x1e543d3863d0f3a) (w 0x289430c80170172 0x1ec42b184ab18fa 0x1eb430e87a90c26 0x5780ae)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,788217355763310608),(10,14362787926),(11,1982578),(12,100067303481398),(14,436942665992095992667242470617527246651421),(15,1982698),(16,15704932439),(29,4169216388078162403342),(35,34155991682703462462791694),(36,963884132261617799),(37,2039994),(38,14508844018487257410486286),(42,8744783628215493673102),(43,123709487775768),(45,299615645461932311582196629529),(48,277330306792439746886575341625),(49,16616688715103144019930474951534026758),(50,1085481323139833991),(51,9187564045425471750222),(53,1695927),(54,1917106),(68,1089996469250498713),(70,1896113853104963606),(78,1058472919918043271),(86,8966171587495073611983),(88,12987016787981905428497),(89,8929282602947281887385),(93,36574175475925384050245657),(94,16712097980),(97,71335294236808805858263178),(99,1085491219818725536),(101,73148904475801514401341600),(106,465561775529117575319551556915063255744546),(107,1008908581313396769),(108,846820506821127387566534443087),(109,16442949781),(110,116560246309013),(111,4169401060405050466335),(113,98416425255046),(117,123323051687096784127180818),(118,1116992773749678110),(120,72846525437937515333279914),(121,93469830922286),(122,34155991763778153507840032),(125,1288047087694585875),(128,1425454),(133,31133049944360135990435854),(137,124807254859944),(139,710640149700285549333606301718),(141,9150666050926625734753),(142,968361341327909006),(146,837770146475073671),(152,129754922918058),(156,12013895848),(157,123709018071193),(158,133606770819285),(161,269902968788146322503121567778),(164,14362001441),(166,123155772473377),(168,136905372663886),(171,1085496717980688559),(173,8671010148973494280327),(179,1117025214175772877),(182,1035951070201561121),(184,65289668897444494956437639),(185,1058448728514207819),(186,1085496716772622480),(200,1058448728514551943),(202,711654513232846881),(203,544983389170819097),(205,4464359790207643672590),(207,436899746691670033),(210,960738189015586722443776229393),(212,1116994972370288697),(215,1058464123825021063),(230,927828394523099279),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,11806974655902626807840),(240,1080987066475348001),(241,92918531571846),(242,95117554827398),(243,99515601338502),(246,932347387246100614),(247,1950106471098482719),(248,8855274878243026100282),(249,16242024634),(250,194621209395299),(255,247607957310063223079140941863),(257,2089335797133173826439968242941962),(259,1292599619347546137),(260,12618117929805699014681),(261,10847144912192706764806),(262,871577493332486215196691660830),(263,8264938578374533824545),(264,1040445325121503367),(267,824254950284402785),(269,34154220687175000105730080),(270,1035927981531660455),(271,1035927981128999046),(272,11437526291493953937430),(273,1116994974383554617),(280,1026944423991386257),(282,1117024661197946937),(283,8892389093356768428188),(284,18777373921608059924081185396179214370),(288,270246766115545110),(289,277330306866150144393750110242),(292,132506251952273),(293,2170465435547780508135207559380998),(295,122406174417886809864421391),(296,117570471175457090184601610),(297,10994736881380184383498),(299,103366957998188231465033759),(301,68915745429563624255717533),(302,1080966727188471920),(305,134152902312092),(306,34153888569210582989979662),(307,12483125315),(308,103367622153040725921095702),(314,277330306866150144393750085666),(316,931042139757982528365619109949),(317,6774587281134563385326454354542662),(319,12550856877),(321,515044717463179285298995609736),(323,15704997955),(324,130302598029450),(332,788223404620783751),(344,129207717535959),(346,1121528812930728141),(358,131953275027600),(359,6789194545579405934697),(368,36574175471427284195606553),(371,123709554942105),(374,837769598330101906),(375,1089971177462849682),(377,129206375112879),(379,5030631862443535731234864688791582),(381,1080950781651591198),(388,4464359791308229099552),(389,8265069173412978876431),(392,103916399624367),(399,5030631862445306618670890688569376),(410,8486434621845811880075),(411,508966136822620177),(412,13097638680886774136866),(413,8855364983772758269967),(414,16308936861),(415,136351858475160),(416,1441182670238515217),(427,26297162157928485549760534),(432,8892357563211104788655),(433,4464508412844845613088),(435,1950120765085311008),(439,15705219283),(443,963870386419859479),(453,8855473096552094556231),(456,8486322015906839584791),(458,9150670557277851328681),(464,129207783759947),(466,16241868957),(469,113643491678320666228826199),(476,569517707961641409315949715604),(477,846820507706706249576388157522),(480,911198830801286066893874798640),(481,4464630027627306311705),(483,279805582297415733729571758112),(485,1008892088638775320),(490,36574175493948582075613232),(491,1116979579207491614),(493,1094476972153380953),(494,132506923507913),(496,851283144514666529),(497,128655343878160),(501,1486246156249423882),(508,945858186933665938),(510,130305953980587),(511,1013396787845799966),(513,1026944424528289937),(514,299615645461887276137289482254),(517,125904685858849),(518,124523344331401877609070604),(519,257522661221303457866307723295),(521,111611974221965),(523,968361341193633816),(536,13245271208861257801798),(538,3579060206902842753046),(546,2028478670243140771177216585777168),(547,7626800098753644282063944331755574),(548,279805581928444819058503049233),(549,74962293182703809349656776),(550,1026937277300465809),(551,1441182670305615901),(552,124528251687765581783891993),(553,8966203116540755804329),(557,819742003264143393),(558,1026944424327389329),(559,1085492868750647441),(562,1396146123604959254),(564,1085496718316134569),(565,56523849616824346274431007),(568,1008923428546789520),(569,36574286196933771584536593),(571,2332724718724998253256490438705158),(572,1271282688770091462077457424766480533688680471),(573,1080950782457413665),(574,1522279351851835410),(577,7969952810479152873606),(588,1657386792527716369),(593,1917111),(594,1657386792527724591),(596,93469629595694),(598,9150296712869919252510),(603,136347495178269),(615,12618009843414642122777),(621,8597218666330316988586),(622,56523849616806753081745422),(624,1121521666105204940),(625,1026940026482163865),(629,2040042),(630,18438295717155610491609110),(632,1117015862554853409),(634,1058471271321952460),(635,34156139337730741036646417),(638,3813882065300745560857892824355396323750723615),(640,1117015867454570648),(642,819754099772031030),(650,289712427268365146958739079202),(659,14362820694),(661,1085495067505189009),(663,15705358563),(664,1859799),(665,9150675057029187633305),(666,1026944423790108825),(669,15705006261),(670,1058456975656960134),(671,9150670557827942711496),(672,12618117935304398225478),(675,554652149554246349471216975904),(682,9150675064176684859609),(683,252227420206391313),(686,102266796138550),(690,1026944423991435417),(692,129207046324394),(695,963873136809541655),(696,297137347494756763937762803746),(700,1892459),(701,1013424829015400495),(703,15033565217),(704,1117024664621465800),(705,581900130225930512271197724686),(706,2176931990524217401358),(709,931005871429744064899861381174),(713,1085492869622636697),(722,32947139713123221101887532),(724,1080950781652107297),(727,8892344039765488967711),(731,8892172917275381571719),(738,1089973926376087722),(741,133606435102927),(746,1950084479322415121),(748,130568453148416927244681254),(751,93696068076206599713513494),(755,1103515515208163498),(767,871584749544235018415329902624),(771,1116979579208007713),(772,114363102060679),(773,7637789809514732667014),(774,1860035030454779974),(788,5756041752418271371295),(792,96767157788718),(794,131953543487632),(795,824246703410585742),(799,36574175471417936736157713),(803,6715128301021855014966),(807,14351864145614343323654),(808,8486466158039661658246),(809,14315123789751604543522),(810,1085496718115086543),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,1058448728581857422),(815,34156139337725794039750688),(816,3514655),(818,1860017436120989718),(820,34155733468823775514845216),(822,3481873),(823,8892393622245163237532),(825,1035928528602734689),(826,4169319975817327067153),(827,95662813470735),(829,3547417),(830,3416349),(831,1950102072515100703),(834,1117015865104793657),(835,3547423),(836,14499591230488700059682),(837,1085463728806281351),(838,14794739135668052885538),(839,217710953578554),(840,219909976834106),(842,3186983),(844,614085966046746482738434072614),(845,3186987),(846,123709018054809),(847,849263441162063704976221536281),(849,3481903),(851,1116978477548183583),(852,4317051569790614134802),(854,968370137890807943),(855,1058470171139063982),(860,3547447),(863,80273610948675),(869,108211921663782136115421254),(870,16309199036),(875,15052993570294320398402),(883,224308023345210),(884,3579082725447983947798),(886,184170345390094),(890,1026944424662892697),(893,132506922688573),(895,123708950970513),(898,3514711),(902,711649014735487006),(906,3023201),(909,3252579),(910,1035908187906162790),(914,3449191),(915,31435871654542306642878486),(920,15704998003),(922,1117025214175510701),(923,1085494515534741673),(926,100949475365906288218857546),(927,34155991682695765881520145),(928,1080944184179867760),(935,1116972981198831736),(945,819742553893027894),(946,122408203798455938494070850),(947,544983385815375897),(949,1089985472926007438),(950,133605831123131),(954,1026919683100868776),(955,34155991763778153507848224),(972,1945617168411000880),(986,1441184320109936669),(987,130870020268305410135810080),(1001,8929070911221921120426),(1012,128655343992862),(1016,136351656902713),(1017,34155991763778151293124625),(1019,819735405792378934),(1021,837749804301860922),(1024,927821796849270862),(1025,122105197404644304371384354),(1028,1008886590141939808),(1030,238048294338592),(1032,1445717610041311280),(1034,4169450593402606714912),(1036,2914918868503589281806),(1038,4464634531228745654297),(1042,247724370334834713),(1044,1094503917571096746),(1045,116012369887374),(1046,819740897712545809),(1048,129206576603278),(1049,34156139369260888915304480),(1051,26297162157928485549760526),(1055,270242368069033998),(1071,963853886832238615),(1087,596756014607177867081553363110),(1094,2914851302415557459999),(1095,132506923434153),(1097,4169229898877044514830),(1112,1080980472493310064),(1129,12322934001327489499206),(1134,3383655),(1135,3383583),(1136,2629919),(1138,16174653597),(1139,31435871654537908059422734),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,3088695),(1143,9150666047626010296409),(1144,1058459725644046478),(1145,3547457),(1147,2941215),(1148,252227969559552014),(1149,1103515515208163530),(1150,3449209),(1151,3088705),(1152,36574286196931569406828576),(1153,34156139261164601313984526),(1155,3383599),(1161,2892063),(1162,132506923434160),(1163,55497419007051623021921723318199173186),(1164,36573843430029008950460454),(1165,8855148803293056737310),(1167,4464634531776756580384),(1168,3481959),(1169,132506923581647),(1170,15772303567),(1171,16309215434),(1174,124806650757288),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,4464634540573118103584),(1179,3023151),(1180,1441214006924009504),(1181,14206428078128464511811598),(1182,14905419600110645796898),(1183,1080949679992578107),(1184,932333094467477639),(1185,123155906691105),(1186,1094477525801844870),(1187,1013423728900579470),(1188,1013406134097330321),(1189,1396182408629731366),(1190,299615645646426784365235789894),(1191,1771099123350495289358),(1193,132506923630800),(1194,911196410293036462894704099358),(1195,132506923581642),(1196,2213825479221526577166),(1198,129206509445262),(1201,3514721),(1202,2892097),(1203,3481935),(1204,3514703),(1206,3449143),(1208,123155906756641),(1209,10537189434),(1210,8966171587495073554639),(1211,1026944423991443609),(1212,1121521666641600657),(1213,1026944424327389391),(1214,3383607),(1215,4464634531777025081376),(1216,11843201539279130247199),(1217,2029358041783033077782),(1218,2810167),(1219,195611453197918226425913270294),(1220,229),(1221,1013429227398774944),(1222,3449175),(1223,2810143),(1224,3247018808627060539423),(1225,3383639),(1226,3088727),(1227,10588822942266880737311),(1229,1292563332980850710),(1230,1026944424595849423),(1231,3547439),(1232,8892357587952331227312),(1233,23879015370789649801011222),(1234,9150593984536427307062),(1237,3579082729847909646368),(1238,8486213898727913283599),(1239,14315123807345938333762),(1242,1062978718233223343),(1244,2213825487468333629454),(1245,1116980128024412280),(1246,3383631),(1247,29319698112943136232964110),(1248,34155733468823776454246414),(1249,1080987069696835665),(1250,26599578080260235488075790),(1251,2941271),(1252,1062978719843836079),(1254,1040432130981970062),(1255,1035930179346415677),(1257,13208413754460270542886),(1258,2066251526631850164238),(1262,9150670557827942449320),(1264,3481969),(1266,136355885244596),(1270,4169450606595873783822),(1272,1035929631336022183),(1274,1026938926702100680),(1275,103366643761203),(1276,968387732895285383),(1281,16624574905800796888285198),(1283,129207784546474),(1285,6862832853051513225232),(1286,13872496542762679066649),(1292,2213825487468602064910),(1293,123155973718112),(1294,36573843362457421347078166),(1295,1085495068646301872),(1296,932341340871843987),(1297,8486322025257252348046),(1298,136349642858551),(1299,4543715360910757142967413239840904),(1300,1085492868750647503),(1301,113257751429198),(1302,13208332681418425950255),(1303,16242229475),(1305,1998957),(1306,129207784300683),(1307,15772434571),(1308,126458200187019),(1309,129206509420686),(1310,72846488503903778604712080),(1314,13872496541113814548536),(1315,132506923581610),(1318,932356185352691847),(1319,1998909),(1320,15772434637),(1321,16376537323),(1322,2040035),(1323,1859767),(1324,1121528809910419486),(1327,34154183771167204275593238),(1329,958573),(1330,1933493),(1331,132506252337312),(1335,74962293182703809685225672),(1336,936862535235526801),(1339,927828394858102817),(1340,1103514963975757970),(1342,134156526633164),(1344,1540205),(1345,892989),(1347,1855617744771940408),(1349,132506252411087),(1350,134704738697353),(1351,131953073455153),(1352,131951059410991),(1354,1040449725315760270),(1357,1026944424662982860),(1358,851282596235452572),(1359,1121521666642092236),(1364,1085492869623087313),(1365,15101141152),(1366,15839469781),(1367,10551929453568162258958),(1369,29319698112943136233275424),(1370,129206576603334),(1372,6715263390866586460175),(1374,3247018815222586794006),(1375,851278746468188298),(1377,128656954998988),(1381,1544788004408262688),(1382,29319698144468883111936022),(1384,3579064711049474465814),(1385,3579064711049474465806),(1386,87971601694743),(1388,15772115117),(1390,3209985700644520198175),(1391,2066283061724913590294),(1392,13577312604388730871887),(1393,133055269994698),(1395,15772000413),(1397,1040428282691068039),(1401,16175161461),(1402,133056679297229),(1403,12987052816778589241376),(1404,15906521293),(1405,1288077325875019807),(1406,114363102478471),(1407,1657386792527921199),(1408,34156139369260888311283782),(1413,13208413754460270772294),(1414,16712098028),(1415,15772303565),(1416,1080977165501472815),(1418,36574286156395326617550880),(1419,72846451628415734097707150),(1423,4464580488581496635424),(1424,16309387477),(1425,1657439569421598768),(1426,8670879544034477555811),(1429,123708816728209),(1432,36574175471422334782791712),(1433,72846488431799447536992288),(1435,2951834876848168493070),(1436,4169319985712998899729),(1438,125359426314385),(1441,136355684163789),(1442,4169432579003828797472),(1445,34156139369251542462447686),(1446,1103511113872875695),(1447,96768768688274),(1448,1085496718115152076),(1450,1855549572836163616),(1451,1544801198547599392),(1456,8486322025257252274310),(1457,1482931),(1461,1121521666105114777),(1462,129206508961863),(1465,680011),(1466,16175161525),(1467,136355684122836),(1468,131953879081072),(1471,194067560792096),(1472,136355684122841),(1474,896312544523829383),(1476,175933739171872),(1477,12618036865563303231567),(1478,8296332496021207130562548075782162),(1480,1654931),(1481,1860102650487038022),(1484,1085492869623111840),(1485,108207753244613107694452806),(1488,1117015867454570701),(1491,8670996659617572446408),(1492,1504313881341321230),(1493,16376094901),(1494,16711639221),(1499,133055269953741),(1503,134705946730703),(1504,1450157),(1505,1360130521329647633),(1510,7637771781922016583734),(1511,9150670557277784318166),(1512,1040428282691272873),(1513,103366643761299),(1514,222109201236019),(1515,15089945614031377539106),(1517,1103514961828012178),(1521,8265082710607321956496),(1522,67707778714526292569571424),(1523,3367548648892260790728930442054176270729756678),(1524,788210208669253766),(1526,1441184319573041169),(1527,85772108693537),(1528,129207784562858),(1529,129206173147179),(1530,11031603344631304355874),(1533,8486511180284925698087),(1535,450653699798704530229022687263),(1536,510087517066008461280727744544),(1537,711647911263723535),(1538,927828394320977935),(1539,12322888959833724805134),(1540,13577312602188029493265),(1543,12617969311018801094687),(1545,34155954681116278529400854),(1547,1085496717980688557),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1551,1116995522596487288),(1553,837768498281513018),(1554,788217906391597191),(1555,788217906391621767),(1558,810742502202261534),(1560,1058448729185902765),(1562,101716571013289),(1563,87421443252359),(1565,6862977020473640075402),(1566,1117025214175502509),(1567,129207784399021),(1568,129207784300717),(1569,1013397337601654926),(1571,132506923630768),(1574,8486321976872633163830),(1575,102816485359786),(1576,1058470170803527855),(1578,792729753027223687),(1579,1441218405239021600),(1581,8892141388779454971934),(1582,932325396946477086),(1583,12987016787981905813536),(1585,13577348635934797389872),(1586,13577348635934797389871),(1587,8892141388778314014750),(1589,13578244852258764619808),(1590,133053390503966),(1594,134156593750204),(1596,9150548933144977547322),(1597,1085492869623120084),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,1117015863091470423),(1602,1117015867252736089),(1603,5829855740962542395422),(1604,1080981022584717456),(1605,11208482950),(1606,842260550486073377),(1608,15101263953),(1609,127004197142558),(1610,128104850071694),(1612,8855364996965891448886),(1615,7600878300365559554063),(1616,12987016787981637378080),(1618,16711852220),(1620,102265185861767),(1622,130305752514731),(1624,108202698242195238399959087),(1625,5350195369497797992497),(1626,8855450582408893153424),(1628,1026944420635943057),(1633,1116991675178483832),(1634,8671005660219421343883),(1635,1058449279075877039),(1637,16174776493),(1642,9150548930945954291766),(1643,13872496542763753201720),(1645,8670811983992216232071),(1651,13208413754460270772262),(1652,102816149790890),(1653,8486430102296889712670),(1655,8375664084311025746090),(1658,927840490828922958),(1659,8486430115490425069607),(1660,1008905284121591904),(1663,963870386016215063),(1664,9150620988537844391975),(1666,12322780866295170981919),(1667,100949106358957323512569887),(1668,11437373169657520111647),(1669,188022327369750),(1671,1441214007192444960),(1674,23878056036510077672480790),(1675,133055940870240),(1676,252227419736555537),(1677,9150688561780017922200),(1678,792729753027199111),(1681,129205167022126),(1682,96768164479022),(1684,747805852612901954708832616486),(1686,96768432947246),(1689,1441218403963764753),(1690,129206576603151),(1693,3210102802479893889038),(1694,9150675054829426393177),(1695,15772278931),(1699,129206576603271),(1702,1085496716705767594),(1703,129758144340138),(1704,132506923409578),(1708,1657386792259280913),(1709,1035951623716331725),(1710,108202661326189092844003375),(1712,932341341542989959),(1713,12987052816778924843040),(1715,1085496718316142761),(1716,3210003715043029680153),(1720,1693488165703065656),(1722,10551893420373096783894),(1726,8892357563211104788625),(1729,1116995521724072056),(1732,2914855805465093472273),(1733,1116992772810154000),(1734,129758144053387),(1737,86871888371745),(1739,1085496718316085393),(1742,123314123386407213708361757),(1743,1441182670641168413),(1745,29319661111355401872654367),(1746,113262248116302),(1752,13872496536165609562167),(1753,13208332681419566997542),(1754,1117005969499996217),(1756,12322861933837510909966),(1758,1008919576698273825),(1764,931005871798895159290219675704),(1765,136355146842232),(1766,128655344189494),(1767,7600896314764337471503),(1770,1058457524204880006),(1771,86871619936289),(1778,1040449725315760209),(1780,1058448728514699406),(1782,8670987639219748421766),(1783,8855328947281171587153),(1785,824246703410520199),(1789,614091408353130926415728246928),(1790,102264246001680),(1793,102264782872600),(1799,100949475365900790123339790),(1800,188030850195478),(1802,842273747645841542),(1804,8265105217604838694970),(1805,8486466127797655748697),(1808,126456320385126),(1810,129206509420559),(1811,131953878524016),(1813,9150666047630171045977),(1814,136351925076083),(1816,9150593984536695742522),(1819,128657894359136),(1821,100949475365906288218857486),(1822,36574175471422334178689049),(1823,39881505204134218898388170430679998496),(1824,5608467799828595679289),(1825,1360149213027319846),(1826,6457076578413041164321),(1827,1085496717980680366),(1829,1085468127255675049),(1832,255044967790932805512935850016),(1835,8892389113697934983342),(1837,5829828728713110102049),(1838,113262180851790),(1842,123155504037921),(1845,6973693518111768363158),(1846,73148682988747097684164743),(1847,16375881885),(1850,16376488141),(1851,7637740263871517638790),(1852,133056813514957),(1853,4169216388078565064718),(1858,4169432579003828666385),(1860,968370137823649937),(1862,7600743172038122463310),(1863,837755302798901281),(1864,1950091078002802717),(1866,6530656366031047950368),(1871,1058472919917772935),(1872,129758144512187),(1873,86871888756769),(1875,1008919575892967457),(1876,86871888822305),(1878,927828394321231905),(1879,123155906789409),(1880,1085463728604979342),(1881,2066283055127843823638),(1882,132506923376816),(1883,8855364983771751915550),(1885,1441214007192518703),(1886,2176968019871126495254),(1887,11807033199947459985440),(1891,8892168412026620747834),(1894,1080987066341130273),(1895,8855473083357954695207),(1896,8855473083353726836775),(1897,4169432578454072852497),(1900,1072108970797892674968132771862),(1901,1117015863494377505),(1902,1008906382692761633),(1904,16175161532),(1907,96768432914478),(1909,72846340893923491622494343),(1910,8486322025807343861928),(1911,10551893412126692392977),(1912,716156463458951214),(1917,4543695553870128572376666044727432),(1918,12322785372643577421855),(1924,238046415151118),(1925,227051298873358),(1926,1085462078800461854),(1930,1058448728111824942),(1935,1026944424326987921),(1938,123709554925713),(1939,123709554942097),(1940,1058448727910498350),(1943,123709554942109),(1945,7747992842361058353166),(1950,157236001497113),(1951,1288072927291629590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564976 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e631583750b85 0x169c1ee8aad0a05 0x5be30b8016828f 0x375a0bbc60f002d) (w 0x5fe1e587a50296 0x20f20c2c619002d 0x22220c7c77900ee 0x3bf20e3c79100ee)) (q (w 0x158c34c4227937a 0x229c5fd889f1146 0x39c2f58bda845b 0x2d8c07382ec845f) (w 0x8a414a424d80da 0x1a044b681f91a12 0x14820fcc6830d46 0x15a063ca67018e))) (q (q (w 0x1912114c85f01fa 0x1dc707428b8bce 0xa8e21e8448851f 0x29451d8619003d) (w 0x8446c142af8766 0x18ec62888c6856f 0xcd430d8017145e 0x234036405f80be)) (q (w 0x1a9c0878afb0d02 0x28ec0af81550fde 0x22640fb8049109e 0x358401a80a5055e) (w 0x12615b805f0e9e 0x12202fc1610e9d 0x163419b404982c2 0x2d3463a408d9672)))) (q (q (q (w 0xd3466388b906c2 0x2ce40b98336855f 0x222415788cb033a 0x97c02487910fde) (w 0x39c3a780a10122 0x67441f417380b2 0x1fbc0e68b4f054a 0xd4c1aa804900e2)) (q (w 0x5ce3c8825f02e6 0x17a0e6c0a1183d 0x73402c81730122 0x1b44a2801e80bf) (w 0x17c0b9c00b000e 0x244045874e855f 0x1e440ce87ee8117 0xd841a88ce8856f))) (q (q (w 0x234465806d0a76 0xadc44488c71172 0x17c157808b0f22 0x1d3a045c1cd0fde) (w 0x22c04f80a502e6 0x1484757408b80be 0x63478f408d831a 0x2342798ea30816)) (q (w 0x153a046cea91d5e 0x6643b7409f91ee 0x6743ca41cd8ee6 0x280a0d6c1cd035a) (w 0x7360e881d3039e 0x5a0e9cc870fdd 0xb9400b42af8c36 0xaf63028016856f))))) (q (q (q (q (w 0x5a16dc5f7002d 0x251400b42df8a5a 0xba62f8801685cb 0x5a176c5f3002d) (w 0x175c17742f18bda 0xbe6300801685df 0x5a17fc603002d 0x175c24543038902)) (q (w 0xc1e2fa8016860b 0x188a187c5ef002d 0x17ac00b434b8bae 0xbae175801686eb) (w 0x28ba1d1c5d714f1 0x2c3400b43a78bae 0xec659080168753 0x2dda09ec13d002d))) (q (q (w 0x175c57143b38bae 0xefe2eb8af4877b 0x2d0a1e2c5d71701 0x1db400b43c98bae) (w 0xf7e2eb85328797 0x5a05ec0bd002d 0x175c3e943ef9052 0x10262eb8dfa87e7)) (q (w 0x39e2205c5d71a2d 0x175c636441d8bae 0x10fe2eb8e6c886f 0x5a224c5d71a79) (w 0x175c3b54461924e 0x12062eb8bb688df 0x7a056c0ad002d 0x175c059401f8bae)))) (q (q (q (w 0x12162eb85c48167 0x5a0f9c5d703e5 0xcf400b445388a6 0x122647d8016867b) (w 0x5a1d2c5d70749 0x1b3400b43db87b6 0x2262eb80888917 0x5a246c975002d)) (q (w 0x175c2aa44958b96 0x32e2eb80ca892f 0x53200bc28b002d 0x9845b04145828a) (w 0x602145c0050136 0x15c42df44a19336 0x110411c44d98b82 0x137e21c8ab28473))) (q (q (w 0x7a272c1df0201 0x211427184e785e6 0x13d400e883c89df 0xbcc0ef884b1082) (w 0x7c31d84970562 0x12ac422883b1086 0x57c3eb8193109e 0x13be27787f10f72)) (q (w 0x211427784e709c1 0x38f41e4884a89c3 0x213c2708101098a 0x68c30e88470c26) (w 0x211454d84e900ae 0x2d4400f40578f72 0x138c3cd8e3d1096 0x139e42784c5108a)))))) (q (q (q (q (q (w 0x10e441e8ba7003d 0x212c15685630eee 0x139c1c683930792 0xe9c02b88410356) (w 0x184c427861d108e 0x131442284e10202 0x7a02bc55d0f72 0xe362888057179e)) (q (w 0xe3400f82b516a1 0x147421688451096 0x13d400f42b5898a 0x328441e8481071b) (w 0x15c2628845056a 0xd7c2b585a4856b 0xe4e1be85c30b82 0x196c4e0839b1b39))) (q (q (w 0x97c14f832f00e2 0xae4159810103be 0x10e41c982a5055a 0x2f3c27a884b107a) (w 0x1fd4421884f1742 0x5426288451076 0x211a159c50b0a22 0xa7c5e88071180e)) (q (w 0xa94156810104be 0xe6e21c8c6b0727 0x2d421e4c48109e9 0x20f41cd884b077e) (w 0x2eb456c85050792 0x278441c801f0566 0x23cc4de863d0c76 0xad438c870f0e26)))) (q (q (q (w 0x1ee402b8015108a 0x20f2159c7b90356 0x40417984f5033e 0x1c6442287790baa) (w 0x67e26281ab0a32 0x211c0b1815b03b5 0xd542b1835317a6 0x1c4c4f089ab0b86)) (q (w 0xad612f84c50a32 0xe4c66383650a09 0x97c24282b5054a 0x213c21c80df0202) (w 0x21145a88b6b1096 0x67c28c870f137a 0x540d5801f0aba 0x1ee415984c500ae))) (q (q (w 0x12cc3088c4c81bf 0x5e406f83770a02 0x146438789930a22 0x7c1df84f5107a) (w 0x5415987b90356 0x37e42284c500ae 0x157406f815f0fad 0x67e59e877881bf)) (q (w 0xace284849d0779 0x21142ae80890add 0x22602b80df1082 0x81c0af817b0fad) (w 0x213c00a855d0346 0xf1420e86f50f36 0x37c42087b9108a 0x7a044c08900ae))))) (q (q (q (q (w 0x21040448a9f077e 0x15e02b884501be 0xe92044c1bd0fe1 0x15e02b80df82aa) (w 0x21020d1c1a30f71 0x21140d581a7033e 0x211459e8edc833f 0xad461b8762856b)) (q (w 0xad40cf87b8856b 0x67c0d1879a833f 0x6643eb41a38296 0x67e0cf879b0346) (w 0x1de4416814b08b6 0x23fc2c5419f833e 0xd540b787f106f6 0x119c22e884b0916))) (q (q (w 0x25e465c8cd5033e 0x211479280570806 0x1f5a0d1c1c50a46 0x24940a58475032e) (w 0x543cd884f049a 0x15740c2419782aa 0x65e0cb82b582aa 0x540cf89c50fad)) (q (w 0x15c26280150c8e 0x2a6c1f884608727 0xe4e02b88450726 0x1e6c1c981551b99) (w 0xe4e0cb814b107a 0xe4c03b814b0fad 0x65c41e81a30ef2 0xe6e0aa855c8727)))) (q (q (q (w 0x21140cb81c312ed 0x29446e641978096 0x10543228f3305e2 0x148c1c986f5085a) (w 0x20f40cf88450a42 0x65c0d1818f0736 0xe4e025814b0fae 0x1e6c1bb82071ddd)) (q (w 0x67c25583930386 0x68c3bc883d109e 0x12c0a587d7032e 0x65c15a8014832f) (w 0x1a7420a864a832f 0x5540cb41a386d6 0xa040b78734832f 0xad60bb85b30c96))) (q (q (w 0xe9c00f8c170095 0x7a1c9c611056a 0xda41d38c3d1c8e 0xda615a83931996) (w 0x167215ac01f0569 0xda42e782b50aa2 0x16cc665828104fa 0xa0625b87ce84fb)) (q (w 0xad63dd81ab10ad 0x9560f482551dd9 0x2f921b4c32b1269 0x6ac3e341238246) (w 0x2cf45ff41ab913e 0x26921c9c845033e 0x2694306439b8096 0x11f462f81770e1e))))))) (q (q (q (q (q (q (w 0x1bf41f583890802 0x107c5c680530dca 0x67c41d87f511a6 0x14442c48185002a) (w 0xe6c65040538872 0x67c02989bd0e1e 0x2e2a029c511030a 0x223440f43898922)) (q (w 0x24543bc82a5058a 0x269423c842d0876 0x212c0b7884702ee 0x20ec3fa851100a6) (w 0x540838839033e 0x1cd411b4053830a 0x169c325816f02ee 0x1de40c78585054a))) (q (q (w 0xddc20c8845167a 0x65c3dc818502f2 0xe4c425418f9072 0xddc0298841031e) (w 0x54323818502f2 0x39144044053830a 0x1fea04dc09b0142 0x94a0c7c15902ba)) (q (w 0x10b42de423784e2 0xe6e07c89488727 0x20221dec9891679 0x265431743c99cb6) (w 0x25da200c4b107d7 0xc1c03644159312 0x4b401580331476 0x28ec00f806b01ca)))) (q (q (q (w 0x394096802b0066 0x7742d0412d80d6 0x1304096430783b2 0x26245148608825b) (w 0x38e071806c883b 0x262423f897b0851 0x25ec24e8520883f 0x60e09681831312)) (q (w 0x4ee072813b0255 0x12fc2928187083d 0x61e0c1812d0972 0x4b40c386090275) (w 0x103209dc06b0306 0x1a40b480af1502 0x199c36b80ef0072 0x1a34344865b0ce2))) (q (q (w 0xbf41e6849b019e 0xc64115835504e6 0x3afc62b8137026a 0x264c479867b0d72) (w 0x12c440e84010e0e 0x11d407c8c83114e 0xca444d886b100e 0x4ac00988410f4a)) (q (w 0x29f201cc0e50956 0x12041fa849d02a2 0x542034c419060a 0x2be20c841d093a) (w 0x29f2034c3a300d1 0xbe4322841107ea 0xe407280af00d2 0xf9407284ab0256))))) (q (q (q (q (w 0x48a01cc13b00d6 0x4b401c801507ee 0x2b2a01cc06b0276 0x321430484b1085a) (w 0x11d407c80150256 0x1a6035813b01ca 0x394095836f0839 0x2be1fa84c100d6)) (q (w 0x1fdc38e8c130201 0x1d0430e84171cee 0x49c03580e501f2 0x2be05783f7025a) (w 0x2bc01c84eb00d1 0xfdc071403987ea 0x4b401c811907ea 0xe609681890856))) (q (q (w 0x57401c803303d9 0xe609680e502be 0xe43058c8d1011 0x4b407281d90276) (w 0x28c019882a8073 0x4b201cc12d0072 0x227a01cc03902ba 0x1a647587e715a2)) (q (w 0x138a057c989072d 0x26244bd40cf9312 0x3964c48a9a81c7 0x2aa2077c98913e9) (w 0x262454f41199312 0x4ae4c486f48247 0x22007c989001d 0x26245cc40099312)))) (q (q (q (w 0x4de4c48774825b 0x31ea09dc98908b9 0x262451441519312 0x60e4c483de82d3) (w 0x29ba0c3c9891971 0x262422541899312 0x8ae4c48d7c83db 0x117a17cc989162d)) (q (w 0x2624006436f9312 0x96e4c4825a801b 0x8c21cbc9890b25 0x26242b242319312) (w 0xf364c4844c8747 0x19a1efc9890ca9 0x262405640679312 0x10064c4887e815b))) (q (q (w 0x152059c9890165 0x262429a40559312 0xd864c48360881b 0x2672201c9890805) (w 0x262424644119312 0x107e4c484f4882f 0x2682225c989092d 0x2624065444d9312)) (q (w 0xe364c4838c8197 0x3af2110c1030441 0x1f9a22dc193021e 0x316c48a445d9926) (w 0x1474216891b16ea 0x43c708445f899a 0x68457d447d90d2 0x116c3de839710d6)))))) (q (q (q (q (q (w 0x331a22dcf3d0f3e 0x1874434425b84b6 0xd547704481906e 0xda2248cc57091b) (w 0x3b842b0835515e6 0x5ba1b4c5a70b9e 0x184443b4497874a 0x1c1c343845b0656)) (q (w 0x1874434810f1a16 0x97c39b825a88b7 0x15e4438845b10a2 0x1974038848084b7) (w 0x15e443883850702 0x126e22d88508903 0x96c3de81930902 0x384476c870684b7))) (q (q (w 0x21a443b810f0656 0x21c412f861d0c22 0xb143be819d0af2 0x18f40b7425b84b6) (w 0x96e12d849a8903 0x5841ef8d470d7d 0x21442bc887102c6 0x259c682886708b6)) (q (w 0x21a40878e110e06 0xe0412d88230c3a 0x6f4065425b8706 0x134c266879f10d6) (w 0x264c5438a528197 0xe0419580cb095e 0x21a43088877070a 0x96c3ed816f0c3a)))) (q (q (q (w 0x3992065c57910e2 0x2504304845908aa 0x634510818b0d7e 0x2b34435425b814e) (w 0x1e7c216845509a6 0x1afc07c89410c12 0x29c1c08a210316 0x2e242e9445b84b6)) (q (w 0x1474317842d0ac2 0x264c479870f0ea2 0xe0426684af0e0e 0x264c228449b870a) (w 0x6f422a879f0412 0x96c22d849b10d6 0xe04145817710ee 0x5a212dc0cb0626))) (q (q (w 0x1df2228c831092a 0x2bec2288099033a 0x43c70887070d0e 0x96e434825b0fb6) (w 0x10b42b0852b0ef9 0x108420d854900ee 0x384438189671242 0xe1c1c18381021e)) (q (w 0x1146065886f10d2 0x1524216856112a5 0x1c0c4b389210836 0xe0c1c08e1108b7) (w 0x126e065886f070e 0xe1c1c1838108b5 0x12de0bb887688b7 0x12e6621886b099a))))) (q (q (q (q (w 0x108437587251735 0xe1c1c184b900e2 0xe041c2845b095e 0x1ef41cb886a8973) (w 0x1df41bf81a70366 0x158462382a5058a 0x1bac47987250a92 0x12e4216841b0de2)) (q (w 0x126c07c81030f3e 0x96c43384510fb6 0xe1c1c1838110d2 0x96e0c280cb10de) (w 0x55c428449b8c7a 0x32c12d83a70936 0x126e1d3815684b7 0x294a25cc63d10a1))) (q (q (w 0x169c15285cf1ae2 0x12c1a488770522 0x1d43ed429190a2 0x219c22c877d02be) (w 0xe0c1c0842d0836 0x11660af87da80eb 0x1d441888671a0a 0x12fe1c1838100e2)) (q (w 0x614434810f08b1 0x91c1fa85a1074e 0x12fc210829710ce 0xc6c39489690706) (w 0x1d4435c83170522 0x153c395899f11ba 0x208c1008381070e 0x96e065886f04b6)))) (q (q (q (w 0xa5c03880751061 0x1cac394899f12d2 0xe1c1c082010a9e 0x21da03ac0cb10de) (w 0x19e6a6832b00ce 0x106403a882304be 0x295443b407584b6 0xc4c07889c90656)) (q (w 0x612078c25f0196 0x153c18a8e110936 0x10b420d86eb0e4a 0xe0422d80f112a6) (w 0x21bc12d83870706 0xcac25b40f18196 0xa9421689148523 0x267c4b489330836))) (q (q (w 0x8042a7872b0e52 0x1d443380f11046 0x21bc1c383830702 0x2b5470840758196) (w 0x1e7a08ec11d0376 0x1f6c3be811d0652 0x1084682807100f2 0x1ca438289690706)) (q (w 0xe1c41182010a9e 0x476065886f0702 0x219a0ddc32b10ed 0x1d4123806780ce) (w 0x19a08ec25b023a 0x1d4123811d01e2 0x96c0dd804b04b6 0x614228845880cf)))))))) (q (q (q (q (q (q (q (w 0x1d60338287003e 0x9f40528d1d0011 0x7c29d82e506c2 0xc4c19a806700da) (w 0xa1c065807510ce 0xa4418b407580ce 0x1cac35c806d05a6 0x208c100863b0a9e)) (q (w 0x21bc033887100ea 0x19e1c383810196 0x5dc4378b0b10ed 0x1d61c3838102de) (w 0x7c1a683750c91 0x28b2065c58900da 0x252a078c3870702 0xef43cf411d93ee))) (q (q (w 0x6640ddc77d10d6 0x21ba12dc19d0342 0x1b1c49080f10c3a 0xdfc360899308fa) (w 0x19c43982ad04b6 0xa1e43b832b08b2 0x21bc4c9861d08f9 0x219a148c8dd01e2)) (q (w 0x2bc4d1807112ba 0x21a41df810f106e 0xdf41aa8ca50c26 0xe141c1838104b6) (w 0x1b040338873055a 0x57c3ed88230522 0x208c0658871050e 0x472143c1770197)))) (q (q (q (w 0x3aec4998355048e 0x1cac479899f0d72 0xe1c1c082011616 0xcac0338873055a) (w 0x4740b7886e823b 0x32c411828710ee 0x21ac0df85228197 0x1f6c03c842d0efa)) (q (w 0xa1e31e8184823b 0x12e2148c0cb10a2 0xb9c43543158196 0x131426687db0f3e) (w 0xe04257847d0412 0x106a173c869070a 0x341421088d3023a 0x21dc173870312ce))) (q (q (w 0xe0c1c082910096 0x32c03388731046 0xb7e16f86ae823b 0xc54078887110de) (w 0x219c065882304ce 0x3c63818921023a 0x1e7a1bac3f508c1 0x21a470881030746)) (q (w 0x47443380f10522 0x1146065804a8523 0x11661c283810a81 0x21dc22c837510d1) (w 0xc54078887108a2 0x47443380cb04ce 0x11f2065c29110d6 0x1f6c18a80f1030a))))) (q (q (q (q (w 0x271c17340cb8196 0xe0402588771616 0x3c60338873070e 0x4760c2886f02be) (w 0x11f4381892100e9 0x21cc0c2811d0fb6 0xfd4628407580ce 0x12e4065811d803e)) (q (w 0x1f6a133c075074e 0x32c23e8e110736 0x18f40c280f08523 0x2d2a078c86f10a2) (w 0x147c43b842d0ac6 0xbcc2d180e50c26 0x6141d3801f1392 0x19c43983830702))) (q (q (w 0x396065886710de 0x1c94585861310ed 0x39443588d30dd6 0x21bc1c383830702) (w 0x99c433806710e6 0xa443be40e581e2 0x234c20d886b087a 0xe0c1c089690e0a)) (q (w 0x99c433806710e6 0x3c35f40e581ca 0x12643be8cdb0582 0x30fc2d1829b175a) (w 0x7c4e48a3504be 0x21dc0fb8075074e 0x1ca43a18b0b0a9e 0x99c43380f101ca)))) (q (q (q (w 0x21cc1c3838110de 0x6ea007c0cb00ce 0x259c194807711a6 0x1c1c3818ed9106e) (w 0x1f6c23e810f04b6 0xe0c1c0886902be 0x32c0338873070a 0x7c12f800f0c3a)) (q (w 0x19e065863d10a2 0x8440b18d3f0d7d 0x214412f806710ce 0x3c065863d003e) (w 0x106c648886a80cf 0x1d61c1838111a6 0x3e007806702dd 0x19e1c783dd02a1))) (q (q (w 0x32e00782af1075 0x39600786211075 0x32c31e815f10a1 0x6ee30a887681e3) (w 0x1854434845910ed 0x96e007883b0c42 0x168c439894d0375 0xe1c1c089c902ae)) (q (w 0x20ec0358867003e 0x32c31e8851001e 0x1bac4c6825a8377 0x219c0dd88231a0a) (w 0x1f6c1c1838100d6 0x21ac007883b01e2 0x187c065886f074e 0x20ea078c00f1076)))))) (q (q (q (q (q (w 0x219a0ddc00f0c3e 0x12bc03584c500ea 0x2c2c39489690e0a 0x21a41c283870702) (w 0x21bc30a887701ca 0x1d6007883b0376 0x119c1aa8d890ef9 0x14fc7708247031a)) (q (w 0x169c0338a47018e 0x3c4035801f10ce 0x6ec0658615074e 0x21cc007883b1046) (w 0xa94674406780ea 0x55c2d1887307aa 0x21dc52b886f1392 0x214412f86150c3e))) (q (q (w 0x32c033863d003e 0xe041c3800f1076 0x28d40b081d6801f 0xef42054067842a) (w 0x13f479e84390f3a 0x18f43fc8c8b086e 0x25a439586870862 0x35646fe87290e0a)) (q (w 0xe7c2a688dd0e76 0x12c716856303ee 0x39743108527001e 0xe9c2c4821500ce) (w 0x176c58a40758a8a 0x46c20540cb878e 0x39602585450b72 0x32e21c85630195)))) (q (q (q (w 0x68415a814b086d 0x18f420584490196 0x3c6293804b1c5a 0x37f45f781a91da5) (w 0x4946548949081a 0x18f472e80f1074a 0x158c2a283a714a2 0x3c6310804b1c5a)) (q (w 0x30041de87670f39 0x5643dd84370326 0x3c43fd80e512e6 0x38b43108527073e) (w 0x28d431e804b1cba 0x1e02072c545074e 0x10b421e8523016e 0x1c42108903073e))) (q (q (w 0xd5420440f1854a 0x57c756863506fa 0x26f40788da519b6 0x318c3a2873b11e6) (w 0x18842dc861500be 0xf944e485a31262 0xa942a283a718a2 0x1d4072825f0536)) (q (w 0x13dc266805e81e3 0x369466d877f0c2a 0x18846de887b10f2 0x27242d181551262) (w 0x49612f829b054a 0xe7c75788190fc1 0x10e44e1888b012a 0xa9407881251206))))) (q (q (q (q (w 0xa6c2d183e500e2 0x3144310893102aa 0x1d4072825f1392 0x1d62a283a70b72) (w 0x68c291839708d9 0x39655583bd082a 0x1742075c65901d5 0x97443040f186de)) (q (w 0x68e7358352824b 0x18f400f80750249 0x261a092ce2100d6 0xe9a0ddc1990652) (w 0x96e00f8e470c3a 0x102c15a801d1271 0x21640258e2d0c76 0x6a4007863d0f76))) (q (q (w 0x1e43bd8c37037e 0x10fc12d8e5d1c4e 0x12c255801f0202 0x18f40af818f074a) (w 0x380a03cc0710316 0x8647448e2100b6 0xa9415d82a10ef6 0x18842ae822306fe)) (q (w 0x21641d287bb003a 0x12c71684ab0c7a 0x7c0d78e5d0c76 0x18fc71041af801e) (w 0x147c30e8dfd085a 0x215c15881bf0112 0x38b431e801f035e 0x62c0c6815f0096)))) (q (q (q (w 0x299417c41af8c42 0x6bc43085a70d16 0x7c0af818f00f2 0x277203cc0710c7a) (w 0x1dec1628c47192a 0x255c1fa8e5d00ee 0x18f42d3861d0a62 0x6be00f804b00e2)) (q (w 0xf141c783b70985 0x31543fd84870766 0x1874025863d0582 0x7c298859b07ea) (w 0x96c532800c84b7 0xfd472e80770ef6 0x14c462080710b36 0x18f403c87d9003e))) (q (q (w 0xa84654821e84b7 0x23cc227421f874a 0xa9463182230e8a 0x12c71687d9043e) (w 0x388431e83a50f76 0x12f4284421f8b46 0xa461fa842b04cf 0xa7c3fd8cad1721)) (q (w 0x1dec10f82c118aa 0x96c1488e5d00ee 0x7c03886210c3a 0x1e43ec81af1c4e) (w 0x2e440b241af8c7a 0x1abc54a83a682cb 0x7c0808dcf07ea 0x6bc10fc0710c7a))))))) (q (q (q (q (q (q (w 0x2fa433b41af80f2 0x96e03888010e1a 0xa7e1d785070985 0x1cec2df8cb30b79) (w 0x33dc2b189d311ba 0xa865158881110a 0x2c045a58c910fc1 0x1f9c3f587ef0ac6)) (q (w 0x168c2d382a1010a 0x4047508c0500e2 0xe6401a80291262 0x3bc0aa84c300de) (w 0xf9403884ab053e 0x30fc309862107e2 0x58412d861d074e 0x1e400f83f5035e))) (q (q (w 0x8741198efa8053 0x2eac00440ef806e 0x3014077803f151a 0x313a01fc0710202) (w 0x37a400681398272 0x5541fe806f007e 0xac406784bb078a 0x1c40b0825b0052)) (q (w 0x18841fa83f100f2 0x18741d38c3f0c26 0xa0a014c01f035e 0x26b467b42838396) (w 0xc7c04282f6853f 0x314410c83a68543 0xfa173c93117d2 0xfe31082b1019e)))) (q (q (q (w 0x3dc09d813f01dd 0x31401f84c308fe 0x7ac11981550512 0x30fc31089f1043a) (w 0x30141d38a510b36 0xb9c080807913f2 0x1c40d7802902c2 0x18740138035003e)) (q (w 0x2bc23f8508807f 0x294413380370082 0x301401f861d074e 0xb9c080807913f2) (w 0x1c40d7802902c2 0xa40b08307003e 0x19da014c01f035e 0x1c340eb88011262))) (q (q (w 0xfd40b0803f80e2 0x1060af801f0a7a 0x10431e80e10ff5 0x11fc09d40418052) (w 0x91409c800880f3 0x184c19f861d0b02 0x2b6405f846708c6 0x38615885210a3e)) (q (w 0x1fc41508eb303a5 0x2d8c17740ef993e 0x1a410080ee8273 0xc2c64f861d0c26) (w 0xc2c0ca812901f2 0x40403880331476 0x554093801f0322 0x10b401480410242))))) (q (q (q (q (w 0x2dd4164800880d3 0x3840e580c100d2 0x28ec0c88101180a 0xc409080710066) (w 0xa40948127004a 0x554037801f0082 0x554141801f15b2 0x6440808c0501c2)) (q (w 0x48403880331476 0x4a409380250062 0x9600f80410052 0xc600f85ad1a9d) (w 0xff42844025804a 0x941a7864b0982 0xa402080331476 0x32a2012c071003e))) (q (q (w 0x1040938025074a 0x1e41fc40258052 0x2e00582b10a3e 0xa7412881f71d65) (w 0xd7415282b90ca6 0x7462b837f04e6 0x1dc3bd800b0816 0x88c2ae8e5d0326)) (q (w 0x169c4e68a951c4e 0x98451a859f074e 0x12ac31d87d9043e 0x941fd804f00e2) (w 0x1fe40258e2d003e 0x18f41d287bb10b2 0x58c012815d001e 0x2dfc058400b804a)))) (q (q (q (w 0x36cc40540258366 0x1572014c1cf03aa 0x3f40dd40338c3e 0xa9c17e82748083) (w 0x1a60b08e26809f 0x1be0b0848110c1 0x3aa03cc16116f1 0x22141c5807d0106)) (q (w 0x1a04036898d124a 0x61444a810f15f6 0x3a40738813019a 0x1e442581590fd6) (w 0x2212041c00f00d2 0x2252058c9250216 0x20c03680b1030a 0x5643f580e901ce))) (q (q (w 0x1a403c884b117a 0x1bc0a78159011a 0x1be476862c80d3 0x2aba03cc2010441) (w 0x1052041cc5711c2 0x3c12540b18386 0x33600787648183 0x1962070c00f0cad)) (q (w 0x3c4d740e7801e 0x3ae00786d681d3 0xa077c00f0c9d 0x3c48b4003801e) (w 0x4a600782028243 0x2f9a031c00f00c5 0x3c06a4195801e 0x6be007824e81ab)))))) (q (q (q (q (q (w 0x7fa0ddc00f04a1 0x3c6ce41c3801e 0x74e00784448397 0x8e20ebc00f08f1) (w 0x3c03041eb801e 0x3e007801c80c3 0x7601a802d0849 0x3a8a016c53700c1)) (q (w 0x362a030c9430b5e 0xd5a0ffc37b0576 0x15a46624203821e 0x87e02c805d07ee) (w 0x58c39881851471 0x54c046421f843e 0x91616e831c8473 0x10da11cc15d0471))) (q (q (w 0x1fa2125c16302ba 0x58c02e824b07de 0x92e1fb821f02ba 0x105c4c884cd1c6d) (w 0xfbc6e6804b1b96 0x54213816300ba 0x10ac1cc806b152a 0x8e402c83f7043e)) (q (w 0x11d4284405d8496 0x10ac127c3990406 0x2a5400a824b0472 0x87c02c83f700d6) (w 0x1ac0b1805d0aba 0x16469f8dec80b3 0x1765c8805903ba 0x18b2074c0ef01d1)))) (q (q (q (w 0x3ac210fc32b0bbe 0x32d418242398122 0xabc30f81248497 0x2dd44f283f884a3) (w 0x185412883a514a6 0x1e0508007055e 0x392c20081a30011 0x220d1c2150b6e)) (q (w 0x68c31a8c351862 0x97c14d80910056 0x1022004c215000e 0x241908615069a) (w 0xabc14d81a30c6a 0xac048800704be 0x169c0924007842a 0x2dd409240098c96))) (q (q (w 0xe9430f800906e2 0x1c49880051876 0x1eb2002c2af042a 0x6840cc88a3030e) (w 0x1e3f5847b0b52 0x351c004c3f500b9 0x61e21c8f328123 0x68e3d6838b0411)) (q (w 0x2b7a10ac2611b19 0x141207ec32d01fa 0x13a4290425196ea 0x23c0a5814c84bf) (w 0x227a130c18d04be 0x62a133c7890366 0x9860c6812704c2 0x39940c682b10a41))))) (q (q (q (q (w 0x62c130808f003e 0x23e0c28127031a 0x37e75780df0309 0x49e75484030359) (w 0x97e0c6825f011e 0x97c75783a50309 0x97c7578155011e 0xa1c0c7408f811e)) (q (w 0xf34213408f811e 0x1eec0c987d884bf 0x98616281008327 0x9ce1d2863d0569) (w 0x64e1d2863d0325 0x1482047c08f030a 0x37c2748275831a 0x23c0af80df024e))) (q (q (w 0x29c01c818a811f 0x37e1cc82088073 0x402093c4a7027d 0x10b45994283857e) (w 0x75e0eb8acc850f 0x2bea144c66516a9 0x77e08081df11c2 0x25b44c6821f0961)) (q (w 0x1d4080421f91fa 0xa866288100853b 0x24f212ac2bf04a9 0x73c14b42bf81c2) (w 0xdb463a42dd83a2 0xb1407842bd857a 0x43c029883c85cf 0x7fe0ff837c80a7)))) (q (q (q (w 0xbde62f8d631111 0x1c8217cc997155d 0x3aa182c1f501ce 0x237c777430789aa) (w 0x149a18ac6c10ef6 0xcfe0878321830a 0xd3644484911079 0x69469983591005)) (q (w 0x2b72070c0ef01c2 0xcf449640ef8656 0x187471841a591ca 0x5d423883b286af) (w 0x2dd461143598b4e 0xd64234827d06db 0x359c61143598c7a 0xdd613e8b751d8e))) (q (q (w 0x2bda1acc63d06b2 0x10e4364800f12c6 0x2b4426b81ca801f 0x135c18341cb8dd2) (w 0x1f459b8ad307ce 0x2f5c32981cb0376 0xdfc1af835d0572 0x1eec007807d98ae)) (q (w 0x187c41c8223074a 0x21943fc88590b12 0x218442988570872 0x6ee0b7863d06b2) (w 0x3c241f286f11835 0x5e46e782ad0b06 0x10b469a41cb8872 0xd661ef8090860f))))))))) (q (q (q (q (q (q (q (q (w 0x5e41aec3a502c9 0x5bc0dd805907ea 0x12441ba83148377 0x149c4298839021e) (w 0x18f430f861d1c5a 0x1e741e180fc862b 0x43c33a877b077a 0x214c43088390446)) (q (w 0x38b430e85270c7a 0x5bc0dd861f062a 0x5945df8e6e81fb 0x1641fa85210822) (w 0x16424b81648377 0x3f60bc80fd07ea 0x5bc07e81790325 0x5e4124806081fb))) (q (q (w 0xbdc4654061831a 0x14e457042499ac6 0x3f400f42f78a6e 0x390c409431582de) (w 0xef43d641cf839e 0xdd608082ad151e 0x6b21c0c4170a45 0x2c60c680b10dfe)) (q (w 0x38c403b843b137d 0x85c11c86210ef6 0x219442b88390ce6 0x166c1f2863d10a6) (w 0xc541d385a71c8e 0x120c1b84217803e 0x3b8451e836f1952 0x8e622585a7122a)))) (q (q (q (w 0xb143bd80771b71 0x1b044de83a50472 0x214c43288570922 0x85c13e8a5102f2) (w 0x166c1f28e47042a 0x18f418a83a70b4e 0xe9c4914077803e 0x1de00f8077062a)) (q (w 0xe9c09281cb0201 0x1f20e5c86110a6 0x3c0e588390446 0x214c21c83a50f76) (w 0x1fe442c8e2d0b12 0x1de18a807710c2 0xd72012c2bb0049 0x5e403b805907ea))) (q (q (w 0x1de00f840b0c7a 0x50a03ec12b027d 0xdcc63185c304ee 0x50e2b1832f0662) (w 0x6ea0e5c5a30725 0x1cd41b841bb883e 0x8565ba8ee1153a 0x59411483fd1db1)) (q (w 0x40403a8a350aba 0x6a46e489010eb6 0x6ec1d2863d074e 0x158c0bc801f03e6) (w 0x17e43258e211c4e 0xcdc3bd40758c92 0x192c2d18075077a 0x7cc0dd885306aa))))) (q (q (q (q (w 0x389c31e8179003e 0x19140e5851e80eb 0x335c31785f9098a 0x1b1436388fd13c2) (w 0x30220b2c56306f6 0xdd43bd85d50e8a 0xccc09283bd0202 0x1d40b282230352)) (q (w 0x214c10a8e270ac6 0xe9471081f30376 0x5e4716801f0c7a 0x114a03ac077062a) (w 0x9e43244077872a 0x4ec29141cb8c96 0x1d4157413b838a 0x192c1788e56838b))) (q (q (w 0x2bda10bc5a714a6 0xd540e542299932 0x8e62218e848397 0x227c3d483bd0f11) (w 0x9e61e9853e84ef 0x254a039c07301c1 0xda2070c5a704f2 0x13b41204279858a)) (q (w 0x20cc2c684de858b 0x2f8c10b85088667 0x3ad448a80f10232 0x149a08cc5a70762) (w 0x230403a81850216 0x42e0e2884f062a 0x71c10bc2e70201 0x169c1d8810b010a)))) (q (q (q (w 0x42e20c80751b96 0x9a442081970429 0x10642488053108e 0x6142938681131a) (w 0xc5403a88df0d82 0x14c19041c7849a 0x3732173c41900ea 0x5ec1738321867e)) (q (w 0x71403a810b038e 0xf7c0708ab48217 0x71e6e5888901c3 0x3ba070c0e10699) (w 0x3840368dcd05a6 0x1d40e381850a4e 0xf7c41840e1862a 0xc840c2852700a6))) (q (q (w 0x237c0bd817d00e2 0x1d408580e10d82 0x10e413d40e1838a 0xef44538249086a) (w 0x26445128d8b091e 0xe7c162828f0406 0x230443288cb109e 0x3840e28315116e)) (q (w 0x1c3c34189670832 0x22f2085c17b11be 0x71e26682691942 0x215c42086850589) (w 0x72c1de81fe851f 0x72e423884b0f36 0x218437382f517ad 0xb1456e837f10b2)))))) (q (q (q (q (q (w 0x81c0e5832b18ae 0xa408581c7051e 0x1c944f086c10e1e 0x1a0c46f88fd131a) (w 0x149c029817b0d02 0x71418a8419030a 0x42e2c480e100ea 0x4040528b6d1a75)) (q (w 0x11d41fa805d1126 0x1c45b6405d924a 0x249423a805d096a 0x2bec340898d00bb) (w 0x22240c28527021e 0x72e43288cb109e 0x214c6da80530589 0x2f5a0ffc075107a))) (q (q (w 0x372462b837f05fa 0x20e411188610dce 0x1a0447e88590ff2 0x212a103c8df0d82) (w 0x5ec340898d00ba 0x17419582c480bb 0x1d418a817b040e 0x10b4048405d8b12)) (q (w 0x356c0dd420795ee 0x1de424a83cc8377 0x5f403880731062 0x81c38c88f30d0e) (w 0x210c3fa81bb1082 0x43408781071072 0x61429381ff00ba 0x71418a810b0396)))) (q (q (q (w 0x176070817900ea 0xb4c1958add0a4d 0x372c0368dcd030a 0x17603a81c500ba) (w 0x2c92039c3b102a1 0x109c1cc8b0b0132 0xef43ce40758846 0xec41b740998ef6)) (q (w 0x2fea070c5a7111e 0x50404288e7023e 0xa94160823b0202 0x63425984c502e2) (w 0xe7c4a18971007a 0x23c0a4817902da 0x40410780c88217 0x1a1c0c08f3f00e2))) (q (q (w 0xf40c6810b0e0e 0x42e0bc894312e2 0x23c0a482af00a5 0x19142fc80b880a7) (w 0x26f42d188fd0e76 0x47e20d8b4b0dd6 0x1d442de8a630171 0x12d4381899313c2)) (q (w 0x47c1f2850908ea 0xe7c029810b085a 0x5b4047814910f6 0x53c0a983c91db6) (w 0x33e407088a311d2 0x250c046833d15ce 0x6840bc81931c6e 0xf32029c31500ba))))) (q (q (q (q (w 0x14c49280910606 0x64c0d08e371286 0x2942029c05d02f2 0x262c048ce7505e2) (w 0x2aac2908c89015e 0x64c0c683e30a46 0x14241f2811e8173 0x29dc1818563073e)) (q (w 0x4ec003842d0c0e 0x5240c68523077a 0x2e4003c08d011e 0x14c13b819300c2) (w 0x6740cc81a102f2 0x14c058831500ba 0x14e02e8179011a 0xdfa02ec091161d))) (q (q (w 0x7c442940618572 0x18619380608123 0x27b2058c04b00a5 0x2e61568a191506) (w 0x42e103891302f5 0x11b208fce8d1111 0x2d820a0c5231556 0xc120a9c42b170a)) (q (w 0xc0c284417183aa 0x1c3c46e8075079a 0x1d602c83f5040e 0x5e64ae8495015d) (w 0x8220c0c3a70d5d 0x31e4196819987d6 0x67629388650f3a 0x2224512811f1489)))) (q (q (q (w 0x1ca0e2c8851102 0x107a039c5a7028e 0xc33541cb9ab6 0xe42844003810e) (w 0xa2c73b403987ea 0xbdc13d40879442 0x131c21c8c5f073e 0x1ab40c741d58996)) (q (w 0xc6406886a883e3 0xa42068c493026a 0xe9c1a586af014e 0x7fe1cf81d6826b) (w 0xcb408180d11419 0x7fc06c87a91182 0x237447e81c50052 0x1c4433d86b91326))) (q (q (w 0x321428e87190e1e 0x6140e540298a4e 0x1e42b187ac81a3 0x7162b181a280f3) (w 0x4020e5c28d0439 0x294080420f84b2 0x86610c8100814b 0x402050c0a10201)) (q (w 0xb0c080421d8536 0x9ee14682ca84b3 0x40204ac0950201 0xa3416640a7814e) (w 0xa465118100851f 0x40214dc9b50201 0x309c08042b997d2 0xb0e62d81008583))))))) (q (q (q (q (q (q (w 0x402162cc350201 0x293408040118022 0xb3667781008597 0x391a173cce90201) (w 0xa3435742f1851a 0xbde51a810085eb 0x402182caeb0201 0x34080431589b6)) (q (w 0xc866208100801b 0x40214cc2990201 0x97408040198032 0xcde4e4810084bb) (w 0x4020abc1570201 0x1cdc080433d8d16 0x8461088100867f 0x402179c2f30201))) (q (q (w 0xd8408043118622 0x5d61468174869b 0x40204ec09d0201 0x6440804335866a) (w 0x56e0ad81008323 0x402045c08b0201 0x124080405f80be 0x95612a81008093)) (q (w 0x402145c28b0201 0x117c080409b8136 0x47608e810086bb 0x402033c0670201) (w 0x30940804125824a 0x30e14680c286c3 0x402002c0050201 0x11a408040398072)))) (q (q (q (w 0x466146811886e7 0x60216fc28d05bd 0x9e40804181851a 0xa36146837484f3) (w 0x4021baca710201 0x54c0804087810e 0x4060f8810082a7 0x10420a4c08f0291)) (q (w 0x23c40bc41f18606 0x364c4a1814f18ba 0x36c43ac8963040e 0x1f841898185002a) (w 0x1fac21b87e70ac6 0x3520a7c0530fde 0x328428b81490712 0x1d644de899312c6))) (q (q (w 0x3562b1862f0ea2 0x35426681850fbd 0x10dc0a787dd1d6e 0x1fbc3f087d10fd6) (w 0xc4c02980ed0fce 0x5e60298436829f 0xda615e82c306d1 0x250c15e8c6701e1)) (q (w 0x3c62d387e11b26 0x9e40c2835d0029 0x124436489630fc2 0x5e42d383b101e2) (w 0x14c3f78313029e 0x14a46ae801486bb 0x23741ae82f1030a 0xec407884910d82))))) (q (q (q (q (w 0xd643ee85a70626 0x1fbc3f3814f02f2 0x23bc28e40f180a6 0xd40da81b71bde) (w 0xa943188d250316 0x53e360870f06fe 0x62e0fb82a51a49 0x4d607883130269)) (q (w 0x380c6fe8c37031d 0xe9415a805b0472 0x217443088530ac6 0x3c431e832b10ae) (w 0x36e202dce2d026a 0x1b043bd89bd0016 0x2194429849104f2 0x23c4ab83e510ae))) (q (q (w 0xc4c1d382f10696 0x16e31e805b026a 0x1d60c280750029 0x215c02d82390ef6) (w 0x21942b183130446 0xb04043413590ba 0xc4c09a818d01ae 0x614718408781e2)) (q (w 0x219418982231662 0x2784591842881af 0x282c48c87570732 0x5240d98e191b62) (w 0x80415680d7011e 0x21941118563010e 0xc4c42b885d10c2 0x21e20c805b00a6)))) (q (q (q (w 0x1c3c28483991725 0x13341fa82071476 0x16c0c28015026b 0x6ce07880a70626) (w 0x19442168e950595 0x23a40c283f51062 0xcac02d81b31146 0xe20d9c0f1014e)) (q (w 0x6ce07881b3031a 0x258c0c282070029 0xcac18989390d92 0x1d040518134836b) (w 0x1a40c28059002a 0x3c402d8313036a 0xc1c5a240a38366 0x2fec47482ad1cf6))) (q (q (w 0xcac18980a31146 0x2db448c40a38366 0x5342b18201012e 0x25e195814b0356) (w 0x25c0a6c14b1d99 0xde204bc149099a 0x152c1ad872b11e6 0xbd40a585290f86)) (q (w 0x228c5fd88e9055a 0x6cc0518097113e 0x21c07883130656 0x12241b8864c812f) (w 0x34941e680550c6a 0x142410780350606 0x28ec0a581530ca2 0x29c0c283f51062)))))) (q (q (q (q (q (w 0x3c402d8313006b 0xe6471289b880ab 0x14a43e7854f06b6 0x1edc17a872b0296) (w 0xa02051c8cb055a 0x340405181b38296 0x21c04b88c100aa 0xae202ac0f10626)) (q (w 0x2547788c37022a 0xb8411c879d0ef6 0x21e42e80910ac6 0x1ae44a5818b06fd) (w 0x2c7c3ad834511e6 0x61400a84cd1b62 0x42048c32b0626 0x158c11c809102b2))) (q (q (w 0x3a443e340118656 0x6142ff814b0e32 0x220421c80f100b6 0xcac043801100aa) (w 0x154189828b00b6 0x3a143c1401181e2 0x32140cc40879386 0x286a04ac88b0f4a)) (q (w 0xe7c0438095186e 0x21ec47481851116 0x1541958011113e 0x1f2a008c0f100b6) (w 0x264c479814f0f6a 0x270c61b81c50e0e 0xf6c0c2801503fe 0x22143a080a10122)))) (q (q (q (w 0x228c4098069117a 0x16c195801110c2 0x3c4189828b00aa 0x56404d82b88023) (w 0x6340d8817f0582 0x4547788144810f 0xe7c04a82c11012 0x227c451887b11d2)) (q (w 0x23c0a4832b010e 0xa2c02a8011031a 0x26ea008c0f10626 0x4418980f10516) (w 0x14344de8120810f 0x1e443da80250d82 0x132c0a58c370f9e 0xa41cf81ff098e))) (q (q (w 0x16240438185002a 0x222421c88b71036 0x15446088cb114e 0x219418980f100b6) (w 0x75400a40258022 0x258c28e8029830a 0x1b1c36489bd13c2 0x1f3c15d8bed0d82)) (q (w 0x26ec61b814b0f22 0x16c2c48025144a 0x219407883130516 0x15444484391182) (w 0x6cc00888cb114e 0x86a008c0f10022 0x80406b89330692 0x24e43608907055a))))) (q (q (q (q (w 0x10e40c285fe804b 0x1b244b180251102 0x4402a805b1272 0x1e44c281a2810f) (w 0x24644e18c37117a 0x61400a839f03fe 0x2184195874107b6 0x3b3c45e80691026)) (q (w 0x21c0ae88850626 0x15402d832b01e2 0x9445140798022 0x16c1958079113e) (w 0xd144a540258022 0x1ae44298ebb00f3 0x24643ad839f11e6 0xcac2b182011b62))) (q (q (w 0x52c0d54087899a 0x244043814c8123 0x44012814901e2 0x1344074408780aa) (w 0x44403f84310992 0x239c65889190212 0x23a4156839f0e4e 0x227c4518bfb10f6)) (q (w 0xcac04388071136 0x15418980250292 0xa465040258022 0x1edc37887190e8a) (w 0x222443285890626 0x6cc46582ad1182 0x1540088025114e 0xd64008c05b01e2)))) (q (q (q (w 0x13341438af6804b 0x255c17485088053 0x541cf841b07ca 0x1c7c3654055830a) (w 0x254c59980cd0ac2 0xe7c02a842d0866 0x226c44f887b0f06 0x26f446e89630052)) (q (w 0x124413c86c10d92 0x169c2c480250656 0x16c0088185002a 0x56404d40558626) (w 0xec410b857e810f 0x16c00885a700aa 0xcf45ba800c80ab 0xa2c02a89bb0142))) (q (q (w 0x4413e80f10626 0x25602d818480ab 0xa444f8d5d10f5 0x258c0128095002a) (w 0xcac36086c911ba 0x14a42d383130922 0x256008805505e2 0x543db872b1ab9)) (q (w 0x222408c8185054a 0x25443288c106b2 0xbc4294805b0626 0x33d204ac01100aa) (w 0x36f475382bd0592 0xde437d862c812f 0x1cac46e88f30ea2 0x9f415280971aba)))))))) (q (q (q (q (q (q (w 0x24408c832b0292 0xbc42948149099a 0x1ae403c83788123 0x46439582a511e6) (w 0x227c5fd887b1aba 0xcac012809110ae 0x14a402d80f10626 0x524008805505e2)) (q (w 0x3846614025812a 0x942788281057a 0x16c008827d012a 0x1dcc17d873e8023) (w 0x19243d982ff0276 0x158c0b2835506b6 0xda410a40258fd6 0x6140dd87dd004a))) (q (q (w 0x1f9c3ec8011086e 0x156189805301da 0x2aac003805d08d9 0x64c06385230376) (w 0x154003c18d011e 0x15602987e70022 0xbc403b81a50429 0x6140dd87dd004a)) (q (w 0x3b43ec8011086e 0x14c3f380550626 0x4402987e7000e 0x4b41cb8146800f) (w 0x31e202acf2f0372 0x23f4237862f030a 0xdfc5a286c5085a 0x21843bd85630576)))) (q (q (q (w 0xc0c458405b90ba 0x356c4ae892502ca 0x20c42168b4480f3 0xd6c2b187710576) (w 0x1e631e8079127e 0x386c51d8b5701bd 0x61400a80790f52 0xe40df805b0c7a)) (q (w 0x52c18983a3014e 0xe61958011000e 0x26202dc1010695 0xe7c0ce812f1da6) (w 0x158c02d8185002a 0xc4c42e886110a6 0x774528405b8656 0x59203cc2c1081a))) (q (q (w 0x346c0d1864906aa 0x5642628b5700f2 0xcac1458aab0a42 0x18f40c28313002a) (w 0x1c008803900b6 0x19142cb85088123 0xd8468d84750522 0x1c7403c80d90142)) (q (w 0x1b040ac84c51326 0x273c62b8aab0a42 0x61400a80911102 0xc4c145805b0c7a) (w 0xe400880070296 0x1dec2b18ed280b7 0x1e642e886110a6 0x17e42d184d308e5))))) (q (q (q (q (w 0x192432587930ee2 0x2460b2835506b6 0x1eb40d184d316ad 0xcac03c832b0122) (w 0x17e451988148123 0x1e244bf82bb087a 0x22f444089cf1c36 0x18f40c280150122)) (q (w 0x16c0de81bf00f2 0xc4c0a5832b0072 0x34201cc011000e 0x5c4673405b8302) (w 0x6c02880d310c2 0xc2414a831b0692 0x25f448382011266 0xcac1bf86c111ba))) (q (q (w 0x2460f889248037 0x176202dc18100b6 0x389c2b1893911e6 0x2d5c0d18014812b) (w 0x3c9c1de8185098a 0x25400d82ad1522 0xcac2c483130402 0x298c252401b80b6)) (q (w 0x148c262842d12fe 0x24e436389e10a42 0x35a40e18bc2812b 0x6fc3d487890442) (w 0x241c4be8095037a 0x52c3608015139e 0x38844408939030a 0x6c42e88a9117a)))) (q (q (q (w 0xc4c01c832b00b6 0x85200dc011000e 0x4400d803980aa 0x61400a401b800e) (w 0xe942068e8e80b7 0xb6a04ac1f30c7a 0x98c28483010b2a 0x346c24e83b10c92)) (q (w 0x2aac02e840d015e 0x63404bc14b0a42 0x1c00d8095011e 0x4cc05a40078022) (w 0x5ac1cf843d0966 0x7f401a80631112 0x19f43368933040a 0xb544c189071326))) (q (q (w 0x1b0c363834905b2 0x40c6b482bb0d82 0x1ec43c8835b0f6a 0x6f40df80890f9e) (w 0x25c0a58015031a 0xc4c4658e2d030a 0x14c3f788650022 0x1c46088b71036)) (q (w 0x4400387ef0072 0x2cac754400780a6 0x9d427d8123035a 0x6e263802c8023) (w 0x63a003c04b000d 0x18f407e87d9013a 0xc140c7402d800e 0xdfc15282bb1bfa)))))) (q (q (q (q (w 0x1f641d287bb001e 0x2194111886110a6 0x3f42c4885910ae 0xc4c003802d0c7a) (w 0x1c07e8436805b 0xe630e8006806b 0x31e41e181030511 0x88c1df840d1c06)) (q (w 0xe400a802d10ca 0xb631e80350626 0xe9474782c1031d 0x18f4016818d006a) (w 0xd64b28028805b 0xd42484039802a 0x124430e8038806b 0x219411183130b4e))) (q (q (w 0xe6003831310ae 0x1c13e837306d9 0x52016c63d005a 0x81c1fa851d1bca) (w 0x215c007885306ae 0x258c43288590b12 0x40c10f40638d92 0x380c30e801518f2)) (q (w 0x1eec03181f3081a 0x218449c83a50d8a 0x10dc18988650446 0x18f400380fd005a) (w 0xb41d282b4805b 0x3f421b80950c7a 0xe2016c02d000e 0x19ba01cc02d0c7a)))) (q (q (w 0xb413e85a700aa 0x1c07e87d90072 0xe6139802d8c7a 0x1c07e80950fb1) (w 0x5bc31e8039005a 0x5740614007800e 0xb62d683f10c96 0x1362003c04b000d)) (q (w 0xc4c12640398b46 0x168c1d44007800e 0xd5405e40558cbe 0x1ac00c405580aa) (w 0x1c03587d680c7 0x18e003806300a6 0x18a047c0070ab9 0x638096)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,193128923104871765245213884422),(2,1058469619772219438),(3,1523767),(4,15772278918),(5,14429347855),(6,810742502202130478),(7,6510953098417758832383788214124573),(8,136904298446881),(10,14362787926),(11,129758144053362),(12,100066228879406),(13,33853797202363193859080249),(14,936862535503896711),(15,1917043),(16,15704932439),(18,326708459986402709008422275831184719347742),(20,871582634144947686614732570656),(22,1058458624857464879),(24,13758709875),(25,127006076198966),(26,4888645093207451722983338041335840),(28,61149295034321960945753504327458455586),(29,4169216388078162403342),(31,581894085043632815187193544719),(32,2914833287466688176153),(35,34155991682703462462791694),(36,9150517408498549981230),(37,2039994),(38,14508844018487257410486286),(39,2373319253934111589751169952899106),(41,16644522015),(42,75259838637619561412026400),(43,119309226369078),(44,1695883),(45,12214747222),(46,15772262514),(47,9150643509286304415790),(48,1441214006856851488),(49,13893058606),(50,1085481323139833991),(51,8670987630975894478894),(52,16107331696),(53,1695927),(54,1917106),(55,1400686012351053880),(57,74962293205220158688395378),(58,319899822453051930635319680836431027904544),(59,9150670557277851033714),(60,4868347819561014724207487043960864),(62,68009604453651418717520008),(65,36573216047057574356574222),(67,1008893737302343713),(68,9150598470542459920441),(69,1116995521522630702),(70,10604478497),(71,12483739763),(72,1058469621987401842),(74,1013412181410996257),(75,614089292179449681568855220338),(79,1292589724481404966),(82,113809051148334),(86,1053966022360031346),(87,14228750536),(88,1523743),(89,1058469622054068339),(92,4169432560860947283982),(93,36574175475925384050245657),(96,264949393471234821048244518918),(101,2454456322406842629050850762940448),(103,119311441690777),(104,8671005666267406917746),(106,20106885910747251165514141654466363426),(109,16442949781),(110,116560246309013),(112,1085496714155139186),(113,123709286916303),(114,1013412731234263193),(115,1841990940500246534),(117,1837523629186318408),(118,1116992773749678110),(119,4464503909245218193439),(121,93469830922286),(122,34155991763778153507840032),(125,1288047087694585875),(133,581894384839842749094849404950),(137,124807254859944),(139,710640149700285549333606301718),(140,72846451529339840897105967),(141,9150666050926625734753),(142,1017927327789506606),(143,9150512885652033036366),(145,136904298930380),(146,8855473085561743237166),(147,74054676404203765445607560),(148,255045873156951779398740230154),(149,123709622419609),(152,129754922918058),(154,71032029493983653818720288),(155,98968060395688),(156,100067571810419),(157,123709286490257),(158,131957100552306),(160,8855450578560132317328),(161,7464226349789387355821755966365730),(164,704545),(168,132506252411092),(169,69520872489714884996612142),(171,1085496717980688430),(173,8671010148971480932398),(178,68006541974352115557400608),(179,1117025214175772877),(180,132505379938511),(182,1035951070201561121),(183,1892466),(185,15705006227),(186,1085496716772376623),(187,2039922),(188,136351925387379),(193,1117016413384679539),(194,1761394),(195,63472774930821286742712334),(196,9150670554528199868616),(200,1058448726903808046),(201,102265185525793),(202,411077715827796721407849408258558233034758),(203,123707273224246),(205,4464359790207643672590),(207,12214255649),(212,1116994972370288697),(214,86871620321313),(215,14942074387581001416719),(227,58492968992901483835211836577024311318),(229,1035927981128998959),(230,247723820377620494),(231,1360219032015683619),(233,247617025176164644919093821456),(234,500954136914040568625366293155679532867616),(235,155185875094005305429377127048888541528096),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,581888338956181413760757661727),(240,1080987066475348001),(241,92918531571846),(242,95117554827398),(243,99515601338502),(245,279804675603033005058632851490),(246,9150670554527864299720),(247,1950106471098482719),(250,194621209395299),(252,86743637538542289527496718),(255,18943588268311194510422012578471624736),(257,3210102802481504583711),(259,106394143028113660692848672),(260,12618117929805699014681),(261,10847144912192706764806),(262,871577493332486215196691660830),(264,1040445324785672238),(266,9150670557278186717340),(268,127004801294382),(269,34154220687175000105730080),(270,96768433111086),(271,127243907144467899847467030),(272,11437526309087280939033),(275,15237370936289686577183),(276,7140002453970639841746503871152160),(277,1085466478256726161),(278,5030631862445970836595770831593519),(279,16443162803),(280,123708950913169),(282,1117024661197946937),(283,10994750418568285085706),(288,270246766115545110),(289,277330306866150144393750110242),(290,11437499269896189689875),(292,871584749913088770774127009824),(293,594279228830492691171216851059),(294,15704998070),(295,7453380869936952639519),(296,8892389089507538174006),(297,10994736881380184383498),(298,8892366574258851520558),(299,103366957998188231465033759),(300,132503030800430),(301,7600770207383070752783),(302,1080966727187955758),(303,954876934013198478),(304,132503030603822),(306,34153888569210582989979662),(307,1035951069262037025),(308,103367622153040725921095702),(315,1035883995830878224),(317,797231703320035375),(318,1974445),(319,12550856877),(321,132503030833198),(326,1080987608915763224),(327,131953274781743),(332,765704855117422638),(333,1062978718233223214),(334,71031992785139793660796974),(335,569514684466311547505743290383),(336,1058470170803527726),(337,34155954825249060334985233),(343,1499250),(344,129207717535959),(345,119311374565491),(347,102816485367922),(348,657603620183785518),(351,247603725700723652258024210438),(353,8892141388778313203742),(354,101716235460654),(358,8375664084310824402990),(359,6789194545579405934697),(366,166029410197518),(367,8671010159969348501551),(370,842271545871089778),(371,102816149749806),(373,102816350888050),(374,15235178610),(375,819754100241612915),(376,1085496717980680239),(377,129206375112750),(379,129207784005678),(380,26296202859673312393682958),(385,14295916658),(388,4464359791308229099552),(389,8265069173412978876431),(391,134704335839346),(392,103916399624238),(394,8597218666330316947502),(399,5030631862445306618670890688569376),(400,129207784284206),(409,279806791481530298336880934944),(410,8486434621845811585070),(411,1062978719843835950),(412,13097638680886774136866),(413,8855364983772758269967),(415,1085494515199189038),(416,1441182670238515217),(421,1117019165787865203),(422,1085466478256726062),(428,16175161551),(433,4464508412844845613088),(435,1950120765085311008),(439,132505379938449),(442,936862535235280942),(443,963870386419859479),(448,1053966021755666546),(453,8855473096552094556231),(454,119310904819827),(456,8486322015906839584791),(464,129207783759947),(467,15436898419),(469,113643491678320666228826199),(472,15839436914),(473,136355281272947),(476,569517707961641409315949715604),(477,846820507706706249576388157522),(478,15100747921),(479,129206979240051),(480,911198830801286066893874798640),(481,4464630027627306311705),(482,136355281313907),(485,124259109658738),(486,116562259992721),(491,1116979579207491614),(496,851283144514666529),(505,6936818044912748806259),(511,1013396787845799966),(514,299615645461887276137289482254),(517,123157785501792),(518,123708749635737),(519,257522661221303457866307723295),(521,111611974221965),(523,1053966021890269298),(526,1085484072321605767),(538,3579060206902842753046),(547,7626800098753644282063944331755574),(548,9150593984536695955545),(549,1117025214511390835),(550,1085491219483164848),(558,86869069840414),(562,1396146123604959254),(565,56523849616824346274431007),(571,2332724718724998253256490438705158),(578,842273197487636595),(581,14295728242),(582,16175161405),(584,11807001703885046210592),(586,129206912147570),(588,1657386792527716369),(592,2029367048982220685326),(593,1917111),(594,1657386792527724591),(596,93469629595694),(598,9150296712869919252510),(615,12618009843414642122777),(620,61146921975065661993044060364001869858),(622,56523849616806753081745422),(626,11806974655894640771104),(632,1117015862554853409),(640,1117015867454570648),(642,819754099772031030),(650,289712427268365146958739079202),(659,14362820694),(663,15705358563),(669,15705006261),(675,554652149554246349471216975904),(683,252227420206391313),(686,102266796138550),(701,1013424829015400495),(705,581900130225930512271197724686),(746,1950084479322415121),(767,871584749544235018415329902624),(788,5756041752418271371295),(794,131953543487632),(795,824246703410585742),(809,14315123789751604543522),(816,3514655),(820,34155733468823775514845216),(831,1950102072515100703),(834,1117015865104793657),(838,14794739135668052885538),(839,217710953578554),(840,219909976834106),(842,3186983),(845,3186987),(847,849263441162063704976221536281),(849,3481903),(886,184170345390094),(902,711649014735487006),(906,3023201),(909,3252579),(914,3449191),(915,31435871654542306642878486),(920,15704998003),(926,100949475365906288218857546),(928,1080944184179867760),(935,1116972981198831736),(972,1945617168411000880),(1016,136351656902713),(1017,34155991763778151293124625),(1019,819735405792378934),(1030,238048294338592),(1032,1445717610041311280),(1036,2914918868503589281806),(1042,247724370334834713),(1048,129206576603278),(1095,132506923434153),(1134,3383655),(1135,3383583),(1140,9150621011627119288416),(1145,3547457),(1147,2941215),(1148,252227969559552014),(1150,3449209),(1153,34156139261164601313984526),(1155,3383599),(1164,36573843430029008950460454),(1167,4464634531776756580384),(1170,15772303567),(1174,124806650757288),(1177,11142297321521979711530),(1179,3023151),(1180,1441214006924009504),(1181,14206428078128464511811598),(1185,123155906691105),(1187,1013423728900579470),(1190,299615645646426784365235789894),(1191,1771099123350495289358),(1194,911196410293036462894704099358),(1195,132506923581642),(1196,2213825479221526577166),(1201,3514721),(1203,3481935),(1204,3514703),(1206,3449143),(1208,123155906756641),(1214,3383607),(1216,11843201539279130247199),(1219,195611453197918226425913270294),(1222,3449175),(1223,2810143),(1225,3383639),(1231,3547439),(1234,9150593984536427307062),(1246,3383631),(1249,1080987069696835665),(1258,2066251526631850164238),(1262,9150670557827942449320),(1264,3481969),(1266,136355885244596),(1276,968387732895285383),(1283,129207784546474),(1294,36573843362457421347078166),(1295,1085495068646301872),(1298,136349642858551),(1299,4543715360910757142967413239840904),(1302,13208332681418425950255),(1305,1998957),(1307,15772434571),(1309,129206509420686),(1315,132506923581610),(1319,1998909),(1320,15772434637),(1321,16376537323),(1324,1121528809910419486),(1327,34154183771167204275593238),(1329,958573),(1330,1933493),(1331,132506252337312),(1344,1540205),(1349,132506252411087),(1352,131951059410991),(1367,10551929453568162258958),(1372,6715263390866586460175),(1374,3247018815222586794006),(1375,851278746468188298),(1377,128656954998988),(1388,15772115117),(1390,3209985700644520198175),(1392,13577312604388730871887),(1403,12987052816778589241376),(1404,15906521293),(1405,1288077325875019807),(1406,114363102478471),(1407,1657386792527921199),(1408,34156139369260888311283782),(1416,1080977165501472815),(1432,36574175471422334782791712),(1433,72846488431799447536992288),(1465,680011),(1466,16175161525),(1477,12618036865563303231567),(1492,1504313881341321230),(1494,16711639221),(1503,134705946730703),(1504,1450157),(1510,7637771781922016583734),(1514,222109201236019),(1528,129207784562858),(1529,129206173147179),(1530,11031603344631304355874),(1533,8486511180284925698087),(1537,711647911263723535),(1538,927828394320977935),(1539,12322888959833724805134),(1543,12617969311018801094687),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1558,810742502202261534),(1571,132506923630768),(1585,13577348635934797389872),(1586,13577348635934797389871),(1587,8892141388778314014750),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1602,1117015867252736089),(1604,1080981022584717456),(1609,127004197142558),(1612,8855364996965891448886),(1615,7600878300365559554063),(1616,12987016787981637378080),(1618,16711852220),(1624,108202698242195238399959087),(1633,1116991675178483832),(1643,13872496542763753201720),(1653,8486430102296889712670),(1658,927840490828922958),(1659,8486430115490425069607),(1663,963870386016215063),(1664,9150620988537844391975),(1666,12322780866295170981919),(1667,100949106358957323512569887),(1671,1441214007192444960),(1674,23878056036510077672480790),(1676,252227419736555537),(1681,129205167022126),(1684,747805852612901954708832616486),(1686,96768432947246),(1699,129206576603271),(1704,132506923409578),(1708,1657386792259280913),(1709,1035951623716331725),(1715,1085496718316142761),(1722,10551893420373096783894),(1739,1085496718316085393),(1743,1441182670641168413),(1745,29319661111355401872654367),(1752,13872496536165609562167),(1754,1117005969499996217),(1766,128655344189494),(1770,1058457524204880006),(1785,824246703410520199),(1802,842273747645841542),(1805,8486466127797655748697),(1811,131953878524016),(1813,9150666047630171045977),(1814,136351925076083),(1821,100949475365906288218857486),(1823,39881505204134218898388170430679998496),(1824,5608467799828595679289),(1825,1360149213027319846),(1832,255044967790932805512935850016),(1838,113262180851790),(1842,123155504037921),(1853,4169216388078565064718),(1871,1058472919917772935),(1875,1008919575892967457),(1876,86871888822305),(1879,123155906789409),(1881,2066283055127843823638),(1883,8855364983771751915550),(1895,8855473083357954695207),(1896,8855473083353726836775),(1901,1117015863494377505),(1904,16175161532),(1907,96768432914478),(1909,72846340893923491622494343),(1924,238046415151118),(1925,227051298873358),(1926,1085462078800461854),(1930,1058448728111824942),(1940,1058448727910498350),(1945,7747992842361058353166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564976 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1de204cc0b10fad 0x210403a89a50fe6 0x213c2b1819f00c6 0x1e6a03ac007030a) (w 0x149c05d8075081a 0x158c0478185005a 0x212c42787d7108e 0x18c0298007033e)) (q (w 0x38fa016c24d00d6 0x1ac01640759902 0x1c1ac8dcc805b 0xb7a016c06b005a) (w 0x1ac0168063011e 0xb6025806b049a 0x5e4031c6150131 0xabc3eb409b800e))) (q (q (w 0x18c04d800700a6 0x1c04c4063800e 0x217204ec2af0133 0x112472e80cb0c3e) (w 0x149c0168e2d0c7a 0x12c713808f0c42 0x28e0c280a18816 0x18c00cc0070031)) (q (w 0x2c605082af014f 0x211c0ff80551349 0x20e43fa883d1932 0x2c4050802d000e) (w 0xaba02ac0a30a4e 0x5bc02a80a38142 0x28c42540558142 0x210202ac00700aa)))) (q (q (q (w 0x2840038055055e 0x23e092808e80ab 0x1e40d481bd0305 0x18f4016805510ca) (w 0x276047809c80f3 0x27404782af0031 0x213c04481648033 0x6146e6804b012e)) (q (w 0xd6c423863d0132 0x212c41c81970f72 0xd9a044c055000e 0x255405c8745068e) (w 0x941eb83bd180a 0x1f743f58563055a 0x14c3f787e70fb2 0x26c00c802d00aa))) (q (q (w 0xef403a40258096 0x18846f9874f0a4e 0x940df815902ba 0x1e402a80190112) (w 0x12c04482af004a 0x1c2ae816e8033 0x6600c861f0032 0x62012c0470ee5)) (q (w 0xabc0cf40478326 0x64023800700ab 0x1f746028024808f 0x46c20582ae804b) (w 0x67c023818d1be6 0x101203ac0070032 0x18dc0388087055a 0x399427882671386))))) (q (q (q (q (w 0x5240c6802d1d4e 0x1d40038019033e 0x640238095008e 0x64003819f055e) (w 0x1c00c819f0c3e 0x37cc0ae8740808f 0x14c3f58069031a 0x1a60038019033e)) (q (w 0x1e340d3814b0f95 0x6402987eb00d2 0x1cc200cc04b008e 0x1c0a58033042a) (w 0xce02580630032 0x3841638a651259 0x373408c85a705e2 0xe7c0eb843b0ef2))) (q (q (w 0x640c28527134a 0x29c016883d0fea 0xcc00388391082 0x6410a8dcc805b) (w 0x1c423802d032e 0x6401982ae8033 0x1c02a803302de 0xd0c003c04b0066)) (q (w 0x17f42fd81ea8033 0x278466b83c10b7a 0x158c36286c711fa 0x1ffc43e887b09ca) (w 0x168c6da88851112 0xb600383a7066e 0x26f400a800b1835 0x2b84580873b073e)))) (q (q (q (w 0x2c47c40338ac6 0x77c1738015054a 0x348c42587eb046a 0x2c7854047800e) (w 0x77c27280150d82 0xcc42087e10d0a 0x2262019c0071d5e 0x1704005874503de)) (q (w 0x141c21c82a5030e 0x213c3f788a705ce 0xfd4023802d0066 0xcdc2d185a107ca) (w 0x348c1d381551d5e 0x3c272402d800e 0x227c007c7c70656 0x211c46088a91102))) (q (q (w 0xfd47578047005a 0x16241d385a102aa 0x772016c0071a46 0x54c0b082a1014a) (w 0x1c691833507ea 0x77c0c288788067 0xcc6da883d0fba 0xe7c02d4047800e)) (q (w 0x77c44a404b929a 0x212c0c287eb046a 0x13347284053800e 0xa6c1f28185002a) (w 0x1c02584390b46 0x6140ef80148097 0x1c42087e10d0a 0xe7c04f8afa80ab)))))) (q (q (q (q (q (w 0x12a40c281f7002a 0x12c42787ef00be 0x12e00380531a46 0x211c46088a9001d) (w 0x11c02980550096 0x1a3c757871b03ea 0x1c016858902aa 0xa7412e400f8032)) (q (w 0x10e4481402d800e 0xa94016889f1102 0x8741f283f500e2 0x19c2d085a31e52) (w 0x97469183a7066e 0x3c1578007001e 0xe9c1578032801f 0xb600383f50542))) (q (q (w 0xce41e8afb0fb9 0x11e00381610271 0x1c401f82990019 0x348c20d84211386) (w 0xe440bd403f800e 0xcc01f839f19d6 0xdf436088df137a 0xd941888161054a)) (q (w 0x54023835306aa 0x5541f28eaf0c26 0xe9c17b85a10642 0x1c016800f1a46) (w 0x3c30a800f02ee 0xce0aa8006801f 0x1a01fc2e3000d 0xd940034047856e)))) (q (q (q (w 0x15669180068097 0x1a02dc2e5000d 0x584003405f82c6 0x19e0af800680c7) (w 0x1a034c351000d 0xdac003407586a6 0x21e00c825280f3 0x1a044c2eb000d)) (q (w 0x64348408f869e 0x25e56c8006812b 0x1a04ccbad000d 0x3ca4003409b8796) (w 0x27e00c8d28813b 0x1a050c2cd000d 0xfcc00340a385ce 0x2c60988006814f))) (q (q (w 0x1a05ac337000d 0x3c5400340bd82ae 0x31e17980068187 0x1a066c113000d) (w 0xa8400340d38622 0x36626e800681af 0x1a06fc0190d3d 0x121400340e188d6)) (q (w 0x3c613f800681d3 0x1a07ec53b000d 0x644003410187c2 0x44e0b980068207) (w 0x1a08ac15b000d 0x124003408b8116 0x6600c82368093 0x1a08cc255000d))))) (q (q (q (q (w 0x3854003411d823a 0x1e07280068243 0x7a006c0f30019 0x1a403640e5801e) (w 0x3b9a092c00f01e7 0x16c052800d1782 0x39400780fd00da 0x612052c059024a)) (q (w 0x2dcc101412581ca 0x71c460839f0e7a 0x36d44c689670e1e 0x1a0434188df046a) (w 0x4b60878afb15ba 0x26942b1839f0665 0x213c423883d1092 0x352098c0151096))) (q (q (w 0x1fbc75b80ed099a 0x1fac3e887dd0fce 0xb4c098812d01ab 0x151a096c01500da) (w 0x1b4169812d0d0a 0x3c0928177002a 0x232052c0a501ca 0x128c05280e58066)) (q (w 0x95c444400f801e 0x269426687ef1182 0x1b2052c0150776 0x15400f412580aa) (w 0x1a60348124825b 0x49600783a70179 0x34c12c80cd148d 0xd3469640cd80ea)))) (q (q (q (w 0x334044c0470112 0x336034800f024a 0xb0c28280710335 0x3612c82a5001a) (w 0x1b2069c0cd003d 0x1a406680d30112 0x754650400f801e 0x3e033800e8113)) (q (w 0x472066c0df0411 0xc5450f40d3874e 0x4961de8772823b 0x30c6ea802b0985) (w 0x2fc23682d1079e 0xd2c158851f0a42 0x1684016800f017a 0xe9c05a8285140e))) (q (q (w 0xe9c2d080a30a0e 0x2f6096801f00c6 0x722061c02d01e5 0x2b409583d106ea) (w 0x4f420b8381015e 0x3c01981851ab6 0x1b2056c02d017a 0x46408e800d008e)) (q (w 0xb40618049015a 0x902006c0bd001e 0x4ac1bb80478fe2 0x1d142e0842d0a3e) (w 0x8bc3244049901a 0x318c3f740ad80ea 0x203402487450fce 0x5c2d180ad06aa))))))) (q (q (q (q (q (q (w 0x3c0c2805d00a6 0x15405182a5017a 0x148c09581c8802f 0xcc05a85c90a3e) (w 0x15405182611aa2 0x8c013809c8093 0x33ac1048794804f 0xddc02387d70fde)) (q (w 0x9c406807d0e0e 0x1d4081830d06aa 0x28417681dd125a 0x354415282590092) (w 0x3402f80630146 0x61400a811900aa 0x5e05e800f002e 0x192c1878af91585))) (q (q (w 0x17c0198abf0c92 0x3400b806d008f 0x18e2006c0e5017a 0x11b41ec82d1058a) (w 0x147c2908643017e 0x34b40918285015a 0x18c02a8a07016a 0x3400780d3003e)) (q (w 0x12400f4017874e 0x5dc1d3800f002e 0x212a006c067001a 0x390447c4017888e) (w 0x18a430a8cc3077a 0x78c15c80a9054a 0x1c3412d81e503ce 0xcc031805f0146)))) (q (q (q (w 0x154006800f000a 0x19c00684a3005a 0x364c0837a800b 0x35a007c32b05f1) (w 0xfd4031805f03ba 0xb603480050422 0x18741aa80830029 0x1fdc38681db00ea)) (q (w 0x1a4002874f04b6 0x1f82024c05f00c6 0x270c57b88410106 0xecc253807c80a7) (w 0x5042ca81c90c8a 0x1c64029824b0a12 0x18741aa8015101a 0xb1411f80a70abe))) (q (q (w 0x3a406382d10c6a 0x28c15280630066 0x1c40138103022a 0x864254802f0116) (w 0xb4024800500d2 0x2c44964027803e 0x28c1418a470b4e 0x140348027067e)) (q (w 0x140b780e5003e 0x1430880050c3e 0x24cc14f400580ce 0x9e1568e430526) (w 0xb600282ad0335 0x27a017c3bd10f5 0x52024c26f17ea 0x237451640538c26))))) (q (q (q (q (w 0x24e410d86c10bc6 0x2fd400c40558402 0xc9418b401984e2 0x414122405d85ae) (w 0x213c5408c6480d3 0x1d14425804b0132 0x27e40ec40759e12 0x28dc03183f517e2)) (q (w 0x329410085fe80fb 0x24c12f829700fa 0x2a442bd86a30e1e 0x5f44a7868311be) (w 0x23c12383f512ae 0x2fc40ec8d47085a 0x1f6002805f00c6 0x2c51d824f0029))) (q (q (w 0xe9c1fa807d00e2 0x169c047864a80fb 0xe42ce408b948e 0x91c016832506be) (w 0x9c49c8d0f055a 0x278400288bd0f8e 0x237c36086830d46 0x12d4156838a804f)) (q (w 0x80425082950bca 0xcc00281cd004e 0x43c1d3808b00fa 0x1a0c3518681131a) (w 0x652016c01515f6 0xab4030805d00d2 0x33dc43e87ff1a1e 0xb404280810676)))) (q (q (q (w 0x237c4b686a30d82 0x5457d86810d06 0xe9c045807d000a 0x3e406784c2805b) (w 0x8d40208eb30f5a 0x34141cc82ad000a 0xf9428386131622 0xa5414b82470b42)) (q (w 0x259c16e80270402 0x2c0be86830d46 0xcc0028a51005a 0x9e1d3808b00fa) (w 0x18472180491a1d 0x24dc2e0402d855a 0x91c21685a31266 0xfd45f88d470b36))) (q (q (w 0xa8c09287e08073 0x1e5402980051c76 0x1a94076832912d2 0x1f7410082951cf6) (w 0x10600282ad0072 0x390c01680191021 0x1cec0444019855a 0x1a94483896912c6)) (q (w 0xef43f08eb70032 0xc9c19483250f2a 0x1fc00a8ceb00aa 0x1f74020800b180a) (w 0x1c343f582ad0072 0x804031805f0116 0x9c3e887e30fce 0x662c483a7000a)))))) (q (q (q (q (q (w 0x362013c3a70115 0x212c423807505de 0x4d44274039800a 0x115c0478ca51082) (w 0x20c400a8bf1079a 0x1c40058c9f1572 0x1f5c01380630072 0x661d380050032)) (q (w 0x7a013c1d1039d 0x2ea428440198032 0x294c28f849f085a 0x1f7c01487e102a2) (w 0x169c3ee844b0c3a 0x258c36089bd14b2 0x9f478684910d92 0x2ccc11884ac8073))) (q (q (w 0xa43f0845502ea 0x169c002861d0fbe 0x30b46338d668083 0x1f7401c8c0316ea) (w 0x124436489630082 0x9f452c8f0d01da 0xe600c801f000a 0x106262812b0419)) (q (w 0xeca024ceb715ed 0x1dcc64484990b46 0x1fac02083bd0a3e 0xf0c52f40418fba) (w 0x104029c79506ee 0x18743ef80490fc2 0x258c14982470062 0x1b1c364890713c2)))) (q (q (q (w 0x3b43f789390d82 0x6401c87eb055a 0xc600c8611000a 0x27841498bf30949) (w 0xab436086c7120e 0xd0430880ec8083 0x10b404987730082 0x241da8d471476)) (q (w 0x7c002803107ea 0xc601c87eb0032 0x1243f083bd00a5 0x1fbc49c86c912c6) (w 0x2c3ef8c0501da 0xc400280390fd6 0x2201cc0190c22 0x1c401c80419d3e))) (q (q (w 0xc600c801f0062 0x359c770804b1985 0x126246837a8073 0x91c1aa80b1014d) (w 0xe4152829312b2 0x237c35186c10922 0x540878aaf0d06 0x169c13e80050c3a)) (q (w 0xe600f80310032 0x3b840258d9719e9 0x1401c8085180a 0x7c13e80310032) (w 0x6201cc0190c22 0x1344121404b8c3a 0xb5c465862d0c56 0x30644ea89390bba))))) (q (q (q (q (w 0x1b0434088fd021e 0x1362029caaf11be 0x1341aa826f1502 0xcac19282ad1a1e) (w 0x27843608053046a 0x2abc0e6868311be 0x15140258015021e 0x1401c80310032)) (q (w 0x47c266802e80ab 0x54362810f043e 0x22246da800b06fe 0x1540428c051622) (w 0x2e00280390062 0x2c017c6110031 0xe603880408017 0x293a02acbbf1465))) (q (q (w 0xe3409f8d0f01b6 0x2894019802b0046 0x1041df8323046a 0x2c2a280530012) (w 0x9c46f86c1005e 0xc455786830d46 0x6400f804b002a 0x6400f8039000a)) (q (w 0x7c00583590016 0x82c00080868017 0x9bc32986950d36 0x25640268225065e) (w 0xeca000cd1513aa 0x12642d1851f1912 0x8a442083bd0ef2 0x187400a800119fe)))) (q (q (q (w 0xab478487190e8a 0x15c2c485451096 0x20f442788430fea 0x15440454023800a) (w 0x1400082a5188e 0x942015c5890a8a 0x223c12840319ace 0x49a020caf7085a)) (q (w 0x5442828a53047a 0x15c47c832316ea 0x540208841054a 0x3c2438c884f012e) (w 0xac07c8cff0062 0x327c01180970c3a 0x1fd43eb8005107a 0x213c00c801f1086))) (q (q (w 0x1292011c00b005e 0x210421680e300aa 0x1d1400482071a8e 0x1f5c0028f090e32) (w 0x54017884f003e 0x2c00c80230c3a 0x241ac884a8013 0xe40058023003e)) (q (w 0x2600c801f0046 0x884269832d00dd 0x39c0838abc8017 0x142c22080eb08ee) (w 0x13341248af70a1a 0x8e30f80088033 0x22015c6210011 0x1334065402f8c2a)))))))) (q (q (q (q (q (q (q (w 0x19142d189028063 0x61c2c189e507ca 0x2bfa01cc0850872 0x1bc43a28d050742) (w 0x227c4458f09073e 0x38401f803911d2 0x1415683a7010a 0xf0453183aa8073)) (q (w 0x62025c7450eb6 0x343c03d81430e2a 0x2cc402588f31e12 0x1efc08d84cd0026) (w 0x1ffc43d888910f2 0xab401c888110fa 0x4e0198589000a 0x1c1c6838b731715))) (q (q (w 0xcbc6cf40198de2 0x22f478480188073 0xcec44288951c56 0x8c00480050026) (w 0x147a009c02f0056 0x301c1f2842d0566 0xf1428f40199a0e 0x2bfc2e185a3085a)) (q (w 0x22442b18f090e8a 0xb3a025c2ad1132 0xef40218d59051e 0xec3d482770646) (w 0x3c24000874501fe 0x144440588a91182 0x60028085055a 0x400cc6ed0031)))) (q (q (q (w 0x48409b82130096 0xc4c04280e1007e 0x1e62000c00501e2 0x147c602842d1e12) (w 0x2ec3d080b3077a 0x220444488790ac6 0x162400282ad0002 0x17c017802b0046)) (q (w 0x22f2000c0130012 0xcec44288950032 0xac01180050002 0xc43f740018026) (w 0x2431087df0c2a 0x1fac3ee80230fce 0xffc01240138002 0x1f7c05d8ceb0f2a))) (q (q (w 0x18543f786210ac6 0x1fac15680230fce 0x4c3f080050012 0x9a2000c01f0002) (w 0x2009cd75131e 0x7c01183a70116 0x3aba000c00900d6 0x400880098066)) (q (w 0x660198ea88023 0x24000818d0306 0x1e82000c0110002 0x2004ccf708ca) (w 0x460bb800180ce 0x61200fc001055d 0x40b740238002 0x212c76782f8804b))))) (q (q (q (q (w 0xc7c33487eb0676 0x5bc4b887f1045a 0x140118015190a 0x122015c0110002) (w 0xbe6ba88df0d82 0x33ac3f780df099d 0xc63ca87e10fae 0x22241d8836f1665)) (q (w 0xc468c802f0efe 0x541bb8c85004a 0x25c401585a70046 0x443f88001000a) (w 0x261c76889d48057 0x12b408f8c7f010a 0x327c0428008805f 0xab436089d512fa))) (q (q (w 0x3b3c00740099272 0x2419d88cb1096 0x1f9c59887ee8013 0x1fc401780090fd6) (w 0x404245813a8013 0xbe000808d035a 0xddc01780730011 0xac0128023002a)) (q (w 0xabc0088001000a 0x11c01040098002 0x8c00a80090002 0x2603380090946) (w 0x264c25884751249 0x232a015c0150d82 0xac49c87eb0216 0x32141bb8015045a)))) (q (q (q (w 0xabc00280110fe2 0x8c00480250002 0x3ec0d78bd48057 0x1ea4258849313aa) (w 0x80470d891f0fce 0x5c18c831b1a02 0x25f44c988fd004e 0x1b0436288df120e)) (q (w 0x1fc41bb82ad1272 0x1c44a34017802a 0x334007878d0732 0x1eb44658ecf1a32) (w 0x1fc400b87eb1096 0x541bb802b0022 0x415780050046 0x1fba007c009004a))) (q (q (w 0x169c3eb87e1006a 0x241ac800e804f 0x124c17e8514801f 0x2c15382a9181e) (w 0x209400684d301be 0x22bc40988cb1d9e 0x5c3f5884b0f5a 0x1401280110fe2)) (q (w 0x41578023002a 0x16c2be8eea8017 0x9f401080fd026e 0x5a40c480590002) (w 0x14bc00580150136 0x241578025001e 0x4401185010002 0x2dc01981c8802f)))))) (q (q (q (q (q (w 0x140c22683d10852 0x14bc0118a8b0136 0x5c20b816714ce 0x940048001001e) (w 0x19c00c800b0022 0x34040858bfa8013 0xc2c13288a28017 0x33da007c7e117f6)) (q (w 0x5e6d189d5010a 0x22f455788f71459 0x663f5833b0716 0x7d413683250671) (w 0x7e449d8d15130e 0x22bc00c810f155e 0xcec40988851d9e 0x6600280010fd6))) (q (q (w 0x36d41958d011a29 0x43c00782ad002e 0x1f82007c015000a 0x5400c800f01aa) (w 0x942c480010046 0x101400a400f8022 0x211c64f82ad1932 0x614427884b107a)) (q (w 0x4002800f1082 0xb2007c011004a 0x3acc35186c1064a 0x206c465868311be) (w 0x140858afb116e 0x3aca010c10f0b12 0x43c00580210d0a 0x2e0118015000a)))) (q (q (q (w 0x1fac3f784cd1661 0x8607687e10fce 0x158c07a842d15f9 0x269442588470fee) (w 0x840058841109e 0x1640318023002a 0x94002800f07ea 0x13c316400b8022)) (q (w 0x13340418db1002e 0x73421a88c10656 0x35d434088fd010a 0x6c259400f821e) (w 0x8041cf8cb1130e 0x11d4799842f001e 0x1a044c68725014a 0x43c00280851aea))) (q (q (w 0x1234006400f802a 0x140078db519ee 0x2c01180150b72 0x21ea006c0250022) (w 0x343428bfb130e 0x8c00a8005021e 0x9a006c0250022 0x8c00a800d01da)) (q (w 0x89a006c0110016 0xa4599870f085a 0x1a341358040801f 0xcbc33f80950e32) (w 0x142d3800f0662 0x210c3fa85890002 0x269441e8847073e 0x343eb8841109e))))) (q (q (q (q (w 0x440128023002a 0xabc00583590016 0x3264202400b8002 0x20f44238c9f055a) (w 0x36420884f1096 0x2222007c66115f5 0xc6a00bcd011a2a 0x1b04042897d19ee)) (q (w 0x5c195893913aa 0x9ec4ee4017855a 0x400285a700ee 0x6e0128009077a) (w 0x43c00280170031 0x40688090802f 0x10f42024019804a 0x211c3bc884b107a))) (q (q (w 0x646028017109e 0x25c012801b051a 0x141de8185002a 0x1624004812f0002) (w 0x2bf200bc0110016 0x1254031870d01c6 0x6600083f500b2 0x25c151801b0fd5)) (q (w 0x6143b98011002a 0x1f5c0048005077a 0x1f740008c930fce 0xabc00b800b0032) (w 0x101c0e9400b8002 0x13244f08c650b86 0x2874207839d0d6a 0x2fec47487270636)))) (q (q (q (w 0xab444d802502da 0x2ac08781a10656 0x3b6c0a4819f1286 0x1e477081e10022) (w 0x5e002800b011a 0xa5449980510005 0x444084839f133e 0x36c450e89190eb6)) (q (w 0xab426682010ac6 0x324c3f087e701da 0x3b840f080170fa2 0x1403c80111db6) (w 0x250c0558001011a 0x1c0058149033e 0x2c0c6808d003e 0x13341b140038012))) (q (q (w 0xc7400786b6800f 0xb4c08780051a02 0x1b416980ef00da 0x940018023002a) (w 0xe4094400b8022 0x237c15383e90d82 0x5f447c88190f72 0x327c42488430066)) (q (w 0x20f40098107073e 0x211c008884f1082 0x61400a8005004a 0x3e00180010016) (w 0x20644a783e9057d 0x7ec007832f0182 0x327c42488430fea 0x4c083810d073e))))))) (q (q (q (q (w 0x444278841107a 0x540028025108e 0xc000800b030a 0x8ac1b785d2801f) (w 0x155c48c87790ac2 0x20f41cf89a5109e 0x44006809b108e 0x140058185002a)) (q (w 0x3f400080250a5e 0x36007800300da 0x25a42a785910841 0xa5c35086a50e4a) (w 0x34198832f0182 0xc4248843001e 0x41c086839f193e 0x213c420883d0026))) (q (q (w 0x1401288470022 0x40058185002a 0x3e08b817a801b 0x31406481c10825) (w 0x72c00e823303d2 0x4e004803d000a 0x13fc1dc803301ed 0x5e00480010606)) (q (w 0x14241f6809b015d 0x3e401b83ad002e 0x2f3401e8013001e 0x1fcc191842d0ef2) (w 0x142b18b3101ea 0x213c420852f0012 0x6144d28015108e 0x1b402d811301fa)))) (q (q (q (w 0x289a007c0590002 0x174c11d803301ba 0x11413e85050afa 0x5a420e818900ca) (w 0x16c007884b0136 0x14bc004806d01fa 0x2c0088003004a 0x3600680590002)) (q (w 0x80401180070029 0x1b416980250fce 0x1fbc00187d7000a 0x1e008800d0fc2) (w 0x39400380030945 0x31942c780b8800f 0x11a006c0050ac6 0x54409584f903da))) (q (q (w 0x17543a2800d1096 0x1de455c884f108e 0x26c008800b1092 0xef40368001000a) (w 0x1c012852f0012 0x80422e400b8006 0x4415587ef0612 0x2c3eb83bd0ee6)) (q (w 0x4002806d05a6 0x39400380030012 0x3380030946 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h59 h61 h77 h95 h96 h97 h109 h110 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564976 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3994,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,(R u34 Z1910 34),(R u126 Z2992 126)⟩,⟨⟨Z317,Z4108,Z317,Z317⟩,(R u82 Z1113 82),(R u109 Z2096 109),Z3463⟩,⟨Z521,(R u82 Z1319 82),Z2272,Z3719⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2694,Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R (R Z1984 u47 47) u55 55),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3539⟩,⟨Z547,(R Z1388 u95 95),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3774⟩,⟨(R u32 Z787 32),Z1764,(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,(R u82 Z1011 82),Z2028,(R (R u61 (R Z3149 u45 45) 61) u62 62)⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,Z1214,(R u123 Z2212 123),Z3614⟩,⟨Z616,(R Z1445 u96 96),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z814,(R u34 Z1802 34),(R (R Z2883 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1065,Z2054,Z3337⟩,⟨(R u77 (R u65 Z443 65) 77),Z1260,Z2252,Z3661⟩,⟨(R u109 (R u77 Z663 77) 109),(R Z1525 u62 62),Z2647,Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u61 Z2929 61),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u34 Z1922 34),(R u126 Z3004 126)⟩,⟨⟨Z328,Z4112,Z328,Z328⟩,(R u82 Z1121 82),(R u109 Z2109 109),Z3488⟩,⟨Z528,(R u82 Z1328 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3726⟩,⟨(R u77 Z761 77),(R u34 Z1723 34),Z2700,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z348,Z4141,Z348,Z348⟩,(R u32 Z1187 32),(R Z2166 u110 110),Z3553⟩,⟨Z558,(R u32 Z1400 32),Z2488,Z3791⟩,⟨Z792,Z1777,Z2782,Z3934⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,Z1025,Z2039,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,Z1227,Z2226,Z3618⟩,⟨(R u77 Z647 77),(R u61 Z1465 61),(R (R Z2615 u55 55) u59 59),Z3843⟩,⟨(R Z824 u96 96),(R u34 Z1813 34),Z2901,Z3956⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,Z1075,Z2058,Z3359⟩,⟨(R u77 (R u65 Z450 65) 77),Z1274,Z2256,Z3680⟩,⟨Z690,(R u126 Z1535 126),Z2656,Z3872⟩,⟨(R u82 Z906 82),Z1868,(R u123 Z2941 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4008,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z950,(R u98 Z1937 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z332,Z4118,Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3495⟩,⟨Z532,(R u82 Z1334 82),Z2435,Z3760⟩,⟨Z779,(R u98 Z1737 98),(R u61 Z2717 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z986 18),Z2014,(R u123 Z3099 123)⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,(R u32 Z1196 32),(R (R Z2193 u47 47) u59 59),Z3572⟩,⟨Z574,(R u32 Z1412 32),(R Z2538 u97 97),Z3799⟩,⟨(R u32 Z796 32),Z1789,(R u126 Z2793 126),Z3938⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,Z2043,Z3318⟩,⟨(R u1 Z415 1),(R Z1234 u96 96),Z2231,Z3633⟩,⟨(R u77 Z652 77),(R u77 Z1490 77),(R u123 Z2622 123),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,(R u18 Z1083 18),Z2062,Z3417⟩,⟨Z486,Z1288,Z2261,Z3688⟩,⟨(R u77 Z702 77),(R Z1547 u96 96),Z2671,Z3896⟩,⟨(R u82 Z912 82),(R u109 Z1886 109),(R u123 Z2952 123),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,Z1958,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3506⟩,⟨Z543,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨(R u32 Z783 32),Z1746,Z2745,Z3922⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4034,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),Z2019,(R Z3123 u128 128)⟩,⟨⟨Z388,Z4150,Z388,Z388⟩,(R u32 Z1200 32),Z2200,Z3579⟩,⟨Z612,Z1429,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z807,(R Z1796 u97 97),Z2859,Z3944⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4057,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,Z1053,Z2047,Z3327⟩,⟨(R u65 Z434 65),Z1247,Z2242,Z3642⟩,⟨(R u109 (R u77 Z657 77) 109),(R u32 Z1502 32),(R u123 Z2634 123),Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R u61 Z2917 61),Z3965⟩⟩,⟨⟨⟨Z310,Z4103,Z310,Z310⟩,(R u18 Z1095 18),Z2068,Z3437⟩,⟨Z512,(R u18 Z1299 18),Z2267,Z3699⟩,⟨Z724,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2690,Z3901⟩,⟨Z922,Z1894,Z2965,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u34 Z1911 34),(R u126 Z2997 126)⟩,⟨⟨Z318,Z4109,Z318,Z318⟩,(R u82 Z1114 82),(R u109 Z2097 109),Z3464⟩,⟨Z522,(R u82 Z1322 82),Z2273,Z3721⟩,⟨(R u77 Z751 77),(R u34 (R u1 Z1666 1) 34),Z2696,Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨⟨Z344,Z4137,Z344,Z344⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3540⟩,⟨Z551,Z1394,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3784⟩,⟨(R u32 Z789 32),Z1768,Z2753,Z3929⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u82 Z1012 82),Z2031,(R u126 Z3221 126)⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,Z1215,(R Z2218 u111 111),Z3615⟩,⟨Z617,Z1447,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z816,(R u34 Z1803 34),(R (R Z2884 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,Z1070,Z2055,Z3339⟩,⟨(R u65 Z446 65),Z1262,Z2253,Z3668⟩,⟨(R u109 (R u77 Z664 77) 109),Z1532,Z2652,Z3869⟩,⟨(R u82 Z901 82),Z1850,(R u61 Z2930 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4005,(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,(R u34 Z1924 34),(R u126 Z3010 126)⟩,⟨⟨Z329,Z4115,Z329,Z329⟩,Z1126,(R Z2114 u97 97),Z3489⟩,⟨Z529,(R u82 Z1329 82),Z2342,Z3745⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u61 Z2705 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u32 Z1190 32),Z2170,Z3559⟩,⟨Z562,(R u32 Z1401 32),Z2513,Z3792⟩,⟨(R u32 Z793 32),Z1778,Z2783,Z3935⟩⟩,⟨⟨⟨Z187,Z4046,Z187,Z187⟩,Z1027,Z2040,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,(R Z1229 u96 96),Z2228,Z3619⟩,⟨(R u109 (R u77 Z648 77) 109),(R (R Z1468 u13 13) u31 31),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R Z826 u96 96),(R u34 Z1814 34),Z2904,Z3957⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,Z1076,Z2059,Z3384⟩,⟨Z472,Z1280,Z2257,Z3683⟩,⟨(R Z692 u13 13),(R u126 Z1536 126),Z2664,Z3875⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),(R u123 Z2942 123),Z3977⟩⟩⟩,⟨⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z951,(R u98 Z1938 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z333,Z4119,Z333,Z333⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3496⟩,⟨Z534,Z1341,Z2446,Z3761⟩,⟨(R u32 Z780 32),(R u98 Z1739 98),(R u61 Z2718 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z2015,(R u123 Z3100 123)⟩,⟨⟨Z378,Z4147,Z378,Z378⟩,(R u32 Z1197 32),(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨Z580,(R u32 Z1413 32),(R Z2539 u97 97),Z3800⟩,⟨(R u32 Z797 32),Z1790,(R u126 Z2794 126),Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2044,Z3319⟩,⟨(R u1 Z420 1),Z1235,Z2233,Z3635⟩,⟨(R u109 (R u77 Z653 77) 109),(R (R Z1495 u95 95) u125 125),Z2623,Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨Z302,Z4095,Z302,Z302⟩,(R u18 Z1087 18),Z2063,Z3420⟩,⟨Z497,(R u18 Z1290 18),Z2262,Z3690⟩,⟨(R u77 Z703 77),(R u32 Z1617 32),Z2673,Z3897⟩,⟨(R u82 Z914 82),(R u109 Z1887 109),(R u123 Z2953 123),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4013,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z340,Z4133,Z340,Z340⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3517⟩,⟨Z544,(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3765⟩,⟨Z784,Z1751,(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4036,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1007 82),Z2020,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z395,Z4153,Z395,Z395⟩,(R u32 Z1202 32),(R u123 Z2204 123),Z3596⟩,⟨Z613,Z1440,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z808,Z1799,Z2878,Z3945⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,Z2051,Z3328⟩,⟨(R u77 (R u65 Z437 65) 77),Z1248,Z2245,Z3644⟩,⟨(R u77 Z658 77),(R u32 Z1503 32),(R u123 Z2635 123),Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R u61 Z2918 61),Z3967⟩⟩,⟨⟨⟨Z314,Z4105,Z314,Z314⟩,(R u82 Z1103 82),Z2080,Z3439⟩,⟨Z513,(R u18 Z1303 18),Z2268,Z3704⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2691,Z3902⟩,⟨Z924,(R u109 Z1898 109),Z2968,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u34 Z1916 34),(R u126 Z2998 126)⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,(R u82 Z1115 82),(R u109 Z2102 109),Z3465⟩,⟨Z524,(R u82 Z1323 82),Z2274,Z3722⟩,⟨(R u77 Z752 77),(R u34 (R u1 Z1668 1) 34),Z2697,Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4022,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z972 18),(R Z2006 u111 111),Z3071⟩,⟨⟨Z345,Z4138,Z345,Z345⟩,Z1182,(R u98 Z2158 98),Z3542⟩,⟨Z555,(R u32 Z1395 32),(R (R Z2486 u111 111) u128 128),Z3787⟩,⟨Z790,Z1769,(R Z2778 u62 62),Z3931⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,Z1021,Z2033,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1218,Z2223,Z3616⟩,⟨(R u77 Z645 77),(R u61 Z1454 61),Z2594,Z3832⟩,⟨Z818,(R u34 Z1810 34),Z2897,Z3954⟩⟩,⟨⟨⟨Z255,Z4063,Z255,Z255⟩,Z1072,Z2056,Z3341⟩,⟨(R u65 Z447 65),Z1268,Z2254,Z3670⟩,⟨(R u77 Z665 77),(R u126 Z1533 126),Z2653,Z3870⟩,⟨(R u82 Z902 82),Z1852,(R u61 Z2931 61),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,Z1929,Z3015⟩,⟨⟨Z330,Z4116,Z330,Z330⟩,Z1129,Z2117,Z3491⟩,⟨Z530,(R u82 Z1331 82),Z2344,Z3756⟩,⟨Z777,(R u98 Z1735 98),(R u61 Z2708 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z984 18),Z2011,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z363,Z4144,Z363,Z363⟩,(R u32 Z1191 32),Z2179,Z3560⟩,⟨Z564,Z1404,Z2525,Z3793⟩,⟨(R u32 Z794 32),Z1779,(R u126 Z2787 126),Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4047,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,Z2041,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,(R Z1232 u96 96),Z2229,Z3620⟩,⟨(R u77 Z650 77),(R u77 Z1479 77),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R Z827 u96 96),(R u34 Z1815 34),(R (R Z2906 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4088,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1077 18),Z2060,Z3395⟩,⟨(R Z483 u2 2),Z1282,Z2258,Z3684⟩,⟨(R u77 Z698 77),(R u126 Z1545 126),Z2665,Z3881⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),Z2946,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4010,(R u1 Z90 1),(R u1 Z90 1)⟩,Z960,(R u98 Z1943 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3498⟩,⟨Z539,Z1349,Z2448,Z3762⟩,⟨Z781,(R u98 Z1740 98),Z2732,Z3919⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z2016,(R u123 Z3101 123)⟩,⟨⟨Z379,Z4148,Z379,Z379⟩,Z1198,(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨Z588,Z1423,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z804,Z1791,(R u126 Z2799 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,Z2045,Z3324⟩,⟨(R u1 Z421 1),Z1236,Z2235,Z3639⟩,⟨(R u109 (R u77 Z654 77) 109),Z1500,Z2624,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R Z2911 u128 128),Z3963⟩⟩,⟨⟨⟨Z308,Z4097,Z308,Z308⟩,(R u18 Z1089 18),Z2064,Z3422⟩,⟨Z498,(R u18 Z1293 18),Z2265,Z3691⟩,⟨(R u77 Z705 77),(R u32 Z1623 32),Z2680,Z3899⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1892 109),(R u123 Z2954 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,Z965,(R (R Z1982 u47 47) u55 55),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z341,Z4134,Z341,Z341⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3524⟩,⟨Z545,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3769⟩,⟨(R u32 Z785 32),Z1754,(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z172,Z4038,Z172,Z172⟩,(R u82 Z1008 82),Z2021,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z396,Z4154,Z396,Z396⟩,Z1211,(R u123 Z2210 123),Z3602⟩,⟨Z614,(R Z1442 u96 96),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨Z810,(R u34 Z1800 34),(R (R Z2880 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4059,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1063,Z2052,Z3333⟩,⟨(R u65 Z440 65),Z1251,Z2247,Z3649⟩,⟨(R u109 (R u77 Z659 77) 109),(R u32 Z1512 32),(R u123 Z2640 123),Z3865⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u61 Z2919 61),Z3969⟩⟩,⟨⟨⟨Z315,Z4106,Z315,Z315⟩,(R u82 Z1107 82),(R Z2089 u45 45),Z3452⟩,⟨Z518,(R u18 Z1306 18),Z2269,Z3706⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2692,Z3904⟩,⟨Z926,(R Z1901 u97 97),Z2969,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u34 Z1917 34),(R u126 Z3003 126)⟩,⟨⟨Z322,Z4111,Z322,Z322⟩,(R u82 Z1120 82),(R u109 Z2103 109),Z3467⟩,⟨Z525,(R u82 Z1325 82),(R u109 (R u77 Z2320 77) 109),Z3724⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),Z2699,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z973 18),(R (R Z2008 u111 111) u119 119),Z3091⟩,⟨⟨Z346,Z4139,Z346,Z346⟩,(R u32 Z1184 32),(R u98 Z2163 98),Z3543⟩,⟨Z556,(R u32 Z1399 32),(R (R Z2487 u110 110) u128 128),Z3789⟩,⟨(R u32 Z791 32),Z1770,(R u126 Z2781 126),Z3933⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,Z1023,Z2034,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1224,Z2224,Z3617⟩,⟨(R u77 Z646 77),(R u61 Z1456 61),Z2604,Z3842⟩,⟨Z821,(R u34 Z1811 34),Z2898,Z3955⟩⟩,⟨⟨⟨Z261,Z4079,Z261,Z261⟩,Z1074,Z2057,Z3352⟩,⟨(R u77 (R u65 Z449 65) 77),Z1273,Z2255,Z3671⟩,⟨Z671,Z1534,Z2654,Z3871⟩,⟨(R u82 Z903 82),Z1856,(R u123 Z2940 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R u98 Z1932 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z331,Z4117,Z331,Z331⟩,Z1135,(R u34 Z2119 34),Z3493⟩,⟨Z531,(R u82 Z1332 82),(R (R Z2354 u45 45) u62 62),Z3758⟩,⟨Z778,(R u98 Z1736 98),(R u61 Z2709 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z2013,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z372,Z4145,Z372,Z372⟩,Z1192,(R (R Z2191 u47 47) u59 59),Z3561⟩,⟨Z565,(R u32 Z1407 32),(R Z2537 u97 97),Z3794⟩,⟨Z795,Z1781,(R u126 Z2788 126),Z3937⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1038,Z2042,Z3317⟩,⟨(R u1 Z414 1),(R Z1233 u96 96),Z2230,Z3632⟩,⟨(R u109 (R u77 Z651 77) 109),(R u77 Z1481 77),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),Z2061,Z3397⟩,⟨(R Z484 u2 2),Z1285,Z2259,Z3686⟩,⟨(R u77 Z700 77),(R u126 Z1546 126),Z2670,Z3895⟩,⟨(R u82 Z910 82),Z1881,Z2948,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,(R u98 Z1950 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z335,Z4121,Z335,Z335⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3500⟩,⟨Z542,(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z782,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3921⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u82 Z999 82),Z2018,Z3111⟩,⟨⟨Z387,Z4149,Z387,Z387⟩,(R u32 Z1199 32),(R u123 Z2199 123),Z3578⟩,⟨Z590,Z1428,(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z805,(R Z1795 u97 97),Z2802,Z3943⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,Z2046,Z3325⟩,⟨(R u1 Z426 1),Z1239,Z2240,Z3641⟩,⟨(R u77 Z656 77),(R u32 Z1501 32),Z2630,Z3862⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2912,Z3964⟩⟩,⟨⟨⟨Z309,Z4099,Z309,Z309⟩,(R u18 Z1094 18),Z2067,Z3434⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),Z2266,Z3697⟩,⟨(R Z723 u110 110),(R u32 (R Z1627 u31 31) 32),Z2681,Z3900⟩,⟨Z917,(R u109 Z1893 109),(R Z2963 u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R (R Z1983 u47 47) u55 55),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z342,Z4135,Z342,Z342⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3536⟩,⟨Z546,(R u123 Z1371 123),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3773⟩,⟨Z786,Z1763,(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,(R u82 Z1009 82),Z2025,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z399,Z4155,Z399,Z399⟩,Z1212,Z2211,Z3613⟩,⟨Z615,(R Z1443 u96 96),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z812,(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4060,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1064,Z2053,Z3335⟩,⟨(R u65 Z441 65),Z1259,Z2250,Z3651⟩,⟨(R u109 (R u77 Z660 77) 109),(R u32 Z1514 32),(R Z2643 u119 119),Z3866⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),Z2922,Z3970⟩⟩,⟨⟨⟨Z316,Z4107,Z316,Z316⟩,(R u82 Z1109 82),(R u109 Z2091 109),Z3460⟩,⟨Z519,(R u82 Z1316 82),Z2270,Z3716⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2693,Z3906⟩,⟨Z934,Z1905,(R Z2990 u62 62),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
