import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2518424 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218744414351) (lf 14564253847) (lf 3408225)) (node (lf 113810124955783) (lf 170428060712982) (lf 8265136760400524181660) (lf 128653061865496)) (node (lf 85232590957988797898440714) (lf 1441222253865304120) (lf 132506990739664) (lf 138554572243056)) (node (lf 12081004712) (lf 100948774286038799349235726) (lf 3490073) (lf 12081004712))) (node (node (lf 13355835527) (lf 62126769446953) (lf 15101272217) (lf 3375473)) (node (lf 1543675923) (lf 101716906541208) (lf 15101272273) (lf 119857371365406)) (node (lf 8043492070650799079562) (lf 113263121064070) (lf 16443408564) (lf 8043492070650799079562)) (node (lf 15637815465) (lf 53331750412305) (lf 3162407) (lf 15637815465))) (node (node (lf 5033385995) (lf 8855234388183685070992) (lf 120410617757850) (lf 3375485)) (node (lf 1237015) (lf 1548349) (lf 15839617194) (lf 123157785346106)) (node (lf 10671579287) (lf 1663051) (lf 139104060407996) (lf 10671579287)) (node (lf 129205167038635) (lf 132506252353737) (lf 3506487) (lf 129205167038635))) (node (node (lf 43433863553039) (lf 7852236853) (lf 123709890978005) (lf 105562780467216)) (node (lf 12416393367) (lf 95509714816837451367415836) (lf 139104396091565) (lf 131955220676686)) (node (lf 12953297041) (lf 1053962173263995018) (lf 3227907) (lf 12953297041)) (node (lf 15906218155) (lf 5973385299) (lf 3547567) (lf 15906218155)))) (node (node (node (lf 9799024774) (lf 96768768655502) (lf 118761350283414) (lf 3539297)) (node (lf 7600770206283894702214) (lf 466997) (lf 6510338127) (lf 102265050841116)) (node (lf 102814874558611) (lf 12953526449) (lf 7852417075) (lf 102814874558611)) (node (lf 1324083581899038726) (lf 114912858267791) (lf 3490077) (lf 1324083581899038726))) (node (node (lf 92918464454791) (lf 132503030849709) (lf 12765570287955625001034) (lf 3359091)) (node (lf 5570224147) (lf 1414163272303001642) (lf 7584161865) (lf 131951999451166)) (node (lf 10478164998020038606868) (lf 7047159881) (lf 1693423836420833336) (lf 10478164998020038606868)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 3326251) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 434227) (lf 68725987057755) (lf 3359103)) (node (lf 1677910023) (lf 68723839311931) (lf 68727060930667) (lf 138550948364346)) (node (lf 10671595673) (lf 50033081278475) (lf 1056893) (lf 10671595673)) (node (lf 129205167022219) (lf 8855378520966094717072) (lf 3440955) (lf 129205167022219))) (node (node (lf 43433863667727) (lf 12148170901) (lf 139103053766869) (lf 1179664)) (node (lf 1269787) (lf 139101174472891) (lf 1135037413930401964) (lf 128657491050586)) (node (lf 15100747921) (lf 7315529805) (lf 3350935) (lf 15100747921)) (node (lf 15906218125) (lf 7852433429) (lf 3342661) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 26941189365777) (lf 5973385241) (lf 3178857)) (node (lf 44533509398537) (lf 466985) (lf 6375989279) (lf 123155772080156)) (node (lf 102815008776339) (lf 1745097) (lf 203417436438578) (lf 102815008776339)) (node (lf 1384489) (lf 114363102478478) (lf 3473695) (lf 1384489))) (node (node (lf 900812294115631238) (lf 106114751783057) (lf 12765570287405265141786) (lf 3375481)) (node (lf 12013756563) (lf 103916399648939) (lf 16108036264) (lf 119858445107246)) (node (lf 14832607389) (lf 15638012103) (lf 14020102025498824900668) (lf 14832607389)) (node (lf 32438747488267) (lf 114912858316945) (lf 3457327) (lf 32438747488267))) (node (node (lf 13624500363) (lf 417811) (lf 68725718605853) (lf 3473791)) (node (lf 10268893331) (lf 68723570860061) (lf 68727060930605) (lf 1572928)) (node (lf 10671562897) (lf 120410416455883) (lf 1056881) (lf 10671562897)) (node (lf 3288703019) (lf 6107586579) (lf 3277117) (lf 3288703019))) (node (node (lf 113809185431687) (lf 12685058197) (lf 139103053766813) (lf 85772107743256)) (node (lf 32437539397643) (lf 139100906021021) (lf 62129722499121) (lf 128657893703776)) (node (lf 1008893188419813520) (lf 14832738507) (lf 3514795) (lf 1008893188419813520)) (node (lf 25841409253391) (lf 14295916693) (lf 3277139) (lf 25841409253391)))) (node (node (node (lf 11208302727) (lf 62126769446959) (lf 5973286937) (lf 3391851)) (node (lf 11879456911) (lf 106115288703129) (lf 12987084341976450662480) (lf 138548935098396)) (node (lf 120409073901723) (lf 13893181639) (lf 958549) (lf 120409073901723)) (node (lf 12416524455) (lf 53331750412365) (lf 3195173) (lf 12416524455))) (node (node (lf 2885787659) (lf 106114751733905) (lf 120410684874907) (lf 3506553)) (node (lf 29139004497941) (lf 103366643826858) (lf 1630362445917274154) (lf 138550143057966)) (node (lf 1288081172555055126) (lf 14027399305) (lf 139104127525053) (lf 1288081172555055126)) (node (lf 10994520702001000833034) (lf 132506252353743) (lf 3391797) (lf 10994520702001000833034))) (node (node (lf 918828892453707914) (lf 1482805) (lf 53332555702301) (lf 85771570872336)) (node (lf 10671546503) (lf 68723839311917) (lf 132507057873069) (lf 119860592590926)) (node (lf 15100797073) (lf 120410416439435) (lf 8657969217) (lf 15100797073)) (node (lf 7315365933) (lf 120410819158163) (lf 3440961) (lf 7315365933))) (node (node (lf 96217938911371) (lf 3825524759) (lf 123709890863261) (lf 113259898847256)) (node (lf 50029859659795) (lf 7084401006900703232156) (lf 13577380161132188794928) (lf 1966192)) (node (lf 160532187676712) (lf 15906513101) (lf 3490065) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 16443416725) (lf 3473755) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 1728711) (lf 3440993)) (node (lf 113811198697607) (lf 170427658059798) (lf 9298154428528259072156) (lf 131951596797976)) (node (lf 87421711769747) (lf 1441222253865304112) (lf 132506990739632) (lf 87421711769747)) (node (lf 1368103) (lf 12322848423588720623630) (lf 3522841) (lf 1368103))) (node (node (lf 11208417415) (lf 62126769446929) (lf 14564270233) (lf 3441009)) (node (lf 1812111379) (lf 105565532782744) (lf 123709823844560) (lf 123155906297886)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 7852597337) (lf 8043618171440365453450)) (node (lf 12416524425) (lf 62127843434513) (lf 3309863) (lf 12416524425))) (node (node (lf 80396297311661228071944203) (lf 8855301943827363070096) (lf 1810525) (lf 3391869)) (node (lf 17044108140563) (lf 35738222026805) (lf 129758144315562) (lf 1523770)) (node (lf 10671579279) (lf 50033081294923) (lf 1139544861982818492) (lf 10671579279)) (node (lf 102816082649227) (lf 132505178546321) (lf 3522871) (lf 102816082649227))) (node (node (lf 25840603750411) (lf 93091568025198314593337364) (lf 123709890977997) (lf 113259361976336)) (node (lf 12416393353) (lf 106115557187765) (lf 139104127393965) (lf 138552290541646)) (node (lf 15100780689) (lf 1679437) (lf 3260675) (lf 15100780689)) (node (lf 12685025453) (lf 6241820755) (lf 3178821) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 1777753) (lf 3162467)) (node (lf 7600842263877932630150) (lf 4362543145) (lf 6510338079) (lf 105563585773596)) (node (lf 102814874558603) (lf 106115490054320) (lf 6644457523) (lf 102814874558603)) (node (lf 96218610196615) (lf 113813078204559) (lf 3359007) (lf 96218610196615))) (node (node (lf 110511187370119) (lf 106114751783081) (lf 12765570287955625000986) (lf 3391859)) (node (lf 5570453523) (lf 1414163272303001626) (lf 7584161833) (lf 138549069316126)) (node (lf 10478164998020038606860) (lf 7047028745) (lf 1693423835615526968) (lf 10478164998020038606860)) (node (lf 1400875) (lf 62128917192721) (lf 3391789) (lf 1400875))) (node (node (lf 13624270987) (lf 3959857203) (lf 53332555816989) (lf 3383707)) (node (lf 2080563219) (lf 33539064504349) (lf 62129722712141) (lf 113262583201856)) (node (lf 10671595665) (lf 58829174300683) (lf 8658067569) (lf 10671595665)) (node (lf 837765199746654346) (lf 8855446076609772716176) (lf 3473723) (lf 837765199746654346))) (node (node (lf 113809185431691) (lf 16443154611) (lf 121510733455517) (lf 128652524994576)) (node (lf 17044376608779) (lf 103916399665309) (lf 1135039063399170220) (lf 131956025983066)) (node (lf 15101075609) (lf 5436448781) (lf 3416479) (lf 15101075609)) (node (lf 1433647) (lf 14564368595) (lf 3342667) (lf 1433647)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 6510288969) (lf 3309929)) (node (lf 10035244958226898321416) (lf 466969) (lf 1843297) (lf 1277980)) (node (lf 120407194820755) (lf 1745101) (lf 203416228479026) (lf 120407194820755)) (node (lf 3288670247) (lf 114363102445710) (lf 3490079) (lf 3288670247))) (node (node (lf 900812294652559497) (lf 132504104607919) (lf 121510733439179) (lf 3408249)) (node (lf 14161240211) (lf 103916399648923) (lf 15638003880) (lf 123156980039726)) (node (lf 1302559) (lf 13490512009) (lf 14020102025498824769596) (lf 1302559)) (node (lf 58827831894059) (lf 123709085573321) (lf 3506479) (lf 58827831894059))) (node (node (lf 15944059559947) (lf 102816485367955) (lf 68725987057749) (lf 3506559)) (node (lf 10671562903) (lf 35738221977629) (lf 13429734148749316948012) (lf 128655746220096)) (node (lf 12953313433) (lf 129206509478091) (lf 1056865) (lf 12953313433)) (node (lf 4094009387) (lf 1522266157712302098) (lf 3350935) (lf 4094009387))) (node (node (lf 96217938927759) (lf 16443220149) (lf 139103322218709) (lf 86871619387416)) (node (lf 50029725442059) (lf 139101174472885) (lf 62129454063665) (lf 131956428636256)) (node (lf 1008911880251736216) (lf 15906480331) (lf 3547567) (lf 1008911880251736216)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3342675) (lf 1360113478899417126)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 15101272277) (lf 3457387)) (node (lf 14026940559) (lf 106115288604825) (lf 12987084341976316444752) (lf 102265185058846)) (node (lf 120409073868947) (lf 113812943986823) (lf 958517) (lf 120409073868947)) (node (lf 11342766217) (lf 53331750412361) (lf 3260709) (lf 11342766217))) (node (node (lf 1812062219) (lf 132504104607913) (lf 120960977617098) (lf 3539321)) (node (lf 10182981059645553156114) (lf 103366643826842) (lf 1630361895557480490) (lf 105565599039546)) (node (lf 1288081172555055118) (lf 15638143177) (lf 139104597410012) (lf 1288081172555055118)) (node (lf 10994736874783114616842) (lf 123709085573265) (lf 3359031) (lf 10994736874783114616842))) (node (node (lf 1171471) (lf 4094074931) (lf 68725987057693) (lf 86871082516496)) (node (lf 711652314142883974) (lf 68723839311901) (lf 139104127639757) (lf 123159127523406)) (node (lf 15101075615) (lf 129207314768011) (lf 8657838145) (lf 15101075615)) (node (lf 90673421238059478307651596) (lf 14698569875) (lf 3473729) (lf 90673421238059478307651596))) (node (node (lf 113810124955787) (lf 3422871575) (lf 139103322218653) (lf 119856968712216)) (node (lf 32437673615371) (lf 9298010295745849426076) (lf 13577380161131920359472) (lf 2064508)) (node (lf 1417385) (lf 15906611405) (lf 3178773) (lf 1417385)) (node (lf 97318524510375) (lf 14564352199) (lf 3490139) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 1728663) (lf 3490145)) (node (lf 113811198828687) (lf 1515577) (lf 9298167940976408625308) (lf 138548666662936)) (node (lf 102815008792731) (lf 1441222253865271344) (lf 132506990543024) (lf 102815008792731)) (node (lf 3154452519) (lf 114912858300615) (lf 3244315) (lf 3154452519))) (node (node (lf 13356032135) (lf 91882494582086001678942224) (lf 1794139) (lf 3457393)) (node (lf 3422724115) (lf 1531963) (lf 23757406307) (lf 1294366)) (node (lf 1286173) (lf 7047094345) (lf 7047159865) (lf 1286173)) (node (lf 15637881001) (lf 62128917192781) (lf 3326247) (lf 15637881001))) (node (node (lf 13624254603) (lf 1466419) (lf 53332555817045) (lf 3416479)) (node (lf 1677910035) (lf 35738222026797) (lf 15772237994) (lf 128655343566906)) (node (lf 10671546511) (lf 58829979623499) (lf 1056863) (lf 10671546511)) (node (lf 129205167055019) (lf 132506252353681) (lf 3359035) (lf 129205167055019))) (node (node (lf 25840603750407) (lf 12416622771) (lf 139103322218715) (lf 119856431841296)) (node (lf 14564139161) (lf 106115557187757) (lf 1135039063399416012) (lf 123159932829786)) (node (lf 15101075613) (lf 5436448843) (lf 3293443) (lf 15101075613)) (node (lf 15906250925) (lf 7852433491) (lf 3260741) (lf 15906250925)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 6510288981) (lf 3309923)) (node (lf 7600842271574514024582) (lf 4362543129) (lf 6376087631) (lf 113260167282716)) (node (lf 120407060603019) (lf 178126521466952) (lf 203417436569682) (lf 120407060603019)) (node (lf 11678318759) (lf 114363102478534) (lf 3408159) (lf 11678318759))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 12765570287955624935450) (lf 3424627)) (node (lf 10403111059) (lf 1414163272302936090) (lf 1621357445551554600) (lf 105564793733166)) (node (lf 12684861595) (lf 14027399367) (lf 2072701) (lf 12684861595)) (node (lf 32438747504683) (lf 123709085573325) (lf 3359023) (lf 32438747504683))) (node (node (lf 11476885643) (lf 3959840787) (lf 51133398294557) (lf 3408255)) (node (lf 2080563207) (lf 68723570860085) (lf 62129722712109) (lf 119859653066816)) (node (lf 12953313437) (lf 58829979607051) (lf 8658067553) (lf 12953313437)) (node (lf 1053937981860438154) (lf 1728595) (lf 3506491) (lf 1053937981860438154))) (node (node (lf 87420906365063) (lf 12685090997) (lf 139103053766861) (lf 131951059927056)) (node (lf 32437673631771) (lf 139100906021045) (lf 1974385) (lf 138553095848026)) (node (lf 15101075601) (lf 7315628109) (lf 3449251) (lf 15101075601)) (node (lf 26941189349415) (lf 14832804051) (lf 3490127) (lf 26941189349415)))) (node (node (node (lf 2617434119) (lf 35737416622121) (lf 53332287234073) (lf 3342697)) (node (lf 10035389073414974177288) (lf 35737953443865) (lf 12987084341976450695256) (lf 128653330300956)) (node (lf 102815008776331) (lf 14228750536) (lf 2007157) (lf 102815008776331)) (node (lf 7046832169) (lf 113813011087502) (lf 3522847) (lf 7046832169))) (node (node (lf 1138699) (lf 132503030849681) (lf 121510733439131) (lf 3424633)) (node (lf 14161436819) (lf 103916399583387) (lf 1925227) (lf 1425454)) (node (lf 17044242358287) (lf 14564335817) (lf 14020102025498287898684) (lf 17044242358287)) (node (lf 58827026554891) (lf 132505178595529) (lf 3522863) (lf 58827026554891))) (node (node (lf 24740957921293) (lf 12483723443) (lf 53332555767837) (lf 3539327)) (node (lf 10268893319) (lf 68723839311925) (lf 139104396091627) (lf 131954281152576)) (node (lf 15100797081) (lf 129207314784459) (lf 1056833) (lf 15100797081)) (node (lf 3020251149) (lf 14698586323) (lf 3375425) (lf 3020251149))) (node (node (lf 113810124972175) (lf 16443154581) (lf 123709890928797) (lf 102264782405656)) (node (lf 50031738724379) (lf 139101174472877) (lf 13577380161132188991568) (lf 138553498501216)) (node (lf 1008911880251736208) (lf 13758980237) (lf 3383707) (lf 1008911880251736208)) (node (lf 1360113478899417102) (lf 16443449557) (lf 3359067) (lf 1360113478899417102)))) (node (node (node (lf 10134610055) (lf 62126769446957) (lf 14564368537) (lf 3309933)) (node (lf 14027202705) (lf 105565532881064) (lf 15101305049) (lf 105563719991326)) (node (lf 120409073868939) (lf 13490512007) (lf 139104664330421) (lf 120409073868939)) (node (lf 15637749927) (lf 44535523123217) (lf 3309861) (lf 15637749927))) (node (node (lf 2885804043) (lf 132504104607889) (lf 120960977617050) (lf 3187075)) (node (lf 117108257235091) (lf 103366643761306) (lf 130307900137643) (lf 113262180548666)) (node (lf 1288081172555022350) (lf 15638012041) (lf 139104597409980) (lf 1288081172555022350)) (node (lf 102816082665643) (lf 132505178595473) (lf 3408183) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 7852171315) (lf 68725718556701) (lf 95667175669776)) (node (lf 10330573028832560988180) (lf 68723570810909) (lf 139104127639725) (lf 1687630)) (node (lf 12953297049) (lf 981897982156300426) (lf 3162371) (lf 12953297049)) (node (lf 11879686315) (lf 119860996235410) (lf 3506497) (lf 11879686315))) (node (node (lf 113811198697611) (lf 170428060811302) (lf 139103053717661) (lf 123155503644696)) (node (lf 50029859659787) (lf 9298023808193998979228) (lf 132507057856689) (lf 131957099724906)) (node (lf 1482921) (lf 15906480269) (lf 3277077) (lf 1482921)) (node (lf 97318524510351) (lf 1777875) (lf 3318163) (lf 97318524510351))))) (node (node (node (node (lf 1204363) (lf 96768768688270) (lf 1630359) (lf 3514795)) (node (lf 6420178585566483398790) (lf 4362543157) (lf 6510338139) (lf 86871887822876)) (node (lf 120407194837147) (lf 12953559217) (lf 132506722107568) (lf 120407194837147)) (node (lf 3154436103) (lf 114912858300559) (lf 3391773) (lf 3154436103))) (node (node (lf 7305658333200028598407) (lf 106114751783085) (lf 52233044189267) (lf 3482023)) (node (lf 1812127763) (lf 33539064487963) (lf 1908841) (lf 128653464518686)) (node (lf 51131384569883) (lf 5436416009) (lf 1693423836420964408) (lf 51131384569883)) (node (lf 15637749897) (lf 53331750395921) (lf 3309867) (lf 15637749897))) (node (node (lf 10403045515) (lf 3959857203) (lf 53332555817037) (lf 3539325)) (node (lf 2080579607) (lf 35738222026781) (lf 1941613) (lf 131953878499386)) (node (lf 87421510402190) (lf 58829979639883) (lf 25636634718) (lf 87421510402190)) (node (lf 129204361715851) (lf 8265082710607389065360) (lf 3391803) (lf 129204361715851))) (node (node (lf 43432789794823) (lf 12685058227) (lf 123709890977949) (lf 123154966773776)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 1080994218401956012) (lf 1785946)) (node (lf 12953264273) (lf 6241787981) (lf 3326211) (lf 12953264273)) (node (lf 15906349229) (lf 6241820693) (lf 3293509) (lf 15906349229)))) (node (node (node (lf 2617319431) (lf 35737416622125) (lf 53332287332377) (lf 3342691)) (node (lf 44533509398541) (lf 532537) (lf 6376087583) (lf 119857237147676)) (node (lf 120409073885339) (lf 1679561) (lf 203417436569650) (lf 120409073885339)) (node (lf 11275657350) (lf 936862535504150670) (lf 3440927) (lf 11275657350))) (node (node (lf 756688309946753158) (lf 132503030849705) (lf 12765561280206010400794) (lf 3252619)) (node (lf 12013723795) (lf 1414162721943142426) (lf 132506789159081) (lf 113261375242286)) (node (lf 14832345243) (lf 14564270279) (lf 14020102025498824900700) (lf 14832345243)) (node (lf 58827026571307) (lf 132505178595533) (lf 3408175) (lf 58827026571307))) (node (node (lf 13624369291) (lf 483379) (lf 51133398229021) (lf 3441023)) (node (lf 87421443301523) (lf 68723570860077) (lf 68727060930637) (lf 123158187999296)) (node (lf 15100797085) (lf 12175328513094859710474) (lf 8658067521) (lf 15100797085)) (node (lf 1053944578930204810) (lf 6107603027) (lf 3522875) (lf 1053944578930204810))) (node (node (lf 96216999387271) (lf 16443187381) (lf 121510733389981) (lf 138548129792016)) (node (lf 50029859676187) (lf 139100906021037) (lf 62129722695729) (lf 1835104)) (node (lf 864778000343957648) (lf 14027432139) (lf 3482023) (lf 864778000343957648)) (node (lf 26941189316623) (lf 16443416787) (lf 3162451) (lf 26941189316623)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 6510288921) (lf 3359083)) (node (lf 9731956873) (lf 4362543129) (lf 12987084341976450695248) (lf 131951865233436)) (node (lf 120407194820747) (lf 43435608825863) (lf 1024117) (lf 120407194820747)) (node (lf 11879653543) (lf 1712209) (lf 3178789) (lf 11879653543))) (node (node (lf 1006739467) (lf 132504104607917) (lf 121510733373595) (lf 3449251)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 59930565173291) (lf 131953073193006)) (node (lf 1288046537603203086) (lf 15638077641) (lf 139104664527069) (lf 1288046537603203086)) (node (lf 58827831861259) (lf 114912858284177) (lf 3211569) (lf 58827831861259))) (node (node (lf 42333143965709) (lf 12081062034) (lf 68725987057741) (lf 83572547584016)) (node (lf 10671546515) (lf 35738221912093) (lf 132507057873101) (lf 138551351017536)) (node (lf 12953313425) (lf 129207314800843) (lf 8657969249) (lf 12953313425)) (node (lf 4094042157) (lf 14295916691) (lf 3408193) (lf 4094042157))) (node (node (lf 113811198713999) (lf 9002857885867424759956) (lf 139103322218701) (lf 105563317338136)) (node (lf 32437673615379) (lf 139101174472861) (lf 13577380161132188991536) (lf 1917034)) (node (lf 1008911880117485712) (lf 14832771277) (lf 3391755) (lf 1008911880117485712)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3391835) (lf 1360113478899384334)))) (node (node (node (lf 11208351879) (lf 35737416572945) (lf 15101272265) (lf 3285391)) (node (lf 7674638247921714299016) (lf 105565532881048) (lf 15101305041) (lf 113260301500446)) (node (lf 6862900449933387776138) (lf 13893165191) (lf 16913440948) (lf 6862900449933387776138)) (node (lf 12416589993) (lf 62128917192783) (lf 3326245) (lf 12416589993))) (node (node (lf 5033287691) (lf 7084346957107568115856) (lf 120960977551514) (lf 3219847)) (node (lf 954862087519248530) (lf 102816283967642) (lf 15839617226) (lf 119859250413626)) (node (lf 10551960965571011592206) (lf 8560262142083443769480) (lf 139104597278908) (lf 10551960965571011592206)) (node (lf 129204361732267) (lf 132506252353741) (lf 3424567) (lf 129204361732267))) (node (node (lf 43432789811215) (lf 4094107701) (lf 68725718491165) (lf 102264245534736)) (node (lf 10330573028832560988168) (lf 68723570745373) (lf 139104396091597) (lf 128656685744206)) (node (lf 15100780697) (lf 1053955576194228362) (lf 3187075) (lf 15100780697)) (node (lf 12684992683) (lf 1744981) (lf 3522881) (lf 12684992683))) (node (node (lf 96217938911367) (lf 170428060811286) (lf 139103053652125) (lf 1245208)) (node (lf 50031738740763) (lf 1581121) (lf 132507057660081) (lf 138554169589866)) (node (lf 1482925) (lf 1695823) (lf 3375385) (lf 1482925)) (node (lf 97318524477583) (lf 1777863) (lf 3375457) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0e333821b0d65 0x1ab610d82230d59 0x1ab432e82190cc1 0x1ab619a83148cbb) (w 0x1c161ca832d0721 0x162a383c05d03e9 0x4e42ea87098c96 0x1c3620b867e8e17)) (q (w 0x1a0a387c64b0ba9 0x21a388c6f3082e 0x15cc2ef47138092 0x1c5638686ee8bbf) (w 0x176438bc6370c69 0x1c6e18285270e33 0xc5238ec2230609 0x192c2d644238846))) (q (q (w 0x18d431b86028e3f 0x1b9c07f86c28e43 0x15d432485468e47 0x1c9e32586488e4b) (w 0x1264394c5470bfe 0x1cb632585c48e57 0x1cbe37c83ab0cd1 0x1cc635483ab0cb5)) (q (w 0x5e42f385fd0b39 0x1c9c3184733861a 0x1cd638785ac8e4f 0x1ab239bc3570875) (w 0x192c310473986de 0xc5239ec6490e77 0x16521d8c3b1076e 0x181c2bc43b78ae6)))) (q (q (q (w 0x1cfe0e2820a8af3 0x1a5a3a0c2190609 0x151a3a1c6eb0896 0x15cc32a46538ca6) (w 0x16422cac5950a8e 0x1a5a3a2c5b10c4e 0xeac24c4747858e 0x1d2e07f813a8e93)) (q (w 0x1d36243848b0d41 0x1d34372848f0d45 0x126429284fa8e9b 0x17542ff8621060a) (w 0x1d46147827c8e9f 0xc523a9c3310965 0x1d561968321075e 0x14f23abc0c70279))) (q (q (w 0x17523acc1df03c2 0x1354280475b8e5a 0x1d7e26a84be8ebb 0x1d8636b82e70d91) (w 0x1aea14cc2990301 0x1d863b082f705e2 0x180632186450c01 0x17b23b1c6070c09)) (q (w 0x15b42df45ed8c0e 0x190c32285d68b7f 0x17d23b3c3030ecb 0x1da62ff85f58c96) (w 0x171a3b5c5710b99 0x1dbe2c6876d8c8a 0xc523b5c76b0bf5 0xf6c00447718766))))) (q (q (q (q (w 0x1dc623187708ee7 0xc52327c64f0a8d 0xa623bac47708e6 0xd4421f42998536) (w 0x1074211429b88da 0x1ac404286d8883b 0x2403d86d88847 0x16c62b785b08d63)) (q (w 0x1dde004807b0db5 0x1aca3bcc38b0811 0x11023bdc6db010a 0x101c1ca47738ee6) (w 0x1dfe1d683148efb 0x1e0608981170011 0x1e0e37a84870dd9 0x14a23c2c64b0b75))) (q (q (w 0x1e142ea47878e32 0xa042b885c08f13 0x1cec2c5478b8b26 0x1e362df858e8b17) (w 0xc522dac5730b69 0x1914321478f88da 0x164e2b885928f23 0x125a3c9c28f0d9d)) (q (w 0x81a2b8c5710c0a 0x178c1864605810a 0x5e42b4859e8f2b 0x167e1ac843e8ad3) (w 0xb9418581dd0571 0x1e6617482ba8f2f 0x223cdc119028d 0x1e4357479d80f6)))) (q (q (q (w 0x444004479f80f6 0x71410247a1822a 0x1e763ce86ca8f47 0xc2a3d2c085028d) (w 0x1db42de47a78466 0x1eae14182ab0f53 0x1aaa3d6c6450bed 0xc641c947af8a92)) (q (w 0x1ece1e087748f63 0x21a3dac5530d45 0x1ede1c9838d0096 0x1a623dcc3590875) (w 0x19223ddc2c9058e 0x19262a383030e1e 0xb1c349470f85b6 0xb6c37f47bd8d86))) (q (q (w 0x122c35247bf8d2a 0x3bc37247c18dde 0x154c37747c38d22 0x1d563aa85068f8b) (w 0x141428183370965 0x1a9407686928f8f 0x165409e47c98d86 0x15442a986f28b2b)) (q (w 0xcd419d85068f97 0xcd41b783ca8f9b 0x189219ac393072a 0x114437247cf8ade) (w 0x130a3e8c6910dea 0xf2a3e9c1df03ce 0x185a3eac3110626 0x5f414f47d78c96)))))) (q (q (q (q (q (w 0x5fc150429f8546 0x85c18242a382f6 0xaf405882568fb3 0x18dc31647db8572) (w 0xe541b783608c6f 0x185a3efc3930fbb 0x192c31446178e76 0x414087874c8c53)) (q (w 0x9b414e817b05fa 0x13a2325c2b9057e 0x1cee283850306f2 0x12cc28347e1834a) (w 0x13a418783790fc7 0x1f9e3f087e58f8e 0x1b643f4c31f0725 0x1fae08c87a10846))) (q (q (w 0x2418f80830725 0x12243a6869f0236 0x122424387eb0916 0xc7c3ee47eb83d6) (w 0x4643d084230db2 0x7340f587eb0f82 0x1fae2448487009a 0x9b417e81490f81)) (q (w 0xa7c37787eb0576 0x5ec0bf829c8fd7 0x11041b8835e8fdb 0x1fc604287ef887a) (w 0x1f043f9c1eb0846 0x67c0cc81cd0412 0x2d415b829d000e 0x121c3f5826504ae)))) (q (q (q (w 0xa763f686ef0912 0x1fae22084030729 0x122c244874d0d3e 0x1d3406981468e9b) (w 0x73c02680510092 0x1bbc14f87ed053a 0x51c070829e853b 0x10e41ca86dc81c3)) (q (w 0x1401281230812 0x48e1058199031e 0x9a3a6c1990319 0x44c37347ed863e) (w 0x1d343f680090feb 0x122424381230dba 0x524071829d0dde 0x38e14f80d301ca))) (q (q (w 0x192c088826504ad 0x38c08b86e68247 0xa7437784870246 0x48e040800881c7) (w 0xa7637784890dba 0x121c3fa80e3008e 0x3943bc40e38dde 0xa7c06b83db0882)) (q (w 0x38c070807b0246 0x38e3b2830081c3 0x116c16d80e58a66 0x52428b868d0247) (w 0x151436586e3053e 0x1b9a325c489050a 0x1bbc243864b01c2 0x192e20e840881c3))))) (q (q (q (q (w 0x34422083510716 0x1514091474d87b6 0x38607087c08247 0x243b2c31f0729) (w 0x12141f984088ef3 0x110421e83510716 0x1fd606b811307b6 0x12e23fbc6310a55)) (q (w 0x122436e46178c2e 0x1fee06b80088ff3 0x51c1ac87fd81b2 0x141439747ff8882) (w 0x14bc24d84c7072e 0x180c2a2869308b6 0x18d42b5856d0c86 0x145c2a285290c66))) (q (q (w 0x55c184814d050a 0x180e3e086ef01c2 0x18d6132826d0575 0x180a319c7910c65) (w 0x3840a986ef0e1a 0x5343fa40e18f82 0x180e03d80810012 0x1ffa070c0e10df5)) (q (w 0x1022386c147080a 0xaaa3ffc3350872 0x732400c3010eb6 0xaec15f880383be) (w 0xafc0248802900b 0x123437248038576 0x18f42ae48078db6 0x5e400085971013)))) (q (q (q (w 0x20360d781b51017 0x14a228cc5190a51 0x1914315480f882e 0x20461ed87ee8c57) (w 0x1fc37280090226 0x1acc1bf848d00f2 0xf6c3f946b38ef6 0x1abc03f80090226)) (q (w 0x1e1a211c79f0846 0x85c3a683050e2a 0x19a400486d10226 0x1d404086030d6a) (w 0x1f04373807b010a 0x122424385450dba 0x145c37d477b8dde 0x1a7a3bdc77b0f3f))) (q (q (w 0x1fd433d44238846 0x1fce0a9814d0cf2 0x1b2c366874d0ced 0x54c33c47f38fe6) (w 0x1fcc004879d00f6 0x1b8c30186d68f3b 0x180c36847f38f06 0xa3c3e086e70dba)) (q (w 0x1bbc24484870ef6 0x1dee14786d28c07 0x1fce28b828f0fe5 0x1fcc3fac5170d55) (w 0x7d439a83028fe7 0x157c2ae80008e6b 0x157e14982808abb 0x73a409c5170a21))))))) (q (q (q (q (q (q (w 0x19142d7481583ba 0x82c40a8208902f 0xc043ad82ac9033 0x48a3adc5450592) (w 0x1bec3ad86890a2e 0x1bbc40dc6d1051e 0x73c40a81df0616 0xcd240ac0e10356)) (q (w 0x81c04e81770466 0xe4c21c8409102a 0x41c004831f072a 0x3a408b81190226) (w 0xcd6301870d0282 0x6343f683390065 0x8ec17d830a8067 0xca0c6c17b02fa))) (q (q (w 0xe4c0c680d9077a 0x4640898009063e 0x53419a80e1022e 0x180c38640e18c06) (w 0xe540ab87fe85f7 0x38400480d9063e 0x180c17d81170226 0x1ad40d986c281c3)) (q (w 0x48e147812285f7 0xbec36986950a2e 0xbec3ad43399036 0x1bc436787930d82) (w 0x6cc40d42fb8672 0x1bd437f86c90d72 0x3a408c810705f6 0x180c38680e1066a)))) (q (q (q (w 0xd4421c864a81c3 0x44c004831f072a 0x3840698147022e 0x48c34640e18c06) (w 0x48e28b84890d96 0xbee37184890de9 0x110219ac7f90ddd 0xce6202800900a2)) (q (w 0x180e0a380d901ae 0x1b62070c0e10669 0x192e40384870912 0x1bbc35cc4870dcd) (w 0xe52070c0e10fdb 0x3843e047ff86a2 0x201e1da831481c3 0xf541bd838d09d6))) (q (q (w 0x2056220843f0806 0x173a40dc24f055d 0x145c29945738ae6 0x1a3422d82d10b9f) (w 0x41c004876505f6 0x1f0424485450226 0x40c168868e903b 0x145c26380090a62)) (q (w 0x192c1ca84bf063e 0x3842a2881d0f06 0x14ca40ec7c1090e 0x207e2a2845b05a2) (w 0x102c33d82930a51 0x36418f84090292 0x207c34781030012 0x192c28b8511079a))))) (q (q (q (q (w 0x1f0424385450f06 0x15d43208631049e 0x17242b6862d0b8a 0x208628b881e8207) (w 0xd5c08382fb0d1a 0x384026881d0206 0x15d432087c10912 0x1c3434641038b8a)) (q (w 0x207614786ca820f 0x1b8a411c14d0e1a 0x208c08388210e1a 0x19ea083c7c10912) (w 0x9fc08380d30526 0x121c08181470182 0x15d4320824f0f82 0x171c2b585bd0b8a))) (q (q (w 0x41e03f879c8207 0xd5c357828f0526 0x1fcc28883cd0882 0x122c244848701c2) (w 0x1d6c08345bd8f82 0x122424382fb0d5e 0x2043b941078f82 0x145c40745c786ae)) (q (w 0x16f42e382fb020e 0x18c412780e10a8a 0x15b431685c50aea 0x40c37380490b92) (w 0x41e3e084870356 0x2403f80810d5d 0x1b9c02481070226 0x1f0424384890206)))) (q (q (q (w 0x7841ab84be820f 0x41c0f581cb0dba 0x122424380e10dce 0x41e0818049054a) (w 0x19e42b6c293101d 0x145c40f868d0292 0x1b9c07485c705f6 0x19040818049020e)) (q (w 0x15142e285750c62 0x1f04244848701c2 0x1a340a686ca8207 0x171c17d82d10592) (w 0x1f0424480e10092 0x1b32083c7c10c06 0xb44164868f029a 0x1f0424381070f06))) (q (q (w 0x40c40d82a901d2 0x48a081c1ab049e 0x71404581570296 0x51c2e382fb0d7a) (w 0x384002800701ae 0x41e3e081030912 0x51c02485c70db9 0x48e3e0848901c2)) (q (w 0x41c09180d90671 0x2043b241078f82 0x44c35e800906ae 0x3840838119009a) (w 0x1b9c08187c10912 0xd5c3fc4103890e 0x38408184c5020f 0x40e22d852e81c3)))))) (q (q (q (q (q (w 0x1bbc24380e10dcd 0x13402784c481c3 0xbee1ab83948247 0x131425f81e11029) (w 0xcdc1e3433986ae 0x13122dec5030a0a 0x11022e2c0490096 0xa3c18245c9880a)) (q (w 0x18b626a84c08c07 0x1bba357c56f0bb5 0x82a083c7ed020e 0x1d6e15781830356) (w 0x1dce2a282c71001 0x18923c1c1c5040d 0xb0429f46258d5e 0x1ea413e46af8a2a))) (q (q (w 0x1ea626a853a8f3b 0x171a3f9c24f0ee5 0x1a722e3c70d00f6 0xc641e54801851e) (w 0x171a1e5c3950722 0x1e3a2e3c7ed0286 0x100c21d878f88d2 0xe54407c391065a)) (q (w 0x1fb408380e10b8e 0xc743c08440820f 0x41c19a45c78806 0x46c1ed8440820f) (w 0x41e08387c08f03 0x9fa40ac3f50a41 0x10223c4c3010f12 0x95a40fc41d01a2)))) (q (q (q (w 0x200e40182bd05da 0x208622185150a7d 0x22411c11b0879 0x1e3c3dc4825863e) (w 0xd641ca84030632 0x189e313861a904f 0x20a60f081e5040d 0x20ae0ef81e3040d)) (q (w 0x14820cbc197040d 0x203c3f6482d84d6 0x171c18a480f81c2 0x192c21d846908da) (w 0x100c3e080e1101e 0x14ec139852088d3 0x203e1b985c78a82 0x192c1af84370626))) (q (q (w 0x20be027810701c2 0xd841898371101d 0x20ba407c10701c2 0x13c4078113104a) (w 0x1f04203814708d2 0x209612782aa88d3 0x186c418c1b30971 0x172c103856f0d6a)) (q (w 0x139c15581cf09fe 0x14ec16084c703ce 0x102439c83f50a7e 0x41c36187fd049e) (w 0x3843e0811901d2 0x10e4417839306a2 0xd04027880f086e 0x15be08386f708d2))))) (q (q (q (q (w 0x122435c870d0db9 0x15be37787c10ade 0x51a2e5c6450c31 0xe543fc45c98b92) (w 0x11a637784690ade 0x139a2b7c3b50725 0x15cc154461b89fe 0x1c3640b86188d73)) (q (w 0x1d34174807502ed 0xaf417886e70dba 0x1b0c24384890f42 0x1423480e10dde) (w 0x122436047398f82 0x11c03d88030d7a 0x1f0408380e10012 0x46415f47f988d2))) (q (q (w 0x1ddc24386b0901f 0x192e325837f0102 0x1fe424480810d79 0x1ac623487c10d82) (w 0x192c35881191005 0x11a43e0810701c2 0x6ac0d981eb0e72 0x1bda325c1070dee)) (q (w 0x131c28046b1820e 0x186424d84b90e5e 0x16bc2ba856b0bfe 0x1be224dc5450b5a) (w 0x7d4106821b0a0e 0x19a43c7833b0936 0x110c234805b01c2 0x1d41a0864b0816)))) (q (q (q (w 0xd7c1c58409070e 0x1c083843d06e2 0x1f0406b844108d2 0x1fb435886ef07b6) (w 0x38408987ec81c3 0xfdc2a040e18f82 0x1f0414e84688937 0x1f0403d8334853b)) (q (w 0x386070829d08d2 0x178c14ec63d0bdd 0x1ad219ac30d07a6 0x1224211856b810a) (w 0x41c07086b3090e 0x38623487c10266 0x1dc2083c5170dc5 0xee4251442388c2))) (q (q (w 0x16b62a2871c88d3 0x13e22f7c2e90a7d 0x85c3364619841a 0x7ac10c864b8d6e) (w 0x192e32e864a8d63 0xe42359c4c909f1 0x118c18a46b7808e 0x1ce6168868a8e3b)) (q (w 0xe423b8c0250811 0x118c21d4777810a 0x1fb618c838c8f83 0x90a3fcc113028d) (w 0x684259480382fe 0xc5240bc5010a0a 0x141220dc41b083e 0xcbc18a482f8772)))))))) (q (q (q (q (q (q (q (w 0x20d620d84a29067 0x1c7241bc3ed0629 0xe240a3483988c2 0x20ee31384b88713) (w 0x178a3bfc3b30efd 0x178e18680011012 0x2026123824d1015 0x19ea41ec3c10629)) (q (w 0x14ea41fc679091a 0x93c13f43f587ea 0x17542ba85bb1083 0xe322bac545060a) (w 0x119429f45bb86ae 0x11041b8843c9087 0x211e322858c908b 0x1c9e2a387270a51))) (q (q (w 0x1ca424a48498a2e 0x212e3d6864c8e53 0xd0e1a183490bc5 0x10f421d804f06bd) (w 0x9fc3c6813c8693 0x153c16d8300909b 0x15543c38300909f 0x21461bd84e88f0f)) (q (w 0x17da429c0ff0271 0xefc41e45f7908e 0xd1c077842c907b 0x14040f28850908f) (w 0x9cc15c48558a0e 0x3b409c485784d6 0x216e224842c90b3 0x1ada0cbc1970415)))) (q (q (q (w 0x1da424a46b7809e 0x136c25f47698856 0x217e03a839290bb 0x13d2430c78d04fd) (w 0xe6c24c44f5873e 0x2196326854690c7 0x1ca2433c45b0e51 0x191432648698892)) (q (w 0x14bc321c5470c86 0x17a62f4830c8c9b 0x51a435c6410a61 0x15cc32a486d80f6) (w 0x21c62a382af10df 0x19542e1c5e10b85 0xe32439c54704fe 0xaaa010c3910042))) (q (q (w 0xee4010487585a2 0xdec1bc84a290ef 0x1cf639e854690f3 0x10b23e0c3550f81) (w 0x179c186487b81fe 0x21f614b83008bcf 0x151a2fdc6070bf5 0x1441ae486f90de)) (q (w 0xaaa43fc4c1097e 0xb04185486f90de 0x151c425842a9103 0x220e23087369097) (w 0x4ea442c2e70575 0xbfc325488780be 0x1d5e24587568c97 0x214a2b6c5530ad9))))) (q (q (q (q (w 0x121c42d4853891e 0x1d262ab874890b7 0x1da2434c48710d1 0x153c3874769890e) (w 0x1d3e2aa874e8e1f 0x22b2c5650001 0x158400045678ace 0x62b180008ac3)) (q (w 0x5e2021c5770085 0x16640bc45638b2e 0x165e2cd81788aef 0x76a0bcc59d02f1) (w 0x16e413141db8b56 0xc362f2830c84c7 0x151a2ccc6550a8d 0x19142c345478ca2))) (q (q (w 0x10e32280428b0f 0x98a0edc64503b5 0x181c2c042638c8a 0x162630385888b03) (w 0x182a2c1c5e10b05 0x18f42d0459b8c7a 0x15de31f85768b3b 0x22b0c62f0ac1)) (q (w 0x187c2cb40018c3e 0xc3630f830c8b2f 0x179a2b2c5fd0ac9 0x174c2d245a18bfa) (w 0x16a62e985a88b4b 0x1d4a2b3c5d30acd 0xfbc41645ab833a 0x174e1bc861a8b73)))) (q (q (q (w 0x1f8a2f0c54d10d1 0x179627481e502f6 0x3d443a45e7902e 0x181e16383008bfb) (w 0x732305c37b0a09 0x134090461b809a 0x2cc402461f8576 0x1c942ea462f800e)) (q (w 0x18fe39e84f88c7b 0xd82322c4df102d 0x19461c9838d0096 0x140428381e509d1) (w 0x14fc0f384e68cab 0xb6616c85688e7b 0x7323a9c7cf09f1 0x18f418247e38092))) (q (q (w 0x21a61748540905b 0x18fa43ac2851101 0xf3421e463f8992 0x22261b7843a9103) (w 0x222e32985930271 0xc021a1c3d10685 0x18f4180488d8bbe 0x18662638618911f)) (q (w 0x114416d87670a65 0x78427547678a2e 0x224e25f84c51123 0x187244ac01f0011) (w 0x7660ec84d30b42 0x1cca06ac0d50011 0x14ea269c4d1099e 0xd5c449453b8e7a)))))) (q (q (q (q (q (w 0xc1431284fa8c3b 0x9ce13985408c4b 0xc5239ec371097d 0xfd223ec47d08fe) (w 0x14ba1fac5c707e6 0xcb4280447f8992 0xcdc28148938662 0x8f428348978a0a)) (q (w 0x226e1b9835e9133 0x143c28680ab07a5 0x135c1aa84be8157 0x11fe28b847e8a1b) (w 0xaf22b8c5710ca5 0x43c15d489d85d2 0x22861338256913f 0x229615f88a3857a))) (q (q (w 0x18ba453c5d50609 0x704275462f816a 0x171a454c4c5097e 0x135443f48ab89be) (w 0x1c9c3578300915b 0x11bc23583148d5f 0x13141bd889088d7 0x135c25f446f897e)) (q (w 0xfcc1bb86ac9123 0x13743e985408d5b 0x22be16483008fa7 0x2172458c2f70a81) (w 0xbbc2a0435586aa 0x77411f485d89ba 0x22ce41e875c847f 0x141a1a1c3cf0685)))) (q (q (q (w 0x31c09c43cf872e 0xdec1b9843a916b 0x22e6270853c916f 0x72a45dc2e50615) (w 0x15dc2db48bd83c2 0x1ac0044225844a 0xfbc39b406b80e2 0x11ac21f457787ee)) (q (w 0x1cde02483908b6f 0x224245fc5b90a85 0x1c8424a489186a6 0x87411085688e43) (w 0x230617482b8843b 0x201a461c3730a01 0xed43f643af875e 0x231618c8650900f))) (q (q (w 0x19522f2c3730bc9 0x179440b48c39186 0x20de1b888368bcb 0x1e221ecc3d90879) (w 0xc4c45548c7849e 0x232618984e69157 0x126429584f30609 0x1c943b187170baa)) (q (w 0x1e1a465c6530c9e 0x1dac15648cd8a2e 0x2136063884c8ed7 0xcee19d86450835) (w 0xcec28084df0835 0x19160f2853c8677 0xafa467c0f50855 0x72415f48d1838a))))) (q (q (q (q (w 0x235606b814691a7 0x235e07b80fb0acd 0x236610782150ac5 0x3e607c80fd0ac9) (w 0x11d623c84750629 0x11e6107821502f1 0x236e15e8267057d 0x150246ec4ff0725)) (q (w 0x43c15e48df88e6 0x238e119820491c3 0x81a037c06f0411 0x71415e48e5846a) (w 0x65c0c7820a91cf 0x23ae133853e91d3 0x10ea38ec3f30e39 0x10f2476c43f0166))) (q (q (w 0xe4a477c3f307d6 0x1f763ee88f1810a 0x1314260837306b9 0xe4c1b8883291e7) (w 0x1dc10448338722 0x78c0f2854091eb 0x23e60ce818e91ef 0x23ee15e80b10571)) (q (w 0x23f6077848f0275 0xe4a47fc3ef0a41 0x10f2480c31f00e2 0x9ac12b49038f1e) (w 0x5ec11487c6920b 0x24262da81f4920f 0x1e223fcc0d70ff1 0x1e261638545051a)))) (q (q (q (w 0x73a485c0af0011 0x2064474818f02f6 0x202a486c8e9009a 0x70c452490f83a6) (w 0x244e11981769223 0x23a248ac199031d 0xaaa48bc39100a2 0xb8c12b479d8f3a)) (q (w 0x13aa48cc2bd057e 0x22f425f491b86f6 0x1c3425c48bd898a 0xdec240470d83ea) (w 0x144248ec53f0a7a 0x93c13e45118c56 0x248611b88ba923f 0x145c2e786330a4d))) (q (q (w 0x248e0f384ea8c67 0xe4a18dc31b0add 0x15be1da86550662 0x195612382cd0551) (w 0x1e22492c5170dd9 0x13340ed4789849e 0x76e16b81af00aa 0x14e02980551015)) (q (w 0x15626083730989 0xb5e03080690cb5 0xb5c34f805d0cc5 0x13ee1d184fa85af) (w 0x1a42493c0690b29 0x3b4346492985b6 0x1a5a495c6bd0d3e 0x24b636386a901da))))))) (q (q (q (q (q (q (w 0x1302497c45b0929 0x155c27a493189b2 0x130449182bc89eb 0x1ae42cc492380aa) (w 0x169a499c2c90d73 0x6e60dc85a78aca 0x24d6263844310d1 0x24de11582270301)) (q (w 0x81c102801f031d 0x225249dc1bd1273 0x22561038205008e 0xf7249ec2bd11f6) (w 0x51a1f6c43507da 0x22067c0cf0222 0x14a221ac07900fe 0x45400447218e42))) (q (q (w 0x250605a8440927f 0x8124a1c26d0571 0x1f6a4a2c19f0332 0x126c290494785de) (w 0x1d663ac81e10937 0x1302483c4e1120d 0xaf226ec1bf09ba 0x250a415c1bd1056)) (q (w 0x126c28f494384ca 0xe841d586e08937 0x112422586988a3f 0x252e26c87c69293) (w 0x19ea4a6c4170ce1 0x20f4283494f882e 0x1b04225868892a3 0x255626a850292a7)))) (q (q (q (w 0x255e06c807f028d 0x241ed87f10ff1 0x7140e1811912ae 0x1fe608c82bc8fe3) (w 0x256631a82570575 0x2524347845b0dd9 0x256e28b866e9293 0x23ca4aec37b09cd)) (q (w 0x71426248f3838a 0xc3c188848292bf 0x1f464a487d08907 0x257629e895d0a7d) (w 0x62c037496184de 0x74011820880df 0x8bc114818092c7 0x1dd43c7848092cb))) (q (q (w 0x12061fb847d06ee 0x125a4b3c313078d 0x1240e74969873e 0x5ec4a2896b8412) (w 0xc2a4b6c19f0332 0x9cc3d4496f85d2 0x12042a0427389aa 0x13c08f44818a7a)) (q (w 0x25ce41e84a292e3 0x10b24bac4d50a79 0x43c21e4977868e 0x25ee22486a092f3) (w 0x1bd24bec3570721 0x20b24bfc5490aa6 0x1f1a4c0c55b051a 0xc4c1e4498383ce))))) (q (q (q (q (w 0x12410249858622 0x245e03e8916930f 0x6024c3c9870411 0x8224c4c23b046e) (w 0x15ba4c5c1a1033a 0xd84382456f861e 0x56c353498d861e 0x110c21e87d0931f)) (q (w 0x16a62d485ea9323 0x159a2f5c04500b1 0xc524c9c5e900c6 0x7942e949958a3a) (w 0xfb605983ec8ba7 0x21ea4cbc025031d 0x152c359487b891e 0x173e2a485ce8d67))) (q (q (w 0x221a423c48d108d 0x123c3a548878922 0x25a62ab89688e97 0x20ca48bc003122d) (w 0x5ec4a5483387e6 0x21262a488489297 0x3923b3c5490ecd 0x12244b440e58a9e)) (q (w 0x11fe2a8847e92d3 0x2442419c6ad1065 0xc3c4564911800e 0x1f7604287dc9333) (w 0x139a499c54f1265 0x9bc185499b83c2 0x267e15188ba933b 0x2686027843706c1)))) (q (q (q (w 0x1b244d1c2db01c9 0x269e1ab87ea934b 0x1cce26684cb0e65 0x19ba4d4c2a30615) (w 0x1a324d5c6e30742 0x73a4d6c6590742 0x12f402889af83c2 0x8144c389ae9363)) (q (w 0x16c0c18208935f 0x1a8c0b6865a9367 0x12fc02881ca936b 0xe8c36d41cb8982) (w 0x1f400449b78cce 0x130402a84ea9373 0x12ee1a384ba89d7 0xe324ddc3110641))) (q (q (w 0xfac07349bd87fe 0x48205ec0bd016e 0xdf402c43eb815a 0x8242d5839280b3) (w 0xb94171818086fb 0x14141c384be937f 0x270e05682ba9383 0x22e6270849b1171)) (q (w 0x17424e2c5170e01 0xfbc13b45978b2e 0xd4420d427787e2 0xaf402781208ba3) (w 0x250415d404f91f6 0x71449e49418236 0x2726087843e938f 0x25824e5c7cf0d65)))))) (q (q (q (q (q (w 0x126c29e496182fe 0x16e41f6853e939b 0x273446485208b73 0x10dc02748c992ba) (w 0x13ac0f284c0809f 0x274610d865a939f 0x190e2a486430b9d 0x2252417c23b105d)) (q (w 0xb0432149d38236 0xba4355845b01c2 0x275635182e70d0e 0x3824ebc2ed0575) (w 0x6f447d49d9893e 0x2776076868e93b7 0x27723a5c13b0e96 0xba429e49dd81fe))) (q (q (w 0x27862a9857093bf 0x81a4f1c5530e55 0x2796001801f039e 0x1a1e07a80ff0d0d) (w 0x63a4f3c0ef0d11 0x31c33f49e993ca 0x131c1a084b893d7 0x27be1de850693db)) (q (w 0x7dc0f9803d121d 0x243e07688b483e7 0x3524f8c2190605 0x1a436d49f381a2) (w 0x1ac432e86d493eb 0x1ac6147882c8cbb 0x10b2416c07311c9 0x62c104476b8ed6)))) (q (q (q (w 0x114e22985a091cb 0x24f216ac2d505b1 0xd6c26242d983ce 0x218e209886286b7) (w 0x622229c45708a5 0xf8c19a4457802a 0x16740c44335884e 0x112424b41898ac6)) (q (w 0x27de1ab88ec884f 0x15724fcc3570041 0xd5c43b49fb81f6 0x27f61e2850490ef) (w 0x130a4ffc48b111d 0x13ea261c4d706a6 0x16c10444fb8446 0xab43b7813e9403))) (q (q (w 0x152c1d58426827f 0x280e1968506884f 0x178a502c0cd0ab9 0xfa405080110646) (w 0x125c299836b006e 0x4a409d8139092a 0x164c3b186410256 0xaac2e6872d0b12)) (q (w 0x122c16880ed08b6 0x9943d340378a9a 0x17dc42340a184ce 0xdae44b878e8253) (w 0x128a245c01f11f1 0x16742b145898efe 0x17de28a87a88b3b 0x211e0d2895512d9))))) (q (q (q (q (w 0x14143e6837b0629 0xa440c2827c86f7 0x7e409a828292db 0x158c07b89fa826b) (w 0xb3c0c3818513f7 0x21c41548655026a 0x16642b985c30b6a 0xb3e0658a04826b)) (q (w 0x6c40c381851011 0x6cc35c4655835a 0x28162cd84a48d73 0x18c2b24a078ac6) (w 0x146c2b44a0980ca 0x283626a85049417 0x141a1bdc3f306f5 0x1d140fa4a0f8772))) (q (q (w 0x171402687ea8e8b 0x9b429e45c5898a 0x211e11788469423 0xf3a508c26f1421) (w 0x12bc18a4a13841a 0x20c61a38830942b 0x1a624e5c9cb0bb5 0x6f439d4a178a2e)) (q (w 0x286e10b86029433 0xaec15f81df05f9 0x15842c28100943b 0x15861cb809e8203) (w 0x1ad22c2c0830411 0x60c0f78a1f8412 0xc12510c20d00b6 0xb82511c28b043e)))) (q (q (q (w 0x102c07342e18b2e 0x289616d868c8b2f 0x82a513c1830e7d 0x17432c4a298106) (w 0x198c1cf866c9457 0x152c379451f8a3e 0x1b661d086d88cc7 0x28b624a84990892)) (q (w 0x28be14782930ced 0x264a518c0690279 0xf441f0836500ca 0xedc215842d11fa) (w 0x166439487ad0646 0x3bc22588650ae2 0x1c0e688fa80cb 0x28ce14783009327))) (q (q (w 0x226a1e7c4a7079d 0x199244dc051097a 0x1aaa51ac66f0892 0xb6c380497b92f6) (w 0x4a447e4a378d2e 0x116422a85e88253 0x1166147888e88ab 0x762447c59311f9)) (q (w 0x766297853306d2 0x15c43d683650859 0x4821b2c44710ca 0x602090c003000a) (w 0xb1c32c436984d6 0x155410c86b09473 0x21be127886e9477 0xd0e21683430855))))))))) (q (q (q (q (q (q (q (q (w 0x10ae28181e70e75 0xaea3b0c7610d15 0x112c3454a3d8166 0x29060ee8180947f) (w 0xbd445c4a438342 0x5fc179895c948b 0x27464e886a8948f 0x29262ab854d0e01)) (q (w 0x9060be817f0481 0x195a525c4170cf1 0x125c52583a1082e 0x17432f4a4d892a) (w 0x294620b8684949f 0x1b8a529c4170ce9 0x26aa52ac68d08b6 0x295e24c84950892))) (q (q (w 0x2966380845b0d2d 0x295c526844914a1 0x292c1cf871094af 0x1c462498495092e) (w 0x24ae493892b1115 0x72a522c17f1489 0xe7c39541cb89aa 0x1bb44a78a2c94b7)) (q (w 0x28b65268a57146a 0x1fda52bc39f14b1 0x19144ae47f78e4a 0x138c1f783488c8b) (w 0x138e29f85410a42 0x1afa4a9c9530d7d 0x1a3a52cc68901de 0x193242cc85910a6)))) (q (q (q (w 0x116c4d64a5d8992 0x116c4a64a5f9356 0xdc44d04a6194a2 0x1660f480589343) (w 0x25820f4c1eb0cb9 0x156427d465d84da 0x258605789c289f7 0x218a3a0c5590e81)) (q (w 0x153408144898912 0x109e24384268207 0x27fa431c17f1171 0x124449348b98ab6) (w 0x13e02782bc924f 0x1222032c48700c9 0x12344bb44878aa6 0x25de2aa8a1a8913))) (q (q (w 0x18fa358c5550d61 0x12341a1463f8a96 0x259e18889668687 0x26524e1c1e10301) (w 0x26563c7853f1156 0x1bc20eec1dd0399 0x284c04a49ff8992 0x119425140938126)) (q (w 0x1bd43e88642812b 0x1a6402e88fc9427 0x23f6355866f0dda 0x1b9a275c1e709d5) (w 0x1aca50dc69301ea 0x145c29846178c2e 0x6344c187e494c7 0x1bca0c6c2330f4e))))) (q (q (q (q (w 0x86c33447038e06 0x253434849838df2 0x2996443866c8d23 0xb4616880ed0555) (w 0x812533c1ab0551 0x60c40c496b92d6 0x1a1c4ee86a094d3 0x2e605c826294d7)) (q (w 0x23b2131c1bd0301 0xc52536c35708de 0x1cd2537c3190536 0xafc15d81ab0582) (w 0x22f61ab88bc8e6b 0x1b321adc1c706b5 0x11c421e4a3f947e 0x18f631e87d894e3))) (q (q (w 0x218a39bc0510e6d 0x72e0e5862d03be 0xe341878373102d 0x175435741df8ca2) (w 0x14e41b546af8e4a 0x23ae13588ea86d7 0xcbe197833301cd 0x29ce36b845b0d15)) (q (w 0xd7236cc6d90cc9 0x122434f4a75870e 0xc45e4a778d4e 0x29ee096884294f3) (w 0x124635284910db9 0x824105819f04c5 0x98e16d88cc833f 0x123e373848f0d49)))) (q (q (q (w 0x29f6373848d0db9 0x29fe375848d0dc1 0x2496083848d1249 0x3924d2c9a50d11) (w 0x128a540c9a50f76 0x197a541c0e10eea 0x28e618085ad1472 0x139c0bf81e709c5)) (q (w 0x11941a483d50b8e 0xbc19f44e381c2 0x60c4c3402f8962 0xa5e14b8a80950b) (w 0x167a089c11307b1 0x1ef446643d9822e 0x151451c4a818df6 0xcee1dc833a9473))) (q (q (w 0x2a0a543c517052d 0x2a2607083b90676 0xc82545c2db0f0d 0x123435f4a8d8662) (w 0x12343714a8f8d7a 0xf6c4114a918dda 0x1a34246868e9527 0x106c1bc83f4891b)) (q (w 0x231e2a288c68d1f 0x38e2a280e30a61 0x138a444c8890691 0x138e07085c710f2) (w 0x22da54ac16b0da1 0x38420d83f507fa 0x138e41e84e287eb 0x1f0620d83fd0f81)))))) (q (q (q (q (q (w 0x22de26082b50a81 0xe3254bc5d101c1 0x124454b843b07f6 0x38254bc0e10946) (w 0x15d43614a998836 0x8c40c864b145e 0x5940af86d101b6 0x2b406080e1023e)) (q (w 0x1acc2c5813682bf 0x4de334898300ba 0x8240d5820d0c2d 0x132409b86b50416) (w 0xe5c37c86a50dee 0x1bec07083bb0772 0x35406080db0046 0xe1c1c28409015a))) (q (q (w 0x10f421d80e90682 0x2a5c1d68a990f72 0x1dfa06dc49101c2 0x38454b80db07aa) (w 0xee430e40db8922 0x124454b80db075a 0x26a427340db81c2 0x5bc17488690ba6)) (q (w 0xeec0af897901aa 0xeb41dc88830f72 0xe1420480ad070e 0xf5421e868f0876) (w 0x38454b80db0efe 0x106a056c48f0922 0x36e4de80d586a6 0x63209bc49d01c1)))) (q (q (q (w 0x5b404387a7137e 0xa3c54a867e82bf 0x57a0c6c0e10526 0x119c2328855095e) (w 0x4de09b80ac82bf 0x57c15183090fc9 0x57e05680e108ca 0x1b22184ca870da1)) (q (w 0xaf418486990f12 0x14143f281e703c2 0x57c368816f0132 0x119c23284430cfe) (w 0x2b42308463062a 0x207c004415f81c2 0x12bc21b815f03cf 0x30423285bb1186))) (q (q (w 0x10cc2048393003a 0x201c1ac81370632 0x2b42308463062a 0x1be20afc49101c2) (w 0x1f5c37b84b90992 0xb040d585cf0c82 0x68c0cd830b040a 0xb04319419b8456)) (q (w 0xcfc25381a50616 0x1bec11585450336 0x110c0b68087005e 0xbe07080ad08ca) (w 0x73415e83090df5 0x12c40be817b05fa 0x5bc03b8097067e 0xc54233867f005e))))) (q (q (q (q (w 0x1184231844308ca 0x2b421b834101c2 0xe341ac8393003a 0xe4c204801d03ce) (w 0xc641c6843306b2 0x63430e8461062a 0x4dc248815f08ca 0x127c05680e108c6)) (q (w 0xbe24780ad01c2 0x25e34982630df5 0x53c4e28a370f0d 0x384017815b0da2) (w 0x4645178a80815b 0xbc0ad86d1029e 0x1fcc363413781c2 0x56c368814f0d2e))) (q (q (w 0x1b0a0afc0e1005e 0x1b440a786930fe6 0x5be070802f02b6 0x63654889251515) (w 0x176c1d182230ea5 0x1e1c180810712b6 0xfd409b419b8a8a 0x10f407084210816)) (q (w 0x38424e8a7d07fa 0xbc0ad80e0826f 0x13e428d873283cf 0x12ac25485290a32) (w 0x176c31287170f9e 0x88c2d683a30bb2 0x98c37f866f0dc6 0xbc0ac8545015a)))) (q (q (q (w 0x1294055430981c2 0x166c14e84c90157 0xcfe291879501c6 0xd4e2a285170a4d) (w 0x272a1fac2490ea1 0x1a5411185ad0746 0x1a5c34c868d0cb2 0x10ce25180e08747)) (q (w 0x148c08384fb12b5 0xbc0ac819b01c6 0x4dc219419b81c2 0x118e07088390867) (w 0x2e204ac09501c1 0x12ac26984678492 0x63429384110832 0x175c16d8545124a))) (q (q (w 0xa3c42785d90e2e 0x2494072448f9522 0x110c23a848d05b6 0xa3c5418a910866) (w 0x4dc0f386d108c6 0xa3c427413781c2 0x118e16d86928867 0x1bec072c51701ca)) (q (w 0xa3c0a7844308eb 0x384017815b0da2 0x12c61ff81de8923 0x1244251840b012d) (w 0x53c0ad86d1051e 0x5e204bc02f01c2 0x146428d85a103b6 0x19a435a84a90956))))))) (q (q (q (q (q (q (w 0x1c5c294852b0d26 0x192c18285d70bb2 0x44448641db8a8a 0xc7c20080090f4a) (w 0xbc04288f1122e 0x10040ed86f68803 0x1b44544828f0df2 0x53c0ac815b06c6)) (q (w 0x384541840b0836 0x25e04b8137005e 0x1c04375845101c9 0x12f447440e58d2e) (w 0x2144788777063e 0xb6c53141db805e 0x1bec2978a170a8a 0x15144bb85d70f22))) (q (q (w 0x19bc4d1865886c7 0x364204440192b6 0x1ad2248c02f063e 0x205c26381db06c6) (w 0xa3c09b8a830802 0x110c017814f02b2 0x79c36880e10946 0x3a40b741db812e)) (q (w 0x23a420381c5028e 0xbc147808511e2 0x1d9c34943638da2 0x192c200c6fb0dce) (w 0x11bc41b849106c6 0x1b440ac814f03b6 0x384251802f03ce 0x76e09b8a83012e)))) (q (q (q (w 0x36e07080db026d 0x76a1b1c15b0da1 0x128a04bc09701b6 0x36e04b80e11072) (w 0x10fc1fd8143071d 0x174438e802f0876 0x36c04b813701c2 0x275c1778180812f)) (q (w 0x1d740e584af0576 0x1cd450d86c281b7 0x151437386b5085e 0x192c18285d50bea) (w 0xf341ee80b501b6 0x50c14784830812 0x5641a0805b028a 0xe4c3688443029e))) (q (q (w 0x128c4788651071a 0x151420f831903ce 0xbc53e8311061e 0x14ca09bc09701c2) (w 0x5163808a37138a 0x11d20edc7890d8d 0xbc147814f012a 0x128c22181e70da2)) (q (w 0x25c09b80e1083e 0x25e1478474812b 0x25209bc2db01c5 0x272c2d643fb93b2) (w 0x107e04a83970446 0x10be017815501c1 0x39223ac3d70811 0x2540708a7d0772))))) (q (q (q (q (w 0x1bec20f86f681cb 0x114432c441f851e 0x25c20f86650cde 0xeec017814f01ca) (w 0xa3c04a80e114fa 0x29f41dc86f8812f 0x5ba072c0e1012a 0x1b9c34986c301ea)) (q (w 0x5be070802f029e 0x1684160846702f1 0x131c26684cb0a82 0x12a425587cf09f2) (w 0x175c2ed86930dee 0x151411185ad0c4a 0xeec3348095072e 0xeb41dc853b0a2a))) (q (q (w 0x53c070809514fa 0xf7c072802f051e 0x25424f80970efe 0x55433f8a7d01c2) (w 0xbc1b180e1005e 0x70c474409781c2 0xf5441e86f881cb 0x254070849f1112)) (q (w 0x117419f441f812e 0x66c2e784a9099e 0x25c212835304c6 0x5640a783a305b6) (w 0x18a427680e1005e 0x1c5c2eb87910baa 0x10cc2ed87cf0bb2 0x5640a7828f0746)))) (q (q (q (w 0x98e27680e1005e 0xcfe3fc88a1057d 0x2e2131c263083d 0x17a42b4824905a6) (w 0x148c27c84cd0996 0x176c31287cf0956 0x106411184110bae 0x1a1433783090b5a)) (q (w 0x53c0aa81590d32 0xe5c01780e10a8a 0xa3c37f84ed012a 0x38413183628173) (w 0x2e420f4263805e 0xbc070836304c6 0xf5434784e28173 0x38405c84651112))) (q (q (w 0x38205cc097012a 0x22131c0950846 0xf5424883d90226 0xeb401783150836) (w 0x98c04a80e10766 0x204a04bc0970172 0x106422f8629066a 0x63414b85d5018a)) (q (w 0x2a44246884f0f12 0x2a3c12789250526 0x20fc01780e1029e 0x44e0f386d08173) (w 0x3242f140b98172 0x3c422e845f0832 0x2b434b81db014e 0xbc0a7815f028a)))))) (q (q (q (q (q (w 0xc042eb879101c2 0x299a053c5450592 0x66c26384c1049e 0x17543968097014e) (w 0xb2418085db0f9e 0x2092053c28f0a8a 0x20f41ea843d01d2 0xc042ea872d014e)) (q (w 0xfec05c85450592 0x29e0708095051e 0x1e542cd829d0155 0x104420c862906da) (w 0x23342ea89a501c6 0x1a2416d884f0a2e 0x109404b84b5014e 0xbc0a7828f0172))) (q (q (w 0x129428940a781c2 0x159c31483cd0c1e 0x3a407885d5087a 0x1fcc18080c50192) (w 0x1b24163824f118e 0x15140a780a70d32 0x25c25a802f01c2 0xd8c14783fb0172)) (q (w 0x204a053c02f01c2 0x18a407480ab9102 0xc0433885d50ee6 0x151414782c9029e) (w 0x44c127802f01c2 0x2e405386850cea 0xefc43f40a787f6 0x4dc263848f14fe)))) (q (q (q (w 0x79c368814f091a 0x25c04a802f01c2 0x20fc49282931522 0xafc0e48008815b) (w 0x1ad205cc0971142 0xc142ea871f03ea 0x6ac0e2805b0c96 0x20f420289230f36)) (q (w 0xbc08c80950a8a 0xa3c1ea809701c2 0xbc0ac815b0da2 0xbc08c843d01c2) (w 0x29e05380ad07f6 0x56c368828f02dd 0x51a056c0e1005e 0x2b2062c0d90102))) (q (q (w 0xee41d680970c3a 0x38e04a80e1014e 0x3c601780d708e9 0x44e0e289cf0f05) (w 0x44c325814f0801 0x38c1d688a9070e 0x29c1dd83b9012e 0xbc0ad86d1012a)) (q (w 0xeb41dc861d01c2 0x25c04a80e1014e 0xde425f40a7885e 0x504202843c81c7) (w 0x29c0708465005e 0x126c48382f8826f 0x1ea413984d50396 0x197a0a2c097014e))))) (q (q (q (q (w 0x13e40d582231036 0x10e439687cf098a 0x57c51c85d50bb6 0x2541cb854501d2) (w 0x5143688159012e 0x1194017814f02b6 0x1be20afc0a701c2 0x176c3e7816f89f2)) (q (w 0x51c21a864b060a 0x131c204815f07b6 0x26141e485c7065a 0x1a3c1cb8545028a) (w 0xd540ac814f012a 0xbc0ad86d1051e 0x29c04b8465026e 0xcfa09bca7d01c2))) (q (q (w 0xf541ed85c7097a 0x4dc08c843f087a 0x29f42328097005e 0xba09bc0a701c2) (w 0x29a0a2c0e1029e 0x5ba0afc097116e 0x1f3c0c081970c96 0xb0417683010bb6)) (q (w 0xe1420483ef0a7e 0xee41cb8545098a 0x1b44147877f0776 0x50c42e868f03ce) (w 0x131c01780950282 0x38409b80a702be 0x12f43bc4141812e 0x50c088815f0282)))) (q (q (q (w 0x4dc04b802f0246 0x2e41c280f08283 0x25c04a82bd098a 0x2e60178137018a) (w 0x2406b838901e1 0x50406280b90392 0xbc347877f015a 0x25c1fd8137012a)) (q (w 0x29e2056c0e1014e 0x2401282430412 0x50c17c82fb02fa 0x1dfc2bb81e71086) (w 0x10fc3e983d90232 0xd5c232814511da 0x4dc1dc83bb015a 0xbc04a8097014e))) (q (q (w 0x256392802f81c2 0x25e2a885490e01 0x1bfc37184890dd9 0x21f4063870a814f) (w 0xddc30540ad805e 0x3864ff86f28173 0xbc372894f0e51 0x4de11a820881e3)) (q (w 0x1aa20a0c4d5112d 0xaba0a2c69f073e 0x1544375415f8ede 0x6362a886a882df) (w 0x1ad40d985530de1 0x76e2a886f88337 0x1b520f3c02f0e51 0x289437142638e8e)))))))) (q (q (q (q (q (q (q (w 0x42c0848008852f 0xb1e11788e48217 0x255a070c0e10de9 0x70c00442f9820a) (w 0x834160893c85f7 0x198c37a43098602 0xc24182432d9492 0x2574322899e8613)) (q (w 0x187c460433585d2 0xbc425433f85d2 0x1354240881686a7 0xd8e017872086ab) (w 0x4f209cc02f0271 0xbc24c413d805e 0xdde017849486db 0x1d2209dc02f0275))) (q (q (w 0xbc2164379805e 0xe8e01784288713 0x10c21d6c02f092d 0xbc3a743b3805e) (w 0xe0e0178382877f 0x16521c0c02f0701 0xbc38743c9805e 0xfee017884887b3)) (q (w 0x1c9a200c02f10e5 0xbc2cc4411805e 0x107e017864e8833 0x194a214c02f10c9) (w 0xbc2a3442d805e 0x10c60178870885f 0x1caa219c02f1115 0xbc4994435805e)))) (q (q (q (w 0x117e01788ce88bb 0x15c2233c02f1301 0xbc45a4475805e 0x1236017864c8907) (w 0x190a247c02f0e95 0xbc3b54491805e 0x125e017890e892b 0x278a24cc02f0d61)) (q (w 0xbc4f0449b805e 0x133601786b88997 0x1922267c02f0c7d 0xbc09a44d3805e) (w 0x4fe017813e826b 0xd9222cc02f08b1 0xbc5264365805e 0x13ee017871089c7))) (q (q (w 0x2132291c02f1475 0xbc4374533805e 0x151e0178a5c8a8b 0x21622b8c02f1425) (w 0xbc4974575805e 0x16560178a2c8b17 0x24aa2ccc02f0fed 0xbc433459b805e)) (q (w 0x175e017863c8b5b 0x232a2ecc02f14b5 0xbc51845db805e 0xbe01786ae8c17) (w 0x10b230bc88f0859 0x4a4344461f8bf6 0x4a635f86bd0d8a 0x81a312c0890411))))) (q (q (q (q (w 0x279a245c2050916 0x4f2314c13910a6 0x10542f4463380be 0x111c1d6440f881e) (w 0x3b409d43998732 0x18f63a2813c882b 0x28c2f1463f80ba 0x28c09c43e787ce)) (q (w 0x1062051c0c301ba 0x195414040c3876e 0x191608a88d28c87 0x10c2324c1c5032d) (w 0xc84204464b8366 0x193e1b78a748c9b 0x1c1a329c41706ed 0x28a44dc46558436))) (q (q (w 0x20ac0cb81808cc7 0xfb4204468f8386 0x130426c89228d33 0x1a7e50a88b289b3) (w 0x1abe07f80ef0ec1 0xd72136c26d0a7d 0x11402c435d86e2 0x1f6a022c391013e)) (q (w 0xcc432846b19286 0x1ae623b88aa8d67 0x1222380c5550da1 0x13541a447078886) (w 0x4b42a0470b89be 0x1c3e04a88a6825b 0x2562388c05d0275 0x1dbc156471d8242)))) (q (q (q (w 0x15d431486be8e3f 0x19f43e180ac8aeb 0x1202056c7010d9e 0xdbc43f462989aa) (w 0x7141844721897e 0x7e00f80888e4b 0xd3e1a785a90375 0x120a288c5110851)) (q (w 0xef428245a981de 0x1ca644684188e4f 0x10ba395c3570881 0x11241bb47339076) (w 0x1d1617382bc8e6b 0x6f417282271279 0x152c04a886a85cb 0x2d412b47478992))) (q (q (w 0x1d2e1d583ac8e93 0xe223a7c7590d61 0x24d427c47538896 0x23223a5c3ab0e96) (w 0x1d660de895d04d6 0x1d8617688570a79 0x1cea3b3c1c50c59 0x1c6a16cc50305b2)) (q (w 0x1414280820d094e 0x1cce1a387328e37 0x186e15d861b0571 0x36a16cca1905b1) (w 0x224c0ad87b70242 0x1ace18786b281b7 0x2a41f0803f0bc5 0x17ec1b2845f10f6)))))) (q (q (q (q (q (w 0x10b42c9813b0022 0x79c19180ed0866 0x106c234403f88ea 0x30e061813a8153) (w 0xc8e2a6845b08e9 0x132a22fc31f0fb9 0x3d43a9476b8896 0x1dbe1d0849a8ea7)) (q (w 0x1c02246c5170919 0x25c421e477382b6 0xb7c2b1443b8876 0x197446442dd85ba) (w 0x1de614786ba85bf 0x1e1e380870f0d39 0x191632281c91145 0x1e260bd84e10f8d))) (q (q (w 0x195a3c8c24f0861 0x15dc3d447958526 0x1e3e1da83af0f1e 0x251a2e2c3570b89) (w 0x18bc3f7479b82fe 0x27223dbc0070236 0xac07347b988e2 0x28340d0875c8057)) (q (w 0x1f0e10586b48343 0x18b40d0823f1419 0x28340a086288343 0x1f1e14685328c53) (w 0x51a025c04b0c9d 0x1ab41bd464f92c2 0x17ae1ba85ea86f7 0x1a8a356c6af0d99)))) (q (q (q (w 0x24a436747d392f6 0x147c4db86f28faf 0x1bce0e284c08a3f 0x66c3eec5530d81) (w 0x90e27f82428337 0x2274475812f009d 0x1202027c2e91182 0x13fe38283910ba6)) (q (w 0x268443483731335 0x24dc13582bb09fe 0xb940e2895d0412 0xdbc1c944ff85d2) (w 0x154c3334705872a 0x1fde03b83928fe7 0x95a3fcc2b513a5 0x28544a8480791d6))) (q (q (w 0x11b623688aa9033 0x206e232841b12e5 0x20de4cd879b09cd 0x1ffe041831f0ffd) (w 0x20ee18883d51205 0x24c241fc2f1113d 0x15342c548498382 0x153e2a788ae8b17)) (q (w 0x1cd22acc55913e1 0xcdc35947358a9a 0x1ace2aa8a22866f 0x13921b1c55306c5) (w 0x152c2a344e5906e 0x152e2a685ac8a8f 0x19122a6c1150d1d 0x156c2ed45ad800e))))) (q (q (q (q (w 0x176e177874e8ab7 0x1d62322c5550e35 0x1554017468f838a 0xbfc3808302805f) (w 0x12362a4848c8607 0x15322aac5570bb1 0x71426c454d80f2 0x155e0bf85da89b3)) (q (w 0x2802032c55300c9 0xa8c3cb45d9841a 0x1c6e1ea881a8bb7 0x1d3e09985511259) (w 0x12ea336c5510cd9 0x16821d9c3b30a16 0x19ba226c44f089a 0x154434b444f8a92))) (q (q (w 0x142e2a886c68977 0x1d6621a8a5f03cd 0x194a094c1290d35 0x602329c6a30f6a) (w 0x273c103479791d6 0x141452185009037 0x135e02a84d70e42 0x1002280c0c70cf5)) (q (w 0x1a8c33e8293018e 0x1c8614984108cfb 0x1c7e4ee871f091d 0x4ea0dfc1bf1271) (w 0x222247c48f14b2 0x1cca41bc005000e 0x1b9436d86f101c2 0xe8423a40e1865a)))) (q (q (q (w 0x11d614786d4865b 0x18662a086190615 0x22b201fc44b007d 0x1d8c216484b89ae) (w 0x153a27dc4fb109b 0x88c32d454f851e 0x27d435148578d52 0x2136380884c90b3)) (q (w 0x1b22068c0d1016d 0x1eee3dd868905b6 0x22331c6630415 0x217639f8111004a) (w 0x219636a839f0d95 0x1b32301c6030da5 0x14f2433c7010e1e 0x7940bf886b8a42))) (q (q (w 0x79647b847303c6 0x1a2230fc61f0911 0x277435f80ef0d0e 0x210443a882490df) (w 0x163c2df858d0eda 0x9b6137826c90e3 0x10d44d6844b0db1 0x143426b46d983ce)) (q (w 0x16c51386ba89af 0x1d5c429828110e7 0x1c0420c83b70b86 0x21d633b80c7145e) (w 0x2104009803b0201 0x1d5c09c80a30502 0x18ec1db85830b86 0x1b5c28b858b0a52))))))) (q (q (q (q (q (q (w 0x1c041b683970eba 0x21ca051c0c7082e 0x170c3ab82811082 0x1aa080c0c7076e) (w 0xd5c4be866111da 0x28c36a886506f2 0x14ac1cb8443094e 0x182431d836d06ee)) (q (w 0x1c0443a86cd0202 0x1ae33b8a2f082e 0xf9a051c7010831 0x4c0318101864e) (w 0x4e406f80dd0502 0xedc2c185c30eae 0xdb41bb83670146 0x213406384170e02))) (q (q (w 0x28bc33b806b0d6a 0x135439e88ac80c7 0x28e26486fa80d7 0x3921bcc4630df5) (w 0xe22072c00300fa 0x5f440144638bf6 0x13ae27584c08a53 0xcfe1748a3d067d)) (q (w 0x162e33582230da5 0x206a31dc0c710a5 0x1cf60e287830466 0x1b6a401c17b1275) (w 0x271a30fc6f10c3e 0x13ae0e284eb139e 0x218240dc0c70c7d 0x120e06384830526)))) (q (q (q (w 0x22f210dc21b0c7d 0x31c305484d8b8a 0x11141cd85e88c17 0xe6420781e7086a) (w 0x1c3a1ccc42d0ec6 0x1caa14ac215052a 0xc474440f87b6 0x1f6a03cc079038e)) (q (w 0x71e0e2895f009e 0x4de10481371225 0x76011801d0e7d 0xd3a21ac20d0931) (w 0xe240ea803900ae 0x1db43d6812b055a 0xe7c19140398b0e 0x4ae1b587a880af))) (q (q (w 0x225c0eac4810a09 0x5ec0ce896a855b 0xe5402887de869f 0x80e0d58202888b) (w 0x10021bec37d0a0d 0x1c042198729054e 0xba40e3448185fe 0x13f4245458782b6)) (q (w 0x1cae28b874689fb 0x19dc3808a2f0e51 0x14f426388308e7f 0x12542fc82c10c4e) (w 0x12560d983470912 0x1d2a09ac1b30269 0xe4a2fcc6210bfe 0x50c48e87d510ba))))) (q (q (q (q (w 0x257c0e3843706ba 0x239c09781230b0e 0x79a0a1c5ef05d2 0x86c33241c78aa6) (w 0xdb210dc6a10dd6 0x3bc241436d8aa6 0x2c605889048b0f 0x10cc1e480ed149d)) (q (w 0x19aa375c3c91456 0x120a335c05d02da 0x190e07682930c86 0x56c35386870905) (w 0x154c378870102ca 0x21043c6813c8e8f 0x1bc4380866b018e 0x93c3a3466b8aa6))) (q (q (w 0x1bc4335898e8e8f 0x19ae38082930aa6 0x31c2c785bf0c85 0x56c34a86a7092e) (w 0x154c378870102ca 0x190c0b586808c87 0x154c37887010d8a 0x1a0424186a68c87)) (q (w 0x914074816b02b6 0x154c37888c1113a 0x152437f45538e02 0x154e0d586430aa6) (w 0x4a20cdc1eb0335 0x4a6221846508f6 0x61c12882491019 0x190e140827f030a)))) (q (q (q (w 0xcd446080b11139 0x1c043e5816b012e 0x154c0d9850b0356 0x163c2df86428e97) (w 0x197c02e8293027a 0x66c0b5816d0cea 0x1db62a981b30e02 0x163c2df86430aa5)) (q (w 0x190e149805d027a 0x25fc0b585490d09 0x5ac33f47d58e02 0x1c0432187c510a7) (w 0x1e540b587f28c87 0x9fc142896f047a 0x3a409c858f0b7e 0x1c04460889d048a))) (q (q (w 0x1db4321897f0fe7 0x113a42ec1ab0e96 0x190c3f9885d02da 0x1d2c0d587010eda) (w 0xcbc00d80308c87 0x107400dc40901ce 0x9a409784df02e2 0x6043cb85b90ec2)) (q (w 0x24844b7823b047a 0x1c04174889d1182 0x214c4bf82e90d62 0x190c06380c10266) (w 0xc638081ab0e96 0xc40cd816b0ce9 0x6cc3808643018e 0x56c35240318aa6)))))) (q (q (q (q (q (w 0x1f14018812f8e02 0x8344f5863c8063 0x19920cdc70102d6 0x17432b86590b0e) (w 0x5940b5823d0336 0x91409788430e02 0x8dc1b487c50062 0x113a0cdc7010476)) (q (w 0x56c3ea87af1036 0x8f43e2819b0e02 0x66e10680310e02 0x5b44f5863f0cd9) (w 0x834380818d02d6 0x1c040ad819b0062 0x7520cdc19b0f96 0x95a0eac30f09be))) (q (q (w 0x99412a85571326 0x66c380830b03d6 0x1f5402e8532861f 0x5b40ad87af089e) (w 0xa144bf832f8e02 0x66c12287010616 0x17941c8419b861e 0x63438f850a861f)) (q (w 0x9561748254889f 0x1f522a9c2670e02 0xcbe122832f0526 0xcba2abc4650879) (w 0x66c133870104aa 0x25fc2a9819a84ab 0x152437d419b84aa 0x99e0b6870084ab)))) (q (q (q (w 0x2312197c3b90721 0x95423b877508ca 0x152612a87b30dba 0x152436e833b08d1) (w 0x14fa19dc7c504aa 0x21c409c4549933a 0x161e174861a8aa7 0x18f617a82f30301)) (q (w 0x176c30d463f8e02 0x190e522861a8bb7 0xc2c332c16b0541 0x1d863e2874b8e02) (w 0x152612a85490e01 0x1a1c24a87470d01 0x1256373833b04aa 0x5ac24a861b0d85))) (q (q (w 0x110c232847b0a6e 0x66c0f587010a92 0x1f143b9825509c2 0x19ac34044958ec2) (w 0x19ec30586a08a6f 0x164c0b585371062 0x7d42d785b30b96 0xdfc018870105ae)) (q (w 0x56c26387c50676 0x1f1424a823d041a 0x119441a45378e02 0xd1c030870c8a93) (w 0x14dc36286bf0cbe 0x8f42e9861b0a92 0x138426f8495041a 0xc40f58701098e))))) (q (q (q (q (w 0x1f1419d82550336 0x1840ad8128892b 0x291430d85410cbe 0xdfc380819b03d6) (w 0x125412a87c50676 0x29da094c7c504ce 0x164c24786a10d0e 0x7d42d785b30f5a)) (q (w 0xc2c0ad820d05ae 0x110c23285211422 0x150446f853d02ca 0x99c19d837f0062) (w 0x66c12a86430f8a 0x1254094870103d6 0x4a638082550c7a 0x1c0403480611369))) (q (q (w 0x4bc3e2437f8926 0x123e305867e825f 0x5ac0fc85b30b26 0x1f2409f44938e02) (w 0x4bc33f80c70d86 0xbdc0b5815b06fe 0xc438082c105d2 0x4be12a87c50676)) (q (w 0x2024029834b0085 0x84413f8247049a 0x1bdc36186930f92 0x61c0c8866913d6) (w 0x16fc2c682850926 0x16442d881f50b1e 0x5ec185861b091e 0x8ec3b981eb0336)))) (q (q (q (w 0x1c040b2816d02d6 0x1a43e28129025e 0x1dcc35280310676 0x57c20a40438f8a) (w 0x12ec285874f049e 0x1c440b6866c80a7 0x1d3c15785cd0b26 0x93c3e580310e02)) (q (w 0x632018c0430a16 0x161c3e5803102b6 0x1c040f5819b02f6 0x1f2c38081650086) (w 0x176c01841298086 0x5ac0b2815b031a 0x1c043e581290c7e 0x25c021819b03d6))) (q (q (w 0x92c15540318086 0x154434140438596 0x20f406d89988253 0x119423d877506d2) (w 0x9cc4ba88df04ce 0x7ac38082f309aa 0x27f206dc03102fe 0x952097c701047a)) (q (w 0xc2a06dc1db01b6 0xa8431f818103ca 0x252a09fc70101b6 0x4fc04b8181046e) (w 0x25e018870101b6 0x8ec31482e90395 0x1c0404b825503b6 0x1c02018c03103d6)))))))))) (q (q (q (q (q (w 0xc63e2803102d6 0xc435a89e9135d 0x63c4b18770812f 0xc435a87010466) (w 0x22441b871c81b7 0x128c27283b90692 0x20543d188ff0626 0x1dcc0cf89870a42)) (q (w 0x664434816502da 0x1f142f7826f0e96 0x1c0401886b50616 0x6ac02d8052827f) (w 0x6644a2818d0412 0xc2c3b9874b108e 0x1c0401886b502ca 0x14fa029c13f0f8a))) (q (q (w 0x1c04185805304de 0x48419b862480a7 0x250c25980db009a 0x1ad40d2833f0c6a) (w 0x25c13287010062 0x141c28281a50302 0x5940b687730c52 0x1274185816b0546)) (q (w 0x14c2328701093e 0x93c285404d8f8a 0x16a42c785bf04fe 0x12ec029846502de) (w 0x31c185828502ca 0x634380816b0252 0x25e3e28773009a 0x71432e84e710d5)))) (q (q (q (w 0x9fc12280971182 0x31c2d4858f0b7e 0x4a40c684bb02de 0x11cc23b8465009a) (w 0x5ac0b282a300a6 0x1ad41858773050a 0x1363e287010062 0x1ad4026823303b5)) (q (w 0x1f2a026c7010062 0x1ed2029c4770172 0x1f2c38f85bd010a 0xb0401886b50fba) (w 0x1c0402682e905ee 0x1a7c227409780b6 0xb0404b815b08e6 0x60402d82e905ee))) (q (q (w 0x1c0402982f305ea 0x1f2a029c04d0a72 0x14c04bc36b08ca 0x25c0264053809a) (w 0x14e0d58052812f 0x6043e5898b12a9 0x1c0402682f305ea 0x163206dc0310d6a)) (q (w 0x3d431d805f0072 0x19b40b78129031a 0x283422784bb0a16 0x36c0b5815b093e) (w 0xb040d58053012e 0x12d438082e905ee 0xe6018804d0886 0x14e02685390981))))) (q (w 0x1f743da805b0e3d 0xbdc160809701b6 0x55c0b681ab05d2 0x13438080530072) (w 0x73 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,534853572365972554773314044048),(14,1058448728514551943),(15,7600810746377189580938),(16,114363102478471),(21,65289410679054060817121415),(23,1139531657909903416),(24,1056815),(25,4239536166933935209913535662506119),(27,4612122900030191558685),(28,1139539913173500033),(31,4722803382065238892573),(33,1414162722144362522),(34,586846450401634976841080094856),(37,119860794843279),(38,16980082817),(39,76472048338016765945921694),(42,15772262570),(43,563012082338488349),(44,130302598029450),(49,8670834489341338189855),(50,436899194788372509),(53,9335137998014678515918),(55,792729753027223687),(60,129204361617547),(73,82215848109282772222312456),(74,3383424),(80,1085473625216540847),(81,138546049294443),(83,856730678146176996341057290266),(84,1085491220020060364),(85,13651581526869948735538),(86,554663031141271729860493410335),(88,16443138203),(92,132505983885488),(94,527418073891008798754985894024),(97,70370824765454),(98,113810125045895),(103,842260551761551502),(104,7748434236364347834515),(106,1058469622054510795),(109,9335110970366579818625),(112,623994323983093688972834766890),(113,129206643695818),(114,113812004266123),(120,8265123213312120291418),(124,1824007878944710662),(128,230281330858954635311359008774),(129,14020088509751603503133),(131,138552290484302),(133,102814874558598),(137,9298240006265349988494),(145,15771852939),(148,131951596937240),(149,76473561187229983072297136),(150,1139540462862049435),(151,1085497267669049473),(154,38690238395604160055992351),(155,72846045561347634380341390),(156,157232243359766),(157,157232243359758),(158,157232243326990),(160,1139543212648112304),(161,626471413208894518887053648016),(162,8855364983771751915550),(188,222104838832168),(196,1918668573440592896006),(198,131951999590430),(203,96218677321870),(208,76473450479729097831727248),(220,17531121683048928624328710),(223,1058442681200779432),(227,6510313560),(229,1139543212647989422),(234,1139543210634739888),(236,63140926257732844179407098236942032968),(238,1053939631262097546),(239,8892384605701536342214),(243,70375254491224),(244,1080969473349263407),(249,6125438744705404038538038238920710),(257,792729752825872427),(269,594277111143971224361338486806),(270,1842034374364004401),(274,33851841631294956146851856),(287,7084346957107501006992),(288,1080963428250927248),(289,71636566415978035972210832),(298,2064513),(305,8855301932278463569979),(310,139102986379445),(313,1139543212648267957),(315,7859263338288086687922),(330,576496489585778713),(331,9298086840439994327101),(332,106115288629401),(333,1139531116141191322),(334,3187027),(335,12886417560),(337,12416557208),(342,1139543212715114672),(355,1085463728806281351),(359,213857092165642),(360,11585118260681968443421),(362,1842040971433844776),(363,927828394320977935),(364,76171219020335034714685615),(366,1747465378990456861),(367,9335133493863080468652),(368,37478951172067865624117276),(370,106115422871725),(380,842269348257308807),(381,842269349062525062),(385,175926223011888),(388,96720965439677303217463352),(390,220457719136328),(391,76171219020321841917526158),(397,1085481323139809415),(401,68725986951197),(406,576514084792033297),(407,1085491219147604110),(410,76473561182725831944265880),(412,1135036313412165786),(417,104575478007445987801645062),(420,8634067138824709456076),(423,8634125667475641458857),(425,576511335945879578),(426,1139543212648104124),(429,129207314538635),(430,995415378242396298),(433,522470889263661112),(434,576514084724908058),(437,9335137990317962666160),(438,193520556769360),(443,1585337444088905816),(444,138548934615101),(445,132505983983792),(446,8892267506061763010702),(448,12322785372643846045710),(449,1504246261309063182),(452,1558296054712582170),(460,15053119678231719043097),(465,1558296054712647754),(470,1585337444088905808),(471,132505379938511),(472,116562259992721),(473,7343088963371213514556936636678170),(475,3547423),(479,15200626076826246586416),(484,70370824732686),(485,72543814250580058970390670),(487,132502963167313),(492,68723839205405),(499,28110329535413350150782982),(501,8043492070650799120522),(502,14832787611),(506,170428664815654),(509,8389328952),(512,70372502683670),(519,1058466322848104595),(520,70376529526840),(524,3539072),(525,15101272268),(526,14564294809),(527,3440768),(529,1013431426891784399),(531,12987070839973862924305),(532,3408000),(533,9298244509318241558704),(534,3506304),(535,3473536),(536,576493191252230170),(537,70370824765462),(538,1450049),(541,66499000698567076326113426),(546,8634058125027579355278),(550,1824008982483238941),(553,1824026575072108616),(554,1837521980522823709),(555,1324083581899038743),(556,8590467132),(558,562985691509047338),(559,70730204160213284889378951),(561,1932094823784333338),(563,53330676416537),(564,1085491220020134095),(565,121510733349021),(566,139104395944141),(567,1135039063265091786),(570,131954281152569),(572,1819489987075645487),(574,139103053611165),(575,1711436585461702748),(576,292766415130451990),(577,27489871282201),(579,193520556695625),(580,12765628834750780792858),(581,128104917229738),(582,8389492828),(584,8389361724),(587,1288061931101593625),(588,532528),(589,6510280784),(600,8892384605702140330191),(605,131951865372700),(609,1085496716705767594),(613,6510313552),(614,4722848401019082522671),(615,563012083009585200),(617,70373106745392),(619,1085496716638658740),(620,9298217461878128746650),(622,139103992930477),(625,106393072869272052497653852),(626,1080994218401956027),(629,1135039063264813231),(634,13577312604388730871887),(637,8855364980475297538140),(638,1085497817961980074),(639,5132043903511762050329466895646862),(640,981868287690530839),(645,131953878638650),(646,132506923524301),(648,70376529477682),(652,1693423834541760568),(655,1080987069696835665),(657,7583834159),(660,1080969475833340048),(665,252229069004021774),(669,9335151511563212128460),(674,70372771192858),(675,563013732679901276),(677,68725987016733),(678,842272098110136459),(679,175930249584699),(681,7121235878423977738262),(682,62128917250127),(683,1139534415481421978),(684,1441214007528095791),(685,508960090112925752),(686,213856219643910),(687,170426852646934),(688,6493907013966452818001),(689,213308745809960),(690,222652312666118),(691,224851335921670),(692,224853617901608),(693,113810124955694),(694,206715971444761),(695,9298244509316563935374),(696,9298167939323382202428),(697,3547451),(698,10552519497145680912406),(699,1103511116020621519),(700,3514641),(704,3514649),(705,3547417),(706,932341891634348167),(707,76473192036149335736828076),(708,1013430876934668495),(709,8633940996796946661425),(713,3514655),(714,871585958027251676400141205601),(715,6789090952341407989849),(716,70375724220472),(717,510087517066062512721049673750),(718,162181455118376),(719,990912328437547147),(720,222656742391880),(722,3350823),(723,164378196393990),(725,15637995687),(726,1058448727440834699),(728,3481903),(730,3547439),(731,986399382491603098),(732,1139526716819398811),(733,1058466322915647686),(734,72846488503903778604712080),(735,3449143),(737,3547447),(738,129207314800779),(739,139104060408020),(740,986399379740115086),(741,3416427),(743,208915598639164),(744,1013430327245922507),(747,576496490189807633),(748,96218407903247),(751,3547457),(752,68725987041368),(753,3099395317538511470598),(754,9298244509316631060680),(755,9298244509316631068872),(756,224306009833544),(757,111611974221965),(758,3514703),(759,1139544860908855483),(762,3383643),(763,1139543212648267893),(764,8356979212701937072297672758919185),(765,3514715),(766,11585118278274758623261),(768,3121505),(769,11806970155048624799792),(770,932341891634380959),(771,11806492703664504242205),(779,576510782163099662),(780,7464553198301734487226637532143696),(781,8633923006042299809964),(782,9298240006267497734348),(783,579423645832091459789945266202),(787,3481963),(788,1139543212648005808),(789,3416435),(790,139104396075178),(791,1053958323832209555),(793,1288072926217814033),(794,102816753819802),(795,3449203),(799,139100905865345),(801,626470506292979725097529393326),(802,8892393607397057765432),(804,1058448728514699406),(805,4722848400468722704410),(806,7969939309027394764934),(807,6936818032266620067982),(808,8634058125577939419334),(809,12987516721075648184345),(810,11142342353119804121105),(817,932341341542989970),(818,1013416031447056552),(830,8264852997334478094386),(839,76473413374560222181712043),(840,1008892088639234076),(844,995414278193504406),(854,65893541569970098078474267),(855,58035412769258448464633883),(856,103366643884202),(857,175926222856209),(859,114363102093451),(860,139104395993293),(876,65894057930196373654478936),(885,56220806644819972243841046),(889,129758144192687),(896,1572993),(897,8855446057364291846193),(898,113813212414094),(899,12766142253354638237722),(900,3383583),(901,76473450488742895968469198),(903,70373106712624),(904,1288055334031802385),(905,6420237140058287759494),(906,15033630809),(907,3449209),(908,3088705),(909,9335137992516986101964),(912,70376529526809),(913,119859249930267),(914,96722736381154323641933880),(915,1085497266461343889),(916,70373106745400),(917,68727060914236),(918,3383611),(919,131951059804241),(920,8855148803293056737310),(921,4722852930459380867114),(922,1585335794821455960),(923,114363102224523),(924,7084252354570109820987),(925,9298244509318241452204),(926,9298217465177468952718),(927,105563317305368),(928,1441214007528063023),(929,8855419025868775497821),(930,869297543829495962),(932,14161445043),(934,8080606234080313499791),(936,170428664791078),(937,12765583798203610259485),(938,8892375595203142484102),(939,1288082821822488590),(940,76169927396920721639481432),(941,94907133839717774592892954),(942,1139543212648366288),(943,139104396075210),(945,3514721),(946,113813010628743),(947,1139543212647997615),(948,38689205310399632647012378),(949,53332421509149),(951,53332220174353),(954,139103322218696),(955,936862535503962271),(956,105565598990393),(957,128655746220089),(958,113813010702478),(959,123709286916303),(960,120410080764051),(961,1058448728581857422),(962,3383607),(963,864777993632219166),(964,139104395591853),(965,157783676993558),(966,2547999),(967,9335137998014544224463),(968,70372703944730),(969,123158187999289),(970,83572547854352),(971,1139531664017686696),(972,1139516821147631770),(973,139100771688618),(974,2213875032012842385434),(975,2064501),(976,102815008776326),(978,932341340804694166),(979,1085473625686343855),(980,1139544862318485724),(981,2213875028713502097430),(984,114363102470286),(987,8634062628076712738963),(988,1139531115805499549),(989,1135009371148263485),(990,102265050898493),(991,9298212941231439749181),(992,129207717552345),(993,93469629595694),(994,1835137),(995,292761465650356238),(996,102265185861659),(997,16107962497),(998,132505715417264),(999,3481969),(1000,1135030266030686301),(1001,9298167939323516395550),(1003,8265006121920630620221),(1004,11806492703664302841873),(1005,103366643843242),(1006,123157785616442),(1007,8634058125027579117706),(1008,76171219020309195453202601),(1009,1053937981860438159),(1010,9298244509314483323048),(1011,9298244509315087335596),(1012,114363101986951),(1013,986402131404865678),(1014,114363102478537),(1015,8634062630277010899082),(1016,986391134476787871),(1018,138549069258782),(1019,936862535235526801),(1020,8080525187430506422427),(1021,87421308977286),(1022,10671546506),(1023,986402131606364295),(1024,105563719933982),(1025,102816149790893),(1026,8633918497494601515146),(1027,139102986330258),(1029,1918659564040838266886),(1030,32340684347767820887670790),(1031,986391134678106271),(1032,8634062628074497925258),(1033,203418040418354),(1035,132506990543048),(1036,8892344070006086434985),(1038,113262583201849),(1039,945868085222645907),(1040,139100838338653),(1041,990912328639144083),(1042,172627352576026),(1043,1139531116140675211),(1044,130303873360014),(1045,842269349196808334),(1046,1085463728873529489),(1047,8892393616749014556841),(1049,121510599188622),(1051,927828394523099279),(1052,123709890977992),(1053,139102919499930),(1054,132506252378321),(1055,1139531114798792861),(1056,170428262187030),(1058,120410617782426),(1060,132506923262125),(1061,9335137998014477090996),(1062,1058466322848366766),(1063,1441220604597829661),(1064,1135037413930541228),(1066,9298244509318241820880),(1067,8855148803290908991518),(1068,8265069173412978876431),(1069,12765709902292852490266),(1071,936862535235395729),(1073,139104395690157),(1075,981890277923291184),(1078,932332544376094859),(1079,8043618172539943247899),(1080,10589300389798348013590),(1083,8892389113150192607367),(1084,130307229155533),(1090,869297544366366874),(1091,1288072926217846801),(1096,132506923425997),(1097,132506990485703),(1098,792729753094414482),(1099,132506990485680),(1100,1085495067505336465),(1101,130305953980587),(1102,1139516821147566234),(1104,12685041810),(1106,102815746965650),(1109,139104395952333),(1110,9335137998014477091020),(1112,1139540462862344349),(1116,436884902009831455),(1117,869297544769175725),(1119,9335115471769533120691),(1120,1139516821147631786),(1124,9335133493863080427692),(1128,1058448728716075162),(1130,87421510377614),(1131,1842004685268148230),(1132,1747432393037717551),(1133,102816485294234),(1134,8892398110452433166478),(1136,986391685037899933),(1137,1085473624813813926),(1138,792729753027199111),(1139,1058449279075868826),(1140,96218677100678),(1141,139102986346675),(1142,120960977551507),(1143,120411087610010),(1144,936862535235526815),(1145,8670951612624504479882),(1146,932341891634348177),(1148,15637733510),(1149,103366643761299),(1150,708177872841365309530366246959),(1151,16443400372),(1152,114363102011527),(1153,1139531116342476954),(1154,16443138194),(1156,1950085030084952078),(1157,98416425255046),(1158,8633913992244431536262),(1160,102816082509963),(1162,12416508038),(1164,869297543829471378),(1165,1135039063399309484),(1166,76473561110659443088392348),(1167,170428262187046),(1169,9298240006265349947546),(1171,576504186167091222),(1179,106114953126063),(1182,846779546095444138),(1183,842260551895761030),(1184,986399381686542483),(1188,1135026963334570077),(1190,702645111263797276),(1191,981868288160776281),(1192,1085495068646342832),(1193,8265123232005697019962),(1194,1139543212648366256),(1195,96217939001479),(1196,846779546699251858),(1198,9335151511563211866284),(1199,129206173786287),(1200,103366643605651),(1201,96768768532615),(1202,132503232192687),(1203,1008923428546789520),(1204,1585329197751697487),(1205,8633913992795529773222),(1206,170427658133545),(1207,1139516821147680944),(1209,1085491220020134100),(1210,1139544862318485692),(1211,175926222905361),(1213,9298140884736309698590),(1214,1058466322915647630),(1217,131951059410991),(1220,132504104632497),(1221,128104850071694),(1222,8634058125027780444298),(1224,9298167934925336166493),(1226,9335137989217175961781),(1227,13356040359),(1235,1058466322848104590),(1237,9298086833846011830353),(1238,7600761199081552486428),(1239,8744810635517526139046),(1240,130305752514731),(1241,96768767614991),(1245,117111814414470),(1247,106115557187752),(1248,8892393622246572556431),(1249,130304208887976),(1251,1058449279075877039),(1252,990912328102273181),(1254,139104060145844),(1256,8855148803289835233310),(1257,8080516174183870578843),(1258,8265010643666361106462),(1259,1139513522210095258),(1261,846779546028318867),(1263,1139544861982597307),(1266,70729023428980979902242951),(1269,10200801303),(1270,1630433370859986986),(1271,1085495067438088337),(1273,10268893322),(1275,1058466873409659027),(1276,1058466322915647623),(1277,17833574498879822037737478),(1278,1085497267669303441),(1281,1085495067035623600),(1282,26106216547),(1283,477435989816868904),(1284,1823983689688825871),(1285,224857979977768),(1286,1139543212648169648),(1287,1085495068646301872),(1293,119857236893723),(1294,76169411027718040785748122),(1295,96768164479022),(1296,3288653839),(1303,12886147129),(1305,175930450911292),(1306,9298140877039728304144),(1307,9298239962829606625341),(1311,8043645193034236928064),(1312,98967926169768),(1314,139104395731117),(1315,9335151511563211907253),(1317,927825092632322126),(1320,1134990677303369817),(1321,837753100084912186),(1322,9298086840441269624910),(1323,76171181775491893016797263),(1328,9297861658260877844569),(1330,86447051188181290870628378),(1332,8633913992243559088167),(1333,981871590654828571),(1334,9298240006267497734291),(1335,9335038906177552965786),(1336,1139531116342124698),(1337,9298023790046486437952),(1341,9335151503315867771035),(1346,96768768434215),(1350,128106930692230),(1353,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518424,get4 s2518424 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518424 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283445589c1078d 0x283404d814109aa 0x14e01c80db0f96 0x56c45688370875) (w 0x20bc09788ff1316 0x1ae43d484d512aa 0xe40c082e905ee 0x14c02682f305ea)) (q (w 0xe638080310d6a 0x31c24b80ed10e1 0xbdc25d815b031a 0xe409482e90a16) (w 0x1c04026805302d6 0x14e115863e8073 0x13401886b50072 0x14c35a40398e02))) (q (q (w 0x14e380804d0062 0x102204bc63f0099 0x29ac3d583210182 0x26bc385818313ca) (w 0x140c1e084a1093e 0x1ad41a78a0f0a0e 0xbdc17a82c10062 0x25c01c804d05d2)) (q (w 0x1c040ad824f00a6 0x27ac076855281b7 0x36c090c4bb031a 0x5ac02682f702b6) (w 0x1c0206dc0530e02 0xa4c3ce41218242 0x60c33f83d514d6 0xd3c2818951135e)))) (q (q (q (w 0x93c06d815b0242 0xc435a809702d6 0x13417482f70582 0x1f1402980390e02) (w 0x27ac3c5813c80a7 0x26bc34d805f0306 0x140c0ad82930d7a 0xd3c32f8675141e)) (q (w 0x142c3ee816d02d6 0xe402981810456 0x13417a82f305d2 0x95438080310d6a) (w 0xe625888788063 0x1363f780b5101d 0x1b5c369872b0da9 0x1a7442b878680a7))) (q (q (w 0x1a406140979002 0x18436e40c38062 0x20840f340db8cd2 0x48601884170e42) (w 0x195c20b83fb0cde 0x18603086670f2a 0x4840838a5506c5 0x41e52586790526)) (q (w 0x54c0ad80610db6 0x18616b8307029a 0x216408380690d49 0x55c0b0816d02ce) (w 0xc12030c061060e 0xc41bb41078062 0x4be018852a8253 0x13e209fc0310a4d))))) (q (q (q (q (w 0xc4297415f8062 0x636018853482df 0x14c20ccc03109ed 0xc41d6419b8062) (w 0x76e0188300833f 0x14620f2c0310791 0xc420041e78062 0x8de01887688423)) (q (w 0x104204ac0310129 0xc420c42478062 0x936018841e8497 0x10b212ac0310851) (w 0xc421742678062 0xb2e01884308557 0x133216bc0310865 0xc426942f58062))) (q (q (w 0xc1601884588603 0x76219bc0310fb1 0xc449341d98062 0xcfe01883648677) (w 0x15121a7c03109c5 0xc42ca43638062 0xda6018859886cb 0x175a1bbc0310b35)) (q (w 0xc4078437f8062 0xc26018830881e3 0x1c3a1a9c03106a5 0xc430343ad8062) (w 0xf2601887908783 0x185a200c0311465 0xc439944118062 0x10660188724882b)))) (q (q (q (w 0x1d6201fc031007d 0xc4288441f8062 0x10b601886d88853 0x1ca2217c03109f5) (w 0xc432544318062 0x10ee01887208867 0x1862227c0310cf9 0xc430144598062)) (q (w 0xa56018829488ef 0xcb223dc0310c3d 0xc41cc432d8062 0x4d601881348733) (w 0x1baa247c0310bf1 0xa3c33040318062 0x98e13186c68927 0x125607884cb08f5))) (q (q (w 0x132c14b839f146d 0x3863e880e10862 0x1b4214bc00308bd 0x125e106845f8932) (w 0xeca24ec07f0412 0x17ec37386dd068e 0xd1e155862704ce 0x106c204827707b9)) (q (w 0x1efc0c086fd03aa 0x7ec15a83470b16 0xeb421881ab037a 0x2542ea80e90612) (w 0x28bc13e86d1048a 0x140aa8159053e 0x940c180d905f2 0x9342df849d0316)))))) (q (q (q (q (q (w 0x7564ab8119052e 0x1b2c13bca3f0911 0xece18488670d9e 0x102407383f107b9) (w 0x1e4c0a8842d0816 0xeca1f8c285145e 0xd1a1d9c207041a 0x175407483b30356)) (q (w 0x9f413385fb012a 0x6414b81d507e2 0x36417c807f004a 0x46412685bf000a) (w 0xd1e24e818312ae 0x1b7c22584870685 0xd1c37886e90d2a 0xbe4005829703aa))) (q (q (w 0x17ec04a85ff01d2 0x2e4ab811904ce 0x23c4414809d0485 0x2c3c188f30de6) (w 0xc24e80250316 0x2e03f89570232 0x17bc1f6837b0811 0x1f940c0896f04de)) (q (w 0xb940c589570466 0x62e00580d9004a 0xb7c0eac7d10929 0xad408c80e90616) (w 0xb9417c8153112a 0x55c0c5851f000a 0x56c4ab8119052e 0xcd40ea42438016)))) (q (q (q (w 0xc1c0fd82b90162 0x3a40c5851f0486 0x255c08c829702ae 0xbe4005815b02a6) (w 0x75628f81d48317 0x15b2121c51f0929 0x1d0c0af86230e2e 0x110c2a084c70dde)) (q (w 0xcd433f85150486 0xad4106851f03aa 0x62c1058209026e 0x46407482f9052e) (w 0x55c0a9815b12ae 0x50a09bc07f0016 0x8cc15c81130162 0x4dc0e28783060e))) (q (q (w 0x255c03f800b02ae 0x2a4c4b384848017 0x2447c88f30a0e 0x238c2a6860502b6) (w 0x1542758233105a 0x5343d0889d11b6 0x17fa03fc00b038a 0x1fc42b88365012a)) (q (w 0x10ac4c5848b010a 0x53411982c1137e 0x1fc0a9815702b6 0x44e0bd87e08163) (w 0x1bd209bc085078d 0x18d4150414394a2 0x54c05887a70226 0x2472058c23300fe))))) (q (q (q (q (w 0x1e9428389670a42 0x60406b815b034a 0x18d44ac81570fe2 0x2274174896f0f12) (w 0x2c611980b1029a 0x2274174868f0f31 0x10bc37741138162 0x1e9407287fa8317)) (q (w 0x244402641d58016 0x13603f87f11232 0x75402687d10315 0x54c0a681130162) (w 0x2c49f404d82b6 0x136026807f8222 0x1b42058c00b0011 0x23ec160804d060a))) (q (q (w 0xbc37f41138162 0x62e205837b07f6 0x10241908a8d1405 0xa3c2c586fd0316) (w 0x2c04a85d508ee 0x51c0fe80730f4a 0x134369807f01ae 0x1ce08981c50162)) (q (w 0xaec0c5c2c10609 0x1b4c03980b503ab 0x2c40268113038a 0xa34218407380fe) (w 0x91c28d81888227 0x3820c4c19303ae 0x6a414f814902aa 0xccc3aa81811192)))) (q (q (q (w 0x102c20483210622 0x9fc3a880150312 0x6ac100824504a6 0xc2410682bb13b6) (w 0xc1414784990582 0x2c0f587ef0da2 0x16fc04a85d5028e 0x2c406b87a5049a)) (q (w 0x13403984b500fe 0x2d40ea86d080e7 0x2c4026807301c3 0x134070407380fe) (w 0x102c1b440e180fe 0x2a34204828f0313 0x1e94026800b0da2 0x1cc07084a700fe))) (q (q (w 0x1fc48880b101ae 0x13619686ca8017 0x27aa039c4150dcd 0x254c0e3407f82d6) (w 0x93c21940b18d82 0xb04263819a81c3 0x75622484ca8353 0x16ac2748373071d)) (q (w 0x8241de89ef0e4e 0x78c3c4420180ee 0x1c640ed41e390c6 0x1162104c28f027e) (w 0xaac26587cf0886 0x90e11986288417 0x91e13f845704f9 0xd3a137c98b0301))))))) (q (q (q (q (q (q (w 0x1ce436b42978886 0x2c35a429f8f76 0xa7c3dd86ba8017 0xf543bf8392853f) (w 0xb9626586ee8543 0x242217cc89109ad 0x37a06dc24b01b6 0x4061b380dd0202)) (q (w 0x1aac26784eb0d4d 0x123a196c69b0d52 0x1cc432d832d012a 0x83411982310d52) (w 0x18a2196c6a30d36 0x41c200820d0582 0x17dc1044333851e 0x50425382c108fa))) (q (q (w 0x82626a85030c52 0xedc08385d90279 0x88c1d643358bbe 0xd5c07189f88687) (w 0x1b40a340e38c3a 0x10fc476811e80db 0x20ac46d8180823f 0x24021a3c1c50c92)) (q (w 0x194c339438f877a 0xf1e20b81c68767 0x5ba0dfc17b037d 0xfb622487350c02) (w 0xa54107825b0ad1 0x119c1cc82110862 0x5a4517425b851a 0xe6629186f8852b)))) (q (q (q (w 0x9ca1f8c3cd0035 0x724316406b80d6 0x10ae44d85c6882b 0x141a035c06b1095) (w 0x1e3409c4433845e 0x98c218445784fe 0x185425642638daa 0x11de20c86b488cf)) (q (w 0x21ba146c28d066d 0x27944b543378266 0x123e26e84d888fb 0x1a3a24ac2e90c85) (w 0x4cc1bb449d85d2 0x1fac2e2890c86ef 0x1f41ac800301ca 0x1b4c2a786c480fb))) (q (q (w 0x108c3f6449f8dfe 0x12861ac859f1072 0x110c1c6839705c9 0x100c2508359087e) (w 0x1b0a172c3590882 0x209c37f435981c2 0x1b1434a824f05a2 0x3a4125857306b2)) (q (w 0x1f435a8047021a 0x11e172811d0b8a 0x43635380e10d35 0x432168c2510505) (w 0x1f435a85c5008e 0xb9408b811d01d2 0x11c4fb8008808f 0x79c12885e280fb))))) (q (q (q (q (w 0x111c1f3410d84fe 0x4a41b68327001a 0x16043b180df01ba 0x9fc22b803b0b82) (w 0x40201dc0c70a66 0x4a41b6800d01fa 0x1d8c06f81390eae 0x3606385810b26)) (q (w 0x3f42238509046d 0x15ec2be855d061a 0x3c05283e90176 0x97406f80dd0656) (w 0x111c192810c801f 0x4a41b680fd0026 0x1c2430481390eae 0xa04007857f0b06))) (q (q (w 0x18e42e0856d025e 0x105c063803b001a 0x3e4fc807c801b 0x1d42009c4490919) (w 0x60c13e403b8eb6 0x6ac1858205050a 0x173441282af0582 0x1b22052c24f0b82)) (q (w 0x2ee221844904e6 0xf442f4834d0acd 0xd4c19f83890022 0x17ec077841105ae) (w 0x110c01740dd84ce 0xb140c98224805f 0x100424c87510586 0x3f628b843a81bf)))) (q (q (q (w 0x4060d681b11015 0x84207ec0fd0d91 0x1144349410d8f2a 0x116c24641178922) (w 0x25b4503850e825f 0x8461d8839083cf 0x7a6106850503d1 0x89606b83d70c99)) (q (w 0x1ad211bc5df0495 0x3a41e4425d80ee 0xb9611a86b484e7 0xa0a186c291027d) (w 0x7942e1805b14d2 0xf3c1b443258496 0x6f435a43278936 0xbe01781c6837b))) (q (q (w 0x18e36780630d39 0x1ad2184c3090d69 0x106434d432b868e 0x6fe11381be867f) (w 0x200a113c95f0d69 0x153c19f42298452 0x76c1118492867f 0x167412343478606)) (q (w 0xd4e10386b4869b 0x1b2206fc24f01bd 0x158a1acc77907f6 0xeac1df4369859e) (w 0xfbc48143ab8446 0x18a40a083150256 0x116c248412b88da 0xefe3648689053e)))))) (q (q (q (q (q (w 0xe020ddc5a70375 0x114c033839b062e 0x144c252860d0aca 0x10f421f83cd0682) (w 0xd32033c4b50886 0xc5e16282c30442 0x10fc08f857714f5 0x11c1ab84650b12)) (q (w 0x1154169821c823f 0xb4e18b8400843b 0x1b7218bc47b0dc9 0x8dc199434d80e6) (w 0xe6e16084008703 0x16c0f782030d69 0x64c4fd813b0792 0xb0c1628183002a))) (q (q (w 0x10043a8820d0902 0x17541278499051e 0x16fc1338593012a 0xea00ac6c3049a) (w 0xb4a01dc7850e5a 0x93c24c828f0a46 0x16fc04a85d50df2 0x1bea101c6c3049a)) (q (w 0x2542ea86c30a9e 0x103420981d88587 0x190422481d50bc2 0x1c6c1a441d5812a) (w 0x19a20ecc46d08ca 0x1b420b1c34302c6 0xa9c0554015802a 0x145c246819b0886)))) (q (q (q (w 0x1ec418a40ab81d2 0x5a4334419b8762 0xb16377867f054f 0x13543ae8331102d) (w 0xd0e3ba858885a7 0xd263c782d30b75 0xcba1e7c397001d 0xcbe1dc856f0bca)) (q (w 0x4ea11ac2350e4d 0x88408343d180b6 0x11bc21f41078516 0xa2e22e86fa8443) (w 0x19c21bbc16506ed 0xcda01bc685006e 0x145421443e782ba 0xfbe23888b087d3))) (q (q (w 0x11c41f789ed087d 0x1bec26480aa8833 0x93431b80950c82 0x143c1f283d28157) (w 0x2ac37c43e58a26 0xc32055c7230dee 0xb342b185170956 0x6dc2ae86f90df6)) (q (w 0x18c41b183c903a6 0x145c2a342cd812a 0x1b9c37d86f90892 0x32c06682cc861b) (w 0x2ae37b80ab05ae 0x139c22c815d0545 0x58421f83730e5e 0x1f2417b847107de))))) (q (q (q (q (w 0x25431081330df2 0x662151c72301d2 0xa44255891f0326 0x57434980430ac6) (w 0xf9425b86f90cfe 0x6dc2ae80010be2 0xd8c12783c903a6 0x16fc04a8621084a)) (q (w 0x92c2b9824d0c6e 0xfc0ae86928003 0x31c00086e70cfe 0xa8c16b80cb019a) (w 0x637786f70156 0xd5c36e806712d1 0x3ec074824f0442 0x2542ff86f901ee))) (q (q (w 0x93431b82670bda 0xf341f4403f8df6 0xbdc2388a710a7e 0x1f24074824f007e) (w 0x437787230266 0xf40e981ba807f 0x441b183c90196 0xb5c021c5930276)) (q (w 0x40f584b504ce 0xcec36e403f807e 0x17cc25283e480cf 0x3dc055c8d70c1e) (w 0x3342128637096a 0x93c000884d00ce 0x3ee01f86b5049a 0x247c12f896d0ac5)))) (q (q (q (w 0x3ec06186dc8327 0xfc35a8001109a 0x97c4b681008003 0x32c06681f1123e) (w 0xb5c09d83630792 0x1ad412780010e46 0x9342df82670b26 0x57433f4001807e)) (q (w 0xfe09980c70f92 0xfc1928a850505 0x93c119824d0b7e 0x6ac165403f8002) (w 0x164c09d805b040e 0x8cc127803f014a 0xf9c280403f8002 0xef403b837c81f7))) (q (q (w 0x4d420c86fa80ef 0x3a407f86e70f92 0x6cc09980e1049e 0xfc35a82550b96) (w 0xa5c21f403f8dee 0x60c10289b10532 0x812080c285123e 0xaa40d58207003e)) (q (w 0x16f408087a70582 0x14341ad812b0672 0x4cc07d824f0466 0x3a401f81bf0002) (w 0x16fc04a85ff01fe 0x7e1258573049a 0x16fc0f289b30505 0x59c01b40fb849a)))))))) (q (q (q (q (q (q (q (w 0x1aa01bc24f02c2 0x7c03b80370256 0xfc12780fb018e 0x7e07480010466) (w 0x12d42a980430149 0x411981eb007e 0x3340554001803e 0x18dc07b80ff049e)) (q (w 0x2134373401f849a 0x3fc00f86b500ce 0x7c40c9401f896a 0x6c40d6813b059e) (w 0xf241b185930b7e 0x1ad41278267049a 0xb5c01f8001003e 0x1bbc000803f003e))) (q (q (w 0x7e03f80018d86 0x16c4d381650ae9 0x7c16b81e501d2 0xde13385930002) (w 0x18cc01fc16d0cbd 0x164c01b86bd003e 0x187201bc00104ce 0xd5c25f811f10f2)) (q (w 0x10e00081330f82 0xb5c0008165066d 0x10e0218067803e 0x59434686330cb1) (w 0x164c12780fb0462 0x29616b80ed04ce 0x2ae00083770d6a 0xde01b8043003e)))) (q (q (q (w 0xcc40438233141d 0x16ec007883902da 0xee4023887712fa 0x79402f803e801f) (w 0x3c0b586bd13d6 0xfe01b81330002 0x3c01f807f0155 0x3e0998001006e)) (q (w 0x19a01bc7a70d69 0x594000400f801e 0x7c1278324807f 0x3e3618047001e) (w 0x1b0c000801f0149 0x7c018400f801e 0x1ad4000803f02da 0x132a000c067001e))) (q (q (w 0x145c0ea400f8886 0x1be421386fa803f 0x6ac13940318cd2 0x5143e984ca807f) (w 0x17e10680da8087 0x3f2033ca530161 0x1312043c67514a6 0xfe1ab8339007e)) (q (w 0x29652885fd01e1 0x126a000c0010d49 0x54c0ab87150e5e 0x1ddc35a40ab8002) (w 0x1d4c1cb80e10682 0x253c4a6876b01ea 0x19e13385fb00ce 0x126a055c0ab0ddd))))) (q (q (q (q (w 0xc8c52840b18e2a 0xbe409b40ed8936 0x28340a0895504de 0x72c121823305e6) (w 0x40ab80ab03c6 0x116c01f80a481eb 0x15cc1278a51129a 0xf3c3e8403f8496)) (q (w 0x1d8c094849b0886 0xfe01f80a584ce 0xfc20f8a61069d 0x54c04382670ec6) (w 0x3d4000814d02ae 0xc9c1838120807f 0x2ac33a8a530526 0x3d61198604810f))) (q (q (w 0xbd416081210cfd 0x11c0e780f50d6a 0xdf207ac24f03c6 0x382042c233010a) (w 0xe5c04286b51436 0x21c07a806706da 0x54c37b82670ec6 0xfc0558001029a)) (q (w 0x1c542a586fa80cf 0x40a681530d26 0x294c3b7406780ce 0x2c2042c65f0d7a) (w 0x11f447c8507072e 0x2ac0f1823312d6 0x21e01f800102a6 0x38417a81270d25)))) (q (q (q (w 0x53437b80870d6a 0x93c1338763069e 0x40a98157010a 0x1a3201fc067007e) (w 0x21632c86910ede 0x214528845b069d 0x21e3b18085883e 0x55c0a6803f04ce)) (q (w 0x1bbc033800102a6 0xfc0ad8000807f 0xfe11886b48003 0x1ad2033c1c50d69) (w 0x7ac04540838106 0x2ae0f587128117 0x1ad2058c22f0d69 0x7ac0e640e18466))) (q (q (w 0x3de0e186b481eb 0x1ad207dc22b0d69 0x7ac04640fd83fe 0x3fe0fe86b4811b) (w 0x1ad2080c22d0d69 0x7ac019411f83f6 0x49e0cb86b48067 0x1ad2099c1eb0c5d)) (q (w 0x23d435a413591d2 0x50648886b4826f 0x1ad20a2c9370d69 0x259435a4193927a) (w 0x6b644a86b4832f 0x1ad20d8c8f30d69 0x258c35a41b78f4a 0x6fe47886b48377)))))) (q (q (q (q (q (w 0x1ad20e1c98b0d69 0x276c35a41c591ca 0x7564e986b4839b 0x902050c0a10d69) (w 0x7ac3f141f183d6 0x72e0f581ca83f7 0x20120fec35b0d69 0x7ac11f41ff83d6)) (q (w 0x81e24586b4840b 0x1ad2110c8e70d69 0x123c35a422b91a2 0x8be30286b4845b) (w 0x1ad2118c1eb0c35 0x1d9c35a42338de6 0x9064e386b4847f 0x1eda121c2d90d69))) (q (q (w 0x127435a425583d6 0x7760f581dc84bf 0x1ad2137c2c70d69 0x13fc35a42738ff2) (w 0xa5e3ff86b48507 0x1ad2151c6630d69 0x7ac0d0406f80de 0x39607286b48343)) (q (w 0x1ad2154c4eb0d69 0x161435a42c78e7a 0x7600e86b48597 0x1ad2166c1eb0929) (w 0xdf435a42d989fa 0xbd60f5858685e7 0x1ad217bc2fb0d69 0x80435a42298452)))) (q (q (q (w 0x1e603c86b48403 0x1ad217cc96b0d69 0xcd435a42fb865a 0xc9621986b4860f) (w 0x1c0a196c33f0d69 0x1dc35a41eb83d6 0xcc63fb86b480ef 0x1ad211ac2350d69)) (q (w 0x54352403b8076 0x436843358002 0x287a101c203066f 0x247c1d68183041a) (w 0x15ac147824b0b86 0x1a2c221812c8677 0x17342fd87530712 0x93c0db80e9055e))) (q (q (w 0x1aec36787fd0d9a 0x4b61a484d50002 0x294c52080bb0251 0x1d8c10481490162) (w 0xd2435f83330bba 0x4a607481b68177 0x254c0bb838901a6 0x436086bf0176)) (q (w 0x17d41a484d5046a 0x6ac09683330baa 0x1e43af83410c5a 0x2ee19a82030396) (w 0x210401d80c10251 0x17543c280bb049e 0x4b42b5828f0666 0x1d7c1a0862d0356))))) (q (q (q (q (w 0xcd410181cb00f2 0x4ac07f81468077 0x1aec3fe83c901d2 0x18b40d580790002) (w 0xe0403cc06b0396 0xee19a82030076 0xe4a05dc2d3037d 0x4a61de807505a6)) (q (w 0xee01d82c3066d 0x50a095c14b0cbd 0x37c1d0849b0292 0x92c2e180950baa) (w 0x88c0ac865e81bf 0x12642ea83330d8e 0x4b600086bb012a 0xea05dc3b90175))) (q (q (w 0x1962096c335025a 0x53c34b822302b2 0x1b4414784990782 0x4b419a803b0002) (w 0x1e2096c0950baa 0x175409683330176 0x1e619a803b012a 0x1b44147852304c5)) (q (w 0xec0e58001029e 0xa7a03cc079066a 0xa3c21880bb829e 0xcd401d8001066e) (w 0x11bc03e403b80f2 0x1da03cc35701c6 0x134330407785ca 0xa7c089404d94e6)))) (q (q (q (w 0x40aa814f0d0a 0x38e1de885e80fb 0x44e00080150d35 0x4b612781b30515) (w 0x11542f483a70995 0x197c34486b30ad2 0x1d440a881490492 0x60c529840d0826)) (q (w 0x8340eb82f9064e 0x126421885d50b86 0xcdc0f180950496 0x1a6c3bc803b0406) (w 0x53e3608001002a 0x3cc1ce844d0911 0x7641a586bf0706 0xd4c117805b0d7a))) (q (q (w 0x3242ae8035039e 0x158c0bc81550cea 0x56432f821f05c2 0x9f414082510492) (w 0x8340eb82f90306 0x10c42e185ed0bf6 0x14b412582670932 0x1b14101833703c6)) (q (w 0x5434d87790076 0xbe201ac14f0002 0x1d4424c8183041a 0x170c19b81e30076) (w 0x80c01a824f0496 0xcd40a58668806b 0xcdc01a828f06fe 0xa3c3de8430806b))))))) (q (q (q (q (q (q (w 0xefa01ac337006a 0xd643608a530292 0x1b8a064c0350002 0xa7c37a80df0676) (w 0x32436883050592 0x54352820309da 0xefa064c0350002 0x1aec36089770256)) (q (w 0x1b4206fc0350002 0x1a9406480df025a 0x17540008015093e 0x5601d8035012a) (w 0xd400080bb0801 0x2542ea80150226 0xb2403e4001866e 0x419a8035060a))) (q (q (w 0x119a000c337002a 0x132c2b8401585aa 0xa9400040358fa2 0x13141ab86dc8077) (w 0x82a03ec00100ce 0x1bbc174839f0d62 0xaa403e86f90da2 0x155203ec00100ce)) (q (w 0x20743c984f50a4a 0x1754310847708ea 0xd5c00082ff012a 0x19c11984c5098e) (w 0x89a03ec00100fa 0x1b8205dc00106ae 0xbec28f820b14ca 0x3fc01f811f0506)))) (q (q (q (w 0xb7c3cc896f01d2 0xba437781bd04be 0x257201fc0010076 0x230447d80c9920a) (w 0x4174803f0f36 0x11c447588c881bf 0x3ce00082f1107e 0x132c1cb83310e5d)) (q (w 0x139453785c70886 0x44e000829b1076 0xe5427284370b8d 0x147418f8083052e) (w 0x46c4ae88c90012 0x407b81bd056a 0x4ac08986ee8257 0x8744b4411380fa))) (q (q (w 0x1b7424c8401090e 0x2542ff85d50d26 0x1b4437780f30df2 0x29c444d88be81e7) (w 0xbc43dc883f08e2 0x3ca095c001021e 0x92c1db80df0226 0x3ce00081bd00fa)) (q (w 0x1754368828f0611 0x92c1db80df012a 0x1f407981138002 0x110c1a089c881e7) (w 0x1bec264848d0972 0x415586270df2 0x1bec264812e825b 0x1bbc09686930df2))))) (q (q (q (q (w 0x1b72097c1ab0dee 0x15e37c86fb00ae 0x40c16088e10d25 0x1bec26485170e56) (w 0x25432086f90002 0x3cc09786f70dde 0x1004029407d80fa 0x5043a487ee80a7)) (q (w 0x3ce00088db057e 0x2081c2530001 0xbb4000412f85c6 0x53e17580008293) (w 0x20bbc1c10001 0x19c00041798392 0x47608e800080cf 0x208dc11b0001))) (q (q (w 0x464000410f821e 0x45608a80008233 0x20d9c2b70001 0x41400041b78566) (w 0x4460888000820b 0x20dfc2e70001 0xae400041098212 0x72615e80008383)) (q (w 0x20e5c2bb0001 0xafc00041cf85e2 0x6f60de800083b3 0x207bc0f70001) (w 0xac4000420385d2 0x82e17780008413 0x210ec2b50001 0x18d400042238f42)))) (q (q (q (w 0x4ce0998000844f 0x2117c8bb0001 0x23ec00042359046 0x94e4918000849f) (w 0x20a0c1410001 0xec0dc4263913a 0xa0e4b780008373 0x20c9c1930001)) (q (w 0x256400040cf819e 0x6c60d880008517 0x214bc9610001 0x2504000429b937e) (w 0xa964ef8000853f 0x2157c9d50001 0x73400042b193ae 0xace4608000839b))) (q (q (w 0xb820eac1d50001 0x42c000403b8076 0xad618480008217 0x215bca1d0001) (w 0x1ac400041ff83fe 0xaee3ed80008573 0x2110c2210001 0x8b4000422b8456)) (q (w 0xaf63a28000845b 0x215fc8850001 0x8cc00042318462 0x8fe11f80008467) (w 0x2120c2410001 0x95400042438486 0x97e12f800084ab 0x2161c5ad0001)))))) (q (q (q (q (q (w 0x2a4c00042c989ca 0x9ce139800085a7 0x216ac64f0001 0x212400042e1914a) (w 0x13e027800085c7 0x2173c79b0001 0x1e6400042e988ee 0x396072800085d7)) (q (w 0x2154c2a90001 0x7400042c7858e 0xb361668000803b 0x2176c8db0001) (w 0xbdc00042ef85ea 0x8a6114800085e3 0x2005c00b0001 0xcac00042f58f02))) (q (q (w 0x620a800085ef 0x1ba093c1270301 0x1d340e1406f8202 0xa6c100873b02e2) (w 0x8a40708203057e 0x2c41b542018396 0x8a40a4818105a6 0xed425783248537)) (q (w 0x53c0c082d308d6 0x1cfa17cc2f10452 0x264406881c7082e 0xbe415b827107b6) (w 0x72c178829b0582 0x19c03e82f10402 0x10f41cb800e81a3 0xc5418f83d50726)))) (q (q (q (w 0x20c18d87eb06a2 0x34603e80d1001f 0xd7c058836b087d 0x19c0a4846d0302) (w 0xdbc2f2420181ee 0x90c25785b7062a 0xf540a781810162 0x80407b80670fde)) (q (w 0x1320a7c2290396 0x13610682e50602 0xb040c0812f0fca 0x5c2cb424380ce) (w 0x6ec20f80850532 0x1bc17e80bf038a 0x53c121817d0162 0xf6c1ea80090402))) (q (q (w 0x3443f780950bfe 0x1f411481cb0dde 0x1f9200bc06701ee 0x1a64136406f81c2) (w 0x38401b81bb0f9a 0x39c0b940bf863a 0x6429f826d04ea 0x6ec3e68a1f0d32)) (q (w 0x8744ca80bf063a 0x43c07b811b0012 0xb940ba401980fa 0x16c09d86a481a3) (w 0x2fc068801901cf 0x2412583b7132a 0x87408780f70236 0x9ba00cc07d01d2))))) (q (q (q (q (w 0x640c080bf81ce 0x92c1db807d0452 0x3a407b811b0012 0x92c1db80be8033) (w 0x1b4421a87e4817f 0x8a400c80bf00de 0x3dc08d800900fa 0x5e00b806701d2)) (q (w 0x10241c5838505e5 0x8d43f7819706f6 0x242c05a8103053e 0x6cc07b807d05e2) (w 0x6603380170412 0x1f400b81b3001e 0x10140158172801f 0xa2c095899507fa))) (q (q (w 0x95c13480a10412 0x6cc07b80050fde 0xf34214879f00ce 0x64377800f0fde) (w 0x91407b806700fa 0x1b3a007c0170366 0x8340708301009a 0x764160810f04e6)) (q (w 0x5e11f80bb0382 0x26c44c813105f9 0xbb441b80b5046a 0x6617b822105c2) (w 0x102c2ff801b0109 0x199a015c41f012a 0xedc35186db110e 0x74134824b0056)))) (q (q (q (w 0x95c15c82e50162 0x6dc0ea84390012 0x64074810f0236 0x7f426282d9002e) (w 0x1f41148233047e 0xc9200bc0bb001e 0x49c2208207070e 0x76405a81970302)) (q (w 0x8a417080f305da 0x7607084968033 0x3c03e801903aa 0x156c341400f802e) (w 0x1a9451787c7015a 0x102440f840b00c6 0x9141c58749015e 0x98c02d82c1039e))) (q (q (w 0x8ac26282ed05c2 0x19c02a82f70442 0xec41ba809e802f 0xb405e82110336) (w 0xa14517825d13e6 0x1be40c081db068e 0x5040e582b10582 0x660de824b0bbe)) (q (w 0x824015c1031191 0x1b440de8019005b 0x5c12583b701be 0x1f7a026c2f1001e) (w 0x20c1658063804a 0x5c0a0804d00fb 0xac178404d801e 0x72c18f802b837a))))))))) (q (q (q (q (q (q (q (q (w 0x37c36883010582 0x1f7c106824b076e 0x3c00b804d01fe 0x3c00b81130282) (w 0x1360c586d0802f 0x37c026802b0395 0x5040d8824b076e 0x322015c00f002e)) (q (w 0x72c0de802b000a 0x92c1db80df009a 0x3c00b81410362 0xac02681c88057) (w 0x6c412583b701be 0x5e0078141002e 0x1bb4209840d01b9 0x252434985cf038e))) (q (q (w 0x28c039402b837e 0xd92039c6f90dba 0x1bda051c15d02c2 0xc34377407380e6) (w 0x3c00b82a90dee 0xb0420086d0802f 0x2ee18f87de815b 0x5f44cb81370cd1)) (q (w 0xfac05984091192 0x102c03e810b05e2 0xa3c24c855b041a 0xeac10e81bd01ca) (w 0x1b4437c8067012a 0x92c1db800f01be 0x1bda03ec067002e 0x19c007807d061a)))) (q (q (q (w 0x80c02782ba80fb 0x9404e8330809f 0xaec15180090a52 0x3940268241049e) (w 0x9615484c5009e 0xedc37b80df0619 0x3c03e80250496 0x2407e8062809f)) (q (w 0x13412781930546 0x3c012804f01ca 0xfc039402580fa 0x94007824b076e) (w 0x150a01fc0670356 0x4fc26585150886 0x25431884ef09e2 0x1be424c828f098e))) (q (q (w 0x1cc37b834d0da2 0x6ac033821d007e 0xfe012800f002e 0x1a4a027c1230361) (w 0x2542ff80570146 0x13c12583b701be 0x15e0078017004a 0x13412780c90381)) (q (w 0x94027803f05ce 0xfe02b800f002e 0x6e40e881d30605 0x4ec066803d0196) (w 0x10c03986d105ae 0xedc0278057007e 0x3a4007824b0bbe 0x5e3778025002e))))) (q (q (q (q (w 0x9602781410361 0x4f4074805b05ed 0x12c283403d8272 0xbda01fc0e1058e) (w 0xf3407484090716 0x10e1a083a30712 0xb841c58749103d 0x19c17b822b05da)) (q (w 0x16c18f88dc809f 0x42409d8009035a 0x10c3e8804f01d2 0x3040638685083a) (w 0x175438485f5007a 0x130c36b828f05d2 0x304021404f80ce 0x19041db85f5007a))) (q (q (w 0xfb40b7840b0c8e 0x1b9c02785170892 0x131426382d9007e 0x19c11f80e50982) (w 0xcb201ec00f002e 0x191c400869d0bbe 0x131c16c816f007e 0x19c26087f5098a)) (q (w 0xf44bd823f0d56 0x1bbc0078017047e 0x19fa01ec00f004a 0x49435286e7001a) (w 0xa0c142829902e2 0x8a400780e10dde 0x924123403f802e 0x87c2f485a50ad2)))) (q (q (q (w 0x131c25c8669068a 0x104c37b840d055a 0x189c10682c103ae 0x126445c802f0b86) (w 0x10e147824b0556 0x33451080f90275 0x91c13f87510b46 0x13e2e183b7051e)) (q (w 0x1b9c03b80430da1 0xf4409340438356 0x15e29681490d5e 0x3f441989f30035) (w 0xa8c3cb82690cee 0x93c15c80b10b72 0x7240e082bb0242 0x92c1db80570326))) (q (q (w 0x15e114807701ca 0x15c14782370569 0x3c35286e70086 0x5c01e8077007e) (w 0xb04015403f8dde 0x38437b87e7006e 0xea015c0950c82 0x16c28b82610822)) (q (w 0x129c0e18191027e 0x8340eb873b0fca 0x1b4414784990802 0x254318824b0bbe) (w 0xad2021c2290dce 0x10a02bc6d1051e 0x1cea015c2290056 0x1a92021c229040e)))))) (q (q (q (q (q (w 0xfc015c0170056 0xfe377800f007a 0x64c26381ab0699 0x18e10186f7055a) (w 0xab4263834d0ded 0x22e415a82c10356 0x1b44147824b0bbe 0xfc007801700c6)) (q (w 0x1a9400b801d007a 0x1bbc01e800f0056 0x60410581cc801f 0x3e005800e802f) (w 0xb0424881e50d55 0x102402d80c1052e 0x108c41c83190726 0xb4c2ab85d10886))) (q (q (w 0xbc400783db05ea 0xae4f581e4803b 0x110c2e7816b0d56 0x10f42ab86410da2) (w 0x16c3a48095060a 0xaec09a81d90582 0x76007801d05da 0xe4c15084230879)) (q (w 0x3c00e8083063e 0x19c40882f0803b 0x246c0808818807b 0x604044855708c2) (w 0x8cc11683db05a6 0xb8417682f700aa 0x3c0a0803d01e6 0x10ac21f403d803a)))) (q (q (q (w 0x5140e2403f88ca 0x18cc08640558302 0x5ac0e589eb048a 0x18e1338593025e) (w 0x5ac015c05b0055 0x5b4031805500ef 0x1bea02ac00f0d4a 0xb040e582451026)) (q (w 0x6f436e805500a6 0xf5401f80950baa 0x93431b83cd001e 0x50417080670fde) (w 0x15601e8005003a 0xcf407f811f004d 0x20e44288855112e 0x100c02a883d12e6))) (q (q (w 0xfc0de840507fa 0x50403387ef07aa 0x7401e800505c2 0x354251401d801e) (w 0x81c50740278a72 0x12c01382a9032e 0x884262823305da 0x96033802505ee)) (q (w 0xee401b81a50649 0xbac081825f0302 0x2da013c1bd0406 0x14ec2a083f90412) (w 0xffc2c483130592 0x11143ba8403080e 0x1ab201bc0f7131a 0x3fc29681cb0032))))) (q (q (q (q (w 0x9c12e80970276 0x99c2c9803700b6 0xb400e800f004a 0x3c0de801d004a) (w 0x194418c87748033 0x9e1dc86b90152 0xde041831f0889 0x94013801905e2)) (q (w 0x76a00cc00f003a 0x1b4401ec347052a 0x17540e582eb0582 0x1be4016803f812a) (w 0x28bc190881e805b 0x20640ed831107ae 0xb040c086d10162 0x17540e582b105d6))) (q (q (w 0xbc401686b9012a 0x12e0078025037a 0x15620489bb1031 0x2d44858181032e) (w 0x1ae420d804b0206 0x3c01282f1005a 0x1be2016c0f7037a 0x2284064403f807e)) (q (w 0xbac056403f807e 0x12e04a85d50396 0x304011877b060d 0xf741a684090d4e) (w 0x11cc36884c7063a 0x201c050853d0eea 0x12c4508257120a 0x1401f86b90836)))) (q (q (q (w 0x9400c824b005a 0x6f40d5800f003a 0x1a9403f855e8033 0x8e07d8a1f0306) (w 0x164c09e84110a01 0x16c011402d84ce 0x1a4c0b5867f005a 0x6f409781bf0302)) (q (w 0x14c352824b0b86 0x2542ea81cb0582 0x245450f4023804a 0x58c1bc402d8616) (w 0x14c00786d1051e 0x104201fc0950baa 0x3ec349802d00b6 0x1262016c00f02ca))) (q (q (w 0x64401686d1009e 0x91408182090302 0xbc435286e70046 0x3c1258019037a) (w 0x740128037003a 0xe42744023801e 0xee419780ff0a0a 0x3c00e80250046)) (q (w 0x1ca011c019037a 0x8c00c802d8356 0xde00e800f004a 0x5b439d80890385) (w 0x287a01cc0e100de 0x12e39d87e5033a 0x179c517818910f1 0x20dc1e289fd02d2))))))) (q (q (q (q (q (q (w 0x1f9402584a7095e 0x1b4421a800f0e76 0x6f417880370072 0x94011801901ee) (w 0xc2a01bc01d001e 0xc2a01cc12f044e 0x13e450825704ca 0x12a016c0250059)) (q (w 0xae070816b0056 0x5f412b839b0395 0x1b4422f820d0fca 0x1401686a50056) (w 0x8c04a85d5006e 0x7401281bd0032 0x63c3e14019801e 0x8e03b835301f6))) (q (q (w 0x1a94011800505c1 0xf2011c00f0032 0xb0436880950baa 0x3c00c81c90df2) (w 0x38402140238046 0x9c02a402b84c6 0x2d40578017032e 0xbb40ec841b000a)) (q (w 0x3c01286b905c2 0x5c24b8042802f 0x9400c80230056 0x102200bc01d001e) (w 0x27ac210831f0542 0x20c35282d70182 0x3a4007811b05e2 0xffc1a14019802e)))) (q (q (q (w 0x3dc03387df131a 0x4ec1418096803b 0x7402d80ff04ba 0x257416f88c90a3a) (w 0x8740de80e9001e 0x19c1338593002e 0x5ac01f40198032 0x3c16b89eb0df2)) (q (w 0x64352806701d2 0x20c3f44019802e 0x3fc05c85e6803b 0x12c4197831908d2) (w 0xbc408d802703be 0x3c00c83b9003a 0x27aa00cc01700ce 0x164c16b8887054e))) (q (q (w 0x3c36e86a504ce 0x6600c801701d2 0x3c16b807f00ad 0x175400c801701d2) (w 0x2e00586a5012a 0x164c09d801105ad 0x474004400f84ce 0x1f5c2b840118236)) (q (w 0x112c4a740178dea 0x66265849b129a 0x13cc2f48a0b027d 0xf7c1d283a90426) (w 0xc640fa83150df2 0xe5c1c8838d00b6 0x113c14182850032 0x6440b381610472))))) (q (q (q (q (w 0xaac2d880950c62 0x2ac1e5401d8016 0x760d5800b003a 0xe441cb898302bd) (w 0x7437c816d0156 0xa7c04a8621000a 0x158200ec00b0406 0x16414180190346)) (q (w 0x59c0b08239089e 0x1be432a86688033 0xaac2d880db13a2 0x8c0b680188047) (w 0x136c14f801d011a 0x270c0f080f5097a 0x6ac00589cd098e 0x95c00380050406))) (q (q (w 0x27a00cc2eb048a 0x7601480710472 0x23f437380ef10b5 0x841a085eb003a) (w 0x15c43e884cb072e 0x164c1608693055e 0x240200ec2670bf6 0x140410d40218776)) (q (w 0x962e784510d42 0x8447e802782d6 0x2542c98641003a 0x60434982c104ce) (w 0x1e415f80090396 0x6ac005817902ee 0xd200ec2570032 0x1cdc02383970776)))) (q (q (q (w 0x72c16081bf03fe 0x23f401380348043 0x1a4c39b8047072e 0x6ac16081bf03fe) (w 0x25432082670b26 0xc437740298042 0xae37382670ec6 0x95c00e80290395)) (q (w 0x50a00ec0190016 0x2940b387d10b9e 0xb0404a86410ae2 0xa6536816d037e) (w 0x1f441d9806501e1 0x1d8c22781610d26 0x72c122816704ce 0xa6536802902da))) (q (q (w 0x6fc47e87d10b9d 0x25432082670b26 0x1a4c47e80270582 0x99c2c982c1037e) (w 0xb72013c0950c82 0x9428b850f140a 0x5940b5869311fa 0x9c0e582450056)) (q (w 0x164c32086370052 0x6441338095049a 0x12d40bb8a6d0302 0x11fc37d40258356) (w 0x254320812d1322 0x1b9a013c6f70df2 0x1a4c377802700ca 0x843a4816102da)))))) (q (q (q (q (q (w 0x4cc01340218356 0x199411740278056 0x3d40bd8021004e 0x1c01286a503ba) (w 0x640d5800b003a 0x3b452b8a54803b 0x1a4c0b386ef085e 0x584011402182da)) (q (w 0x8401140258356 0x6400e80250356 0x98c12940198016 0x45c374401d8032) (w 0x110c11a40218e56 0x1be437d80210922 0xaec17082c10266 0x7400c8263057a))) (q (q (w 0xe6436840198016 0x6600c801d8016 0x864e681e11191 0x95c314800701e9) (w 0xbac1018a451312 0x1344e6402384c6 0x2c00c802309aa 0x146c256813e804b)) (q (w 0xb3c40584130c22 0x12e41628041005e 0x4ec26380cb018e 0x7bc0f689cd03ca) (w 0x126437b82c1041e 0x61414789770802 0x17541338593030e 0xaac31380950c62)))) (q (q (q (w 0x28240fc40278016 0x94423c80cd101a 0x1d4424c81910502 0xfd437b8181051e) (w 0x16c427681e3004e 0x2c12685bf0556 0x8c01286d10d4a 0x112012c00b0032)) (q (w 0xef43938181034e 0x24a013c16113de 0x129c191808f0122 0x4fc37786930cd2) (w 0x9e40b5815d02ce 0x7940fa81f913d6 0x25431882670af2 0x19a2014c2ab0b62))) (q (q (w 0x1a402e86dd004e 0x60411d800b00b6 0x13040d481c8804f 0x145c01380290356) (w 0x2c04a86410df6 0x1a9400c802505c6 0x4fc1948014804f 0x10040c8801587f6)) (q (w 0x1b440c08517051e 0x2542ea86310df6 0x64171802509da 0x542004027804e) (w 0x5614785d50c62 0xa6124828904f9 0x184c14e80f907a5 0xf8419484ad0c22))))) (q (q (q (q (w 0x9ec1fd813f0852 0x254318818504f2 0x4fa015c0cd0a2e 0x7e44068291032a) (w 0x334015802903ee 0x164c0f2813b0196 0x16c404a863104ce 0x1bdc12685bf0556)) (q (w 0xef418740298a2e 0x17436e86690ade 0x1bec014805b00d2 0xa635284ed0016) (w 0x660128019004e 0x7d404e890100c1 0x6ac141820d03e2 0xf8c1b385a0804b))) (q (q (w 0x664246860d0952 0x84c26884a502be 0x145c40981e70a1e 0x18dc2df80950c42) (w 0x96437c86fb049a 0x9140818009004a 0xbb411381cb02f2 0xaac2d88019025e)) (q (w 0xbb2012c4b50016 0x9400e40278356 0xbbc1358a46804b 0x5b4377402b82fe) (w 0xd0421f86e70026 0x16c432a84b90cd2 0x110c26482ab0c4e 0x1be437d86f708fe)))) (q (q (q (w 0xac01380950c82 0x1b4414787408027 0x2542ea80130df2 0x6400580250d4a) (w 0xaac2d881f48027 0x10741f88812804b 0x163433f862b13e6 0x19a400587110906)) (q (w 0x19fc149800c804f 0x1a4c0b2815d0dde 0xce4373802701de 0x72c12281c902f2) (w 0x36c44886a50df6 0x13c4ba820d047a 0x6ac081826904d6 0x4bc0e481cb044e))) (q (q (w 0x4c00c817d0016 0x52013c45f001b 0x145c0138215012a 0x4c276800b0df6) (w 0x191200ac00d0da2 0xd5410285150786 0x18b426a862912ea 0x1b4414780150292)) (q (w 0x4c00c817d0016 0x32c168400d801a 0x6d40c28368802b 0x940fb81e5035e) (w 0x2822013c2ab0b62 0x4a00ac1ef002a 0xe2014c00d0052 0x19a424c86d1047a)))))))) (q (q (q (q (q (q (w 0x9e12c802700ba 0xb3c075803b0801 0x83c00a81e50276 0x1b4423c88d9042a) (w 0x14b4013820d0072 0x96435286f70052 0x99c2c980130032 0x9342df80950baa)) (q (w 0x92006c00b001a 0x224c1c9801380b6 0xfdc1068315075e 0x18a421b837106ba) (w 0x6ac10e85410a7a 0x18b426a80010ebe 0x9e40f940018016 0x156410c8107050e))) (q (q (w 0x5637c86d10e82 0xe2422581090d25 0x441a086e70012 0xef41c783910d6e) (w 0x19fc1628167002a 0x3a400586dd0cd2 0x4ec06580c700b6 0xb5c38880c3001e)) (q (w 0x16d404a85d501d2 0x99c2fd824b076e 0x3600686a50016 0x80c01580210575) (w 0x4606c806c801f 0x72416a81ab0025 0x95c0bf80f48027 0x2200ac1ff05c2)))) (q (q (q (w 0xb0c005808b11aa 0x22c0674019801a 0x19fa010c00702a2 0x9e36e86e704b6) (w 0x7a2014c2db1359 0xb6c1ec818d098e 0x1f442658397135a 0x1722016c0950c82)) (q (w 0xb8400480510092 0xb0c004402f801a 0xf1c33b4031801a 0x71c0a18691109e) (w 0x28bc1b2814b0fa2 0x92c2ef82670ec6 0x3040698026806b 0x2402486d1028e))) (q (q (w 0xbc006800b05c2 0xfcc11240278dde 0xb4c28684850622 0x93a017ca0d006a) (w 0x1e2421880f50582 0xbc12a80350da2 0x52c04d8099145e 0x1bbc01080070116)) (q (w 0x2c01380d7028e 0x1b42010c01d001a 0x16c0128669042e 0x2c06c8011028e) (w 0x3400282e10356 0x85c33440218042 0x132c24889aa804f 0x1d7c1c381a0805f))))) (q (q (q (q (w 0x2c06b8129028e 0x3400e80210062 0x1b3400f86d6806f 0xb0401380128073) (w 0x92c2ef80278802 0xe601c86ce8077 0x35c0a380750076 0x103c25a84ed0016)) (q (w 0x3400e80210062 0x8400680c5006e 0x38c2038146806f 0x1443be403d80ea) (w 0x3d40fd886d007f 0x100416088630392 0xf400640418da2 0x1b4401d8014807b))) (q (q (w 0xee005800d008e 0x199c32b8a35078d 0x34c51786d106fe 0x177c020803d0076) (w 0x74005800d0496 0x1b4201dc021006e 0xec4368015004e 0x2c12585df007a)) (q (w 0xdc00e8021001a 0x11c48581fe8043 0xa44d540278016 0x67c01a8151005e) (w 0x43e880170072 0x41427682670ec6 0x3400e80210232 0x9dc3694029896a)))) (q (q (q (w 0xbe36786cb0d9a 0x19fc21882c10241 0x9a400d4037945e 0xaec15c85b902fa) (w 0x10b4160840b0462 0x41401b81510802 0x36408c824b0bbe 0x78c377811501ea)) (q (w 0x99c2fd802f0446 0x6e0748119020a 0xc5c01681510069 0xbc00d87d1014e) (w 0x46408282670bf6 0x74005802901d2 0x8200dc00d0042 0x5a014c00d0446))) (q (q (w 0x1d8c00087d1033e 0xe4c1338361072e 0x20418f8705072a 0x46408281150052) (w 0x7400d800d0042 0x340ab80188003 0x95c17540178002 0x55c00640198056)) (q (w 0x214377401b8002 0x54c010c14d003b 0x641338763001a 0x5c00d800b0002) (w 0x6ac0ab805e8033 0x2c1668263009e 0x84006401b801a 0x55c00082670ec6)))))) (q (q (q (q (w 0x54c00b80190036 0x22a00bc001001a 0x1c06b814702ae 0x4006800b002e) (w 0xc2c0f88256800f 0x5e10182eb0516 0x94133808703d5 0x6ac0a68011002e)) (q (w 0x3640a3805b05c2 0x1c0a9800b000a 0xa9200bc001001a 0x6626a82eb120a) (w 0x6413387630039 0x440a68015002e 0x4006800b02a6 0xe00380050006))) (q (q (w 0x1a4c377876b0dcd 0x464082806b0a3e 0x3400081570006 0x54c1a786ee800b) (w 0x1d8c08280050fa2 0x55c001811904ce 0x1b72002c00d0002 0xb3440386e70e0e)) (q (w 0x99c2fd80e9001e 0xc5c0a9834e800f 0x1437b80070fa2 0x2c133876302ae) (w 0x44408280e90002 0xe00680030232 0x8c002c9830049 0x98c17581ab0206)))) (q (q (q (w 0x1e0a3805b02ae 0x12007c35705e9 0x2942002c2530356 0x3c425a80a5003e) (w 0x1427686ef0fa2 0x55c02d8007001e 0xc40a680d7028e 0x31400081530016)) (q (w 0xfa002c00d0006 0x98c004886d00f6 0x40c0118982800f 0xbac0ab80070026) (w 0x2c001800d0406 0x23bc20440078002 0xbd442284850716 0x240a3813305a6))) (q (q (w 0x2c0238027029a 0x1c540e34009818a 0x240a687d10dde 0x140a980c5000e) (w 0x1600680010006 0x2732003c2230019 0x2610182b3097a 0x1f44133846301e1)) (q (w 0xcc0be82570012 0x54c3b283930682 0x20406c831f02ae 0xc000800b000e) (w 0x464088810501d2 0xc00d000a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1925344),(1,1835214),(2,1835162),(5,46),(6,158),(93,8634058125023820988551),(138,10671579275),(140,14698143899),(273,10671579270),(293,432),(326,1441187618040782865),(751,3547457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518424 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x411180810175 0x3400281150232 0xa3433440018006 0x56412585df0da2) (w 0x433f800b001a 0xe000800d02aa 0xc000815b0019 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h80 h95 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u17 := (R (R Z4005 u51 51) u115 115)
  have u81 := (R (R Z4006 u51 51) u115 115)
  have u33 := (R (R Z4091 u51 51) u115 115)
  have u97 := (R (R Z4092 u51 51) u115 115)
  have u50 := (R (R Z4141 u51 51) u115 115)
  have u114 := (R (R Z4142 u51 51) u115 115)
  have u57 := (R (R (R Z4155 u51 51) u115 115) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2518424 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1167,(R u107 Z2205 107),Z3759⟩,⟨Z344,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2377,Z3935⟩,⟨Z643,(R (R Z1629 u16 16) u31 31),(R (R Z2906 u119 119) u128 128),Z4164⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1980,Z3437,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1200,(R u107 Z2256 107),Z3826⟩,⟨(R u1 Z408 1),(R (R Z1444 u91 91) u124 124),(R u80 Z2479 80),Z3971⟩,⟨Z666,(R (R Z1795 u97 97) u115 115),(R (R (R Z3015 u114 114) u121 121) u124 124),Z666⟩,⟨(R u82 Z1009 82),Z2020,Z3498,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1231,(R (R Z2328 u111 111) u125 125),Z3873⟩,⟨Z512,Z1500,(R (R (R Z2748 u113 113) u119 119) u125 125),Z4056⟩,⟨(R u80 Z751 80),Z1852,(R (R Z3227 u125 125) u128 128),(R u80 Z751 80)⟩,⟨Z1058,Z2054,Z3578,Z1058⟩⟩,⟨⟨Z310,(R u18 Z1306 18),Z2356,Z3903⟩,⟨(R u80 Z597 80),Z1525,Z2794,Z4110⟩,⟨(R u80 Z817 80),(R Z1903 u97 97),Z3321,(R u80 Z817 80)⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3620,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1180 u95 95) u119 119),(R (R u107 Z2218 107) u111 111),Z3764⟩,⟨Z348,(R u60 (R u27 Z1398 27) 60),(R u63 Z2390 63),Z3945⟩,⟨Z650,(R u80 Z1649 80),(R u57 Z2922 57),Z650⟩,⟨(R (R Z940 u17 17) u51 51),Z1991,Z3456,(R (R Z940 u17 17) u51 51)⟩⟩,⟨⟨Z173,Z1212,(R Z2297 u61 61),Z3833⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R u60 Z2664 60),Z3977⟩,⟨(R Z694 u16 16),(R u34 Z1813 34),(R u60 (R Z3094 u59 59) 60),(R Z694 u16 16)⟩,⟨Z1021,Z2028,Z3525,Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R u57 (R u27 Z1239 27) 57),Z2332,Z3880⟩,⟨(R u27 Z520 27),Z1504,Z2755,Z4064⟩,⟨(R u80 Z804 80),Z1867,(R u63 (R u60 Z3265 60) 63),(R u80 Z804 80)⟩,⟨Z1069,Z2060,Z3593,Z1069⟩⟩,⟨⟨Z320,(R u82 Z1322 82),Z2361,(R (R Z3912 u51 51) u115 115)⟩,⟨Z618,Z1530,(R Z2804 u114 114),Z4128⟩,⟨(R u80 Z821 80),(R u34 Z1917 34),Z3328,(R u80 Z821 80)⟩,⟨(R u82 Z1121 82),(R u34 Z2137 34),Z3641,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1185,(R u60 Z2239 60),Z3793⟩,⟨Z372,(R u60 (R u27 Z1403 27) 60),(R u63 Z2402 63),Z3952⟩,⟨Z656,(R u98 Z1736 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z656⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3464,Z970⟩⟩,⟨⟨(R Z190 u66 66),Z1216,(R Z2302 u61 61),Z3858⟩,⟨(R u65 Z449 65),Z1478,(R (R (R Z2695 u114 114) u115 115) u124 124),Z4024⟩,⟨(R u80 Z713 80),(R u98 Z1828 98),(R Z3199 u61 61),(R u80 Z713 80)⟩,⟨Z1037,Z2041,Z3540,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R u57 (R u27 Z1251 27) 57),Z2339,Z3884⟩,⟨(R u107 Z542 107),Z1510,Z2768,(R (R Z4073 u51 51) u115 115)⟩,⟨(R u80 Z808 80),Z1880,(R u63 (R u60 Z3269 60) 63),(R u80 Z808 80)⟩,⟨(R u18 Z1077 18),(R u57 Z2083 57),Z3602,(R u18 Z1077 18)⟩⟩,⟨⟨Z333,(R u82 Z1331 82),Z2365,Z3918⟩,⟨Z626,Z1536,Z2875,Z4136⟩,⟨(R u80 Z825 80),(R u98 Z1936 98),Z3337,(R u80 Z825 80)⟩,⟨Z1141,(R u98 Z2152 98),Z3703,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1191,(R u60 Z2243 60),Z3803⟩,⟨(R u80 Z387 80),Z1432,(R Z2460 u16 16),Z3960⟩,⟨Z660,(R u107 Z1777 107),(R u60 (R u57 Z2968 57) 60),Z660⟩,⟨(R u82 Z998 82),Z2013,Z3489,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1225,Z2320,Z3863⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z4033⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1838 98),Z3223,(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1044 u17 17),Z2045,Z3564,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,Z2344,Z3896⟩,⟨(R u107 Z556 107),Z1515,Z2783,Z4104⟩,⟨(R u80 Z812 80),Z1893,(R u63 Z3273 63),(R u80 Z812 80)⟩,⟨(R u18 Z1094 18),Z2097,Z3616,(R u18 Z1094 18)⟩⟩,⟨⟨Z340,(R u27 Z1349 27),Z2370,Z3928⟩,⟨Z631,Z1547,(R Z2883 u55 55),(R (R Z4154 u51 51) u115 115)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),Z3397,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3738,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),(R u123 (R u107 Z2210 107) 123),Z3760⟩,⟨Z345,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2380,Z3936⟩,⟨Z645,(R (R Z1630 u16 16) u31 31),(R (R Z2907 u119 119) u128 128),Z645⟩,⟨Z917,(R Z1982 u55 55),Z3439,Z917⟩⟩,⟨⟨(R u65 Z128 65),Z1202,(R u107 Z2258 107),Z3828⟩,⟨(R u1 Z411 1),(R (R Z1445 u91 91) u124 124),(R (R Z2482 u111 111) u128 128),Z3972⟩,⟨Z669,(R u34 Z1810 34),(R u60 Z3085 60),Z669⟩,⟨(R u82 Z1010 82),Z2021,Z3505,(R u82 Z1010 82)⟩⟩,⟨⟨Z218,Z1234,Z2329,Z3874⟩,⟨Z513,Z1501,(R (R Z2750 u119 119) u125 125),(R (R Z4059 u51 51) u115 115)⟩,⟨(R u80 Z752 80),Z1854,(R Z3228 u125 125),(R u80 Z752 80)⟩,⟨Z1063,Z2056,Z3579,Z1063⟩⟩,⟨⟨Z314,Z1311,Z2357,Z3906⟩,⟨(R u80 Z608 80),Z1527,Z2799,Z4113⟩,⟨(R u80 Z818 80),Z1905,Z3323,(R u80 Z818 80)⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3632,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),Z2223,Z3765⟩,⟨Z349,(R u27 Z1399 27),(R u63 Z2392 63),Z3946⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),(R u57 Z2932 57),Z652⟩,⟨Z949,Z1997,Z3460,Z949⟩⟩,⟨⟨Z176,Z1213,(R Z2299 u61 61),Z3835⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),(R u60 Z2665 60),Z3980⟩,⟨(R Z695 u16 16),(R u34 Z1815 34),(R u60 (R Z3096 u59 59) 60),(R Z695 u16 16)⟩,⟨Z1023,Z2031,Z3528,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1242 57),Z2333,Z3881⟩,⟨(R u27 Z524 27),Z1506,Z2756,Z4067⟩,⟨(R u80 Z805 80),Z1868,(R u63 Z3266 63),(R u80 Z805 80)⟩,⟨(R Z1070 u81 81),Z2063,Z3594,(R Z1070 u81 81)⟩⟩,⟨⟨Z330,(R u82 Z1323 82),Z2362,Z3913⟩,⟨Z620,Z1532,(R Z2805 u114 114),Z4129⟩,⟨(R u80 Z822 80),(R u34 Z1918 34),Z3331,(R u80 Z822 80)⟩,⟨Z1129,(R u98 Z2145 98),Z3670,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,(R u60 Z2240 60),Z3799⟩,⟨(R Z374 u16 16),(R u60 (R u27 Z1404 27) 60),Z2435,(R (R Z3955 u51 51) u115 115)⟩,⟨Z657,(R u98 Z1739 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z657⟩,⟨(R u18 Z971 18),(R (R Z2009 u111 111) u119 119),Z3465,(R u18 Z971 18)⟩⟩,⟨⟨(R Z193 u66 66),Z1217,Z2307,Z3859⟩,⟨(R u65 Z450 65),Z1479,(R (R (R Z2697 u114 114) u115 115) u124 124),Z4025⟩,⟨Z724,(R u98 Z1829 98),(R Z3200 u61 61),Z724⟩,⟨Z1038,Z2042,Z3542,Z1038⟩⟩,⟨⟨Z249,Z1267,Z2341,Z3885⟩,⟨(R u107 Z545 107),Z1512,(R Z2776 u50 50),Z4074⟩,⟨(R u80 Z809 80),Z1881,(R u63 (R u60 Z3270 60) 63),(R u80 Z809 80)⟩,⟨(R u18 Z1081 18),(R (R Z2086 u33 33) u43 43),Z3613,(R u18 Z1081 18)⟩⟩,⟨⟨Z334,(R u82 Z1332 82),Z2367,Z3919⟩,⟨Z627,Z1539,Z2878,Z4137⟩,⟨(R u80 Z826 80),(R u98 Z1937 98),Z3339,(R u80 Z826 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3706,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,(R u107 Z2250 107),Z3806⟩,⟨(R u80 Z388 80),Z1437,(R Z2461 u16 16),Z3965⟩,⟨Z663,Z1779,(R u60 (R u57 Z2969 57) 60),Z663⟩,⟨(R u82 Z999 82),Z2016,Z3493,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1226,(R (R Z2323 u111 111) u125 125),Z3864⟩,⟨(R Z484 u2 2),(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4050⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1046 u17 17),Z2046,Z3572,(R Z1046 u17 17)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2345,Z3897⟩,⟨(R Z559 u91 91),Z1516,Z2787,Z4105⟩,⟨(R u80 Z813 80),Z1898,(R u63 Z3274 63),(R u80 Z813 80)⟩,⟨Z1100,(R u107 Z2103 107),Z3617,Z1100⟩⟩,⟨⟨Z341,(R u27 Z1355 27),Z2371,Z3930⟩,⟨Z632,Z1551,(R Z2884 u55 55),(R (R Z4157 u51 51) u115 115)⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z3412,(R u82 Z906 82)⟩,⟨Z1156,(R u107 Z2198 107),Z3739,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),(R u123 (R u107 Z2212 107) 123),Z3762⟩,⟨Z346,Z1394,Z2381,Z3939⟩,⟨Z647,(R (R Z1631 u16 16) u31 31),(R (R Z2909 u119 119) u128 128),Z647⟩,⟨(R u27 Z922 27),Z1985,Z3445,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z130 65),Z1205,Z2276,Z3829⟩,⟨(R u1 Z414 1),Z1447,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R (R Z3975 u51 51) u115 115)⟩,⟨Z671,(R u34 Z1811 34),(R u60 Z3091 60),Z671⟩,⟨(R u82 Z1011 82),Z2025,Z3506,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1235,Z2330,Z3875⟩,⟨(R u27 Z515 27),Z1502,(R (R (R Z2752 u113 113) u119 119) u125 125),Z4060⟩,⟨(R u80 Z755 80),Z1860,(R u63 Z3235 63),(R u80 Z755 80)⟩,⟨Z1064,Z2057,Z3589,Z1064⟩⟩,⟨⟨Z317,(R u82 Z1316 82),Z2358,Z3908⟩,⟨(R u80 Z610 80),Z1528,(R Z2800 u114 114),Z4124⟩,⟨(R u80 Z819 80),(R u34 Z1906 34),Z3325,(R u80 Z819 80)⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3637,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,(R u60 Z2235 60),Z3773⟩,⟨Z352,(R u27 Z1400 27),(R u63 Z2396 63),Z3949⟩,⟨Z653,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R u57 Z2933 57) u59 59) u61 61),Z653⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R (R Z2005 u111 111) u119 119),Z3462,(R (R (R Z965 u81 81) u91 91) u115 115)⟩⟩,⟨⟨Z184,Z1214,(R Z2300 u61 61),Z3837⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),(R (R Z2670 u50 50) u51 51),Z4019⟩,⟨(R u80 Z700 80),(R u98 Z1826 98),Z3177,(R u80 Z700 80)⟩,⟨Z1025,Z2039,Z3536,Z1025⟩⟩,⟨⟨(R u65 Z237 65),(R u27 Z1247 27),Z2336,Z3882⟩,⟨(R u27 Z529 27),Z1507,Z2757,Z4069⟩,⟨(R u80 Z806 80),Z1872,(R u63 Z3267 63),(R u80 Z806 80)⟩,⟨(R Z1072 u81 81),Z2064,Z3595,(R Z1072 u81 81)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),Z2363,Z3914⟩,⟨Z621,Z1533,Z2859,Z4132⟩,⟨(R u80 Z823 80),(R u34 Z1922 34),Z3333,(R u80 Z823 80)⟩,⟨Z1130,(R u98 Z2148 98),Z3686,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1187,Z2241,Z3800⟩,⟨(R Z375 u16 16),Z1411,(R Z2458 u16 16),Z3956⟩,⟨Z658,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z658⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z3467,(R u18 Z983 18)⟩⟩,⟨⟨Z194,Z1218,Z2309,Z3860⟩,⟨(R u65 Z452 65),Z1481,Z2700,(R (R Z4028 u51 51) u115 115)⟩,⟨Z735,(R u98 Z1836 98),(R Z3201 u61 61),Z735⟩,⟨Z1039,Z2043,Z3543,Z1039⟩⟩,⟨⟨Z261,(R (R (R Z1283 u81 81) u91 91) u121 121),Z2342,Z3886⟩,⟨(R u107 Z547 107),Z1513,Z2781,Z4075⟩,⟨(R u80 Z810 80),Z1886,(R u63 (R u60 Z3271 60) 63),(R u80 Z810 80)⟩,⟨(R u18 Z1082 18),(R u107 Z2091 107),Z3614,(R u18 Z1082 18)⟩⟩,⟨⟨Z335,(R u82 Z1334 82),Z2368,Z3924⟩,⟨Z628,Z1541,(R Z2880 u55 55),Z4140⟩,⟨(R u80 Z827 80),(R u98 Z1938 98),Z3341,(R u80 Z827 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3733,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1197,(R u107 Z2253 107),Z3816⟩,⟨(R u80 Z399 80),(R (R Z1442 u91 91) u124 124),(R u80 Z2474 80),Z3966⟩,⟨Z664,(R u107 Z1781 107),Z3010,Z664⟩,⟨(R u82 Z1000 82),Z2018,Z3495,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1228,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨Z489,(R (R Z1497 u95 95) u125 125),Z2736,Z4053⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),(R (R Z749 u16 16) u31 31)⟩,⟨Z1051,Z2047,Z3574,Z1051⟩⟩,⟨⟨Z308,(R u18 Z1297 18),Z2348,Z3900⟩,⟨(R Z588 u16 16),Z1519,Z2788,(R (R Z4108 u51 51) u115 115)⟩,⟨(R u80 Z815 80),(R Z1900 u97 97),Z3317,(R u80 Z815 80)⟩,⟨(R u82 Z1103 82),(R (R Z2115 u97 97) u121 121),Z3618,(R u82 Z1103 82)⟩⟩,⟨⟨Z342,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2374,Z3931⟩,⟨Z633,Z1552,Z2898,Z4158⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3417,(R u82 Z907 82)⟩,⟨Z1158,(R u123 (R u107 Z2199 107) 123),Z3756,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1179 u95 95) u119 119),(R u123 (R u107 Z2216 107) 123),Z3763⟩,⟨Z347,(R u27 Z1395 27),(R u63 Z2385 63),Z3940⟩,⟨Z648,(R u80 Z1646 80),(R (R Z2910 u119 119) u128 128),Z648⟩,⟨(R u27 Z934 27),Z1988,Z3452,(R u27 Z934 27)⟩⟩,⟨⟨Z139,Z1210,Z2277,Z3830⟩,⟨(R u1 Z417 1),Z1453,Z2647,Z3976⟩,⟨Z681,(R u34 Z1812 34),(R u60 (R Z3093 u59 59) 60),Z681⟩,⟨(R u82 Z1012 82),Z2026,Z3524,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u27 Z1236 27),Z2331,Z3879⟩,⟨(R u27 Z518 27),Z1503,Z2753,Z4061⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1065,Z2059,Z3591,Z1065⟩⟩,⟨⟨Z318,(R u82 Z1319 82),Z2359,Z3909⟩,⟨Z615,Z1529,(R Z2802 u114 114),(R (R Z4127 u51 51) u115 115)⟩,⟨(R u80 Z820 80),(R u34 Z1916 34),Z3327,(R u80 Z820 80)⟩,⟨(R u82 Z1120 82),(R u34 Z2135 34),Z3639,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1184,Z2236,Z3774⟩,⟨Z369,(R u60 (R u27 Z1401 27) 60),(R u63 Z2398 63),Z3951⟩,⟨Z654,(R u98 Z1735 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z654⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R Z2006 u111 111),Z3463,(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R Z188 u66 66),Z1215,(R Z2301 u61 61),Z3854⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),Z2692,Z4022⟩,⟨(R u80 Z701 80),(R u98 Z1827 98),(R Z3198 u61 61),(R u80 Z701 80)⟩,⟨Z1027,Z2040,Z3538,Z1027⟩⟩,⟨⟨(R u65 Z238 65),(R u57 (R u27 Z1248 27) 57),Z2338,Z3883⟩,⟨Z539,Z1509,Z2767,Z4070⟩,⟨(R u80 Z807 80),(R Z1875 u33 33),(R u63 Z3268 63),(R u80 Z807 80)⟩,⟨(R Z1074 u81 81),(R u57 Z2070 57),Z3596,(R Z1074 u81 81)⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2364,Z3917⟩,⟨Z622,Z1535,Z2872,(R (R Z4135 u51 51) u115 115)⟩,⟨(R u80 Z824 80),(R u98 Z1932 98),Z3335,(R u80 Z824 80)⟩,⟨Z1135,(R u98 Z2151 98),Z3697,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R u60 Z2242 60),Z3801⟩,⟨(R u80 Z384 80),(R u60 Z1413 60),(R Z2459 u16 16),Z3957⟩,⟨Z659,Z1753,(R u60 (R u57 Z2966 57) 60),Z659⟩,⟨(R u82 Z997 82),Z2011,Z3488,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1223,Z2311,Z3861⟩,⟨Z455,Z1490,Z2707,Z4030⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1837 98),Z3220,(R (R Z745 u16 16) u31 31)⟩,⟨Z1043,Z2044,Z3546,Z1043⟩⟩,⟨⟨Z262,(R (R (R Z1285 u81 81) u91 91) u121 121),Z2343,Z3895⟩,⟨(R u107 Z551 107),Z1514,Z2782,Z4078⟩,⟨(R u80 Z811 80),Z1892,(R u63 Z3272 63),(R u80 Z811 80)⟩,⟨(R u18 Z1087 18),(R u107 Z2094 107),Z3615,(R u18 Z1087 18)⟩⟩,⟨⟨Z336,Z1337,Z2369,Z3925⟩,⟨Z630,Z1542,(R Z2881 u55 55),(R (R Z4153 u51 51) u115 115)⟩,⟨(R u80 Z829 80),(R u98 Z1942 98),Z3363,(R u80 Z829 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3735,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1199,(R u107 Z2254 107),Z3823⟩,⟨Z402,(R (R Z1443 u91 91) u124 124),(R u80 Z2476 80),Z3969⟩,⟨Z665,(R u107 Z1790 107),(R (R (R Z3013 u114 114) u121 121) u124 124),Z665⟩,⟨(R u82 Z1007 82),Z2019,Z3496,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1229,(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4055⟩,⟨(R Z750 u31 31),Z1850,(R (R Z3226 u125 125) u128 128),(R Z750 u31 31)⟩,⟨Z1053,Z2051,Z3575,Z1053⟩⟩,⟨⟨Z309,(R u18 Z1299 18),Z2349,Z3902⟩,⟨(R Z590 u16 16),Z1520,Z2793,Z4109⟩,⟨(R u80 Z816 80),(R Z1901 u97 97),Z3318,(R u80 Z816 80)⟩,⟨(R u82 Z1107 82),Z2117,Z3619,(R u82 Z1107 82)⟩⟩,⟨⟨Z343,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2375,(R (R Z3934 u51 51) u115 115)⟩,⟨Z634,Z1606,Z2901,Z4161⟩,⟨(R u82 Z910 82),Z1958,Z3432,(R u82 Z910 82)⟩,⟨Z1161,(R u123 (R u107 Z2204 107) 123),Z3758,Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
