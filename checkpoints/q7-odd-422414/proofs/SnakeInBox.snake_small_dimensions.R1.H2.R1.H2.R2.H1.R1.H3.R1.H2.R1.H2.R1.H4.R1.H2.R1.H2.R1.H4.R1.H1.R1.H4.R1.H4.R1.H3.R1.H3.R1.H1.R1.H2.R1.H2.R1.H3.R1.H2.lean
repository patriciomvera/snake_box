import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 66526963769429) (lf 3162443)) (node (lf 96216999387271) (lf 66524279136281) (lf 127558852821158) (lf 10469531676)) (node (lf 7969822186296669536392) (lf 576496490189815840) (lf 1085497268139327664) (lf 133053390143546)) (node (lf 811043) (lf 15906611405) (lf 2072701) (lf 131956831289446))) (node (node (lf 10134560903) (lf 16174686353) (lf 1728715) (lf 3342709)) (node (lf 7674638256168252850316) (lf 33539064487963) (lf 136355080093896) (lf 1597475)) (node (lf 12550627467) (lf 1859779) (lf 1099011914909499570) (lf 1597518)) (node (lf 126456052375686) (lf 62127843434513) (lf 1056891) (lf 126456052375686))) (node (node (lf 1812062219) (lf 133053390676114) (lf 139103053717661) (lf 9664380944)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 68727060930667) (lf 11677728814)) (node (lf 2147696662) (lf 109964519030918) (lf 8121147507) (lf 16912449603)) (node (lf 129205167055019) (lf 16309182611) (lf 8657838145) (lf 129205167055019))) (node (node (lf 13758472331) (lf 101717107957911) (lf 133056343859394) (lf 13087473688)) (node (lf 100615582834835) (lf 106115557187741) (lf 7584210991) (lf 126456051843126)) (node (lf 53328528777241) (lf 12175328511995280900106) (lf 4722911483302723125304) (lf 16241279062)) (node (lf 26941189349415) (lf 48934106587159) (lf 3162407) (lf 26941189349415)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 66526963769369) (lf 3277139)) (node (lf 95667176464518) (lf 66524816023593) (lf 66528037642343) (lf 10469769244)) (node (lf 1946378259) (lf 106115490054320) (lf 64329148424243) (lf 13087801408)) (node (lf 56628003282983) (lf 61028331806735) (lf 4722929499901061333052) (lf 131957099724906))) (node (node (lf 13355835527) (lf 63225878454323) (lf 1810525) (lf 3309947)) (node (lf 1812127763) (lf 67624059232283) (lf 4501501009324950700074) (lf 15704342563)) (node (lf 121506840682651) (lf 1745091) (lf 68727597867093) (lf 1597536)) (node (lf 3288670217) (lf 132505178579089) (lf 1007727) (lf 3288670217))) (node (node (lf 5033385995) (lf 7852236853) (lf 70925010280529) (lf 128652524994576)) (node (lf 116558702747794) (lf 102816283967642) (lf 132507057873101) (lf 131953073193006)) (node (lf 1318945) (lf 7047028807) (lf 7986896999) (lf 827470)) (node (lf 1450155) (lf 6241820755) (lf 3227907) (lf 1450155))) (node (node (lf 1171471) (lf 101167352135830) (lf 893029) (lf 10201374744)) (node (lf 1253401) (lf 139100906021021) (lf 7449927759) (lf 136351656640566)) (node (lf 53330676293649) (lf 1679437) (lf 136904835801273) (lf 15435874400)) (node (lf 61026049777679) (lf 531473140380483654) (lf 3244331) (lf 61026049777679)))) (node (node (node (lf 1105927) (lf 12953460911) (lf 119311240331416) (lf 3162467)) (node (lf 88520417992841) (lf 136902151184567) (lf 108807456308923179341512744) (lf 131951865233436)) (node (lf 3959644171) (lf 1597507) (lf 4501537041969656250418) (lf 12885729344)) (node (lf 88859811120682653817520134) (lf 495439944778072078) (lf 139104664527037) (lf 133057014022256))) (node (node (lf 7305658333200028598407) (lf 92487031319405306755432466) (lf 53332555702301) (lf 9663963152)) (node (lf 10403094675) (lf 549472143847866410) (lf 130307900137643) (lf 16912449571)) (node (lf 8117288054694580748428) (lf 116561924391106) (lf 139104933028083) (lf 15704342595)) (node (lf 10994736874783047434250) (lf 131955422757008) (lf 8658067569) (lf 10994736874783047434250))) (node (node (lf 13624270987) (lf 65424767508519) (lf 576514084523606048) (lf 138548129792016)) (node (lf 3691192343) (lf 68723839311931) (lf 15906726093) (lf 102266795671606)) (node (lf 6509830173) (lf 15638012103) (lf 7986798647) (lf 16241279054)) (node (lf 1548465) (lf 14832804051) (lf 3211529) (lf 1548465))) (node (node (lf 5301739535) (lf 35737953558581) (lf 61029808365607) (lf 133051108442136)) (node (lf 119307817394327) (lf 16980091037) (lf 62129856716849) (lf 13087752250)) (node (lf 106113677861009) (lf 7315628109) (lf 136904768684216) (lf 16643981408)) (node (lf 495422350444249102) (lf 1777753) (lf 3277117) (lf 495422350444249102)))) (node (node (node (lf 4764852231) (lf 132504104607919) (lf 1810635) (lf 3342697)) (node (lf 114910844690577) (lf 136352328261814) (lf 136904835915977) (lf 11677319203)) (node (lf 102814874558603) (lf 811075) (lf 133605898215603) (lf 133053792796736)) (node (lf 127005875298439) (lf 53331750412365) (lf 139104597409980) (lf 138554706460786))) (node (node (lf 83572548509830) (lf 133603213598867) (lf 14832803997) (lf 105562780467216)) (node (lf 12013723795) (lf 103916399648939) (lf 1062978719843958954) (lf 11677491246)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 138555110105330) (lf 16241279043)) (node (lf 12550758539) (lf 63227757748243) (lf 8658034785) (lf 12550758539))) (node (node (lf 7453250302387237781643) (lf 531455546046693398) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 5838659603) (lf 68723839311925) (lf 16980484301) (lf 12214452278)) (node (lf 4362346513) (lf 15638143177) (lf 66528440164409) (lf 827478)) (node (lf 1941693) (lf 16443449557) (lf 3227941) (lf 1941693))) (node (node (lf 3154239495) (lf 35737953558553) (lf 4353927054535982366758) (lf 95667980976156)) (node (lf 119307280490633) (lf 35738221944865) (lf 132506990739664) (lf 12483076154)) (node (lf 105563922038928) (lf 15906480331) (lf 8255332459) (lf 16241279077)) (node (lf 792729753094504590) (lf 66526963769431) (lf 3227973) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 53332287332377) (lf 3244363)) (node (lf 783705509597364358) (lf 35737953542169) (lf 127558852591782) (lf 13087506460)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 1990771) (lf 136351925076026)) (node (lf 1315106070263562274) (lf 8707854109071898132620) (lf 68727732084797) (lf 133056342933606))) (node (node (lf 11208302727) (lf 132504104607889) (lf 1728667) (lf 3252619)) (node (lf 7674638256168252850312) (lf 67624059232307) (lf 136355549880520) (lf 639011)) (node (lf 837755303000948874) (lf 11953940565911115726914) (lf 133605831098546) (lf 704579)) (node (lf 3825541159) (lf 62128917192781) (lf 1056887) (lf 3825541159))) (node (node (lf 2885804043) (lf 3825639475) (lf 139103053652125) (lf 9664462864)) (node (lf 86321931657363) (lf 103366643826858) (lf 68727060930637) (lf 11677769774)) (node (lf 2147696654) (lf 126457193447558) (lf 8121147495) (lf 16913031292)) (node (lf 129204361715851) (lf 1089987672217763986) (lf 3162371) (lf 129204361715851))) (node (node (lf 10537279629) (lf 101717107859607) (lf 133056612294850) (lf 10201186328)) (node (lf 100615582834823) (lf 139101174472891) (lf 7449960551) (lf 128655075131446)) (node (lf 53330676293661) (lf 15772262603) (lf 136905641238745) (lf 16643981398)) (node (lf 26941189349391) (lf 48934106488855) (lf 3211559) (lf 26941189349391)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 136903762026649) (lf 3342675)) (node (lf 95667109314694) (lf 66524816023577) (lf 62129454243913) (lf 10469810204)) (node (lf 1946378251) (lf 106115490054304) (lf 4501537042520553046098) (lf 12885540928)) (node (lf 30239724199943) (lf 61028197523471) (lf 4722929499901061201980) (lf 133056611369066))) (node (node (lf 11208417415) (lf 32439284424723) (lf 68725987057749) (lf 3342715)) (node (lf 5570224147) (lf 67623924949035) (lf 4501501008774590709802) (lf 16107044899)) (node (lf 121506840682637) (lf 1679561) (lf 112434528969722038816768052) (lf 1597541)) (node (lf 7046897705) (lf 132505178546321) (lf 974959) (lf 7046897705))) (node (node (lf 11476770955) (lf 1499191) (lf 576514084792107088) (lf 131951059927056)) (node (lf 1237015) (lf 1548349) (lf 16175177963) (lf 133052584837166)) (node (lf 2214830105) (lf 3837319128084159971336) (lf 7986896983) (lf 15435874382)) (node (lf 1548459) (lf 7852433491) (lf 3293443) (lf 1548459))) (node (node (lf 1140973579) (lf 101167352037526) (lf 958565) (lf 126454038577176)) (node (lf 88520954929301) (lf 12953559197) (lf 7449927727) (lf 138550679928886)) (node (lf 88521223381137) (lf 6241755211) (lf 136905574121688) (lf 15704342624)) (node (lf 216198623455920142) (lf 531473140380483606) (lf 3309867) (lf 216198623455920142)))) (node (node (node (lf 1006706695) (lf 11879702673) (lf 136354006204568) (lf 3260771)) (node (lf 114908697059465) (lf 136901614297241) (lf 108807751488355205353373736) (lf 133051376877596)) (node (lf 10404224881745549475850) (lf 581699) (lf 134706483716307) (lf 126456722931776)) (node (lf 100617059360903) (lf 495439944778039310) (lf 139104664395965) (lf 136355548954736))) (node (node (lf 9740205152083657170950) (lf 102816619585683) (lf 68725987057693) (lf 95667175669776)) (node (lf 12013707411) (lf 549472143847866394) (lf 129207851638955) (lf 100067235512366)) (node (lf 8117414157133615939732) (lf 1630279) (lf 136905641320661) (lf 15705071722)) (node (lf 12550791339) (lf 131955422724240) (lf 8658067553) (lf 12550791339))) (node (node (lf 11476885643) (lf 65424767508503) (lf 1859683) (lf 85772107743256)) (node (lf 5838675991) (lf 68723570860085) (lf 139104396091597) (lf 105565330604086)) (node (lf 2214797329) (lf 14564335817) (lf 7986667575) (lf 16643981390)) (node (lf 1450125) (lf 16443416787) (lf 3244315) (lf 1450125))) (node (node (lf 43433863553039) (lf 31339772813337) (lf 61029808136231) (lf 136349643374616)) (node (lf 101715631349909) (lf 1135012671898730652) (lf 70926084186161) (lf 12482887738)) (node (lf 88521156264080) (lf 6241755149) (lf 8389615731) (lf 16912449632)) (node (lf 495421800352890894) (lf 53332287348821) (lf 3350935) (lf 495421800352890894)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 1810587) (lf 3342701)) (node (lf 6493974569610265067656) (lf 136351858475160) (lf 136905372803273) (lf 12214255651)) (node (lf 10537361547) (lf 1630403) (lf 134156727894226) (lf 136352327729216)) (node (lf 100067236438150) (lf 53331750412361) (lf 139104597278908) (lf 138555109113976))) (node (node (lf 109960827576454) (lf 102266796662930) (lf 16980353229) (lf 9664225296)) (node (lf 14161207443) (lf 103916399648923) (lf 129758144315562) (lf 13087653934)) (node (lf 2214813719) (lf 56630687948871) (lf 136355885498580) (lf 16241942642)) (node (lf 15772115115) (lf 12470512450370236071954) (lf 8658034753) (lf 15772115115))) (node (node (lf 86321394720907) (lf 531455546046595094) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 3691175943) (lf 68723839311901) (lf 7584211051) (lf 12214517814)) (node (lf 6509830161) (lf 15638012041) (lf 4722911483303528562776) (lf 15435874390)) (node (lf 1941645) (lf 14564368533) (lf 3260709) (lf 1941645))) (node (node (lf 5301723143) (lf 66524816023607) (lf 4353927053985891008550) (lf 100066027552796)) (node (lf 101715631349897) (lf 576496490458316848) (lf 132506990739632) (lf 126456320278586)) (node (lf 319523) (lf 14832771277) (lf 8255332411) (lf 16643981413)) (node (lf 96768768688294) (lf 53332287348761) (lf 3260741) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 66526963769417) (lf 3342667)) (node (lf 79174434898054) (lf 66524816023605) (lf 127008761233574) (lf 10469621788)) (node (lf 7969822190145161560200) (lf 106115557171361) (lf 67627817787475) (lf 138550948364346)) (node (lf 1368103) (lf 61028331806791) (lf 68727731888189) (lf 136354877866086))) (node (node (lf 10134610055) (lf 1466419) (lf 1663131) (lf 3187075)) (node (lf 7674638256168252833928) (lf 33539064422427) (lf 1925227) (lf 704547)) (node (lf 1286173) (lf 1646787) (lf 2007157) (lf 1597526)) (node (lf 2751782921) (lf 53331750363153) (lf 1056879) (lf 2751782921))) (node (node (lf 5033287691) (lf 4094107701) (lf 1135028616360984732) (lf 9664503824)) (node (lf 117108525703317) (lf 103366643826842) (lf 13429788193594314358860) (lf 126455514972206)) (node (lf 2147663886) (lf 1646665) (lf 8121147479) (lf 704590)) (node (lf 129205167022219) (lf 1744981) (lf 3187075) (lf 129205167022219))) (node (node (lf 13758603405) (lf 100617327796375) (lf 827491) (lf 10201251864)) (node (lf 83573018345606) (lf 12685107357) (lf 7449960527) (lf 131953610063926)) (node (lf 35736342700049) (lf 15772246155) (lf 136905641238713) (lf 16912449622)) (node (lf 26941189316623) (lf 65426915254295) (lf 3260711) (lf 26941189316623)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 136903761928345) (lf 3244381)) (node (lf 2951623176328392572936) (lf 94300641405253634983526424) (lf 62129454243881) (lf 126454307012636)) (node (lf 3959660571) (lf 106115489988768) (lf 4501537042520553046066) (lf 12885606464)) (node (lf 56628540203047) (lf 495439944778072134) (lf 4722929496601989447740) (lf 136355146301546))) (node (node (lf 13355901063) (lf 63225878470707) (lf 53332555767837) (lf 83572547584016)) (node (lf 3422773267) (lf 67623924949019) (lf 130307900334283) (lf 16241279011)) (node (lf 121508719763613) (lf 1745097) (lf 112434676543674628493180980) (lf 15435874371)) (node (lf 1400875) (lf 131955422757064) (lf 70376932425838) (lf 1400875))) (node (node (lf 10403045515) (lf 31339772796967) (lf 576514084792107040) (lf 133050571571216)) (node (lf 1677910035) (lf 35738222026805) (lf 139104127639757) (lf 136351119769646)) (node (lf 2214830097) (lf 14027399367) (lf 7986896951) (lf 15704342606)) (node (lf 1400973) (lf 6241853525) (lf 3326211) (lf 1400973))) (node (node (lf 43431850270727) (lf 100617260679318) (lf 1892455) (lf 128653061865496)) (node (lf 119307280507029) (lf 16980123837) (lf 7449731119) (lf 105565599039546)) (node (lf 106113677893785) (lf 7315497035) (lf 136905574121656) (lf 16107044960)) (node (lf 495422350444281894) (lf 531473140380385302) (lf 3162419) (lf 495422350444281894)))) (node (node (node (lf 1543626759) (lf 16174686383) (lf 136354006106264) (lf 3342691)) (node (lf 114909770817679) (lf 136902151184537) (lf 136905372803303) (lf 136349911810076)) (node (lf 102814874558611) (lf 614467) (lf 134706483716275) (lf 128655746220096)) (node (lf 127005875364007) (lf 495439394686681102) (lf 139104127525053) (lf 138554572243056))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 12839492372788570325020) (lf 100065222246416)) (node (lf 14161191059) (lf 549472143847800858) (lf 129758144512202) (lf 102266258800686)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 139104664576213) (lf 16107044931)) (node (lf 11745452171) (lf 1728595) (lf 8658067521) (lf 11745452171))) (node (node (lf 13624369291) (lf 65424633258023) (lf 63229100089443) (lf 10200834072)) (node (lf 47832447000599) (lf 68723570860061) (lf 16980517101) (lf 12214362166)) (node (lf 4362346521) (lf 15638077641) (lf 2039929) (lf 16912449614)) (node (lf 1941681) (lf 14295916693) (lf 3178789) (lf 1941681))) (node (node (lf 3154239499) (lf 66524279136309) (lf 4353927054535982596166) (lf 138548666662936)) (node (lf 119307817394325) (lf 1581121) (lf 132507057856721) (lf 12482953274)) (node (lf 105563922071704) (lf 14027432139) (lf 8389615723) (lf 15704342629)) (node (lf 97318524510351) (lf 48934106603545) (lf 3178821) (lf 97318524510351)))) (node (node (node (lf 4765048839) (lf 12953460881) (lf 14832787659) (lf 3285391)) (node (lf 7674566190327676371080) (lf 136352328261784) (lf 136355549880550) (lf 12482723875)) (node (lf 12550643867) (lf 1663171) (lf 134156727894194) (lf 138551351017536)) (node (lf 126456052433063) (lf 62128917192783) (lf 139104060407996) (lf 126456052433063))) (node (node (lf 109961364447366) (lf 133053390700723) (lf 14832738461) (lf 13087408144)) (node (lf 12013756563) (lf 103916399583387) (lf 129207784521898) (lf 11677581358)) (node (lf 2214780943) (lf 56630151012359) (lf 138554908754132) (lf 16643981379)) (node (lf 15771984011) (lf 16309199059) (lf 8657969249) (lf 15771984011))) (node (node (lf 9731940491) (lf 531454995955236886) (lf 133606435250403) (lf 105563317338136)) (node (lf 5838659591) (lf 11658900734477227950108) (lf 7584211047) (lf 12214599734)) (node (lf 6510092321) (lf 8560262142083443769480) (lf 4722911483303528562744) (lf 15704342614)) (node (lf 1062952877965000844) (lf 16443482325) (lf 3309861) (lf 1062952877965000844))) (node (node (lf 5301985295) (lf 31339772715033) (lf 128108608643239) (lf 102265050841116)) (node (lf 6789122479188201341064) (lf 576496490458316832) (lf 132506990543024) (lf 128655343566906)) (node (lf 352291) (lf 15906513101) (lf 8255266875) (lf 16912449637)) (node (lf 96768768688270) (lf 48934106505241) (lf 3293509) (lf 96768768688270))))) (node (node (node (node (lf 1597575) (lf 35737416622097) (lf 53332287234073) (lf 3162451)) (node (lf 95667176464522) (lf 35737953443865) (lf 1908841) (lf 10469687324)) (node (lf 1269787) (lf 106115288670369) (lf 67627817787443) (lf 12885450816)) (node (lf 30239724216359) (lf 44535523106831) (lf 4722929499901061333084) (lf 138553901154406))) (node (node (lf 11208351879) (lf 32439284441139) (lf 120960373571738) (lf 3219847)) (node (lf 1204243) (lf 67624059232299) (lf 4501501009324950700106) (lf 786467)) (node (lf 51131384569883) (lf 1679555) (lf 68727597867123) (lf 786499)) (node (lf 3825606697) (lf 62128917192721) (lf 1007735) (lf 3825606697))) (node (node (lf 2885902347) (lf 7852204085) (lf 53332555800657) (lf 126453501706256)) (node (lf 116558434312338) (lf 103366643761306) (lf 139104396091627) (lf 128654538260526)) (node (lf 1745010702) (lf 5436416071) (lf 8121147447) (lf 786510)) (node (lf 1053944579064422538) (lf 5973385299) (lf 3195139) (lf 1053944579064422538))) (node (node (lf 918820095555379338) (lf 101167352135846) (lf 860261) (lf 10201333784)) (node (lf 100065692762246) (lf 16980091067) (lf 7449960495) (lf 133053121708086)) (node (lf 53330676293657) (lf 1053954476615417994) (lf 136905641107641) (lf 827488)) (node (lf 61026184060943) (lf 65426780905495) (lf 3326247) (lf 61026184060943)))) (node (node (node (lf 106662426919046) (lf 62126769446929) (lf 136354006204616) (lf 3318163)) (node (lf 2951695242168969052172) (lf 106115288719513) (lf 66527500755017) (lf 128653330300956)) (node (lf 3959644179) (lf 106115221553312) (lf 4501537042520552914994) (lf 12885688384)) (node (lf 88858040197222780681601030) (lf 360331405865566222) (lf 139104664527069) (lf 138554169589866))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 68725987057741) (lf 85771570872336)) (node (lf 5570256915) (lf 67623924883483) (lf 130307900334251) (lf 16643981347)) (node (lf 6936696433977169445004) (lf 1745101) (lf 112434676557187076642734132) (lf 15436636262)) (node (lf 58827831894059) (lf 114912656949392) (lf 8658067577) (lf 58827831894059))) (node (node (lf 11476787339) (lf 31339772698647) (lf 576514084792041504) (lf 136349106503696)) (node (lf 1677910023) (lf 35738222026781) (lf 16980484331) (lf 138550143057966)) (node (lf 4362346525) (lf 14564270279) (lf 7986798679) (lf 16107044942)) (node (lf 1941675) (lf 14564368595) (lf 3350935) (lf 1941675))) (node (node (lf 3154255887) (lf 1515577) (lf 57731273252903) (lf 131951596797976)) (node (lf 101715631349911) (lf 139101174472861) (lf 1974385) (lf 12482797626)) (node (lf 106113677893777) (lf 6241787981) (lf 136905573990584) (lf 16241279072)) (node (lf 495422350444281870) (lf 531472590289027094) (lf 3211577) (lf 495422350444281870)))) (node (node (node (lf 2617368583) (lf 106114751783057) (lf 1810643) (lf 3211625)) (node (lf 114909770817677) (lf 105565532897432) (lf 132506789404873) (lf 138548935098396)) (node (lf 10537361555) (lf 680003) (lf 134706483585203) (lf 131954281152576)) (node (lf 127005338427527) (lf 1712209) (lf 139104597410012) (lf 136355683172466))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 16980353237) (lf 102264245534736)) (node (lf 10403111059) (lf 549471593488007194) (lf 129758144512170) (lf 105564793733166)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 139104933028053) (lf 16107724912)) (node (lf 15772016811) (lf 63227757764691) (lf 8658034801) (lf 15772016811))) (node (node (lf 13624500363) (lf 531455546046693414) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 3691175955) (lf 35738221977629) (lf 16175177933) (lf 13087719478)) (node (lf 6509830169) (lf 14027399305) (lf 66528440393785) (lf 786518)) (node (lf 1548429) (lf 14832836821) (lf 3195173) (lf 1548429))) (node (node (lf 5301723147) (lf 35737953558569) (lf 4353927054535982596134) (lf 10469269532)) (node (lf 101715094446217) (lf 35738222010417) (lf 132506789224625) (lf 12483035194)) (node (lf 105563922071696) (lf 14832738507) (lf 8389615675) (lf 16107044965)) (node (lf 97318524477583) (lf 53332287348809) (lf 3195205) (lf 97318524477583)))) (node (node (node (lf 9597689991) (lf 16174817457) (lf 14832787611) (lf 3277173)) (node (lf 7674638247921714299016) (lf 1531963) (lf 131957033582792) (lf 12885426211)) (node (lf 12550627475) (lf 1728707) (lf 134156727763122) (lf 639043)) (node (lf 126455515504774) (lf 53331750412305) (lf 1139544861982818492) (lf 126455515504774))) (node (node (lf 1138699) (lf 133053122240658) (lf 16980353181) (lf 9664315408)) (node (lf 14161436819) (lf 102816351084699) (lf 1941613) (lf 11677646894)) (node (lf 1812127759) (lf 127007083520135) (lf 138555110105300) (lf 16644595832)) (node (lf 102816082649227) (lf 14295916691) (lf 8657969217) (lf 102816082649227))) (node (node (lf 10537246859) (lf 101717107957927) (lf 128658297348290) (lf 10201096216)) (node (lf 5838921751) (lf 12953559227) (lf 7584211023) (lf 12214640694)) (node (lf 35736342732825) (lf 1663051) (lf 4722911483303528431672) (lf 16107044950)) (node (lf 1433647) (lf 16443416725) (lf 3326245) (lf 1433647))) (node (node (lf 96216999387275) (lf 66524279136297) (lf 127558852821190) (lf 105563585773596)) (node (lf 7969822190145161576596) (lf 576496490458251296) (lf 132506722107568) (lf 131953878499386)) (node (lf 417827) (lf 14027432077) (lf 13946297033705831350330) (lf 128658296356966)) (node (lf 96768768655502) (lf 66526426882073) (lf 3342661) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e76321820b0d81 0x1e7e105820f0d6d 0x1e7c31982090c71 0x1e8626f838c8f3f) (w 0x137c3a547a3873a 0xd4c19847a589ba 0x1ea62a184748f4f 0x1eae3c084e10d89)) (q (w 0x1eac26e84eb0d91 0x1eb610383008f57 0xb123d7c18d08f5 0x117423f47b1820e) (w 0x1ed60ae84508f67 0x95a3dbc4dd0b59 0x61423b47b984f6 0xc7419084b48f77))) (q (q (w 0x1efe1ba87a68f7b 0xfa23e0c3830661 0x70410047c38666 0x1f1e0c681ec8f8b) (w 0x1f26071819304d5 0xb1a3e5c39708a1 0x82418047cd820e 0x1f4616786908f9f)) (q (w 0x157a3e9c3f90abd 0x38413447d584de 0x1f6606582688faf 0x1d6a3edc4870ab5) (w 0x1e023eec5430a8a 0x1d8a3efc4db09c6 0x1f863ee87850a9e 0x1f8e36685450d7d)))) (q (q (q (w 0x1f962a285530dd1 0x1f943b185470db5 0x1fa60d781ee8fcf 0x1fae0ae81590c85) (w 0x3a3f6c3f908a1 0x18942f647ef8472 0x60c11785d50bdb 0x7f402884ba845f)) (q (w 0x6dc10a84cb0fe3 0x1ec616587b08fe7 0x55c3fac0d10289 0x72c0e785988fef) (w 0x1fee16882fc8ff3 0x13e23fec5b302ba 0x65424047ff898e 0x147a401c4951003))) (q (q (w 0x126c2b548058a62 0x2026392800e900f 0x202e08b811b001d 0x203637685c10ded) (w 0x202a407c5b50ee5 0x3a408c11d0de2 0x1c2400748138e86 0x205e394800e902b)) (q (w 0xc3a40cc6f1001d 0x2076185881b83a2 0x167440fc1d50619 0x6540fd482185da) (w 0x1d942a2879a9047 0x1c342a986d2904b 0x20a636b800e904f 0xc32415c1b503f9))))) (q (q (q (q (w 0x20be176882d8422 0x1c3436d827b0ec5 0x20ce2a986ea9063 0xcc241ac19504d9) (w 0xfe437448378876 0x1dc241cc6dd0db6 0x20ee36e870f04f6 0x20f63ab85450ee1)) (q (w 0x162a41fc2110d9d 0x17d419148418ae6 0x2116176830c9087 0x211e37a85450e05) (w 0x173e0c185cf0bbd 0x15ba2efc04d0401 0x48416348498a62 0xc240e482c29097))) (q (q (w 0xb8c162484d85be 0xb1402982c2909f 0x1b040df881690a3 0x21560e084ba90a7) (w 0x215e38d85410e31 0x216636985470e35 0x216e386854b0e31 0x147242ec2190611)) (q (w 0x117425b485f8a62 0x1e1c24a879490c3 0x2196298856a90c7 0x219e3af84950eb5) (w 0x21a62d985af0ee1 0x21ae2db85bd0ee1 0x21b638785b90e35 0x21b42e085bb0ee1)))) (q (q (q (w 0x1b742dc86e890db 0x1dcc41786c090df 0x1b1424a86c890e3 0xbb410f830c90e7) (w 0x1cbc26e873690eb 0x21e60ca848290ef 0x1a5a43dc1950401 0x16b243ec2d1059e)) (q (w 0xb6c367487f8ae6 0x13b438548818cf2 0xc8424248838d6e 0x177c16348858636) (w 0x1aec00745df837e 0x22261f6870c910f 0x222e3a284e90eb5 0x1daa446c721001d))) (q (q (w 0x10f4098488f88aa 0x13ec1aa84a09123 0x13743c4489389fa 0x15243b0489589c6) (w 0x43434648978a9e 0x16e43c948998df6 0x9a2435c86b0eda 0x13fa44dc0e10466)) (q (w 0x1b2244ec35306b2 0x1b1a44fc78909ce 0x227e44f84e109b6 0x228635f83f90d99) (w 0x228e36084e70ed5 0x22960e581d90975 0xbf2453c5270abd 0x6bc15a48a985b6)))))) (q (q (q (q (q (w 0xffc2af48ab85aa 0x22be11682b2915b 0x26a458c11d02e5 0x12a2025c04b009e) (w 0x10242af48b38982 0x22de116850c916b 0x7ba45cc2250a19 0x13f43c848bb8406)) (q (w 0xb1437a48bd872e 0x23060d781f2917f 0x230e16281cb0591 0x1754462c6250b85) (w 0x1572463c1830002 0x61423d48c9890e 0x233610381ee9197 0x170e2e285c30001))) (q (q (w 0x22d22e2c22504b9 0x14942c448b58502 0x234611682b0919f 0xad2469c28104b5) (w 0xbf246ac1fd035a 0x80c17f48d79062 0x236e112825891b3 0x96a46ec2cb05f9)) (q (w 0x80c18048df830a 0x9e413d867291c3 0x1c0c0d786cc91c7 0x239e140855e91cb) (w 0x89411682c90ded 0x14c02a84bc91d3 0x23ae25f858880ab 0x13ec27e8355075d)))) (q (q (q (w 0x13c02884bc91db 0x23c60c681f091df 0x12da479c27b0601 0xb3c17e48f5898e) (w 0x1db43e7870e91ef 0x23ee116825691f3 0x165a47ec2cb0b35 0x9ec39f48ff898e)) (q (w 0x10dc41b49018e12 0x240e0688258906f 0x166a482c22d04b1 0x7440fe49078a4a) (w 0xf4c1e149098396 0x243624b84f89217 0xbfa487c22504ad 0xf742ce49118596))) (q (q (w 0x17d431286069227 0x180631286008c0f 0x158248ac5270ea9 0x23741624917890e) (w 0x246e171859a9233 0x247636482070c95 0x247248fc1df0412 0x6bc0f6491d8f3e)) (q (w 0x248e140871a9243 0x13e2492c2d50cfd 0x89413649278942 0x24ae29e856a9253) (w 0x3a496c49f0ad5 0x23142fa492f8cc2 0x231a462c3230002 0x14fa115c2270456))))) (q (q (q (q (w 0xa6c18545938b26 0x24ce11a826c9263 0x190449ac20b03e1 0x24e611a82c8926f) (w 0x165a49dc2df058d 0x14c42cb493d87b2 0x16cc2e0871c927f 0x250e1d384509283)) (q (w 0xbfa4a2c3dd0a35 0x168417e4947859e 0x16841fd844c9293 0x1acc03786349297) (w 0x253e0ec8596929b 0x41c0a049518b36 0x22d62a388b492a7 0x148a4aac0d30281))) (q (q (w 0xb441594957846a 0x256e2a085ac92b3 0x25761aa834d0905 0x22a24afc10d12a9) (w 0x16ec17e48a98b6a 0x258e2df85ac92c3 0x259626f839d0721 0x15d426d84c1094d)) (q (w 0x25a624a84fe92cf 0xcc24b5c16d0615 0x227427d896d89ae 0x25c6038814292df) (w 0x15824b9c10d0281 0x16b24bac4890812 0x150c2d6497789da 0x25ee26684b492f3)))) (q (q (q (w 0x128a4bec2350a39 0x12f24bfc5330996 0x260e22e898186ca 0xfb24c2c8a50615) (w 0x236c28f498781aa 0x262e03881449313 0x24b24c6c4c70d9d 0x15441f6498f8996)) (q (w 0x35432b49918d66 0x1afc19d89910816 0x1acc299898f07e2 0x263436449918d8a) (w 0x264e2db85af131b 0x26324cac0df07d9 0x25524c6c5bd0b66 0x266632b899782ae))) (q (q (w 0x19e24cdc0df0281 0x267635d81511016 0x260a4cfc1c51271 0xe6c2284983837a) (w 0x268e24384749343 0x26964c783d7084d 0x11424d3c9830a66 0x10a422649a9873e)) (q (w 0x22844d6c4271357 0x54433c49af8d82 0x1b0421384391363 0x269e4d389af935e) (w 0x263c20589990d81 0x26ce4c181070a66 0x17cc30583bb07d1 0x37406c80010b9a))))))) (q (q (q (q (q (q (w 0x5042a786990d72 0x1af419d8107007e 0x140c36088a10d7e 0x260e4c186c5078a) (w 0x26cc4c1899d0d81 0x1b024c1c6bf134e 0xd944c1898d931a 0x267619d83ec9307)) (q (w 0x147c22e80bd1349 0x260c00785330a36 0x10cc22649a58d76 0x202c33c8151134f) (w 0x1b3c36086bb1142 0x26bc05e851f0a6a 0x269435d8983001e 0x13a42d649a5931a))) (q (q (w 0x151c4d9c6c5135f 0x15dc00782370d66 0x14cc36689930d7a 0x1b3c29187ef0d6a) (w 0x1aec256851b0a6a 0x11fa4c1c983134a 0x146c4c1834112fe 0x260e35d89a5095a)) (q (w 0x59c35b82911309 0x41c4aa49938292 0x1b044c98427134b 0x195c35e89910d7e) (w 0x14cc4c7840b07ae 0x1adc1478984931f 0x5240ab815d0cae 0x2646170896a930b)))) (q (q (q (w 0x12bc4c9c8a50585 0xc8a4dac957046a 0x26de1cc85ff8bfe 0x1b3c4dcc5770b59) (w 0x4e24ddc5430a6a 0x3140b588a503b6 0x25544b886570c66 0x26b408381230836)) (q (w 0x26d44c280050006 0x261635e86bf0d66 0x41c08e89b10281 0x26c64d8844c935b) (w 0x26124dac2ef12d5 0x1b342a188a1132a 0x1b0435e86bf0676 0x26163628983131e))) (q (q (w 0x1b344ab89bb0d69 0x1aca4c7c51b0a66 0x13a44c789bb932a 0x1b0435e833b1142) (w 0x14cc36685430d7e 0x1b144c284ad0a36 0x263e0178480930b 0x117428d897f08fe)) (q (w 0x25fc4c6898492ff 0x12243d4497f9306 0x260e36286c90f56 0xb444c2c16705f9) (w 0x1a40a2498d8d6a 0x26fe1cb844e937b 0x13a44e0c48908e9 0x260e22989829387))))) (q (q (q (q (w 0x25224e2c54f0b59 0x1c41c949c7829e 0x59c22649c98c66 0x27361cb844a9397) (w 0x270a4e7c2930add 0xffc47349d18676 0x274e2de86c091cf 0x112a4eac5b30d81)) (q (w 0xac0cf49d787e2 0xfb24ecc26704d2 0x277632b89db81a6 0x112a4efc9a30ae1) (w 0x134419849e1873a 0x25fe35d897f13c7 0xfa24f2c2d10561 0x54422749e78676))) (q (q (w 0x184431285f493d3 0xef419845f58646 0x1b142a786be93d7 0x544098867893db) (w 0xc3435b49ef8292 0x27aa4f8c14902ba 0x25fe4bf86bb09a2 0x27ce242802d04d9)) (q (w 0x8d435b898d0cad 0x263613782910526 0xd022fcc5f90645 0x27d623f8481005e) (w 0x11424fbc4950ad5 0x27ee35b89f982ce 0x11324fec0d10281 0x20dc49f49ff82a2)))) (q (q (q (w 0x280e148884c9403 0x1042502c49f0ae1 0x1ad2503c56d0526 0x12ec2d685770376) (w 0x1eac35d833106c6 0x1b244e986bf0a9e 0x1af2504c6c512fe 0x10a41f886c113c2)) (q (w 0x1b3c298893f125a 0x1b244bf89d31412 0x17f62fe8322925b 0x1ea2504c53f0a35) (w 0x16dc2ad47a98676 0x1ea2505c4890a86 0xd8c25a86bd08a6 0x24b436684890d7e))) (q (q (w 0x1b144bf86c90f56 0x13f23d4c6bb0662 0x1c41c847ab8752 0x28364d184f8925b) (w 0x28341cb83a91391 0x1af42a7833b09d2 0xd8c25a84530d7e 0x28361f8844c9393)) (q (w 0x1ea2303c6070645 0x25fc35d83311392 0x88c31947a98d8a 0x27260ae815b0d6e) (w 0x1e8a507c9a30ad5 0x26fc27e4a118676 0xfc420589dc9427 0x13a419d8a0f0a9e)))))) (q (q (q (q (q (w 0x114c35f86bd0a9e 0x1ea436285330a36 0x270e2a189c2942b 0x274250bc4370b2d) (w 0x16e436049d18a86 0xcec4c1851a9433 0x268c27d49838d8a 0x88436286cd0a86)) (q (w 0x260c49383af1437 0xcbc35e84e90676 0x114c35f86cd0d8a 0x25fc3d48a150a36) (w 0x114c1af84b49307 0x274619d89d10f46 0x109422881cd13dd 0x286a4f7c4b7096a))) (q (q (w 0xe5c1d789ef08a6 0xcec4e886c9124e 0x228436286bd09d2 0x260c1ef83dd0d82) (w 0xcbc3668a190d7e 0x1ea650a897f0f52 0x113a493c9e90cf1 0xb8416249838852)) (q (w 0x27a624384fa93a3 0x1f6a4f7c3630661 0x1aec3f189f51142 0x149436085330d9a) (w 0x27bc3d4845d0a36 0x25fc22e84b50d76 0x125427c4a158f52 0x1b3429886ce9437)))) (q (q (q (w 0x285436085b90b66 0x1ea63d4845d0a36 0x279a50ac5b10b59 0xa2c4b04a1d8a9e) (w 0x288613c8300943f 0x288e134802b04cd 0x322230c32108c1 0xc6c1a14a258166)) (q (w 0xd0618d83408687 0xd9a1e1c31f0785 0xc743df4367863a 0x247617a891c8f7f) (w 0x164a485c31f1215 0x5f40d8459387ba 0x6c6233849082fb 0x1ed2248c46b0a59))) (q (q (w 0xc541b0452d8b82 0x119e233849286c3 0x14aa249c46b0a5d 0x5fc118446b88d6) (w 0x63e0bd818e8463 0xeea262c4690989 0x5ec0c843bb862e 0x6460c0845882f7)) (q (w 0x116a22bc18108ad 0x16e445a44598302 0x14ae2de894288b7 0x22aa0bfc17f045d) (w 0x1704226422f8aee 0x1ed62bb89588a5f 0x2652455c5bd0895 0x16d443f48b58aa6))))) (q (q (q (q (w 0x25662dc89749287 0x16b24cac3fb130d 0x172c0004a278aa6 0x17362e680008b97) (w 0x22e3c5c70001 0x17540c140018b92 0x17562eb81828b93 0x60a2ebc5d90305)) (q (w 0x17740c145d98bb6 0x176e2fb83228307 0x15fa191c5fb0645 0x18ac2bf45dd8c52) (w 0x17de31286108aff 0x171a2f0c6250bc1 0x189c2ea45c78c4e 0x176e31385da8bab))) (q (q (w 0x175a000c6230001 0x188c2fc45d78c46 0x17ee30e86128bf3 0x17622f2c61d0bc9) (w 0x187419145d98c3a 0x172e30785ca8647 0x179a2fec60f0bf9 0x17cc2e645e78be6)) (q (w 0x64618c81908b9b 0x116222bc31908ad 0x11940c844598632 0x115e23284568323) (w 0x117a22cc46508b1 0xc8400745f38642 0x1846350800e8c1f 0x3a188c311001d)))) (q (q (q (w 0x1cbc00746138e56 0x188e39d800e8c3b 0x3a312c737001d 0x1cfc00746278d06) (w 0x18ae399800e8c53 0x1ee231ec63d001d 0x52c4af46838a8e 0x1ee62a189588e57)) (q (w 0x27aa4acc5531329 0x12d24cac7a90d76 0x138c2d64a2986c6 0x28b6011819e9457) (w 0xbfa517c38109f9 0x37c1f54a3185a2 0x28d606a83ea9467 0x251251bc5750b59))) (q (q (w 0xf4c29143d187a2 0x37c12c49458a3a 0x28ee27285ac9473 0x16b251ec7e30b59) (w 0x75427f4a3f8a8a 0xa2c17e4a4189f2 0x29160ec859a9487 0x51406e80d90b99)) (q (w 0x292629989f6948f 0x24b2525c2eb0619 0x14fc28f492d8742 0x293e0cc826a949b) (w 0x13f23e1c3b50f85 0x17343054a5191c2 0x29562a385ac94a7 0x255252bc14b12a9)))))))) (q (q (q (q (q (q (q (w 0x11f41334a5982aa 0x125446c84fe94b7 0x99c0cc888694bb 0x298611a812114bf) (w 0x512531c2e30b39 0x15f42d64a6581be 0x29a6165896094cf 0x13a4036833d0725)) (q (w 0xcf62a685ac80db 0x29ae1ff80d307d5 0x502536c0c50265 0x73c25e4a6f8196) (w 0x29ce26f85ac94e3 0x1f6253ac027001d 0x150445347d9844a 0x29de4f386c4914f))) (q (q (w 0xfaa53cc3b507d1 0x15e42d64a7b876a 0x29fe2b9895a94fb 0x16b2540c26f0601) (w 0x13042c44a838af6 0x2a1e165830a950b 0x87c544c2df0619 0x2a3653986c89517)) (q (w 0x16b2547c0d30289 0x2a4e35f8a918a96 0x254254aca810add 0x14dc2cb4a978a6e) (w 0x2a6e083899a9533 0x13ea54ec49513e9 0x8941624a9f8996 0x4d405880c69543)))) (q (q (q (w 0x1f6c27c4aa38272 0x2a9629d85968fb7 0x195c177828f0615 0x2a9e0ae81570d6e) (w 0xcc20d5c1ab0361 0x186a0d8c4410886 0xf5c49e44418b9e 0x2aa6177830c927b)) (q (w 0xc32555c49708fd 0x2a9c33c4aad8446 0x13e2553c14902a2 0x13ea557c351069a) (w 0x2822558c4fd06aa 0x117425a4ab388ba 0x4c127818e956b 0xe4c23c8561034a))) (q (q (w 0xc8c1cd848f0696 0x13a435c86c30bca 0x18244ad83ba8027 0xdac1c640138026) (w 0x8841d741a586de 0xcbc1a5c4f909f6 0x156c2438aa5065a 0x123e36685970a4a)) (q (w 0xe3402280150b99 0x69400940158726 0xfa41f683c90156 0x1afc36684e90676) (w 0xeea009c8a10fc6 0x6961f483ed0156 0x2ac1dd80150c15 0x1eca055c3e907da))))) (q (q (q (q (w 0xd9a2f2c97f092e 0x72c4304ab786f2 0x2aee263859d1573 0xcb41998a791411) (w 0x1f8c35f897f0bca 0x1b1c55d845d1142 0x181c0d24abd89ca 0x2afe1c2839b0c0f)) (q (w 0x18243d483450645 0x1b0c1f481a5076a 0x221a191c6cb0d72 0x1ecc1e08345867e) (w 0x265419684971412 0x218455a805706c6 0x10a422e8abb157a 0x123a304c4e50d8e))) (q (q (w 0x10a4247c6cf098e 0x157a55ec8a10fc6 0x176c30b855b0356 0x13bc35c86c30357) (w 0x139426586c68bb7 0xe5c3ed4617947a 0x7244f847db8a4e 0x4f41c749f18976)) (q (w 0x149c2ed413d87da 0x176e4508450871f 0x27c625d81cb13e1 0x176c4f8835f0279) (w 0x1afc3ed838f066a 0x1b2c21788a10fc6 0x1b1c3048abd0d9a 0x4c3628a3d09ca)))) (q (q (q (w 0x2aec552413d8c2e 0xf1421586cf098e 0x28f427286c7027a 0x4e21480130d8a) (w 0x4f62fc860d0869 0x4e3f180131519 0x28a21c7c5270355 0x1141b044358992)) (q (w 0x129a2edc393071a 0xfa21b8c37106d6 0xe6c1cc838f076e 0xe3e22584e9070a) (w 0x1b0c27286c7091e 0x140c36486cd0d72 0x29cc35f86cd12b6 0x1ffa1dbc0130fc6))) (q (q (w 0x1b3c41b8497139a 0x13941c786c50d8e 0x1ae436186bb09d2 0x29cc36486bf0d9a) (w 0x256c1db80130fc6 0x13a40d5438f8d9a 0x2aca0d5c3990736 0xe140d583c514f2)) (q (w 0x6ac2948abe8357 0x1b3435c86c30732 0x1b1c55d86cf0d7e 0x1f8c53986c909ca) (w 0x13a4362838f0d96 0xede1b189948357 0x1ecc2f28497156a 0x4c0d5844a891f)))))) (q (q (q (q (q (w 0x1ea42638aae8027 0x4c1e887c31566 0x1b14363845d091e 0x1b2435f84e909ca) (w 0xe3c36587e314e6 0xbf2009c7e30b5a 0xcb43d441ab82ba 0x2284009438f9566)) (q (w 0x13f411086328027 0xf462638397073e 0x15e436385731579 0xf4422580130d96) (w 0x1b1c2b986cf1142 0x129e00986cb0af2 0x14b40a488210d6d 0xd94213452988a2))) (q (q (w 0x10a429445e58242 0x112c1ce85730d9e 0xe7400986cb1142 0xd12253c4a70d92) (w 0x2ad425e897f038a 0xd144ca460988ba 0x1ad4304836306ca 0x1b3c1c785770782)) (q (w 0x2ad21a2c48f1576 0x1084304c45d14e2 0x1212306c4a7071e 0x14a230bc199067e) (w 0xd14364860d073a 0xd1625388a10026 0xe3e1c7841d0c11 0xd4624283510901)))) (q (q (q (w 0x146c2c784191569 0xe74455441d88ba 0x123c2c7c6c90a53 0x10a41c7841d0f86) (w 0x1afc00985a7068a 0x11421a2c4a71142 0xb9c2ce438f873a 0x123e1b38379083b)) (q (w 0x109c08f87d514c1 0x8d428f8525091e 0x123c4d684268c1b 0x169c30686b301be) (w 0x15f435a85750d9e 0x228425383450d8e 0x123e36680130d7e 0x109c02b82e7058d))) (q (q (w 0x15d4367848f0242 0xd14363857d0d6a 0xb8c163448f8026 0x8d417382c48c1b) (w 0x1f0c51986b28f87 0x169c24783b50846 0x1b3c25388a10d7e 0x1b1c2be86b50aea)) (q (w 0x27fa247c013068a 0x10fc33c84291142 0x1b1c2ba86cf091e 0x2ac21a2c013068a) (w 0x1b24263859d03a2 0x2a9c4dd448f873a 0x1b1c3d4848f08a2 0x1ad42bb857d0d9e))))) (q (q (q (q (w 0x1f0e362833b0b4e 0x14fc553848f08a1 0x147c22f87a9065a 0x1f0c35d823512ae) (w 0x1afc45084a7068a 0x4c2d389bb0026 0xd14362833b1142 0x474162448f8d7e)) (q (w 0x147c22285930f87 0x1ea411a832b065a 0x15d42bb86c70d6a 0x1afc2d389bb0d9e) (w 0x10fc4d847d59142 0x4c24784290faa 0x1b1419d84a71142 0xcec53c86bf068a))) (q (q (w 0x4c2d383450d8a 0xb22009c8a10d7e 0xd643ff4345847e 0x464163448f86a6) (w 0x30606180c0894f 0x12f23eac7b30d89 0x6ec16347db8376 0x2902450c2df0fc7)) (q (w 0x32c0a248ab892e 0x26c611a8266935b 0x1b024ddc4970ffd 0x10cc22740138026) (w 0x27fe13782fc939b 0x28a621e84390661 0x12d2519c223061d 0x26fc52e4a3d94e2)))) (q (q (q (w 0x29861ce844e94bb 0x29c6362854914e5 0x18062ed86011085 0x28441fb833b06d6) (w 0xf361e6839d09d2 0x26be3628549135d 0xe74364849b0ffd 0xa441844a11872e)) (q (w 0x11fc017819a954f 0x904136402f8902 0x2aee1f884509567 0x113413783f10add) (w 0x50a55ec52505fa 0x126c1984abf820e 0x266608389989583 0xcb419784cb0695))) (q (q (w 0x112a1a5c4951256 0x2a32561c42b07e6 0x1afc2a580130696 0xd3c4fa434b8d96) (w 0x27243e54ac588fe 0x1b0425684fb09f2 0x102c19847cb87e2 0x26642134ac7881a)) (q (w 0x15b24ccc3cf0816 0x195c35982930a7a 0x27c2564c0d301be 0x109c08381410996) (w 0x152c4cc8ac914f6 0x12541f886cb0d7e 0x1aec24a8ac50f96 0xd2c54680130d82))))))) (q (q (q (q (q (q (w 0xd2e36586bf0a96 0x26ba3e5c295061d 0x24aa1a5c6cb0696 0x29744408439141a) (w 0x18cc4e482230d6e 0x10a41cb839f09fe 0x24aa319c013092a 0x27c624a89f707ba)) (q (w 0x1e9e1eb837b0f4d 0x10a431989d713e1 0x126c49546338026 0x18cc4d949f1865a) (w 0x26ce2a586be8c67 0x24aa319c6cb0c66 0x19e421c8a290932 0x10a422786bb02a2))) (q (q (w 0x4c31986c9073a 0x1b241ce842913ae 0x15ba4ebc6c10c66 0x275c5384a7b8a7a) (w 0x1b0436586330d92 0x74427d434b8696 0x131c24a859d0c67 0x29c6452859c93af)) (q (w 0x275c5464ac9899e 0x26ce36589b30026 0x26ba4ebc2950ae1 0x26be1a586cb1366) (w 0x20dc21f8a11124d 0xd2c4d789278852 0xd2e36080130d76 0x26be2728a930d95)))) (q (q (q (w 0x1b1a4d9c4951589 0x521a5c34b135e 0x17fa4d7c3e301b2 0xd8c4bd4a8d8792) (w 0x1076267841c92f7 0x2a4e36786b50d8e 0x2b2e16380bd047d 0x16462c88acd8586)) (q (w 0x15cc2bd85791525 0x1b0435d89270d96 0x15cc36785790d8e 0xd2e00986cb0696) (w 0x249e19683551255 0x1f8a549c39712d1 0xbc42ce4acf85ca 0x21ca569c4cf15a3))) (q (q (w 0x9aa439c4e909be 0x14bc35b4ad588fa 0x2b562b48ad495af 0x1b1256cc39709fd) (w 0xd8c35f854f156a 0x1ea44bf83cf0662 0x2b1256dc6bb06b2 0x27b456ec6bb08ba)) (q (w 0x18224f6c34b15b6 0x1b141dbc499076e 0x12f256dc6bf0a9e 0xf042108887037a) (w 0x2b7e2b8825f0a46 0x2b7a570c3c10a45 0x1b1422e84810332 0x1afc2a9854f0d66))))) (q (q (q (q (w 0xd2c00989ed15b6 0x1aec4bf8a0093db 0x2b8e0b3852e95b7 0x195a572c2d114b9) (w 0xa4414986b71396 0xd4c45549cb8ada 0x29061cb8a4095cf 0x19e417681630d6d)) (q (w 0x12542c74ae985e2 0x14a61f885288b1f 0x220435a82350f85 0x59c52e82cb05a2) (w 0xa4c14886570d6e 0x2206367834b0026 0x25bc10f89c915ad 0x1b24440856d0a66))) (q (q (w 0x1acc1a586bb0a52 0x153c362858f0aa6 0x4c36083f10d7e 0x22061f8858e8a53) (w 0x1b1429485311396 0x1afc2a9854f0d66 0xfc41a586c10026 0x266407184108a53)) (q (w 0x109c08d8ad5110e 0x8dc229896706be 0x1afc360851f0a36 0x6424ccc56306b2) (w 0x1e844b383350bea 0x17d60718a4e8323 0x1adc3d0c2eb12d5 0x26641e784110a5a)))) (q (q (q (w 0x1acc1f8856906b2 0x1afc2a786c50aa6 0x14a421484330cf2 0x1b041ce80130696) (w 0x147a2b4c9ed0d8e 0x4c1a5856d131a 0x45c1b3842692cf 0x1044072832b0012)) (q (w 0x19408d8130931b 0x3b40788331110e 0x6644c6840d01c2 0x2b1428a826904ce) (w 0x1aec4b385330ace 0x153c36285530d66 0x10a421986790d7e 0x4c1a589ed0a52))) (q (q (w 0x195a4ccc5690d82 0xfc4149829113f6 0x4c35f85530d66 0x2b124e4c6c1073a) (w 0x26644e4856d0a26 0x1afc2a786c50d76 0x15a62b480130696 0x3c40e881d30271)) (q (w 0x6644c6896f01da 0x159c28a826904ce 0x154c35989670a66 0x15a43648495158a) (w 0x19e435f854f0d8a 0x27b429484290866 0x1aec009834b0d82 0x144c50340ed8d9e)))))) (q (q (q (q (q (w 0x2b1457380ed079e 0x1b142b486c9092a 0x1afc2a9854f0d66 0x4c1a586bb0d9e) (w 0x15a6522893e81db 0x10a407689678a62 0x3b61a580130a52 0xfec29289cf0cad)) (q (w 0x1b24260858f0b0e 0x296435b4529892a 0x41c14982910cae 0xb428a84848b0f) (w 0x161c2b7826b04ce 0x46c08b88870332 0x6441af8429084e 0x14a4219842f0cf2))) (q (q (w 0xd2c28186b90d86 0x1254364839d1586 0x27e20c8c6c50026 0xa4432b86b707f6) (w 0x46c52f45878526 0x31c07582688b1f 0xb2c2c78137026a 0x15bc29285170b12)) (q (w 0x10a4219867900ca 0xef419883c10a52 0x13042c386bb0932 0x64424a86c9073a) (w 0x31e362834b0026 0x4a0c8c2350589 0xe742b885298b0e 0x153c2a986b3018e)))) (q (q (q (w 0x1b1c36780130d7e 0x290429445878b4e 0x31c2c386c90ae2 0x1afc2a9854f0d66) (w 0x1b1c2d380130d9e 0x126441b8568818f 0x1afc2a786c50a53 0x3b406385310ad6)) (q (w 0x4c1a586bb13da 0x15d451d40c78d82 0x2ad453b40ed8d8e 0x25fc4ca83b506c6) (w 0x29e428d45878f52 0x163e362845f0676 0x21cc2c38a370d8d 0xfc4063801306b2))) (q (q (w 0x27722c3c6bf0696 0x29e41f887a9081a 0x1b1419d83f1018e 0xd2c009858715ba) (w 0x2b0c05545878d7e 0x1b3c2c380ec8157 0x133c49f40ed818e 0x2b6c508844b0852)) (q (w 0x3b400983f10d82 0x135427c45878696 0x112c1cb839d0d92 0x3b41f886c11102) (w 0x10a42b447a98026 0x3b429887a90ad3 0x1afc2c780130696 0xfc407685310b0e))))) (q (q (q (q (w 0x31c009834b0d76 0x161e06385ac81db 0x163e199833b0fa9 0x1204017833f15bd) (w 0x1b1c3d9845d13ea 0x13a427288730d8a 0x4c2c3833f8d76 0x17e22c3c0ed0696)) (q (w 0x176c191860307ee 0x1ae436184a50b1e 0x111c19145db8a06 0xc8e281858f0bb6) (w 0x111e1ce815d089d 0x14940a48a870b19 0x1adc14a856f089e 0x195c30084470986))) (q (q (w 0x27841fb83f307f6 0xe741db86c50676 0xcfc36786b90d86 0x12ea261c6c70d7e) (w 0x26544bf83630376 0xf34055458d8936 0xe7426186c50676 0x1afc2c686c9076e)) (q (w 0x140c34c86b90d86 0x1ad42ba86c7067e 0x26a055c6cf0aee 0x111c35b43b780c6) (w 0x27841fd865713ae 0x31c2c380ab0d7e 0x4c1a580ed0d82 0x14540e882c2879b)))) (q (q (q (w 0x132c0dd84b709f6 0x1b1c1e686c90ad6 0x1b3c2bb86b50aea 0x31c07685870156) (w 0xf36009834b0d82 0x10bc215833f0645 0x15d436383cd0d7e 0x3b42c380ab0d9e)) (q (w 0xd2c00986c1018e 0xb2c57482fc8157 0x58c22740c784de 0x31c2cd843f0cf2) (w 0xfec32b82950d6e 0x1b041ce86bf0896 0xd2c07685310ade 0x1662063c0130156))) (q (q (w 0xcfe574832389aa 0x20dc19884d3127d 0x117c28d83cd877a 0x126c19f844f07a2) (w 0x1aec06386c9092a 0x2ac298856b0d82 0x15a4009834b01da 0x4c1a580ab0a62)) (q (w 0x2ae16f83088027 0x1722063c23513b1 0x2b1a076c4590bee 0x12540cf433f89a6) (w 0xf4629b83308697 0x13f2223c4cf0b31 0x117e265844b8442 0xba261c3fb1469))))))))) (q (q (q (q (q (q (q (q (w 0xcc22b4c5710526 0x2a641984587952e 0x15e4515458d906e 0x50c0858a468b1f) (w 0x17e629388408bb7 0xb0a300c20d0b9d 0x90c0bf460385c6 0x1a66148830a82ff)) (q (w 0x146a361c121133d 0xef428d46c78a66 0x123c49e83308f53 0x76418647d5898e) (w 0xb22420c21f09fa 0x12542b448738472 0x221e11285109103 0x24f619784d31549))) (q (q (w 0x16b24bfc06b0b85 0x894133498d8fc2 0x4e00986bc932b 0x16742cd84d307a1) (w 0xf4635d849b05da 0x266626a821f09f9 0xcc24cfc2ed0611 0xbb41bd859907ba)) (q (w 0x1aec1aa84f507a2 0x272610f84fa87a3 0x272e2cb87a70ad5 0x16624e4c4d51391) (w 0x274c00949cf83aa 0x1b3c4ea801293a7 0x26641e889c893ab 0x1adc2e086c087a3)))) (q (q (q (w 0x274c36489d507a2 0x286436643d18026 0x2732009c01307a2 0xf6429e43d1874e) (w 0x11da4e4c56d1333 0xe9c22749d388a6 0xac05d800e93ab 0x1b8c27286d88177)) (q (w 0x27860df82c693bb 0x16b24f6c1ad03dd 0x10cc29749f98fca 0x27ee14586e88a5f) (w 0x12f2503c1c10591 0x6b40fe4a1188ba 0x28d61fd84509433 0x1b8a51dc5770da1))) (q (q (w 0x23640fe4a418aea 0x293e03e8142948b 0x82417f4a5f8db2 0x43c08885cc94ef) (w 0xa1416c82fc94f3 0x2a5e10285c8950f 0x2a0a54cc2050305 0x26a436c4aa58a92)) (q (w 0x2b0e08e82c6956b 0x2b561ec83cf0a35 0x2a7a56bc08103fd 0x86c0fe4adb892a) (w 0x2b7e0e082c695bb 0x2b52573c2071461 0x8540fe4ae988ba 0x7fc0e4820095d7))))) (q (q (q (q (w 0x2bbe10d81fe95db 0x104e209832d0829 0xb1220ac21d1495 0x4540994af18472) (w 0x2c409c4af385d2 0xd6419840b1826a 0x2bd622e8ae9158a 0x1b5c41487ef15c1)) (q (w 0xb1c05e82c295ef 0x2bee0e884fc95f3 0x15cc37b82350edd 0x6bc2544afd8aee) (w 0x2c060c281f095ff 0x1212581c48708ed 0x8544494b0591be 0x2c261ba83ae960f))) (q (q (w 0x148a585c0b9001d 0x83c5184b0d8476 0x2c460ca826a961f 0x22fe16582d1117d) (w 0x13ea589c18504b9 0x66c2424b15839e 0x1bdc0d7876a962f 0x2c6e1ac84829633)) (q (w 0xc0258ec43f0d09 0x82c31b4b1f9062 0x2c8e1048a209643 0x119618c8465118d) (w 0x2aa592c18d08f1 0x115423b4b27843e 0x2cae0d782b09653 0x2cb601380290909)))) (q (q (q (w 0x7ba597c18503e5 0x158c2cb4b318412 0x2cd64a386869667 0xac44cac1851329) (w 0xb6c4b04b3783da 0x234e06a88d29673 0x167259dc271118d 0x6144944b3d89b2)) (q (w 0x2cfe22a850c9253 0x13e24bec53112f9 0x105c2cd4b418936 0x8ec21084bd0572) (w 0x14c428e851b017e 0x12dc1bc84bc9687 0x2d162d889b886f3 0x2d1e03e806f0c7d))) (q (q (w 0xe3a5a4c359093d 0x1f40a24b4b8b7a 0x37c2a983ea969b 0x1c3c0ad8638969f) (w 0x130e2a984c296a3 0x8ec5a9c4210fb5 0x2d5628e851b017e 0x2d5e379810d0d09)) (q (w 0x2d6637f810d0d21 0x2d6e3aa89a70d09 0x2d763728b4b0db9 0x132c25b4b5f8db2) (w 0x12dc0ec82c696c3 0x27962bb89e496c7 0x1c625b2c07d0e15 0x29d25b3c64d042e)))))) (q (q (q (q (q (w 0x29d60fe81fb009a 0x6cc5b4c2c715f2 0x16641ee853a96d7 0x29d25b7c59d16db) (w 0x38c1364b71842a 0x251429f4b738326 0x47c53a49458a3a 0x2dde1cf844e96eb)) (q (w 0x12125bcc3510681 0xcec3864b7b88ba 0x11742404b7d8e26 0x133c5b6841c96ff) (w 0xccc2424b6d85ce 0x2e0e1738acc9703 0x2c1a489c9130a75 0x133c25b4b8589aa))) (q (q (w 0xb1a5c4c1b7170f 0x14e25c5c1b31212 0xe9c3a745399226 0xe841c94913873e) (w 0x2e3e1cf89cc971b 0x1d425c8c4c709f5 0x13c1634915922a 0x2e5629885989727)) (q (w 0x12a25cbc1c10979 0x65c0ff4b9988a6 0xac0ff4b9b965a 0x99c5858b9d804a) (w 0x20dc2ce4b9f84d6 0x2e8e0e581cf1743 0x11845d2c1b716c1 0x2d242b74ba7846e)))) (q (q (q (w 0xcb45024ba98ada 0x28165d4853d07b2 0xec61d8832b0765 0x7ea1d9c32f075d) (w 0x7540fd4ba39746 0x14542304bab839e 0x2b0e1748ac2975b 0x11425d7c2e30611)) (q (w 0x16e43f64bb18b42 0x2ed62e083009767 0x7f25dbc49509f5 0x17042d64bb980d2) (w 0x2ef624d88369777 0x28824c2c5c11309 0x59c4a54a218b82 0x2f061d58330977f))) (q (q (w 0x2f0e1ac834f0f65 0x12641a8825f0ae1 0x2f1e14880aa978b 0x21a43b985b90f35) (w 0x2504407870e90d3 0x6c4178859e901f 0x25060b38a208b3f 0x288638183ff0cb5)) (q (w 0x15c25e4c3550945 0xffc3334bcb8522 0xfec3b84bcd87f2 0x19925e7cbcd0ce6) (w 0x902204c7570812 0x1d8a5e8c517017e 0x1d125e7cbcf0812 0x27a5e9c66307f6))))) (q (q (q (q (w 0xfec3364bd586b6 0xfec3b74bd78ed6 0x8444cf4bd98ce2 0x2f7602781fa97b7) (w 0x9ac13380b90481 0x2f86108830897bf 0xa3c5f1c2eb0615 0x1fc60e187f097cb)) (q (w 0x27f25eecbdd03fd 0x6fc5854be78296 0xc2a5f4c2c5058e 0x19ea5f5c29505c2) (w 0x4340a14bed821a 0x8ba5f8c67b17df 0x434159422f821a 0x1fa25fac2d517e7))) (q (q (w 0x58c17f47e989ce 0xcbc2084bf7859e 0x118e190846297f3 0x2d4205dc31f0175) (w 0x2f342044b518fd6 0x2f360b68bea8813 0x28c250bc535142d 0x16bc2fc4a318b6a)) (q (w 0x2fae0db8aea8bf3 0x1192543c5af150d 0x16f453041818302 0x2bfe2be8afe88cb) (w 0x276a453c5af114d 0xc7c1e649db87f6 0x2c3e2df8b0e879b 0x239a297c1630a5d)))) (q (q (q (w 0x16bc4ad48e78aa6 0x2ff62de8a7297f7 0x290a5ffc5b50b15 0x136c50a4a438b72) (w 0x300e2dc84509803 0x2c12602c5bb14a1 0xc0444b058a8e 0x139c57f4087810e)) (q (w 0x2b9e2da8ae68113 0x2fea57fc5bf1645 0x137c4964b238ae6 0x29ae2a28a6a925b) (w 0x290a5fdc5b31399 0x15d46004a4382ce 0x163e2a4858e9803 0x2b92603c5bf0f9d))) (q (q (w 0x170452e4ae58b82 0x30262de85ac94bb 0x2aa605c54b14f9 0x54434b4c0d8536) (w 0x64c5594c0f8ee6 0xc00281229567 0x2ffe16d8bfe8247 0xd02608c26f1151)) (q (w 0x263e3d9845d131e 0xc22609c37d075d 0x740c74c158536 0x1d541cf8650803b) (w 0x18bc1cf8684831f 0x30660e781fa982f 0x306e005800d1029 0x3076034818503fd))))))) (q (q (q (q (q (q (w 0x67a5fccbf9075d 0x1e1a60fc241000a 0x224a610c7550676 0x941354c23832a) (w 0x309e0ca8ba8984b 0x306c11b81b5001d 0x309e613826a9837 0x128a614c05314e9)) (q (w 0x2182615c48106a2 0xe843a34c2d8392 0x2de42424c2f8c86 0x1d84293876496f3) (w 0x21e648b88789863 0x166a48bc1b315f1 0x6dc0fd4c33887e 0x30de02682c6986b))) (q (q (w 0x2f1a61cc25f0585 0x22742084c3b843e 0x30fe05b82c4987b 0xc8a620c4d50b39) (w 0xb0a29cc4d50a72 0x30e40fc4c43839e 0x311610880aa9873 0x311e3ca85270f21)) (q (w 0x1f6a2ecc5d90be1 0x17322f8c321063a 0x11923edc10b0212 0x33c2e64c498866) (w 0x313616f830a9897 0x313e0ca8461096d 0xb222f2c3dd0bc9 0xb941634c518242)))) (q (q (q (w 0x2f960b68be498a7 0x6fc62ac11918a5 0x3166040820098af 0xb0262dc2350585) (w 0xac13442c1822a 0x1132015c2351362 0x106c2ce4c5d979e 0x6ec62d8b6c98bf)) (q (w 0x38c0804c6185be 0x319620d82c698c7 0x3092633c21d02e5 0xd4c2b84c25804e) (w 0x8d429e4c6986aa 0xb24026890898d7 0x31be0c9820098db 0xb0a638c21503f5))) (q (q (w 0x7445ee4c6d98da 0x31d605b82c898e7 0x2dba63bc23304d2 0x75425b4c7983aa) (w 0x229e1ff88a698f7 0x2f2a63ec19504cd 0xfe42264bcb9392 0x15b44cc857098ff)) (q (w 0x320e2b9850c9903 0xeba1f3c3e70289 0x321627d84ff09a6 0x321e3a5818d0db1) (w 0x774095809700cd 0x13540e384fd0b3a 0x2c18e8327147a 0xcc42698ba080cf))))) (q (q (q (q (w 0x14c429b846100ce 0x13ac273877e80cf 0x9ac0718172812f 0x71e27381ee8257) (w 0xba644c4550111 0x87c1844c8b892a 0x7c2647c2ed191b 0x14c42b64c9180de)) (q (w 0x22be2bd88ae9927 0x23ea64ac3a90661 0xc8a64bc551031a 0x87c64784fb0aca) (w 0x240a64cc4d505da 0x1d8433286db0a9a 0x32762b284fa9937 0x327e2bd85790df9))) (q (q (w 0x1992650c5510f05 0x962651c0df01a2 0x113a652c22d0a9a 0x153447d4ca78b72) (w 0x196c06986f491f7 0x196406986da9953 0x55c3214ca39946 0x16e42d6415382a6)) (q (w 0x1ba40c687849957 0x1ad64bb86b4995b 0xcec657c07d0729 0x37c12d4cb189d6) (w 0x32d60868be69967 0x2e1a487c90f0585 0x6ec62d4b878376 0x32e60c688d2996f)))) (q (q (q (w 0x11da65dc14f05f9 0x32fe30a8cbd88b2 0x330613c815505f9 0xac4159804702f9) (w 0x330e03e874682fb 0x3316276807d03e1 0x2d32663c0df0ead 0x1bc0a24cc981be)) (q (w 0x333627687469997 0x333e3b28c330d0d 0x33462a685530ec1 0x24e1ab80930075) (w 0x1e7e48f879f0e2d 0x247e27684e70e99 0xc32669c4c10111 0x97c0fd4cd5842e))) (q (q (w 0x282266cc2c319af 0x336e190831f0652 0xc3266ec2350a3d 0x13a41c94cdf843a) (w 0x328c0a04ce18676 0x33960ca8baa99c7 0x1142673c4290269 0x22a43434ce9979e)) (q (w 0x33b60e08ac299d7 0xbf2076c57b01d9 0x2da2677c285059a 0x18043104cf183b2) (w 0x1004124849119e7 0x33d617e85610aba 0x33de3b0889710fd 0x33e6217842b0bfd)))))) (q (q (q (q (q (w 0x10ac1238cf308d5 0x2682123c44f0b12 0x140c5ef446b880a 0x268626d85ac8b13) (w 0x30aa679c4e70b59 0x5c0bd4cfb832a 0x5f200bc1ed03de 0x9d42e74cfd845a)) (q (w 0x15d44d0427584fe 0x31b60df8c6c99ff 0x5e2e485e1002d 0x1d6a680c39d0e89) (w 0x340e2a88cd108ba 0x1f842a0845d0ec1 0x38c07f4d058ec6 0x270400e84769a0f))) (q (q (w 0x5f62f4817c803b 0x178400ec4890039 0x7f22f0c2850b92 0x122467a45e98386) (w 0x178610682090bc2 0x2d120bec5d702f9 0x2cb45bc45d789b6 0x2d162e68cf89383)) (q (w 0xbf267ac4330d0d 0x169c2c545578aae 0x222c2d645578aae 0x342e08885c29a13) (w 0x15b2686c2031461 0x23443b04d0f892a 0x1d8c418896091a3 0x3446386815d05a2)))) (q (q (q (w 0x344e16885b505f9 0x34262da85771a11 0x1a1a68ac1b70eb9 0x73c5db4d17821a) (w 0x1d7c10a875f1a33 0x1d5c68885d71a37 0x22ca68ec4a50be6 0x6b468d8d1f8b56)) (q (w 0x114c2f98d1d0fce 0x345425285770a3a 0x28ac3ad4d1d8dea 0x346a515c5b50aee) (w 0x15dc6888a2b1342 0x34543ab870d0b6a 0x2a1468d4a2b8dea 0x28ac3f385510eb6))) (q (q (w 0x15dc36d8d1d0a4a 0x345438682d10b6a 0x1b6c0d688d10dea 0x1bd438682d10aee) (w 0x16d40d5875691a3 0xd8c25d4a2b85a2 0x16d44dc4a858992 0x12fc4678b549a23)) (q (w 0x15dc684886108ba 0x1d7438682d10b6a 0x12dc29288ea9a13 0x1b6c6848d0316aa) (w 0x1c3416885b50aee 0x17ac67e48eb8eba 0x6c06b80470b96 0x95c48282b10566))))) (q (q (q (q (w 0x15dc3528723045a 0x137c3a245eb85a2 0x33442f5870c99fb 0x5f22f5c6db0ec2) (w 0xb442bb86a50eb2 0x1c342f5827704e2 0x23ac36d8761045a 0x13943a2417d83be)) (q (w 0x1d6c2a88d108bd7 0x23ae2f5870d0db6 0x286a684c159161d 0x41c2134d1589ae) (w 0x144c68a87bf0282 0x10a42998ac7158a 0x125452e8d0f0ae2 0x1d1268ac15d0e4a))) (q (q (w 0x15bc1f88d1b9696 0x1d7c26088cf02ba 0x1d5c68882531a2a 0x9bc16885b50aee) (w 0x28ac41882790cca 0x1c3436d85eb11d6 0x344438648cf82fa 0x233c2f586db19a2)) (q (w 0x5f637a88d102fa 0x7f2467cb8f0d0d 0x279451881ad0406 0x23ae13d8d1291a3) (w 0x50c15a80691431 0x344603481fe9433 0x292a68ac7f70cc9 0x5bc5254d1d82da)))) (q (q (q (w 0x348e03886411a43 0x84468e86650fee 0x1bd436d810d0d0e 0x25c43204d2582fa) (w 0x1d146928a19042e 0x1bd40be85770eae 0x84469181429433 0x5f43ab87451a4a)) (q (w 0x286437a82d50d0e 0x348e5f986869433 0xc2468e826f1935 0x1bd436d8761045a) (w 0x34761088d1c9937 0x3496034818503f1 0x55c3438d1d0cc9 0x5f43ab8d2782a2))) (q (q (w 0xf443ab417d9432 0x28665e7855e87a3 0x1d5a1e8c5b107a1 0x80c17f8d2982ba) (w 0x1a0a695c2d10b6a 0x36c2e14d2d830a 0x1a42e481451a5f 0x69c138810f0222)) (q (w 0x28c40d582b311a2 0x234616885b50aee 0xeac5638a490661 0x2342698c9690752) (w 0x1b6c35287590e46 0x1c3437a817d044a 0x23463868d290eae 0x1fda699c57717e9)))))))) (q (q (q (q (q (q (q (w 0x16b269ac74500e2 0x85c6904d378fce 0x348469a86409a43 0x1a1c68e86650db6) (w 0x1bd40be82251a66 0x2e3a0bec75711a2 0xcfc3af48d18b66 0x83c298856f172a)) (q (w 0xbf417f826f1062 0x1d7219fc70d0e4a 0x2ac40d84b8f8bd6 0x2442690c4d50b3a) (w 0x34e61018d358b82 0x2e542cd8381158d 0x9bc41885310ade 0x1c941018d390602))) (q (q (w 0x1c342e0817d0eca 0x5f417887649a73 0x1c342e0833e9a77 0xa844b88744867f) (w 0x1d8c60c81850d06 0x1bd42cd859d0a62 0x10fc0be87650db6 0x1c340be8765067e)) (q (w 0x5ac3208d391a76 0xd5c27f42a18eae 0x34e43ab433f86b6 0x4d40588a749a73) (w 0x167439281cf03b6 0x34ec21f817d0eca 0x5f43b282a11a72 0xa862e082fe8163)))) (q (q (q (w 0x253c3b24d3b8eae 0x20c40d5494f82fa 0x5f43b28d3d8a62 0x16fc37a8687059e) (w 0x113a69fc7570e1a 0x253c21485bf1a02 0x14c446b494f9a7e 0x34fe55888369a03)) (q (w 0x1d5c2e08d3d0b35 0x105c28f4d3d8e1a 0x1a1c1678d3d1a83 0x1d5c2e08d010e1a) (w 0x34063868687059e 0x13f269ec0270341 0x2b1c26388ff06f6 0x217c24a856f0be6))) (q (q (w 0x9bc4188c930a62 0x5f43b282fd0e4a 0x170437a8687059e 0x1d7a6a1c70d0eae) (w 0x1c343ab8d43129e 0x2c46808d390162 0x2c60be87650dea 0x1d5c4a7c5c111b9)) (q (w 0x116c3b14d018e1a 0x199436d85250a62 0x1d946808c330eae 0x1c34332827902fa) (w 0xaa42d6445b8db6 0x116e058845a9867 0x34060d6818503f5 0x199422d8cb50d0d))))) (q (q (q (q (w 0x2c636d86f50162 0x116e1018d3b0e19 0x1d72249c3cb0925 0x120443384db15a6) (w 0x114c0c284710eb6 0xadc021814288e3 0x35c06d81810222 0x3344286847104ba)) (q (w 0x10e3b0822d0af6 0x60632083f10a55 0x9dc2cd85250085 0x1d9436d83011062) (w 0x170416682cb0406 0x17042d6870d0eae 0x1d842bd8cd10eae 0x16b2021c70d0db6))) (q (q (w 0x1d842bd847199a2 0x10e021845a8903 0x33f41788d210ebd 0x1d6a22dc7650e4a) (w 0x5f422d4d3989c6 0x232641888c888b7 0x12046a1c5c10ead 0x120637a86db0e1a)) (q (w 0x5f437a804308b6 0x15ec15940438162 0x8b42bd8bf29a8b 0xb3c36d87611a8f) (w 0xb3c5f94d498e1a 0x1c34021868717e7 0x2c43b0822d0af6 0x1c32021c6f50db6)))) (q (q (q (w 0x1c326a5c5a511b2 0x116c69148d791ae 0x89437a85a91a96 0xbc42cd445b8086) (w 0x1d9424088d70a62 0x235a22dc17d08b6 0x116c3438d4912ce 0x350c37a817d0eca)) (q (w 0x76c09b445b8e1a 0x2c3405e80b30903 0x166c2ce851517a2 0xb2c1678687047a) (w 0x1d9437a804308b6 0x1d82021c70d02fa 0x1bd4112822d0162 0x11343ab40b18db6))) (q (q (w 0x10a4298856f07e2 0x116c6a2876088b7 0x1c3417e826f1062 0x10fc3438d43021a) (w 0x10fc343445b8e1a 0x10c386845b059e 0x5f43b286f50162 0x4ca021c70d1a52)) (q (w 0x15f43ae40b18186 0x235e298859a88b7 0x28625fbcbf70d0d 0x3474184826f120e) (w 0x1f9c0be876505de 0x10c3ab87630b72 0x50c4bf8842920f 0x100406b80db0862)))))) (q (q (q (q (q (w 0x300c0a08ca7080a 0xa6c0b88641074e 0x1b6c35287590e46 0x1d7c08687630eae) (w 0x241c343859d09aa 0x5f43b287571a4e 0x10c184830d0dea 0x16e42148c5c81b7)) (q (w 0x284a202c7630eae 0x1d7a421c42909aa 0x5c4320884313aa 0x241e2bd87609087) (w 0x36c4bfc2ed0ec9 0x36e0be80430422 0xc324eac9d50c81 0x349c20282ed1086))) (q (q (w 0x10c06d82110852 0x1d5c2dc817d0eca 0x5f44bf40db8ec6 0x326c34344058086) (w 0x235c14a8ce3021a 0x84469384050612 0x1d9406d87570dea 0x2752421c04302fa)) (q (w 0x1d7c2de8429042e 0x25fe3ab8d271932 0x328c21f89730d0d 0x25fc2028309052a) (w 0x36c37a87571a4e 0x5f43b288430086 0x1d842678b948087 0x36e2be857b0eba)))) (q (q (q (w 0x15440bec4eb0b59 0x210e1048a30880b 0xac24bfc4ed0e89 0x34343b249d584aa) (w 0xb442da89fe9427 0x15c41ec896e8b6b 0x1c943af88671a1e 0x25fc35f4a198eb6)) (q (w 0x11ec1a4846698bb 0x12fc044434988ee 0x326e24c857088cf 0x13f444e83810661) (w 0x93e12781449a1b 0x34da691c04318b9 0x1d943ab85b30aee 0x1bd2693cd230dea))) (q (q (w 0x34de3b285b31372 0x1d942bb89d503e5 0x350e03e874493ab 0x1bd402186bf13aa) (w 0x342a4eac6db1a6e 0x172415b8d0b821e 0x7cc0c58255030e 0x1afc35287590e46)) (q (w 0x350c16986db0aee 0x10c35f8d3713aa 0x26e20c3c6f50eca 0x1bd43b287570b66) (w 0xcc424c802e84ab 0xb4e5aa853306f2 0x9542a88d030eb6 0x61c0d681af0eba))))) (q (q (q (q (w 0x1afc36d86f50e4a 0x26e20c3c7570086 0x348c693818719a2 0x1d9436d87570b66) (w 0xb546a341878dea 0xde62bb82b484ab 0x320a06bc0d71a5d 0x17040d549d588a6)) (q (w 0x1c343ab88311907 0x349e1128b2a9a07 0x2d0c42f8d2f8eba 0x121c23b84531a6f) (w 0x13ac0c685310ada 0x10126a2c6db0aa2 0x352636d87570b82 0x131c5c8849b1401))) (q (q (w 0x1c9410182090ebe 0x2b1c2668a009a97 0x21243328d4d881a 0x352c17d826f04f2) (w 0x15f42bd875d0ec2 0x1bd43928d031a92 0x61c02186bf0db6 0x35263ab870d0b82)) (q (w 0xbea6a5cc830ead 0x14d43d44d4f83c2 0x1ea60c283510662 0x80c1048bb70ebd) (w 0x6bc25481ed097e 0x34dc229845d0eba 0x34de26983308953 0x2182254c4a90eb5)))) (q (q (q (w 0x6b4563875d099a 0xac442486651656 0x352c1378279049a 0x348c25486db0e4a) (w 0x10c35f81870eb6 0x124c288424d8dea 0x17dc31084570a1a 0x9dc13885c90b9e)) (q (w 0x115c6a7825688af 0x33441168b2b0562 0x1a943ac824d0ec2 0x10c35f86db0dea) (w 0x1d5c2e081870b02 0x11745a1424d8aaa 0x15ec3ae876108af 0x1d6c681824d0afa))) (q (q (w 0x1c340c386f51a92 0x124e69185ac849b 0x1d5c38687e70b82 0x17de4bf85ac8953) (w 0xd42310c18d0d05 0x18843ad845d1a5a 0x167429a84cd0662 0x1d743b0843f0b36)) (q (w 0x12a42be857b0546 0x1afc36d87250ec6 0x1a1c16581870086 0x1c3437a824d059e) (w 0x1a0e4a086648953 0x17da4a0c43f11ad 0x1d5c2e0894119a2 0x340e16786870596))))))) (q (q (q (q (q (q (w 0x15ec66785310ec1 0xb2c16784a91a06 0x1b6c37a870d049a 0x61c2c080430d7e) (w 0x12a64ae890c849b 0x1d8c2dc87e70925 0x285c64a44938eae 0x131c27e8ab1199f)) (q (w 0x17ec30f84909a07 0x15742b084590802 0x2e42200c5b908ee 0x121c244875f043e) (w 0x1d8c2c084008923 0x8aa113c227031a 0x1c8c0f9807500f2 0x1d8c13f86a50eb2))) (q (q (w 0x12441558227031a 0x16a42be857b0eba 0x61c3ab824d0fce 0x1d8c37a80430d7e) (w 0x1f9c12b42278db6 0x10c35f86db031a 0x32fa113c493044e 0x634352875904ea)) (q (w 0x1afc36d8491044e 0x1d8c12681870086 0x15f43ae85a90fce 0x89e37a84930af6) (w 0x1d1213fcd430d7d 0xd7c3af82ab92ca 0x7cc0d68a1111ea 0x1d7422e85a90eae)))) (q (q (q (w 0x10062bd87610afa 0x1d6c13f81870d7e 0x10c24986f5044e 0x1d6c22e897b0f52) (w 0x15ec3ae8761044e 0x1bd439284930afa 0x133c2f94227830e 0xbb41128b9510be)) (q (w 0x11b46a2826f04ae 0x17ee36d8551031a 0x12f4155c35f0555 0x97409f875d035a) (w 0x8b44578b2b0562 0x6342fd876108c2 0x1d7c36d846d0aa2 0x119c5ca45fb9932))) (q (q (w 0x217c233c45305da 0x115c697461f8eba 0x10c35f86f5030e 0x17ec3ad84570c3e) (w 0x1afc0c38757049a 0x11c411386f50086 0x10c35f84e10db6 0x89c64c875f0b7a)) (q (w 0x11c63ab824d030e 0x17ee03c80750b95 0x11c406dc2ed01b5 0x9340c386f5044e) (w 0x12942488cbc844f 0x32ac3b144718a06 0x187e05f823a8923 0x259642f87a98a36))))) (q (q (q (q (w 0x124464c8c090ebd 0x1afc36d855109d6 0x9343ab81870086 0xcc429a859a8923) (w 0x119c4b24cab906e 0x1bd422b85310eba 0x9340c380430d7e 0x119e248875b0926)) (q (w 0x10c35f897f1811 0x61c2498c990ebe 0x3342248c757049a 0x119e36d849108ce) (w 0x95c13a861508e1 0x1b6c3528759031a 0x32aa12bc7610eba 0x9fc200818506a2))) (q (q (w 0x95c3ad845d12f6 0x61c02186bf0e4a 0x169c2d482cb049a 0x15f43ae82270546) (w 0x1bd4233857b0ec2 0x10c06d87628087 0x61c37a824d08ce 0x36e26384fc8087)) (q (w 0x89e3b28a2b0de9 0x2eea126cbbb0ead 0x11745bc42578aee 0x654588875d01c6) (w 0x10c3a2888b09ca 0xa8e2ab85ac84eb 0x109c02b805110f5 0x2c2c5bc811b0a32)))) (q (q (q (w 0x6545888c7d01c6 0x10cc34382570fc2 0x1c9413a82a30852 0x1bd416885770b82) (w 0x1d8c145866504de 0x9d63ab815d0086 0x1d743af84cb10c1 0x7c40d681af0412)) (q (w 0x9ac11281850562 0x1f840a280cb04d2 0x31743a2807d04ae 0x1d5c0ae82750d7e) (w 0x1bd43b282d10aee 0x9d6021822704de 0x2de2151c54104ad 0x31f4071822513aa))) (q (q (w 0x10c44581951622 0x31743b187610a82 0x1d8c37a87570546 0x199413a8c310ec2) (w 0x1d8c113826f0516 0x117440042758eca 0x13a427288670eba 0x31743a2888b09be)) (q (w 0xaaa151c04304ea 0x6dc0fe84bb00d2 0x100626584fc8557 0xd8c233c1b70975) (w 0x15c429984f50662 0x2aec63487250ade 0x89c1378401072e 0x1d942e08a310406)))))) (q (q (q (q (q (w 0x9d437a875702ba 0x15bc299896c88e3 0x124456a896c8923 0x1c9427e84ff0936) (w 0x29e412187b48923 0xe4c19b8cf90b9e 0xea4320807100da 0xfc42b785330662)) (q (w 0x1d64391844f08a2 0xe5c0d387250d4a 0x11b42f9849118d2 0x80c23884ef1432) (w 0x170415187451462 0x1bd43ab815d0eca 0x1b613a822704de 0x90e2998ad50add))) (q (q (w 0x1d6412384bf0555 0x140c2aa85770d4a 0x9d45188203044e 0x5743b285c105a2) (w 0x1b43af839d0dea 0x91a19bc7450eae 0xe7419b875d0982 0x89c518806d0ebe)) (q (w 0x170435287590e8a 0x1bd43b282d10aee 0x57428182750aaa 0x34ac3b2406d8eae) (w 0x75425d42278dea 0xb4453b42478392 0x57451843378b82 0x124655d856e88e3)))) (q (q (q (w 0x13f427f84d71581 0x13d61d48bc08927 0x17cc12188018926 0x1d7a121ca1908da) (w 0x17044ff496594ee 0x1bd43b282d112db 0x12424bfc75702ba 0x19041d483310a66)) (q (w 0x25fc63482ff040e 0x1afc3928401072e 0xb4413a815d00da 0x1bd43ab85c10eca) (w 0x9bc1214401844e 0x6bc46687fd0c82 0x1c9427784010eba 0x1afc3a2807d0546))) (q (q (w 0x1d5c3b2827500da 0x1afc4b282270dea 0x1d5c2e0815d00da 0x1b637a876505a2) (w 0x1d94168896d0ead 0x2b40bf42278dea 0x1bd20bfc2b50562 0x222c55242439426)) (q (w 0xbf41378a1908da 0xb443ab85c10486 0x1d8413a86f50eca 0x34ea151c4ef00da) (w 0x100637a876505a2 0x654248cbdd173d 0x33f4552875b0ffb 0x80c02186f50e4a))))) (q (q (q (q (w 0x1d5c2e082270802 0x1d7c35f806d0ec2 0x90c38642a38546 0x28642758aa48487) (w 0x1d5c2e08243044e 0x1b43b082750dea 0x170453b870d0546 0x1bd43b282d10eae)) (q (w 0x1c340ae870d0546 0x308c5d1406d8eae 0x1c9426a82151562 0x150412642278086) (w 0x89c3af42438ec2 0x9d62e088e0844f 0x2e82151c26f0eae 0x89c03644019562))) (q (q (w 0x167c47b8686844f 0x135427d8ab10aca 0x1bd4392826f042a 0x10d42c649658b82) (w 0x25fe537826892db 0x20243438ba7021a 0x2e7c5d0819305e2 0x8543fe87f11562)) (q (w 0x10c37a8725098e 0x225c2d649d592ca 0x28ae10a875e9427 0x212428d889d0799) (w 0x13544f443cd8a62 0x2f7c22a818508ee 0x17cc1e68761112e 0x10c3fe875b09c6)))) (q (q (q (w 0x2754515875d0e4a 0x1d5c113875f12ca 0xaaa113c06d0e1a 0xaae1518757099e) (w 0x20224b2c5410ec1 0x9b45b989d581c2 0xa740e585990a2a 0x7ec60c8c2b08c6)) (q (w 0x27a6021819517ba 0x15f44c6c5c11319 0x27a2560c4db0dea 0xaac3ae8ac10546) (w 0x13bc03687570e1a 0x72151c6bf044e 0xa142ea80ed0bc6 0x1d645dd83010512))) (q (q (w 0x10c12586f50d4a 0x180200ec4a50b82 0x178422c861519de 0x1f8400e898d0af6) (w 0x1bd435287590eb6 0x1d8c02185c10496 0x15ec126401d894a 0x33ec22e8d050ec2)) (q (w 0x1d5c37a8cfd003a 0x160427780430d7e 0x3b65608756803b 0x14aa126ca670eb9) (w 0x84c32083010ab2 0x1c943fe8203049a 0x136c3b185c10dea 0x1d7407680430eba)))))))))) (q (q (q (q (w 0x1d5c38682a3003a 0x7635f822700da 0x6dc25d8419127d 0x23840fd40ed899e) (w 0x3b42308195049b 0x9bc26781b7096e 0x2eea151c0430b82 0x2d2464942ab99fa)) (q (w 0x15ec15544599092 0x1bd422c8761112e 0x6c2155c75b09de 0x212464988d706b2) (w 0x17860db81fc8ab3 0x2f7a155c2a30555 0xa8c155819501da 0x335a076c0430eae))) (q (q (w 0xa8e298885f0ff2 0xa8c155caa50ec1 0x136c137804311c2 0x1d6c2f986f50b82) (w 0x118c4e042a38eba 0x7ec60c81cb172a 0xa8c0ca827503fe 0x2a32151c04304de)) (q (w 0x173c228844d0746 0x142c2b8822907e2 0x121c245848d0a1a 0x6145d484770a4a) (w 0x1a943ac872317be 0x225c3b0804309de 0x1d8422a86f50eb6 0x13bc3ab875b08b2)))) (w 0xe8e26d86f50afa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(9,1425454),(10,8295777898883607280199393268129810),(11,18278953995426495997129024461418594338),(14,9150449853948745859104),(21,1094477526137757831),(23,1044962122311057582),(33,12483739734),(37,6494024117452704669832),(42,129207784136843),(51,344407132515145640045688213124936304541857),(54,138551351525462),(67,11678122127),(68,486447590205251631),(73,114908562792582),(75,128658296397871),(85,106115422945456),(88,66497856775238581778325651),(93,116009685147786),(96,63475173277808086433841299),(99,8966153550553824026798),(107,14351864157160289263626),(109,1139543212648169648),(118,5132066194894691615982501275115552),(145,102265051635847),(149,55617339958289979032076423),(158,307039356319737415769300418588),(169,9663946777),(189,10847144912192706764806),(190,576527830432407599),(191,2474736252199820223822533891538984),(192,8006535508465203986464),(193,1819509228529057826),(195,138550948839510),(199,1134986279256858705),(200,1094478076094898330),(210,102158585702496302587871302),(213,576514082979938360),(216,1139532215182966941),(227,481911551562170382),(275,7084387490049943060512),(277,2028404386284037923460473700827142),(279,563008781253206045),(280,11289920815357093109778),(289,8928773637357798342721),(291,15772238001),(294,52896777248792998891159584),(295,256735417947389966),(298,563013179299782685),(299,4612217503663067242555),(314,797190464721059872),(319,11677646863),(336,436884902009765920),(337,344407132291902947399860300944107582791712),(341,8928800652907778850875),(352,6936818042713054355603),(361,5050921701201273946418165000290474),(392,80273610948675),(401,139104597450940),(411,37783101264002722010882080),(414,576527830231138359),(415,132504641470601),(416,13423403142),(417,15436669062),(418,8929066404872709161106),(420,7301964598591474088643648282755110),(421,9187564044322335940742),(424,127008761258150),(432,1486246156249423882),(435,128656552321162),(440,4501501008774590865485),(444,562982942729912346),(455,4722875442959758254112),(465,42041886256197913657383809864163835936),(472,16107839632),(473,117112015749264),(475,6493974576207536177288),(477,1522279351851835410),(481,133055135768722),(486,76473745663681218427158704),(488,4612194972466428485649),(499,535976189177888782),(512,9335137998562622144688),(514,576527829425381423),(516,10201538649),(521,16644776088),(522,106113610784913),(526,139103993299131),(538,132506923581645),(544,1643868843061608482),(547,139104597401788),(549,132506990542993),(555,9335174031210683621558),(557,128651115544635),(559,132506923434129),(560,16242229475),(561,16242262243),(562,508960090381475872),(563,129758144315567),(565,4722911471756173189152),(568,563003284097818672),(576,8744747586220979339412),(583,1139543212648243401),(584,7158165463547868733606),(585,9187564032779745771696),(595,846779545692643467),(596,1085497268072161446),(609,436896998114123801),(610,1639378441600868428),(634,1085484072456175761),(660,76473745668185918036304066),(661,508960090112655377),(662,53332220182593),(663,563003285641371677),(668,1139547061408899260),(683,316950433453568352311151394848),(684,76473745663655377353769117),(692,75264192600716640590872729),(703,15053101678128404447290),(707,9335174018564219273410),(708,837770698042949747),(710,9335174027360312295618),(711,70376462573671),(712,76473598085222827482857642),(713,136355885326525),(719,9335151509361906958493),(730,833234654902837280),(737,14351864145614343323654),(738,806209208176656406),(739,14499438098204019736582),(740,1747451634491129890),(741,14942159955973048975366),(742,15089733908562725388294),(743,1842027226665910306),(746,1769969632627982370),(747,563014832191529019),(748,1427696060947824674),(749,123615875086320927827533838),(750,14905527725538728034362),(751,846779546028261515),(752,129204428857486),(754,9039963059142195110027),(755,3350823),(756,1058442681200525451),(757,7449960534),(758,3186995),(760,15772180667),(761,15705358563),(762,1040432681274515591),(763,576527830432268335),(764,563016481593065532),(765,14942159963120948363279),(766,14942313105852063088706),(767,15052993570294320398402),(769,1139516821147631786),(771,19608425380136932850978873927885439042),(772,133606435250378),(774,1139516821147566234),(775,124804368777350),(776,80273610948643),(777,80273610948709),(779,1040455772226904199),(782,1035908187906162790),(783,116010960470195),(784,4464575972337149952047),(785,1089951383434608754),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,1053922586415644778),(793,132506990739645),(798,657604719695413264),(833,5608247094854921150512),(844,1121502422705299616),(858,56221470655545737980010554),(865,1094503914618151051),(867,1121529913046376658),(917,47832715468825),(974,783705507583754289),(975,8855301942176215605295),(976,106115221397657),(977,508960089509019718),(978,15435964527),(979,121510599205058),(980,9003105606937009897651),(981,1085497266327126161),(982,4722659247634904252433),(983,35667370426252419142180911),(984,102816283074587),(985,1094503917638443206),(986,562985691509047322),(987,576527830432489575),(988,4464621029226963206169),(989,6161744005855139651682),(990,15839617219),(991,119311240405195),(992,584374197285134641396436189324),(993,103366643826845),(994,1058448728514674830),(995,4058747597217511890986),(996,828762948495417479),(997,1121502421899804825),(998,103366643761179),(999,4722875425365424463904),(1000,8855139778499468304443),(1001,38690090871222505516490808),(1002,9335137998014409965762),(1003,828762948696744083),(1004,101167351095319),(1005,15089733908563463725062),(1006,15436030071),(1007,131956831281259),(1008,16644882551),(1009,129205234262170),(1010,136351656632407),(1011,16644489335),(1012,481917598943272974),(1013,9664208929),(1014,4722911471756710117408),(1015,8965991420966902775942),(1016,1062978716488294539),(1017,132506923163787),(1018,30238717452302),(1019,53330005139470),(1020,16980541611),(1021,4722929468561154310176),(1022,8523269561548874842287),(1023,1139543212648366288),(1024,9187564032778806100113),(1025,9187564043226314105007),(1026,1139547611231568050),(1027,1121530463808848073),(1028,80273610948694),(1029,106663165255814),(1030,105565599572026),(1031,16913006721),(1032,86322065752122),(1033,1134987379708313724),(1034,864771402066083904),(1035,80273610948704),(1036,837749804301860922),(1037,106115557163168),(1038,12953518240),(1039,130305081442464),(1040,139102986444960),(1041,1040432131049119914),(1042,138555109113975),(1043,105565331054656),(1044,819735405792378934),(1045,96768768458891),(1046,106115489980576),(1047,139101174358176),(1048,1116998272918667321),(1049,1135007169977966679),(1050,1040432131183337622),(1051,139103053611202),(1052,136351656386614),(1053,1116998272918749241),(1054,16643973216),(1055,1135013220848730158),(1056,132505111371936),(1057,4612194960923368480800),(1058,139101174366368),(1059,136351925067834),(1060,1139547611231617208),(1061,103366643761291),(1062,106115422945458),(1063,1139516821147631770),(1064,103366643826827),(1065,6899852479376994861102),(1066,1062978718233223343),(1067,1117025761380720704),(1068,1116998272918937664),(1069,133053792837696),(1070,1085473625686343855),(1071,1139547611231699122),(1072,1094504467595583658),(1073,9298280537558256320614),(1074,1139547611231748312),(1075,1121524407836917846),(1076,16913465473),(1077,16644964481),(1078,16644571265),(1079,136351656714294),(1080,869282697335013422),(1081,1094477525197996179),(1082,139104395731104),(1083,131956831969391),(1084,4685726898013906062843038862606392),(1085,1040432130981970062),(1086,1134992872366907451),(1087,576529479699947630),(1088,75264524642109967362801817),(1089,105564794118208),(1090,15503745190),(1091,6604483882421463040082),(1092,7084081197443707306006),(1093,15435948118),(1094,80273610948686),(1095,1053905541636317280),(1096,7563885732483294199948),(1097,1117025214578606256),(1098,131957099716711),(1099,16241320039),(1100,1035930179346415643),(1101,842274297670213779),(1102,132505715417264),(1103,131957100232815),(1104,129205569806490),(1105,128654538301536),(1106,15772238013),(1107,4612231017210057261081),(1108,562985691307573277),(1109,132506654998729),(1110,38690090871222504845148185),(1111,517946946456313882),(1112,842261651407437968),(1113,37783433377478385054007338),(1114,48384350666807),(1115,36876591452328370553446455),(1116,6604483882421530288226),(1117,797197610338566158),(1118,8929287077952156991569),(1119,6567734513308464062525),(1120,4058765613814977445902),(1121,12550815898),(1122,2028448957264014187361744988487686),(1123,247607957051741242705001398278),(1124,5030614519799075785219332650205270),(1125,6161744005855072501830),(1126,4058576456033222402062),(1127,386275982495389228777662054417),(1128,4612122911024099860497),(1129,4464643538426188316697),(1130,53199193063047703353057306),(1131,1139547611231649980),(1132,797207507151323168),(1133,806209208243904534),(1134,851250702679736352),(1135,752166012715458582),(1136,797207507151290400),(1137,1116976274834137143),(1138,9150422825756194070571),(1139,4722911482202070376473),(1140,6272586602632224104499),(1141,4612230989720387510304),(1142,1085497266260017296),(1143,129207784038539),(1144,4058747597217511890958),(1145,4722911454162376327200),(1146,1139543212648317098),(1147,4722659249284775673885),(1148,72542633303115587570229280),(1149,517946396499173414),(1150,139104597278781),(1151,1139544862318485724),(1152,1116999922856960055),(1153,531455546046693401),(1154,4353949547791953354774),(1155,133049162055739),(1156,12685009038),(1157,134706416476306),(1158,1085497268072218825),(1159,56826413369847950181064742),(1160,851250702679670816),(1161,131947905556497),(1162,1135040155125456974),(1163,103366643802259),(1164,56523849801498870239658016),(1165,1139544860908855483),(1166,1080959577744744497),(1167,15704383535),(1168,4058765613815044628518),(1169,9150449786876590481433),(1170,7084252354570109820987),(1171,9298280542512233455817),(1172,100615380688935),(1173,9298280542513307254996),(1174,62127709175825),(1175,684627416971264024),(1176,9150454358654328242328),(1177,1094477526070509718),(1178,4169459582458442948622),(1179,43525498965730549813264398),(1180,1094477526070542490),(1181,106115422830746),(1182,9335169527061703000269),(1183,1139547611231781084),(1184,1139547611231387805),(1185,563014832325771329),(1186,1135043461848514738),(1187,4722659249284238802973),(1188,553978492321464352),(1189,4538335941879778246681),(1190,819750799357165583),(1191,851233660249505824),(1192,16980541660),(1193,10402136086),(1194,47830903504921),(1195,1094498968359362743),(1196,436896997308817433),(1197,576527830633832558),(1198,127007620407462),(1199,391845605321973785),(1200,544971293066723360),(1201,549504033309442113),(1202,133049028108374),(1203,139104933011676),(1204,1121528813870252208),(1205,869298094524833945),(1206,626472924403067052012930138306),(1207,8892375597952794116272),(1208,43432856993809),(1209,32437740740630),(1210,316949224417041257691416559641),(1211,576527830432210991),(1212,576527830633791591),(1213,139103993348301),(1214,9335174031210079281335),(1215,828762948695752730),(1216,129207784259723),(1217,995365892903272480),(1218,436884902009831449),(1219,4353827965996116664345),(1220,73753441059932999191552022),(1221,43432856961041),(1222,9150620955551824879681),(1223,1094503917638443208),(1224,869297544769020057),(1225,1058456975657287850),(1226,101167351095335),(1227,53332152631321),(1228,138554908754137),(1229,47832447057946),(1230,4353895520541424082966),(1231,139101174431920),(1232,576527830432489579),(1233,8596714223584733315142),(1234,85217989885977),(1235,4722929486155286315037),(1236,4722803380417313636369),(1237,995365892903338016),(1238,10133700622),(1239,8295777901603985567280633510903831),(1240,1094477526137757862),(1241,9187564043226314383554),(1242,1139516820946133145),(1243,1010189298781407367250928271426),(1244,576529479699906619),(1245,9335137998015349522633),(1246,9596829718),(1247,941322697374924832),(1248,127008760971407),(1249,4464621029227030503494),(1250,576527829895536727),(1251,553978492321464349),(1252,9298280542513307263160),(1253,76473745668182069678317762),(1254,4722929486154749444125),(1255,139104597016753),(1256,869297544366366874),(1257,8375353294700285845542),(1258,6752197464743073595478),(1259,1121523865061171353),(1260,1035929081647349934),(1261,531478088182710297),(1262,128655075172406),(1263,616559428347311871236395253830),(1264,846779546028163211),(1265,1067482318531788994),(1266,562985691509047338),(1267,4353895520541424107599),(1269,1094490721619607746),(1270,770176012641493006),(1271,1058462474289348802),(1272,9298280542513911234761),(1273,8523413676186859257991),(1274,1044962122311205058),(1275,1121530463808970968),(1276,9150404786069051392087),(1277,9150404751430072582169),(1278,30238717460505),(1279,833236304170287136),(1280,9335174031210750476482),(1281,1121502422638190770),(1282,9298280542513844240568),(1283,1058448728716075162),(1284,9298276039463033012434),(1285,544999334170386520),(1286,977351494393888800),(1287,616567892008640794358029500486),(1288,1094503917571096746),(1289,1089941486756020327),(1290,563017031550378094),(1291,139104530301141),(1292,9187307307803333148758),(1293,1121528814205984976),(1294,463919145969926223),(1295,544971293066526745),(1296,9150422813659485626426),(1297,101167352135815),(1298,116560246309013),(1299,576527829895405623),(1300,121509458231453),(1301,97318524026966),(1302,126455515504777),(1303,1085489020191482032),(1304,562985691509030944),(1305,1085473625417711761),(1306,4722803379867624931353),(1307,576529479699906667),(1308,531472588544073778),(1309,837769594638655542),(1310,15772434634),(1311,576527830633791575),(1312,1053942376752439350),(1313,544988885588344857),(1314,52896777140706607834300448),(1315,123615875086320927827410954),(1316,9187573055923462799573),(1317,106114684551325),(1318,9298276039462093471922),(1319,43433863675930),(1320,72846488431803294284185632),(1321,12507189738243388162054),(1322,576527830633791543),(1323,47830702178329),(1324,47833118097433),(1325,8597223194669492920498),(1326,616566985867583820107105140768),(1327,819684822149759002),(1328,4722875442960026689568),(1329,1139540462862344379),(1330,47832447057934),(1332,851246854389039136),(1333,66526292623385),(1334,66498779238544706291056793),(1335,10133700634),(1336,1139540463869198538),(1337,576527830432489551),(1338,7158129430352400441490),(1339,4722875425365692899360),(1340,15089733922307694616582),(1341,9298280542512233480376),(1342,576525631207882859),(1343,576529479901274222),(1344,833236304170188832),(1345,576525631207882811),(1346,132506923409578),(1347,563016478237302816),(1348,106115422879904),(1349,132504104689824),(1351,47830903496718),(1352,576527830231138391),(1353,1121528813869989969),(1354,75264635254966529005322272),(1355,117269494144196338226946082),(1356,122105197422654854925770786),(1357,85217990074400),(1358,9187564043226314244290),(1359,132506923630768),(1360,103366643630131),(1361,66498742345056558871937164),(1363,1121502422705299632),(1364,1139516820409286813),(1365,1085494518957547718),(1366,1085473625686147217),(1367,132506990485703),(1368,132506990485680),(1369,73146875099735434166681735),(1370,55010847595846043085045777),(1371,130307833028746),(1372,1094504467595583677),(1373,977351494393790496),(1374,616532829507322058027141922848),(1375,10402136078),(1377,139100771664029),(1378,1044962122311344322),(1379,1121515617918664857),(1380,139103993299146),(1381,8929070911221921112234),(1382,1089974476467519658),(1383,129205166907546),(1384,139104060407965),(1385,139103993299101),(1386,133605831155925),(1387,792729752825897095),(1388,132506721845329),(1389,1121528814138876080),(1390,1085463728873414798),(1391,1058449279075868826),(1392,133605830836371),(1393,436899747295928345),(1394,5050916748228279694518374927654944),(1395,4611978784841914384401),(1396,1094503917571219669),(1397,132502896590990),(1398,11745411214),(1399,1085463728604979342),(1400,1094478076094660755),(1401,76472675500278829288685715),(1402,8966176092743431454914),(1403,73450582312183234219262006),(1404,103366643761299),(1405,132506990543037),(1406,824257146489102432),(1407,4169256924873861890073),(1408,752161614132011022),(1409,8596714223584733315110),(1410,69823804902845401987997718),(1411,1117025214578606255),(1412,114912589840528),(1413,873796744135131270),(1414,8966135548799832473746),(1415,4612194960923368357905),(1416,1040432681274695830),(1417,752166012648308758),(1418,132506721845419),(1419,8523413684433464967302),(1420,1053944573828915243),(1421,1040450824424702118),(1422,139103052611612),(1423,614076294640081469416294187040),(1424,6862837375892594237487),(1425,68727597850734),(1426,35667370430758767548620847),(1427,132504104689848),(1428,35667554925223303713710118),(1429,4501487472134567903279),(1430,127008760782983),(1431,752161614064861198),(1432,4169459592354651783182),(1433,9335174027362258616537),(1434,47152829718798713500336160),(1435,3732416490002581859377729702846506),(1436,4612230989720185995293),(1437,16616688747294723750896523760766107654),(1438,139102986543292),(1439,36876591452328371157786674),(1440,1121528814205796553),(1441,9335174031210683580598),(1442,20771215915288153484462596383238602758),(1443,9664061455),(1445,508960090113040416),(1446,43433863675926),(1447,48384350765111),(1448,12886081569),(1449,129207784595643),(1450,1099011915513610422),(1451,102265051004955),(1452,1080966175620202523),(1453,76168082596386719910182944),(1454,8855256858896579870752),(1455,1080963972033069088),(1456,132506923581610),(1457,1058470169796755610),(1458,105557411618831),(1459,8929021365024385925136),(1460,7158183480145401471146),(1461,873801694353686703),(1462,1139547061408850107),(1463,1139547061408858300),(1464,8892204438074390962322),(1465,824256600088977543),(1466,7158178970498392998043),(1467,4722803382616336891921),(1468,127008760971398),(1469,1094503917571063974),(1470,1035933472713662528),(1471,1094503917638443174),(1472,127008760971335),(1473,1139543759182545066),(1474,1139547061341700271),(1475,139103993348283),(1476,139103993348271),(1477,102816082509966),(1478,4169459600052776476686),(1479,15704383574),(1480,1139543212648366256),(1481,846779544618786955),(1482,1139547611231781052),(1483,1058470170803527855),(1484,8375371309099063795754),(1485,1040455770549117063),(1486,96768768532615),(1488,1139540461520175292),(1490,132506923581615),(1493,15906234534),(1494,134705611301043),(1495,1139516821147680944),(1496,553996086386753568),(1497,544988887064903712),(1498,436884901741330464),(1499,1121528814205984944),(1500,96768768688143),(1501,549504033108009025),(1502,9335174030111037694146),(1503,4538335941879778517017),(1505,1094503917571219657),(1506,75264155684704996470218931),(1507,1121502422638190768),(1508,136355549880529),(1509,76171514204269011489194167),(1510,1121502422637977753),(1511,16644243545),(1512,134704335896755),(1513,83569393999950),(1514,70427603743407104456769676),(1515,1053925882802675799),(1516,1089954680358510679),(1517,139101174431919),(1518,96768768655499),(1519,1089973376754573478),(1520,106115490054319),(1521,106115221422237),(1522,106115154288793),(1523,30238516133913),(1524,58639839069350577686372486),(1525,132506923163790),(1526,819740898048262171),(1527,32437740740622),(1528,6715317436811363745806),(1529,549474892626935837),(1530,563017027590438941),(1531,47152829768349854676246576),(1532,977396031527518352),(1533,563003285104230429),(1534,549504033309335631),(1535,4612235521359776063517),(1536,68727396507755),(1537,544988887132012576),(1538,72846488431799445993488416),(1539,508942495779250208),(1541,576523981604872279),(1542,9150454358104572559512),(1543,138548935098401),(1544,833234654902616093),(1545,130306155282576),(1546,9150454358654328373400),(1547,702640713217220636),(1548,130303940485286),(1549,601696894284350887331099623488),(1550,96768767614991),(1551,8929260061856313491623),(1552,1135033558256771143),(1553,74962293209700666021634215),(1554,101167351849095),(1555,75264635363083714307678358),(1556,7158129430351393734795),(1557,1117024664487215270),(1558,1094504467595583665),(1559,79172421288017),(1560,1135040155125456982),(1561,4722897968102908583963),(1562,129204428857510),(1563,846779545692528779),(1564,465521978879489530049099808910),(1565,1121528811319943351),(1566,1085486821436424344),(1567,846779546229465235),(1568,139104395952316),(1569,130304745889970),(1570,106115422945455),(1571,9298249016208954138736),(1572,4612194978516896579613),(1573,123615100178949695544115210),(1574,106115422945440),(1575,73148720008334385469538471),(1576,102816283967627),(1577,102815746990234),(1578,102815746990219),(1579,102816082534539),(1580,788223404419457159),(1581,1094478076094898346),(1583,139104060145819),(1584,9335169523210190807223),(1585,65288783485251954930679943),(1586,121508652867754),(1587,869292045667369112),(1588,136903225057464),(1589,9298262511619103187123),(1590,102816284008587),(1591,824254950485901447),(1592,132502896591014),(1593,103915594236043),(1594,842270998262898835),(1595,842274297670353043),(1596,1139547061408465073),(1597,129207784317098),(1598,1040432681274720431),(1599,4722911471757045719072),(1600,1135044011537268920),(1601,53330676514872),(1602,9335137996364001443984),(1603,1035927975088218151),(1604,4243237584543737667631),(1605,9187564043226314096814),(1606,132504104698040),(1607,139104395731128),(1608,495422350444249105),(1609,1139547611231748280),(1610,8892285521561394888849),(1611,4243215040154167599151),(1612,139104932995265),(1613,1121523315305423032),(1614,9187582063123052830896),(1615,128655343706227),(1616,1089997561647743031),(1617,12215058455),(1618,517946396499173398),(1619,544988887400448032),(1620,102264782405655),(1622,9150620988537844391975),(1623,495439394686681135),(1624,463918595677175855),(1625,531472588544073766),(1626,32439284244505),(1627,1094503914685292727),(1628,36574359938862522055385113),(1629,576496490458316829),(1632,576496490458308633),(1633,6442835983),(1634,43433930907686),(1635,6442901527),(1636,391856601981902880),(1637,25840670916625),(1638,7449870383),(1639,626471111014337615773772038289),(1640,16241319991),(1641,4612194984015730008111),(1642,869298093920878737),(1644,56826413437437686773571754),(1645,138555110088899),(1646,1099011913835569335),(1647,106115489857681),(1648,463918595744325646),(1649,100065758937114),(1650,130307631538351),(1651,6936696433977169379421),(1652,9150269678078552309792),(1653,5755947148234163945504),(1654,1139539910891790493),(1655,4722911454162644803616),(1656,8744630492082187133098),(1657,576527830432440367),(1658,702630267856855126),(1659,8928800661154585960534),(1660,123315045737123898500644930),(1663,576529479699931243),(1664,96768767647783),(1665,76473524293741833975365777),(1667,65288783485255803557019783),(1668,563012080190840849),(1669,14351864159359312551942),(1670,72845935070059668730036400),(1671,1121530463808970936),(1672,96768768655375),(1673,562985691509096480),(1674,684600475446075406),(1675,85767678812187),(1676,1121528813869990059),(1677,508960090113097760),(1678,106114617417881),(1679,37783433404501632085671978),(1680,9335137975472475209885),(1682,792729753093464079),(1683,6604483876370457780271),(1684,5771894817),(1688,616567590700032047328494035089),(1689,68723436568605),(1690,851233660249440288),(1691,9335137999113586016450),(1692,126451287154774),(1694,126456052375695),(1695,9335137998564434133168),(1696,134156727853234),(1699,517946946456313885),(1702,76473745663677919288377497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f7c42482130301 0xa8c1d181950ffa 0x89c00e80ed0eba 0x170402187250d7e) (w 0x76036870d0eae 0x131c449826f04e9 0x30b40e8853881db 0x23745d04181898e)) (q (w 0x131c07681811562 0x3b613785c10e4a 0x9bc07687cf0ebd 0x1d5a076c7570b82) (w 0x10fc5fb41819a6a 0xc8c28a89d8844f 0x77c0e481d111ea 0x224c021801d00da))) (q (q (w 0x1b4263870d01da 0x72c29c40ed803a 0x3b4230827591ea 0x6c459a40ed80da) (w 0x72c5d042a38e4a 0x30b443083a39562 0x17da22cc4c70e4a 0x15042bd87570b82)) (q (w 0x1bd407684590ec2 0x1c34036801d0ec6 0x606104818081db 0x133c69a82270b39) (w 0x1b43ab85c10dea 0x1c34076875f0412 0x110426240ed803a 0x15f44c68756844f)))) (q (q (q (w 0x11063ae84e70dea 0x224255836d0989 0x190403781ee88b3 0xb3c3438d210442) (w 0x170439282ff0596 0x1bd40d784e70eae 0x125c1d584fe8917 0x135466784fc891b)) (q (w 0x1904121848d0e4a 0x1d8c2458203040e 0x1bd43ae84e70afa 0x139c00b42438882) (w 0xa241804017835e 0x29dc1668209002e 0x1d8c3af85c108da 0x1a9437a80430496))) (q (q (w 0x1d7422082430eb2 0x1b43ab870d01da 0x24445ca4017803a 0x1bd415584c70b82) (w 0x1632076c75b0b82 0x36c55886410752 0x131c0768203040e 0x3b63ad84eb0e4a)) (q (w 0x284c121c5310645 0x15f427582ff0596 0x27fc1e644418dea 0xdb430d84c4879b) (w 0x8a404484ab0b9e 0xf343b084551656 0x13bc2c086a50eb2 0x1bd40d7857d09d6))))) (q (q (q (q (w 0x8a622082050406 0x186c3b0845508b1 0xb2c16685cf0486 0x6bc22082050452) (w 0x3b43ae85f30afa 0x1a943ac875b09d6 0x13bc2c085c10dea 0x8a64c1859c81db)) (q (w 0x1ffc5c8839703a2 0x3b424a85c1098e 0x80c26a8bb68487 0x2abc4fa43cd85fe) (w 0x2504231847f09aa 0xf3416582cf0d0e 0x1c9407684950486 0x3b63ab85c10dea))) (q (q (w 0x5c07681810ebd 0x606036801d0e1a 0x1d6c2678b950555 0x13843ab85c10dea) (w 0x2a02121c0ed0ebe 0x15c2155c2090b82 0xa8c24c82ab141a 0x90c267859d0852)) (q (w 0x1d5c2e086f50302 0x5c076875f0412 0x60600e870d00da 0xa82121c2091a69) (w 0x2a045ef42a38412 0x1a1c4a081ed030a 0x6bc12182a3059e 0x138410481810eba)))) (q (q (q (w 0x7400b80ed0ebe 0x1d5c2e080430dea 0xcc200bc06d0e1a 0x10342b8401d94da) (w 0x5a036c2930932 0x5e386875702ba 0x2b82076c2d106f1 0x1cc0f74181846e)) (q (w 0xa8e20a80168487 0xaae34985270d2d 0xf363ef88950efd 0x1bac220c27b05f9) (w 0x13943a844598e3a 0x9ec33d448b8f16 0xfe45bb8752898b 0x152c3cb450b889a))) (q (q (w 0x1c453245e38a8a 0x18064d4870a8bef 0x1b6230ac1b303f9 0x11441cf861b94ca) (w 0x1ba23efc069101e 0x299441c489594ca 0x52430a80690fbe 0x250610388f28fbf)) (q (w 0x29924c6c80f1569 0x26364c689e980de 0x4c4c689e91071 0x18023efc1490fbe) (w 0x26361018ab511e6 0x2254509c0710ea5 0x284c532498d931a 0x1f7c4c683f91072)))))) (q (q (q (q (q (w 0x314a3efc80f0292 0x299e0a181070366 0x9ac0d6818503d5 0xb2c08380cb058e) (w 0x7ae17f8143028a 0x299c0098a6d840e 0x6fc038888c951b 0x4c0ff81fd0326)) (q (w 0x226c5468069168e 0x64c2484a8d8c02 0x1bc5364aa5800e 0x2a3255ac01314db) (w 0x6fc2534a8d901e 0xe7c10a874e894f 0x129a560c52b08a2 0x72462944a79222))) (q (q (w 0x2cd603781ea95c3 0x300a5a4c0130406 0x2b045a44b9f873e 0x203c300880f151a) (w 0x2a9462b86288c03 0x18a2546c3f9156a 0x80c44d87c9094e 0x129c59a8012894f)) (q (w 0xfe438d8a8d0406 0x5dc3ef889b0c02 0x32ca253c80f0292 0xb12300ca65183a) (w 0x964083822514d2 0x18d413d80df1336 0x1f7e2a286390292 0x192c27e81cf18a5)))) (q (q (q (w 0x18fc2288397073a 0x4745704a69823a 0xfe40a4817714d2 0x129e40784a70c9e) (w 0x2382534c99b0dd1 0x1f7c3274ab584de 0x2b0608e8c528fbf 0x73409b4ae18366)) (q (w 0x2d261728b3598a6 0x129c0798177023a 0x2e8e03f8828894f 0x9ec5d3c52f0cf5) (w 0x2ce433d4ba987f2 0x1a3c67f86909673 0x86c0c2852f0f8a 0x29943008cb300d2))) (q (q (w 0x203c5d483f91672 0xb2c22c4b398fca 0x8940a08107058a 0x1bac13d80df04b2) (w 0x11663f2880f1672 0x40259cc52f0f35 0x2443148b0b0166 0x230c5c5808100fe)) (q (w 0x26dc2274ba98e7e 0x266c3a9807b0fb6 0x1abc3bd873d14ca 0xfdc3cd86e90866) (w 0x116434a8b3907e6 0x52440784a702d6 0x19fc1fc89a6936f 0x2e9a5e0c71d0e36))))) (q (q (q (q (w 0x174c0894ba787f2 0x1d405680018002 0x50434086770316 0x269c6598259028a) (w 0xfe45d3827b01be 0x37c5a687548227 0x62e14f81130dd6 0x29942e9c07d0ea5)) (q (w 0x4c0c58ba78dd2 0x5243f28bc1136e 0x62e253816b101e 0x1fc4dbc21303f9) (w 0x14bc3138bf7837e 0x204a604c7c91136 0x226c1fc8c0917ee 0x1fc5224c098f92))) (q (q (w 0x1a5431482db037e 0x203c3e48c090f36 0x26b41344a459136 0x8d443f86929813) (w 0x1a1403e84ed1812 0x15145228013101e 0xb1a60ec3f90a5e 0x315e0ec8c2d839e)) (q (w 0x229262ec4e71815 0x32ae0e282c706ca 0x17fa65ec80f0899 0x1d5403e846b0bb6) (w 0x203c65e842d0862 0x1d041fc8a450026 0x307434b86b10efa 0x8d42e98c08983b)))) (q (q (q (w 0x250a65fc013197b 0x9ac0cc878509d6 0x31743c64cd781c6 0x1e5c66b86291956) (w 0x4c44d880f197e 0x5ac60e879b148a 0x32f42f14c5d8292 0x3074522801318ba)) (q (w 0x25fa522c14902d6 0x29ba62ec107046a 0x1e3265ec1070292 0x1e1423084bd0b1e) (w 0x1e5c3148199084a 0x9a413582bf0242 0x30745228c5d197a 0x226c0b5880f0292))) (q (q (w 0x5240c58a459782 0x62e253816b101e 0x19ec33c8ab50c01 0x269c2a2829f0226) (w 0x157a300c26f07f2 0x269c46182350556 0x1dc1cd8b448557 0x36422684510d0a)) (q (w 0x41c0a0814301ba 0x1a2c33b86010556 0x9bc40789a70d02 0x203c5e083f90a8a) (w 0x88462b84fc8557 0xe5c3aa839d0f2a 0x50a300c80f08a2 0x17fc33cc5cd00ee))))))) (q (q (q (q (q (q (w 0x10b421887550736 0x37406c844d08a2 0x1a5c30081070282 0xaac3a0877d0d62) (w 0x1a52155c80f07f2 0xaac38d879b1152 0x5ac0c5860184de 0x24620c5c149094e)) (q (w 0x2a6c41e80df11b6 0x1c3c40786dd1076 0x246617282c4894f 0x1c42768a670025) (w 0x2bf441e85ad0e8e 0x2de2533c6431232 0x4c3b487c9032a 0x114c3a384ed09d2))) (q (q (w 0x5245334ab58a1a 0x203c0a484a7023a 0x22a25a2c18b0ee6 0x2d140bb4c5d9076) (w 0x1c3c62e8688968b 0x330c6044c5d8ee6 0xb2413480e310a6 0x2ad42d64cbd9136)) (q (w 0x2bf43b78ab58a4e 0x32f465fc225046a 0x1a246088773101e 0x25fa66bc7730e1e) (w 0x30443b98cbf020e 0x5ac3448c5d19ae 0x1c3c3b88773168a 0x203c0a4818b107a)))) (q (q (q (w 0x2af655e858a8317 0x2d1631a839f0db1 0x3176189831707dd 0x6140f281ff0025) (w 0xbfa0f2c20300d2 0x4c3248cbf840e 0xb9416381b30376 0x1c43a64cfb8aea)) (q (w 0x2d1c00981c10c92 0x29945a2844e99fb 0x341653286e299ff 0x16141638cfd19fd) (w 0x33ee2ba8cfb0596 0x33f644f8c8b012d 0x15bc29e85150b5a 0x4c09b80f5018a))) (q (q (w 0xb1c0d981bb039a 0x5ac67d891905ca 0x33ee407818b0292 0x1b8c0e3c207038d) (w 0x6cc0dd8013129a 0x47467d4cff8c6a 0x47446e8b3499f7 0x33ec13780f30292)) (q (w 0xf940a240f3901e 0x1c467dc451166b 0x154c31a8b450db2 0x203c0a480f31a47) (w 0x176416e40f382d6 0x17664f4801285bb 0x524695c5f70ea9 0x3cc375816b0ca2))))) (q (q (q (q (w 0x1e0c2fa862281e7 0x2d22696c54f0a96 0x3d6149856f01ea 0x3d463580c51691) (w 0x3cc08e891901eb 0x14cc51240f38316 0x19ea697c56f0202 0x34d60a0843301be)) (q (w 0x134425d4d3b889a 0x34ee1f88d3a9a87 0xd469d8a6f1a5d 0x34ee05e823f020e) (w 0x41c69d899b1051 0x152c3734d3b817a 0x48469d4d458aa6 0x3cc0bb880f0292))) (q (q (w 0x37c52f4d3b8316 0x20a252fc0130282 0x2424003806914ca 0x7440838a5f16ea) (w 0x1e2a52fc11f0242 0xb0a6a4c5750ae6 0xb6c3424a5f94be 0x353e16d8abc9a97)) (q (w 0x354669a899b0cf6 0x20043a684650f11 0x15d46a9c1c90376 0x1ebe19d87ae9aab) (w 0xc846a88d351aa9 0x34d6291851f0a66 0x35442b9899b0dcd 0x203c52f84231a6a)))) (q (q (q (w 0x62c0a48d3b020e 0x1b3a52fc0f302ee 0x1394276878f0382 0x34d64cd86ea8d9f) (w 0x297e083814914be 0x266c69dc8a90cf5 0x297c1378d35020e 0x297e07981070292)) (q (w 0x15ba69ac1bf0c4d 0x2e2c0094d51941a 0x29946aac06900fa 0x353c6acc6851aaf) (w 0x35765a680129ab7 0x76403e84b70e99 0x354c5c582c70026 0x145c213831d00d2))) (q (q (w 0x230c2b785330a2a 0x356c2ba8a65141a 0x1dc03d80009aa7 0x8fc05381451abf) (w 0x1a0406f829f1186 0x353c4cd86850cee 0x15cc6ab87509a9f 0x31626a7cd531a9e)) (q (w 0x10cc6ac4c598382 0x297c40781491a9e 0x354e0c580f302ee 0x19ec16d84331579) (w 0x145c28c8b54957b 0x34bc5638363084e 0xd46aa81450196 0x32ac11c8829000e)))))) (q (q (q (q (q (w 0x1b9c2ba86e31186 0x203c55e86d90ae6 0x62c0a48d531ab3 0x354e079817714be) (w 0x8946b0c5531471 0x35964618d3b1ac7 0x3cc0a48d5304de 0x29743a74d5394be)) (q (w 0x13b427584e10e96 0x1454563856e9acf 0x76445284b706c6 0x2eda6b4c8c3058e) (w 0x1e546b5c1d903a2 0x13a426f82c70f0e 0x35b63aa85ad0d9e 0xfb26abcd570ea9))) (q (q (w 0x2b1a19ac33507ee 0x5246ab4d6f86c6 0x297e52f8d530dd6 0x354e0ca8add1409) (w 0x34b46b8c9770025 0x1a14313802b0f92 0x359c0094d739136 0xafc6968d530b5a)) (q (w 0x1a4134826b046a 0x226c0a081430196 0xb6c21981070526 0x5dc14981211ae6) (w 0x34d26b9c80f0292 0x230a69ac89b0f92 0x29743c84d75846a 0xd46314d778f06)))) (q (q (q (w 0x31ac19483df001e 0x318e149889b0ade 0x1a4c69a854b1ae1 0xb2c16d82c70d0a) (w 0x32ac3474d35901e 0x35c6342862709ca 0x1fc0df8d530401 0x3c4588861c9aa7)) (q (w 0x354c4468c6309d2 0x5246b380130f92 0x35da6bcc2931136 0x153c2a5875108ca) (w 0x35de0a48d790b5a 0x13b46b887c90025 0x189a6b8c6851136 0xa4c44d87c91aa6))) (q (q (w 0x61402381f29af3 0x36413580011af7 0x5140a180cb01ba 0x35c46bc801300fa) (w 0x10cc34086770d0a 0xa7c69a81771aee 0x35d4149880f0292 0x278a69acd731186)) (q (w 0x12ec206840b000e 0xafc631878b0c46 0x25fc149889b046a 0x41c0bb8121084a) (w 0x15cc2ba82930292 0x35bc45242bf9a6a 0x188c63182c7000e 0x1e2c0bb8cab0376))))) (q (q (q (q (w 0x15cc15f8d751186 0xa4c44d8d350aea 0x278e5068c62857f 0x127c69ac2211001) (w 0x2664135856d0332 0x1c071840d0816 0x8d4090881318c6 0x25fa6b8c2931136)) (q (w 0x35c408382930292 0x35b24bfc2bf02ee 0x35d43cc854b101e 0x3cc52f82bf12fe) (w 0x6ec6a14d6d8316 0x1c5638d7186c6 0x32ac0bb881318c6 0x1e646b685790f1e))) (q (q (w 0xafc4bf8d751186 0x3cc52f82931136 0x262c38540f38316 0x5ac31c86d301be) (w 0x25fe0bb82bf8292 0x297e0098b650289 0x35b61cc83f31189 0x1134085810900f6)) (q (w 0xcd40a08145089e 0x1a7c38881490e16 0x1c7433f84330e0e 0x209c15f810981be) (w 0xafe079880f0da6 0x38c40a81191691 0xa4c44d826901d6 0x3ac08e80f481d7)))) (q (q (q (w 0x3cc15f818b02ee 0x3641cd8d6c81d7 0x297c227844d01ba 0x1c2c4f1803f1aa6) (w 0x1a7c3888149046a 0x19fc21982930e0e 0x254a01fc71d02d6 0x3d613488c30196)) (q (w 0x3ac1498149007e 0x62c40780f3057e 0x3ae66586c0807f 0x524079c5f70e8d) (w 0xafe01f86dd0c86 0x37c2fbcb4d0e8d 0x13fc04a8adc93c7 0x1dac24a821b0382))) (q (q (w 0x137c27287690eda 0x154c3a385ad09d2 0x278e0a489e30026 0x9bc6b4821316e9) (w 0x1a2416d87291292 0x7042b9876f0e1e 0x4c3b985750ed6 0x278e4f187471992)) (q (w 0x52436e82bf02d6 0xafe01f818b101e 0x1f2440b885318a9 0x203c0a48a6d0026) (w 0xa4c44d803f0e1e 0x190c0bb82bf0316 0x25dc3a34b49807e 0x8d43b7854b18ab)))))))) (q (q (q (q (q (q (q (w 0x1f246a988169adb 0x226c11a8d6d0026 0x52407a8d538526 0x205a07ac293101e) (w 0x32f43b781210056 0x2d2407a857315fa 0x226c01f87730292 0xfe15f818b0526)) (q (w 0x2d1c2d684ed0c35 0x29920c5c0131a46 0x2d260fe82bf80d2 0x5240c582951889) (w 0x34ac328418b82e2 0x62c2d98cbd8dd6 0x11320c5c1710292 0x10cc6534d2b9072))) (q (q (w 0x11341fc864e9adb 0x136c3a7450b8a16 0x305c3f64d7389ca 0x63c3f64d778d2a) (w 0x142c6bb84330f36 0x5b43f6c1490a17 0x62e0c5886902e2 0x244c31f839d0c95)) (q (w 0x19ec5a289cc9227 0x4a4e6cb4714ca 0xa542d089cd188a 0x5c40b68149197a) (w 0x16843f649cd8316 0x5c40b6818b139a 0x2ac0e4893a8317 0x113c61d89128fdb)))) (q (q (q (w 0x27362d981710292 0x1a4426f89af0289 0x1a041fb8cf91876 0x114421986770d16) (w 0x18bc60b868500e2 0x5242d989cd0866 0x208a4d7c17102da 0x1b3c3c38013107e)) (q (w 0xe4a367c4e909da 0x11440a2883f87c6 0x16f461d8794939b 0x63c03886cf139a) (w 0x5244d786510eaa 0x1b3e01f818b02e2 0x26be27684eb0e95 0x52436788690a15))) (q (q (w 0x1b3e01f817102da 0x3ce36e80f30c85 0x3ca65ec5750ed5 0x52401f81710d9e) (w 0x1dcc57e8c549aef 0x1b0411a876f0a96 0x30ec3b64d79988a 0x35e63b98d790b62)) (q (w 0x35e44348ab50ee1 0x1dcc57e8225051e 0x2ad611a876f0a96 0x1b3c6bb828f109a) (w 0x1454687403f807e 0x118c67e889f012e 0x81c0f786cf99fa 0x6cc0dd801300de))))) (q (q (q (q (w 0x1b3c51b4cfd835a 0x6cc0dd80130c92 0x1b3e67e86350aa6 0x1b3c3288b770ea9) (w 0x203c214814912fe 0x5dc0968129058e 0x79453246cf807e 0x35de63f871a99fb)) (q (w 0x18544c683f90ea5 0xfc2148b7700d2 0x22524c6c149101e 0x5244c68a3904f6) (w 0x2ddc38585d90fca 0x203c01f84290292 0x203c21481491a56 0x1766367803f044a))) (q (q (w 0x225606f827b04b1 0x1f9438e86eb0f36 0x1b3c2ec87de931b 0x154c6ad81088bb3) (w 0x1b4a084c16b0292 0x5ac0a48109157a 0x5140348b8a8213 0x6ec6b446cf81be)) (q (w 0x51403e87210e9a 0x1f7e06f85750836 0x1f7c695cb4d0ea1 0x15cc20d86cf0026) (w 0x343437246cf81be 0xf5c3d382030412 0x32c0098d2f03de 0x35a40a281ad0382)))) (q (q (q (w 0x20a400380351aaa 0x1b8c36c82391956 0x15cc36786d30dce 0x52408485a90aea) (w 0x5ac20d880f0852 0x1baa084c03f0bb2 0x106c0a481091aae 0xfc45d44109807e)) (q (w 0x106c22c86951672 0x4242ec816b1782 0x1f7e0a4803f101e 0x4c0898b4d0ea5) (w 0x2f0414f80df0fbe 0x26343f285d902d6 0x52440782250212 0x44c22c80128fbf))) (q (q (w 0x1f944078bc1053e 0x44c3ef86e88227 0x17640b58109131a 0x14ba084c2250292) (w 0x106c461411387e2 0x42601f810908b3 0x33fa2ecc5750dd5 0x4a416381ad1ac6)) (q (w 0xfc0bb897f025a 0x1b4a3efc10904de 0x1baa4bfcd631a76 0x1f7c0b5897f1ac2) (w 0x4241378149044a 0x31aa084c03f08b2 0xa4c6a847df87ba 0x1f7c40784290292)))))) (q (q (q (q (q (w 0x193a4bfc03f0212 0x72422683f9151a 0x1e3403781c6931b 0x193c57081bb0026) (w 0x10a40a48c7f035a 0x4b4163816b101e 0x35dc4bf803f0252 0xfc40784290292)) (q (w 0x52452241c792fe 0x71c0bb8109101e 0x5dc0a4860112fe 0xfc22c897f038e) (w 0xa3c20d87ec8213 0x42601f81090316 0xb1c32181b301d5 0x524096816b0252))) (q (q (w 0x3ae01f810901be 0x203c0a489e302ed 0x214a075c0eb0212 0x9ac16380130326) (w 0x3c4096812914da 0x3d42b781770c86 0x8cc57e87df0526 0x1dcc0a480eb0dba)) (q (w 0xfc084870f101e 0x4240a484a681d7 0x5ac0948a6681eb 0x106c66b412d8292) (w 0x20f43b880f5025a 0x203c3b9814901d6 0xfc22c803f0212 0x3ce55a80f281d7)))) (q (q (q (w 0x1b7207ac5b10ed9 0xb7c162412d94ca 0x5c420d80f30317 0x52401f810901d6) (w 0x154c2a786e0807f 0xf5c1ac841081d7 0x26da079c56f0ada 0x31a45ea41098366)) (q (w 0xf5e5a586e4838f 0x116627684e10e9d 0x1962253c07f03f9 0x1972300c8e313f6) (w 0x2d823efc8e31246 0xf8428748538376 0x7cc102817a87c3 0x1240238cb103de))) (q (q (w 0x50c2ff80010bce 0x1144215842f0736 0x1f406e80d9089a 0x2d32024cb4d09da) (w 0x26fc04f417b81a6 0x179e0e7859c8a1f 0x1672471c3c90279 0x82437249239356)) (q (w 0x278e0dc82c692ff 0xa4c44d8d2d0232 0x135427e49fb846a 0x23c627588f0948b) (w 0xb1a533c26f0f59 0x299c0f549ed93da 0x131c3244a67840e 0xfe42954a6d8c96))))) (q (q (q (q (w 0x23cc0f28144951b 0x32cc67e830083cb 0xb9c6214ab584f6 0x10fc17485e69673) (w 0x2f060bb8ba99586 0x131c27c80991721 0x13ac22c874b092a 0x235a04cc4ed123e)) (q (w 0x1c8441b82ff0596 0x21241f8840d1696 0x73c632895097ab 0x8245ea4c4385ce) (w 0x31962988c4297ab 0xb9c565c1cf1595 0x319601f8c6519fb 0x143a67fc2e71729))) (q (q (w 0x20dc0e481cd006e 0xb9c2ce82c70852 0x1d342bc87508a1f 0x16b45d8839d1a1b) (w 0x47c045850e9a5f 0x8fc002800d0012 0x2f040a48c6519fe 0x3324372450f807e)) (q (w 0x2ce401f4bc18e9e 0x106c1624c658a1e 0x24fa6a8c59d1a77 0x35426aac5311a82) (w 0x143c6328d5785ce 0xb9c3f1450f807e 0x2d9453286d28fc7 0x356e66486dc98cb)))) (q (q (q (w 0x5242878d698e8e 0x2ce46ab450f8026 0x30b61738c2c9aaf 0x247c27084c70e9d) (w 0x244c2284d7789da 0x35f6489844e9af3 0x36a121c2070485 0x7242004d7f872e)) (q (w 0xb9c61682c71b03 0x36161738c409b07 0x1c5c6c3cd830836 0x36262e085bd0e12) (w 0x362e2df8d870ed9 0x36366c487290e1e 0x18d2287c03f0a1e 0x96a6c7c64f04f6))) (q (q (w 0x2ad43a941e583ca 0x1b9255ac7e50db2 0xe745d84d91873a 0x364c4cd86e49b27) (w 0x16b24fcc3f913f2 0xb2c22086e51b26 0x27e608389f88883 0x2254372807d1661)) (q (w 0xb1c16281ad044a 0x2e9c1fc89f90882 0x121c56c44418fca 0x27e61cb852c912b) (w 0x35dc55a84d50881 0xb9c49144418026 0x5242208ba707f2 0x4c0a48c650026))))))) (q (q (q (q (q (q (w 0x524287886d1ad2 0x2ada220c013007e 0x242c21380570962 0x4742cd88d70b3a) (w 0x15e561843f05d2 0x152c2d684cf1a19 0xa4c0a48bd50ea2 0x12c46c3874e8963)) (q (w 0x12c600980990e42 0x30b4287c107149d 0x4c0a484b11247 0x38c0dc8b0a8963) (w 0x2b1c19880370202 0xf842264ab78526 0x188c3158579169a 0x2c39084b51a5a))) (q (q (w 0x32455b8321000e 0xf742928225058e 0x10a420c841b0876 0x16742cc8b951aa2) (w 0xf86149889b00ae 0xf8256cc3650975 0x5242588b3185ce 0xe744e644b18026)) (q (w 0x2cc426a871717ab 0x524258870b16ca 0x71a04cc0130132 0x161c40b8571184a) (w 0x75420d8121158e 0x226c61681db09b2 0x2ada258c7290526 0x10ec1ee82c70192)))) (q (q (q (w 0x16742cc8d510836 0x1ca4149889b0962 0x15c0bb809905ce 0xfc22082931136) (w 0x18e204cc03f1b1a 0x2dba1eec70b00e6 0x12c61628235185a 0x309404f458785ce)) (q (w 0xca41d6800f006a 0x75462d853b065a 0x73c6c281db09b2 0x4842ce859b1136) (w 0x302229dc4b10836 0x163c3154ab780fa 0x2672598c6230c3a 0xb9c29d4c2d87f2))) (q (q (w 0x2645d48177007e 0x1e2229dc441007e 0x31962f1879114fa 0x31943e787d30e35) (w 0x73c62d88f90bc6 0x361420e85251aee 0x12c420d859b0b3a 0x23e6173826f10da)) (q (w 0x4c22080990a76 0x1d1204cc03f0292 0x2640a48107149e 0x233432044418026) (w 0x6b40dd891f0e1a 0x2641728b47058e 0x14ee0bb84410026 0x26fa466c3df1449))))) (q (q (q (q (w 0x112c3af49bf8292 0x112e0a48465137e 0x26fe10488010ebd 0x1d9434384330895) (w 0x5ac62b87570e8a 0x203c04c84410a76 0x13f41bd83ae8883 0x33ac3b2444b9562)) (q (w 0xb6c3ca4d8d8e1a 0xb2c65f4d958d22 0x1eb412781f09b2f 0x1904276824f840e) (w 0x366e2b987609b33 0x1c343b2883119d5 0x36763928d8699d7 0xbfc53081270285))) (q (q (w 0x1d7c530c20900fa 0x1c343a286871b3a 0x1d2c1108bb69b3b 0x367e2758d7708b2) (w 0x36240b581491b39 0x34fc6c24d898eae 0x1d7c6d0c4d50442 0x2986009872514c2)) (q (w 0x368e218842d0bfd 0x1c343a28a610d0d 0x14ea530c86d0eae 0x26400984411b12) (w 0x1106580826a8133 0x8d4454826f156d 0xb6c21985f90ec2 0x14ee00987630eca)))) (q (q (q (w 0x1f4180826f03d5 0x17e60d68b2e83d7 0x2972597ca650da1 0x19f437f86fb05b6) (w 0x2d1c5324a5d8e0a 0x18d457386ea9b13 0x5c5a38b2f1b12 0x16726d3c1491b4b)) (q (w 0x13b46bb863f1b2e 0xa9e15381ee9b2f 0x1b646d4cb451399 0x10fc6cb8b471b12) (w 0x365c6c486dc9b2f 0x36242e0812c9b13 0x5c0a48177168e 0xcec592412d9b4e))) (q (q (w 0x2640968012964b 0x1b4466486f2825b 0x1a142198d669b2f 0x1d526b3c4ed0eaa) (w 0x25cc3424da79372 0x2fba6d5c0df169a 0x36be33d8dad80fa 0x5246cb8dab0db2)) (q (w 0x25ca6d8c16b0026 0x36ce36e8689198e 0x26400b8db10259 0x36c60f38142825b) (w 0x21b406f8b4d1569 0x1b646d786d09b6b 0x29926d7c0171b6a 0x52431c870b00e6)))))) (q (q (q (q (q (w 0x4b436980170026 0x4344cd4db58132 0x36d40b5867f1b6f 0x52409686d30dda) (w 0x1102096c099002e 0x11926dac1450196 0xcc22c2ca770b0a 0x145421a84b5063a)) (q (w 0x125424d89d90996 0x15bc29985850dfe 0x15cc38080130ae2 0x27322c2c5750dfa) (w 0xe7c27680170292 0x4c31b86f300e6 0x44c2c24db98132 0x13b414981490b5a))) (q (q (w 0x1c40041138026 0x80c10486ff0696 0x14dc5ef8185198a 0xfc42b8856f1092) (w 0x368a2c2c2930026 0x176c296844d0736 0x1c142c2c5851b77 0x1bbc34e81490226)) (q (w 0x1f40b5867d0df2 0x29dc52e41138026 0x19f4382843305b6 0x1f4089854f0b0a) (w 0x36e40b5867d0de6 0x52434e86ef0df2 0x4b404c80170026 0x125417880668227)))) (q (q (q (w 0xa4c2b8856f0936 0x29766d882fe80cf 0x10ec269836314e1 0x263c2058ac70a7a) (w 0x1b424a8d0f0ae2 0x13ac22c87210e96 0x263e14984ed123e 0xb443aa818f1399)) (q (w 0x29c65a3814905fe 0x25a4609cc13176d 0x26e42a7864700da 0x80c48e82070ca2) (w 0x21f417f4a7194e2 0x153c572874a9b63 0x369c342874f0866 0x26e434b4ae58eaa))) (q (q (w 0x50a6d3c143021a 0x27e44b44db996b2 0x50c0a2889907ca 0x80c6d3854f1b72) (w 0x36c41048ae500fa 0x524538816b1133 0x36d24fcc013131e 0x158c4a84a71968e)) (q (w 0x2474033840d190a 0x5dc21f8a710406 0x4c4c782930292 0x5c096811313f2) (w 0x251c3424ae58132 0x369e03e8db4928f 0x28024a3c293128e 0x1d3442484c7081a))))) (q (q (q (q (w 0xad42bd857d0ea2 0x1a145ab874f059e 0x82403e81e30e42 0x36f65ab81429b63) (w 0x4340c288c10d1d 0xe5c0a1826b01b6 0x36e40a289cd0196 0x36c414980131b7a)) (q (w 0x36c64a382030412 0x263c4fc8ae502d6 0x26400b80130292 0x44e089812d0526) (w 0x1a4a4c7c2f11881 0x2aec42449f98a96 0x36e65f7868895cb 0x81c3218dbf82d6))) (q (q (w 0x190c1038db49b83 0x13b403e8dbf0292 0xa4c00981490e8e 0x26408986f7025a) (w 0x36fe1378db48227 0x370e31b839f0a59 0x37161fc807d1b75 0x370c0b58dbb0cf9)) (q (w 0x1be437983f900fa 0x524381869d0dde 0x10fc5694dc3802e 0x18fc57387551b8f) (w 0x247c6e1814902ee 0x264089801309da 0x2d5c1678a5c9b93 0x13b46e4816b0d0a)))) (q (q (q (w 0x4c0898dc30292 0xe7c4e64a5d8132 0x372e32787531b93 0x1514619cc330285) (w 0xbfc5a38dcb1b9b 0x15f45364dcb8292 0x29b6165859d0b5a 0xa140a18d0b152d)) (q (w 0x373e5a681ab01ba 0x374606d83971805 0x194421f8a6d1b9d 0x193c31f854504ae) (w 0x81c31d86310c8a 0x5dc5a38dcb0412 0x44c6e180170292 0x29b652e80990026))) (q (q (w 0x372e0a182a503dd 0x374e167868500fa 0xbfa6eaca310ea9 0xaa40a14dd39ba6) (w 0x151403e8c328553 0x30ce16786950d0a 0x1d543a88d030e99 0xad42bb857b0afa)) (q (w 0x78c3908b570e9e 0x1a526ebc20300fa 0x19dc6e74dd997de 0x4345ab86810d16) (w 0x36c3a646818286 0x1a046ec4dcf8e9e 0x374c1048c331bae 0x370c52e8a6d02d6))))))))) (q (q (q (q (q (q (q (q (w 0x26400b80130292 0xa9c2d646818226 0x52417f807d09da 0x1bdc3a3807d1b82) (w 0x4c0a48681107a 0x333a089c1130132 0x203a153c4c70756 0x203c21f82f11882)) (q (w 0x3c41a585708d03 0xa4c13482671446 0x1a045f9868881e3 0x89404c880d0b42) (w 0x17042df876d01e2 0x44e096811310da 0x1c3c0a48dc90c71 0x29766a688488d03))) (q (q (w 0x29b60b58bef0cfd 0x1c2c4418b650d02 0x1bb400b80130292 0x2cca340c0990226) (w 0x10345638c8509a6 0x1c543f4820300ce 0x1c240bb843f15a6 0x16f438b880f0dda)) (q (w 0x4b4340886d0e1e 0x264009811316ca 0x4c0a48b6514da 0x19e08980990dda) (w 0x12ec06d8ab11611 0x5740a14099898e 0x4b624a85708227 0x1b6a269c15d14c9)))) (q (q (q (w 0x574150424f849e 0xb1a340c2070543 0x32c083826b0bf2 0x57430d45f98286) (w 0x2d1c31f8a67168e 0x5742e080130e8a 0x29b65658b388c37 0x2b2e190831b08fd)) (q (w 0x2b32599c22101b5 0x310622b8c338376 0x32162ce88d714d9 0x72400780350135) (w 0x18c1638af10372 0x79c1804ccf85ca 0x7926a6c15d0b82 0x2b3a0f2c15d0b82))) (q (q (w 0x1d52567c91f023a 0x359e3428d6705b6 0x134a567cacf1b3e 0x2b3c3a9827b1a9a) (w 0x2eea6a6c74502ba 0x333c3a84dc18aa6 0x1c8408e8dc10ae6 0x57453280690eaa)) (q (w 0x15a6e0cd4d0e8a 0xba4058c43f0162 0x353a6e0c11d1b82 0x9bc4cd81070d9e) (w 0xbf4219815d0b82 0x17043aa82db0b5a 0x1a1436c855302ba 0x1b640ae8a9a8d9f))))) (q (q (q (q (w 0x315c67f8d0c9a9f 0x154c5dd8d4f0fc6 0x1b646a68dc10d9e 0x186c3a280670026) (w 0x5742e08745156a 0x2ad60ae8abe8d9f 0x278a67fc0d90281 0x18c09a4d4d85ce)) (q (w 0xbf43e78d949a9f 0x315c0dd84b68f9f 0x1d7460e878c9b2b 0x3f41ed8a249b83) (w 0x38c5118dc38206 0x72404d4dc9806a 0xd46128c5300c6 0x376e0dc8c529baf))) (q (q (w 0x22326eec3970149 0x226c08e8dd71bb6 0x7344d581349bbf 0x1d4c62983f90396) (w 0x1d142e08ddf0526 0x23e415549ab823a 0x23e66e482930ea6 0x377e090811f1119)) (q (w 0x8d42ba8a910ea1 0x170465588c30e9a 0x2b3c6a687550e8a 0x23e444d888d1bbe) (w 0x186c36787451356 0x2a46033801302ba 0x2a443a98d4d1839 0x23e46ef889b111a)))) (q (q (q (w 0x186c36787451356 0x2a46033801302ba 0xfe42c389a70ea9 0x377c54882930ea6) (w 0x1d144d5868511f2 0x4c033861b0d9e 0x124a30dc15d0b82 0x10e45148d7d18d2)) (q (w 0x7340e481350852 0x47400382e5058e 0x1f46648da88d9f 0x17040ae801309da) (w 0x1704127864091f3 0x93e03e84ed02ba 0xb9416381cd025d 0x4c47c824e9357))) (q (q (w 0x31a4052424f8c36 0xb1c09a81c91452 0x1c01a82e500c6 0x154c51b48f9823a) (w 0x6ec41488130c56 0x26ac6ed82c70186 0x2a4627685c105ca 0x3a567c11d11f2)) (q (w 0x23e44d58ddb0186 0x4c567811d0e4a 0x20046b086e491f3 0x31411281c90412) (w 0x26ac16282c70602 0x1c0ae85c105ca 0x7244df4a919522 0x26ac1638301018a)))))) (q (q (q (q (q (w 0x9bc548872505ca 0x4c0ae85c111f2 0x30c57948f9823a 0x23e647c843f00ae) (w 0x9c2f9895d0149 0x333c5048331006a 0x105c21e8cdb0fde 0x30c11f81bb0392)) (q (w 0xb141638135018a 0xb9403189ab1bb6 0x1f426949bf823a 0x2a4614289609413) (w 0x93c47c8ba9137d 0x7247cc61b00ce 0x13fc1d583a91452 0x170418082090ebe))) (q (q (w 0x76392811d02ba 0x376c409887f0c45 0x4740ae85c10d9e 0x27ec11a82931136) (w 0x4c2768293156e 0x19021d5c2e502ba 0x17041d586cf94ce 0x15c0ae801300fa)) (q (w 0x26a1d5c2931136 0x724631808b01f2 0x314c03189ab1bb6 0xeac07cc2931bae) (w 0xa4c44d8ab700ae 0xeae08e801302ba 0x19c0e68ce71319 0x8cc163815d0b82)))) (q (q (q (w 0x193a0e6c11d058a 0x81c328864d1646 0x8d40e6826f0602 0x5742e08013058a) (w 0x13b41728ba9023a 0x5742e086cf0026 0x23e41d5801300fa 0x3a0e6c61b00ce)) (q (w 0x226c39f8dd71bb6 0x184430980488d9f 0x17046ed8dd70622 0x92c092829f02ba) (w 0x184636783f91136 0x226c6eb8ddb1025 0xe5c4e646118c22 0x26ac07b80a50c27))) (q (q (w 0x4c03e84ed00c6 0x5742e083010406 0x4745d4861104de 0x29fc3b046118026) (w 0x5742e08ab7046a 0xd5451446cf89da 0x4d407b80a5003a 0xb9403189ab0392)) (q (w 0x1d94367826f18a6 0x73430887250ec6 0x47447c83ab1752 0x7630d801300ce) (w 0x4c07bc15d0a1d 0xd560ae8d64839b 0x2af21d5c1cd0c35 0x143e0ae85c11482))))) (q (q (q (q (w 0xb1c0ae81bb1992 0x356420c88a48c23 0x2824287858102ba 0x34400450f8c22) (w 0x315c5ca823f1782 0x13b40e48bd5058a 0x321421b82c700fa 0x170450486118dd6)) (q (w 0x299437546cf82ba 0x143c36782e702ba 0x186c009807d0756 0x18421d5c24f003a) (w 0x143e16282251472 0x1b92308c15d129d 0x154c0758cfb1526 0xc0428782030412))) (q (q (w 0x9bc55a83550c22 0x1f40ae85c10756 0x93c00e861b0026 0xd5603e8112849f) (w 0xd5408580d70289 0x363413b82710b92 0x1a9436d86871b3a 0x170412787230eb2)) (q (w 0x4c30d807d02ba 0x282400940d7803a 0x19ec41c8dba849f 0x93c36f869b0daa) (w 0x4c03e815d0b82 0x93e06b801d0c36 0x1b6c6758a611b31 0x5742e080d7049e)))) (q (q (q (w 0x74009861b00fa 0x9ac0118dc281af 0x1a02011c0e31446 0x189c31e824f85b6) (w 0x1f455a89e284ef 0x9dc40943558026 0x2ac458484fc84ef 0x75c48e80590757)) (q (w 0xae415081d903a2 0x21c13b83550596 0x4c03e8ab5156e 0x29f4315427782ba) (w 0x17046a687e30c46 0x8d444d8d4d1a5a 0x57400984ed156e 0x1f455a82770526))) (q (q (w 0x8c44d861b0026 0x19c00e80d70526 0xc9c222842684ef 0xc9e18f8329063a) (w 0x1a44194c61309f9 0x17046a485ac86ab 0x143c19487948a1f 0x22f2194c15d0b82)) (q (w 0x7441948cfb0a96 0xb1c1658a7703b2 0xc9c0078cab0372 0x2adc11a889b0b82) (w 0x13b403e8023156a 0xf82194c15d0526 0x57400985c11246 0x19c13b832905ce))))))) (q (q (q (q (q (q (w 0x35c00e861b0026 0x5742e0850a84ef 0x1e6c2ba89768653 0x32ac1948c1d1b82) (w 0x2adc11a800f0bc6 0x1704033889b0046 0x734193801302ba 0x186c00e80d704ee)) (q (w 0x1e6c16d81aa864f 0x9bc19482ab0d2a 0x9dc0ae85c1064e 0x9dc0e68587003a) (w 0x286213bc0d70c36 0xa8453b8cf70406 0x5742e0876505b6 0x2adc11a8d4d09da))) (q (q (w 0x226c01188090242 0xaae343815d0526 0x7ae0ae85c103d5 0x81c3af8da10c81) (w 0xaac29d81eb0412 0x35c13b87250d0e 0x4c033861b003a 0x266c36c401d82ba)) (q (w 0x7ae16581dc81af 0x9de3ca85770dfd 0x2cea155c221153d 0x81403c8075021e) (w 0xb440a281410356 0x1b643aa80df1462 0x1bcc38f86a30e92 0x5c0ae85c10026)))) (q (q (q (w 0x940734327803a 0x1d42073c103013a 0xbc46a743298af6 0x362406f895307c3) (w 0x19c19386d9087e 0x5c0ae85c10026 0xe0c5634327803a 0x29401281d50206)) (q (w 0x33ea1c1c035013a 0x15c2287c5531b22 0x14ee56383310936 0x184600980f7064d) (w 0x170417f8a6512fd 0x1443e0461382ba 0x186e05280a1006e 0x18c09a82cb0c25))) (q (q (w 0xdc63480e68c27 0x39e21e8a29158e 0x184c0e880c51001 0x18c07381350262) (w 0x28a40e3857081cf 0x4bc0988ac703a2 0x24061808b1122 0x39e03180e7000a)) (q (w 0x5742e088dd0269 0x1bfa0e3c26f00c6 0x170428787951372 0x10e42328d3502ba) (w 0x57407381c70852 0x39e009807d09da 0x28f45868b171661 0xc6c005800d063a))))) (q (q (q (q (w 0x71e1908007063e 0x19c6d2861101cd 0xc9c0e3801302ba 0x39e2e0801d002e) (w 0xc6e0ae85c11b11 0x10fc18d81cd07c1 0x4c033832701ce 0x412073c01d002e)) (q (w 0x14ec19680c50076 0x2f43eb4105958e 0x4140628d06839b 0x4161498ac70a76) (w 0x5740098ae70c7d 0x2aea18dc7550de6 0xd41c18103072e 0x106c212888d01c6))) (q (q (w 0x1c84149811b022e 0x210c3a7432780c6 0x1bcc0ae80130707 0x10e406281308a1f) (w 0xa4c29d850e8873 0x2004287453b8e42 0x14ec21e813503a2 0x170403183270872)) (q (w 0x1d5418d872102ba 0xc6e073801d00ce 0xd6c4ec82650205 0x15bc29b833100da) (w 0xc9e1498ac70ae2 0xd6e17884431679 0xd6c193855917bd 0x1c84221c29305e2)))) (q (q (q (w 0x39c00e80670636 0x4143cf8db48637 0x1f4276829302ba 0x153c4dc41058026) (w 0x18dc3288bb70c8e 0x7441508681123a 0x13b42e082cb03b2 0x19409a450f8026)) (q (w 0x4c08280f7087a 0xb4434040658a1e 0x3431e88191026 0x4c03280070016) (w 0xdc4d6810280cb 0xa4c0ae8ac70662 0x3a07bc01300fa 0x1e041cb85f50c36))) (q (q (w 0x1bfc4dc854f19f6 0x74453b88010f2a 0x30c09a82cb03b2 0x10e407b8891087a) (w 0xa4c0ae85c1156a 0x18c009807d09da 0x1894101896881ef 0xcdc150861d072e)) (q (w 0x26e4168854f19f6 0x2c00688191026 0x13b40ae85c1000e 0x192082c01300fa) (w 0x109a032c10501ee 0x110c18f831d157e 0xc6c03e8065087e 0x574009806701ce)))))) (q (q (q (q (q (w 0x35a032c01d002e 0x2fc206bc15d16ae 0x35c03e8d971b56 0x7400b815d0026) (w 0x93c33e40d780ca 0x18ba073c7050c6e 0x21f434080f797de 0x5740098b4701ce)) (q (w 0x1bcc6b3889881cf 0x2f7a127c15d0b82 0x15c42b7834b0a66 0x80c14988010816) (w 0xb6c53b82a10dfe 0x5742e087050cfa 0x13b444c81050026 0x170400980e7049e))) (q (q (w 0x13b46de40e782ba 0x49c227410582ba 0x19f41cf868112e2 0x5742e086f30c6e) (w 0x251c10380f6849f 0x4c5a38105049e 0x367a07bc15d0b82 0x1f42c2424f89da)) (q (w 0x1bbc37c86f30cfa 0x3dc0ae85c10d3a 0x3dc1278db10026 0x35c149802301ce) (w 0x1704009806700ca 0x19600e801702ba 0x32ca06bc15d1b2d 0x1d4c13d84d303d2)))) (q (q (q (w 0x1baa073c4ed0db2 0x5745188dd51992 0x1d5411589e481ef 0x78c38f86a30e92) (w 0x81403c807d00ea 0x3de07b815d14ca 0x39c07b82570dd5 0x1f9c00b801301ae)) (q (w 0x3de13d81e481cf 0x1d4a0f1cad3123d 0x37c0ae8b4d01ee 0x7963f38bba81ef) (w 0x1b9426389110b39 0x7942be8d930dc6 0x79641c815d0b82 0x15f43738d030dc5))) (q (q (w 0x1b9431a8bbb0af6 0x7941018209040e 0x78c07b86d9038e 0x170400980d7087e) (w 0x36bc07387e7002e 0x1e3206bc15d0026 0x3740a240e791ca 0x79c0ae8a990b96)) (q (w 0x44c088810f1522 0x574168847103ce 0xb3c58e859c81ef 0xbc408241138596) (w 0xa8410181e70802 0x3dc3aa8d770226 0x1a8c3a487210ea6 0x13b422c86f30e3e))))) (q (q (q (q (w 0x12207bc0170026 0x92c0ae85c10a5e 0x36fc5da404987f2 0x157a082c07d02ba) (w 0x371417b82dd0492 0x1bbc34e815d0b82 0x44e10283f90df2 0x71e1358d7b0b95)) (q (w 0x51406580dd01b2 0xa1454c81e38286 0xbf40ae807d04de 0x124082811303cb) (w 0x1be437988470e06 0x5742e0869d0dde 0xa840ae82a88093 0x4c03e85c10b5a))) (q (q (w 0x44e21f83e0820b 0x41c15082d10f36 0x33ec1cf864f0286 0x5742e08dd3020a) (w 0x416009875300fa 0x1e6c4e683971489 0x1f40ae85c104ae 0x4c10487930406)) (q (w 0x7a667c844c83cf 0x2cd40a18111148e 0x1e6a115c15d0b82 0xe6c27e822b09aa) (w 0x1e4c0f38cfb072e 0x1f408282030412 0x1cf43bd86af0ea6 0x4c024815d0b82)))) (q (q (q (w 0x79e263874c820b 0x1e42fd8d0b19fd 0x36d4351871f02ba 0x9bc14485c90306) (w 0x1a8c0ae82cd176a 0x4c2e082ff0e92 0x5746e5407982ba 0x4c03c807d05fe)) (q (w 0x79a03cc15d0b82 0x1d542d684010afa 0x80c2e082cb05a2 0x151412b41e78e42) (w 0xad405685fa8457 0x2a640d78b2b03c6 0xe5c13782851b9e 0x5742e084510356))) (q (q (w 0x1c7c104820307f2 0x373a0d5c7490d46 0x15f43a8874d054e 0x8ac3aa81ab0af6) (w 0x1c843a7863f03ce 0x81c10482030a8a 0x5742e08dcc8357 0x15145dd41e380fa)) (q (w 0x1df43a081e483cf 0x8ae0ae85c10d62 0x7960ae85c103c9 0x1aa43558d030d59) (w 0x1142124c6a10c62 0x93e39a87311afe 0x7943bb8dd10ee9 0x15dc1158249049e)))))))) (q (q (q (q (q (q (w 0x78c0f3857b0afa 0x80c10482070356 0x12408283f900f2 0x5c03280d701ee) (w 0x17040098067003a 0x944662401d82ba 0x13b45408db48093 0xabc0a1406580fa)) (q (w 0x2d3203cc5a903de 0x51206bc747198e 0xa4c03e84ed0bf2 0xb2c00980d70dba) (w 0x27b206bc01d0e8e 0x53c17c8689023a 0x1d1c276807d01ae 0x1dc4165801d0026))) (q (q (w 0x35a400940d7803a 0x2ada07bc01d0eae 0x226c08e805701f2 0x15e00987470526) (w 0x48455b8d4d1aa5 0x190c02b8dc9102e 0xa4c44d8757197e 0x203a02bc0130e8e)) (q (w 0x19c07b80571b16 0x35c00e87710e52 0x35e0838c5680af 0x154c07bcc550025) (w 0x10fc64240f98eae 0x1b7407c880f05d2 0x15c0a786890ee2 0x376c40b40f9803a)))) (q (q (q (w 0xa4c44d811d1bae 0x53c3f5868901f2 0x74033877100ae 0x2144511800e80af) (w 0x15142dd80f681f3 0x15e00e875700ae 0x3de57e8ba90ee5 0x4c1628cc90dba)) (q (w 0xb9408e87470eae 0x4a082c01d00ae 0x35320d5c01d1ab6 0x8c40b81e38242) (w 0x1dcc14981e59136 0x7920f3c68905b6 0x1db4104830104de 0x15e4263876a83cb))) (q (q (w 0x8ae11a876f16de 0x8ac124cb391aa1 0xb6c3b981e703ca 0x1daa0f2c6890b42) (w 0x1dbc1638579038a 0x3e440b82350242 0x27fc394889b0046 0x7403381ab03ca)) (q (w 0x1dca011c0130b42 0xa4c55b8afd05ce 0x264c3b541ab8026 0x109415d82bd0aea) (w 0xb9c2d38cd70ee6 0x8c6ad81ab0ee2 0x1d5c0098747020a 0x1daa011c057003a))))) (q (q (q (q (w 0x1dca082c5750376 0x47416381050162 0x2c441d82588163 0x169c03382c5044a) (w 0x37c17286dd023a 0x53c34487570dba 0x2c600e80570046 0x47405880f71231)) (q (w 0x15c011814f0d12 0x1f641594023803a 0x2c643685ac80af 0x154c07bc80f0b59) (w 0x13544b1876c820b 0x41421f82f10b3a 0x154c664814f0d12 0x3da082c4ed0dba))) (q (q (w 0x33bc2e440f789da 0x81406e81431a16 0x21b43b88065169a 0x1f439386a70ece) (w 0x1942218db880cb 0x41403e872901ee 0x1d5c01186f70e8e 0x1960338013003a)) (q (w 0x81c3b68d310c85 0x6ae39482030412 0xb4434484430ee5 0x1dbc0d582ff059e) (w 0x20f42a7854b0ed2 0x41439480650b46 0x1d5c01186f70e8e 0x1960338013003a)))) (q (q (q (w 0x6bc595899503e5 0x229421c89ee83cb 0x3dc3a341e780c6 0x2c207bc01d0026) (w 0x13b439480f70886 0x1d5c0118747020a 0x53c34480670026 0x1daa07bc01d00ca)) (q (w 0x18c09a81e70fd2 0x17d40d58a291016 0xa4c3b4876f00da 0x3dc41e854f0a96) (w 0x1940a787eb0d12 0x19c3a3807d020a 0x1bdc3ab87290026 0x190a032c01d0046))) (q (q (w 0x824103876d1a06 0x1e207bc7290406 0x1dcc07b874700fa 0x1dac2bd876f0aee) (w 0x371c34440798afa 0x1dac3b98079029e 0x1bdc032857d0aee 0x7600e80130046)) (q (w 0x2202011cc6b0add 0x310c5ca4065958a 0x3431140798a62 0x25943b140f7800e) (w 0x66430741058bc6 0x13243d541ab8be6 0x1e542ba8788840f 0x93e48f85ac8457)))))) (q (q (q (q (w 0x9ec128c3f90ac1 0x154c3d742578b82 0xa261cf8ce0850b 0x1d4a150c4c50d29) (w 0x16b2153c6d904f6 0x20cc3b242a988b2 0x1d6c2a886da855f 0x152c3c140eb81d6)) (q (w 0x1a1a17cc8970eb6 0x76427d431b93f2 0xd2e0eb8130866f 0x12da142c4530509) (w 0x187c28e43e18396 0x2e5417c44718a36 0xc7451e44c5976e 0x13b449044d38642))) (q (q (w 0x1254032450f8e8e 0x14ee0ec84b680cb 0x15662988d6b0645 0x16b22c2c8270b59) (w 0x272c3ff45f99106 0x31022fdc495098e 0x101435b461185ce 0x17162e2885e8c27)) (q (w 0x171438d83f907d9 0x1c3438580df16fa 0x15d42bc871d0e32 0x154438a85f30c26) (w 0x171635b8713031a 0x101636984050e25 0x1c642bd8b870dd9 0xfe438d82851686)))) (q (q (w 0x1c3c3858b7d07da 0x37c389855109d6 0x184e38684050da6 0x37c0c6855104b9) (w 0x89414285228c37 0x2df41f783b50c36 0x1c64386870b01be 0x1014309871d0ae6)) (q (w 0x1adc275870f0b8a 0x7436987130aa2 0xfb42248ce0850b 0x2d943868b7d01be) (w 0x1b4c38985510e16 0x7435b82850e1e 0x50b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(9,1425454),(10,8295777898883607280199393268129810),(11,12886425686),(14,105564794462273),(17,623997043402050974995499638963),(21,1094477526137757831),(23,1044962122311057582),(31,1135009921240342615),(33,12483739734),(36,4390680905253208326191),(37,6494024117452704669832),(42,129207784136843),(43,55617339760076063580045335),(50,75264524642109965886406809),(51,105564794527897),(54,1121523314298642585),(60,1139547611231387835),(67,11678122127),(68,486447590205251631),(73,114908562792582),(75,128658296397871),(76,9335137998011658223760),(85,106115422945456),(88,1116998268892397678),(93,116009685147786),(96,63475173277808086433841299),(99,8966153550553824026798),(107,15906332699),(109,1139543212648169648),(115,9150639005139001606187),(117,15436529783),(118,562985691508981786),(120,75264524425910794151272601),(121,1121530462466408600),(122,131950053400672),(123,133053994319986),(124,58639839069355527435075730),(130,16644980855),(132,102816082436238),(137,1139498677192310929),(145,102265051635847),(149,55617339958289979032076423),(150,1121528813870317752),(158,307039356319737415769300418588),(169,9663946777),(189,391856601444909081),(190,576527830432407599),(191,2474736252199820223822533891538984),(192,133605830877331),(193,1819509228529057826),(195,138550948839510),(197,106115422896282),(199,1134986279256858705),(200,1094478076094898330),(210,102158585702496302587871302),(213,8634098644228005576842),(216,1139532215182966941),(227,4516151380933638034257347990114923597803929606),(230,828762947153240211),(241,16980074635),(242,3732416490002582071047462683271182),(243,4766861491513732542969203263742097),(244,8275540068722560238990303519326240),(245,1062946280492335165),(259,1085496716571312273),(275,307042983687564127608225726498),(276,76473265800575191408574496),(277,1135039063197180016),(279,563008781253206045),(280,11289920815357093109778),(289,4058639516323945988113),(291,15772238001),(292,139100838912178),(294,52896777248792998891159584),(295,1053912689737121839),(296,38690090871215908446724152),(298,563013179299782685),(299,36574359943371621388525623),(314,9335169527061703123170),(315,1135039059975954544),(319,11677646863),(322,1035933479626719385),(324,3800466176182080118798),(336,9150404801458388541468),(337,837757502158413910),(339,1116992768381034553),(340,1080934287501344815),(341,132506923630737),(343,138550679928951),(351,78620920307744),(352,6936818042713054355603),(361,5050921701201273946418165000290474),(366,307039355139028688265290203164),(380,16242229367),(392,80273610948675),(397,133051376918556),(401,139104597450940),(403,5132066185525811697936642084176025),(404,133049161990203),(410,4353868498393367126038),(411,132506721951920),(414,576527830231138359),(415,132504641470601),(416,13423403142),(417,15436669062),(418,8929066404872709161106),(420,7301964598591474088643648282755110),(421,8117418660733243310228),(424,127008761258150),(426,2631727518135468214946437746359432325957386254),(429,16980222109),(432,1486246156249423882),(435,128656552321162),(440,4501501008774590865485),(444,562982942729912346),(449,72540161214212686892884000),(455,4722875442959758254112),(465,9335137998562622046379),(469,1085497266192908432),(472,16107839632),(473,117112015749264),(475,6493974576207536177288),(477,1522279351851835410),(481,133055135768722),(486,131957100691567),(488,4612194972466428485649),(491,72542264228618128427761696),(494,864770297587687439),(496,129758144512189),(499,535976189177888782),(512,9335137998562622144688),(516,10201538649),(521,16644776088),(522,106113610784913),(526,139103993299131),(538,132506923581645),(540,7859033637662647066764),(544,55617339886204340199088142),(545,5132066182503202000994889324798105),(547,139104597401788),(549,1085497267400867984),(555,9335174031210683621558),(556,16107036719),(557,128651115544635),(559,132506923434129),(560,16242229475),(561,16242262243),(562,508960090381475872),(563,129758144315567),(565,4722911471756173189152),(568,1099011914909302966),(576,8744747586220979339412),(581,133056611369071),(582,1085494517279621265),(583,1139543212648243401),(584,7158165463547868733606),(585,9187564032779745771696),(595,792729753094332555),(596,1085497268072161446),(600,9335169497371264868506),(609,436896998114123801),(610,76473745654671267843145847),(617,1925315),(634,1085484072456175761),(645,623996738956680505276966297632),(647,3948035609776886243366),(660,76473745668185918036304066),(661,508960090112655377),(662,53332220182593),(663,563003285641371677),(668,1139547061408899260),(669,129207784415402),(683,316950433453568352311151394848),(684,1139547611231822055),(692,75264192600716640590872729),(703,15053101678128404447290),(706,7084369449813581611072),(707,1139547057717436570),(708,837770698042949747),(710,9335174027360312295618),(711,70376462573671),(712,76473598085222827482857642),(713,136355885326525),(719,9335151509361906958493),(730,833234654902837280),(737,14351864145614343323654),(739,14499438098204019736582),(740,1747451634491129890),(741,14942159955973048975366),(742,15089733908562725388294),(743,1842027226665910306),(745,136347495292943),(746,1769969632627982370),(747,563014832191529019),(748,1135007169910759478),(749,123615875086320927827533838),(750,14905527725538728034362),(751,846779546028261515),(752,129204428857486),(753,136355683164247),(754,9039963059142195110027),(755,139102986404011),(756,1058442681200525451),(757,7449960534),(758,3186995),(760,15772180667),(761,15705358563),(762,1040432681274515591),(763,52779712512022),(764,7084333421016562712640),(765,76473745668184818658894018),(766,14942313105852063088706),(767,15052993570294320398402),(768,1116992773347090489),(769,1139516821147631786),(771,19608425380136932850978873927885439042),(772,133606435250378),(774,1139516821147566234),(775,124804368777350),(776,9335174026812368314550),(778,102816149790862),(779,1040455772226904199),(782,1035908187906162790),(784,4464575972337149952047),(785,1089951383434608754),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,1053922586415644778),(793,132506990739645),(828,1012658830855501811504606494726),(833,5608247094854921150512),(844,1121502422705299616),(858,56221470655545737980010554),(865,1094503914618151051),(867,1121529913046376658),(917,47832715468825),(974,783705507583754289),(976,106115221397657),(977,508960089509019718),(978,15435964527),(979,121510599205058),(980,9003105606937009897651),(982,4722659247634904252433),(984,102816283074587),(985,1094503917638443206),(986,562985691509047322),(987,576527830432489575),(988,4464621029226963206169),(989,6161744005855139651682),(990,15839617219),(991,119311240405195),(993,103366643826845),(994,1058448728514674830),(995,4058747597217511890986),(996,828762948495417479),(997,1121502421899804825),(998,103366643761179),(999,623994321104969183787210891296),(1000,8855139778499468304443),(1001,38690090871222505516490808),(1002,9335137998014409965762),(1005,15089733908563463725062),(1006,15436030071),(1007,1116998270905163831),(1008,16644882551),(1009,139103993028762),(1010,136351656632407),(1011,16644489335),(1012,481917598943272974),(1014,106115422945434),(1015,8965991420966902775942),(1016,1062978716488294539),(1017,132506923163787),(1018,30238717452302),(1019,53330005139470),(1020,16980541611),(1021,4722929468561154310176),(1022,8523269561548874842287),(1023,1139543212648366288),(1025,9187564043226314105007),(1026,1139547611231568050),(1027,1121530463808848073),(1028,80273610948694),(1029,106663165255814),(1030,105565599572026),(1031,16913006721),(1032,86322065752122),(1033,1134987379708313724),(1034,864771402066083904),(1035,80273610948704),(1037,106115557163168),(1038,12953518240),(1039,130305081442464),(1040,139102986444960),(1041,1040432131049119914),(1042,138555109113975),(1043,105565331054656),(1044,819735405792378934),(1045,96768768458891),(1046,106115489980576),(1047,139101174358176),(1048,1116998272918667321),(1050,1040432131183337622),(1051,139103053611202),(1052,136351656386614),(1053,1116998272918749241),(1054,16643973216),(1055,33248743951704575952740366),(1056,132505111371936),(1057,4612194960923368480800),(1058,139101174366368),(1060,1139547611231617208),(1061,103366643761291),(1062,106115422945458),(1063,1139516821147631770),(1065,132506923581627),(1066,1062978718233223343),(1067,1117025761380720704),(1068,1116998272918937664),(1069,133053792837696),(1070,1085473625686343855),(1071,1139547611231699122),(1072,1094504467595583658),(1073,9298280537558256320614),(1074,1139547611231748312),(1075,1121524407836917846),(1076,16913465473),(1077,16644964481),(1078,16644571265),(1079,136351656714294),(1080,869282697335013422),(1081,1094477525197996179),(1082,139104395731104),(1083,131956831969391),(1084,4685726898013906062843038862606392),(1085,1040432130981970062),(1086,1134992872366907451),(1087,576529479699947630),(1089,105564794118208),(1090,15503745190),(1091,6604483882421463040082),(1092,7084081197443707306006),(1093,15435948118),(1094,80273610948686),(1095,1053905541636317280),(1097,1117025214578606256),(1098,132502963167313),(1099,16241320039),(1101,842274297670213779),(1102,132505715417264),(1103,131957100232815),(1104,129205569806490),(1105,128654538301536),(1106,15772238013),(1107,4612231017210057261081),(1108,562985691307573277),(1109,132506654998729),(1110,38690090871222504845148185),(1111,517946946456313882),(1112,842261651407437968),(1113,37783433377478385054007338),(1114,48384350666807),(1115,36876591452328370553446455),(1116,6604483882421530288226),(1117,797197610338566158),(1119,6567734513308464062525),(1120,4058765613814977445902),(1121,12550815898),(1122,2028448957264014187361744988487686),(1123,247607957051741242705001398278),(1124,5030614519799075785219332650205270),(1125,6161744005855072501830),(1126,134702188167317),(1127,386275982495389228777662054417),(1128,4612122911024099860497),(1129,4464643538426188316697),(1130,53199193063047703353057306),(1131,1139547611231649980),(1132,797207507151323168),(1133,806209208243904534),(1134,851250702679736352),(1135,752166012715458582),(1136,797207507151290400),(1137,307039356319732912169673048092),(1138,9150422825756194070571),(1139,4722911482202070376473),(1140,6272586602632224104499),(1141,4612230989720387510304),(1142,1085497266260017296),(1143,129207784038539),(1144,463901001410535438),(1145,4722911454162376327200),(1146,1139543212648317098),(1147,4722659249284775673885),(1149,517946396499173414),(1150,139104597278781),(1151,1139544862318485724),(1152,1116999922856960055),(1153,531455546046693401),(1154,4353949547791953354774),(1155,133049162055739),(1156,12685009038),(1157,134706416476306),(1158,1085497268072218825),(1159,56826413369847950181064742),(1161,131951059804241),(1162,1135040155125456974),(1163,103366643802259),(1165,1139544860908855483),(1167,15704383535),(1170,7084252354570109820987),(1171,9298280542512233455817),(1172,100615380688935),(1173,9298280542513307254996),(1174,62127709175825),(1175,684627416971264024),(1176,9150454358654328242328),(1177,1094477526070509718),(1178,4169459582458442948622),(1179,43525498965730549813264398),(1180,1094477526070542490),(1181,106115422830746),(1182,9335169527061703000269),(1183,1139547611231781084),(1184,38690090632498186805313553),(1185,563014832325771329),(1186,1135043461848514738),(1188,553978492321464352),(1189,4538335941879778246681),(1190,819750799357165583),(1192,16980541660),(1193,10402136086),(1194,47830903504921),(1195,1094498968359362743),(1196,436896997308817433),(1197,576527830633832558),(1198,127007620407462),(1199,391845605321973785),(1200,544971293066723360),(1203,139104933011676),(1204,1121528813870252208),(1205,869298094524833945),(1206,626472924403067052012930138306),(1207,8892375597952794116272),(1208,43432856993809),(1209,32437740740630),(1210,316949224417041257691416559641),(1212,576527830633791591),(1213,139103993348301),(1214,9335174031210079281335),(1216,129207784259723),(1217,995365892903272480),(1218,436884902009831449),(1219,4353827965996116664345),(1220,73753441059932999191552022),(1221,43432856961041),(1223,139104395952285),(1224,869297544769020057),(1227,53332152631321),(1228,138554908754137),(1229,47832447057946),(1230,4353895520541424082966),(1231,139101174431920),(1232,576527830432489579),(1233,8596714223584733315142),(1234,85217989885977),(1235,4722929486155286315037),(1236,4722803380417313636369),(1238,10133700622),(1239,15435948079),(1240,1094477526137757862),(1241,9187564043226314383554),(1242,1139516820946133145),(1243,96218677125262),(1244,576529479699906619),(1245,9335137998015349522633),(1246,9596829718),(1248,127008760971407),(1249,4464621029227030503494),(1250,576527829895536727),(1251,553978492321464349),(1252,9298280542513307263160),(1253,76473745668182069678317762),(1255,139104597016753),(1256,869297544366366874),(1257,8375353294700285845542),(1258,6752197464743073595478),(1259,1121523865061171353),(1260,1035929081647349934),(1261,531478088182710297),(1262,128655075172406),(1263,616559428347311871236395253830),(1264,846779546028163211),(1267,4353895520541424107599),(1268,391843407305375761),(1269,1094490721619607746),(1272,9298280542513911234761),(1273,8523413676186859257991),(1274,1044962122311205058),(1275,1121530463808970968),(1278,30238717460505),(1280,9335174031210750476482),(1281,1121502422638190770),(1282,9298280542513844240568),(1283,1058448728716075162),(1285,544999334170386520),(1286,977351494393888800),(1287,616567892008640794358029500486),(1288,1094503917571096746),(1289,136347495047183),(1290,563017031550378094),(1291,139104530301141),(1293,1121528814205984976),(1294,463919145969926223),(1295,544971293066526745),(1296,9150422813659485626426),(1297,101167352135815),(1298,116560246309013),(1299,576527829895405623),(1300,121509458231453),(1301,97318524026966),(1302,126455515504777),(1303,1085489020191482032),(1304,562985691509030944),(1305,1085473625417711761),(1306,4722803379867624931353),(1307,576529479699906667),(1309,837769594638655542),(1310,15772434634),(1311,576527830633791575),(1313,544988885588344857),(1314,139104395854000),(1315,123615875086320927827410954),(1316,9187573055923462799573),(1317,106114684551325),(1318,9298276039462093471922),(1319,43433863675930),(1320,72846488431803294284185632),(1321,12507189738243388162054),(1322,576527830633791543),(1323,47830702178329),(1324,47833118097433),(1325,8597223194669492920498),(1326,76473745663677917744791705),(1327,864786790261981206),(1329,1139540462862344379),(1330,47832447057934),(1332,9150404781668655431706),(1333,66526292623385),(1334,9335142502711602667702),(1335,10133700634),(1336,55617339859182742434865184),(1337,576527830432489551),(1338,7158129430352400441490),(1339,4722875425365692899360),(1340,15089733922307694616582),(1341,9298280542512233480376),(1342,576525631207882859),(1345,576525631207882811),(1346,132506923409578),(1347,563016478237302816),(1348,106115422879904),(1349,132504104689824),(1350,4464621025927757037585),(1351,47830903496718),(1354,75264635254966529005322272),(1355,117269494144196338226946082),(1356,122105197422654854925770786),(1357,85217990074400),(1358,9187564043226314244290),(1359,132506923630768),(1360,103366643630131),(1361,66498742345056558871937164),(1362,828762948562706567),(1363,1121502422705299632),(1364,1139516820409286813),(1365,1085494518957547718),(1366,1085473625686147217),(1367,132506990485703),(1368,132506990485680),(1369,73146875099735434166681735),(1372,1094504467595583677),(1375,10402136078),(1376,12550750365),(1377,139100771664029),(1378,1044962122311344322),(1379,1121515617918664857),(1380,139103993299146),(1381,15571148995),(1382,1089974476467519658),(1384,139104060407965),(1386,133605831155925),(1387,792729752825897095),(1388,129758144053387),(1389,1121528814138876080),(1390,1085463728873414798),(1391,1058449279075868826),(1392,12550791325),(1393,436899747295928345),(1394,626472924476619782294614966304),(1396,1094503917571219669),(1397,132502896590990),(1398,11745411214),(1399,1085463728604979342),(1400,1094478076094660755),(1402,8966176092743431454914),(1403,73450582312183234219262006),(1404,103366643761299),(1405,132506990543037),(1407,4169256924873861890073),(1408,752161614132011022),(1409,8596714223584733315110),(1410,69823804902845401987997718),(1411,1117025214578606255),(1412,114912589840528),(1413,873796744135131270),(1414,8966135548799832473746),(1415,4612194960923368357905),(1416,1040432681274695830),(1417,752166012648308758),(1418,132506721845419),(1419,8523413684433464967302),(1420,1053944573828915243),(1421,1040450824424702118),(1423,614076294640081469416294187040),(1424,6862837375892594237487),(1425,68727597850734),(1426,292187098568775833105761493039),(1427,132504104689848),(1428,35667554925223303713710118),(1429,4501487472134567903279),(1430,127008760782983),(1431,6863008498384783015950),(1433,1139543212648169617),(1435,3732416490002581859377729702846506),(1439,36876591452328371157786674),(1440,1121528814205796553),(1441,9335174031210683580598),(1442,819734303528853558),(1443,9664061455),(1444,6494042137344879288352),(1445,508960090113040416),(1446,43433863675926),(1447,48384350765111),(1448,12886081569),(1449,129207784595643),(1450,1099011915513610422),(1451,102265051004955),(1452,1080966175620202523),(1453,76168082596386719910182944),(1454,8855256858896579870752),(1455,1080963972033069088),(1456,132506923581610),(1457,1058470169796755610),(1458,105557411618831),(1459,8929021365024385925136),(1460,7158183480145401471146),(1461,873801694353686703),(1462,1139547061408850107),(1463,1139547061408858300),(1464,8892204438074390962322),(1465,824256600088977543),(1466,7158178970498392998043),(1467,4722803382616336891921),(1468,127008760971398),(1469,1094503917571063974),(1470,1035933472713662528),(1471,1094503917638443174),(1472,127008760971335),(1473,1139543759182545066),(1474,1139547061341700271),(1475,139103993348283),(1476,139103993348271),(1477,102816082509966),(1478,4169459600052776476686),(1479,15704383574),(1480,1139543212648366256),(1481,846779544618786955),(1482,1139547611231781052),(1483,1058470170803527855),(1484,8375371309099063795754),(1485,1040455770549117063),(1486,96768768532615),(1487,4464548963385379913745),(1488,1139540461520175292),(1489,55012581810496695578968118),(1490,132506923581615),(1491,9150404781668655554592),(1493,15906234534),(1494,134705611301043),(1495,1139516821147680944),(1496,553996086386753568),(1497,544988887064903712),(1498,436884901741330464),(1499,1121528814205984944),(1500,96768768688143),(1502,9335174030111037694146),(1503,4538335941879778517017),(1505,1094503917571219657),(1506,75264155684704996470218931),(1507,1121502422638190768),(1508,136355549880529),(1509,76171514204269011489194167),(1510,1121502422637977753),(1511,16644243545),(1512,134704335896755),(1513,83569393999950),(1515,1053925882802675799),(1516,1089954680358510679),(1517,139101174431919),(1518,96768768655499),(1519,1089973376754573478),(1520,106115490054319),(1521,106115221422237),(1522,106115154288793),(1523,30238516133913),(1524,58639839069350577686372486),(1525,132506923163790),(1526,819740898048262171),(1527,32437740740622),(1529,549474892626935837),(1530,563017027590438941),(1531,102816082436235),(1532,977396031527518352),(1533,563003285104230429),(1534,549504033309335631),(1535,4612235521359776063517),(1536,68727396507755),(1537,544988887132012576),(1538,72846488431799445993488416),(1539,508942495779250208),(1540,828762948695752718),(1541,576523981604872279),(1542,9150454358104572559512),(1543,138548935098401),(1544,833234654902616093),(1545,75264524642100620440240272),(1546,9150454358654328373400),(1547,702640713217220636),(1548,130303940485286),(1549,601696894284350887331099623488),(1551,8929260061856313491623),(1552,1135033558256771143),(1553,74962293209700666021634215),(1554,101167351849095),(1555,75264635363083714307678358),(1556,7158129430351393734795),(1557,1117024664487215270),(1558,36574359938868021761269782),(1559,79172421288017),(1560,1135040155125456982),(1561,1090000315057922230),(1562,129204428857510),(1563,846779545692528779),(1564,465521978879489530049099808910),(1565,1121528811319943351),(1566,1085486821436424344),(1567,846779546229465235),(1569,139104597418171),(1570,106115422945455),(1571,9298249016208954138736),(1572,4612194978516896579613),(1573,123615100178949695544115210),(1574,106115422945440),(1575,73148720008334385469538471),(1576,102816283967627),(1577,102815746990234),(1579,15906332826),(1580,8670811983992216232071),(1581,1094478076094898346),(1582,64877025058838),(1583,139104060145819),(1584,9335169523210190807223),(1586,614091408353126369484686082135),(1587,869292045667369112),(1588,136903225057464),(1589,9298262511619103187123),(1590,102816284008587),(1591,824254950485901447),(1592,132502896591014),(1593,103915594236043),(1594,842270998262898835),(1595,842274297670353043),(1596,1139547061408465073),(1597,129207784317098),(1598,1040432681274720431),(1599,4722911471757045719072),(1600,1135044011537268920),(1601,53330676514872),(1603,1035927975088218151),(1604,4243237584543737667631),(1605,9187564043226314096814),(1606,132504104698040),(1607,139104395731128),(1608,495422350444249105),(1609,1139547611231748280),(1610,8892285521561394888849),(1611,4243215040154167599151),(1612,139104932995265),(1613,1121523315305423032),(1614,9187582063123052830896),(1615,128655343706227),(1616,1089997561647743031),(1617,12215058455),(1618,517946396499173398),(1619,544988887400448032),(1620,102264782405655),(1622,9150620988537844391975),(1623,495439394686681135),(1624,463918595677175855),(1625,531472588544073766),(1626,32439284244505),(1627,1094503914685292727),(1628,36574359938862522055385113),(1629,576496490458316829),(1630,128651250065504),(1632,576496490458308633),(1633,6442835983),(1634,43433930907686),(1635,6442901527),(1637,25840670916625),(1638,7449870383),(1640,16241319991),(1641,4612194984015730008111),(1642,869298093920878737),(1644,56826413437437686773571754),(1645,138555110088899),(1646,1099011913835569335),(1647,106115489857681),(1648,463918595744325646),(1649,100065758937114),(1650,130307631538351),(1652,9150269678078552309792),(1654,1139539910891790493),(1656,8744630492082187133098),(1657,576527830432440367),(1658,702630267856855126),(1660,123315045737123898500644930),(1661,38690016989654674443599886),(1662,9335142502711535517875),(1664,96768767647783),(1666,8633895939908206592014),(1668,563012080190840849),(1669,14351864159359312551942),(1670,133056611442766),(1671,1121530463808970936),(1672,96768768655375),(1673,562985691509096480),(1674,684600475446075406),(1675,85767678812187),(1676,1121528813869990059),(1677,508960090113097760),(1678,106114617417881),(1679,37783433404501632085671978),(1680,9335137975472475209885),(1681,55011438031285035555545120),(1682,792729753093464079),(1683,6604483876370457780271),(1684,5771894817),(1685,1089933785140822038),(1687,4908922518712069968800654188806176),(1689,68723436568605),(1690,1121528812595069073),(1691,9335137999113586016450),(1692,126451287154774),(1693,121508652867762),(1694,126456052375695),(1695,9335137998564434133168),(1696,134156727853234),(1697,129206375235754),(1698,133053121749079),(1699,517946946456313885),(1700,133056611459195),(1701,702630266581557309),(1702,139100771532939),(1703,8117414157133615939729),(1706,1139547611231781042),(1707,16980074674),(1710,95662813478934),(1711,195614475623089175148057739279),(1712,47832514355250),(1713,98412129615927),(1717,136905372786877),(1718,4612231007313982652445),(1719,9187537013930425073817),(1720,15772262587),(1721,16107036779),(1722,133603213631642),(1723,139104126623791),(1724,8855085744102180585504),(1726,8855085744102180618272),(1728,9335137998562622144683),(1729,1139543209896534170),(1730,139104395952315),(1731,139104395739323),(1735,9150404794861318774800),(1738,129207784399002),(1741,133049296576598),(1745,123314123386407213708361757),(1747,55617339706043312674037792),(1750,355816809309667357),(1753,819740900531331104),(1754,55617339706026270176575502),(1755,391845606865502237),(1763,16980467869),(1772,9150287688076464750606),(1773,102814874550411),(1774,6493974569610130817105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c33f81070225 0x19c52f815116a2 0x1c3406f86b716ca 0x44e00e870f0da6) (w 0x44c38e85750b09 0x7435b871509ce 0x101656285688227 0x15cc3768b870e39)) (q (w 0x35c437644498af6 0x1c7429985770662 0x112438c845716aa 0x209c20284990bf2) (w 0x7408982850e12 0x117419e8718880b 0x1b4c0898285080a 0x109a19ec01d1106))) (q (q (w 0x184438e4449876a 0xcf42bd85730dda 0xa14202845d0e32 0x17e219ec01d0226) (w 0x371c33f440590b2 0x2d943878a6502a2 0x15a6369870d0d6e 0x2d940a381071b29)) (q (w 0x1c3406f845d0d6e 0x6145c041478da6 0x1c640a386ec8b0b 0x15a438e85730aee) (w 0xa1400e833d080a 0x114c45b41138226 0x51e2fd85251916 0x118c0a386110dd9)))) (q (q (q (w 0x1c5c2ac87191916 0x168c407886d0b7a 0x1b4c14281130b42 0x44e00e87090e1e) (w 0x1adc275854914f9 0x2d9435b4147803a 0x1adc0be8712850b 0x1bb44be871c82fb)) (q (w 0x153c0be857d0aea 0x44c0a387190e1a 0x742f987150e26 0x1adc2758a7c828f) (w 0x13ac4bc433d8a86 0x255c2118586880b 0x15f42ba86ed0e3a 0x17cc19e8719080a))) (q (q (w 0x1c540a3871b0226 0x51e00e87130d6e 0xe7425a84cb0e2d 0x13ac658839306be) (w 0x1adc385870f0676 0x1c4c142870d003a 0xa16230801d028e 0x15cc3768b6d0e39)) (q (w 0x1b0c40a433d8af6 0x15dc376802b1136 0x16b452e84058e3a 0xa4c27587090a9e) (w 0x44c00e86b70e1a 0x161e06588888ad3 0x123c3ff83570205 0x156c1988717090e))))) (q (q (q (q (w 0x146c29285351416 0x25ec2c383e9076a 0x1c4c19d85430e12 0x1c4a081c3f90e16) (w 0x9aa2adc70b133a 0x114c2ad80cb1196 0xcec2a184eb0206 0x10141fc870b0e26)) (q (w 0x101620c859c8207 0x12ea25ac4b507c2 0x14943fc85970832 0x15dc38e84cf0abe) (w 0x161e1fc87130a86 0x6ec45284250591 0x1bb411a8cb70b8b 0x5f4081826f0b0e))) (q (q (w 0x1c6c2a1870f00ce 0x1c4c0a382850ad2 0x1c3400e86b70226 0x54433f4103803a) (w 0x5f60a88bee828f 0x1c2414f84430cfe 0xa146c386ec850b 0x1adc384806716ca)) (q (w 0x1c5c089886d101e 0x7438781030b7a 0xa1660587188207 0x110e38687151106) (w 0x15a6384883712cd 0x6144b782031989 0x343c2b884830a66 0x40c38486b7092a)))) (q (q (q (w 0x7438581130526 0x202c62986ec8b0f 0x7cc33f81ad035e 0x6146008cfb02a2) (w 0xa4c2fa870916f2 0x1adc5b2870d1106 0xb222fdc70b073a 0x226c40a81210372)) (q (w 0x114c66986ed046a 0x1c742c387170bf6 0x1c3c1a084430ad2 0xa4c2fa806d0d6e) (w 0x7438a81130206 0x156423180648887 0x110c40785bd0e2e 0x40c00e87090e1e))) (q (q (w 0x2c2c1b28ac88887 0xa4c2fa826b04ce 0x1566384806d106e 0x156419383631591) (w 0xc9e0368709106e 0x220c38c885b10fd 0x2d4c4ab45598e3a 0x202c0f38d4e8ad3)) (q (w 0x5445a8867f1452 0x1bb42bb85f919f6 0x161c38b839d0ad2 0xc9c38e855908ba) (w 0x1c3435b870f16ca 0x1c241a084430e16 0x17d40368067003a 0x79e08981030526)))))) (q (q (q (q (q (w 0x110c0f38327101d 0x19c00e81130206 0x1c54273828480cf 0x1bb411a8d5683cf) (w 0x15140f385ad0afa 0x1c6c43681130e1a 0x1adc38a84e700ce 0x28fc38641e7803a)) (q (w 0x19c38d886d050b 0x1c742ba86b709ce 0x79e00e871503ce 0x215c058c8830161) (w 0x79c19e801d00ce 0xc9e00e80670e32 0x3a19ec57b0dd9 0x15140584443846e))) (q (q (w 0x74033871b0e1a 0x117426784b480cf 0x15dc2b486ec8163 0x7403380b10e3a) (w 0x40c193845d0226 0x46440a401d83ce 0x15342a486e080cf 0x2c465086e68163)) (q (w 0x40e0a8867c8163 0x2c4089c24f0025 0x7bc0d68acc83cf 0x80c0b88b47064f) (w 0x12d61718baf0616 0x327c380857d0f15 0x15a60e48acc8ab3 0x15641718587975e)))) (q (q (q (w 0x1d722fcc01d03ce 0x9722fdc7610af2 0x1846116804301be 0x16f4372818d0dfe) (w 0x244c670875e8c27 0xb8c1858171168e 0x1d3c3c887810c26 0x184e2de80b11932)) (q (w 0x16e443786110e05 0x186e5a381f08c23 0x187e5d782030446 0x21ac65687970c22) (w 0x247c00e85b90c26 0x18462fc80b10026 0x63428784f31911 0x13ce64c876d0dba))) (q (q (w 0x186a287ccc704b9 0x2ebc185820302e2 0x63427986f705c6 0x8b428744f38dba) (w 0x1bda287c6dd031a 0x13cc435850f0c3e 0x1b743b78769031a 0x742fc86110ed6)) (q (w 0x13ce0588013123e 0x2c448f85590b59 0x17e65368b6e8a1f 0xbb429c461185c6) (w 0x143c30dc86b0c27 0x7427982950c22 0x5445a644f38026 0x1a3c3ae861181be))))) (q (q (q (q (w 0x27244eb461f8e9a 0x634594861e8c7b 0xcec36d461f923e 0x1b64371845508ea) (w 0x1d6a30fc91f0c3e 0x1b843a5868d0c22 0x1e3a30fc0b10c3e 0x1a862b986818af2)) (q (w 0x1e0c3a88b250ec1 0x18f4243861f0dce 0x2c4009891f179a 0x13cc35081e68c3f) (w 0xfe419d88b483cf 0x1e5c3c187510ec2 0x143c30f81e70dce 0x143e2798013003a))) (q (q (w 0x96c30fc0df0ec1 0x79c3738783031a 0x2c4009850f04de 0x1dac53e876e83cf) (w 0x4c48f81e70a1f 0x2c0c31e41e78162 0x1e3c31ec18d08aa 0x16cc37587870f32)) (q (w 0x21a414a80b1123e 0x1dbc31e87688d43 0xa54350876b0dba 0x2c427981e710d2) (w 0x2c6009891f003a 0x10a0f3c5590225 0x31e2279c1e71a8a 0xb8c186830b052a)))) (q (q (q (w 0x12d614a84b48c7b 0xb8c1628cfd16dd 0x12d65a384b5157e 0x1a866a2854d0db5) (w 0x18f40a481710969 0x13cc009891f003a 0xc341018326896b 0x544170868e8d57)) (q (w 0x37c03e8b4d0d56 0x1b8c3a6875d007e 0x15a418646ab923e 0x1d92367c2e102da) (w 0x29f23a0c641119e 0x13cc25a86ab0d42 0x12d6009891f003a 0x12d43738cd103cd))) (q (q (w 0x4c308876083cf 0x79c36786930dce 0x79e00e84b50ea2 0x4c48f8a7d0ed5) (w 0x79c3b786dd0a9a 0x1e2464c878c83cf 0x2d6415b44b58f1e 0x1bfc0d7822d136a)) (q (w 0x13ce14a8c990dca 0xad2308c2ef0a71 0x109c086890b11fa 0xd9c30881230d2a) (w 0x20dc0018005127a 0x9740c2835116f2 0x2394116804301be 0x1ba4381873f10d6))))))) (q (q (q (q (q (q (w 0x168c2d0801309e6 0x16f42dc85b3096a 0x7423180b103ce 0x21a403287948247) (w 0x13ce2d985bd0e86 0x48c3c88c990f2d 0x742de85b909e6 0x48e0f380b108c6)) (q (w 0x1a86344810d056d 0x6bc2d08295136a 0x184435046ab845a 0x6bc2d086ab10d6) (w 0x1db2308c76f045a 0x1dcc43485b100ca 0x1b7437b861100cb 0x7409187290ed6))) (q (q (w 0x79c05884630026 0x1b94532875e8247 0x1d8a308cb471932 0x5240b88611174e) (w 0x16f42dc84f30c7a 0x2c409181e70026 0x161a279c01d08c6 0x21aa2c3c2e3052a)) (q (w 0x19417185870a72 0x79c09184f30e52 0x19600e84630162 0x5f2058c53108e1) (w 0x1bf43a6868f00fa 0x5f6176830a8247 0xfe46018a651689 0x79e5a38043174e)))) (q (q (q (w 0x13ce091857d165d 0x161e379857d0e99 0x18460b6843f1041 0x93a31ec0df1859) (w 0x326400986a18fce 0xa5457246ab803a 0x5240b889130d42 0x1dee14a817c8d9f)) (q (w 0x7435586cf0d42 0x1e32350c0650026 0x18ba355c7030afa 0x13cc367c15102b6) (w 0xbb466f479f968e 0x1844009879f0f57 0x1ebc0b8879e8f5f 0x7435086110086))) (q (q (w 0x1dec43546118026 0x376438146a190ea 0x4c5a385b90ef7 0x2d1c3bd40b18162) (w 0x10ec46b477b8026 0xa544248ac705da 0x5c405883210ef6 0x16e4350814902da)) (q (w 0x2c6032801d0c22 0x20840e4841b1275 0x3612308c2e3061a 0x112e10f84d50896) (w 0x1fb40ea841b14c5 0x315a3bdcbaf0d43 0x2d1c4c18a63157e 0x5240b8844b1226))))) (q (q (q (q (w 0x7405880130c22 0x112c0b8830c8f5f 0x21aa225c2e3043e 0xb8c3d7844b00f2) (w 0x1e6032801d0162 0x72058c21f0f95 0x8bc34a444b903a 0x1aaa117c7030f36)) (q (w 0x10c3f3824f04a2 0xc340ec84fb090e 0x2c4225826f043e 0x1bf2128c013003a) (w 0x13cc2d647af8aee 0x3ac5a3891f0086 0xa5410f83091ad6 0x9440b8816d0292))) (q (q (w 0x10a3e0c013003a 0x5b40b887c10a16 0x1e400e82510292 0x1f06086897084a3) (w 0x5b40b886970ca2 0x1c143aa80b10292 0x7412885b310d2 0x15d438240b180f2)) (q (w 0x7443e542518afa 0x743ebc2950616 0x16f42d987948fb3 0x1ffe5f1801c8fd7) (w 0x2006097841b0271 0x293421184170269 0x200406280c30476 0x292c3ff830303a6)))) (q (q (q (w 0x1ad437947ff803a 0x334c6078c029003 0xad45ab8b59073a 0x8bc1fc8801035e) (w 0x8be3f580130246 0x2066368857d0dc5 0x37c1f583b51311 0x8bc35583f91032)) (q (w 0x8be137847108a6 0x120c00485f31619 0x7c0cd83410116 0x128c1d680a1014a) (w 0x14fc1e9832d065e 0x66e3f38043045e 0x44e009879f0225 0xc3c16581d70335))) (q (q (w 0x10c3f38113061a 0x1ffc089821d0fd6 0x19400e80430fce 0x1e405887eb0fb2) (w 0x1bfc0d787888227 0x93c5a384f28337 0x1fac0218d230fd6 0x44c0a4816d02e2)) (q (w 0x1e4009801d0162 0x44e545801c8163 0x1d12117c2950155 0x8bc43483d38e82) (w 0x5c40b68149045f 0x74089821f007e 0x3132089c0b100f2 0x142c1e944a3852a)))))) (q (q (q (q (q (w 0x724163811d0d9e 0x2a2425182df043a 0x44c3f580b1003a 0xfc1e944a380f2) (w 0x128c0a4816d02e2 0x1e405881130fd6 0x43415a4079803a 0xc3452582cb0d12)) (q (w 0x1cc3f440b18dee 0x80c11181138c86 0x1bdc0d7857d0162 0x1a245a38bee8163) (w 0xf4e0a4816d02e2 0x1dc44358547049d 0x211417681d5172a 0x1dac37b83d30afa))) (q (q (w 0x128e2a98756849f 0x1db412787730bae 0x7437b83d30162 0x1dac3a380650026) (w 0x2852032c0790dba 0x18443b985750946 0x74545876d003a 0x1b743b58013123e)) (q (w 0x512032c06500f2 0x1e40a486dd198e 0x740328171168e 0xfc3ab40658026) (w 0x2c6147817c80f3 0x414127c1e51001 0x79435a43d38026 0x1f8412741e58026)))) (q (q (q (w 0xa3c4cf424f8026 0x7410f801d00ca 0x13ce176801c8947 0x13cc18481d50451) (w 0x5240b884a31226 0x19400e828f0162 0x16f43f486fe8453 0x13cc18482030452)) (q (w 0x5c45a384a30246 0xa3c00989b50162 0x28ca058c01d00ca 0x33ec0f2422982e2) (w 0x4c59586f30dea 0x76427e839703cb 0x2d1c48f80f1044a 0xc24165812304a2))) (q (q (w 0x8a4187814902da 0x4c00e8065051e 0x11f44a244a38162 0x8940f244f384ce) (w 0x13f427d839709e6 0x247c12783d303b2 0x94416581490026 0x5b405881230946)) (q (w 0x8a41878b470612 0x4c00e8065051e 0x1c1469380f083cb 0x16e42d98869096a) (w 0xc2416581e50b42 0x13bc0588013061e 0x87c00e8065051e 0x5c440e40b1803a))))) (q (q (q (q (w 0x3c600e8065051e 0x6144608b210dfd 0x36d45a389ad04d6 0x1b3c091891f168e) (w 0x74032828f17ca 0x2c600980b101e2 0x8ba078c21f175d 0x2644367830f007e)) (q (w 0x3c410f828f0452 0x2c400e8065051e 0x38c0f18b0a81e3 0xa3c44d82e301f2) (w 0x247c399844101f3 0x5c45a38baf0406 0x48e14782e30616 0x15e42de8cfb0b59))) (q (q (w 0x1c944ab80f70c4a 0x3e4190831f0016 0x52444d891f01c6 0xc2c0b88b471226) (w 0x1104091828f05c6 0xc2c1018171168e 0x4c48f82e3175e 0x2c400e8065051e)) (q (w 0x5c462640f781e2 0x31243a240f9851e 0x1d7c091c7650d0e 0x7416f80b083cb) (w 0xc2c01f81e4845f 0x3dc07c86cf045e 0xa3c058899101e2 0x1a22058c01d00ca)))) (q (q (q (w 0x3c60a4816d0f82 0x190a03cc079061d 0xc3c0b880f181e2 0x2cda07bc747051e) (w 0xa3c0b8830b0596 0x3dc10181af0afa 0x44c48f876b0dee 0x7437b80f70406)) (q (w 0x4c03287470ed6 0x2ebc03c40f78162 0xa3c40e4079803a 0x1a8401f40f9803a) (w 0x3dc03c875701f2 0x74032828f0162 0x1e636781e680cb 0x25ca058c14d0f81))) (q (q (w 0xeac45240f782a2 0x2fbc34b40f98996 0x2fb436841138e0a 0x5b40a48a650286) (w 0x10c0098171168e 0x1bda0f2c44b003a 0x262078c74701e2 0x21d40b883070746)) (q (w 0x1d42117c4d3098e 0x93e36c8b57115e 0x1bca1d1c07d0721 0xd7c22e83a3049e) (w 0x22945b08893072e 0x292c265845f0396 0x88c18682cb052a 0x15dc3cc424f82e2)))))))) (q (q (q (q (q (q (q (w 0x15cc38043ab8af6 0xc321d5c3ab0e0a 0xa5403c43d381f2 0x4c12783d302da) (w 0x87c00e806503ca 0x9543a84079803a 0x72c17588610d0a 0x2d1c5328186849f)) (q (w 0x93c186814902e2 0x1d543a5821f0996 0x13b427586f30db2 0x794117801300f2) (w 0x295203cc01d00ca 0x1bdc3b884ed0aee 0x1e43b987470dba 0x4c032822f10d2))) (q (q (w 0x1e600e81e5052a 0x26c1ba80370759 0xcb452641878142 0x120c1d684610842) (w 0x8ec0528bc906ea 0x14013801f0052 0xf840c380510116 0xbb40ec81d7114a)) (q (w 0x1e40328171061a 0x61e00e81e5052a 0x10a4078886b1af9 0xc340a484cf0b3a) (w 0xa5403c806505da 0x8be0c3801d03ca 0x1d4c3aa8d6d0d09 0x116448986cf0746)))) (q (q (q (w 0x1a240588642849f 0x93c058c7470dee 0x4c17588a506be 0x1a243e0864284ab) (w 0x5b40f387470dee 0x8bc12a830d0292 0x1e40098065030e 0x61e00e81e5052a)) (q (w 0x4d20f3c2a90025 0xc0c1838419084a 0x740f2824703a6 0x2082117c065030e) (w 0x15dc0f342558832 0x1bdc3b887730a8e 0x8bc12a824f0dba 0xc1c10e824706be))) (q (q (w 0xa5403c886b030e 0x74009806503ca 0xb840b6830c80f3 0x2b345088892830f) (w 0x22840dd84cb084a 0x87c055829505be 0x79603c801d00ca 0xc244508425048d)) (q (w 0x7403281e785be 0xccc4e1422f80f2 0x1d7c3a287630eb6 0x3ec01f80870062) (w 0x114c307817101de 0x284425e830d033a 0x1094090841d048e 0x6ec5668af90836))))) (q (q (q (q (w 0x8bc14a82df1142 0x79403c801d00ca 0x8a40e880f88063 0x740328031051e) (w 0x1e60a68688807f 0x9a451180e1001d 0x9ac0958b0a810f 0x3e65a3814281df)) (q (w 0xd7c07c839116ad 0xfc22c8913114a 0x5c45a3816d0292 0xa3c00981d1061e) (w 0x3c400e80650062 0xa3c0e8830f02e2 0x1bd201fc01d0062 0xfc64640f19a2e))) (q (q (w 0x3e600e8031051e 0xc740438b0101dd 0x7240ea824715b2 0x80c5a380f908b2) (w 0xc2c4b5830902e2 0xa3c0328013007e 0x1940f3801d0062 0x7600e8031051e)) (q (w 0x166a018c2df19bd 0x55c32e403f81e6 0x614648406582ba 0x55c10e862c81df) (w 0x54432940f982b6 0x88c0b940fb82ae 0x502095c30b0612 0x3dc342419d96ae)))) (q (q (q (w 0x796069817b0de6 0x194c3318dad0cb5 0x77c00e81e503cf 0x1d140788a4e83cb) (w 0x8be17181e50447 0xc22127c21d0611 0x74117830b18ce 0xcec3c0422f83be)) (q (w 0x4146978c6484ab 0x106c11a8d85083a 0x2f3c0f284b10492 0xa4417681df003a) (w 0x4142d641e5845e 0x92463082350bf6 0xaa407881428553 0xbb40f2874500fa))) (q (q (w 0x1002078c22f0522 0x13b439082ed043e 0x3c40f2c4591aee 0x3c60ef801d01f6) (w 0x2f3c6bc816f1041 0x167426a81df003a 0x337a117c2ef087e 0xa4411742a982de)) (q (w 0x80c538422f81e2 0x8bc185830902de 0x7960f280f105de 0x3e60a480f90619) (w 0xbbc0ef801d03ca 0x5ec38640f181e2 0x19432e870b03cb 0x77c00e80f1045f)))))) (q (q (q (q (q (w 0xc0e154862c81e3 0x1d144d482a90c81 0xe8e0bd8674860f 0x11441cf817b0605) (w 0xc0e0ef801d060e 0xaa41d6cb470289 0xc1c181866301a6 0x1d92154c1df003a)) (q (w 0xc1e226830399ea 0xf4e3318b5712a9 0xe8c219817b0ca5 0x1e52220c1df003a) (w 0x1d52225c78f08be 0x110422fc6850866 0x2f3c1548307089a 0xaa614881df003a))) (q (q (w 0x11060ef801d01f2 0x128e3a284ed1b69 0x36d406984ed0cc5 0x80c25144b1828a) (w 0x7425844a3968e 0x2d1c251820303be 0xc24185814902de 0x5ec22f44a38882)) (q (w 0x2f4a0f3c44d03ce 0x77c00e81e71b4e 0x4ac10184590446 0xc2c18481490946) (w 0x4ae0ef801d0882 0x740b9811d0fd9 0xc2c095824f03be 0x19d41fd87648257)))) (q (q (q (w 0x3e4154812a8447 0x2d6a095c1df003a 0x79c183424f97a6 0x19ba0f3c1df003a) (w 0x1192154c6531892 0xaa41fd875f0606 0x10cc1aa42a98446 0x13f41cb844f0606)) (q (w 0x1f411182a909de 0x77c00e824f09da 0x7640e882eb03ce 0x79e09582df0256) (w 0x740f382eb01f5 0x18b2095c12b03be 0x19aa0f3c15b02ae 0x584342424f87f6))) (q (q (w 0x15143c942a98cc6 0x58434843078ebe 0x1ee43a541618cde 0xd5633187530e9e) (w 0x4ac0ef801d045d 0x9443d740f181e2 0x6765a6819c8257 0x8be3c4857d0dfd)) (q (w 0x24ca220c15702f5 0x1a043cc44a3804a 0x4ac3c744b19a92 0x15f43bf412b84a2) (w 0x5bc15144f38df6 0xbac02f81368547 0x10560b7841480bf 0x18462a085430f05))))) (q (q (q (q (w 0x1932340c5490f2d 0x1e3a350c751073e 0x2d2a35ac705035e 0x1a043c2474182ae) (w 0xd6453d46818c22 0xa445e5849f065a 0x1e442a087928f3f 0x1e442a487808f5f)) (q (w 0x1d2c2a487508fb3 0x116e22d86f48fff 0x111a400cd1b0ebd 0x307c5ef444785da) (w 0x241c37a482193b2 0xee61dc80009067 0x1d72422c2f501e1 0x1d7a423c77f0a9e))) (q (q (w 0x1d72428c66f07f6 0x153c3af485797ae 0x153c34348598f02 0xfec37a48758d1a) (w 0xfec343487f8cb6 0x2ff415448818ca6 0x25120b0c44d02c2 0xd5c01e42a98be6)) (q (w 0x1d4a01ec09b0142 0x24a039c64f00e6 0x4646ed401f803e 0xa8e15180168127) (w 0x30fa1abcc990c25 0x154c65946138172 0x22462a288ac9113 0x234a12bc54704ad)))) (q (q (q (w 0x15f459548998a8e 0x90e27682429143 0x89a456c1591995 0x16e42af422788d2) (w 0x22de27388c088d3 0x28522abc5a30aad 0x117428d48bd8ae6 0x11ae2dc846a9183)) (q (w 0x25021a9c353124d 0x16ec47948cb8b76 0x234e1788d20919f 0x193a1d9c32d0765) (w 0x1daa472c6410a8a 0xcec37944c18982 0x15ec31b48f38df6 0x15ec32d48f98c9a))) (q (q (w 0x2a3c33348fd8ce2 0x196a48cc7571223 0x146a48ec66d0afa 0x288437a4921863e) (w 0x249e0a586969247 0x1c8a1d0c3a119c1 0xffc336493d98ba 0x8cc00749418eba)) (q (w 0x1bd41fc86f6928f 0x1e04274874e8deb 0x17c45b447a58f4a 0x257c34845f18382) (w 0x22143fe494f8cde 0x34e43ae4963832a 0x1da4274874692cb 0x25de274875492df))))))) (q (q (q (q (q (q (w 0x2a3a01dc33f0075 0x1e4321433f80e2 0x253c37f40798d9e 0xfe43b2494f8ebe) (w 0xbac41649798ee6 0x1e5c2b9879a905b 0x25fe0a5868892fb 0x1bca4c1cb4b0ea9)) (q (w 0xbac5f049899696 0x264e147830e931b 0x13943a549958cce 0x25de4bb8786933f) (w 0x1ae6d1806b0b99 0x1dba4d5c57b0df5 0x1bfa4dfc6f70af6 0xfe43b649c38af6))) (q (q (w 0x1c0a4e4c7930ebe 0x278e3cb89cd8af6 0x278c1fc89070de9 0x1bd43814907937e) (w 0x1aac2be894093c7 0x262437b49239246 0x26262be876a9283 0x24a423d49e58dee)) (q (w 0x24a60df800e88f7 0x17a24f6c2110ff9 0x59c32d45e980fe 0x45403349ef8dda) (w 0xb12033c1510cfe 0x47c31249f9928e 0xca619486f293f7 0x24ba4ffcb4b0e95)))) (q (q (q (w 0x70c4c049d593aa 0x114427883009303 0x1c542bc871889e3 0x17cc0c085589413) (w 0x28462bd86f29417 0x51a278c4f10b59 0x574385414782ba 0x28860ae87129433)) (q (w 0x2052033c15d00cd 0x47c3144a2382ba 0x28e603f8adc9467 0x28fe30e84e30c55) (w 0x1c4c38c858f0e29 0x290656e864c8b1f 0x27e2525c4cb160d 0x165469f49e193c2))) (q (q (w 0x29365be870a8b2b 0x1d924cfc99f0efd 0x15e43384a5d9b36 0x15dc4794a5f8cda) (w 0x13a43a64a619842 0x238a4cfc99f09c6 0x322438c48e3862e 0x299e38a87130dda)) (q (w 0x3252536c5770ea9 0x12c21c80a1006e 0x2c51c805b00fe 0x6cc100404b8436) (w 0x2863dd8bde80b7 0x1b4221ccca304b5 0x1e4a3ddc635161e 0x29c63278703161e))))) (q (q (q (q (w 0x29ee32581650cdd 0x2c3253fc6010601 0x2a06190831f001a 0x1b4a548cca50de5) (w 0x16bc3ca4a938fbe 0x137c3c44ab58b6e 0x1c43174ab79ae6 0x16bc2d887929577)) (q (w 0x5640a7862e957b 0x2b4e0388650959f 0x54e0f381530ccd 0x1c520f3ca190e8d) (w 0x18fa50cc76b02ba 0x5a63a3870b02d2 0x2b7633f814b0cb9 0x2c12572c1550ca5))) (q (q (w 0x6bc1214ae78502 0x1c2c27287148487 0xdee1bd8a2e95e7 0x28be38584e90e25) (w 0xdde1bb824706f5 0x1d3257ec2251205 0x1b62580cd73156e 0x1e6a581c74b0aa2)) (q (w 0x53c5724ab5956a 0x1306260876c95cb 0x51c387814f0d11 0x1d1c272876a961f) (w 0x2c8610d848c963b 0x1c5a592c4c71561 0x1b72595c5bd0b82 0x16e43a94b2f8aa2)))) (q (q (q (w 0x16e43b54b318e8e 0xa7c00981af01ce 0x52466a8152966b 0x2ce60b78cd4966f) (w 0x2b723e8c7d10e2d 0x352c3aa4add95ca 0x2ad655e8ab495cb 0x2b5a55ec1b3058d)) (q (w 0x2cbc3b44ad7832e 0x1d1c2d98754965f 0x130626087729677 0x2da259ec07d0fed) (w 0x2d1617e82030596 0x3d63f580f50ee5 0xc023f5c4650dfd 0x5743b84b45968a))) (q (q (w 0x2d4e0ae86dc968f 0x18d21aac3550e8d 0x14c62d4b5b92e2 0x24543a940538322) (w 0x1d4c272878c922b 0x1d54272878e96fb 0x96c1018d248f1f 0x8025c0c301028a)) (q (w 0x8cc132800f004a 0x2ea60128c6e974f 0x1e622efcc730bbd 0x16f42d987911932) (w 0x2f064b8864c9777 0x4a5e4c05b0025 0xc844904bcb83fa 0xc2416f823a9243)))))) (q (q (q (q (q (w 0x2f5610f8492979b 0x2f5e3a28d610db1 0x7f25f1c4cb0be5 0x19025f6c1fb1a7a) (w 0xb8c5664bf180de 0xd260c28348983b 0x50260ec1b31839 0xc0412982ff024e)) (q (w 0xbfa093c5a308ca 0x101c2ff4253841e 0x168c22844038806 0x307e2d18300880f) (w 0x4a61fc7fb0e01 0xbf413782030ffa 0x118a620c2ff14ee 0x2b5c0fd8b79036e))) (q (q (w 0x1b9c0ca8c538426 0x5943d64c5599a2 0x27c031817482cb 0x2de40e18462813f) (w 0x2c4413380e31616 0x1f4009819510f6 0x3344373873b0ea2 0x1e843494c5d85f2)) (q (w 0x1dbc0ae81510e32 0x51466886e70526 0x31840348c5c98c3 0x1b9c5ec829307ca) (w 0x5122f1c5e319a2 0x1cec4f64c5d82ba 0x1dbc2d188450026 0x334437387190522)))) (q (q (q (w 0xbe24f6c10505f2 0xe742964c618ffa 0x334463086e698c7 0x7245d44c618e76) (w 0x1c4109864c9753 0x1dbc4f68c6118ba 0xbe262ec0cb0ea2 0x33443738c5d1622)) (q (w 0x315662a82f898bb 0x2f6462a852b0c99 0xa4c33881670ec2 0x334437389ed0ede) (w 0x1354262464d98ba 0x19343c844c5842a 0x65417c44c5898a 0x261616589848c9b))) (q (q (w 0x1b9c1498671098a 0x1dbc62e826f19a2 0x168c47044c593da 0xa4c338816704de) (w 0x1dbc66886e718ba 0x19340fd48e193da 0x238466886e7036a 0xb0611982c08c9b)) (q (w 0xb04311802703f5 0x1a4c38082cb0366 0x22a43fd82fd0406 0x59c13785a30602) (w 0x1b9c62e82930ce2 0x1e644f6876f19a2 0x1dba160c64d098a 0x19c413789ed130a))))) (q (q (q (q (w 0x33443738c5d0526 0x80c61c87008c9b 0x9bc2d183010ff6 0x3174149867102ce) (w 0x27b43b78cd10dce 0x193416084c50f32 0xb040d98c3e8583 0x9bc2d184c50f32)) (q (w 0x3174149867102ce 0x27b43b78cd10dce 0x5743b742c1820a 0x2bc46244c593da) (w 0x32c695464d8792 0x131626282c10d96 0x231a3fdc2c70e01 0x2a4023801b0346))) (q (q (w 0x5140a181f103de 0x101c3b74047848a 0x1c046c187988347 0x27b439d82cd05b2) (w 0x7a416e41f1820e 0x168c68585cb0216 0x7a62e78b4d0152 0x7cc0d682a50ff5)) (q (w 0x2a6454b81e90036 0x1de417e82cb03e2 0x16ac2d186ad0e72 0x1dbc0d1839b00fa) (w 0x2d3408389ed040a 0x6e3a882c10d96 0x34da0f4ccf90aad 0x7a43cc84fd091a)))) (q (q (q (w 0x1ce43bc873b0c22 0x71a0f4c9ed0ede 0xf140f4828d019e 0x173c2ea85fd0bde) (w 0x1ab439c87791532 0x131466886e70b56 0xb0436582050406 0x27b417b826f0152)) (q (w 0x71e00e8670819f 0x2d3400d80cf0506 0x1f4350839713da 0xe641cd82c10d96) (w 0x50c3b781a30ea2 0x1d4416086cb00fa 0xc0402382fe8037 0x1ab439c8779008f))) (q (q (w 0x1f44f685ab0b46 0x6c3a882c10d96 0x33e26a8afa8037 0x1d8204fc09f0145) (w 0x6e00d80a38bc6 0x2ffa0f4c53713ed 0x7544b441f18866 0xe743a842459436)) (q (w 0x6c3c8876f0346 0x1f4023401b8146 0x27b40ae801a8147 0x68e2d6801b8ede) (w 0x30a2146c27b0dcd 0xb6c53b42a58012 0x16e45dd87968583 0x19c4032817a859b))))))))) (q (q (q (q (q (q (q (q (w 0x1684365801d108a 0x2b0434942d98ede 0x1dbc5ec82dd934e 0x168416e42f78382) (w 0x35242c083ab0382 0x188c2f2853c85bb 0x15bc3e4889b1216 0xfc41fc87970526)) (q (w 0x1d8417b82dd0ec2 0x16842c08d490756 0xbde1498b6c85bb 0x1ff416588d90e31) (w 0x48423082c70c1a 0x1f2444d86231302 0x7042d0873b05ee 0x10c421685fc85ef))) (q (q (w 0x19c406983351296 0x17743b0869305ee 0x6c39c87791586 0x129414f82dd0f32) (w 0x106c3f142dd8382 0x317a203c41d05ef 0xb9c5b482c703aa 0x61a246c1b30e76)) (q (w 0x19c4349871916ce 0x55c0a8815d02b6 0x12c43a8876f05ba 0x2aa438c4187891a) (w 0x5240a8815d0d26 0x133c62781fa85bb 0x61c1d58559036e 0x91c0e88404891b)))) (q (q (q (w 0xeac2468405899e 0x31d20c3c1870ab2 0x97c636448d8466 0x8d462844c58bbe) (w 0x9a40c989468aaf 0xfec5a545cb84d6 0x17760ca84848bab 0x27ca078c0f10e1d)) (q (w 0x16141f745e38332 0x854410425d84ba 0x13f450d84f90aca 0x4c1ee87e88b0b) (w 0x2e845588203042a 0x2cac384858509ea 0x203c2cc85370e1e 0x721eec6ed10da))) (q (q (w 0x2ac46348297042a 0x89a2c2c7091742 0x299c32e827304fa 0x854009801d192e) (w 0x1c4c198836906ee 0x161427e8a1b1682 0x1a7c38485810da6 0x1c3c59585bd0e32)) (q (w 0x203c2cc85370b3a 0x1c52139c6ed10da 0x2ac4202827307ba 0x1c3c59587091742) (w 0x21b44078b95101e 0x9cc20d8d8284e7 0x16743878b2b0e12 0x2cfc38a4273901e))))) (q (q (q (q (w 0x13d438c8099045a 0x168429285370a62 0x1c24407886d0b46 0x7ea13ec70f1656) (w 0xa5c00e8aeb1a7a 0x9f42cb87a70ade 0x7440e587090496 0x35ac38982e70dda)) (q (w 0x9cc436870f1656 0x20dc2cb427d901e 0x2cac0e88ab10e12 0xf7640782730e1e) (w 0x2640c28b290e29 0x159427a871917be 0x1b4c1ee85370a62 0x13ec389848704fa))) (q (q (w 0x72c0e882e71ad6 0x1c3c59585a50b46 0x21b4407870904e6 0x9f600e84108133) (w 0x2cac1398099019d 0x2e8204cc80f0e1e 0x21b427e8b4103a2 0x16fc3b68729101e)) (q (w 0x2032139c0990b82 0x234c17386890f82 0x21b424d84f71742 0x16fc3b68729101e) (w 0x1704321874704e6 0x24421eecb510132 0xf7427d8215003a 0x1db43218b5100e2)))) (q (q (q (w 0x17043a387570b7e 0x1ca429b84f50132 0x203c13985bf0eda 0x9ce04c85c110da) (w 0x16642cb81d10b29 0x16fc394876d04e6 0x26640780990b82 0x9ce034807d1791)) (q (w 0x1db21eeca8f0ead 0x26438785bf09aa 0x13545954585901e 0x26640780990b0a) (w 0x161610a8b1515d5 0x2b2a2cacc9b08c1 0x180454945e5892a 0x18060aa817a8bdf))) (q (q (w 0x27d2306c7bd0e65 0x25b2308c4951596 0x1eb435e46ad898e 0x2edc31f8169042a) (w 0x26438584d51a6a 0x9bc24a8acb03d2 0x2642d64169825a 0x131c3de8ba083d3)) (q (w 0x15ac5de85968e73 0x57c46e83228b2f 0xa4c2cf86630d0a 0x15ac2b7849b04de) (w 0x1af20afc4d50e42 0x167e4cf89af174a 0x34d435e81650c7d 0x7b23bcc721174a)))))) (q (q (q (q (q (w 0xdb411382050312 0x2260d780890956 0x27620c4c21516d5 0x143427f82250aca) (w 0x59431f822109ea 0x1af43bc874d08aa 0x2a0c37982e70312 0x11843ff87510b3e)) (q (w 0x57c29285370a62 0x23d20b2c7210e96 0x59468682058376 0x1d443ff8a830de6) (w 0x57c29884610b3e 0x1c843568d0c82cb 0xddc0e5859c844f 0x2b8a1b6c4d511ea))) (q (q (w 0x167421487470806 0xa1c2e784d50e3e 0xda43a482830d46 0x126c29b87210662) (w 0x57c0b2826f0ae2 0x100e04c81690e16 0x22435e83490921 0x100c0e882e70de6)) (q (w 0x89c1b6874d08aa 0x173c24d86190662 0x9bc14382830ae2 0x13bc2c0855502ca) (w 0x1d2c35187490e42 0x167c3a887ff0a6e 0x1c2c0af853108c2 0x282044c1690132)))) (q (q (q (w 0x2762050c75108aa 0x28417381891172 0x89c1b6874d08aa 0x15c4243849b0662) (w 0x167c04486630526 0x14dc292874b0e42 0x14c43a887ff08c2 0x2640b4870b02be)) (q (w 0x286173823a8113 0x146c28e80bf0646 0x16b20afc0890a62 0x2640b480891606) (w 0x1184298859682cb 0x267c26387210693 0x5942cf816902ca 0x321c0f6416582d2))) (q (q (w 0x80c37981c10d7a 0x1d440d68b250af6 0x16a45a188f5044e 0x22439084c70692) (w 0x3432044c16502d2 0x59404485f302be 0x12bc566408982d2 0x5960e08b4482bf)) (q (w 0x5a64fa834d08fd 0x1e92113c2a70e15 0x26da153cb0108ba 0x8440ff4349836e) (w 0xbf43d88a58869b 0x5540a2436d82aa 0x1c2c331806901a6 0x100e148829310f6))))) (q (q (q (q (w 0x194a23fc1b70a75 0xb8459c433f867e 0x14ee0ac8142895f 0x4a2cbca730e89) (w 0xbd404c87ad02ca 0x13dc23e81fa8b9f 0x7ec23e8a9e89ef 0x1c3230cc1c1042a)) (q (w 0x5443ab46ad9a52 0x52401882a30d0e 0x56c3ab46ad8d5a 0x292356c6ad0c82) (w 0x50a052c75f0442 0x47402146bd80d2 0x1eb606181308ef3 0x1ec600e81090085))) (q (q (w 0xb940b58063025d 0xe74052412f8086 0xd43a2844f072e 0x2e4c40440a58d5a) (w 0x10a420a8099014a 0x4bc0618063026a 0x1d5c17287b10ef2 0x2a52052c04302d6)) (q (w 0x12460f412f8d5a 0x12636d86ad0e8a 0x168c17f82cb0311 0x12400986ad0e4a) (w 0x47455e47798086 0xbfc09382cb0d0e 0x1d5c3a287790ebe 0x12400985a30d5a)))) (q (q (q (w 0x2da2024c6db0086 0x49e0d982df0422 0x35c0a047798e4a 0x87c00e8bb71946) (w 0x10c3f380eb0d5a 0x1ec63568a4e81af 0xb1c0d6807d03dd 0x4c2d587b1020e)) (q (w 0x10c3a282df0ef2 0x15c2024c0490e1a 0x47c46141ef852e 0x42403f88090fde) (w 0x1c94107864115ae 0x1de438680490406 0x10c07586db19a2 0x1ec66b58188841f))) (q (q (w 0x83c3af47c18e4a 0x10c3f380eb0f82 0x1ab45a68744841f 0x2ac14a87c19946) (w 0x82438687e70406 0x10c10780130092 0x2b1c06b82968fc7 0xb0c28a89f70ada)) (q (w 0x2edc6b581cf09ae 0x1f8c3af88671916 0x15443f380eb0e4a 0x80c02186db19a2) (w 0x1d92024c20f0092 0x1d7426d82e7146e 0x11fa06bc7790132 0x10c02480d708ba))))))) (q (q (q (q (q (q (w 0x83e0ec8ab881af 0xb8c3b285751429 0x26453b870c8aa3 0x1384107875d0aa2) (w 0x1ab416580d70d7e 0x1d7206bc0430092 0x3002107c7651802 0x2f9c36d45518092)) (q (w 0x4a408386870cca 0xc2418682c7052a 0x14c446b89cf0ff2 0x10c3ae85510eca) (w 0x15945e6455181ae 0xbc1618af918f6 0x154422e81bb16aa 0xb4a2a8c0d70086))) (q (q (w 0x3ca169c45d0376 0x1c943f1c849158e 0x2b1c14b47e98a62 0x2e541c087e9025e) (w 0x30043b2853111ae 0x1c3410482d30eba 0x10c35f85510132 0x4be06b80490e4a)) (q (w 0x2184107cb95041d 0x245c0d98a7503aa 0x1c9406b812f157a 0x16b206bc0430092) (w 0x35c3b185b70092 0x1d943ae857509b6 0xb4e3bc8042825f 0x89430181c91819)))) (q (q (q (w 0x1b6c33282811206 0x7402187630092 0x1fa629284688aa3 0x4bc06b82d30aa1) (w 0x301c0d98012825f 0x1c945a242d38d5a 0x301c35f45518d5a 0x16dc35682d30aa2)) (q (w 0x20c438680430ec6 0x2e1a097c0d7025e 0x7433242d388ba 0x251411289030aa3) (w 0x12436d82d308ba 0xb4e021812f01ae 0x1b6c16982810aa1 0x17c206bc0d70ec6))) (q (q (w 0x2184169c1d903aa 0x10c09780d70382 0x1ab44188b4481af 0x49c38680990366) (w 0x83a097c0430e4a 0x2fb40e881d5096e 0x10c02481b3025e 0x109455e412f81ae)) (q (w 0x10c2f981d1048e 0x7045f680d7025e 0x35c021812f0be6 0x83e5638848825f) (w 0x23c22a8c6ad180d 0x1afc36d870d0412 0x1d5c0b88d148ff7 0x1b6c02187fb189a))))) (q (q (q (q (w 0x63413f893704fe 0x1fee35f84e10db6 0x1a1a3ffca5d0b59 0x514651899107a2) (w 0x2fc432080430d5a 0xb8c19343d18d7e 0x2fc410583d10eca 0x35c35f84e10c82)) (q (w 0xc9e3fd875b0086 0xc9c62681710f81 0x1a0a193c6bf0086 0x82436d8757003a) (w 0xc9e35f83270e1a 0xc9c13785510d7d 0x15460b8803087a3 0x15443208bf11269))) (q (q (w 0x1d6c0c6843909c2 0x1afc02486db01ae 0xf44386832704de 0x9fc0a244398086) (w 0x17e213fcca30d5a 0xc9c21c827f052a 0x10c1e8870d05c6 0x7545ca8acc84ff)) (q (w 0x328a21cc1c907a3 0x96c186864102e2 0x1b6c0f682030416 0x9bc35f84e10092) (w 0x35c3ff41ed864e 0x1afc27080490eb6 0x63413f87650b62 0x7b406bc6bf0db6)))) (q (q (q (w 0x12448786da83db 0x35c021832704de 0x10c16f81ed035a 0x35c603870c81af) (w 0x1ab435f832704de 0x35c097876081af 0x13341b18854825f 0x12dc2ca858c83db)) (q (w 0x82c2c8856e8417 0x17ec0e081ed158e 0x12439284df0b5a 0x9bc281809901ae) (w 0x1b6c13c86651062 0x26820f6c0430e1a 0x1d1213fc75d0bf6 0x29742cb41ed83da))) (q (q (w 0x140c04c804903da 0x1c940b241ed825e 0x140c0f6827f0d5a 0x12404c870d025e) (w 0x1d5a097c04301ae 0x1de409741ed8b7a 0x9fa06bc04301ae 0x70447a412f83da)) (q (w 0x9fe2fd85ac83db 0x1d5a193c5eb03da 0x12419345518b72 0x35c3af81ed0eba) (w 0x16b2193c5510086 0x264024859192ca 0x1ec406b875f1932 0x7b42fd83270ec6)))))) (q (q (q (q (q (w 0x35c3af80430e4a 0x1c9456289f683db 0x2a72193c763092a 0x1d8c392856713e2) (w 0x165e4cc812c8b2b 0x1d8c0f683270b2a 0x1c32193c0d70ebe 0x33c427d4595963e)) (q (w 0x864467870c8b63 0x1d7c36d86ad0406 0xb7c46445eb81ae 0x1c942f58b690b62) (w 0x35c3af80430092 0x16be3b285af0aaa 0x1ab438688311151 0x6cc2d745eb8aaa))) (q (q (w 0x7b402183271862 0x6cc10c8bec864f 0x2fb40e085908b5f 0x10c02480991456) (w 0xc9c0f68a5d01ae 0x35c3af80430b5e 0x186423041ed864e 0x7b423180d70ebe)) (q (w 0x2e0c02141ed8086 0xc9e23180430376 0xb7c0218c3308c5 0x132c23145918086) (w 0x165e2cb8d0e8b5f 0x25822fccd6b0ec5 0xb2c2fc861984f6 0x17e638684610d5a)))) (q (q (q (w 0x294341c8cb0c81 0x1d5c2348409014b 0x7b435f80490d5a 0x164438686db04f6) (w 0x7c434383271862 0x1c3452e87650eae 0x7c61938c310b22 0x1ab439285cf0c81)) (q (w 0x10c2c8870d08c6 0x8840af8bb68813 0x17e423184610812 0x1b6c06b875f0b22) (w 0x9bc0f887630086 0x1d7c0f887630b2e 0x57e193846101ae 0x35c3af820514b9))) (q (q (w 0x1242d6804302be 0x7b435f874509da 0x1d14276804904fe 0x1d5a0afc1ed0d7e) (w 0x15443b141ed8b66 0x1d7c0f687651932 0x57e0af809901ae 0xa6a0f8cbcf1805)) (q (w 0x1c940c48c8f003a 0x1d7c64c804305c6 0x13d4341420581ae 0x20c4356872514a2) (w 0x2e5429a86bf0ec6 0xb9c26a83230312 0x35c3af86db0e4a 0x1c3404c804302be))))) (q (q (q (q (w 0x15d46794205840a 0x1d9435688a884ff 0xc9e17286870e1a 0x15bc1f889a70ead) (w 0x1a1c193826f1062 0x1d940f686ad05ca 0x10c16f8043040a 0x1d744b28a36864f)) (q (w 0x1afa204cbed0382 0x9fc3ae455184fe 0xb942f586868b23 0x10c433876305be) (w 0x17e6102876501ae 0x81429f832d0941 0x12862fc846d064e 0x74445283750925))) (q (q (w 0x128424d85330662 0x35c3af87250eba 0x12413f832702be 0x9fe102876503da) (w 0x9fc00982150811 0x8143b281ed0092 0x11b402180d70ebe 0x62400e427f8bf2)) (q (w 0x9fc06b875f0e4a 0x9fc184829b0086 0x8142f58764864f 0x102405286868813) (w 0x29638686db0d5a 0x50448180ad0461 0x2a1c53f8a970bda 0x1ab435287591946)))) (q (q (q (w 0x140c024829f0db6 0x8143b281ed02be 0x20c438687630086 0x117442940ad8cca) (w 0x13ac273875b0eba 0x1d8c05280ac8463 0x2b60c48012814b 0x1d7c3928327014a)) (q (w 0xc9e13f804301ae 0x772204c9d316a9 0x6ec265849306fe 0x102439285330662) (w 0x121c021815f0092 0x13ac3af849b04fe 0xc9c43386db031a 0x7b4024859101ae))) (q (q (w 0x1c9405682050eca 0x9fc02180d70ebe 0x63427589d2815b 0xc9e51b875c84ff) (w 0x13ac0e4827f16c2 0x1b6c43382150d7e 0x8143b281ed0092 0x35c3af80ad090e)) (q (w 0xdfe27587c684ff 0x35c3af821f0149 0x1652052c27f015a 0x9fc05280130432) (w 0x7b435680ad0406 0x35c3af82050eca 0x2b606b8a2a814b 0x8143b281ed0aa2)))))))) (q (q (q (q (q (q (w 0xba13fc75d0092 0x2940af875b08ba 0x23c213fc27f015a 0x1afc13f822117e2) (w 0x1d7c36d8203015a 0x132c19340ad81ae 0x1d940f680490462 0x13ec0af8043040a)) (q (w 0x2b405280d70ebe 0x2940d985b08093 0x35c3af80ad0e4a 0x10e02180490d7e) (w 0x1261f983f70bfd 0x269a052c1c90619 0x326437540ad8b66 0x57e17a81e881af))) (q (q (w 0x720f4c81d0131 0x1a443378717095e 0x5440ab815d0c96 0x23da0f6c76d02b6) (w 0x4843124205829e 0x1cdc4f08af90463 0x6fc4fd427f8326 0x64c39b89e104fe)) (q (w 0x3044134427f85ce 0x9fc3ca82bb029e 0xb9434882df0e2e 0x1e541e68942864f) (w 0x118425b87d90f22 0x72c38b83271272 0x9fc0ca82df03b2 0x64c39b89e084ff)))) (q (q (q (w 0x2f4118432784fe 0x2ad2118c193064e 0x1892193c0990522 0xb0a08ac1150232) (w 0x46613f81b30462 0x7440fd423184d6 0x10260df811904ff 0x1cdc250c12113c1)) (q (w 0x49a204c4090006 0x56417f45518e6e 0x9bc04c824c8b23 0x16c040864b02b2) (w 0x8cc31282310232 0x16e2a887170812 0x7043c48b0114f9 0x154404c879100b6))) (q (q (w 0x16e08c89330f5e 0x16b2126cb2d10f5 0x2c042bc824d0fb2 0x24cc3c8878908c6) (w 0x18940d985510132 0x93608c84090466 0x31643258a7b0b9d 0x9bc02d8293049a)) (q (w 0x18942a887170462 0x102408c87370466 0xb0a02dc11904da 0x98c13081b304fe) (w 0x8c6133811980b6 0x213438b814f0281 0x8c40c981150d22 0x46406582c9020e))))) (q (q (q (q (w 0x164438b411580b6 0x80c108864b0132 0x8040fd8ba700fe 0x1cdc165811504ca) (w 0x1345d3411580b6 0xb0c16382650402 0x16e02d8737022a 0x16a08ac3cd0b59)) (q (w 0xfc44ef405b8366 0x46619d8455133a 0x8c6381827b0dd9 0x53e38d814f0d29) (w 0x21a2126c0650e1d 0x1002131c0990c36 0x169c68f427f89aa 0xa4440d86988813))) (q (q (w 0x6cc16f8cd88aa3 0x261a2cacc450422 0x2f1c11f45b187fe 0x173e16382c50392) (w 0x95a2f5cb4b0dfd 0x16840514257890e 0x168422740a38b52 0x17e613c89028bdb)) (q (w 0x246080809101fd 0x239a07fc50507d5 0x94a080c5a10a0e 0x20a0acc5bf02b2) (w 0xb7c0e4821d186e 0x98401280ab188a 0x1ff40e88be88107 0x94e026800b004a)))) (q (q (q (w 0x127c19683590045 0x984011c2351902 0x994130825318e2 0x131c3064253837e) (w 0x187443b8a3f09c6 0x4640aa89d4893f 0x46640a80cb028a 0x18aa283cb970d75)) (q (w 0x22c4468b970232 0x225c03486230c1e 0x13ac283408b8c3a 0x221430e808b147e) (w 0x99413082350106 0x8cc007831d0c1e 0x22e00e80e48107 0x7240ff41198466))) (q (q (w 0x994576811889d7 0x55c5a640838106 0x186e4c587468a0f 0x9840418ba91549) (w 0x27409481748d07 0x7540e982c70b3a 0x276173809f0392 0x27604e821d175d)) (q (w 0x7540b981290b39 0xb9c3f68baf103a 0x54c1d68012813f 0xd64640809d813a) (w 0x8461280cb046a 0x38c1308c690d06 0x27463541298106 0x309406581290ade)))))) (q (q (q (q (q (w 0x98463486830042 0x8604180e3065a 0x173c34c821d1161 0x8cc11a82e3175e) (w 0x4a610e830e813b 0x19433381550499 0x5240a9812902ab 0x4a40658b4c8253)) (q (w 0x1a0c009826101c6 0xe8c3b243ad8106 0xfb419c864c8b9f 0x5041b880750a22) (w 0x27404c844d028a 0x1d343aa8bd308aa 0x1d4438f86a30e96 0x8943a287470e92))) (q (q (w 0x38c09480110196 0x25c04182f904c2 0x27611a83ad1a1a 0xfaa19cc88f0ed1) (w 0x269c03a8001015e 0x2cec0a2814117a6 0x1d143a3871f0d46 0x32c14f809d0b02)) (q (w 0x98407181290022 0x20c1d6823505f2 0x1d41dc83ea8003 0x16cc4d381450282) (w 0x1d45c3875480eb 0x1d4438f86a317a6 0x32c14f87450e8e 0x98407181290022)))) (q (q (q (w 0xeb411a82f908c2 0x1a0c00980010106 0x2ebc10e809e8003 0x1d641b841c8023) (w 0x1d4204ec3a30ea9 0x297404e857305b2 0x19c40bd8760813b 0x2d3422f409f8ea2)) (q (w 0x14942b783f102c2 0x219a04fc09f0a1a 0x27c00d854b0246 0x3d456085f7013a) (w 0x12540dd801300ea 0x1214241845308c6 0x84094800108da 0x32c11a82250d06))) (q (q (w 0x38c003826504c2 0x18b2000c083005a 0x15cc338402187f6 0x152c00d402d8cea) (w 0x20e2e6804880eb 0x46204ec1bf18e1 0x404e809f8006 0x21443b6411984ca)) (q (w 0x2c00184a08247 0x8a094c0130002 0x464130825310f6 0x3532011c001037e) (w 0x8c00081290576 0x27c00040238026 0x2112000c02303be 0x6e40ee40238b7a))))) (q (q (q (q (w 0x1d54160870a813f 0x1db2094c74f0d0a 0x2d420b0c913185e 0x2d8a04dc1490136) (w 0xf202ac1c500aa 0x67a01ec00300ba 0x3c202ec26b0b2e 0x9bc0498add05fa)) (q (w 0xa4400980990526 0x8d4000800300ba 0x13c02682c70596 0x7160e8884a809f) (w 0xaec04f41dd8372 0x2c2426b806100b2 0x7740ba803d075e 0x24c0dc804f06a6))) (q (q (w 0xc02e82930522 0x315a01ec2350002 0xf40e284fd0242 0x3f4208403d8372) (w 0xecc6358a250ade 0x126c27e800102ee 0x8546408c570076 0x24c12f8b2716e2)) (q (w 0xf40df8a39013a 0x2c0018233046a 0x13140ca8a048077 0x1d9201ec2350bbe) (w 0x1d418d88670582 0x16b404c80750e1a 0x4c04c84b11602 0x13e11a8c81161e)))) (q (q (q (w 0x1544055801d18cd 0x11b423e8055009e 0x8d412f819f1902 0xec01e80930006) (w 0x1f3c0f2865c809f 0xc9c0098add0252 0x9ac13782930522 0xec01e8093009e)) (q (w 0x211440b403b8002 0x9ac00980f50332 0x461d879f0076 0x165411982350522) (w 0x1dcc6668b22807b 0x21a442287710ede 0x8d401e8013009f 0x25d4362403d8b2a))) (w 0x1b3436086570d92 0x2ac681003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121499123834839191),(8,1139516821147680920),(9,1425454),(10,8295777898883607280199393268129810),(11,12886425686),(13,16241320050),(14,1425561),(15,14026924169),(16,5608458770086332391440),(17,869295340980543535),(21,1094477526137757831),(22,1135040157205880856),(23,1044962122311057582),(24,106115422748817),(29,9298280512273448853643),(30,1135013221520302259),(31,9335174031757284933784),(33,1491030),(35,21269879245223013181600171728495181838),(36,123314123386405015691821122),(37,596739995343826685928989139083),(39,9298276038911062368303),(41,1094478076094898315),(42,614091408353108380376017338414),(43,55617339760076063580045335),(45,1080966727188471920),(47,8117436673482283974795),(50,105563317608481),(51,7084391982655930638369),(53,136129065544266653944101778672672598777862),(54,1121523314298642585),(57,1116971880478531599),(58,16241320023),(60,10470162465),(65,16617317561422626556905373725637033990),(67,7158165463548002771082),(68,9335174030109896605774),(69,95667646251142),(72,65288783350142316842197135),(75,128658296397871),(76,1572993),(77,7084342435913606955041),(80,1139514621788840082),(81,2494983993135732738567514806829088),(82,106115489947808),(86,563003285641101341),(88,102265051545696),(93,116009685147786),(96,63475173277808086433841299),(99,8966153550553824026798),(103,139104395854013),(107,9187564022332639903798),(109,1139543212648169648),(115,9150639005139001606187),(117,15436529783),(118,562985691508981786),(119,752161614132011025),(120,864791742359535663),(121,1121530462466408600),(122,16913399937),(123,53330273607702),(124,869298092376858657),(125,85772108308513),(127,37178822911735626803634198),(128,37178933583177474428526617),(129,837755299107913761),(130,16644980855),(132,102816082436238),(137,9297996768450533654542),(138,8855491124145817600118),(140,9187564019034172579991),(145,131951596798041),(147,106665581437103),(149,138554170097787),(150,1121528813870317752),(151,1089999760603881558),(158,307039356319737415769300418588),(163,105563586043937),(167,1116998271174115361),(169,10201727009),(170,12886147105),(172,62126769537041),(175,67078129041473),(176,16107307089),(178,581890458266250522592830488608),(180,1044962122311278786),(189,391856601444909081),(190,139101174431904),(191,2474736252199820223822533891538984),(192,133605830877331),(193,1819509228529057826),(195,1089971726882660466),(196,1085474175442182319),(197,106115422896282),(199,1134986279256858705),(200,1094478076094898330),(205,8855491099955487432747),(206,837755295752257558),(209,1089941486756053102),(210,102158585702496302587871302),(213,8634098644228005576842),(216,1139532215182966941),(227,133052584837144),(230,828762947153240211),(241,16980074635),(243,12885540897),(244,12349341825),(245,1062946280492335165),(246,131953945608225),(247,9187523502581048852632),(248,9150269674230261612576),(258,576496490391207965),(259,1085496716571312273),(261,42041886285923588054942381645627850922),(263,76473745663660875314561177),(273,1134990677303369817),(275,1116998272918601785),(276,1085473625417654417),(277,1135039063197180016),(279,1080992565912625264),(280,9150449853946866901047),(289,3947959051882494025745),(290,136905372786896),(291,15772238001),(292,139100838912178),(294,105563317338145),(295,8486186877131357364311),(296,138550948356203),(298,8855473044873370263623),(299,8596727727235715833911),(302,571996606812477373198469840918),(305,16644980865),(313,102815477915663),(314,9335169527061703123170),(315,1135039059975954544),(318,119311240331438),(319,1139543209896542384),(322,7084126252135101612096),(324,3800466176182080118798),(326,8929043853335708835897),(336,9150404801458388541468),(337,102265118662742),(338,873795096478441611),(339,133606770761839),(340,9298276039463570030770),(341,132506923630737),(343,138550679928951),(351,78620920307744),(358,1089977221353717857),(361,130307900006575),(366,9335142469171531227169),(379,139103993307323),(380,16242229367),(385,1134992874514653270),(387,136355548946544),(392,80273610948675),(397,133051376918556),(401,139104597450940),(404,133053390217294),(410,4353868498393367126038),(411,132506721951920),(412,1053968764360220768),(414,864793391291850816),(415,47153715167025545955475473),(416,13423403142),(417,15436669062),(418,8929066404872709161106),(420,129204361502862),(421,8117418660733243310228),(422,106114617491598),(424,127008761258150),(425,1135044011537080521),(426,9150666050924544901176),(427,139104463233217),(429,16980222109),(432,1486246156249423882),(435,128656552321162),(438,56523849684382739939655705),(443,132506923540685),(444,562982942729912346),(445,132505983885488),(447,463901001410535466),(449,72540161214212686892884000),(455,4722875442959758254112),(464,4169428079254035374094),(469,138554706968699),(472,16107839632),(473,14295900304),(475,6493974576207536177288),(477,1522279351851835410),(481,133055135768722),(486,131957100691567),(488,76473745415953549154984106),(489,6862891440530545819680),(491,72542264228618128427761696),(494,52778705821710),(496,129758144512189),(499,535976189177888782),(512,9335137998562622144688),(513,616563961856321683957622693966),(514,16980467889),(515,16980467899),(516,4612222008912633413674),(521,16644776088),(522,12953297041),(526,139103993299131),(538,132506923581645),(540,9335174000970892230833),(544,436896997912731673),(545,8965991418767879520390),(547,139104597401793),(548,120959836307539),(549,9298095841595022508138),(555,9335174031210683621558),(556,16107036719),(557,128655343706198),(559,1134992874514653262),(560,16242229475),(561,16242262243),(562,508960090381475872),(563,129758144315567),(564,4464643554371925901368),(565,544988886527975456),(568,1099011914909302966),(573,453131393450611783193021956147),(575,129207784415407),(576,8744747586220979339412),(581,133056611369071),(582,842273747041968275),(583,1139543212648243401),(584,7158165463547868733606),(585,9187564032779745771696),(591,76473044471181402642104431),(593,8965959893569615552647),(595,792729753094332555),(596,1085497268072161446),(599,869297544165040273),(600,138554707361915),(602,8633945489401927565418),(608,1135039063197065312),(609,436896998114123801),(617,1925315),(629,96218744406158),(632,2596450522304480526742089292513312),(633,1053968769125146726),(634,1085484072456175761),(635,72846377854976078946623658),(643,436892597718556694),(645,623996738956680505276966297632),(647,8929278044364891603040),(660,76473745668185918036304066),(661,508960090112655377),(662,53332220182593),(663,563003285641371677),(668,1139547061408899260),(669,35735872872462),(683,1094477526070542475),(684,133056611958907),(685,69520318709038622393761814),(692,1089974476467519665),(703,15053101678128404447290),(706,132506721837198),(707,128655343706190),(708,837770698042949747),(710,9335174027360312295618),(711,8929278100444950822976),(712,576496490458251281),(713,136355885326525),(714,106115422937263),(719,1085493969200996430),(727,133057082138851),(728,4464643538427195088921),(730,833234654902837280),(737,14351864145614343323654),(738,129205301371058),(739,14499438098204019736582),(740,1747451634491129890),(741,58639802162356030840946826),(742,15089733908562725388294),(743,9297843628467997237280),(745,136347495292943),(746,4169401057656271274009),(747,563014832191529019),(748,1135007169910759478),(749,123615875086320927827533838),(750,1040455772025577647),(752,129204428857486),(753,1040455771018903687),(754,136905372786883),(755,139102986404011),(756,1058442681200550027),(757,72542411802570718104207392),(758,553996086655189024),(759,1116998272919207993),(760,1058449279075877039),(761,15705358563),(762,1040432681274515591),(763,52779712512022),(764,531460493849018393),(765,133056611442774),(766,14942313105852063088706),(767,15052993570294320398402),(768,391856602652991513),(769,1139516821147631786),(771,19608425380136932850978873927885439042),(772,133606435250378),(774,15839289450),(775,124804368777350),(776,1121528813870399688),(777,103366643605651),(778,102816149790862),(779,1040455772226904199),(780,544971293066715168),(781,52778705797137),(782,1035908187906162790),(783,133048557821975),(784,4464575972337149952047),(785,1089951383434608754),(786,1080944184179867760),(787,702641815480746012),(788,1116972981198831736),(789,1053922586415644778),(793,132506990739645),(798,36574359938868021761269815),(806,16617236416925606785221221818539524102),(828,1012658830855501811504606494726),(832,136355684073591),(848,1089950282312065105),(853,1117021362931589240),(854,704545),(858,9298212957725321977899),(862,9596829722),(865,1094503914618151051),(867,1121529913046376658),(871,85771571437601),(890,102262702284858),(917,47832715468825),(924,1139543212648104124),(928,508960090113040409),(957,139101174456504),(967,138554169589871),(974,783705507583754289),(976,106115221397657),(977,508960089509019718),(978,16108011631),(979,121510599205058),(980,9003105606937009897651),(981,139101174235281),(982,66496823744058005826723980),(984,9187564043224166654127),(985,1094503917638443206),(986,562985691509047322),(987,576527830432489575),(988,4464621029226963206169),(989,460568706052179233198465007648),(990,15839617219),(991,119311240405195),(993,103366643826845),(994,1058448728514674830),(996,828762948495417479),(997,1121502421899804825),(998,103366643761179),(1000,8855301932278463569979),(1001,38690090871222505516490808),(1002,9335137998014409965762),(1003,136902150979737),(1005,15089733908563463725062),(1006,15436030071),(1007,1116998270905163831),(1008,16644882551),(1009,626472924513779033954521202872),(1010,136351656632407),(1011,16644489335),(1012,9039449596550288441400),(1013,72542411802572917127462944),(1015,8965991420966902775942),(1016,1062978716488294539),(1017,132506923163787),(1018,30238717452302),(1019,53330005139470),(1020,16980541611),(1024,1080917242789150752),(1025,9187564043226314105007),(1026,1139547611231568050),(1027,1121530463808848073),(1028,80273610948694),(1029,106663165255814),(1032,86322065752122),(1033,1134987379708313724),(1034,864771402066083904),(1035,80273610948704),(1036,1053944579600900150),(1039,130305081442464),(1040,8929260061856649109678),(1041,1040432131049119914),(1042,138555109113975),(1043,105565331054656),(1044,819735405792378934),(1045,96768768458891),(1046,106114617442461),(1047,139101174358176),(1049,133053390217302),(1050,1040432131183337622),(1051,139103053611202),(1052,136351656386614),(1053,1116998272918749241),(1054,16643973216),(1055,33248743951704575952740366),(1056,132505111371936),(1057,4612194960923368480800),(1058,869295341987176495),(1059,128658296463466),(1060,1139547611231617208),(1063,1139516821147631770),(1065,132506923581627),(1067,128653061865561),(1068,131956831346800),(1069,133053792837696),(1070,1085473625686343855),(1071,1139547611231699122),(1072,1094504467595583658),(1073,9298280537558256320614),(1074,1139547611231748312),(1076,16913465473),(1077,16644964481),(1079,136351656714294),(1080,869282697335013422),(1081,1094477525197996179),(1082,126454307151900),(1084,4685726898013906062843038862606392),(1085,1040432130981970062),(1086,1134992872366907451),(1087,837753100084912186),(1088,702645111263797276),(1089,105564794118208),(1090,15503745190),(1091,6604483882421463040082),(1092,47832514355238),(1093,15435948118),(1094,80273610948686),(1096,4722911482202070384665),(1097,1117025214578606256),(1098,132502963167313),(1099,16241320039),(1100,544983387358937113),(1101,842274297670213779),(1102,132505715417264),(1103,131957100232815),(1104,481918149437308975),(1105,128654538301536),(1106,15772238013),(1107,4612231017210057261081),(1109,132506654998729),(1110,35737282199569),(1111,517946946456313882),(1113,37783433377478385054007338),(1114,48384350666807),(1115,481917598876090382),(1117,797197610338566158),(1118,563014832325795950),(1119,6567734513308464062525),(1120,1099011915513651410),(1121,12550815898),(1126,134702188167317),(1128,4612122911024099860497),(1129,1139543209896444061),(1130,53199193063047703353057306),(1131,1139547611231649980),(1132,797207507151323168),(1133,806209208243904534),(1135,752166012715458582),(1137,37480390175748646505087004),(1138,136349106495504),(1140,6272586602632224104499),(1141,4612230989720387510304),(1142,1085497266260017296),(1143,129207784038539),(1145,1035930174715650106),(1146,1139543212648317098),(1148,1089973374069727248),(1149,517946396499173414),(1150,1089973374606598168),(1151,1139544862318485724),(1152,1116999922856960055),(1153,531455546046693401),(1154,4353949547791953354774),(1155,1117025760978100313),(1156,12685009038),(1158,1085497268072218825),(1161,131951059804241),(1162,1135043461780512846),(1163,103366643802259),(1164,83569326424078),(1165,1139544860908855483),(1166,1053944577587634200),(1167,15704383535),(1168,16376553667),(1169,9150639005137525235801),(1170,7084252354570109820987),(1171,1134992876326101017),(1172,7158178969948368552070),(1173,9298280542513307254996),(1174,62127709175825),(1175,684627416971264024),(1176,9150454358654328242328),(1177,1094477526070509718),(1180,1094477526070542490),(1181,106115422830746),(1182,7919394838),(1183,1139547611231781084),(1184,837731659003936800),(1186,1135043461848514738),(1187,7158178974346951868550),(1188,553978492321464352),(1189,4538335941879778246681),(1190,819750799357165583),(1191,8855274910683384119328),(1192,16980541660),(1193,10402136086),(1194,47830903504921),(1195,1094498968359362743),(1196,436896997308817433),(1197,576527830633832558),(1198,127007620407462),(1199,391845605321973785),(1200,544971293066723360),(1201,1040432681274704047),(1203,139104933011676),(1204,1121528813870252208),(1205,869298094524833945),(1207,15435948128),(1208,43432856993809),(1209,32437740740630),(1211,138553901154415),(1212,138546787590233),(1213,139103993348301),(1214,1135043461780562040),(1215,85768349687833),(1216,129207784300683),(1217,9297717521632325206048),(1220,128651115626555),(1221,43432856961041),(1222,106115221545117),(1223,139104395952285),(1224,869297544769020057),(1225,869295345208918169),(1226,7121267467951457173528),(1227,53332152631321),(1229,47832447057946),(1230,4353895520541424082966),(1231,15705358447),(1232,576527830432489579),(1233,8596714223584733315142),(1234,85217989885977),(1236,4722803380417313636369),(1237,1035930177131929702),(1238,10133700622),(1239,15435948079),(1240,1094477526137757862),(1241,9187564043226314383554),(1242,1139516820946133145),(1244,576529479699906619),(1245,9335137998015349522633),(1246,9596829718),(1247,133053390217312),(1248,127008760971407),(1249,1080966173405634672),(1250,576527829895536727),(1251,553978492321464349),(1252,136355548889177),(1253,76473745668182069678317762),(1254,1116994970424639603),(1255,139104597016753),(1256,869297544366366874),(1257,8375353294700285845542),(1259,1121523865061171353),(1260,1035929081647349934),(1261,531478088182710297),(1262,128655075172406),(1265,136351924822074),(1266,128655343706208),(1267,4353895520541424107599),(1268,391843407305375761),(1269,1094490721619607746),(1271,7084387477404552478753),(1272,9298280542513911234761),(1275,1121530463808970968),(1276,58639839069354975732777094),(1278,30238717460505),(1279,8486011236745889906720),(1280,9335174031210750476482),(1281,1121502422638190770),(1283,1058448728716075162),(1284,1089999765570019392),(1285,8634112156677228879995),(1286,977351494393888800),(1287,616567892008640794358029500486),(1288,102262836715598),(1289,136347495047183),(1291,139104530301141),(1292,128655746220065),(1293,1121528814205984976),(1294,463919145969926223),(1295,544971293066526745),(1296,1035933474257379361),(1297,7084207325725359611937),(1299,576527829895405623),(1300,121509458231453),(1302,126455515504777),(1303,126456723005504),(1304,562985691509030944),(1305,9150427318911669158008),(1306,4722803379867624931353),(1308,1085463728873414795),(1309,837769594638655542),(1310,15772434634),(1311,8634112134683976319087),(1312,73148904205551995882192912),(1313,544988885588344857),(1314,139104395854000),(1315,123615875086320927827410954),(1316,9187573055923462799573),(1317,1117025214511497391),(1318,126456722677824),(1319,43433863675930),(1321,12507189738243388162054),(1322,576527830633791543),(1323,47830702178329),(1324,47833118097433),(1325,8597223194669492920498),(1327,1089999762885664792),(1328,9298194943326745714759),(1329,1139540462862344379),(1330,47832447057934),(1332,9150404781668655431706),(1333,66526292623385),(1334,138546720129083),(1335,10133700634),(1336,614090801897562876594272870432),(1337,576527830432489551),(1338,7158129430352400441490),(1340,15089733922307694616582),(1344,133603750527158),(1345,576525631207882811),(1346,132506923409578),(1348,106115422879904),(1349,132504104689824),(1350,4464621025927757037585),(1351,47830903496718),(1352,6862706752261812838422),(1357,85217990074400),(1359,132506923630768),(1360,103366643630131),(1361,66498742345056558871937164),(1363,1121502422705299632),(1365,1085494518957547718),(1366,1085473625686147217),(1367,132506990485703),(1368,132506990485680),(1369,73146875099735434166681735),(1371,131957099716687),(1373,702640712008826895),(1374,103366643802266),(1375,10402136078),(1376,12550750365),(1379,1121515617918664857),(1380,139103993299146),(1381,15571148995),(1382,1089974476467519658),(1383,85771571175457),(1384,139104060407965),(1385,1134986279256711183),(1386,133605831155925),(1387,1040428282691068039),(1388,129758144053387),(1389,1121528814138876080),(1390,105563586494497),(1391,1058449279075868826),(1392,12550791325),(1394,1134992873239355453),(1395,69823804902845401920643094),(1396,1094503917571219669),(1397,132502896590990),(1398,11745411214),(1399,1085463728604979342),(1400,1094478076094660755),(1401,128655746261056),(1402,8966176092743431454914),(1403,73450582312183234219262006),(1406,806209208243904537),(1407,4169256924873861890073),(1408,16108044399),(1410,69823804902845401987997718),(1411,1117025214578606255),(1412,114912589840528),(1413,873796744135131270),(1414,8966135548799832473746),(1415,12886179873),(1416,1040432681274695830),(1417,752166012648308758),(1419,8523413684433464967302),(1420,1053944573828915243),(1421,1040450824424702118),(1422,15704383584),(1424,1085494517279613073),(1425,68727597850734),(1426,1139543212648112304),(1427,132504104689848),(1428,35667554925223303713710118),(1430,127008760782983),(1431,126456051982432),(1432,16644055118),(1433,1139543212648169617),(1434,9150638998538911440939),(1435,869298093920813089),(1437,16912490574),(1438,436892598255607833),(1443,136347495440417),(1444,6494042137344879288352),(1445,508960090113040416),(1446,43433863675926),(1447,48384350765111),(1448,12886081569),(1449,100059920646177),(1450,1099011915513610422),(1451,102265051004955),(1452,1080966175620202523),(1453,6715263404610951577626),(1454,8855256858896579870752),(1455,1080963972033069088),(1456,132506923581610),(1458,105557411618831),(1459,8929021365024385925136),(1460,7158183480145401471146),(1461,873801694353686703),(1462,1139547061408850107),(1463,1139547061408858300),(1465,824256600088977543),(1466,7158178970498392998043),(1467,4722803382616336891921),(1468,127008760971398),(1469,1094503917571063974),(1470,136355146301551),(1471,1094503917638443174),(1472,3549842618942379305518529517977622),(1473,1139543759182545066),(1474,1139547061341700271),(1476,139103993348271),(1477,102816082509966),(1478,4169459600052776476686),(1479,15704383574),(1480,1139543212648366256),(1482,1139547611231781052),(1483,1058470170803527855),(1484,8375371309099063795754),(1485,1040455770549117063),(1486,96768768532615),(1487,4464548963385379913745),(1489,55012581810496695578968118),(1490,132506923581615),(1492,824256050333147271),(1493,15906234534),(1494,134705611301043),(1495,1139516821147680944),(1496,553996086386753568),(1497,544988887064903712),(1498,436884901741330464),(1499,1121528814205984944),(1500,96768768688143),(1502,9335174030111037694146),(1503,4538335941879778517017),(1504,8928872712699228979226),(1505,1094503917571219657),(1506,75264155684704996470218931),(1509,96768432914478),(1510,7121271974850895151250),(1511,16644243545),(1512,134704335896755),(1513,83569393999950),(1514,9187564032779745771713),(1515,100060793077810),(1517,139101174431919),(1518,96768768655499),(1519,1089973376754573478),(1520,106115490054319),(1521,132507057832163),(1522,106115154288793),(1525,132506923163790),(1526,1035927981665935530),(1527,32437740740622),(1529,549474892626935837),(1530,563017027590438941),(1531,102816082436235),(1532,977396031527518352),(1533,563003285104230429),(1534,549504033309335631),(1535,4612235521359776063517),(1536,68727396507755),(1537,544988887132012576),(1538,72846488431799445993488416),(1539,508942495779250208),(1540,828762948695752718),(1541,576523981604872279),(1543,138548935098401),(1545,75264524642100620440240272),(1546,9150454358654328373400),(1547,702640713217220636),(1548,130303940485286),(1549,601696894284350887331099623488),(1550,9335142478522279706799),(1552,1135033558256771143),(1553,74962293209700666021634215),(1554,101167351849095),(1555,75264635363083714307678358),(1557,1117024664487215270),(1558,36574359938868021761269782),(1562,129204428857510),(1566,1085486821436424344),(1568,571986937804181850375137493024),(1569,139104597418171),(1570,106115422945455),(1571,9298249016208954138736),(1572,4612194978516896579613),(1573,123615100178949695544115210),(1577,1089998115162079377),(1581,1094478076094898346),(1585,508960090113040449),(1588,136903225057464),(1590,102816284008587),(1592,132502896591014),(1595,842274297670353043),(1596,1139547061408465073),(1598,1040432681274720431),(1599,4722911471757045719072),(1601,53330676514872),(1605,9187564043226314096814),(1607,139104395731128),(1608,495422350444249105),(1609,1139547611231748280),(1612,139104932995265),(1614,9187582063123052830896),(1617,12215058455),(1618,517946396499173398),(1619,544988887400448032),(1620,102264782405655),(1623,495439394686681135),(1626,32439284244505),(1627,1094503914685292727),(1628,36574359938862522055385113),(1629,576496490458316829),(1630,128651250065504),(1632,576496490458308633),(1633,6442835983),(1635,6442901527),(1642,869298093920878737),(1645,138555110088899),(1646,1099011913835569335),(1647,106115489857681),(1648,463918595744325646),(1649,100065758937114),(1650,130307631538351),(1652,9150269678078552309792),(1654,1139539910891790493),(1660,123315045737123898500644930),(1664,96768767647783),(1666,8633895939908206592014),(1668,563012080190840849),(1670,133056611442766),(1671,1121530463808970936),(1672,96768768655375),(1673,562985691509096480),(1676,1121528813869990059),(1678,106114617417881),(1689,68723436568605),(1690,1121528812595069073),(1693,121508652867762),(1696,134156727853234),(1697,129206375235754),(1699,517946946456313885),(1706,1139547611231781042),(1710,95662813478934),(1711,195614475623089175148057739279),(1712,47832514355250),(1713,98412129615927),(1717,136905372786877),(1719,9187537013930425073817),(1722,133603213631642),(1723,139104126623791),(1724,8855085744102180585504),(1728,9335137998562622144683),(1730,139104395952315),(1731,139104395739323),(1735,9150404794861318774800),(1745,123314123386407213708361757),(1753,819740900531331104),(1755,391845606865502237),(1763,16980467869),(1772,9150287688076464750606),(1774,6493974569610130817105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0402a88450a1d 0x98c231889f1856 0x9bc12f829116da 0x4411a83570b2a) (w 0x4601e8595003a 0x280a01ec1c1096d 0x140c02740558022 0x2e644a2404f80aa)) (q (w 0x13042ba804f0ede 0x1dac45181ad0ee6 0xb7c16181bb108a 0x13e02a80110b2a) (w 0x17600882df0491 0x251423e8a6f1265 0x1844ad876e80c3 0x13c2ba84fb1126))) (q (q (w 0x228c3b5805d0ee6 0x7240e78107108a 0xb0c05281490376 0x62c02a859505be) (w 0x174434404f8022 0x21a2027c055009e 0x1dc4422886b0802 0x7240e7804f0e7e)) (q (w 0x15400882df0586 0x1132008c5950026 0xa3c5e78b370b72 0x13e2ce842917b6) (w 0x13a02ac4170a35 0x244c0f8404f85da 0x176417814909aa 0x16e450587dd0b59)))) (q (q (q (w 0x1ee43124061879a 0x1fc030861d125e 0xa3c0c981fd00ba 0x339426781cf04de) (w 0x2f6c1088bab09aa 0x3762027c011009e 0x33a202ec069082a 0x7f402e864f074e)) (q (w 0x13540e7886b0f26 0x52410880110e06 0x13c5ed828f105e 0x524435844c80bb) (w 0x16745e78429105e 0x2f6c14782ed00ba 0x844176805d0802 0x19ca027c04f0e7e))) (q (q (w 0x1760a8876312be 0x85c02e81711325 0x4340a889710c9e 0x2f3c4d4405d8ea6) (w 0x5240b7816d0c9e 0x1d4c02e8695105a 0x13c43480110e06 0xc3c10b86ce80bb)) (q (w 0x18607d8149051e 0x65412f81b70551 0x24e108834d03fa 0x113204ecc230229) (w 0x20b4030409f82ae 0x17463f80618292 0x8a2055c04f10d2 0x2f3c4e48641051e))))) (q (q (q (q (w 0x329c226839d073e 0x17403080ab0e8a 0xd9a055c04f10d2 0x2dc29f8427065e) (w 0xf0411b826d0a3e 0x9bc0148878822b 0x4a60ca88850922 0x3c042811518a5)) (q (w 0x22145ee84290252 0xd3410881fb036e 0x12441478bcf032a 0x4560ca88850422) (w 0x10543a289a911c9 0x2f3c08a85450606 0x6544428491051e 0x109a08ac0610422))) (q (q (w 0x1441ae84d113d6 0xec401c82a50fe2 0x2d2c4a74039810a 0x5b6547866e8253) (w 0xe420a812908bd 0x10a40308bcf0826 0x292c24e84610642 0x6dc0fd81930686)) (q (w 0x2ac08a82110be6 0x44027886900ba 0x7643f880848073 0xa3c187830902e2) (w 0x6dc0fd81930072 0x2ac08a82110be6 0xe6027886900ba 0xc3c18181710a15)))) (q (q (q (w 0x184108828f131a 0x5d64498d788253 0xf541e1417790d2 0x97c0b9894500be) (w 0x5dc0ec8309061a 0x2f741528051084e 0x184108800b0012 0x13c43481290852)) (q (w 0x64c5d5817480bf 0x184108805f010a 0x45401c8129179e 0x13c434805d0156) (w 0x5240a589948073 0x1bdc344810d0286 0x105403482110022 0x48c1ce8bd280bf))) (q (q (w 0x5ce0348bee8253 0x234431b41759212 0x1bcc0a28ca902e2 0x44c108830f02ea) (w 0x2f6c4c6890900d2 0x13a443a85ac82eb 0x19f434686850aee 0x1a408985b302ea)) (q (w 0x5d65ed898d1212 0x72c03081fb032a 0x8440088291154e 0x8440ba830882ef) (w 0x73c611417580c2 0x244c0c5c34d03fa 0x2f3c22882110072 0x17408a8175051e)))))) (q (q (q (q (q (w 0x4403080ab10d2 0x194a01cc177009e 0xc0c0898433151e 0xa3c0308039082a) (w 0x21a402e811502ea 0x5dc008804f0156 0x6dc1d5809c8073 0xd340fe8093039e)) (q (w 0x1f740ba803900d2 0x17443480ab022a 0x8440088177009e 0x1a240a481728073) (w 0x2634187804f9212 0x1bdc1088291154e 0xc2202ec0110072 0x8444c6830f009e))) (q (q (w 0x13e01c80110dee 0x6543b485430f6d 0x72c3b981fb0aee 0x4437b821105da) (w 0x1db402e886b0ee2 0x257c3ab40618072 0x371c3b540938dee 0x16b42bb857d0ee6)) (q (w 0x150c26e80930d12 0x199c3b886f70ed2 0x24e108830d0292 0x6541a6806907b9) (w 0x18418681490126 0x1db4027828f0cce 0x4401c821110d6 0x2f94333404f80ba)))) (q (q (q (w 0x5145f780d30d12 0x62a030c0110dee 0x20b403c40938422 0xbb413f409d8292) (w 0x17c04e80608157 0x24c03480390eae 0x1e1a01cc05d009e 0x186a027c6fb0aee)) (q (w 0x1d5c069864302a6 0x17601c801d0cce 0x1a241768d330ee5 0x17410e84150612) (w 0x17600886f70522 0x1384321879d1921 0x1a240a4897280bf 0x17c10e8415061e))) (q (q (w 0x1db400886f70026 0x32c13381850072 0xa4402e822504d2 0x27641128bf480bb) (w 0xbac6b585770d12 0x87c64783090ee6 0xe400886f700ba 0x173c3aa405d8522)) (q (w 0x5242d9801d191e 0x4c02e884503d2 0x2f7a02fc2910072 0x8745ca864b01de) (w 0xbb4553820303aa 0x1694011805f01ea 0xe4009805d108a 0x2fba011c2910022))))) (q (q (q (q (w 0x199c37b86890296 0xf7202ec74700fa 0x1f402e841502a6 0x4c00e86670e8e) (w 0x4c011886b108a 0x246202ec0110072 0x4c3a3807d003a 0xbac344405f8072)) (q (w 0x5240a9814b155a 0xe400e866700ba 0x87c055405f80be 0x16e402e873f10d2) (w 0xe4009805f108a 0x16e437b40238046 0x2cea01cc0e7166a 0xa5a02ecb311932))) (q (q (w 0x14cc5248d0f0816 0x2cb4576405f9a6a 0x1cda030c19516f2 0xf6461e40938bca) (w 0x18ba055cd0f025a 0x14c44e740ef8e56 0x52e5ac82b2822b 0x9aa02bc0570281)) (q (w 0x9c25140018002 0x12340e5861282eb 0x183c18f895682ef 0x6e6309818b801e) (w 0x343400e844114bd 0x166a0e2c0130ede 0x7142fd41dd85ce 0x7960e78b82838b)))) (q (q (q (w 0x49a0f4c19706a1 0x297a0f8c5590e76 0x7c4009801d0a0e 0x156400886e701be) (w 0x7c63b785fb1a1a 0x8a603481071715 0x1564129ca651336 0x1dbc0f88a0902ba)) (q (w 0x17ec0e281870dce 0x7c610d84fe838b 0x1f245b4889b1251 0xe7c3c486490436) (w 0x1ccc1fc8451073a 0x4c17f82cb04de 0x1dd435487310146 0x9ec371828b0cda))) (q (q (w 0x15e42d083010f1a 0x15e43b58559038a 0x41c55e4261838a 0x172a131c5590596) (w 0x50437180cb03c6 0x4c13782631336 0x1684051830105fe 0x1cc435487750ab2)) (q (w 0x12c40e285790e66 0x85c5538c1c8147 0x1f403880130c92 0x12c417181c50af2) (w 0x8c68242638ab2 0x15e4051871504c6 0xb5c4a440a3838a 0x357c2e185c904e2))))))) (q (q (q (q (q (q (w 0x41c162823f014e 0x299403b807b1336 0xa7c60e8a09041a 0x1cc435487750ab2) (w 0x1b8c25880a30f12 0x37c6ae81c50af2 0x29e0e285790dc6 0x7142bc873316d5)) (q (w 0x282410480130ab2 0x1e2410180a7154e 0x28e0e285790146 0x12c2000c00104cd) (w 0x28a053c55905ce 0x2dbc3478c9902a2 0x15642588a63087e 0x1dac2fd8d0d014e))) (q (q (w 0x12c2106c1c50af2 0x8340f2c55903ca 0xb1c6c080a2841b 0x98e2ce841b16de) (w 0x12c41068a1903ca 0x343405387330ab2 0x7960e285790bf6 0x29c39982630961)) (q (w 0x4450c85fb1a1a 0x7142bc855903ca 0x8245b58012841b 0x1e24051826118f2) (w 0x343405387330962 0x4450c8a090bf6 0x7142bc855903ca 0x28e10684b109aa)))) (q (q (q (w 0x1daa053c2bd1185 0xb7c38a41c5908a 0x18ac015826f138e 0x474090811f0d1e) (w 0x28c05389390596 0x29c0d98c5a814f 0x296438a41e58146 0x1d740e2866d020e)) (q (w 0x6442d081b901c6 0x1d320c8c0a300a6 0x6b42d481f300fa 0x316c0c88933030a) (w 0x28c05381e50026 0x14e02981b8814f 0x2ec4ab81770c1d 0x2404541778146))) (q (q (w 0x9a44d88177037e 0x5dc2ab80a30056 0x28c01589b104d2 0xb8c65d88148057) (w 0x204409088130c4e 0x22e165829f0b42 0x5de1718add0281 0x1a5c3b28a570ce9)) (q (w 0x474053857502ee 0x1234083808b01c6 0x15d40518c5b1272 0x32c015826f014e) (w 0x47449389548117 0x29c2ba87650cea 0xa720bbc10701c6 0x46071802b0022))))) (q (q (q (q (w 0x5dc00881cf1729 0x230c04580a3057a 0x440e580528023 0x255a008c0a30116) (w 0x3c0cc85f30846 0x15d43a18121023e 0x446ba8933014e 0xfe4234402b8146)) (q (w 0xb9c2f38c5a80a7 0x47c0d58957083e 0x444998d750242 0x1c52008c02b0146) (w 0x278a015c6ed0afa 0x155400b83f91312 0x29e2d383ea8117 0x157c355417781a6))) (q (q (w 0xed428f85250a62 0x28c2d385a102ee 0x5c0c8c0110256 0x6ae1378011123a) (w 0x25440dcc499106d 0x14c443283210be6 0x6ac1f8892310be 0x4409580a30046)) (q (w 0x217c52d85f28357 0x4ac05181bf9926 0x6420d5c1ab0022 0x247422d89230516) (w 0x6ac011802b0d56 0xa4c0df41918022 0x644008812b0146 0x6fe63e801c8357)))) (q (q (q (w 0x1bda0e2c5f30322 0xac50c815d0afa 0x18dc2be864883cb 0x6d44de8200841b) (w 0x2dcc06580e1001e 0x79400e8195106a 0xc842f981c5051e 0x13ca0e2c0110322)) (q (w 0xfa4065833b106a 0x8c045858707d6 0x1aac0c885a7003a 0x116c29183b50356) (w 0x4600880a3038a 0x64633e857d0d1d 0x83400e82ef19a9 0x5440ad891d0322))) (q (q (w 0x5244f281e502ae 0xba43e141ab8256 0x1e466f8b0e838b 0x71458782e30292) (w 0x19fc0a6863883cb 0x7940d5414d959e 0x98605282c283cb 0xb7c0d542638292)) (q (w 0x1dca131c1ab04c6 0x794132c71d02ba 0x15d450c41e584c6 0x204a0f2c26303ca) (w 0x992131c62b0aea 0x262132ca190aea 0x8c04c4267859a 0x9c6298851a84db)))))) (q (q (q (q (q (w 0x262044cc990111 0x2c152405d80ba 0xa3e2768cae84ff 0x3c2148c007093d) (w 0x137c5c640f184da 0xa962cf87a484db 0x1ec2154c2d30079 0x16cc2c542bb8bca)) (q (w 0x5a65658168857b 0x2672160c54b07d9 0x74421c42c58a9e 0x17e2f2805e859b) (w 0x1932169c5bf1881 0x170427842d7862e 0x12e0b5804a85b3 0x7f2174c5bb0b59))) (q (q (w 0x2c14842ef8382 0xc9e04c858e8523 0x12a1a1c5e51365 0x266c021404b8236) (w 0x1b8c1a6c1e50022 0x1baa1a8c1070022 0x441a88575069a 0x1764371434d820e)) (q (w 0xd7606f80a686a3 0xd361a688c30255 0x1e6a1b3ccbd0ee5 0x29a1b8c78d0aea) (w 0x259c05140a787f2 0xa043f443a3869a 0x28c2d386ab0a3e 0xed41fd80111032)))) (q (q (q (w 0x2a0421d820e874f 0x4405182950746 0x207c2cc43ad869a 0xebe23482ed0a4a) (w 0x4440c83a7169d 0x169c1d743a78aaa 0xebe13789e5069a 0x28c17681150619)) (q (w 0x1aac1fc83ae8763 0xebe4f2834d0762 0x14c41d183ad01e5 0x5f21d6c34d0146) (w 0x180a0bec34d075e 0xd340be82e3014a 0xd341718d3a82fb 0xebc0e78a62875f))) (q (q (w 0x29a21d7c34d0c06 0x14946a043b180a6 0x28c2d386ab00a6 0xee613783af13ca) (w 0x28c1dc85311a81 0x31fc35543b9869a 0x10a44f283b9075a 0xeb61d781e50b42)) (q (w 0x83406f898b0b0d 0xfe41d3420d82e2 0xebc1d683a30d56 0xe8c106891c8747) (w 0x4440c817d03ca 0x5f61d789e5075e 0x27920bbc3ff02ed 0x206406f83b5014e))))) (q (q (q (q (w 0x5f404540a78022 0x29c28f85250abe 0x28c2d385a104f6 0x4440c817d0056) (w 0xfc42948864814f 0x147c2f983b506ba 0x1aac42f85311502 0x440518819014e)) (q (w 0x2a6c55e40a7869a 0x166c1c08b9482fb 0x14c424c82e70662 0xd3417380a683cb) (w 0x29e1a680a70492 0x3442106c1070d79 0x29c021434d8406 0x178400940118022))) (q (q (w 0xc32053c06900fa 0x22021aec2111212 0xe06228822317f6 0xe8e3b985770ded) (w 0x1dbc44b833908ed 0xe9e45087328673 0x4c4ec82250de2 0x191c121874a875b)) (q (w 0x16b4423854f0df6 0x25c1d684f5002e 0x14cc5b080f10256 0x72c1658099175a) (w 0x4c0ec81d109fa 0x8c6b589d91042 0xeb656a827c8487 0x26bc4e284510ed1)))) (q (q (q (w 0x13c5308474875f 0xebe4d783af0b4e 0xebc0a484250261 0x1efc58483db0546) (w 0xeb422985f30976 0x4c01183970132 0x75c0e587a707e2 0x7640e884fd090e)) (q (w 0x8c6b5882105e6 0x90e24d82430ade 0xc7437884b9074d 0xb2c00982430642) (w 0x35ac4ec82250396 0xce43b4424383b2 0xa8c04d83808547 0x6140118099012e))) (q (q (w 0x74400e80130002 0x28b417280c703ae 0x30944298d6b0002 0x4063819f08c2) (w 0x74427e83970486 0x25e2438d6b03b2 0x25e04b81d90c65 0x324c49f89211779)) (q (w 0x25c17388210a62 0x1d1a04bc1d91ad6 0x2d44228876919c2 0x8c04c84f5002e) (w 0x24841f883971ad6 0x74427e84fb0ac6 0x1fc221409b83b2 0x26c1e783b30a3e)))))))) (q (q (q (q (q (q (q (w 0x158c03484fd1242 0x26e0ec81d109f6 0x31e30e8ce11119 0x2bac0fd81930135) (w 0x26e0e880970396 0x67e00684f50109 0x67c00780c70e49 0x15bc299839700d2)) (q (w 0x2f4460440c78326 0xcc45a8837b084e 0x2c51c827f00a2 0x26c2b78533018e) (w 0x7ec5588d6b0046 0x13f40e58aeb00d2 0x26e0e881d9012e 0x31b430780bb12ad))) (q (q (w 0x26c11a8c7704d2 0x7440e581fb0326 0x225c594409b812e 0x18743158a3f0c46) (w 0x226c56e81448177 0x64c0c280230176 0x31b4065806903f6 0x121c0e58aeb0232)) (q (w 0xf40e882e509f6 0x35ac23081d9012e 0xec05d40c78136 0xf406382690466) (w 0x7ec0c9818505ce 0x25c27d84870396 0x26c23081d903a2 0x14dc1c0403d9ad6)))) (q (q (q (w 0xfc4214856f0262 0x3f40328451089e 0x21469a80950546 0x7c0eb8d6b0132) (w 0x13f41cb84fb090e 0x61457581d903a2 0x25c0e581fb0326 0x2f4004800d03a2)) (q (w 0x9a401e82410166 0x35ac4cf80230136 0x5140ae8326803f 0x1a40fd81850546) (w 0x7c06584fb090e 0x74404d8461096e 0x72c0ec809715d6 0x12dc4cf80231ad6))) (q (q (w 0x72c6b5809b08c2 0x29842d6401f83b2 0x1bda01ec54f08ea 0x25fc333409593de) (w 0x344c379409781f6 0x2ee1a581328137 0xa72063cc010ed9 0x8c41a8269003a)) (q (w 0x4660db8bec81fb 0x4ce00280090109 0x19d20cfc15b16ed 0x740a94243967a) (w 0xa8e5a3871a82a7 0x1e4a118c2310da1 0xbce372871704f6 0x982193cb4b0f25))))) (q (q (q (q (w 0x204084426185be 0x19c0328b51003a 0x19e461814904c2 0x54a130c3d90a7d) (w 0x54e0a48415105a 0x1d3a19cc2130bd1 0xb6c382434b80fa 0x1e1216dc87d0cfa)) (q (w 0x1d3a1bdc75309d2 0x15ec373425584aa 0x10ec56443818da2 0x28c1d583a786c6) (w 0xebe3a088fc875b 0xfc44df83ad158e 0x6dc13e43b98e76 0x1f54247832f150a))) (q (q (w 0xf0e05183ab0e76 0xee61e183b90f21 0x1f5456383af0dfd 0x1bc41f883ab0146) (w 0xe9c4df83b90af6 0xe9e19483ab0146 0xebe378857b0e75 0x23f21dcc1b70145)) (q (w 0xca4009801d0882 0x26fa1e1c9bf1066 0x2ccc47c43cd9762 0x28c1ce839f0dfe) (w 0xf3e4df83290756 0xa4c105c4cf0415 0xf341cb83ce87ab 0x1a845998790879b)))) (q (q (q (w 0x15ec5d88397073a 0xca41d580a3079a 0x2d9c16e4329937e 0x26d216ec15b02ba) (w 0x15ec376867d052a 0x55c0a888fd05ba 0xb764df83ab02ba 0xf361d5829517b5)) (q (w 0xe9c1d5820b0145 0x1bb2105c3af075a 0xf3e2d385a11702 0x9641e782ad0281) (w 0x37c1e6820b04de 0xfec47e83d50702 0xeb405185a70652 0xb744df8833075e))) (q (q (w 0xee41d583a70786 0x2efc22d420b8786 0x103401589e5123a 0x82c64c88650faa) (w 0x126c19583250852 0xb7651d86ea855b 0x34d2194c5770e39 0x275a192c32d064a)) (q (w 0xddc19843a7958e 0xdde095820b0a66 0x5e00b80230085 0xeb62988921106d) (w 0x82c00885f30f51 0x19d42bb865a875f 0x117423a804e8773 0x4ac2d385a908a6)))))) (q (q (q (q (q (w 0x2540b383288787 0x298400b41678772 0x82c19987b30653 0x29b437943cd8256) (w 0x1d0c2bb86f0879f 0xf664a583b887ab 0x17b20cfc5a1033d 0xe7420a86ed02ba)) (q (w 0x67c31b83250dfe 0xe8c195832d088a 0x28320cfc429079e 0x19f40a884290b42) (w 0xe8c378819f1452 0xf6e28a8a3c8657 0x15c424383c31479 0x1064095820b0787))) (q (q (w 0x91c5f6432b8656 0x4ac00e8293036e 0xf661ec801687bb 0xcac1ec860907b9) (w 0x544095820b0852 0x1bc40cf8a290cfa 0x29820cfc4190746 0x10640cf832b8c12)) (q (w 0x67e10580170256 0x1bdc15687eb0b0d 0x10a422e81ab075a 0x82c0cf853100aa) (w 0x133c4528b94855b 0x5c15688f287b3 0x12641ec83ae855b 0x103410788650526)))) (q (q (q (w 0xeb437b89db0cb6 0x5c2d382ad0876 0x82c0cf85310de2 0x10641ec419f8832) (w 0x34c48e420f8416 0x4344328141158e 0x6ac2f981910932 0x10fc21d83ad041e)) (q (w 0x5c298892100aa 0xee20c8c19f0416 0xe8c107c5a713b6 0x4ac46082ad94c2) (w 0x6441058017082e 0x15b4243803c875b 0x16a42d083ad07ba 0x1542298419002e))) (q (q (w 0x4ac10588c1009e 0x27a01ec191082e 0x10a42d083b90446 0x6441d1819f0aee) (w 0x29841ee83c2813f 0x106409580170c12 0xeb604f820b0322 0xddc607838f04ed)) (q (w 0x2b1c20683f1087a 0xe8c01e809f075a 0x15dc0c883d5079e 0x9a201ec5a1033e) (w 0x32c06f82dd07b6 0xfb410580170256 0x4ac2b38ac706c6 0x276c1dc83f107aa))))) (q (q (q (q (w 0x27e2d383a3002e 0x27c2b68d6f07b9 0x29841d189db0772 0xf5409585a7002e) (w 0x9f40db8d42813f 0x2b1c1b1840b081a 0xab20c8c12b07aa 0x4ac0c8841115d2)) (q (w 0x15dc32841918416 0x2f0c04f419f8c6e 0x644105812b06b2 0x59c51a409f802e) (w 0x59e1d185a10772 0xe740cf832504ed 0x5c1d18167073e 0x12641e64167879e))) (q (q (w 0xee20c8c01714c2 0x4c00e8b4d02ae 0x83c00b427d8746 0xab60c8820f8746) (w 0x84c0cf8b511315 0xc940538394864b 0x37c13e82ad074e 0xd7c1ea80170b52)) (q (w 0x4ac0c883cf06c6 0x8c149816684fb 0x27c2b8827d05ba 0x126c3d1827682cf) (w 0xf3c1af819102ce 0xca44d141678746 0x114c22e856b009e 0x59c19886c70a66)))) (q (q (q (w 0x169c2d483630842 0x82c09583d5013e 0x5c195820e809f 0x59e027820b0256) (w 0x91c53a81cd17d9 0x15bc2898427036e 0x7451e845d07ba 0xf5404f804f02ce)) (q (w 0x13e01e820b0256 0x13a04fcb4b045d 0xf601e820b12ce 0xeda027c0a30b59) (w 0x15a01ac081006a 0x1f45e5405784de 0x2d6c36c416780d2 0x4c20c8c14101be))) (q (q (w 0x73612080bd0166 0x5a105c22717ad 0x83e03a81050002 0x12da120c2930be9) (w 0x9f627d84fd09ee 0x8c38d80571905 0xab41a486aa855b 0x1d4c3b889710c9e)) (q (w 0x434011871b059e 0x1a543818bef00d2 0x1ba44cd8016855b 0x1a54381810d055a) (w 0xab42e98012855b 0xab634a870317de 0x704190831d0979 0xc9628189f085bb))))))) (q (q (q (q (q (q (w 0x25a2194c0a5058d 0x20d2195cbb706fa 0x1b721acc237016e 0x2fb400e43779336) (w 0x2644e2871286fb 0x18e21d6c70d071f 0x197400e80810512 0x1c4c3868069151e)) (q (w 0x9c0148b7b0e16 0x20400e40298e1e 0xa6014815516a2 0xebe02681171029) (w 0x1221dbc7ef140d 0xf42d643c3948e 0xf3e6ba86d2879b 0xf6e37683d594ca))) (q (q (w 0x19fc587820d17de 0x1a41ed420d80d2 0x15dc6e3871c87b7 0x8341d783db07bb) (w 0x11b451783ad0052 0x11b4517838e875b 0x1fc1db86ed07ba 0xeb45a88155003a)) (q (w 0xa4384820d075e 0x89406f8b12841b 0x148c369882716f2 0x23bc40a83c10302) (w 0xa4106871308ba 0x14c43f140298e1a 0xe3e1fc83e8841b 0x1db21d6c06f0c95)))) (q (q (q (w 0x1455943af82ba 0xbf410181ea876f 0x16cc25a41eb8602 0x2fb21edc0990b72) (w 0xf7642e82190396 0x22f21ffc33312b1 0x65c61544118a82 0xede07183b68827)) (q (w 0x1a5420884df0d09 0x106e2a980428823 0x210c40a44398496 0x1da2221c8130c4a) (w 0xa0457e424f849e 0x116e5398790888b 0x274223bc2670edd 0x1fdc373447d823a))) (q (q (w 0x1b2c0e3807d0046 0x1d820e3c7510ede 0x1c6436587510c02 0x71e00e8671038e) (w 0x68a241c3c90775 0x71a242c76f04ce 0x1a4c08682d511aa 0xb5638087990756)) (q (w 0x71c51882110e31 0x1e6416a81490406 0x1a4c0a481730e02 0x5bc5e042d58e02) (w 0x160414f830d05aa 0x86422d416f8ea2 0x1c641bc82cb02de 0x71c00d875101da))))) (q (q (q (q (w 0x1ce2076c4770aee 0xb2c245816f964a 0xb5410a81c685ab 0x68c0768799056a) (w 0x72c27b41a388ee 0x36c0b788931712 0x28c26381c71722 0x71c0d18215007a)) (q (w 0x36e0768799053e 0x71c0c3828d1769 0xa7c38c803d0f2e 0x2ff43a840ed8ede) (w 0x1e44076801b0ede 0x1212076c20301b6 0x1e2c26d81a38146 0xad60c386e6851b))) (q (q (w 0x3b216ac4df0ea1 0x9a2076c1c70422 0x11dc2d643798526 0x137400d829f007a) (w 0x116e06d87910f06 0x16b415a899b0ec1 0x1e0c26e81c70036 0x1e4422d87970b6e)) (q (w 0x187c37340db81b6 0x36a0c3c1c7030e 0x1a437381ff032a 0x3b40e381431336) (w 0x6b40d987610e02 0x118415440db838e 0x50c373806910f6 0x36c0e3814101be)))) (q (q (q (w 0x1e5a076c7610346 0x6c5a583f9079a 0x1a452041a384ce 0xad60e3814312e2) (w 0x1d4415a81a30f21 0x1dbc06d80ed0ec2 0x1c6468e869281b7 0x55c0ae81510ce2)) (q (w 0x2b7c1d540ed838e 0x61c0a241a38146 0x2424034876f01da 0x99c00d85ad038e) (w 0xe7441f401b8ede 0x371c0d141879696 0x43434984850146 0x71c39d8b6b0e02))) (q (q (w 0x1dbc07680db020e 0x101414641a38036 0xb1c3808a310f32 0x8440e487910e32) (w 0x6c0d18203042a 0x1dbc07680db020e 0xb543c8401b838e 0x36e00d81c7042a)) (q (w 0x1e0c076c4cb04f9 0x137c27481b70f22 0x36c0e387510916 0x12540b4401b8036) (w 0xf7c24040db848a 0xbd404c8cc08347 0x99e0ca8c70838f 0x84c1af892d0c71)))))) (q (q (q (q (q (w 0x6540fd870b048e 0x8c0e082670e2e 0x65412381fa84cf 0x8c40a887b00a2) (w 0xad61098084851b 0x21ec0fd828d0012 0x2bb2146c1b7032a 0x65441a828d004a)) (q (w 0x6c26f8a82851b 0x26410a87170e16 0x8c35b82670dda 0x65461a802310b6) (w 0x306a133c0230d6e 0x65401181fb1736 0x7240ea886085ab 0x99c146845d05aa))) (q (q (w 0x16b2133c0230d6e 0x99c051809915e6 0xa36011885b0046 0x8c00780e10539) (w 0x21410a8bdc85ab 0xac1424025804a 0x2bcc04c80251266 0x1adc0ca828d04ce)) (q (w 0x258a012c0230e36 0x25746094285842a 0x6540128245042a 0x175a012c0230d6e) (w 0x166438e42f58812 0x306428a81cb05ea 0x5d441a84530dda 0x6b440a8b9d1736)))) (q (q (q (w 0x1adc0ca81fb17ba 0x1c5c14682670e2a 0x2d441f342f58046 0x26413685ad0e1a) (w 0x316c01586390e2e 0x99c57981f503a2 0x1c2c01286b7051a 0x9409982f50046)) (q (w 0x94275887a804b 0x9601186b7032a 0x18e401180710e15 0x1ada012c023004a) (w 0xae01280230426 0x2e5438b88b30e39 0xb540e781cb176e 0x2bcc0d689630e2a))) (q (q (w 0x114c41a82670022 0xa3440a823716f2 0x65438481fb17ba 0x1adc012802b15ae) (w 0x5545a640258046 0x23ec68082b08057 0x78415841f5845a 0x199a0f0c22d11f6)) (q (w 0x139c4dc426782ba 0x19cc64c866e84db 0x16cc33a85b90b7a 0x18d403886d8851b) (w 0xeae509864e85eb 0xf3620f85171235 0x8c36b814902f9 0x8c021830d024e))))) (q (q (q (q (w 0x1b721f3c21105c6 0x964204c6e50b7a 0x227c02180750b5a 0xf9c42782250146) (w 0x6ec1ab80231946 0x9bc0e78b6f052a 0xb8c5c181c90612 0xa3433340758046)) (q (w 0x107e4cd8408851b 0xa54052814919c5 0x72418481cf16de 0x2e0c03a810705c6) (w 0x14c460a40758046 0xb8c01187f90392 0xc34166893088b7 0xdda166c2e30046))) (q (q (w 0x56c3b843b18762 0x358436e44778c9e 0xec423b87d3090b 0x21ac2cc82250a4a) (w 0x75408382c30fce 0xc4052826f052a 0xc2c1868a8b0652 0xc601182e30086)) (q (w 0x10a052c94d0285 0x9bc01881490762 0xca601182950fce 0x213c11280530909) (w 0x9bc0218329020e 0xca601182950fce 0x24ec0838c7f06ed 0xc8c3fc842910d6)))) (q (q (q (w 0x10c19485251236 0xc40a4802305c6 0x27a43274329852a 0x10c14a83290dd2) (w 0x5241f380230026 0x292194c03102e2 0x24ec08380231336 0x5c41948baf0392)) (q (w 0x8c02180310292 0x28342b5403187ce 0x2484214843703ca 0x14c422385f3083e) (w 0x326446b83cd04e2 0x1dec49d81070536 0x116c16182cd0292 0x10c17180750062))) (q (q (w 0x52408383770046 0xc422d82cd1276 0xc6011804300ea 0x32640cd85bd1631) (w 0xf6a01cc0130072 0x1ad203ac76b0b7a 0x26401c86f70b66 0xe603a81af03be)) (q (w 0x1d4c0398ce10f09 0x29646d82c280e7 0xc320d7ca8b0131 0x3d443582e307a2) (w 0x2640118039035e 0xc407a41af835a 0xb0e01c81e58132 0xb363b485b30f0d))))))))) (q (q (q (q (q (q (q (q (w 0xb0c01c8b270131 0x9bc18280a48653 0xe404c85a30652 0x35a01cc1af035a) (w 0x8c36e886f0b66 0x37c02140a58132 0x8c16180a50072 0xb7c04c40398132)) (q (w 0x35e1468098814b 0x8c36e85b30dd5 0x87c04c41af8132 0x15a2161c0f5051b) (w 0x8f408a80990046 0x264011886b022a 0x2e62146c2c3051a 0x358402142c3897e))) (q (q (w 0x8940118c9910de 0xa3404c830904de 0x2fc5cc82708653 0x2e5425f81e50476) (w 0x8c03a85a50b42 0x8f205fc09910d6 0x8c19480bf0062 0x240a05fc0990072)) (q (w 0xa5406b81af0b46 0x264184826f10d2 0x2fe05f828d044a 0x2cea11dc07d00b9) (w 0x16e4381427180fa 0xe4158428d8dee 0x168411280bf0596 0x2641718c99051a)))) (q (q (q (w 0x35ac166428d817e 0x6bc43488b7031a 0x1bdc2d9870485c7 0x29605280be8653) (w 0xa3405282e30651 0x29603a80bf0476 0x29404c82ed01e9 0xb0c27d40a5817e)) (q (w 0x168424a8c8b043e 0x2fe04c80230b4a 0xb340c6827103e5 0x1d443481af017e) (w 0x1d601c81df0b4a 0x51205fc5230035 0x16e439f41f39946 0xbb404c423b8e52))) (q (q (w 0xa36018809884e3 0x1d2161c50316dd 0x22ec20042e389aa 0x9c411d85a505c6) (w 0x1d404c8c990072 0xb8e281835680eb 0x17602e807d00e9 0x1bda03ac1c90c05)) (q (w 0x1a221abc6ff0b7a 0xeb21bbc6910b7a 0x1be03786430b7a 0x1e021d6c21d0131) (w 0x35a1d8c7690b7a 0x25ac03783cd8fea 0x15941d6830b0292 0xddc4e7805d0132))))) (q (q (q (q (w 0x29403a8357021a 0xbc15b805d0132 0xd5c116837f0762 0x80c01c80230b42) (w 0x17408a84630036 0x2640ef80a500ea 0x201420b88d68073 0x1bc482801a80df)) (q (w 0xa341ab804301aa 0xc24137829501ae 0x26401185a30072 0x8c204805d014a) (w 0x264176805d0132 0x17407a805d10d6 0x176402801a8073 0x1be39485b30e85))) (q (q (w 0x132c23083e10611 0x15941988533043e 0x1bc01c849b092a 0x2a7a03ac0991932) (w 0x1d4052c099043e 0x229418440758072 0x2945ea856506ea 0x1d41978099043e)) (q (w 0x26464c806f0072 0xc240e58b6080eb 0x274c04c821f0072 0x29424385a50b46) (w 0x87c5db82cd031a 0x32640d780390996 0x168c4e941158132 0x23ec00d428d8b4a)))) (q (q (q (w 0xa344298b550652 0xb340c6811504de 0x132c0528bb7090e 0x32640d78075043e) (w 0x1d601c80990046 0x101418681491b6d 0x10c204843f06ee 0x167401883570046)) (q (w 0x26401c82ed099e 0x5ba03ac07501ea 0x21a404c8271043e 0xe603a886b0072) (w 0x21ac10c823b0801 0x135404c80390026 0x32d41ab407590d6 0x4c5ed829501ae))) (q (q (w 0x1d464c84090072 0x6a052c0990046 0xddc21f8967194a 0x3440f28357014a) (w 0x2f6c137829501ae 0xe400980230812 0x1d604c80751932 0x1d2052c0710741)) (q (w 0x6a03ac09905da 0x1d4434411588e2 0x79603a80f4831b 0x2fb211dcd6b17d9) (w 0xe400982190046 0xe9c1e642718132 0x52413884950656 0x8640fe8069031a)))))) (q (q (q (q (q (w 0x6bc04c80390026 0xc32037c07500de 0x634011806f0476 0xe400980990432) (w 0x11c2037c07501ea 0x13ec2b281b30046 0x2edc2f981cb10ba 0x79404c8219039e)) (q (w 0xe400981b7031a 0x329419440f580de 0x35c068826f0366 0x1bc0e5885d052a) (w 0x6bc04c80390026 0x6a01cc075031a 0xe60f2803901ea 0x5d4314406f8b5a))) (q (q (w 0x1f8443d810506b2 0x41203ac7e70242 0x1d603a87e71272 0x193c38d81590f25) (w 0x7ec03f8211042a 0x26616382cb0402 0x26206bc0df0ec5 0xe00189390342)) (q (w 0xdc204cc20303f5 0x9e01382ef05ce 0x1a406bc0d70289 0x24e4374802703f2) (w 0x1d403788d9058e 0x9e01c82c70596 0x1c6c01382e5029d 0x1fbc16382df058e)))) (q (q (q (w 0xdec39f82c90006 0x1d43e2804e8007 0x193a013c0390326 0x26401380810b22) (w 0x8fc01181930e36 0x14001837b0596 0x16b2013c2c70072 0x26601c837b00ea)) (q (w 0xc04c8b8312f9 0x9e01386290466 0x1d40138981009d 0xe4001846106f6) (w 0x53c06b40038592 0xb940fd81950dd2 0xb1c00182df03a2 0xe5c580690382))) (q (q (w 0x29d4108853b0e35 0x41c39f80690266 0x9e32781c10006 0x13401380811465) (w 0x5443b840278006 0x1d8c06f8695028a 0x13601186e9095e 0x1400887ef0145)) (q (w 0x8cc461404f8012 0xa8c0a280df0dd2 0x4cc026811f0ec6 0x302c00d404d80d2) (w 0x20403f862880eb 0x2df403a878c8133 0x9e01c8763004e 0x262c06f8d750dd1))))) (q (q (q (q (w 0x11dc3b18027157e 0x1a402680990c9e 0x21cc00d40278ea6 0x37406c8678809b) (w 0x11340a083990092 0x1c1c34f8039089e 0x1f6a03ac70b0e22 0xe6402483d500f6)) (q (w 0x434376844f089a 0x1c1c34f8075020e 0x1d601c870b0e22 0x4fc3ed83351b45) (w 0x29340d2409980f6 0x1734012860b0092 0x5044cd80d90da6 0x2d9403b807b0132))) (q (q (w 0x1c3438887070d3e 0x266218842d0e16 0x299408383cf0dd9 0x140c04c814317de) (w 0x19fc58780750e1a 0x9438940758e1a 0x1c34413854f01e2 0x26403a870e8133)) (q (w 0x35e503801280eb 0x3d6298805512cd 0x4fe33685750ce9 0x169c28d83b504b9) (w 0xd4402180df044a 0x4401e823501ea 0xae015870a829f 0xac31f821d1799)))) (q (q (q (w 0xfec57f8b4d0a56 0xbc2b2813f02ae 0x37c1b38013003a 0x98a015c01106a2) (w 0x8045c581970242 0x2a24132402f8366 0x27040fb82bf0292 0x36c115802b005e)) (q (w 0x3d41a880430472 0x53c008803d046a 0x1a41328a648057 0xd42017c02f024e) (w 0x10c00882251ac2 0x7414b414f84de 0xb9c621859882b3 0xf411a856d029e))) (q (q (w 0x53e008802b0a2a 0x5d6190883703b9 0x6363aa85750e99 0x7409f8157169a) (w 0xd4406f802f0026 0x53c24c817506ce 0xf411a80430472 0x4401585150642)) (q (w 0x2dac0ac820c8057 0x7742cc81d509b2 0xbe018832105ce 0xcec61085750efd) (w 0x7440be414f831a 0x4fc00e81b317da 0x10c1a8836707f6 0x4401e80f5046a))))))) (q (q (q (q (q (q (w 0x37c1f6802b0be6 0x169c07a814f06a2 0x8d4021802b0be6 0x1f2a0a7c011007a) (w 0x1f5c09f41598422 0x53c0a4826502ae 0xac2f980f506ce 0x93441680968057)) (q (w 0x84454440f58292 0x84c01a87ee829f 0x2d440a3870917ee 0x5740a480f5029e) (w 0x25c17080f881eb 0x57407a801d049a 0x3e6133865c81eb 0x552033c0f500cd))) (q (q (w 0x54c07d40f5803a 0x3d600e80f501f7 0x5620a7c0fb02a9 0x57404c41598292) (w 0x5660a780f502b2 0x1fc13f842100b1 0x1662918087036a 0x8dc60d84a71445)) (q (w 0x1f2403180590046 0x8c38481470526 0x84c0ef80250be6 0x2d440a780f502ba) (w 0x54c36740598046 0x85c3e5414796a2 0x5f64d0871682eb 0x17cc23885331a69)))) (q (q (q (w 0x28640be8a8100be 0x564033802b02ba 0x53c0a3817500b2 0x16601c814901ea) (w 0x2eda033c8ad0c7d 0x29ca07ac6110b5e 0x74455141478072 0xe2c1f6415983a6)) (q (w 0x16ac06983fb028a 0x118411b837882fb 0x3845d284cb160e 0x222c4b7817d0cd6) (w 0x3c272877f0f4a 0x1cbc27680130326 0x85461a418d89d2 0x1dfc3d2818d0343))) (q (q (w 0x13b400984e909ca 0x13943f9877e831b 0x63427680130f4a 0x218400d418d89d2) (w 0x6be01c8a82834b 0x29520dac91508d1 0x147400d41dd8072 0x7de28d801a83cb)) (q (w 0x6a0fcc51f0035 0x117400d42018a42 0x876281853c841b 0x118a115c7ef0035) (w 0x145400d42398a06 0x8fe28c801a8477 0xc02126c5130035 0xe417d425d8072))))) (q (q (q (q (w 0x99601c845084c7 0x6a138c0390899 0x14d400d427f8a62 0xade01c855e851b) (w 0x1572163c0390ac1 0xef400d42c98072 0xb861e0801a859b 0x6a177c039089d)) (q (w 0x140c11e4235846a 0xbee299801a847b 0xbf211bc2370035 0xe417f42fd8072) (w 0xc06281885a85ff 0x24aa184c50308c1 0xe4513430b8a06 0xcbe3d9801a8653))) (q (q (w 0xd4a19aca170035 0x2d5400d43518a06 0xd5e57b801a86a7 0x2db21accaf10035) (w 0x251400d43758a06 0xdee281853886ef 0x6a1bfc503188d 0x2e5400d438b98b6)) (q (w 0xeb666d801a8743 0x6a1d8c0391121 0x2c3400d43bd99ba 0xf36500801a8783) (w 0x6a1e7ccb70035 0x115c00d43d19092 0xf6e6aa801a87ab 0x2b32082c5030209)))) (q (q (q (w 0x140c17c43e18a06 0xc6e281831a85f3 0x6a200c6090035 0x140c4df44099182) (w 0x6060c0801a883f 0x241a13ac50304e9 0x2a0400d442d8a06 0x111e2818914886f)) (q (w 0x6a023c039008d 0x219400d444d9242 0x11462818c52889f 0x6a102c0390409) (w 0x140c097445796fe 0x116e01c8a34825f 0x5921b6c03906d9 0xe463f41658072))) (q (q (w 0x17e02f801a88bb 0x6a02ac0550035 0x35d400d418b8316 0xd16281834488c3) (w 0xb2051c5030145 0x1b1c00d402d8a06 0x83e281820e88c7 0x6a238c9670035)) (q (w 0x140c1c043d987b2 0x73628181cc8703 0x6a23bcaf50035 0x140c1db40298052) (w 0x1216361801a876f 0x9b20f5c03903d5 0x1d400d40398072 0xbe017801a80eb)))))) (q (q (q (q (q (w 0x6a015c02b0035 0x140c07a405980b2 0x6e153801a81eb 0x18e20dac5030369) (w 0x1f4437f426d9b1e 0x1bcc27286fc854f 0x12364a086fe8917 0x99224ec1510d1d)) (q (w 0x10a4177449f873e 0x19ec0a886dc8943 0x19640ab86dc8947 0x12be2a58146894f) (w 0x128e25181491059 0x742518b530da5 0x83415444a3894e 0x89c1cf826c894f))) (q (q (w 0x89e1fc80531806 0x89c387883b1809 0x1d4c1cf8072844f 0x243411387710c9e) (w 0x89e177877080e7 0x9b6029801d0fbd 0x9b4387883b03d5 0x10c0398397044e)) (q (w 0x53400985990a4a 0x8540e481d103a6 0x92c5588221043e 0x10fc21484d50872) (w 0x2841004073906e 0x3418f83210646 0xc448080528143 0x10c0508525086e)))) (q (q (q (w 0x92c039873f0e52 0x9ec15640738872 0x534165807505fa 0x361421b80cf09ea) (w 0xbb44c783350496 0x1ce26a80730b3a 0x163424d89cb0a01 0xe8421d844d03a2)) (q (w 0x1354039847104fe 0xa442bc806e80e7 0x13bc00680930c1a 0x33e21c806e8143) (w 0x33c05188530079 0x1ba067c0730612 0x740f7414d807a 0x286c5db87a7042a))) (q (q (w 0x20dc24d824b019e 0xb8c26a84390142 0x13b404440cf80e6 0x13e410a87a70026) (w 0x20dc24d80cf1562 0x1cc21c84d50142 0x33e08384488143 0x23d40f7c99f00dd)) (q (w 0x35ac0e5803d0612 0x1354050859d1b0a 0x1bda050c0730872 0x19f411882fd02c6) (w 0x18843bf41638dda 0xac445080e70e2a 0x4c0518163045a 0x92c1848b8504ea))))) (q (q (q (q (w 0xbc417382cb05c6 0x80603980a106f6 0x39c13d81e104c5 0x28c11682b10026) (w 0xb2c0e881f481cf 0x78603980a106f6 0x39c0f0810d0541 0xb9c165824b115e)) (q (w 0x28c050837b05e2 0x149416440e780e6 0x39c6a3867e83c3 0xdec17882cb05c6) (w 0x92c0b180730142 0xbc417382cb05c6 0x39e03980a106f6 0x80426a81cb04f9))) (q (q (w 0x2841bd81d101ce 0x37c0ce40e780e6 0x2841bd82f105ce 0x10c03980e70026) (w 0xdec1788b0f0496 0x28603982e30142 0x2aaa073c2e70585 0x36dc34a4163955e)) (q (w 0x121c163419d8e06 0x8061cb845a83eb 0x1c0058a230e51 0x8c624c844e844f) (w 0x25a131c34f1635 0x2d405f426d887e 0x2d61ef88cd0192 0x18141b0836b08c9)))) (q (q (q (w 0x1e8c1c98015008a 0x129425186d50d36 0x1baa022c39d09be 0xf1421583311376) (w 0x9941b783970c0e 0x1b5436f845d08d6 0x10d402186d70946 0x58c19840c9841a)) (q (w 0x83421a84c7066a 0x1f9c41c80c882c7 0x32610680db0dd2 0x2ecc23583990c0d) (w 0x1b5436f86e91072 0x283a13ac0430946 0x102c23182fb08a6 0x328c1e282cd04ea))) (q (q (w 0xbd41c9429189d2 0x121c27c83970752 0x10d4264845308ea 0xf244f342a189d2) (w 0x1ba441c827508ba 0x1b4a13ac0430946 0x128c1d385710b6a 0x9d424d86d7158e)) (q (w 0x1bac14882a10662 0x1b840758ca30dae 0x36402286e50192 0x201a148c6d10086) (w 0x131c1e6827f091e 0x3ac14882750543 0x11437280c90dc2 0x1b7402180d90dae)))))))) (q (q (q (q (q (q (w 0xf8c2518b5c808b 0x2c5a064c0450086 0xb341e08005174a 0x32421a84970662) (w 0xcec370820d065e 0x10c36b80450666 0x3261cb8264808b 0x46e08b811b1051)) (q (w 0x2d7a0dac1b50ea5 0x6dc11c42758946 0xa460ff81fb1382 0xa42158c83904e9) (w 0x2d2c3374291832a 0x218c0f887948587 0x2df20f8c397031e 0xcc2164cb1d07f2))) (q (q (w 0xbb620785e50656 0xc7e37b887f0919 0x92191cbd30e8d 0x84321432b81e2) (w 0x70411c89c08043 0xbb20ffc1fb03fe 0xbb644e89690766 0x4a204ac095063d)) (q (w 0x2aa18fc397048a 0xd0c19242218442 0x1264185432f8c22 0x249438e430b865a) (w 0x138c037432d85b6 0xd3e0ae87168687 0x1bb21b0c9790f35 0x196a16dc32d05b6)))) (q (q (q (w 0x2f8c449432d82ae 0x1b7420d806e86f7 0x136c1b383a18046 0xe9e417876b0eda) (w 0xacc112822d06ed 0x347427b8689021a 0x8c36e829b1126 0x21c42c086f70596)) (q (w 0x76427d84fd03be 0xc3c54581cb13ca 0xdde1d38219061a 0x72c1bb8bb717d9) (w 0xe9c10c830d03b2 0x2cbc1a143778046 0x26f457543438ed2 0x199c06883431a32))) (q (q (w 0x8c36e876b052a 0xd9c10c83770292 0x12541ee40d19932 0x8c068885d066e) (w 0x5cc34440d18432 0x31144c689090dee 0x5ce42e83770292 0xddc182872916d5)) (q (w 0x36ca182c1730432 0xc1437b829b1a3a 0x8c06883770292 0x136c03740d182e6) (w 0x3441b3876b0eda 0xa6e011841a82e7 0x1b7414d83e702e5 0x136c1d041738046))))) (q (q (q (q (w 0x27943b580d10eda 0x294c1dd40d182e6 0xb141f783c7015e 0x504020807b0676) (w 0x37c49e40af828a 0x6b45dc839482e7 0xc6418a83130956 0x328c12c429b89ca)) (q (w 0xa3c35c43058bde 0x5ce2a98172866f 0x186410182cb02dd 0x1c8a0b7c27b04ba) (w 0xb7c2f8417382e6 0xc54189828e8407 0xc4c1c7428f8e3e 0x121c0f04343862e))) (q (q (w 0xd9e3d1872683c3 0xdde18b83190a21 0xc5418983670e3d 0x132c23343678e6a) (w 0x740bd865e871f 0x200a1d0c71f0d72 0x8dc18843a7841a 0x197c14983790f92)) (q (w 0xfa449e83fb0196 0xe3c39683650a9e 0xe8418b8313074e 0x1b54011870702ba) (w 0x1c8c1b3872702e6 0x1c7c10a829a8623 0x8c383815d0742 0xd9c39381730daa)))) (q (q (q (w 0xc4401587310e46 0x1c8c2a283428537 0xa6c39e43118e4e 0xc461bb829b8622) (w 0xd0e39684e90e3d 0xa6c39685491279 0x28c15486ee86cb 0xc421b3c29b0af6)) (q (w 0xd94065836708f6 0x5cc36a83190626 0xa6c39685490612 0xe8439143118686) (w 0x1b54011870702ba 0xc46188872702e6 0xa6c18b8319110d 0xd340a2429b8b56))) (q (q (w 0xc5e137825d84ba 0xa6c41a8c7d0196 0x1c9c011870702ba 0x1ae40b986d5032a) (w 0x18ea14dc311051e 0xe7c034873515de 0xc4c1c683950f46 0xc660ca8727062a)) (q (w 0xa3c35c81730daa 0xa3e38f829b0622 0xc4438f85a90631 0xcdc0b986d5051e) (w 0x5ce18a83130e3e 0x1bb420f842d18c5 0x284401e857b0046 0xa3e23683090552)))))) (q (q (q (q (q (w 0xb6c03a8b0f05f9 0x5c4034835c8537 0x5040c88ca317de 0x1b640868a4f0d66) (w 0x8c00b86d10cf6 0x5cc0668c4a8323 0x59e1098166819b 0x199a188c4f509f9)) (q (w 0x16c37f431393fa 0x15ec051828f00b7 0x6540d0428f9356 0x55c3b943158146) (w 0x5243e580fa8633 0x29e0538144866f 0x137c37280df002d 0x1db419b80a70046))) (q (q (w 0x2d22053c29f09be 0x1b640218337836e 0x89a053c023014e 0x1e940a64227801a) (w 0x1db468486f68687 0xd3638786430ee6 0x7921b2c04f0255 0x44106845703c2)) (q (w 0x96412d8225030a 0x6c03741e18a8e 0x96e1b4833083cb 0x2cc25b84810535) (w 0x3c0db847f04de 0x12640f485710456 0x109417d8331017e 0xc741b184190842)))) (q (q (q (w 0x83420083531302 0x93c3ad41e987aa 0xcc417d81f8849f 0x224c5588309046e) (w 0x10840ca8193001e 0x2e940d0821506c6 0x132c3de87f3071e 0x1d4c546874e8537)) (q (w 0x61c0a243538c7e 0xfe44e483ab09be 0x5c03c816104ca 0x2c403c801706a6) (w 0xab603c82ac830f 0x2c41fc807904c9 0x30121a9c017055a 0x94588826f19ca))) (q (q (w 0x77c06580df0c6a 0x9600b801d0282 0xbf20cfcb85033d 0xb3c0cf805780ae) (w 0x266c31a80230c72 0xe7c31b810d004a 0xab41a98397182e 0x2c400e8079002e)) (q (w 0x1ac22e4025830e 0x5c06e80d917de 0x1a1437986a30e92 0x1e41d2814102e6) (w 0x943a9863f16ae 0x1d4c1fc82650162 0x2c403c8017004a 0x8945f9870a804b))))) (q (q (q (w 0x32c36c83790046 0x1a145ab80f71336 0x2c403c80170de6 0x2aea035c025007a) (w 0x2b6a0c3cad30866 0x1e3c4bb819f842a 0xab610a8a4483bf 0x266c065837905e9)) (q (w 0x43407b8bef044a 0xe7c0c786371a66 0xf0c1324353982e 0x19f433b81430222) (w 0x44c219842f0d16 0x5c1a982ef030e 0x1ac01280b100f2 0x1744019411382e6))) (q (q (w 0x23c04685c70352 0xdcc054811101ba 0x4f403889711316 0x1a2c33e86770c5e) (w 0x44c2c0806b01d2 0x9941f983f705de 0x5cc00b80b100f2 0x18c432280828067)) (w 0x25c406e80d900ee 0x5cc08680f717de 0x107 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121499123901980838),(1,9150643509288452178040),(8,15704932475),(9,1425454),(10,8295777898883607280199393268129810),(11,1523798),(13,131956629979247),(14,1425561),(15,1121528811051483319),(16,684626314170916880),(17,1581239),(18,1116994972639502480),(19,1116995523670302840),(20,1058451475145834560),(21,136904902140018),(22,1134990677236408344),(23,76473745668177118855872626),(24,16980123835),(25,6862891441084126855196),(26,53199193144131744341041287),(28,563014831788482607),(29,9298280512273448853643),(30,16711630971),(31,9335174031757284933784),(33,1491030),(34,71031254910872693613445143),(35,2231312664359215139258764009668622),(36,123314123386405015691821122),(37,8892118859784725340299),(38,842266599142613106),(39,1053948977983152251),(41,4464643554371925893176),(42,134155587002482),(43,55312857545690234961002522),(44,1121524957726908449),(45,1080964527627829306),(46,1139547609016713330),(47,75264524642091273383190642),(48,127008761110703),(50,105563317608481),(51,648561231657295894),(53,837755302866714702),(54,1121523314298642585),(55,8188248174),(57,139104395083831),(58,105563586183232),(60,10470162465),(65,2920907170195271480542215178289181),(67,7158165463548002771082),(68,1139547611097399374),(69,8633941019887362056281),(72,65288783350142316842197135),(73,136904701403248),(74,1080969476168679482),(75,10470228001),(76,12885876800),(77,6862751788258690531360),(78,106114617311265),(79,594281947880172779264639885344),(80,16980516919),(81,15704481907),(82,508963388580814865),(83,5050914273559636056396482184962080),(85,9187564043223495475352),(86,563003285641101341),(87,2393606614692904121094636090687510),(88,102265051545696),(90,1103506163989913714),(93,990879889489084564),(95,124258908258418),(96,63475173277808086433841299),(99,1080932637965377632),(100,114905475383328),(102,1841990940970115082),(103,120959835725851),(104,128655813894240),(107,1058448728715903022),(109,136905372786914),(115,1139547061005803635),(117,15436529783),(118,8892389116445841547434),(119,5756032717176436891664),(120,105565397712943),(121,1121530462466408600),(122,9187564043224569217139),(123,53330273607702),(124,105563317084184),(125,106113073422369),(126,1117019713463271574),(127,37178822911735626803634198),(128,37178933583177474428526617),(129,837755299107913761),(130,16643973235),(132,102816082436238),(137,1135009371148984464),(138,1099002566376079474),(140,1058472368484516015),(141,819741454247182390),(145,131951596798041),(147,106665581437103),(148,1080947479962918993),(149,138554170097787),(150,1121528813870317752),(151,1053907191709179990),(153,9866182799),(159,1135035759159369752),(163,67078129066063),(165,594267439663528263936800940082),(166,136901680873582),(167,10201341985),(169,12953296929),(170,12886147105),(172,8117522252870723018904),(175,67078129041473),(176,16107307089),(177,9335137998015349407858),(178,71031550081329405268262944),(179,788223403009630223),(180,127558852821201),(182,8855121764102434979854),(183,76473450479681260552118304),(185,67),(186,9187347839653445312657),(187,554009280459194393),(189,391856601444909081),(190,4095614081361433067545),(191,2474736252199820223822533891538984),(192,124257096065138),(193,1819509228529057826),(196,1085474175442182319),(197,6899906522572792053874),(198,1035928527058886688),(199,1134986279256858705),(200,869296993133314080),(205,8855491099955487432747),(206,74960263707529947191369760),(207,1121528814138876079),(208,132506923163814),(209,74055451198996003905839258),(210,1062978720179241074),(213,128655343706145),(215,64878904459323),(216,1139532215182966941),(218,623996737554597334242812346424),(220,9335174025712856965314),(223,1040432681274720409),(226,139100771729565),(227,35738154885145),(230,66497783073832329328820339),(238,67078330368055),(239,9298280541959725482095),(240,69820004526785198222139414),(241,16980074635),(242,1080988713326919794),(243,12885540897),(244,616565172479390381502434238578),(245,8707628891697737826336),(246,131953945608225),(247,128658296488054),(248,623997041889021602946918129745),(249,100065758937102),(250,1049405241550372920),(251,134155586912370),(252,134154512908402),(255,8523238031952899784819),(256,941305654273114137),(257,1058452027854946479),(258,35738087784477),(259,1085496716571312273),(261,1116998272918601778),(262,129208120270962),(263,828762947891159155),(270,138554908508275),(272,9187564043223495278737),(273,1134990677303369817),(275,13087801377),(276,102816081469455),(277,7158178972145177116786),(279,1080992565912625264),(280,9335174024612338540658),(282,102816619585650),(283,100617327632498),(284,15705333875),(285,134705409581170),(286,102266796662899),(287,124808731189362),(288,1121523313090437255),(289,76167935004419731120119855),(290,136905372786896),(291,15772238001),(292,139100838912178),(294,134705409843314),(295,126454038577241),(296,138550948356203),(297,842269343424634912),(298,1080990361923018823),(299,8596727727235715833911),(301,116561655906381),(302,6457108059074372829206),(304,138555110105305),(305,127008157278374),(306,53332220182560),(307,83567246057496),(310,139103053217825),(312,53332488683552),(313,102815477915663),(314,131953609867318),(315,1135039059975954544),(318,72846488553457116522078378),(319,139104933027954),(322,1085494516138827951),(324,3800466176182080118798),(326,139104664330354),(327,72544035516921804626026611),(328,1040432131049119859),(333,132506923229359),(336,9335174030111171690610),(337,136352327729185),(338,126459004706894),(339,8855301948774091194429),(340,129207784399023),(341,132506923630737),(342,139104395853999),(343,138550679928951),(344,136355549462582),(346,797233350909706374),(347,545000433883217976),(349,1121528813870080175),(350,4612235521360111829052),(351,78620920307744),(352,517962341498273814),(353,72541157423973705854484504),(354,463919145969901590),(355,545000433077911608),(356,1117021357898145879),(358,14295916658),(361,69822624243666292723646496),(362,74960558986074154649862278),(363,2028471242300489109506482273075206),(364,302093037066712476841127903264),(365,1135012671697158205),(366,129205704024239),(368,14161174642),(369,139104395731059),(372,549505682912428097),(374,9187564043225710067856),(375,53332488618016),(377,9150666030035837517881),(378,100065222246415),(379,139103993307323),(380,15436013683),(381,136905641074802),(382,35738154893344),(383,35738154827808),(384,105561103163456),(385,1134992874514653270),(386,74960485185570016284041266),(387,136355548946544),(388,15436898419),(389,9298280536464919437427),(392,8892393609601316421777),(393,684599923609698330),(394,8892371075658985463923),(395,6826083528471151378454),(396,138546786869273),(397,85769893863452),(399,9187518963790673289297),(401,10201276494),(402,9298280541962477576307),(403,74962255793747676921192480),(404,67077591982135),(405,127006479409216),(406,837753100084658209),(407,9298280541963484414067),(410,139104060350578),(411,8670762444391012818976),(412,129204361502859),(414,864793391291850816),(415,47153715167025545955475473),(416,13423403142),(417,1121528264047149174),(418,6899902032168378056819),(420,129204361502862),(421,131948911910927),(422,9298239982625782628448),(423,1080969471202172961),(424,1135044009322422387),(426,9150666050924544901176),(427,68311208710241123220471862),(428,846779544618819698),(429,16980222109),(430,106114617442446),(432,138555109113945),(434,1135035761978138747),(438,6899883972134162595865),(440,1135043461243691128),(442,1139547060938694771),(444,1121496924475826326),(445,1117025214175928496),(446,1035927981665894553),(447,9298239943588489093232),(448,837769594504372278),(449,72540161214212686892884000),(453,846779546565165170),(465,138550948356192),(469,136349106503695),(470,138555109695602),(471,131948912058401),(472,544999332425170969),(473,14295900304),(475,6863013050369298194547),(476,1135009370880303128),(477,1522279351851835410),(478,1098993770350174322),(486,9335174027360043810930),(487,1058449279075934322),(488,1139547609419415666),(489,6862891440530545819680),(491,72542264228618128427761696),(492,1139547610694631538),(493,1139547610761543794),(496,846779546498056307),(511,896269657999597593),(513,616563961856321683957622693966),(514,16980467889),(515,16980467899),(516,1099007517198532722),(520,9150287690829002579996),(521,9150666051479267565703),(522,12953297041),(526,139103993299131),(527,102262836715616),(534,1116994970424598617),(539,107214867447922),(544,436896997912731673),(545,5111761489372904341708802294669344),(546,806210861672095769),(547,1135043453391888462),(549,9298095841595022508138),(550,16376160370),(551,1139547610493419634),(552,1040427732331274355),(556,16107036719),(557,436896997979717657),(559,1134992874514653262),(560,102816619380850),(561,1121520566325100658),(562,508960090381475872),(564,4464643554371925901368),(568,139104932823154),(571,8671010165468115255410),(574,106115422896285),(575,129207784415407),(577,1522279352455815186),(578,1058448729051324530),(581,128655343607866),(582,1080966171056357408),(584,7158165463547868733606),(585,9187564032779745771696),(590,1053928081825996833),(591,436897547668422673),(592,121502545084448),(593,12214255649),(595,1058472918575865970),(596,1085497268072161446),(599,549502384041812047),(609,436896998114123801),(617,1925315),(633,1053968769125146726),(634,1085484072456175761),(662,53332220182593),(663,563003285641371677),(685,69520318709038622393761814),(703,15053101678128404447290),(706,132506721837198),(707,128655343706190),(708,837770698042949747),(713,136355885326525),(728,4464643538427195088921),(730,833234654902837280),(738,129205301371058),(742,15089733908562725388294),(746,4169401057656271274009),(749,123615875086320927827533838),(750,1040455772025577647),(753,1040455771018903687),(754,136905372786883),(757,72542411802570718104207392),(759,1116998272919207993),(761,15705358563),(763,52779712512022),(764,531460493849018393),(766,14942313105852063088706),(767,15052993570294320398402),(774,15839289450),(775,124804368777350),(776,1121528813870399688),(778,102816149790862),(779,1040455772226904199),(782,1035908187906162790),(798,36574359938868021761269815),(853,1117021362931589240),(854,704545),(890,102262702284858),(967,138554169589871),(976,106115221397657),(978,16108011631),(979,121510599205058),(981,139101174235281),(982,66496823744058005826723980),(986,562985691509047322),(989,460568706052179233198465007648),(994,1058448728514674830),(996,828762948495417479),(998,103366643761179),(1008,16644882551),(1010,136351656632407),(1019,53330005139470),(1024,1080917242789150752),(1028,80273610948694),(1029,106663165255814),(1033,1134987379708313724),(1034,864771402066083904),(1035,80273610948704),(1041,1040432131049119914),(1042,138555109113975),(1043,105565331054656),(1045,96768768458891),(1050,1040432131183337622),(1051,139103053611202),(1052,136351656386614),(1053,1116998272918749241),(1054,16643973216),(1056,132505111371936),(1067,128653061865561),(1068,131956831346800),(1070,1085473625686343855),(1085,1040432130981970062),(1088,702645111263797276),(1089,105564794118208),(1090,15503745190),(1092,47832514355238),(1093,15435948118),(1097,1117025214578606256),(1098,132502963167313),(1100,544983387358937113),(1101,842274297670213779),(1106,15772238013),(1107,4612231017210057261081),(1109,132506654998729),(1110,35737282199569),(1114,48384350666807),(1119,6567734513308464062525),(1121,12550815898),(1129,1139543209896444061),(1135,752166012715458582),(1137,37480390175748646505087004),(1140,6272586602632224104499),(1141,4612230989720387510304),(1142,1085497266260017296),(1151,1139544862318485724),(1154,4353949547791953354774),(1156,12685009038),(1161,131951059804241),(1163,103366643802259),(1166,1053944577587634200),(1167,15704383535),(1187,7158178974346951868550),(1192,16980541660),(1193,10402136086),(1194,47830903504921),(1196,436896997308817433),(1200,544971293066723360),(1201,1040432681274704047),(1204,1121528813870252208),(1207,15435948128),(1211,138553901154415),(1212,138546787590233),(1213,139103993348301),(1216,129207784300683),(1217,9297717521632325206048),(1221,43432856961041),(1223,139104395952285),(1224,869297544769020057),(1227,53332152631321),(1229,47832447057946),(1231,15705358447),(1234,85217989885977),(1238,10133700622),(1239,15435948079),(1246,9596829718),(1249,1080966173405634672),(1252,136355548889177),(1254,1116994970424639603),(1261,531478088182710297),(1262,128655075172406),(1265,136351924822074),(1266,128655343706208),(1275,1121530463808970968),(1276,58639839069354975732777094),(1279,8486011236745889906720),(1283,1058448728716075162),(1288,102262836715598),(1292,128655746220065),(1294,463919145969926223),(1295,544971293066526745),(1296,1035933474257379361),(1297,7084207325725359611937),(1300,121509458231453),(1303,126456723005504),(1310,15772434634),(1313,544988885588344857),(1317,1117025214511497391),(1318,126456722677824),(1328,9298194943326745714759),(1330,47832447057934),(1333,66526292623385),(1336,614090801897562876594272870432),(1338,7158129430352400441490),(1340,15089733922307694616582),(1348,106115422879904),(1352,6862706752261812838422),(1360,103366643630131),(1366,1085473625686147217),(1371,131957099716687),(1374,103366643802266),(1376,12550750365),(1379,1121515617918664857),(1384,139104060407965),(1385,1134986279256711183),(1387,1040428282691068039),(1388,129758144053387),(1389,1121528814138876080),(1392,12550791325),(1394,1134992873239355453),(1395,69823804902845401920643094),(1398,11745411214),(1401,128655746261056),(1408,16108044399),(1410,69823804902845401987997718),(1411,1117025214578606255),(1412,114912589840528),(1413,873796744135131270),(1415,12886179873),(1416,1040432681274695830),(1417,752166012648308758),(1422,15704383584),(1424,1085494517279613073),(1425,68727597850734),(1433,1139543212648169617),(1444,6494042137344879288352),(1445,508960090113040416),(1446,43433863675926),(1448,12886081569),(1465,824256600088977543),(1466,7158178970498392998043),(1468,127008760971398),(1474,1139547061341700271),(1476,139103993348271),(1477,102816082509966),(1479,15704383574),(1483,1058470170803527855),(1487,4464548963385379913745),(1489,55012581810496695578968118),(1490,132506923581615),(1492,824256050333147271),(1493,15906234534),(1497,544988887064903712),(1506,75264155684704996470218931),(1511,16644243545),(1518,96768768655499),(1520,106115490054319),(1525,132506923163790),(1527,32437740740622),(1531,102816082436235),(1532,977396031527518352),(1535,4612235521359776063517),(1536,68727396507755),(1538,72846488431799445993488416),(1539,508942495779250208),(1543,138548935098401),(1555,75264635363083714307678358),(1557,1117024664487215270),(1558,36574359938868021761269782),(1569,139104597418171),(1570,106115422945455),(1572,4612194978516896579613),(1588,136903225057464),(1590,102816284008587),(1592,132502896591014),(1598,1040432681274720431),(1612,139104932995265),(1614,9187582063123052830896),(1617,12215058455),(1618,517946396499173398),(1620,102264782405655),(1628,36574359938862522055385113),(1633,6442835983),(1635,6442901527),(1642,869298093920878737),(1648,463918595744325646),(1650,130307631538351),(1654,1139539910891790493),(1660,123315045737123898500644930),(1668,563012080190840849),(1673,562985691509096480),(1676,1121528813869990059),(1678,106114617417881),(1689,68723436568605),(1690,1121528812595069073),(1699,517946946456313885),(1710,95662813478934),(1712,47832514355250),(1713,98412129615927),(1723,139104126623791),(1731,139104395739323),(1755,391845606865502237),(1763,16980467869),(1774,6493974569610130817105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082677 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7402480710bb5 0x5cc04186f90c6e 0x99417780330862 0x1ac0588079002e) (w 0xe5c15689128067 0x2c400e81130066 0x262c5f78ca88067 0x5c1e9833f00e2)) (q (w 0x18da035c03300f2 0xcc035862d01de 0x5c40ba406b802e 0xb3c08680568107) (w 0xd5c0c0880880af 0xb940dd83e0811b 0x2a610b8716811f 0x2c634881510ed9))) (q (q (w 0x1d7a06ec8350025 0x152c3af40e99336 0x9a4137820481df 0x2f405b80230e2e) (w 0x45c348811f0dfe 0x1b9408380e8816f 0x2de08b80b1016e 0x208a05ec4590025)) (q (w 0x66c009887b056a 0x3a60048005035a 0x5fa089c5530ebd 0x3a417f82fd034e) (w 0x83413f879505a2 0x60438b81f9060e 0x1ddc1258023046e 0xb8437f88590b4e)))) (q (q (q (w 0x44e08986e481d3 0x230a074c0ef01d2 0x14077813d8456 0x3a405b8009001a) (w 0x8c1d7871681d3 0x5b2074c11301d2 0x281c009801d0696 0x3a402e806f06ca)) (q (w 0x2fc00d81ed0ebe 0x14004822b016e 0x12aa077c2e1001a 0xd7c2598789009e) (w 0x6b40778593084e 0xd640fc84530036 0x1411580bf009a 0xb8405b8009001a))) (q (q (w 0x3a40f280be8037 0x76c25b404d85c2 0x11fc0db8419026e 0x2f455b80ef947a) (w 0x1e54699869100de 0x3a405b823b04fe 0x89400d86ff0e9e 0x7da05ec04d0166)) (q (w 0xb8407480bd03ca 0x44e5898b78817b 0x2724162878103ca 0x8dc37280df017a) (w 0x3a4002804d044a 0x72026c75f0e9e 0x1e4c140866f1712 0x8ec3728d610dca))))) (q (q (q (q (w 0x8bc3af8225046e 0x6c0268277007a 0x5b631e8792817b 0x9bc14580870cdd) (w 0x8c38b8009001a 0x1e040b686e500a6 0x149405e80bf041a 0x1d7c3a782e101d2)) (q (w 0xf43c9822f0eda 0x1b9205ec01b009a 0x102411b878102da 0xf411780bd03f2) (w 0x1d7c3b6801b009a 0x6e07482e10e9e 0xc434880ad0f29 0x8f43b681ed1322))) (q (q (w 0x9bc17982810cde 0x27243c9824b0036 0x1363af82251ac2 0x8f205ecd610ebd) (w 0x192c03482170c2a 0x37c125898b14ca 0x6c0f6823c82db 0x37c0b68d5c82eb)) (q (w 0xafc084416d8ebe 0x743af826502c2 0x5b438b82790cde 0x2f400d874f0eda) (w 0xfc40ba823d044a 0x13405e826f0ade 0x136112801b0496 0x5b600e8293184d)))) (q (q (q (w 0x5d6160838704c9 0x19bc06981450246 0x5fe3b6815d0ebe 0x654109813315d9) (w 0x5ac0e641878522 0x1a440b0842900c6 0x272402b8bb304e2 0x5740bf816d0f26)) (q (w 0x251c38b86ff1386 0x1db402686e50046 0x2c2c00d874f0ebe 0x1360028009001a) (w 0x8c37f82a70295 0x52e1a58a6480af 0x35e55b84ed01ad 0x2c40ae847d0e2d))) (q (q (w 0x66e1bf87928163 0x7ca0d3c23d0035 0x27e400e81ed0696 0x4c002800d0012) (w 0x1ba0d4c917016e 0x3a405b874f01ae 0x1d7c0bd866e81af 0x4c3b680b1003a)) (q (w 0x3406b804f140e 0x192a027c0b70e9e 0x4c532807102ce 0x7b43af874f0296) (w 0x13c4a382b90dca 0x2400680050352 0x11540778788800b 0x61c3c083090a1a)))))) (q (q (q (q (q (w 0x2dc0bf801d00ae 0x6c4e1874f01d2 0x13429280b3044a 0x140d380230e2e) (w 0x1e9422c80dc8013 0x1b940ba87f6809b 0x34c0ab87170046 0x1d3c337817f0246)) (q (w 0x992027c76d0ebe 0x57402bc1450712 0xe141f640b181be 0x1c5a059c0df04ca) (w 0x1d3c05880b302a6 0x2c6074876d0ebe 0x2ec0b5898b0c95 0x1c5c0ae830b1452))) (q (q (w 0x1e846e380b38eda 0xfc44e480bd04de 0x2dc00680c30162 0x2c043d2804f0e9e) (w 0x6c00286ff045a 0x1a42058c75f01be 0x1bfc06f80b101ee 0x2c6002876d0ebe)) (q (w 0x2c437280e10099 0x6bc00d804f0012 0x1437f801b01d2 0x6e0b985cc8013) (w 0x17fa026c1730bf9 0x5cc00a40b182e6 0x2de0b98a78802b 0x11a05dc17319f1)))) (q (q (q (w 0x5cc024404782e6 0x2be0b980ae8093 0x3c205ec29f002d 0x8c19540d78046) (w 0x3a60ad898a81bb 0x14a077c5450b61 0x150c61640538a8a 0x52e0ab817c81e3)) (q (w 0x1ba0b9c5431971 0x1eec372417f8a96 0x10c2a98827055e 0xe5c1ce844a830f) (w 0x94037825104ca 0xa7c00b854f0ee6 0xe644718a1c804b 0x4941388bb30736))) (q (q (w 0xa2c4bc8675004a 0x8c38e877d0aaa 0xa7c00b87730eaa 0x49606982c4804b) (w 0xa7c00b854f0299 0x5141c383ec834f 0x6b606988250353 0x6b416281f11ab9)) (q (w 0x1c740ae8755073a 0x19d406982230046 0xa7c111852d002e 0x258a0e6c0230e3a) (w 0x74149887b0392 0x2c4403489ac83cb 0x7b6149801d03ca 0x69e3c38977034d))))) (q (q (q (q (w 0x226c007803b18d9 0x7c600e82930f92 0x7c438281ed034d 0x1d0c011871d02ba) (w 0x57c38e41a78ee6 0x7b6157803d0106 0x130c13881750905 0x182c0f686750446)) (q (w 0x1ec569810f016e 0x1dcc35881450282 0x1c143b286eb01be 0x137c0ef879483db) (w 0x1c720efc75503da 0x57432886750106 0x77c0adc15b02ae 0x53c5a641df8ee6))) (q (q (w 0x1d540ef8013003a 0x1d9437580df0ee6 0x742208674829f 0x77e3b287730026) (w 0xaa0f6c2c50f0d 0x42456941f18146 0x77c0ad814500d2 0x1dcc3b286eb01be)) (q (w 0x20a7c14f0eaa 0x8c38e8195062e 0x1d94069875503da 0x56c220801282b7) (w 0x19d411181cd0e0a 0x53c01181a700ca 0x1963b987550eca 0x8c38e815d08b5)))) (q (q (q (w 0x1d543b28675035a 0x53e011871d02ba 0x57403283611305 0x56e3b980230e3a) (w 0x14140fb821506f5 0x6220d3c3b50a4a 0x943828b0703b2 0x1e540ae879b0e86)) (q (w 0x1dcc4bb878702b6 0x194011871d03be 0x28740d380530eaa 0xd843aa81df0f36) (w 0x56c3ca877300ca 0x25dc03787650f0e 0x2f72012c065104a 0x262c40986510436))) (q (q (w 0x38e06580e101c6 0xa440d082350255 0x6260ca8835042a 0x1c740ae80e30ea9) (w 0x6843c740e38046 0x654071818900de 0x53c0ad8795004a 0x20943b9875503be)) (q (w 0x13fa012c06506c2 0xe5c0c7821b04ae 0x9437587730eca 0x57413280650f36) (w 0x38e03283610ee6 0x13f40b881d91559 0x303c1328397031e 0x53e10c87731a3a))))))) (q (q (q (q (q (q (w 0x9941cb81f509fd 0x53c33a81570502 0x1dcc071871d0432 0x1941b088250f36) (w 0x90a071c0250dd6 0x53e3b98013003a 0x57460781530e39 0x2d2c3ca415b8ee6)) (q (w 0x1dcc3aa814f01c6 0x94375806506c2 0x13b4037402582b6 0x38e0f8806e80cb) (w 0x65441a80cb04b9 0x62613782fc829f 0x63e1a3836f05ad 0x9ec15b850904b1))) (q (q (w 0x5d60ba81448343 0x1ba0d3c54f00dd 0x13a403741ad8fc2 0x7443e68142839b) (w 0x1ab43a281c904e6 0x77e0cc81ff0a96 0x4a0f6c2f900dd 0x86c054406580ca)) (q (w 0x7ce0ae86ec8153 0x4e603182f10271 0xbba0fac57300dd 0x70c56c41f78732) (w 0x111c26f819a8387 0xe441b582ee8337 0x82402341f98732 0x2d42023c01300fa)))) (q (q (q (w 0x52418682130422 0x8260628330840b 0x1a420abc1570ce5 0x4e2115c6970822) (w 0x12743b541398186 0x4ec58981fa847b 0x8b401c82b30026 0x8c251854d0206)) (q (w 0x1a246a386f68073 0x8c251823d0072 0x40e51087688073 0x1ba09dc1f30ded) (w 0x47455041f39602 0x14bc37986851ac2 0x34c3a38279194a 0xaac22c423d8e8a))) (q (q (w 0x154c0af4243923e 0x199a0afc70f0dba 0x199a094c4ef0252 0x9b4177425185de) (w 0x4a609486670852 0x95e0f8841d0079 0x5606c83e30029 0x4a43318257028d)) (q (w 0x199c111827f0a96 0x94206cc665179e 0x9fc17180f90852 0x14dc69a8021073e) (w 0x2f3c04486650cc2 0x7a010c66707e2 0x842ce81d1193a 0x48c05084d50cb2))))) (q (q (q (q (w 0x199c1118bcf01b2 0x862328122803f 0x9b441b86630936 0x2544214856b0cc2) (w 0x2f3c3338223003e 0x73c1c5401f87e2 0x1541738599005e 0xee01d8946805f)) (q (w 0x1ba044c0fb01f1 0x19942a58581005a 0x85407a40d9803e 0x48c009824f064a) (w 0xfc426f84ed09d2 0x198c00f8581179e 0x22604486668253 0x4b206cc12901b1))) (q (q (w 0x48a094c3f10b6a 0x153c127812905a6 0x2f3c04486650cc2 0x7c011865d05a2) (w 0x196c5e7803d00de 0x2ec0fb80b08253 0x5040a2807b016e 0x19a432d81291946)) (q (w 0x199c1fb83f30caa 0x224331801f0cca 0x2c64a988c280f7 0x8d4044866507ca) (w 0x22941e740b781b2 0x230c212806f0056 0x2f3c05b802b846a 0x8205bc07b01b2)))) (q (q (q (w 0x1984074862d1a6a 0x2f3c04486630cce 0x3572010c0b71946 0x2ee08e82e5157a) (w 0xa5c2b782fb0041 0xfc405d88810866 0x36403d80b71946 0x7c5e786630112)) (q (w 0x49c6ae401f8cce 0x2243318661003e 0x7e03d80b71946 0x4c127819f10ad) (w 0x13b427484e50246 0x198c00f802189be 0x77c023401f979e 0x1c343ac86a505f2))) (q (q (w 0x361c09187450046 0x8cc0f188090e4a 0x5c11182e70492 0x11e00f83fb0086) (w 0x48c0238407025d 0x5c39282231b0e 0x3a023c01f07f6 0xec461811f0242)) (q (w 0xbe418f82ee8077 0x3464091407b979e 0xc0c56081c9180e 0x4c000826f00f6) (w 0x1c3417c81df0332 0x11c2c0803b0046 0xfec02180170e4a 0x15cc0378bcf003e)))))) (q (q (q (q (q (w 0x5345e74047808e 0x101c0f884ae80f7 0x1ec3a38d870eda 0x2f3c39487570a96) (w 0x64c1394089808e 0x17dc01d8013028a 0x1d1c069807b0112 0x152c394801f179e)) (q (w 0x532044c0470eae 0x4a05bc7570a96 0xc4c0a280bb8452 0x1b7406a80b70bee) (w 0x1d5c00f8bcf0112 0x54c04b4047808e 0x11c04bc1550113 0x11c413f802e808f))) (q (q (w 0x14945ff402f802e 0x169c1de88810606 0x88c0158423023a 0x8d438688c3005e) (w 0xfec02180170046 0xae023801f179e 0x126417d825b0099 0xa0c2b8856f0306)) (q (w 0x1d5a017c26f050e 0x6e4227404d8652 0x344c01240d588e2 0x153c127802f01aa) (w 0xfc4011807b0e1e 0x1d9c3538047179e 0x7c1fa83fd0e52 0xbe01586f70eae)))) (q (q (q (w 0x1b72023c03d0099 0xac5e78047005e 0x11e11a80b0805f 0x5040a28b4d0175) (w 0x7c026c0d30e8e 0x25c017802b0eae 0x2f3c0108322803f 0x414037401f803e)) (q (w 0xae12980128043 0x1514037402f969a 0x1ba03dc6650ce6 0x7040b340b18fca) (w 0x262c0a280130c82 0x3663a28017169a 0xba4074c3750145 0x5c3868b230eca))) (q (q (w 0x48e01181050ec6 0x4a63a981750ee1 0x255400981070005 0x1d4c381812f82f6) (w 0x54e2bd80a3028f 0xa2c07fc0ff0761 0x7c06e81530307 0x60c0a34153820a)) (q (w 0x28c00f81050af6 0x1c3c52689da8307 0x8c08281530306 0x54c1ba8ca882a7) (w 0x28c2b9857b004a 0x1b72091c1230042 0x4a40ee86d902ea 0x28c0a380428253))))) (q (q (q (q (w 0xa046b041538af6 0x3fa080c3810202 0x54c08080310bde 0x328c0948573004a) (w 0x41400f81230086 0x4060ab877081ff 0xc64018832d083d 0x4040ee85730af6)) (q (w 0x3fc0aa80230946 0x6540e08c7081ff 0x2e3c44584ed0026 0xa2c16c875f0e8a) (w 0x1d8c00b87570e1a 0x40601185a9020a 0x1d4a091c19504b9 0xccc2ee41298296))) (q (q (w 0xfb40098239133e 0xa2c6028d77098e 0x54e08281290402 0xa2c0a988a70049) (w 0xa6c00941538252 0x13c069815282af 0x16a4082828b05b2 0x3fc00f81010252)) (q (w 0x8c06e8a2e82a7 0x13b4091801282eb 0x1d1c4b780d30516 0x4040ba81530ee2) (w 0x1d4a080c0ff003e 0x4344cb412382fa 0xbac16f867b0da2 0x9d4276801310ba)))) (q (q (q (w 0x9bc14085ef0db2 0x3fc08080430246 0x2a4436c410d803e 0x54e65180430296) (w 0x54a0c1c17d0de5 0x54e08680ff0202 0x8e41ff8ae7133d 0xb2c11e416f82de)) (q (w 0x1b640b7802512c2 0x16a416c814b009e 0x40402181231946 0x43400f810501fe) (w 0x1c2c01881b482df 0x7c0a9816f02fa 0x40402180ff020a 0x94c37b410d821a))) (q (q (w 0xa042768013120a 0x4343b886dd0e8e 0x41408080431946 0x69207fc09701fe) (w 0xdb2080c4cf037a 0x276a086c28b046a 0x2bc3c241538676 0x8c14e828482df)) (q (w 0x34c16287850327 0x30aa0d2c763003e 0x6d60ca820d0536 0x5ec00981a5064d) (w 0x6963b18753003e 0x1d4a0dcc17b0025 0x178c046412f825e 0x121411a824b041a)))))))) (q (q (q (q (q (q (q (w 0x42c0a1408d802e 0x15fc06c80cd00ee 0x16040e2868705d2 0x1d1435280bd002e) (w 0x22fc50f4077894a 0x942978687023a 0x7c04687e100ee 0x1c3407f8017046a)) (q (w 0x3f203bc1a50046 0x4c03e81450196 0x1d14011870d029e 0x1c341458017046a) (w 0x1f607f81a50046 0x4403e87e105d1 0x5c386823500ee 0x1de0d2802301fe))) (q (q (w 0xed42048525056d 0x1bc145854502ee 0x1f62a2801f01ba 0x1ac292843f11fd) (w 0xcd460284f508d2 0x33625284c70c1a 0x34c2a2825507d9 0x3642ea835481b3)) (q (w 0x151414580cd00fa 0x7c07f81a500ee 0x334069855a819b 0x1f42a28023003e) (w 0x33607f81a500ee 0xa2c521858300a5 0x1c4a06cc54500de 0x36407ec70b024a)))) (q (q (q (w 0x7c03e80cd004a 0x1dc0d2802301fe 0x4c08e8b8a80fb 0x43406b80750052) (w 0x69401180ff00fa 0x64c0dc402980ee 0x4411a801f013e 0x1f407884f280fb)) (q (w 0x4411a858701a6 0x3f203ec54505d2 0x1dc014807d01ba 0x8c07f801f034a) (w 0x1de09487628053 0x1f65c7808d1115 0x182c1dd83cb00a5 0x29ac1f680190036))) (q (q (w 0x25540a28111021e 0x52c08686a30de6 0x1dc145807d01a6 0x7c01485ab02ea) (w 0x185c198401b81fe 0x6044bd828d102e 0x1ca410681010812 0x14e1f687568053)) (q (w 0x279419d80290ed1 0xe8c0bb83b500a6 0x1d1c069810d00de 0x20f43ab80ff003e) (w 0x8c00d870f0ee2 0x13b40ab876c8053 0xa458e874709be 0x20f4037401b8036))))) (q (q (q (q (w 0x8c0aa801a8053 0x14e1068b048037 0x14a03bc4731131 0x6a4132407d87fe) (w 0x1f9400f86d9011b 0x33600d8ca30086 0x943a98163064d 0x1e1206bc06f0aee)) (q (w 0x1c0c3a980d702a6 0x1f6140807c81af 0x27fa06cc25512b1 0xb1c05080d90912) (w 0x782050c28100fa 0x29844ac40d98502 0x35c03780a101b2 0x328c02187e5003e))) (q (q (w 0x33400d80ff086e 0x35e355806e8143 0xa040378d630021 0x1f9406680a101ae) (w 0x4ba050c01b0086 0x328c02180ff00fa 0x1f606680a10036 0x10c015817b0085)) (q (w 0xac0b9874a81af 0x10c03e814701ae 0x334050829f0036 0x8942f782588057) (w 0x1bc1b880110062 0x4203ec0430fca 0x1f9403e806f088a 0x28400d8ca30086)))) (q (q (q (w 0x1b62015c02b019a 0x1d2a03ec0430296 0xa04199805300ee 0x6416b84c280a7) (w 0xdbc4cd8a650222 0x9c40c1845b068e 0x5f43a486a312b2 0x6c021802b00fa)) (q (w 0x2b8422f4077803e 0x9c4009807700e6 0x25640298b01123e 0xac091807d02fa) (w 0x328c02180ff003e 0x11bc3b4402b8036 0x784163889901de 0x14e3b8806f0502))) (q (q (w 0x8343b68ba50025 0x2c744b784df09da 0xac36e874700a6 0x1f9407f801f1946) (w 0x6e04b801b0086 0x232015c2c50dc1 0x19cc2a28053803e 0x6c13386670cca)) (q (w 0x6841f540738cc6 0x1f62a2808c80ef 0x1ce00d80730cb9 0xe743168b330cdd) (w 0x7c1328397073e 0x197413386670cc6 0x2c4403240978036 0x63403740a184de)))))) (q (q (q (q (q (w 0x149c15b80a1019b 0x19cc2a2801f005a 0xb600d82670cca 0x3342a281b500c9) (w 0x47423040658a8a 0x14bc32980650772 0x328c04b8025005a 0x199c13380730196)) (q (w 0x19cc332801f0cc6 0x19ca016c01b0cba 0x8c651808900fa 0x7c00d86650cce) (w 0xb600d8663005a 0x19cc2a284e505d1 0xb4051866d0cca 0x6c32e86630036))) (q (q (w 0x19cc2a282e880cb 0x19b4272865d0cca 0x1962039c01b005a 0x441128235060a) (w 0x19cc2a28073123a 0x6c032802d0cca 0x2472008c01b0cc6 0xb403d813f0062)) (q (w 0x198a008c0110036 0xb4336801109ca 0x2b0418d40118036 0x5c00f852f0376) (w 0x200200dc54b0eae 0x5c00f87571b0e 0x1a1a016c54b0e4a 0xcbc3af40658a5e)))) (q (q (q (w 0x9bc00d8c070472 0x77c0cc80130002 0x1c9401687650076 0x152c1808043002e) (w 0x63a00dc01105f2 0x9c413287490d46 0x5140208019011a 0x4200cc3eb0282)) (q (w 0x95a016c01b029a 0xb0201dc1f105ee 0x5ec05d40418032 0x1ce0698955028a) (w 0xb4037803b0021 0x7d4012402d8036 0xf6a00dc01b005a 0x8d4008827f1886))) (q (q (w 0x192016c043002e 0xb401288c3023a 0x5c11a801f0eae 0xb600d870d0086) (w 0x2162032c9a51185 0x98c06a407b9696 0x1741ec825f0be6 0x106441b80f300aa)) (q (w 0x9fc2268471082e 0x2f1419840558022 0xecc3d3815880fb 0x2ac096806b02f2) (w 0x1ae0088221048a 0x31f405c8ba901c9 0x1bca04bcb1112c6 0x25c009817b0706))))) (q (q (q (q (w 0x204307409780d6 0x6540308aed00fe 0x5ec1ce80130012 0xe5c122809b1226) (w 0x4404b826f08b6 0x110c0094097805a 0x3437885e500c2 0x25c19080070016)) (q (w 0x1aa003c0250022 0xb4c3b6400b8b6a 0x1ca437b82d10016 0x118a003c025000e) (w 0x116c1cb8493059a 0x6c14d82150be6 0x5ec00980110e5e 0x1ec3b4802d0e96))) (q (q (w 0x7c00387690e96 0xb42a780550132 0x8d4032400b8036 0x2e016801b0016) (w 0x8840968c6917f1 0xf5c006c011048a 0x3ac36e86d9052e 0xb400f85530016)) (q (w 0x15600c83ec8017 0x1da2032c2c50e8e 0x196032874b011a 0x3cc12f8aed0025) (w 0x9fc238805d1986 0xfb400383b50032 0x19403480dd07d6 0x2c008801f028a)))) (q (q (q (w 0x11c00d802d01a6 0x1e01680d30036 0x4413f82e7007d 0xfb400c815e807f) (w 0x1b62023c0d3007a 0x474461405d80e6 0x14bc6b08685044a 0x174039870b04f2)) (q (w 0x11c14b803f004a 0x7c016800b000e 0x11c026801b0022 0x7c016800b000e) (w 0x237c12e40078022 0x8b42fc870a8017 0x13c13a809509be 0x26f4576401b8b56))) (q (q (w 0xa5c035402d832a 0x7c016801b0bca 0x5c06980070022 0x125415580668037) (w 0x13b448f84590022 0x34c00d80131106 0x200dc007002e 0x1b62016c1950806)) (q (w 0x7043a2802d04a6 0xaec0278b0109be 0x6e003801b0022 0x34c45682430c7d) (w 0x13b422c8745092a 0x4400d80131106 0xc24152401b800e 0x6c445896f0296))))))) (q (q (q (q (q (q (w 0x1f40f4401b800e 0x108423b8463017e 0x83451e831d06c6 0xa5c68c8402805b) (w 0x2c040a5800d042a 0x2e3c008802d163a 0x36a006c011005a 0x4c48f8459041a)) (q (w 0x6c0038011001a 0x1e9414d899e801b 0x1b6201fc9af0026 0x94168803f038e) (w 0x25bc0a587210542 0x267c3d280111116 0x1b6413c8164808f 0x1c8402386f3007e))) (q (q (w 0x28bc4d7814b0026 0x34445896f133e 0x92003c0070036 0x462006c5730076) (w 0x554003401b842a 0x328c00f8040800f 0xee01180430a96 0x1ca40098127016d)) (q (w 0x328c008803b0bee 0x64201dc0070046 0xf44a88329087e 0x10c008827f0062) (w 0x19ea01fc0070046 0x1c011801f015a 0x1b644c58635082a 0x8c65180430aa6)))) (q (q (q (w 0x7c02a8025000e 0x1c0118ca30086 0x34201dc03b007e 0x1c400986430692) (w 0x1d1c0a28b4d00d2 0x1c0118ca30076 0x87c1a880f48077 0x1bca01fcc99048a)) (q (w 0x84439080a7024e 0x1164027801309be 0xec008803f1602 0x116c58e403f800e) (w 0x91406d8397041a 0x8445a440418086 0x116413a8013036e 0x7c01f80411602))) (q (q (w 0x1c01180430022 0x86408c403f8076 0x267c3d289af0026 0xec0038023007e) (w 0x4c04480068027 0x7c0648244800f 0x7c33182c30022 0x4e00380f90cce)) (q (w 0xf201dc4e902fd 0x198c01d800d801a 0x199400880130cd6 0x17141e7403f800e) (w 0x44037803d046a 0x19ac274854f007e 0x1c33186650026 0x153c0718010807f))))) (q (q (q (q (w 0x1c332866b09d2 0xfc45a86588023 0x4c335833b0022 0x1c332801f0cc6) (w 0x19642a980528023 0x8c65186630cca 0x1c333801101f6 0x15cc1ba8360800f)) (q (w 0x46010842d0146 0x47c0908197001d 0xb7401380030f8a 0x9407480168027) (w 0x2d2c508401f8ae6 0xc54074805b083e 0x942bd8007003a 0x1dc19e40278ae6))) (q (q (w 0xbd201fc381139a 0x7040a2802f02ce 0x28c082803f005f 0x1b641298a10807f) (w 0xdd41c0403f807e 0x94051803f01be 0x1c00e80270ae6 0x46010801f0022)) (q (w 0xa4c0ca820f00dd 0x7e0088007003a 0x125410a816912d1 0x7c0bf80428043) (w 0x1142006c011001a 0x46003801d032a 0x7e006817f0d59 0x15ec0128ced0275)))) (q (q (q (w 0x2c3c00f80a30ae6 0x36003801d001a 0x1bcc5a5829b0dfd 0x1c00e848b13c6) (w 0xb241fc8012803f 0x137c10a805a8027 0xfe67280e6804f 0x9422f8ae50579)) (q (w 0x6cc01f819b1582 0x3742d48027042a 0x1c00e819503fe 0x70c042401f803e) (w 0xa445768ce50426 0xa7c1db8b790472 0x1db2013c195000e 0x1bdc26f81c118e2))) (q (q (w 0x9c00f8747163a 0x34003801d032a 0x1b645cf8634803f 0x8540db80ec807f) (w 0x7441c89dd04ea 0x10600f800d000e 0x37c4f180570de5 0x15c03b8752808f)) (q (w 0x13602180df0b56 0x134385802f15e5 0x34003801d0026 0x7c021804101be) (w 0xfe41d58a648027 0x13410d8336809b 0xfe43a984df0f26 0x10c003801d0592)))))) (q (q (q (q (q (w 0x136020800d003e 0x10c06f80570415 0x4c023804d045a 0x7c0218041001a) (w 0xbe01780428027 0x2c740178ca50ded 0x37c00987471076 0x7400f80430082)) (q (w 0x1622009c00d000e 0x1c14981950002 0x137c0cf86fe8003 0x1b9200fc48b0de6) (w 0xd12017c9dd033e 0xf8400481d114ea 0x2604981c1033e 0x10611c8021156d))) (q (q (w 0xcda004c4df0012 0x10c0e083e103a2 0x2c02004c0090db2 0x2c02004c0090576) (w 0x7a023c2390c22 0x72000c0010012 0x2ca004c007004e 0xcdc0628247084a)) (q (w 0x3294137856f043a 0x67c07b86911b8e 0x37c00384df0126 0xbc0208001017a) (w 0x15a00fc4df07e2 0x137c00f802f01be 0x4da00fc001017a 0xd8c20c830b0412)))) (q (q (q (w 0x74c1238405084a 0x9e390833703a2 0x2c02017c007017a 0xbc010c2390042) (w 0x37c07b868507e2 0x33c1f5402f817a 0x9c34240418282 0x1c05e80df01ee)) (q (w 0xd8c02040218042 0x1034514802f0b56 0x2f406f80f70d0a 0x1c8400e8021158e) (w 0x842068047000e 0x4004801f0db2 0x4c0068007003a 0x260cf876c8003))) (q (q (w 0x43a38b1d09be 0x34003801d0026 0x1bdc12986dc8003 0x2c3c008808e8027) (w 0x9f200fc00116a2 0x44c010c4ad0966 0xcc408b83bf084e 0x2b5c1038a29102a)) (q (w 0xd3c0548b210096 0x16ac003801d02ba 0x37c00681e709be 0x44251822d0d5a) (w 0x4ec1138b51161e 0x2c1200fc001003e 0x45c1df84270042 0xd0451488170662))))) (q (q (q (q (w 0x2c840258ad7040e 0x7c41d876d0436 0x4426f84a301be 0x34003801d03ce) (w 0x89c5a88b0f0d5a 0x79a008c0010546 0x4400fca1909ca 0x2b6a008c001001a)) (q (w 0x240ae834f0152 0x1c00e81e709be 0x44000800d16a2 0x6000800d003e) (w 0x26003801d1496 0xea006c96f00dd 0x5c37d86f3051e 0xc24003801d0552))) (q (q (w 0x1bcc37a85ea8023 0x2d2c105401f8e06 0xd141fc8225000a 0x2e5c2128003140e) (w 0x1c00e801f0382 0x2400880430612 0x4402180130002 0x240008007003a)) (q (w 0xbe400487a5035e 0xbd414440038002 0x2e9400e40058c6a 0x260008309000e) (w 0x243d282f90299 0x7415480010006 0xe0008309000e 0xc05182f903dd)))) (q (q (q (w 0x225423c40038002 0x1612004c33b19c2 0x2423c8069090e 0x2c3a004c2150676) (w 0x15ec012813b19da 0x1c00e80a30ae6 0x4600081ed0006 0x4451084e903cd)) (q (w 0x42001c0030002 0x6000800312de 0x9f2001c98b0c9d 0x5c455681d9036e) (w 0xca008c219000e 0x347410c80110406 0x1232009c001000e 0x8ac1588db713c6))) (q (q (w 0xcc0b880830f56 0x40118043000e 0x8668e8006803f 0x8400f82dd024d) (w 0x1e2009c0010026 0x460038d1d0022 0x54437b88e91a65 0x22940ad822b084a)) (q (w 0x2a2468e87ab036e 0x27410b808319aa 0x4c0a484a30022 0x460008023000e) (w 0x8c16f81b307c1 0x67441c40138002 0x21041cb82651766 0x1c01981710106))))))))) (q (q (q (q (q (q (q (w 0x8406880230086 0x7a013c0130002 0x401080270026 0xe460740278022) (w 0x2a2401087ab0396 0x27410282170596 0x28c00080270292 0x46003801d0022)) (q (w 0x72c449829517c1 0x864011837d039e 0x440008007003a 0x468e801e8043) (w 0x7e0108007003a 0x85c66a81cb06f9 0x740118149013a 0x4c00e4021800e))) (q (q (w 0x44010801f000e 0x339456840018002 0x2e13d800a8023 0xd6c0d88ac70461) (w 0x4e000800708e2 0x1dcc3b585531801 0x5a00fc6dd0eda 0x86c18840218162)) (q (w 0x49c14a83ac804f 0xc40008007188a 0x2fc05c8090805f 0x2e2405a8261001e) (w 0xc7421083490532 0x2e9408a89810826 0x41068a3d00c2 0xc60038033003a)))) (q (q (q (w 0x3c16a82371069 0x84c5ee849115ae 0xe60008195110a 0x426a8335004d) (w 0x117a013c007003a 0x277413880df00ae 0x2c3c09580210592 0x22c5a5403b802e)) (q (w 0x843558587045e 0x10dc01d80271602 0xcc00e80310072 0x860008b0f000e) (w 0x17a013c29312c5 0x7410980270002 0x10ec563403b800e 0x400380d508e2))) (q (q (w 0x19ec62486e48083 0x10401283290db2 0x9c21b803b1602 0x84c010803d005a) (w 0x1c0198017003a 0x1ba010c001161e 0x20f401889e5163a 0xec00f40318042)) (q (w 0xc401680270082 0xcc01087290426 0x5c003801d0002 0x20e401f86e88043) (w 0xfe400c88b4804f 0x9c06f8a650756 0x14fa00cc0170fca 0x12dc21284190346))))) (q (q (q (q (w 0x18408a847f1712 0x41068a3d036e 0x1c0a013c007003a 0x109c0838bb30f6a) (w 0x2145b98225047e 0x10f41cb8b09004a 0x13f425488d317ba 0x5c000821511da)) (q (w 0x2214672806101ba 0x1c00e819515da 0x7421f80108063 0x2ecc5384011800e) (w 0xc40b08011004a 0x7406e803916a2 0x460108017000e 0x1a400b8a650561))) (q (q (w 0x4e453a81348063 0x16740e7800702d6 0xe45a880308073 0x73c0ea81db03fa) (w 0x10fc178898f0b3a 0x421b8007003a 0xbbc1cb88aa8063 0x1eb201cc4291452)) (q (w 0xe4007803f822e 0x5ac031804b15ae 0x421b80210032 0x66003801d042a) (w 0x2c845118a29007d 0x2d4401a80630096 0x7410a80190292 0x421b8021000e)))) (q (q (q (w 0x1f94018812b03e6 0x8401380170022 0x279458e80288023 0x4601080270022) (w 0x8fc4058051084d 0x22145148237001e 0x1b403081e5037e 0x41498241032a)) (q (w 0x109a00cc007003a 0x93404280510072 0x2eac4fb8a75032e 0x13ec1768d190266) (w 0x36c24a82150b0a 0x402c8007003a 0x9c0c381f2804f 0x740168059007a))) (q (q (w 0x6421b8013000e 0x9e00880210002 0x4c448480c31745 0x46c1ce84a1026a) (w 0x742a986d90dca 0xa6031800702d6 0xc63718c010dc9 0x28a417780371bb9)) (q (w 0x4d201bc16b0852 0x299408380691212 0xa401880371336 0x18c1098ad70076) (w 0x5c02c802702d6 0x94003801d005a 0x400c84370026 0x190a013c0110042)))))) (q (q (q (q (q (w 0x1d1c00f898b0076 0x31a00fc6dd01be 0x154c00f8b510076 0x94013876b0dba) (w 0xb400c84370026 0x1c00e80010022 0x7aa008c021002e 0x167404381d704de)) (q (w 0x2043078419046e 0xd2419c83210976 0x1d40db8b89099e 0x740008033161e) (w 0x1d4a009cdc7000e 0x18e2001cbb30006 0x21a00cc70b1316 0x20400782370312))) (q (q (w 0x1d416d83490672 0x1c00e8033161e 0x7e0008013075a 0xf8c3a983ab0725) (w 0x58400182651766 0x2d4452587a5069a 0x4400b8007003a 0x45c06040038026)) (q (w 0x3c170823701c2 0x5ac1098339006a 0x1c00e801f0006 0xe0008013075a) (w 0x4e06f80450db1 0x1c00e84050231 0x1d4a00fc0110006 0xaa010c6f311d6)))) (q (q (q (w 0x9e00b86d91072 0x400586af02dd 0x1f8400b8007003a 0x22d2005c0250042) (w 0x2c526871b07f2 0x5c0008013004e 0xe00f80030022 0x79c08185770399)) (q (w 0x443f080030276 0x32001c01f004a 0x1f8400f80030746 0x13341e640038022) (w 0xf44226840d158e 0x2e000800704fe 0x191c318854f015d 0x2faa006c0011316))) (q (q (w 0x34240a2874f00d2 0x1bcc31f8007003a 0x2c0128017001a 0x4400c80070526) (w 0x8dc043400b8006 0x1f240008339001e 0x1c149801d000e 0x5b411d89808027)) (q (w 0xde411b829b001e 0xa4c3e484d30002 0x2a007c007003a 0x4c5a8800f0196) (w 0x72005c4d30006 0x3ac1a180070036 0xe00880030016 0x2e00887e103de))))) (q (q (q (q (w 0x4ac1fc8b85013d 0x7400586ab0b0e 0x440018017000e 0x2c4f281ac8017) (w 0x2e0088003133e 0x267c00581ab00dd 0x2e00887e10006 0x3e03f82131055)) (q (w 0x3432383e5093d 0x153c3a5861d001e 0xc2f98181002e 0xa4c3e480010022) (w 0x1bc003801d0016 0x44001803d133e 0x243b6400d8016 0x190c13580a5030a))) (q (q (w 0x153c057800f0196 0x1a9c3b48747102e 0xa4c0c087c9001a 0x5c003801d0002) (w 0x44001899f0be6 0x3ac03740098016 0x44001899f0012 0x2ba004c00b007a)) (q (w 0x1da43a386dd198e 0x69c081400d8d4e 0x267c005803d0012 0xe00b80110006) (w 0x1182004c0010315 0x31b45b98009023e 0x1c00e8001046a 0x7400084a68013)))) (q (q (q (w 0xbd40a2400b800e 0x1c129801c801f 0x4e00480430023 0x3e0018009001e) (w 0x84c0408b750279 0x40d98bf70212 0x1b5c00bc007003a 0xc00780130012)) (q (w 0x99400a8048801f 0x18d417a839f03f2 0x5c06f869b0dbe 0x3c06f86d713ba) (w 0xc00580090086 0x2c00986d88017 0x1b72005c0030012 0xc004800b0026))) (q (q (w 0x1b5c00b80048017 0xc00480430dc2 0x2402180110016 0x4436c40058006) (w 0xc0048043000a 0x400580eb001a 0x600180090086 0x4113801716a1)) (q (w 0x29940c840018006 0xcc0b8835d00d2 0x8c0218007003a 0x347400e40038002) (w 0xbc0018001000e 0xe0008007003a 0x72c0fd81851111 0x85c66a830f04de))))))) (q (w 0xc0a4809d0946 0x7400080230086 0xe 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h15 h31 h86 h95 h109 h111 h125 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),Z2235,Z3661⟩,⟨Z332,Z1404,(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨Z615,(R (R Z1631 u31 31) u160 160),(R Z2911 u128 128),Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z3177,Z4154⟩⟩,⟨⟨(R u65 Z116 65),(R u86 Z1224 86),(R u111 (R u109 Z2313 109) 111),Z3849⟩,⟨Z403,Z1453,(R (R Z2697 u84 84) u114 114),Z3990⟩,⟨(R u109 Z664 109),(R u98 (R u65 Z1695 65) 98),(R Z2963 u125 125),(R Z4080 u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),Z2021,(R u63 Z3232 63),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1286 u81 81) u90 90),Z2374,(R Z3907 u107 107)⟩,⟨Z455,(R Z1494 u95 95),Z2755,(R Z4025 u112 112)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R Z1794 u103 103) u107 107),(R u63 Z3019 63),Z4101⟩,⟨Z1064,(R u109 Z2109 109),(R u63 Z3274 63),Z1064⟩⟩,⟨⟨(R u86 Z283 86),Z1370,(R (R Z2538 u81 81) u114 114),Z3927⟩,⟨Z541,Z1529,(R u63 Z2815 63),Z4044⟩,⟨Z790,(R Z1877 u45 45),(R Z3096 u188 188),(R Z4121 u107 107)⟩,⟨Z1130,Z2174,Z3498,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,Z2242,Z3703⟩,⟨(R (R Z351 u79 79) u103 103),Z1412,Z2652,(R Z3952 u112 112)⟩,⟨(R u15 Z619 15),(R (R Z1654 u95 95) u128 128),Z2922,Z4066⟩,⟨Z924,Z1968,(R Z3199 u190 190),Z4158⟩⟩,⟨⟨(R u65 Z127 65),Z1242,Z2329,Z3871⟩,⟨(R u1 Z417 1),Z1457,(R Z2722 u181 181),Z4007⟩,⟨Z701,(R u98 Z1732 98),Z2977,(R Z4086 u112 112)⟩,⟨(R u18 Z982 18),Z2053,(R u63 Z3238 63),(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2452,Z3913⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),Z2782,Z4030⟩,⟨Z777,(R u34 Z1802 34),(R u63 Z3029 63),(R Z4106 u103 103)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2122 34),Z3321,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3932⟩,⟨Z565,Z1536,(R u63 Z2823 63),Z4048⟩,⟨Z797,Z1905,Z3117,(R Z4135 u112 112)⟩,⟨Z1148,(R (R Z2191 u47 47) u171 171),Z3521,Z1148⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1210 86),(R (R Z2271 u107 107) u112 112),Z3765⟩,⟨Z384,Z1427,Z2670,Z3957⟩,⟨(R u15 Z632 15),Z1659,(R Z2938 u185 185),Z4071⟩,⟨Z941,(R (R Z1982 u47 47) u167 167),Z3221,Z4162⟩⟩,⟨⟨Z139,Z1260,Z2344,Z3898⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u157 157),Z2736,Z4015⟩,⟨Z719,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2992,Z4093⟩,⟨(R Z1046 u22 22),(R (R Z2061 u103 103) u112 112),(R u63 Z3266 63),(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z1350,(R (R Z2460 u47 47) u176 176),Z3917⟩,⟨(R u15 Z518 15),Z1504,(R u86 Z2789 86),Z4034⟩,⟨(R u15 Z781 15),(R u98 Z1828 98),(R u63 Z3036 63),(R Z4111 u103 103)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2148 98),Z3352,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1395,Z2607,Z3937⟩,⟨Z598,(R u86 Z1546 86),Z2869,Z4052⟩,⟨Z820,(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128),(R Z4139 u112 112)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2223,Z3602,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1217,(R u111 (R u109 Z2304 109) 111),Z3800⟩,⟨Z399,(R (R Z1442 u84 84) u90 90),Z2681,Z3981⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z2958,Z4076⟩,⟨Z963,Z2013,(R (R Z3225 u125 125) u128 128),Z4166⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1280,(R u109 Z2362 109),Z3903⟩,⟨(R u65 Z446 65),Z1478,(R Z2749 u119 119),Z4020⟩,⟨Z723,Z1754,(R (R Z3013 u90 90) u114 114),Z4097⟩,⟨(R u86 Z1057 86),Z2080,(R u63 Z3270 63),(R u86 Z1057 86)⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u155 155),Z2512,Z3923⟩,⟨(R u15 Z525 15),Z1513,(R u86 Z2799 86),(R Z4038 u103 103)⟩,⟨(R u15 Z785 15),(R u98 Z1839 98),Z3081,(R Z4116 u107 107)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2157 98),Z3491,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u15 Z317 15),Z1400,(R Z2619 u179 179),Z3943⟩,⟨Z606,Z1620,(R (R Z2906 u119 119) u128 128),Z4057⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1937 98),(R u63 Z3135 63),Z4147⟩,⟨(R Z1176 u95 95),Z2229,Z3635,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2236,Z3665⟩,⟨(R Z347 u79 79),Z1406,(R (R Z2645 u119 119) u123 123),Z3948⟩,⟨Z616,Z1643,Z2912,Z4063⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z1955,Z3184,Z4155⟩⟩,⟨⟨(R u65 Z117 65),Z1228,(R u111 (R u109 Z2315 109) 111),Z3854⟩,⟨Z404,Z1454,(R (R Z2699 u84 84) u114 114),(R Z3993 u103 103)⟩,⟨(R Z665 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),(R Z4081 u107 107)⟩,⟨(R u18 Z972 18),Z2025,(R u63 Z3233 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2375,(R Z3909 u112 112)⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),Z2767,Z4026⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1798 u103 103) u107 107),(R u63 Z3023 63),Z4102⟩,⟨Z1065,(R Z2114 u107 107),Z3317,Z1065⟩⟩,⟨⟨(R u86 Z287 86),Z1375,(R (R Z2539 u81 81) u114 114),(R Z3928 u103 103)⟩,⟨Z546,Z1530,(R u63 Z2817 63),Z4045⟩,⟨Z793,(R u109 Z1886 109),Z3111,(R Z4122 u107 107)⟩,⟨Z1132,Z2179,Z3500,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,Z2265,Z3706⟩,⟨(R (R Z352 u79 79) u103 103),Z1413,Z2653,Z3953⟩,⟨(R u15 Z620 15),(R (R Z1655 u95 95) u128 128),(R Z2933 u185 185),(R Z4067 u103 103)⟩,⟨Z934,Z1977,(R Z3200 u190 190),Z4159⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2341,Z3872⟩,⟨(R u1 Z421 1),Z1465,(R Z2726 u181 181),Z4009⟩,⟨Z712,(R u98 Z1735 98),Z2989,Z4089⟩,⟨(R u18 Z985 18),Z2056,(R u63 Z3241 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1341,(R (R Z2456 u47 47) u176 176),Z3914⟩,⟨Z512,Z1500,(R u86 Z2783 86),Z4031⟩,⟨(R u15 Z778 15),(R Z1824 u164 164),(R u63 Z3030 63),(R Z4108 u103 103)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2125 34),Z3325,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z592,(R u86 Z1540 86),(R u63 Z2824 63),Z4049⟩,⟨Z814,(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128),(R Z4136 u112 112)⟩,⟨(R (R Z1150 u31 31) u151 151),(R (R Z2193 u47 47) u171 171),Z3524,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u86 Z1211 86),(R (R Z2272 u107 107) u112 112),Z3771⟩,⟨Z386,Z1430,Z2673,Z3958⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1663 1) 34),Z2946,Z4073⟩,⟨Z960,(R (R Z1983 u47 47) u167 167),Z3222,Z4163⟩⟩,⟨⟨(R Z165 u2 2),Z1273,Z2345,Z3900⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u157 157),Z2745,Z4017⟩,⟨Z720,Z1746,Z2994,Z4094⟩,⟨(R u86 Z1051 86),(R (R Z2062 u103 103) u112 112),(R u63 Z3267 63),(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1351,Z2488,Z3918⟩,⟨(R u15 Z519 15),Z1507,Z2793,Z4035⟩,⟨(R u15 Z782 15),(R u98 Z1836 98),(R u63 Z3037 63),(R Z4112 u103 103)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2151 98),Z3445,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z310,Z1397,Z2613,Z3938⟩,⟨Z603,(R Z1549 u90 90),Z2874,(R Z4053 u103 103)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1923 34),(R u63 Z3125 63),(R Z4140 u112 112)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2224,Z3613,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,(R u111 (R u109 Z2306 109) 111),Z3817⟩,⟨Z400,(R (R Z1444 u84 84) u90 90),Z2690,Z3983⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1689 65) 98),(R (R Z2959 u123 123) u125 125),Z4077⟩,⟨(R (R Z964 u81 81) u84 84),Z2016,(R (R Z3226 u125 125) u128 128),Z4167⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1282 u81 81) u90 90),(R u109 Z2363 109),Z3904⟩,⟨(R u65 Z447 65),Z1479,(R (R Z2750 u119 119) u125 125),Z4021⟩,⟨(R u15 Z725 15),Z1763,(R (R Z3015 u90 90) u114 114),Z4098⟩,⟨(R u86 Z1058 86),(R Z2089 u45 45),(R u63 Z3271 63),(R u86 Z1058 86)⟩⟩,⟨⟨Z275,(R (R Z1366 u31 31) u155 155),Z2513,Z3924⟩,⟨(R u15 Z529 15),Z1516,(R u63 Z2808 63),(R Z4039 u107 107)⟩,⟨(R u15 Z786 15),(R u98 Z1841 98),(R Z3092 u188 188),(R Z4118 u107 107)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2158 98),Z3493,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u15 Z318 15),Z1401,(R Z2620 u179 179),Z3944⟩,⟨Z608,(R (R Z1628 u31 31) u160 160),(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R u63 Z3137 63),Z4149⟩,⟨(R (R Z1177 u95 95) u119 119),Z2230,Z3637,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,Z2240,Z3670⟩,⟨(R (R Z348 u79 79) u103 103),Z1407,(R (R Z2646 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z617,Z1644,Z2918,Z4064⟩,⟨Z917,Z1964,Z3187,Z4156⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R u111 (R u109 Z2317 109) 111),Z3866⟩,⟨Z405,Z1455,Z2700,(R Z3995 u107 107)⟩,⟨Z671,(R u98 Z1730 98),Z2965,(R Z4082 u107 107)⟩,⟨(R u18 Z973 18),Z2029,(R u63 Z3234 63),(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),(R Z2381 u112 112),Z3910⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R Z2779 u22 22),Z4028⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1799,(R u63 Z3024 63),(R (R Z4103 u103 103) u107 107)⟩,⟨Z1069,Z2117,Z3318,Z1069⟩⟩,⟨⟨(R u86 Z293 86),Z1381,(R u34 (R u18 Z2551 18) 34),(R Z3929 u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R u86 Z1534 86),(R u63 Z2820 63),Z4046⟩,⟨Z794,(R u109 Z1898 109),Z3112,(R Z4123 u107 107)⟩,⟨Z1135,Z2180,Z3503,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,Z2269,Z3745⟩,⟨(R Z375 u136 136),Z1418,Z2654,Z3955⟩,⟨(R u15 Z621 15),(R (R Z1656 u95 95) u128 128),(R Z2934 u185 185),(R Z4068 u107 107)⟩,⟨Z935,(R (R Z1979 u47 47) u167 167),(R Z3203 u190 190),Z4160⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2342,Z3895⟩,⟨(R u1 Z423 1),Z1466,Z2732,Z4011⟩,⟨Z713,(R u98 Z1736 98),Z2990,Z4091⟩,⟨Z1023,(R (R Z2058 u103 103) u112 112),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R (R Z2458 u47 47) u176 176),Z3915⟩,⟨(R u15 Z513 15),Z1501,Z2787,Z4032⟩,⟨(R u15 Z779 15),(R u98 Z1826 98),(R u63 Z3031 63),(R Z4109 u103 103)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2128 34),Z3327,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z307,(R (R Z1393 u95 95) u123 123),Z2594,Z3935⟩,⟨Z595,(R u86 Z1541 86),(R u63 Z2826 63),Z4050⟩,⟨Z815,(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),(R Z4137 u112 112)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2195 u47 47) u171 171),Z3553,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u86 Z1212 86),(R (R Z2274 u107 107) u112 112),Z3774⟩,⟨Z388,Z1439,Z2678,Z3959⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2947,Z4074⟩,⟨Z961,(R (R Z1984 u47 47) u167 167),Z3223,Z4164⟩⟩,⟨⟨Z172,Z1274,(R Z2354 u45 45),Z3901⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u157 157),(R (R Z2747 u119 119) u125 125),Z4018⟩,⟨Z721,Z1751,Z2997,Z4095⟩,⟨(R u86 Z1052 86),Z2064,(R u63 Z3268 63),(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1356,Z2499,Z3920⟩,⟨Z522,Z1510,(R u86 Z2794 86),Z4036⟩,⟨(R u15 Z783 15),(R u98 Z1837 98),Z3071,(R Z4113 u103 103)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2152 98),Z3488,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z314 15),Z1398,(R Z2615 u179 179),Z3939⟩,⟨Z604,Z1606,Z2897,(R Z4054 u107 107)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1932 98),(R u63 Z3126 63),Z4143⟩,⟨Z1158,Z2227,Z3632,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u86 Z1222 86),(R u109 Z2307 109),Z3823⟩,⟨Z401,(R (R Z1446 u84 84) u90 90),(R (R Z2695 u84 84) u114 114),Z3985⟩,⟨(R u109 Z654 109),(R u98 (R u65 Z1692 65) 98),(R (R Z2960 u123 123) u125 125),Z4078⟩,⟨(R (R Z965 u81 81) u84 84),Z2019,(R (R Z3227 u125 125) u128 128),(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1283 u81 81) u90 90),(R u109 Z2364 109),Z3905⟩,⟨(R u65 Z449 65),Z1481,(R (R Z2752 u119 119) u125 125),(R Z4022 u103 103)⟩,⟨(R u15 Z729 15),Z1765,(R (R Z3016 u90 90) u114 114),Z4099⟩,⟨(R u86 Z1059 86),(R u109 Z2096 109),(R u63 Z3272 63),(R u86 Z1059 86)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1367 u31 31) u155 155),Z2525,Z3925⟩,⟨(R u15 Z530 15),(R Z1525 u22 22),(R u63 Z2811 63),(R Z4041 u112 112)⟩,⟨(R u15 Z787 15),Z1850,(R Z3093 u188 188),(R Z4119 u107 107)⟩,⟨(R u86 Z1126 86),(R u98 Z2160 98),Z3495,(R u86 Z1126 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1402,Z2624,Z3945⟩,⟨Z612,(R (R Z1629 u31 31) u160 160),(R (R Z2909 u119 119) u128 128),Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u63 Z3139 63),Z4151⟩,⟨(R (R Z1179 u95 95) u119 119),Z2232,Z3639,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1190,Z2241,Z3697⟩,⟨(R (R Z350 u79 79) u103 103),Z1411,Z2647,(R Z3950 u107 107)⟩,⟨Z618,Z1649,Z2919,Z4065⟩,⟨Z922,Z1965,(R Z3198 u190 190),Z4157⟩⟩,⟨⟨(R u65 Z126 65),Z1236,(R (R u109 Z2327 109) u125 125),Z3868⟩,⟨Z406,Z1456,(R Z2721 u181 181),(R Z3999 u112 112)⟩,⟨Z681,(R u98 Z1731 98),Z2966,(R Z4085 u112 112)⟩,⟨(R u18 Z981 18),Z2031,(R u63 Z3237 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2446,Z3912⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1497 u95 95) u125 125),Z2781,Z4029⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1800 34),(R u63 Z3025 63),(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z1075 u81 81),(R u34 Z2119 34),Z3319,(R Z1075 u81 81)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3931 u112 112)⟩,⟨(R (R Z564 u79 79) u107 107),(R u86 Z1535 86),(R u63 Z2821 63),Z4047⟩,⟨Z796,(R Z1901 u103 103),Z3113,(R Z4133 u112 112)⟩,⟨Z1139,Z2190,Z3506,Z1139⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1202,(R (R Z2270 u107 107) u112 112),Z3756⟩,⟨(R Z377 u136 136),Z1426,Z2655,Z3956⟩,⟨(R u15 Z630 15),(R (R Z1657 u95 95) u128 128),(R Z2935 u185 185),(R Z4070 u112 112)⟩,⟨Z938,(R (R Z1980 u47 47) u167 167),Z3220,Z4161⟩⟩,⟨⟨(R u65 Z130 65),Z1259,Z2343,Z3896⟩,⟨(R u1 Z424 1),Z1467,Z2733,Z4013⟩,⟨Z718,(R u98 Z1739 98),Z2991,Z4092⟩,⟨Z1038,(R (R Z2059 u103 103) u112 112),(R u63 Z3265 63),Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1349,(R (R Z2459 u47 47) u176 176),Z3916⟩,⟨(R u15 Z517 15),Z1503,(R u86 Z2788 86),Z4033⟩,⟨(R u15 Z780 15),(R u98 Z1827 98),(R u63 Z3035 63),(R Z4110 u103 103)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2145 98),Z3328,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1394,Z2604,Z3936⟩,⟨Z597,Z1542,Z2859,Z4051⟩,⟨Z817,(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128),(R Z4138 u112 112)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2196 u47 47) u171 171),Z3582,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1216,(R u111 (R u109 Z2303 109) 111),Z3794⟩,⟨Z394,(R (R Z1441 u84 84) u90 90),Z2679,Z3960⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1668 1) 34),Z2948,Z4075⟩,⟨Z962,Z2011,(R (R Z3224 u125 125) u128 128),Z4165⟩⟩,⟨⟨Z185,Z1277,(R u109 Z2361 109),Z3902⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u157 157),(R (R Z2748 u119 119) u125 125),Z4019⟩,⟨Z722,Z1752,Z3003,Z4096⟩,⟨(R u86 Z1053 86),Z2067,(R u63 Z3269 63),(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u155 155),Z2511,Z3922⟩,⟨(R u15 Z524 15),Z1512,(R u86 Z2795 86),Z4037⟩,⟨(R u15 Z784 15),(R u98 Z1838 98),Z3075,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2154 98),Z3489,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),Z1399,(R Z2616 u179 179),Z3941⟩,⟨Z605,Z1617,Z2904,(R Z4056 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1936 98),(R u63 Z3128 63),Z4145⟩,⟨Z1161,Z2228,Z3633,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u86 Z1223 86),(R u109 Z2309 109),Z3847⟩,⟨Z402,Z1447,(R (R Z2696 u84 84) u114 114),Z3987⟩,⟨(R u109 Z663 109),(R u98 (R u65 Z1694 65) 98),(R (R Z2961 u123 123) u125 125),(R Z4079 u103 103)⟩,⟨(R (R Z966 u81 81) u84 84),Z2020,(R Z3229 u128 128),(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z194,(R (R Z1285 u81 81) u90 90),(R u109 Z2365 109),(R Z3906 u103 103)⟩,⟨(R u65 Z452 65),Z1490,Z2753,(R Z4023 u107 107)⟩,⟨(R u15 Z735 15),Z1782,(R (R Z3017 u90 90) u114 114),Z4100⟩,⟨Z1063,(R u109 Z2097 109),(R u63 Z3273 63),Z1063⟩⟩,⟨⟨(R u86 Z281 86),Z1369,(R (R Z2537 u81 81) u114 114),Z3926⟩,⟨(R u15 Z531 15),(R u86 Z1528 86),(R u63 Z2814 63),Z4042⟩,⟨Z789,Z1852,(R Z3094 u188 188),(R Z4120 u107 107)⟩,⟨Z1129,(R u98 Z2163 98),Z3496,Z1129⟩⟩,⟨⟨Z329,Z1403,(R (R Z2641 u119 119) u123 123),Z3946⟩,⟨Z614,(R (R Z1630 u31 31) u160 160),(R (R Z2910 u119 119) u128 128),Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R Z3149 u45 45),Z4153⟩,⟨(R (R Z1180 u95 95) u119 119),Z2233,Z3641,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
