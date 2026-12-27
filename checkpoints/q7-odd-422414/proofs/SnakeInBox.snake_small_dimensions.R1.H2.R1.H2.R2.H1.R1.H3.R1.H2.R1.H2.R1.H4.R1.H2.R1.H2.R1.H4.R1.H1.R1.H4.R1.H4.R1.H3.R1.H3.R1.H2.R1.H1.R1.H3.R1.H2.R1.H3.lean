import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825606697) (lf 62128917192783) (lf 8255332459)) (node (lf 113810124955787) (lf 131953274978448) (lf 15101255881) (lf 3178861)) (node (lf 100615985504407) (lf 833265998702641304) (lf 106993846205060452603936802) (lf 123155906297886)) (node (lf 10671579279) (lf 127008023109831) (lf 1135037413930401964) (lf 13825253454))) (node (node (lf 13355786375) (lf 3959775243) (lf 123709085556881) (lf 139104060407996)) (node (lf 114910844690577) (lf 133603213598867) (lf 4501428942933745877066) (lf 9664225296)) (node (lf 12416393367) (lf 4094124061) (lf 128108608643271) (lf 1335386)) (node (lf 6509830173) (lf 1646729) (lf 132507057660081) (lf 15435874394))) (node (node (lf 2885902347) (lf 12684992683) (lf 133605092909203) (lf 8657969249)) (node (lf 14161191059) (lf 16443220149) (lf 123709890928797) (lf 10201096216)) (node (lf 50031738707979) (lf 1135011022429913260) (lf 15638012073) (lf 117659958689846)) (node (lf 1008894837821505688) (lf 7315497035) (lf 134156727894226) (lf 128658296356966))) (node (node (lf 918828891648401546) (lf 60476361097254) (lf 16443482325) (lf 3162419)) (node (lf 47830433718291) (lf 12282388647) (lf 6376087631) (lf 117658213859356)) (node (lf 103914654638221) (lf 680003) (lf 1941613) (lf 128655343566906)) (node (lf 98967590600866) (lf 4058707078566841499718) (lf 7986896999) (lf 98967590600866)))) (node (node (node (lf 1204363) (lf 15637749927) (lf 62128917192777) (lf 8255266875)) (node (lf 927828394321764490) (lf 32439284424723) (lf 14430052505) (lf 3309941)) (node (lf 118208171532435) (lf 549472143847866394) (lf 133056343859362) (lf 131951999451166)) (node (lf 18144022470681) (lf 963883583378350214) (lf 7584211023) (lf 133054732320846))) (node (node (lf 13355901063) (lf 90068884532266470469812234) (lf 132505178546321) (lf 1056879)) (node (lf 7674638256168252850316) (lf 8929061900174174208146) (lf 1810525) (lf 123154966773776)) (node (lf 1269787) (lf 4094009373) (lf 127558852821158) (lf 15436374118)) (node (lf 6509830161) (lf 99740291179273090748661770) (lf 132506722107568) (lf 16912449626))) (node (node (lf 10403045515) (lf 15906250925) (lf 1744981) (lf 3187075)) (node (lf 12013756563) (lf 31339772796967) (lf 139103053717661) (lf 123155503644696)) (node (lf 102814874558611) (lf 12483739806) (lf 4501501009324950700074) (lf 126456051843126)) (node (lf 417827) (lf 15906480331) (lf 2007157) (lf 131957099724906))) (node (node (lf 43432789811215) (lf 1450033) (lf 65426780905495) (lf 3350935)) (node (lf 47832447000599) (lf 3825655861) (lf 6375989279) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 1745097) (lf 132507057873101) (lf 13825065027)) (node (lf 3691307015) (lf 114912858300615) (lf 7986798647) (lf 3691307015)))) (node (node (node (lf 1006706695) (lf 12416524425) (lf 114912858316945) (lf 4722929499901061201980)) (node (lf 79724190736521) (lf 92487031319405306755432466) (lf 1745049) (lf 3187075)) (node (lf 7895918115861830975622) (lf 12685107371) (lf 958565) (lf 12215148598)) (node (lf 53328528793625) (lf 5436416009) (lf 909419) (lf 14362124374))) (node (node (lf 92919001325703) (lf 129205167022219) (lf 1728595) (lf 1007711)) (node (lf 1812111379) (lf 4094107701) (lf 53332555816989) (lf 133050571571216)) (node (lf 50029859676187) (lf 103916399665309) (lf 16175145191) (lf 16107462768)) (node (lf 88521357598865) (lf 129206375243915) (lf 4501537042520553046098) (lf 131956428636256))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 6241820693) (lf 3350935)) (node (lf 86321931657363) (lf 65424633258023) (lf 1135030266232471708) (lf 131951596797976)) (node (lf 711654513434574986) (lf 3825606689) (lf 130307900334251) (lf 138550679928886)) (node (lf 1466531) (lf 14027432077) (lf 16443662549) (lf 138554572243056))) (node (node (lf 2080497671) (lf 401425) (lf 4353854987594686316566) (lf 3162439)) (node (lf 30238650327047) (lf 3825541145) (lf 576514084926357536) (lf 10603487262)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 130307900154029) (lf 15435874371)) (node (lf 127005875314855) (lf 114363102478534) (lf 16443580601) (lf 127005875314855)))) (node (node (node (lf 2617434119) (lf 1400875) (lf 132506252353743) (lf 139104127525053)) (node (lf 114908697059465) (lf 133603213615283) (lf 1646745) (lf 86871082516496)) (node (lf 84122774184073) (lf 846779546229620890) (lf 4353927054535982596166) (lf 13825761358)) (node (lf 2214830105) (lf 13490512009) (lf 1974385) (lf 133055269191766))) (node (node (lf 900812294652502150) (lf 3288703019) (lf 102158438002440724053245970) (lf 576527830432464990)) (node (lf 5570256915) (lf 16443154611) (lf 68725987057749) (lf 10200834072)) (node (lf 32437673615371) (lf 139100906021021) (lf 15638257833) (lf 16912769148)) (node (lf 123705863938201) (lf 128656552321162) (lf 134706483716307) (lf 15704342629))) (node (node (lf 112709673787531) (lf 7449485351) (lf 14295916693) (lf 3309861)) (node (lf 117108525703317) (lf 531455546046595094) (lf 6510338135) (lf 10940022812)) (node (lf 103914386186389) (lf 70372771102752) (lf 129758144512170) (lf 12482986042)) (node (lf 1482915) (lf 8707854109071898132620) (lf 16980549845) (lf 1482915))) (node (node (lf 113809185431691) (lf 132503030800529) (lf 118211594469526) (lf 3342675)) (node (lf 87421443301523) (lf 12416639145) (lf 15101304993) (lf 10603749406)) (node (lf 423355959239458830) (lf 127007486189767) (lf 139104127393965) (lf 16912449603)) (node (lf 1035920284480454790) (lf 113813011087502) (lf 8389615731) (lf 1035920284480454790))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 53331750412305) (lf 8255332443)) (node (lf 113810124955783) (lf 1466419) (lf 1843415) (lf 3260781)) (node (lf 118208171548823) (lf 1531963) (lf 106994141352965631956762658) (lf 10604027934)) (node (lf 10671546511) (lf 118211393151111) (lf 1135039063399170220) (lf 126457662455886))) (node (node (lf 10134610055) (lf 7181131819) (lf 132505178579089) (lf 1139544861982818492)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 4501428942933745877018) (lf 113259361976336)) (node (lf 10268876937) (lf 8389107771) (lf 128108608643239) (lf 15033172003)) (node (lf 2214797329) (lf 15638012041) (lf 132506990739664) (lf 15704342618))) (node (node (lf 5033385995) (lf 15906218155) (lf 133055269994707) (lf 1056881)) (node (lf 10403111059) (lf 16443154581) (lf 139103322218701) (lf 113259898847256)) (node (lf 87421711769747) (lf 1532087) (lf 1080992019110232232) (lf 12214550582)) (node (lf 1008894837821472912) (lf 6241787981) (lf 134156727894194) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 60476361097230) (lf 14832803989) (lf 3309875)) (node (lf 17044108140551) (lf 12282388631) (lf 6376087583) (lf 10469720092)) (node (lf 121508719763613) (lf 811075) (lf 68727060930667) (lf 131953878499386)) (node (lf 1368103) (lf 4058707078566841499662) (lf 7986896983) (lf 1368103)))) (node (node (node (lf 1335435) (lf 12416589993) (lf 62128917192721) (lf 8255135803)) (node (lf 927828394321764486) (lf 63225878470707) (lf 1761433) (lf 3342709)) (node (lf 118209782145171) (lf 549472143847800858) (lf 133056612294818) (lf 133051511095326)) (node (lf 2214846493) (lf 1035941177416278150) (lf 925807) (lf 138552290541646))) (node (node (lf 13356032135) (lf 102815948431499) (lf 132506252353681) (lf 1056863)) (node (lf 7674638256168252850312) (lf 1482805) (lf 53332555817045) (lf 126453501706256)) (node (lf 17044376608787) (lf 8389107757) (lf 127558852591782) (lf 15704342563)) (node (lf 88521357631641) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 15033213024))) (node (node (lf 11476787339) (lf 12684992653) (lf 6241820755) (lf 3227907)) (node (lf 14161240211) (lf 65424767508519) (lf 139103053652125) (lf 10201374744)) (node (lf 102814874558603) (lf 4094107697) (lf 4501501009324950503466) (lf 128655075131446)) (node (lf 811043) (lf 13758980237) (lf 68727329415221) (lf 133056611369066))) (node (node (lf 5301739535) (lf 401453) (lf 531476438915366982) (lf 3178821)) (node (lf 30238650327059) (lf 3825655849) (lf 1843297) (lf 131951865233436)) (node (lf 8117414157133615939732) (lf 1745101) (lf 132507057873069) (lf 14362001475)) (node (lf 6912663591) (lf 114912858300559) (lf 7986667575) (lf 6912663591)))) (node (node (node (lf 1543626759) (lf 15637881001) (lf 123709085573321) (lf 4722929499900524331068)) (node (lf 97316511015053) (lf 100617462112403) (lf 1843401) (lf 3219847)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 1892455) (lf 12482723875)) (node (lf 2214846481) (lf 14027399367) (lf 7449927759) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 837764100167843978) (lf 63228026200147) (lf 974959)) (node (lf 1812127763) (lf 12416622771) (lf 51133398294557) (lf 138548129792016)) (node (lf 50031738724379) (lf 139100906021045) (lf 132506789404873) (lf 16241279011)) (node (lf 123705863954585) (lf 129206509461643) (lf 4501537042520553046066) (lf 133055940280416))) (node (node (lf 13624500363) (lf 3288686631) (lf 1745107) (lf 3178789)) (node (lf 99516339626131) (lf 65424633159703) (lf 1135030266232406172) (lf 133051108442136)) (node (lf 837755303000948874) (lf 32989107322912) (lf 130307900137643) (lf 12482797626)) (node (lf 1859747) (lf 15906611405) (lf 16443662517) (lf 138554706460786))) (node (node (lf 43432789794823) (lf 925745) (lf 14430134471) (lf 3244363)) (node (lf 47830836371463) (lf 11511025036863824265240) (lf 4722803383716721328160) (lf 10940039198)) (node (lf 1302559) (lf 56630151012359) (lf 139104396091597) (lf 15704342595)) (node (lf 127004935774343) (lf 936862535504150670) (lf 2007225) (lf 127004935774343)))) (node (node (node (lf 4764917767) (lf 3959791659) (lf 123709085573265) (lf 139104597410012)) (node (lf 97317584773263) (lf 133602810945683) (lf 1008923978503880856) (lf 10939924496)) (node (lf 10268893333) (lf 1548349) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 53328528777241) (lf 1712329) (lf 62129722499121) (lf 138552827412566))) (node (node (lf 1138699) (lf 4094009387) (lf 133605092925651) (lf 8658067569)) (node (lf 10134659219) (lf 12685090997) (lf 68725987057741) (lf 10939990040)) (node (lf 50029859659787) (lf 139100905971869) (lf 16175145161) (lf 102266795671606)) (node (lf 123705863938193) (lf 128656686538890) (lf 134706483716275) (lf 16107044965))) (node (node (lf 112710479093899) (lf 7449485327) (lf 1810645) (lf 3326245)) (node (lf 954862087250813074) (lf 531454995955236886) (lf 6510338127) (lf 100066027552796)) (node (lf 121506572230805) (lf 70372502667296) (lf 129758144315562) (lf 123157785346106)) (node (lf 1417385) (lf 1695823) (lf 16980549813) (lf 1417385))) (node (node (lf 87420906365063) (lf 97318323159184) (lf 15101255893) (lf 3318163)) (node (lf 100615582834835) (lf 12416639129) (lf 123709823778976) (lf 113260301500446)) (node (lf 423355959239426062) (lf 113812943986823) (lf 1135039063399416012) (lf 117661569302606)) (node (lf 1035927981061849222) (lf 1712209) (lf 8389615723) (lf 1035927981061849222))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 62127843434513) (lf 8255332411)) (node (lf 711647915559436422) (lf 32439284441139) (lf 15101255833) (lf 3342701)) (node (lf 100615582834823) (lf 33539064422427) (lf 133606435250403) (lf 126454441230366)) (node (lf 720663361889681550) (lf 127007486173319) (lf 7584211051) (lf 128656685744206))) (node (node (lf 11208351879) (lf 7181000715) (lf 132506252353737) (lf 1056891)) (node (lf 7674566190327676371080) (lf 8929061901273753084066) (lf 4501428942933745811482) (lf 117657408552976)) (node (lf 12416393365) (lf 68723570860061) (lf 127008828350631) (lf 15033720928)) (node (lf 53328528744465) (lf 1663051) (lf 132506990739632) (lf 16107044954))) (node (node (lf 9597722763) (lf 12685025453) (lf 117661972979858) (lf 1056865)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 123709890863261) (lf 117657945423896)) (node (lf 87421711769739) (lf 1532063) (lf 1925227) (lf 123157516910646)) (node (lf 319523) (lf 14027432139) (lf 134156727763122) (lf 133056342933606))) (node (node (lf 1171471) (lf 60476361064462) (lf 1761367) (lf 3211577)) (node (lf 30238650343447) (lf 828762948696850582) (lf 6376054863) (lf 123155772080156)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 133053390143546)) (node (lf 3691323431) (lf 4058707078566841466894) (lf 7986896951) (lf 3691323431)))) (node (node (node (lf 1335443) (lf 11879653513) (lf 123709085573325) (lf 2072701)) (node (lf 927828394254614662) (lf 63225878437907) (lf 1843413) (lf 3252619)) (node (lf 118208171532423) (lf 549471593488007194) (lf 827491) (lf 138549069316126)) (node (lf 18144022437905) (lf 1035945575462789254) (lf 7449960551) (lf 14362034262))) (node (node (lf 7305658333200028598407) (lf 129205167038635) (lf 8265082710607389065360) (lf 1007735)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 53332555817037) (lf 128652524994576)) (node (lf 17044376608779) (lf 8389107741) (lf 127008761233574) (lf 15704809578)) (node (lf 88521357631633) (lf 129206509478091) (lf 1990771) (lf 126458870415456))) (node (node (lf 13624270987) (lf 15906349229) (lf 7852433491) (lf 3293443)) (node (lf 14161436819) (lf 65424767508503) (lf 1135030266232471756) (lf 126454038577176)) (node (lf 102815008776339) (lf 4094107681) (lf 4501501008774590709802) (lf 131953610063926)) (node (lf 1368227) (lf 14832771277) (lf 13724936101521842143284) (lf 138554169589866))) (node (node (lf 2080497675) (lf 401449) (lf 531476438915366934) (lf 3293509)) (node (lf 47830836371475) (lf 3825655833) (lf 576514084926357584) (lf 133051376877596)) (node (lf 8117414157133615939724) (lf 14228750536) (lf 139104127639757) (lf 737347)) (node (lf 6912532487) (lf 114912858267791) (lf 13798700558169410289718) (lf 6912532487)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 132505178595529) (lf 139104664527069)) (node (lf 114908697059469) (lf 133602945179827) (lf 15101141145) (lf 83572547584016)) (node (lf 252219172996694036) (lf 12550824107) (lf 61029808136231) (lf 12483584058)) (node (lf 53328528793617) (lf 1646791) (lf 909415) (lf 128657222615126))) (node (node (lf 110511187435657) (lf 1053936882281627786) (lf 63228026216531) (lf 974943)) (node (lf 5570224147) (lf 12685058227) (lf 51133398229021) (lf 85772107743256)) (node (lf 32437673615379) (lf 103916399599773) (lf 132506789404841) (lf 16241680498)) (node (lf 123705863954577) (lf 128656686547147) (lf 4501537042520552914994) (lf 138553498501216))) (node (node (lf 7453250302387237781643) (lf 3288686607) (lf 14832804051) (lf 3195173)) (node (lf 117108525670547) (lf 531455546046693414) (lf 1135028616360984732) (lf 138548666662936)) (node (lf 837756402512576650) (lf 70372771168304) (lf 129207851638955) (lf 113262180548666)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 139104664576213) (lf 10773348927599370633250))) (node (node (lf 5301854223) (lf 7583703057) (lf 14430134423) (lf 3342667)) (node (lf 47832447049751) (lf 12416639157) (lf 576514084926259232) (lf 100066161770526)) (node (lf 17044242358287) (lf 98531217785703672605851654) (lf 139104396091565) (lf 16107044931)) (node (lf 127005875298439) (lf 114363102478478) (lf 1908921) (lf 127005875298439)))) (node (node (node (lf 9597689991) (lf 7181017131) (lf 132505178595473) (lf 139104597409980)) (node (lf 114909770817679) (lf 133603213631667) (lf 51133398278171) (lf 100065222246416)) (node (lf 10805780631) (lf 4094124085) (lf 4353927054535982366758) (lf 14362632278)) (node (lf 2214830097) (lf 15638077641) (lf 132507057856721) (lf 15033172058))) (node (node (lf 1812062219) (lf 7315234859) (lf 118211795902611) (lf 8658067553)) (node (lf 10403094675) (lf 16443187381) (lf 68725987057693) (lf 100065759117336)) (node (lf 50031738740763) (lf 139100905906333) (lf 16175145129) (lf 12214362166)) (node (lf 123705863905425) (lf 1679437) (lf 134706483585203) (lf 16241279077))) (node (node (lf 95118293082253) (lf 7449403407) (lf 2007253) (lf 3162407)) (node (lf 1237015) (lf 12416639155) (lf 6510338079) (lf 102265050841116)) (node (lf 103914386186381) (lf 581699) (lf 1062978719843958954) (lf 12483076154)) (node (lf 1482921) (lf 44535523139655) (lf 139104664330421) (lf 1482921))) (node (node (lf 113809185431687) (lf 131953275011240) (lf 1761493) (lf 3162467)) (node (lf 118207768879251) (lf 12416622745) (lf 1859683) (lf 117658348077086)) (node (lf 10805829783) (lf 127008023060679) (lf 1135039063399415980) (lf 13825163342)) (node (lf 1384489) (lf 53331750412365) (lf 8389615707) (lf 1384489))))) (node (node (node (node (lf 1335431) (lf 11342766217) (lf 62128917192781) (lf 8255266907)) (node (lf 927820697673220230) (lf 63225878454323) (lf 1761481) (lf 3285391)) (node (lf 100615985488019) (lf 549472143847866410) (lf 128658297348258) (lf 128653464518686)) (node (lf 1318945) (lf 127008023044231) (lf 7584211047) (lf 131955220676686))) (node (node (lf 13355835527) (lf 58827831861259) (lf 123709085524113) (lf 1056887)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 4501428942383386017818) (lf 9664413712)) (node (lf 6789122479188201341064) (lf 8389107765) (lf 127558852821190) (lf 15435874339)) (node (lf 6509830169) (lf 58829979639883) (lf 132506990543024) (lf 16241279066))) (node (node (lf 11476770955) (lf 11879686285) (lf 133055135768722) (lf 3162371)) (node (lf 14161207443) (lf 1499191) (lf 139103322218653) (lf 10201284632)) (node (lf 102815008792731) (lf 1499295) (lf 4501501009324950700106) (lf 12214640694)) (node (lf 352291) (lf 14832738507) (lf 133605831098546) (lf 138553901154406))) (node (node (lf 2080514063) (lf 60475958411278) (lf 65426781003799) (lf 3277117)) (node (lf 47830836387863) (lf 1515577) (lf 6376054815) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 1679561) (lf 139104396091627) (lf 138550948364346)) (node (lf 6912548903) (lf 4058707078016750108686) (lf 7986798679) (lf 6912548903)))) (node (node (node (lf 89070240874630) (lf 15637815465) (lf 132505178595533) (lf 4722929499901061333052)) (node (lf 1187857) (lf 92487031301390908245950482) (lf 15101239449) (lf 3342711)) (node (lf 118209782145159) (lf 12685107379) (lf 893029) (lf 12214255651)) (node (lf 2214846489) (lf 5436416071) (lf 7449960527) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 129204227498123) (lf 8855446076609772716176) (lf 1007727)) (node (lf 1204243) (lf 7852171315) (lf 68725987057755) (lf 131951059927056)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 1908841) (lf 16107044899)) (node (lf 123705863954589) (lf 113813212455051) (lf 67627683438643) (lf 128657893703776))) (node (node (lf 11476885643) (lf 15906218125) (lf 7852499029) (lf 3326211)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 1008927826794610844) (lf 128653061865496)) (node (lf 102815008776331) (lf 4094042145) (lf 130307900334283) (lf 133053121708086)) (node (lf 1400995) (lf 15906513101) (lf 16980549875) (lf 133057014022256))) (node (node (lf 43432789794827) (lf 7583703081) (lf 531476438915268630) (lf 3342661)) (node (lf 47832446984211) (lf 3825639449) (lf 436900847076114464) (lf 138548935098396)) (node (lf 8117414155484147122316) (lf 1630279) (lf 139104127639725) (lf 15033172035)) (node (lf 88859811120682653817520134) (lf 113813078204559) (lf 2007273) (lf 88859811120682653817520134)))) (node (node (node (lf 4764852231) (lf 8560118009301034123400) (lf 114912858284177) (lf 139104664395965)) (node (lf 97316511015049) (lf 102816485367955) (lf 1843353) (lf 85771570872336)) (node (lf 252219172996694024) (lf 12550824091) (lf 65427854647335) (lf 13825064995)) (node (lf 6509830175) (lf 15638012103) (lf 909391) (lf 131955757547606))) (node (node (lf 900812294115631238) (lf 1053944578863022218) (lf 63228026183699) (lf 909407)) (node (lf 3422773267) (lf 12148170901) (lf 68725718605853) (lf 86871619387416)) (node (lf 50029859659795) (lf 139100906021037) (lf 15638257865) (lf 16912449571)) (node (lf 88521223381137) (lf 113263389532298) (lf 4501537041969656250418) (lf 15435874405))) (node (node (lf 86321394720907) (lf 7449485355) (lf 16443416787) (lf 3260709)) (node (lf 99516339658901) (lf 531455546046693398) (lf 6510338139) (lf 86871887822876)) (node (lf 86322065875085) (lf 70372771168288) (lf 129758144512202) (lf 117660227125306)) (node (lf 1384611) (lf 15906480269) (lf 139104664576181) (lf 1384611))) (node (node (lf 87420906365067) (lf 132503030833297) (lf 14430036119) (lf 3277139)) (node (lf 47832446984199) (lf 101717107875993) (lf 15101305041) (lf 102265185058846)) (node (lf 423355959239458838) (lf 118211393167559) (lf 132507057627309) (lf 16241279043)) (node (lf 819747502366670982) (lf 114363102445710) (lf 16376463544) (lf 819747502366670982)))) (node (node (node (lf 11208302727) (lf 58827831877675) (lf 132506252353741) (lf 139104597278908)) (node (lf 114910844559501) (lf 133602945163411) (lf 67626072694811) (lf 102264245534736)) (node (lf 10268893321) (lf 4094124077) (lf 4353927053985891008550) (lf 737315)) (node (lf 53328528777233) (lf 1908937) (lf 132507057856689) (lf 827482))) (node (node (lf 5033287691) (lf 11879686315) (lf 133604958691475) (lf 1056893)) (node (lf 12013707411) (lf 12685058197) (lf 139103322218709) (lf 102264782405656)) (node (lf 50031738707987) (lf 851282596235411612) (lf 132506789159081) (lf 113261912113206)) (node (lf 725166411895472272) (lf 5436448843) (lf 133605898215603) (lf 16912449637))) (node (node (lf 112710479126669) (lf 26391097950222) (lf 1745045) (lf 3309867)) (node (lf 17044108140563) (lf 101717107957927) (lf 6376087639) (lf 113260167282716)) (node (lf 121506572230797) (lf 614467) (lf 129207784521898) (lf 126456320278586)) (node (lf 1482925) (lf 44535523106831) (lf 1135041812513849524) (lf 1482925))) (node (node (lf 113810124972175) (lf 131953275011216) (lf 14430150809) (lf 3260771)) (node (lf 87421443301511) (lf 12416524441) (lf 63229100089443) (lf 10603937822)) (node (lf 10805829775) (lf 127007083520135) (lf 1080994218401956012) (lf 123159127523406)) (node (lf 3825541159) (lf 53331750412361) (lf 8389615675) (lf 3825541159))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10042c484db07c1 0x161c2c487828fab 0x7140e5851a8faf 0x1f6e1cd836c8fb3) (w 0x1f761fc839307e9 0x1f7e2ca858b0f85 0xd6a3f0c06704c5 0x7ac28f47e384e2)) (q (w 0x1f9e09e81768fcb 0xfd23f4c04b0109 0x4f43ad47eb8822 0x1fbe28285268fdb) (w 0x13d23f8c48906d9 0x1d7a3f9c19709ba 0x1aaa3fac7a1027a 0x1a623fbc7c30816))) (q (q (w 0x1f6a3fcc7090816 0x1ff61fb87fb878a 0x105e208841706d9 0x9823ffc1eb04c1) (w 0x9cc1ad48018432 0x1e9425886ea9007 0x201e19086ea900b 0x202620581a509e9)) (q (w 0x202e30386090eb1 0x20362c2858d0f85 0x203e26b84d90f19 0x203c3c784df0f39) (w 0x204609e8178901f 0x1ff41fc4813832e 0x135c26e86fe8ffb 0x1e742718700902b)))) (q (q (q (w 0x88c1314817902a 0x65c0c986a89033 0x744150800e9037 0x1e341c087a0903b) (w 0x208620d83f6903f 0xa3c32986910cc1 0xc8c1aa428f83aa 0x208e13982608cc3)) (q (w 0xdb200fc01f0071 0x20961c9838b081e 0x644413c0e502f5 0x20ae15982a29053) (w 0x20b612082430c39 0x1fea417c5670b45 0x173c2e2483188a6 0x20d638e800e9067))) (q (q (w 0x1bfa41bc6450e01 0x17f43b3483989be 0x19143ad483b8eb2 0x20fe31f87b4907b) (w 0x3a420c6450f39 0x5240a587218e42 0x1ce400748438eb2 0x1c96392800e908b)) (q (w 0x51438ac715001d 0xe041f848478286 0x130c20684fa9093 0x212e24a848f06da) (w 0x213626184bf06d9 0x1e323f8c47f0fe1 0x1df2427c4e109ca 0x1dfa428c7210102))))) (q (q (q (q (w 0xdb2429c7250102 0x139c3bd4855881a 0x139437e48578df6 0xc2242bc85709d2) (w 0x17ac37e48598506 0x1c44007485b8dea 0x21762f587508e23 0xd9238ec71d03c1)) (q (w 0x1ce40f0485f8cd6 0x754328865a8e73 0x196e1a2873a8ca3 0x1562430c5cf0b85) (w 0x136427948638a0a 0x219e212884c90cb 0x21a63e385310fa1 0x1e4a435c4350945))) (q (q (w 0xdb2436c7970a62 0x21be27d83f1078e 0x202c3b0860b0f45 0x21c6206886e9017) (w 0x1e3241cc8390df9 0x20e641c84e709c6 0x21ce38485850e0d 0x21d638285930df5)) (q (w 0x21de19183210ddd 0x1b9a43cc5f90c71 0x1d9243dc75f0642 0x1f3243ec6ed0642) (w 0x3a43fc6e9065a 0x13fc38347198e32 0x15dc2d148818e16 0x7e60e681f89107)))) (q (q (q (w 0x221610182090b51 0x221e2c685870f91 0x22262f385e10f31 0xe6c445c39f0b51) (w 0xe6c1e2842e911b 0x1f22447c3f707f2 0x142a448c58b0b22 0x1eba449c0510ab6)) (q (w 0x12dc3ce48958b22 0x156a44bc6e50f6a 0x160a44cc241049a 0xe141fb489b879e) (w 0x227e1968356913b 0x1f8a450c2230615 0xa2c18448a38c56 0x229e1e78580914b))) (q (q (w 0x9ea454c5a90b4a 0x228c35348ab8416 0x136c26b877d00fe 0x1d0c0f587a0915b) (w 0x22c61118266915f 0x22ce3bf84e10f39 0x194c45ac6910c8d 0x89445bc1d50002)) (q (w 0x39416c421d843a 0x22e61d08036844b 0xd6245dc3a50a8d 0x9c413148bd865a) (w 0x2460c637117f 0xe32323c6490c8e 0x158c30946498726 0x231617682d89187)))))) (q (q (q (q (q (w 0x19261fc864907e9 0xd5a463c26906b1 0x9a41ad48c98636 0x135c26d877c9197) (w 0x7ac16c48b39166 0x233e20a836c919b 0x157a284c1d30a11 0x992468c04b009a)) (q (w 0x159c2ac48d383d6 0x235e190835691ab 0x186a46cc28b05a9 0x19413148db8ace) (w 0x237e14585b691bb 0x39416b48e18f66 0x1884160861a91c7 0x239e2d0857e91cb))) (q (q (w 0x2142474c31b06b1 0xf6c041885309ae 0x135c3ad48519166 0x135c3d048538eb2) (w 0x135c3d148eb8f5a 0x176430f48ed8f5e 0x9cc13886ae91df 0x23ce1ca836c91e3)) (q (w 0xdb247ac37907ed 0xe041fc48f788a6 0x23ee02483f491f3 0xe6c47ec45b06d9) (w 0xddc1f848ff879a 0x240e240836c9203 0xdb21c5c3950715 0x11ec481490588ba)))) (q (q (q (w 0x241e1c184789207 0xdb2484c1af09f5 0x11541b6490b8926 0xa040ed827e921b) (w 0xa06035826284ff 0x151a487c2b30601 0x104c42a491189fa 0x244e31b88188827)) (q (w 0x19aa35dc6bb001d 0x19ae1b28001116a 0xa161428289116d 0xdb20ebc1d7001d) (w 0x137c3bd4289884a 0x13ea427c84f0efa 0x117430d48b58736 0x1d5c26f8758922b))) (q (q (w 0x2466315835a922f 0x246e3c984df0f41 0x247636284df0d8d 0x1e9248fc4b70c25) (w 0xe22490c79709be 0xdac2694923872a 0x102c27a44d189a2 0x249623085c089a7)) (q (w 0xd5a493c32106b1 0x189427849298c4a 0xe5423c492b8c62 0x24be033869c925b) (w 0x24c627380e702ed 0x24ce32284830f61 0x24d626b863d0c71 0x186a49bc5050b81))))) (q (q (q (q (w 0x18fc44f4939849a 0x24ee1e98580913f 0x17ec2c285630a8d 0x841cc8038927b) (w 0x24fe29885a88733 0x12924a0c62709e1 0x123c1b64943827a 0x12344854945892a)) (q (w 0xa2620f82889217 0x181c1d381310949 0x168c124893a928f 0xe9c2a649498b52) (w 0x16942bb836c9297 0x1a40bc494d911a 0x25460978176929f 0x2b4054801d0071))) (q (q (w 0x254e1c08478803b 0x19d247dc05111f5 0x41d4864f0cd2 0xeb42b685568753) (w 0x255603f83f68ceb 0x5ea4abc0e908dd 0x3d40bb495980d2 0x257629a852892b7)) (q (w 0xffc27a495f83e2 0x258e25784f092c3 0x13c24b2c4a909e1 0x19bc1b24967897a) (w 0x25a62ff86388cdf 0x7842c181f312b9 0x25ae0d3835692bb 0x18e24b6c3fb09e5)))) (q (q (q (w 0x8c440e496f8bfa 0xc94099830892e3 0x25d60d384f092e7 0x25de1fa802707e1) (w 0xe324bcc63b0c71 0x18e24bdc3f112ee 0x1004276497d8bd2 0x260609e84a292ff)) (q (w 0x170a4c1c37108d5 0x7c4294498585ba 0xa542e149878a72 0x114c22249898ba6) (w 0x14a401583889317 0x14b24c7c527131b 0x69c27a4991870a 0x26562e7861a9327))) (q (q (w 0x25ea4cbc4a909d9 0xdb42098999875a 0x267610485429337 0x267e2e982950b89) (w 0xd924d0c2fb0935 0x1a41f143658cda 0x268e25784f28cdb 0x250a4d2c0f505ad)) (q (w 0x4cc25249438c16 0x14c1db49a78c16 0x186a4d4c5590aae 0x26b62ea89ab897e) (w 0x186a4d7c45b09f5 0x90411949b1909a 0x17bc4c749b38626 0x14c42d149b58906))))))) (q (q (q (q (q (q (w 0x26e6176835a936f 0x141a00fc207003d 0x744154450783a6 0x7de0e681f68553) (w 0x142a0fdc1cd03f5 0x744153450b83a6 0x8ce0e78232854f 0xa9211ac1cf0469)) (q (w 0x74415142a583a2 0x8de0e782368547 0x205a415c1d11055 0x190c499485190a2) (w 0x26ce0e889b29267 0xeaa3f9c6450fe5 0x71c11443ab86be 0x173628885cc8453))) (q (q (w 0x1592148c1c90521 0xd8421c450f8a1e 0x7be0e281ee8873 0x140a1bac35d06e9) (w 0x72c28045038396 0x159626e88288a03 0x20223f3c4e30fcd 0x190426948098c82)) (q (w 0x20a626c894089a7 0xa3a409c4dd1025 0x17f449a428f8392 0xea61af83a8926b) (w 0x2052449c1d31125 0x71c10e4815915a 0x22b626c846e843b 0x13c24a0c5fd0941)))) (q (q (q (w 0x136c27a49bb8c8a 0x253e274894e937b 0x5da4b1c4d712c5 0x161c28c44dd89ba) (w 0x270626b84a2937f 0x21e2438c36710e1 0x17ac31c48798c7e 0x2576003895c9387)) (q (w 0x2326c64d0001 0x192c000464f8c9e 0x192e32981d48003 0x752329c65503a9) (w 0x19640ea46558cae 0x17b634785ec83ab 0x19c232bc6910cf9 0x1a4432e46598d22))) (q (q (w 0x194e34986528cbb 0x19fa000c68d0001 0x1a1c34146718d0e 0x195634386548cfb) (w 0xd92326c67b0c99 0x19a432743658cf6 0x7360e6800e8c9f 0x3a0ecc1d9001d)) (q (w 0x73c00741d383a6 0x7460e8800e839f 0x3a334c6f3001d 0x1cd4007467b8e52) (w 0x1a0e398800e8cff 0x3a343c6d9001d 0x1a6c007468d8e5a 0x1e00381e0801f))))) (q (q (q (q (w 0x782005c00b03c1 0xd8c281400d801a 0x14061b1850083c3 0x14020f0c50d03c1) (w 0xf3c47345018a1a 0x198631f86608a07 0x250a347c4e712b5 0x162c411469189c6)) (q (w 0x1a6e02788928d27 0x258a0cac195129d 0x17ac4ab46d98c7a 0x1ca61b783f08de7) (w 0x18e2396c1f50545 0x141c2e047318b1a 0x2c00381d08e6b 0x239e09e89309127))) (q (q (w 0x18e24a1c3c707e9 0x3342e149578c0e 0xf4c2d3495b888a 0x271e2b989b0938b) (w 0x198a4e4c32306b1 0x115449246638c9a 0x170c22b85c6924b 0x272e1d3893c88af)) (q (w 0xee24e6c58f12ad 0xfdc1f889cf809a 0x16a4124858093a3 0x39c4a845818b46) (w 0x187c126857e92a3 0x19424d5c9ab13a7 0xc9448f49d58656 0x247e25b8946864b)))) (q (q (q (w 0x19b2063c0c70889 0x13f42e3466d880a 0x10840dd84fa93af 0x193c33c49d9898a) (w 0x10c42e246798872 0x24424eec28313b7 0x10c44eb49118ac2 0x4c449849d78506)) (q (w 0x27860c7893093bf 0x252201bc207006d 0x231c2d449e38a62 0x3d40bd48c78a62) (w 0x279e2c4863893cb 0x169a4a0c3a71281 0x128a4f4c6130ac2 0xe341fb49eb8266))) (q (q (w 0xee44f6c04d0006 0xcb430849ef92f6 0x27ce19c861e93e3 0x157c4fac2430b05) (w 0x27e62e485b093ef 0x18e24c1c4351305 0xb9c1ad49fb8c02 0x27fe302863893fb)) (q (w 0x16c2500c18d1261 0x39c0bd4a03886a 0x274e4e9861a940b 0x12dc2514a078bb2) (w 0x180c2504a098262 0x5b405e80da9417 0x9c23c4a0d82e2 0x28461e38556941f)))))) (q (q (q (q (q (w 0x8f62a3823d0a1d 0x13b2509c1a11375 0xf7623584a107ba 0xf7250ac1e30a51) (w 0x132c1b643dd886a 0x28663108a178992 0x245250dc4fd0b6d 0x13f42d94a1d88b6)) (q (w 0x28861be8526943f 0x288e1cb83930b45 0x28962d3839d0b49 0x1702513c5050aad) (w 0x14aa514c5d50876 0x175c2e14a2b86fa 0xf2c0524a2d852a 0x28c61208232945f))) (q (q (w 0x14a2519c033042d 0x13d251ac52d072e 0xf1c4d44a378802 0xa9a51cc505144e) (w 0xe7c4174a3b856a 0x10044cb4a3d8736 0x28fe14484fa932f 0x1112520c3950fdd)) (q (w 0x1602521c3b70012 0xf8a522c3670a66 0x12441b64a47874e 0x21961fd88649493) (w 0x27d2525c2e706ad 0x27d62ab855f07a6 0x13ca463c96d118d 0xac0fb496d8802)))) (q (q (q (w 0x293e2b9861a949b 0x29362948a4d0a4d 0x29462b484230b45 0xdb2529c5690aad) (w 0x11f41b64a558a76 0x14dc2934a57890e 0x288629b8a2094b3 0x296e2938395131d)) (q (w 0x1372524c4991491 0x15a42d14a5d81ce 0x15bc44c862094bf 0x176c17a85f694c3) (w 0x176c199861e94c7 0x299e16085de94cb 0x15bc534c33d0c41 0x29b611f827a94d7))) (q (q (w 0x26ea537c1a70db1 0x17844c14a71834e 0x297e1448a5e9307 0x231a539c2770b55) (w 0xe6c5224a758646 0x29e61d2893c94ef 0x29ee2e982990b89 0x187253ec05d0145)) (q (w 0x15cc4ca4a7f8aea 0x256c2e04a8186da 0x28862828a2092b7 0x11ac25083a50e51) (w 0x2a0e10785428e53 0x11aa542c56906d9 0xe544bd4a87886a 0x23fc30d4a8987e2))))) (q (q (q (q (w 0x2a361d6836c9517 0x8ca547c4990922 0xabc2e64a918486 0xdb2157c5b10b6e) (w 0x281c1b64a938bb2 0x1cc63008730940f 0xdd2162c0d30589 0xdd6236846b0036)) (q (w 0xfd2394c4350e51 0xecc2af804b8096 0x294e1d68a52952b 0xa3a54bc369099d) (w 0x10fc1b6428f855a 0x2a6e01281f69533 0xfc254ec3c711f9 0xecc1fa4a9f872e))) (q (q (w 0x2a8e2e885c09543 0xeb43f54aa58876 0x2a9e1e485a28fd7 0x2aa620785311092) (w 0x2a22555c3ad07e1 0x103c4674a8f951e 0x2ab629d8580919f 0x2402557c36d082a)) (q (w 0xd9c4cc4901882a 0x2ac6283895a9333 0x159c51e8a1d06d9 0x2ad610585a89567) (w 0xe0442489cf07ed 0x2ade15a82a2939f 0x2892553caa70b01 0xf1c4864ab98ace)))) (q (q (q (w 0x26460fa8990921b 0x2aee0fa83850a55 0x14aa55ec453088d 0xde452c4abf8406) (w 0x2b0610181f694b3 0x17da561c3cf06d9 0x11b2562c53905f2 0x50c0c24ac7886a)) (q (w 0x178c0738ac69593 0xe5451e89d09597 0xf4c30e4a3d86ce 0x2b3e22e85f6959b) (w 0x2132568c48d0511 0x2b5627d8ad38926 0x282a56bc5ef0c35 0xf4c2d14a0b886a))) (q (q (w 0x26dc5444ad986da 0x2b5c2d14adb87a6 0x10344854ad78ae6 0x1a26326868895bb) (w 0x17dc2efc45d0bbd 0x2b8627e851a95bf 0x1c42571c6070e95 0x12c42794ae58286)) (q (w 0x2ba6282855e95cf 0x2bae1fc84110771 0x241c1c184530ff9 0x2b960a28ae495db) (w 0xd62461c5fb1185 0x9b43254aef84e6 0x4ec3264af184d6 0x13041b64af3826e)))))))) (q (q (q (q (q (q (q (w 0x12c45094af5898a 0x9ac13681d495ef 0x27fe2f089fe95f3 0x2bee006800b0e21) (w 0x1d3257ec5910e95 0x945604aff8b16 0x2c042d48afe9603 0xe6c1fb87490a56)) (q (w 0xe541cf85970e7e 0x16543a44b038b2a 0x2bee0038afa960b 0x17bc2848a1111b5) (w 0x20bc2b38ab30a62 0x168c2988b049423 0xf74394873e960f 0x295c3a28741095e))) (q (q (w 0x1d4458385691216 0x18cc31786291422 0xf763a78afd0c6e 0x1d0a394c5970e7d) (w 0x114c2e043dd87ba 0x294c3944a1188ba 0x2c142828a1106da 0x2bfc57e8b0307ba)) (q (w 0x2c1613889c887bb 0x1cec3a88b078352 0xdb422e834511b6 0x107420787450d3a) (w 0x23fc58186290832 0x2bfc2cb873f07ba 0x2c262828a109607 0x1fca57fc41915fd)))) (q (q (q (w 0x2bfc3a28b0b87f6 0x165c39f8b030dea 0x187a1eecafd07ba 0xfc1d44afd856a) (w 0xea619d861e807f 0x297e2468a5f1215 0x31a57fc5690b4d 0x106c27d40c788a6)) (q (w 0x2c364ec89449607 0xe62587c14902d5 0x2c4605280a9041a 0x5c2587c0d3161d) (w 0x7205ec16d017a 0x7605682150746 0x2c4e12282490c41 0x27de513850513ed))) (q (q (w 0x170a58ac39f06d9 0x169a58bc2990ba6 0x178c5634b19848a 0x5ac1258060958f) (w 0xe9c252406182d2 0x4c427181789637 0x2c7e1bc836c963b 0x2c86176848b0d91)) (q (w 0x1522591c39b1585 0x1f41fb4b258446 0x13f42a64b278706 0x2cae47f88fa9653) (w 0xa9a596c41507e1 0x88c2a64b2f8572 0x2cce31b82649663 0x228a4fcc9f90c35))))) (q (q (q (q (w 0xf142164b3585da 0x2ce61768356966f 0xa8a59dc10d0e49 0x2cf62e385c10572) (w 0x2ce2418c83107ed 0xe2c23c4b398642 0x8ee11d88b6967f 0x23125a0c62b1371)) (q (w 0x8240fb4b438c6a 0x1a9a5a2c5270a5a 0x9cc13887a5083a 0x1b1c0d389b8968f) (w 0xfdc1e28b470fe2 0x122c3634b4987f2 0x1a9c0d488a305da 0x1d0c3158b4900fe))) (q (q (w 0xf2c58848a3868e 0x9c45a386a707ea 0xbb440a8a5706b6 0x18ac24586c7034e) (w 0x205c45183470e86 0x20563ce880f1166 0x249a451c1a70d8d 0x1945994b49833a)) (q (w 0x22cc03f86a904e2 0x2cce40a84d7102e 0x13f4218844111c1 0x1eb41c08b4512a6) (w 0x18c431a8b3303d6 0x1d6c1a387451166 0x1440a84d7068a 0x238640788170212)))) (q (q (q (w 0xd52590cb210e89 0x18a599c3210c56 0xfd405483c9049e 0x1ec4354841d0b4e) (w 0x2ccc134827304e2 0x6140a186e51642 0x22cc004810911c2 0xd143ad8347101e)) (q (w 0x238640a84d7102e 0x107459388fb0e49 0x9cc13887b10d52 0x2d2e22989069667) (w 0x122c48c81990d91 0x2ccc0a286e51642 0x22cc4708851030a 0x135c40b8347101e))) (q (q (w 0x22cc5768725102a 0x214440a84d7101e 0x2334475491991c2 0x37445986350702) (w 0x246408186c905da 0x205c1a38745101e 0x1aa2599c81509ae 0x18d416c4b4d883a)) (q (w 0x1eb45948b44969f 0x1ebc1118b4f03d6 0x2ccc1fc83a50766 0x40c39286c905da) (w 0x214448c80dd021a 0xd143a2875b11c2 0x203c40a84d7068e 0x205c31886371166)))))) (q (q (q (q (q (w 0x20561d2854c8c63 0x155a428c0831139 0x14aa470c55f1522 0x122c3614919873e) (w 0x2ca61c0852c9523 0xfdc1fc83c51491 0x2d3e1c08b449667 0x22da5a8c7ff0e89)) (q (w 0x133a0f3c1ed03ce 0x7b630f861d07a6 0x10ba45bc2731371 0x135c3a14b53879a) (w 0x205c1a38b558e8a 0x1b2426b86c696af 0x61c31588b696b3 0x122c5ac4b5b8c62))) (q (q (w 0x254a5abcb5716b6 0x20c61c088f91062 0x2d6622984730ff9 0x2d6e3d884d70f49) (w 0x169c111826904c1 0xfd41d683c911da 0x2d6c31b836d104a 0xd144298aed16ae)) (q (w 0x2d5441888eb03d6 0x2d644968479068e 0x18c40be847d102e 0x299a0bec8b3102e) (w 0x88c18346378c2e 0x11e4013838a904b 0x94013852c8717 0x214e1398262804f)))) (q (q (q (w 0xdb2459c3ef11c1 0x5fc0be48eb911a 0x1b820bec631102e 0x5f44074631924e) (w 0x203e0f1826082fb 0x14a240bc1eb0f59 0x81456748ed8a62 0x2472493c529149a)) (q (w 0x6d40d986a7166a 0x20e40be8a67830e 0x68c5a04b3589be 0x3e407f87209683) (w 0x104c26284fa96ab 0x5f45abc48f128a 0x1b8c0ce88bc96b3 0x1b1c42587a916b2))) (q (q (w 0x213c0be862b1682 0x251245ecb3509be 0x106c03f84fb1286 0x3a45a1494382fa) (w 0x22f43538943123a 0x2cd426f884f1072 0xfdc10a8398917b 0x1fc4a185a90156)) (q (w 0x9cc5a386a71242 0x20e445e826904e2 0x22f659a84df109e 0x22da4a1c06504c9) (w 0x1b8c5ac891d0346 0x9d4427862b1692 0x24843538345122e 0x20e40be84190836))))) (q (q (q (q (w 0x13ea315c84f09be 0xfdc1bc891d953a 0x1e8a59ac17d07ea 0x230448982190ab6) (w 0x9d40328345122e 0x20e4427807f0d4e 0xfbc1e989b71242 0x246c59a886f06da)) (q (w 0x137c42788bd03d6 0x18ac0be84fb08b6 0x18ae1bc891884eb 0x7ac48d81e304ea) (w 0x5f4533884f117a 0xd6213ac4df1072 0xd1c3a1484f84e2 0x9d626f883904ea))) (q (q (w 0x2a12437c3791099 0xe541c648bd911a 0x230629d85a2871b 0x244e2e78a5712b5) (w 0x245e4158b150bed 0xad42ae83130545 0x15b430d861d078e 0x157450889128abb)) (q (w 0x173c2e185c1019a 0x82c2d485828abb 0xe7c2fb830103b6 0x157c524836d0ff6) (w 0x245c18a8b170ab2 0x170c2e080cd0aba 0xf242af49139422 0x18ec4b449178ab2)))) (q (q (q (w 0x2d1423983889237 0x8ca490c003152a 0x33418a82a303be 0xf3c2b485431242) (w 0xc5415181dd06ce 0x8ca490c0cd122e 0x17dc49085570762 0xc54151882b03be)) (q (w 0x17040668913122e 0x1d434c43b18b86 0x19c351491380d6 0x215a490c9130df6) (w 0x28da42bc17d0906 0x1d40bd4a378c82 0x1d1258ac0e514cf 0xcb45774817902e))) (q (q (w 0x2d061398264966b 0x2d0e07a85eb08d9 0x1d5437d812f0dbd 0x1c2409786ea968f) (w 0x15ac2ac4b498ec6 0x1d0c2f5878c96b3 0x2d7632187d096b7 0x155c2c1836b12b5)) (q (w 0x1c33f4b5f80a6 0x1c38a4b618016 0x19a25b1c00d0016 0x2d9600680070016) (w 0xb25b3c40309e5 0x28d41c44b69870a 0x2db6282852c96d7 0x15625b7c5050a51))))))) (q (q (q (q (q (q (w 0x102c3c34b718ade 0x12c437744038806 0xa242d44b73895e 0x1d6c25886dc96eb) (w 0x2de62b385a496ef 0x131427d83d102e1 0x2df62208b3e96f7 0x2dcc37184bd0f51)) (q (w 0x2dfe2e7861c96e7 0x28c05583d100c5 0x2e061e9857e80c7 0x276a4d1c40b1345) (w 0xda426a49db8b92 0x2dcc44b44d586ce 0x135626a88b4912f 0x187a5b9c4fd0a91))) (q (q (w 0xdb25c0c61d1702 0x133a210c421084e 0x118450b83cd109a 0x17dc1cf899c884f) (w 0x2e0e1b5842c933b 0x2e1603c807d0cd1 0x2e1e38685fd0dfd 0xe4c4424b89909a)) (q (w 0x14fe29f85290a4e 0x2e2e13b827916c9 0x1bfa5c6c5bb0a11 0x29125c7c70b0c06) (w 0x2d925c8c3690512 0x168c2d485750406 0x2e5622b836c9727 0x109e30e84270c41)))) (q (q (q (w 0x13ca5cbc5310b49 0x5f41fd81a90c8a 0x10a434c84250e02 0x2e662ba86210952) (w 0x15d45cc82451449 0x2e6e2708a469733 0x2e6442689150511 0x191427a49158aea)) (q (w 0x24540be8701173b 0x1b5c34c819d07f6 0x15d45cc8427067a 0x1c040d08b9c922b) (w 0x1b5c48a842b02fa 0xfec5cc8427067a 0x182c4f549158aea 0x176c199861c93d7))) (q (q (w 0x2e7e32286389733 0x2e86275817d14e1 0x29245d1ca710d6d 0x2e9625484eb02fa) (w 0xf4c5d28ad30e01 0x16aa532ca651732 0xbfc5d14ba58416 0x2b4c380817d0952)) (q (w 0x17dc30a85a29747 0x185629e88ff1746 0x1adc4b5c64512d5 0x187c17382ff0636) (w 0x1c125d1c53d0bee 0x11bc28a81e30a52 0xbb4074863905b2 0x292430086fd0d6e))))) (q (q (q (q (w 0x15cc383850b14ae 0x1c2c275817d0ace 0x169228ac6f50c8a 0x1b5c0d0835904d2) (w 0x1454310831b0672 0x173c29e83430c8a 0x1bd228ac6151746 0x1c2c28a85e50686)) (q (w 0x145630a8ba30b9e 0x1c04485841f15ad 0x29945b286150a2a 0x29962b3861c8a2b) (w 0x16da4e3c9c71215 0x179c5cf4ba3886a 0x186c2b98a570dfa 0x14ec4e3870102fa))) (q (q (w 0x236c383858d0c12 0x2e9e29887050bde 0x285c37f8af70dad 0x271c0be8701174e) (w 0x145437b853b0bde 0x242c5d08700938f 0xbf435b84a90ae6 0x23fc2d185db0bee)) (q (w 0x2e9c30a8b64974f 0x19144dc4615938e 0x17dc173896a974f 0x292448586b70e02) (w 0x187c30d831b0ae6 0x2ea6490826292d7 0x1c142c688811649 0x168c5c985290ac2)))) (q (q (q (w 0x18244b585cf0a16 0x220637b882f0e0e 0x215c38081a91739 0xfec50e88cf0512) (w 0x22045c585a10d32 0x1c04322899290af 0x292448586b702fa 0xfec42b85a50ae6)) (q (w 0x18544e385151102 0x187c15d85f68a2b 0x271c30a85150bb6 0x1856214836c8a2b) (w 0x33442bca571315 0x22062a783c90b86 0x25ae28289850761 0x218c51380531365))) (q (q (w 0x264e25786fe930b 0x23824e3c39f1481 0x2d940f882a30012 0x17042e385d312e2) (w 0x2d7c3344a418a0a 0x11aa2dec0cd0b7a 0x7c437a85eb04ea 0x16f42e185d316ca)) (q (w 0x141448b8a410862 0x289c2b685710dfa 0x2d7e584836d075a 0x16f62e085bd0b85) (w 0x16f42f78b5f0a51 0x294c1d68a270ada 0xdbc2828b0906da 0x16f61bc83850702)))))) (q (q (q (q (q (w 0x289c33483ad1531 0xe142de8243045e 0x10fc33445bd86f2 0x157c48b83b306da) (w 0xde41c285050b7a 0x2d9429c85288b7b 0xeb451385711482 0x17442e9836d122e)) (q (w 0xe1428285bd0b82 0xc6c0b7457186f2 0x9340b786d68b7b 0x15842c18325049e) (w 0x8ca192c70d0bfa 0x142224a4180a6 0x11043344a998712 0x16a43844b5f870e))) (q (q (w 0x1a6448983e5080a 0x2a625c9c597014e 0x17442b88b5f072a 0xac4b88232973b) (w 0x14145b285390a52 0xac14f86689757 0x76c2f78529149a 0x17441b689171756)) (q (w 0xe5428285c70ba6 0xa541d84b9d973a 0x2c2454c4bab8b86 0x19a41bf85050b82) (w 0x17042e18b5f019a 0xdfe2b88505173a 0x2d942b7882d10c5 0x15742e18295130e)))) (q (q (q (w 0x17025afc5050b9e 0x8bc2ac855f1102 0x23ca440c50506fe 0x8bc48b88810ba2) (w 0xdfc14a898716ca 0x245c47948818a0a 0x17442e982a312e2 0xdfc00480030a0a)) (q (w 0x141444083b11102 0x80c1038b929103 0x90c0238b651136 0xdf452140478df6) (w 0x15c42af891706da 0x141444084570b8e 0xd9c4da817c840f 0x15c41b789f7008e))) (q (q (w 0x14a40298a2711a2 0x81c1178b650a72 0x170c2e98b5f06fe 0x80c45e85051102) (w 0x289c5b285390a52 0x174c1038053045e 0xdfc44085c308ae 0x14cc1b640478a0a)) (q (w 0x26245b242078ad2 0x824001822f168a 0x11c3f785050a5a 0x77c58b823286ff) (w 0x19a22b8c50506fe 0x2206066872d8e5a 0xdfc44085ef0b85 0x8242b88b65045a))))) (q (q (q (q (w 0x11c3f785050a5a 0x1414f8b449103 0x171a396c52d0e5a 0x2d94116872d1102) (w 0x14b4104837f0ae2 0xdfe02387ef0a0a 0x14dc1b685d10761 0xdfc48b80470fde)) (q (w 0x14419245718a0a 0x15c414e86f70e5a 0x115c2e084590dfe 0x14dc1b685d1124a) (w 0x1c242c1863b03be 0x245c2ac80470fde 0x1c34282837f0abe 0x2c24103432596be))) (q (q (w 0x156402387ef064a 0xdb2023c50506fe 0x1440aa42078a6e 0xc96322883e80a3) (w 0xdfe50b833d0c45 0x27aa2b8c1a7174d 0xe9c3e6472d8962 0x22061b38944907f)) (q (w 0x226e20c842b1241 0x1c14468c0470e15 0x290e31e8b06936b 0x22a42fb845d1179) (w 0xd9c1dc87dc917b 0x2d7e29e88a8960f 0x206c34c81a90e01 0xea62eb83a89037)))) (q (q (q (w 0xfd256dca9d15b5 0x15b43104b658796 0x1d34200873e9727 0x2e9e1e7855a973b) (w 0xdb25d6c0750e7d 0x164440c45dd8bba 0x187c1e789049033 0x24161cd88ff084e)) (q (w 0x2ebe07c80ff0e21 0x126a5d8c1b509f5 0x9d25d9c36706d6 0x924281427588ca) (w 0x31e23a80c68a07 0x2e1231bc4610c6d 0x4045d74b8580fe 0x2ebe31f89c88203))) (q (q (w 0x224a587c331161d 0x10544604893801a 0x230e31d88c29183 0x2b1a5a1c4e71685) (w 0x13844a34bb589be 0x28262718a08928f 0x247a4b9c5fd12e5 0x138c408491f89c2)) (q (w 0x260e27089829023 0x277a543c5e3150d 0xe6c51e49df8312 0x279627389e4947b) (w 0x25b251bc4db146d 0x1824592496d8c82 0x21c61b58870964b 0x2d7a26cc4d90de5))))))))) (q (q (q (q (q (q (q (q (w 0x19044f346f383b6 0x19b6274866c93cf 0x129a5afc63f0c21 0x135c2794bb789be) (w 0x138e2718aca9773 0x28120f3c1c503cd 0x16144bc44e789ce 0x281626b84f092f3)) (q (w 0x22604480030115 0x2a1a045c5fd1411 0x136c4b64a0989be 0x2a1e2c88b2492db) (w 0x2c12565c4d715ed 0x190c45b4af78c7e 0x2c162c58852916f 0x279a592c58f1295))) (q (q (w 0x13844e649e789b6 0x19b62c4866c939b 0x25e24e4c6451391 0x178439849798bf6) (w 0x137e26f8a0a8e63 0x29d2505c6431005 0x19144634a758c8a 0x27ee2f189fa918f)) (q (w 0x283a2bfc2430afd 0x179c3af4a0f8046 0x1fbc282898c9777 0x2ef61e283b6931b) (w 0x2efe3c583710f8d 0x155a4dec4011379 0x8ca520c5591482 0x218c5138053047e)))) (q (q (q (w 0xb0616085f69783 0x2f0e35484050efd 0x160a5e2c435176d 0x14b25e3c559122e) (w 0xecc3244b6b96d6 0x2ed43c746498006 0x16025e4c7b30f3a 0xe25e5c5a307ae)) (q (w 0x131448143a38746 0x2c00681d2979b 0x340e64bcf800e 0x1ac4202878897a3) (w 0x195632a866697a7 0x2a7a333c0e91769 0x230a1cec543073a 0x38c3274a9f895e))) (q (q (w 0x2f5e19688c297ab 0x4425ecc31b1185 0x18425edc483092e 0x1c12251c4a313b6) (w 0x11c38345878b0e 0x17ec5eec70b13b7 0xbe45e74bdf8bf2 0x249c4794be185ea)) (q (w 0x120442649278a62 0x2c00686ba8903 0x11a40bd46bb800e 0x24e649c861e88d3) (w 0x3400580070d19 0x3400381ce97c7 0x2c003871897cb 0x7ac39f4be7801a))))) (q (q (q (q (w 0x16443e04be98f06 0x4bc3714beb8b2a 0x2fbe0bc881117db 0x9925f8c5311499) (w 0x173c2fb4bf380ce 0x88c2c8854a97eb 0xe9c3ce454b8c12 0x18241854bf78efe)) (q (w 0x229630288a497f3 0x1d825f6c13d17d9 0x1f125fdc6050c02 0x3943624bfd8bd2) (w 0x17a428e4bff81ea 0x179416b451d83d6 0x88c3a54c018516 0x1c3924c038e76))) (q (q (w 0x1a52602c00b001a 0x23620cfc19f0336 0x4f436b4c078bca 0x39c3ab4c098266) (w 0x1d02605c6bf0dee 0x30365ff86bd01ce 0x291e3a58a470e7d 0x2c00680070cf5)) (q (w 0x2d860068b60981f 0x304636e80671639 0x1c2c609c0671031 0x16a260ac7cb0d62) (w 0x13a41f34c17883a 0x2dc61168b709833 0x306e176818f06ad 0xc9260ec3d70b05)))) (q (q (q (w 0x1d43bf4c1f8bb6 0x165c03a82649843 0x59c02f84cc9847 0x19c0bd4c2582d6) (w 0x30a6408875a984f 0x1e62615ca5906d9 0x1f02616c5e50bd6 0x99440c874b03d6)) (q (w 0x19845ae8354985f 0x165c2c887849863 0x30d6105827c9867 0x9f261bc0090545) (w 0x30e605480a5041a 0x30ee17e82ff17cd 0x30f61b8859307c9 0x2a261fc60b0949))) (q (q (w 0x23a2620c24f0492 0x19c0bc4c438c8a 0x1944084c45827a 0x312603386fc988f) (w 0x19ba4eac32713a9 0x7ba25cc4bb0972 0x561308263002a 0x520f7c1491069)) (q (w 0xd5200ac64b0cba 0xb9c50544bb85ce 0x30b428287928cbb 0x1f444e4c4b8bd2) (w 0x313e1018a4c989b 0x17da09cc1390c8d 0x9a43304c518a62 0xc8c31f835698a7)))))) (q (q (q (q (q (w 0x25a631f896898ab 0x15a462bc3ad0ab5 0x316e257878c98b3 0x31761768a490d89) (w 0x1e3c3528b0d0dc1 0x1b140cb81930316 0x115c2224c5f831e 0x18ec4d14c618b8e)) (q (w 0xcec19e871c9347 0x319629a8b7898c7 0x1dea633c3d31491 0x19141ac4c69929e) (w 0x31b624c8a1698d7 0x13ea637c64306b5 0x11342e64c71920a 0x31ce3028308889b))) (q (q (w 0x5c263ac48d147d 0x123c2104c7788be 0x173c30f4c7989f6 0x1f745a983f498f7) (w 0x17a42ca863896a7 0x31fe1398bae98fb 0xb4613082d1060d 0x22f44a6c45d1299)) (q (w 0x1e5c4368b9718a2 0x13f45434c818f26 0x158c1d3854a9907 0x32164b4879a8a97) (w 0x14143f78a53124d 0x1a945288a48924f 0x231c0d381a90d8a 0x1e543c9886d18b6)))) (q (q (q (w 0x162c2c885950f2e 0x17a44b44a518646 0x108c4db49698f26 0x17fc3084c878ad2) (w 0x172462d83230c7e 0x32146168c4b0762 0x316e3a0879b14a2 0xb4619185ff05a1)) (q (w 0xf3c0ef8a490601 0x2e5c37988a90b52 0x9cc640879710da 0x1e5411182d104d2) (w 0x25a42898c8518b6 0x1d5c0be878f14a2 0xdb24b4c79b0e82 0x29462d3888d07a6))) (q (q (w 0x1b124d7c9af147e 0x32061768c5b892e 0x742d54c858cc2 0x242c24b83d307aa) (w 0x1a940da842b09f6 0x9a413982710f2e 0xd244b48c851913 0x25a63ab879b0e82)) (q (w 0x305a642c59f1499 0x4e2645c79710da 0x271c1b64135826a 0x32364ec890a8273) (w 0x1dec35287eb1215 0x323e032807500ce 0x13ec648c4c51215 0x1e5414188249927))))) (q (q (q (q (w 0x31f264ac55d10c2 0x1d043c7864502fa 0x325e305878c98fb 0x115a63ec75718fa) (w 0x28944678427130a 0x159c2828bc10b4e 0x165c3cb87950ef6 0x26164b4858b0b22)) (q (w 0xc2c14281410f19 0xd541358253060e 0x1d5c38d87910ed6 0x7940f4878f0c8a) (w 0x94c1aa42858e82 0x9cc5cb87969933 0x1524130856104d2 0x13f428287950446))) (q (q (w 0x15cc1b64c95992a 0x1d04625855c9937 0x325664a87929897 0x29243ca856d10c5) (w 0xc1c36288250432 0x1d0414282ed0592 0x25a43c98985192a 0x176446742858eae)) (q (w 0x159c4db8a8b0593 0x165c3cb877b10c7 0x16da4c2c7930b16 0x1a2c28085b3089a) (w 0xba432586510cae 0x326416a444d85d6 0x2094183821b089a 0xa143cc8c2d0516)))) (q (q (q (w 0x1d043ab871b0f22 0x1e3c32289690c1a 0x1136282855c850b 0x182430287950f32) (w 0x1d5c63e8793050a 0x15c4362428592d2 0x159c3cb82731492 0x1324265895b0a0e)) (q (w 0x1e3c2e78b7f18f6 0x113c4e045018a26 0x2d42da85cd0f1a 0x88418280130c9a) (w 0x194413082650d16 0xb6c175834b03aa 0x14043cc828b11b2 0x1dac2f4859503d6))) (q (q (w 0x1e3c306871b0f22 0x1b8418e831f0636 0x2a1c3ca40138642 0x13244ad84fd0a0a) (w 0x173c5bf8c7b0ac2 0x26143ca434b8f26 0x30b431c844f8b22 0x19140be80130696)) (q (w 0xc84370831b0f1e 0x1d043ab8285192e 0x2494503401392d2 0x1932142c36906d6) (w 0xa8a280c07100da 0x159c2d345b5819a 0x6d421584fa8b9b 0x195e26386208c97))))))) (q (q (q (q (q (q (w 0x2942345cc0d0df9 0xe5429548d988b6 0x2b5421586a4930b 0x1e5c1a981870346) (w 0x125c36283550c86 0x188c2ed80da86a7 0x2dec1e883cf017a 0x324c4858497091a)) (q (w 0xc8437084c7035e 0x32241a94a518636 0x1d5c1a48c8114a2 0x4e00989690e82) (w 0x128a1a9c56d1215 0x25a62ff84af027a 0x1bf2528cc7f0f2d 0x14145b54b7b868e))) (q (q (w 0x4f442c896898fb 0xbe438e48598bfe 0x10744f4496985ea 0x2ebc57b82690d4a) (w 0xc8c2ff8645095e 0x1d5c3c6878f032e 0x156a4f4c6fd0f36 0x294257bc23f0492)) (q (w 0x65c3ab879b13d2 0x1e324f4c78f0dfa 0x27a43bd80751022 0x1d5c3c786fd032e) (w 0x16a42bb8a5493d3 0x108c30a4a518b4e 0x1c7252aca510c2b 0x1a94640c27904ee)))) (q (q (q (w 0x3226134826300d6 0xc2c18380b7051d 0x4c1a389e8851f 0x325602e80a893d3) (w 0x18725bdc19716f5 0x18e264bc2bd0576 0xa7c2224c999112 0x173c2e185c11422)) (q (w 0x2fd41cf8a82993b 0x31ec1cf8a169507 0x27fc3cc4c9f97ea 0x298c1cf854293ff) (w 0x328e621878e9943 0x18c2516c5051459 0x9cc6514631942e 0x15341e0850e9947))) (q (q (w 0x15846414ca5950e 0x14d40f885a50a52 0x14cc21485a8994f 0x19144748b7e8a67) (w 0x19143ab89ff0ace 0x2b9c3704ca98f26 0x14f42138c630f1a 0x17345bc8a2507f6)) (q (w 0x19142b38ca904d2 0x25a2512c7930b2a 0x29fe2e78c9f14fe 0xc6c19086e11932) (w 0x18242ca801306b2 0x32740094ae78eae 0xf04342850e98c7 0xa1c543854d0ca2))))) (q (q (q (q (w 0x318c3cc84ff104a 0x1664306871b0f22 0x1d5c11186090b2a 0xa1e573826b04da) (w 0x1a143cc84ff1949 0xc74370865114fe 0x9ac143831b0642 0x18241118ae704da)) (q (w 0x165451287950a0e 0x1d5c38d87910f26 0x166430686450026 0x8643fd855a850f) (w 0x1764467877b1912 0x159c4178b791516 0x14c45318513089e 0x1c721e0c013050e))) (q (q (w 0x9a45cb8575194e 0x14c4531875706b2 0xdfa227c7950026 0x26dc511898f0592) (w 0x261c293871d0aea 0xc84370834b0a16 0x298c1e0844f0636 0x1d5c14385130a62)) (q (w 0x4c3c7864502fa 0xa1c6518796850f 0x327c4ff43c193d2 0x25a463583210dc2) (w 0x1e3c322817d0eae 0x27fa227c7930026 0x1e4c227856f16fe 0x1e3c322817d0eae)))) (q (q (q (w 0xa1c3cb82730b16 0x14dc0f88984889f 0x18842ed86310e3a 0x18c63ab80130c3a) (w 0x29240f889850935 0x298c2fb871d0bb2 0x285c477468592d2 0x1a1429b88ef86da)) (q (w 0xc8437086310ada 0x1914009875706b2 0x9cc63546318f1e 0x15bc4b286208d0b) (w 0x5f41e0844f0c62 0x1e5c139878f0c8a 0x310a1e0c9e9050e 0xa144ad444f84e6))) (q (q (w 0x1e4c28389ff0b9e 0x2e02142c7970b16 0x261c38e86318bb6 0xc84370834b0a16) (w 0x113c14285130d0a 0x191400982870f2e 0x25a63ab817d0f1e 0x9cc2c5880f0a51)) (q (w 0x2862407c2870f2e 0x23ba407c80f0a6e 0x15e413081e3146a 0x1b841a5850b101e) (w 0x144c4b486850642 0x1e54111844f050a 0x1e5c2c582730782 0x19140be8757050e)))))) (q (q (q (q (q (w 0x4c5bd89e90f1e 0x12a44b642858f1e 0xd2e1a38838850f 0x1d440843c18026) (w 0x1a162988a5e889f 0x203e20d81bb1925 0x311403a86a50ef6 0x19e2477c13d02f2)) (q (w 0x322c35240b5816a 0x323c408467984e6 0x4c3ab83470dfa 0x2fe419086e092d3) (w 0xd1c37e813d11de 0x1e543ab80130446 0xa16142878d12d2 0xa123abc3470025))) (q (q (w 0x22ec54442858782 0x22ee0de8c788783 0xa1462f87570df9 0x13041448c92850b) (w 0x22f645e85a48eaf 0x203640688870f81 0x221e2fd85fd0f45 0xa42477c5f90f4d)) (q (w 0xcd457d42918cc6 0x1b643a146638662 0x261629a8c1692d3 0x128a4f4c59113f5) (w 0xd8423844a38bfa 0x2dc14849fb86ba 0x11c2c340b78392 0xcba148c8730e12)))) (q (q (q (w 0x10d45a1432f8caa 0x12bc2fe86108b0f 0x195628289168c23 0x1f92439c5fd11dd) (w 0x17ac4d247e586e2 0x9341228b9691df 0x27fe03a89e4934b 0x1e1a50cc5970efd)) (q (w 0x1aba512c58f0b0a 0x100e20186a30802 0x21cc3d486030fa5 0x165c2ca878290e7) (w 0x17ac2f3874894ff 0x2dee176892895cf 0x17dc22d839f0935 0x14f413c85a89887))) (q (q (w 0x28dc3a64c45883a 0x2eb437a4c638e7e 0x303407486b6975b 0x25a43a84c6b88ca) (w 0x32261168b5898f3 0x249a647c6d90d8d 0x2c5f249278a62 0x32662e7895a97cb)) (q (w 0x1f2a62bc56d18ad 0x155a64ec6030c0e 0xccc6024ca3951a 0x16544694ca5866e) (w 0x9dc13c889291a7 0x32a62588a04994f 0x13c40bb849d08d9 0x32ae30387ae893b))))) (q (q (q (q (w 0x1d32656c2730f61 0x181c3c24caf93ca 0x9c41404cb18efa 0x165c2c587868503) (w 0x32d64e687069967 0x1a9a5dcc4af1771 0x1c3265bc6b3095e 0x4c43d249939326)) (q (w 0x191c3404cb98dd6 0x32ee2fc87988d03 0x1d4265ec6450f1d 0x1c1265fc69d1486) (w 0x17fc3d44cc197ba 0x331603388109987 0x2ebc18582551021 0x182c09e8323198f))) (q (q (w 0x332e5d7878a9993 0x333636f8acb0ef9 0x1d6c3bf844f0f39 0x1e3407a8742999f) (w 0x334e0ff826099a3 0x129264ac2771929 0x129625684f3077e 0x1e9a66ac4b10dd9)) (q (w 0x327664e87a30c02 0x41403e81f516d1 0x52c0f74b69805e 0x335e02e816c83df) (w 0x55266cc2b91125 0x224266dc003000a 0x325266ec7df0a0a 0x1b643a84cdf883a)))) (q (q (q (w 0x338e02f816899c3 0x49a66bc33d19ad 0x9c46094ce581ae 0x35c19d816a99cf) (w 0x1a7c608875899d3 0x330e3058cc29823 0x308a675c2cb1845 0x14d42d44ced83d6)) (q (w 0x261613c898499df 0x2bba678ccc90f39 0x6a434b4cf38c86 0x17944da4cf58342) (w 0x181c3e649b58bd2 0x1e92443c8870f52 0x1f9267bc7c90c0e 0x17f43d247e58bd6))) (q (q (w 0x158c3c34cf98fa2 0x23fc0b44cfb8f0a 0x33fe198871c99fb 0x1d0242ec85d0f35) (w 0x2b9e57387930bd2 0x340617f85390bed 0x340e19e833b16c5 0x22243c985e30f89)) (q (w 0x34162b489b69113 0x2c003800d0d05 0x34260d086de9a0f 0x22a25d1c28b1745) (w 0x1e8a685c5a5049a 0x5a2686c7cd095e 0x1932687c3410496 0x328a09fc13f0282)))))))) (q (q (q (q (q (q (q (w 0x17da0a0c36d0ada 0x15cc4db4d118ba6 0x29244678d049a27 0x8fc5f24d058922) (w 0x1bd268bc20f1a2b 0x1d2268cc70b0bca 0x1d3a68dc5e50bc2 0x1f2a5fecd1b17fa)) (q (w 0x34765fd87650c12 0x347e3cc86010f29 0x3182336c3a70cd9 0x1bda690c893001a) (w 0x3182691c7070c12 0x17fc3b04d259126 0x18242fd87669a4f 0x1cec304874a9a53))) (q (q (w 0x1d8c11187c89a57 0x1c1c2fd870c9a5b 0x1d5403a86f69a5f 0x34ce2f087c09a63) (w 0x1bd241dccc31075 0x2c743ac49b5936a 0x182c37f4b1d8dba 0x17fc3e94cc38dee)) (q (w 0x17e43b24d358c0a 0x1a9a69acd350ece 0x17f43d04d378bfa 0x34de69b86b29a73) (w 0x1b4269dcc430c3d 0x182c3b24d3d834e 0x18143d34d3f8c06 0x1ada69fcd3f0eb2)))) (q (q (q (w 0x1afa6a0c197034e 0x1b326a1c6c70c16 0x1b4a6a2c6bd0bd2 0x1cea6a3c6c70c06) (w 0x12726a4c7430c16 0x2f3c692449d81ce 0x1c3904d25801a 0x1d8a6a5c00d0016)) (q (w 0x1d42734d4d8fce 0x2c6e3038b1a9a9f 0x67c35a81a50d2d 0x2ba41218a26833f) (w 0x1b0c5a38930834b 0x1e342f387a0968f 0x1e2c67d86129aa3 0x5b423180da99f7))) (q (q (w 0x34a46934d5382ce 0x355603384e69a4f 0x355e3aa87e70ef9 0x126a6acc89310c1) (w 0x15065fa8a110a82 0x1e926abca671aad 0x159c5204d4d9a9a 0x34a469387cc9ab7)) (q (w 0x34a6257896c9a4f 0x35763b3813d0f51 0x1a7a6afc3c90b4d 0x5dc03386a7027a) (w 0x43c0e94d6182f6 0x88c3e64d638216 0x17843e14d658ece 0x1e0c2f087889acf))))) (q (q (q (q (w 0x2c0038bd09ad3 0x1d54305877c97a3 0x26762e7899c9ad7 0x1d626b6c3810ff9) (w 0x28dc37d4b7796ee 0xa423b89229adf 0x35ce01581f89ae3 0x35d60f8820f0a51)) (q (w 0x1e5a6bbc5e30df9 0x31026bcc7c30bce 0x15ee2be857b079e 0x30721d1c2150745) (w 0xb1c635457d849e 0x310619c8d02983b 0x1cb2272c4e51879 0x181c592472d89ae))) (q (q (w 0x11a631a8468964b 0x268a26dc4db12c1 0x164c3f2463589ae 0x258625f89aa8fcb) (w 0xb42412c6091049 0x165c14042d18c66 0x213e0c9884e8503 0x2e8a4d1c193184d)) (q (w 0x165c13149ab8c06 0x13a62748a669747 0x2162533c4d7158d 0x18f430844d789ae) (w 0x13862708b1a8c23 0x26aa42cc5d512c1 0x2fac61749618bd6 0x295613b8a549357)))) (q (q (q (w 0x2e0a26bc63d09ad 0x2af45074ac786d2 0x2c6e1218be4941f 0x1b222b1c5630f5d) (w 0x182c3534b8389c6 0x4cc3774c278d3e 0x30f62608c76985f 0x31ae38481890dd5)) (q (w 0x1392247c48f147d 0x27ec3b54405880a 0x340e68b6a9a07 0x1e820e6c0070016) (w 0x1e1a5b5c6e70266 0x1f5e3eb87c30b26 0x1b4438489510dd5 0x1eb42c9877e92a3))) (q (q (w 0x1e2c03484e69af7 0x1e6c38686b30daa 0x1e5c4a887629afb 0x35fe03386ac92a3) (w 0x1a7a635cc6b0da1 0x27744f546358c6a 0x1d440c49dd8612 0x36062c7878293d7)) (q (w 0x360e3af860b0f41 0x13825a3cb470df5 0x304437b4d858266 0x361e20084e49823) (w 0x2ac05380570381 0x362e0d386be9b13 0x19226c6c3470e09 0x180c3be4d8f80f2)))))) (q (q (q (q (q (w 0x1e45504d918f12 0x1c5430587209b27 0x3440db81269b2b 0xc36141830c9b2f) (w 0x17126ccc60b0f49 0x6dc0b34d9b8876 0x6840cb86d69b3b 0x36860cb86fa9b3f)) (q (w 0x49a6d1c1970e09 0x65c33448b99172 0x36666cc87629b4b 0x16da6d3c2b702dd) (w 0x12a0e4c1c90396 0x1b643b3404b80a6 0x36a61a18d3e8397 0x36ae3af85930ea9))) (q (q (w 0x2bf20fcc88503f1 0xc841854afd8572 0x36066c087c09b5b 0xfc265dccbb0f35) (w 0x164c3c24daf919e 0x1aaa6c0cd810b1a 0x7e41724cc5998a 0x32406585c683f3)) (q (w 0xfae1f583b69b63 0x36ce0d481a70d29 0x364a6dac1971985 0x6843434db7883a) (w 0x36e649284cc8d0f 0xd2e0be84830695 0x36ee2ad8af70465 0x145a58447120d)))) (q (q (q (w 0x283e0028a0e888f 0x36f61b3856d1361 0x16fc29585f505c9 0x17546cd4dbf9652) (w 0x370602683f69b37 0x370e14f84410b8d 0x20e60be84831071 0x2a826e2c22317f1)) (q (w 0x61c5d74aa18102 0x1a2e60e868a9b8f 0x106420688590825 0x21241e389ce983b) (w 0x37260258232939f 0x4a6e5c3450ecd 0xc1dc4dcd868a 0x141c42881d29b9f))) (q (q (w 0x9d42418dcc9ba3 0x5f60be88390696 0x296a13ac54f07e1 0x83c536434b8a62) (w 0x20e62d385590b46 0x14c429482030de5 0x53c34146f397e2 0x204341414d829a)) (q (w 0x374e1dc83f8829f 0x30026eac3450ec5 0xc8c4614dd781d2 0x1afc0cc86dc9bb3) (w 0x37760be86389bb7 0xed2617cc2f0f51 0x16243e443b5878e 0x88c5d14ddf944a))))) (q (q (q (q (w 0x1cec469875e9747 0x64c0c586969bc3 0x1bfc65a86fa8d2f 0x26060be8980996b) (w 0x1c026f1c5e91399 0x37963d78bf70d22 0x1eba6d0cda10efd 0xc8c67d4de7832e)) (q (w 0x37643d74de9864a 0x6a43534deb8f62 0x37be0d486ac9bdb 0x1c1a6f8c1970dfd) (w 0x278c3af4de79bce 0x2ebc3e64df38bd2 0x37de13988189beb 0x37e637f818b0dc5))) (q (q (w 0x246a6fdc18f0d69 0x69c6a2491b82fa 0x37fe0d386ce9bfb 0x2592700c17d09e1) (w 0x5f44b74e0382fa 0xd9c1b484cc92df 0x15344eb84a09c0b 0x5f41d38223104a)) (q (w 0x15366f787ae8943 0x1aa24ebc17d16cd 0x2d9e6d986c90346 0x1c1437a85e91969) (w 0x37be6f8879c9b67 0x28e428283d31b71 0x9e413b8d4a9b73 0x27161e689c49c0f)))) (q (q (q (w 0x1d0a704c3c715ee 0x5f44a04e0b8bd2 0x28946ef87849283 0x1e0c2f4873e944b) (w 0x1f042f4874a9bbf 0x383e4b687009c1b 0x38463e185e90e99 0x13ca709c5e90d39)) (q (w 0x62c6fd44f382fa 0x385619184a09bf7 0x1b422b1c5630f61 0x184c2b18a7113ce) (w 0x230c69e456382fa 0x25fc3e44e179c02 0x37a41918deb1c2e 0x12a46dc848b13c6))) (q (q (w 0x13341e683031076 0x5f4241832508b6 0x1dfc4ba86c292ff 0x385e0be83251bd3) (w 0x7270ace150f5d 0x9c42d586ad035a 0x1b3c0d38baf04d2 0x360470a83230942)) (q (w 0x1286181883b1c2e 0x26ec2d5c3471bf9 0x122c25483230ac6 0x13442508deb02fa) (w 0x13341ea83d3079a 0x25fc70b832508b6 0xc0c41d84830916 0x25d43ce44a18952))))))) (q (q (q (q (q (q (w 0xc9425484a10d8e 0x12860be848b0906 0x37942b1cd4109e1 0x1e726f2c17d0952) (w 0x12846f286c714e2 0x122c24183250952 0x5f46f444a182fa 0x8641348b5094e3)) (q (w 0x2d462ad88d9068e 0x9cc61883471641 0x35ec1918b510f62 0x1ffc35e4b518f5a) (w 0x156c1a382690432 0x279a618c6cd11b2 0x69c6188d3d0b56 0x2d4424584a91c02))) (q (q (w 0xc942458a710b2e 0x25fc25084a91076 0x13341e683d3078e 0x1286181845b0906) (w 0x2ebc13488d91959 0xf3438086c9031e 0x158c245845b099a 0x12a4192848b0942)) (q (w 0x1e92250c17d0906 0x1f822d5c77d0802 0x113c380497f8432 0x382c3d049e78f3a) (w 0x122c4ba86d494e3 0x12843da84a9064a 0x1d42250c17d0906 0x64c35149758bd2)))) (q (q (q (w 0x37fc3d74b518df6 0x35ee6c286e49863 0x1ebc3728bf7134d 0x62c38049a782fa) (w 0x5da6c2cd9f0dca 0x5f45cf417782fa 0xf4c51484ce973f 0x5da6cfca390a0a)) (q (w 0xd9c54b4de581ba 0x37a63058980952f 0x1dfa6f5c1a10dc5 0x35ee3d7879d1af6) (w 0x1ec24b5c5cf12d5 0x17a43a24c6f98de 0x382e1118b249bff 0x269a70ac0e502ed))) (q (q (w 0x91446c49a78906 0x141c43082b5067e 0x173c0f68303136e 0x133c1e983cd0942) (w 0x34f270bc48308b6 0x13c42768d090802 0x385c70cc17d0c8a 0x269e25489a70916)) (q (w 0x13c24eec13313b9 0x12a4371819b1082 0x122c36384830f3a 0x12a44dd4e1782fa) (w 0x122c36386e30336 0x5f424189a70f3a 0x269e24384a1142e 0x173c24189dd0dc9))))) (q (q (q (q (w 0x27760be860b0636 0x13c0c281871375 0x145413d823300ee 0x171421880c71302) (w 0x156c44c8bcf056a 0x20bc2e6853d0aae 0x5f430585cf0606 0x13e24589dd1c32)) (q (w 0x385a4c0c5e90db5 0xf341e983c7009e 0x173c22d81ed099e 0x120c25484a1134e) (w 0x12862508487142e 0x37ec35b81990dad 0x1d9c4e58762934f 0x98a4eec7550ec2))) (q (q (w 0x12144d34dfb91e2 0x6260c48e149c2f 0x134270ac63f0f51 0x2e441b644d18906) (w 0x1d6a5c8c4c1098a 0x275e3aa869f13ae 0x2d8a0bcc17d02f1 0x278a70cc27704f2)) (q (w 0x2e4422d84cd079a 0xd146f84b9189a2 0x17a41a3873a9c37 0x1d6c3af8d81126a) (w 0x37ce6f989349c3b 0x1d9a70ece1d0ecd 0x38644e24df39be6 0x275c6f9873b1312)))) (q (q (q (w 0xf3470e86f7032e 0x18fc24184cd0eb6 0x360425084a90ece 0x275e5c88507124a) (w 0x131457a82891559 0x1eb46f18744955b 0xd144eb4de38f5e 0x18e66ef86389be7)) (q (w 0x38760be83251b02 0x221c70e8e011bc5 0x15c43614e1d864a 0x1c0270fc77f0e7e) (w 0x33b63d6874519da 0x3872710c1c31aa5 0x24942688aad0952 0x36ca70ecb910a0e))) (q (q (w 0x36ce6d08de3032e 0x134455683251c3a 0x37cc5c88507124a 0x25f24ebc9d70686) (w 0xd0c3a14aad82fa 0x1d643d08e15155a 0x12845c88d8113ae 0x37fc3d649d7910e)) (q (w 0x2e460a481d2955b 0x1ec26f9c4010f91 0x37fe3da87af1396 0x22da590cb2118dd) (w 0x1e1c39f86c3034e 0x52c5c84c6f8efe 0xf941d38df29723 0x33ea6f9c17d07ce)))))) (q (q (q (q (q (w 0x8142954cfb864a 0x122c1a285629c3b 0x122c6378dff02fa 0x13f44ee8343064a) (w 0x12a425089d70906 0x25b42458d8a93bb 0x37fe3aa87630eb6 0x1d143808b150d91)) (q (w 0x388e2788b1582fa 0x61c0328df31629 0xc5440e8d5300aa 0x11cc2e382a1062e) (w 0x31bc1a28b4506de 0x122c58b8a250686 0x1b240c78b149be7 0x51c58ac5630e02))) (q (q (w 0x388a0a3c17d18de 0x51c6a98187068a 0x37cc002834318de 0xf5424183250952) (w 0x51e0be848b162e 0x122c19283451629 0xd0c0be888719f6 0x13346ff81470636)) (q (w 0x12a424189dd124a 0x275c1da84d10942 0x1e7470d896c828f 0x1df43ac87a50906) (w 0x275c25084a9028e 0xed620184f2828f 0x134624184a91bfd 0x18e24eec63f16b9)))) (q (q (q (w 0x18e60be89dd144a 0x378c1a28db309e1 0x12a431c817d13ba 0x120c250888709a2) (w 0x13441a189d7028e 0x1bfa268c4a113ae 0x1d0c1a288d300ea 0x1d643be82730686)) (q (w 0x13443d287a10942 0x23820a3c9d7028e 0x64c38244d189fa 0x18e60c9894e89e3) (w 0x27142ad82691001 0x1cea400c3c707a6 0x20ec6d5875f12fa 0xc940a38db90942))) (q (q (w 0x33b24a7c17d0906 0xc942458e1f0ac6 0x7ac400456382fa 0x9a41a285629003) (w 0x158e26684a9138a 0x29fc3c38be91045 0x1f0c0f5874c9047 0x208c2458b1492fb)) (q (w 0x12a41a2855b0432 0x25b2411c17d064a 0x158c41149d7834e 0x13344a783c707a6) (w 0x51c2418db908b6 0xc06381f88ac7 0x2d8c1198295133e 0x156c57b853d17c2))))) (q (q (q (q (w 0xf1c4e285a30aae 0x116c26683cd07a6 0x158c2418db90942 0x265c3b14147828e) (w 0x1d6c0a3817d0eaa 0xd0c24183250942 0x7e624081478ac6 0x1d6c36e81a112c9)) (q (w 0x295a240c83d02fa 0x7e424084cd8996 0x5e20fcc1470942 0x5f44ac448180ea) (w 0x208e0be88268ac7 0x4e2413c34503f1 0x14146cf8a290986 0x67434c494f828e))) (q (q (w 0x34243bf49598dae 0x1bac0d087b092cb 0x1d140cb86f4932f 0x255e0be8956962b) (w 0x2d7636786070d8d 0x2a0a571cae30e85 0x19b43804a838416 0x1e743d787b10d52)) (q (w 0x19140cf83b48cdb 0x14f45d28bf4876b 0x26dc28388611126 0x2b41da866c974b) (w 0x2fd461a821118de 0x1aea1dac1c10a72 0x32946838be713ae 0x2182336c3370666)))) (q (q (q (w 0x19b41da8507061e 0xf341ea8827174a 0x133c30c8333066e 0x7e4254845b03da) (w 0xed60a384830b9e 0xed2336cbcf1ab1 0x2d9c59043b58916 0x275c0cf89ba93af)) (q (w 0xd620cfc17d11e2 0x24ce478893316ce 0x67a4ebc53d0b45 0x2b4499401d803a) (w 0x2a0c00e8bf50422 0x122c41381c113ae 0xcdc1e683d5179e 0x133c18d86190666))) (q (q (w 0x12a4241845b03da 0x15744a785cf03f2 0x51c2668147076a 0x741a181f8803b) (w 0x51e34b8958803b 0x67e3c5858f0f99 0x11aa0bdc17d02f5 0x5f427a41f982fa)) (q (w 0x11ae0be8808876b 0x13b2266c17d09dd 0x5f423744cf82fa 0x11c60be847088df) (w 0x129a236c17d08d9 0x5f41f144a782fa 0xf960be83e487c7 0xf9a1f0c17d07c1)))))))))) (q (q (q (q (q (q (w 0x5f443c43e782fa 0x13be0be89ba89db 0x270a269c17d09a5 0x5f453a44f582fa) (w 0x20260be88c68d2f 0x25e21bac17d06e9 0x5f4398482782fa 0x21e60be8a128e63)) (q (w 0x2fba463c17d148d 0x5f461f493382fa 0x128e0be84a2929f 0x12924acc17d13d1) (w 0x5f44fd44a582fa 0x268e0be89a292f3 0x21aa24ec17d0939 0x5f44a8486b82fa))) (q (q (w 0x26ee0be8d6092a3 0x355a4b3c17d12cd 0x5f468149c382fa 0x275e56b890a82fb) (w 0x1f4a4f4c493109a 0x27a656889e90c7e 0x243a097c12f02f1 0x31442d48be10416)) (q (w 0x15dc2b485070a62 0x1d4428e87c6921f 0x18a431f879b177e 0x269c31f8d7c8a3b) (w 0x36c1a3805102de 0x2bdc28e8343053e 0x2f3c6538245048e 0x124c54084970906)))) (q (q (q (w 0xa5428e40518a0e 0x124c540848300a2 0x141c297853d1336 0x243c2d389b70b46) (w 0x17142e082891216 0x14624b84930906 0x91e606868b0de9 0x7e228ec63f0f35)) (q (w 0x147431f8627177e 0x124c24185071336 0x1d44074846c8d17 0x1474313863f0daa) (w 0x26dc628857717c2 0x120c144890b0d16 0x10c42498a81092e 0xd140df405180a2))) (q (q (w 0x20ae16e882a8d17 0x256a487c24708d9 0x1d42028c48300a2 0x18fc36a49fb8c7e) (w 0x291e31f87c69427 0x189c53ac0e908dd 0x2e96218846c9643 0x80c294822316e5)) (q (w 0x18fc3e687670e72 0x22a42e986290c4a 0x168c2b084931502 0x2dce02885ef0512) (w 0xd0c1b78a7513f5 0x1b5439c82030a56 0x22a4313863f0a3a 0x174c24b848316e6))))) (q (q (q (q (w 0x124c54080510bde 0x17bc144890b1106 0xd1c3a8488380a2 0x1acc0d18b211afa) (w 0x1b5439c8bbf04f2 0x15dc544863f0a3a 0x242c5ba8aa70b46 0x15de24b84830512)) (q (w 0x5ea39cc24708dd 0x35941314b73848e 0x353c3864bbf8c52 0x220c2bb4be78f16) (w 0x17bc2e984931502 0x1442f78a5f00a2 0x256c2e98d2080a3 0x220e31f878a8aef))) (q (q (w 0x2fbe2b58af70b4d 0x14261fc63f0e19 0x27ea028c9e9091a 0x9a45908bbf0686) (w 0x29b4035855b0c7e 0x18fc52383710d66 0x141c40089fa94db 0x29b452a8577068e)) (q (w 0x18fc377819917ce 0x168c544853d1106 0xf4c4db8a4711b2 0x2a744858af51426) (w 0x14742468493092e 0x120c02889e90c52 0x5ea27bc05109ee 0x23bc37d457781ba)))) (q (q (q (w 0xdb2400c77b0e7e 0x24cc58e48ef938a 0x14456984f6938b 0x27a61b8846e80a3) (w 0x1a924fdc06702f5 0x158c3c34a479892 0x21242088a5694db 0xfdc1e28a56963b)) (q (w 0x30b41c084470046 0x2d12590c2c717fa 0xe0452b83ad0a16 0x2c841638bfd185a) (w 0x1f3c23586b09643 0x1ecc6d786d30822 0x120c23e848b14ae 0x2ff459088490702))) (q (q (w 0x282a235cc2d058e 0x30b2590c27319d6 0x15c0b44bbf8916 0x312618d8aee97cf) (w 0x1e22652cb0d0dd9 0x63c072846b09d2 0xb1c68c8bbf0da6 0x33b631383b488d7)) (q (w 0x295a67dc62706b5 0x4c40c44d038846 0x2efc45b86d28313 0x346624187b29a13) (w 0x2efc3698d09034e 0x12bc3d34d09985a 0x354e3e986971a43 0x189c465c8cb16f1)))))) (q (q (q (q (q (w 0x295c2b98b969aaf 0x355c28585290406 0x69c6a982ed0a62 0xd143b28bbf0da6) (w 0x2ff42358d090f9e 0x142a6abcc2d058e 0x354c6ab8bf11196 0xd143b282ed034e)) (q (w 0x11ac5df86d30c4e 0x2ff468487cf0a62 0x11ae6168d19058e 0x9a41fa81e31285) (w 0x2dd4553834b0a52 0x297c246841f0a16 0x14c431984831216 0x250e20f8d129197))) (q (q (w 0x1d92465c8cb1216 0xd1c3854bbf8686 0x232c241888897fb 0x342609481769197) (w 0x1bb436989df0f4d 0x346656e8c93092e 0x11ac3a7834310f9 0x232c3e7862715de)) (q (w 0x120c3cc8d19030e 0x39c4d14d538e16 0x6e40dd86d30d62 0x120c3cc8d191aa6) (w 0x11a41f24d198e16 0x232c3e7863317a6 0x1c2c68c878900ea 0x353c24b86d288d3)))) (q (q (q (w 0x1e643858d190f12 0x62c65286d29197 0x232e38588cb031e 0x232c358819308d1) (w 0x11a6241870b0f32 0x1d3a465c89f0dd9 0x11a6234846b068e 0x295a5e9c8110f4d)) (q (w 0x2f4c3b24ca58ad2 0x1d3c1a3870b0686 0xf2452b4bd388d6 0x19403a878907ea) (w 0x9cc3e785a717a6 0x11ac3a783470e16 0xd0c3a74d19830e 0x5da6abc46b1aa7))) (q (q (w 0x12b42794d5981be 0xfec1da43fd87fa 0xc00481109ac3 0x112c05c866a9afb) (w 0x1144058866a8173 0x640ff823a8163 0x99413180b30082 0x7fe158817b02f2)) (q (w 0xe8a11dc531182d 0x169c05583c91492 0x2c9c1fa8d19182e 0x1074134823b1112) (w 0x1eca11dc2710d62 0x2efa158c46919da 0xe8e235874f063a 0xcbc225c4b91c01))))) (w 0x189c09a864d025a 0x2ce32884e90166 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,117660227911766),(10,18278953995426495997129022812151152674),(14,133605495595214),(15,109962371203209),(19,127008760782983),(27,900811744359817350),(31,262466865186225991416331493382),(35,1094503917570736158),(37,114363102224523),(39,23112704502102128671782664528873436140513209835579),(40,132506251698290),(48,544755278406032920444406988938),(49,435806883542358030672054009992),(68,113260302041231),(69,562999986703556637),(88,16617236399593237087901235419493253126),(89,166626871498915350315956779284831917249549041133731940856301314054),(90,2312407645893552182416986398081030),(91,282270278373146871828672757766),(92,16617236416925606785221221818539524102),(94,8117414157133615882380),(99,1728663),(128,716156463526002742),(151,265729972281516046),(154,117570471193471488694116358),(156,1094503917571178700),(159,122407096840672632358789126),(160,9335110971468507898056),(163,86871888756769),(166,8855279415932480438384),(167,72543186845076880935141488),(187,17594266632214),(188,17594266632206),(189,17594266599438),(190,117655663566870),(196,409857804741091353),(202,436892596644823057),(207,1135035762783256687),(210,1094503917571096749),(228,549504033443430435),(229,9297996736012726255648),(230,69823804974949733592563880),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,99515601338502),(240,194621209362531),(243,255045873673483131460744527882),(246,9335151502765642449052),(247,7896048723000072126550),(251,100066833784966),(252,64877025181766),(253,126456052375686),(255,18278913346429481827034077064430084110),(259,128108608520396),(270,264949393987766173110248816646),(274,4353683833213707083801),(276,10994736881380184383498),(281,102266125508746),(282,128654404575370),(283,128655344099466),(285,73148904349651789251756081),(286,60482389129095748591603422651593867307),(291,963870386419859479),(314,8744815161659289624774),(319,16107577488),(320,5301944337),(322,14362820694),(323,995357646566055968),(324,132506252378321),(327,20273039378020927273554197639621591080),(328,1094506661450473502),(337,837769598330101906),(338,1089973376620331187),(339,1089971177462849682),(340,1089973376486105234),(343,921064870430268019999020580946),(344,1089936538416578592),(352,127556033904821),(354,73751411801025943633633427),(356,1139545412074086607),(360,4612221979222329393194),(390,806211407468380186),(402,16913268865),(407,2515266397298923014271456770277404),(421,1085494518957654222),(425,139104127639777),(434,14942313105852063088706),(442,98531808189608669443899464),(447,9335151509361906786461),(453,8486470663288824971407),(454,126458200121478),(460,109412682498185),(462,8855486620551492485288),(465,1089936538416422965),(468,1139544311152943261),(469,12175328519691929477130),(472,1099011915513610422),(474,70375254392864),(480,4665484110048478461772392387403874),(494,12214722614),(496,495439944778072134),(497,495439944778072078),(498,495439944778039310),(499,495439394686681102),(501,941364485930737802),(510,4722803382066581446688),(513,1080977169931051089),(514,4169428079254035374094),(521,123709286916303),(523,116562259992721),(528,123709286916241),(531,1139540462124204220),(540,12470512451469814947858),(547,1089989321216409735),(549,1010197762295234404172547244064),(550,1139544312159985846),(551,409871000759697439),(555,133605831123122),(564,133056007430258),(565,133048893849655),(566,64877025181718),(567,64877025083414),(568,531472590289027094),(576,43432857034778),(583,1085491220019675289),(590,316948316947814207631476908057),(592,1094496219915993147),(593,601692661014597148005957599258),(594,38690127670121315522838554),(595,549489187821797402),(604,123315045737123898500644930),(605,101713415995440),(614,53332488618016),(615,70375254491216),(616,1058456975589851235),(617,62128916791313),(618,1135030814645682332),(619,73446855664506345412321311),(620,436896997308817433),(621,576514083919568928),(622,436866758121570326),(623,517964540790104138),(624,481935743771074586),(625,517963990765395993),(626,463918595744325646),(627,391830761847857166),(628,43432857034774),(630,68727396524142),(631,6510313504),(632,1035914782559182865),(633,576514084792041504),(634,576527829895405623),(635,1135039612349063282),(640,14942159955973921456143),(641,130307833077937),(643,15705358563),(644,16242229475),(645,16242262243),(647,13429788193594314162220),(650,1139543208419901470),(654,138552827453526),(665,1085494517279621265),(671,1085494518957547689),(672,626471110460881253114662166680),(677,4612194984015260409915),(678,1053965467771551777),(686,1139544312159944886),(689,355801964828868625),(690,436879402505281550),(696,53330005327897),(699,83015275634702),(701,76171182140358783877128334),(702,138554573168781),(703,1080994218401956011),(704,9298244509318241714380),(707,517963990765592607),(725,1080977166776877137),(730,950361788171845811),(734,8117274542246028476477),(742,1139543212648169648),(750,1139545409590984885),(751,138554908754100),(758,15053079155181659799606),(776,563013731606028348),(778,132505379938449),(789,127007486189734),(792,9335133493863080435884),(794,460557220555862567430465732640),(795,134706416558269),(796,43432789884945),(803,14351864145614343323654),(804,8671005660219421343883),(805,1085491220019667089),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,14499591230488700059682),(810,1094503917571121322),(811,1139540463197847709),(812,3187015),(813,100066228912182),(814,12416065568),(816,68723436617776),(817,6973711533059362496566),(819,517963990765592601),(820,711649014735487006),(822,1139544308468514984),(823,15052993570294320398402),(824,3285347),(826,1139539913509298381),(828,64685169094118791883137040),(829,1035908187906162790),(830,3285357),(831,1089951383434608754),(832,13466420430076284846086),(833,1080944184179867760),(834,132506923622625),(835,5756041752418271895585),(836,13761568335255637671942),(837,842261651474546832),(838,1053922586415644778),(839,391843406298734618),(840,414381198463688735),(841,7583645734),(843,72846303590546747498651680),(845,1090000867430719627),(861,810742502202212376),(876,68725987041312),(889,9298244509318174752950),(904,819735405792378934),(906,837749804301860922),(908,927821796849270862),(910,963869287847886934),(912,80273610948698),(914,1008886590141939808),(916,113261912383542),(918,436899197137412125),(920,70376462573671),(922,1099011915446534354),(924,64684246675877803051376710),(939,1085491220086784157),(1002,508960089509019718),(1003,131956832059503),(1004,531485236149411875),(1005,14228791500),(1006,113813011112078),(1007,16108011631),(1008,495422350108647441),(1009,70372502536209),(1010,463924643528040503),(1011,409860003831472150),(1012,770202407363797126),(1013,1058459725644046478),(1014,8264979067335235330075),(1015,1094503917638443206),(1016,14430077081),(1017,6510215199),(1018,1035930175721955355),(1019,8855473062466563088465),(1020,8855148803293056737310),(1021,14228791499),(1022,116562125701262),(1023,495452587550965802),(1024,64685132227683028017020978),(1025,70376327938080),(1026,1080949679992873053),(1027,1080949679992578107),(1028,8892371028374414917664),(1029,15704998011),(1030,131957100691567),(1031,123708950945937),(1032,409860003831472142),(1033,436899195593678862),(1034,7489927593560938135594),(1035,1035951071812124711),(1036,58827831902222),(1037,123155906691105),(1038,1094477525801844870),(1039,932354531118497878),(1040,1013423728900579470),(1041,247715573772001294),(1042,58827899101234),(1043,68727396507755),(1044,535981688145764384),(1045,102266997989522),(1046,139104596893867),(1047,1139543212648366288),(1048,1040449725315334286),(1049,139104530088114),(1050,963850593868234838),(1051,123155906568222),(1052,8892393622247847886992),(1053,16912957563),(1054,123157785616442),(1055,9298212923638247186507),(1056,15033442394),(1057,707150362641645626),(1058,1134987379708313724),(1059,6862904954082770862138),(1060,1040449725382910154),(1061,1139534414675706009),(1062,139103322218696),(1063,70372770963473),(1064,1040445877024710791),(1065,62129789288462),(1066,1013426478418354376),(1067,14161641618),(1068,76473524289237686672859340),(1069,963870386419589150),(1070,1135024766056366199),(1071,14315123807345938333762),(1072,139104530219186),(1073,1139543212648358095),(1074,7711315536895384674336),(1075,1139543211977187537),(1076,1135035207524417638),(1077,4501523518525920698394),(1078,1049456368438526038),(1079,9335092956520846581959),(1080,1013423729370775712),(1081,16913416315),(1082,1035941174596984862),(1083,138548934582331),(1084,6510313501),(1085,1035930179346415677),(1086,1089973374874959933),(1087,1135035759427665981),(1088,15101141145),(1089,138552290582606),(1090,132505111175335),(1091,16913350779),(1092,133056343752823),(1093,132505111437488),(1094,16174882992),(1095,8855446075509857976462),(1096,16108044399),(1097,98968060395688),(1098,128657893744736),(1099,138553498763357),(1100,129206173802669),(1101,1085491219281461263),(1102,1040445877024571527),(1103,68723235094557),(1104,549497982438301722),(1105,83569394008097),(1106,517946946456313882),(1107,1135037413930442924),(1108,9298244509318241452204),(1109,101716705247376),(1110,531478088182710294),(1111,126456051744807),(1112,495454786842574862),(1113,71032730763035317487394954),(1114,123709823721632),(1115,62126098219033),(1116,455612715245090992391564951686),(1117,123709823328401),(1118,9298244508215508598956),(1119,60475958239246),(1120,132506990534857),(1121,563012083009683516),(1122,531454995149824022),(1123,579418204780378410877723262990),(1124,103912439218208),(1125,8928926761944420384800),(1126,531481384637095958),(1127,132505379938511),(1128,1058472916629209118),(1129,56628540211214),(1130,1139543212648317098),(1131,576493191654801437),(1132,132505983910064),(1133,1139544862318485724),(1134,78622463754282),(1135,36876591447815424003498039),(1136,1058470170803519626),(1137,4353683833214512390169),(1138,139104060407989),(1139,3357699267020460384281),(1140,103912439152672),(1141,132505379897520),(1142,132506655146150),(1143,1085489020459876528),(1144,16107307057),(1145,14228750535),(1146,1040445877025054862),(1147,14161641672),(1148,1040449725315760270),(1149,114363102093451),(1150,14832730312),(1151,1810641),(1152,1085485721589465289),(1153,15101255884),(1154,16980254908),(1155,968389382498336903),(1156,1013430876397363357),(1157,1843404),(1158,121510196502728),(1159,64684246675877803051376722),(1160,8744779075131332714570),(1161,86871082917903),(1162,9335137983717805637662),(1163,129207784546474),(1164,127007083511974),(1165,563014832191553595),(1166,1013424278992388256),(1167,4612167953620597465117),(1168,113260302041103),(1169,117661570228358),(1170,133605831188693),(1171,8966203116541158482102),(1172,67623992098848),(1173,67626475421728),(1174,118211594494102),(1175,819734300642762767),(1176,391830761847865369),(1177,702593979610554382),(1178,563014831990120539),(1179,1099011915513651410),(1180,139104597278893),(1181,1135037413930541228),(1182,563012083009732682),(1183,132506654998704),(1184,4612167954171159003215),(1185,1139543212379873485),(1186,15101165721),(1187,3948017612972643049501),(1188,9298244509318241820880),(1189,36876296263881448235851818),(1190,1103514415427616941),(1191,414381198463688730),(1192,594275903251232364545612578848),(1193,1040449725517127830),(1194,936862535235395729),(1195,576525630872313947),(1196,70376462573655),(1197,1099011914909532372),(1198,623993417178057513059625566343),(1199,1085494518957400233),(1200,4243192539750297198647),(1201,576529478290464800),(1202,1008919576698273825),(1203,576529478289981469),(1204,819723858168168480),(1205,1139544312159985849),(1206,508960090381475872),(1207,576529479699906651),(1208,8966176068551625236614),(1209,562999985160208413),(1210,1135007169977966695),(1211,114363102478471),(1212,64877025058838),(1213,8486466158589753508040),(1214,1080990366620844071),(1215,770176012641361937),(1216,819740902075195420),(1217,517970588104056911),(1218,1085494517682217105),(1219,127008761110697),(1220,133605830877365),(1221,14363025554),(1222,73450914556265487358607560),(1223,8560329705974331457736),(1224,1040455772629557383),(1225,1134993974026280990),(1226,139104530301148),(1227,1080987066341130273),(1228,8671005660219488985293),(1229,71032878418060948539039944),(1230,9335147007963316027559),(1231,133604757135541),(1232,8265105231903792242871),(1233,2080555025),(1234,132506654843053),(1235,86871888822305),(1236,1062978719843991756),(1237,8634112154469883314190),(1238,1139544312227045589),(1239,1085491219214500000),(1240,1139544861982859464),(1241,103915862712458),(1242,1058445978594369566),(1243,132506990731472),(1244,576490992094674969),(1245,837748697675849750),(1246,576522881220599840),(1247,4353940565334864707654),(1248,4501442453732627988506),(1249,927843779967442966),(1250,837755294745616398),(1251,133606435250377),(1252,563003283695075360),(1253,4612194984015730270287),(1254,576525630670856271),(1255,8634116679520457720015),(1256,1053956675907190982),(1257,9335151511563212128460),(1258,15089999657227509891106),(1259,1139543211977179344),(1260,123708816728209),(1261,1094501713648107550),(1262,16913399937),(1263,409875396927135769),(1264,47830836396057),(1265,9298244509318174712016),(1266,391843406298734606),(1267,8264852966544863879200),(1268,531481386717667350),(1269,481928594797756447),(1270,69521130771167260804972683),(1271,70730646913614396473835720),(1272,4722929499901061201949),(1273,1139544860908806301),(1274,9298240006267967611082),(1275,76171292834334579537576138),(1276,626468994618876578685910794322),(1277,17594266599441),(1278,101713415897120),(1279,391856601981779999),(1280,391830211756498961),(1281,36876591452328370553708631),(1282,576514084792131616),(1283,9335133493865228107976),(1284,63228026216518),(1285,7583760416),(1286,544757697290793403921059741836),(1287,133055336538247),(1288,16309305557),(1289,138548666703896),(1290,127558852821031),(1291,139103053611165),(1292,123159127646304),(1293,8375371313497579864114),(1294,16980476117),(1295,8375371313497647243314),(1296,1094503917571203273),(1297,132506990485703),(1298,131957100494959),(1299,1094504467595583690),(1300,1139544311555875029),(1301,1044962121573015718),(1302,9335147005214604058805),(1303,62871706699349633019265160),(1304,103916332474506),(1305,70124486732194071539032209),(1306,127008761258150),(1307,62128917176352),(1308,8966180598543021744334),(1309,1089975025887764626),(1310,139104395845833),(1311,1085491220020101280),(1312,1062978719843827884),(1313,68725986779153),(1314,9298244509318174605513),(1315,963857191340261391),(1316,1671321),(1317,101713415995424),(1318,1044962122311057576),(1319,1139544862318362829),(1320,1085484072388919469),(1321,1085496717980852429),(1322,132505379643537),(1323,1761484),(1324,127008761307337),(1325,1044962122311319758),(1326,3579060181061500878873),(1327,132506923630817),(1328,1139539913106604205),(1329,139103791669429),(1330,1139544862318485692),(1331,517967289569173526),(1332,1139540462862180509),(1333,1139539913106366621),(1334,72543149739856871349731345),(1335,68725987041305),(1336,126456051982426),(1337,8892393620597372199057),(1338,531472589483597849),(1339,1135039612953878729),(1340,914299451417124962),(1341,133604757168309),(1342,53199119357155448965939336),(1343,15436726383),(1344,9335147008512400982216),(1345,9335147007963315970217),(1346,1085497818096500936),(1347,59380809351227),(1348,1035945575999725770),(1349,139104597410001),(1350,1058462474557808840),(1351,8671005660219488985241),(1352,118211325050904),(1353,139104664256712),(1354,1058470171206344843),(1355,123160135016604),(1356,7896161342680993431751),(1357,100066833784975),(1358,14832722120),(1359,4612194984015663161404),(1360,1058460275534192779),(1361,133605831123154),(1362,133605831139541),(1363,9298244509318241714379),(1364,1085494518219399373),(1365,1058460275534569670),(1366,1035951071812313184),(1367,9298244509316899528908),(1368,9003105611338009460948),(1369,139104396075212),(1370,1085495067505270953),(1371,851282596369686674),(1372,1139543212648112304),(1373,1044962121035997319),(1374,16242073746),(1375,1044962120431968425),(1376,100067437764742),(1377,130306356682952),(1378,134155922235561),(1379,1008923428546789520),(1380,5903674262249538740366),(1381,6510305309),(1382,1139544860976062652),(1383,15571001528),(1384,16175079633),(1385,16980386013),(1386,139103322112160),(1387,1139543211641536717),(1388,8892375600151817486536),(1389,72845935056546670757650632),(1390,15101206735),(1391,1135040162575089844),(1392,8375353294700285845542),(1393,128655075270710),(1394,6715331001493094449206),(1395,126458199982199),(1396,1094503917571096746),(1397,70729872118832601561677962),(1398,968387729405624455),(1399,70376327970848),(1400,1747451634491203618),(1401,122407096840658888262115334),(1402,123709890822301),(1403,129206173704365),(1404,1819509228529131554),(1405,819754099772031030),(1406,139102986346675),(1407,1085496716772876464),(1408,100067437764751),(1409,1013430876330262673),(1410,7583645710),(1411,1053956125748215946),(1412,133606435250389),(1413,14026547231),(1414,123705595469969),(1415,8117409665079062012051),(1416,62871485144761566481203340),(1417,139102986313901),(1418,1008906382692761633),(1419,133605830910133),(1420,1085497266528559277),(1421,130304208887976),(1422,1040449725315760273),(1423,1040448076048335047),(1424,4390834039735166697503),(1425,15906537681),(1426,481939042305957930),(1427,968388282986668167),(1428,1040455773166624934),(1429,121509927673995),(1430,1085481323207401670),(1431,1103514961828012178),(1432,4501501008774590709819),(1433,113812742283406),(1434,576529479363723293),(1435,8265082710607321956496),(1436,4722632225486377558041),(1437,67707778714526292569571424),(1438,8966135548799832473746),(1439,8486470663288824971398),(1440,62129789255694),(1441,47834259185695),(1442,1040455772025569414),(1443,510087517066062525917873946656),(1444,8855274911783164182555),(1445,968391031765778567),(1446,8892339564757392293904),(1447,8523413693780991590534),(1448,927828394321231905),(1449,72543814313632103021019278),(1450,716156463526002778),(1451,1013423726350540953),(1452,1085496717980573866),(1453,117659958960218),(1454,128653062004760),(1455,563017031415988284),(1456,1089970077414260850),(1457,837768498281513018),(1458,936862535705018509),(1459,123155504037921),(1460,8523328107792261324935),(1461,1035913683047768091),(1462,1094503917571063974),(1463,1094503917638443174),(1464,1139539913509134509),(1465,64684246675877797279555598),(1466,1085495068646342832),(1467,1008908581582118970),(1468,1139543212648366256),(1469,553975743206653977),(1470,73450730012249808406995078),(1471,139104530301116),(1472,9335151511563211866284),(1473,67705454226584381300596767),(1474,932325396946477086),(1475,138549069307934),(1476,8302030238648714092574),(1477,8892141388778314014750),(1478,134705611301043),(1479,133051511169054),(1480,1022419930287661190),(1481,1139539913106628796),(1482,1094498967956816050),(1483,132506990731440),(1484,139104060137653),(1485,4058765631409378418702),(1486,8855364996965891448886),(1487,67078129041505),(1488,6510313497),(1489,481928594797756430),(1490,116006396289046),(1491,1058460825156141226),(1492,7600770206281679372330),(1493,1099011915513610421),(1494,927841589400092687),(1495,68723436552224),(1496,1013430876397363345),(1497,123159665287320),(1498,63228026216470),(1499,4501415429385480650778),(1500,4722929486155488034848),(1501,1035930176863264826),(1502,114912791191690),(1503,133053188816954),(1504,8966180598543021457585),(1505,8265069165717538734161),(1506,4501523517975896342554),(1507,9298240006267967209642),(1508,1089994269488054294),(1509,9298244509318241714317),(1510,123709890945181),(1511,124806650757288),(1512,98967590600871),(1513,1089936538416185358),(1514,1012654900665982928595003260938),(1515,563012083009683485),(1516,851249056633938012),(1517,1013396787711590534),(1518,1040418382992457758),(1519,1040418383730794526),(1520,124806986391724),(1521,1053941280395296874),(1522,98967590625448),(1523,66496823744058005491163275),(1524,1035941176207327271),(1525,15705358447),(1526,85765866643483),(1527,1085496716772851885),(1528,1085494518957392040),(1529,495422349840211985),(1530,139104530268344),(1531,1008919573410086987),(1532,481918149437243418),(1533,128655343706227),(1534,133053188816926),(1535,963853886832238615),(1536,517946396499173398),(1537,1053944579600334891),(1538,1008905284121591904),(1539,517946396499173414),(1540,711654509138894875),(1541,7896044219949998620695),(1542,963870386016215063),(1543,1035926881885814886),(1544,6862900449932648857632),(1545,481917598943141905),(1546,73148645874559474752512048),(1547,1085495067438088337),(1548,4058639521273291726862),(1549,576493741343498265),(1550,9335147004664445804751),(1551,134705208270977),(1552,1008919572671356943),(1553,43433930833951),(1554,5111721881337825933207185560600721),(1555,102264246067216),(1556,67706708519610247891116046),(1557,1040455772965298380),(1558,133055269232695),(1559,1134992876326314011),(1560,1053965468308422689),(1561,15705161839),(1562,131953811923116),(1563,837769598330101899),(1564,72543223797119520225738892),(1565,927843239607869518),(1566,8301994203254759858316),(1567,138549069357086),(1568,1139514620849135674),(1569,9003020035797189853336),(1570,132505044066449),(1571,644064778452729887),(1572,103912439685152),(1573,76473524266708690533277782),(1574,1040445877024596103),(1575,8560329705972183736487),(1576,134156593717432),(1577,97315168149560),(1578,68723436617760),(1579,1139539912234213546),(1580,1085496716705767594),(1581,123709420126232),(1582,963882476215148599),(1583,117653515804703),(1584,1094498968627724434),(1585,8855364996965891227680),(1586,9335137998015349260457),(1587,15906611353),(1588,64685131795268191402541073),(1589,8855148809893817745441),(1590,139103053258905),(1591,8855446074959028486222),(1592,1139534415548350624),(1593,517946946456272922),(1594,132506252443808),(1595,8117526762517664342156),(1596,1135007168165494816),(1597,139104530170044),(1598,73450914551752541345202310),(1599,68727060520992),(1600,8892294512816187121750),(1601,124801818386491),(1602,72846525428928117055299752),(1603,1085496718316380305),(1604,1085496717980688557),(1605,64685169094142433128398934),(1606,15100780689),(1607,684615869346873368),(1608,15101304989),(1609,123709018079389),(1610,72845455256526777952116878),(1611,139104060121269),(1612,1139544311555866836),(1613,1139543212782420168),(1614,16242262139),(1615,1139544309005484189),(1616,9335133491663721636008),(1617,8707921672962383143112),(1618,132507057873111),(1619,1085466478256726161),(1620,576514084724539421),(1621,1053965466362183771),(1622,131956428505137),(1623,72542264296171569928200206),(1624,128656685883470),(1625,16107815023),(1626,8634004054889317974046),(1627,1134986277444886544),(1628,1080949679992332315),(1629,1135040161366630486),(1630,123159664664662),(1631,9297978747453142687798),(1632,711631420401696798),(1633,102265185591326),(1634,69518547749551599627010079),(1635,309521885416420984745130975258),(1636,562999985160060959),(1637,9298086797557765636128),(1638,113260167438414),(1639,8265069188806141542431),(1640,963870381855465495),(1641,495427298313715753),(1642,8928926755895965884507),(1643,76472675437228434505547921),(1644,134702188298408),(1645,102265185853575),(1646,133606770761839),(1647,72845418363038630533013646),(1648,9297978721614216740896),(1649,66498483964537087903039633),(1650,55617266144289887205113992),(1651,58827831762961),(1652,76472675473257231524511897),(1653,4390680905253208326175),(1655,1085494517749383337),(1656,8264704347755818254367),(1657,7583793184),(1658,85771571437601),(1659,131957099815024),(1660,138554572234864),(1661,65424700342304),(1662,7711459685072970612876),(1663,64684505060910222651138134),(1664,134155922120857),(1665,132505581265041),(1666,1085496718316396697),(1667,1080962878159519856),(1668,85214298890262),(1669,9298244509318241558704),(1670,1135035756072149085),(1671,5111711970866114490478215791067284),(1672,133606233538741),(1673,1139543212379734221),(1674,98967926169768),(1675,128105185681579),(1677,126456051982451),(1678,133056611958907),(1679,1089999767046414422),(1680,1089939836951601245),(1681,1053944577990287390),(1682,1094492369276207272),(1683,138554170097787),(1684,4612194978517702271008),(1685,1053944579600900150),(1686,1080992565912535083),(1687,1135035759562022942),(1688,927843788423381007),(1689,1053968764628787306),(1690,138554706968699),(1691,138548129783824),(1692,126452226809958),(1693,76473561110657242454491288),(1694,1080947480969617441),(1695,16241868923),(1696,86871619936289),(1697,102264782938136),(1698,1035927980054863896),(1699,133051108515864),(1700,102266796204086),(1701,98967590600794),(1702,8855274886486074581014),(1703,391856600438267929),(1704,126458199466074),(1705,133053457252406),(1706,391830761847857169),(1707,133053457293426),(1708,144132232251121683),(1709,9335137998015013798060),(1710,1135009369000501275),(1711,1085481873164558512),(1712,114907555831840),(1713,1022435325195247754),(1714,1135035761441079339),(1715,1080990362393010288),(1716,1089997567486255182),(1717,113262180917326),(1718,1040449725651345550),(1719,7600770189238376595486),(1720,13826056343),(1721,126457193234599),(1722,1040455771018895529),(1723,963857189662777374),(1724,1080990368768385136),(1725,70730425516628120187928635),(1726,963857191877664907),(1727,1053921484755689487),(1728,128658297176175),(1729,126456320450662),(1730,123155906789409),(1731,4169428084752130891790),(1732,4543774787472882811956385713053832),(1733,837753100084658209),(1734,126456118951966),(1735,8671005660219421368459),(1736,133054732394574),(1737,1058460275534078091),(1738,837749804301860987),(1739,55616380669045303061651592),(1740,131953878589552),(1741,1139544310817661106),(1742,56825306493165181198278796),(1744,1008919576832491553),(1745,1035914782559707169),(1746,5829828728713110102049),(1747,66497856869826268782346380),(1748,16241844347),(1750,549471592951029786),(1752,133605830647955),(1754,837756400364691489),(1755,1085496716705276043),(1757,8707921659766498533514),(1758,1139544861915750605),(1759,4929197526973054021345595828256918),(1760,936862535571259531),(1761,1094498968694874259),(1762,58827899101210),(1763,88519075127344),(1764,936862534430195883),(1765,138549136425018),(1766,117659959287894),(1767,128656552321159),(1768,70730536206127803474788490),(1769,8634008583782410600586),(1770,131952066560058),(1771,4243142982560129671193),(1772,563012083009683515),(1773,837755302798901281),(1774,70376932425838),(1775,1035941176207663182),(1776,8486340043496535490574),(1778,83015275634714),(1779,1053965468711075873),(1780,414381199000559647),(1781,85768417263649),(1782,79171347496993),(1783,123155906248737),(1784,86867928891425),(1786,9298212913740494798880),(1787,62129588101134),(1788,86871888314401),(1789,1080943082788438030),(1790,8486322012609445634081),(1792,70375254491168),(1793,121504625598496),(1794,138553499295945),(1795,1085466478122246234),(1796,1085496717645291693),(1797,481939042305957947),(1798,1053968768856678506),(1799,67705675578503866731462686),(1800,1080990366620901488),(1801,819734305005428752),(1802,16912490586),(1803,1013428124262826017),(1804,8892168412026620747834),(1806,1044962120432033961),(1808,37222197420689303460929253647274082444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x641338305177d 0xe8c57c8af10166 0x1ccc3bb87bd06ae 0x11ac3a786330c4e) (w 0x1ecc15883ff00ea 0x13a4135826d08d2 0x4d45df40198f12 0x194c33282f301c6)) (q (w 0x1ccc3bb87bd15e2 0x9ac136846b0e9e 0x24fc24588888167 0x6405982ef0da6) (w 0xac43c483fb09d2 0x15cc52b401984d2 0x1d400c81788167 0x7fc1ac40198f12))) (q (q (w 0x1ddc3de80e386b6 0x1d431986270e66 0x380200cc0190f12 0x11a43d9812d8c4e) (w 0x15cc2858c2a826b 0x1d945d787d30ace 0x26dc628845d0686 0xd6c173846b0e9e)) (q (w 0x6415883fb0c4e 0x2cc31041ff8e16 0x2ebc5df40b39112 0xc6c0ff80b30fa6) (w 0x11ac3a7862706b2 0x129a059c1350952 0x1b41fa83a5016a 0x1f9c09e806500e2)))) (q (q (q (w 0x2d8205ac4ab1026 0x15d458c41358aea 0x8ec0328bd283ff 0x6638580190166) (w 0x7c429a82f71465 0x26dc124893e8167 0x1d3c1a380188477 0x334c00a401988d6)) (q (w 0xdb40f8862a85e7 0x176c2ec856d16c2 0x1f2c535861f0c42 0x12a41ad82f30446) (w 0x18cc31387330f7a 0x1e24139846b0e9e 0x1ecc28982b10802 0xc6c00c87cf08d2))) (q (q (w 0x1f4c18e831f10fa 0x38046ab87650646 0x2bbc23487b30c4e 0xac600c87cf0c4e) (w 0x10441e785571829 0x643e782730ff6 0x222423e8a570a12 0xd0c3b283470562)) (q (w 0x1a4217bc46b0e9e 0xfd41d287a7016a 0x1c2c17b8bd300ca 0x1ddc1a183470eca) (w 0x11ac3a7862d0e66 0x1f142f384690f66 0x1d407140b58562 0x2d44de87888563))))) (q (q (q (q (w 0x1ecc31380190f9e 0x65c5fe401988d2 0x1d3c23487b30032 0xc741aa401988d6) (w 0x88432681d505d2 0x98c0f281e90436 0xd1469f40b584ca 0x1e242cb8ddd03cb)) (q (w 0x640a1818500fe 0x1bb40d486b10c8a 0x65c38581870342 0x1ec03b867e8443) (w 0x57c47f80a485ef 0xd561fd84ce82bf 0xb9c1aa8c530155 0xd563b28645024e))) (q (q (w 0x55c1d1c6150149 0x12bc1aa445181b2 0x2d8415e861e86ab 0x3254052827902ba) (w 0x140c05142bd8156 0x241450e8ab302ba 0x1f4c15e86150846 0x57c228812706aa)) (q (w 0xaf62c58ddc82bf 0xbc69f815f0f9e 0x6140a2867f0f4e 0x641a2822105ee) (w 0x1bb40d486b10c8a 0x1c2c0d386d30342 0x37720afc187032e 0x162c32282218032)))) (q (q (q (w 0x3641d143558f9e 0x165c6ee43a38232 0xf1c1fa878908a3 0x1854052803506da) (w 0x5a422d86450032 0xd1469f83550746 0xbdc33f8057028a 0x1ac40af80f901fe)) (q (w 0x6a438586d30dda 0x61c0cb81a70342 0xbde47f80ac82bf 0x31c204fc09f02e1) (w 0x12544264355898e 0x11ae31f822088d3 0x133e0af84970f65 0x17c0b481230159))) (q (q (w 0x165c4aa87888247 0x2bd4210839508d6 0x1c2c0af87b30982 0x1bb40d186b1031e) (w 0x130626786d30332 0x192c3e7858b08d5 0x1ecc0c7870b0982 0x1b4c0d186b102be)) (q (w 0x190c15e446b899e 0x192c281c7cf0983 0x6423587d3098e 0x57c3d9818f0e16) (w 0x66437681a30d62 0x21cc235c4cf0da6 0x1b4c0cc86ed098e 0x194e0af87b3099e)))))) (q (q (q (q (q (w 0x199602b814502d1 0x187c335c3391a7d 0x117423588730cff 0x1bb432984fb0842) (w 0x1b4c0d181990d62 0x61c0af87b3099e 0x21cc22e867e88d7 0x127452486d2899f)) (q (w 0x189423580190f4e 0x32745c981e50e16 0x1ecc3cc8d3f0672 0x127c3d3465390e6) (w 0x1b4c0738a0108da 0x13ec0dd81b90d62 0x1c2c00c87990ca6 0x127e26787fb03ca))) (q (q (w 0x295c1e4866b0c41 0x295a24fc873093e 0x27fc3c446539726 0x1e641a183f10e9e) (w 0xdb41cd83950ca6 0xce464e846b1726 0x127c0f2870b10e6 0x306224fcd3f099e)) (q (w 0x282c3e744cf80ea 0x13bc24f8cd48ca7 0x162c32180191bba 0x19fe65486ec8cd7) (w 0x57c3d3845b0cd5 0x57c24687b282bf 0x1f3c46d8c9c82bf 0x377422e845b02be)))) (q (q (q (w 0x236c3e585910032 0x117422d815f0f9e 0x57e24687b30c8a 0x3802335c27301c5) (w 0x1ac2348c4a908d6 0xed43c4840b00fe 0xf141f5487d937a 0x2d84632850887d7)) (q (w 0x107419983371352 0x173455c8423084e 0x9cc35887cf0ace 0x3274439826904e2) (w 0x21f438549bd9a7e 0x6423583f7093a 0xdb243ec7a70c82 0x14a452c8205159e))) (q (q (w 0xdbc53a49ff8a72 0x81417c852b0e9e 0x1b4c00c85390bee 0x280652b87991492) (w 0xcec519cacb0dd9 0x29843d38a0116c2 0x1ecc22e845b0c3e 0xfc2500c90b06da)) (q (w 0x17dc53ac8ff0a42 0x2b2e2ed8c970c36 0x1302519c3391465 0xe541f84acf8032) (w 0x2b3a500ca010736 0x28cc3104af19a7e 0x2802348c6410d22 0x103c5594a338ada))))) (q (q (q (q (w 0x2d843e78539105e 0x156c5cc8691045a 0x218c3e78af11466 0x28ce320849c8d23) (w 0x1f3c1cd839510f9 0x1b4c48587b310c6 0x21f652b87991492 0x27fc5b0833b0cfd)) (q (w 0x287430f856f0a9e 0x21f454e836d08ba 0x218c3e786411402 0x19fe48587b308d6) (w 0x1e9c33f83ad0d21 0xc440b0833e8d23 0x2e4c27d83d914c2 0x1a443d98413109a))) (q (q (w 0x15b462b85571596 0x19fc1b3836b075a 0x12dc25141618f4e 0x12de27e8b248947) (w 0x377233fc4190475 0x92c05646918c06 0xe9c2534863848a 0x125c4f086d490fb)) (q (w 0x297c2858a5a9403 0x1c342718e149597 0x147427b8c93035e 0x107c24b8a130906) (w 0x284e19289dd1216 0x147470a81311401 0xc9450986ef0906 0x284c6178dca8ddf)))) (q (q (q (w 0x10d425386ef187e 0x13dc31283a51c2a 0x277419284830a3a 0x284e0ee85de9403) (w 0x24fc455827b0bee 0x28044bd85310cfe 0x13dc2d684f90c96 0x242c20f84930906)) (q (w 0x1bbc61f89dd064a 0x13e456d8a3e89f3 0x107c24684930906 0x13e619289dd1216) (w 0x13dc3e389831c29 0x13e444184830a3a 0x2b2a28ec32513ba 0x13dc2d6851d0a62))) (q (q (w 0x13e4192848313ba 0x13de340850e864b 0xeda192c63f0649 0x191460244f9878e) (w 0x1ebc60987008a1f 0x1a06322851d8d52 0x1bbe32286430f61 0x14f430e81ff04f5)) (q (w 0x233c2d385a30bde 0x120c377847d064a 0x1bbc1928a570ae6 0xcdc28748838906) (w 0x14f41928b990c3a 0x280632287ac93bb 0x274251fc6430f9d 0x26dc4cc486f90de))))))) (q (q (q (q (q (q (w 0x2b2e46088cf06da 0x2ad256dc6450f5d 0x14ec4f74ab58a7a 0x169c49f85a90ae6) (w 0xaec28749ef8b9a 0x1eca578c32503fe 0x152427f8b198c8a 0x88c50086290c4a)) (q (w 0x1d122a4c83d15b6 0x7fc2874bbf8c8a 0x2f4e192862111ca 0x2bc25fec4930ddd) (w 0x28f45fe4c05956a 0x250c1b64c13864a 0x305620c848d12f6 0xdb422e88ab18a1))) (q (q (w 0x27bc4db823b0ae6 0xc944418c1312f6 0x269415a8d2492f7 0x142c1028c7b0b8a) (w 0x314429885270a56 0x13f4543883c93df 0x17142e08561061e 0x2b6c1928c7b132a)) (q (w 0x30ac5048b189857 0x220c65e89ef06de 0x103c55988ff1082 0x233c229845d064a) (w 0xc942ba8a1c985f 0x6e00d8688943b 0x14f42ce88e50a1d 0x2e0a344c3250bee)))) (q (q (q (w 0x15241a288370c8a 0x16942b08b19197a 0x187c15d850f0416 0x210450e86890bea) (w 0x103c5248ab311fe 0x25ec61788cf08ba 0xc944418c13182a 0x114c61785070b82)) (q (w 0x103c4678ab308ba 0x220c1928c1512f6 0x215437745499826 0x139c0bf87088d13) (w 0x1b440c383f500ca 0x1a2456a86430f2e 0x1524377848d092e 0x139e6098883064a))) (q (q (w 0x28fc21a84ff13f1 0xdb424686ee8a93 0x304c19283ad1566 0x2b5c1dc468989ce) (w 0x2a7456b497b93da 0x139c48583251826 0x1f0c2a487c893db 0x26544f687970f4a)) (q (w 0x2a74344890b0792 0x220c19286270c4a 0x215432184e71826 0x6a2a4cc13091a) (w 0x2ed450482af01c2 0x170458c84ff086a 0x12441dc86c90076 0x103c224845d08a6))))) (q (q (q (q (w 0x183431386250ff6 0x220c65e86ef064a 0x1c8c3b78a011082 0x1a243d7850709ce) (w 0x1a244bd85490c8a 0xc942a486ef153a 0x6e2738c131106 0x11746288c050c3d)) (q (w 0x26dc54e857306da 0x304c19286ef185e 0x1a2a070c01b09ce 0x123407042af8672) (w 0x152632187628893 0x2eda344c6430dd5 0x1a2e31284350266 0x1c224bdc6430f49))) (q (q (w 0x4f448489ed8c86 0x10d43458bb70d12 0x38460988548d17 0x1a2c2a444498892) (w 0x188451f82af050a 0x250c1e4897b132a 0x112454e84fb1216 0xe9400d80e1092e)) (q (w 0x18944418c1309ce 0x190c368401b864a 0xabe098897a81c3 0x24c4224c6430f2d) (w 0x1a244f680e1055e 0x6ec0de848313ae 0x6c27d8187036a 0x295c1e041bd864a)))) (q (q (q (w 0x15cc2b086290c4a 0x141c4308b1909fe 0x28042b38adb15fa 0x307c30f8c0518a2) (w 0xc945e985750a1e 0x6f400d86ef188a 0x107420d86ee837b 0x28f41b642af8036)) (q (w 0x6f422d83250ae6 0xd221e0c6ef055e 0x35cc03f84e785ca 0x2a241f883f508ee) (w 0x2e6430e8a9d056a 0xf0446089b7192e 0x116c52a850f183e 0x6c19286ef188a))) (q (q (w 0x213200dc2af037a 0xabc0de801b147a 0x2ff41b643c1864a 0x6c25f84c30782) (w 0x6e1578325037a 0x295c1c68dcf1511 0x19143bf41bd93a2 0x189c28c42af8036)) (q (w 0x16da1e0c4ff0c52 0x189c3128437051a 0x89c10f84f6851b 0x18a4312828d1296) (w 0xd741b987d90c1a 0xc9431486270782 0x13fc15786ef0b32 0x15cc2d1852f0a8e)))))) (q (q (q (q (q (w 0x260c65e8a57077a 0xc94314862509fe 0x87e15783a70dde 0x256c52b84a1149d) (w 0x87c58c85cf1422 0x1bbc00d83251082 0x87e5008adb0a0e 0x1714004804f1315)) (q (w 0x210415a82330a12 0x187419f855b0aae 0x12a426583c71c12 0x159c4178ad70bde) (w 0xc94181821f1566 0x2772027c6ef0036 0x87e37785a30bde 0x189c1a183450e71))) (q (q (w 0x295c65e8371197a 0x20f410f85731492 0x1bbc1928a01009e 0x144c5404f855e) (w 0xdb41ca852b03ee 0x187c159845b0b8a 0x82c5f08af10a1e 0x296c28585cf17ea)) (q (w 0x8ec417857314ae 0x13c298893f136e 0x13e377801b064a 0xabc03586450d51) (w 0x89e1878426843f 0xd1c4d9855b0d01 0x6c59b8325084e 0x20f415482a50012)))) (q (q (q (w 0x23944ca8269044e 0x1bbc19288ff0b42 0xb92113c04f0736 0x206c28782030aee) (w 0xd1c12285f3106e 0x168447284270c36 0xe6c377832511fe 0x2b6a113c227009e)) (q (w 0x21042ad828d9736 0xabc31484270622 0x1bbc19285a107f6 0x6c027839b166e) (w 0x2b6c50f8d5a86e7 0x186c12285c91746 0xdcc41e828b084e 0x189c3128227177e))) (q (q (w 0x2c64134839b055e 0xc9437785a1132a 0x143a113c04f11fe 0x2394113827904ee) (w 0x23fc37783250b42 0xd2c5004227809e 0x18a45cd884086e7 0x2acc56d83fb055e)) (q (w 0x13c37783250846 0x17bc5bc828c877b 0x10b41e788410c36 0xc943148227077a) (w 0xfec15786ef0036 0x89e027839b11fe 0x32f4157898306e5 0x2c6400d884108fa))))) (q (q (q (q (w 0x1854229845d0b82 0x142a146c6ef009e 0x114c559828d1856 0x87c30a842308ba) (w 0x23fc3778325044e 0x87e246804f809e 0x87e10f8289009d 0x13a113c3211149)) (q (w 0x130c56b428d9216 0x13c10f8325051a 0x26544888c98843f 0x6d421084fa851b) (w 0xdce1a3874c855f 0x39c07489ed0c86 0x120c224849701c2 0x353a1dec21f009e))) (q (q (w 0xef423643c1831e 0x120c2248627086a 0x28fa1dec04f043e 0x18a431283bd051a) (w 0x12341b684c30906 0xc94027821f17fa 0xa3610f897b074e 0x6e00d86430f0d)) (q (w 0x27b45da80e906e5 0x265451f897b09c6 0x112432187c90ada 0x130c24b80e10906) (w 0x13c5fe848d06da 0x87c00d828d064a 0x13e03483e28037 0x1a62d18a23084d)))) (q (q (q (w 0x29a2070c531131d 0x6c6ee421f8aea 0xc960338178851b 0x1b921dec9ab1bc1) (w 0x108600d875b11ae 0x26a221bc567084d 0x3772224c557078a 0x90431044778c0a)) (q (w 0x12862ba88d51c12 0x1f1a27bc18f1371 0xe4c29344ff9a72 0x119c0bb450f931e) (w 0x14661a286fc88cf 0x1f8a2a3c41d0b4d 0x291c0bc45498036 0x146414245a18dfa))) (q (q (w 0x1314671451998be 0x18a6228877a8c0b 0x123e4408af5091d 0x13ba340c3471b99) (w 0x292c09346898952 0x1c740188de50a32 0xcd419881590036 0x4a437e85190636)) (q (w 0x14646f2433183de 0x1a2e09486810dfa 0x13ec352840d18d1 0x1bf428c8b0d128a) (w 0x258c3c746ef8d02 0xbfc093815b0dde 0xc409485190036 0xa143c6868b03de)))))))) (q (q (q (q (q (q (q (w 0x1ce628c85a08ddf 0x1f663cb8c810159 0x146441bc06502f1 0x20f634081290dfa) (w 0x210634081290e71 0x20f44208b230149 0x3640ab815b0c42 0x1bbc3cd82ff024e)) (q (w 0xcc40f780310d16 0x2b2018c681050a 0x1c7412485790fb6 0x49a124c0d702ae) (w 0x11742f982491bca 0x187a124c1290a32 0xbc28c82491c06 0x92600d878f03de))) (q (q (w 0x924377c9630f35 0xcc43c686fd0a32 0x1e3c14280310d02 0x1e5a018c01b161a) (w 0x14644fe424984e6 0x188437747db8036 0x1f6c345812702b6 0x1a04198878d0a32)) (q (w 0x1e3c14281ef005e 0x56e018801b161a 0x55c05686150491 0x9a40f7802f01b2) (w 0x17cc30e86ee8493 0x1e3428c868b024e 0x2c343c781ef005e 0xc40ad82490036)))) (q (q (q (w 0xc614286810662 0xc20adc33519fd 0x25467e41ef836e 0x1c6c3c880e28493) (w 0x2922198c5190ed6 0x2c2c056468b80be 0x2c343c781b70d16 0x5a2377c6fd0066)) (q (w 0x162c07147db81a2 0x1bbc13482790f2e 0x1dac38d879100ca 0x1bbe37e801b0a32) (w 0xed41fd868b0149 0x2c343c781b70a32 0x1a04377801b0066 0x1e5c4b6877a8ddf))) (q (q (w 0x29441ec615082e 0x1541e3836d006a 0x34425488350456 0x1740b3816d01b2) (w 0x1bbc0ad878f0a32 0x6dc58680310026 0x5ac1ea8a488457 0x1c7406b884182ce)) (q (w 0x1bbc0ad81b70062 0x20f2115c22b0026 0x1740b680a50952 0x146406c80d70e3a) (w 0x8ac0178841036e 0x4c377815b0f1e 0xc60db8b0d0062 0x6dc28c868902d5))))) (q (q (q (q (w 0x1bbc0ad8b0d0f1e 0x10043ec422b8026 0x1dec27987d987f6 0x20f628c802f00fa) (w 0x23ba420c51909e5 0x1f643cb8097006a 0x1e43bd88410802 0x12a400d883d106a)) (q (w 0x35c38e805d02da 0x7bc11580d901a2 0x1e3c377815b0062 0xc600981b7161a) (w 0x7be3ca85eb0e95 0x80c2fb85bb0a51 0x2414454422b8416 0x8ae38e822b19de))) (q (q (w 0x16ec24883010bed 0x76c11d8bf1119e 0x2b9c18c82990456 0x1d042f4886d0f2e) (w 0xaec160422b8026 0x261442786a48583 0xc6c4d282c10e3a 0x17a443687970c4e)) (q (w 0x32c0ec46ef8dfa 0x23ec6268c8114f6 0x4a439c8c8b083a 0x1ce61a287970bd2) (w 0x29ec11a80091315 0x114c2e247d983be 0xc5402584170ba2 0xd6c1658260862b)))) (q (q (q (w 0x9cc165c6330c4e 0x8fc1218b970f2e 0x8643a08ae70a32 0x27ec1668cfa847f) (w 0x8d418a86a504e2 0x1d046168519047e 0x8fe00983450dfa 0xb3613482710cf1)) (q (w 0x30b457386ef0455 0x8fc00983450e82 0xc5601886c48457 0x291c36280310dc1) (w 0x1e4407188b7166a 0x1d0428c876b0e36 0xd1437e86330c4e 0x173c42e86798026))) (q (q (w 0x28444ad8741185a 0x17a4166822b185a 0xb3433c46ef8e82 0x20f63a088358bd2) (w 0x242c52483011885 0x31ec5c0857903b6 0x16ec41e879b16fe 0x30b418c82990dde)) (q (w 0x166411f87410026 0x14641158c490456 0x19e43cb422b8c4e 0x2b9c625892710ba) (w 0x1d042f482cd185a 0x8ac41a8738847f 0x1d046168ae7047e 0x32c4c542cd8026)))))) (q (q (q (q (q (w 0x1e6c2e785c50cf3 0x8fc1158317059a 0x8ae0098741185a 0xfec21583b50f1d) (w 0x9c449f86a5047f 0x33ea166c51904d2 0x1e5c166831799d6 0x1bf4115877b1642)) (q (w 0x189c28c8013068a 0x9f2115c74115ce 0x3772166c1dd03be 0x18ec6ee46ef8bf6) (w 0x1ce61158ddc8c77 0x13da41ac9570f19 0x22dc362483d84e6 0x12c442048558a32))) (q (q (w 0x230628c8a0a9107 0x14040ea832915dd 0x3ac0bb43298c82 0xbac17483290256) (w 0x1b1401886e11182 0x1dac38d8791107a 0x291c32087410a32 0x212a095cdcd0dfa)) (q (w 0x20f462d43298366 0x1e3c00d83450dfa 0x4ae3a080130256 0x4ac3a0827311a5) (w 0x1b8417683148257 0x215642a8740862b 0x21540188b350dc1 0x1d02018c01b0a32)))) (q (q (q (w 0x162c198485598ba 0x9cc00d8dcd0dfa 0x1ff4290895a8663 0x21542e78bf506d6) (w 0x19403a877b1182 0x1bf409587930662 0xc6018879b1b9a 0x6c2c5822b0d21)) (q (w 0xc601887990f1a 0x4ae37e851916e5 0x9cc0188a4701c5 0x1e446e686fd0036) (w 0x162c28c876b0e36 0xcc623488ba8063 0xc601882e71181 0x126a234c1df0c61))) (q (q (w 0x6e4247463188b6 0x142c1e28ab2891f 0x159c284855b136e 0x1c6e01887970a16) (w 0x159c30e85db0e39 0x14aa42ac0310f2e 0x14d4632820300d2 0x1e5c2b3831110aa)) (q (w 0x1a6009822d0062 0x20bc2b388ff0c41 0x142c28485351183 0x1c7419988548a6b) (w 0x1a438d48558026 0x1682034c5090a16 0x177c62845a18252 0x16861a285a08bbf))))) (q (q (q (q (w 0x24fa38dc5490d49 0x1c6c28c8c811ac2 0x177c17386850f1e 0x142c01887970a32) (w 0x177e00d80690a12 0xbf41a28a470255 0xc43cb8531117a 0x9ec03480130a12)) (q (w 0x4ae2ef81df03ba 0xd641ad832d0629 0x1e6c18ac7410a32 0x1a6095801b00d2) (w 0x1a4134823f0b51 0x142400d812b0a62 0x1a601887970a32 0x2102095c22b0c51))) (q (q (w 0x4ac20c878f07f6 0x1e3211fc0310f2e 0xfec28c85df9772 0x10dc3cd84190f1e) (w 0x16443ca812b082a 0x105601887970e72 0xce43cd84af047d 0x4c3c688830dc2)) (q (w 0x4ac20c878f07f6 0x4ae20a80310f2e 0x1e6409586030f19 0x8b410788548257) (w 0x32ec46a85cd105e 0x4c03480310f2e 0x4ac115823f9bba 0x377220ac77b0b2e)))) (q (q (q (w 0x165c11584151a3e 0x180439c44158ef6 0x8fc3ca46018f32 0x4ae095822b0c02) (w 0x1e5452989ff17e1 0x4ac2ca85910f26 0x105403480310f2e 0x4ae2c88ddc80d3)) (q (w 0x2fd2034c01b00d1 0xc43cb82e70a7a 0x15d45bf423f80d2 0x1a40188797066e) (w 0x173c03444158026 0x6c11588348c03 0x159c314c7950b22 0xc43cb86010c3a))) (q (q (w 0x16944468c9a8c03 0x2fd42e2820b08a6 0xd5a38dc5cf0a7a 0xc6c199871d047e) (w 0x146400d84150c02 0x14f43cb423f8026 0x17ec09544158062 0x1e6c28c889e8c03)) (q (w 0x1e3a39cc15b0dc2 0xbb4362849712ce 0x10540ad86e10e72 0x1e6c00d87410a32) (w 0x1e520adc013047e 0x141464444158c02 0x16542c887930f2a 0x1ce62ca8ddc8dc3))))))) (q (q (q (q (q (q (w 0x94241acae10761 0x8b42b58a5107a2 0x174c2e8871d06da 0x4c034822b106a) (w 0x14ec29e815b0a5e 0x1d040f585950f2e 0x8ac20a803110da 0x56e11f879b0036)) (q (w 0x10562ca8ae1162d 0x14f60f5859515c1 0x2d64377c6ef0f29 0x105438e8d150a7a) (w 0x1d04436859503d6 0x1e6c00d80690456 0x83c2978013047e 0x56e018879702b6))) (q (q (w 0x180220ac5950ffd 0x1414526453d8036 0x18a40ad80690f26 0x77c18a827a8c03) (w 0x8fc3cd801b03ba 0x168418c471d84d2 0x10523cac5190b43 0x320413487950432)) (q (w 0x80c29447958f2e 0x1a43c986010a0a 0x1e52300c62902b6 0x9a400d851911d2) (w 0x180400980310e3a 0x1a0452346298e82 0xa6465388d30d03 0x1d0413486010c52)))) (q (q (q (w 0x4c018879700d2 0x234c18a86808c03 0x1d0411f879b0036 0x10ac2ef878e862b) (w 0x6c28c85a907f6 0x1e5c18a82710d4a 0x56c11f879b0062 0x141445443158c02)) (q (w 0x177e0ee81df149a 0x1fbc28283931729 0x90c12685a08727 0xf3c28c83931152) (w 0x1bba1c9c5a90b4a 0x6c11586e10ad6 0x1a4009823f0f36 0x56c01887970b4a))) (q (q (w 0x25c42af456b8c02 0x1414287895d07d2 0xe4c2b588a90fde 0x16941e78013011e) (w 0xc543c985df0b52 0x1a411f815b0c02 0x1bba009c0310f2e 0x14cc3bd898d0b2e)) (q (w 0x1e4c00986a5182e 0x6c034822b062a 0xc43cb823f0f36 0xfc2009c60102b6) (w 0x6c1da4031878e 0x56e0998dac80d3 0x184a115c4e10e95 0x2a7211fc3230bfe))))) (q (q (q (q (w 0xc561fa83f7072a 0x1a0a1c9c8190f91 0x3772270c1490296 0xa322b5c01b07ba) (w 0x4f43b145a18b22 0x12a411f45a58f4a 0x93430c893a8bbf 0x18062f28ddc8bff)) (q (w 0x1ce2314c5e10031 0x6414646818036 0x112e26d844a8d4b 0x1f2a370c5691595) (w 0x16443c487c502c2 0x1bb20b0c5970b2a 0x6cc0d786d31672 0xd1c3a7846b15aa))) (q (q (w 0x2b4400d83450eca 0x15842ef8bb08ddf 0x9a413885a70d62 0x2b4437787d3175e) (w 0x6c1a2876508d6 0xd1469a86a48bbf 0x1f1469088088ddf 0x1f4c19186ef0b2a)) (q (w 0x1ecc1a2876508d6 0x347411046ef8bbe 0x1bbc0b0801b068a 0x8846b0882e8443) (w 0x1ecc00d846b0a62 0x356a110c6ef0bbe 0x12861a28ab30942 0x12a41348ad711d5)))) (q (q (q (w 0xed4700826107f6 0x7ac25087cb0446 0x57c11085090f8a 0x1d941a3874f08d6) (w 0x177c3d9801b068a 0x15620b0c6ef02c2 0x140a110c6210482 0xd1469f801902c2)) (q (w 0x1c2c09e87a682c3 0x1fac55944a182c2 0x33243e985a10f96 0x1c2c3b28acf0f9e) (w 0x311c00c846b02c2 0x1d940b0870b08d6 0x19c38545038f4e 0x11ac250817902c2))) (q (q (w 0x140c35881610e16 0x165c35241618eca 0x58669f81610f12 0x28ba250c62f04c5) (w 0x16241f14503878a 0x1686597831887c7 0x177e2e6820f105d 0x352a377c1af1169)) (q (w 0x2e4a38ecb610c06 0x57c1ac836d0636 0x32744398625137a 0x124c2358873109a) (w 0x18bc31282b082bf 0x1dee03380e28e83 0x13ba3c9c1e50e15 0x1e9c0cb87958962)))))) (q (q (q (q (q (w 0x1e4e0af87b30f26 0x127e3c9849f0dd9 0x10da3c9c8dd07e9 0x1eca3cdc5cd1572) (w 0x127c254815f09de 0xcdc38e415f88d6 0x127e4398d3f0666 0x9410282df03ed)) (q (w 0x1564295850885bf 0x156c2f884f907de 0x8b42b786210c3a 0x21cc69f849f0e3a) (w 0xbfc6a345f1993a 0x18b41a28b8f11c6 0x1d0c17382831a7e 0xb7c15380090be2))) (q (q (w 0x36a40af86030566 0x63c0938d4685bf 0xbb447145f1830e 0x49c1d088fc8e3b) (w 0x1ffc0c380e28fff 0x1db43cf862f0c4a 0x1c746a382df0e3e 0xa0c3168743171e)) (q (w 0x1e9413982b700ca 0x2bf40af860314ca 0x2cbc30e856d054e 0x21cc64e8da91476) (w 0x8c3f88112854f 0x21cc30e856d054e 0x2e3c38e8d47193a 0x18b40af86030e86)))) (q (q (q (w 0x36a45978a3b0506 0x23462b8a48854f 0x351c15380050012 0x21cc3168b8f0e3a) (w 0x36a43a18283193a 0x34fc1a2815f0c06 0x299403d8dfa854f 0x21cc3178b2f039e)) (q (w 0x8c410c8da900ca 0x34fc1538313193a 0x1943178852906b 0x1122420c2a70432) (w 0x14d42ef8a650592 0x3442087a50ace 0x180c4398835052e 0xc4c64e822d02be))) (q (q (w 0x1e9241acd3f054e 0x49c04e85df0cd6 0x343f480330be2 0x1414b80c5017e) (w 0x1e7c439862f0c4a 0x8b416f871f0eda 0x351c64e8d3f054e 0x1d0c41a8b8f0e3a)) (q (w 0x18b40af86031b52 0x1e9204ec0650506 0x2745978a6510a6 0x36a415382190626) (w 0x32744398d3f0c5e 0x276032815f0c06 0x1e7214bc0650941 0x351c153c6a70662))))) (q (q (q (q (w 0x21cc0c781931be2 0x2e3c0af860305bf 0x283c668817a8627 0x1240a880651086) (w 0xd0c14b82190632 0x9cc18980e282a3 0x1db43cf862f0c4a 0x1940af86030e3e)) (q (w 0x1341f54297971e 0x98c1348c64809b 0x156c2ab82190a12 0x18bc24f85df009a) (w 0x21cc64e856700ca 0x18544678088809b 0x173413481508113 0x188453284610112))) (q (q (w 0x27469f8303009a 0xa5c3d28567171e 0x21cc64e815f0c06 0x2e64703404d8626) (w 0x2762458cd08113 0x1d0c4118d4702f6 0x2e3c0328d3f0686 0x1e720a8c15f0c06)) (q (w 0x63c6f88d471096 0x240468151030e 0x21cc5c7804d000a 0x34fc1a2815f0c06) (w 0x5463128802809b 0x37e46f884c70f39 0x27e050809e852f 0x15541bc842707e9)))) (q (q (q (w 0x3644294852b0aa2 0x98c20a80750f42 0x180c64e88730c5e 0x7945c7804d02be) (w 0xd543ce43138432 0xfae0c38df91be2 0x292461c83d51725 0x327445b8d47120a)) (q (w 0x21cc0f283eb009a 0x10560af86030f4a 0xfdc2fb85d911e5 0x1e7c3a044a198ae) (w 0x180c2aac71f0eda 0x17c60f28b8f02be 0x364425080a10829 0xc4c0268c9d0be2))) (q (q (w 0x30d443981e507d6 0x80c0af860304fe 0x286134827d041e 0x168213ec41711e9) (w 0x9f427c80090d36 0x11841e3850906da 0x2c4c57b861d0ab2 0x9fc050822d0ade)) (q (w 0x13464e88731a7e 0x2860af86030e86 0x18bc31282b11b21 0x180c38f876d0f3e) (w 0x9a40f28b8f02be 0xfdc29085088563 0xac4467882f1072 0x188453284610112))))))))) (q (q (q (q (q (q (q (q (w 0x34fc1f580a10ace 0x7940268c9d10e6 0xd62044c15f0c06 0x22418d83391bf2) (w 0x21cc69f862504d2 0x2260af860303ca 0x85c0198bf30d4d 0x15b452440a185fe)) (q (w 0x1fac52442179732 0x99403386a70563 0xb6c2d787e51b22 0x351c245878d19a2) (w 0x2de43d28273107a 0x3274316862f0c4a 0x2240f28b8f009a 0x57c301874303d6))) (q (q (w 0x394462431390e6 0x16bc28d44158c5a 0x7ac316862f05b6 0x14bc20a8d47013a) (w 0x7ac0f28b8f0626 0x2760af86030e86 0xa9e0c98df1054d 0xfec20083f71b21)) (q (w 0x18946f883b5009a 0xc4e0af860303ca 0x1894198877b0d4d 0x1db43cf88730c5e) (w 0x9cc0f28b8f0e3e 0x57c30183130f3a 0x1a9c4108d90882b 0x39441189a300ea)))) (q (q (q (w 0x2e3c02684151a8e 0xc4c3ce874303ca 0x1a9a026c15f0c06 0x64c14b8d471176) (w 0x7945c78873031e 0x57c30183130f3a 0x127c213404d809a 0x159c2e68ab918ca)) (q (w 0x2743d0804d0f4a 0x57c3018c9d10e6 0xfa42ab404d8112 0x127c63285090892) (w 0x159c2e68ab9084e 0x1340448c9d10e6 0x14242488140813b 0x1d415380e28283))) (q (q (w 0x21cc31781411b22 0x1c7c3b6879f193a 0x2e3c41e8d4704e6 0x189404e87a503ca) (w 0x5060af86030e86 0x7ec0508b711a95 0x18bc1cb837b042e 0x22464e88731a7e)) (q (w 0x20f46a38509009a 0x7ac6118d910c4a 0x1e9413987430f42 0x2e3c0af8603013a) (w 0x1e92044c14103ca 0x57c301809d02a2 0x79416f8b8e8143 0x2e3a0a0c15f0c06))))) (q (q (q (q (w 0x1e9413981e50aaa 0x57c3018141013a 0xbb424b8d46813b 0x180c3a181410142) (w 0x22b43ce40a182be 0xe0440f8cd10142 0x224289809d1b22 0x180c316804d06de)) (q (w 0xd0c0f28b8f02be 0x23fc46c404d9a7e 0x2763ef8ddc8113 0x3504364818f0e01) (w 0x5062f180188143 0x4420a8c3c5174d 0x1bea0afca571492 0x1c044c987091c1e))) (q (q (w 0x7ee4c9870083cb 0x85e2018bc30f61 0x1d6214bc58b0f61 0x182c3ce42a78c6a) (w 0xc4e4f3877e85bf 0x1d6a1bdc51d0eb5 0x22a1f4c8971af6 0x22a2045c13108ce)) (q (w 0x1c242988c51129a 0x9a40a0804715de 0xb9c306808b06b2 0x1c12023c89f065a) (w 0x6c2f380470116 0x1d14694873e808f 0x314424883008117 0x76c0ef8a550ba2)))) (q (q (q (w 0x105625788288807 0x109e2f583430e8a 0x24ba230cad10475 0x1bd46068179161a) (w 0x19aa233c4650bd6 0x1bd4319846702ea 0x1d343a3870f0e7a 0x17ac2328ae708c2)) (q (w 0x1cfc2098c9288cf 0x1740dd8c3d093f 0x5ec19a8075125e 0x1bd436d842708ce) (w 0x11c2f5801b0686 0x22a413480e2866b 0x1bd430686330a62 0x14143a3870f0e7a))) (q (q (w 0x17ac2328ae70282 0x109c335874c884f 0x1c3c39e86f50c66 0x19aa213c5eb0e8e) (w 0x1c3c39e86f50c66 0x2632233c5eb0e8e 0x1d3437989c7124e 0x2c5c692853908ce)) (q (w 0x2b9c0a0860d084e 0x1cfa213c5eb08ca 0x119e4978075188a 0x87457980ed02ed) (w 0xc9c195801503aa 0x2dbc3a5801586b2 0x1cf42f381410c66 0x1d3413987470e1e)))))) (q (q (q (q (q (w 0x8762328ae70bd6 0x1cf42f386330029 0x9cc2f587470e1e 0x15f41e985bc802b) (w 0xd640a480c106da 0x73c2e384571946 0x2f1c4b88a590462 0x7cc00a81ef0a0a)) (q (w 0x1c4139873f043a 0x14e4233874d00ea 0x2b9c0a0860d03fa 0x374a00ac5eb08ca) (w 0x2e44222838506d6 0xc620a4c14b0292 0x1d439f81490fb2 0x141453d829900ca))) (q (q (w 0x5457d8663162e 0x1bd436d8ae7084e 0xd0c0a085eb08ca 0x56023801b066a) (w 0x7c42918d11179d 0x31c172414997c2 0x7f614a899f0297 0x59a0a5c5bf0295)) (q (w 0x47408d81711656 0x44638a811100b6 0x104c0428b6502dd 0x30c24d8c8d15ea) (w 0x44400480fb0176 0xa46b8839506da 0x2ee2e285d10a56 0xa46b8811102bd)))) (q (q (q (w 0x14e405d829f0a56 0xb942dd85f68053 0x14e40a580290223 0x2f840fe83411a4a) (w 0x32343ad40298292 0xc6c42786110d3e 0x17142e485ef0176 0x119417286f7018e)) (q (w 0x1d7c2f5873b0282 0x29e41fc40bb8bce 0x17ac171873a823b 0x19408e8d308293) (w 0x444290827301c6 0x16ec62887630292 0x17ac39d86330176 0x1d743a987130dee))) (q (q (w 0x504282876109fa 0x1a7a05dc5e70ebe 0x258c3ad8c8d1346 0x1cec05d82fb1816) (w 0x11c36e86f70bd6 0x2ee00d8465002a 0x1d6c257886507ed 0x194033869f101e)) (q (w 0x272c3aa411182f6 0x125c20a875a823b 0x119408e81111816 0x14143b084fd0dee) (w 0x4462f3875f0282 0x11841fd87f30eb5 0x149408887630476 0x119400d80290176))))) (q (q (q (q (w 0x17ac39d860d0282 0x11c36e85e70ebe 0x3142014c0150dee 0x1d6a05dc2f50ba6) (w 0x2d8c11d84611ac2 0x38a088c95f0176 0x1d4c38986f71a62 0x1d6a08ec2730eba)) (q (w 0x19c34f880f12c6 0x1d4c389863301c6 0x1bdc3b182730eba 0x1cec2f3875f0222) (w 0x1d8c08e81410bd6 0x1d7c36e80290222 0x18cc00d80150e76 0x11c2f381410bd6))) (q (q (w 0x239c24b86cc802b 0x179c31389630f5a 0x126a014c5e70e0a 0x24fc22e888d0512) (w 0x225c700404798a2 0x354401487c68223 0xf141fb40298bce 0x42c23c411d87f2)) (q (w 0x1e5a085c3810882 0xcc435641499262 0x29c01781c08297 0x24ac21040a78152) (w 0x7f63168ba482bf 0x99c13282731a59 0xa661a1880a843b 0x379a193ccab0f39)))) (q (q (q (w 0x13ac1a28df10c0e 0x52c367432b9016 0xd14383818f0326 0x52e19583271016) (w 0x6745ae83310d4d 0xfaa19ac6e30332 0x181c19a8339068a 0x202c19583270296)) (q (w 0xcd62e785c08297 0x2ca1f5c36b10b1 0x6b433240b384f2 0x10860dd8604882b) (w 0x208a213c597099d 0x31ac4a84457831e 0x128632083b488cf 0x11ba267c5e30d21))) (q (q (w 0x179c4f445558bc6 0x1686321883c8afb 0x127213ec36904f9 0x15cc310449d8322) (w 0x2e61b080b88b5f 0x254a091c1b70245 0x6dc1d145bd9b7e 0x106c03f83f48747)) (q (w 0xd6600d83588b7f 0x28ca11fc63f047d 0xe042de45f18322 0x180e46d89ee8b7b) (w 0x229a0a5c14b110d 0x100e5cb893f0806 0x1d4a302c5390a0d 0x202a304c7730c12))))))) (q (q (q (q (q (q (w 0x3d40fe460d868a 0x34ac69185cf0b8a 0x18344438299193a 0xcdc1998bce83fb) (w 0x187c1e98b7e8c23 0x14dc308836d0c6b 0x7da31fc5cf0a72 0x8d438d852b0006)) (q (w 0xdb4416857f072a 0x2dfc33c83d30632 0x173c23282990c3e 0x218428384530c7e) (w 0x8d664e888703fa 0x8d430882ff121d 0x141c229863f17ea 0x3274316843110c2))) (q (q (w 0x183423288870532 0x3274443883303fa 0x8d6308861e83fb 0x15fe38386070dfd) (w 0x183617386251191 0x183463d84cb03d9 0x18fc5fa8a570906 0x202c43085cf0a0e)) (q (w 0x4c4438d9b0296 0x52e64e829903fa 0x7f65a780271ad9 0xa663ee8ac307e9) (w 0x18363da896f0f39 0x13e1ed8bf7009d 0x18fe38285e70df9 0x1f343568a430f5d)))) (q (q (q (w 0x1b643ac4641904a 0x198e3ad86438ece 0x13c35446418c82 0x13e3d7877f0e02) (w 0x19962f380290ebd 0x26a2335cd8b0eb5 0x345c2d146798b06 0x245c2b484490b4e)) (q (w 0x1a462fe87508893 0x1a6e36380e50e85 0x1d5238ecd0f02d5 0x1d0637d877d027a) (w 0x1d8a3c6cbf7094d 0x1aaa3ecc7a51026 0x30dc11947dd9c26 0x110415085c68fcb))) (q (q (w 0x1f663ec87b09007 0x1f1a40fc83f0f51 0x934449482192ea 0x20a64308c7b132a) (w 0x20d60c3816d1b09 0xf6226ec0e509b9 0x17a43af43d99ac2 0x260437348398e76)) (q (w 0x31ec1268994907b 0x21063ec8708907f 0x1b22421cc290f39 0xc8c60d485388ae) (w 0x21665d787b490ab 0x1c02429c8530e89 0x12bc3c548659842 0x1cfc45b86c290db))))) (q (q (q (q (w 0x1c2403a878690e7 0x215600d88549107 0x21dc36e832d0ecd 0x7ac34888ae90ef) (w 0x21b43be44ff89fe 0x221c1878c7a90db 0x74405804d0296 0xbb42458b5c911b)) (q (w 0xa74571832b1416 0xc9c405804d0296 0x2234026429d8906 0x13463d8886864f) (w 0x285c2e781ec911b 0xc9c51e888d08b6 0x120c187829d19ee 0x134405814b110e))) (q (q (w 0x155c58d855e853b 0x106c48e85be864f 0x28c42ad44d589aa 0x16fe0c88d4e8abf) (w 0x2b62446c0651045 0x113244fc45b11fe 0x7741608543145a 0x1e7443c86e2914f)) (q (w 0x213450b84a90c16 0x1b7443c875a915b 0x213450b84a9115a 0xd9c4858a96915b) (w 0xe7c5fa48af915a 0x35ac07489e8916b 0x153c5f083f11a92 0xe54243828512b6)))) (q (q (q (w 0x360c24c8d430736 0x327c405896b0ade 0x173c3168b7f115e 0x22be4568369009a) (w 0x5940568b671251 0x19b4105833f02c6 0x325c173831b009a 0xb9c0af41638c32)) (q (w 0x218c5b3415f8926 0x58c19e815f030e 0x12641cd84930742 0x57e45788ad0952) (w 0x33d4372819d0d51 0x22b40af88b482c7 0xa120afc83b009a 0x10043b141658916))) (q (q (w 0x22b62e98baa8c33 0x32441948af864e 0xb7c33540c98196 0x2dec065cd43034e) (w 0xbe46a188b59a92 0x242c5248c7b0636 0x1344ca880b0ada 0x22d245ec83b02be)) (q (w 0x242c6a18c7b0636 0x2654405856d1492 0x22d641d815f009a 0xb41b789bf1a99) (w 0x309c6c781d300fa 0x353c0738d6b109e 0xd1c17180cb1986 0x350c6c188b5053e)))))) (q (q (q (q (q (w 0x13f41b684531066 0xe7c29c8209042a 0x22f45fa85410a5e 0x292452b890b050a) (w 0x31ec18d862d0c4a 0x2654405856d0ace 0x8260af804d1076 0x19b4160839f114d)) (q (w 0x31ec40585670412 0x57c41d883f132a 0x23dc2e2415f809a 0x2e52104c5d715fa) (w 0x8261048893179e 0x240210ac2170769 0xb8e1bb88cf1b82 0x16be50b85af06d9))) (q (q (w 0x240a2ebcbd70dad 0xa2c4b9462593b2 0x1a6411188be9077 0x171a427c065170a) (w 0xa7c220810b0a0e 0x1bdc2c8884e914f 0x213e3838343114e 0x213457a85d70e19)) (q (w 0x18fc4ed84930952 0x227a2ebc7090906 0x269c67948b58a62 0x2bd436b832d092e) (w 0x213445a87090e1a 0xa442eb863a917b 0x125c4d342918e12 0x260c54486fa8baf)))) (q (q (q (w 0x120c47f8a9d0dfa 0x1c2c45e87050dfe 0x266c43a8ddc8c77 0x1445c4836b1562) (w 0x120c31f863b0b5a 0x27c237ec90b117a 0x2e2425486fd0b92 0x14457a86d70e1a)) (q (w 0xa4431d85ad109a 0x21345c4870d0c76 0x1aac27286a280a3 0x18ee5d187068523) (w 0x1b5e3b185850ec1 0x12fe26184bf040d 0x1d640988c090db9 0xbb436346fd97da))) (q (q (w 0x22fe05f8168917b 0x2326384818b0dd5 0x2a321f1c3a707c5 0x145be48d586ee) (w 0x8862b7822091af 0x1ff603287fd1241 0x86411186550d59 0x195613183430d3e)) (q (w 0x23665cb83cf127d 0x222a370c36b0dc1 0x36c2445c36d119e 0x112437948e38a0a) (w 0xd6c330866a91df 0xb446ee46618036 0x68436448f38446 0x66437248f58d6a))))) (q (q (q (q (w 0x2c2372c8f5034e 0x103c55540b18722 0x7ac2ca851e8723 0x23de05086d88a3f) (w 0x23b45cb820317e1 0x29244858c4291fb 0x64c38449018b9e 0x2c2409c49098d5e)) (q (w 0x243e21b882e8273 0x244603d80ff0309 0x15c06d82bf02d9 0x4f4253491d8012) (w 0x1dee138877a9253 0x1c2c3cc89e10da5 0x1ef450187908e17 0x134288850d0f3e))) (q (q (w 0x14462ca89348a1b 0x1c223c8cadd1925 0x2723ccc6af00ce 0x2b34524409d8036) (w 0x24ae15c82b515fa 0x25da31ac5cf0c69 0x25da49dc8ff078e 0x24ec30d83cf0792)) (q (w 0x24ac1548a490b9e 0x134c1bd492b800a 0x23c444888410caa 0x2da462887fd1036) (w 0x17dc4ad85070a42 0xdac1a182fb068e 0x21643ad437b875a 0xa140148ddc8cab)))) (q (q (q (w 0x195432187fd97d6 0x1f409180a68cab 0xd02053c26911e2 0x20d4017812390c6) (w 0x29c32a81871036 0x16ec2f789910b46 0xf241e58cdb06f6 0x57c00d8977075a)) (q (w 0xa541a1892b068e 0x29e08282fb05ca 0x2aec29c8251000d 0x6c32086550636) (w 0xc11b881b02be 0xd0c49582830686 0xd1c08282e5052a 0x8de478827f05f6))) (q (q (w 0x8cc2fb81db0739 0x23842ad8a27171a 0x233c1e883cf046e 0xc0538411078a) (w 0xbec08282e50686 0xeb447040a786d6 0x20d41348654846f 0x25dc1e483cb0b4e)) (q (w 0x142c4c88543081e 0xd0c66d83670036 0xeb40a8897684a3 0xad411985f704a2) (w 0xaa40ee81df0572 0xd1c0af8005014e 0x414172892b0006 0x29e524834305f6)))))))) (q (q (q (q (q (q (w 0x29e053893b1491 0x29c01580251665 0x29e63f87c68057 0x1d6c3d88c7f0f69) (w 0x16944f086d0820b 0x57c14642518e12 0xae60af809c84ff 0x14c455d437b8686)) (q (w 0x12841fd889c873b 0xf143f38d50878b 0xf161a1828501ce 0x1c243d88a5d0da1) (w 0x1a7c63f86b28c83 0x16f4223465589a6 0x26440fa80031ac6 0x10bc03e83f8888f))) (q (q (w 0x126c1b583b913a2 0x14dc1c280030056 0xee61ce84471576 0x36c47888e902dd) (w 0x336c00d82e5052a 0x61c49d848d0686 0x17d41a38871037e 0x313424b8005073a)) (q (w 0x242c56e89770796 0xe140fa8b6d0772 0x2b7444e80231576 0xe140fa8b6d0772) (w 0x1c242d28640837f 0x10be1a380a08773 0x1c2435785a50649 0x24222dec15f057a)))) (q (q (q (w 0x6c20d85bd057a 0x6fc0a0834702be 0xe742238343050a 0xaf41dc82848b7b) (w 0x16f41dcc02b0142 0x5041a3815f0036 0x111c1a18285037e 0x5041dc45bd873a)) (q (w 0x57c0df8347050a 0x6c1ce84470686 0x504555890a8283 0x26440df850b0b7a) (w 0x1ff45dd4141870a 0xa140af801b1bba 0x266c27d818717d6 0x25dc0a08493153a))) (q (q (w 0x6fe2e885cf0826 0x504249899b0e69 0x12340028445037e 0x2f141d28976837f) (w 0x24c419286950836 0xa140af813d0e16 0x1bf464689ba873b 0x222413f43b982ee)) (q (w 0x1e8220dc1bf0282 0x6fc0a08705073a 0x165420d41bf892e 0xee437b41bf837e) (w 0x6fe24b81bf1816 0x6fc0c38791134d 0xd0c2418347092e 0x1c3447386d4837f))))) (q (q (q (q (w 0x33243d0439d8f52 0x106e33282848773 0x6f21dcc3b90e09 0x28f424d836b1566) (w 0x1bdc24e8758888f 0x6fc00d86bf0eb6 0xe7439c83b88b7b 0xd1c223841b0b7a)) (q (w 0xa14015815f085e 0x6fc0a0801b0686 0x3044499884e873b 0x262466d80db02d2) (w 0x10bc55e85070686 0x20c0e18aab0796 0x122c243890d00ca 0x2bb4593897714ae))) (q (q (w 0x43c1c189071696 0x6fc0a08005073a 0xe742078a56873b 0x1eb42f387388797) (w 0xac21783b502be 0xfec1e58343050a 0x6fc0a0801b073a 0xe743fb8068873b)) (q (w 0x19543ec43cb8282 0x295c48683c9132a 0x25dc243888f00ca 0x1a41fd83470ff2) (w 0xa140878383120e 0x6fc2f386290686 0xe741bd83cb073a 0xd0c0af43838282)))) (q (q (q (w 0x43e0878aec8797 0xf146c6444780fa 0xa142f386cd0ebe 0x111c015837b1af2) (w 0x1f41ce81bf0282 0x1c0203ec3830686 0x1aa408780830ef6 0x1dbc3ef801b088e)) (q (w 0x1f439181410f56 0xdea087c39d037e 0x1eb4087878f0bce 0x5041ce81bf00fa) (w 0x10bc245802a80fb 0x1d6a015c1bf00fa 0x17f436a407d85be 0x12c2ad410f8d8e))) (q (q (w 0x385c6c241418766 0x269c24b8d84837f 0x164025805485bf 0x15603c88fb075e) (w 0x8fa02cc01b08a1 0x8fe5d784f30b36 0x1b8a1bdc36f09b1 0x1dc0c243838c16)) (q (w 0x1fc418439d828a 0x85e2418216878b 0xb1c37984fd1c15 0xf6c00e8a810a8a) (w 0x121c23e85e50032 0x10be16385eb0026 0x141452b88ad11dd 0xe1c56044478f9a)))))) (q (q (q (q (w 0x1b62228c7ef16de 0x10bc22387af1862 0x121c241801d1502 0x14c4228847d0916) (w 0x17ac00985e50032 0x2eba217c3db058e 0x2a043d482691146 0xf6c217801d0f3a)) (q (w 0x11f424584870906 0x17ac00985e50032 0x29bc3c5442f858e 0x1b0c44f877d1502) (w 0x122c24384830efe 0x295a223c53108fa 0x236452b44519552 0x1144223842f09b3))) (q (q (w 0x6416385eb0026 0x2f3c476442f8bca 0xb1c1a4444797a2 0x166e627852889e7) (w 0x16f648b8a1106d9 0x1372314c11d06d9 0x271c54e44dd8322 0x741c083f1139e)) (q (w 0x120c3d643f191fe 0x18cc31388f28c83 0xcd43e382690c5a 0x640448e0d0a0e) (w 0xb1c21785e90bca 0x31647048dc88cab 0xc0c47f8a570caa 0xb1c2f58013003a)))) (q (w 0x295a32ac5e50032 0x37a438246659276 0xb8c48683f50102 0x10ec46786650cf6) (w 0x7432a84310882 0x17ac00984a914e2 0x10bc2f485e50032 0x2e3858e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14362787926),(10,47757182096774669063897120),(12,16241320050),(13,129),(14,133605495595214),(15,109962371203209),(19,127008760782983),(20,623991300930377597442297651232),(21,13893034119),(24,995409880751382726),(27,900811744359817350),(31,262466865186225991416331493382),(35,8892371092702020108440),(37,114363102224523),(38,1982587),(39,579423645832226594168253448272),(40,1013431425616298014),(42,936862535705043083),(44,8188248143),(48,544755278406032920444406988938),(49,435806883542358030672054009992),(52,6510215200),(62,123157785567328),(68,16175046832),(69,554659403994738371469517439008),(78,131956831371382),(79,66498631664601462463430801),(80,123155906756641),(83,9298194903193161785376),(88,136128400686889749762659555718424179056646),(89,8892371075658583056529),(90,21269879245223012960270768591127855118),(91,282270278373146871828672757766),(92,2028471242300489109506482273075206),(93,1094507216105824437),(94,8117414157133615882380),(99,1728663),(100,139104529637523),(101,1008908581313929249),(112,8892371099301103386824),(113,2596420806301637274700660959600654),(128,716156463526002742),(130,9298240000217968279584),(133,8966158069548157690003),(135,138548666654744),(136,9298167905236642701344),(142,113813212414094),(145,623984650916158647625929859208),(149,70376932425835),(150,65427452166176),(151,265729972281516046),(154,76473487400254785128300658),(156,133606435250380),(159,122407096840672632358789126),(160,1062978718636040331),(163,86871888756769),(164,72543444887762050702589977),(165,15704932475),(166,8855279415932480438384),(167,72543186845076880935141488),(168,129206643695786),(173,549489186278031389),(175,1523835),(176,16241868914),(177,123155772473377),(178,12483502166),(187,17594266632214),(188,17594266632206),(189,17594266599438),(190,117655663566870),(196,409857804741091353),(202,436892596644823057),(207,1135035762783256687),(210,1094503917571096749),(222,1053968770602229964),(223,118208104464417),(228,549504033443430435),(229,9297996736012726255648),(230,69823804974949733592563880),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,99515601338502),(240,194621209362531),(242,76171182081796595423379486),(243,255045873673483131460744527882),(246,9335151502765642449052),(247,1053959972763656298),(251,100066833784966),(252,64877025181766),(253,1135030262003638302),(254,8523413693781327339702),(255,1139543210836074669),(259,128108608520396),(260,76473524199149199772975272),(266,72543814246043469027745824),(267,1080982121894510673),(270,8855491099955353141262),(271,1139543211641249949),(272,1139539913509404845),(274,4353683833213707083801),(275,517946396431851546),(276,10994736881380184383498),(277,70728875476679835796291610),(281,102266125508746),(282,9335151504415446753448),(283,8670987641972487307402),(285,132506654998701),(286,60482389129095748591603422651593867307),(287,38690238422646651359813664),(291,963870386419859479),(292,63172277740117775260721295),(296,8855274911782895747159),(314,8744815161659289624774),(318,1040445326866129038),(319,12483215470),(320,5301944337),(322,14362820694),(323,995357646566055968),(324,132506252378321),(326,8188248174),(327,20273039378020927273554197639621591080),(328,69520835334965726346870798),(331,131956428628064),(332,1067469673812541582),(334,15705235579),(337,837769598330101906),(338,1089973376620331187),(339,56220363837385567313018912),(340,1089973376486105234),(343,1013430876665798801),(344,1058459722154385550),(348,131956831895670),(350,70376932425841),(352,15570804917),(354,73751411801025943633633427),(356,1139545412074086607),(357,535958595448422432),(358,16107610289),(360,4612221979222329393194),(367,10604478497),(369,1085489014217596983),(377,18278953995427402765298726676537360418),(379,8154253602084701175944),(390,806211407468380186),(393,8265069173412978974752),(394,121509995208846),(395,4390680904153226805279),(402,17594266632209),(403,1058470170803470504),(404,1139534414675697817),(405,128651115634721),(407,2515266397298923014271456770277404),(408,139103321661585),(410,139104530219218),(421,1085494518957654222),(425,139104127639777),(426,1139534413400637597),(428,4026925088),(434,14942313105852063088706),(441,131952066560054),(442,98531808189608669443899464),(445,896269657999597593),(447,9335151509361906786461),(449,85770161840156),(453,8486470663288824971407),(454,126458200121478),(456,1085496716705767622),(457,8855491059270000443406),(460,109412682498185),(462,5903674262249538723979),(465,596734554919356978718689050764),(468,1139544311152943261),(469,12175328519691929477130),(472,1099011915513610422),(474,70375254392864),(476,8486213911373840605216),(478,8634112156677160960014),(480,47834057662489),(482,8523364149783822516369),(485,1499259),(492,584374197026853168677045149728),(494,12214722614),(496,495439944778072134),(497,4169446095851635728398),(498,495439944778039310),(499,495439394686681102),(500,76170960720867712788824160),(501,9335147007963584798933),(504,133606166733015),(510,4722803382066581446688),(513,623995230935757860118138847377),(514,4169428079254035374094),(521,123709286916303),(522,8117283551094550700171),(523,116562259992721),(525,76170813101868129843077152),(528,8301958157414907936913),(531,43435675926559),(535,1085494511775735863),(539,9335137998013873062076),(540,12470512451469814947858),(547,1085494515870302376),(548,8892389113699075989684),(549,1010197762295234404173017006112),(550,1139544312159985846),(551,409871000759697439),(552,132506655056079),(555,30238650343438),(560,132506655137965),(563,72543445221097700750196848),(564,1139542662825083061),(565,16241279009),(566,64877025181718),(567,64877025083414),(568,531472590289027094),(571,576525631207882811),(576,43432857034778),(583,132506251927705),(590,38689980096168726517506073),(591,68009899592553247575490614),(592,62128917184544),(593,601692661014597147454121156634),(594,38690127670121315522838554),(595,549489187821797402),(603,1022375945392742442),(604,123315045737123898500644930),(605,101713415995440),(607,1139538814333362397),(608,8188248177),(614,53332488618016),(615,576523981604741207),(616,1058456975589851235),(617,62128916791313),(618,76170628602887901772218513),(619,73446855664506345412321311),(620,132506655056048),(621,576514083919568928),(622,436879402505289753),(623,517964540790104138),(624,8855279414832968810608),(625,517963990765395993),(626,463918595744325646),(627,6863017555619065610390),(628,43432857034774),(630,68727396524142),(631,6510313504),(632,1035914782559182865),(633,12483543095),(634,576527829895405623),(635,576490992094666777),(636,121509860958346),(639,1135033562149380135),(640,14942159955973921456143),(641,7564079388915934544008),(643,15705358563),(644,16242229475),(645,16242262243),(646,133055269224549),(647,8560329705974331482318),(648,563014831520358491),(650,1139543208419901470),(652,14362001441),(654,70730425300448741004107824),(655,531481387455791159),(665,1085494517279621265),(666,9335142504913243177129),(670,8389574763),(671,1085494518957547689),(672,626471110460881253114662166680),(675,1085497266461343889),(676,3758358545),(677,4612194984015260409915),(678,1053965467771551777),(682,63227757641750),(686,1139544312159944886),(687,8707921659766699933834),(689,355801964828868625),(690,436879402505281550),(693,100063746375734),(696,53330005327897),(699,83015275634702),(701,76171182140358783877128334),(702,56630687948822),(703,128653464657950),(704,9298244509318241714380),(707,517963990765592607),(717,1044962122311057585),(720,62126098210841),(722,1080966172666748955),(725,1080977166776877137),(727,9335137985368885264541),(730,950361788171845811),(734,1094503917235536042),(735,436896997912600601),(742,1139543212648169648),(747,123705662603297),(750,1139545409590984885),(751,1139543212648169641),(758,15053079155181659799606),(760,35667481079691416485224473),(767,130307833176253),(768,576527830231138359),(769,626471413245770007481182470342),(770,128658498674857),(772,128655343706179),(774,9298167889842808930400),(776,1139535512979595432),(778,132505379938449),(780,8855274878243026100282),(786,123709487816849),(788,954876933879414926),(789,127007486189734),(792,1008927826928795800),(794,139104530047164),(795,134706416558269),(796,43432789884945),(797,70727989974399908315381774),(799,1035945572643561502),(800,126458266435680),(801,1135009367188783136),(803,14351864145614343323654),(804,8671005660219421343883),(805,1085491220019667089),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,1090003058869862432),(811,1139540463197847709),(812,3187015),(813,100066228912182),(814,12416065568),(816,8264979098123842814000),(817,1135030263882399776),(819,517963990765592601),(820,711649014735487006),(821,1008908581313396769),(822,1139544308468514984),(823,15052993570294320398402),(824,3285347),(826,1139539913509298381),(828,76171182131347189663367340),(829,1035908187906162790),(830,3285357),(831,1085494518890487981),(832,8188248167),(833,1080944184179867760),(834,132506923622625),(835,5756041752418271895585),(836,14831853600),(837,86321931624589),(838,1053922586415644778),(839,391843406298734618),(840,1135007169910628406),(841,7583645734),(843,72846303590546747498651680),(845,819738701105192983),(850,133049095176302),(861,810742502202212376),(875,1080992565912526906),(876,68725987041312),(880,1085496717175546061),(882,123155772538913),(887,1013430875927601309),(889,9298244509318174752950),(894,837756402578743323),(904,819735405792378934),(906,837749804301860922),(908,927821796849270862),(909,1139544312562204841),(910,623988277582909994478114914452),(912,80273610948698),(914,1008886590141939808),(916,113261912383542),(918,436899197137412125),(920,70376462573671),(928,927843788423544859),(939,1085491220086784157),(957,316945899206742823687642406929),(966,554659401781048008485229969434),(968,123708950970525),(969,7674777890844095938602),(970,53332421115933),(972,1080950781652107279),(973,1139543212648005808),(1002,508960089509019718),(1003,131956832059503),(1005,66496823744058005826723980),(1006,1035927979517992976),(1007,16108011631),(1008,495422350108647441),(1009,70372502536209),(1010,6863008549520195027115),(1011,409860003831472150),(1012,770202407363797126),(1013,1058459725644046478),(1014,8264979067335235330075),(1015,1094503917638443206),(1016,14430077081),(1017,6510215199),(1018,1035930175721955355),(1020,8855148803293056737310),(1021,14228791499),(1023,66800678634040638034854036),(1024,64685132227683028017020978),(1025,1094498968694907027),(1026,1080949679992873053),(1027,1080949679992578107),(1028,8892371028374414917664),(1029,15704998011),(1030,131957100691567),(1031,123708950945937),(1032,409860003831472142),(1033,436899195593678862),(1034,7489927593560938135594),(1035,1035951071812124711),(1036,58827831902222),(1037,123155906691105),(1038,1094477525801844870),(1039,1135035757279961163),(1040,1135033562149388407),(1041,247715573772001294),(1042,58827899101234),(1043,68727396507755),(1044,9335147000266063511720),(1045,102266997989522),(1046,139104596893867),(1047,1139543212648366288),(1048,1040449725315334286),(1049,139104530088114),(1051,78617229123610),(1052,1035930181091385402),(1053,4612203982416274448413),(1054,1035927980323299356),(1055,139104530170029),(1057,8264979067331275907086),(1058,1134987379708313724),(1059,6862904954082770862138),(1060,1040449725382910154),(1061,1139534414675706009),(1062,139103322218696),(1064,1040445877024710791),(1065,8264961083723386970126),(1066,562982392705572889),(1067,14161641618),(1068,9298167872246662955040),(1069,963870386419589150),(1070,1135024766056366199),(1071,14315123807345938333762),(1072,139104530219186),(1074,1008919576832638991),(1075,1139543211977187537),(1076,1135035207524417638),(1077,4501523518525920698394),(1078,1135020362305347662),(1079,626468390562259068385643585740),(1081,7600878297070984347680),(1082,1035941174596984862),(1083,138550948626493),(1084,6510313501),(1085,1035930179346415677),(1086,4501487489178541875226),(1087,1135035759427665981),(1088,15101141145),(1089,1080977170870697999),(1090,132505111175335),(1091,16913350779),(1092,133056343752823),(1093,1085484072322039984),(1094,644044985431482393),(1096,16108044399),(1097,98968060395688),(1098,128657893744736),(1099,138553498763357),(1100,129206173802669),(1101,1085491219281461263),(1103,132506722214088),(1104,549497982438301722),(1105,83569394008097),(1106,517946946456313882),(1107,8966171580347039801491),(1108,9298244509318241452204),(1109,101716705247376),(1110,133606435209397),(1111,1094503917235552424),(1112,495454786842574862),(1113,71032730763035317487394954),(1114,132506655105224),(1115,62126098219033),(1116,455612715245090992391564951686),(1117,123709823328401),(1118,83568923975735),(1119,66497524733845255006347404),(1120,1139543212648366268),(1121,563012083009683516),(1122,531454995149824022),(1123,579418204780378410877723262990),(1124,1080950782457413665),(1125,8928926761944420384800),(1126,531481384637095958),(1127,132505379938511),(1128,1058472916629209118),(1129,56628540211214),(1130,8670938105125499658439),(1131,8966153565948462940307),(1132,132506654974128),(1133,1139544862318485724),(1134,78622463754282),(1135,36876591447815424003498039),(1136,1058470170803519626),(1137,1094503917570711699),(1138,139104060407989),(1139,3357699267020460384281),(1141,132505379897520),(1142,132506655146150),(1144,16107307057),(1145,316950433490421316307858677808),(1146,1008892088638775320),(1147,8264852997334276776027),(1148,1040449725315760270),(1149,114363102093451),(1150,1085497268072366262),(1151,1810641),(1152,9335146997516881985720),(1153,15101255884),(1154,16980254908),(1156,1080950781652107297),(1157,1843404),(1159,9335137998015416565948),(1160,5903674260600472608903),(1161,86871082917903),(1162,9335137983717805637662),(1163,129207784546474),(1164,127007083511974),(1165,563014832191553595),(1166,4462655047742850250367179798225035),(1167,4612167953620597465117),(1168,113260302041103),(1169,117661570228358),(1170,133605831188693),(1171,8966203116541158482102),(1172,4501415426636164587551),(1174,118211594494102),(1175,819734300642762767),(1176,391830761847865369),(1178,563014831990120539),(1179,1099011915513651410),(1180,139104597278893),(1182,563012083009732682),(1183,132506654998704),(1184,4612167954171159003215),(1185,1139543212379873485),(1186,15101165721),(1187,3948017612972643049501),(1188,9298244509318241820880),(1191,414381198463688730),(1193,1040449725517127830),(1194,936862535235395729),(1196,70376462573655),(1197,1099011914909532372),(1199,1085494518957400233),(1200,4243192539750297198647),(1201,576529478290464800),(1202,1008919576698273825),(1204,819723858168168480),(1207,576529479699906651),(1209,562999985160208413),(1212,64877025058838),(1214,1080990366620844071),(1215,770176012641361937),(1218,1085494517682217105),(1219,127008761110697),(1220,133605830877365),(1221,14363025554),(1222,73450914556265487358607560),(1226,139104530301148),(1227,1080987066341130273),(1228,8671005660219488985293),(1230,9335147007963316027559),(1231,133604757135541),(1232,8265105231903792242871),(1233,2080555025),(1234,132506654843053),(1235,86871888822305),(1236,1062978719843991756),(1238,1139544312227045589),(1239,1085491219214500000),(1240,1139544861982859464),(1241,103915862712458),(1242,1058445978594369566),(1243,132506990731472),(1244,576490992094674969),(1248,4501442453732627988506),(1249,927843779967442966),(1250,837755294745616398),(1252,563003283695075360),(1254,576525630670856271),(1256,1053956675907190982),(1257,9335151511563212128460),(1258,15089999657227509891106),(1260,123708816728209),(1263,409875396927135769),(1264,47830836396057),(1265,9298244509318174712016),(1266,391843406298734606),(1269,481928594797756447),(1273,1139544860908806301),(1274,9298240006267967611082),(1275,76171292834334579537576138),(1282,576514084792131616),(1283,9335133493865228107976),(1284,63228026216518),(1285,7583760416),(1286,544757697290793403921059741836),(1287,133055336538247),(1288,16309305557),(1289,138554908754089),(1290,127558852821031),(1291,139103053611165),(1292,123159127646304),(1293,8375371313497579864114),(1296,1094503917571203273),(1298,131957100494959),(1299,1094504467595583690),(1300,1139544311555875029),(1301,1044962121573015718),(1306,127008761258150),(1307,62128917176352),(1308,8966180598543021744334),(1310,139104395845833),(1312,1062978719843827884),(1314,9298244509318174605513),(1316,1671321),(1318,1044962122311057576),(1319,1139544862318362829),(1320,1085484072388919469),(1321,1085496717980852429),(1322,132505379643537),(1323,1761484),(1324,127008761307337),(1325,1044962122311319758),(1326,3579060181061500878873),(1327,132506923630817),(1328,1139539913106604205),(1329,139103791669429),(1330,1139544862318485692),(1331,517967289569173526),(1333,1139539913106366621),(1334,72543149739856871349731345),(1336,126456051982426),(1337,8892393620597372199057),(1338,8597223194671976145098),(1339,1135039612953878729),(1341,133604757168309),(1342,53199119357155448965939336),(1343,15436726383),(1344,9335147008512400982216),(1345,9335147007963315970217),(1346,1085497818096500936),(1347,59380809351227),(1348,1035945575999725770),(1349,139104597410001),(1350,1058462474557808840),(1351,8671005660219488985241),(1352,118211325050904),(1353,139104664256712),(1354,1058470171206344843),(1355,123160135016604),(1356,7896161342680993431751),(1357,100066833784975),(1359,4612194984015663161404),(1360,1058460275534192779),(1361,133605831123154),(1362,133605831139541),(1363,9298244509318241714379),(1365,1058460275534569670),(1366,1035951071812313184),(1367,9298244509316899528908),(1369,139104396075212),(1370,132505111306409),(1371,851282596369686674),(1374,16242073746),(1375,1044962120431968425),(1378,134155922235561),(1379,1008923428546789520),(1380,5903674262249538740366),(1383,133049095176305),(1385,16980386013),(1386,139103322112160),(1390,15101206735),(1391,1135040162575089844),(1393,128655075270710),(1394,6715331001493094449206),(1395,126458199982199),(1396,1094503917571096746),(1397,70729872118832601561677962),(1398,968387729405624455),(1404,1819509228529131554),(1405,819754099772031030),(1406,139102986346675),(1407,1085496716772876464),(1408,100067437764751),(1409,1013430876330262673),(1410,7583645710),(1411,1053956125748215946),(1412,133606435250389),(1414,123705595469969),(1415,8117409665079062012051),(1416,62871485144761566481203340),(1418,1008906382692761633),(1419,133605830910133),(1421,130304208887976),(1422,1040449725315760273),(1423,1040448076048335047),(1424,4390834039735166697503),(1426,481939042305957930),(1427,968388282986668167),(1428,1040455773166624934),(1430,1085481323207401670),(1432,4501501008774590709819),(1437,67707778714526292569571424),(1438,8966135548799832473746),(1439,8486470663288824971398),(1440,62129789255694),(1441,47834259185695),(1442,1040455772025569414),(1443,510087517066062525917873946656),(1444,8855274911783164182555),(1446,8892339564757392293904),(1447,8523413693780991590534),(1448,927828394321231905),(1449,72543814313632103021019278),(1450,716156463526002778),(1451,1013423726350540953),(1453,117659958960218),(1455,563017031415988284),(1457,837768498281513018),(1459,123155504037921),(1461,1035913683047768091),(1462,1094503917571063974),(1463,1094503917638443174),(1464,1139539913509134509),(1465,64684246675877797279555598),(1466,1085495068646342832),(1467,1008908581582118970),(1468,1139543212648366256),(1471,139104530301116),(1475,138549069307934),(1477,8892141388778314014750),(1483,132506990731440),(1484,139104060137653),(1486,8855364996965891448886),(1487,67078129041505),(1488,6510313497),(1490,116006396289046),(1492,7600770206281679372330),(1494,927841589400092687),(1495,68723436552224),(1497,123159665287320),(1498,63228026216470),(1500,4722929486155488034848),(1502,114912791191690),(1504,8966180598543021457585),(1506,4501523517975896342554),(1508,1089994269488054294),(1509,9298244509318241714317),(1510,123709890945181),(1511,124806650757288),(1512,98967590600871),(1514,1012654900665982928595003260938),(1516,851249056633938012),(1517,1013396787711590534),(1518,1040418382992457758),(1519,1040418383730794526),(1520,124806986391724),(1521,1053941280395296874),(1522,98967590625448),(1523,66496823744058005491163275),(1524,1035941176207327271),(1525,15705358447),(1527,1085496716772851885),(1528,1085494518957392040),(1529,495422349840211985),(1530,139104530268344),(1531,1008919573410086987),(1532,481918149437243418),(1533,128655343706227),(1535,963853886832238615),(1536,517946396499173398),(1537,1053944579600334891),(1539,517946396499173414),(1541,7896044219949998620695),(1542,963870386016215063),(1543,1035926881885814886),(1547,1085495067438088337),(1548,4058639521273291726862),(1549,576493741343498265),(1550,9335147004664445804751),(1554,5111721881337825933207185560600721),(1555,102264246067216),(1560,1053965468308422689),(1561,15705161839),(1562,131953811923116),(1565,927843239607869518),(1568,1139514620849135674),(1569,9003020035797189853336),(1570,132505044066449),(1574,1040445877024596103),(1576,134156593717432),(1578,68723436617760),(1579,1139539912234213546),(1580,1085496716705767594),(1584,1094498968627724434),(1585,8855364996965891227680),(1587,15906611353),(1589,8855148809893817745441),(1590,139103053258905),(1591,8855446074959028486222),(1593,517946946456272922),(1594,132506252443808),(1595,8117526762517664342156),(1596,1135007168165494816),(1597,139104530170044),(1598,73450914551752541345202310),(1599,68727060520992),(1601,124801818386491),(1602,72846525428928117055299752),(1603,1085496718316380305),(1604,1085496717980688557),(1606,15100780689),(1607,684615869346873368),(1608,15101304989),(1609,123709018079389),(1610,72845455256526777952116878),(1612,1139544311555866836),(1613,1139543212782420168),(1614,16242262139),(1615,1139544309005484189),(1616,9335133491663721636008),(1617,8707921672962383143112),(1618,132507057873111),(1619,1085466478256726161),(1622,131956428505137),(1623,72542264296171569928200206),(1624,128656685883470),(1625,16107815023),(1626,8634004054889317974046),(1627,1134986277444886544),(1628,1080949679992332315),(1631,9297978747453142687798),(1632,711631420401696798),(1633,102265185591326),(1634,69518547749551599627010079),(1635,309521885416420984745130975258),(1636,562999985160060959),(1637,9298086797557765636128),(1638,113260167438414),(1639,8265069188806141542431),(1643,76472675437228434505547921),(1644,134702188298408),(1646,133606770761839),(1647,72845418363038630533013646),(1648,9297978721614216740896),(1649,66498483964537087903039633),(1650,55617266144289887205113992),(1651,58827831762961),(1652,76472675473257231524511897),(1653,4390680905253208326175),(1655,1085494517749383337),(1656,8264704347755818254367),(1657,7583793184),(1659,131957099815024),(1660,138554572234864),(1664,134155922120857),(1665,132505581265041),(1666,1085496718316396697),(1667,1080962878159519856),(1668,85214298890262),(1669,9298244509318241558704),(1670,1135035756072149085),(1673,1139543212379734221),(1677,126456051982451),(1682,1094492369276207272),(1683,138554170097787),(1686,1080992565912535083),(1687,1135035759562022942),(1689,1053968764628787306),(1691,138548129783824),(1693,76473561110657242454491288),(1694,1080947480969617441),(1696,86871619936289),(1698,1035927980054863896),(1700,102266796204086),(1701,98967590600794),(1703,391856600438267929),(1704,126458199466074),(1705,133053457252406),(1706,391830761847857169),(1708,144132232251121683),(1710,1135009369000501275),(1711,1085481873164558512),(1714,1135035761441079339),(1715,1080990362393010288),(1716,1089997567486255182),(1718,1040449725651345550),(1719,7600770189238376595486),(1720,13826056343),(1722,1040455771018895529),(1723,963857189662777374),(1724,1080990368768385136),(1726,963857191877664907),(1727,1053921484755689487),(1728,128658297176175),(1729,126456320450662),(1730,123155906789409),(1731,4169428084752130891790),(1732,4543774787472882811956385713053832),(1735,8671005660219421368459),(1737,1058460275534078091),(1738,837749804301860987),(1739,55616380669045303061651592),(1740,131953878589552),(1742,56825306493165181198278796),(1744,1008919576832491553),(1745,1035914782559707169),(1746,5829828728713110102049),(1747,66497856869826268782346380),(1752,133605830647955),(1754,837756400364691489),(1755,1085496716705276043),(1757,8707921659766498533514),(1758,1139544861915750605),(1761,1094498968694874259),(1762,58827899101210),(1763,88519075127344),(1768,70730536206127803474788490),(1770,131952066560058),(1771,4243142982560129671193),(1772,563012083009683515),(1773,837755302798901281),(1774,70376932425838),(1775,1035941176207663182),(1779,1053965468711075873),(1781,85768417263649),(1782,79171347496993),(1783,123155906248737),(1786,9298212913740494798880),(1787,62129588101134),(1788,86871888314401),(1790,8486322012609445634081),(1792,70375254491168),(1793,121504625598496),(1794,138553499295945),(1800,1080990366620901488),(1804,8892168412026620747834),(1806,1044962120432033961),(1808,37222197420689303460929253647274082444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31641d68bef0465 0x37f43d64655881e 0x1b8e16385e90ccb 0x2a043e386d90f59) (w 0xb8c2f2801908fa 0xb1c2f58013090e 0x1b8c538842f0bd2 0x17ac00984830916)) (q (w 0x4b2171c42f058e 0x1992096ca71095e 0x4c24585e90906 0x2ada217c2c70bd6) (w 0x173c19a85c30882 0x15b470189948ccb 0xc0c31386650a0e 0x4c52b85e50032))) (q (q (w 0x7b2371c2c70bd6 0x11f43718c7b142e 0x173c2f58013090e 0x13ac16385e50032) (w 0x17ac0098641085e 0x1eb2320c2c70bd2 0x1f1c241842f12c6 0x17a43138a710c82)) (q (w 0x10be16385eb0026 0x442320c10912a5 0x189c10a41118c4e 0x201451b8ccc8dc7) (w 0x1c2e17186271c02 0x2040e984410c81 0x369a320cd6d0106 0x85239ac2a3156e)))) (q (q (q (w 0x17142e980db082a 0x122c24182e30c4e 0x16c0a2873508ea 0x74084810d03a6) (w 0x11f43208a570e16 0x4c2f28019085e 0x36e16383030bd6 0xe7223ac2e30dc5)) (q (w 0x120c23a839d835a 0x10bc23e86410e16 0x6416385eb0026 0x852371c0db0bca) (w 0x17dc108802d00f6 0xea45e7853903e6 0x120c1718627107e 0x11f4320801d0e16))) (q (q (w 0x74c1c384790b72 0x4c06d842f0dc6 0x179400c82c70bd6 0x1ec2bd83d8805b) (w 0xb423a81ad00be 0x120c171862703a6 0x1b8c1dd801d0e16 0x295c282847d0c82)) (q (w 0x4c2f28019085e 0xf62016c2c70bd6 0x5b40698341049a 0x11d40d6805f02d2) (w 0x7424183030c4e 0x50c28286e30776 0x11f43208a570e16 0x17ac009802d085e))))) (q (q (q (q (w 0x36e2f28019058e 0x2fc0b481ad0429 0x36c4ca883307ae 0x7424182e30c4e) (w 0x190452b870b0286 0x4c016844108fa 0x179400c82c70bd6 0x199463d402d885e)) (q (w 0x211463f868281b7 0x50c45f85c68777 0xb3415143d78882 0x7c01285c30146) (w 0x149c2968b450bde 0x17c1eb8b3d08e6 0x122c243830314ae 0x6400e8111035a))) (q (q (w 0x120c21782e30bca 0xb416385eb0026 0x149c2f783b0803f 0x7a012cb3d08e6) (w 0x11f40fe801d01b6 0x64181802d085e 0xb1c2f580130bca 0x76c2f78a4c803f)) (q (w 0x110448b8233126e 0x960128a570012 0xb40fe801f0429 0x120c21782e30c4e) (w 0xb1c2f5801308fa 0x36c2a587b4803f 0x11f40fe877f003a 0x1e743d782e30f62)))) (q (q (q (w 0x179400c8303085e 0x17ac0098483003e 0x2fdc598402d858e 0x1ebc01684fd0c82) (w 0x179400c862d0c66 0x120c00f847d085e 0x7e16385eb0026 0x4c00f85050049)) (q (w 0x179400c82c70bd6 0x18a200fc42f0606 0x31423c40258702 0xb62e085c50a42) (w 0xa5463041118bde 0xa5631e8bb8842b 0x1f2a166c9cd0f11 0x4d42a3412b8256))) (q (q (w 0xd0c0b04135988a 0xaac09a82cc82c3 0x9a4135826d065e 0x159c3e5857106ae) (w 0x1ccc18183390c42 0x12c437684a90f7a 0xaf43e784af0fa6 0x6c0d3801905da)) (q (w 0x2be426d8364826b 0x69c2b88357063a 0x173409542ab85da 0x6415e87cf083a) (w 0x9a42b8412b8036 0x1d9415587890256 0x12ac25687d3026a 0x1ef43bb8733095e)))))) (q (q (q (q (q (w 0x1b4c3d38ba10036 0x5843a7412b809a 0x19ba095c12b026b 0x38041da84ab07fe) (w 0xbb46a9416187fa 0x2b3c155c15f0fc6 0x1b4c0d3801b057b 0x9ea166c12b0d62)) (q (w 0x8ec628882f1426 0x1f2c173893f0a62 0xcbe2ca87c50b22 0x69c00d83fb0fc6) (w 0x1f3c09586b10da6 0x69c00d83b5059a 0xaac35242cd8da6 0x1b4c0d3801b059a))) (q (q (w 0x1522095c12b0d62 0xaae36986b10346 0xb363a783cb1bb9 0x106415582ed065e) (w 0x1ecc369801b0032 0xaf43e742ab8256 0x1ac40d1801b0556 0xbb416642ab8da6)) (q (w 0xaac3c485970a92 0x1ac40d1801b0032 0x6c1ad42ab8da6 0x232a166c46b057b) (w 0x26bc3d9432f8376 0x17343e9832f0256 0x11ac21582cd04d2 0x194c155812b0f66)))) (q (q (q (w 0xbb409a412b88d6 0x1a92095c6d30256 0x4ac3e58591193a 0x162c0268ddc8257) (w 0x292200cc01b0032 0x34143c441358dc2 0x1f2c2ca87c50b2e 0x643e7812b0b22)) (q (w 0x6402686a48033 0x4ae1918bf88033 0x2afa155c3791659 0x6c60d420f841e) (w 0xcbe4d28340859b 0x22821adc8f11031 0x9c434a43658646 0x168c2a78528876b))) (q (q (w 0x14842cf855887af 0xd14055823307ae 0xd1c4c2839903ee 0x313403f83f5192a) (w 0x1b3c20e89551b6e 0x164436886cd0d86 0xe662c585950b2e 0x13d21ebcb6d0031)) (q (w 0xd3c13043d98c8a 0x12bc4a7430b8616 0x12ac256885e87fb 0x11ae48e841487ff) (w 0x51420a845f1239 0x35041a280ca88eb 0x18d400c44ad8d92 0x1794296ca5709b7))))) (q (q (q (q (w 0x1af45cf85eb0d8a 0x12ea2b8cd41068e 0x1b4400c8bf504e6 0x351417185e50a72) (w 0xd1c5cf86bd0c8a 0xcec35d831b1a82 0xd143358571067a 0x350447a84ad0732)) (q (w 0x12ee0c38b670d92 0x86451085050b79 0x9cc54f82d10d9e 0xb8c2f286d10032) (w 0xf6436289351a8a 0x1b541a2866b0646 0xd1c35e83990976 0x2d9c3648d4111ea))) (q (q (w 0x2c421ccc4ad030e 0xf66208811d00be 0x105c1b6837712a9 0x12b62ae801886ef) (w 0xa2c6038253060d 0x12ee1cc86c684a7 0x62268c4d10b6d 0x5e437d44d789ae)) (q (w 0x1b44074874c8abb 0x1b240748bc88ae3 0x167e24182468af7 0xfd22dcc6670f51) (w 0x171c00c45bd8832 0x173651c80188b8f 0x2ffa313c8330031 0x207464e46298906)))) (q (q (q (w 0x52e00480050296 0x6231ac01b1399 0x130c437463d91ae 0x220402888ba8c8b) (w 0x25ba028c9a7028e 0x33243aa41478036 0x194e240878b0efa 0x199636785fb0da9)) (q (w 0x17ee3c585fb0f09 0x1baa333c0e90975 0x1a963d2874d0312 0x1a5634c818f0d29) (w 0x1a540d181930d6d 0x1ac619188a48d2b 0xfd235dcb870519 0x6c30046c5882e))) (q (q (w 0x11de00d84768c03 0x22b2369c5fd0f15 0x16b415446e38a0a 0xa6e14d80188553) (w 0x622e9c5d30031 0x170400c45c38b86 0x17162e280188b83 0x62282c5050031)) (q (w 0x16b428546ed903a 0x16ee2dd80188a17 0x622e7c5cf0031 0x10ec00c45d58baa) (w 0x10fe21f80188877 0x62221c5ad0885 0x6c30944418882 0x183e00d860e8c27))))))) (q (q (q (q (q (q (w 0x62152c5ad0549 0xa8400c45d18ba2 0xa7e14f80188543 0x14221abc01b06ad) (w 0x265400c45098b5a 0x13d600d84f48e17 0x62399c99f0031 0xfac00c4735935a)) (q (w 0x1ce6514801887d7 0x623a7c7ef0031 0x2a9400c4765924a 0x1e2651080188eef) (w 0x623c7ca270031 0x284400c47a792b6 0x1ef658480188f67 0x623e2c01b1409))) (q (q (w 0x6c4dc43b18762 0x1f3e4fb80188f97 0x18da3e9cb170031 0x6c39846378b5a) (w 0x1f6643080188e63 0x623f1c98d0031 0x2fd400c47ef96fe 0x1ff653d80188fef)) (q (w 0x6240ccb3d0031 0x327c00c481d98f6 0x20d65e080189067 0x62420c9890031) (w 0x113400c484f98c2 0x217e4938018889b 0x2562430cae90031 0x6c25248638036)))) (q (q (q (w 0x21be66e8018894b 0x222224ec01b0939 0x69400c48718b5a 0x22062d68d68834b) (w 0x622a0c5410031 0x370c00c4889933a 0x22762d68a0e911f 0x62450cdb10031)) (q (w 0x6c65a401d803a 0x22fe54180189177 0x133a071c01b01c5 0x349400c44cf8036) (w 0x13de00d84f69197 0x6205ac01b0169 0xcd400c48d79932 0x23a65408018866b))) (q (q (w 0x6238dc71b0031 0x16b429a48ef96de 0x2ee05d80188a6b 0x2b7a201c4030031) (w 0x6c25148f58b5a 0x16b455e44a38032 0x1362d6804c920f 0x1832486c5ad1939)) (q (w 0x42c00c460d8036 0x247655180188217 0x6241fc83f0031 0x19b400c40c98192) (w 0xea61d480188cdb 0x62456c8ad0031 0x6c22548299052 0x229e45380188897))))) (q (q (q (q (w 0x62401c8030031 0x22bc00c42098412 0xfc61f88018915f 0x1dea06dc0db0031) (w 0x240400c477b8036 0x85610a80189203 0x62471c8e30031 0x4e400c402d805a)) (q (w 0x190632080188273 0x143211fc01b047d 0x6c0b0450d8b5a 0x249660e801882c3) (w 0x6200dc01b11e5 0x31f400c41118222 0x15ee2d6857a91e7 0x1d8a00cc6e30031))) (q (q (w 0x32cc14645ad900e 0x201e2f3828c8dc7 0xa32493c5e10519 0xbb41ab492b8bd2) (w 0x1d542c787609267 0x24de026828c8b1f 0x177231ac6350e7d 0x1776310861f0ae6)) (q (w 0x210231ac6350e95 0x1d7a49dc0bb0a0e 0x5b2398c7610e62 0x32820aac0bd02aa) (w 0x178c146494b83ba 0xdfe2bc837e929b 0x13ba1ccc1a70731 0x1d322bcc75b16ee)))) (q (q (q (w 0x13bc3a249518c02 0x256668d828c92af 0x1d140cd87950e85 0x1b6c24586bd0906) (w 0x256e20484a08337 0x4a4aec3310d39 0xf740cd804d129a 0x258e2f189368337)) (q (w 0x259e00985e30ad5 0x4c6068bb50e85 0x25ae37a8483092e 0xa0410c81511805) (w 0x104c34e873f068a 0x13ec246836d055e 0x66c4b581af0dde 0xabc47f8c92855f))) (q (q (w 0x66e0cd896b035e 0x1d140cb84a912ae 0xa32157c6f50336 0x66436d44139a92) (w 0x69c3a284c70ddf 0x25743a249578d7a 0x255c4aec1a1033a 0x29402b810092d7)) (q (w 0x31b436d496d830a 0x2c524abc95712d6 0x1f6c388496b8662 0x25403b807b15ca) (w 0x25bc08d818492df 0x46c0ac89048237 0x2bec10581268237 0x105419d833d0202)))))) (q (q (q (q (q (w 0x25bc051811b02e2 0x6140ae89048237 0x25bc08d80570202 0x49c2f9861e8237) (w 0x15c0ab815d0202 0x56608d80a512da 0x14ac3a68d870e91 0x1fc449185a90026)) (q (w 0x82c102821300be 0x3446cb8afb02d2 0x2b943888cd719d2 0x1dc03d873f0202) (w 0x46c0ac806500fe 0x2bea08dc3310e8a 0xcc5728cd719d2 0x61c4b5811b005e))) (q (q (w 0x257436d411b92ae 0x1bbc35e411b8236 0x32343a241598236 0x56408d86bd034e) (w 0x56624b86bc8237 0x1a740d481a30e8a 0x6640ac411b8236 0x56636d81a10e8a)) (q (w 0x118e1b584630ffd 0x61c09381011629 0x55c4b68b148ddf 0x17c02b89450dde) (w 0x55e0ac8187014a 0x402377c3d11491 0x49c47f8b15082a 0xd024abc159030e)))) (q (q (q (w 0x5b24aec245068a 0x5b60ac818711fe 0xdb43a583cf1b75 0x2ef4257839b1186) (w 0xc8c0b681450e86 0x2c544ae83450e76 0x35c20b86150e9a 0x2c343a2895701b2)) (q (w 0x61c0ab86ef0146 0x55e0ac811b0ea2 0x5b603b807b0e21 0x30c58a84211289) (w 0x8c0ac81010e22 0x30e0ab8187024e 0x44c0b482af0039 0x1dc02b80790092))) (q (q (w 0x49c01180c30012 0x8e0ab8159030e 0x564024cb0d1629 0x55c01180d102da) (w 0x185461a402382b2 0x48a061c0a3014a 0x6146ce82490576 0x49409083450286)) (q (w 0x56408d81870092 0x32340ac40498046 0x23fc122809e8203 0x5b405180a50186) (w 0xdac0248101162a 0x8c0928159030e 0x8e0ac868b1492 0x169c3a58df70e99))))) (q (q (q (q (w 0x1d2a024c24d1132 0x10c42a1878f1282 0x33c04483d30886 0xad43ff84630916) (w 0x12457d82fd0582 0x5a425484f90e86 0x34432d873f1b3a 0x1dc03f8ae501f2)) (q (w 0x1d440c38b1502da 0xbc01a81590236 0x25c04c80650066 0x56458680230122) (w 0x12658681588067 0x2c54572811f0309 0x8c0178159030e 0x1d12019c0490066))) (q (q (w 0xcc34e81a9092e 0x4040d1869c8067 0x1d12024c0330d7a 0xcc35e8049034e) (w 0x1d243c788c68067 0x1d34009806b080a 0x1fec20f83cf093e 0x120c485848d15ba)) (q (w 0xfec646869d07ba 0x66c3a181af1926 0x2260dc8b568093 0x12341238563093d) (w 0x12437a80330906 0x25e24b8c8d0d3a 0xcc497848316e5 0x6e464680490dea)))) (q (q (q (w 0x120c5734049812e 0x187c18782a2812f 0x225414640c395fa 0xfc419b875e8203) (w 0x17942ba883f0fde 0x17ac00982e30bd2 0x46e1468113858e 0x4a08fc42914e5)) (q (w 0x2fac146412193ca 0x49602c89648247 0x55e03e81a9184d 0x56636e81a10eb5) (w 0x15d40b185470249 0x57c122833d0226 0x219c56a4125866e 0x4940b6c18718ea))) (q (q (w 0x360449b87ee824b 0x9dc3cd8547172e 0x15d4089812502c6 0x47e29d811e8227) (w 0x15d408f8a17043d 0x2d9c636821e823f 0x44e0b68113023e 0x47e19e85750cad)) (q (w 0x15ea092c1db17e1 0x295c524801309de 0x47c10f84a90996 0x44c2ba82c70fde) (w 0x13408d4113867a 0x1d7c5b88bea8237 0x47e284811b0b2a 0x16545b582270dcd)))))))) (q (q (q (q (q (q (q (w 0x180208fc11f0226 0x47c08d416d809a 0x18842128a968237 0x26dc4d2850b121e) (w 0x44c2ba81250a62 0x1fba089c2c70236 0x20fc47f857503fe 0x9a415e41138226)) (q (w 0x15cc20785a68237 0x49618d8358823f 0x24620d1c4c10e11 0x162c30041ff872a) (w 0x91626086d0844f 0x22f2126cbb50f49 0x14643338c01176a 0xcf61a38032855f))) (q (q (w 0x131c050866b055e 0xabc1a280a0855f 0xe8405242af898e 0xfc60848b3a872b) (w 0x162129c34f04a5 0x1dfc19e804d0bca 0x12ec5b381a706ee 0x132426582af0142)) (q (w 0x242c37242af898e 0xabe15786e50986 0x1d221a7c90d0c01 0xfec0344405924e) (w 0x108652b8012883f 0x10961ee828d0bc6 0x10921bac43506e9 0x1344b34425809a)))) (q (q (q (w 0x26dc68d856a8853 0x1d14200874d0ae6 0xfec212804d0336 0x15ac0fe8d1a88c7) (w 0x10941b583ad0a16 0x21242024425809a 0xfec231873f084a 0x1d4421483dd009a)) (q (w 0x66c3a2803300d2 0x1016019896887bb 0x66e1ee819b0e8a 0xa921eec4530885) (w 0x1b643e84425856a 0x1d8c39686ea8853 0x1aa4176854888c7 0x127e5b386c90e8a))) (q (q (w 0xbe417a8be10399 0xbd631f828c839b 0xfca263cda50e49 0x13022a1c079082e) (w 0x15263b1875f0bc2 0x2f9a2b1c5911afd 0x23c41ac456b836e 0x195e697828c8af7)) (q (w 0x18232dcd270519 0x1d6a030c36b08aa 0x32dc2664455975e 0x10bc41c44cd8d52) (w 0x112652984488ccf 0x1f12345cc790e89 0x4a377c7a31a1a 0x320c46b472d89ea))))) (q (q (q (q (w 0x15843d78a5708b6 0x1d6c40e87ef07a6 0x45405881168f37 0x165466040b18786) (w 0xebc42b41158b22 0x2126239838c9073 0x1de2169c2d30519 0x3d40be4867927a)) (q (w 0x164459848998ed6 0x1514304836306be 0x3d44bc46098ea6 0x109c1a286f8917b) (w 0x1da41af835d0c12 0x231e303876c9187 0x24362f584510ed5 0x164446388c3051a))) (q (q (w 0x243e03284569187 0x24662828a530271 0xd841b1804d11bd 0xd841af892891bf) (w 0xd7c1ae84269253 0x22f648688bc9283 0x240c3bc88f70edd 0xe041c88ab30fe2)) (q (w 0x230c3b988bd0ed6 0x1da21c8c76d02e6 0x23f21c8c3911282 0x230c3b98505058e) (w 0x22f42b48138917b 0x237a45ec8c30ee6 0x7e245ec8bd0bca 0x1d4a0fcc36106ba)))) (q (q (q (w 0xe4437c88bd068a 0x1be4305892886c3 0xd7428f43918ea6 0x1dc42f4851f86c6) (w 0xdb21b0c361117b 0x231c14648c38ba2 0x237e1b087750b16 0x1dd41b1835f1279)) (q (w 0x14b43bc48f786c2 0x237c2f5876b11ee 0x11cc70e87f691ef 0xc3c33686270a72) (w 0x219c486c3370666 0x17ac3b8876b11ee 0xd8c1af88df0bd2 0x231c30083610eea))) (q (q (w 0x219e1b087750b16 0xd843ba858b126d 0x1dc246fc5e5118f 0x17f43b648f78a3e) (w 0x237c163844d0ef2 0x18b447b88670ee6 0xd8426087749253 0xe1c0f983d6927b)) (q (w 0x8c411681cf17ca 0x1ddc401836d122e 0x17ac3b587d30f12 0x22f43b98505127a) (w 0x7ce43388df1252 0xfec35081b515a9 0xf8437c806b0ede 0xd7421383e70faa)))))) (q (q (q (q (q (w 0x1ae3b4858b06be 0x1de20dacb310ee5 0x1d4c2c5801b00d6 0xd843ba827303e6) (w 0xdb410c891680d7 0x14143bc877705a2 0x1ac3b9844d0f12 0x18b433385e504e6)) (q (w 0x1d4c1b08775058e 0xa32035c3db03e6 0x162c3b682d18c16 0x1ac3a983610eea) (w 0x17ac0fc406b83e6 0x1daa035c06b0ed6 0x7f20fcc5eb0906 0xb1c47b850508f6))) (q (q (w 0x1dcc463806b0ed2 0x1de21aec1f30c12 0x3a436083291236 0x7e41ae876b02fa) (w 0x1d4c1b087750b16 0x5f6035876903e6 0x11343bc89350ed9 0x162c163851f0ee2)) (q (w 0x1dcc46383610eea 0x5f43b781f30c12 0x11f432081fc82fb 0x17942f5876b03f3) (w 0x7cc163817d0cce 0x6d20bec06b0ed2 0x1dac23e81fd0a0a 0x18b433385e50bd6)))) (q (q (q (w 0x162c163836306be 0x7cc3a983610eea 0x7f20dac06b0ed2 0x23dc0fec5050f66) (w 0x182446387731132 0x1da40be86f9036a 0x1ae16381f300d6 0x13020bec32106b1)) (q (w 0xd1c1c841b582be 0x1ac39e876d0686 0x173c5278a5680d7 0xca62f783b083e7) (w 0x4e21aec74f0a0a 0x10fc48e435f922e 0xd7e282835e86c3 0x141417085ef0b85))) (q (q (w 0xb861ae874f07ae 0x2a621aec56d0271 0x26a41b3836388e6 0x1414170835d0e6a) (w 0xde61bc8a8c8723 0xe4431089b30b8d 0x1e3c02983790b9a 0xb84282835d0e6a)) (q (w 0x17bc3f1405386be 0x14141b185c10906 0x26a41b3835d85c2 0x1e3c170850506f2) (w 0xd721b1c5050f66 0x24119435d8f7a 0x3364526884f0686 0x1f3c5ba87a70406))))) (q (q (q (q (w 0xd9c51a839706fa 0x154c02982e10a0a 0x1ef41af83630486 0x61c5b988d080a7) (w 0xd0c24b84fb02fe 0xf3c54a83d3046e 0x194282838106da 0xb84029835d0532)) (q (w 0x1ef41af83630aa6 0x1bc09d817880a7 0x1ac06f8bd480df 0x90e00e81f281bf) (w 0x2c9a170c6150b4d 0x174424d435d883a 0x150430287f686bf 0xde63d988d686c7))) (q (q (w 0x1e2c3e6885f0f8d 0xdf62cb85910b2a 0x1d3c1eb81f50651 0x2a0fac505070e) (w 0x2e28289871082 0x2c5a284731031 0x7d4004822f0462 0x2e2828139122e)) (q (w 0xa6c0fb81db0fc9 0x223c08885c711de 0x2c0e784411006 0x141409c891703ea) (w 0x4c06e88308017 0x73e12d82bc8223 0x1c22118c1ad1591 0x122c3684329868a)))) (q (q (q (w 0xe5e2c988068723 0x28aa1e7c5e70a35 0x105c6c943d7873e 0x122c22b86d087c3) (w 0x11ee2d68356884f 0xa3a28dc68f0f2d 0x8061ac83570402 0x1e5a147c1970651)) (q (w 0x220c657432989ea 0x2d41a882528a3f 0x1ac0c3818500ca 0x6cc23187b084a7) (w 0x15ea1a8c3030356 0x1fc37144638342 0x17ac23181b1030a 0x1bac2d68d990e9a))) (q (q (w 0x212c198808688c7 0x1f7a2a0c009000a 0x51c2a9c89100a6 0x6cc0c285410fa2) (w 0x3e43d284630f62 0x118e3a685eb068a 0x14142a0c8b31689 0x23c41c988d30f86)) (q (w 0x1d34004800500fe 0x36621c9c0650ec6 0x15ee659828d068a 0xd4427e85410309) (w 0x1f7c1a2876312c2 0x10d4431828d0f92 0x1e940048005009a 0x1e5c3a685eb01f2))))))) (q (q (q (q (q (q (w 0x6ac1c9818486a3 0x1e5c07c834508c6 0x6c403f81848727 0x15ec1a883928363) (w 0x122c3a687970bd6 0xe4e4b987d086a3 0x1ec21a8c34706a1 0xd440a18805092e)) (q (w 0x15ee43587a488c7 0x15ec2c9c4850f2d 0x4a43eb8a2511c6 0xd44002814d1b32) (w 0x1214194457b88c6 0x140a68d990af6 0x15ee1a3874d06a2 0x16b62f58d990519))) (q (q (w 0x1f7c448883b11c5 0x16b63b187a50b5a 0x1f442d6848b0f2d 0x5340d9857b1096) (w 0xd440a186eb000a 0x13ba0a6c3470e9a 0x5344cb87b108c6 0x2d120a6c3510286)) (q (w 0x1e5c1a3874d06f6 0x21bc029800b0f62 0x1b4400287df1122 0x15c412641b3829a) (w 0x1e5c0d9814d068e 0x2d3c2188a1a849b 0x18cc31787df12a6 0x32cc1a287630516)))) (q (q (q (w 0x93408483470e9a 0x25440d9c0050366 0x9361a387a50c16 0x254c1a38e110519) (w 0x182c0d9824d0882 0x13d43a6424d8f4a 0x6cc1268797068e 0x1d32126c7a50c16)) (q (w 0x93408381090652 0x41e3d2860b0366 0x1e9430581b30651 0xa32126c3470e9a) (w 0x4240c28187003e 0x182c0d98143049a 0x9361a3874d0f4a 0xc0c375819908f5))) (q (q (w 0x1b441a3874d05da 0x34f43d84199829a 0x1d340a6801f191a 0x140838087068e) (w 0xa340cc824d0012 0x21e3d2860b0366 0xa32083c2d10f49 0x21c6ea414d99f2)) (q (w 0x63c18d8932810f 0x6641aa814c8333 0x1e5a0a6c0870e12 0x9362f581998906) (w 0x5a408384e10ec5 0x251426284fb07a2 0x53436880d1000a 0x14c5124107849a))))) (q (q (q (q (w 0x23fc18a414d8fae 0x41e2a98106849b 0x13ec20689030291 0x1d341a185a5031e) (w 0xb460438709020e 0x63c1688bcd0291 0x41c3a683430b4a 0x1e5a0a4c0870e12)) (q (w 0x1aba168c62511ce 0x1d8c2d282d10c72 0x1e940a487870686 0x1d340438709031e) (w 0xda0a4c6d1020e 0x49c1728b0d092a 0x3ec068829f000a 0x41c3a6814905f6))) (q (q (w 0x41e42a8762806f 0x1abc04383250e11 0x52604387090b4a 0xd0c01b81bb030e) (w 0x6ec4d186ae85a3 0xb443a686290377 0x21c38480370372 0x6e66648708806f)) (q (w 0x1e5c31283430291 0x125c1a1808704a2 0x1b4458689088293 0x21c3848149031e) (w 0x21c5a187088293 0xdc21a81490e9a 0x12143cb82518f4a 0x13ec2068a6c85a3)))) (q (q (q (w 0x18a40c68903179a 0x1b4435781490e9a 0x636043870905a2 0x1e940c684e30f2d) (w 0x1c2416886d1006e 0x18943cb4037810e 0x18a40dd803704a2 0x1c240a4874d05a2)) (q (w 0x32e40bb4037810e 0x5260438709006e 0x31ac2428bb50f2d 0x21c01b87a50292) (w 0x3d42c986288293 0x52604387090292 0x1c243d28cc90ec5 0xd0c04387d11192))) (q (q (w 0x52601b81490e9a 0xdc65c88c90649 0x39c36883310d5e 0x5dc0a480870e12) (w 0xdc46487091972 0x1d320a4c199010e 0x8f459241898312 0x19c433e81e1074e)) (q (w 0x24c421c418d8cee 0x129c25984b5031a 0x1bac057891f128e 0x31ac36887091972) (w 0x144c0a68087006e 0x14c3e483a719ee 0x5363c387a50292 0x5dc3cb80dd0c79)))))) (q (q (q (q (q (w 0x32e437587a513be 0x31ac36881490e12 0x125c0a68087006e 0x6362418d78829b) (w 0x6343e183cb0d01 0x125c36887a50312 0x21c01b87090dd6 0xd0c08584668313)) (q (w 0x1b440a681890d4a 0x21c3848037092e 0x113c3c340378292 0x1f6429187f6829b) (w 0x6360cb86d88313 0x1f420c4c1891111 0xbec1728189031a 0x1ec404387090f4a))) (q (q (w 0x66607d829f006e 0xa7c3d286270851 0x1ec40438709032e 0xb9201bc441006e) (w 0x27843cb41898312 0x1c240cc86d1006e 0x13741c84037810e 0x603580008333)) (q (w 0x193a0ddc06b0c99 0x1ac33741e180d6 0x9460358646847b 0x12e20f3c06b03cd) (w 0x1ac28042d180d6 0x2de03580b6862b 0x38a09fc06b027d 0x1ac05a40e380d6)))) (q (q (q (w 0xca6035844a816b 0x5821a8c06b0ef5 0x1ac1ff416180d6 0x1ae03580b086ab) (w 0xce4375880510f1 0x2c4344881c8163 0xb62058c6d90fa2 0xdee708874d12fa)) (q (w 0x1e92147c28f0f61 0x120c14787b10162 0x1b44176837a8163 0xdee1818284851f) (w 0x1bf21c8c2c70ccd 0x13ac1cc43cb82e6 0xf460b982de8733 0xb6a1ffc58d124d))) (q (q (w 0x5cc2cf440d8bd6 0x10e63ab8c748853 0x254a014c02906f5 0xc14131437b920e) (w 0x1a7a182c17906b2 0xc94380440b8816 0x120c142444b8d52 0x14f438344638bc6)) (q (w 0x5ec1ef846e88cf 0x1c340cb87b487bf 0x1256026892688f7 0x1952253c81f1831) (w 0x50620785690282 0xf96132851707c9 0x2e61c783c30171 0x16143e888690b01))))) (q (q (q (q (w 0x28243d443c38f9a 0x149a259c36f0272 0x21a44db84b304ea 0x9d628983c30fa2) (w 0xa321e1c1930649 0x29fc14644b38836 0x1bdc1e086be896b 0x21c414643c18eaa)) (q (w 0x1ec458686d08973 0x23244848197031e 0x1a3c0b244c58e12 0x4409d806a82cb) (w 0x5dc2b284ef00d2 0x460728191022e 0x20d2035c4050ea1 0x1aba08bc505190a))) (q (q (w 0x150209dc1a90b16 0x16a20c8c345068e 0xfbc2908bef1156 0x14c429543ed87da) (w 0xfb60fb88b907da 0x233c1b6888503fd 0x8cc0678c5900c2 0xfb40ee81db054a)) (q (w 0x3440c289190322 0xd1c00780f90286 0x2584282400f868a 0x2854206406189fa) (w 0x20642ab828b0b3a 0x374063851900c2 0xecc6f6818511f2 0x2404081451542)))) (q (q (q (w 0x16443568163030e 0xd1c01985950d56 0x165c35183450d3e 0x646275881b0276) (w 0x146403085310a4d 0xe1420787f11bda 0x1a7c0c8800f10a2 0x1aac1a383450066)) (q (w 0x165c2ca86ad0d46 0x69c25d81870b22 0x4ec27581631036 0x14fc1c4400f8352) (w 0x2c4798b451536 0x321c1b6413b8a0a 0x33a0b1c3d708fe 0x17c2218d9d084a))) (q (q (w 0xcba0c8c0d106d6 0x5a43ff82bb1566 0xf7406741dd9b3a 0x24400681270566) (w 0x58c0c881dd00ba 0x33ba0b1c0d103ee 0x4ec0b182790492 0x50c06883470462)) (q (w 0x3e42cb83450dbe 0x58e2cb87188277 0x18dc62889a51875 0x7dc30a88848323) (w 0x64428288f30eca 0xe8c0b381690206 0x1b7c0a28057073a 0x1dc0c383470b2e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec0c3813b02c6 0x1e2c1918c728277 0x49c2f982bb14ca 0x45c003828b01ae) (w 0x1d54017827904ee 0x2184358878a800f 0x5745de8233086e 0x28c29980ab14fa)) (q (w 0x165c3aa86df000e 0x244401183450252 0x1ec07f802f068e 0x12ec0d0813b0006) (w 0x61c00784eb034e 0x8e2828818800f 0x27d2003c0071965 0x146420a80610992))) (q (q (w 0xf8408187a501b2 0xd1c019839d0766 0x4e2051c3450ec6 0x14643d283a5178a) (w 0x24443f883f90252 0x21c0518683070a 0x1fc3f5862f0b16 0x162c4cb40a3830e)) (q (w 0x13ac0d384bb0146 0x2f12051c007001e 0x6c409488e30c5e 0x36dc6f5868701f2) (w 0x214427581a70976 0x146403f83f5074a 0x28c20e89550702 0x8c2055c007001e)))) (q (q (q (w 0x75c223411781f2 0x2ac66f811703b2 0x28c6db841d10a2 0x3c0c3800700fe) (w 0x1e27581a70976 0x1bda051c1970e11 0x2f3c19340ab832e 0x4ee440828c824f)) (q (w 0x57619d8a170bb9 0x7820c8c4950f05 0x5ec0bb8073026e 0x1c3c3a3816101be) (w 0x9e4677406f80de 0x4de13980e280e7 0x17120b0c25106a9 0x11da0eec29b0ba6))) (q (q (w 0x205c16d41e18bca 0x141452641f7955a 0xa9614e828c8537 0x1ed21eec58b08ed) (w 0x1ec21f6c6b30352 0x241c23c43ef8982 0x20ac67282a287f3 0x10361c8828c880b)) (q (w 0xfe220ac00b0539 0x10de002810d070e 0x30c40d3878d0f39 0x60457684830976) (w 0x2c218848b0252 0x10dc086838708f2 0x10de2418b668303 0x61c0c0818500f6))))) (q (q (q (q (w 0x10520c0c48b021a 0x141c3818107f2 0x18940a94181821a 0x10320a9c0050006) (w 0x2bb40a98a7f0196 0xd1c1a281850066 0x122c086818700f6 0x122c21b41538302)) (q (w 0x368c3d6415382a6 0x2ae055875a8303 0x2844d386250d29 0x54e0a984378916) (w 0x282221cdb500f9 0x69c50c44778916 0x137624586e48993 0x1a321ccc3991145))) (q (q (w 0xc2c1bb82230fd6 0x4a442381eb0b2a 0xf140c282310cf6 0xcc0a98187073a) (w 0xe2185c07f068e 0xe605280a9041a 0x1f6a054c14508d5 0x1ee4129420d8286)) (q (w 0xa2c4128c330e56 0xe662458398878b 0x5ac18d84d10789 0x110406085e50516) (w 0x50c1b6892d0862 0xd1c0198187015e 0xdb21e2c39d076e 0x1224157446b925a)))) (q (q (q (w 0x11ac1e28e050882 0x11f4185875b06da 0xe640a9839d0e4a 0x32b400d42af89ba) (w 0x189c3d787b5065e 0x5a400582bf017e 0x74220863d017a 0x165c157805f04a6)) (q (w 0x1c943bf80af0286 0xcc0a9839d0616 0x1eac391847d068e 0x61c26e83990eb6) (w 0x13240b6801c817b 0x2fc1ec8376817f 0xfc40c184bb0152 0x11f41cc80bd0206))) (q (q (w 0x13740c383470066 0x2a42458b668153 0x62c37b40a98906 0x2a40df40bd8dba) (w 0x121434a40bf8c4a 0x1ec205fc0a9017e 0x2fc23b40a38146 0x17442e240a98152)) (q (w 0x18f20dfc43b017f 0x120c06540fd81fa 0x1fac1bb40cb8152 0xe0c0ac42af80fe) (w 0xabc07e8d95073a 0xa7403e81a102ae 0x2a40a9847f082a 0x2a402680cb0206)))))) (q (q (q (q (q (w 0x32a03ec0cb090a 0x2a403e8443090a 0x1f41a2843680fb 0x20a44e4884480fb) (w 0x740ec81d704e6 0x1f417185e50d06 0xa340e987150e22 0x2a61a38d9502c6)) (q (w 0x2d3c21786810cf5 0x1c540e98d950152 0xd141a387110e4a 0x16541a2827e8153) (w 0xe1c1fc800a8197 0xa340868a7f1866 0x2a4086807b15da 0x13420a8d8281fb))) (q (q (w 0x32e1a280cb01fa 0x1ac07ec56d0e15 0x1d42035cd1b14ae 0x141c1d380db07fa) (w 0x377c00e806b0e96 0x10bc5568a711a36 0x4a45768345068e 0x1ec0d6810d030a)) (q (w 0x10c443e874a80d7 0x11e43a1873f03ea 0x1ac1c3801f0336 0xd1c03e80cb0c5a) (w 0x4340c2812915da 0x1ae054807b035a 0x1d9c51b81f30ec5 0x10c443e87608197)))) (q (q (q (w 0xfe423c81f5082a 0x36e3ac810d070e 0x7403e86d90195 0x43457687550eb2) (w 0x140c1db40cb80f6 0x1424010873111c2 0x1d5406d80cb07f2 0x614094806b0eb6)) (q (w 0x2a403d810d15da 0x338a010c345035a 0x5a2035c3b709f2 0xe7c1b6805f07a6) (w 0x2a630a82e10b52 0x9a40548273010d 0x30403588e1077a 0x18f459f8509087a))) (q (q (w 0x50c0d68005068e 0x424118807f00ca 0x134260808680d7 0x22d40b440cb8882) (w 0x2a4580809307ae 0xd1c21e80c10196 0x4241188143035a 0x3061a2802100d6)) (q (w 0x17c65382b502cd 0x111a054c46b0152 0x185449f8a5504f2 0x16a2065c0d301aa) (w 0x5a42128093005a 0x2a422d845d02d6 0x6b406580cf0492 0x50c1188345068e))))) (q (q (q (q (w 0x32cc13f402d8212 0x1ac060802d0127 0x424118807f068a 0x7c39f406b8042) (w 0x7c3a240a98eaa 0x1f40548a370eb6 0x8c403f8345068e 0x2a603580210212)) (q (w 0x30622085e50335 0x21c060802d0715 0x8c403f806b0152 0x861a380210212) (w 0x11d2016c3950071 0x6b401681ad11fe 0x40c02b80770006 0x4da010c021073a))) (q (q (w 0x13d43a5402d8b16 0x146419583471866 0xe603e84eb1bce 0x3744035c38515d5) (w 0xc42785070072 0xd1c1a2840500f6 0x684374818700fa 0x379c07f854d005e)) (q (w 0x3132017c4eb1862 0x301a035c00300d6 0x1f040f588a5069a 0x306619816c8153) (w 0x4a401780a900d6 0xd1c3a5807b1222 0x30c42a683450ec2 0xbe2758de7030e)))) (q (q (q (w 0x2f8c2b5815d13c5 0x10744c28cdf0746 0x61c5f5889104fa 0xadc6ce406b80ae) (w 0x29203dcab70546 0x29606c8119082e 0x172430b8b5f0f99 0x1712054c31b0952)) (q (w 0x15ac6ce80a9126e 0xe4063806b014a 0x1ec1ce807703de 0xbc346814500ae) (w 0x1f41958347068a 0x6843748de7030e 0xbe2758c310a9a 0x5ac1ea845b11d5))) (q (q (w 0xe60a180d11b3a 0x16a415d82130019 0x92c04880951b2e 0x17fc04c85a680d7) (w 0xe4035820d05ee 0x2d413482730f92 0x45c0d880651866 0xbc05780f90286)) (q (w 0xd1c1a2874b0ec2 0x30c42a681a10dd2 0x13ac3dc872b1bce 0x19cc1d5402f830e) (w 0xe3c03440018002 0x1ab201cc2d108de 0x15f43d0406b89a6 0x1ee191893280ef))))))) (q (q (q (q (q (q (w 0x1a2048c80b0519 0x1c5c05c409587be 0x25427780690f02 0x5dc0bd803d002e) (w 0x1d6200bc55508da 0x1d04329409594ce 0x1d6a04cc1730b2e 0xbb400840a5812a)) (q (w 0xbb40e7817a8153 0x2e61d688c2816b 0xe3c1ba865906a9 0x32e27780691412) (w 0x29544d2845b18ed 0x10d43ac405d80ba 0x33e2d985b10516 0x5e2069c7ed0f39))) (q (q (w 0xfe2528bc5007e 0x3560fd823f0e19 0x3660e381c504cd 0x1d1206dc0490db5) (w 0x14342c385e30196 0x1b6a07cc0130bc6 0x17ac5ad87450f2a 0x7ec6ec40ff850a)) (q (w 0xd9c1c4410388f6 0x45e443828c8213 0x80208cc8070301 0x1b4c3be413784d6) (w 0x51627a85188287 0x54e111813704c5 0x37e40c7848f0d8d 0x9040aa415782e6)))) (q (q (q (w 0x5cc0ab8dee82b3 0x32c5a683f482af 0xa142868bc5074a 0x37403280671062) (w 0x13428987e71022 0x33243e6415d827a 0xc601889d082c7 0xecc10a81a5024d)) (q (w 0x1d12093c5050012 0x5cc1a441678db2 0x20c4065828482d3 0x20443f380dd00ca) (w 0x133a065c3db0a26 0x125c368416b8b16 0x69622787628343 0x6b62d284810f0d))) (q (q (w 0x73e128895b06a9 0x75e17786510651 0xb20ddc1bb0cbd 0xc9435141ef80ea) (w 0x1d540f7876283eb 0xb2100c75d0e26 0x2054155420d90ca 0x8560328b048427)) (q (w 0x1eac39181730419 0x714349872e841b 0x1b6c2ea85ae838b 0x8c618d83210c3e) (w 0x34b45d78323026d 0x4de3b187bb0fa2 0x61c0448b030d29 0xe3c0e481608113))))) (q (q (q (q (w 0x2044504843500da 0x2aca0b0c06909de 0x3b401f41c994a6 0x8fe3478284807f) (w 0x194414280e70071 0x1b9c24786cc8073 0x50455942418f5a 0x1b3419886aa8493)) (q (w 0x10c000424b8f5a 0x627283e7077e 0x10e1fa88d507ed 0x26da128c32309ad) (w 0x8645d4427d994a 0xe6c216826902a2 0x652155c82f16f2 0x1ed43c586b31aba))) (q (q (w 0x1fcc06983c2832b 0xaac13e83fb099a 0x14c40b985e3050a 0x1852155c15f051a) (w 0x159c4178a8b0bb2 0x9f6681827c855f 0xaac13f85e3050a 0x9a449082648557)) (q (w 0x78c0b98a5711b2 0x221413d42b791da 0xd2a15dc23b127e 0xade155850b056e) (w 0x1cc2238a6317e1 0x143a15fc5310476 0x14c415f861508fa 0x225c27783e8857f)))) (q (q (q (w 0x1e2c03a84a685a3 0x1df44f587a285ef 0x1b6422a430b8eb2 0x24fc13482f70616) (w 0xafc298852706de 0x340c155850b056e 0xaac28582b70696 0x4e622481388557)) (q (w 0x82215bc0190a0a 0xaec10581ff113e 0x1fdc11d893f1a26 0xe6c64d41ff8a62) (w 0x173c0ff8ac71516 0x17dc173866083ff 0x283416842098ba6 0x278c0e18209065e))) (q (q (w 0xdac49f82691796 0x14c40ff82b70b02 0x174c17e85f68413 0xaee2dd84e68417) (w 0x80c6288d7101c2 0x82c22382ff041e 0x24fc0ca82090916 0x14c40b9823b148a)) (q (w 0x1362070c1ff056e 0x1fcc027411b8236 0xadc0b980e107f6 0x2ec1a4404f8556) (w 0x5cc11d8073088e 0x248a039c04f0556 0x180c0e680c3000a 0x14c42fb89390c4e)))))) (q (q (q (q (q (w 0x3fc160809e8187 0x9e414681cd088e 0x27e298815f04ee 0x225c43b880907d1) (w 0x5bc094865281c3 0x22a4685824f01c2 0x17dc061809f172e 0x11f422d845f08a6)) (q (w 0x13c03986150ba2 0x13e29882ab056e 0x38a039c94d0509 0x2194421409f81b2) (w 0x178c0b085aa8187 0x38610687b081b3 0x8f421984ab1381 0xbbc1ac831f0ca2))) (q (q (w 0x1d043618a0b05e2 0x9cc3c087550e2e 0x5cc20084070812 0x30c0af85ab035a) (w 0x30e245804f02e6 0x3cc07680d90625 0x14340b982011386 0x30c14285e302be)) (q (w 0x1a407040c3809e 0x692061c04f0186 0x31fc3c540d98802 0x364070c7870eaa) (w 0xa543b340d98b56 0x113c3d240ff8eb2 0x113c63f87a882c3 0x36407080ff02c2)))) (q (q (q (w 0x18643aa40d9820a 0x207418d8cf281c3 0x1b7c1d4866c81ff 0x13bc25484b1107e) (w 0x16ac070814d0802 0x19b20a6c5cf158a 0x53403441618676 0x66428d414d999e)) (q (w 0xc6c16686c282e7 0x8fc00e881d0916 0x38409e81730802 0x1b22070cb9d0b56) (w 0x1e6c18d82cd02ca 0x34e22680d30e8a 0x53406980e100d1 0x13e02780c301b2))) (q (q (w 0x4ea069c4950ebd 0x34e069844f02be 0x236c06cc50706f1 0x173c12184ef0952) (w 0x1e2a09dc1cb01c3 0x4ec12880e1089e 0x1e82069c04f01a6 0x34c02780e1892a)) (q (w 0x29242658a4e8277 0x39c03a86c7138a 0x173c121828500ee 0x32942d340e78efa) (w 0x53430a86a6829b 0x11f45d7826904e2 0x5363ac80e70f52 0x3b407980010901))))) (q (q (q (q (w 0x534142807706e2 0x1c7c3d0854500ea 0x1c741e540018efa 0x1d40a940778252) (w 0x1df43cf82c702be 0x1d6407387a90646 0x13c09d80010f46 0x113c100400181a6)) (q (w 0x4027819101a7 0x295a070c04f01c2 0x9cc66580e781fa 0x3b600e844f0f0e) (w 0x3ce36c8a370fa1 0x3f424e8a490d85 0x113c3c1878b0bce 0xa1436c84ef0952))) (q (q (w 0x4027820101da 0x21b46ec40ed81c2 0x3fc3c287870f16 0x80400e80d30f0e) (w 0xde4079878a81a7 0x3b428380d30db2 0x13e0708001009e 0x1e7c3be81ef0f49)) (q (w 0x333c000804f0e3e 0x13e0af89588003 0x5a2069c5670e15 0x9a426c40018002) (w 0x3b6191835901c3 0xafa079c15f00e5 0x3fe29882af0a16 0x19434d88110d7d)))) (q (q (q (w 0x39414288310916 0x9209dc0dd01ea 0x4ec0bd402588fa 0x5362c387a48277) (w 0x54e2c585530f61 0x59624388370049 0x5120b9c2b71865 0xe4c375414580fa)) (q (w 0x161c28c41918f4a 0x22520cac03300fa 0x1eba0ccc591005e 0x14ec542402f805e) (w 0xb6415680b6834b 0xf40f5807105b6 0x2a2201ec17702f6 0xa543a140b78a9e))) (q (q (w 0x7362438024835b 0xcd20f7c4a913a5 0x24020ffc7d90b6a 0x1032101c4db14ae) (w 0x16e436a420982be 0x8fe693840c847b 0x242a127c3910139 0x1f428c42518dc2)) (q (w 0xa56040864884ef 0xeda155c86304ed 0x4264708b450212 0x1a0209fc13f03a9) (w 0x295a156c7051986 0x7407342bf8cea 0x26641e680fc803b 0x292426580fc859b)))))))) (q (q (q (q (q (q (q (w 0xbbe1768dd685a3 0x269a0f5c1eb079d 0xbde485869513b2 0x36f448542ff892e) (w 0x1c32189c5cf0617 0x6c2195c70918fe 0x133c6f741b18252 0x3bc129432f84ee)) (q (w 0x1a7a077c27701ba 0x1bdc05e8193191a 0x2266488088817b 0x93a077c12901dd) (w 0x6bc3c8419382be 0x4c24586cc849f 0x33243d2425381ca 0x125c6ed433198fe))) (q (q (w 0xd362a783f48677 0x1b1a1aaca5314ad 0xee43e343719492 0x3a405243758b2a) (w 0x29616380130d7e 0xc8c18382571391 0x1d7c3d687c70516 0x57c28481c90b2a)) (q (w 0x1e8212bc2090326 0xdf42ca87ad0db2 0x82412b81411566 0xcba12bc193058e) (w 0x1d621bbc1810b2a 0x1d6c3af87670a22 0x1f1c2ca86008707 0x2d540d888a4870b)))) (q (q (q (w 0x24d44518ded0646 0xe0c1c2807d052a 0x95c28481c906ee 0x6c61c8815f0326) (w 0x69c20e8a8f0975 0x1f40c981b1001e 0x3bc0fb400f84ae 0x1eb41918595114a)) (q (w 0xe1400787230f56 0x7241bb83830516 0x95c0af83910a12 0x7aa007c2c70326) (w 0x69c25d40ef8b2a 0x3bc3d641b19492 0x153c2d1852f0362 0xfd446588ad09fa))) (q (q (w 0x1074622807f19be 0xd245248b670dca 0x1f413b800f0282 0x64c1638257030e) (w 0x3be0a0890a801f 0x57c25a8193001e 0x6942d4400f8722 0x34a0c9c61505c2)) (q (w 0x1c14b40d395a6 0x3dc0f482da834b 0x186030879c81ef 0xc1c184821b027d) (w 0x315417582e901ee 0x4fe003828c81ef 0x7320d8c5e504fd 0xb1c061813b00ca))))) (q (q (q (q (w 0x14e452d40c3801e 0x57c15f86e28277 0x29242b88bb483d3 0x15b40d8858b0f4a) (w 0x7ae16380131482 0xf1c29b8a931059 0x8841938a4d0ab2 0x7ac0ef81db0ade)) (q (w 0x3c2f282c703d2 0x7340c1837a83d3 0xa342c58cb30366 0x60e00785e502be) (w 0x6ce0af84c10ec5 0x162c3b189610f49 0x60c00984fd0362 0x60e16384f303d2))) (q (q (w 0xe242458069093d 0x1fec460855f0006 0x1764164839b041e 0xabc1fd8a8b04f6) (w 0x44c2b38b79105e 0x3c16381830a62 0xb1c09f83488007 0xc0af85e5001e)) (q (w 0x60e52484ba827f 0xf72067c5e5019d 0x4fc3d8875b0bca 0xd2c27e80ce827f) (w 0x20bc54585c90592 0x9dc09f85310ace 0x3c0af800300fa 0x242c2b68a408007)))) (q (q (q (w 0x88425f8a4c827f 0x23920f4c13f03b6 0x242c00141eb86a6 0x83e241800283ef) (w 0x13f40af80cf0025 0x130c2b6861b0b92 0xb1c00781e903ee 0x3e2001c20f0006)) (q (w 0x1d6437b858b0186 0x3c28982c70ec6 0x1f440dc87a48187 0x30c067c1b10b16) (w 0x6ca061c3db0006 0x179407b40f98bca 0x53a07bc3230516 0x3dc00981cd0106))) (q (q (w 0x1eec04387d10f4a 0x3e4300858b0e5e 0x57c00782c70186 0x162c05140878006) (w 0x5ac3ac40c3865e 0x6c613b814f8ec6 0x30c0d881a503c1 0x57c371800f010e)) (q (w 0x292405240878bca 0x3c04384510dc2 0x30e0fd8696814b 0x3da0d2c4af0d2d) (w 0xbbc36386cb0d72 0x2940098a49047a 0x57c16384510dc2 0x29600780870006)))))) (q (q (q (q (q (w 0x17940af80590f15 0x1c0207bc0a50006 0x1643aa41b199e2 0x21b434b41b982be) (w 0x6e414685970efe 0x57c00780a501ee 0x29604380030bca 0x1fc2cd834d136d)) (q (w 0x2845b38c17083a 0x1f429886e11492 0x2924643869e81ef 0x6e63ad866b0352) (w 0x7842cb80071b41 0x3dc1a581b900c2 0x21c052807d04ee 0x24a003c00f058e))) (q (q (w 0xc06740618bca 0x13040c8408781f2 0x3e41458087049e 0x1c00185e502be) (w 0x2f4127833a810f 0x2f62c5816c814b 0x67435740cf898a 0x93c2c584d50dd6)) (q (w 0x61c05280cf03c2 0x1a140038003010e 0x1a140308007001e 0x22ba001c007001e) (w 0x1f42003c3b10172 0x1e92030c3310982 0x13d42c587d10db2 0x57c0058013020a)))) (q (q (q (w 0xc163800f089a 0x21e001800f00a6 0x241b0823706d9 0xdac2c18a40814b) (w 0x213c151844503be 0x113452c80a50046 0x77c33c40b98a0a 0x213c22282a306d6)) (q (w 0x422011c5050046 0x141401180050012 0x1134043807d0172 0x8e00182c7001e) (w 0x141401180190271 0xa32001c00f0006 0x17940018bfb1122 0x7fc15a8468801f))) (q (q (w 0xc16380238fb2 0x120c3964087801e 0xc6c143881c819f 0x19043aa80f799e6) (w 0x17ac009847d0692 0xb1c0438507036a 0x1d6c3b18003001e 0x202c06740f98cc6)) (q (w 0xc36b80cf858e 0x120c00940f981f2 0x1b5c04841098bd6 0x3e413b85eb0006) (w 0x3e651280008123 0x1cb209cc2c702d1 0xb1c0af834903f2 0x22440438507001e))))) (q (q (q (q (w 0x3dc37d41698006 0x1e920c8c7010e12 0x1f246968787164a 0x5a40c8801f0982) (w 0x3c0af80910272 0x514001808709fa 0x21e001815f1122 0x1ec36741398cb6)) (q (w 0x2244043823e80f7 0x224409c41698006 0x243c08e41398006 0x295c1c086d50e1a) (w 0x676163848b03f2 0xc0438d650595 0x9cc5d7813904e6 0x41c38441b98122))) (q (q (w 0xb1c24581f90da2 0x3e04387d1001e 0x3c07c801f0e11 0x6e414685eb0026) (w 0x349c04882c702d2 0x3e0018891010e 0x3c13b85eb0271 0x7e448827e801f)) (q (w 0x3c16381090006 0xa34001880a801f 0xad41018afc810f 0x2463ec81ff0566) (w 0x8145248a57008d 0x23f45f8859b0ae6 0x90a023c5310a52 0x17ac00980f988a2)))) (q (q (q (w 0x824023850b051a 0x57c0078003058e 0x4260018bea820f 0x142c0234139820e) (w 0x5a60078003058e 0x1fdc17382590579 0xbf433641b98a62 0x3a414186cf0e36)) (q (w 0xb9c08982d905aa 0x3e400985910372 0x4e429881690fee 0xc16381070c66) (w 0x5a409c40e9801e 0xd9c44f8a4e820f 0x242c0cc814482d3 0x14c408385cf02d2))) (q (q (w 0xc0af80e90272 0x42410440e9801e 0x4260d78438820f 0x3c04382e30cc5) (w 0x3864201408781d2 0x19ac0d4820b0d3e 0x1bcc28585310eb6 0xb1c08380e9001e)) (q (w 0x60a09cc0870006 0x1ed41f681a70846 0x26dc5cb82690036 0xbc09c8a870ac2) (w 0xb1c37984fd010e 0xc0748d27001e 0xc067401b820e 0x2c041fa401b8036))))))) (q (q (q (q (w 0xbe298893f154e 0x1c34043c1a50dfd 0x4e625e8808819f 0x1d843e681a50f45) (w 0xc2c888950332 0x41c007801b01d2 0xdf403d8760828b 0x125c476850b0b22)) (q (w 0x278c27d802f030e 0xc07482c70832 0x51400781070036 0x278c6e384fa805f) (w 0x1234454828904d2 0xbc0cf858f08c2 0x41c00d8531028a 0xe001800f01d2))) (q (q (w 0x1c2437b80d50e01 0x6e406827e801f 0x209a017c0030335 0x1d8c3b38759002a) (w 0x57c493407b8ec2 0x3a604b828c81ab 0x1c32083c4830971 0x6943a14145904e)) (q (w 0x4bc35a41838ea2 0x67e21f80be825f 0x1fe032807f06b5 0xcf20d3c6810e09) (w 0x7f405c41a98006 0x6be55b84688173 0x2720dcc15f0a91 0x57c33a8a5710e2)))) (q (q (q (w 0x57c03041df8a12 0x359c2f080a680c3 0x6e40ef800f00c2 0x136c025855e801f) (w 0x315c1d683cd0ada 0x179c14280e714ae 0x12e3af8763036a 0x1d74030c065013d)) (q (w 0x190a0efc76304e6 0x12e007875b0096 0x136c265882d067d 0x173c0738a5718ae) (w 0x12a4092881c83c3 0x179c13987ad09de 0xae40f082851af2 0x3e00783491296))) (q (q (w 0xa2092c7eb14ad 0x3c02582b914ae 0x1acc4bf855a83d3 0xeb41b587eb0532) (w 0x9cc38687bf00c2 0x3c3ef8273175e 0x1e62007c1e90096 0x1e9440980650fd6)) (w 0x7a400787090f62 0xf8096 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8265069188807081066527),(1,1523767),(3,71032730763035866974978162),(5,129208120172658),(6,98967590600851),(7,594282251735396085450455367712),(8,247617327665761362970434330649),(9,14362787926),(10,47757182096774669063897120),(11,510066963740443338767048368150),(12,129208119894130),(13,1080992568865931382),(14,1139539912771092594),(15,131957100331126),(16,1008924524702572689),(17,76473413581747245987315826),(18,1040449725315743886),(19,127008760782983),(20,76170813101852734062551072),(21,13893034119),(22,4169414539314941124622),(23,12483739763),(24,1053963822799904966),(25,12214255649),(27,8855261394934149546010),(28,160150802749563547490833658203542719101068718572298265),(30,292188307457499280008945066006),(31,11145232421792892571975234841137797478884422377478),(33,8670938105125566800014),(35,1139543212379881654),(36,123707273224246),(38,1007731),(39,1035930181091352686),(40,1013396788046209054),(41,129208120254578),(42,936862535705043083),(44,8188248143),(46,8892371070160420970641),(48,5276264256018745393183),(49,435806883542358030672054009992),(52,6510215200),(53,8633724806971932811296),(55,450639494108667310295430193177),(57,963872583026892910),(59,623988277582909994477509926939),(61,623994323982922519193659588640),(62,1761313),(63,8855369487924222320699),(67,596756920231370167912130412574),(68,1013423726216323105),(69,554659403994738371469517439008),(72,1139534963022413938),(73,131955221282934),(74,6862706762709253701654),(75,126458938179703),(76,9298086856934883065887),(78,131956831371382),(79,4058734082569265209358),(80,123155906756641),(81,1080987066475348001),(82,71032730763035867243241586),(83,9298194903193161785376),(84,30226724568573833963102233),(85,1008908581716049953),(88,1080982120619196528),(89,8892371075658583056529),(90,4095424899937292460054),(91,71637525817834145318568143),(92,72544220187037719831429234),(93,1085494516071702642),(94,7718445111),(95,117112082677874),(96,128656685817911),(97,41875570499935333874520330499482976286),(99,1728663),(100,139098623991922),(101,314455304582158449827158671508229790629919),(103,623994626103570824082145673246),(105,1139543212648308850),(106,102262299803751),(108,1139539364021977202),(109,123707272380444),(111,15089589791725851959306),(112,132506655055921),(113,33249149604408520173936654),(115,1139539913106710642),(116,1035951621568151662),(118,8892371093247815540768),(119,1085496717913743546),(121,117660227362926),(123,9334565973783470530592),(124,1139543212379791474),(126,1139539913106628722),(127,9335137995814648029299),(128,1053965466295255136),(129,623989485475410170660885110814),(130,9298240000217968279584),(131,1035951617541562478),(132,132506251944093),(133,8523364149785433104498),(135,138548666654744),(136,8523328107241766830103),(137,139104395567159),(138,86869069914142),(139,138554169540718),(140,69521499480822018141249569),(141,1085494518218162208),(142,113813212414094),(143,1139543210769096880),(144,7896026148918587023374),(145,128658296488054),(146,1058464123824775310),(147,581901641826350283324570820722),(149,563008781253165082),(150,8486321997766038659104),(151,47153715040898917798707214),(154,1085496717175546009),(155,5111761502068101115119719795834912),(156,72846303590546745350946845),(157,1040455773099507881),(159,9335110971469380141228),(160,1085496716705767610),(161,138552290533454),(162,9297870646769508769822),(163,68727396483163),(164,1080987615492989040),(165,128655411011707),(166,8854955130916222459935),(167,1080966172868534330),(168,129206643695786),(169,131949046653024),(170,544750443661998666759114162314),(171,132497191215135),(172,4462590678790332860199390564941962),(173,549489186278031389),(174,2687554254552557837010256716076850511492677663),(175,1523835),(176,9334903776195881705586),(177,76170960189379726316666911),(178,8523364149775298715674),(179,8264961068879644639264),(180,1139544862318461133),(181,63229502644311),(182,7718420535),(185,1085494517614657647),(187,17594266632214),(188,17594266632206),(189,17594266599438),(190,32438814507037),(192,1035951070201561121),(193,623994626103678910473202745376),(196,76473413356543624581660786),(198,68725987041311),(200,626470203692648470263625941022),(201,1085496717041074321),(202,819718360207204383),(204,128657893744673),(205,12214755382),(206,76170849999871419479900215),(207,117109934940274),(208,131956495745048),(209,1080950780175761438),(210,72846303590546747431542816),(211,1035914783902056478),(212,12483551265),(214,6715177846115381198880),(215,626470204061493292943906594962),(216,8264852982488923332640),(217,131953878548538),(218,12483215473),(220,1080990366889304122),(221,1346594981489491974),(222,1053968770602229964),(223,118211795632242),(226,16106471459),(228,1139543212648317135),(229,9297996736012726255648),(230,127008023109774),(231,18777373921610780375939044306193563654),(232,98416089710726),(233,124804368777350),(234,14905419600110310195234),(235,20771215915283921690592547077647237145),(236,99515601338502),(238,115460868825202),(239,72542412009748394181656607),(240,76473229028727670611279986),(242,76171182081796595423379486),(243,31133529438102815655477258),(245,1139539913442295989),(246,9335151502765642449052),(247,9335151511563211997277),(249,1139543211641593970),(250,7600707119597777838106),(252,8523364149785366093938),(253,1135030262003638302),(256,8855364999162297057311),(259,128108608520396),(261,127555496779890),(262,8265069148673967128607),(265,4888632705347529723532616846295082),(266,9597493290),(267,1080982121894510673),(270,8855491099955353141262),(271,1139543211641249949),(274,4353683833213707083801),(275,67077927739447),(276,10994736881380184383498),(277,70728875476679835796291610),(280,5132046383321107766703052821061686),(281,102266125508746),(282,9335151504415446753448),(285,132506654998701),(288,8892366527523834789912),(289,1139543211305975922),(290,1080947481640878104),(291,963870386419859479),(292,1139543212648161466),(293,9335088385292863995920),(294,14832754830),(296,1085496717913800911),(297,69519949702098452505419799),(314,5111739211290151283331444780163159),(315,704545),(318,1085496718316462225),(319,12483215470),(320,5301944337),(322,14362820694),(326,8188248174),(327,72544035498890359457898518),(328,69520835334965726346870798),(332,1067469673812541582),(333,8671014676762847412338),(334,15705235579),(335,100617327632498),(336,102816350888050),(337,837769598330101906),(338,128657289822318),(339,56220363837385567313018912),(340,837768498751094899),(341,7718395937),(342,1035930179480764446),(344,1058459722154385550),(347,132506923622514),(348,131956831895670),(349,606659232653117013927694352498),(350,3758489632),(352,15570804917),(354,73751411801025943633633427),(356,1139545412074086607),(358,76473229096285514722025586),(360,1139539908878344306),(361,549499631370035223),(367,10604478497),(377,18278953995427402765298726676537360418),(378,8486466131096257806366),(379,123705662570529),(383,15100788769),(386,4058549434984543019022),(389,139104597401825),(390,806211407468380186),(393,139103993340018),(394,1823976542863245327),(395,4390680904153226805279),(402,17594266632209),(403,1058470170803470504),(404,15053106169082507026464),(405,9298239963925561212958),(408,1080932634005340191),(410,139103389237362),(414,10670751777),(421,1085494518957654222),(423,128650578870327),(424,4058734074872683814929),(426,1085496717980917967),(427,4026990624),(428,4026925088),(430,1085485721588998279),(431,9039913520095378473074),(433,626468390303955091414225977458),(434,563017030811738138),(440,13690945560),(441,131952066560054),(442,9298194927932777390112),(444,139103389270130),(445,8523364149783218503795),(446,9298244480723690864751),(447,9335151492319476555933),(449,9298194964221694754874),(454,126458200121478),(459,67077122220111),(472,1099007516862759026),(474,83572547788824),(477,76171181730478439482744864),(480,7600896314770646032442),(485,102265050619931),(488,10469253151),(496,1058462474557333643),(497,4169446095851635728398),(498,35969601881146181435129870),(501,9335133493865563725938),(503,1080987064059478112),(511,67077927690343),(513,623994626214580098034297872498),(517,6862837375895211745338),(521,837769594168786998),(523,116562259992721),(525,76170813101868129843077152),(527,14026547232),(528,13691699286),(531,8855405490876811829262),(532,1013409981917290519),(540,132506251952285),(543,117112149532786),(544,118211661160562),(547,1085494515870302376),(549,8264852992934283575322),(550,1139539913844637810),(552,132506655056079),(555,30238650343438),(561,123707541348467),(563,1053929182612865054),(564,1139542662825083061),(566,64877025181718),(568,531472590289027094),(573,1135030262003892257),(590,4353868500592926908441),(592,62128917184544),(593,53801811172329814988398618),(598,1139539913509093490),(601,623991300930503719674689994784),(603,1022375945392742442),(608,8188248177),(610,131951999451169),(611,8264852994036614610977),(614,9298167898636351176720),(615,63229301317719),(620,132506655056048),(621,139101979770994),(623,517964540790104138),(626,463918595744325646),(628,43432857034774),(630,68727396524142),(631,6510313504),(632,1035914782559182865),(635,30239791243289),(639,1135033562149380135),(642,129208120270962),(643,15705358563),(644,15436898419),(645,15705333875),(650,1139543208419901470),(654,70730425300448741004107824),(655,594273485252019158503968210975),(662,139102650859634),(666,9335137993614417010803),(670,8389574763),(673,7822351843439678726283),(675,1085497266461343889),(677,4612194984015260409915),(686,7600770169992560984078),(689,1053921485091233807),(699,83015275634702),(700,1008908581581832224),(703,128653464657950),(704,9298244509318241714380),(720,62126098210841),(722,1080966172666748955),(734,1085491219147604110),(735,436896997912600601),(737,134155586650226),(742,8707921675711766184050),(743,16980549746),(744,16443416690),(747,123705662603297),(751,1139543212648169641),(758,15053079155181659799606),(760,35667481079691416485224473),(765,1135035762783248462),(768,67077927714871),(774,1135030259319423072),(775,563017031416119356),(776,1139535512979595432),(777,563017030879117372),(787,139102315233394),(789,127007486189734),(792,1008927826928795800),(794,8634004068082786197558),(797,70727989974399908315381774),(799,1035945572643561502),(802,76473192207307015183794383),(805,1085491220019667089),(811,9298212942331757051934),(814,12416065568),(817,1135030263882399776),(818,1135035759159369752),(820,711649014735487006),(822,1139509673315336306),(828,76171182131347189663367340),(829,1035908187906162790),(831,1085494518890487981),(832,8188248167),(833,1080944184179867760),(834,132506923622625),(837,1135030263613931552),(839,391843406298734618),(840,1135007169910628406),(842,86871620321313),(843,72846303590546747498651680),(845,819738701105192983),(861,1134993975435706398),(866,954876934013198478),(876,68725987041312),(880,1085496717175546061),(881,131955220758646),(886,842271545871089778),(887,1135035756072149024),(889,9298244509318174752950),(901,139104060407922),(904,819735405792378934),(906,837749804301860922),(912,80273610948698),(916,113261912383542),(921,115461003321458),(924,1139534964968824946),(928,927843788423544859),(955,124259244089458),(969,7674777890844095938602),(972,1080950781652107279),(979,1099002568255373426),(985,15168348274),(994,53332488708128),(997,30239791251481),(1001,124257364779122),(1003,131956832059503),(1004,139103388975218),(1006,1035927979517992976),(1007,16108011631),(1008,495422350108647441),(1009,71032952232058840738758770),(1012,770202407363797126),(1013,1058459725644046478),(1015,139104060145778),(1016,14430077081),(1018,1035930175721955355),(1019,139103791677554),(1020,8855148803293056737310),(1022,115461271756914),(1024,64685132227683028017020978),(1028,8892371028374414917664),(1031,123708950945937),(1032,409860003831472142),(1035,1035951071812124711),(1037,123155906691105),(1038,139102986403954),(1040,1135033562149388407),(1041,247715573772001294),(1042,58827899101234),(1044,9335070435771178877042),(1049,1139514072167063666),(1052,950373334452945035),(1054,1035927980323299356),(1055,139102986281074),(1056,124257096343666),(1058,1134987379708313724),(1060,126457998794886),(1062,139103322218696),(1063,1017931175476478066),(1065,8264961083723386970126),(1067,14161641618),(1068,9298167872246662955040),(1069,963870386419589150),(1070,1135024766056366199),(1074,1008919576832638991),(1080,126458199466099),(1081,7600878297070984347680),(1082,1035941174596984862),(1083,138550948626493),(1085,1035930179346415677),(1087,1135035759427665981),(1089,1080977170870697999),(1091,16913350779),(1093,1085484072322039984),(1094,644044985431482393),(1096,16108044399),(1097,98968060395688),(1098,128657893744736),(1101,1085491219281461263),(1102,118207097659507),(1103,132506722214088),(1104,124255217016946),(1107,8634044614227690414194),(1112,495454786842574862),(1114,132506655105224),(1115,62126098219033),(1117,1053955573106524190),(1119,9335133491663318884466),(1122,531454995149824022),(1125,963869287847886962),(1126,531481384637095958),(1127,132505379938511),(1128,1058472916629209118),(1131,1139534964901707890),(1132,132506654974128),(1134,78622463754282),(1140,9335137989767737180274),(1142,132506655146150),(1144,16107307057),(1146,1135034661795692659),(1149,114363102093451),(1151,1810641),(1152,9335047914476117885042),(1154,16980254908),(1157,1843404),(1158,9335092951021140795506),(1161,86871082917903),(1162,9335137983717805637662),(1163,129207784546474),(1164,1085496718316396658),(1168,113260302041103),(1170,9335106467318923386994),(1173,67077592113207),(1175,819734300642762767),(1178,563014831990120539),(1181,1085496165339144306),(1183,132506654998704),(1185,1139543212379873485),(1188,9298244509318241820880),(1190,67077927714903),(1191,414381198463688730),(1193,1040449725517127830),(1199,1085494518957400233),(1201,7718420567),(1209,562999985160208413),(1219,127008761110697),(1221,14363025554),(1232,8265105231903792242871),(1233,2080555025),(1234,132506654843053),(1240,1139544861982859464),(1242,1058445978594369566),(1243,132506990731472),(1252,563003283695075360),(1257,9335151511563212128460),(1258,15089999657227509891106),(1266,391843406298734606),(1273,1139544860908806301),(1283,9335133493865228107976),(1285,7583760416),(1291,139103053611165),(1307,62128917176352),(1310,139104395845833),(1316,1671321),(1319,1139544862318362829),(1320,1085484072388919469),(1321,1085496717980852429),(1322,132505379643537),(1323,1761484),(1324,127008761307337),(1326,3579060181061500878873),(1327,132506923630817),(1328,1139539913106604205),(1329,139103791669429),(1333,1139539913106366621),(1336,126456051982426),(1338,8597223194671976145098),(1339,1135039612953878729),(1343,15436726383),(1349,139104597410001),(1352,118211325050904),(1363,9298244509318241714379),(1365,1058460275534569670),(1366,1035951071812313184),(1367,9298244509316899528908),(1369,139104396075212),(1370,132505111306409),(1378,134155922235561),(1385,16980386013),(1393,128655075270710),(1395,126458199982199),(1398,968387729405624455),(1405,819754099772031030),(1407,1085496716772876464),(1411,1053956125748215946),(1415,8117409665079062012051),(1421,130304208887976),(1422,1040449725315760273),(1423,1040448076048335047),(1424,4390834039735166697503),(1428,1040455773166624934),(1440,62129789255694),(1443,510087517066062525917873946656),(1444,8855274911783164182555),(1447,8523413693780991590534),(1448,927828394321231905),(1449,72543814313632103021019278),(1453,117659958960218),(1457,837768498281513018),(1475,138549069307934),(1477,8892141388778314014750),(1483,132506990731440),(1484,139104060137653),(1486,8855364996965891448886),(1490,116006396289046),(1494,927841589400092687),(1495,68723436552224),(1497,123159665287320),(1498,63228026216470),(1511,124806650757288),(1512,98967590600871),(1516,851249056633938012),(1517,1013396787711590534),(1518,1040418382992457758),(1519,1040418383730794526),(1520,124806986391724),(1522,98967590625448),(1524,1035941176207327271),(1525,15705358447),(1529,495422349840211985),(1537,1053944579600334891),(1541,7896044219949998620695),(1543,1035926881885814886),(1547,1085495067438088337),(1554,5111721881337825933207185560600721),(1561,15705161839),(1568,1139514620849135674),(1569,9003020035797189853336),(1570,132505044066449),(1574,1040445877024596103),(1576,134156593717432),(1578,68723436617760),(1579,1139539912234213546),(1585,8855364996965891227680),(1587,15906611353),(1591,8855446074959028486222),(1594,132506252443808),(1596,1135007168165494816),(1599,68727060520992),(1604,1085496717980688557),(1606,15100780689),(1607,684615869346873368),(1609,123709018079389),(1617,8707921672962383143112),(1624,128656685883470),(1625,16107815023),(1627,1134986277444886544),(1628,1080949679992332315),(1631,9297978747453142687798),(1634,69518547749551599627010079),(1635,309521885416420984745130975258),(1636,562999985160060959),(1648,9297978721614216740896),(1651,58827831762961),(1653,4390680905253208326175),(1657,7583793184),(1660,138554572234864),(1664,134155922120857),(1666,1085496718316396697),(1667,1080962878159519856),(1668,85214298890262),(1677,126456051982451),(1686,1080992565912535083),(1687,1135035759562022942),(1689,1053968764628787306),(1691,138548129783824),(1693,76473561110657242454491288),(1698,1035927980054863896),(1701,98967590600794),(1703,391856600438267929),(1704,126458199466074),(1706,391830761847857169),(1708,144132232251121683),(1710,1135009369000501275),(1711,1085481873164558512),(1715,1080990362393010288),(1719,7600770189238376595486),(1722,1040455771018895529),(1723,963857189662777374),(1726,963857191877664907),(1730,123155906789409),(1732,4543774787472882811956385713053832),(1735,8671005660219421368459),(1739,55616380669045303061651592),(1744,1008919576832491553),(1745,1035914782559707169),(1755,1085496716705276043),(1762,58827899101210),(1775,1035941176207663182),(1779,1053965468711075873),(1783,123155906248737),(1786,9298212913740494798880),(1808,37222197420689303460929253647274082444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb462b8b1d0fd1 0xfa025ca57039a 0xb45da807102ea 0x1d8c37b875b0eb2) (w 0x57c1ed87130eba 0xa142f181b4807f 0x7a61a4802b0096 0x1c243d880cb0f49)) (q (w 0x178c01f81e90f76 0xd24015804b050a 0x7320fbc00f0a8a 0xfc2c5828503be) (w 0x3c2a287630dee 0x1efc06587a8807f 0xdea065c331020a 0x2c7404280090aee))) (q (q (w 0x7340328a57075a 0xac06585e3050a 0xfc0fb800f0692 0xfe0fb803f0656) (w 0xecc52b81d1109d 0x21040528327075a 0xfc282898714b2 0x3e1a4802b001e)) (q (w 0x1f7c007815f020d 0x32e2418870807f 0xfe01f8313001d 0x106a082c4830051) (w 0x3c0d981078906 0x41415c41b3807e 0xfe007803f0366 0x341c0f88bdb05c9)))) (q (q (q (w 0xecc530813f17c2 0x7a40a486830552 0xd24015884d03d6 0x416007803f0926) (w 0x4fe241814f0509 0xcc43e8816b0f51 0xa14082813f0656 0xfc029800f0906)) (q (w 0x2aac1b6400f801e 0x124401a838d082e 0x363c26380fb1b2e 0x206c6c2807d0056) (w 0x8ca01ac0a105f6 0x315c208805514d6 0xfba01fca490996 0x9dc2f1815f032e))) (q (q (w 0x24d209fc00f020b 0x4fc38487010b16 0x9dc2f1803f08f6 0x37bc40d8d850142) (w 0x49c263403f801e 0x14144c38a59014a 0xd240158035007e 0x175a01fc00f00fa)) (q (w 0x3c01f80a58112 0x282a01fc01f001f 0xd6418e831f05e6 0x9cc11187270f6e) (w 0xfc6b38d330bc2 0x6e400788910006 0xc5413781d4807f 0x49e0f388b104c2))))) (q (q (q (q (w 0x20e425085430815 0x141c19a87b31092 0xa1445387150ec6 0x72c015875f0bce) (w 0x4fe00d875b0eb2 0xfca035c06b0f5d 0x88c25083fb11ba 0x20e42a1851d00d6)) (q (w 0x1ecc14f81d11092 0x224401583350fb2 0x3c01f813f0a0e 0x1b12035c2730692) (w 0x52623f87f1075e 0x49c0a48d590da9 0x1943df87370076 0x1acc139822304c6))) (q (q (w 0xd6418e831f19ce 0xeec63f82731aba 0x29c45388910056 0x9cc035841b1bea) (w 0x3c01f801b027e 0x20e42a1401b8692 0xac19a87b31092 0x1ac09587d080d7)) (q (w 0x339c01b86af0d06 0x6c69687c90b4a 0x141c1a4802b027e 0x128200dc03f001e) (w 0xa7c0e8806b0ff2 0x1c0463f870d0fb2 0xfc00d86f70e12 0x3c1a4802b0a0e)))) (q (q (q (w 0x78c032821c8037 0x29641428b29004a 0x7c448850b0bc6 0x5ea012c00f0036) (w 0x1c54032803b01be 0x42c0e685ed0d7e 0xac00184650916 0xb9201dc7130a26)) (q (w 0xdb408e85251342 0x189c06387d9160e 0xbec605817a807f 0x10fc01f818900ca) (w 0x1c5414f8627018e 0x7c012803b0056 0xfe1a4801b001e 0x1ccc254883f0cd9))) (q (q (w 0x1d7438980e280d7 0x19b4126883e814f 0x29c032898b0e66 0x2b1401d803f0012) (w 0x6c00f88910b9e 0x7e0128349001e 0x42c0e680790e29 0x1ec3b38285054e)) (q (w 0xd24015875b003e 0x9cc012801b001e 0x74c0e885c2803f 0x262c03584ee8077) (w 0x1ebc3d1813d02ca 0x6c2e78ac5001e 0x73201fc349004a 0xf1c53a406b91ba)))))) (q (q (q (q (q (w 0xb7441f87f71202 0xcd439986270cda 0xfc111806b1316 0x7c139800f1122) (w 0x9400d85cf158a 0x19740c4403f8692 0xa7c31380c7014f 0xfe0128349007e)) (q (w 0x23ea06fcc7f1ab9 0x111422c816f083e 0x15458f405780ae 0x2fc085c41707ee) (w 0x1acc2548057061a 0x19c18d887709de 0x594131835900ca 0x88c42c80df175e))) (q (q (w 0xac0af8df50776 0x7c01f82731122 0xd24007801b004a 0x2fe37787ae80af) (w 0x1c403681cf09dd 0x98c39b87bf0f52 0x2fc1118859175e 0x7c01f8057015e)) (q (w 0x7e007889104e6 0x42c1b581ef09dd 0x204434186af00ca 0x16943d2803719ce) (w 0x1d8c1a4802b0b9e 0x1e9201bc00f0f92 0x1ec401b87d1031a 0x7e00d8025003e)))) (q (q (q (w 0x966bb82150399 0x20fc29088ff0061 0x1ccc16e88930fee 0x173c56283350c4e) (w 0x262c14f80a6806f 0x940358037018e 0x9cc111870d0982 0x1bdc384870718fe)) (q (w 0xd240af801b003e 0x1ca00dc00f1122 0x3c448815f0906 0x120c3d3401f8036) (w 0x962e783eb0a0e 0x33441f8be10311 0x191446b80c71316 0x24940128483006e))) (q (q (w 0x3c03d803f87d6 0x7c24182850692 0x203c35940578036 0x1f341ac8ce710ee) (w 0xd24007803f175e 0x9cc02b801b003e 0xc00f803f026e 0x6c007834902be)) (q (w 0x7c01f832a80af 0xd2400d80570dee 0x7e082801b801e 0xfe13b88910231) (w 0x1264562837f02c1 0xbec2e788331492 0x1494018815480af 0xdb420b88a100be))))) (q (q (q (q (w 0x12441728c250932 0x131c14f80fb01a2 0xbec40d8187001e 0xac00d80a100ae) (w 0x1244085406b8692 0x28440d806b00f2 0xc6c6e2406b8036 0xfc6f7813d00d6)) (q (w 0x57c0558de7003e 0x22400d83d1001e 0x6a00fc01b07a2 0x7c00787070556) (w 0x141c1bc8102807f 0x1b6383870900fa 0x1ac23d81fb17b1 0x361401f806d00ae))) (q (q (w 0x1c2400d83490142 0x7c37b800f0e0e 0xd52007c01b014a 0x17841c1401b8a12) (w 0x142400781c90ebe 0x1fac52b8284803f 0x20443598065099e 0x1ea43e3859506a2)) (q (w 0x3c0e487370f7e 0x172c01c403f8a12 0x184c3078a5706e2 0x1a9c2a385610ad2) (w 0x9ac136871f0f3e 0x6c4664826904e2 0xc8c007815f175e 0x1fd466387a08073)))) (q (q (q (w 0xfc19180390bc2 0x188a00fc15f003e 0x31042b98b630bb6 0x31142bc81bd043e) (w 0xd441fd84a90d3e 0x1d743ad806909de 0x3c00f8beb0e26 0x1a65f5827e807f)) (q (w 0xa4c162406b803e 0x19ec607831b10f6 0x29541ac85f50bde 0x9a42d18c4500aa) (w 0x47c20785730d56 0x21c452b847d19ce 0xfc03585e11a66 0x7c00783490056))) (q (q (w 0x1f1c3fa8364807f 0x1ac2f08d330ebe 0x7e0af801f007e 0x188a01fc6e11565) (w 0x15d411d89a50592 0x142c476898717a2 0x298c51e889f007e 0xfd2035c4510a62)) (q (w 0x305c553826900c2 0x16441a8869f083a 0x186389875d0ec2 0x252036c45101e5) (w 0x1c6142875b1816 0xf6c0ae80390f51 0x341403882850bc6 0x7c228834900d6))))))) (q (q (q (q (q (q (w 0x58c3d14039801e 0x18403680718b22 0x7c298806b0072 0x3a00fc00f0692) (w 0x233c01840398492 0xcd43d9884911d2 0xac51e80390a0e 0x198c01cc00f0692)) (q (w 0x106c13f406d803e 0x3c0a0803914ae 0xe40368375003e 0x1e60348073803e) (w 0x1f3467380550d65 0x9a43f0407b908a 0x88c02a8a510d4e 0xdac3d187211a96))) (q (q (w 0x357c1fa4089881e 0x5e45d7806504d2 0xd047104095881e 0x16c02a81db0916) (w 0x4f41e587210112 0x103c03d80950252 0x1e401488a714ae 0x1cc5f5893b00da)) (q (w 0x3c1a4802b0072 0x114c4d0405b803e 0x14c401b87f7147a 0x1c413f403788a2) (w 0x24641a4803700c2 0x3c02d8531003e 0x1c655383f480db 0x339c0328cb7083a)))) (q (q (q (w 0x1ed43d4881109de 0x2972039c061017e 0x107436381c300ee 0x2abc2c0849108be) (w 0x1e7434b84a90176 0xd2401b806100e6 0x1144142801f1232 0x1de02d800f0a62)) (q (w 0x103c1348aa70f25 0x112a03cc53111b2 0x1dc20e81a5027a 0x88c03980790b02) (w 0x1840368633017e 0x16c2988919006e 0x7e0078349003e 0x7c382859501a9))) (q (q (w 0x50452b84b280b7 0x3c0af805b0072 0x18600f87050b2a 0x1a641fa827111b9) (w 0x233c3348055075e 0x18fc0df88a714ae 0xc8c412828d0506 0x88c02d80390e1a)) (q (w 0x1c142ca80610e0e 0x3c1a4802b02be 0x1c3202dc01f0dee 0x186380806b0186) (w 0x1844688037019d 0x7c37b870100b6 0x9ea00fc00f0692 0x6c12840378136))))) (q (q (q (q (w 0x32c034800f003e 0xdc63a401b803e 0x25242858d750b7a 0x1a1449f806b154e) (w 0xd2400d85310cfe 0x6e007801f0832 0x7c03480ef001d 0x6c01c801f020e)) (q (w 0x2146be82ba806f 0x257c17c81f1158a 0xa642238c750136 0x125c44f890b0792) (w 0x26dc49f848d0176 0x14c4228867f0926 0xd24015801b006e 0x6e007801f0832))) (q (q (w 0x15452a800d098d 0xffc52484911276 0xac0c080351bce 0x206c622841d0142) (w 0x17c1608170801b 0x227c52484470586 0x14c411d849918a2 0xbec20e8c45001a)) (q (w 0x57c0508d851036 0x6c0c3800f0692 0x13a006c01b014a 0x3e00683470fbe) (w 0x3400181b506e5 0x2041f08b528037 0x11040ee401f8766 0x20c0868aec8057)))) (q (q (q (w 0x7c0158710806b 0xc23e80e703c2 0x1d4200fc00d006a 0x2b9c139801f1392) (w 0xc39d87450e9a 0x341a3800f0036 0x31fc01187508037 0x3c001873b0e9a)) (q (w 0x341a3801b0a0e 0x3c01780b8801f 0xa8a00dc00d068e 0x262c313401f835e) (w 0x7e00681f9003e 0x285c0d58bb313a5 0x173c0c2815b0db6 0x31c06286268047))) (q (q (w 0x1d0c58380228057 0x24064802b00fe 0x1d440cd81f9003e 0x1d34601874b18fe) (w 0x340af80030e76 0x341a3801b001e 0x1d245738680801f 0x6c0a08a568037)) (q (w 0x1cec0af82490306 0x8c41ab401b8006 0x14c4628889f05ce 0x24427e85070426) (w 0x1cec0af819b0b9e 0xc3a585911806 0xc3a2801b18f2 0xd7c628400f801e)))))) (q (q (q (q (q (w 0x341a3800e8037 0x1d242ca80e8801f 0xd1c007815f0006 0x9cc0be401f801a) (w 0x1cec3a680490db6 0xd1c00780238006 0xd1c0cd402b801a 0x5fc038402f8006)) (q (w 0xdb444f894318ea 0x10642988685091a 0x3c00f84930056 0xc006833d001a) (w 0x1c246b78700801b 0x3e0068cb30002 0x3a00fc1ad0ea1 0xc631402b868e))) (q (q (w 0x3e0078347001a 0xc007802b0e89 0x1bda011c023001f 0x18fa015c00d0402) (w 0x353c3c140358906 0xa1401485e70496 0x13ac006808f0906 0xa615c802b001e)) (q (w 0xde006874103e9 0xf943fa83250d55 0xae43eb8217006e 0x34014892111e2) (w 0x35442f38cc4806f 0xac0148037050a 0x3c15c80350572 0x24a011c023068e)))) (q (q (q (w 0x3c2318029801a 0xd6241800e8057 0xde6a78075025d 0xe618d881d10ed) (w 0x343618d550d45 0x353c365809e809f 0x34490804f0c66 0x21dc4268038809f)) (q (w 0x3c646849319e6 0x18ec37d40398056 0x13c00689210dee 0x14c1398039092e) (w 0x3c0158035050a 0x2d22014c0290046 0xa040bc86af191a 0x3c01580531a5a))) (q (q (w 0x220c38487870046 0xa02014c00d0052 0xc39f869d1806 0x14c1a38035801a) (w 0x8c007802b0072 0xa400183730052 0x8e4a68276801f 0x57c007811904ed)) (q (w 0x175a014c00d0fae 0x3c014802b991a 0x206c24b86948053 0x8a027c00f0073) (w 0x36842c4802382be 0x16e00784c5001a 0x2f942e6822f02b1 0x6448b89871636))))) (q (q (q (q (w 0xcc0c3800d0a0a 0x152c6f740198006 0x11ec055800d1b42 0x17c00c800f1bce) (w 0x15c24c849106da 0xcc0508d8500b6 0x3c26280290006 0x3c027802b009e)) (q (w 0x1bea007c00f0352 0x34000401980b2 0xa60068a7f0003 0x120c014402b892e) (w 0xc1464683b4809f 0xde03a80371a9e 0x2d1c1a88c8d0d45 0xf0401b87170f02))) (q (q (w 0x29fc0148037801a 0x13c142802b001a 0x1ada015c2ad0053 0x9ac5d7404f8916) (w 0x1bc462a82f103ae 0x1784121870d0e06 0x1bec37b87010056 0xa40278705001a)) (q (w 0x21d417a8483001e 0xa60af800d0052 0x42cb87410ab9 0x3400780ff1242) (w 0x264000402b8052 0x2015c00d0056 0x3c006802b02e6 0xae24180018052)))) (q (q (q (w 0xac1a58a5f0a15 0x3c0148531001a 0x5cc01b402b8002 0xac2418497050a) (w 0x3c014800d0002 0x145448a823a8003 0x1c3201bc00f0057 0xdc1468d7701da)) (q (w 0xa40af800f0b2e 0x3400086fb0dee 0x10ac0438700806f 0xa0434c8b8b127e) (w 0x2ec111802b0e1a 0x1bdc37d803717ba 0xc01480010dea 0x8c000c00f001a))) (q (q (w 0x5c2011c00d14fe 0x292416080d700be 0xbec24c88f5116a 0xcc0c380a11b0a) (w 0x3fc29880030002 0x297c0078023001a 0x1f4006834b0a16 0x3c01185310002)) (q (w 0xa61cb81808047 0x2ec02e80b3088d 0x10e46d080a10052 0xcc01c802305be) (w 0x57c000818704ee 0x6007800d0006 0xc2094023805e 0xc00687288053)))))))) (q (q (q (q (q (q (q (w 0x32fa01bc029005f 0x400782430042 0x1d14006873b0046 0x2b9c01b40218006) (w 0xde011800f056e 0xe6001800d0c69 0x6943a884b7008d 0x1d2c601803915ce)) (q (w 0x3c3a18021006e 0x3439f80330e76 0x128a010c0030e8a 0x90c3a889730506) (w 0x3c00682b715ce 0xbc01483210046 0x1b6c39d87430266 0x4cc11580030042))) (q (q (w 0x8436d87430962 0x3439f873b0e8a 0x25c0a340218006 0x8c02980d30ea2) (w 0x1d0c0078021005e 0x12a44a740238006 0x1d2c1d380350c96 0x1b6c3a181330046)) (q (w 0x1cec39f80210212 0x4007800d0006 0x364c583348007 0x600083470005) (w 0xccc00040038606 0x861168000801f 0x2011c6ed0001 0xce400040298632)))) (q (q (q (w 0xd60018228805f 0x201bc3430001 0xc3c0004039868a 0x15e1888000809f) (w 0x202dc2a10001 0x2c3c000405f866e 0x1a63e9800080c3 0x2035cb990001)) (q (w 0xc00a406d8ffa 0x1ce3088000802b 0x203bcc890001 0x27cc0004079846a) (w 0x1f60a5800080f7 0x203fc90d0001 0xc01e40018162 0x7e5ce801e8007))) (q (q (w 0x13414e807d0019 0xcb41ac403d910e 0x12602486db0ea2 0x1d0a03ec13101b5) (w 0x2063a687510116 0x4c42e801516b5 0x20e68d809c802b 0x21668d804d0139)) (q (w 0x21e0bd80f50841 0x1d22044c8230d99 0x1074266408b8d02 0x1941fb83fb1136) (w 0x5ec4f28252811f 0x1e0c62286aa8123 0x244049c07500ce 0x1dc68d8681181e))))) (q (q (q (q (w 0x69a03bc509010a 0x346c09180771a36 0x1a0203bcd1b0116 0x63c12040919a36) (w 0x2140488da30316 0x13468d81a700ee 0xe9425784de80ef 0x107424b83f50f5a)) (q (w 0x19403386ab0f42 0x13dc366842104be 0x2162848a530f8e 0x294c042825d010d) (w 0xa34382850914fe 0x222042c0831a36 0x29fc12d8a531492 0x346c042828d0a12))) (q (q (w 0x5ea042c7050106 0x1b3407284f704aa 0x21410c89171492 0x1aa042c7050a12) (w 0x20c03b80850ace 0x1040dd803480d7 0x346c340806a806b 0x346c0918d1b0116)) (q (w 0x1ae3a3809e8083 0x712020c04d0081 0x1a3c0884077838e 0x11c448408382ee) (w 0x2162858041069e 0x9e0e68027169d 0x66a043c2d304c9 0x44c28a4085810a)))) (q (q (q (w 0x22405e87088113 0xdb402b81508117 0x9ec2ec85350736 0x2e5c4db80ff1516) (w 0x2140898567008e 0x13437140578082 0x15e02b80918bca 0x12a04accb30c01)) (q (w 0x532025c1cd113a 0x4c01f804d044e 0x22c02080850096 0xa3201fc19b00ae) (w 0x384043404b97be 0x2a4202bc04d02f6 0x15c2cb817b01ca 0x8e401a40578242))) (q (q (w 0x10201ac26504ce 0xa202bc09100ae 0x179402540858aa2 0x165c020803f0e1a) (w 0x252025c0570df6 0x9f402040578bf2 0x5c43240879242 0x21c00980f514be)) (q (w 0x1e2c02b85310bca 0x104025803f00ea 0x1bec5ef8058802f 0xfc02080170e1a) (w 0x1f4200bc0c10bca 0xd2025c04d044e 0x13f421885b7059e 0x1dc009802712a6)))))) (q (q (q (q (q (w 0x3ac07a80f102f2 0xd62f2817b01ba 0xd42c584270241 0x48201ac04d0a8a) (w 0x9e01a850b004e 0x19402081cd002d 0x323436c87b0806b 0x3d40bb87a51972)) (q (w 0x162c3cc81cd0026 0x9c032804b02da 0x9e020803f002e 0x5ec07a84510025) (w 0x12e0208017004e 0x11c421a84ed0f51 0x23c01a836f0026 0x9c2f2808302ea))) (q (q (w 0x194020803f002e 0x1aca02bc04b00ce 0x1662cc8275083a 0xdc452486d90d91) (w 0x1a14370805909ee 0x15c12d80350026 0x5c013804b00ce 0x9a00bc041007e)) (q (w 0x5c285803f0de6 0x2f7c11340178082 0x5c020803f0e1a 0x1f12013c0170e12) (w 0x1bfc01f870103f6 0x1040138685002e 0x179400b870d08ce 0xd4434e4017807e)))) (q (q (q (w 0xdc00b819a804f 0x3e0078468802f 0x9b40eb89d506ad 0x9da01ac32904d6) (w 0x1304051403f92c6 0x13400b82770bc6 0x162c0c781a08083 0xfe0208017007e)) (q (w 0x1541e9806103b1 0x26dc11d8a49088e 0x12e20e8c4d188a 0x5c01f819502ad) (w 0x178c00c403f806e 0x284026804b04ee 0x61c020881b1b0a 0x178c0d3803f002e))) (q (q (w 0x13401f801704ee 0x9dc2f181a28033 0x106026803f002e 0x64020843900a1) (w 0x5e01f8017030e 0x1b0a00cc0470de5 0x5a01fcbe9118a 0xe8403140178072)) (q (w 0x17c03988bf0936 0x1872020c5cf03da 0x67c020802f010a 0x7401d8023011a) (w 0x5c2e784ad089a 0x362402280ac8077 0xc0445f8211120a 0x1b4313804f1a76))))) (q (q (q (q (w 0x7401d80091316 0x2600b85cf089a 0x20043a280f70e99 0x1544014828305ae) (w 0xbc69d861d05ce 0x91c25685cf0382 0x113400e8ae70142 0x5ea004c009002e)) (q (w 0x5c05081911242 0x64468480088053 0x7412380a10052 0x16fc35e4009802e) (w 0xb9c63782d70e8a 0x91c0c885cf1a76 0xa0c57380a10026 0x189c02780170c4e))) (q (q (w 0x262c00b844d003a 0x5c00e8009000a 0x145d98ab2800b 0xc2c00b8037003a) (w 0x2002c0170b9e 0x1dfa004c0171416 0x13a4361877d093a 0xa600b8052803b)) (q (w 0xbe0098a0b0a3d 0xee36182ed0e7d 0x91c468802f09d2 0xd2c05080170016) (w 0x14c00b800b0a0a 0x284505400b802e 0x1a42017c0170002 0x13a4087869b05da)))) (q (q (q (w 0x1d245ce83e48083 0x1041468ceb155a 0x41398a7f00ea 0x1bd2020c03b002e) (w 0x104022c6b705da 0x2840058005005e 0x106087828c805f 0x1bc34d404781ca)) (q (w 0x13a402387450d7a 0x9c40c9869c8097 0x39415e804d84d2 0x13a40258d4508fa) (w 0x377c112404b94fe 0x12c361873f17d2 0x1c0c37880348097 0x1bec38082bd0e1a))) (q (q (w 0x10201ac04b0d6e 0x1bc35e404185da 0x13a434d80410e8a 0x12e026809e8083) (w 0x1046a282ed0e8e 0xec23e804500ea 0x28453f802f006a 0x1e0a017c0050016)) (q (w 0x13a439f80358006 0x23343824041802e 0x112020c0410dea 0x2b9c020803b09d2) (w 0x2c050802f048e 0x10621484e8805f 0x1e0c6ef84290005 0xbc00b80410e7e))))))) (q (q (q (q (q (q (w 0x26d435d40418016 0x29fc0028041008b 0xdc01782f70016 0x407b8852800b) (w 0x2e03a80170486 0x20a2017cc330549 0x173c1b18c4300f2 0x4c123801c8083)) (q (w 0x760508005005e 0x5c000800b10e5 0x5ea028c0170486 0x91c02ac5eb175a) (w 0x28400e80510026 0x1462fd828c803b 0x1d145ce83e30e85 0x5c0008b210e96))) (q (q (w 0xc5c035405780ea 0x15c03a84d904d2 0x202bc02f1866 0x1b0c0508017116e) (w 0x15c01d811b0e7e 0x14201dc0a1000a 0x91c02a8c3309d2 0x1400e803b0026)) (q (w 0x14017401d8142 0xbc0058dde805f 0xa32005c01d0142 0xee27480e50cca) (w 0x1af43a2806f0e85 0x4b4556403b8076 0x14201dc03b1042 0x30cc005803b1bbe)))) (q (q (q (w 0x2e00e80a1000a 0x1cfa01dc24709d1 0x91c573803b007e 0x2e050801d0016) (w 0x76383853d0e19 0x17a4382811b0011 0x1bd417680a1005e 0x1c22004c00b0d6e)) (q (w 0x216c45b801d0112 0x2c35b86f50012 0x120c004c0050142 0x13a4658828c8017) (w 0x2c12380051866 0x2c009824700aa 0x216a005c00905ee 0x2400588bb0906))) (q (q (w 0x1601c8037000a 0x173c5698a4f1215 0x14e43f14009802e 0x8433c8be506ce) (w 0x215a005c50500d2 0x110447f84731556 0x14b200ec01701ce 0x5c00e8627009e)) (q (w 0x2e94009401d800a 0x8601b8ae7048e 0x13c3f78905016d 0x113425680210c4e) (w 0x740028017006e 0x295c03f84da803b 0x13c26d4021802e 0x12c403d883c805f))))) (q (q (q (q (w 0x2ab453884ef0952 0x173c012829d0982 0x740108001006e 0x142288021802e) (w 0xcd42398030804b 0x5c39c88cf03e6 0x1401080250a0e 0x18c45034021803a)) (q (w 0xc04102862b1766 0x3c00280370082 0x5ec42d4025802e 0xa64218846d00ca) (w 0x26c401783c90c4e 0x941f584931216 0x8412380130b9e 0x1400e8017006e))) (q (q (w 0x9400e80d8804b 0x189a012c021002e 0x227c229881d009e 0x242988a3d0936) (w 0x1401280170042 0xc044678ab4805f 0x2403487b30082 0x8400b8005006e)) (q (w 0x740178507004a 0x7617f80a08013 0x323c36440098012 0x5c241819d08ae) (w 0xdc34581cd00ca 0x22dc37a40218906 0xdc00080210d6e 0x860048017000a)))) (q (q (q (w 0x9614688b719f1 0x96012810f0489 0x1d343a185f10e89 0x2a43d2402f8d7a) (w 0x54c36887bb0e5e 0x14c01780250b16 0x8400a801311a2 0x9600b80370012)) (q (w 0x540128891022d 0x8600480370042 0x5ec20c806500e1 0x1d2c00887a2804b) (w 0x2254367872b0f72 0x6c173828d0b22 0x5c01b84511232 0x221c53b8531004a))) (q (q (w 0xa32008c0171232 0x544438011022a 0x8448c8451048e 0x2400b8005006e) (w 0x6e00186cc8023 0x1302010c0170b42 0x843a187510bfa 0x19409286aa8043)) (q (w 0x35142f484571346 0x1940924025806e 0xdc4d1817b0d3a 0x194092892e805f) (w 0x940174031806e 0xb2017c0370042 0x11c38787470062 0x38a016c037005e)))))) (q (q (q (q (q (w 0x39438787470062 0xdc017802d1a8a 0x413980050012 0xb600887df002e) (w 0xb44da8b870981 0x2400b80370002 0xbe147874c805b 0x8435b87cb0de9)) (q (w 0x91c573802f04e6 0xbe443809c8043 0x22dc139804902cd 0xbc4108d4514e2) (w 0x84000802d006e 0x440048017006e 0x2bfc0df888a8043 0x10746db82690046))) (q (q (w 0x5c69b84f706ba 0x5c00d89a3051a 0x2954607401b808e 0x268c04986ab005b) (w 0x11c00b817b0006 0x6c28380690eee 0x295457d4003802e 0x6e00b80690eee)) (q (w 0x1c44011819f0099 0x141c0188db701c6 0x1a741ae8c450036 0xc387874706a2) (w 0x92001c017006e 0x8e01b8d4501ca 0x141c03487770059 0x268c3ee8c450046)))) (q (q (q (w 0xdc6a285e901ca 0xc40254023802e 0xc011874708fa 0xdc00880210012) (w 0x311400d4025800a 0xd443ee401b806e 0x1d1c01285070036 0x2400180230e1e)) (q (w 0x1401b80110042 0x1c145c3892a8007 0x4400480030dea 0x22340214003806e) (w 0x4545f587490d9a 0x11f446780030b2a 0x4400b8005006e 0x153c00340038042))) (q (q (w 0x222c2d383f506d2 0x311420e826900ca 0x43c69b84f713ca 0x5c01b828d1346) (w 0x4c14688870dc2 0x1b32003c03715ce 0x1e0038595016a 0x1c00dc1150d75)) (q (w 0x5c01b8ae7048e 0x1d1403e8176800f 0x1bd435e8743093a 0x4c1238ae7000e) (w 0xdc00880210006 0xe400e8009000a 0x5c27480348007 0x1e2458002800b))))) (q (q (q (q (w 0x205c4328b410f61 0x3d400240098fbe 0x4657380058026 0x4ec48b82070535) (w 0xec42e880070016 0x2e00b844d0a0a 0xa6403289e50d15 0x2964651836d0792)) (q (w 0x174400380130016 0x2344282844d0762 0x13bc004400b802e 0x292416680fd0952) (w 0x2c00180170916 0x28dc0a1828c8013 0x745908dde803b 0x7c00b80010fbe))) (q (q (w 0x79400b8001041a 0x400880808003 0x6004800b03ca 0x2fcc03282b11a6d) (w 0x13fc67c827304ca 0x1f7c14687df0006 0x400380150d76 0xdc00587df0012)) (q (w 0x1cc47f85de8003 0x5c25687ef0e16 0xada004c0010ace 0x1c002400b802e) (w 0x2434580010016 0x142458ae6800b 0x16000800b0006 0x1400180070269)))) (q (q (q (w 0x45402240018002 0xdc00480170002 0x1624b80028003 0x5c16840018002) (w 0x2600082df0006 0x17ac262858b0c19 0x65c01982770012 0x1832005c00b0002)) (q (w 0xcc13b80090bd6 0x2c0c08595032e 0x17ac004801b0002 0x413b80170066) (w 0xa4427284f08013 0x324c5a8891307f6 0x61c0528029191a 0xb7c01b800904ee))) (q (q (w 0x5a452440018002 0x14c400180170b9e 0x1ba443f81388013 0x2022005c59106fa) (w 0x2f3a008c4bd065a 0x100c0db805d04f2 0x5c298820b0032 0x1b6c01380198006)) (q (w 0x2600487510022 0x20fc02f8c670fdd 0x3c2e78d010cda 0xa32007c0170006) (w 0x2244008c007002a 0x6e000800f110e 0x3e40898d011195 0x5c298820b0b9e))))))))) (q (q (q (q (w 0x2c146401d8006 0x1c00a8101002e 0x400d801d110e 0x45c2b1817a8017) (w 0x5407a800b0032 0x6c00e80070026 0x122c00640078002 0xc00b87d900b6)) (q (w 0x2fac01e80110017 0x1e00080070a0e 0x36146848b0029 0x16445718003001e) (w 0x1c3c00480010e96 0x43a585910e8e 0x1d0c0058ce08013 0x1c3a280090a0e))) (q (q (w 0x216c26040078002 0x4001848b0afe 0x32004c0070e12 0xc004802b1a5e) (w 0x40038017022a 0x4283800a8007 0x43838709028a 0x195a004c7050bd2)) (q (w 0x1c142f480090112 0x1c08a86f50006 0xe01b8001002e 0x46f386071bdd) (w 0x40cc828d0006 0xc13b80330bd6 0x1c8005006e 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h95 h96 h97 h108 h109 h114 h124 h184
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z981 18),Z2019,(R u63 Z3135 63)⟩,⟨Z341,(R (R Z1233 u87 87) u96 96),(R u108 Z2254 108),Z3810⟩,⟨Z544,(R Z1441 u96 96),Z2511,Z3972⟩,⟨(R u95 Z764 95),Z1789,(R Z2804 u114 114),Z4106⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1037 23),Z2052,(R (R Z3227 u125 125) u128 128)⟩,⟨Z399,Z1280,(R Z2297 u173 173),Z3904⟩,⟨(R u108 Z601 108),(R u32 Z1503 32),Z2623,(R Z3998 u109 109)⟩,⟨(R u32 Z793 32),(R u108 (R u98 Z1840 98) 108),Z2901,(R Z4127 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1107 82),Z2106,(R u63 Z3272 63)⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2368,Z3926⟩,⟨Z638,(R Z1548 u96 96),(R u124 Z2693 124),Z4039⟩,⟨(R Z826 u96 96),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z4153⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u23 Z1151 23) u31 31) u151 151),(R u98 Z2160 98),Z3553⟩,⟨Z516,(R u95 Z1378 95),(R u63 Z2396 63),Z3950⟩,⟨Z711,(R u34 (R u1 Z1668 1) 34),Z2753,Z4060⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1979 u167 167),(R u63 Z3029 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1000 82),Z2028,(R u63 Z3139 63)⟩,⟨(R Z350 u87 87),Z1247,(R u108 Z2258 108),Z3848⟩,⟨Z551,(R (R Z1470 u31 31) u157 157),(R (R Z2538 u97 97) u114 114),Z3977⟩,⟨Z778,(R Z1794 u97 97),(R u63 Z2814 63),Z4111⟩⟩,⟨⟨(R u65 Z129 65),Z1048,Z2056,(R u63 Z3234 63)⟩,⟨Z403,Z1286,Z2329,Z3909⟩,⟨Z618,(R u32 Z1514 32),(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨(R u32 Z797 32),Z1875,(R (R Z2910 u119 119) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),Z2117,Z3318⟩,⟨(R u65 Z449 65),Z1343,Z2374,Z3931⟩,⟨Z650,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2722 u181 181),Z4044⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z2965,Z4158⟩⟩,⟨⟨Z309,Z1182,Z2190,Z3613⟩,⟨Z522,(R u32 Z1395 32),(R u63 Z2402 63),Z3956⟩,⟨Z719,(R u98 Z1736 98),Z2782,Z4079⟩,⟨(R u23 Z934 23),Z1985,(R u63 Z3036 63),(R u23 Z934 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1010 82),Z2041,(R Z3200 u190 190)⟩,⟨Z380,Z1260,(R u124 (R u108 Z2265 108) 124),Z3866⟩,⟨Z560,(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3984⟩,⟨Z784,(R u34 Z1812 34),(R u63 (R u23 Z2821 23) 63),Z4116⟩⟩,⟨⟨Z175,Z1069,Z2064,(R u63 Z3239 63)⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2333,Z3915⟩,⟨Z622,Z1532,(R u124 Z2678 124),Z4010⟩,⟨Z808,Z1888,(R Z2933 u185 185),Z4137⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R u34 Z2135 34),Z3328⟩,⟨Z486,Z1356,(R Z2378 u109 109),Z3936⟩,⟨(R Z666 u109 109),(R u32 Z1623 32),Z2733,Z4049⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R u124 Z2994 124),Z4164⟩⟩,⟨⟨(R u23 Z317 23),(R u32 (R u23 Z1190 23) 32),(R Z2196 u171 171),Z3642⟩,⟨Z529,(R u32 Z1411 32),(R (R Z2458 u44 44) u176 176),Z3961⟩,⟨Z723,Z1763,Z2789,Z4091⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),(R u124 Z3112 124),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1023,Z2045,Z3223⟩,⟨Z386,Z1268,(R u124 (R u108 Z2269 108) 124),Z3897⟩,⟨Z593,(R Z1498 u125 125),(R Z2615 u179 179),Z3994⟩,⟨(R u32 Z789 32),(R u98 Z1829 98),Z2859,Z4121⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1077 18),Z2088,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),Z2341,Z3920⟩,⟨Z632,Z1536,(R u124 Z2682 124),Z4016⟩,⟨Z816,(R (R Z1903 u97 97) u109 109),Z2946,Z4143⟩⟩,⟨⟨Z277,(R u23 Z1136 23),(R u98 Z2152 98),Z3495⟩,⟨Z498,(R (R Z1366 u31 31) u155 155),(R u63 Z2388 63),Z3942⟩,⟨Z703,(R (R u32 (R Z1630 u31 31) 32) u160 160),(R (R Z2748 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨(R u82 Z903 82),Z1955,(R u124 Z3003 124),(R u82 Z903 82)⟩⟩,⟨⟨Z330,Z1227,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z539,(R u124 Z1429 124),(R u108 Z2474 108),Z3967⟩,⟨(R (R Z748 u31 31) u143 143),Z1778,Z2799,Z4101⟩,⟨(R Z966 u87 87),(R (R Z2010 u111 111) u119 119),(R u63 Z3125 63),(R Z966 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),Z2020,(R u63 Z3136 63)⟩,⟨Z344,Z1235,(R u124 (R u108 Z2255 108) 124),Z3814⟩,⟨Z545,Z1447,Z2512,Z3973⟩,⟨(R u95 Z767 95),Z1790,(R Z2805 u114 114),Z4108⟩⟩,⟨⟨(R u65 Z125 65),(R u23 Z1038 23),Z2053,(R Z3229 u128 128)⟩,⟨Z400,Z1282,(R Z2299 u173 173),Z3906⟩,⟨(R u108 Z606 108),(R u32 Z1504 32),Z2624,Z3999⟩,⟨(R u32 Z794 32),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1109 82),(R (R Z2111 u97 97) u109 109),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2369,Z3928⟩,⟨Z645,(R u127 (R u95 Z1592 95) 127),(R Z2696 u114 114),(R Z4040 u109 109)⟩,⟨(R Z828 u96 96),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z4154⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R u23 Z1153 23) u31 31) u151 151),(R u98 Z2161 98),Z3560⟩,⟨Z517,(R u95 Z1379 95),(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z2755,Z4061⟩,⟨Z917,(R Z1982 u167 167),(R u63 Z3030 63),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1007 82),Z2031,(R u63 Z3140 63)⟩,⟨(R Z351 u87 87),Z1248,(R u124 (R u108 Z2259 108) 124),Z3849⟩,⟨Z554,(R (R Z1471 u31 31) u157 157),(R (R Z2539 u97 97) u114 114),Z3978⟩,⟨(R u32 Z780 32),(R Z1795 u97 97),(R u63 (R u23 Z2815 23) 63),Z4113⟩⟩,⟨⟨(R u65 Z130 65),Z1057,Z2057,(R u63 Z3235 63)⟩,⟨Z404,Z1288,Z2330,Z3912⟩,⟨Z619,(R u32 Z1515 32),(R (R Z2645 u119 119) u123 123),Z4007⟩,⟨Z804,Z1877,(R Z2911 u128 128),Z4133⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),(R u34 Z2122 34),Z3321⟩,⟨(R u65 Z450 65),Z1350,Z2375,Z3932⟩,⟨Z652,(R u32 Z1617 32),(R Z2724 u181 181),Z4045⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z2972,Z4159⟩⟩,⟨⟨(R u23 Z310 23),(R u32 (R u23 Z1184 23) 32),(R (R Z2191 u44 44) u171 171),Z3632⟩,⟨Z524,(R u32 Z1399 32),Z2435,Z3957⟩,⟨Z720,(R u98 Z1739 98),Z2783,Z4081⟩,⟨(R u23 Z935 23),Z1988,(R u63 Z3037 63),(R u23 Z935 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1011 82),Z2042,(R Z3201 u190 190)⟩,⟨Z382,Z1264,(R u124 (R u108 Z2266 108) 124),Z3868⟩,⟨Z564,Z1478,Z2594,Z3985⟩,⟨(R u32 Z785 32),(R u98 Z1826 98),(R u63 Z2823 63),Z4118⟩⟩,⟨⟨Z184,(R Z1070 u87 87),Z2070,(R u63 Z3241 63)⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2336,Z3917⟩,⟨Z628,Z1533,Z2679,Z4011⟩,⟨Z810,Z1894,(R Z2934 u185 185),Z4138⟩⟩,⟨⟨(R u65 Z239 65),(R u23 Z1130 23),(R u108 (R u98 Z2145 98) 108),Z3488⟩,⟨Z491,Z1361,(R Z2379 u109 109),Z3937⟩,⟨(R Z669 u109 109),(R (R u32 (R Z1627 u31 31) 32) u160 160),Z2736,Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R u124 Z2995 124),Z4166⟩⟩,⟨⟨Z318,(R u32 (R u23 Z1191 23) 32),(R u108 Z2198 108),Z3665⟩,⟨Z530,(R Z1418 u60 60),(R Z2459 u176 176),Z3962⟩,⟨Z724,Z1765,Z2793,Z4093⟩,⟨Z953,(R Z2006 u111 111),(R u124 (R u108 Z3113 108) 124),Z953⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u23 Z1025 23),Z2046,(R (R Z3224 u125 125) u128 128)⟩,⟨Z387,Z1271,(R u108 Z2271 108),Z3899⟩,⟨(R u108 Z595 108),Z1500,(R Z2616 u179 179),Z3995⟩,⟨Z790,(R u108 (R u98 Z1836 98) 108),Z2875,Z4123⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2093,(R u63 Z3266 63)⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),Z2343,Z3921⟩,⟨Z633,Z1545,(R u124 Z2690 124),Z4034⟩,⟨Z818,(R (R Z1904 u97 97) u109 109),Z2947,Z4145⟩⟩,⟨⟨Z282,(R u23 Z1139 23),(R u108 (R u98 Z2154 98) 108),Z3496⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u155 155),(R u63 Z2390 63),Z3944⟩,⟨Z704,(R (R u32 (R Z1631 u31 31) 32) u160 160),(R (R Z2750 u119 119) u125 125),Z4056⟩,⟨(R u82 Z906 82),Z1958,(R u124 Z3004 124),(R u82 Z906 82)⟩⟩,⟨⟨Z331,(R (R Z1229 u87 87) u96 96),(R u108 Z2250 108),Z3756⟩,⟨Z541,(R u124 Z1430 124),(R (R Z2485 u111 111) u128 128),Z3969⟩,⟨(R (R Z749 u31 31) u143 143),Z1779,(R Z2800 u114 114),Z4103⟩,⟨(R Z969 u87 87),Z2011,(R u63 Z3126 63),(R Z969 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),Z2021,(R u63 Z3137 63)⟩,⟨(R Z347 u87 87),Z1236,(R u108 Z2256 108),Z3817⟩,⟨Z546,Z1455,Z2525,Z3975⟩,⟨(R Z772 u111 111),Z1791,(R u63 Z2808 63),Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R u23 Z1039 23),Z2054,(R u63 Z3232 63)⟩,⟨Z401,Z1283,(R Z2300 u173 173),Z3907⟩,⟨(R u108 Z607 108),Z1510,Z2636,Z4000⟩,⟨Z795,Z1852,(R (R Z2907 u119 119) u128 128),(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),(R (R Z2112 u97 97) u109 109),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z446 65),Z1337,Z2370,Z3929⟩,⟨Z646,(R u127 (R u95 Z1595 95) 127),Z2700,Z4041⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4155⟩⟩,⟨⟨Z300,(R (R (R u23 Z1154 23) u31 31) u151 151),Z2170,Z3582⟩,⟨Z518,(R Z1391 u123 123),(R u63 Z2399 63),Z3952⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),Z2779,Z4062⟩,⟨(R u23 Z922 23),(R Z1983 u167 167),(R u63 Z3031 63),(R u23 Z922 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1008 82),Z2039,Z3177⟩,⟨(R Z352 u87 87),Z1254,(R u124 (R u108 Z2261 108) 124),Z3854⟩,⟨Z556,(R (R Z1473 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),Z3980⟩,⟨Z782,(R Z1796 u97 97),(R u63 Z2817 63),(R Z4114 u109 109)⟩⟩,⟨⟨Z139,Z1058,Z2059,(R u63 Z3237 63)⟩,⟨Z405,(R u18 Z1290 18),Z2331,Z3913⟩,⟨Z620,(R u32 Z1516 32),(R (R Z2646 u119 119) u123 123),Z4008⟩,⟨Z805,Z1881,Z2912,Z4135⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R u34 Z2125 34),Z3325⟩,⟨(R u65 Z452 65),Z1351,(R Z2376 u109 109),Z3934⟩,⟨Z656,(R u32 Z1618 32),(R Z2726 u181 181),Z4046⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),(R Z2991 u60 60),Z4161⟩⟩,⟨⟨(R u23 Z314 23),(R u32 (R u23 Z1187 23) 32),(R (R Z2193 u44 44) u171 171),Z3639⟩,⟨Z525,(R u32 Z1400 32),(R (R Z2456 u44 44) u176 176),Z3958⟩,⟨Z721,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,(R Z4083 u109 109)⟩,⟨(R u23 Z936 23),Z1991,(R Z3042 u60 60),(R u23 Z936 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),Z2043,Z3220⟩,⟨Z383,Z1265,(R u108 Z2267 108),Z3895⟩,⟨(R (R Z588 u44 44) u140 140),(R u95 Z1484 95),Z2613,Z3986⟩,⟨Z786,(R u108 (R u98 Z1827 98) 108),(R u63 (R u23 Z2824 23) 63),Z4119⟩⟩,⟨⟨Z185,(R Z1072 u87 87),Z2076,(R u63 Z3242 63)⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2338,Z3918⟩,⟨Z630,Z1534,Z2680,Z4012⟩,⟨Z812,(R (R Z1899 u97 97) u109 109),(R Z2935 u185 185),Z4140⟩⟩,⟨⟨Z244,(R u23 Z1132 23),(R u98 Z2148 98),Z3489⟩,⟨Z492,(R (R Z1363 u31 31) u155 155),(R Z2380 u109 109),Z3939⟩,⟨(R Z670 u109 109),(R (R u32 (R Z1628 u31 31) 32) u160 160),Z2745,Z4053⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z2997,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u23 Z320 23),(R u23 Z1192 23),(R u108 Z2200 108),Z3670⟩,⟨Z531,(R u124 Z1424 124),(R (R Z2460 u44 44) u176 176),Z3964⟩,⟨Z735,Z1769,Z2794,Z4095⟩,⟨Z963,(R (R Z2008 u111 111) u119 119),(R u124 (R u108 Z3117 108) 124),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u23 Z1027 23),Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨Z388,Z1274,Z2283,Z3901⟩,⟨(R u108 Z598 108),(R u32 Z1501 32),(R Z2619 u179 179),Z3996⟩,⟨(R u32 Z791 32),(R u98 Z1837 98),Z2897,(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1083 18),Z2094,(R u63 Z3267 63)⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),Z2345,Z3923⟩,⟨Z634,Z1546,(R u124 Z2691 124),Z4036⟩,⟨Z821,Z1905,Z2948,Z4147⟩⟩,⟨⟨Z287,(R u23 Z1148 23),(R u108 (R u98 Z2157 98) 108),Z3498⟩,⟨Z512,(R u95 Z1368 95),(R u63 Z2392 63),Z3945⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z4057⟩,⟨(R u82 Z907 82),Z1959,Z3010,(R u82 Z907 82)⟩⟩,⟨⟨Z333,(R (R Z1230 u87 87) u96 96),(R u124 (R u108 Z2252 108) 124),Z3765⟩,⟨Z542,(R u124 Z1436 124),Z2488,Z3970⟩,⟨(R u95 Z756 95),Z1780,(R Z2801 u114 114),(R Z4104 u109 109)⟩,⟨Z970,Z2013,(R u63 Z3127 63),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z999 82),Z2025,(R u63 Z3138 63)⟩,⟨(R Z349 u87 87),Z1242,(R u124 (R u108 Z2257 108) 124),Z3823⟩,⟨Z550,(R (R Z1469 u31 31) u157 157),(R (R Z2537 u97 97) u114 114),Z3976⟩,⟨Z777,Z1792,(R u63 Z2811 63),Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1043,Z2055,(R u63 Z3233 63)⟩,⟨Z402,Z1285,(R Z2302 u173 173),(R Z3908 u109 109)⟩,⟨Z612,(R u32 Z1513 32),(R (R Z2641 u119 119) u123 123),Z4005⟩,⟨(R u32 Z796 32),Z1866,(R (R Z2909 u119 119) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1114 82),(R (R Z2115 u97 97) u109 109),Z3317⟩,⟨(R u65 Z447 65),Z1341,Z2371,(R Z3930 u109 109)⟩,⟨Z647,(R u127 (R u95 Z1598 95) 127),(R Z2721 u181 181),Z4042⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4157⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R u23 Z1155 23) u31 31) u151 151),Z2186,Z3602⟩,⟨Z519,Z1394,(R u63 Z2401 63),Z3955⟩,⟨Z718,(R u98 Z1735 98),Z2781,Z4064⟩,⟨(R u23 Z924 23),(R Z1984 u167 167),(R u63 Z3035 63),(R u23 Z924 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1009 82),Z2040,(R Z3199 u190 190)⟩,⟨Z353,Z1259,(R u108 Z2262 108),Z3857⟩,⟨Z558,(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3983⟩,⟨(R u32 Z783 32),(R u34 Z1800 34),(R u63 Z2820 63),Z4115⟩⟩,⟨⟨Z172,Z1059,Z2063,(R u63 Z3238 63)⟩,⟨Z406,(R u18 Z1297 18),Z2332,Z3914⟩,⟨Z621,Z1525,Z2647,Z4009⟩,⟨Z807,Z1882,Z2930,Z4136⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R u34 Z2134 34),Z3327⟩,⟨Z455,Z1355,(R Z2377 u109 109),Z3935⟩,⟨Z658,(R u32 Z1620 32),Z2732,Z4047⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),(R u124 Z2992 124),Z4162⟩⟩,⟨⟨Z315,(R u23 Z1189 23),(R (R Z2195 u44 44) u171 171),Z3641⟩,⟨Z528,(R u32 Z1406 32),(R (R Z2457 u44 44) u176 176),Z3960⟩,⟨Z722,Z1746,Z2788,Z4085⟩,⟨Z941,Z1997,(R u124 (R u108 Z3111 108) 124),Z941⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1021,Z2044,Z3222⟩,⟨Z385,Z1267,(R u124 (R u108 Z2268 108) 124),Z3896⟩,⟨(R (R Z590 u44 44) u140 140),(R u95 Z1485 95),Z2614,Z3993⟩,⟨(R u32 Z787 32),(R u98 Z1828 98),(R u63 (R u23 Z2826 23) 63),Z4120⟩⟩,⟨⟨(R Z190 u66 66),(R Z1075 u87 87),Z2083,(R u63 Z3244 63)⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),Z2339,Z3919⟩,⟨Z631,Z1535,(R u124 Z2681 124),Z4015⟩,⟨Z814,(R (R Z1900 u97 97) u109 109),(R Z2938 u185 185),Z4141⟩⟩,⟨⟨Z275,(R u23 Z1133 23),(R u98 Z2151 98),Z3493⟩,⟨Z497,(R (R Z1364 u31 31) u155 155),(R u63 Z2385 63),Z3940⟩,⟨Z702,(R (R u32 (R Z1629 u31 31) 32) u160 160),(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z2998,(R u82 Z901 82)⟩⟩,⟨⟨Z328,Z1224,(R u108 Z2205 108),Z3703⟩,⟨Z532,Z1428,(R u108 Z2472 108),Z3965⟩,⟨(R (R Z747 u31 31) u143 143),Z1777,Z2795,Z4097⟩,⟨(R Z964 u87 87),(R (R Z2009 u111 111) u119 119),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z964 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1032,Z2051,(R (R Z3226 u125 125) u128 128)⟩,⟨Z395,Z1277,Z2295,Z3902⟩,⟨(R u108 Z600 108),(R u32 Z1502 32),(R Z2620 u179 179),(R Z3997 u109 109)⟩,⟨Z792,(R u108 (R u98 Z1839 98) 108),Z2898,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1103 82),Z2100,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2367,Z3924⟩,⟨Z637,(R Z1547 u96 96),Z2692,Z4038⟩,⟨(R Z824 u96 96),(R u34 Z1906 34),Z2958,Z4151⟩⟩,⟨⟨Z288,(R (R (R u23 Z1150 23) u31 31) u151 151),(R u108 (R u98 Z2158 98) 108),Z3524⟩,⟨Z513,Z1369,(R u63 Z2394 63),Z3949⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u82 Z910 82),Z1965,(R Z3016 u114 114),(R u82 Z910 82)⟩⟩,⟨⟨Z335,(R (R Z1232 u87 87) u96 96),(R u108 Z2253 108),Z3771⟩,⟨Z543,(R u124 Z1440 124),Z2499,(R Z3971 u109 109)⟩,⟨(R u95 Z758 95),Z1782,(R Z2802 u114 114),Z4105⟩,⟨(R u18 Z972 18),Z2016,(R u63 Z3128 63),(R u18 Z972 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
