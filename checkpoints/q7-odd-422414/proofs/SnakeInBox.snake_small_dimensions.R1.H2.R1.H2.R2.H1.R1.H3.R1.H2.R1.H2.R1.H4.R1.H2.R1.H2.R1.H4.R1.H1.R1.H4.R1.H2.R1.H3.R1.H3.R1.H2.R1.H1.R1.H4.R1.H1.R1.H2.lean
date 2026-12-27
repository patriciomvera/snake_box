import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (lf 2214846489) (lf 12819226783) (lf 13282196222757233557544)) (node (node (lf 112711552868493) (lf 95667980976156) (lf 112711552868493) (lf 112711552868493)) (lf 7046832169) (lf 1053962173398221003) (lf 1657386792527724592)) (node (node (lf 12013707411) (lf 136351119769646) (lf 12013707411) (lf 12013707411)) (lf 97318524477583) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (node (lf 87421711769747) (lf 16644874360) (lf 87421711769747) (lf 87421711769747)) (lf 16443154581) (lf 53332555767837) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (lf 88521357631633) (lf 1679561) (lf 130307900334283)) (node (node (lf 96216999387275) (lf 10603642910) (lf 96216999387275) (lf 96216999387275)) (lf 58827026571307) (lf 14832771277) (lf 7718199347)) (node (node (lf 954862087250813074) (lf 119859250413626) (lf 954862087250813074) (lf 954862087250813074)) (lf 7583703085) (lf 133605361344659) (lf 3260675)) (node (lf 6862900449933387776138) (lf 136901614280857) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 9664118800) (lf 110511187370119) (lf 110511187370119)) (lf 417827) (lf 13893165191) (lf 68727060930605)) (node (node (lf 7600842271574581174410) (lf 1335350) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167022219) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 711652314142883974) (lf 16912449603) (lf 711652314142883974) (lf 711652314142883974)) (lf 1080961229026295952) (lf 14094483606) (lf 3277077)) (node (lf 121508719730837) (lf 102816351084699) (lf 123709890896033) (lf 3162451))) (node (node (node (lf 10403045515) (lf 95667712540696) (lf 10403045515) (lf 10403045515)) (lf 1876137) (lf 1044949476249747592) (lf 8855504637150434525356)) (node (node (lf 7674638247921714299016) (lf 16241680498) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611234445) (lf 114912858316945) (lf 8121131065)) (node (node (lf 828750302635278484) (lf 136354072559706) (lf 828750302635278484) (lf 828750302635278484)) (lf 3557187605) (lf 121510733439179) (lf 3260709)) (node (lf 88521357582479) (lf 4094009373) (lf 1908965) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (lf 6509830175) (lf 1441184869865881632) (lf 16712016073)) (node (node (lf 918828892453732493) (lf 113260167282716) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879653543) (lf 1053962173398212746) (lf 132507057856689)) (node (node (lf 14161207443) (lf 13825065014) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715651750) (lf 1728595) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 133056611369066) (lf 102814874558611) (lf 102814874558611)) (lf 3691405351) (lf 105181121517887267174711324) (lf 3473723))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 123705863954577) (lf 1876173) (lf 129207851638955)) (node (node (lf 113809185431687) (lf 119857371365406) (lf 113809185431687) (lf 113809185431687)) (lf 58827831861259) (lf 14832738445) (lf 133605898215603)) (node (node (lf 17044108140551) (lf 128655343566906) (lf 17044108140551) (lf 17044108140551)) (lf 7583703057) (lf 6241853525) (lf 3482023)) (node (lf 8043618171440365453450) (lf 136351858458776) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 900803498022609030) (lf 119856431841296) (lf 900803498022609030) (lf 900803498022609030)) (lf 1466531) (lf 7047028807) (lf 139104396091627)) (node (node (lf 82209907429036952849072140) (lf 13825064995) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1417261) (lf 1712209) (lf 139104933028053)) (node (node (lf 84626873552489231146975240) (lf 15369617486) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 63225878454323) (lf 53332287332377) (lf 3244315)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 123709823778976) (lf 3211609))) (node (node (node (lf 13624369291) (lf 113259898847256) (lf 13624369291) (lf 13624369291)) (lf 1026919682631073954) (lf 50033081278475) (lf 1974511)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 132506252353743) (lf 66528306077785)) (node (node (lf 17044376608787) (lf 128657893703776) (lf 17044376608787) (lf 17044376608787)) (lf 7852204085) (lf 120960977617050) (lf 3211559)) (node (lf 7010483411371519295630) (lf 103916399665309) (lf 15638225063) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (lf 2214830097) (lf 175925618933792) (lf 9150666052578913616040)) (node (node (lf 25840603766799) (lf 128653330300956) (lf 25840603766799) (lf 25840603766799)) (lf 11879653513) (lf 7315497035) (lf 1085498367919587504)) (node (node (lf 7748434236364146507923) (lf 1876022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959233624260750) (lf 14698586323) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 3825655861) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 123705863905425) (lf 1468213065706651654) (lf 1062978719843958954)) (node (node (lf 113810124955787) (lf 128653464518686) (lf 113810124955787) (lf 113810124955787)) (lf 96218878664843) (lf 44535523139599) (lf 1099011914909499570)) (node (node (lf 10256632912558071889926) (lf 138550948364346) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 97318524493969) (lf 16443416787) (lf 3424519)) (node (lf 85837127663781805736280076) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3342663))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 368681) (lf 5973286921) (lf 139104127639725)) (node (node (lf 88520417992841) (lf 15033172003) (lf 88520417992841) (lf 88520417992841)) (lf 7315234859) (lf 62128917192783) (lf 9298276040562678857908)) (node (node (lf 101715094462613) (lf 136353267253326) (lf 101715094462613) (lf 101715094462613)) (lf 133603213615283) (lf 12691900403601361141784) (lf 3408159)) (node (lf 1302559) (lf 4094124085) (lf 13060808269526108487714) (lf 3490139))) (node (node (node (lf 42333143965709) (lf 15369175064) (lf 42333143965709) (lf 42333143965709)) (lf 11342766215) (lf 113813212455051) (lf 16040943823)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 138553498501216) (lf 50029725442067) (lf 50029725442067)) (lf 12416622771) (lf 53332555817045) (lf 3326251)) (node (lf 855771900802154638) (lf 139100906021021) (lf 15235342503) (lf 3309929)))) (node (node (node (node (lf 1543577607) (lf 3342709) (lf 1543577607) (lf 1543577607)) (lf 53328528744465) (lf 680003) (lf 1630362445917470794)) (node (node (lf 25840603750407) (lf 138548935098396) (lf 25840603750407) (lf 25840603750407)) (lf 15637749897) (lf 14027432139) (lf 1990771)) (node (node (lf 86321931657363) (lf 16643981366) (lf 86321931657363) (lf 86321931657363)) (lf 3288719377) (lf 133604958691475) (lf 3162371)) (node (node (lf 120407194820747) (lf 138555109113976) (lf 120407194820747) (lf 120407194820747)) (lf 3825639449) (lf 121510733389981) (lf 3473729))) (node (node (node (lf 9740205152083120300038) (lf 85771570872336) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1008894837821472912) (lf 1646791) (lf 62129722712141)) (node (node (lf 113811198697607) (lf 138549069316126) (lf 113811198697607) (lf 113811198697607)) (lf 129204227498123) (lf 1504245711217672206) (lf 68727597867061)) (node (node (lf 10671562903) (lf 15704342595) (lf 10671562903) (lf 10671562903)) (lf 132503030800529) (lf 16443416725) (lf 3457297)) (node (lf 121508719730843) (lf 105016045559963) (lf 1585320401323098192) (lf 3408207))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 1417379) (lf 13490512009) (lf 132507057627309)) (node (node (lf 114910844559497) (lf 15704809578) (lf 114910844559497) (lf 114910844559497)) (lf 7315365933) (lf 62128917192777) (lf 205616728391734)) (node (node (lf 101715094446217) (lf 15369715802) (lf 101715094446217) (lf 101715094446217)) (lf 1089970077883973778) (lf 1558296054712647754) (lf 3522847)) (node (lf 1288046537603203086) (lf 33539064504349) (lf 860261) (lf 3375457))) (node (node (node (lf 95118293049483) (lf 136349643374616) (lf 95118293049483) (lf 95118293049483)) (lf 3288670247) (lf 129207314800843) (lf 16040714415)) (node (node (lf 5570453523) (lf 15369355310) (lf 5570453523) (lf 5570453523)) (lf 1360113478899384334) (lf 132505178546321) (lf 2072701)) (node (node (lf 32437673615371) (lf 16108003440) (lf 32437673615371) (lf 32437673615371)) (lf 12416622741) (lf 51133398294557) (lf 3506479)) (node (lf 18144022470673) (lf 1135011022429913260) (lf 130857454583974) (lf 3457387))))) (node (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (lf 53328528793625) (lf 105015844126878) (lf 16712081641)) (node (node (lf 112711552966797) (lf 10469425180) (lf 112711552966797) (lf 112711552966797)) (lf 3825541129) (lf 981897982156300426) (lf 1657386792259289136)) (node (node (lf 14161191059) (lf 138550143057966) (lf 14161191059) (lf 14161191059)) (lf 105015105904807) (lf 8855446076609906966672) (lf 139104664527069)) (node (node (lf 87421711769739) (lf 16912449637) (lf 87421711769739) (lf 87421711769739)) (lf 3825655859) (lf 68725987057741) (lf 3211577))) (node (node (node (lf 79187223900077411688054791) (lf 3449251) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123705863954589) (lf 1745097) (lf 130307900334251)) (node (node (lf 113809185431691) (lf 102265185058846) (lf 113809185431691) (lf 113809185431691)) (lf 58827831877675) (lf 15906513101) (lf 134706483716307)) (node (node (lf 954862087519248530) (lf 123157785346106) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695672337) (lf 1089990970819895442) (lf 3293443)) (node (lf 8043492070650799079562) (lf 136901614182553) (lf 123709890863261) (lf 3195205))) (node (node (node (lf 92919001391241) (lf 102264245534736) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 1630343) (lf 110016382146554406048989228)) (node (node (lf 7600842271574581174406) (lf 12482723875) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 6862972516324592599178) (lf 1071971074416656526) (lf 139104664576213)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 1080961228892078224) (lf 1720470) (lf 3211543)) (node (lf 121508719730829) (lf 7010609527555859234970) (lf 15101296848) (lf 3277139))) (node (node (node (lf 11476787339) (lf 10200989720) (lf 11476787339) (lf 11476787339)) (lf 1482925) (lf 1663051) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218155) (lf 123709085573321) (lf 8121032793)) (node (node (lf 828750302635278472) (lf 138553095848026) (lf 828750302635278472) (lf 828750302635278472)) (lf 7852171315) (lf 121510733439131) (lf 3309861)) (node (lf 105014166282391) (lf 8389107757) (lf 1941733) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 175925887434800) (lf 16712016041)) (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (lf 12416524455) (lf 1679437) (lf 132507057660081)) (node (node (lf 12013756563) (lf 14630469686) (lf 12013756563) (lf 12013756563)) (lf 8781442908838841073806) (lf 63228026200147) (lf 139104597410012)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 3691405335) (lf 123709890978005) (lf 3506491))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 88521223381137) (lf 1876181) (lf 1071986469458690250)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (lf 90067113590792198824411146) (lf 15906480269) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 131953878499386) (lf 30238650343447) (lf 30238650343447)) (lf 91882494582086001678942224) (lf 7852466261) (lf 3514795)) (node (lf 8043618172539877081226) (lf 136351858360472) (lf 9298167940976811344076) (lf 3342661))) (node (node (node (lf 900812294115631238) (lf 123154966773776) (lf 900812294115631238) (lf 900812294115631238)) (lf 1859747) (lf 5973352521) (lf 132507057873101)) (node (node (lf 82209907429036952849072136) (lf 13825761358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288703019) (lf 53331750412365) (lf 139104933028021)) (node (node (lf 84628054252200188107210772) (lf 128656685744206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 32439284424723) (lf 66526963769417) (lf 3391773)) (node (lf 8117414157133615939724) (lf 846779546229620890) (lf 15101198496) (lf 3359067))) (node (node (node (lf 13624500363) (lf 119856968712216) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 99739700883462732043010058) (lf 16175194319)) (node (node (lf 1543675923) (lf 11677384750) (lf 1543675923) (lf 1543675923)) (lf 12684992653) (lf 123709085573265) (lf 66527500640313)) (node (node (lf 17044376608779) (lf 131956428636256) (lf 17044376608779) (lf 17044376608779)) (lf 4094074901) (lf 120960977551514) (lf 3309863)) (node (lf 720663361889681550) (lf 139100906021045) (lf 16040927431) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (lf 53328528777233) (lf 1441184869865881632) (lf 1925227)) (node (node (lf 43432789811215) (lf 131951865233436) (lf 43432789811215) (lf 43432789811215)) (lf 15637815465) (lf 7315529805) (lf 1085498367919390896)) (node (node (lf 15944596496403) (lf 15704342582) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 16309199059) (lf 1139544861982818492)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 139103053766869) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 725166411895472272) (lf 13893181639) (lf 1071985919098699946)) (node (node (lf 113811198697611) (lf 131951999451166) (lf 113811198697611) (lf 113811198697611)) (lf 129204361732267) (lf 1504246261309063238) (lf 133605831098546)) (node (node (lf 87421443301523) (lf 13825065027) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 14295916693) (lf 3211529)) (node (lf 121506840682651) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3162443))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 434221) (lf 7047028745) (lf 130307900154029)) (node (node (lf 97316511015049) (lf 15033720928) (lf 97316511015049) (lf 97316511015049)) (lf 4094042157) (lf 53331750412305) (lf 991347)) (node (node (lf 101715631349911) (lf 138552290541646) (lf 101715631349911) (lf 101715631349911)) (lf 133602810945683) (lf 1794139) (lf 3440927)) (node (lf 1288047087694594070) (lf 4094124077) (lf 16309379299) (lf 3539291))) (node (node (node (lf 86321394720907) (lf 128653061865496) (lf 86321394720907) (lf 86321394720907)) (lf 11745419399) (lf 129207314784459) (lf 16040943791)) (node (node (lf 3422740499) (lf 119858445107246) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 132505178579089) (lf 16712106168)) (node (node (lf 50031738724379) (lf 15704342629) (lf 50031738724379) (lf 50031738724379)) (lf 12685058227) (lf 53332555817037) (lf 3359023)) (node (lf 855771350710796430) (lf 139100905971869) (lf 130857454813382) (lf 3342697)))) (node (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (lf 6509830169) (lf 811075) (lf 1630362445917470762)) (node (node (lf 43432789794823) (lf 10603487262) (lf 43432789794823) (lf 43432789794823)) (lf 8560118009301034123400) (lf 14832738507) (lf 7852679251)) (node (node (lf 99516339658901) (lf 16912449590) (lf 99516339658901) (lf 99516339658901)) (lf 7583703087) (lf 16309248211) (lf 3187075)) (node (lf 120409073901723) (lf 3825541145) (lf 139103053766813) (lf 3506497))) (node (node (node (lf 9740205152083657170950) (lf 86871082516496) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1008894837687255184) (lf 13490512007) (lf 68726792478797)) (node (node (lf 113811198828687) (lf 11677319203) (lf 113811198828687) (lf 113811198828687)) (lf 102816082649227) (lf 114912858300615) (lf 112434528969722038816768052)) (node (node (lf 10268893319) (lf 16107044931) (lf 10268893319) (lf 10268893319)) (lf 797232803100295312) (lf 1098999269653364884) (lf 3490065)) (node (lf 121506840682637) (lf 103916399648939) (lf 1585320401323098144) (lf 3457359))) (node (node (node (lf 10403029131) (lf 86871619387416) (lf 10403029131) (lf 10403029131)) (lf 1482915) (lf 15638077641) (lf 139104127393965)) (node (node (lf 114910844690577) (lf 16107044899) (lf 114910844690577) (lf 114910844690577)) (lf 7315234829) (lf 62128917192721) (lf 2039929)) (node (node (lf 101715631349897) (lf 128657491050586) (lf 101715631349897) (lf 101715631349897)) (lf 1482805) (lf 1558296054712647706) (lf 3178789)) (node (lf 88521357615255) (lf 68723570860085) (lf 893029) (lf 3408225))) (node (node (node (lf 112710479093899) (lf 138548666662936) (lf 112710479093899) (lf 112710479093899)) (lf 3825541159) (lf 120410416439435) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 128654538260526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360112928808026126) (lf 132506252353681) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 16241279077) (lf 50029859659787) (lf 50029859659787)) (lf 16443187381) (lf 51133398229021) (lf 3522863)) (node (lf 2214846493) (lf 1135011022027194524) (lf 130857051930790) (lf 3506539))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (lf 2214846481) (lf 4094107697) (lf 16175145161)) (node (node (lf 918828891648401546) (lf 102265050841116) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046897705) (lf 1053955576194228362) (lf 132507192074449)) (node (node (lf 10403111059) (lf 12482723894) (lf 10403111059) (lf 10403111059)) (lf 105015105872015) (lf 8855446076609906933904) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 16913309820) (lf 102815008792731) (lf 102815008792731)) (lf 3825655847) (lf 53332555702301) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 88521357598865) (lf 1876169) (lf 130307900137643)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 14027432077) (lf 134706483716275)) (node (node (lf 1237015) (lf 12483076154) (lf 1237015) (lf 1237015)) (lf 3288670225) (lf 5973385299) (lf 3326211)) (node (lf 8043618172539944263826) (lf 101716906541208) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 110511187435657) (lf 9664225296) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 5436416071) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (lf 8633913991695816810658) (lf 1071971074416623758) (lf 139104664576181)) (node (node (lf 48932092846103) (lf 123159127523406) (lf 48932092846103) (lf 48932092846103)) (lf 1466419) (lf 1622166) (lf 3424537)) (node (lf 6936696433977169445004) (lf 855787295844221098) (lf 123709823778976) (lf 3293523))) (node (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (lf 1876141) (lf 50033081294923) (lf 9298240007367613317292)) (node (node (lf 7674638256168252850312) (lf 16644333688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 132505178595529) (lf 8121032761)) (node (node (lf 828750302635262088) (lf 15033213024) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094107701) (lf 120960977617098) (lf 3326245)) (node (lf 105014032031895) (lf 8389107741) (lf 2007269) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 2214830105) (lf 175925887434784) (lf 136905372803273)) (node (node (lf 17043571204103) (lf 123155772080156) (lf 17043571204103) (lf 17043571204103)) (lf 15637749927) (lf 5436448843) (lf 132506789224625)) (node (node (lf 14161240211) (lf 15033172022) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651726) (lf 63228026183699) (lf 139104597409980)) (node (node (lf 102814874558603) (lf 138554169589866) (lf 102814874558603) (lf 102814874558603)) (lf 3691307031) (lf 123709890977997) (lf 3522875))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 123705863938201) (lf 125358554317000) (lf 1071986469458690218)) (node (node (lf 113810124972175) (lf 10604027934) (lf 113810124972175) (lf 113810124972175)) (lf 90068884478223274941366282) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 30238650327059) (lf 133053390143546) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526737) (lf 5973385237) (lf 3547567)) (node (lf 1286173) (lf 1531963) (lf 8265136760400524181660) (lf 3162439))) (node (node (node (lf 900812294652502150) (lf 15369109520) (lf 900812294652502150) (lf 900812294652502150)) (lf 368675) (lf 7047094345) (lf 132507057873069)) (node (node (lf 79724190736521) (lf 14630469667) (lf 79724190736521) (lf 79724190736521)) (lf 4094009387) (lf 62127843434573) (lf 136905641074869)) (node (node (lf 88520954929301) (lf 131955220676686) (lf 88520954929301) (lf 88520954929301)) (lf 63225878437907) (lf 53332287234073) (lf 3522845)) (node (lf 8117414155484147122316) (lf 855786745484361882) (lf 123709823778976) (lf 3391835))) (node (node (node (lf 7453250302387237781643) (lf 123155503644696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10846928731713944436742) (lf 99740291233316286277107722) (lf 16175194287)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 132505178595473) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 133055940280416) (lf 32437673631771) (lf 32437673631771)) (lf 7852236853) (lf 120410617757850) (lf 3326247)) (node (lf 855771900802187414) (lf 103916399599773) (lf 15637995687) (lf 3178857)))) (node (node (node (node (lf 89070240874630) (lf 3277173) (lf 89070240874630) (lf 89070240874630)) (lf 6509830173) (lf 581699) (lf 59930565173291)) (node (node (lf 43433863553039) (lf 133051376877596) (lf 43433863553039) (lf 43433863553039)) (lf 12416524425) (lf 5436448781) (lf 1085498367650955440)) (node (node (lf 29138736029715) (lf 16107044918) (lf 29138736029715) (lf 29138736029715)) (lf 3288719405) (lf 14295916691) (lf 1958079)) (node (node (lf 120407194820755) (lf 136355683172466) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 121510733455517) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 1008894837821505688) (lf 13893181639) (lf 1941613)) (node (node (lf 96217938911367) (lf 133051511095326) (lf 96217938911367) (lf 96217938911367)) (lf 102815948431499) (lf 1504246261309063182) (lf 2007157)) (node (node (lf 10268893331) (lf 14630469699) (lf 10268893331) (lf 10268893331)) (lf 132503030849681) (lf 16443482325) (lf 3326217)) (node (lf 86322065875085) (lf 1414162721943142426) (lf 1843297) (lf 3342667))) (node (node (node (lf 2885902347) (lf 136349106503696) (lf 2885902347) (lf 2885902347)) (lf 10773348927599370633250) (lf 14027399367) (lf 139104396091597)) (node (node (lf 114908697059465) (lf 1876131) (lf 114908697059465) (lf 114908697059465)) (lf 3288702989) (lf 62127843434513) (lf 991287)) (node (node (lf 101715094462601) (lf 123159932829786) (lf 101715094462601) (lf 101715094462601)) (lf 133603213598867) (lf 51133398278171) (lf 3473695)) (node (lf 1288047087694594062) (lf 4094124061) (lf 1089999767986790562) (lf 3244381))) (node (node (node (lf 95117487743115) (lf 131951596797976) (lf 95117487743115) (lf 95117487743115)) (lf 783718705347707014) (lf 120410282221707) (lf 1958095)) (node (node (lf 5570224147) (lf 123156980039726) (lf 5570224147) (lf 5570224147)) (lf 1360113478899417126) (lf 132506252353737) (lf 136905574121656)) (node (node (lf 32437673615379) (lf 15705350250) (lf 32437673615379) (lf 32437673615379)) (lf 16443154611) (lf 68725987057755) (lf 3408175)) (node (lf 1318945) (lf 139100905906333) (lf 130857454813350) (lf 3359083)))) (node (node (node (node (lf 4764852231) (lf 3211639) (lf 4764852231) (lf 4764852231)) (lf 6509830161) (lf 696393) (lf 1630362445917274154)) (node (node (lf 43433863667727) (lf 10940039198) (lf 43433863667727) (lf 43433863667727)) (lf 1400875) (lf 15906480331) (lf 7852679219)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688721) (lf 14698569875) (lf 3195139)) (node (lf 120409073868947) (lf 8120639513) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 1695943) (lf 68726792478765)) (node (node (lf 6420178585566483398790) (lf 11678277678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167055019) (lf 114912858300559) (lf 139104933028083)) (node (node (lf 10671546515) (lf 16241279043) (lf 10671546515) (lf 10671546515)) (lf 1080961229026328744) (lf 14161600663) (lf 3522833)) (node (lf 121508719763613) (lf 105015911276715) (lf 1585320401323032608) (lf 3490127))) (node (node (node (lf 11476770955) (lf 10200834072) (lf 11476770955) (lf 11476770955)) (lf 1417385) (lf 14027399305) (lf 9298240007368016167116)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686315) (lf 123709085573325) (lf 8121131113)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639475) (lf 1558296054712582170) (lf 3195173)) (node (lf 88521357615247) (lf 68723570860061) (lf 958565) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 7046766631) (lf 129206509461643) (lf 1657386792527921232)) (node (node (lf 10134659219) (lf 131953073193006) (lf 10134659219) (lf 10134659219)) (lf 105015240155307) (lf 8855446076609906966728) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 16242221170) (lf 50031738740763) (lf 50031738740763)) (lf 12685058197) (lf 68725718605853) (lf 3211569)) (node (lf 53328528793629) (lf 12819325103) (lf 1908841) (lf 3539307))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375473) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793617) (lf 4094042145) (lf 16175145129)) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766601) (lf 1053962173263995018) (lf 132507057856721)) (node (node (lf 12013723795) (lf 548918) (lf 12013723795) (lf 12013723795)) (lf 7010555477762724118670) (lf 8855446076609772716176) (lf 139104664395965)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 3825655831) (lf 68725987057693) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 123705863954585) (lf 1745101) (lf 131407411962027)) (node (node (lf 96216999387271) (lf 113260301500446) (lf 96216999387271) (lf 96216999387271)) (lf 58827026554891) (lf 15906611405) (lf 134706483585203)) (node (node (lf 17044108140563) (lf 15369453626) (lf 17044108140563) (lf 17044108140563)) (lf 7583703081) (lf 7852433491) (lf 3350935)) (node (lf 8043618172539944263818) (lf 136351858458792) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 756688309946753158) (lf 113259361976336) (lf 756688309946753158) (lf 756688309946753158)) (lf 1400995) (lf 5973286983) (lf 110016824881924623227781164)) (node (node (lf 26940249612303) (lf 548899) (lf 26940249612303) (lf 26940249612303)) (lf 8633859947400709554314) (lf 1071970524325265550) (lf 134706483601589)) (node (node (lf 48932092846101) (lf 13825253454) (lf 48932092846101) (lf 48932092846101)) (lf 32439284441139) (lf 14094483606) (lf 3522841)) (node (lf 8117288054694580748428) (lf 855787295844221082) (lf 15101296800) (lf 3342675))) (node (node (node (lf 11476885643) (lf 10201096216) (lf 11476885643) (lf 11476885643)) (lf 1876149) (lf 58829979639883) (lf 16175194347)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 114912858284177) (lf 8120901689)) (node (node (lf 1269787) (lf 15369764960) (lf 1269787) (lf 1269787)) (lf 3825639445) (lf 990912328639266970) (lf 3162407)) (node (lf 105014031999119) (lf 95509714816837451367415836) (lf 15638225095) (lf 3260771)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (lf 53328528777241) (lf 175925887369248) (lf 136905372803241)) (node (node (lf 43431850270727) (lf 15369207836) (lf 43431850270727) (lf 43431850270727)) (lf 12416589993) (lf 6241755211) (lf 1085498367919587536)) (node (node (lf 14161436819) (lf 827446) (lf 14161436819) (lf 14161436819)) (lf 8781505959783715618958) (lf 12470512450370236071954) (lf 139104597278908)) (node (node (lf 120407060603019) (lf 133057014022256) (lf 120407060603019) (lf 120407060603019)) (lf 1515577) (lf 139103322218715) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 123705863938193) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 96217938911371) (lf 15369224222) (lf 96217938911371) (lf 96217938911371)) (lf 102816082665643) (lf 1695823) (lf 134156727763122)) (node (node (lf 30238650327047) (lf 136351925076026) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849709) (lf 14832804051) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3211591))) (node (node (node (lf 1138699) (lf 128652524994576) (lf 1138699) (lf 1138699)) (lf 434211) (lf 7047159881) (lf 139104127639757)) (node (node (lf 114908697059469) (lf 14631067738) (lf 114908697059469) (lf 114908697059469)) (lf 3020251149) (lf 53331750412361) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 133054732320846) (lf 84122774184073) (lf 84122774184073)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3359007)) (node (lf 8117414157133615890572) (lf 1548349) (lf 1859683) (lf 3473755))) (node (node (node (lf 1155085) (lf 10201374744) (lf 1155085) (lf 1155085)) (lf 11745435815) (lf 129206509478091) (lf 1958123)) (node (node (lf 5570207763) (lf 11677491246) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 132506252353741) (lf 16712106216)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 93091568025198314593337364) (lf 1810525) (lf 3244331)) (node (lf 855771900802187406) (lf 139100906021037) (lf 16040878279) (lf 3211625)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 2214797329) (lf 614467) (lf 59930564976683)) (node (node (lf 43432789794827) (lf 136349911810076) (lf 43432789794827) (lf 43432789794827)) (lf 15637881001) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 10182981059645284720658) (lf 16241279030) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3288719401) (lf 133605361361107) (lf 1949886)) (node (node (lf 102815008776331) (lf 138554706460786) (lf 102815008776331) (lf 102815008776331)) (lf 8120639543) (lf 139103053766861) (lf 3440961))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 1008894837821505680) (lf 113812943986823) (lf 68727060930667)) (node (node (lf 113810124955783) (lf 136350046027806) (lf 113810124955783) (lf 113810124955783)) (lf 129205167038635) (lf 1504246261309030414) (lf 68727597867123)) (node (node (lf 87421443301511) (lf 15033172035) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 14832803989) (lf 3375377)) (node (lf 103914386186389) (lf 105016045559987) (lf 53332287299617) (lf 3359055))) (node (node (node (lf 5033385995) (lf 138548129792016) (lf 5033385995) (lf 5033385995)) (lf 1384611) (lf 15638012103) (lf 139104396091565)) (node (node (lf 114909770817679) (lf 15704342563) (lf 114909770817679) (lf 114909770817679)) (lf 7315267629) (lf 62128917192781) (lf 942135)) (node (node (lf 101715631349909) (lf 14630559834) (lf 101715631349909) (lf 101715631349909)) (lf 837768498751226002) (lf 51133398212635) (lf 3490079)) (node (lf 1288047087694561294) (lf 8389107771) (lf 827491) (lf 3318163))) (node (node (node (lf 112709673787531) (lf 133051108442136) (lf 112709673787531) (lf 112709673787531)) (lf 1384489) (lf 129206375243915) (lf 1958063)) (node (node (lf 5570256915) (lf 11677769774) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417102) (lf 123709085524113) (lf 16712007864)) (node (node (lf 50029859659795) (lf 16107044965) (lf 50029859659795) (lf 50029859659795)) (lf 12685090997) (lf 53332555816989) (lf 3457327)) (node (lf 18144022470681) (lf 851282596235411612) (lf 127558517047462) (lf 3391851)))) (node (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 88521357631641) (lf 11953940565911115726914) (lf 1630361895557480490)) (node (node (lf 87420906365067) (lf 95668115193886) (lf 87420906365067) (lf 87420906365067)) (lf 32438747504683) (lf 13758980237) (lf 7718330419)) (node (node (lf 117110136348821) (lf 113262180548666) (lf 117110136348821) (lf 117110136348821)) (lf 3288702993) (lf 16309182611) (lf 3227907)) (node (lf 120409073868939) (lf 94300641405253634983526424) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 95667175669776) (lf 110510650499207) (lf 110510650499207)) (lf 352291) (lf 13893165191) (lf 68727060930637)) (node (node (lf 7600842263877932630150) (lf 442403) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129204361715851) (lf 1071971074416656582) (lf 136905641320661)) (node (node (lf 10671546503) (lf 16643981379) (lf 10671546503) (lf 10671546503)) (lf 1080961229026328720) (lf 1720518) (lf 3424531)) (node (lf 121506572181645) (lf 105015911276699) (lf 1585320401054597152) (lf 3539279))) (node (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (lf 1482921) (lf 15638012041) (lf 9298240007368016167084)) (node (node (lf 7674566190327676371080) (lf 16241279011) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992683) (lf 132505178595533) (lf 8121131097)) (node (node (lf 720660063086346376) (lf 133055537627226) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094074931) (lf 1558295504352788506) (lf 3227941)) (node (lf 105014166282395) (lf 8389107765) (lf 1876195) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (lf 3825606697) (lf 129207314768011) (lf 1657386792527921200)) (node (node (lf 10403094675) (lf 133052584837166) (lf 10403094675) (lf 10403094675)) (lf 105015240155303) (lf 8265082710607389065360) (lf 1711436585662906428)) (node (node (lf 85231410240267290920763402) (lf 16643981413) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16443220149) (lf 68725987057749) (lf 3162419)) (node (lf 18144022437905) (lf 12819325087) (lf 66528037642281) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d24cdc51b0a7d 0x20fa4cec84b063a 0x12ca4cfc3290636 0x10bc29f49a189a2) (w 0x269641a874e9347 0x26a60e989a78f26 0x103a4d5c8350f25 0x5f40e949ad934e)) (q (w 0x26c6396879c935f 0x1cac3cd49b38822 0x248a4dac7570822 0x174c2f949b782fa) (w 0x26ee41a87729373 0x1f624dec2090b7d 0x27060eb89bf934a 0x20ea4e1c8350f09))) (q (q (w 0x1d8a4e2c8b309b6 0x271e12a87a90fae 0x26ac3b949c9883e 0x273614686109397) (w 0x13124e7c6d51225 0x20d440349d1805a 0x1384273842c93a7 0x275e256842c93ab)) (q (w 0x1d624ecc4710859 0x207c3ff47598e5a 0x954322875f0fff 0x19143ff87a493b7) (w 0x1f8439d4645883e 0x1ffe15e83108e77 0x10424eec9bb100d 0x15dc44949df8636)))) (q (q (q (w 0x203c3aa49e192ba 0x4ec2a249e38eee 0x279e0be81d493cb 0xa9417b49e98412) (w 0x824102884a93d7 0x16fc375868293db 0x1e4c3ec88070822 0x9241aa80148dd7)) (q (w 0x1dfe412877e93df 0x27c612a834f0eb6 0x1b424f9c3d70815 0x11542a249f586f6) (w 0x80c09581d693ef 0x27ee1b8835693f3 0xebc4fec9c30f25 0x27fe10483d7081a))) (q (q (w 0xbe2500c6490d1d 0x75c3aa87290eee 0x281635e86ae9407 0x281e20789a703ad) (w 0x2826415882d0fb5 0x4e40f84a0b8b7a 0x283e3978828941b 0x1e6c508c7e10fbd)) (q (w 0x103c50ac5bd1427 0x1eee40787ba942f 0x1e4c397877305f1 0x12da50cc40f0ee7) (w 0x286e3ec872f0f6e 0x1ef250ec4f50b95 0x287e3bc87bd8fc2 0x288645b86d51141))))) (q (q (q (q (w 0x16f2511ca0f0e9d 0x20b43ca4a25937e 0x1e6c2074a279056 0x52514c7df0e56) (w 0x1f2a515c18b031e 0x28be3ec8a2d906a 0x1e1a518c72b0f15 0x28d63a88a33905a)) (q (w 0x2482518ca310fa1 0x52515c8c51456 0x6240c688cf919e 0x20a2515ca2b0322) (w 0x23a400a4a37945a 0x234e46980149473 0x60c462c8c50029 0x20143b04a3b8302))) (q (q (w 0x45e08b82550e82 0x16743a0c4e30859 0x28f62e385cb0b42 0x1d0251fc43d097d) (w 0x167421647418b1a 0x163c2e34a418b42 0x1dde39487769487 0x178c2f283f70e19)) (q (w 0x2512522c26504ce 0x692523c8d30162 0x10b20d2c1a7001e 0x235400a41a789ba) (w 0xd141d848d5885a 0x1d3e4e9874e9493 0x292e341872d1025 0x1b54484479d8f3a)))) (q (q (q (w 0x230400a4a4d92a2 0x2946396877a949f 0x10b2529c6770e2d 0x20b44154a558b2e) (w 0x1d5e395875694af 0x2966486839712dd 0x296e0cb80b103dd 0x107a52ec0bb0619)) (q (w 0x17943864a5f8f42 0x23a41344a618bc6 0x1c9c3b248e9930a 0xd9c4e3472784aa) (w 0x4242b44765883e 0x298e05781ee938f 0xffc0c9813303d9 0x299e35e86f294cb))) (q (q (w 0x24144608a650029 0x29a628e85429183 0x66c0cb8193119d 0x29b636a896e94d7) (w 0x1f7c2de8a6f921a 0x1af4356472b8e56 0x283e50787b694e3 0x7b2539c5d30c59)) (q (w 0x20d43db4a75832a 0x1f3253cc7d914ef 0x10f42624a7b905a 0x29fe35e86ee94fb) (w 0x12dc540c7bb0ea9 0x2a1632a86929507 0x2a1e13786070bf1 0x227c4788a8303ad)))))) (q (q (q (q (q (w 0x12fc03280bc9513 0x11ec2b24a8b898a 0xf5c1ea8898951b 0x22541ea892c951f) (w 0x22041f289029523 0x2a564da81d69527 0x5254bc8bd0029 0x179435548cb9196)) (q (w 0xaec1864a998bbe 0xfd40e64a9b8166 0x14542a14a9d8b52 0xa241468694953f) (w 0x17943784aa18e2a 0x1ca44064aa38bc2 0x25c42be8954954b 0xbb43174aa7911a))) (q (q (w 0x128c3324aa985be 0x109c2834aab8bc6 0x20d43fa4aad8846 0x2abe22084c48feb) (w 0x2ac61ee82a50765 0xea61d5825f0751 0x10421d5c3190821 0x12642434ab38ee6)) (q (w 0x17403180dc956b 0x2ae631a8690956f 0x2aee09c821f03d9 0x15a42b6849b0909) (w 0xcea55fc0bb157b 0x289c2064ac1851e 0x2b163fa88289587 0x52563c29708c1)))) (q (q (q (w 0x198a564c13f027a 0x27f41d84acb8bc6 0x209438c4acd881a 0x954003875b159f) (w 0x2b4e15082a715a3 0x103a56ac3130d25 0x1a56bc2f71396 0x202238cc71b0e32)) (q (w 0xd4262471b94ae 0x2b6e0ca88d295b3 0x1e1c56ec82d0ee9 0xe541cb88788f0f) (w 0x2b864fe840c95bf 0x2402571c9fd0765 0x15a2572c92f054a 0x13942164ae78336))) (q (q (w 0x1cb6396878c95d3 0x20a23c6c6350e01 0x2dc0f84aeb9386 0x19c034863295db) (w 0x2bc623c84c695df 0x2bce03180650c65 0x18b257ac3970821 0x274c3db4af78c92)) (q (w 0x203439487988f6f 0x1c2a406c4110e53 0x164c52a49d38c92 0x2be640787f894ab) (w 0xdfc38547898f12 0xb941864afb8e22 0xa9430e4afd85be 0x18743c483b295ff))))) (q (q (q (q (w 0x2c0641687f68f13 0x1c42345c68b0cc1 0x1a3a581c3cf0c6a 0x277417b4b058c0a) (w 0x1fde56e87f693bb 0x1f063d088250f81 0x1e843d9c8250f65 0x1d02235c41f08d6)) (q (w 0x13a42e147418b16 0x2dc05d8a9695bb 0x2c26364870e960f 0x2c2e47e831910a1) (w 0x2c2a586c2f30636 0x18dc3804b0b933e 0x2c465628700961f 0x1512589c4350989))) (q (q (w 0x146c2b64b158866 0x2c6631b8680962f 0x2c6e33a843d098d 0x10b251fc675147d) (w 0x10cc25f4b1d8b1a 0xd0e1318342963f 0x151424c84550859 0x18d456a4b218b86)) (q (w 0x2c8e297842c95ab 0x1bbc37b837b0d9d 0x2c762c58b1c964b 0xcfe1a0825d067d) (w 0x1bba1a0c1e30b8d 0x2ca62fe8b278d6a 0x2cae1c785fd0ded 0xc42596c3710749)))) (q (q (q (w 0x17d2597c401057e 0x138c0d34b3184ea 0x19e405d84c6834f 0x1dee525877a9667) (w 0x1c0242fc85f0029 0x1e82397c72f1052 0x1e8620f8007159e 0x292e1a3834b15a1)) (q (w 0x2b3e383837f0da1 0x2cd62a1852f0b8d 0x10b212bc2570029 0x17945924b3789ea) (w 0x27c0f74b398dde 0x172c25085c69677 0x2cfe1e78710967b 0x19ac423831911e1))) (q (q (w 0x8a40f74b419616 0x28a42dd4b43813e 0x16bc21385b09453 0x16c626d85be8b5f) (w 0x20425a2c069098d 0x146c2a148118fc2 0x165c239856a968f 0x2d2e29a86aa9693)) (q (w 0x29925a6c5170ad2 0x11e425f4b4f844e 0xa5c3794b518ce2 0x24442042978dde) (w 0x128425480e096a7 0x29ce3378a7296ab 0x15a24e4c2db1391 0x1d425abc56d0936))))))) (q (q (q (q (q (q (w 0x28d40ea4b59905a 0x2d6e1eb82050762 0x11a623284690f41 0x1e8622d84550bf1) (w 0x1c2a5aeca350765 0x1a42424b5f85da 0x10325b0c5690aca 0x8bc2804b6387ca)) (q (w 0x109c21185c30b8e 0x198e253866296cb 0x1cbe2ac872f0f95 0x18625b3c53d0a75) (w 0x11640264b698c6e 0x2dae14a84598056 0x1f325b6c6030d29 0x15744d787cd96b2))) (q (q (w 0x13bc59b4b5982fa 0x119c0b7855c966f 0x1a3c174866296df 0x203c3e74b718d2a) (w 0x119c30f85590ff2 0x26fe4df85be8ff3 0x5b40e94b7383aa 0x10b4288848296eb)) (q (w 0x20dc0fc885896ef 0x38c012804c96f3 0x10f42a34b7b81ce 0x2dfe2ba855c96fb) (w 0x2e0603480610985 0x2e0e2ad8a2f0b75 0x10425c2c2950095 0x193c3154b87933e)))) (q (q (q (w 0x2e2e11281f09713 0x19fa408c8110fbd 0x23ca2ffc5ff064e 0x8940f44b8d8a36) (w 0x29e425941e9813e 0x26fc0e94b8f8b7e 0x2e4e268867c9723 0x1b25cac2151101)) (q (w 0x133c2df4b9780e6 0x2e6e27d883e9733 0x23aa5cec20310c1 0xfc44404b9f8daa) (w 0x1eae3d5841e9743 0x23b25d1ca270e01 0xb044f74ba587ae 0x2ea62be8880974f))) (q (q (w 0x2eae1ab800f0585 0x2eb629f80350a85 0x2e925d7c4c9097d 0xec25d2c89f07fe) (w 0x20442dc4bb187ba 0x1edc33e4bb38cfa 0x2ede5cf8900976b 0x174c5dcc6ab0d7e)) (q (w 0xc4c071883e9777 0x31e04580c703ea 0x2eaa5dec4d10d01 0x17cc2fa8037174e) (w 0xdd413486d10c16 0x19bc35586b30c66 0x127432786530ba6 0x23e445e8bbb085a))))) (q (q (q (q (w 0x2efe51785bc9757 0x129c5e0c4a30b85 0x2f16289842d1787 0x182c2fa828b0ded) (w 0x1bcc1de89fa978f 0x2f1c13486c10d5a 0x18cc47c88bd0e2e 0x147c216849d0ca6)) (q (w 0x174c5d588f90a26 0x144c21646538cde 0x1e963d2841e9793 0x1f8441886dd0df5) (w 0x13445d985b90fbe 0x15d44808a3f11e2 0x7d40b046dd9206 0x17cc3ed853d0b7a))) (q (q (w 0x97c4158611105a 0x27d436883810df6 0x1c6c37d47df8d6a 0x110c13a482b8cfa) (w 0x27d630885f30bea 0x22f438b83bd06ad 0x1f7c35689f504be 0x28fc43088f109a2)) (q (w 0x15d436e854f0a3e 0x193c25186331206 0x23e445e842d093a 0x19bc2e98bab0c6a) (w 0x144c329890111fa 0x27342fd46539756 0x194c5c646dd8be6 0x23e45e246539756)))) (q (q (q (w 0x194e32988f51756 0x2f223efc6030ddd 0x2eac47c86530c96 0x27360be8ba48ca7) (w 0x1c2a4fac3d7075d 0x2e7444f4ba58d7a 0x545648135173b 0x5f41da4ac9917a)) (q (w 0x2ece01e80de9757 0x2f162e185a31525 0x12842e382231525 0x1ad437f4bc5978a) (w 0x2f2e0be855c9793 0x15923d4c7a9083d 0xdd43684bcd88e6 0x16f25e7c6ab0d66))) (q (q (w 0x24c5e8c4b514f2 0x2f56269820717a7 0x2e844764bd788c6 0x107a5d0c17d02de) (w 0x286c2df47c18f82 0xef44fa88ec9437 0x1f424fac345053a 0x67c2b64bd98fc2)) (q (w 0x23b41ff889e97b7 0x1f2e4d587ca97bb 0x5cc5ee49ab881a 0x47429d4bdd82de) (w 0x2f862c9870a97bf 0x18b4315806b0905 0x2f962ce870a97c7 0x118c3154be78d86)))))) (q (q (q (q (q (w 0x2fae520870a97d3 0x2fb60858bad0029 0x2fbe03584830ad2 0xb0c12e86111661) (w 0x1b745f7844113de 0x1aac21385350d7e 0xb0a598c06b0d66 0x2d6a5f7c3bb05be)) (q (w 0x23b441f889f0126 0x59c1e084fb03be 0x15a438b85c30b8e 0xd1403588f10906) (w 0x14d4598890315ba 0x23e445e84270d86 0x170a0efc6ab0d66 0x10b41e0c49b0932))) (q (q (w 0x19bc31588f903be 0x77e3298a730ba6 0x1acc45e8bed1699 0x2cc6213806b0906) (w 0x1f4437f89cd16fd 0x1e2c41a87e11052 0xef44fa88ed0f0a 0x10f429f47858aea)) (q (w 0x18ac5398b310fa3 0x1f8633786530ba6 0x1e1648187850e2d 0x1e1241acaeb0dfd) (w 0x11cc24d88f30e22 0x77c47a87e1085a 0x118c35586b511f2 0x19bc315806b17de)))) (q (q (q (w 0x194c53985d30d66 0x180c34741df917a 0x7b403081f08f0b 0x24c0ea47e18e2a) (w 0x23b621784b6917b 0x7524e6c3950821 0x9d24fac0931506 0x17943674275848a)) (q (w 0x175612585d48d9f 0xb0a1acc24906b1 0x91c16242c3848e 0xb1e12382c6858b) (w 0x1b421abc24906ad 0x178c33046d18bca 0x18462f086108cc3 0x1972332c5e30cc9))) (q (q (w 0x178c32f465d8bc6 0x27ee12489fa8cbf 0x2b3a541c0b1160d 0x8fc1564acf8a6a) (w 0x10c620a8430855b 0x1802236c41708d9 0x177435d46018bb2 0xd3e120834e8d77)) (q (w 0x190a323c5db0c8d 0x106428746438bb6 0xaae11f82aa8a1f 0x1742136c23d04d9) (w 0x4d454f45d18486 0x20e0418a9c953f 0x1a2a54dc6791535 0x2bc597468b8bc6))))) (q (q (q (q (w 0x27c612089f0953b 0x2b4a583c59f16c9 0x105c2344ad3847e 0x1c8e391800688d3) (w 0x1a392c725000d 0x1c7c003471d8e3a 0x1e39080068e3f 0x3ea011c7310045)) (q (w 0x1d6c12a40fb8e7e 0x1cc63ae82548e43 0x95239fc75f04a9 0x1d8c12a475b8ec2) (w 0xdbe3c0836e84ab 0x107a3aec7a3083d 0x207436c441f8f4e 0x1d8641086d88ebf))) (q (q (w 0x1d2a36cc81b0db1 0x208c3a2474b905a 0x8e41180228e8b 0x1ce207dc82301f5) (w 0x1e7c39e4739901e 0x1d1e3cf87468e7b 0x1eb23a6c79f0e99 0x20943b34763904a)) (q (w 0x1b6641286d88ecf 0x1c723c0c8270fc9 0x209c398471d904e 0x1d76413875c8e63) (w 0x1cfa38fc81f0e3d 0x207c3d2473f903e 0x1e8e40287e68f3f 0x1a3d2c8051001)))) (q (q (q (w 0x20143ad4007900a 0x107e402841e8eb7 0x1c8a3d3c7d70f89 0x1f5c3d447238fae) (w 0x1cd63c887348f53 0x1dc23b6c7910ed9 0x1e443c747718f22 0x1c963c887248f1f)) (q (w 0x52122c2450029 0x92c00a425b84b6 0x91e12380148497 0x52124c2490029) (w 0x227400a425984b2 0x1eb647080148f23 0x523e2c8dd0029 0x239400a47d790fe))) (q (q (w 0x1f9e46c80148fcb 0x9a200ac83d0029 0x44134400d801a 0x4e00982688023) (w 0x9a62eb841b0ba1 0x2b3a2e8c5df0ba9 0xff454d45d58bca 0x1a2e251868a9003)) (q (w 0x170a402c6731539 0xef44fd480f8936 0x110436e86f30e2e 0x120c12386ad15ba) (w 0x145c29785190a62 0xd5a220c06b085a 0x43c1de82c304c6 0x29cc1e084408a33)))))))) (q (q (q (q (q (q (q (w 0x174c31588f903be 0x1ee2220c66f0ca6 0x5cc5d8481b94f6 0x440068248903b) (w 0x20861ea840c903f 0xb1a411c4a70d25 0x20961e683c705be 0x103a413c00f021a)) (q (w 0x1ca4340482d9362 0x1f340ea483d881e 0x22762978b4a90ff 0x236635685310d65) (w 0x1a0246eca8103a9 0x239640388e18652 0x121a54dc6690e2d 0x2a7626284bf00ca))) (q (q (w 0x14fc2f386ef176d 0x2b3e2978535113a 0x53438b83410281 0x14fc2a18bad0bde) (w 0x1abc29d81010b8e 0x24c5cd88fc965f 0x2c0444f8a8916d2 0x12cc38b87b90682)) (q (w 0x150c21785ef024a 0x240c26481f50a7e 0x2cbc36185c30b8e 0x12bc5b088f308ce) (w 0x23e42168acf11f6 0x2b2a544c5cf0882 0x2b3e347869505d2 0x2ee454487d111e1)))) (q (q (q (w 0x157a544c8f9085a 0xbb43304b2f8f9a 0x2d2e5f28b318e1e 0x23e421685131511) (w 0x2d360c283c69513 0x1c9a5b2c99f0d01 0x28dc2ae4b9b87c6 0xf742be81730e02)) (q (w 0x2ee635f87de9763 0x103a511ca230e01 0x1f425f2c3d70e52 0x15f45b74bed8a26) (w 0x2fc6552868097df 0x20fc4cf882f09aa 0x1be45e282290e02 0x88c5d4899f967a))) (q (q (w 0xf943804ba9967a 0x227c5b78a2d1052 0x22042b78637133e 0x20b43e9499f8b46) (w 0xc4c5ee855d1526 0x23f433486930e2e 0x168c2508881133e 0x119c37c856f094e)) (q (w 0x2392416cb3d03ea 0x24c472c4b514ee 0x23f431b8ba9113e 0x132427884ef107e) (w 0x20b6233882d0b86 0x267e3fa85cf0c31 0x110447d882d1511 0x170c24d8a3e8883))))) (q (q (q (q (w 0x14245be482d89ba 0x2f165d1840e9753 0x2a24220882d11e1 0x20b62e78b688883) (w 0x1faa5eec5cf0d65 0xb1a5f9c2690e4a 0x1c6c37e4bf580c6 0x119c51f88f097ef)) (q (w 0xc4c2074bf988c6 0x4c0068a9697f7 0x14243574bfd8022 0x17e2600c34517ff) (w 0x300e21785fd04d6 0x24c46ec8dd0969 0x6a600581a8980b 0x301e04984d511b9))) (q (q (w 0x2f761a2850917b9 0x16845db8bc11749 0x110654484411206 0x2f125e0c60316e1) (w 0x1a3c34a86350626 0x18dc5d84bc58c06 0x302e28d85649813 0x23cc2c68c0d8932)) (q (w 0x170a607ca890882 0x2a2422088f30b1a 0x30342e14441981e 0x295c37f4a898b1a) (w 0x11a62868468981b 0x1032607c42f0965 0x28dc2ad4c119362 0x1bec50784b29827)))) (q (q (q (w 0x1cba507c63708ce 0x23aa60ac63708ce 0x110460bc8ff0dae 0x306e3e6855a9833) (w 0x1c0460ec6350d25 0x304c37f4c1f8626 0x12e2609c3dd02e6 0x26c42094c218f76)) (q (w 0x269c20644139066 0xfc43874c2383a6 0x303e607853e984b 0x18cc613c2e30cc9) (w 0x30ae09285449853 0x2f8a616c02f0489 0x1ea44014c2f8c92 0x19454b46438c86))) (q (q (w 0x30c605281f09007 0x15a40828069152d 0x30ce2a18bad0aca 0x89c5064c358a22) (w 0x304e2be8c12986f 0x30e60cc8195152d 0x19f261dca570df9 0x19c438b4c3d8c6e)) (q (w 0x31063378716987f 0x1a8434d88351039 0x1cb440e46a18afa 0x2cc6598870a9887) (w 0x59c2b54c458d92 0x1b243854c4788c6 0xe3c35a86f29893 0x20ae35a882a9897)))))) (q (q (q (q (q (w 0x1a0a626c79d0821 0x15f42ad4c4f9652 0xdfc3884c5182de 0x3156217854698a7) (w 0x14fa62bc0310a8d 0x156462cc42f0a12 0x317624d862a98b7 0x191e30c82d10c8d)) (q (w 0x143a5fec8f917f9 0x7421847c18f82 0x318650885b898bf 0x10b2631c1390a85) (w 0x1c44632c5a70b52 0x23e40b78ba11102 0x18ac23185589743 0x77c2e9866f0a12))) (q (q (w 0x31a64d887be98cf 0x2f7e361851317bd 0x317e25a8c5f0965 0x1bea635c21b0819) (w 0x316c4d04c6d8c6e 0x14fc084852298b7 0x18142f94c6f8a8a 0x156a638c4390cd2)) (q (w 0x10e42f94c738a12 0x31de21c854498eb 0x143a63cc5d318e1 0x4e42a24c7b81ee) (w 0x31fe289854298fb 0x9a428787a70fd1 0x2dfc2ac861901ee 0x1bec4148a2d0fea)))) (q (q (q (w 0x320618984108f4f 0x31ee5bf8c7b0ab1 0x13242db8c810d25 0x1f3c4d887bb18be) (w 0x1ebc3e18c7b0fa6 0x1e9c31d875d083e 0x119c33488ef11ee 0x16de33789b8883f)) (q (w 0x2fca4dcc5d3179d 0x1864028801d01ee 0x2fce25a855d0ab2 0x1ebc287841d18bd) (w 0x3dc003871d0f86 0x15742ac8051003a 0x29dc51684b3096a 0x18aa003c5b90fb2))) (q (q (w 0x31ee337801d8ba6 0x320636185130d55 0x1ab2641c4390bf1 0x1f542c44c858d8a) (w 0x11cc31545898f3e 0x63c54b479f8c96 0x1f562b2856b0a3a 0x12dc259805308d9)) (q (w 0x321e24f80de80a7 0x2e72500c6671401 0x2b26564813f0276 0x1fca5cec51b1865) (w 0x10e429f4c338e4e 0x1bfc50485ba9913 0x323650985ba9917 0x2eec4dc4c8f881a))))) (q (q (q (q (w 0x32240ef4bbb91f2 0x324621c8a5483bf 0x15aa649c18f162d 0x10843324c9588fe) (w 0x74319865305c6 0x17d264bc66f0ba6 0x1c4264cc5fb08ae 0xb1a64dc7170772)) (q (w 0x2f8a64ec3cd07de 0x327e2e9801d0936 0xd62650c4430a89 0x328e1e683c906e6) (w 0xf22652ca2503a5 0x43c4134ca7831a 0x18ac15b8664904f 0x13d460c4ca98c66))) (q (q (w 0x11546374cab8b86 0x10e46374cad8846 0x146c6444caf8846 0x19a43028ace9963) (w 0x118c2b54cb38842 0x2d965528b64996b 0x206260dcc1b03a5 0xc4c55c48198e4e)) (q (w 0x32de1c7840c9573 0x166465cc5950859 0x18cc2538c269977 0x1ad43784c278c56) (w 0x295c20686ff071e 0x16f43f187db1362 0xab25e2cbc50992 0x3282156c73f0ede)))) (q (q (q (w 0x180c5e2473f827e 0x14c3d98a5e8edf 0x12d43db868080a7 0x2f1650487008f67) (w 0x32f62c383dd0b7a 0x1c2a65fc03704e9 0x32fc2f94cc18caa 0x19a45e04cbf8bea)) (q (w 0x132426888fd1783 0xe3c2084cc391f2 0x151404588ec998b 0x2f1c65f48ed83e6) (w 0x18aa664c715198f 0x18342164ccb8c96 0x333e30485f2999b 0x331263ac60918e9))) (q (q (w 0x199c38b4cc59362 0x334e29a8b2499a3 0x2c9266ac6030fbe 0x303a66bc4230c1a) (w 0x2ff2607c4630ac2 0x2aa43884cd9851e 0x180c6634cdb8ca2 0xf5c2064cdd8cd2)) (q (w 0x33863f8860099bf 0x1474671c18b0ad1 0x33963ea8475152e 0x9d2673c3d7081d) (w 0x17dc0198ce98516 0x33b637b8ceb8a8a 0x11cc5c44cef8872 0xf2408583589713))))))) (q (q (q (q (q (q (w 0x19bc64d4cf1878a 0x2c925a4cb490c9e 0x2a5264dc42308b6 0x17f42f94cf38126) (w 0x1bec594867c99eb 0x1f6c52b87dd154a 0x19441fa87109653 0x33e636486ee99ef)) (q (w 0x183c348828f0ded 0xcea67dc6490cce 0x108c60c4cfd85ba 0x33fe518855a9833) (w 0x16f25f2cbe50d05 0xfd45fe4d019652 0x1b246374d0387e6 0x341e32d87109a0b))) (q (q (w 0x11a262dca2d18b5 0xf5c51444698a16 0x2204681870e8a17 0x16f2514c56f0aee) (w 0x1f6c25a8683018e 0x127c24c87bb154a 0x118c5f187cf14f6 0x325c3298c6709a2)) (q (w 0x19bc301860911fa 0x15d42a984af0ba6 0x14fa063c5fd1206 0x31c5db4c9788ae) (w 0x2b0c37f40c7982e 0x174c3378cc69587 0x305c5db80c71a13 0x342e28d81de818f)))) (q (q (q (w 0x23ca686c5210d65 0x305c47a80c71a16 0x194c64f8ba4818f 0x154c377866f0c12) (w 0x2e92685c6bd095e 0x343e47c865314aa 0x343c688c6090ddd 0x31c35e8d0b11e6)) (q (w 0x23f2063cbb7182e 0x33143784d0b8c06 0x2ff42dd86c10fc6 0xc4c19b83390436) (w 0x23f441f86690d2a 0x1c26484d109a6 0x305c34c88bb11de 0xf5c4d54cc5976e))) (q (q (w 0x196419b86969357 0x344e1eb876e9a1f 0x201c62dca7718b5 0x134431b867d1a2b) (w 0x2edc685857508ce 0x156268bc5fd11f6 0x1e9c5168d198a4a 0x2ca437d85b91052)) (q (w 0x15d423384d10c6e 0xe8c32c8bfc9a37 0x13244308acf0d1e 0x22ec4778007198a) (w 0x119c60b8699176e 0x19a4481857511f6 0x1e9c31a841e800f 0x305c34c854d0a92))))) (q (q (q (q (w 0x186220fc57508ce 0x26c43fa84111572 0x20fa3d3c7e30fb2 0x13242698acf1a1e) (w 0x227c10487a70b7a 0x2ff42e786a318c6 0x107c43083a3197e 0x15d42338669000e)) (q (w 0x23f437b838f0d82 0x345c37786b51a36 0x305c34c88fb1206 0x316c3ec4007976e) (w 0x1e9e6818b94883f 0x10b4403899f1139 0x1c3431a84a70cfa 0x107c2de87a70e1e))) (q (q (w 0x119c47c84d10c12 0x1af437785fd052e 0x30423d3cbb7182e 0x1e9c685499f879e) (w 0x1c35e86ef11f6 0xa5c5148bb7182e 0x2edc60b80070d7a 0x1802003c0c711ea)) (q (w 0x20543f786bb083a 0x1076169875b0e62 0x15923d3c12b03a5 0x71a40ac4a7093a) (w 0x18dc4154ab9831e 0x180c2f388fd0d56 0x240c47d85fd1986 0x227a415c53f0ade)))) (q (q (q (w 0x63c61c888103fa 0x20a453b8c0f162e 0x1ad42de86fb1592 0x2e742b786ef1652) (w 0x134428d8543175a 0x10b2564c9030c6e 0x10e45e08b298942 0x2b2447e86ef0d7e)) (q (w 0x2e7428d853f1056 0x2edc60b88fb11f2 0x146c64b8a549057 0x1af437788f9173a) (w 0x31c00388f31056 0x1e47a8bb7182e 0x1aba063c4d11879 0x3362415c6c106a2))) (q (q (w 0x199c34786950c9a 0x1c30484409593 0x31d25cacbb7182e 0x305a5fec5d30cde) (w 0x2fca607cbb71a12 0x20a453b8a2d0fea 0x18dc2338a0f0df6 0x22ec4778c0f11f6)) (q (w 0x1bbc35a89030d32 0x23cc5db8c17172a 0x2a4e5498ac2941f 0x283c60b8cb10881) (w 0x8bc5494a0f800e 0x135441f85cb03ea 0x1ad44818a0f0992 0x2e5437b838f0dde)))))) (q (q (q (q (q (w 0x2e1a507cbb7000e 0x2b246594a9383ea 0x183437786f70d82 0x23e450788fd166e) (w 0x1c60b84411832 0x13dc5494a0f976e 0x1e62549c5c30b8e 0x170c54984f716ca)) (q (w 0x3422549c8fb0c6e 0x283c2b785c308b6 0x2edc0038c170882 0x116c37b838f1526) (w 0x32ac47e85c30992 0x11044818a0f0ade 0x283e5db8007182e 0x3442549c0090281))) (q (q (w 0x11045078ac98d7a 0x1e5db8c17000e 0x2b4507c22103dd 0x19d421e85f296cb) (w 0x2e5617182c2970f 0xcae19587310ef9 0x1df621f89d10a89 0x10b24e8c0a3098d)) (q (w 0x28c54b4bf38a62 0xddc1fb4a978152 0x3046622842c981f 0x30e652a8c490859) (w 0x28fc3be88030989 0xe3c37a4803887a 0x31260eb889e988b 0x151264bccbb0ad5)))) (q (q (q (w 0x1f4421e88030212 0x32ae0be81d89007 0x22c09281e71891 0x108c2198c6e9893) (w 0x330e03184c29963 0x3316338846f1995 0x1c9a665c6751005 0x319a66cc321064e)) (q (w 0x77c5c68bfd0ca6 0x1a04140841c83bf 0x200a20ec36d0cfa 0x23dc33a841d0992) (w 0x1f7455286991176 0x1f6c52b86fb0e02 0x205c35d441d8c6e 0x11bc63d48178f52))) (q (q (w 0x2ff46408653085a 0x1c47885d311f2 0x31245d485588ca7 0x1f8c3ac84c517f2) (w 0x10f433a87d9145a 0x227c2518ba09177 0x2a5c54189f70a0e 0x156c23184c71892)) (q (w 0x1f8c3ac88bb0ab2 0x1c5c21e87d9145a 0x142428f8b8d0cea 0x2fb421648bb8fa2) (w 0x332c41f84e109ce 0x22ec41fc8f9043a 0x77c47d48bb91ea 0x1f645168901083a))))) (q (q (q (q (w 0x1c478890311fa 0x132441f85bc83bf 0x77c20ec6751006 0x1aea0efc00711e2) (w 0x14ac40b46bb9032 0x1afc355436d86da 0x1bea41fc5131033 0x23d21b6c70106da)) (q (w 0x194c0efcc1703be 0x1072329c901182e 0x23d400388f11176 0x194c47d8c1703be) (w 0x137c57441df973e 0x137e2728b1e883b 0x3422329c51f0a85 0x26cc3f148bb8c06))) (q (q (w 0x23ee147869491ef 0x7ba47ec43d1539 0x144c20e49b380d2 0x19ac47c87d11006) (w 0xd5a541c00711e2 0x2a0c60b4a9786e6 0x126c59141df83be 0x19f440885be9507)) (q (w 0x2c7e0168ca095d3 0x11e43ea843f098e 0x339421647d58ce2 0x15142fd845b0066) (w 0x10f45c38c351006 0x23e43ea85d10cea 0x23cc2c388810ade 0x23d40ef89030aea)))) (q (q (q (w 0x2e723eac00711e2 0x23cc3ea88818ade 0x23d40ef89030aea 0x240e2908ce28fab) (w 0x10f42a281090fa1 0x182c1d186f6971b 0x19d421a8cce973b 0x2e861448274973f)) (q (w 0x2edc35e82971451 0x77c4798c170faa 0x22040ef47d591ea 0x1a0a0efc7d5182e) (w 0x10dc26247d59022 0x22060c081ea886f 0x23d6219851f0a7d 0x170a514c9ef078d))) (q (q (w 0x28c41d94ba9834e 0x2ede2b0853e9463 0x2fe628d84330a7d 0x23e460c81a71005) (w 0x19d400388f103be 0x1bca003c00711e2 0x14d421641df8d96 0x23e63de87fa9007)) (q (w 0x16fa60bc87f17dd 0xa7430d4c198faa 0x31260b9855a986b 0x912633c5d30db9) (w 0x2462665c0330212 0x10fc2a24ccf8da6 0x142e2ba850a99c7 0x14b41b380ef022d))))))))) (q (q (q (q (q (q (q (q (w 0x156c13f82d5028e 0x103420781b1035e 0x1f644d8874d145a 0x1d92077c3d50fc6) (w 0x9fc16a84950a5a 0x293a08bc1b1035e 0x18dc48941478302 0xd9e1ce891885ab)) (q (w 0xf3224ac13910c5 0xf54207452d857a 0x15d450a8ce68ecb 0x24642a7849499cb) (w 0x340e2e98632892b 0x51a685c3e51235 0x84444141478306 0x345e3948b189a1f))) (q (q (w 0x323a68dc4671215 0x1c0268ec54f073a 0x5e43924d1f8926 0xf7c2064d2182ea) (w 0x10341b486fe9a47 0xc5c390436987be 0x2b8c6734d25862a 0x5ec3914d2787ae)) (q (w 0x167c2164d2982ee 0x34b62e18d2b8b46 0x2c22697c3ff1535 0x13cc5424b098b4e) (w 0xc5c12a4a858e2a 0xa6437b4d31862a 0xf325b5c45916d6 0x293a699c3c906e6)))) (q (q (q (w 0x34d648880130022 0x168c2d08d0b1105 0xbc1808ba09a17 0x2df628f8b7c8603) (w 0x34d25c1c5771705 0x173c67a4d35801a 0x34de053830e99eb 0x1c3a69cc0b3098d)) (q (w 0x4342b24d3b86e6 0x9bc2fa4d3d8ad6 0x350651785589a7f 0x64c5274d438b76) (w 0x29e425a4d45832e 0x34d64888d3494f3 0x11626a3c355078d 0x352606f80e30522))) (q (q (w 0x3fe0e580ff039d 0x352e17282e90e21 0x30a600e85d31851 0x343652789ef1a19) (w 0x35361a886c10d59 0xc22374c6e90df5 0x42c1e24d4f84de 0x2b44844d518792)) (q (w 0x354e26d84d11082 0x71c0e482eb0109 0x35560b98ab0810b 0x1c5a6abc16f03a9) (w 0x84c43e4d5987fa 0x2ac45758b0e8427 0x2a42604aeb87ba 0x29542b440a9887e))))) (q (q (q (q (w 0x334e66986ee887f 0x356e29f8ccb0a89 0x3576083802d0491 0x27723bdc77b05f1) (w 0x2b2a4eecb19054a 0x126427f4d5f85c6 0x4f40ca81f29ac3 0x2b8e571840e832b)) (q (w 0xb946b1c37307f5 0x359e09f88d29acb 0x2ca26b4c1070491 0x35ae2b6856b0a5e) (w 0x1aac6b6c37506ad 0x2ad42624d6f8d66 0x29d609e8a74956b 0x1aca6b8c51b0d65))) (q (q (w 0x35ce28d86ab06ea 0x1aca6bac2cd15a1 0x35de28d8d7306ae 0x345e1948d1719cd) (w 0xc426bcc4850acd 0x29f26bdc247048a 0x4f44674a7d8cf2 0xa3413a4d7d827e)) (q (w 0x21aa6bfc5f30bf6 0x8442074d818436 0x66456d4d8387aa 0x2abe33a8aae95b7) (w 0x19926c2c4391afd 0x1e1c1d74d87894e 0x18cc5ca862a8f0f 0x1fde3fb861c972b)))) (q (q (q (w 0x217a6c4c13d03d9 0x10f42fd4d8b827a 0x363e21c842c9b1b 0x16b26c8c43d1afd) (w 0x364e387870d094e 0x19fa6cac31d1085 0x1bcc2fe86b517ee 0x17845c34bf78dee)) (q (w 0xc6c4e64d978bbe 0x366e21e85449b33 0xe926cec43d0bf1 0x367e379829706ee) (w 0x17ea6d0c2ed0cc9 0xf1a017c02f0062 0x180c2fa4031993a 0x172c2cf81a6993b))) (q (q (w 0x369621a8a409b47 0x44e0b88113035d 0x207c32883ef0e19 0x1bbc4fd83710bc2) (w 0x1aac08786f3052e 0x18ca0b8c6bd0d5a 0x20ea6d3c62d093a 0x211a6d4c095013a)) (q (w 0x36ae6d488a70122 0x2ba26d6c4d50d05 0x29e42df4ae989a2 0xc6c54a4a7989a2) (w 0x36c60c281ec9b5f 0x2a526d9c5870b75 0x19343164db58256 0xc6c4064db78cce)))))) (q (q (q (q (q (w 0x36e641f842c901b 0x207c4fd82b71b4e 0x178414b86f306e2 0x1ab4355810f0dde) (w 0x12d26ddc6ef0c12 0xc6c33f4dbd89a2 0x37063378dba9b7f 0x369c3168da10791)) (q (w 0x370e22d86f49b43 0x7c26e2c19b0799 0xc326e3c137016a 0x206c25a4dc98cee) (w 0x91c12283089b97 0x30b26e6c011001a 0x30b6186830900c2 0x4c6e64dcf9aa2))) (q (q (w 0x373e6e783c89b9b 0x37464578dcd055e 0x158e2b1852f0a45 0x22bc00680110f21) (w 0x37563db84b49ba7 0x374e45780131ba5 0x8442be8413161d 0x19b4184441387ca)) (q (w 0x37662518aca9baf 0xe9a6edc6910d2a 0x17ea6eec28b06e2 0x174c2fa4ddf8ba6) (w 0x378e1bb83c49bc3 0x3796147828b0611 0x57a678c3ef19e1 0x194431640418082)))) (q (q (q (w 0xabc57e83c89bcf 0x17dc33785d095fb 0xdc46f14de98bf2 0x134c26d894c86e3) (w 0x15d42bb88989bc7 0x65c0c988d29bd7 0x153c4354ded9246 0x2cdc34a4def92c2)) (q (w 0x248c2bb88849be3 0x37d653b84b49be7 0x9a26fbc6490d21 0x12ca6fcc7270fd6) (w 0x119c25a4dfb88ce 0x37fe0c08d889bfb 0x7ca6c4c1931b11 0x65205ac13f016a))) (q (q (w 0x2d4123851d157e 0x2d615e82bb0336 0x15642178c210f9d 0x2afe2f686ee832b) (w 0x7ca610c19b0791 0x258a700cd69017e 0x37ae6f5888b0b0e 0x65c0f780630791)) (q (w 0x171c59e85b29c07 0x7bc6ae83c69c0b 0x381e35e870c9abb 0x2c5a6aece031ab9) (w 0x295c3c64e0380ca 0x382625386608f1b 0x2ffa3ffc6730ffd 0x108c2d94bff8d6a))))) (q (q (q (q (w 0x37ac5534e0b8842 0x383631b88b0954f 0x38263868e090e1d 0x375c33682bd1bb5) (w 0x150c5d681409baf 0x13c427b842c9c1f 0x1b2c1fa8dd29c23 0x15dc45c887d0e22)) (q (w 0x29542d64e138aea 0x14d463284a11482 0x98c1fe8dd09c2b 0xbb4174867304ba) (w 0x385e0c7856a9ba3 0x10842824e1988fe 0x109c27f45038a06 0x386e26885bc8a0b))) (q (q (w 0x57a70ec89d0b85 0x2cdc6594e1f808a 0x6c01d4cb38846 0x32c2df84b708a2) (w 0x314c4e9401b89a6 0x19a4582403b8c92 0x1c3470a8710960b 0x180c334869098a7)) (q (w 0x33fe0b98cfe9c2b 0x14fa710c6690d25 0x1a40d04e238bce 0x1b2c1f5870c8343) (w 0x389e36b88a09c4b 0x19a434a4e29916a 0x38b659b85c29c57 0x1b2c38983770de1)))) (q (q (q (w 0x38c623388a89c5f 0x10b2719c4670ab9 0x6442b44e3589f2 0x38e61f9870e9c6f) (w 0x38ee2e987151b75 0x270c17b80510765 0x186a71ec2a51376 0x15d44544e3f854a)) (q (w 0xd5c0078b949c83 0x1b045d38dd304de 0x174c33786ab0d66 0x390e30585f4972b) (w 0x3916221851f0f21 0x382723c1070a85 0xbec17a8dab0626 0x17d401b8b949c93))) (q (q (w 0x31ec1718dd30c16 0x2e5651085d30cde 0xdc1378ba70585 0x19bc6e9860b0bea) (w 0x1efa01bca210ba6 0x7344d0887d1886 0x170c08581011156 0xd14453842f0f22)) (q (w 0x310c00583569887 0xdc16f82b71146 0x127c45487851166 0x11cc24c849b093a) (w 0x10b46d38b9508c6 0x1afc21e866f115e 0x174c3598a210d82 0xde45c8e450872))))))) (q (q (q (q (q (q (w 0x174c01b8e450d55 0x5c62e98170806f 0x2f1c6638dd11ba5 0x18b46d3842d0c12) (w 0x1afc3608357174e 0x242e9866f115e 0x28840b88037001e 0x28842e9866f1b76)) (q (w 0x22bc6d38d8e972b 0x174c5ca88d90cde 0xae45e38dd2974f 0x2e5435686c1174e) (w 0x19bc5108171006e 0x181421640378ba6 0x108461442b98c96 0x2e5636282b90c22))) (q (q (w 0x19bc00482bf1afd 0x1e425d3c0370ba6 0x1ab4161810f04e6 0x310e3608d4d0d56) (w 0xd443c882730585 0x36ee35586ad021e 0x310c6dd86c71729 0x22bc17186251ba6)) (q (w 0x174c33785fb051a 0x18965d380370b6e 0x17ec1318c431441 0x19bc5d380370ba6) (w 0x43e08783568d8f 0x15647248a510fa5 0x1e44709802f0052 0x22a42e1851f1156)))) (q (q (q (w 0x2a0c237849908e6 0x23643688609085a 0x22bc284810f0d5a 0x118c5d3829d04d6) (w 0x227c1708625003a 0x374c37c82b70566 0x19bc2fd828d0d8e 0x7601b85b70ba6)) (q (w 0x43e1ab800b1afd 0x2882170c56f0e21 0x1acc00e88b90d7a 0xacc15b810f0d5a) (w 0x17ec14686c71ba6 0xdc2db85d30cde 0x16dc3048db8803b 0x19bc00e8da7006e))) (q (q (w 0x7651088af0ba6 0x10b201bc6031441 0x1a40d5410f8c12 0x189633a87168567) (w 0x200a363c45b0c21 0x172c59e85c708b6 0x108c21385009007 0x334c592889f8b86)) (q (w 0x2e9e233898c972b 0x1c4a621c0630611 0x1c4e213859d0cc2 0x29f26dcc6730e2d) (w 0x310c1874a7d8166 0x13a427d8daa9887 0x1aac0838d6c9b77 0x35b646c85130a86))))) (q (q (q (q (w 0xc3a6e8c01d1169 0x376a187c293051a 0x7dc3d34e138c1e 0x1d74002826c8f4f) (w 0x18043f687ef0ece 0x22aa002c5d904fa 0x1fb64f6883b043a 0x24224f6c64f0e21)) (q (w 0x171a722c91509a2 0x46c0b24e498b22 0x393604e89089c97 0x10da727c4d10b7d) (w 0x85450b44378e2a 0x7940e24e5187aa 0x46c725815f06ee 0x4cc09b8a4e9ca7))) (q (q (w 0x1fc1fb87109cab 0xba43454e578956 0x158e08685628d17 0x1e7a331c5e30cc5) (w 0x19a43c2479f8cce 0x30861ff8c208f0b 0x36223ffc3fd0ffd 0x1b0c5f04d8987fe)) (q (w 0x2a1e3348a8697c3 0x353a40fc013103d 0x100405a4d4f8cee 0x371e2008dc6816b) (w 0x36326fbc6671bed 0x109466b4d8d8cea 0xae62f182b899af 0x2f3a57ec3fd15f9)))) (q (q (q (w 0x10643e04bcf9532 0x205e2ee88168f83 0x200a6c8c6751b21 0x97470948038bc2) (w 0x394e10f8e529c27 0x395a6ebc3fd1bad 0x19a43b740818102 0x30400480c28edf)) (q (w 0x30e33584de8183 0x23f226fc5a717bd 0x19bc61448fd8cea 0x1a861ee86a097bf) (w 0x3472614c66f193d 0x19bc6334c9f8436 0x34761fe8dce98cf 0x2d22209c3290825))) (q (q (w 0x12a40404b498b2e 0x3be0b980ee8103 0x1ab2330c2e30cc1 0x315a6e7c8d90da2) (w 0xf945614c57805a 0x6a600481a89caf 0x215a72cca110b75 0x2ec272dc95309a6)) (q (w 0x12642414e5d88ce 0x39862f18be29cbf 0x398e2f085e30d21 0x39963ed8a57161d) (w 0x399e2fa8c990c21 0xb0a734c18303dd 0x29cc63d806b05ba 0x30ce61986009cd7)))))) (q (q (q (q (q (w 0x39b642584d51289 0x2e605c80b30f21 0x39be3168da70cc9 0x1f92738c0131af5) (w 0x260400680110026 0x39d6233855e9ce7 0x68a73bc4670c3d 0x28dc37f4e79820a)) (q (w 0x117c0264e7b98a2 0x39f632b871088bf 0x3400880130495 0x4c1224e7f8bbe) (w 0x1b3e29886ce9d03 0x3a0e42984d5129d 0x3a1644b857d12c1 0x35441e480690345))) (q (q (w 0x354633c87168347 0x347615e86731a39 0x2eb2743c51b0d55 0x5a43924e898a36) (w 0x399470d4e8b82d6 0x3a3609487249ccb 0x2f6a747c1910ad5 0x361c3174e9188fe)) (q (w 0x295c5e486f29b0f 0x2c3c38d8b189793 0x19b419a830c8e37 0x3a56337862e9d27) (w 0x1bda74bc5fd1b59 0x19cc3194e9988b6 0x3a7618e883a9d37 0x1bfa74fc1050f21)))) (q (q (q (w 0x30b25ffc55b17fe 0x744584ea1833a 0x379473f4ea3916a 0x2c5a1b8c3fd06e2) (w 0x1bca6f2c06700d6 0x4fc6c54ea5874a 0x1dce3b9840a9b17 0x21c4008801310bd)) (q (w 0x1c3a753c871001a 0x343f34b5f96be 0x3aa64ba80130022 0x3aae009800d048d) (w 0x4c008800d1195 0x5b44454ead9292 0x3ac60ea89e71d5f 0x1fde15287f713d5))) (q (q (w 0x2242759c603197d 0xebc1d882a502da 0x3ad675887511466 0x1e2275bc6bd0de1) (w 0x119c4aa4789854a 0x5f47574eb9928a 0x3aee2338b589d5f 0x2eb257bc66715ed)) (q (w 0x2544a74b239646 0x241415289129d7b 0x4c00688d29d7f 0x5f443e4ec18022) (w 0x80c4254ec382e6 0x278c4f34ec583fe 0x153c2dc4ec785ee 0x259e4b38ec09d93))))) (q (q (q (q (w 0x287e17b8a1f0969 0x266a760c6690be9 0x11544cd445788ae 0x22742f3899a9d97) (w 0x15a45ab8457085a 0x2744e044578a36 0x27425c4ecd9c36 0x3b460b687a69d9f)) (q (w 0x3212769cd690a85 0xadc6f34c8586a2 0x379e18d840e856f 0x3b561ca82010819) (w 0x91a13ec27d0c01 0x50276bc1350276 0x3b6600780090742 0x32aa76dc09d1405))) (q (q (w 0x1fc2d54cab813a 0x2a5276ec1c9038a 0x1bda76fc3190122 0x1bba401c6f31006) (w 0x27ca770c5e50bc2 0xa3c19e4ba39746 0x3b9600783569dc7 0x38c06f82910679)) (q (w 0xf942be8e7a8523 0xe841d18eac9cf7 0x19dc31382c69dcf 0x3ba611385ca8c4f) (w 0x38a518ca310ab9 0x752775c2ef05d2 0x2e6a776c17d0122 0x35740f64b9b87be)))) (q (q (q (w 0x160c2bf87aa9abb 0x3bc623f86329ddf 0xbd25ccc54b1731 0x1ae46fc47878f0e) (w 0x113c2df46b78d6e 0x16e226cc4d90cfa 0x6145b2467d8dd2 0x15fc268846a8d73)) (q (w 0x2c6426c85750b06 0x295c5528a11161e 0x103c3ca87990f36 0x1cc0e2446b8c6e) (w 0x2d960c6824a8dd3 0x19126fcc0ab03dd 0x15d42de4645892e 0x1c943d884309de7))) (q (q (w 0x30ee61d87949deb 0x332a77bc1831675 0x1b9c72c4ef988f6 0x396637f8ac31062) (w 0x396437086df191d 0xecc623861e991f 0x1c62623c9c30fea 0x9bc721417982f2)) (q (w 0x396633985d31c87 0x2b563808ad5081d 0x384277dc4eb0b95 0x3bf62e585c70b3e) (w 0x15726d6c3291b59 0x2cda77fc7010c2e 0x29ec5ff4f019772 0x136c7794bff94ae)))))))) (q (q (q (q (q (q (q (w 0x3c0e70885ca9de7 0x1c62782c12f0e31 0x10045294f078136 0x5f42ba8ca49e13) (w 0x3c363e68b6e9e17 0x3c3e4d287931da9 0xec2788c5771891 0x38442e64f1382da)) (q (w 0x3c5e2bb8e509e2b 0xec278cc6bd0e1d 0x1e1278dc40d0706 0xe241d74f1d8992) (w 0x182437b4f1f85ea 0x26ec4e18f1e9e43 0xe0c1c287869e3f 0xf5c78f879313e6))) (q (q (w 0x5d60ba81788f0f 0x2c120bcc12d1e09 0x1c3a782c6690f42 0x11343004f1f8d86) (w 0xb4c16c86810cfe 0x192433386929e47 0x8a427d85c89e4b 0x3ca652085c69e4f)) (q (w 0x2ffa4f1c9e305ed 0x28c2795c57502fa 0x29247954f2d88ce 0x3bfc1d94f2b82fa) (w 0x3cbe2338bca9dff 0x15463ae87c90aa1 0x1f2616e82e90c5d 0x18dc71e846b0c39)))) (q (q (q (w 0x103c3c987f5054a 0x3332235c3d70636 0x196634986950cb2 0x1964666c4f31c69) (w 0x38d615283ae8cb3 0x205c12983630c86 0x1c0437f84930a56 0x1e5422589c314ae)) (q (w 0x103c672850b0f26 0x3852129c57507ae 0x134434143638c9a 0x119c50f4493954a) (w 0x181427c86948c87 0x38f611581ca902f 0x279a704c6cb1c11 0x119c57f4f31813a))) (q (q (w 0x3cce11885c695ff 0x3cd62cf8b370b95 0x3cde18c809505ed 0x3ce64cc857512c1) (w 0x329a57ac31915e9 0x347c3d44ca78576 0x1d4268fc3911a62 0x2445014f3b97fe)) (q (w 0x3cfe2ba86fe9e7b 0x30327a0c3e51111 0x1aa46e04c0d8d6a 0x180c48a4f438d4e) (w 0xbb41728e149e8b 0x3d261ba86f29e8f 0x378c42384d110a1 0x3d2e30585f89bc7))))) (q (q (q (q (w 0x1bc204cc0991a51 0x134c4a14f4d8c16 0x3d3e2dd85bf0aea 0xc32321c0950c85) (w 0x22827a8c2af065a 0xd9c4314e4d9c9a 0x2740eb436795be 0x21e4369887695bf)) (q (w 0x3aae0088eaa9ea7 0x3d5636583a10de5 0x319421686550e21 0xfbc1f589669eaf) (w 0xeac1c282f89eb3 0x19fa7adc9b114a2 0x207a7aec9df0e52 0x2b5a7afc3370672))) (q (q (w 0x21027b0c319012a 0xc647b1c855072e 0x2ef27b2c40f081a 0x11fc3174bbd8636) (w 0x3da64088e1a9ecf 0x1f5470d4f6b977a 0x119c5bf47d589a2 0x215c2ba88489edb)) (q (w 0x3dc618d87d49edf 0xbe2720ce411171 0x3dce3c989bb071a 0x3dd644983e51325) (w 0x3dde449816f12b9 0x3de670d8a1313bd 0x242a7bdc6d510a9 0x246a7bec9610daa)))) (q (q (q (w 0x355a7bfc9990daa 0x1b5444b4f819e1a 0x3e162b785bc9f07 0x355a7c3c6030ded) (w 0xc6478b4f898eb2 0x1e0c1cf4f1789a6 0x39f61fa8e7c9f17 0x3e364a181731111)) (q (w 0x3caa7c7cf7b1081 0x220a795ca3307ae 0x1ccc00d4f839f06 0x220c4d28d568037) (w 0xa0c39047338f26 0x1f40e542838e32 0x10344ef8f749f23 0x3e565cd8eee9f27))) (q (q (w 0x26627cbc375103d 0xbc27ccc89707ca 0x5f44824f9b879e 0x3e7e3288c109f3b) (w 0x1bca7d0c07f038d 0xfd47c84fa38d92 0x12b407f82b29f23 0x165408e81c68567)) (q (w 0x46c1f981c89f4b 0x3ea6572898a9f4f 0x3b6e1c283871db5 0x10447d5cf731529) (w 0x32da7d7cedb1f5b 0x1d0c0984cb78f26 0x1d0e2ba8c8e8263 0x8f611f823d05f5)))))) (q (q (q (q (q (w 0x269451987931e35 0x46c0b04f1b8ea2 0x6340c488d29f63 0x3ed603980de9f67) (w 0x72a7dbc60918c9 0x3ae44b442b38566 0x1c7c3a4817e9f73 0x1f2c2ac417f81ee)) (q (w 0x85410e88388e3f 0xdc06388b28e93 0x1b5c6e847cb8bfa 0x1574234855a9f77) (w 0xe8436086f288d3 0x192422d8c529f7b 0x374a792cdf71e4a 0x25327dfc3ed07d2))) (q (q (w 0x386a7e0c94b0c6e 0xe5c4a84fc39426 0xe5c7394fc59212 0x4740b24fc79a6a) (w 0x3f2e1d18f4c9f93 0x1f120f4c18303d1 0x3f36008800d0026 0x256a7e7c2151111)) (q (w 0x71a7e8c98d0aea 0x10b27e9c3f905d6 0x18d47b54fd59b4e 0x20cc37f4fd78ade) (w 0x3f6e6b087849fb3 0x1e125d5c2a51755 0x15dc5b74fdd8caa 0x3f8616e8eaa9fbf)))) (q (q (q (w 0x1b5c3d64fe38526 0x34d400680110026 0x3e267c487d29fcb 0x2747f3cfdf03fa) (w 0x119c0b78c069fd3 0x229c77688469fd7 0x15dc5128d569ddb 0x7f410388389fdb)) (q (w 0x3fc613a8e669fdf 0x258274ece9d1165 0x262c4cc88971aaa 0xa944c34d55925e) (w 0x1f2c45c4ff39256 0x3e245f747cb9162 0x3fbc109883a9f13 0x247c04e88a28427))) (q (q (w 0x22e44ee88b29fdf 0x36544954ff59146 0x3fde0fe8b749b2b 0x22823c6c78d0d25) (w 0x1b544974fbb9f76 0xa6a7fdc9051ff3 0x7e4446429b84d6 0x3ffe10d88749ffb)) (q (w 0x4006104821b10b5 0x400e48a86d51321 0x4c008800d119d 0x3f364bc8fcca00b) (w 0x25424dfc4d1137d 0x4012803c8690a9e 0x153c497500592b2 0x21542a78836a013))))) (q (q (q (q (w 0x16ec2de900709a6 0x21ec2a78998a00f 0x40268048864a017 0x254a806c587112d) (w 0x396a807c8890b0e 0x40462df85bb0aea 0x402e80385752015 0x4042806d00d1331)) (q (w 0x2746ab500ba016 0x216a808c89912a6 0x20da10cc2070432 0x86610c883b0406) (w 0x1c02809cfc112a5 0x38ca80ac9531f82 0x48280bc1d50f9a 0x40660e281cb0a6e))) (q (q (w 0x3d3a80dc81f14e1 0x402c7b789631bde 0x126c0364f4fa00e 0x24c40be8962a00f) (w 0x407625085aaa017 0x244424817d1085 0x222280fc1d703a6 0x134c4294aeb95d6)) (q (w 0x3bb44a15021929e 0x27453c4eed923e 0x24c4152898c94f3 0x274623e89d0a047) (w 0x1f446578ef9147d 0x365c5c386dd0d8e 0x37d236ece67087a 0x31ba77cc7d909a6)))) (q (q (q (w 0x409621e87d10a62 0x3a02813c2c10c65 0x250a740c011001a 0x74c04e8fef02fa) (w 0x10e4615502983ae 0x37ce6f98920a057 0x21a2816c6071bb5 0x5bc490502f89a2)) (q (w 0x26bc4455031910a 0x2c3c4ae503396ea 0x19742518eeaa06b 0x27c4d950378cbe) (w 0x38c22e804c9367 0x2544a8503981ba 0x3af4429503b90aa 0xa6614c845e9d7b))) (q (q (w 0x362a05cc0bb0171 0x178422b445f8272 0x340e3378d0288af 0x205a659c4251965) (w 0xff47a848178cd2 0x3bde1108ef69b17 0x2d2a1b8c67706e1 0x109464d4b4b8b3a)) (q (w 0x35761ff8d5c9937 0x1ada619c5d91865 0xff475042438486 0x19162ed86448d6f) (w 0x3b7a750c22b1df9 0x7e47f54f51840a 0x3c8e1288f2283f3 0x1962525c2411495))))))) (q (q (q (q (q (q (w 0x19c4578465984ca 0x2d2e3618b4a95e3 0x2e8a121c5dd0485 0x19a47594ba387ae) (w 0x196619b86589d67 0x344a7f5c1fd1fd9 0x134c25a4d138cd2 0x141621185049fdb)) (q (w 0x2e0a171c2e31d55 0x18dc4b44b8382e6 0x3fcc18e884ea07b 0x3bdc469503f854a) (w 0x410e0b98898a083 0x4116490857d1109 0x216a823c1ff1071 0x7dc4494b7996f2))) (q (q (w 0x7dc82350499166 0x13544ee504796f2 0x212c7fe88aa93bb 0x19cc31642138426) (w 0x412682488749ffb 0x3122615c42f1855 0x270c51683b11802 0x366c14686dc9803)) (q (w 0x1b7633a8b871b1a 0x3c4a4eec31d13b9 0x2cd47084c4987ba 0x3226644842c966b) (w 0x412e2a28b3d1b1d 0x9b2826c89d179d 0x1cc44f887690002 0x176c71f40018482)))) (q (q (q (w 0xd7c13c80010bae 0x2eac1d982fb05a6 0x20ea000c2a513d6 0x411c5bc887d0416) (w 0x386c5178e328483 0xb4e0b982798aee 0xd7e7618eaf1151 0x380a2ebc1731c65)) (q (w 0x1da66f2830d185a 0xbd25bcc2471cdd 0x86c4324e038636 0x411e29a86ae9c7f) (w 0x2e2a71ec0731c79 0x13446fd504f8156 0x414e0c28d5ca0a3 0x63443e505587e2))) (q (q (w 0x6143eb5057832e 0x26c44ef50598326 0x11f433884c2a0b7 0x1b9482d505d8146) (w 0xc6c2df8c190fc6 0x1b9c40686829833 0x386a82fc31b0dc6 0xafc77850618aee)) (q (w 0x104437286829de3 0x419628986aea0c7 0x21f2833c22b0389 0x229a834c2150412) (w 0x166c2b4506b8412 0x41be1048790a0db 0x37a838d0690312 0x206c6fd5073808a))))) (q (q (q (q (w 0x64c0cb87e49037 0x330e0358cc2a0eb 0x27aa83bc66b098d 0xf5c64750798632) (w 0x41e441b507b8aea 0x2bdc6e7507990e6 0x92c123825b0492 0x2ebe2318baea0fb)) (q (w 0x34ea83fc2490061 0xc4c6734d3b86ea 0x420e20e84bea103 0x42e085810d0d65) (w 0x421610e821b106d 0x421e4588e33114d 0x42260cb821520b1 0x41c6834818d20e1))) (q (q (w 0x1f5a845c4ed20b9 0x22742d5508d842a 0x424610488aea11f 0x424e23c8d6b16a1) (w 0x35ee33c80bb1af5 0x419284ac2bb0799 0x19426250658d86 0x426623a8564a12f)) (q (w 0x57a82dc38f20b5 0x326c280509b8a66 0x17842f1868ea13b 0x11d40cf856aa13f) (w 0x356c1258d8ca143 0x2d82851c43d171a 0x312448f5099a132 0x1592852c8a71112)))) (q (q (q (w 0x35e2853cb6108fe 0x69a6bcc00f020a 0x42a627484dd1696 0x2a8417f802904e9) (w 0x181434a85f908c2 0x42ae1fe8c3e8053 0x22745e78a83184d 0x277604a89dc984f)) (q (w 0x30c2856c211106d 0x158c0f64c31827e 0x83410b8838a15f 0x42ce05881eaa163) (w 0x2162329c13d0ca5 0x9645bc50ada15a 0x2bb609b8aec96f3 0x42d612282571ccd))) (q (q (w 0x150285bc3290e35 0x92c5bc45418876 0x32560cc8c9496f3 0x37c07282e7010d) (w 0x3962b085c2810f 0x522b0c3e5161d 0x363c4cd50b9842e 0xe3c35a8ac2a177)) (q (w 0x1ab285ec6f70dde 0x2cb63798297165a 0x24244208dad1229 0x24ac2b08930a17f) (w 0x384a860c8851252 0x3acc3018ec10512 0x430e2008a629d83 0x1bda862c2270b8d)))))) (q (q (q (q (q (w 0x2f1c30186cd074a 0x3c62863c6690fbe 0x1f12864c6bd1b3e 0x171a865c193032e) (w 0x6643d650cd9a56 0x43461ca8c4ca19f 0x102a85bc3e5216d 0x59c1d850d38e52)) (q (w 0x435e2e98d6ea1ab 0x373a86cc1971685 0x2f9448250db86ae 0x48a86ec91b122a) (w 0x437e0af816306f2 0x190a856d0b12159 0x215c4a989632046 0x206c7194643931a))) (q (q (w 0x248448f89291037 0x254c7198962a1c3 0x410c4b150e3931a 0x439624d8480a087) (w 0x270c4f589cf1aa9 0x2a3c20487931376 0x2b841d944099ff6 0x2b8681a895a939f)) (q (w 0x1024858821110b1 0x287a204c3670632 0x2b826aac467054a 0x295c53d90e30ab6) (w 0x1f0c13f875aa06b 0x339c1b482cb0bba 0x103437f85270a1e 0x256c798894a8597)))) (q (q (q (w 0x349c3c982a5134a 0x18dc72e475b881e 0x22c443e88b31cbb 0xb2a873c8a9114e) (w 0x2a3c56a42cb81f2 0x26943c9875114ae 0x8140fd883895ab 0x21a472e886aa1d3)) (q (w 0x439c0fb904910e6 0x22140b790e083ef 0x260272ec8a31242 0x1b544c550e18daa) (w 0x43b60be855aa1d7 0xca4095839519e5 0x8b411788651086 0x1f348764cf383ea))) (q (q (w 0x181469547cd935e 0x1704877d09f16e2 0x24c6e58e328b83 0x25d4426817d08ce) (w 0x13ec4ac8949115e 0x43bc6e5c4c9166e 0x2c62877c59f0ade 0x43c626a8dd59baa)) (q (w 0x1e6c5088f4f14dd 0x1e343ca4f4f99ce 0xd9c7a7840d0626 0x134c672478d87ae) (w 0x40727a7c969109e 0x1b5442050f38a0a 0x29444f580952076 0x43d623385590fa6))))) (q (q (q (q (w 0x1e1a875d0eb1225 0x252c48490f7854a 0x43ee0fa85bca1f3 0x43f64b8821d0b79) (w 0x8644368ec51155 0x3b1683589448433 0x206a835c20912d1 0x874423481b82fa)) (q (w 0x87442450ff928a 0x440e10e884ea203 0xe1c882c0f313e1 0xec413f832106ba) (w 0x1cb4673840d135e 0x405441989b10eb2 0x25344a1817d07ae 0x2c3a883c8a7128e))) (q (q (w 0x22ac1eb8bcb146e 0x25ac4aa89691d72 0x18dc1eb8bc4a213 0x442e10488a8978b) (w 0x38ca886d06b1161 0xcd4424510f945a 0x2b543ad88bd000e 0x22a44b18eaf07ae)) (q (w 0x289c66f4ad58626 0x20a45879002a223 0xc6c3fb5113945a 0x119c7618a308fef) (w 0x445e1008858a22b 0x28c20fbc1f721ce 0x119c88cc17307ba 0x149c31e86baa237)))) (q (q (q (w 0x1c0413f88db12ee 0xda466f8b0f1e7e 0x119c2ac850b07ae 0x1f6451687e31362) (w 0x142e2dd87db14ae 0x20c2293c3d715c1 0x257429384d118c2 0x273619489cc98c3)) (q (w 0x441e4a98ec5220d 0x22ca88ec095143d 0x35a2797c95d1e5e 0x28dc5f7511f827e) (w 0x24c449488852182 0x2ee459b8bc0a243 0x44964a48a4d2247 0x449e69582231439))) (q (q (w 0x174c253889d0b65 0x449c89291299852 0x44647c151259292 0x1c8758467054a) (w 0x3df42b78a9b0802 0x44ae2008716a233 0xa9488d512d8cda 0xa941eb8f60a25f)) (q (w 0x448a898c95b1092 0x449488c91239dc2 0x119c5478a30a233 0x26344b190432046) (w 0x1c892856f2232 0x376a88cc3ad225a 0x178427d833b0cd2 0x449c2e5826104ca)))))))))) (q (q (q (q (q (q (w 0x446689691190446 0x99c2ef8ee121b5 0x194c88c9129224e 0x1ad46004267875a) (w 0xf7466f8ac30f26 0xe3c7c38fc4a1b7 0x22247c681fb21b6 0x44664a98943114e)) (q (w 0x18d434984fb1ec5 0x2ec484088bd21b6 0x3e0c4d8875903f6 0x119c71987d31442) (w 0xe5c86d51259d86 0x22444c5891303f6 0x3b0c33691251162 0x436e1529114872f))) (q (q (w 0x3ad479883451e75 0x22c4448809d03f6 0x3ad61eb8ec321b6 0x3b845dc8dcb1781) (w 0x446475a8007072e 0x3ac21cbc2670ade 0x3abc04e8ab1146a 0x2b545e186929563)) (q (w 0x3df45dc8dcb0b66 0x7ec55880070cda 0xe5c454895b1116 0xe5e2b782672232) (w 0xcd45b885ed0615 0x215c336854509f6 0xa74003808b024a 0x436c4f38ebb117a)))) (q (q (q (w 0x261454781fb222a 0x1f4c3ac88991172 0x410c2b7898d1c66 0x15bc88c839712c6) (w 0x349a1cbd12904ce 0x252c0be82a51682 0x1c4a98943114e 0x3d840be883a9563)) (q (w 0xa9423383d71462 0xf5c18c875a95ab 0x2b54458884f02fa 0xc64763475ba262) (w 0x258c45c902310ae 0x8bc6d58ab10eb6 0x19b42e5800703ea 0xeb42b790ef1b96))) (q (q (w 0x4ac4d44ad58b3e 0x177c73049a99daa 0x29265248bfe9683 0x199c5a08c791a55) (w 0xe5c2d1826715aa 0x327c18c825284cf 0x87c1108869108e 0xe5e1eb8933128e)) (q (w 0x2c8c775809f04b1 0x2b5634984a71596 0x41ec29a87df12a1 0x211c56a84a10b56) (w 0x24243c383130632 0x252c15289490ca6 0x250c8968007072e 0x19ec13385af128a))))) (q (q (q (q (w 0x94a1cbc56f0d32 0x108c2d54253a0f6 0x19a41cb4bff8842 0x43e21cbc26717fe) (w 0x1c4a48ad50626 0x12843348653225a 0x21a4631852f0b56 0xe5c0fa90ff0436)) (q (w 0xe5e133894517fe 0x15bc84f8bc10f19 0x16bc11090f3043e 0x21241528f609cc3) (w 0x19a47304eb592b6 0x1e1c4204e6184ce 0xf5c7a782a51ec2 0x18d45888afe9d8f))) (q (q (w 0xc4c18c8693109e 0x43cc75a83d71d8e 0x1562588c3d70ade 0xa9471a861f17ba) (w 0x1fd451689c308ce 0x25a449c825297bb 0x295c37f85dd17ba 0x1a6467387930f2a)) (q (w 0xdcc374425387ae 0x1abc12581e506ae 0x14dc29a889d0a86 0x12842d58b230a5e) (w 0x2ffc2d78e6315aa 0x242a2eec7170ca6 0xc4c129895b21ee 0x19ec2b78b110bba)))) (q (q (q (w 0x44b4003839704ce 0x2fa129ce61075a 0x19a412946e9963e 0x3d8c10e8a5884a7) (w 0x1bfc1c786b50de6 0x2b563c988290816 0x2b52588d10312d1 0x2c445ee8829183e)) (q (w 0x2b561eb856f21e6 0xd9c7e381391f61 0x1bfc1c786b50de6 0x2c463c988290816) (w 0x21cc4c583a11f0d 0x244c754821b0daa 0xcdc5888bdd12d2 0x2b542ee83130672))) (q (q (w 0xe5c13385af0ade 0xf5c1d6912d000e 0xe5e334825303ea 0x177256ac3130f0d) (w 0xa944858ad50cd2 0xe5c4aa895b2202 0x1c133825303ea 0x16f2129c3ad225a)) (q (w 0xe5e26980951df2 0x212a56ac6c10fbd 0x2c46842886d042e 0x7b40f881830dd1) (w 0x1ba60fa8b110272 0x307e4c58fa91e59 0x30a2730c65321ad 0x398429785ab094e)))))) (q (q (q (q (q (w 0x94c13383ad1cc3 0x215c18c864284a7 0x3dfa321c3ad1cb6 0xce419b88e915aa) (w 0x190c11086690bba 0x1c13389710b5e 0x398412983ad225a 0x215a129c267075a)) (q (w 0x17764b88e5b21fa 0x19b4558875b000d 0x179c09a8d6e8c87 0x1a4a3adc53f0a86) (w 0x1f4c25389b12102 0x142429790ed0b56 0x28843c6875b0ade 0x1fb487983ad0ade))) (q (q (w 0x2dc45e0825304ce 0x94c3f68643213e 0x190e13390f30ade 0x190c4aa8d131ef9) (w 0x94c13387ed0ade 0x3cac7dc8bca8c87 0x1e4c3ca8037145a 0x1e5466f478d99ce)) (q (w 0x2ac64a28fc51e56 0x323c414910f1315 0x5f431a870114de 0x288455883131c42) (w 0x427c5b88bc10f1a 0x1e2a3c6c3d70ade 0xd140be83b10e56 0x14d45dc86af1442)))) (q (q (q (w 0x132425085ab0a5e 0x94c1eb856f0f1a 0x2582395c66904ce 0x1cac4aa8c8f1a26) (w 0x1cae133856f07ae 0x1e36457803716e1 0x12842d58bb91441 0x1e3612982670f1a)) (q (w 0x16aa558c4030e2d 0x1a4c35784a10a5e 0xcd41a286b50c6a 0x1c1d886ff0e02) (w 0x28b4152872d1052 0x119c7198a310fa6 0x1e342b7906b02fa 0x94c3958ec50c86))) (q (q (w 0xd1633483d704ce 0xd14321d10b12a9 0x94e12982670e56 0x30a42e984a7211d) (w 0x1e544e18a48868b 0x27f466f472b8f26 0x289445e478d8762 0x12844114a4989a6)) (q (w 0x99c1a282529047 0x38862e7904c84a7 0x396e5e08bb92039 0x3dfa3adc52f0eb5) (w 0xd14730c9851cb6 0x4052129c25304ce 0x444c719426787ae 0x322654c8c889d6b))))) (q (q (q (q (w 0x14fc2cf85a31b1d 0x14247c18d8f9532 0x119c31b8c151762 0x15bc80183d721d6) (w 0x3b1e7be8253149a 0x14fc53b842f1bf5 0x305458785091052 0x400c8758ef989a2)) (q (w 0x29341eb856f14de 0x2a9437180c69e5b 0x25844ad8c61105e 0x25544a1895d0a4e) (w 0x94c2b78ec71e5a 0x1424231872e98c3 0x3b1e27b85ca8e5f 0x1cba796d12918c1))) (q (q (w 0x30a46448bdf0c6a 0x3cb42cf85a30ade 0x1cbe1eb825318c2 0x339c4d7827f2209) (w 0x1cbc1a24f2d99be 0x1bba397cf7d18c2 0x167c2d18ee1021e 0x2534575894a821f)) (q (w 0x224c7f9911a95d7 0x200a630c3ad130e 0x102c673838f03ea 0x1cac5758c610636) (w 0x2f74414480387ae 0x3e344488893161e 0x44a41eb880302e6 0x1a8c67648038ade)))) (q (q (q (w 0x34ac64486090872 0x200c2cf85a3021e 0x3b841298f09000e 0xb3c79648038e5e) (w 0x42941d9838706c2 0x40cc5b181af0362 0x7ec3ac874d0e5a 0x251c13388891066)) (q (w 0xf5c76190e7075a 0x7dc3ad8e04835f 0x1bbc1c78cdf03ea 0x244a0d8c3ad0de6) (w 0x40cc5618e33070e 0x20a40fa8759145a 0x14d437f8e051066 0x1cac0d781b10d6a))) (w 0x44a48738ec307ae 0x1cbc12986990ade 0x1af9006 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787850139144829966806031745038),(2,36271648783038509220282407),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,4371425231985412696714233838344356115507191822),(14,133606434652190),(17,127242025229758921382625287),(20,8892402614602017849535),(23,130857051480199),(24,626468389049454893913838141578),(27,132506788806686),(29,1139543212648267957),(32,7416311777694326096007),(41,454634856505781752285016908601761049657410),(64,9334975841487306236045),(65,9334975834338937225364),(66,544755278406032920444406988938),(67,515044717463179285298995609736),(76,1002758937318736161087940681743),(84,936862535503716487),(90,986391134476787871),(92,932341339932188702),(96,927837191354318991),(97,132505044336841),(99,111225787599529900205940815),(114,1013430326843277515),(119,7159938205905548295119050396401693),(125,127242468005662085500534803),(127,8117414157133615882380),(133,133605830647955),(135,1121530462735147165),(137,703177750965524787600633831443),(139,212523165492200682788326650029407069528578917757329434),(152,14462490561363849658374),(163,716158662817660982),(184,139104933011691),(186,117570471193471488694116358),(188,117570471175457090184601610),(191,1683603422718953213516427619811334),(202,60147454136610015368790030),(208,7490215850328657715346),(209,539803217124380769841956765852),(210,981886983952629915),(211,1026944424327389391),(212,981886983818403975),(215,41875611049898356226046016978300919867),(239,139104932528309),(244,57429843203459589640167563),(252,34156102417216046910119953),(265,1008893188419747873),(268,1008893188151312417),(286,166029410197518),(288,711654513233231905),(289,4612231018310374096936),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,76171292838830481711153211),(298,14905419600110310195234),(299,92918531571846),(300,95117554827398),(301,99515601338502),(308,23757471843),(310,1324087979945549830),(314,95668787273862),(316,279806791223248854756226211866),(318,1621361843598065703),(321,16616688727486171559200521059907477510),(328,594274089419844137426158207116),(331,16712106153),(332,128103306305670),(333,8560118009301033877543),(341,10994520702001000833034),(342,2150183021712667094620374800023562),(345,321263112565330333312722423503567937839244),(347,9335124487216131694765),(348,1085497818096672980),(353,837765199746654346),(354,1053944579064430763),(355,1053937981860438154),(357,4237577169921977054765201048993020053381464096),(361,279806791223248854758038175773),(362,1053911039865626678),(368,139104060145757),(369,1067478468093370536),(384,11879637135),(391,8781699622264273969294),(405,2271877479334687806636249575604240),(415,131953275027600),(416,1013430875256512663),(417,1080963428250878096),(418,76171292811810533415796942),(423,11289920813158069854226),(427,102266662445202),(428,133052988022930),(431,981871590654828571),(433,1121528814138425517),(435,16644243513),(436,14020966716625668972576),(438,517249969341432039186687935647780430217282),(439,128150416794022560659816468),(440,8375664084311025746090),(459,29319845682389375690997777),(468,16644513944),(469,1441182670238515217),(480,15101173963),(516,343045836670798948895567608171169222631438),(521,37783101309053011734274065),(526,1085492868750647503),(527,106691872982051430523854922),(536,179225227747334),(539,7674777890299776712839),(543,9335079442422691332250),(544,1094498417932353582),(555,133606300934298),(556,109412682498185),(559,87421308977176),(564,57491443542417847953778846112267059206),(565,2535581007247792759327057645002784),(566,12175328519691929477130),(585,15680241426592126591024),(586,9150301215920327696438),(620,111234162421339913628229664),(623,1139544310682984601),(641,1080987069898670224),(642,1008923428546789520),(645,2676259584947867642633060516814774254036279328),(647,1522279351851835410),(652,7785386285052227575946),(659,940906974040123966614305194043),(662,8670825501388973662362),(672,115462211027079),(680,297135835857880420980431011864),(688,14020088508102268911645),(689,133055739748507),(708,2515266406971510306941989988876316),(727,1135030266232520860),(728,12987016787981636993041),(731,133606435258566),(736,623994626362167585065376424093),(744,16242262243),(746,136355885326525),(747,104576031414278396255363101),(750,106394770294020092881502300),(767,1657391190910009385),(768,1621361843598065704),(776,1117024664621220008),(786,1695934),(787,1076485117055426698),(801,1008926173902356513),(802,307042076882487431396084695084),(803,7383693401798483610300883088785451),(809,16308756627),(812,9187564047073665196177),(814,1135039063399416012),(815,1135039063399415980),(816,1080994218401956011),(817,1135037413930541228),(818,1135039063399170220),(830,7708187196958688130282974519984208),(837,130307833077937),(848,4612203982417885093917),(859,71939166783244619765596315),(860,7637807833259963555985),(861,2434178864865468816020628893401122),(867,1117024664621293736),(871,1135041812513841332),(872,1135043461982617780),(876,213863065600054),(878,1117025764602822863),(884,554659404290106978323808780321),(885,124523824041332732282142752),(905,626471413208890032881357258924),(908,14351864145614343323654),(909,37783101309053563100954672),(910,14499438098204019736582),(911,1445706064028385354),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,3023169),(917,794830952076856124832513220634),(918,3547451),(919,623996742166760800759074234427),(920,14499591230488700059682),(921,97022052818082243702677518),(922,3350793),(924,3481873),(925,3514641),(926,3547409),(927,1302663),(928,8412728729038447321295),(929,4612231007314721079328),(930,3449113),(931,3547417),(932,85771571437601),(933,3416349),(935,3023135),(939,3514655),(940,3547423),(942,14499591248083033849922),(943,215512333041718),(944,224308426063926),(945,3187015),(946,1441184319573065757),(947,3186983),(948,601710798259491569019621884043),(950,3350823),(951,75264524164657480039104544),(952,3350827),(953,2213861516815712436238),(955,3481903),(957,34155991687194967395319822),(958,130855844044935),(959,3186995),(960,3219811),(962,136905372827856),(963,4611951761045194137642),(964,32644945066126123295170586),(966,37781145737989174551904282),(967,3350845),(968,711649014735487006),(974,1445717609772875824),(975,1085496717980950733),(976,130855911104678),(977,3285347),(978,3285357),(979,10551785325185745502233),(980,14942313105852063088706),(981,15052993570294320398402),(982,1089951383434608754),(985,34156139261164601313984526),(987,3023183),(989,3481935),(990,3514703),(992,34458075586179676921987090),(994,1080944184179867760),(996,1071985917487882413),(997,911200039874801256040938201118),(998,27808651527885493341773846),(1000,1720527),(1002,34155991763780352463994912),(1003,702641815480746012),(1007,16712106225),(1008,1076448282543308939),(1010,1116972981198831736),(1011,1053922586415644778),(1014,123155906691105),(1018,3383659),(1019,34156139382759041467277326),(1020,32342381650910976496230442),(1023,1058448728514674830),(1024,932347939015483531),(1026,1058442130840871051),(1030,1661890388665163808),(1031,123709018448075),(1032,3023201),(1034,130306826453197),(1035,132504641470609),(1036,1121529913046376658),(1037,264946977058590268120166260767),(1038,11585118278274758623261),(1039,1026919683100868776),(1040,1441184320109936669),(1041,1085498366912733360),(1042,70729171052474814881284234),(1043,8634026590483600752787),(1045,1121529911972421813),(1046,13356465095208189386826),(1050,1418702609883824188),(1054,4169450593402606714912),(1055,136905506963669),(1071,684627416971264024),(1087,1562766664964194318),(1088,5903674262249538740366),(1102,133605831188693),(1103,8855450586257318068368),(1117,1121529914053189806),(1118,10551893412126692425745),(1120,48362899538327224908726326),(1122,837749804301860922),(1125,927821796849270862),(1127,981864992377716826),(1129,1008886590141939808),(1130,7822338331537795268742),(1132,133605831123122),(1134,24181431311140196295327758),(1136,1657386792527724561),(1138,34156139261164601313730574),(1140,1135006073687965820),(1142,100952316416726558931812431),(1146,133604555956371),(1147,194067560792096),(1148,2974031),(1149,8892402627796627038377),(1150,1053962173532463308),(1153,1094495670428213395),(1203,1008905284121591904),(1229,16309248198),(1230,8264925050529462878257),(1231,238056951447584),(1232,12322934001327489499206),(1233,1720391),(1234,3383583),(1235,2629919),(1236,2213857004418918203417),(1237,1562817794134179872),(1238,157783945510944),(1239,10551947470165694996502),(1240,3547457),(1241,7490233865826880069771),(1242,157783677075488),(1243,8264979067335235330075),(1244,76171477315286115313942738),(1245,3383599),(1246,1585320401054597151),(1247,10588940058399395668000),(1248,1589788262728384526),(1249,3383611),(1250,8855148803293056737310),(1251,990912324880752787),(1252,18112759891526742782501742838389424141),(1253,2629935),(1254,11806425144170723352593),(1255,2213875032012305465370),(1256,8781708638810920853643),(1257,1139544862318485724),(1258,1026937277300465809),(1259,584376615431939793531317059724),(1260,8412670174545636294795),(1261,2515288693821595256373964144181282),(1262,37783101309046414865981457),(1263,1441214006924009504),(1264,8855419025868775497821),(1265,1292559484488859662),(1266,13288808583),(1267,10551947470165694996494),(1268,10551974509357457203214),(1269,11142315338119512449038),(1270,1139539913106628796),(1271,1094477525801844870),(1272,282280554095039643588122443794),(1273,1441220604195176496),(1274,24181431293125797785845777),(1275,14027399318),(1276,10551974489564368805902),(1277,102266997989522),(1278,2629947),(1279,37782510797050629058805791),(1280,1139543212648366288),(1281,14508844000472858901004302),(1282,1139547611231568050),(1283,2213825479221526577166),(1284,3121505),(1285,1715924790516776992),(1286,855771900802179214),(1287,7010478906672380256398),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1291,3579082725449863135264),(1292,2213825487468333629454),(1293,29319698112943135964528654),(1294,132506252288160),(1295,24181431311148993462222862),(1296,16644292638),(1297,1292601819780579388),(1298,1292586425543950368),(1299,3121473),(1300,73449254151116276611760262),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1304,27808651491857247890653210),(1305,3416379),(1306,2580767),(1307,3121499),(1308,1134987379708313724),(1309,6862904954082770862138),(1310,1139536065151492256),(1311,13960339658),(1312,1139536065151606984),(1313,139103322202272),(1314,139103590367388),(1315,67705712620638843091812430),(1316,29319845682366284873023505),(1317,2028404386284037923462673126735878),(1318,16644685902),(1319,80273610948662),(1320,3547439),(1321,1556655),(1322,1139536064883155144),(1323,3416445),(1324,136354475016249),(1325,7637807833260030681227),(1326,71938724074897649618469023),(1327,14315123807345938333762),(1328,16980418748),(1329,7010550965916021244043),(1330,842261101920067731),(1331,139104933011640),(1332,14698070163),(1333,842260551895662682),(1334,136354475016247),(1335,16644833376),(1336,1139547611231699122),(1337,133606502391978),(1338,986392782737498259),(1339,3383631),(1340,279803768576604378913216659487),(1341,3416411),(1342,114363102257291),(1343,139104933011688),(1344,2744607),(1345,1026942225236975816),(1346,9335137981519990489233),(1347,132504440135849),(1348,133605764063437),(1349,589322330480304826479157575814),(1350,990912328639307915),(1351,138548934582331),(1352,1089973374874959933),(1353,711652314142883979),(1354,2066251526631850164238),(1355,103916332540050),(1356,16309330130),(1357,1974462),(1358,71939720325196013834436806),(1359,14295441555),(1360,1085481872224755879),(1361,16711983288),(1362,3481969),(1363,1135030266030686301),(1364,1071985917487980717),(1365,1135039063399211180),(1366,1080987070167130256),(1367,114363101986951),(1368,130854367379614),(1369,2066251534878657216526),(1370,589330188904001239532652576906),(1371,6494024117452704669832),(1372,66499000473371151367766155),(1373,855771350912155801),(1374,8634062630277010899082),(1375,136905573851303),(1376,833263249520951440),(1377,4612208486565724749856),(1378,3121515),(1379,7674750867052342616200),(1380,139104933011657),(1381,1135037413930401964),(1382,2213875032012842336282),(1383,76171219038350535755956428),(1384,2028404384168011861222355525255174),(1385,2170465435547780508135207559380998),(1386,136905507086517),(1387,2213825487468602064910),(1388,8781587041617827709063),(1389,8265127720761850642528),(1390,132506252443855),(1391,10551893420373096783894),(1392,940906974040123966614305194044),(1393,2213875027614258954266),(1394,9150422825756194070571),(1395,990912328639144095),(1396,34156139369260888915304480),(1398,7637807818416556548231),(1399,1071985919098314891),(1400,1058466322848465038),(1401,1071985919098216587),(1402,11806461172968749006865),(1403,1139543212648317098),(1404,3481963),(1405,139104060407989),(1406,8781492448434943377550),(1407,109411771653779054783848495),(1408,3416427),(1409,139102985756733),(1410,132506990543049),(1411,1080987619922919581),(1412,1139547609218121885),(1413,131953073455153),(1414,131951059410991),(1415,14020088508102268911676),(1416,123155504037921),(1417,1071971074416648334),(1418,13893181590),(1419,133605361270938),(1420,13577366650333239574576),(1421,13893189774),(1422,1026944424931451080),(1423,1171591),(1424,8412728728488221696150),(1425,1026942224767189127),(1426,9298280542513307353300),(1427,16712007797),(1428,1026942225304133832),(1429,16710967353),(1430,1121530463943147672),(1431,1292583126337929242),(1432,9335151511563212128460),(1433,932356186829086879),(1434,8412728722437417648273),(1435,1085492869623087313),(1436,1135044011537268948),(1437,7010483411371519254667),(1438,15101173920),(1439,139104060407869),(1440,8781708650906891436236),(1441,8301890604520008982667),(1442,8781582533070666449035),(1443,16309248150),(1444,1139539913039519931),(1445,76473524289237686672859340),(1446,7010609527555859144861),(1447,1013412731167121555),(1448,1058466322915647686),(1449,648548036309671951),(1450,8154384215269987958920),(1451,120410617782426),(1452,27808651491856696322809878),(1453,37781108803954884980383758),(1454,1292566082363932698),(1455,139104597278893),(1456,8634067138824709456076),(1457,1441220603993653277),(1458,8375664068916520566918),(1459,9003002016999626956948),(1460,13356005721448725102666),(1461,136902553567369),(1462,1121528814340014256),(1463,104576031414278396255133725),(1464,623994626362167588914137374928),(1465,29319698112917294823981070),(1466,10551803340134145040406),(1467,68916557171886655438127242),(1468,76171182144862932320731270),(1469,515043509127709532471063355532),(1470,133604555538579),(1471,12765709902292852490266),(1472,1071971074416271499),(1473,29319808829438023770046493),(1474,900821639964467334),(1475,15571108047),(1476,9335124487216131956941),(1477,7010478904473088565390),(1478,1695891),(1479,29319698112943136233275424),(1480,29319698112917294823981078),(1481,13577312604388730871887),(1482,5111783787408652635012525719142544),(1483,61057026490673648194666635),(1484,12987052816778052313120),(1485,15089999657227509891106),(1486,16711491737),(1487,136904365957321),(1488,97318457368710),(1489,4612172457768638677040),(1490,1139547611231781084),(1491,9298212923638247186507),(1492,1026944424864284879),(1493,94904624852840169098043423),(1494,1720455),(1495,1071970524055871563),(1496,4612172457219889520669),(1497,62870046267194771252543623),(1498,1508768004824694864),(1499,121510733373638),(1500,136905507086549),(1501,76171477315286114105671726),(1502,13577312604388260962351),(1503,1562802403186180128),(1504,76171514199766513722564816),(1505,15906644173),(1506,13023964328121953124411),(1507,136905171419305),(1508,15385706054944440418364),(1509,12765561280205473407007),(1510,1058466873409683661),(1511,9298276039463033012434),(1512,29319845686895725909377038),(1513,240188175867049786649616834577),(1514,3579082724901046706193),(1515,7489814993672769626129),(1516,3514715),(1517,986403780672577675),(1518,8377236837509392865375709563412527),(1519,9298253519816232632522),(1520,1139544312226996437),(1521,71939794188743398680805580),(1522,37783101295536165739692064),(1523,1139544312227045589),(1524,1071986469458690123),(1525,9335151509363786260680),(1526,16309199055),(1527,104576695564619044209549341),(1528,1914091971287842864),(1529,1103507267192979656),(1530,1053937981860438159),(1531,75262421235841874316984368),(1532,133605361311945),(1533,175933739204640),(1534,136905507037385),(1535,1135030266232520905),(1536,8377239354492949303023205873852442),(1537,130848930717735),(1538,24181431311140196295327761),(1539,34155069322960886986653713),(1540,37783101309053012942479389),(1541,133605428519114),(1542,1878135743177261116),(1543,851282596570955932),(1544,626472924366164552817562976456),(1545,4612208486017445355549),(1546,309519165923766794971811274812),(1547,2535566147130843000300927109513230),(1548,36574175444400738629181472),(1549,27808651527870649867649046),(1550,1085498366040080493),(1551,337598991677406690229001257338119525982234),(1552,986391685037899935),(1553,2213861508018545573910),(1554,1139544860908806301),(1555,41875712506517959034315403026279145672),(1556,8966180598542350631118),(1557,581655),(1558,71938096822548198619046034),(1559,626470506440742849764356899020),(1560,855771900802113671),(1561,36271648728982117673140258),(1562,1630397080600928354),(1563,1013414380434563214),(1564,76473745632148873740386504),(1565,1445724207648178236),(1566,13577366650333239771216),(1567,15772278974),(1568,1925310),(1569,8781505959783715618955),(1570,136905574121529),(1571,1022604971449958754996294475818),(1572,11585118260681968443421),(1573,16711065657),(1574,4169432579003828797472),(1575,13577925098886459424816),(1576,12765709898993713274909),(1577,9335115476167445512380),(1578,14094090311),(1579,14094033031),(1580,680007),(1581,124825760276270868144447562),(1582,8781713157805590683853),(1583,12323893258702270578760),(1585,14094164121),(1586,1139536064882999453),(1587,74962367014719950161510598),(1588,2744641),(1589,1441205211099496473),(1590,14020088509751939129436),(1591,133055538430150),(1592,16175087817),(1593,1558361475721682970),(1594,136905171419337),(1595,1646742),(1596,133606837936329),(1597,133606502392010),(1598,13288857753),(1599,16309198998),(1600,139104530219221),(1601,130857454608550),(1602,1139544311555645621),(1603,62871706699349633019265160),(1604,133604891574476),(1605,37783211944482009621430304),(1606,1445708812874612768),(1607,4612231007314788188192),(1608,1139536064883155143),(1609,1094495119531548811),(1610,1058466873409265803),(1611,8412701696994047139994),(1612,130857051955366),(1613,1135044011537080521),(1614,1121528814340161702),(1615,544988887400284185),(1616,1228935),(1617,8929079918420370342034),(1618,29319845686869884500394006),(1619,7010609527555657801867),(1620,623994324130717185556325417147),(1621,86441553765684210439544854),(1622,133055538405577),(1623,16242131145),(1624,133055538389193),(1625,1135039612953829577),(1626,120960977158219),(1627,226511810953248),(1628,8412710713539419504797),(1629,1026942225773822109),(1630,37782916796570231252451357),(1631,1071984269831028904),(1632,1139544862318362829),(1633,1071971074416402571),(1634,1085496717980852429),(1635,1121527164670066862),(1636,1121523865732243630),(1637,116009685147786),(1638,1085492868750647441),(1639,16643940406),(1640,16175161534),(1641,9298280542513307353309),(1642,9298280542513911333085),(1643,1135044011537342665),(1644,15089945614031377539106),(1645,9335124487215729164461),(1646,136905372745902),(1647,1441220604195176480),(1648,1819520227202367528),(1649,13892763783),(1650,37782510941179011878223904),(1651,1441220604195110944),(1652,101716503879814),(1653,1044959371652964526),(1655,1121523865732325550),(1656,76473487170543716341751978),(1657,4564002723181297032928555589623839),(1658,130855172120675),(1659,1139539913106366621),(1660,139104932921557),(1661,1139547611097555113),(1662,797232803033186448),(1663,11621863147636018077725),(1664,616531922665432936812076728352),(1665,133606435012778),(1666,9335174032310664904902),(1667,1139531665762648237),(1668,1121529913650512046),(1669,1013431425951047734),(1670,73450582456301171074187318),(1671,85765531115537),(1672,16712106185),(1673,75264524164657480039096352),(1674,111527576260509947222679626),(1675,37783101309046964621672465),(1676,12765561280206480253002),(1677,981843547941068854),(1678,1058449279075877039),(1679,284361177655804617240852458975203653532041354454360098),(1680,123615100291544634567647238),(1681,1441220603993825312),(1682,14315123789751940145186),(1683,4611951757196500664346),(1684,122407096840658888262115334),(1685,1026944424931295389),(1686,1026944424058880157),(1687,16174768287),(1688,14905419600110645796898),(1689,855786745685688474),(1690,98967590600758),(1691,71938096822548198350528647),(1692,8781582535272575656075),(1693,139102986346675),(1694,120960977551507),(1695,1071984269831037097),(1696,1589821252104241226),(1697,29319845736440270149992480),(1698,842260551895662646),(1699,8965973407118686109843),(1700,62871485144761566481203340),(1701,139102986313901),(1702,1121529913046163637),(1703,855780697969082537),(1704,13893091503),(1705,5866708692315268587574),(1706,264946674421302480245042307086),(1707,10551947455322220896270),(1708,15973441711),(1709,13288923274),(1710,846779545021571226),(1711,1135037413930401963),(1712,8265082710607321956496),(1713,1135011021960085660),(1714,1135011021960126620),(1715,8264857500385557954656),(1716,98416425255046),(1717,8412701700842472407194),(1718,133605831123130),(1719,1094498968359354514),(1720,133605831172274),(1721,133605831172277),(1722,16616688737389691836617105506075492358),(1723,1094498968963334290),(1724,579422437386256546727319494803),(1725,62568921716022425183928454),(1726,981872140075745370),(1727,1071980969417097350),(1728,981868288160776225),(1729,1441184319573041169),(1730,1071980969618423942),(1731,623994324130717182807411884202),(1732,102815075917971),(1733,8781492448434943303822),(1734,15168299174),(1735,1094498419341934749),(1736,124258706899078),(1737,76473561110659443088392348),(1738,8855274904080005603375),(1739,1876175),(1740,11806425144171730042905),(1741,1695894),(1742,130857454657702),(1743,136905573769368),(1744,5111761503278835184069720229101722),(1745,8412728729037641613469),(1746,9335079445721964470471),(1747,1071985919098724522),(1748,711647911263723535),(1749,927828394320977935),(1750,1657386792259280913),(1751,34154220651136306408243214),(1752,7010605009111549714582),(1753,12987070831177165439005),(1754,16926990832643292876972046),(1755,1085496717980573866),(1756,15772139695),(1757,8892344068353730928655),(1758,12322934001327489499150),(1759,1657386792527921199),(1760,1121530463943221474),(1761,1121530461661241528),(1762,8080529691030267969695),(1763,788217906391621767),(1764,855780697969082510),(1765,40047740014006757120057365177645629499),(1766,589328374482132537426266390696),(1767,9298276039463032750258),(1768,129203220398110),(1769,810742502202261534),(1770,309519165923712745178675937294),(1771,623994626140594960057253593254),(1772,1135037413930442924),(1773,76171219038350535755694252),(1774,136351858450599),(1775,1094505567106941094),(1776,1094505567107219622),(1777,1080977169931051089),(1778,133605361016971),(1779,1441214007192444960),(1780,133056477839526),(1781,1135026963334570077),(1782,8264857502583775559738),(1783,9150566928848098377817),(1784,72846562326920966499369136),(1785,8265123232005697019962),(1786,1860030631871332366),(1787,1139543212648366256),(1788,7010550965916021244049),(1789,12322906976431257542726),(1790,12322906976431257542670),(1791,855771900802211987),(1792,4178646849673023162686914736242822),(1793,1360149213027319846),(1794,9298172442926768193692),(1795,1139547611231781052),(1796,76473745650166568704188588),(1797,1135028616763613340),(1798,8633787863964255625246),(1799,115459325362322),(1800,1026944424327389329),(1801,76171514199768713148104873),(1802,136905372827824),(1803,990912328102027403),(1804,1058466873409249419),(1805,12987016787981905813536),(1806,1094498969366208720),(1807,7416311777694326096017),(1808,9298276039462697451619),(1809,15638225106),(1810,1139547610761617589),(1811,10604142622),(1812,16241639454),(1813,132506722107568),(1814,1085492869623152852),(1815,9335174027362191507637),(1816,8043492043707663343646),(1817,12765628834750780792858),(1818,11585037196439035723823),(1819,990912328639144093),(1820,1139544860908757149),(1821,1121530463943221439),(1822,66497856761726133561598091),(1823,837753100084658209),(1824,9298140884736309698590),(1825,1121527164266995881),(1826,1080977166776803382),(1827,14094327955),(1828,123709756276893),(1829,6789217058629136621704),(1830,927828388281180175),(1831,12987016787981637378080),(1832,3579082725449796026397),(1833,57732886324111888633397384),(1834,716156463526002742),(1835,4612208486565456117789),(1836,1121529913650045097),(1837,5111783787710920992411529619677402),(1838,38884340952089902412651269946035716154),(1839,981899631557959818),(1840,623995230935757856272465739900),(1841,132507124932784),(1842,309519165923789313519502458912),(1843,9150666055327558205606),(1844,7010483411371720556683),(1845,8966180598540001484974),(1846,8265069165717538734161),(1847,76171182144862937689718954),(1848,39549157734462502847207220093920559238),(1849,1116991675178483832),(1850,12765628834200420999194),(1851,13355924648408021327914),(1852,8043492070650799120522),(1853,4612208486017445126173),(1854,1139543211641249949),(1855,124806650757288),(1856,1026919682631073959),(1857,8929151952371149840465),(1858,9150566931049000927325),(1859,134156727894235),(1860,16309248135),(1861,123615100178952994481725446),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,1058466323049701515),(1865,8892186423675881398414),(1866,129758144315562),(1867,13577853039091116277777),(1868,136903225057464),(1869,1058470170803429546),(1870,8855148803289835233310),(1871,5829869268256850755614),(1872,1026944420635943057),(1873,86869069873182),(1874,1121530459714814104),(1875,810742502202212376),(1876,1053941280395296874),(1877,1026919682631098536),(1878,927840490828922958),(1879,981870484633411611),(1880,86446239585456102966550542),(1881,1121528813534429352),(1882,5030631830707351128241004251414554),(1883,1139547611231748280),(1884,8265123242997524987979),(1885,264946977058585753522872246294),(1886,8929151952371149299727),(1887,1053944571010342955),(1888,76171514199768713148514478),(1889,711654509138894875),(1890,1008919576832491553),(1891,123708548317329),(1892,12987052816778924785689),(1893,133605361328329),(1894,279803768724178316658479456278),(1895,12322780866295170981919),(1896,10551803352778528759833),(1897,115460734533766),(1898,1441184869798633497),(1899,94018513068170),(1900,9187311814154826997899),(1901,23878388113937700028153887),(1902,41875225666782005104206695762565955729),(1903,2066247023032222793745),(1904,2040037),(1905,1080965627274182828),(1906,102266662445195),(1907,9187406391946964574286),(1908,123709018071193),(1909,8744693534779314937998),(1910,5801308950768048777645503533146144),(1911,123315045737123898500644930),(1912,8781708649257690849419),(1913,106390084321065885076029457),(1914,21763284487978060213207046),(1915,855771350912082059),(1916,309519165923789313520307920956),(1917,123708950970513),(1918,1026944420837302417),(1919,63145348290970494991996903881989120026),(1920,9187573055923261546705),(1921,1026944424326987921),(1922,132506990485670),(1923,963141229284086599958348816394),(1924,1433759),(1925,309514329630138465305336471574),(1926,86744375574962615928217629),(1927,1292566082095407129),(1928,12765583798204147130397),(1929,11584825526706189361181),(1930,8412728728488221343889),(1931,29319808788892981934661649),(1932,1139547611231649980),(1933,10588701346726209126426),(1934,136905372827729),(1935,1139544311153205436),(1936,16711753912),(1937,13578425000094364835885),(1938,9335137998015148032176),(1939,1085491220019667089),(1940,1139536065151434912),(1941,126039482375448200147853343),(1943,7018307999974621793804271076630587),(1944,86441553765684210439553055),(1945,123709823328401),(1946,8892357587952934846621),(1947,1360130521329647633),(1948,9298276025712023183453),(1950,14508844000472858901004305),(1951,14020088509750865256508),(1952,927827293534535741),(1953,1121529913650340019),(1954,136904834940982),(1955,136905372442797),(1956,136901547172019),(1957,1121527162387898534),(1958,136905573728425),(1960,252227419736555537),(1961,136355683434520),(1962,139104932503705),(1963,76473450448206100000374941),(1964,9335061411529963667552),(1965,130868249331330338997280782),(1966,34156139369238346242318368),(1967,8892357563211104788625),(1968,2914855805465093472273),(1969,136349105987600),(1970,11807033179050565034016),(1971,8781713157805120503947),(1972,13614206086488030568480),(1973,34156139337732942140399648),(1974,104576695564622343550132250),(1975,9298140877039728304144),(1976,34155991763780352463986720),(1977,11843057419692470886414),(1978,1135039057962598461),(1979,8855419025868774957083),(1980,34155733486838174024327200),(1981,136349105971216),(1982,16644784218),(1983,16913465468),(1984,264946977058585738679398146062),(1985,16644276252),(1986,1585388571379499040),(1987,16712081592),(1988,309517351944682983435171766286),(1989,118479157797546218477649944),(1990,8043708243427744768027),(1991,16644177936),(1992,76472675437228434505547921),(1993,96723363809133159824875552),(1994,2535548817784198423396314847182882),(1995,1103507265045233832),(1996,1135043456009175101),(1997,8707655931444491026493),(1998,837719562094108699),(1999,5132066196407730697145918160437421),(2000,66498483964537087903039633),(2001,139104932765880),(2002,66196547657538609962229900),(2003,76472675473257231524511897),(2004,9150639005139001606187),(2005,794774432212046788024519090190),(2006,16926990832651539281338382),(2007,23878314295435657035898894),(2009,8264983604474263158880),(2010,62870046285209169762017416),(2011,9335174025712655638685),(2013,15771877406),(2014,136905506594969),(2015,6973711525362110013470),(2016,8855491110951476633678),(2017,11843318655411913613344),(2020,7859141725703172726920),(2021,136905573605529),(2022,1080962878159519856),(2023,927827291655487521),(2024,9298212975316300472413),(2025,5111711970866114490478215791067284),(2026,71939757263730053467406506),(2027,71637008782007447731953696),(2028,1945623766286172220),(2029,616566986052623280678301663376),(2030,1139547611097333965),(2031,104576031436796394391986205),(2032,1026919682966642856),(2033,1049464069583937707),(2034,1089996466230231208),(2035,32342344752912628957028366),(2036,32342344752912630030786589),(2037,3579078221848289452046),(2038,12322861933837510909966),(2039,7600896314764337471503),(2040,74962256325243357222994054),(2041,8855491099955487432747),(2042,41875550106091177529371455989481717774),(2043,10551974491763392094230),(2044,136351924568119),(2045,16644522042),(2046,1062978719843737770),(2047,1080947480969617441),(2048,86871619936289),(2049,16644964464),(2050,981883686357368922),(2051,66800715464475091397607563),(2052,9150422813660022513722),(2053,9298140900131283918875),(2054,9298275991627162722397),(2055,9298086840441269624910),(2056,5801393130689613225708247631265823),(2057,9298240005716868702286),(2058,940910601039015841510602686524),(2059,264946977058585738679398121486),(2060,465519862336850895076083253388),(2061,626472924476817994559859818664),(2063,708167595791243854139286085654),(2064,8929151952371149709393),(2065,9298212957725321977899),(2066,134706416533711),(2067,8781708649256550097035),(2068,5801308950768048777592174132060182),(2069,1646615),(2070,76171219038350531997565097),(2071,7600743167640612773912),(2072,8043618171433854951451),(2074,69291121041790809157195973726378098714),(2075,76171182140358783877128334),(2076,435805674616520401644369838214),(2077,9150512881256066572303),(2078,8634085101539662078048),(2079,594281947880267333963476230187),(2080,554654567443053818895821488224),(2081,9298140883638609731611),(2082,8043618171438351753274),(2083,1094496219781808306),(2084,8855148809893817745441),(2085,1026944424326987926),(2086,9298276039463033086162),(2087,7010550965365862744209),(2088,100949475383920686996774982),(2089,846779545021571229),(2090,1139513520800653469),(2091,842258351797813276),(2092,6899798441129537486876),(2093,1950160351060680736),(2094,1058460275534078091),(2095,4464621021529240887328),(2096,106389641527147222668673053),(2097,111232981865750740873904160),(2098,139104530112690),(2099,56825306493165181198278796),(2100,86871888371745),(2102,1139531116342124698),(2103,5829828728713110102049),(2104,6899793937529641377825),(2105,62871558931738411075223692),(2106,9150427321111833264248),(2107,1085481323207377038),(2108,747786511497275891038583717902),(2110,74962367019223544285446278),(2111,5132029043093134472916767893176454),(2113,72846562308897770688823494),(2115,856725236946700783730016108570),(2116,6899798441129268748321),(2117,1085496716705276043),(2118,5756041752418271895585),(2120,125904685375521),(2121,71032804604059206840533146),(2122,7010605019008228081803),(2123,8781587041621317828747),(2124,8634067138824709456011),(2125,7859263322892843270280),(2126,623997044361407779714067169424),(2127,132507124932816),(2128,990912328303599755),(2129,13892665478),(2131,8117553796213143863435),(2132,76473524262212790373720271),(2133,129206509330607),(2134,85772108693537),(2135,73148166497929630410072214),(2136,85771570913305),(2137,7637672709877644050571),(2138,74962256325243355343700102),(2139,37783101309053563100700689),(2140,5387097863744825597977),(2141,1094500068475175116),(2142,9187523452546557902880),(2143,13577884615420161097782),(2144,940910601039015830519781490746),(2145,788217906391629963),(2146,123709823377561),(2147,1121528813534748824),(2148,1139547611231649944),(2149,8855279415932480438384),(2150,1026944423521681565),(2151,73148092476746912555384946),(2152,34155991687198815753076761),(2153,202863922315312),(2154,1414215499172503602),(2156,8301890619913507315851),(2158,623994322211665750064930095136),(2159,64078972100324597892792456),(2160,16644874295),(2161,856730678146176996341057290266),(2162,1053963823470985419),(2164,85771570913311),(2165,16644915306),(2168,309519165923708238828524412942),(2169,76170591772482038329360528),(2170,337594338527394347242294023927839152537647),(2171,4612167936026800947247),(2173,1585355586030764112),(2175,1008919575892967457),(2179,343044507442818028933417387256920194793531),(2180,39881586512057762335782971745420148795),(2181,981871586695659553),(2182,1053965468711075873),(2183,15237492540627860709402),(2184,1715940181464776736),(2187,702645106968354844),(2189,309517351981630540618521722909),(2190,24181431311148993462222865),(2191,98416962232458),(2192,41875550224941885589340250844732801055),(2193,76171514208777561670688989),(2196,76171292811808883946930332),(2197,15973343391),(2198,16174669983),(2199,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc2f9867719d5 0x182421c86a30363 0x168c0878d2b1912 0x3b840d7859f03ef) (w 0x124c41741af8e5e 0x17f431b86ff12d2 0x1bcc37b8bf70d6a 0x99e18d840b071e)) (q (w 0xc6c5d1838f17ed 0x1ab2167cfc1129a 0x4e44fd85450bce 0x1bbc1c78cdf1ffe) (w 0x20a437f86b50de6 0x25ac4c38bdd0f26 0xeb478480070ca6 0x1bfc2688c4e86c3))) (q (q (w 0x2f7452b8aa512d2 0x99c3c987950f32 0x3c2400383610636 0xf5c7848007059e) (w 0xecc16583b084cf 0x1f8c3ed872d206a 0xb2e70d8a091c36 0x16f4167c4cf0f81)) (q (w 0x1e6c5168a110ab2 0x9fc35d43618f26 0xd8466f8ce706d2 0x18f4233850b0a56) (w 0xd8638086ff0c76 0xb3e29284cb059d 0x28b450885590b7a 0x142c1b088291062)))) (q (q (q (w 0x3cc1d8436188ce 0x1d444d783610e5a 0x5f479582090fa6 0x236c4bb88b31e5e) (w 0xb2a1b0cef90d32 0x22c40be82090e56 0xb2e34c88d7130e 0x1864063842f19e9)) (q (w 0x29dc3fa8aa51bf6 0x18dc2688829105e 0xb2a249c467161e 0x99c884910706c2) (w 0x15bc0d7834507ae 0x1cbc36d82530d32 0x99e08389fa835f 0xb2e5878a371c65))) (q (q (w 0xd8637785e70d55 0x142e101812b1d99 0x21aa31dce0d1165 0x8c4454890b1da2) (w 0xca400388491e12 0x1aee0fa8ce70636 0x14d4395c3610a7d 0x1d6435d474d8a5e)) (q (w 0x381429388331362 0x25742b7888b2252 0x1cbc129874d03ee 0x233a0fbc1af12b2) (w 0x1cfc200813903d2 0x386c8858d810ca6 0xca450880071092 0x256c38d88310636))))) (q (q (q (q (w 0x25541a284d10a4e 0x250c2b781f70b5e 0x6bc1eb825312ba 0x7a658f8bb2835f) (w 0x10340fbc1f51c09 0x246c7bf83830e9a 0x1f4c4d8872d0762 0x44a48218a8f21c6)) (q (w 0x31d235dc1af0ade 0x1cbe37b8ceb0cee 0x3dfc08786090d46 0x168c6958c890872) (w 0x6bc4c286bb0b3e 0x8245df8bca8d77 0x10441ca891a8eb7 0x215c3f183291362))) (q (q (w 0x87c11090fb10f6 0x119c3ad88b903ea 0x25c44a984d1131a 0x4e443d480392c6) (w 0x386c04f821b03d6 0x200c62d87d90bba 0x194c39f8a390306 0x2634233875b1172)) (q (w 0x16bc4b8834509a2 0x258c4a9856f0d76 0x6be12981af1326 0x25aa129c1fb222d) (w 0x3c2400345dda07a 0x200e161862e8d77 0x2bfa417c6732255 0x13444ae48d78c6e)))) (q (q (q (w 0x119c5b449859286 0xe7415289ce946f 0x21a44a583d5041a 0x273e4a88f8d1112) (w 0x427c2a284391481 0x172c54d866903c6 0x2e8e1ea8f6095d7 0x167459b8aeb035d)) (q (w 0x6bc1d685a5148a 0x2ece4e786ba95d7 0x2c347be90f521d5 0x3c242848007177f) (w 0x2f2e1148bb31912 0x14245d98bbf0d75 0x172c70884550a7e 0x2ece1d68a451796))) (q (q (w 0x2f2e774845518f9 0x16842b78aeb1766 0x16945228a410b3a 0xa2575c1af075a) (w 0x2ece54d86690872 0x29042ce856f1b96 0x6bc1d685a5148a 0x1f344534bdd95d6)) (q (w 0x3aec5104bf79286 0x2fdc627cf7d21d6 0x10e42848545024a 0x3b1c1204c619912) (w 0x172a120cc6103ea 0x211a676c4f70462 0x1c3267ac8a7040a 0x1b404482ef05d6)))))) (q (q (q (q (q (w 0x332c18183050d46 0x19dc52987a10be6 0x1c4fb845508b6 0x14fc2848cf5177e) (w 0x31840fa85cb08aa 0x6945ee824119da 0x1684872856f15d6 0x16945228a410b3a)) (q (w 0x2792120c1af075a 0x2f6478842eb8876 0x318c1d985090f16 0x252c4e783d5054a) (w 0x25144a18f8d1112 0x3e0c2eb90ea8be7 0x3e0a2ebca2d1efa 0x175c3c987658eca))) (q (q (w 0x29bc10a8f82939f 0x208c18989cf13cb 0x132476449cf8ade 0x1a5444b8859111a) (w 0x1044206831307aa 0x318c2f389e506ce 0x16b4297889d0a7e 0x175c3c987d9139e)) (q (w 0x1c2f9856f0cd2 0xc4c73145f3a25a 0x31c44d8842d0822 0x1fe42ac85cf0fa6) (w 0x19a487582a508ce 0x32fa4e7cf7d06ce 0x9862ef82610bc2 0x31f427c8b11139d)))) (q (q (q (w 0x98463284391766 0x19a46448509149a 0x16a489680070ade 0x6bc12085f30b4e) (w 0x43ac1698a6e8bbf 0x28c22f0d0031f06 0xa942f9c17307aa 0x273e4b4888d1d72)) (q (w 0x2932522d05f1831 0xc6c35d4aeb8bc2 0x25544ae84d11ca2 0x27945268aeb1116) (w 0x2efe2ef82410ade 0x29bc233841f1c35 0x15bc20fd00321d6 0x125436a887897bb))) (q (q (w 0x268421785450272 0x1f3c3ec87bb0b72 0x119c10d855918b6 0x400c8758a6f09a2) (w 0x3224284856f17ba 0x3df452685a90b4e 0x6bc5df85df0482 0x3d8c54285ac8b73)) (q (w 0x1d94206852f0626 0xf5409287930a86 0x3e0c62785d71492 0x3b0c54d856f1442) (w 0x29bc8348a4d14de 0x16e412081af1efa 0x22340fd88aa8baf 0x3df457585dfa0d2))))) (q (q (q (q (w 0x175e2dc82410bae 0x19a45d9909f18c9 0x35bc08386b28ecb 0x13243ad4aeb8a86) (w 0x2884875876508ce 0x175c5268a6f0ade 0x2efe0d782410b72 0x13e663284f90ec9)) (q (w 0x31923b2cbbf1ef9 0x15bc4a48bf72056 0x169c6448509083e 0x2efe2b781af0b52) (w 0x29bc5eec2091441 0x16e41208bbf1833 0x9067be87650bae 0x57a2dcc335102d))) (q (q (w 0x10b22ebc119026a 0x320441787659b0a 0x174c39f85e3094e 0x1f325dfcc290cde) (w 0x10e42848545024a 0x6ba627c01d1912 0x10b262dc241177e 0x178c2538c81189e)) (q (w 0x6bc2b78c290ba6 0x16b2627c24118b6 0x30a42e984a71902 0x313e6278f7c98b7) (w 0x290422d84550b6d 0x30a462d85e30b96 0x313c0fa8241035e 0x31842d28a6e98c3)))) (q (q (q (w 0x8544454cf5835e 0x31942f18c289b0b 0x207c0228e4a9b97 0x40042db828d1bba) (w 0x194438186ad0fda 0x174c5df84390bf6 0x16d40fa8c290cde 0x33d46308dcb084a)) (q (w 0x9060d78241189e 0x1e4c78485df0819 0x5cc1ea80071802 0x1af44aa888d139e) (w 0x2efe3048a40939f 0x313e35e86ef1dc2 0x15141bb81390749 0x29c483285e71b26))) (q (q (w 0xa5c3778a6713f6 0x22ca630c6530d7a 0x1f3443e88b105a6 0x22a47578ca499eb) (w 0x2fdc0738de319ea 0x1514092815502a6 0xe944fd8a710bce 0x12a41bb83f705ca)) (q (w 0x14bc2d68d930942 0x180c39585090a3e 0x299c1c789cf052e 0x31842b786bd0dde) (w 0xeb40d78241189e 0x313c1d68c610bbe 0x3b847db81af0482 0x6bc12086bd0dde))))))) (q (q (q (q (q (q (w 0x5560d7824102e2 0x6be4ef87291b7d 0x32642a280331afd 0x90633785d30872) (w 0x3e0c5268fe91441 0x10424e7ca6f21d6 0x5cc60049fb86ce 0x1e4c88790ea97ef)) (q (w 0x3e0c510840f02de 0x208c1898c01949a 0x3fec2b78d2f0cd2 0x16bc2d98e0503ea) (w 0x2dbc45b4c6182aa 0x28b44a888971316 0x104468587930daa 0x208c189856f06ce))) (q (q (w 0x3fec6308d2f0cd2 0x38140fa85b302aa 0x1b547cc4c618b5e 0x30066008cf59a16) (w 0x15bc33488230626 0x38140fa8c61044e 0x1022630c5af0b66 0x1c48f8843012a)) (q (w 0x10260a0912d07fe 0x22417782e70d21 0xefc1de80c100da 0x10246318e5d07fa) (w 0x2a6c56784c909f6 0x35a4083842f0bce 0x1abc2a1853f0cd2 0x14bc29a889d1646)))) (q (q (q (w 0x15bc630842b084e 0x16bc8728e0b02aa 0x2f3c2e78a368113 0x305441485090fea) (w 0x221449583e52182 0xb9e48f89291262 0x3e0a177c3fd14a5 0x3dfc87590030ac2)) (q (w 0xd9c206879514ae 0x10260fa856f19ea 0x263445c8f0d2021 0x3812630c9531132) (w 0x10262d785b30812 0x84442f90d9106d 0x42c267ac3ff041a 0x21643eb90571686))) (q (q (w 0x33d61ff81d119ea 0x342e42d820d10f9 0x4fc0f880a52159 0x372e6c483ff19ea) (w 0x1022129c2531a15 0x3d044a944098112 0x3e0c1f28f7e9a17 0x232c1f282ca9bbb)) (q (w 0x432c82c8a390fce 0x7b458f8167032e 0x4e41ff8b4f186e 0x15bc6004e0d844e) (w 0x38341778441161a 0x16cc70582310ade 0x2240aa82e70812 0x43aa173c56f0b5e))))) (q (q (q (q (w 0x10265268f7f1d6a 0x2884204816f1f05 0xb9c70244099bba 0x7de2d781f70b5e) (w 0x24ac51b8ac50ac1 0x247c4948931110a 0x1c5c1ff840885cf 0x173c2f782e70ade)) (q (w 0x7dc297889d0a7e 0x44a40aa856f0112 0x7de0fd88988113 0x4132044c0891ef9) (w 0x3562173c53f0bde 0x30ac25c44098cda 0x2226accadf1803 0x229a6eec5af2246))) (q (q (w 0x22c2706c88918a2 0x3834233889118a2 0x355c4534c518ab2 0x44844514e0d9112) (w 0x39761778f09123e 0x210c75ac4d5216d 0x24a449888851256 0x342c5614eb9923e)) (q (w 0x119c26a911c9d77 0x395c7ba88911072 0x1b414e8ebb1586 0x1bdc3598e01071e) (w 0x17ac2f781e103b6 0x1cac29f85430d6a 0x1c5c586873f03ea 0x211c1ca841283b7)))) (q (q (q (w 0x252c4a688691212 0x3a5c37744139112 0x119c35a884f130e 0x295c55285590dfe) (w 0x1e4c3ca8799145a 0x2c34700c3e5081e 0xe5438f89de9d2f 0x220c449885908ce)) (q (w 0x104c2848e971122 0x76e1ff81f503b6 0x135404a8df50f25 0x21ec42b84671b32) (w 0x254c4c689931236 0x8a475c81f503b6 0x38320edce5d044e 0x104e7e08d0b1446))) (q (q (w 0x103c3958c0d0f29 0x1c7e70083e50a12 0x224c41c846721e1 0x36ac209871f1122) (w 0x26a2209cc61161a 0x229c4848d0b02de 0x245238fc88910d2 0x379c5b18875072a)) (q (w 0x1ad43954a2387ca 0x295c62886ff0a12 0x288c3c98795145a 0xe546d74a2387ca) (w 0x224c42c809d0256 0x1c7c511887d1106 0x76c209823118c2 0x5542b78e5d0882)))))) (q (q (q (q (q (w 0x7d46ee90e51c16 0x2243a685b30952 0x289c6f341db8b5e 0xf942b084410827) (w 0x222c4ad895d05de 0x15bc0ed89631242 0x37742d78e0b02aa 0x3ddc60b41db83ea)) (q (w 0x1bea220c9871166 0x76c70245619f82 0x44a42d780890e9a 0x76e33485c08113) (w 0x210c4918467072d 0x16ce48f8929000e 0x3df22e0d12d1a5e 0x17044ac871f9782))) (q (q (w 0x5542b7822121e6 0x170604481db03ea 0x1d361a882af103d 0x383a445c4d317a5) (w 0x9748164a239c8e 0x10247fd4a278cd2 0x28a66538a2897a7 0x396a5e9c15517a5)) (q (w 0x76c5e98c0d9dc2 0x357c3494bd38112 0x328260bccfd1046 0x1b44f78c518276) (w 0x2dc43038c170796 0x8e406085b3213e 0x43940aa856f21e6 0x6cc0de81f50cd2)))) (q (q (q (w 0x170404481db0376 0x34c40948d288377 0x1d64208902903aa 0xf7c2dd87e31362) (w 0x24bc6479009073a 0x228c7f7892310ca 0xe764618925123a 0xbdc526809d006d)) (q (w 0x27ec5b887931376 0xde0fa831301b6 0x208c216852f208d 0xde1e5829d006e) (w 0x208c216852f1445 0x98401b83511ebe 0x1c0d981bd0cd2 0x6ec115839d0456))) (q (q (w 0x2ffc0fa81550ade 0x1c04481db181a 0x30347be8bd30b82 0x76c730808903b6) (w 0x102449340378112 0x167c2d18cb3085a 0x144047817e8377 0x28b425a85591c66)) (q (w 0x134c2de87d914ee 0x396c497405188ce 0x6ec49389050daa 0x20ea047c1550112) (w 0x22c4452889b00a2 0x76e23390ea82ff 0x29340bf8f8f1116 0x1d341e3435194de))))) (q (q (q (q (w 0xd421cec3fd0792 0x6ec89681ad0ade 0x2f022e0c1550112 0x43cc2e0874da13e) (w 0x55404481bb0cd2 0x222e1398d368b83 0x6340c482471859 0x147c3574bd387fa)) (q (w 0x353c62183bb048e 0x259a60bc3fd04de 0x305c4748e73191e 0xfa41e7856f0baa) (w 0xff45e98a2907da 0xfb43318e1511d3 0xcd44458bd31452 0x5540dd86690b82))) (q (q (w 0x1706044808f07fa 0x305c6e6909112cd 0xfb43318e150baa 0x222c5e98a2907d2) (w 0x44b42e087ed066a 0x6ec334808f07fa 0x1c7a047c1550112 0x1dba2e0c95921e6)) (q (w 0x2f4c4748a29079e 0x442c2e083351116 0x24844aa83fd225a 0x15bc0dd808f12c6) (w 0x23e334808902aa 0x16cc0ddccb31a55 0x10b22d9c56f124e 0x167c2d18cb304c2)))) (q (q (q (w 0x34bc1a845c18cd2 0x1704879874d035a 0x2240aa856f0b66 0x3fea2d9c08f0cd2) (w 0x6ec606866382aa 0x1c7e0448155124e 0x10c23a6c9ef1049 0x349409484cf0ec6)) (q (w 0x27ec56f84b50972 0x1f644d8875914ee 0x218c2a785bb0fc6 0x23a648788bf013a) (w 0x46c2a1852f1db9 0xce454a8d35024a 0x92a5e9c313066e 0x227454f81c500e6))) (q (q (w 0x208c2168b230a6e 0x1b545ff86e717a6 0x12e40928c548a6f 0x14243ac8a7715be) (w 0x16ec6a187e30fb2 0xf3c1ef88e90a6e 0x59c2338c8f0daa 0x1c04e90eb202e)) (q (w 0xb3c2dd45378ade 0x1eec3ec8559096a 0x1d443aa89a514f6 0x15142848194859f) (w 0x2b7c09281958a86 0x14dc4bf82cf11d3 0x43ac233901702ee 0x1a645268a21013a)))))))) (q (q (q (q (q (q (q (w 0x1c537866904c2 0x170401b85b31a5e 0x15bc044808f0e3e 0x2242e08c0d1efe) (w 0x30347be4037811e 0x22401b89590376 0x6ee2e08a6e806f 0x3fec0dd8d2f17b9)) (q (w 0x224047803702aa 0x22404785c1181a 0x6141ff8aba806f 0x1bec2ff8242811f) (w 0x2a9457c8829146e 0x15641f187cf145a 0x6ee31b8467182a 0x201c414867d018d))) (q (q (w 0x18dc3fd87f51422 0x388451b424389a2 0x14246c789230486 0x24c4495892f0376) (w 0x90e2b7891f1252 0x14de3e78af9146d 0x43ac23385592006 0x15bc2e78a4d1efe)) (q (w 0x6ec4c045b38a12 0x363a0ddc97512f2 0x272c4fd45b38b66 0x2c346d5829d05ee) (w 0x88c116822f0792 0x17060fa81bd0366 0x36ac14e81db143d 0x1dca0edcd5d0792)))) (q (q (q (w 0x1b40b2808b06ce 0xf3c0e181c10776 0x9d412f8dcf03b6 0x9ac6ad8033031a) (w 0x117458685f719d6 0x172c2648e1108b6 0xbbc0038a4d0b82 0x10e42a285b30b3e)) (q (w 0xcc64c41db9a56 0x1c540ed43bb9afe 0x34ac21c85450776 0x3dfc0dd85b305de) (w 0x2f3c284856f149a 0x92a0ddc59f0b66 0x1fb41a841db8312 0xeee177824286a3))) (q (q (w 0xd4412e82dd16f5 0x6140d986271dae 0x15bc1e383c5031a 0xa441a845b3835a) (w 0x6f41e68bf503de 0x12a42d981b907da 0x1aa42a285ab0942 0x1c5c17385ef0a5e)) (q (w 0x2ffc1dd81ad0ade 0xdc87282430376 0x3eca173c1550112 0x2f7420f4351a0e2) (w 0xffc1ddca4d14de 0x90c0dd856f05ce 0x554044803721ca 0x16ce6d58ad685cf))))) (q (q (q (q (w 0x2c4410d8ef710bd 0x1cfc5268a6f083e 0x13444c345c1811e 0xeec1ff85c08bff) (w 0xb9c44e8bcf0a3e 0x5542b782430376 0x6ee01b90e50112 0x34ac30484390e5d)) (q (w 0x43c6448ee10d46 0x2c62087c59f0b46 0x28444038e1b080e 0x90e26887fb0fea) (w 0x2c6402a910f100d 0x1fac3b88cd90556 0x90c5b4861d04d2 0x18dc26883e307be))) (q (q (w 0x24ac49184670926 0x247c49489251262 0xb9e33b82f31186 0x25ac51b8ac5161d) (w 0x5921ddc97112d2 0xb9a203c3a30086 0x15bc34c810f05de 0x252c7e0861a85cf)) (q (w 0x9bc7a5459f92a6 0x2eb44f745c18cee 0x9cc2fd461b8d66 0xf1230ec6770886) (w 0x189e4f78189048e 0x19f61fe8ca71452 0xb9a38fc6771c85 0x2240dd803702aa)))) (q (q (q (w 0x1344121871a85cf 0x248c0038a370636 0x247c49489311256 0x62416383ca8487) (w 0x39fc5ce8e0f001e 0x4d45b281c48e5f 0x9741d2815302a2 0x1a942d584a90e5e)) (q (w 0xffc39586f70a6a 0x14fc2f785e70e2e 0x90c4158543175a 0x22408782e70b9e) (w 0x6ec2b78155006e 0x86c6468d988e5f 0x25144a6890910d2 0x76e0c681da8ee7))) (q (q (w 0x12e425b84670bfd 0x39fc76c85448bff 0x1bbc14b86f30bce 0xf1c1e583ff056a) (w 0xdb24bac1db0496 0x36642a6879514ae 0x242443487731d8a 0x24cc4a98fc1129a)) (q (w 0x22aa3b9c945128e 0x36ac3ac81d502fe 0x156c06f87d30fda 0x6b42b781670366) (w 0x1bcc13183a48367 0x6cc1e582c7052e 0x2c7c09d80270ee6 0x1b6c2b7873f1942)))))) (q (q (q (q (q (w 0x25c24bcc0070012 0x25e44ba45dd8bba 0x16ac24584a10952 0x147c29786a90d46) (w 0x90c34c872f0a12 0x6ec08782e70b9e 0x15bc0aa80370112 0x7b477b845e8e5f)) (q (w 0x379c762821b07fe 0x20cc38d89b11bc6 0x253447890150636 0x25d64a289531296) (w 0x17fc3df89b10815 0x14fc37a842f071e 0xf3458686a90d4a 0x92c0458bf51dee))) (q (q (w 0xeec1ff865303de 0x2092352c0070b9e 0x25e67078a23001e 0x2c346d58a9502fd) (w 0x150c250812501ce 0xe3c77182950b56 0xa5c37b85350d46 0x173c1dd81552002)) (q (w 0x1a945ce80070ade 0x90c4ba860b035a 0xf3c2b785cf02aa 0x39fc0de81c30372) (w 0x90c39783ed07d2 0xdc044810f0b9e 0xb9c0dd856f02aa 0x20943548bac82ff)))) (q (q (q (w 0x110c13885f90e2a 0x39fc305817f0012 0x1cbc0dc83e907da 0x5542b785cf0486) (w 0x2240dd810f006e 0x345458c417f85ce 0x1c233831b09a2 0x24a4498892b1246)) (q (w 0x28546cc41ad923e 0x88443481f51bc6 0x25340c2808f1aba 0x6340c488ca8387) (w 0xeee35a85608487 0x1fd430586f51052 0xad42cf8eab1dce 0x351c1e488cb053a))) (q (q (w 0x295c1dd456192a6 0x36fc1c788090de6 0x3f0466485fd035e 0x2c3a0d7c8f1129a) (w 0x9dc5cd43bb8826 0x9a415a87eb1d56 0x351c1e485611196 0x23244a386990486)) (q (w 0x6bc1dd8c5112a6 0x24240e187731d8a 0x25146a686db0d32 0x23c44a6894b12a6) (w 0x6e40de8974835f 0x43c2b781af079e 0x119c736911c835f 0x70e4b4896b1096))))) (q (q (q (q (w 0x104417a838f0535 0x43ec3f189b114a2 0x3aac30581c31bc6 0x1244f7829d056a) (w 0xf240fa833f161a 0x23c6ae8221078e 0x126003818507fe 0xad40e1822b0521)) (q (w 0x234c0a0829d00c6 0xc6c7d98d470792 0x12e20e1c00712d6 0x17f4217867f0f6e) (w 0x70c38a8cc91afe 0x119c18d809d032a 0x25a44b588ab0bba 0x63431341c3800e))) (q (q (w 0xcfe3538b2c8537 0x3aac5ce84139c1e 0xf1c1e489ef056a 0x3534214829b1a8e) (w 0xd447b887c48537 0xf2a1a8c18d0312 0x186c4f7851f048e 0x167e1c284108ac3)) (q (w 0x1f2a30dc7d5122a 0x201c17c861b0412 0x1efc53b89b114a2 0x1b4189808b0bfe) (w 0x158400882b505e2 0x2f1c2fe842f06a2 0xa6c38a8cc91afe 0x129c25080490386)))) (q (q (q (w 0x6b40d78d4d0952 0x10a4245856f021e 0xcfc1e34049800e 0x9c2fd81b30e2a) (w 0x2c7c6ad85090276 0x110c39f8bad1942 0x128400380490012 0x43c0d681af0952)) (q (w 0x126214848b0ade 0x25a44b586e90775 0x2c4450b41b392e2 0x3bdc58681b31bc6) (w 0x7bc5fa83cd13de 0x6ce00383ff011e 0x14243f6840712f1 0x25ac4b38c150776))) (q (q (w 0x70e003897112d2 0x21444278ef910ad 0xa740318f610522 0x104c20380c08537) (w 0x30600783cd00da 0x18c14887ed0535 0x70c3a680110182 0x217a060c0071a9a)) (q (w 0x34d437681610a16 0x3efc0088fcd0026 0x1acc356853d12ce 0x33241db8d7f178e) (w 0x1c0d980c10e2a 0x3061f683cf1a9a 0x346ad860b0bed 0x6f406080090886))))))) (q (q (q (q (q (q (w 0x1240dc81c107da 0x12842458429035e 0x43c0d68d4d0952 0x4ac56f40498ade) (w 0x245445988750183 0x227402485aa835b 0x43c5ff82e702fe 0x439404481550376)) (q (w 0x442c7b44049806e 0xe742fe81851726 0x110c13985c10bf2 0x5fe33b89590cfa) (w 0x1fd418485cf1869 0x20a4189826f0e3e 0xfb4570871b200a 0xff40bf83cf07d2))) (q (q (w 0x13444ad86370cee 0x23c6c0417f92ba 0x5fc4798f6b2216 0x18dc7be810f12aa) (w 0x258c490895b12ba 0x5542b780491286 0x91a01bc0370112 0xffc38b40498576)) (q (w 0xff46dc803682ff 0x90469541af8cc6 0x6bc01b86671682 0x309a0d9c0890b46) (w 0x19bc2e982610482 0xd140d981af006e 0x43c04441af806e 0xe547bc4089835e)))) (q (q (q (w 0x2241a2410f8436 0xa5c7524037806e 0x22629785351056 0x6be7bc8b2b0fa9) (w 0xdc4828c4f1ff1 0x1f7c49541b382aa 0x3f7c51687d91c36 0x3de40038f091146)) (q (w 0x299c3ef838f1256 0x24842b78885042a 0x31920dcc6bd1246 0x3fec35e81b91a22) (w 0x6cc48f8927006e 0x198a0aac1551252 0x55601b815502e2 0x9845208b371765))) (q (q (w 0x554204859d0cd2 0x33d44fd41b3806e 0x2a520dccbcb0e7e 0x2740fd81bb9db6) (w 0x1f4c4d881b9116e 0x2644233831b0ab2 0x1b544b088971316 0x1514284851f024a)) (q (w 0x438452084391912 0x29342ce85a10ade 0x55417780070366 0x7ec56f41c1806e) (w 0x26c43ac81b91142 0x147c09285590fa6 0x10e464485450a12 0x24542338a410636))))) (q (q (q (q (w 0x242c48888831226 0x15bc17780070382 0xdc2ce85a102aa 0x172a0d9c1b3149a) (w 0x70627b81b98452 0x70e04983291529 0x208c4f790650b59 0x3a4c19a888b0576)) (q (w 0x2f541fe808b10aa 0x288423389011fce 0x43ac4e78f830daa 0x34bc334856f14de) (w 0x29340d98155006e 0x279420f429b9efa 0x6cc2b78a4d1efa 0x27bc832429b8536))) (q (q (w 0xc3444585ad0576 0x23ac19a83fd1046 0x2f54045809d1082 0x19a469788a11fce) (w 0x119c48688830ade 0xbbc47542e79216 0x26c455290630636 0x134470d87e30fba)) (q (w 0x244c10a82e7122a 0x242448c8883121a 0x55401b856f0536 0x90421641b38366) (w 0x32042d085e305de 0xdc2e98c5b1852 0xff46dc429b82aa 0x6ce14d81b285cf)))) (q (q (q (w 0xa6e43e82111075 0xbc61ff81391715 0x25aa184cfcf1289 0x21e219fc893042a) (w 0xb3c13a89f905d6 0x21540bb88170672 0x119c04e8397202e 0x25fc4b0898b116e)) (q (w 0x18142fc8a6f0daa 0x10e434c86691a5e 0x15bc1778007149a 0x1c343538c88859f) (w 0xffc1e483c70cc2 0x3de21a2c3f1030a 0x264445b831b1db6 0xb3c1a28a6d0daa))) (q (q (w 0x169c2d4856f149a 0xfc45308c650b4a 0xbbc00380370366 0x298427c42cf82aa) (w 0x1c1cb884107e2 0x15bc2d2890d05de 0x134482f8a7886a3 0xd441a289151142)) (q (w 0x2464486891308ce 0x1c167890b1212 0x16942d385a905de 0xb3e01b81b302aa) (w 0x319416782e70481 0x6cc0aa83f114c2 0x82445b4241806e 0x82445042cf92de)))))) (q (q (q (q (q (w 0x414c60c42e7921a 0x5541f8824103ea 0x6ce01b81b30b4a 0x552120ce311161) (w 0x1af414b434585de 0x3ab40878ea686a3 0xfac7ac8d351f9a 0x12843c2835107de)) (q (w 0x2246c985ad0e12 0x313c35e81550ade 0xd1400380370366 0xd1673f901a8113) (w 0x1cac2978d9307de 0x3b8453382970742 0x1af40aa8c4f0112 0x712044c0370366))) (q (q (w 0x2b246324407831a 0x6cc04483f114c2 0x379a01bc03702aa 0x43a414d4089934e) (w 0x6ce857854282ab 0xa6e36a86d71329 0x102614d8ccf122d 0x34aa209c4fb10a5)) (q (w 0x3e04442441f995e 0x10a6490891f1252 0x12a6277868717c5 0x428a27cc09303ad) (w 0x1a285cb1b0146 0x3134189831b0616 0x18a42fe8603131e 0x8041ca84c90ba2)))) (q (q (q (w 0x21dc26285fb0bf2 0x4ec01680331c52 0x19d414d8ce3027e 0x15d44cb4561887a) (w 0x13ac6088b5912da 0xca44008853125a 0x16764c7897d0626 0x31342d1c38f0de5)) (q (w 0x151409284630b3a 0x17445c385fd1afe 0x25f43e88a8312be 0x40943ef898f1962) (w 0x11f454e84c90536 0x31bc21385612146 0x22522cec675087a 0x16740fa81fb038e))) (q (q (w 0x1584851805f00d2 0x14cc658897d1506 0x16763e8843d18de 0x21dc0fa831321a1) (w 0x100409c8a63061a 0x2a74264859d116a 0x409421387df131e 0x1ac2a2829b18de)) (q (w 0x10f46bf806900ca 0x17445c385fd0cea 0x11ec2b090a308fa 0x3d422b0c5612146) (w 0x40942a281250b46 0x28c47f8e2910a6 0x10f433a8d390162 0x167614d85611636))))) (q (q (q (q (w 0x280a2d1cb1f2145 0x1e8418e820704d6 0x69c849898f12da 0x38a428885d12106) (w 0x167442988ff1b22 0x142c69c80b100c2 0x151458f85a3024a 0x28fc58d808b0fa2)) (q (w 0x25f433a843d0ac2 0xc6c7d589de8a17 0x25b410481ba8ac3 0x38a4216809d167a) (w 0x14fc09281390a62 0x1bdc30485eb0a8a 0xc6c285894f0de6 0x19a44c7867711fe))) (q (q (w 0x22520ddc97d0536 0x7ec4b688531d42 0x15842cec209040a 0x263c285894f013a) (w 0x25f433b88ff0cd2 0x1eb20ddc1bb071e 0x1f840f6810d0e7e 0x6ec45a813918c6)) (q (w 0x416c3df41bb8e2a 0x10bc2f584b70dee 0x8942a28e831d7a 0xa6c285894f0272) (w 0x19dc47f8669131e 0x15822d4c1bb03ea 0x158604e831b1db6 0x6ec0fa85a91c52)))) (q (q (q (w 0x19a433b898f11fe 0x25b20ddc50b129e 0x16a626484d10b96 0x3c1a2fbc3e50dfd) (w 0x75c390816b02d2 0x5a61c3839103a6 0x2b320b5c1bb0e2d 0x2dd42fdc38b070e)) (q (w 0x2254548816d1e36 0x1d6427c45ff925a 0x36b46268813070e 0x8ac4298e830652) (w 0x10041fe8e290bfe 0x1bdc4c785fd02d6 0xa6c285894f1f0e 0x337c4cb416b83ea))) (q (q (w 0x10b43df80831362 0x10bc21c8511096e 0x279c4af85450a86 0x20e285894f12fa) (w 0xff41f682af0791 0x22f40b38083125a 0x20e285894f0126 0x111c24785290aa1)) (q (w 0x12dc25a89bd0b7a 0x1d544d287bb0fb2 0x408471480930106 0x8ac10f896d10a6) (w 0x1b5449e897b045a 0x7d40a1850b129e 0x181670d898e8107 0x22d230dc2ef0bfd))))))))) (q (q (q (q (q (q (q (q (w 0x3f94041861b2256 0xe3c1d0815302ae 0x7d40dd897d02d6 0x1efa041c29b173a) (w 0x134c18c84b71eb6 0x214c75e896d085e 0x4e411282270a8a 0x55e0fa850b129e)) (q (w 0x3eb20b5cf730821 0x3f943268e150626 0x3acc1bd838f0ba2 0x15844c787df1f0e) (w 0x23fc0ab8e29013a 0x253c4be8b9d0106 0x20e0fa829b0a16 0x5a20abcc2b096d))) (q (q (w 0x5a61c98587144a 0x1eec3ec87310035 0x1d544d283e30e72 0x24c19484f9140e) (w 0xf9404788948037 0x189e673840f125a 0x15fc314c44f00a5 0x16f42df8ef30c7e)) (q (w 0x28446d68b190d02 0x1e643cd8a77154a 0x25ec19486270f26 0x4e42a2842f127a) (w 0x1986285894f09a2 0x18fc2bf85750c51 0x1a0c34085bd0b7e 0x29dc5528a111632)))) (q (q (q (w 0x189c3c987990f36 0x1514217893d12f6 0x142c4a784d10272 0x18a6200904e8c4f) (w 0x214c313831b000e 0x412a313c1390cc2 0x1b3a330c5c70a5e 0x198e3ef8f8706f6)) (q (w 0x19844b68627131e 0xa6c4be813918c6 0xc2a313c6f90106 0x43416f87ad00c2) (w 0x372343c1c7039e 0x40c0ac87ad0142 0x7144cf87e282b3 0x1a1c2b785630b7a))) (q (q (w 0xca4429807d02b2 0x17f42f68c4d0626 0x20c0dd861b0dde 0x253c2b0800709a2) (w 0xe8c7f2838f0a16 0x198c4c7897d0536 0x1b3c3138e290536 0x328436786f30df2)) (q (w 0xa6c37c85430a8a 0x5841c086f282b3 0x20c14d81590742 0x10347e1898e82b3) (w 0x142c4a7829b0ede 0x257c03c8ab88d0f 0x15bc2c38575112a 0x24b403c84068d4b))))) (q (q (q (q (w 0xf3c1f283d7112a 0x5447f286a50d0e 0x25f41c783a10746 0x4d43d680830536) (w 0xf2203cc1590276 0x24b415d818d07fa 0xf3c1f283d7112a 0xff47a483c2880f)) (q (w 0x6a1e1c3e90576 0x1cc34388530726 0x25ec0e481c50ade 0x494041814311be) (w 0x263c2b08007080e 0x253c3138e291f0e 0x4d43d680790a16 0x6e14d81590276))) (q (q (w 0x32ec352c073038d 0xdfc37a86090096 0x24b4785895f0036 0x1eb4092897d0786) (w 0x13440ac813b026a 0x3e1c4c78561000e 0x142c4a786271c52 0x392c08d835b04be)) (q (w 0x6e14d80790106 0x63c652857512bd 0x189c714801b02ce 0x4ec09a87ad024a) (w 0x3e1c4c784d102b2 0x142c4a7829b00f2 0x19041908bf08037 0x1a1c70d81690fba)))) (q (q (q (w 0x237c49e897b0b0e 0x5a6285894f09a2 0x101c70d8bc90fb5 0x3e1c4c78561000e) (w 0x142c4a786271c52 0x4ec09a87ad00f2 0x3f921e1c29b02b2 0x53c06e832d0662)) (q (w 0x190603980a1038e 0x214c0498329140d 0x15d44af818f0c82 0x225400d83c30ade) (w 0x1584003840702d2 0x1eb403c8f87131e 0x56409281350276 0xa6c285894f12fa))) (q (q (w 0x6e3138e290106 0xff42f680a10621 0x1c29f87ad0576 0x15842978a9f0bfe) (w 0x42744c7842d1a56 0x334c66a8c9b1646 0x25b42e385cb167a 0x1be43138e290036)) (q (w 0xa6c285894f12fa 0x32b200dc0830376 0x172c52080798b1e 0x17fa0acc97d0b8e) (w 0x31042cd827507fa 0x265c5ce8caf05d6 0x17e463a85d10036 0x38a40dd829b0c12)))))) (q (q (q (q (q (w 0x6ca0b4c43918fa 0x17fc45a81390802 0x5a4632808305de 0xf0e4be801b132e) (w 0x2e0c3c280ef0c09 0x10b449684a1094e 0x6cc284852f07fe 0x237c4bd813918c6)) (q (w 0x5644b6850b129e 0x257c2b7829b0106 0x5a4632889514aa 0x3be4be801b132e) (w 0x3fac4c486491e39 0x158404e9017131e 0x23fc0778e2902de 0x31944af88950786))) (q (q (w 0x25f42b7816914aa 0x5644b6850b129e 0xa6c041801b132e 0x196c7a3871081df) (w 0x1b2c3648fe5085a 0x5a614d897d0fbe 0x3f941fa83ef0bfd 0x25f4388870b06fe)) (q (w 0x265c5ce80ef0367 0x3e7a1e1c29b0036 0x5a41e184078cb6 0x2e747aa8fe501de) (w 0x25f414d801b132e 0x174432881b28787 0x3bc0dd83c318ea 0x265c5ce8f551fca)))) (q (q (q (w 0x6ce4be829b0036 0x118c28e90cf0ad5 0x29dc2bb89a112be 0x225449687931ca2) (w 0xfd41f7831b1bce 0x3c2438888ff079e 0x1843d641bb89a2 0xf0e0f881ed021a)) (q (w 0x5a44c784070375 0x318c2a2842f0872 0x6cc45a873f0272 0x25b40778f551fca) (w 0x6c4cb8b9d02b2 0xa6c285894f12fa 0x341c608401b8106 0x3f940b48cf707ea))) (q (q (w 0x151421c8f5518ca 0x25b410a8895173a 0x20c09c8c630cc2 0x3be00d897d0536) (w 0xe3c2fe879d0815 0x5a618d86f30dde 0x1b3c1d0838102c1 0xf5c4c784d102d2)) (q (w 0x24b407789970cc6 0x25b420083ff11fe 0x4e463186610786 0x142c4a7897d0e7e) (w 0x38a2041c0830536 0x25f400d80830b3a 0x20e2c8841e8037 0x268c25b40ef92fa))))) (q (q (q (q (w 0x1f7c71687bb0a62 0x70c27c898f0eaa 0x8bc26488530126 0x25f407785c70b86) (w 0xe54095850b129e 0xa6c00d88770402 0x6c43b82010c36 0x1a547a884128367)) (q (w 0x2a5433486030626 0x23fc2b0809d131e 0x142c4a7829b0366 0x21dc10083950256) (w 0x3e544cb41b38036 0x26f43ef86c90a9a 0x128c264842d0b7a 0x205c70a86951daa))) (q (q (w 0xc4c18b87930fb2 0x214c4d286690c06 0x3d4456f898f152a 0x25ec4be8561013a) (w 0x253c14d88df127a 0x8041ca812b0a16 0x6cc4b6801b10ee 0x33c07f8e0e8377)) (q (w 0xc2c2ff83f901ae 0x1934311826f06e2 0x1b3429885d1074a 0x3e1c29a90c70d92) (w 0x1a54251842d0fbe 0x180c2dc83351c2a 0x21dc100829b12fa 0x6ec00386770036)))) (q (q (q (w 0x4540a440d79c52 0x1cd466c87250072 0x26c2a4854d0f56 0x28444fc89bd012e) (w 0x1e5c3cd89a50e8a 0x8041ca812b0f26 0x1eaa07fc32709a2 0x2b421b8c5490a9a)) (q (w 0x25c04d836b01da 0x1d643a389f90296 0x4ac5c885bf0fc6 0xf44177892c8297) (w 0x52c1b8836b99b2 0xc8419380ff1daa 0xe5446f893d12f6 0x1c00d88770402))) (q (q (w 0x6cc4b684d10376 0xe06245850b129e 0x1c9437c81770b11 0x15341b88b251d16) (w 0x74c70d89bd0a92 0x1e6c2fe89a51422 0x313404b809b0f26 0x122c1c08a950822)) (q (w 0x24f44bd897d084e 0xe54095829b11be 0x134400d88770402 0x142c4a781b312da) (w 0x1ea413b8ce08703 0x15242a683c3874a 0x386c4de837b092e 0x284437b86ef0d02))))))) (q (q (q (q (q (q (w 0x1e643cd85fd154a 0x13441008411189a 0xdc41b58ed4880f 0x6ec00388df01fe) (w 0xe540d9896d080e 0x142c4a7801b10ee 0x25ec49e829b0daa 0x347466f892c81ff)) (q (w 0x10e421686c9132e 0x2f1c2e082970ba2 0x19dc00d8877072a 0x340214bc29b12fa) (w 0xdae5cd8eef0c7e 0x2a9462f84911725 0x13443ec87dd14ee 0x125c5da8c5e8817))) (q (q (w 0x18042058e1b091e 0x102e26887b10fe6 0x24b415783fd19e1 0xdac4cb83d11fca) (w 0x1c76a83cf052e 0xd6c18984d10376 0x804193840b19b2 0x263c4be840711be)) (q (w 0x21dc1ca81b312da 0x1b54285894f0036 0xa5e4bd893d0536 0x1c9401c80ed0291) (w 0x27e40e980970136 0x1e4c3cb89a50e8a 0x3fc2058735052e 0x80409588df0a9a)))) (q (q (q (w 0x25b41c08407064e 0x6c43b83950366 0xa6c36a850b129e 0xe64c7897b127a) (w 0x52c3f189b11da9 0xc8419380390b7e 0x35c4c784d1080e 0x237c49e897b018a)) (q (w 0x142c4a786d50536 0x6c43b8201072a 0xe671481b312da 0x170406bc37b0749) (w 0x12dc21787df1f0e 0x13e44c787550f76 0x214c81080930386 0x25b40dd80070072))) (q (q (w 0xa6c1ca82010366 0x38a4095850b129e 0x317a01cc01b10ee 0x257c3d78187196a) (w 0x160c2ba875d112a 0x15242a6856f0b0e 0x25ec3f185bf1c36 0xe400d8877127a)) (q (w 0x3b6285894f09a2 0x10040c28a0f10a5 0x1c49688950652 0x366466f8b630822) (w 0xe400d8877072a 0x22c07689b101ff 0x2254169892c81db 0x66477b819712be))))) (q (q (q (q (w 0x7bc09f813d0f5a 0xf0c37b414983e2 0x18d40a5c54d1c5e 0x28442fe8bbd0b7e) (w 0x15bc2c08585154a 0x43c3cc879b189a 0x22541ca8d990636 0x1b5449e897b0442)) (q (w 0x134401c801b10ee 0x6ce14d850b129e 0x52662081491311 0x18d424b85490295) (w 0x28442fe8bbd0b7e 0x1e6c626856f154a 0x366418d810f0f32 0x25ec78488ff072a))) (q (q (w 0x6c43b86d5127a 0x142c4a784d10072 0x3b607689970536 0x142c4a780950d75) (w 0xf740b4414b8072 0x201465488ff125a 0x12cc6fd84631312 0x10bc2f585ed0bce)) (q (w 0x22544af853f0f5a 0x34ac58e852f027a 0x384459a8cd30a6a 0x172c59e85c7132e) (w 0x8a40e081590b52 0x25b439f814b10a6 0x253c14d897d01da 0x3b633d80390a16)))) (q (q (q (w 0x26c404580ff132d 0x25b207fc0ed0f7e 0x1a0a5c14902b2 0x6cc38b81698cee) (w 0x3fc0a5822912da 0x22c01c850b129e 0x366447f40ff90a6 0x273407f414b8802)) (q (w 0x3b43df89b10296 0x3b601c801b10ee 0x7c40f7813f219d 0x88454840ff94ea) (w 0xc3407f80b50367 0x214c18986770156 0x10344e68411000e 0x21dc1ca80391b32))) (q (q (w 0x15bc2b540b58036 0x1cfc3d6819908c6 0x10bc2a2853f0212 0x1e6c5088e1b0072) (w 0x1e4c53b84b5096e 0x3b4285894f016a 0x36b42fe81b081ff 0x1eb40cc8b4310a6)) (q (w 0x14fc2a285d10212 0x3fc4b68c410e7e 0x253c14d84b7085e 0x29dc07680390a16) (w 0x2d43cc8aa50f26 0x13440dc896c816b 0x3fe4a784c91d06 0x2d0c189805b2071)))))) (q (q (q (q (q (w 0x182c3d68c4d013e 0x2cd4669813d0bfa 0x8a42e581590b8e 0xe5428580ff12fa) (w 0xa6c39f801b10ee 0x10bc68241598072 0x17f425b8b950dde 0xca43c98c4d14ee)) (q (w 0x25f40ac8853139a 0xe54076867b129e 0x3fc05a801b10ee 0x56614d850b0072) (w 0x119c16d85710c89 0x3247798e1b0892 0x284425b84b50d02 0x313453b8aa50e72))) (q (q (w 0xca43c987990f36 0x265a0d8c395139a 0x10bc2ba8c6f19f2 0x29dc50884b71c36) (w 0x3b44a787930f36 0xe407f80b512be 0x5644b6829b0a16 0x52417781b28377)) (q (w 0x366420680070156 0x25b40d88853072a 0x3b405a895f02b2 0x6c43b803901fe) (w 0x52649e850b129e 0x15c42a683210c89 0x16fc62684670aea 0x17f425a8b931c36)))) (q (q (q (w 0x6ec53b8aa51422 0x5243c987990f36 0xe54076894f127a 0x2d44af801b10ee) (w 0x25b4285803901fe 0x300c25b40b582b2 0x26ec53b8c4d05f2 0x23fc3c983950636)) (q (w 0x2d438a84010296 0x6c43b894f01da 0x2d6285803901fe 0x25b444a80ef0b8d) (w 0x2d40fa821b041a 0x263a05ac01b10ee 0x15a2076c0b51536 0x257c44a81870cc6))) (q (q (w 0x344c2b785750b0e 0x17445e340ef932e 0x3bc07fc66919f6 0x24b400d88770436) (w 0x2d44c780ed07fe 0x3e1a0a4c29b0072 0x52437786cb074a 0xffc496821b01de)) (q (w 0xe400d887701da 0xa6c05a898f0c06 0xe941478df081db 0x1c5a077c37b0d92) (w 0x33542a181498682 0x1f7c7c380ef0cc6 0x19a430180ed12da 0x6c01c80b5131e))))) (q (q (q (q (w 0x337a00dc97d0536 0x313205ac9e7134e 0x1bbc076c38f0bfa 0x28c26240ef8de6) (w 0x5660ab81d68297 0x1a020d8c5250f81 0x1f6440385bd092e 0x18345f941b389ae)) (q (w 0x12da0ddc6f70de6 0x15cc2de41c3813a 0x136c06542978996 0xabe0b681d48537) (w 0x75a16dc1270e49 0x26fc56f430d93c6 0x6600c828286b7 0x15400f827b1ae9))) (q (q (w 0x75417c82f701e2 0xd943ac8a5103ae 0xdae3348b6c8507 0x3c400f80550e49) (w 0x2b7c0ea82f905ee 0xe0604e89a51376 0xdaa1e1c6c90fbd 0x7b2203c78505d2)) (q (w 0x30ca205c1850442 0xa0c2074285850a 0x245a141c9b10822 0x16942e3401b8036) (w 0x107e2518e948827 0x71a247c0a31f69 0x1842248c0730306 0x134450d458184be)))) (q (q (q (w 0x16261f28de68b0b 0x15aa2cec2231b61 0x2846c545a98336 0x6740848abc8bd7) (w 0x14de29b8bee8bff 0x372206dc0db0a0d 0xddc38745079aca 0x262a302c6cb0de6)) (q (w 0x126c241461b88ce 0x440068e708937 0x367c13187128c47 0x369454e4627874a) (w 0x3a5417e8e148c83 0x3c5217ec5d11882 0x8bc2e346618452 0x70479446878b4a))) (q (q (w 0x33a474c41c18452 0x115433785f9105e 0x100405f46cd88b6 0x15bc71946cf83d6) (w 0x169411185c68dd3 0x19543248b608ddb 0x1e142f28b368e13 0x1c0c5828a408e27)) (q (w 0x29fc07f47038b86 0x2cbc4f340ff8c1e 0xf0c389472b82fa 0x132425a47138fbe) (w 0x1d542b787bb0b86 0x1cbe23381d5202e 0x1e6c50882e10b79 0x43fc19788f10756)))))))) (q (q (q (w 0x38542648847128a 0x101c32c8f470e26 0x19a41e18ead0cae 0xe3c3ef86cb01fe) (w 0x2e7c46a42e19f0e 0x4c008800d0caa 0x107420387851cfe 0x3fc2f286cb05c2)) (q (w 0x1c3a009c7df0786 0x100452e42e194aa 0x1d163248c528e6b 0x1d1e315849917c5) (w 0x25323b9c2011351 0xfbc68347978636 0x1e9e0b787a68f3b 0x276a3d6c4671ba9))) (q (q (w 0xd941f0827b00e2 0x103c17c80c90d02 0x1cf4403858913be 0x1efc53b89b114a2) (w 0x287486640718422 0x1ec62ba85ba87c3 0x7523dbc46717a9 0x181c71547cb936a)) (q (w 0x1fce08c81c68fab 0x3df2214cdf30851 0x179c37748058bc2 0x10441c282f49047) (w 0x5aa415c9b114a2 0x2747d7416b870e 0x105f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787850139144829966806031745038),(2,36271648783038509220282407),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,139104932995150),(10,657604719695413264),(12,16616688727486171559200523809223426057),(13,1982578),(14,133606434652190),(17,127242025229758921382625287),(20,8892402614602017849535),(23,130857051480199),(24,626468389049454893913838141578),(27,133605495619790),(28,133051511095351),(29,1139543212648267957),(32,7416311777694326096007),(36,842269349062525062),(40,1193221912967721508610925180425908607009390609),(41,454634856505781752285016908601761049657410),(56,455997149169681033152848372638220065841166),(60,9335142496116747673801),(64,9334975841487306236045),(65,1089996469250531485),(66,544755278406032920444406988938),(67,515044717463179285298995609736),(68,1292595219489218592),(71,102815008792729),(76,1002758937318736161087940681743),(84,936862535503716487),(90,37782289436121743336136718),(92,932341339932188702),(96,86441110935733452277014553),(97,132505044336841),(99,111225787599529900205940815),(107,134702590918808),(109,72543814259587258091184289),(114,1013430326843277515),(118,8597015966407490666528),(119,9187577489144211177504),(125,127242468005662085500534803),(127,139104932995241),(133,133605830647955),(135,34155733486838173957218329),(137,703177750965524787600633831443),(139,212523165492200682788326650029407069528578917757329434),(152,14462490561363849658374),(163,716158662817660982),(164,1071980421137555607),(165,8781587041620981850251),(170,86871888756769),(171,1504246261308645390),(172,100955857835763100998164494),(180,1957934),(181,2029358046730835386382),(184,139104933011691),(186,117570471193471488694116358),(188,117570471175457090184601610),(191,15973441695),(202,5534437603311664840718),(208,7490215850328657715346),(209,539803217124380769841956765852),(210,981886983952629915),(211,1026944424327389391),(212,981886983818403975),(214,708174243850270131006313193504),(215,616528295297606215073251319840),(216,34458075608697675058839570),(217,15200626076826045120544),(220,123709018071185),(221,9187564041576040202424),(224,1139536065151099025),(225,12322785372643577421855),(237,1022419930287661190),(239,139104932528309),(244,7674566194725924208775),(251,1134992876326101023),(252,34156102417216046910119953),(265,1008893188419747873),(268,1008893188151312417),(286,166029410197518),(288,8634058098081557733406),(289,7600900817820719300686),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,86871888822305),(298,14905419600110310195234),(299,92918531571846),(300,95117554827398),(301,99515601338502),(304,15973785774),(307,102266997989527),(308,23757471843),(310,1324087979945549830),(314,95668787273862),(316,279806791223248854756226211866),(318,1621361843598065703),(321,8782530966338077492384473463119886),(322,36271648728984866989113378),(328,594274089419844137426158207116),(331,12986944727088460570656),(332,128103306305670),(333,673473537104535523494402834440),(341,10994520702001000833034),(342,2150183021712667094620374800023562),(343,10551803340134145040398),(345,321263112565330333312722423503567937839244),(347,9335124487216131694765),(348,1085497818096672980),(353,837765199746654346),(354,1053944579064430763),(355,1053937981860438154),(357,309519165923766794971609792538),(359,1117015863494377505),(361,279806791223248854758038175773),(362,1053911039865626678),(365,1012654900665982928595003195398),(368,9335151504965135564988),(369,1067478468093370536),(371,123155905953825),(373,13490135175),(375,1532079),(376,842260551761535118),(382,75264561580639609352175791),(384,11879637135),(388,1008919576698273825),(390,14508844018487257410486286),(391,8781699622264273969294),(405,2271877479334687806636249575604240),(415,1080987066341130273),(416,1013430875256512663),(417,1080963428250878096),(418,76473745663674068514472104),(423,11289920813158069854226),(424,139104933011625),(427,102266662445202),(428,133052988022930),(429,279803768576604364068803043350),(431,981871590654828571),(432,1121530463943016647),(433,1121528814138425517),(435,16644243513),(436,14020966716625668972576),(437,136905372598448),(438,517249969341432039186687935647780430217282),(439,128150416794022560659816468),(440,123314123386405014953541657),(448,8377647825138995449960361045000223),(459,29319845682389375690997777),(462,73450656103665879947215002),(468,16644513944),(469,1441182670238515217),(477,37783101309053561758670880),(480,15101173963),(481,139104932995285),(496,1085492869622661277),(515,136905372598445),(516,2031858),(517,7010605008561659625617),(521,139103321718941),(526,1085492868750647503),(527,1058460825156141226),(532,38884462676264130927638662805811617806),(536,179225227747334),(539,7674777890299776712839),(543,9335079442422691332250),(544,2676407964343780667517497733288232014229774350),(555,133606300934298),(556,109412682498185),(559,87421308977176),(564,57491443542417847953778846112267059206),(565,2535581007247792759327057645002784),(566,12175328519691929477130),(583,62871780292669494613074056),(584,66496823753066854013345931),(585,4827523004835021350212966113992764),(586,9150301215920327696438),(589,995415378242396298),(596,4888650044971741516217177683402958),(620,111234162421339913628229664),(623,1139544310682984601),(636,10551893412126692392977),(641,1080987069898670224),(642,1008923428546789520),(643,623979210749938853849144197262),(645,133054799429687),(647,1522279351851835410),(652,7785386285052227575946),(659,940906974040123966614305194043),(662,8670825501388973662362),(667,309519165923793816569373777949),(672,115462211027079),(680,297135835857880420980431011864),(688,4169319975268645077023),(689,133055739748507),(704,1117024664621220021),(706,34155733468823776454246414),(708,11806479219253095694365),(718,8301890619913507414166),(719,1441182120549867552),(721,13892706442),(724,990912328102273183),(727,1135030266232520860),(728,12987016787981636993041),(729,510079054068383986708266696736),(731,133606435258566),(732,132504641462417),(736,136902486646953),(744,16242262243),(746,136355885326525),(747,720662262310920328),(750,9298240005718076661856),(751,123155906789409),(752,5030631863654896539083273448939552),(757,8781492448434943303819),(761,3394610777814538207261),(763,1711436585662906397),(765,2213875031461878513687),(767,70730241049204429214081162),(768,1621361843598065704),(770,139104932823221),(776,1117024664621220008),(781,9150638968849547518027),(782,15168036999),(785,589328374482132536876309217422),(786,1695934),(787,42041886290876557101050566570824499352),(788,788217356233130129),(797,8855491084563197567006),(800,42041663159608489037450048790595231948),(801,1008926173902356513),(802,307042076882487431396084695084),(803,7383693401798483610300883088785451),(809,16308756627),(812,9187564047073665196177),(814,1135039063399416012),(815,1135039063399415980),(816,8412728728488221335697),(817,1135044011537342675),(818,1135039063399170220),(830,8965964399368870273158),(835,139103321694353),(837,130307833077937),(848,4612203982417885093917),(850,66496823744058005491163275),(859,71939166783244619765596315),(860,7637807833259963555985),(861,1302574),(867,1117024664621293736),(870,9187537009532244058246),(871,4178649319810150665435567507980422),(872,1135043461982617780),(876,213863065600054),(878,1117025764602822863),(884,12766142253354638237722),(885,124523824041332732282142752),(886,139103321710749),(897,9335156015712192700624),(900,76473450488742895968469198),(905,1139547611097563361),(908,14351864145614343323654),(909,37783101309053563100954672),(910,14499438098204019736582),(911,136904365695145),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,3023169),(917,27506087995559712257204238),(918,3547451),(919,557105359801759038414996586510),(920,14499591230488700059682),(921,97022052818082243702677518),(922,8781582520977380950175),(924,3481873),(925,3514641),(926,3547409),(927,1302663),(928,8412728729038447321295),(929,4612231007314721079328),(930,76473450479740094089068732),(931,71939794188743398680830158),(932,85771571437601),(933,3416349),(934,601709588263747286215490093190),(935,3023135),(939,3514655),(940,3547423),(941,29319845736435871566487583),(942,14499591248083033849922),(943,215512333041718),(944,224308426063926),(945,3187015),(946,71939499000298125160464518),(947,3186983),(948,601710798259491569019621884043),(950,3350823),(951,75264524164657480039104544),(952,3350827),(953,270246216292581401),(955,3481903),(957,34155991687194967395319822),(958,130855844044935),(959,3186995),(960,3219811),(962,136905372827856),(963,4611951761045194137642),(964,32644945066126123295170586),(966,37781145737989174551904282),(967,3350845),(968,711649014735487006),(971,1080977165501472815),(974,1139531665762640045),(975,1085496717980950733),(976,130855911104678),(977,3285347),(978,3285357),(979,10551947467966604615705),(980,14942313105852063088706),(981,15052993570294320398402),(982,309519165923762285324668370958),(984,12987070831177367224352),(985,34156139261164601313984526),(987,32342344757422828875407377),(989,3481935),(990,3514703),(992,34458075586179676921987090),(994,1080944184179867760),(996,1071985917487882413),(997,2066251526631850197006),(998,27808651527885493341773846),(1000,1720527),(1002,132505111232681),(1003,702641815480746012),(1007,16712106225),(1008,1076448282543308939),(1010,1116972981198831736),(1011,1053922586415644778),(1014,123155906691105),(1017,66496823744058005826723980),(1018,3383659),(1019,34156139382759041467277326),(1020,32342381650910976496230442),(1023,1058448728514674830),(1024,932347939015483531),(1025,589330793994077818007768629386),(1026,5030631863654896818342184473813024),(1030,1661890388665163808),(1031,123709018448075),(1032,3023201),(1034,130306826453197),(1035,132504641470609),(1036,1121529913046376658),(1037,264946977058590268120166260767),(1038,11585118278274758623261),(1039,1026919683100868776),(1040,1441184320109936669),(1041,136905574080711),(1042,70729171052474814881284234),(1043,8634026590483600752787),(1045,15975128092203410604064),(1046,13356465095208189386826),(1047,2914833288017047978015),(1050,1418702609883824188),(1054,4169450593402606714912),(1055,136905506963669),(1071,684627416971264024),(1087,1562766664964194318),(1088,5903674262249538740366),(1102,133605831188693),(1103,8855450586257318068368),(1117,1121529914053189806),(1118,10551893412126692425745),(1120,48362899538327224908726326),(1122,837749804301860922),(1125,927821796849270862),(1127,981864992377716826),(1129,1008886590141939808),(1131,896306371543924372040243961903),(1132,133605831123122),(1134,24181431311140196295327758),(1136,1657386792527724561),(1138,34156139261164601313730574),(1140,5800996955117583566308168236785678),(1142,100952316416726558931812431),(1146,133604555956371),(1147,194067560792096),(1148,2974031),(1149,8892402627796627038377),(1150,1053962173532463308),(1153,1094495670428213395),(1218,8855419053355559501905),(1229,16309248198),(1230,8264925050529462878257),(1232,12322934001327489499206),(1234,3383583),(1237,1562817794134179872),(1238,157783945510944),(1239,10551947470165694996502),(1240,3547457),(1241,7490233865826880069771),(1243,8264979067335235330075),(1244,76171477315286115313942738),(1245,3383599),(1246,1585320401054597151),(1248,1589788262728384526),(1249,3383611),(1250,8855148803293056737310),(1251,990912324880752787),(1252,18112759891526742782501742838389424141),(1256,8781708638810920853643),(1257,1139544862318485724),(1258,1026937277300465809),(1259,584376615431939793531317059724),(1260,8412670174545636294795),(1262,37783101309046414865981457),(1263,1441214006924009504),(1264,8855419025868775497821),(1267,10551947470165694996494),(1268,10551974509357457203214),(1269,11142315338119512449038),(1270,1139539913106628796),(1271,1094477525801844870),(1272,282280554095039643588122443794),(1273,1441220604195176496),(1274,24181431293125797785845777),(1275,14027399318),(1276,10551974489564368805902),(1277,1441288230401343520),(1278,2629947),(1279,37782510797050629058805791),(1280,1139543212648366288),(1281,14508844000472858901004302),(1282,1139547611231568050),(1283,2213825479221526577166),(1284,3121505),(1285,1715924790516776992),(1286,855771900802179214),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1292,2213825487468333629454),(1295,24181431311148993462222862),(1296,16644292638),(1297,115460734697624),(1298,1292586425543950368),(1299,1135039612953428137),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1304,27808651491857247890653210),(1305,3416379),(1306,2580767),(1308,1134987379708313724),(1309,6862904954082770862138),(1310,1139536065151492256),(1311,13960339658),(1312,1139536065151606984),(1313,139103322202272),(1314,4464621025927287398432),(1315,67705712620638843091812430),(1316,29319845682366284873023505),(1317,2028404386284037923462673126735878),(1318,16644685902),(1319,80273610948662),(1320,3547439),(1321,1556655),(1322,1139536064883155144),(1323,3416445),(1324,136354475016249),(1325,7637807833260030681227),(1327,14315123807345938333762),(1330,842261101920067731),(1331,139104933011640),(1332,14698070163),(1333,842260551895662682),(1335,16644833376),(1336,1139547611231699122),(1337,133606502391978),(1339,3383631),(1340,279803768576604378913216659487),(1341,3416411),(1342,114363102257291),(1343,139104933011688),(1344,2744607),(1345,1026942225236975816),(1346,9335137981519990489233),(1347,132504440135849),(1348,133605764063437),(1349,589322330480304826479157575814),(1350,990912328639307915),(1351,138548934582331),(1353,711652314142883979),(1354,2066251526631850164238),(1355,103916332540050),(1356,16309330130),(1357,1974462),(1358,71939720325196013834436806),(1359,14295441555),(1360,1085481872224755879),(1361,16711983288),(1362,3481969),(1363,1135030266030686301),(1364,1071985917487980717),(1365,1135039063399211180),(1366,1080987070167130256),(1367,114363101986951),(1368,130854367379614),(1369,2066251534878657216526),(1370,589330188904001239532652576906),(1371,6494024117452704669832),(1373,855771350912155801),(1374,8634062630277010899082),(1375,136905573851303),(1376,833263249520951440),(1377,4612208486565724749856),(1379,7674750867052342616200),(1381,1135037413930401964),(1383,76171219038350535755956428),(1385,2170465435547780508135207559380998),(1386,136905507086517),(1387,2213825487468602064910),(1388,8781587041617827709063),(1389,8265127720761850642528),(1390,132506252443855),(1391,10551893420373096783894),(1393,2213875027614258954266),(1394,9150422825756194070571),(1395,990912328639144095),(1396,34156139369260888915304480),(1397,133605831098554),(1398,7637807818416556548231),(1399,1071985919098314891),(1400,1058466322848465038),(1401,1071985919098216587),(1402,11806461172968749006865),(1403,1139543212648317098),(1404,3481963),(1405,139104060407989),(1406,8781492448434943377550),(1407,109411771653779054783848495),(1408,3416427),(1409,139102985756733),(1411,1080987619922919581),(1412,1139547609218121885),(1413,131953073455153),(1414,131951059410991),(1415,14020088508102268911676),(1416,123155504037921),(1417,1071971074416648334),(1418,13893181590),(1419,133605361270938),(1420,13577366650333239574576),(1421,13893189774),(1422,1026944424931451080),(1423,1171591),(1424,8412728728488221696150),(1427,16712007797),(1428,1026942225304133832),(1429,16710967353),(1431,1292583126337929242),(1432,9335151511563212128460),(1433,932356186829086879),(1434,8412728722437417648273),(1435,1085492869623087313),(1436,1135044011537268948),(1437,7010483411371519254667),(1438,15101173920),(1439,139104060407869),(1441,8301890604520008982667),(1442,8781582533070666449035),(1443,16309248150),(1444,1139539913039519931),(1445,76473524289237686672859340),(1446,7010609527555859144861),(1447,1013412731167121555),(1448,1058466322915647686),(1449,648548036309671951),(1450,8154384215269987958920),(1451,120410617782426),(1452,27808651491856696322809878),(1453,37781108803954884980383758),(1454,1292566082363932698),(1455,139104597278893),(1456,8634067138824709456076),(1457,1441220603993653277),(1459,9003002016999626956948),(1460,13356005721448725102666),(1461,136902553567369),(1463,104576031414278396255133725),(1464,623994626362167588914137374928),(1465,29319698112917294823981070),(1466,10551803340134145040406),(1467,68916557171886655438127242),(1468,76171182144862932320731270),(1470,133604555538579),(1471,12765709902292852490266),(1472,1071971074416271499),(1474,900821639964467334),(1475,15571108047),(1476,9335124487216131956941),(1478,1695891),(1479,29319698112943136233275424),(1480,29319698112917294823981078),(1481,13577312604388730871887),(1483,61057026490673648194666635),(1484,12987052816778052313120),(1485,15089999657227509891106),(1486,16711491737),(1488,97318457368710),(1489,23878461864881898305855505),(1490,1139547611231781084),(1491,9298212923638247186507),(1492,1026944424864284879),(1493,94904624852840169098043423),(1494,1720455),(1495,1071970524055871563),(1496,4612172457219889520669),(1499,121510733373638),(1500,136905507086549),(1501,76171477315286114105671726),(1502,13577312604388260962351),(1503,9335174025712655671517),(1504,76171514199766513722564816),(1505,15906644173),(1506,13023964328121953124411),(1507,136905171419305),(1510,1058466873409683661),(1512,29319845686895725909377038),(1514,3579082724901046706193),(1515,7489814993672769626129),(1516,3514715),(1517,986403780672577675),(1519,9298253519816232632522),(1520,1139544312226996437),(1521,71939794188743398680805580),(1522,37783101295536165739692064),(1523,1139544312227045589),(1524,1071986469458690123),(1525,9335151509363786260680),(1526,16309199055),(1527,104576695564619044209549341),(1531,1022612225890252600466699935773),(1532,133605361311945),(1533,175933739204640),(1534,136905507037385),(1536,1504245711217287182),(1538,24181431311140196295327761),(1539,34155069322960886986653713),(1540,37783101309053012942479389),(1541,133605428519114),(1543,851282596570955932),(1544,626472924366164552817562976456),(1545,4612208486017445355549),(1546,309519165923766794971811274812),(1549,27808651527870649867649046),(1550,1085498366040080493),(1551,337598991677406690229001257338119525982234),(1552,986391685037899935),(1553,2213861508018545573910),(1554,1139544860908806301),(1556,8966180598542350631118),(1557,581655),(1559,626470506440742849764356899020),(1560,855771900802113671),(1563,1013414380434563214),(1564,76473745632148873740386504),(1565,1445724207648178236),(1566,13577366650333239771216),(1567,15772278974),(1568,1925310),(1570,136905574121529),(1571,1022604971449958754996294475818),(1572,11585118260681968443421),(1573,16711065657),(1574,4169432579003828797472),(1576,1253511),(1579,14094033031),(1580,680007),(1582,8781713157805590683853),(1583,12323893258702270578760),(1585,14094164121),(1586,1139536064882999453),(1587,74962367014719950161510598),(1588,2744641),(1589,1441205211099496473),(1590,14020088509751939129436),(1591,133055538430150),(1592,16175087817),(1593,1558361475721682970),(1594,136905171419337),(1595,1646742),(1596,133606837936329),(1597,133606502392010),(1598,13288857753),(1599,16309198998),(1600,139104530219221),(1601,130857454608550),(1602,1139544311555645621),(1603,62871706699349633019265160),(1605,37783211944482009621430304),(1607,4612231007314788188192),(1608,1139536064883155143),(1609,1094495119531548811),(1610,1058466873409265803),(1611,8412701696994047139994),(1612,130857051955366),(1613,1135044011537080521),(1614,1121528814340161702),(1615,544988887400284185),(1616,1228935),(1617,8929079918420370342034),(1618,29319845686869884500394006),(1621,86441553765684210439544854),(1622,133055538405577),(1623,16242131145),(1625,1135039612953829577),(1626,120960977158219),(1627,226511810953248),(1628,8412710713539419504797),(1629,1026942225773822109),(1630,37782916796570231252451357),(1631,1071984269831028904),(1632,1139544862318362829),(1633,1071971074416402571),(1634,1085496717980852429),(1635,1121527164670066862),(1637,116009685147786),(1638,1085492868750647441),(1640,16175161534),(1641,9298280542513307353309),(1642,9298280542513911333085),(1643,1135044011537342665),(1644,15089945614031377539106),(1645,9335124487215729164461),(1646,136905372745902),(1647,1441220604195176480),(1650,37782510941179011878223904),(1651,1441220604195110944),(1654,123708548259985),(1655,1121523865732325550),(1657,4564002723181297032928555589623839),(1659,1139539913106366621),(1661,1139547611097555113),(1663,11621863147636018077725),(1665,133606435012778),(1668,1121529913650512046),(1669,1135020366264647741),(1670,73450582456301171074187318),(1671,85765531115537),(1673,75264524164657480039096352),(1675,37783101309046964621672465),(1676,12765561280206480253002),(1677,981843547941068854),(1678,1058449279075877039),(1679,284361177655804617240852458975203653532041354454360098),(1680,123615100291544634567647238),(1681,1441220603993825312),(1682,14315123789751940145186),(1683,4611951757196500664346),(1684,122407096840658888262115334),(1685,1026944424931295389),(1686,1026944424058880157),(1687,16174768287),(1688,14905419600110645796898),(1689,855786745685688474),(1690,98967590600758),(1692,8781582535272575656075),(1693,139102986346675),(1694,120960977551507),(1695,1071984269831037097),(1696,1589821252104241226),(1697,29319845736440270149992480),(1698,842260551895662646),(1699,8965973407118686109843),(1700,62871485144761566481203340),(1701,139102986313901),(1702,1121529913046163637),(1703,855780697969082537),(1704,13893091503),(1705,5866708692315268587574),(1706,264946674421302480245042307086),(1707,10551947455322220896270),(1708,827030387353655325477812035598),(1709,13288923274),(1712,8265082710607321956496),(1713,1135011021960085660),(1714,1135011021960126620),(1715,8264857500385557954656),(1716,98416425255046),(1717,8412701700842472407194),(1718,133605831123130),(1719,1094498968359354514),(1720,133605831172274),(1721,133605831172277),(1723,1094498968963334290),(1724,579422437386256546727319494803),(1725,62568921716022425183928454),(1726,981872140075745370),(1727,1071980969417097350),(1728,981868288160776225),(1729,1441184319573041169),(1730,981870487184031777),(1731,623994324130717182807411884202),(1732,102815075917971),(1733,8781492448434943303822),(1734,15168299174),(1736,124258706899078),(1738,8855274904080005603375),(1739,1876175),(1740,11806425144171730042905),(1741,1695894),(1742,130857454657702),(1744,5111761503278835184069720229101722),(1745,8412728729037641613469),(1747,1071985919098724522),(1748,711647911263723535),(1749,927828394320977935),(1750,1657386792259280913),(1753,12987070831177165439005),(1754,16926990832643292876972046),(1755,1085496717980573866),(1757,8892344068353730928655),(1758,12322934001327489499150),(1759,1657386792527921199),(1760,1121530463943221474),(1761,1121530461661241528),(1762,8080529691030267969695),(1763,788217906391621767),(1764,855780697969082510),(1765,68008977156269820473442337),(1767,9298276039463032750258),(1768,129203220398110),(1769,810742502202261534),(1771,623994626140594960057253593254),(1772,1135037413930442924),(1773,76171219038350535755694252),(1775,1094505567106941094),(1776,1094505567107219622),(1777,1080977169931051089),(1778,133605361016971),(1779,1441214007192444960),(1780,133056477839526),(1781,1135026963334570077),(1782,8264857502583775559738),(1783,9150566928848098377817),(1784,72846562326920966499369136),(1787,1139543212648366256),(1788,7010550965916021244049),(1789,12322906976431257542726),(1790,12322906976431257542670),(1791,855771900802211987),(1793,1360149213027319846),(1794,9298172442926768193692),(1795,1139547611231781052),(1796,76473745650166568704188588),(1799,115459325362322),(1800,1026944424327389329),(1801,76171514199768713148104873),(1802,136905372827824),(1803,990912328102027403),(1804,1058466873409249419),(1805,12987016787981905813536),(1806,1094498969366208720),(1807,7416311777694326096017),(1809,15638225106),(1810,1139547610761617589),(1811,10604142622),(1812,16241639454),(1813,132506722107568),(1814,1085492869623152852),(1815,9335174027362191507637),(1817,12765628834750780792858),(1818,11585037196439035723823),(1819,990912328639144093),(1820,1139544860908757149),(1821,1121530463943221439),(1822,66497856761726133561598091),(1823,837753100084658209),(1824,9298140884736309698590),(1826,1080977166776803382),(1828,123709756276893),(1829,6789217058629136621704),(1830,927828388281180175),(1831,12987016787981637378080),(1832,3579082725449796026397),(1833,57732886324111888633397384),(1834,716156463526002742),(1835,4612208486565456117789),(1836,1121529913650045097),(1839,981899631557959818),(1841,132507124932784),(1842,309519165923789313519502458912),(1843,9150666055327558205606),(1844,7010483411371720556683),(1845,8966180598540001484974),(1846,8265069165717538734161),(1847,76171182144862937689718954),(1849,1116991675178483832),(1850,12765628834200420999194),(1851,13355924648408021327914),(1852,8043492070650799120522),(1853,4612208486017445126173),(1854,1139543211641249949),(1855,124806650757288),(1856,1026919682631073959),(1858,9150566931049000927325),(1859,134156727894235),(1860,16309248135),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,1058466323049701515),(1866,129758144315562),(1868,136903225057464),(1869,1058470170803429546),(1870,8855148803289835233310),(1871,5829869268256850755614),(1872,1026944420635943057),(1873,86869069873182),(1875,810742502202212376),(1876,1053941280395296874),(1877,1026919682631098536),(1879,981870484633411611),(1880,86446239585456102966550542),(1881,1121528813534429352),(1882,37783101309053563033591825),(1883,1139547611231748280),(1887,1053944571010342955),(1888,76171514199768713148514478),(1889,711654509138894875),(1890,1008919576832491553),(1893,133605361328329),(1894,279803768724178316658479456278),(1895,12322780866295170981919),(1897,115460734533766),(1898,1441184869798633497),(1900,9187311814154826997899),(1903,2066247023032222793745),(1904,2040037),(1905,1080965627274182828),(1906,102266662445195),(1909,8744693534779314937998),(1910,5801308950768048777645503533146144),(1911,123315045737123898500644930),(1912,8781708649257690849419),(1913,106390084321065885076029457),(1914,21763284487978060213207046),(1915,855771350912082059),(1917,123708950970513),(1918,1026944420837302417),(1919,63145348290970494991996903881989120026),(1920,9187573055923261546705),(1921,1026944424326987921),(1922,132506990485670),(1924,1433759),(1925,309514329630138465305336471574),(1927,1292566082095407129),(1928,12765583798204147130397),(1929,11584825526706189361181),(1931,29319808788892981934661649),(1932,1139547611231649980),(1933,10588701346726209126426),(1935,1139544311153205436),(1936,16711753912),(1937,13578425000094364835885),(1938,9335137998015148032176),(1939,1085491220019667089),(1944,86441553765684210439553055),(1945,123709823328401),(1946,8892357587952934846621),(1947,1360130521329647633),(1948,9298276025712023183453),(1950,14508844000472858901004305),(1951,14020088509750865256508),(1953,1121529913650340019),(1954,136904834940982),(1955,136905372442797),(1958,136905573728425),(1960,252227419736555537),(1961,136355683434520),(1962,139104932503705),(1963,76473450448206100000374941),(1966,34156139369238346242318368),(1968,2914855805465093472273),(1970,11807033179050565034016),(1971,8781713157805120503947),(1973,34156139337732942140399648),(1974,104576695564622343550132250),(1975,9298140877039728304144),(1978,1135039057962598461),(1979,8855419025868774957083),(1980,34155733486838174024327200),(1981,136349105971216),(1982,16644784218),(1983,16913465468),(1985,16644276252),(1986,1585388571379499040),(1987,16712081592),(1988,309517351944682983435171766286),(1989,118479157797546218477649944),(1992,76472675437228434505547921),(1993,96723363809133159824875552),(1995,1103507265045233832),(1997,8707655931444491026493),(1998,837719562094108699),(2000,66498483964537087903039633),(2001,139104932765880),(2002,66196547657538609962229900),(2003,76472675473257231524511897),(2004,9150639005139001606187),(2006,16926990832651539281338382),(2010,62870046285209169762017416),(2013,15771877406),(2014,136905506594969),(2016,8855491110951476633678),(2020,7859141725703172726920),(2021,136905573605529),(2022,1080962878159519856),(2024,9298212975316300472413),(2025,5111711970866114490478215791067284),(2026,71939757263730053467406506),(2027,71637008782007447731953696),(2028,1945623766286172220),(2029,616566986052623280678301663376),(2030,1139547611097333965),(2032,1026919682966642856),(2033,1049464069583937707),(2034,1089996466230231208),(2035,32342344752912628957028366),(2037,3579078221848289452046),(2038,12322861933837510909966),(2040,74962256325243357222994054),(2041,8855491099955487432747),(2042,41875550106091177529371455989481717774),(2043,10551974491763392094230),(2044,136351924568119),(2045,16644522042),(2046,1062978719843737770),(2047,1080947480969617441),(2048,86871619936289),(2049,16644964464),(2051,66800715464475091397607563),(2053,9298140900131283918875),(2054,9298275991627162722397),(2055,9298086840441269624910),(2057,9298240005716868702286),(2058,940910601039015841510602686524),(2059,264946977058585738679398121486),(2060,465519862336850895076083253388),(2063,708167595791243854139286085654),(2065,9298212957725321977899),(2067,8781708649256550097035),(2068,5801308950768048777592174132060182),(2071,7600743167640612773912),(2072,8043618171433854951451),(2075,76171182140358783877128334),(2076,435805674616520401644369838214),(2077,9150512881256066572303),(2079,594281947880267333963476230187),(2080,554654567443053818895821488224),(2082,8043618171438351753274),(2084,8855148809893817745441),(2086,9298276039463033086162),(2088,100949475383920686996774982),(2090,1139513520800653469),(2092,6899798441129537486876),(2094,1058460275534078091),(2096,106389641527147222668673053),(2097,111232981865750740873904160),(2098,139104530112690),(2099,56825306493165181198278796),(2102,1139531116342124698),(2103,5829828728713110102049),(2104,6899793937529641377825),(2105,62871558931738411075223692),(2106,9150427321111833264248),(2107,1085481323207377038),(2108,747786511497275891038583717902),(2110,74962367019223544285446278),(2111,5132029043093134472916767893176454),(2113,72846562308897770688823494),(2115,856725236946700783730016108570),(2116,6899798441129268748321),(2117,1085496716705276043),(2118,5756041752418271895585),(2122,7010605019008228081803),(2123,8781587041621317828747),(2124,8634067138824709456011),(2125,7859263322892843270280),(2126,623997044361407779714067169424),(2127,132507124932816),(2128,990912328303599755),(2129,13892665478),(2131,8117553796213143863435),(2132,76473524262212790373720271),(2133,129206509330607),(2134,85772108693537),(2137,7637672709877644050571),(2138,74962256325243355343700102),(2140,5387097863744825597977),(2141,1094500068475175116),(2142,9187523452546557902880),(2143,13577884615420161097782),(2145,788217906391629963),(2146,123709823377561),(2148,1139547611231649944),(2149,8855279415932480438384),(2150,1026944423521681565),(2153,202863922315312),(2154,1414215499172503602),(2158,623994322211665750064930095136),(2159,64078972100324597892792456),(2160,16644874295),(2162,1053963823470985419),(2165,16644915306),(2171,4612167936026800947247),(2182,1053965468711075873),(2184,1715940181464776736),(2189,309517351981630540618521722909),(2191,98416962232458),(2198,16174669983),(2199,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf612f82630679 0x213e1f2857d0775 0x35e37780d70ded 0x214e17682e91a39) (w 0x272243bc2271479 0x32414384530a52 0x16c43bd86810b7a 0x1cec26d81b30536)) (q (w 0x26ec40387791422 0x386a0d9c31d05f2 0x33b452042878aea 0x98c704429b9e66) (w 0xf8611683e088a7 0x1312180c3010989 0x2c742e345b1815a 0xbec81f8d948e77))) (q (q (w 0x13d458e477b85f2 0x15940d085689117 0x29dc60084f88343 0x56c0234895934a) (w 0x131414580d1004a 0x172c37b84610bf2 0x9633a8609086a 0x3f32023c1fb1041)) (q (w 0x1f12068c3eb07de 0x22420adc189031a 0x24aa410c98d0afa 0x372245ac95d02fa) (w 0x2e1c58d868d00d6 0x232620080af14fa 0x312246ac3e51119 0xf4466c48df946a)))) (q (q (q (w 0x1ca63948bbc91e3 0x18b638882df0c59 0x5f45ac8baf1949 0x23fe24c8c8691e7) (w 0x2af2480c105138d 0x209e007819d104e 0x387a394c7291bcd 0x2c1c27e49178456)) (q (w 0x24b61ca8db4924f 0xffc1f881850791 0x11b6266846c927b 0x13361ff83f11699) (w 0x253e38a89d51625 0x256619489ad1179 0x22aa220c44112b9 0x257e800886d0402))) (q (q (w 0x259e2c785a1090d 0x107a3cec5a10f39 0x19a464e441f8932 0x25d61f283ba92db) (w 0x148a4bcc21b205d 0x25f6379897b8a62 0x22aa4c4c1f50b8d 0x2a04767498f9c82)) (q (w 0x634352499595be 0x265e0fa85df0fda 0x267e6f18e6d12d5 0x363458d847d0ba1) (w 0x2403a90389347 0x269e15e8ffc80eb 0x22324d4c5750f6d 0x25a44b88945225e))))) (q (q (q (q (w 0x26d6553892312aa 0x13dc27589490859 0x26fe7708f029293 0x11024e3c31b0d05) (w 0x264c44988b3013a 0x2ee432c4441929a 0x3c0420349c98cd2 0x1134142426584ca)) (q (w 0x22c4e0444d8cfe 0x131c24c84c49383 0x267450188aa9397 0x237c5ba499d92d6) (w 0x108c36482e091bf 0x108c288843e85c3 0x4e411281ec939b 0x276e3359082939f))) (q (q (w 0x1aba171c5e305c5 0x177a2f1c6c30a2e 0x1b5c28549e3a0da 0xe636b80388a17) (w 0x41624f2c6731de1 0xff42964a0f832e 0x1cd633c87348a5b 0x3782012c4e30049)) (q (w 0x13c44a44a178cde 0x286e2138b4a9293 0x37e250ec6791a71 0xffc2054a298802) (w 0x124611084908817 0x34fa170c42b05c1 0x2a3484c4a378cee 0x298654690a694bb)))) (q (q (q (w 0x446a531c3ad207d 0x3c2ff4a6d8afa 0x24b6100892c8bff 0x1d2429c853134d) (w 0x10ac4e6407584ba 0x269e84f8b708857 0x40a24e6cee119a5 0x4246bc4a7583a2)) (q (w 0x29261038a489503 0xab2546c1f51b95 0x108c4a7423f847e 0x12a634284a8855b) (w 0x1c0a342c423124d 0x24c44a47038bca 0x10162028d1e912b 0xab2493c667185d))) (q (q (w 0x3c3b442ad884a 0x1da63348ec0884b 0x1a12254c4e90951 0x1c540144685884e) (w 0x124e2ba8492929f 0x2028c7b700a1 0x26b40ea400182fa 0x37624d6c0910632)) (q (w 0x272670a836b1392 0x2a461898735000d 0x39fa55cc41113be 0x4252562c3ef07d6) (w 0x129c7034ac9833e 0xdc3874acd8e1e 0xee4383856895a3 0x10f40048d5a8773)))))) (q (q (q (q (q (w 0x14fa383cd911b1a 0x29ec3744ae18d46 0x27ac26487750b92 0x25442845c99aaa) (w 0x1dd631b8cbc8dd3 0x12642404b0589a2 0x1840328d6a8903 0x2c8e13386ae9627)) (q (w 0xd82592ce3f1245 0x34ec40f43618d7e 0x156e43f855a965b 0x1d1c3498fe30d1d) (w 0x73a347cda70c96 0x6960d581a500b6 0x289a43fcfd30391 0x218a513c2750512))) (q (q (w 0x19f25a0c8790daa 0xa4c6a74b4b87e2 0x5f448f4b4d946e 0x39d25acc8a71286) (w 0x3b941614b6582fa 0x3ac481881d48587 0x2dc657781aa96db 0xd5628f83550d65)) (q (w 0x275a5bdc9bb13d5 0x1840d549d788c2 0x2e2e5d389629707 0x2bfe71a8b0315fd) (w 0x3c645d282ed103d 0x72c2ef4b0394e2 0x1a3c4934b9583ea 0x333422a84fe973f)))) (q (q (q (w 0x1a5634886950caa 0x2e9e78c82ed1749 0x293487584670c31 0x24b44364baf9efa) (w 0x186447c84b49767 0x2ed61eb877291f3 0x24325e4c22b0bad 0x15d44a94bb39766)) (q (w 0x22cc04e894c9797 0x1bc61d086f0979f 0x24c2088c1350221 0x2a3e547888507ca) (w 0x7225e9c6c51c71 0x2f2c4a141a5834a 0x2a6c1db870e9797 0x11542168a1b0d86))) (q (q (w 0x404a5eec5c30a7e 0x19fe341867f09a2 0xb8e31582e30c65 0x1d2444682111095) (w 0x1d2623f8c928c57 0xb8a5f8c4d11255 0x37025f9c5d3178e 0x92c3594bf58d82)) (q (w 0x150c2b48d69020a 0x302c28d8bad08fe 0xf4112815e97ff 0x300e5fa82e29803) (w 0x16ec2df84cf1ddd 0xda416b8720981b 0x103c206827f0e02 0x305e1eb90bc85af))))) (q (q (q (q (w 0x150a08bc44b022d 0x30a225cbad1d3e 0x19ac219841d212e 0x384427d86848187) (w 0x34ac2e246858b96 0x69c84b8a3e8b8b 0x19d421e87d10a5e 0x2c7401b85a31833)) (q (w 0x2a0c3e84c27915e 0x10f458d84c509c6 0x23f2616c8af0cea 0x309c21084e317f2) (w 0x42ea00ecc2d003a 0xdc2c68c278b16 0x38a400ec8af003a 0x223e0fd888e985b))) (q (q (w 0x223c4574c2f985a 0x22be36b890a911f 0x220c42081f91225 0xde40af41f9922a) (w 0x3b0c442437982c6 0x30ce757892102de 0x21aa5dfcbbf14fd 0x1942564c35872a)) (q (w 0x256610289589887 0x242a627c2051081 0x7ec4494c539f3a 0x434c3404c559166) (w 0x238626a88e098b7 0x2902630c31b0d01 0x1948514c87995e 0x32263be8a3f098a)))) (q (q (q (w 0x10342de81170b75 0x1d2c3c987d9081e 0x32361ea8751134a 0x21e442a829b12dd) (w 0x26041068211042a 0x327658b80369927 0x329e44b822110a9 0x18b2654c69919ad)) (q (w 0xdaa316c7150ca2 0x9f2658ce150946 0xddc1a2427d8dc6 0x3c6453383511dc2) (w 0x33262e9810a997b 0x174c21c8d5b1931 0x3b4c46c4ccf8cde 0x13945684cd38a26))) (q (q (w 0x42ec29f894f0d46 0x3d5c210843918e2 0x3c7a272c6690e2e 0x266427285a78b4e) (w 0x26041ea83d7112e 0x23f401b4ad1879e 0x1a3e3cf868e91fb 0x1e7e20889f31649)) (q (w 0x335e42c821510d9 0xeca446c20d1119 0x19bc6ef4835906a 0x338e4f7852c99c3) (w 0x32f2674cced1639 0x31744934cbd974e 0x2282493c6670c92 0x21341f04c4f989e))))))) (q (q (q (q (q (q (w 0x21361008205106e 0x317662782051ef5 0x10f4675c47d1439 0x1d145004cf1a146) (w 0x29409b81ea99eb 0x4841be81ca826f 0x157a67cc00f00e6 0x2441414cfd82fa)) (q (w 0x1af45664d018632 0x1bcc29c842c959b 0xb456c45399d32 0x10341898f9a95b3) (w 0x165c3884d058822 0x200e55488029a0f 0x2d7e3878b5f07ed 0x6ec298847113b5))) (q (q (w 0x172a551caa30a7e 0x2cd2688cee1166a 0x7d42e585c7185e 0x1b259ac5df02aa) (w 0x2e0423880771986 0x33b439d40778146 0xd0e12f83428e77 0x22ca429c8531cdd)) (q (w 0x4a41cf4b819a2e 0x27c439187830da6 0x3cc1ae82550e62 0x1e0e6cd8908873f) (w 0xaa41cf8b5b0126 0x49448388bf121e 0x1e0a18fc31f064a 0x1e2c3ab8783917a)))) (q (q (q (w 0x4941eb831f0766 0x1c741cd8130863f 0xec404680f3073e 0xa8c4d289c303aa) (w 0x103c69387930552 0x22fc48783d7063e 0x26943c142a9920e 0x103218fc1250f26)) (q (w 0xaa61eb831f0552 0xc7e34c8f870811 0xe3c18f86db0ebd 0x9cc62b830a873f) (w 0x242c28d8a5d149e 0x1bfc30b856f0abe 0xe7c48c86e10dfa 0x6c1a780e901f2))) (q (q (w 0x24543bf866d063e 0xca41c787210e62 0xa8c1ae8313064a 0xec4673840d053a) (w 0x29ec52b87930766 0x74c3a889a51466 0x184c48788bf0552 0x3e61eb89ad000e)) (q (w 0x3e478d85fb03a5 0x4f43f240f987ae 0x17541e442a9827e 0x15a46b78e8707fe) (w 0x17bc4cd431f8a36 0xc7c1ff83258e2e 0x4f415481991bca 0x1b5c00d86d5168e))))) (q (q (q (q (w 0x2a5c2ea86ae869f 0x3794192831e86bb 0x2d1c09e82a90332 0xc9636b801b0daa) (w 0x10346cc8ad12005 0xe7e36a86d70036 0x29bc44b868510a9 0xe7c10d820d042e)) (q (w 0xd9c30f87fd1362 0x78c20080071f52 0x173c1a7892f064a 0x11fc23d898b063e) (w 0x6646f2856d08c6 0x4e409e82a910f2 0x1b5c00d851b168e 0x215218fc6d51302))) (q (q (w 0x85c53788971dfa 0x1b544c0821b041a 0xdc2e3432583ea 0xd3e36b801b1b36) (w 0x11fe0c1809f03d5 0x4dc2eac6530fc9 0x1f922fdc13908fe 0x1a160c0866d8e7e)) (q (w 0x87442a847f0bf6 0xd3c5378215112e 0xc9443c8139063e 0x1b5c00d81f50daa) (w 0x29404f85d4864b 0x17ee36b801b0daa 0x1f92370cc1f125d 0x1b8466485d315de)))) (q (q (q (w 0x3e0c0d4857707aa 0x24bc7be86d70036 0x1a120d4c1670daa 0x17ec0f581a908fe) (w 0xffc38a8d9b12a2 0xd3c53786d50802 0x1a122fdc31f0272 0x366c4a881a90306)) (q (w 0x10041ff8715063e 0xbc3f241a98daa 0x1a1638a85d315e6 0xe140d984e52005) (w 0xf443c988970756 0x3dfc4dd83cf07aa 0x3ea487b89eb15ae 0x260436b801b1316))) (q (q (w 0x24bc471893f12fe 0x6ce00383190daa 0x2bcc383802f017d 0x7ac04581b30ba6) (w 0x29bc2fd88550352 0xffc38a831f069e 0x31fc19286d50802 0x6a609c86d70036)) (q (w 0x21547c18f1712a1 0x89410f8d9b14de 0x3df409c81a9044e 0x1c1ff892f063e) (w 0x340a0d4c6d50802 0xbdc231898b053a 0x40ec18c8fed13d6 0x254436b801b10aa)))))) (q (q (q (q (q (w 0x11fc33641b38daa 0x147c7888897194e 0xffc49785430a12 0xe2457f434f818a) (w 0xbd687b82f51efe 0x26ec7be834f0365 0xe7c3c98a2d14ee 0x1004003832506ce)) (q (w 0x6a443c83ff125e 0x1b5c00d831f0daa 0x35b433088548367 0x39dc17a85cf0632) (w 0x1b5c00d898b1f52 0x26ec18f8f7d1302 0xe7c3c987f51386 0x1004003832506ce))) (q (q (w 0x6a443c83ff125e 0x32647ea42f58daa 0x2acc17b826b053a 0x198442a903b0632) (w 0x29bc17a85d31ada 0x366c4a880370366 0xc7c4c086d70036 0xe7c3c989bb0e2a)) (q (w 0x1004003832506ce 0x6a443c83ff125e 0x14f46b741b38daa 0x118c58d42f59afe) (w 0x3ea473b861f12a2 0xbd42e785d31316 0x6c0d9813f027a 0x1c5418f8f7d0dae)))) (q (q (q (w 0xd9c1cf87930fea 0x24bc2008007064a 0x1b540d4887907fe 0x400c56883ae8367) (w 0x27ac17d831b0712 0x1b5c00d898b1f52 0xbde36a8007125e 0x22c17b86530d09)) (q (w 0x1e4c4dd89c30366 0x6a443c8367073e 0x10044978007064a 0x1b5436b801b07fe) (w 0x4f408581f28353 0xbde0d48c408367 0xc960c181810fc9 0x1f4a1a7c1a90e2d))) (q (q (w 0x8a42af8b0d1056 0x3ea46b785e10a12 0x7d436b801b125e 0x1b5417b898b08ce) (w 0xc94003831f1efa 0x19a40d9873f20ea 0x25440b3834f0cee 0x6c0f88d9b03e6)) (q (w 0x6ce0d486d50dae 0x29f418788c90d8d 0x4fc33a8b871b22 0x29bc2bb810e873f) (w 0x1b5442a8ca70452 0x37f2087c31f1efa 0x29dc08784d5012a 0xc7c7be8d990f26))))) (q (q (q (q (w 0x7d436a82f71316 0x19a40038991021f 0x4e443c834f0cee 0x6cc154839f12a2) (w 0x20121a7c6d50352 0x83e7c18a6f041e 0x1b5c00d80370b8e 0x2a6c36a892f12a2)) (q (w 0xd3c73481ef20ea 0x4e41548879073e 0x6a418f81b3027e 0x2a6a0d9c6d505ee) (w 0x43c003434f8352 0x43e3128f0912a2 0x26440d48c3710f2 0x43a1cfc6d5069e))) (q (q (w 0x264443c81a90daa 0x9e2087c6d5069e 0x7cc7c1895102ce 0x3df409c821f1b36) (w 0xbdc4c581a9063e 0x7d436a834f1322 0x43e087839f14de 0x1b5473b8a5315c9)) (q (w 0x40ec18e85c884f3 0x3c24330800710aa 0x38cc7428f7f1436 0x83c13c87fb17b2) (w 0x24bc58d8951006e 0xc9483a887900d2 0x59c09f81390552 0x264408781ef03e2)))) (q (q (q (w 0x6c0d985cf069e 0xc7c7be89810dae 0x1b5417b898b0352 0x3e0c6498f64821f) (w 0x1c444d8893d079e 0x18d43df892f053a 0x23e46fe8d55143e 0x198442a84d5063a)) (q (w 0x254401b800708ce 0x260450d86251e12 0x262c0d4831f1efa 0x43c04586d505ee) (w 0x6ce33d86d70036 0x24f47c1821520c1 0x2c043ec8e77053a 0x119c6de87b914ee))) (q (q (w 0x262c18f8f7d12a2 0x43c04586d505ee 0x1d32107c1b314de 0x2ec05b80b120ea) (w 0x1b5436b801b041e 0x83e08782f70352 0x2c41548b7d0fc9 0x3c2457240b7816e)) (q (w 0x36f43dc8b011cee 0x22c0d98a6f041e 0x43c05b895108ce 0x3df436a82f71316) (w 0x6ce36b801b063e 0x1b5c00d86d50ba9 0x1ecc30a8a1e841f 0x215400384d5063a)))))))) (q (q (q (q (q (q (q (w 0x22c04f80af04f3 0x18740528278864b 0x6cc2e78325041e 0x2dc4a884670116) (w 0x262c36b801b021e 0xc7c7be86d505ee 0x6cc54d90028367 0xd5449741b38352)) (q (w 0x2c045b488d70b9e 0x151c21784b90f72 0x1c15487e50a3e 0x22c05580a5013e) (w 0x43c05b895108ce 0xbdc4c586d70036 0x6cc7bf831f1efa 0x83e36a834f1322))) (q (q (w 0x83c42a84d511c9 0x3dfc1a789910c6e 0x2dc4a884670366 0xbdc4c5810f0116) (w 0x1b5445b831f1efa 0x6a05bc6d70036 0xaa636b82798ca6 0xbde26485c3133d)) (q (w 0x1e8218fccbd0035 0x32f439f88bb144e 0x98428284a3085a 0x1afc85d42618cd2) (w 0x1c5c0f28b570fbe 0xc96334851b168e 0x285c89684431741 0x2a64192439f8b6e)))) (q (q (q (w 0x44b413043258a36 0xdc70a836b199a 0x2b846384261864a 0x19a4567842d08aa) (w 0x1a8c63180d6875f 0x3e1c14786030fbe 0x1da41978e8089cb 0xe7c14784e50bea)) (q (w 0x29fc56a8f870cd2 0x9821cfcee10c06 0xe7c6f8836b083a 0xd3c3018bb91dc2) (w 0x98633486d70036 0x29fc2168bfd075d 0x398c6588bb90fbe 0x25b21a7c6030cd2))) (q (q (w 0x2a6a1cfce811cfe 0xe7c19783af8806 0x3e1c56a8ee1051e 0xeb436b801b069e) (w 0x320c21644e584c2 0x1b1457d8cc10d12 0xbfc5968e7320ca 0x1c5c6a589810666)) (q (w 0x1c5c20185c98cd2 0x324447e45d58cd2 0x129c344868b0bf2 0x2fdc3c945e18cd2) (w 0x29542078f831efa 0x1c3478283cf07e6 0x317473986c50bc2 0xcd4199832f05fe))))) (q (q (q (q (w 0x1c5c2ea856f0806 0x98445b8669075a 0x6c2e983131302 0x178636a84e50dae) (w 0x2d5c2b484391971 0x225c7be851b1336 0x3e40b3816d02fa 0x22dc19a8855040a)) (q (w 0x174c4c5898104c2 0x3dfc36a86d70036 0x1a2fac4e50bc2 0x17847bf85f521ee) (w 0x1b5c00d85d31316 0x178618986d509ca 0x7d410385c714dd 0x369c6b6842c840f))) (q (q (w 0x19a414e8fa90beb 0x3dfc3c38c711302 0xeb436b801b0baa 0xc4c13086d509ca) (w 0x41322eac0070bc2 0xda2fdc51b14aa 0x6c2ea85fb0e0e 0x1b5427289810dae)) (q (w 0xc022eac5e118e2 0x10f45c38d8d0d1a 0xf5c7bf43018cd2 0xdc45e85c91e36) (w 0x3df40be830112a2 0x21547398d73040a 0x175419a8333065e 0x22dc36b801b0bc2)))) (q (q (q (w 0x172613086d509ca 0x1e322eac3d71e35 0x17544d7838b070e 0x3df40be85e187ae) (w 0x3dfc13086d5116e 0x171c16745fb89ca 0x22f230ac6d503ea 0x1c4442a83cf1e36)) (q (w 0x32042168655150a 0x6c30a85fb0e2e 0x17244c086690dae 0x22dc7be817d18e2) (w 0x254413086d509ca 0x29ba2fdc6d509ca 0x132427481251e16 0x22dc33484c51b36))) (q (q (w 0x10f436a84e504c2 0x22c2ea89e68cc3 0x22dc7be817d0cc2 0x98427286150daa) (w 0x19b64e5842c8cc3 0x3dfc38b8c81060a 0x10f46c687070cc2 0x19a436b801b0bf6)) (q (w 0x31c436a84e51302 0x35dc0858568860b 0x1b5c00d83050a36 0x4145a3410b875a) (w 0x1f92182c51b0ad2 0x146c52e83051d12 0x1b5c00d85d30daa 0x81e1038c04860b)))))) (q (q (q (q (q (w 0x41943878107152d 0x10bc40d8f390d86 0x13ec537853f0a86 0x13241038855199a) (w 0x22dc0be8981075a 0x262c3e8895108ce 0x1b5436b801b0ba6 0x98408583051efa)) (q (w 0x1724715420789ca 0x3df430a89ae8bf7 0x139445b810b060a 0x2eba330c2610daa) (w 0x19843a88b01183a 0x17ec2f38547024a 0x173c33487d1040e 0xc1436b801b0ba6))) (q (q (w 0x81e27285c90216 0x17ee27282610c29 0x21545d78ccd1839 0x1cac3e7809315f2) (w 0x19a4257846716ca 0x262c2e78981116e 0xc147be86d50ba6 0x139413085c90216)) (q (w 0x6c10385130a12 0x1caa2e4c5fb0dae 0x276c26284630116 0x17244a8843d083a) (w 0x81c28485130bf6 0x6c08583051efa 0x98445b86690dae 0x42e36a84e51302)))) (q (q (q (w 0xdc103c43d1911 0xc145f6841c860b 0x3fda2e4c669006e 0x3e0c537816d191a) (w 0x49421c8cbb163a 0x98445b8b471336 0x15bc471893f12fe 0x13944c0810b0b92)) (q (w 0x17ee36b801b0daa 0x32ec53781fd1f05 0x1b5c00d8ecb1116 0xb3a30ac6d51302) (w 0x17ec0fa86150b96 0x22dc4c0810b0b92 0x6c36a826109ca 0x2c8c379410b8dae))) (q (q (w 0x1bcc13386b084c3 0x1afc130854284cf 0x99c2a142618a26 0x1bda133c5130d7e) (w 0x26ba272c60f11f6 0x66412545fb8256 0x2d1c5ab813f027a 0x88423f460f8a36)) (q (w 0x264c19488568c2b 0x19b2330ccdf0822 0x144c336c43d1b2e 0x208c29f46858fa2) (w 0x1a2e59186f48d13 0x99e2898e2304cd 0x146c6bb860f0341 0x10b41b0853e8d63))))) (q (q (q (q (w 0x14fc2f38aea86c3 0x1b142f383548d8b 0x2340ba46c58a7e 0x3bf2046c1d703a6) (w 0x222c2e546e1845e 0x19cc429470d8b8e 0x15bc5e8477f857a 0x1e0e2b6856908c6)) (q (w 0x118c3ec8f850ac9 0x59c0ea88dd134a 0x5ec00c45658f06 0x32c1b483e301e2) (w 0xeac20781d703aa 0x26c43ac873d14ae 0x15d42de87e30fb6 0x1ffa00cc0910632))) (q (q (w 0xaba065c033005a 0xdc21f1cc49146a 0x24c05a42db85b6 0x7fe0ff84f8816b) (w 0x21e239ec6751b39 0x26c45fd47838da6 0x157431a87d30d26 0xf5c2be8bb102e6)) (q (w 0x30e21180c28f17 0x1e360fa89b116c5 0x1ece33484e9040d 0x31023ffc99b0b91) (w 0x31bc58e8cb30052 0x19a429f852f0ffe 0x33543c140298b86 0x10e458e83050036)))) (q (q (q (w 0x19a443885c30052 0x1e341f28fd88053 0xbbc003478d8afa 0x2d47a888650fff) (w 0x1e3442c822310b6 0x13ec41b87b310d2 0x171c0fa887b0052 0xe3c35a8543024a)) (q (w 0x3e1c3ef8cd50cc6 0x217a3c6c8711ea6 0x150c5d68a611202 0x1e344358b1d0a22) (w 0x13bc27a8871166e 0x2ee45a044f58052 0x21c40148b3709ea 0x2f9c59b87028053))) (q (q (w 0x13d63248c7917d6 0xd5a381c58f0b91 0x34ec2a18bdd020e 0x38b427790650a26) (w 0x13d627a87030b86 0x217a381c8710052 0x29842a18bad020a 0x38b427785110856)) (q (w 0xa4438858f0b86 0x38b41e187828f1b 0xa44388caf1482 0xa6381878d0036) (w 0x217a381c6d70035 0x2fa3c1c1930e7e 0x218c00586530a16 0x117c062878303e6))))))) (q (q (q (q (q (q (w 0x217a3c6c3ff1e12 0x1e0c0f9878d163e 0x217a3c1c45f07fe 0x20dc1148c311b12) (w 0x171a3c1c3ff0f06 0x218c36b801b193a 0x65c0f780650162 0x21ea3c6c78307fe)) (q (w 0x201c58c8805a192 0x6c53b8071193a 0x218c36b80b711da 0xffc0e8886f10ba) (w 0x2c443484d50636 0x65c045806503c2 0x7862cf82f880e3 0x1cdc39c89bb0f32))) (q (q (w 0x2c6c43484d50192 0x21a2064c8630636 0x1bc06480951636 0x1be014887500da) (w 0x1efc4d88a5103c1 0x21a426a8095096a 0xc6c03784630c4a 0x1be431802910ea)) (q (w 0x135404a8dfd10d5 0x6c3df8869162e 0xc6c36b882b1636 0x1ac160887310c6) (w 0x2164038806f053a 0x20dc3c681f50446 0x21843c181971686 0xa443a83ff1e12)))) (q (q (q (w 0x300c01b8b2080df 0x115c1338d9105ea 0x19bc68485d3178e 0x32f2038c00f0012) (w 0x43dc43d80c9977e 0x218418d807110e6 0x1b5c78480b70036 0x744014887510e2)) (q (w 0x1c6431806f10ca 0x78660c8c27006d 0x21ea2cfcecb1639 0xdc43990c921ee) (w 0xc6c05b8b1b1a06 0x1b5c00d8f0910c2 0x1c40cc806900ce 0x1bc43281d110c6))) (q (q (w 0x1c0a038c02910ea 0x340c3814737962e 0x1cdc4358d5510e6 0x218458584d510c6) (w 0x184031883710d2 0x19404f80b1015e 0xa443a80710116 0x218a037c06f10ca)) (q (w 0x217a038c01b0dae 0x1b5c00d873f0ca6 0x1be0378863015f 0x81441b88710dc1) (w 0x194e037825310b6 0x17542b7880510f1 0x5f44d787cd0daa 0x14244358863024a))))) (q (q (q (q (w 0x1cde5d68e891942 0x10b458e84a10609 0x15bc60b82670c12 0x59c58b886a8e73) (w 0x22544ac80b508c6 0x103443488370f26 0x1afc1c78ba91c22 0x216c43886ef0dee)) (q (w 0x21d4038865300de 0x170c43283d70052 0x38441948836816b 0x2d42fe826717ca) (w 0x21ec39c85c30992 0x194c43288710192 0x2d6014887500e2 0x99e50d85d31901))) (q (q (w 0x2d633b80b51681 0x163c0f090a3006d 0x26ec83c47398b42 0x118c3c9863518f6) (w 0x204c25a906318c2 0x20dc6d48d010f7e 0x2ea42648e1110d2 0x99c43c87390b86)) (q (w 0x21bc433885d0192 0x1c4329873710e2 0xc6c037885b10ca 0xa443a80b510c2) (w 0x21ac0928b4684cf 0x21aa39bcf3115be 0x1f44092851b135e 0x269439b88691b36)))) (q (q (q (w 0x99c43d8ce70f26 0x216c05a88610636 0x1c4329886500de 0x338a038c02910ea) (w 0xaf474886730d6e 0x103c43980070626 0x295c3c98b0f1bce 0x94c0e98751134a)) (q (w 0x146c5a38591024a 0x216c01488751d12 0x2d62b7807100de 0x21e42d180250d09) (w 0x218c36a8c190cea 0x21ec43880b5006e 0xe601c8862816b 0x2d605a826780de))) (q (q (w 0x383c511852d0bfd 0x118c4348995000e 0x2c5c2178433024a 0x266c28d8b47163a) (w 0x2164129816f10d6 0x1c4037885b10e2 0x138c182465382ce 0x164469580370cea)) (q (w 0x2d41338653060b 0xc1442c40b590e2 0x21c443d80b507ca 0x2d41f288590106) (w 0x321a05ac87110f6 0x99e05a858f10e2 0x10dc0548c3f12cd 0x5041198009163e)))))) (q (q (q (q (q (w 0x138c47a8b15147a 0x29042c78267006e 0x1bc43880b50b4a 0x218c2b087fe8153) (w 0x21a45f681a6816b 0x2d442d426790e2 0x7d4014887500de 0x2a42e182670b8e)) (q (w 0xa6037803900e2 0x13e201cc59f006d 0x1402037c09302ae 0x1c6250909d00f2) (w 0x6a03cc675040d 0x15cc52f40a999c2 0x37fc42f40b58ae2 0x12420abcef71862))) (q (q (w 0x7d40ab420799f2 0xc16566801a84cf 0x10de43180af2001 0x72c27cc0370e05) (w 0x7d4431843700e6 0x2ba21bc4af0aa6 0x400443184370306 0xe3c31a8c5a815f)) (q (w 0x25e418d8037174a 0x182c43a801b1d6e 0x4004107810b0dae 0x4004200886110c6) (w 0x3a9c1e784af0aa6 0x99c05783f507e6 0x335c82a8b252002 0x7d4588886d2002)))) (q (q (q (w 0x2ff42e985f4815f 0x124c3c38873053a 0x1b5c43a801b0636 0x21841eb820f0216) (w 0x1c541ff8401164a 0x21c4057887b04ce 0x21b48008cd710c6 0xab434240af9622)) (q (w 0x218c285867502ae 0x9842164267815a 0x272c03f8d4884c3 0x10cc2d842ad89c2) (w 0x21a221bc9d5085a 0x400466b80af04ce 0x2be0fa8b1110da 0x7ac28e80a510bd))) (q (q (w 0x1c0a133c45f0a86 0xa646ed44e18e92 0xc6c03a80dd10ea 0x2443d90f70626) (w 0x10ac103450190e6 0x1cc27085010b36 0xffc5928267013e 0x28a443081570e2a)) (q (w 0x218c057886b030e 0x7d4588900119ae 0x165485d426790da 0x35c400d44e18b32) (w 0x210404989088a03 0x215404989508a17 0x16562c786408127 0x3e5a2ccc12b0051))))) (q (q (q (q (w 0x163c2b445b18bca 0x17d6359801a8bcb 0xf661ec83490761 0x6a320cc290035) (w 0xdc5d24653940a 0x16562d085948ce7 0x3bec39d80371e65 0x1682359c01b0b43)) (q (w 0x94c0aa888f03ea 0x2b541cf45a18bbe 0x342c80a46b7880e 0x1cde6168f328e07) (w 0x1ce641d8201106d 0x1ce410b820510b5 0x5f41eb83b08e73 0x1d260508b968e77))) (q (q (w 0x25320fec1fd0ee9 0x29cc00d46e98dd2 0x1e362e98bf48f07 0x6a28dc51b0035) (w 0x1b0400d435386a6 0x1ab6356801a8d83 0x6a355c6ab0035 0x174c00d46af8d5e)) (q (w 0x20164f7801a8ba7 0x6a2e8c6990ba1 0x1a8c00d46a98d52 0xd6634c83588d47) (w 0x6a291c6990a45 0x1b0c00d46bd8d7a 0x144e289801a8d87 0x6a28bc5170035)))) (q (q (q (w 0x147c00d45218a42 0x1a9e353801a8a3f 0x6a35fc6bf0035 0x1a6459c481b962e) (w 0x20de5d2801a9047 0x6a429ca1b0035 0x26e400d48599512 0x218634c8c6e90bb)) (q (w 0x6a433cbb90035 0x16dc00d486f9902 0x137e26f801a8b6f 0x6a438cbbb0035) (w 0x236400d488b913a 0x22565f0801a911f 0x335241fc83f0035 0x2ff400d489d8d32))) (q (q (w 0x22ee45d801a916f 0x32ba464cc7b0035 0x266c00d48d78d32 0x239634c8c9a91b3) (w 0x6a476c6991959 0x2fe400d48f598ce 0x23ee481801a91f3 0x6a47ecd770035)) (q (w 0x370400d49039ae6 0x25e65ef801a92cf 0x6a4c0cd4d0035 0x1a644e6499b9a1a) (w 0x158e34c8562935b 0x6a4dccd470035 0x387400d49cd9c76 0x27be538801a93d7))))))))) (q (q (q (q (q (q (q (q (w 0x6a4f8cdcf0035 0x3a1c00d4a059d12 0x28a6703801a9437 0x6a51ecd6d0035) (w 0x35bc00d4a719d6e 0x29f66f2801a94e7 0x6a22bc4570035 0x2d1c00d4a899d96)) (q (w 0x2a66642801a952f 0x6a559cf190035 0x39ac00d4a6794ce 0x5c60b8801a959b) (w 0x6a567cd030035 0x1a647f24ad19cb2 0x1b7634c86dc95c3 0x6a572d0650035))) (q (q (w 0x109400d4aefa0fa 0x102634c8408884b 0x6a01bc0370035 0x2bac00d467d8cfa) (w 0x2be6605801a95d7 0x6a1cec39d0035 0x42ec00d4ad595aa 0x2c567a1801a95ff)) (q (w 0xbf23a6c74d0035 0x1a6433142fd8d32 0x2c5e34c8de88cc7 0x6a53fca7f0035) (w 0x272400d4a17942e 0x25f634c897c9393 0x328a132c2650035 0x178c00d4b218d32)))) (q (q (q (w 0x268e34c89a28bc7 0x6a4bdc69912f5 0x7400d48199032 0x2c8e5d3801a803b) (w 0x6a596cb4b0035 0x2ffc00d4345868a 0x2d0664e801a9673 0x6a5a3cbf30035)) (q (w 0x2fd400d4b4b97a6 0x2c0e581801a96b7 0x6a1a8c3510035 0x300c00d435586aa) (w 0x17262e4801a96fb 0x6a358c6b10035 0x333c00d45a78b4e 0xc96192801a972f))) (q (q (w 0x6a1aec35d0035 0xbd400d436186c2 0x1a2e345801a85eb 0x6a342c6850035) (w 0x334c00d4ba199c6 0x2e9e63f801a974b 0x6a1a7c34f0035 0x183c00d4bafa152)) (q (w 0x1b16362801a8c1f 0x6a041c6990105 0x78400d44f589ea 0x167e2cf801a83c3) (w 0x6a064c0c90035 0x1a6403840398072 0x986130801a80e3 0x6a270c4e10035))))) (q (q (q (q (w 0x1adc00d46738ce6 0x16862d0801a8d33 0x6a35bcfbd0035 0x33a4799401b8f1a) (w 0x17741eb8c5a8f1b 0xf225d8c96b12e2 0x35ea024c9b90092 0x146c55e49b98802)) (q (w 0x2ee628f8542957b 0x5cc2be83dd1dfd 0xcc419680109777 0x207667f881c977f) (w 0x2c6c4dc806b0e69 0x14245b240bb8176 0x22ac4e286808e6b 0x113434049c59166))) (q (q (w 0x2be10d80ae889b 0x2e3a5e8cc312081 0x1b5c4824b8f89a2 0x2f7636b890c97a7) (w 0x24225efc6d71229 0x2f86489891520a2 0x1dba0ecc09b03b1 0x2c5a3b7c3e50b0e)) (q (w 0x2102138c44304e2 0x88c7244be78536 0x126459c8b6097d7 0x220a59ccaf90a36) (w 0x24342d28b61841a 0x24325f6c8630436 0x244410a821117ce 0x24325f9cbed17cf)))) (q (q (q (w 0x2fcc44185a5043a 0x11fc1758a4e97eb 0x2f2602281391792 0x7ac06f80731ca9) (w 0x24445e48c6497ef 0x16945fa884105ce 0x7d45f68bf31106 0x244414d82e69793)) (q (w 0x51c3f98a4e97db 0x33e067809f014a 0x33c5f9c13903d5 0x352c771816297eb) (w 0x60c0a38e551b8e 0x244408e8ccd17ea 0x34d4147815c97eb 0x12441f983f51caa))) (q (q (w 0x33c06e8bf5039e 0x51c0da8c0082bb 0x5740398e5503d6 0x395460040cf819e) (w 0x2fdc0398147036a 0x57a067c0cf01be 0x29472a8a4f0232 0x34d2067c0cf013e)) (q (w 0x10c0a38f911f4e 0x7d45f680cf007a 0x2f9c44140cf9792 0x2d8443140cf819e) (w 0x1a1c486415d819e 0x57406788630436 0x24320aecc4f019f 0x21040ae821d0dda)))))) (q (q (q (q (q (w 0x3554489415d819e 0x21040ae8d0e8d0f 0x14bc63140cf819e 0x218c3c68f331c0a) (w 0x33c0fd88a1041a 0x2434108884103ea 0x5764888883042a 0x58a106c1f517e5)) (q (w 0xb9c10681831caa 0x5740fa89111d42 0x27c0528a4e841b 0x83408c82e716c3) (w 0x594488815d1d42 0x3bf4173420d83ea 0x37c6668ee29793 0x4dc5274be781ba))) (q (q (w 0x39540af8119036a 0x4de0ae807303ea 0x244409b8ea105cd 0x244477e413782ba) (w 0xfe20dac15d03ea 0x394c8338bed85ca 0x3bdc0c180dd07fe 0x6d41738e55013e)) (q (w 0x4dc0ae80cf03ea 0xb520a8c20d02a2 0xf5c72f8c5b0f92 0x7ac4828715030e) (w 0xb9c205847f03e2 0x33347088d35122a 0xc4c14784c913aa 0x246c48880dd01be)))) (q (q (q (w 0x4dc106838f019e 0x5440af811d06f2 0x2f2209bc15d03ea 0x464488813716c2) (w 0x5740fa815102be 0x46401b81c6826f 0xb9c09c8b61152e 0x2b40ae81f50da6)) (q (w 0xb9a0a8c91905ce 0xf40ae8151028e 0x1fda0a8c137019a 0x244c48a863708ce) (w 0x8361768aa90d26 0x34d41d0837f0de5 0x32ec24d890b041a 0x7b483381c70e2a))) (q (q (w 0x46447588c11212 0x27c05681470266 0x5441738b610156 0x33c48d81f51222) (w 0x10c01e804502ba 0x33406980d50116 0x244406a85c5026e 0x4dc022815d03ea)) (q (w 0x2444750815c8157 0xb9c0a38bf2819b 0x4dc01e815d03ea 0x34aa055c0cd0156) (w 0x4e42e385cb13ee 0x7d4488821d121a 0x313c055884102ba 0x244437040ab8156))))) (q (q (q (q (w 0x6d410b8840819b 0x4332067c0ab10c6 0x116c59340d391ca 0x15bc6958a5718da) (w 0x132458c85c71012 0x33c10d890c81ab 0x337a055c0ab10c6 0x69a067c0ab06ce)) (q (w 0x14fc64481338a26 0x2444204843d0cea 0x54604a8d54826f 0x138c0aec409006d) (w 0x171c2e58d2b0b22 0x23aa0dac2231222 0x244c06a831d1e12 0x246c06688411192))) (q (q (w 0x171c79a89150dda 0x6d448882230b96 0x3cd459e89790cba 0x88c48886ed0b8e) (w 0x3542db90e481ab 0x34ac6d1845b08aa 0x88c2e58beb0b8e 0x1bb406940d59222)) (q (w 0x88c0da85cb01aa 0x368c2e340d39222 0x1bbc19480ec81ab 0x2ea429889150de6) (w 0x2ac48887d10f66 0x1ba076c5c30992 0x42fa0dac9a514ee 0x2412106c5fd0c06)))) (q (q (q (w 0x3fc48d8dd719be 0xeac19488eb122a 0x974147828b0822 0x83437b80d7071e) (w 0x24240da8793100e 0x171c264822d01da 0x33404185c31082 0x228405589110812)) (q (w 0x1afc5d4408381a6 0x345a16ac5d312ce 0x324696891b0992 0x9469582d51226) (w 0x20c48280ab1222 0xb5648a80cd1082 0x242c25a85911969 0x1e4c0b3817d14ee))) (q (q (w 0x2ac1eb8ce712b2 0xca426a80d31142 0x246c2d2831e85cf 0x334420808305ce) (w 0x34c45080cd0a16 0x241448a82d51212 0xb9e14780d685ab 0x38b221ec591006d)) (q (w 0x244423fc43d10ce 0x171616a80830a63 0x34b4272860d01ad 0x13a6274866b07c2) (w 0xb5648882d50b8a 0x33428545c5826e 0x34c45080ab13ce 0x2102306c5c5120a))))))) (q (q (q (q (q (q (w 0x15a40b388bd019a 0x34c45080ab0a36 0x183448580830b22 0x171a306c5c51212) (w 0x33c116865d887a 0x20c30689a50f26 0x33e48285c505aa 0xc4c1948f251229)) (q (w 0x1e4c20689fb079e 0x279c39789a51226 0x170c59c890b02fa 0x242448280ab06ce) (w 0x1714066850b1082 0x20c2d280d31142 0x244416a80cf1236 0xb5411685c685ab))) (q (q (w 0x33e067891b0b4a 0x24440418da30879 0x1dfc65f42d58b8e 0x4dc2c8815c887b) (w 0xeac0da87928b8b 0xbbc2e188eb0992 0xd9c48485c50156 0x33c06988a1026e)) (q (w 0xb5411680cd1082 0x13a40418531019f 0x210216ac911019e 0x3b6066813701da) (w 0x244407680251a55 0x2cac85f4025826e 0x6d43c988070822 0x34c45080ab019e)))) (q (q (q (w 0x9448484d50652 0x33442082d5122a 0x3362e9877e804b 0x52067c10b1ff5) (w 0x85449140d38422 0xcbc75940ed910a 0x1d9209bc25d1c2a 0x26cc24342118012)) (q (w 0x10dc26087150ce2 0x10b421980ad13aa 0x10de6a4853e85ab 0x2aa274c13d1acd) (w 0x86c44645318dae 0x17944f145c584ce 0x14040838a968c1b 0x2bfa3b2c8fd0ddb))) (q (q (w 0x1dfe488851b16ae 0x1ece0cf8a051335 0x222c3bf47c98eca 0x1ecc2b4477f8f92) (w 0x1dfe28d87650efe 0x28145278105152d 0x146c57c856900d2 0x1f2628d87d08f67)) (q (w 0x12523fbc5d30efd 0x386c4508915064a 0x20c43ac8a1116ea 0x2ac37f8c8b1066) (w 0x242454b81250ade 0xf7458e890d0f92 0x295448d8cbb1106 0x1ecc48888d90872))))) (q (q (q (q (w 0x20c66478918864b 0xf7419286b50d16 0x15bc28d80ab120a 0x32ec44185e7152e) (w 0x295448d8b1d121a 0x244446c877f0872 0xff418843258f66 0x118c032899511d6)) (q (w 0x22845278bdb14fa 0x17c4192817f0bfe 0x1dfc28d80ab0fee 0x49446c842f140a) (w 0x17bc3e48909152e 0x32c2188c77f11b2 0x63c5274325866a 0xc3c31145ef8316))) (q (q (w 0x5410e88d28be3 0x1f7c1bd839e843b 0xcbe199832f1f0e 0x1dfe4888ee121c1) (w 0x386a3d9c5911c6d 0x18dc7b547c98ade 0xffc35c47f78aea 0xa6e3bf829a8d73)) (q (w 0x28c446d06f11a5 0x35042de48bd8fda 0x30c4ec89da9183 0x275426040c38efe) (w 0x5f459748e58146 0x268c3d0868491d7 0x23ae47589ae91fb 0x71a488c5cb12bd)))) (q (q (q (w 0x248a4bcc05f00d2 0x23924cdc95511d6 0x8ac35248e58efe 0x268e585840e8d4b) (w 0x26ce4258f6f0b79 0x131c26484631181 0x2306016803515b2 0x19c467885d31afd)) (q (w 0x23024ecc53d0276 0xcc05449e38aea 0x4244ec81410a7a 0x266c6198ca493b3) (w 0x8e40428aa71c4e 0x142409280cb0356 0x118c0a080090432 0x216084897b13a6))) (q (q (w 0x22ac4548e411181 0x212461a8ede8197 0xe5454a41ab9216 0x215c11cc0910632) (w 0x21b2460c87b1236 0x278c486884b0472 0x1c06581ab1182 0x132455689d3010a)) (q (w 0x864016877d098e 0x19c428481250282 0x14cc213810912f6 0x14f44ec88610a5e) (w 0x16f457a8f38810b 0x1dfc1c781bb14b2 0x243400c891a8197 0x32c48788bf120e)))))) (q (q (q (q (q (w 0x1e4c3ec8319152a 0x2a2c0eb84c9134a 0x6633882f30122 0x11f42de89c120ed) (w 0x132400a884b1ede 0x42ac0038a8b0032 0x24643084270ce2 0x32e2de87cd1245)) (q (w 0x13243ec80191365 0xbcc80f8a8b134a 0x15d447940198ce2 0x33ac4698a39118a) (w 0x19c40488019000e 0x664578861084e 0x64048caad00f1 0x24200ccfbb10c2))) (q (q (w 0x4ec3f6801913a6 0x4244bd8125010a 0x14f44ec88610a5e 0x96412d8ae08033) (w 0x42409d808584ae 0x246a048c77f13b2 0x19c44f181ab8dae 0x276428488af17ba)) (q (w 0x6ee08480910282 0x6ec6c686210e15 0x2440a0802d098e 0x14bc084897b0ce2) (w 0x332c29e89d910c2 0x6ec048895e8377 0x19c429e801913a2 0x75c74e89c48033)))) (q (q (q (w 0x1f8c3ee8759154a 0x166c109899d0b7a 0x9ac13a825d1556 0x18bc3d0856f0c6a) (w 0x18c58980070ad6 0x11e43388ceb00c2 0x2d442648af10116 0x92c31940918efe)) (q (w 0x276c4ea8091048e 0x2bc423c8b51005a 0x49433880190a22 0x663bf853d0212) (w 0x1744048cccb1b19 0x1c1a0ddc0190a36 0x174429e81bb143a 0x2420ddc0190a36))) (q (q (w 0x146c2e881bb08f6 0x1e8433640918032 0x14f46448ccb0b46 0x1bbc05b41bb8cea) (w 0x19b422d8b870d46 0x2da109c5130cea 0x9d42f4828b0dea 0x8e61e783ca8433)) (q (w 0x390445c8ff5161e 0x202405b883714ae 0x10b434184a30942 0x8642fc87a10bfa) (w 0x364474e86a90d46 0x18405c8063000e 0x6ec00482130116 0x144c20e89d51166))))) (q (q (q (q (w 0x22c445080910212 0x322426488ab0032 0x389c3bf86750a7a 0x258c47589308173) (w 0x242c47589048427 0x118c3f682198dae 0x36441808a1d1002 0x2a746ad84ed0ba2)) (q (w 0xc0643084270cea 0x1b740088ed90de5 0x364433a826f0bd6 0x862137c77f0066) (w 0x1a4352826f0bbe 0x2ab405184c708c6 0x50433a8a9d0602 0x14240928d5b0066))) (q (q (w 0x1744084897b0172 0x14bc29984270032 0x866048853d10c2 0x9be0fa89790bbd) (w 0x642e882191b19 0xa241a186228433 0x20041fe8afd11fa 0x19d4644818d0166)) (q (w 0x1bd47bd43018efe 0x9d479e828b1082 0x400a1a1c26b0bd2 0x54c55286f3138e) (w 0x1640eb81c70eaa 0x17e447e85fd0116 0x36443518b0d0686 0x32242648301000e)))) (q (q (q (w 0x1a9428980c30cea 0x4240048141031a 0x49429e80b90432 0x1a9c5988d6488f3) (w 0x15ac03483cc8ad7 0x10b40d1804501c2 0x11c4035805f0e2a 0x275405188e50296)) (q (w 0xff413a414b8efe 0x594354828b079a 0x1ac22d845d170e 0x24263868511fa) (w 0x8e20d1c6751912 0x36445858a070d52 0x68c04580b300c6 0x144c0618009046e))) (q (q (w 0x68c0308b448347 0x49423c814b0cea 0x30c05c80190122 0x50429e82190a26) (w 0x17e2030c1090012 0xbbc35b82750d8e 0x48c12f86751912 0x48e28980c30012)) (q (w 0x6340e5805d0795 0x1c586834280bb 0x23f40458a068297 0x2c3402e83cf0296) (w 0x1c6c886a90d46 0x2433a8c890602 0x123a02ec5130186 0x53c091805d13aa)))))))) (q (q (q (q (q (q (q (w 0x14f40928061029a 0x50410c85130172 0x1763bf81090012 0x1cc11590731505) (w 0x1dfc4ea80a311ca 0x1ac35483ca80c3 0x2cb433a8b1b0422 0x1e425085ab07e2)) (q (w 0x1dfc0c685130012 0x32243d08b288247 0x280c135877f0cea 0x22c0598007161a) (w 0x144c06180610246 0x16b4250807880c3 0x244092805d00c2 0x14f410c85130172))) (q (q (w 0x17608480090282 0x29fc7fd87cd1ef9 0x128421685ab08b6 0x14242b786751912) (w 0x2872030c77f0a26 0x407c2ac800708c6 0x1f8c3ec8759145a 0xf6c39040b38196)) (q (w 0x2c3c04682810646 0x2a9452b8c3d1632 0x1f743ed900b0eb2 0x16f4652831f0fc6) (w 0x2124490895d1efa 0x23344ab895b12aa 0x13244ea80b3126a 0x30c28486751912)))) (q (q (q (w 0x3dba046c77f0a26 0xc7c4ea89631a2e 0x25747be86751912 0x30c4ad89551242) (w 0x174030808d0a26 0x6404880b90432 0x2ce3bf81250a7a 0xc741da83891081)) (q (w 0x2eaa065c68314c6 0x32c48a89870712 0x1dec135873d0bfa 0x1c0be8b1b0116) (w 0x28cc5528777143a 0x23ac3a8875508c6 0xc7c49840cb935e 0x48e4918ffb0aea))) (q (q (w 0x23ac065846311c9 0x30c28480b30246 0x174030808d0a26 0x6404880b90432) (w 0x1e200cc1250a7a 0x10b200cc0190992 0x2394238805f20e6 0x1763bf89d50146)) (q (w 0x50400c81f50fda 0x144c29e81090012 0x86428981bb0432 0x69c07284c08033) (w 0x121a02fc77f0a22 0x2c6a030c4c1101e 0x17c03084dd090e 0x17e00c853d0b46))))) (q (q (q (q (w 0x39e42918ba11189 0x8b4297872b017a 0x172c2e181f50462 0x2d4425f88cf08c6) (w 0x504045853d0a12 0x17c338802d0f22 0x2f2030c1090032 0x18427584bd1d36)) (q (w 0x42401682470496 0x212030c05f0032 0x13140d385130212 0x14f403080190ce2) (w 0x92042c77f00be 0x13ac119808d8dae 0x144c042813b0b8e 0x131c27181a71506))) (q (q (w 0x17c3388061098a 0x17e3bf80190a7a 0x1dfc0d384090a25 0x171a030c01900f2) (w 0x144c297897d02a6 0x18403c81a70a22 0x17c00481410032 0x52200cc77f0212)) (q (w 0x6433c81a70a5e 0x1dfc099405f8efe 0x2162e88d9080c3 0x69c2978341187d) (w 0x212048c77f0032 0x17c00c8091027e 0x31d202fc07900c2 0x10b44b88675105a)))) (q (q (q (w 0x43c2b78513063e 0x28b43fa85590dae 0x1dfc2848ab90f26 0x21636b851280c3) (w 0x25a4030896b0186 0x11f4238806b12aa 0x14f42748a4708f6 0x24344368395027e)) (q (w 0x17c00c8109095e 0x21420e406188c6 0x246a042c77f00f2 0x16fc2ba84950026) (w 0x4e5ec8a110ab2 0x1e6c20883ab1521 0x132427688410026 0x11ec03584c51216))) (q (q (w 0x4fc29e8a4f0162 0x640848509095e 0x184042866b08c6 0x293c1ca885e8027) (w 0x4fc29e86f31546 0x424009838f06ce 0x4fc85140138032 0x36c86140858032)) (q (w 0x2e1c6c8845b0176 0x28e52289188123 0xa2c6e180b72006 0x2ce264800704ea) (w 0x1a1405984011aa1 0x23f404885d10d46 0x2c40e8867500f2 0x2c644088ef280f3)))))) (q (q (q (q (q (w 0x1a423880788123 0x42409f808508fa 0x4c030805f0032 0x35fa009c0190272) (w 0x92a030c4c7005a 0x184263802d0162 0x14f459981090cea 0x1c1a009c0190026)) (q (w 0x25e2030c9b90496 0x139c16a8a830a66 0x272c23d8b110b8a 0x17c29e84c7098a) (w 0x214058801303ea 0x6409c877f0032 0x136c04840138cea 0x17e1ae81c48033))) (q (q (w 0x242c4828f0b1235 0x1e645080ab121a 0x72a042c523006d 0x1a3a03dc07b200e) (w 0x10b2048ccc50efe 0x1dfc52040b18efe 0x2e63bf8a548167 0x2dda05dc77f034d)) (q (w 0x1dfc59b40bd8efe 0x32e3bf885c8187 0x4206dc77f1781 0x1dfc00640118efe) (w 0x3963bf889c801b 0x3042087c77f1871 0x1dfc65d41238efe 0x5263bf88f48267)))) (q (q (q (w 0x207a0a5c77f18c9 0x1dfc21f414d8efe 0x68e3bf8e1082a7 0x3aaa0d3c77f0e81) (w 0x1dfc57041bb8efe 0x8663bf8c968423 0x2bfa119c77f0739 0x1dfc58e42378efe)) (q (w 0xa063bf8d2a8473 0x1d12145c77f1999 0x1dfc0e043018efe 0xc8e3bf83e08383) (w 0x3f821a0c77f10ed 0x1dfc4ea43438efe 0xe263bf8e8086bb 0x2c0a1a2c77f0689))) (q (q (w 0x1dfc7ab439d8efe 0xf6e3bf8694876b 0x3bf21f0c77f13ad 0x1dfc370441d8efe) (w 0x10fe3bf8b9e885b 0x33d2238c77f0b91 0x1dfc1b044798efe 0xe7e3bf839e86c3)) (q (w 0x1c32243c77f175d 0x1dfc29c448f8efe 0x3263bf80c8892b 0x13d225ec77f0f19) (w 0x1dfc0f044bf8efe 0x13063bf86b283c3 0x1382130c77f04c1 0x1dfc01c44c58efe))))) (q (q (q (q (w 0x131e3bf859e8073 0x3cd226ec77f0d31 0x1dfc2ca44e18efe 0x139e3bf8bbe89c7) (w 0x352276c77f17cd 0x1dfc23f40d58efe 0xb563bf82d488ff 0xcba27ac77f0be1)) (q (w 0x12844d3432f8efe 0x24633380908a73 0x1eac2b5cb9b0819 0xc5c4148793080a) (w 0x277c1c38906880b 0x26ec3ab879303ae 0xe3448345958ef2 0x2a541c28906871b))) (q (q (w 0xc6c2ca82f9071a 0x3e1c1c78fac871b 0xe3449d86d5127e 0x1f440098d9a871b) (w 0xff4085891c8b2b 0x11fc49b459f9536 0x2741c685a10412 0xffc1a788a50626)) (q (w 0x1b5438b891d127e 0x1c334810b0dae 0xe362ca89330b3e 0x11fe20c841719f9) (w 0x24da2cfc3ff1b89 0x8141048845083a 0x10760fa88a50b42 0xf7c226417f82fe)))) (q (q (q (w 0x201c20784110542 0x1ff43fa89b11056 0x106c20b8b690c6e 0xe3449d831b118e) (w 0x165449943df8daa 0xffc45285610b47 0xe3449d817f0e2e 0x21120bfc8ef0dae)) (q (w 0x25449b84c90372 0x12e44d084b3114a 0x6e620b84151d9e 0x19cc44a8597046d) (w 0x2c0430c86350e16 0x105c35e81b90f72 0x172a0dcc9330836 0x268425989370992))) (q (q (w 0xf7c3fd81f50f7a 0x24e40dc894116d2 0x24fc33a866f1266 0x10540bf86d70daa) (w 0x24ec477841b082e 0x6e44a0417f871a 0xc6c0bf891d21ee 0x6e61c6893b11de)) (q (w 0x1e1c058829d1b4d 0x22dc2e98941107e 0x6e449c866f02e2 0x1b5c36a893f0636) (w 0x2474477838d1276 0x5fe2d184af02fe 0xadc5a683891ccd 0x33415e81711532))))))) (q (q (w 0x3362e9867707fa 0x24ca0dcca5302fd 0x4943dd8d9b1342 0x107423f88eb0f9e) (w 0xff4200891d114a 0x106420b84150372 0x1b5c0bf838d1276 0x179c53f89408373)) (q (w 0x1ee458088d916d2 0x24e42ca89331342 0x10541fe87650ba6 0xe3449d841b082e) (w 0x24d436a893f02fe 0xdcc6d70372 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,492781045625923436016862688577876807376910),(2,36271648783038509220282407),(3,1425454),(6,98967590600839),(8,98967590600843),(9,14161666199),(10,657604719695413264),(12,309519165923789312967666040849),(13,136904969724018),(14,1013431422797365278),(17,127242025229758921382625287),(18,15100780598),(20,15100739608),(23,130857051480199),(24,626468389049454893913838141578),(27,121510666289266),(28,1013431426220671090),(29,1139543212648267957),(32,7416311777694326096007),(35,1441184320109928477),(36,57430913249735948511527026),(40,145656971797817566969107077688709546737681),(41,454634856505781752285016908601761049657410),(46,64080706283422559432220811),(47,337596832168721092880947284593567616565362),(48,932332543839125638),(55,100955857835763100998164497),(56,616566683415326498249984049267),(58,53199119357152700186869899),(59,8781587041621451612299),(60,623989487689348250317785317398),(61,507612241893141447603477659787),(64,9334975841487306236045),(65,123705595158582),(66,8154442781860782784658),(67,515044717463179285298995609736),(68,1292595219489218592),(70,15100780659),(71,102815008792729),(72,1085496717980836020),(73,9150512881256066441231),(76,1002758937318736161087940681743),(81,74957570217160815134760992),(84,129205905178738),(85,442401),(87,1008889885925007393),(88,14228750536),(89,139103322218696),(90,117269494288334069109948482),(91,16643448862),(92,139103053766856),(93,123709286916303),(94,7785453852792479875210),(96,86441110935733452277014553),(97,132506252378321),(99,111225787599529900205940815),(100,139104932864114),(101,9298276035064046960754),(102,1080993115735974002),(103,136355616604215),(104,9335133469124001595504),(105,5387097863744825597981),(106,123708950970525),(107,136904768290968),(109,9298280541963685699792),(114,1135044011470069875),(118,1008908581581832225),(119,9187577489144211177504),(124,37782879731918907835105297),(125,127242468005662085500534803),(127,139104932995241),(133,16173719607),(135,9335174027361318961352),(136,7748434236364347834515),(137,703177750965524787600633831443),(139,25942769225122153660669548427196984680334556897306),(145,76473745650166570851860680),(152,14462490561363849658374),(153,121510733349021),(155,1121528814205943981),(163,716158662817660982),(164,9150666053676546179186),(165,139103053611165),(166,98968060395688),(168,264946674421302480245042307089),(169,1139531116342476954),(170,86871888756769),(171,57429880105957135471484952),(172,100955857835763100998164494),(173,8855279414832968810608),(174,136354274689230),(180,1957934),(181,2029358046730835386382),(184,139104932946034),(186,117570471193471488694116358),(188,117570471175457090184601610),(191,11677491255),(202,5534437603311664840718),(208,66499000698567076326113426),(209,123709286916241),(210,4462669911486872350414054800654482),(211,1013431426891784399),(212,136352260939831),(213,16912449651),(214,708174243850270131006313193504),(215,616528295297606215073251319840),(216,34458075608697675058839570),(217,139104865214519),(218,15237370936287136309265),(220,105009870561335),(221,98967590625448),(224,139103321710737),(225,12322785372643577421855),(236,10551893411576601034759),(237,1022419930287661190),(239,139104932528309),(240,1013431425884577906),(244,7674566194725924208775),(251,1134992876326101023),(252,594281946773462707135102500895),(254,309519165923789306921090277405),(255,10551893411576533925905),(259,4462655047742924050855373231497355),(262,13577925162664375484470),(263,136350113341495),(264,98967590600819),(265,5111707018196975146580953457221654),(268,986399382491603098),(270,8264798949741574537249),(281,6936818041063652671602),(283,120410751991922),(284,123709890977992),(286,166029410197518),(287,262473513392659557448776220682),(288,8634058098081557733406),(289,7600900817820719300686),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(297,86871888822305),(298,14905419600110310195234),(299,92918531571846),(300,95117554827398),(301,99515601338502),(304,1121508470824583282),(306,1121528813467312242),(307,123155503128600),(308,23757471843),(310,1324087979945549830),(311,67707963380129261694312481),(312,127554691326067),(314,95668787273862),(316,10671513714),(318,1621353596187115559),(320,123709890822301),(321,8782530966338077492384473463119886),(322,36271648728984866989113378),(323,106390084321065885076414496),(325,132505379938449),(328,594274089419844137426158207116),(331,12986944727088460570656),(332,128103306305670),(333,139103321661585),(340,10671513655),(341,10994520702001000833034),(342,589322028174891800394934132878),(343,10551803340134145040398),(345,321263112565330333312722423503567937839244),(348,1085497818096672980),(353,6862999541770848927915),(354,1053944579064430763),(355,1053937981860438154),(357,309519165923766794971609792538),(359,1117015863494377505),(361,279806791223248854758038175773),(362,65894279520841826661818513),(363,7870515857365382719099762496520224),(365,136129065463146919049809389030130734678022),(368,1139547609620979900),(369,8781708649256550039720),(371,1121523862980665496),(373,13490135175),(375,1532079),(376,842260551761535118),(378,589327769871621742178396586098),(379,1080984870673580113),(382,75264524664628514315952243),(384,9335137998013873062076),(386,1139547608681250930),(388,1008919576698273825),(390,14508844018487257410486286),(391,8781699622264273969294),(392,14697775158),(399,139104932823154),(401,132506251927705),(402,1121528812125151377),(405,2271877479334687806636249575604240),(407,136905372344495),(414,131953543487662),(415,1080987066341130273),(416,1139534414675697817),(417,98967926169768),(418,9335173996571838972018),(423,136905372336242),(424,139104932405362),(425,99517816004722),(426,124257364500594),(427,102266662445202),(428,98968060182643),(429,279803768576604364068803043350),(430,116562259992721),(431,981871590654828571),(432,1121511769628016754),(433,1121528814138425517),(435,16644243513),(436,14020966716625668972576),(437,136905372598448),(438,517249969341432039186687935647780430217282),(439,128150416794022560659816468),(440,123314123386405014953541657),(444,815239503753166984),(448,8377647825138995449960361045000223),(452,98967590600871),(454,16173785143),(459,29319845682389375690997777),(462,76473745587108476802629746),(463,1121528810447405224),(468,16644513944),(469,1441182670238515217),(471,132503634821278),(474,9335137985368885264541),(476,76473597981625192914854075),(477,37783101309053561758670880),(480,15101173963),(481,139104932995285),(492,11585073224685896048666),(493,5132046388762454735794671669797040),(496,4787223137138765071650748412035208),(497,37781108803955435071840270),(514,308306420481834130652701641179761158890466682784202784),(515,136905372598445),(516,2031731),(517,842260552030011537),(521,139103321718941),(527,129206643695786),(530,71939166796755418647453810),(532,38884462676264130927638662805811617806),(533,139102919499930),(534,15100780689),(536,179225227747334),(539,63476280095962207840485516),(542,623994324130717188856336572584),(543,626470506440742849764356898996),(544,41875550224951558840868848560834469920),(549,945842793569402910),(550,7464223873909382364845528995692578),(553,9335174029561348718773),(555,128107802738802),(556,109412682498185),(559,87421308977176),(564,57491443542417847953778846112267059206),(565,2535581007247792759327057645002784),(566,817074581993870206836018864138),(568,132505983991922),(572,9335137998015416565948),(576,1053962173599563979),(579,9335106467318923386994),(583,132506252435616),(584,8117283551094550700171),(585,589297241801150067164601507900),(586,1121511219872071829),(589,995415378242396298),(596,72846451650959024357851345),(606,123709756219537),(607,139104395993202),(608,1013397887357427826),(610,121510732996722),(611,1013431426891784306),(614,1139513522008613021),(620,111234162421339913628229664),(622,1121528812326420594),(623,1139527814250438770),(624,1085491220086784157),(625,76473339794770403742318799),(626,1121528814340014249),(627,810745251450986635),(628,1008893737839968352),(630,4300328926383309274431919636971656),(634,71939683305591681538424974),(636,121510666289207),(640,124259512238194),(641,1080987069898670224),(642,1008923428546789520),(643,623979210749938853849144197262),(645,927820691699654671),(647,1522279351851835410),(649,14295916658),(651,120410819158130),(652,7785386285052227575946),(653,14698569842),(655,14161174642),(656,120410684416114),(657,981901281160478835),(659,940906974040123966614305194043),(662,1058448728716075162),(664,942113),(667,309519165923793816569373777949),(668,76171219038350535756062925),(672,115462211027079),(680,297135835857880420980431011864),(685,27808651527870649867649038),(688,4169319975268645077023),(689,121510196109427),(690,542281209391555010140188172302),(693,1012731670813146644380595273760),(704,1117024664621220021),(706,34155733468823776454246414),(708,11806479219253095694365),(714,207),(716,1013393482733314071),(718,8301890619913507414166),(719,986391134678106271),(720,86871888511009),(723,1139527816330846322),(724,990912328102273183),(727,1135030266232520860),(728,134702188298408),(729,510079054068383986708266696736),(731,129208187142258),(732,132504641462417),(736,136902486646953),(738,123155772538913),(744,15705333875),(745,15772442738),(746,10588994080701988208666),(747,720662262310920328),(750,9298240005718076661856),(751,123155906789409),(752,37782289436121193580322842),(753,1139531116543623282),(754,1139534415481421978),(759,986374640459890742),(761,3394610777814538207261),(762,124258908258418),(763,1711436585662906397),(765,86441553675610017862246425),(767,8634062628076712550547),(768,1621361843598065704),(770,139104932823221),(774,9335038905074752634913),(775,1022437525694963826),(776,1117024664621220008),(778,716158662482206859),(781,9150638968849547518027),(782,15168036999),(786,1695934),(787,42041886290876557101050566570824499352),(788,788217356233130129),(789,123155772473377),(790,9335110971469044637869),(797,8855491084563197567006),(800,8707921670214006718578),(801,1008926173902356513),(802,307042076882487431396084695084),(803,7383693401798483610300883088785451),(809,1139547609016713330),(812,9187564047073665196177),(814,1013423176594727026),(815,1135039063399415980),(816,96723363809126562956509216),(817,1135044011469987955),(818,1135039063399170220),(825,9335174027361251868786),(830,6936818041062914310258),(831,7464550728467797728579036809797680),(835,4746309176523072062011986095235086),(836,136905574080722),(837,75264635327069211141005426),(848,4612203982417885093917),(849,134705409843314),(850,66496713050082214595928203),(853,134155586912370),(854,134155586650226),(855,134154512908402),(856,66499000676049078054961266),(859,136901345615986),(860,932347937874485393),(861,1302574),(862,139104933027954),(863,136905641074802),(864,136905640812658),(865,139104664330354),(866,128107198701682),(867,1117024664621293736),(870,9187537009532244058246),(871,4178649319810150665435567507980422),(872,1135043461982617780),(876,213863065600054),(884,8855364976076176875535),(885,124523824041332732282142752),(886,124259511984242),(888,1121530463204581529),(897,940910601039015841514897768526),(899,15168299182),(900,76473450488742895968469198),(905,1139547611097563361),(908,14351864145614343323654),(909,37783101309053563100954672),(910,14499438098204019736582),(911,136904365695145),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,34156139337725794039750688),(918,3547451),(919,557105359801759038414996586510),(920,14499591230488700059682),(921,97022052818082243702677518),(922,104579868404599722252656671),(923,1013396787845799966),(924,86871620321313),(925,11585118278274758623263),(927,1302663),(929,4612231007314721079328),(931,71939794188743398680830158),(932,61057211016662830317445259),(933,3416349),(934,579413369261855658112780910706),(935,3023135),(940,3547423),(941,29319845736435871566487583),(942,14499591248083033849922),(943,215512333041718),(944,224308426063926),(945,3187015),(946,124259512303730),(947,3186983),(948,9298280541963685740718),(950,3350823),(951,9187563984943539552285),(952,3350827),(953,270246216292581401),(954,309519165923789306921090285597),(955,3481903),(960,3219811),(961,129758144053362),(962,136905372827856),(964,32644945066126123295170586),(965,4888650036807507129029535996313629),(967,3350845),(971,1080977165501472815),(974,1139534414541709485),(975,96722330548268457819308080),(976,130855911104678),(977,3285347),(978,3285357),(979,10551947467966604615705),(980,14942313105852063088706),(981,15052993570294320398402),(982,309519165923762285324668370958),(984,12987070831177367224352),(985,1013430326775996573),(987,32342344757422828875407377),(989,3481935),(992,34458075586179676921987090),(994,1080944184179867760),(996,12987503185538090393632),(997,2066251526631850197006),(1002,132505111232681),(1003,702641815480746012),(1007,16712106225),(1008,1076448282543308939),(1010,1116972981198831736),(1011,1053922586415644778),(1014,123155906691105),(1017,66496823744058005826723980),(1018,3383659),(1019,309519165923789312969746538528),(1020,32342381650910976496230442),(1023,1531950),(1025,589330793994077819657841393802),(1026,842271545871089778),(1030,1661890388665163808),(1034,130306826453197),(1035,132504641470609),(1036,1121520566325100658),(1037,120410080493682),(1038,37782326473739374294351901),(1040,9298212941231439978587),(1041,1135044010866016371),(1042,70729171052474814881284234),(1043,70730241049206080897663123),(1045,15975128092203410604064),(1047,2914833288017047978015),(1048,74958012939025181636476960),(1050,37783211921946417352228890),(1051,1139547610761887858),(1054,4169450593402606714912),(1055,136904366006386),(1062,8892344039765488967711),(1063,37783101309053011130318877),(1065,9335133493865563725938),(1068,123709756645490),(1072,119860996128883),(1075,136905372639346),(1079,139103389261938),(1080,76171477279243570774949934),(1087,623988277582909994478114914452),(1088,5903674262249538740366),(1093,124259646742642),(1094,8264852994036614610977),(1095,124259109585010),(1103,8855450586257318068368),(1111,14630674522),(1114,8855419042361449373723),(1115,136904969887858),(1117,1121528814138409074),(1118,67707483562114764608946209),(1122,837749804301860922),(1124,129758144315506),(1125,927821796849270862),(1127,981864992377716826),(1129,1008886590141939808),(1130,1008892086827352125),(1131,14631379059),(1132,14698463346),(1134,24181431311140196295327758),(1135,37781108803955435071840278),(1136,1657386792527716369),(1140,5800996955117583566308168236785678),(1141,27506087995559712257204246),(1142,119860794826867),(1144,123616834470149993273892898),(1147,194067560792096),(1148,120410416423026),(1149,990912325082046578),(1151,7564079388915934544008),(1152,120960977133715),(1153,124259512262770),(1160,936836694027730977),(1163,7416298266895443984529),(1171,76473450479738995382894798),(1174,247724369865023502),(1182,1139513521471742109),(1188,1013426478417846350),(1191,1085481872896082111),(1196,4169319978016350355473),(1199,123155906756641),(1203,1121530463406276722),(1206,136905372745894),(1210,37783101309053560886132765),(1212,8117481711128026448011),(1213,1103501769634365555),(1216,1121520564580032626),(1218,8855419053355559501905),(1220,15101296673),(1223,9298167939323516395550),(1226,23879015370789649801011222),(1227,67707963308071667656384545),(1231,1080987069696835665),(1232,12322934001327489499206),(1233,11806997166751857737760),(1234,3383583),(1236,37782879903088132489469969),(1237,1562817794134179872),(1238,1135044010866090099),(1239,10551947470165694996502),(1240,3547457),(1241,871585958248666644077842006032),(1242,5111746643766496111482519551737903),(1243,8264979067335235330075),(1245,3383599),(1246,1585320401054597151),(1247,1121520016501768337),(1249,3383611),(1251,1657386792259289135),(1252,76171514199766510232281202),(1253,1071970524526592142),(1254,1121530463405990002),(1255,855771350710821009),(1262,37783101309046414865981457),(1263,1441214006924009504),(1264,8855419025868775497821),(1266,1058470171944280203),(1267,10551947470165694996494),(1268,10551974509357457203214),(1269,1017937225139748978),(1270,1139539913106628796),(1271,1139547610090455154),(1272,9298276030114096889970),(1273,1441220604195176496),(1274,24181431293125797785845777),(1275,14027399318),(1276,10551974489564368805902),(1278,2629947),(1279,37782510797050629058805791),(1280,1139543212648366288),(1281,14508844000472858901004302),(1282,14697947250),(1283,2213825479221526577166),(1284,3121505),(1285,1715924790516776992),(1286,855771900802179214),(1287,842260551895662620),(1288,3514721),(1289,2892097),(1290,1445708812874547232),(1291,129208186880114),(1292,2213825487468333629454),(1293,134155586986098),(1295,24181431311148993462222862),(1296,16644292638),(1297,115460734697624),(1298,1292586425543950368),(1299,9298244509314349064326),(1300,1139547610761625714),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1304,27808651491857247890653210),(1305,3416379),(1306,2580767),(1307,127558516859049),(1308,1134987379708313724),(1309,6862904954082770862138),(1310,124259109650546),(1311,13960339658),(1313,139103322202272),(1314,4464621025927287398432),(1316,3579082724898160984081),(1317,2028404386284037923462673126735878),(1318,16644685902),(1319,80273610948662),(1320,3547439),(1321,1556655),(1323,3416445),(1325,7637807833260030681227),(1326,1053963273782313099),(1327,14315123807345938333762),(1328,990912328639283339),(1330,842261101920067731),(1331,139104932528242),(1332,14698070163),(1333,842260551895662682),(1334,37782879876059936313393181),(1335,16644833376),(1336,1139547610493157490),(1337,1017928976990093426),(1338,708167596529302768272017711126),(1339,3383631),(1340,279803768576604378913216659487),(1341,3416411),(1342,120407999996018),(1343,139104932921458),(1344,70730278001249820706267283),(1346,9335137981519990489233),(1347,132504440135849),(1348,120410550640754),(1350,8301877093721261146145),(1351,138550948626493),(1353,711652314142883979),(1354,2066251526631850164238),(1355,14698070130),(1357,1974462),(1359,14295441555),(1360,1085481872224755879),(1362,3481969),(1363,1135030266030686301),(1367,114363101986951),(1368,130854367379614),(1369,1139547609687883890),(1370,589330188904001239532652576906),(1371,6494024117452704669832),(1373,855771350912155801),(1374,8634062628074497851506),(1375,136905573851303),(1376,833263249520951440),(1377,4612208486565724749856),(1378,1139535512979595432),(1379,7674750867052342616200),(1380,8080529691030268010635),(1381,1135037413930401964),(1382,8707921650969801506930),(1383,129206173646962),(1384,1121525511576952946),(1385,2170465435547780508135207559380998),(1386,136905372377202),(1387,2213825487468602064910),(1389,8265127720761850642528),(1390,132506252443855),(1391,10551893420373096783894),(1393,2213875027614258954266),(1394,139102516559986),(1395,990912328639144095),(1396,34156139369260888915304480),(1397,124258908323954),(1398,7637807818416556548231),(1399,74962293205176722878677106),(1401,1071985919098216587),(1403,1139543212648317098),(1404,120960977551474),(1405,139104060407989),(1408,3416427),(1410,309519165923789306371334471709),(1411,1080987619922919581),(1412,1139547609218121885),(1414,131951059410991),(1415,14020088508102268911676),(1416,123155504037921),(1418,1121525513992953970),(1419,127556637737075),(1420,13577366650333239574576),(1421,13893189774),(1423,1171591),(1424,7010605014608772218995),(1425,1139547609687761010),(1426,1008908581313396769),(1432,9335151511563212128460),(1434,86871888805921),(1436,990912328572190834),(1437,7010483411371519254667),(1438,15101173920),(1439,139104060407869),(1440,995408780903792754),(1441,8301890604520008982667),(1443,9187550534624844611698),(1444,1139539913039519931),(1445,1139531664151781490),(1447,1013412731167121555),(1449,648548036309671951),(1450,8154384215269987958920),(1451,120410617782426),(1452,8043708259925788049435),(1453,1121525514999603314),(1454,1292566082363932698),(1455,9335151500564874297500),(1457,1441220603993653277),(1458,104576031409769848825667615),(1459,9003002016999626956948),(1460,13356005721448725102666),(1461,136902553567369),(1462,86446239720617418101612558),(1463,104576031414278396255133725),(1464,589330491430653578616667070610),(1465,29319698112917294823981070),(1466,10551803340134145040406),(1468,76171182144862932320731270),(1469,15237492522483032907790),(1470,75264413979659922675400818),(1471,12765709902292852490266),(1472,4868169531711694908423551915900945),(1473,8043618172539877081231),(1474,900821639964467334),(1476,9335124487216131956941),(1477,9298212975317508284491),(1478,1695891),(1479,34155733468823776722993184),(1480,29319698112917294823981078),(1481,13577312604388730871887),(1482,67707963312575267686416417),(1483,129206106275954),(1484,12987052816778052313120),(1485,15089999657227509891106),(1486,16711491737),(1489,23878461864881898305855505),(1490,1017930623036211314),(1491,14295416946),(1494,1720455),(1496,5111761502069502950557036155699248),(1497,8264825944945019052046),(1498,4611951761044053114905),(1499,121510733373638),(1500,10067533938),(1501,940939013525403961419945697309),(1502,13577312604388260962351),(1505,15906644173),(1506,13023964328121953124411),(1507,136905171419305),(1509,9298140911124588765262),(1510,1058466873409683661),(1511,8855364983772758269967),(1512,554654567479956320289876484192),(1513,12483190842),(1514,3579082724901046706193),(1515,7489814993672769626129),(1518,15033327712),(1519,16107069552),(1520,827016490425814922734827257910),(1521,71939794188743398680805580),(1522,37783101295536165739692064),(1524,1071986469458690123),(1525,123709756268701),(1526,1135011022429913265),(1527,104576695564619044209549341),(1528,8855274878243026100282),(1538,24181431311140196295327761),(1539,34155069322960886986653713),(1540,37783101309053012942479389),(1542,8276094665860160089353458796740640),(1543,851282596570955932),(1545,4612208486017445355549),(1546,309519165923766794971811274812),(1549,27808651527870649867649046),(1552,986391685037899935),(1553,2213861508018545573910),(1554,1139544860908806301),(1557,581655),(1560,855771900802113671),(1561,8043618172539943247899),(1563,1013414380434563214),(1565,1445724207648178236),(1568,1925310),(1569,71334740861516985543000203),(1570,136905574121529),(1571,1022604971449958754996294475818),(1573,16711065657),(1574,4169432579003828797472),(1576,1253511),(1577,981886976972283931),(1578,1080950782457413665),(1580,680007),(1581,4169450593402606780464),(1583,12323893258702270578760),(1584,1657386792527724591),(1585,14094164121),(1588,2744641),(1589,1441205211099496473),(1592,16175087817),(1593,1558361475721682970),(1594,136905171419337),(1595,1646742),(1598,13288857753),(1606,47688082829932397457917331615655370778),(1607,4612231007314788188192),(1610,1058466873409265803),(1615,544988887400284185),(1616,1228935),(1618,29319845686869884500394006),(1620,1135044011469906035),(1621,86441553765684210439544854),(1624,136905372573872),(1626,120960977158219),(1627,226511810953248),(1631,1071984269831028904),(1632,1139544862318362829),(1635,1121527164670066862),(1640,16175161534),(1644,15089945614031377539106),(1645,9335124487215729164461),(1646,136905372745902),(1647,1441220604195176480),(1650,37782510941179011878223904),(1651,1441220604195110944),(1655,1121523865732325550),(1657,4564002723181297032928555589623839),(1659,1139539913106366621),(1661,1139547611097555113),(1664,1072086299601811589398001868817),(1666,96722773211589328304013344),(1667,1139540462795333820),(1669,1135020366264647741),(1672,1121520013012025489),(1673,75264524164657480039096352),(1675,37783101309046964621672465),(1676,12765561280206480253002),(1677,981843547941068854),(1680,123615100291544634567647238),(1681,1441220603993825312),(1682,14315123789751940145186),(1684,122407096840658888262115334),(1687,16174768287),(1688,14905419600110645796898),(1689,855786745685688474),(1690,98967590600758),(1693,139102986346675),(1694,120960977551507),(1697,29319845736440270149992480),(1698,842260551895662646),(1704,13893091503),(1705,5866708692315268587574),(1706,264946674421302480245042307086),(1707,10551947455322220896270),(1708,827030387353655325477812035598),(1709,13288923274),(1712,8265082710607321956496),(1713,1135011021960085660),(1716,98416425255046),(1726,981872140075745370),(1727,1071980969417097350),(1728,981868288160776225),(1729,1441184319573041169),(1730,981870487184031777),(1731,623994324130717182807411884202),(1732,102815075917971),(1733,8781492448434943303822),(1736,124258706899078),(1740,11806425144171730042905),(1741,1695894),(1744,5111761503278835184069720229101722),(1747,1071985919098724522),(1749,927828394320977935),(1750,1657386792259280913),(1753,12987070831177165439005),(1755,1085496717980573866),(1757,8892344068353730928655),(1758,12322934001327489499150),(1759,1657386792527921199),(1762,8080529691030267969695),(1763,788217906391621767),(1768,129203220398110),(1769,810742502202261534),(1777,1080977169931051089),(1779,1441214007192444960),(1781,1135026963334570077),(1782,8264857502583775559738),(1783,9150566928848098377817),(1787,1139543212648366256),(1789,12322906976431257542726),(1790,12322906976431257542670),(1791,855771900802211987),(1793,1360149213027319846),(1799,115459325362322),(1801,76171514199768713148104873),(1802,136905372827824),(1803,990912328102027403),(1804,1058466873409249419),(1805,12987016787981905813536),(1810,1139547610761617589),(1815,9335174027362191507637),(1817,12765628834750780792858),(1818,11585037196439035723823),(1822,66497856761726133561598091),(1824,9298140884736309698590),(1826,1080977166776803382),(1828,123709756276893),(1829,6789217058629136621704),(1830,927828388281180175),(1831,12987016787981637378080),(1832,3579082725449796026397),(1835,4612208486565456117789),(1842,309519165923789313519502458912),(1850,12765628834200420999194),(1851,13355924648408021327914),(1853,4612208486017445126173),(1854,1139543211641249949),(1855,124806650757288),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,1058466323049701515),(1866,129758144315562),(1868,136903225057464),(1873,86869069873182),(1875,810742502202212376),(1876,1053941280395296874),(1881,1121528813534429352),(1882,37783101309053563033591825),(1887,1053944571010342955),(1890,1008919576832491553),(1894,279803768724178316658479456278),(1895,12322780866295170981919),(1898,1441184869798633497),(1900,9187311814154826997899),(1905,1080965627274182828),(1909,8744693534779314937998),(1910,5801308950768048777645503533146144),(1914,21763284487978060213207046),(1915,855771350912082059),(1924,1433759),(1925,309514329630138465305336471574),(1927,1292566082095407129),(1928,12765583798204147130397),(1929,11584825526706189361181),(1936,16711753912),(1937,13578425000094364835885),(1939,1085491220019667089),(1945,123709823328401),(1947,1360130521329647633),(1951,14020088509750865256508),(1954,136904834940982),(1955,136905372442797),(1958,136905573728425),(1960,252227419736555537),(1962,139104932503705),(1966,34156139369238346242318368),(1968,2914855805465093472273),(1971,8781713157805120503947),(1973,34156139337732942140399648),(1974,104576695564622343550132250),(1975,9298140877039728304144),(1978,1135039057962598461),(1979,8855419025868774957083),(1980,34155733486838174024327200),(1982,16644784218),(1983,16913465468),(1985,16644276252),(1987,16712081592),(1988,309517351944682983435171766286),(1989,118479157797546218477649944),(1993,96723363809133159824875552),(2000,66498483964537087903039633),(2001,139104932765880),(2002,66196547657538609962229900),(2010,62870046285209169762017416),(2013,15771877406),(2016,8855491110951476633678),(2020,7859141725703172726920),(2021,136905573605529),(2024,9298212975316300472413),(2027,71637008782007447731953696),(2029,616566986052623280678301663376),(2030,1139547611097333965),(2035,32342344752912628957028366),(2037,3579078221848289452046),(2040,74962256325243357222994054),(2041,8855491099955487432747),(2043,10551974491763392094230),(2044,136351924568119),(2045,16644522042),(2047,1080947480969617441),(2049,16644964464),(2053,9298140900131283918875),(2054,9298275991627162722397),(2055,9298086840441269624910),(2057,9298240005716868702286),(2058,940910601039015841510602686524),(2059,264946977058585738679398121486),(2060,465519862336850895076083253388),(2065,9298212957725321977899),(2067,8781708649256550097035),(2075,76171182140358783877128334),(2082,8043618171438351753274),(2084,8855148809893817745441),(2094,1058460275534078091),(2104,6899793937529641377825),(2111,5132029043093134472916767893176454),(2115,856725236946700783730016108570),(2116,6899798441129268748321),(2117,1085496716705276043),(2118,5756041752418271895585),(2125,7859263322892843270280),(2128,990912328303599755),(2134,85772108693537),(2137,7637672709877644050571),(2138,74962256325243355343700102),(2140,5387097863744825597977),(2143,13577884615420161097782),(2146,123709823377561),(2149,8855279415932480438384),(2154,1414215499172503602),(2158,623994322211665750064930095136),(2159,64078972100324597892792456),(2165,16644915306),(2171,4612167936026800947247),(2182,1053965468711075873),(2184,1715940181464776736),(2191,98416962232458),(2198,16174669983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567623 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade2e980cd0ec9 0x5fc33b81b90e2d 0x2df424e80b08373 0x2b4445b8747160e) (w 0x15f449c88870ba6 0x29ec580855916d2 0x170c26484b30f72 0x105c20a8935006e)) (q (w 0xe3449d84190836 0x1654499817f0cee 0x24fc36b80c91282 0xaf60dc89370daa) (w 0x2364177843904c1 0x6e449b82bd10b2 0x5fc36b86d5127e 0x164c091417f920e))) (q (q (w 0xaf628b88188373 0x3c4a1c6c8670185 0x2f42b443df87aa 0x1afc36340bd88e6) (w 0x19342418aaf0176 0x53417187831b4e 0x17d45398375077a 0x242db828d0d56)) (q (w 0x19bc2e9802f0016 0x12a40a4402f8152 0x108c44789eb162a 0x3e0a0a6c5b70ba6) (w 0x37447bf8f7d1cf6 0x1ab41ff822f0d6a 0x146416e8acd0676 0x13bc2e382b90d26)))) (q (q (q (w 0x2e5c05881491b4e 0x14240a68595006e 0x174c2db828d005e 0x2a413980090cde) (w 0x2c2017c66f0e2e 0x18245be86bf0782 0x174c337802f12ce 0xbe05485b7051a)) (q (w 0x18b40a4803b0711 0x31042ca8037172e 0x174c004802f02e2 0xbe05485b7051a) (w 0x2c401b845b0b85 0xc0c51e8da70b2a 0x16dc0548a5305de 0xbc33785d31afe))) (q (q (w 0x52621c80b0805f 0xbc2e9866f1b4e 0x1afc4e68716829b 0x532139c14d0cde) (w 0x3b3c526428d8a26 0x36ec0eb87550f76 0x170c09281f51ba2 0x21c42a185c71a5e)) (q (w 0x16c43038a3714e6 0x118c2178db715ba 0x223c445802f159e 0xa342e986ab029a) (w 0x10f453942b984e6 0xae4332825d0c22 0x108c3378da70f06 0xa3413985d3029a))))) (q (q (q (q (w 0x120c25d89ea84e7 0x369c5678273001e 0x174c0a6802f0cde 0x12ec58383f684e7) (w 0x34ec62085c3076e 0x2bdc32886c30e1e 0x534447888b04e6 0xbc2e98783159e)) (q (w 0x9ce05d8746829b 0x2c2146c6410b85 0x9cc146843508de 0x232401785d30cde) (w 0x2f8c25d85c284e7 0x232413984271116 0x9ce01785d30cde 0x223c38b83bd1479))) (q (q (w 0x5360a685d30cde 0x174c337825f197d 0x2f0c058428d86ae 0xba0a6c14d04e6) (w 0x752017c14d0872 0x3a320a6c09702f6 0x8ca093c17f024e 0xff418784f507d2)) (q (w 0x8ce0d185c282f7 0x3bd2139c037063d 0x3c4010844900ae 0x29e41ad858516e6) (w 0x860bf84d1013a 0x30202bc1a30b99 0x3562060c2011e1e 0xae604e89a514ee)))) (q (q (q (w 0x21a187c5110161 0x147c1234087846a 0xd6e5ae81d2846b 0x22e21bac5d313e1) (w 0x85c1d543bd8402 0xf0663b80b08757 0x11dc2a18ca10469 0xf046d3864f1192)) (q (w 0x8d633785d310de 0x3c28f8ba50195 0x160414640cb8ba6 0x97c7f8428d86ae) (w 0x369c15f828d13e2 0x29cc28983c10842 0x32840658b790ba6 0x2e9c1e0428d8cde))) (q (q (w 0x1274813828c8783 0x19bc2e9864b16f2 0x232465080cb0782 0x3284065824700d6) (w 0x19bc2e983c11b4e 0x2d6c3378b46851b 0xa342e983c108ee 0x9741614235846a)) (q (w 0x285c1a9830304ea 0xd5436285f51882 0x328411a82470a3e 0x19bc2e983c11b4e) (w 0xa361108880846b 0x5fc0eb809903a5 0xb0e53389928133 0x208a01dc9270075)))))) (q (q (q (q (q (w 0xd4e1b583038a0a 0x1da01dc03b087d 0xf0601b85ad0942 0x2a21fbc35d20b9) (w 0x2a665080330886 0xf3c1f88f770ee5 0x105e5599002882b 0x19d455a4419806e)) (q (w 0x105420c441b9636 0x22cc09d8875122a 0x110c016841b027e 0x6b220ac0a90012) (w 0x10b4003896b0406 0x106645988750cee 0x22cc43a82010359 0x8040e941ad929a))) (q (q (w 0x1c6c5817b02ce 0x224c20c85f9035a 0x110c0ff87a710a2 0x25344598875122a) (w 0x1d7468c87b082f7 0x1ebc10182970aea 0x11142e1843112d6 0x2f3c7678dfd0992)) (q (w 0x1eec3ec82ef000e 0x1d443aa89a514f6 0x119c20a899302f6 0x22cc20d894d006e) (w 0x4ec09f803310ea 0x25744bb8125005a 0x261c22180170012 0x22ca00bc17f0152)))) (q (q (q (w 0x5c650417b87fe 0x175c14a8160802f 0x9c20d6c119045a 0x1a46d042018c16) (w 0xb043378acf0ba6 0x6740cf87c484e3 0x4340828542833b 0x174c5c68484882b)) (q (w 0x14843b2881b16ae 0x105400789150dae 0x174c5c68abc8833 0x2f7c40285210bea) (w 0x106420a800f0016 0x224c62a88de882b 0x1ecc4b544199166 0x106e4598c550412))) (q (q (w 0xf7a20ec1350a85 0x261a21acff7146a 0x245221ec94d1bfa 0x4f411a443f8552) (w 0xeae1ca83aa8887 0x11162ba8a1519bd 0x171a237c6d71771 0x11fe2e580d50072)) (q (w 0x1dca24ec1351771 0x1c3c45a84a9879e 0x21d42d286bd184a 0x22d45da44b9845a) (w 0x12e44c982ef1256 0x24542cc8f51000e 0x21d421f88b3082a 0x11fc1178851045a))))) (q (q (q (q (w 0x11fc11683a9071e 0xb0e1eb82c28753 0x26940ff8d511299 0x1241e78ed50f26) (w 0x1c005818907fa 0x214443a83951ea2 0x8b448a8599045e 0x12e621f88b308fe)) (q (w 0x22d43b982c32005 0xea448a84b91256 0x105423f822d10ea 0xb0e5ef843f1166) (w 0x6b4025845d0b95 0x2f7c24e404b8bae 0x119c3238e76835b 0x74c0a681268753))) (q (q (w 0xea43fe875908bb 0x1f1c3d187a504d2 0x15e42bd850f0f86 0x3a45f78b6f0abe) (w 0x22cc7bb889311b6 0x10fc161904910ea 0x2f7c017898708ce 0xea64a6841512ba)) (q (w 0x1f4c3ac87a71229 0x22cc449895d0752 0x10fc1618875082a 0x138c20b43a9835a) (w 0x1dcc1e78f75090e 0xbc33a8f77122a 0xb0c0d688750752 0x2f7c20a843f1166)))) (q (q (q (w 0x29ec246855c835b 0x306c65287510f82 0x15242a6857503a6 0x194c43a89930406) (w 0x150c0928107026a 0x22cc4ae897701d2 0x147c0d6896b087e 0x2aca083d003082a)) (q (w 0x1ec42b789930952 0x74c4d287d90b76 0x21d2101c2030256 0x400c0838203083a) (w 0x10544ae89150a3e 0x6b44b5843f1166 0x80e28f8110820f 0x1c8a161c17f15a5))) (q (q (w 0x5fc39243a982fe 0x11fe0bf87a8882f 0x1eaa243c17f14bd 0x5fc3ae448d82fe) (w 0x12e60bf87188953 0xdb225dc17f0e39 0x5fc029436d82fe 0x138e0bf8d2880a7)) (q (w 0x11aa277c17f1a41 0x5fc0bc446b82fe 0x13d60bf8a4a82f3 0x19120bac17f02e9) (w 0x5fc028451782fe 0xa0e0bf828280a3 0xe021b8c17f06e1 0x5fc2a8438182fe))))))) (q (q (q (q (q (q (w 0x45e0bf81168a33 0x3232290c17f1819 0x5fc680455182fe 0x2d60bf80b48abb) (w 0x101216dc17f05b5 0xe3c7a6417f82fe 0x16ec3f189b1081a 0xf3c1f880d113c2)) (q (w 0x165401b40d18d7a 0x264c0688ab30aa6 0x432c4e740d18aa6 0xe54459887507fe) (w 0x34c436c83870132 0xb5c1b489a3081a 0x1c46d8977081e 0x5c36d83cf0133))) (q (q (w 0x5ec1e444058aa6 0x39dc233829d0572 0x25320bdc0070fea 0x76c0bd85798b2a) (w 0x261c20280991eea 0x154c36d80170ba6 0x2662e785750df2 0x118c23388c9130d)) (q (w 0x9dc5cd87ea82f7 0xad430f81bb04d2 0x6ee46d8977053a 0xf241ff82b90c75) (w 0x1c3fa89870376 0x6ec16087828377 0x409a0ddc63502f6 0x118c23389870cde)))) (q (q (q (w 0x2dfc0b381ba83b7 0x1ad437d8f3f079e 0x76c6a185090d56 0x5c38387c5129a) (w 0x154c04c898106aa 0x1f8c3ac89b10aea 0x1f6c52b87d9145a 0xcaa04cc0d10f62)) (q (w 0x103c206863d04fe 0x1edc1b483cf0e02 0x3c2400b88b30092 0x3344c38e3302ce) (w 0xbcc1fe8595129a 0x26c45168a570132 0x1ec43f187d90fb6 0x236c4bb80d10aea))) (q (q (w 0x179c06b40998aa6 0x174c16340cd84ba 0xf3c33e83cb019a 0x264c35a85751586) (w 0x17d432986af001e 0x24545118e0f072a 0x56c29f88751ffe 0x5fc15540cd975a)) (q (w 0x31ac2088dfb059a 0x9a44d887bb0ff2 0x1fa43e987cf145a 0xdc423f85590ee2) (w 0x2c44c3848b08ce 0x15142178439046a 0x15342a488db12ee 0x3e4a068c575072a))))) (q (q (q (q (w 0x1f4c42889b11dee 0x261c2338559072e 0xffc7848271000e 0x1f1402780d10282) (w 0xe54289851f0a12 0xc7c4c98575122a 0x21d42a984af006e 0x154c00b83ad1ffe)) (q (w 0xe9437a40d18af2 0x8dc6b1853504ba 0x6f464f899114fe 0x30846998875079e) (w 0xffc09c81ef1b8a 0x2a5c22b8b5712d6 0x15a42b7856d00ca 0x10543e28a7d0a36))) (q (q (w 0x10920adca05033a 0xff469984e70cee 0x14fc2178995000e 0x22cc20d8bd510a2) (w 0x11ec2b7894d02b6 0x15a40928a7d08c6 0x67454b87c50ada 0x105428d896b140a)) (q (w 0x2b24283804882b7 0x29f4032800707fa 0x10bc3e2894d132a 0x8e429f8a0511f2) (w 0x15b42b485e508c6 0x1ecc44981fb082a 0x672024c51b02b6 0x1260928049140a)))) (q (q (q (w 0x2b9c3e28b5703c1 0x124459813f2196 0x2a5c0ad84150a36 0x1efc4d883aa8093) (w 0x132427884b310a2 0x119c17780070b86 0x2c44a68037122a 0x8d421c8595130e)) (q (w 0x10bc024895d10ea 0x56e2a185130a8a 0x1c0bfc22d0881 0x431406482ef167a) (w 0x2c48018049006e 0x144c2a282350872 0x56e2ca815b0a86 0x262401b80bb0b95))) (q (q (w 0x150c289815b03ea 0x23c459415b8092 0x25ac19f8fff0412 0x224c1e7867c833b) (w 0x14ac00385f70dfe 0x133c1788519179e 0x1eec4148dfb05ee 0x6543e78a2d0116)) (q (w 0x264c0a185750ab2 0x1b6c04c831f01a2 0x10bc0ce896b12ee 0x119c058848b006e) (w 0x16544a68235130e 0x15142a185090a26 0x400c024895d02b6 0x12400b85450872)))))) (q (q (q (q (q (w 0x3e4c6348dfc82b7 0xe5411482230dd2 0x253448a88750282 0x5fa0cac1f5035a) (w 0x261c0fa81950272 0x170c01785c70992 0x5fe01b831f12ba 0x149431a817b0ab1)) (q (w 0x16f4267851906da 0x29ec52b87d9052e 0x22cc56f8751134a 0x4944bb81430272) (w 0x3ddc083417b8aea 0x3444598141019a 0xdc18f899302f6 0x67404c894d0db6))) (q (q (w 0x400c00b817f12d6 0x56c2ca82ef000e 0x1f02066c04912ba 0x28442ac8113052e) (w 0x1e543cd8a2d0e96 0x224c7c98f750f26 0x119c1cb88511dee 0x10fc3e28271130e)) (q (w 0x15242a680cd07fe 0x2640bd8875072a 0x5fc4b5819d0aea 0x1b6c18f8993002e) (w 0x245417780072006 0x25340ad895d12ee 0x5e0248595006e 0x1672024c1d11865)))) (q (q (q (w 0x16d4057409987fe 0x3368449070815f 0x552068c4e10b8d 0x2102083c7ed109a) (w 0x244c482891b1a2e 0x2e140b04113922a 0x24320adc5332136 0x2414441891b03fa)) (q (w 0x82445c417b9226 0x146c2b4417f92e2 0x8242168970832b 0x215a0d6c8b903ee) (w 0x6b645c81ad040a 0x142428d8b8b0425 0x9844e589530a7e 0xef433b85f90c12))) (q (q (w 0xcc45c887b1efe 0x4fc09d802d006a 0xb60548ca1024a 0xd4a019c47f0fe1) (w 0x29ca01ac603065e 0x82445141bb8ba6 0x76e2688564837b 0x7862ba8a2513cd)) (q (w 0x29a20fbc2bf1ecd 0x113c14241fb827a 0x103c2088e4f06ca 0x1bea0fec7930fb2) (w 0xdec3ef42059416 0x1b5c48442779f0e 0xaae19c87d484ff 0xb6c3c7824f07cd))))) (q (q (q (q (w 0x4a42ba857306e2 0x11943b18486849f 0x29dc25b84b50862 0xc8412785bd0fb2) (w 0x4a40a28411081a 0x1d640a689e703ae 0x3fac2a685491362 0x145c5c9424f89a2)) (q (w 0xae619383210c02 0x1a0c34082d903f9 0xc3c982b9081e 0x1fbc0ea8431134a) (w 0x12a42ba85570ec6 0x37f414b85bd090e 0x1f8c40984b7096a 0x15342a4824f0f7e))) (q (q (w 0x145c340400389a2 0x93e3df88131bf6 0xe640a289af07cd 0x26c43ac840f0822) (w 0x1d3c0e94145849e 0x105c30081770d06 0x5141268251024e 0x1d8c3c787ef0862)) (q (w 0x15cc05a83710952 0x15342a485750aee 0xc04d809709a2 0x16f45178468828b) (w 0x45407d8752849b 0x18d42ba820481f7 0x3fc70a84c91236 0x35c35a828f09ca)))) (q (q (q (w 0x24547a287df1f0e 0x4c625d8130822b 0x5344f389af0136 0x93e67b8912840b) (w 0x94609d803d06f1 0x30c451c8575119d 0xae66ff8f6f1dee 0x234a16ccdff17a1)) (q (w 0xeb46c48ded1676 0x82c42a42ef9862 0x426c2a1420b912e 0x2e40d042f1a1be) (w 0x236454b8439026a 0x4ec02041a18a36 0xcae23a82188083 0xd4e125824913e1))) (q (q (w 0x2b1a1bcc42d0e71 0x1f4058800d0876 0x2c7c06f400d80fe 0x7a60fa81e880fb) (w 0x1fb42e682eb0501 0x7a639f81f503d2 0x1734140803f00f9 0x7d40f4895f0e72)) (q (w 0x7d4488403f8e7e 0x6fc020407d8e7e 0x32020c5cd0502 0x9440b1815f023a) (w 0x4ec02087ed007a 0x1cfc0fa803f00fa 0x4ec01e82f0801b 0x7d4006825302aa)))))))) (q (q (q (q (q (q (q (w 0x248a006c73f0016 0x1b54055403d837a 0x1061bc8252807f 0x9c2a2407d92be) (w 0x1cfc02040278056 0xa0404285408057 0x47405d85c70b22 0x4ec0af800d0016)) (q (w 0xbc401381f50056 0x2c0fa802b0276 0x31444af400d804e 0x159a006c73f001a) (w 0x2232013c51d0316 0x177c00680271c2e 0x63c2988b40804f 0x177c006888d0b2a))) (q (q (w 0x245c099402b804e 0x9c01581350232 0x9e3f685df12be 0x14740c5860d0359) (w 0x14c40ca402b8bbe 0x5fc446859b031e 0xae2ef800d0056 0x1a940e5811b17d9)) (q (w 0x11545db804180e6 0x2c402280df01ba 0x1cc03284751f4a 0x1fb42ef895f03ea) (w 0x1142eb40bb8df2 0xdcc43f413b8266 0x1474088813b0392 0x7d405d888d0232)))) (q (q (q (w 0x1fb42ef895f001a 0x62c44640bb8df2 0x9c01580bb031e 0x2622013c00d0bbe) (w 0x552015c0270b22 0x9c0158253097a 0x1c4369820a804f 0x123c0d384c70346)) (q (w 0x7d42e385cb0b16 0x150c09c8beb0052 0xac298851a8057 0x2ee26281948057) (w 0x234a088c0ab0dae 0x4e40f5809f211a 0x3408885c50c56 0x9c01581f503f6))) (q (q (w 0x61c8468ada8223 0x7ec01581110332 0x234a013c00d004e 0x4232015c00d0552) (w 0x34055802b0552 0x4461ae84c28057 0x12b4775810b0521 0x4ee06f80450162)) (q (w 0x22620afc8370351 0x85419f88910926 0x128c317815f151e 0x4ec4fb828b0162) (w 0x2e9c1e081110612 0x3b40138d850dae 0x1a405587e10c52 0x7c40f5806700b6))))) (q (q (q (q (w 0x4e4315802b013e 0x83a0afc1f50b8a 0x128c31789b5106e 0xf0409d89f70162) (w 0x1c01381110dae 0x1a405587e10c52 0x27c0f5806700b6 0x171409c862b0056)) (q (w 0xae076815f03ea 0x2ac01586d7174d 0x1d2015c5c50272 0x4e403682c505ba) (w 0x60c30a809f00e6 0x83c36b826080b7 0x35f2034c4270846 0x2aa03ac139015e))) (q (q (w 0x1c5403b406980d2 0x1d477b835d05aa 0x1de01381f51b36 0xda076c183040d) (w 0x1d407681118a62 0x360203ac1f50272 0x1fca09dc027015e 0xd14107415f8302)) (q (w 0x7d40e783f90dae 0x83c055418b8156 0x8d415287e68333 0x28e42ba83d7106a) (w 0x34125819913de 0x1ab20ccc629000e 0x92c46781990d6a 0x7d403f815f0492)))) (q (q (q (w 0x9c36b800d0c2a 0x1fc0af88c50156 0x666006861503ea 0x12b438286d70d59) (w 0x1c541fc8da70912 0x6640b381ed0396 0x91c12d824904b2 0x340fa815f0496)) (q (w 0x185403b80ab004e 0x2ac09d84f900fe 0x9c034807700ea 0x57c592413b8056) (w 0x1c420ccc1f5118a 0x22c51c81eb036e 0x1c18d8d5521ee 0x18c40c58ea90c52))) (q (q (w 0x96412b87c5015e 0x92c12388cb04b6 0x9c00681f5119e 0x14c413c86150156) (w 0x126414584a30332 0x1fc09d84c90942 0x1dc03a8615001a 0x1fe015802700d2)) (q (w 0x31f209dc46f0155 0x233c057818b8292 0x1854013800d0276 0x9c034807700ea) (w 0x234a03ac07f0056 0x1d400686150276 0xab416a40778056 0x13a40f380ed09f2)))))) (q (q (q (q (q (w 0xb6438a80770272 0x7d4055806900ea 0x42ca034c02b004e 0x60436740758306) (w 0x87400681f51bfe 0x1de5888139001a 0x2da03fc5950221 0xfe400886d706a2)) (q (w 0xdf405581d105da 0x7ac02c81c70396 0x9c03f8b110272 0x7d403480770306) (w 0xc7c05b40af8056 0x9c03f80ab03a2 0x2fb470a81a88223 0x72c1be81ed0156))) (q (q (w 0x2bc2568503038e 0x60c0f5805900ca 0x1dc588813903ea 0x1a4013802b00fe) (w 0x4444bd8c628277 0x12b4281813b1982 0x164032800f015e 0x1fc588813903d6)) (q (w 0x1a403b8183004e 0x4740c5802b03ea 0x60c0f58059038e 0x2c4409c81f500ee) (w 0x9c015806900fe 0x10cc0ad80b080ef 0x340fa8c7d0a86 0x129451f40af8272)))) (q (q (q (w 0x2bc10e815f093e 0x4e403f807700ea 0x7d401580691622 0x2cf2015c027001a) (w 0xa02034c02b03ea 0x3542e3803711da 0x27dc29780b080eb 0x1d4856813918c6)) (q (w 0x1a42e581f50b8e 0x1a6015802703ea 0xe9a03bc1f50b95 0x14540b0804304b6) (w 0x68c63185332136 0x4e40fa8d11001a 0x43da057c1f50b96 0x13e42e340d58636))) (q (q (w 0xac055802703ea 0xac034807709d6 0x1a629885a08057 0x1d2088c02b085a) (w 0x4440aa802703ea 0x263c2ac41118056 0x119c3dc8a7b16ca 0x1fcc291413b9bf6)) (q (w 0x55621384a1094a 0x56e1fa83f30021 0x6ea0afc11d0d49 0x2ac09a853d0dae) (w 0x62e015811112be 0x109c0aa810d0a45 0x150c11a866309fa 0x7d401f82cf0316))))) (q (q (q (q (w 0x9c22a85df12be 0x13d201fc02b0222 0xa8c0ec8c5b064e 0x22ac2ee896b0706) (w 0x2dfc1d883b312ca 0x556085846707ae 0x5f42aa8b0f1165 0x4d4446804f02aa)) (q (w 0x29ec52b8543024a 0x42c28487590e5a 0x37ec09d87bf0f72 0x5fc1eb803f221a) (w 0x190c01e895f0992 0xac0888ec5004e 0xfe055800d085e 0x1b5436b831f059d))) (q (q (w 0x2ac01f814b02ab 0xac08885df08aa 0x62e289853e807f 0x42c05541998dae) (w 0xc1c38a830a834f 0x36476c8e4a8353 0x1e0c88641ad89ce 0x59c033855f08ce)) (q (w 0x53c27e81c70946 0x2840d680dd008a 0x1cc762895f03ea 0x3a8a0dec7ed0bbe) (w 0x6fe459898f182a 0x1e4c4f983830e75 0x1d444d2831b1466 0xc9c39041cf9956)))) (q (q (q (w 0x44345d884b90546 0x2b3c1c183470696 0x76439d83b300ce 0x1d6439681c712f2) (w 0x6f406e87d3029e 0x73c00380a1035a 0x5f4468896512d6 0x5fc1eb81bf0412)) (q (w 0x21436a8155059e 0x190c26481f510c2 0x257c0558ec5004e 0x1fb42ef8073009e) (w 0xf4006888d034e 0x14fc2848545024a 0x66401f802b0222 0x1512042c03f0156))) (q (q (w 0x257c01f8085026a 0xfe2ca802b0222 0x150c058810d1f41 0x21609a8119153e) (w 0x39c06f8b830081 0x9c03f404180e6 0x7d448b808500ff 0x1fb2042c119026a)) (q (w 0x340fa80850096 0x4d459a81350056 0xfc03b404b8056 0x2165b3818a80ef) (w 0x40dc3c48335000d 0x21405884ad0c6a 0x119c1bf837702c2 0xb94886815b0022))))))) (q (q (q (q (q (q (w 0x38c5678043008a 0x2e0c03383cf01be 0x71c13781a502ce 0x190c01e803f03ea) (w 0x1cc2ca8ec5004e 0x177c006804b111a 0x1fc01580770fda 0x554020403d8a62)) (q (w 0xfc0fa814f0156 0x34025888d004e 0x177c01e807f0fda 0x58a020c02b00ee) (w 0x19e02180e7051e 0x2fb41768c4301c5 0x2c4033815b0022 0x7d402085450872))) (q (q (w 0x12c4468073007e 0x46c03f87ed001a 0x1dc2ef803d023a 0xba415940418056) (w 0x10c02280110162 0x2e545c180df01c6 0xf408d811d0082 0x1fb4446807300fe)) (q (w 0x340fa80770bbe 0x12c01f802b004e 0xf6176865e804f 0x9e015802700f9) (w 0x11454480651f69 0x206c20e8133111a 0x7d40c8851b032a 0x1fb42ef895f001a)))) (q (q (q (w 0xdc0e5402b804e 0x7d40c683f700e6 0x464101403f804e 0x3444688050312) (w 0x1062ef895f004e 0x37c276849506e9 0x2b3a022c7ed03ea 0x265c039804500ca)) (q (w 0x10c1f883f7006e 0xfc1f683e90022 0x14b43f6895f0056 0x10416085df031a) (w 0x11dc5674045804e 0x9c02082c1008a 0x37c1458270808b 0x1141db8acf00ca))) (q (q (w 0xfb41f480110086 0x257c0fa803f07e2 0xb043f680730056 0xfe01385df0082) (w 0x19c423e908b1b0d 0x265c0e2803707da 0xb0401f811d09be 0x634015895f03ea)) (q (w 0x177c0208073004e 0x10e41f0403f8fda 0x39c25682930162 0x10c4cb811d03ea) (w 0x2e541f683e90022 0x3403688bd006e 0x1cc0c6802b001e 0x257c01385df0082))))) (q (q (q (q (w 0xc6c3d640458fda 0x67432f80450992 0x1c01f910d0c86 0xfb4762808b0e92) (w 0xdc5ca83f102fe 0x3c006806d117a 0x104039818d0056 0x1162ef80270fda)) (q (w 0x114145833901cd 0xfa408e80110086 0xdc5ca899707da 0x340fa806d117a) (w 0x634007802b12be 0x177c0208073004e 0xfa40e240458fda 0x1c6c0bf404b8236))) (q (q (w 0x2741e783f1131e 0xdc2338a1f172a 0x59408e835d1d8a 0xce414784c9033a) (w 0x10c55b80df0626 0xaec03180070022 0xac321829d056a 0x1cc025803f221a)) (q (w 0x177c020818d0fda 0x19e0fa802712be 0x12041478fc906b9 0x10e02180df01ba) (w 0x47402e84330161 0x72c0e2807b006e 0x194021801107da 0xfc0258067008a)))) (q (q (q (w 0xac020818d00e6 0x177c4af802703ea 0x1d2015c5310fda 0x7d42e580691c92) (w 0x1b5c32e402b8056 0x2ac5a18139215a 0x9c1ff819703da 0x3a9a01fc02b03ea)) (q (w 0x95c12c8217186e 0xffc00a80bf04b6 0x9c0158d891e12 0xaa020c00d03ea) (w 0x10b45464043815e 0x104013802b0086 0x42e422f403f807e 0xfc52d80990d72))) (q (q (w 0x9c0158d8907fe 0x34a020c00d03ea 0x10454687d70086 0xffc006803f14b6) (w 0x7d4013802b1b12 0xbbc06681ec807f 0x7d42e2862b0272 0x9c01583ff001a)) (q (w 0x86c16c400d807e 0x3404782671622 0x9c01583ff007e 0x2a6c3e2400d83ea) (w 0xffc00682b91ef2 0x91c49e8f09000e 0x167a015c3951b12 0xac0ab403fa23e)))))) (q (q (q (q (q (w 0x1ae44658a4f011e 0x3624123803f018a 0x3bdc205813f0442 0x8841ff82ef07fe) (w 0xfe61880608057 0x233c1ce8ce51471 0x96c12b831b09a2 0x1b5c3e28765006e)) (q (w 0x293c006820f0216 0x1c465824b118a 0x37fc77b803f0083 0xb6478482211862) (w 0x10201fc02b0442 0x234c1258d910802 0x1cfc01f84010056 0x120c24d8fa08083))) (q (q (w 0x11609e85428087 0x52c327880313d9 0x3554058891b1226 0x242463b831b19ca) (w 0x2414485890d1aa6 0x145408186d70086 0xac00685430a3e 0xfc20080070e2a)) (q (w 0x22c0c0822103f6 0x10409e828d015a 0x198c32a80b08087 0x10241458c770f0a) (w 0x10fc022851f0a2a 0x106020813d0086 0xd5c0dd8ae51595 0x97c12e84090d22)))) (q (q (q (w 0x11645b5829901b2 0x1242021c53f09e6 0x35c08f840900be 0xce434683370022) (w 0x60c007804301ba 0x185409c84370516 0x884004809f00e6 0x2dac47f805a8023)) (q (w 0x2f7c80181bb04c2 0x10dc29f8455001e 0x27c03986150272 0x102457240438442) (w 0x3b8c14980ed0dee 0x2fb4172815b0296 0x88419e83572032 0x4e40398183001e))) (q (q (w 0x83c05140458c2a 0x11406e8b6b14de 0x14fc00884550086 0x88400684370992) (w 0x100400387150056 0x4e4039809f007e 0x2912008c0410c2a 0x400c48c8a4d09a2)) (q (w 0x35a021ca6f041e 0x12e14c86f7052a 0x11422d82e71d31 0x10c02580dd01be) (w 0x1c0158221001a 0x27c004803f0802 0x44009813900e6 0x35a015c0410c2a))))) (q (q (q (q (w 0x37406f83390d1a 0x574076403f8096 0x83c20483110a26 0x44009802b007e) (w 0x1cc04f80090442 0x4602086150272 0x8da009c56f14b9 0xfe1b0802b8846)) (q (w 0x10636b860f046d 0xc7c53f86090171 0x1161e9840e8087 0x196202dc5d30075) (w 0xea43b5405d90ce 0x1864db895480bf 0x220c4898b051229 0x2c2033c909120a))) (q (q (w 0xcd42dc8a85174e 0x29247fb8841024a 0x243c45f85770aa2 0x1c5c5378f831ff6) (w 0x33c0e885df0cd2 0x29bc418891a80d3 0x7442ef8aa7151e 0x1a44854075819e)) (q (w 0x33c204804900ea 0x16e334805a80d3 0x22444b485770aa1 0x124214800112e6) (w 0x8f43a88b011466 0x177c5b687550eee 0x32c17a400183a2 0x174c11a80a900b6)))) (q (q (q (w 0x242c00386690002 0x33c0348007013a 0x150a000c409095e 0x2b92034c9130e6a) (w 0xf6c28984df1446 0x34d41998607150e 0x19a40ae8b4b1cfa 0x1d0c5374075895e)) (q (w 0x1de48c8f7f07ae 0x40e880751ff6 0x2ac2000c0cf0812 0x6000866903a2) (w 0x1d64918f6d1251 0x67be800d0001 0x21047c184fb0f15 0x43ac07c802508ce))) (q (q (w 0xbc33484bf1efe 0x10240678ffb02fa 0x13ec2e5407b8002 0x74403d81f5020e) (w 0x8d2000cf7d0002 0x2cc2e1407b824a 0x16540008a4c80fb 0x1245478c228003)) (q (w 0x36b4224828480ff 0x1f2c1e983d1154a 0x13544fa89590eaa 0x24c42a89e70652) (w 0x400a042c8e302fa 0x7f434140938002 0x2bcc036409989a2 0x2dc42318073057e))))))))) (q (q (q (q (q (q (q (q (w 0x142428f88eb0fca 0x7442e980a915d6 0x31646fd406d8cee 0x3e0c036898b16ca) (w 0x1d542bb8a7b0f76 0x29bc4d78ca50ea2 0x393a036cffb02fa 0x1eec3ec8dfb088e)) (q (w 0x143c5b287cf145a 0x5e420b80b50f8e 0x1d6c46e8571012e 0x4bc096898b08ce) (w 0x1584003806d00f6 0x25fc4718919010a 0x5f45268a6f09a2 0x23c4246406d9ff6))) (q (q (w 0x1b9c2a586eb1846 0x2e444d285710ae6 0x2b60be89af194a 0x393c5cc80f50361) (w 0x269453d87d916ca 0x1eec1b740af8ea2 0x3ac66c89a107a2 0x814246842f01e6)) (q (w 0x153c2a58545189a 0x1b5437186df0dce 0x15cc2b880ad024a 0x151a062c4d10eb6) (w 0x1f642178a2d0e6a 0x2bc0628e4f171e 0x244c233875b0ae6 0x22fc0568125046a)))) (q (q (q (w 0x134403686d5121e 0x3df45378a4d1ff6 0x225a036c0930812 0xa6c2168367008e) (w 0x26942ea87931efe 0x2e9c02b40479232 0x26bc43c81250462 0x246404280470bf6)) (q (w 0x8ca02bc17d149a 0x302448d408590a6 0x944208883010a 0x5f460380570daa) (w 0x29340ae8ffb08ce 0x1b401790eb1efa 0x165420480010126 0x15e59f840c8003))) (q (q (w 0x16f2000c00d0001 0x1482036c4cb0b06 0xe64393808586e2 0x2f410c409380da) (w 0x201c04c40ad9c32 0x1163c98045015f 0x420485d30ec9 0x15a4195830e817b)) (q (w 0x33c48c40c5831e 0x3dfc0d088788197 0x5b41ea87750ee6 0x246449781d1112e) (w 0x2eb43f240cd89a2 0x34e28d88fb14ba 0x166c70d8bc51331 0x24bc06680d30ade))))) (q (q (q (q (w 0x26444a8898b12de 0xb3c20480010196 0x74a065c0bd03a2 0x165406540cd8baa) (w 0x34e0928a968197 0x36621c8a89129d 0x75a06ec6d50621 0x102406e40df825e)) (q (w 0xc42065c0cb0002 0x2ce42e140cf819e 0x162c2c6823681c7 0x420480ce81d7) (w 0x11c06981d281db 0x118c0b38c0710aa 0x400c0758af9032a 0x32c5268ffb01ba))) (q (q (w 0x165407680010812 0x199c01d4001801a 0x11e2bb85f28077 0x1c82065c29d0351) (w 0x3b60be817512ae 0x18d4079cc3b0819 0x244c73a890881eb 0x2b047c340f99216)) (q (w 0xd6203836b006a 0xf3c14e85b3000d 0x3584180841f05fa 0x37dc47684ff0626) (w 0xee324803b1402 0x74401d83030069 0xa2a01ac0010c06 0xee50086ef0d92)))) (q (q (q (w 0x101c1558277073d 0x150c09280788207 0x40c26481078cc6 0x180c01d81d10dae) (w 0x2c201ac0350002 0x4dc1c441038786 0x195425082891c5e 0x31d40818cb11fba)) (q (w 0x44b686030cd2 0x2a8417f833a8207 0x1c5c181840706d6 0x25b430186690206) (w 0x40e00080350ba2 0xdac15583351d65 0x4441e1828a8223 0x174408881028237))) (q (q (w 0x41a088c001006a 0x46c08884c90dae 0x74401a85d10206 0x19341c440358002) (w 0x285c0488be3178e 0x180c334801b0ba6 0x41e3018a7e8207 0x44633484e509b9)) (q (w 0x208ec6c10de1 0x1bc4d9411f8222 0x269453b8a111dda 0x104400387930f36) (w 0x7441a78313065e 0x13240838f87071e 0x1be0008035023e 0x7441b58335075d)))))) (q (q (q (q (q (w 0xa2a08fc06f0002 0xd4037811f10ce 0x1b2405840358002 0x24240da880680df) (w 0x436b820d1082 0x242462989f4823f 0x218421786d71082 0x267c08f86ef0d92)) (q (w 0xa0a08fc001006a 0x2562096ca51047a 0x212c4b8896b07ae 0x4be491894500c2) (w 0x142c48581e11209 0x47c09786d71236 0x391208fc035133e 0xd45ee812f8dae))) (q (q (w 0x53e36b8c52826f 0x3364286834d01f5 0x123416d84b908ba 0x9340a28573016a) (w 0xc2a480970136 0x52c12740038a9a 0x3fac46e888308ce 0x111c67b8be0816b)) (q (w 0x15dc3dd85191106 0x1d542b785710ae6 0xc2a07dc9af194a 0x3a42f68a4f0562) (w 0x3ec09281310a8a 0x2d404580970136 0x3d546288211065a 0x1b5c45f800310c6)))) (q (q (q (w 0x51630586770db6 0x157a0aac6d7121d 0x1a428485e717d2 0x18d451685430a8a) (w 0x2ba436b87d9024a 0x19dc0a289bd1722 0x53c45781550bfa 0x25ea034c8d717a6)) (q (w 0x494098854301d2 0x3a407d8b9081d3 0x50c05a80970136 0x1b2c36d80d70422) (w 0x1b5c45f890b0dde 0x26c45aa8056816b 0x26f45b987e30116 0x218c2e880030c9e))) (q (q (w 0xe8c38f8331052a 0x1b5c48588bf016a 0x2c437b838f0db6 0x55446b86ef0d92) (w 0x2f7c0348bd3029e 0xd4000811f026e 0x1a1c482400384fe 0x9fc04e86d71216)) (q (w 0x1c201831b1882 0x7445ef8bdd0006 0x1042001c035026e 0x28b46394057864e) (w 0x16f409287d90a86 0x1a60be85751e16 0x22ba05ac39101d9 0x4bc5e981ab00d2))))) (q (q (q (q (w 0xe01a800317ba 0x2dfa034cbf1123d 0x26bc25883871356 0x13444c985d513d2) (w 0x444480a40e982fa 0x17544d7807b070e 0x2f2c4a983d702fa 0x39144c2806901d2)) (q (w 0x15e1c9805681d3 0x1fc412a8f2305ad 0x5dc1b484e30972 0x37e04d80de81f7) (w 0x3ec03a807b1949 0x295c0a6805701be 0x26c43ac8a2d154a 0x1f8c3ec87dd0fb6))) (q (q (w 0x24ac48285750b7a 0x24944618931123e 0xb2c11a891280af 0x245409283d70aea) (w 0x74403c891b1212 0xe1c785407582fa 0xafc51c4079888a 0x2bac058851f1b4e)) (q (w 0x19dc2e988b7107e 0x84c62c84b281f7 0x1c01680fb1716 0x26bc3aa85610f76) (w 0x10bc09d402d80f2 0x26342a185450a12 0x744016812500f6 0x1e44c9895300f2)))) (q (q (q (w 0x3a436d805700ea 0x147c2fa402d84e6 0x369c15f88cf1ad2 0x8d4054883f0162) (w 0x15e33b85d3116e 0x1d62de8a090a4d 0x136404d80231015 0x1464076844708a2)) (q (w 0x337c76a8391070a 0x13bc246402387ae 0x269455280df09b2 0x26f401187930f32) (w 0x337c06f80b48047 0x8c3f189b10eb2 0x1d42c1857f019a 0x18dc41e83270642))) (q (q (w 0x1584003805712b6 0x255c46680010db6 0x8e49083d712ba 0xa740508abf0351) (w 0x3cc4ff88cf0d6a 0xe1c1c5851f0626 0x151441e80071092 0x11ac68b8ca10a86)) (q (w 0x49403d895b0c6e 0x242c4ab80010046 0x258c49083d712ba 0x9cc074802d1286) (w 0x8e00080350006 0x1844b885e11219 0x9cc011892312aa 0x562001c0010006))))))) (q (q (q (q (q (q (w 0x1f6453b87e30eb2 0x260c09688128047 0x27418d8be50d06 0xae210802a805b) (w 0x46a01ac42f11b1 0xee301803b0ba2 0xe8470a86571a69 0x3fc7c3832f01ae)) (q (w 0x100c36b80578c06 0x3852030c6690e2e 0xe3c35a807581ea 0x3e1c3ef832f07ae) (w 0x1ee36b80799236 0x100c66885d10ed1 0x40e8806100f6 0x6d4022406197a6))) (q (q (w 0x6dc607407b8652 0x144429d86510de6 0x43c36482e10856 0x84205ac0b90162) (w 0x34f466d824b0402 0x193c23981f715f6 0x174433780b9016a 0xe2432881f6819b)) (q (w 0x2c5c2e086cb1ab6 0x33430484390dde 0x17443378c410806 0x2e2463a80b4819b) (w 0x30ac4d040df8cde 0x269453b861703a6 0x3a6022883d15c6 0x336439883711f15)))) (q (q (q (w 0x10d46118b910692 0xea2076c32702da 0xf7c04d8255069a 0x26944e181d507b2) (w 0x1bdc1c78d050f26 0x13c050830b0bda 0x150c2a2851d149e 0x3a419380ed024a)) (q (w 0xfd416f888302da 0xcb432d8711079e 0x181410880810592 0x31d405c81230916) (w 0x243c33b871f0c3a 0x22fc48a807b1082 0x33406f89130db6 0x13e36b800103a2))) (q (q (w 0xc6c04e8b7b0089 0x37c489804f000e 0x22fc48a8e45019a 0x436d86d71212) (w 0xc0308bd303a2 0x2404530824a809f 0x1a242a18bad0a6a 0x182405840818a22)) (q (w 0x20604088230137 0x59c05380cb06b5 0x4cc06282190496 0x49408480ed1106) (w 0x151429f83130642 0x17f42f485e721ba 0x109c24584731046 0x243c36d80810842))))) (q (q (q (q (w 0x246c1eb8915117e 0x1ec42085d1120a 0x242445f89151c8a 0x12050c6db120a) (w 0x18fc70d844f0afe 0x1ca401180211432 0xf5c04e802d0636 0x4cc27e80868043)) (q (w 0x4d42b48b57009a 0x76c2a1808b020a 0x7444f28b790a3a 0x5040af8484805b) (w 0x14442a185671502 0x1bf2026c1330162 0x26c452b8cdf1896 0x17f406388131012))) (q (q (w 0x109c31b83d71046 0x244c0bd85ef009a 0x31d438f861d005a 0x8400386770142) (w 0x2454722807b1082 0x242448288bf1236 0x13c03080030db6 0x8636b81d10002)) (q (w 0x205457c83251fb5 0x1c5c1b085390806 0x10c28d86690c06 0xb63b285d30056) (w 0x414652856f0d61 0x8dc5ab81671456 0x4942f3868b0d7e 0x154c54b8a0511b2)))) (q (q (q (w 0x13603487650a36 0x1ad456183830831 0x2974345856f098a 0x2364092824b0bce) (w 0x174c28d8a97140a 0x10c4c983d7082a 0x4c125404f83a2 0x2d5c0b38105194a)) (q (w 0x179c34586bf046e 0x146c54b88d9024a 0x13c2688a050ba6 0x2d5c39690d48027) (w 0x3cc11b88330706 0x1a2c35a86bf0dfa 0x146c54b88d90bce 0x254c7e0804f87ae))) (q (q (w 0x174c016804d0026 0x74418887650086 0x4e00080210006 0x304c2be869d1039) (w 0x252c5dd88888043 0x146c42c803e805b 0x185c74a8912807f 0x170c26488dd08c6)) (q (w 0x1bf414e856f0c6a 0xf7434e835b0dfe 0x20c441816d07c6 0x16fc3d88984809b) (w 0x3b3c05c8cb480c3 0x522034c42f0872 0x1ee2a185450a22 0x295c53d8a330059)))))) (q (q (q (q (q (w 0x20e2178b16805b 0x254a043c1f91211 0x62016c943005a 0x147420e408b863a) (w 0xb6016891e8143 0x165400389dd1111 0x221444c88391e12 0x31612590b4814f)) (q (w 0x2fa063c2f304e9 0xbcc16340bf85e6 0x3a620080068197 0x331a076c2f31175) (w 0xbcc66e40f385e6 0xc6179803081eb 0x1a07dc2f31afd 0xbcc75941059b8e))) (q (q (w 0x43e56880068213 0x1da208dc2f320fd 0x44b4003411f85e6 0x4c638f8006825f) (w 0x1d32099c2f31049 0x1874003413585e6 0x4ee1798826826f 0x289a0a2c2f30e0d)) (q (w 0xbcc17a414985e6 0x53e15b8006829b 0x33ba0aac2f31005 0x15c003415785e6) (w 0x1e03c800680af 0x1be304806f0de5 0x8203cc0370b8d 0x88c54740218d42)))) (q (q (q (w 0x2f605e80b682b3 0x87c55d81051475 0x61c10c410581d2 0x8d4221814c82b7) (w 0x5362e9866f0152 0x552037c06f0ded 0x165c2398711192a 0x15d468941558c9e)) (q (w 0x2e741d0839e82bf 0x198c2a141619f0e 0x9ac04141638272 0x59600989228107) (w 0x165400186d7029d 0x53e36b86131d46 0x4c4b585611289 0x184c7518595029e))) (q (q (w 0x53435d814f8dae 0xba0a7c6d7029e 0x1b5c05e814f007e 0x1154088414f801a) (w 0x16dc04886bf0162 0x53c301801b12ce 0x24605e86d70ba6 0x10f205ec4230371)) (q (w 0x3247fc414f8dd2 0x16540b241758dae 0x5d435d88a302cb 0x5e60c3819482ef) (w 0x15bc2c38921110a 0x1e7a0bdce650926 0x23841ca88131362 0x41442188650652))))) (q (q (q (q (w 0x247c0bd8a8f0022 0x248c0b288a30b2a 0x5dc49886370dae 0x5a404889291256) (w 0x12482282ca820b 0x2444948cf3151e 0x3ad2024c9211262 0x88c42180a7208a)) (q (w 0x171c02488a30452 0x165401f891f006e 0x5dc4988ffb020a 0x24ac04889290dae) (w 0x28443e488368093 0x379c394879b0c6a 0x2acc7eb8a28814f 0x247c053c0a7079e))) (q (q (w 0x24ac36b8ff90b2a 0x2482082c9230092 0x2a3c2b7857502f2 0x165448f87291ed6) (w 0x24c431b81651146 0x24a436b8923020a 0x416024892b0122 0x56441e416582ea)) (q (w 0x170c2b084c91146 0x165401b891f0b8e 0x1b5431b892f007e 0xc6c08281651262) (w 0x24449486d70092 0x185c25a40499256 0x3cdc470809509aa 0x1260068048820b)))) (q (q (q (w 0x9ca0acc001016d 0x56436b80430b2a 0x5d62ca801282cb 0x29c45341779166) (w 0xda0bcc8ab1166 0x25c20bdc31f0086 0x5d445c417d81aa 0x13e027876482ff)) (q (w 0x16544538e65131e 0xf5c0ba8ea30c76 0x59436b809102fe 0x5dc02486bb02b2) (w 0x13c00141758d76 0x25c435d88ab0b2a 0x12436b81750bba 0xe0ac809102ca))) (q (q (w 0x14a4701803304f9 0x386c31c89bb089e 0x19fc5de80451c9e 0x1f8c409859512a6) (w 0x239c4c190231056 0x1b6c0b28049131a 0xc18d809102b2 0x3f4401a80528067)) (q (w 0x1b4672844f0afe 0x19fc2688e4f1c36 0x2a9450885951296 0x1e643cd897314ee) (w 0xcc67390f70f26 0x59402486d70636 0x1a2a019c0910006 0x236402085e70d7e)))))))) (q (q (q (q (q (w 0x25743b2851b152e 0x22cc008889314da 0x2c342ca894d0026 0x264c4c38ff321ee) (w 0x59402486d70066 0xce048800302b2 0xcc4b5817d12d1 0x59402480910006)) (q (w 0x3240ac4003801a 0x3012019c0030dae 0x22e44a988571716 0xec44fe8660806b) (w 0x20ea020c38b070e 0x74c027c8b11702 0xd7c01a85d50082 0x106799822d151e))) (q (q (w 0x171c35d80910066 0x165401b85c30992 0x1b5c0018049007e 0x402c01a405382b2) (w 0x7fc42440359172 0x16643b985fb16b2 0xe543308793134a 0xd41eb80530052)) (q (w 0x165401b85c30992 0x56436b8003007e 0x12404880330d76 0xcc0488035009e) (w 0xdc2e184c90d76 0xc024803f0b2a 0x383a019c1590dae 0x144c29d854301fa)))) (q (q (q (w 0x14c01981a30d7e 0xfc2ca80370b86 0xc36b81590d76 0x32404880408067) (w 0xdc2e184c90b8e 0x1b5c024803f0b2a 0x198201ac00302b2 0x1fc4d2822f0f26)) (q (w 0x171c064859914ea 0xfc2ca8395006e 0xcc0ac86d70092 0xd600180350052) (w 0x22cc45880d51171 0x1b5c0ac80c9006a 0x24401980030092 0x26340828856806b))) (q (q (w 0x2b0c410895a8083 0x1bbc35a804121ee 0x29dc4dd89c70bfa 0x103c3cc8aa50f26) (w 0x13c0a7895c809f 0x1e4c3ca8a77005a 0x2c34547840f072a 0x132401482290446)) (q (w 0xdc2e190c50b8e 0x2dc064803f0b2a 0x244019803503a2 0x3400180490dae) (w 0xb607487168007 0x342019c0ff0211 0xb445140358446 0x42c49185950026))))) (q (q (w 0xb600680030cd2 0xa3c3518c630749 0xd3c7c387df15aa 0x248c2ca80131146) (w 0xb408f85d10216 0x2440ac81650006 0x36c2e1402d801a 0x59436b88670186)) (w 0xb400181590122 0x7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1523767),(2,36271648783038509220282407),(3,76171514199670294776758304),(6,33),(8,123155973906577),(9,8265069188806208651295),(10,657604719695413264),(11,131953945624688),(12,309519165923789312967666040849),(13,136904969724018),(14,1013431422797365278),(16,563013181447299101),(17,13023761647441990115342),(18,15100780598),(19,1523745),(20,15100739608),(21,14698487922),(23,129207717544050),(24,626468389049454893912495833135),(25,1139547611097481263),(26,132506251944093),(27,121510666289266),(28,1013431426220671090),(29,1139547611096817779),(30,1135039063399415997),(31,136904298946674),(32,61151262878705704500226943851619278895),(33,139104932814962),(34,8356649896469650134212626534907936),(35,3579078218551633723421),(37,136899399327878),(38,517266584792793865767211159728089347571726),(40,17780392065163277217872536828129804305),(43,1139547611096072238),(45,9335137998014477090930),(46,9187564047071047721074),(47,1328580582980009990),(48,871582331249792817666055667744),(51,4868357723081329061295083405885472),(52,827020418881294854206242807839),(54,12987070831176561827872),(55,139104932692152),(56,616566683415326498249984049267),(58,616566983838568085982424793120),(59,76171477229638546214010912),(60,1013429776751526002),(61,14698512534),(62,139103322112200),(64,9298280534266097533043),(65,127551066923047),(66,8276094665860160089348510792810521),(67,594281948618191186839449550879),(68,1292595219489218592),(69,309519165923789312967598931985),(70,15100780659),(71,102815008792729),(73,479138343840596640478122039811007288967193),(76,68462706006797076431181616504333680672),(77,136904835760332),(80,14698094739),(81,74957570217160815134760992),(83,626472919717040038660368883744),(84,15771689074),(85,442401),(86,71032509456153477731557530),(87,8356649896469650134206578952519712),(88,14228750536),(89,139103322218696),(90,76473745627640325304025274),(91,16643448862),(92,139103053766856),(93,120407060594802),(94,76473745650166570784825548),(95,7600707155339020124207),(96,2914855809863475519513),(98,9150666055322189250694),(99,92370185011247),(100,139104932864114),(101,1053936882281431087),(102,76473745591611527076757619),(103,1117025213437395058),(105,14697775127),(107,136904768290968),(108,1085487920209977458),(110,14697832562),(111,9335174026812033032378),(113,1013430877135945842),(114,1135044011470069875),(116,12819095598),(117,123709890977906),(118,1121528814137917487),(119,9187577489144211177504),(121,1121527164670066735),(122,136905372745775),(124,104580717454789893650038810),(125,1071980969416769583),(127,139104932995241),(129,9187564045424800678002),(130,911224825362320089969479507985),(131,139104932995186),(135,1121525511173849134),(136,136905372598386),(137,623994323982922511496608399392),(138,616566076258701102234049364000),(139,3166841946426044148029137236295895989476368410),(141,5132029043093134382840376762351663),(142,1121523862712033394),(143,9298280541963685740591),(145,76473745650166570851860680),(147,15089589791725851959306),(150,130869909538296972857040910),(151,16174538798),(152,136904365645870),(153,70729171052474813538975791),(154,579413369261765577323871879215),(155,15167709230),(157,70730241049206080897441839),(162,15168299055),(163,716158662817660982),(164,9298244509313879031855),(165,139103053611165),(166,1058448177684693039),(168,264946674421302480245042307089),(169,1139531116342476954),(170,626469599635625605209160671279),(171,1121523865732325423),(173,986399382491619485),(174,136354274689230),(175,75264524164657479971987488),(176,136905372303513),(177,9298280541958651977843),(180,1957934),(181,2029358046730835386382),(184,139104932946034),(188,42041886280968200050169602117076254750),(189,139104932708466),(202,120960977158258),(209,123709286916241),(215,616528295297606215073251319840),(216,34458075608697675058839570),(217,139104865214519),(224,139103321710737),(225,12322785372643577421855),(237,542281209981927381692559122446),(239,139104932528309),(253,14698143891),(262,13577925162664375484470),(264,98967590600819),(282,15771811954),(283,120410751991922),(284,123709890977992),(287,262473513392659557448776220682),(288,8634058098081557733406),(289,7600900817820719300686),(290,91819019944070),(291,94018043199622),(293,124804368777350),(300,95117554827398),(301,99515601338502),(306,1121528813467312242),(308,23757471843),(310,1324087979945549830),(313,1139547609553813618),(321,1072086298937728802744458010638),(323,106390084321065885076414496),(325,132505379938449),(331,12986944727088460570656),(333,139103321661585),(343,10551803340134145040398),(350,1121520566727778418),(353,264949393471234821048244518918),(361,279806791223248854758038175773),(368,1139547609620979900),(369,8781708649256550039720),(379,1080984870673580113),(386,1139547608681250930),(390,14508844018487257410486286),(391,120410684883144),(392,14697775158),(401,132506251927705),(416,1139534414675697817),(417,98967926169768),(418,9335173996571838972018),(423,136905372336242),(425,76171477031510404481728626),(426,124257364500594),(428,98968060182643),(429,18136064199188913963876374),(432,1121511769628016754),(433,1121528814138425517),(435,16644243513),(438,63140865398124028221031242144504447048),(448,1022662088029581465168818470943),(454,1121528813467607154),(463,1121528810447405224),(474,9335137985368885264541),(476,76473597981625192914854075),(477,37783101309053561758670880),(515,136905372598445),(516,2031731),(521,139103321718941),(534,15100780689),(549,945842793569402910),(550,7464223873909382364845528995692578),(553,9335174029561348718773),(555,128107802738802),(566,817074581993870206836018864138),(568,132505983991922),(572,9335137998015416565948),(590,10268860530),(596,1769969634775760968),(606,123709756219537),(607,139104395993202),(608,1013397887357427826),(614,1139513522008613021),(620,111234162421339913628229664),(623,1139527814250438770),(640,124259512238194),(641,1080987069898670224),(642,1008923428546789520),(649,14295916658),(651,37480722275694266527842348),(652,36271464338120168576712728),(653,14698569842),(667,309519165923793816569373777949),(685,27808651527870649867649038),(686,130869909533786226404089873),(688,4169319975268645077023),(689,121510196109427),(690,542281209391555010140188172302),(693,1012731670813146644380595273760),(708,11806479219253095694365),(714,207),(716,1013393482733314071),(723,1139527816330846322),(724,990912328102273183),(727,1135030266232520860),(744,15705333875),(745,15772442738),(753,1139531116543623282),(763,1711436585662906397),(767,8634062628076712550547),(770,139104932823221),(781,9150638968849547518027),(786,1695934),(787,42041886290876557101050566570824499352),(797,8855491084563197567006),(817,1135044011469987955),(825,9335174027361251868786),(836,136905574080722),(849,134705409843314),(855,134154512908402),(859,136901345615986),(861,1302574),(862,139104933027954),(863,136905641074802),(870,9187537009532244058246),(872,1135043461982617780),(886,124259511984242),(897,940910601039015841514897768526),(900,76473450488742895968469198),(905,1139547611097563361),(916,34156139337725794039750688),(919,557105359801759038414996586510),(921,97022052818082243702677518),(923,1013396787845799966),(927,1302663),(933,3416349),(940,3547423),(943,215512333041718),(944,224308426063926),(947,3186983),(950,3350823),(951,9187563984943539552285),(960,3219811),(971,1080977165501472815),(974,1139534414541709485),(976,130855911104678),(982,309519165923762285324668370958),(984,12987070831177367224352),(989,3481935),(994,1080944184179867760),(997,2066251526631850197006),(1003,702641815480746012),(1007,16712106225),(1011,1053922586415644778),(1019,309519165923789312969746538528),(1023,1531950),(1026,842271545871089778),(1030,1661890388665163808),(1035,132504641470609),(1040,9298212941231439978587),(1041,1135044010866016371),(1047,2914833288017047978015),(1054,4169450593402606714912),(1063,37783101309053011130318877),(1075,136905372639346),(1079,139103389261938),(1093,124259646742642),(1103,8855450586257318068368),(1115,136904969887858),(1125,927821796849270862),(1127,981864992377716826),(1129,1008886590141939808),(1130,1008892086827352125),(1131,14631379059),(1135,37781108803955435071840278),(1140,5800996955117583566308168236785678),(1147,194067560792096),(1153,124259512262770),(1174,247724369865023502),(1188,1013426478417846350),(1196,4169319978016350355473),(1199,123155906756641),(1203,1121530463406276722),(1206,136905372745894),(1210,37783101309053560886132765),(1223,9298167939323516395550),(1226,23879015370789649801011222),(1234,3383583),(1236,37782879903088132489469969),(1238,1135044010866090099),(1240,3547457),(1241,871585958248666644077842006032),(1245,3383599),(1247,1121520016501768337),(1249,3383611),(1252,76171514199766510232281202),(1263,1441214006924009504),(1276,10551974489564368805902),(1281,14508844000472858901004302),(1282,14697947250),(1283,2213825479221526577166),(1286,855771900802179214),(1287,842260551895662620),(1288,3514721),(1289,2892097),(1292,2213825487468333629454),(1293,134155586986098),(1296,16644292638),(1300,1139547610761625714),(1302,3383643),(1304,27808651491857247890653210),(1308,1134987379708313724),(1313,139103322202272),(1314,4464621025927287398432),(1318,16644685902),(1319,80273610948662),(1323,3416445),(1325,7637807833260030681227),(1326,1053963273782313099),(1330,842261101920067731),(1333,842260551895662682),(1335,16644833376),(1336,1139547610493157490),(1339,3383631),(1341,3416411),(1343,139104932921458),(1344,70730278001249820706267283),(1353,711652314142883979),(1354,2066251526631850164238),(1355,14698070130),(1362,3481969),(1363,1135030266030686301),(1374,8634062628074497851506),(1378,1139535512979595432),(1387,2213825487468602064910),(1391,10551893420373096783894),(1393,2213875027614258954266),(1398,7637807818416556548231),(1399,74962293205176722878677106),(1412,1139547609218121885),(1414,131951059410991),(1420,13577366650333239574576),(1423,1171591),(1424,7010605014608772218995),(1425,1139547609687761010),(1432,9335151511563212128460),(1441,8301890604520008982667),(1444,1139539913039519931),(1447,1013412731167121555),(1449,648548036309671951),(1451,120410617782426),(1455,9335151500564874297500),(1457,1441220603993653277),(1466,10551803340134145040406),(1468,76171182144862932320731270),(1470,75264413979659922675400818),(1485,15089999657227509891106),(1486,16711491737),(1489,23878461864881898305855505),(1491,14295416946),(1494,1720455),(1497,8264825944945019052046),(1502,13577312604388260962351),(1509,9298140911124588765262),(1510,1058466873409683661),(1515,7489814993672769626129),(1519,16107069552),(1553,2213861508018545573910),(1554,1139544860908806301),(1568,1925310),(1570,136905574121529),(1571,1022604971449958754996294475818),(1574,4169432579003828797472),(1576,1253511),(1583,12323893258702270578760),(1584,1657386792527724591),(1592,16175087817),(1594,136905171419337),(1595,1646742),(1607,4612231007314788188192),(1610,1058466873409265803),(1616,1228935),(1620,1135044011469906035),(1627,226511810953248),(1640,16175161534),(1650,37782510941179011878223904),(1661,1139547611097555113),(1667,1139540462795333820),(1669,1135020366264647741),(1677,981843547941068854),(1681,1441220603993825312),(1682,14315123789751940145186),(1687,16174768287),(1698,842260551895662646),(1707,10551947455322220896270),(1729,1441184319573041169),(1732,102815075917971),(1740,11806425144171730042905),(1747,1071985919098724522),(1749,927828394320977935),(1753,12987070831177165439005),(1758,12322934001327489499150),(1759,1657386792527921199),(1768,129203220398110),(1769,810742502202261534),(1777,1080977169931051089),(1779,1441214007192444960),(1781,1135026963334570077),(1783,9150566928848098377817),(1793,1360149213027319846),(1801,76171514199768713148104873),(1802,136905372827824),(1805,12987016787981905813536),(1810,1139547610761617589),(1818,11585037196439035723823),(1822,66497856761726133561598091),(1824,9298140884736309698590),(1826,1080977166776803382),(1830,927828388281180175),(1831,12987016787981637378080),(1832,3579082725449796026397),(1835,4612208486565456117789),(1855,124806650757288),(1863,990912328102273181),(1864,1058466323049701515),(1866,129758144315562),(1882,37783101309053563033591825),(1887,1053944571010342955),(1894,279803768724178316658479456278),(1895,12322780866295170981919),(1928,12765583798204147130397),(1936,16711753912),(1939,1085491220019667089),(1947,1360130521329647633),(1954,136904834940982),(1955,136905372442797),(1960,252227419736555537),(1966,34156139369238346242318368),(1968,2914855805465093472273),(1973,34156139337732942140399648),(1980,34155733486838174024327200),(1982,16644784218),(1983,16913465468),(1985,16644276252),(1987,16712081592),(1988,309517351944682983435171766286),(2001,139104932765880),(2013,15771877406),(2021,136905573605529),(2024,9298212975316300472413),(2035,32342344752912628957028366),(2049,16644964464),(2054,9298275991627162722397),(2055,9298086840441269624910),(2057,9298240005716868702286),(2059,264946977058585738679398121486),(2067,8781708649256550097035),(2115,856725236946700783730016108570),(2128,990912328303599755),(2143,13577884615420161097782),(2146,123709823377561),(2149,8855279415932480438384),(2158,623994322211665750064930095136),(2165,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567623 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb6125824512d9 0x44a024c4270179 0xc48a884109b6 0x14e1b685ba809f) (w 0x2284009c0131219 0x12da03fc5950006 0x55a041c2f90106 0x4403340918c12)) (q (w 0x1654001891b009e 0x1aec03f404f80fe 0x242c0aa807a80cf 0x210400888831e22) (w 0x10bc28484b7012a 0x242448285450a86 0x2f633780030b2a 0x1b34304843908c1))) (q (q (w 0x55405a40c38e7e 0x7245848120816b 0xe3c44181df0296 0x379c4ef83cf07aa) (w 0x1414f8e0281a3 0x393c2a4854d0a2e 0x31843418e1b052e 0x1e643cd8aa51422)) (q (w 0x30c05a890b01a2 0x78c0f288630096 0x310405e813d0272 0x29dc4dd873f0df2) (w 0x24244828045145a 0x184c45f831b0b2a 0x1600189190cde 0x26b40fd8c95149d)))) (q (q (q (w 0x437467285fd1216 0xc6c48280051236 0x391452289190e7e 0x1fc03389150b2a) (w 0x1a7c62340058006 0x39444858e350ade 0x4444182d307aa 0x3afc4898f371082)) (q (w 0x1144dd89c3000a 0x242403f88bf120a 0x19c7228a450636 0x1600189150b2a) (w 0x1600280031219 0xc022ce450145 0x13a025c0670b2a 0xc484814d014e))) (q (q (w 0x14033804b0b2a 0x16001891500fe 0x2432025c0031229 0x2282002c003000a) (w 0x1aec000c0010006 0x3afc0b98ae2809f 0xc440a683d51216 0x94204831b1106)) (q (w 0x13c0028003120a 0x13e00189150002 0x170a033c0cd01bd 0x31dc03d823909e2) (w 0xb4404b823e80ff 0x295c37e804d0736 0x237c3a883990d3a 0x4945ba8c2306b6))))) (q (q (q (q (w 0x218c033891b00fe 0x1654484890f097a 0x94441816d07aa 0x184c00189051142) (w 0x68c3648b5e809b 0x246c05985c30c0a 0x13448588d70042 0xc0128883120a)) (q (w 0x170c2788a80809b 0x12f403f82390282 0x3e8c364862680cf 0xa6c05985c30346) (w 0x19c48580211236 0x1744098813718ea 0x5a40278595009a 0x140128883120a))) (q (q (w 0x3c8405840218006 0xb8c25e83a508e6 0x43c017801b057a 0xc4200dc1690ba6) (w 0x9a429b404d8006 0x1d7c06487811236 0x242c01288830db6 0x8400d8913009a)) (q (w 0xf540b689591082 0x9448488a11106 0x13c2ca8003120a 0x224157401b800a) (w 0x2284726888307aa 0x16540018905004a 0x172c03885c68043 0x14010801a80cf)))) (q (q (q (w 0x8635d801b8096 0x29dc552820d0105 0x360c3c987991376 0x210444184d5012a) (w 0x165400189051212 0x12e58680670446 0x26b42fe831b21b9 0x7042e585c70992)) (q (w 0x13c00d80030452 0x840258021000a 0x6c002804f0b2a 0x132418d80ee8043) (w 0x8a44df85cb0d7e 0x84027801b0d76 0xfc027404b800a 0x2e8a027c021000a))) (q (q (w 0x242442088831d7e 0x16540018905004a 0xbc038c6bb00cf 0x140258021009e) (w 0x3400189150036 0x140018056800b 0x8603680848037 0x4e2ca80030025)) (q (w 0x1400180071209 0x269465b40078036 0x220c1ea82af1f0e 0xc48280251c9a) (w 0x4c00380050b2a 0x3400188a10002 0x102401380068003 0x1e8423c8162800f)))))) (q (q (q (q (q (w 0x31c2e884071e8e 0x180c5ce80f3073e 0x3e1c3ef837b0cd2 0x2b47094013800a) (w 0x3fc1478ca901ca 0x4c08a80d71216 0x51c30186691f0e 0x1c013867b0b2a)) (q (w 0x10240008035121a 0x200dc003000a 0x246a00dc01b0e7e 0x35c07f828f00ea) (w 0xe3c35a873f0026 0x220c1ea8f870fbe 0x143018003120a 0x1c00d84090002))) (q (q (w 0x542003c0030156 0x4442084d30632 0x3afc23380471106 0x1c5c02d80e91226) (w 0x2434067890b00ee 0x165400189051212 0x1433480070002 0x1c06780048027)) (q (w 0x57479380708037 0x142ca801b005e 0x2ac00980070002 0x1c02640138006) (w 0x1409780008037 0x142ca8102804f 0x246a023c013000e 0x242c301815f14fe)))) (q (q (q (w 0x4c00380050036 0xc48680ab120a 0x4e00d8046800f 0x3afc793856f1461) (w 0x244c233802700ce 0x6c48581730026 0x1c01a888307aa 0xc48280ab1212)) (q (w 0x600080050b2a 0xfac0004003875a 0x1e1608000800b 0x2009c8050001) (w 0x644000401b833e 0xd60cd8000804f 0x2023c1970001 0x64c000404b830a))) (q (q (w 0x13e1e28000809b 0x202bc3c90001 0xfc4000405b878e 0x1c61e6800080cf) (w 0x203ac3ff0001 0xfbc0004077877e 0x20e532800080ff 0x2042ca6b0001)) (q (w 0x2d240004089969e 0x25e6a28000812b 0x2051cd2f0001 0x389400040318062) (w 0x2d66c48000815b 0x205ece910001 0x428400040c38236 0x3365078000818f))))) (q (q (q (q (w 0x2067c2430001 0x23c00040d1a196 0xe0018050811f 0x2028c1330001) (w 0x3a3c00040d5826a 0x37e813800081b7 0x2074c5ff0001 0x4ec00040ef8b52)) (q (w 0x3f61dc800081e7 0x207fc79d0001 0x1ffc0004103958a 0x42e59080008213) (w 0x2087c4cd0001 0x3094000411386aa 0x48652d80008237 0xd4a000c0170001))) (q (q (w 0x146c3768903175a 0x1b444458a5c802f 0x240c50d851b002e 0x21e0128086802f) (w 0x220c48d83e5081d 0x11b4767412f804a 0x15143da842f096e 0x1e4c09280550702)) (q (w 0xc6c4ef8a950f96 0x1a468d8ece8263 0x1a60848545085e 0x4242e880330811) (w 0x293c06381228267 0x4342b1816701f2 0x32842a180690a12 0x174404889091226)))) (q (q (q (w 0x1a63e987bf0212 0x243431a80b30e21 0xf3c1b280af089a 0x2a5450389a50542) (w 0x1a409281d7061a 0x22fc18d82831026 0x174404886d3121e 0x245448484090212)) (q (w 0x228409985951226 0x165472640698dae 0x1a608486d700d2 0xf3c37b82e10135) (w 0x49454a8a07071e 0x84204ac09500f6 0x182c48680b101fe 0x77c37b80990d92))) (q (q (w 0x26941c782cd0de6 0x2b7c54a8a07061a 0xc6c14188130db6 0x266084890f117e) (w 0x1324268807d1219 0x4942a2842f0386 0x1efc04a88d70132 0x243c45f831b0506)) (q (w 0x2f5a03ec9090212 0x24343888e950ade 0x2b408183431082 0x385401d871319f6) (w 0x1f448a86490066 0x1a408489091c9a 0x10242ca86d71142 0x1a616182fa8077))))))) (q (q (q (q (q (q (w 0x118c2b780db1105 0x1efc6de8e1b0b0e 0x3c402f407d8fc6 0x15400f827b04da) (w 0x286450381d50262 0x1e4c1f289a515ae 0x2434012812f1106 0x246c45f855300fa)) (q (w 0x243c18d812d0f7e 0x94399812e803f 0x7c4858287121a 0x243c18d812d0fc6) (w 0x42448489151236 0x2f34040401f8c26 0x102407280f50cc6 0xcdc28240558212))) (q (q (w 0x584411840706c6 0x24342048603022a 0x17da02fc67b0cde 0x156c3a8869b14ae) (w 0x220c0b7857d1aae 0x154485805f004a 0x31a00fc91b003e 0x8c52785bd0ade)) (q (w 0x49428e8ca100f6 0x76c03e875915be 0x245408489091c8a 0xc6c1f2883c80ab) (w 0x24411c85c30992 0x243401288830812 0x18dc2e8810900aa 0xa1a02ac913122a)))) (q (q (q (w 0x944868e450046 0x1544858f891106 0x244c484891b122a 0x47c2044023803e) (w 0x393400f85d10046 0xec36b88a10212 0x31c187401f8b2a 0x114a011c23914ba)) (q (w 0x24c2b54005800a 0x1f640108315062e 0xa9c17d403b8f26 0x4a43b6812704da) (w 0x1d9c136806880ab 0x348a02fc3171a4a 0x1f8c4d8805f0732 0x4a418b80550042))) (q (q (w 0x26940ea8adf01e2 0xec4dd809d0076 0x15626785188043 0x17642ed8dbf12ed) (w 0x25843d8899880bf 0x3400f406992de 0x1ee123810a803f 0x6ba03ec6d7012d)) (q (w 0x220c485831b0aee 0x42436b8909121a 0x1d403d408197be 0x31c058407b803e) (w 0x3cc02480b90186 0x174404880810212 0x7c03a8c410212 0x2c1ac80308093))))) (q (q (q (q (w 0x1408480490012 0x2600f80751882 0x1c42005c73f00f9 0x4040e681230956) (w 0x43c033814b06b2 0x424048800b0012 0x1d462080050ba2 0x1d46204009803e)) (q (w 0x1f5a024c01f0063 0x1f651c87c50b12 0x244c040c58712e9 0x2434441891b122a) (w 0x42400880490dae 0x32a049c009003e 0x144085835904c6 0x1ec09e81f280a3))) (q (q (w 0x7c03a8109017e 0x640ad890a80f7 0x245442089130122 0x8ec36b890d1236) (w 0x18c0f981ef0272 0x2c3403a810b00d6 0x7c03d800f0ba2 0x12404981090012)) (q (w 0x234a004c01f0e7e 0x28e446587c5050e 0x2c0044019919e 0x1d43124009803e) (w 0x3400f800900d7 0xcc08f40098812 0x334400440338212 0x102203dc01f00ea)))) (q (q (q (w 0x1ec2e880090066 0x1ee05f81f28013 0x242442083cf1ec1 0x141ac86d700b6) (w 0x1d4085829d0212 0x1d438b8669003e 0x1024004801f0382 0xfec02b405b8092)) (q (w 0x2d0c12c824704b6 0x24e004801f00ea 0x42402880910045 0x242e8801f00ea) (w 0x26b444f88228047 0x246c4278f4480a3 0x1b5c441890b1226 0x24084802300a2))) (q (q (w 0x8c0a4896c8047 0x24c08480490ba2 0x24046840900b6 0x4f4114807a8047) (w 0x8c0078075016a 0x260848009003e 0x3e4a980411325 0x26004806b003d)) (q (w 0x1d409f8b1f03e5 0x2c0068009003e 0x15f475a4009803e 0x232c00a8a3901a2) (w 0x11c04280cd0fce 0x2a94082400b809a 0x3ea00ac9bb14ee 0x42433785d30872)))))) (q (q (q (q (q (w 0x44c0a0401f8012 0x2a400485d3046a 0x21a41ca89088047 0x8e00480228083) (w 0x418d80a71765 0x42404e8009020e 0x1160228a6e808f 0x408480470ac2)) (q (w 0x2402140478012 0x11c0bd8a4c8087 0x2e438440478012 0xc4c3498855102e) (w 0x159449684c909a6 0xc4406e851b10f2 0x41c526809d0cd2 0x14fa024c1090012))) (q (q (w 0xed421c8c710d46 0x19c2d3804d8236 0x11c47be8fe71f06 0x43ac526809d0092) (w 0x424023810714de 0x11e4af80230012 0xc4472287ad1215 0x1584489891b121a)) (q (w 0x27400480010636 0x45448540498212 0xc4c417890d0622 0x19ec0848009069e) (w 0x26944fc40518cd2 0x25fc43c88e30076 0xee04e86d5105e 0x242c2a788f70f61)))) (q (q (q (w 0x218c18889190042 0x3dfc01d88bf121e 0x1441b38a6f21d6 0x8608480090092) (w 0x2a5c55e80e91525 0x2f2c1b680608077 0x13640b384d70076 0x2a9450881d31632)) (q (w 0x1e643cd89a514ae 0x404c6cc87930f2a 0x2408480010f2e 0x254c4a2894712be) (w 0x21a409580231296 0x35a024c9090daa 0x1241a786030672 0x1040958f51108e))) (q (q (w 0x844348909149a 0x244af80230212 0x41c0bc4021808e 0x2ef2023c0090212) (w 0x42431d8001101a 0x6c22540498012 0x6c201dc51b0076 0x421c2ac854d01ee)) (q (w 0x22a44c782410f62 0x28b4508806d0076 0xc4c20887930f36 0x11c45c8049069e) (w 0x257c01180091442 0xe5445588a7115a 0x86010885b1142 0x4242b084bf0001))))) (q (q (q (q (w 0x5bc397403b8012 0xc44012890b1106 0x2404e803b1226 0x324526403b8212) (w 0x8401180090076 0xf942168f828077 0xc4c1a78f7f10aa 0x20bc0608f510002)) (q (w 0x16641ca86d50ac2 0x220a023c0090212 0xc44012890b1f12 0x27402389131236) (w 0xd82023c0090212 0x252427b84f10a26 0x3d4401b88470b86 0x29340208599007e))) (q (q (w 0xa401d80471212 0x8408480230012 0x2034630403b801a 0x13241c6863b0002) (w 0x32401b88b90b86 0x4240048a21007e 0x34450885b072a 0x8601180210076)) (q (w 0x29406a40238062 0x39c07081dd013e 0xbdc5388295051e 0x12ac251883d0c16) (w 0x2c8c59883cf068a 0x19cc01b86350e1e 0x1d435e80050086 0x24000831b001a)))) (q (q (q (w 0x31147bc403b8212 0x2d5c058856f0d7e 0x146c015819508ae 0x340048109006a) (w 0x4408289b28083 0x26ec53b8aa51422 0x1e643cd8fd11bd6 0x344ef8f790f26)) (q (w 0x2e6c394404789a2 0x244c48d87610c6e 0xe541cd88bf121e 0x24000800d0212) (w 0x21cc3fb886a8093 0x104023804910f6 0x400686db0212 0x652020c03b0012))) (q (q (w 0xeec2b78aa7006a 0x414425801111aa 0x1e644dd8a77154a 0x25a44b88d990f26) (w 0x424020886d121a 0xec0048001001a 0x1c0a01ac0210046 0x2c646f18011201e)) (q (w 0x1e543cc8a57154a 0x24244a9894b1b32 0xec01a894510d2 0xc6c00680230042) (w 0x4608480090002 0x3bc6f78a450c35 0x12a43d78c5f08c6 0x15bc24b8529089e)))))))) (q (q (q (q (q (q (w 0x3de45de8e4f189a 0x1e4c53b831b09a2 0x2a9402f879b1422 0x293400689df0f32) (w 0x8c084802114de 0x24000801106ce 0x4405180208023 0xd6004803e8023)) (q (w 0x3ac0ca40418022 0x2dc18840478012 0x10401081d10012 0x256c4108e568083) (w 0x1bbc58c86b51122 0x29dc55285fd001e 0x1e4c3cc8c4d1376 0x366426482230452))) (q (q (w 0xe542e185c70636 0x42401480370002 0x84008803b0012 0x3e00680410046) (w 0x246a014c0090191 0x24544858029109e 0x2ac48980251106 0x1040848023001e)) (q (w 0x3e01080a30022 0x1e4c3cc80151081 0x277c0d990eb149a 0x42400480010382) (w 0xd9c01180110042 0x213c4414015801e 0x43ac7be8f7f004a 0x5480181d1016e)))) (q (q (q (w 0x8c00880210212 0x28c006800f0082 0x76a007c5950042 0x2d5c1b04011813a) (w 0x56004802b0a36 0x140405480bd0025 0x8600485d30a36 0x2c45bc847716f9)) (q (w 0x22dc0548113173a 0x19bc00485d3001e 0x174c0b889670d7e 0xe1454a40238012) (w 0x1c6d3402b9406 0x21bc00f80c50162 0x242e980a90226 0x118c4ca40078cde))) (q (q (w 0x3dfc2ba8ecc803f 0x16540038125149a 0x29bc8018f7d046a 0x8400481091ba2) (w 0x3b408440078046 0x37a011c0070012 0x3ec577842f003e 0x8d40548113024a)) (q (w 0x1c3338109149a 0x51400485d30046 0x3eec00481090ba6 0x2424e800e800f) (w 0x24010802e803f 0xb2003c00d000e 0x281405080150036 0x2ea00ac009001e))))) (q (q (q (q (w 0x422010c0270012 0xeec4a940118022 0x444a58d0b201e 0x242ca851b0002) (w 0x2512008c0430212 0x25ac18d882f0b2a 0x5408480110047 0x39fa008c0070042)) (q (w 0x19a44e4805d0672 0x24301811d0066 0x241884015801e 0x14bc34440118022) (w 0x29fc30480b11116 0x2c8c03f8a29094e 0x1435e8fcb068a 0x254a016c009001e))) (q (q (w 0x252a017c31b105e 0xbc41788890102 0x242ca80010636 0xee003802d0212) (w 0x23544b483bb12d5 0x424553803b12e2 0xee0038011005a 0xeec42383cf1c79)) (q (w 0x250c4a588cb0116 0xbc4178bcb019e 0x462880370636 0x240078595003e) (w 0x8c003802d0212 0x8e00881090076 0x150c6d581250055 0x44418986a30516)))) (q (q (q (w 0x16541a788670fbe 0x8c01980090212 0x5ac0154023800e 0xe3c2fe8f5c8057) (w 0xc1431a806f14fe 0x3f2c1a2807f1452 0x2400780050d7a 0x1608489150636)) (q (w 0x3dac016c5951211 0x1448d85750c6e 0x1c489890b122a 0x2453f40058212) (w 0x21044d4802c805f 0x180c017891b002a 0x1c489890b000a 0x160088023121a))) (q (q (w 0x24084859502f1 0x39047b54011800a 0x21f42ca8021114e 0x4445c863b0102) (w 0x22c445581091166 0x229a008c007000a 0x22a472080030b2a 0x21f400a883b0042)) (q (w 0x4408388b90ede 0x22c445580091136 0x2932001c007000a 0x400c2b080058b2a) (w 0x3912008c1090006 0x246448a8a450b2a 0x4240018011121a 0x1dc06c81528023)))))) (q (q (q (q (q (w 0x2428d86690e2e 0x8dc32a8d06802b 0x542f186af01fa 0x2433487170a36) (w 0x205c1da40158022 0x225c42a806709be 0x20bc7f383130632 0x3df436a8a4d013a)) (q (w 0x4242ca8a6f21d6 0xc003800f0012 0x132010c0150022 0x3f9c441806709be) (w 0x11c42ca8e4d1212 0x244c004800f0212 0x243400a890b000e 0x14a00ac0110042))) (q (q (w 0x65434b856f0c6a 0x1f643a88a5708ae 0x45c5b14021934a 0x3e0c80683e51b66) (w 0x1f640108167004e 0x1d444d2874b0f26 0x374471897f1efe 0x2b7a010c4c90626)) (q (w 0x132c267802101a6 0x2934417809d0aca 0x4400a810914de 0x1654004851b0006) (w 0x152010c0090622 0x12d4034806d0a4a 0x29ec3dd87d90ab2 0x15d43a88755134a)))) (q (q (q (w 0x27423388e912fe 0x1b5400781430212 0x3df47bf80050aea 0x840018a6f21d6) (w 0x293a002c007002a 0x724039811918a2 0x21040b3822b0396 0x393448489a9202e)) (q (w 0x16542ba800f0212 0x220c485800908e2 0x15d464783cf07ca 0x244c48c891b1216) (w 0x540108005121a 0x288400180070022 0x38a001c00d0006 0x162c780090b2a))) (q (q (w 0x46007822d0825 0xaa002c0050005 0x12fc6d58015961a 0xa6c00481090b2a) (w 0x42fa010c003001e 0x1f2c37284bf0b2a 0xc642ae816f1026 0x2d4c44189191216)) (q (w 0x8445f890f1082 0x240848029000a 0xc008800f0536 0x140148a20800b) (w 0xd400140058006 0x2411884c08023 0x242a010c003001e 0xe34586802b010e))))) (q (q (q (q (w 0x16546d580370b86 0xc00380090212 0x92a008c0110042 0x314400f80470036) (w 0x1c0078009002e 0x5e00880050006 0x3c2ca823100f1 0x6e00480170006)) (q (w 0x3e0c01283230029 0x3df47bf8a4d1f12 0x165400d8dab21d6 0xc003800f0212) (w 0x4600b8011000a 0x229c6d587ad1151 0x742ca803f05ee 0x2e746e982651166))) (q (q (w 0x20ec18c80090d6e 0x2884084800f0e6e 0x1400888b11172 0xe0068003000e) (w 0x3c0048139152d 0x1e0188002800b 0x10c38b867504e5 0x1400140118012)) (q (w 0x64509807c800b 0x28340f6800b013e 0x42409c808f18a2 0x3c04180750022) (w 0x165400380050006 0x12b401e8056802b 0x7cc032805900c6 0x2e9c00580b101aa)))) (q (q (q (w 0x42409c8c5118ee 0x1d4008800f0012 0x16bc11285030006 0x440078015043e) (w 0x140018075000e 0x1600180750c4a 0x42ca80b70089 0xc0e880090212)) (q (w 0x28c0014001800a 0x1e2000c00d0002 0xd041138a430012 0x160018001001e) (w 0x89c86280390b95 0x2400780030002 0x13c02583fa800f 0x91c12c825b00e2))) (q (w 0x1c57681210026 0x22403a8009000a 0x3c0018001044e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h59 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z783 32),(R u127 Z1599 127),(R Z2671 u51 51)⟩,⟨⟨Z289,Z3943,Z289,Z289⟩,(R u18 Z983 18),(R Z1899 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1161,Z2060,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z645,Z4150,Z645,Z645⟩,(R u82 Z1334 82),Z2342,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,Z805,(R u98 Z1735 98),Z2732⟩,⟨⟨Z329,(R Z3964 u91 91),Z329,Z329⟩,Z1027,(R u98 Z1942 98),(R u59 Z2928 59)⟩,⟨⟨(R Z509 u66 66),Z4055,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1197 32),Z2109,Z3323⟩,⟨Z665,Z1436,Z2369,Z3632⟩⟩,⟨⟨⟨Z176,(R Z3901 u91 91),Z176,Z176⟩,(R u18 (R u1 Z838 1) 18),(R u115 Z1791 115),Z2768⟩,⟨⟨Z350,(R Z3984 u91 91),Z350,Z350⟩,Z1069,(R Z2006 u111 111),Z2995⟩,⟨⟨(R Z559 u91 91),Z4101,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1233 u96 96),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3417⟩,⟨Z716,Z1490,Z2476,Z3697⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3922,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z909 82),(R Z1850 u108 108),Z2802⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,(R u82 Z1108 82),Z2041,(R u59 Z3075 59)⟩,⟨⟨(R Z614 u108 108),Z4131,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u18 Z1296 18),Z2307,Z3493⟩,⟨Z755,(R u32 Z1514 32),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z787 32),(R u32 (R Z1627 u31 31) 32),(R u115 Z2681 115)⟩,⟨⟨(R Z299 u66 66),Z3949,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z997 82),(R Z1904 u97 97),Z2898⟩,⟨⟨(R u65 Z447 65),(R Z4038 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1177,Z2064,Z3223⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,(R u59 Z1356 59),Z2354,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,Z812,(R u98 Z1740 98),Z2745⟩,⟨⟨Z333,Z3971,Z333,Z333⟩,Z1043,(R u98 Z1949 98),Z2958⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,(R u32 Z1202 32),(R u34 Z2128 34),Z3335⟩,⟨Z669,(R (R Z1443 u91 91) u96 96),Z2375,Z3639⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3908,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2781⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,Z1076,Z2011,Z3003⟩,⟨⟨Z586,Z4107,Z586,Z586⟩,Z1242,Z2236,Z3445⟩,⟨Z720,(R Z1497 u125 125),(R (R Z2485 u111 111) u128 128),Z3726⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3928,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R Z916 u66 66) 82),Z1867,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,(R u82 Z1115 82),Z2045,Z3085⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3500⟩,⟨Z771,Z1532,(R u115 Z2624 115),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z791 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2699⟩,⟨⟨Z308,Z3956,Z308,Z308⟩,(R u82 Z1008 82),(R u34 Z1911 34),(R Z2907 u128 128)⟩,⟨⟨Z455,(R Z4043 u91 91),Z455,Z455⟩,Z1181,(R u107 Z2091 107),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,(R u32 Z1395 32),Z2359,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,Z821,(R (R Z1770 u43 43) u51 51),(R Z2751 u125 125)⟩,⟨⟨Z341,Z3976,Z341,Z341⟩,Z1052,Z1962,(R Z2962 u123 123)⟩,⟨⟨(R Z536 u43 43),Z4064,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1214,(R u98 Z2151 98),Z3343⟩,⟨Z695,(R (R Z1470 u31 31) u61 61),Z2379,Z3651⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z890 18),(R u34 Z1814 34),Z2788⟩,⟨⟨Z384,Z3999,Z384,Z384⟩,(R u18 Z1083 18),Z2019,Z3017⟩,⟨⟨Z594,Z4112,Z594,Z594⟩,Z1268,(R Z2247 u43 43),Z3462⟩,⟨Z724,(R u32 Z1501 32),(R Z2512 u51 51),Z3739⟩⟩,⟨⟨⟨Z262,Z3933,Z262,Z262⟩,(R u115 Z953 115),Z1882,(R u127 Z2846 127)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1126,Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z625,Z4140,Z625,Z625⟩,(R u82 Z1316 82),Z2330,Z3525⟩,⟨(R Z775 u111 111),Z1536,(R u115 Z2636 115),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3849,(R u1 Z90 1),(R u1 Z90 1)⟩,Z795,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z317,Z3960,Z317,Z317⟩,(R u82 Z1012 82),(R u98 Z1932 98),Z2912⟩,⟨⟨Z486,(R Z4048 u91 91),Z486,Z486⟩,(R u32 Z1190 32),Z2100,Z3317⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,(R u32 Z1406 32),Z2364,Z3617⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3896,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z828 u96 96),(R u115 (R u107 Z1780 107) 115),Z2756⟩,⟨⟨Z345,Z3980,Z345,Z345⟩,Z1059,(R (R Z1984 u47 47) u55 55),Z2978⟩,⟨⟨(R u107 Z545 107),Z4093,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1227,(R u98 Z2163 98),Z3395⟩,⟨Z707,Z1476,(R (R Z2456 u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z902 82),(R u98 Z1829 98),Z2795⟩,⟨⟨Z398,Z4008,Z398,Z398⟩,(R u18 Z1094 18),Z2028,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z605,Z4126,Z605,Z605⟩,(R Z1285 u91 91),(R (R Z2297 u47 47) u61 61),Z3467⟩,⟨(R (R Z750 u31 31) u47 47),Z1506,(R u34 (R u18 Z2557 18) 34),Z3758⟩⟩,⟨⟨⟨Z281,Z3938,Z281,Z281⟩,(R u18 Z971 18),Z1892,(R u127 Z2852 127)⟩,⟨⟨(R u1 Z426 1),Z4027,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1154 u31 31) u55 55),Z2056,Z3177⟩,⟨⟨Z632,Z4146,Z632,Z632⟩,(R u82 Z1328 82),Z2336,Z3542⟩,⟨Z779,(R Z1548 u96 96),(R (R u115 Z2645 115) u123 123),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,Z784,(R (R Z1600 u91 91) u96 96),(R u115 Z2678 115)⟩,⟨⟨Z293,(R Z3944 u91 91),Z293,Z293⟩,(R u18 Z984 18),(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4033,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1166,Z2061,Z3220⟩,⟨⟨Z646,Z4151,Z646,Z646⟩,(R u59 Z1345 59),Z2343,Z3582⟩⟩,⟨⟨⟨Z113,Z3861,Z113,Z113⟩,Z807,(R u98 Z1736 98),Z2733⟩,⟨⟨Z330,Z3965,Z330,Z330⟩,Z1032,(R u98 Z1943 98),Z2946⟩,⟨⟨(R Z510 u66 66),Z4056,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1198,(R Z2115 u97 97),Z3325⟩,⟨Z666,Z1440,Z2370,Z3633⟩⟩,⟨⟨⟨Z184,Z3902,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),(R u115 (R u107 Z1792 107) 115),Z2776⟩,⟨⟨Z351,Z3985,Z351,Z351⟩,Z1070,(R Z2008 u111 111),Z2997⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R Z1234 u96 96),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3424⟩,⟨Z717,Z1494,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3703⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3923 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z910 82),Z1852,Z2804⟩,⟨⟨Z403,Z4013,Z403,Z403⟩,(R u82 Z1109 82),Z2042,(R u59 Z3079 59)⟩,⟨⟨(R Z616 u108 108),Z4132,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u18 Z1297 18),Z2309,Z3495⟩,⟨Z756,(R u32 Z1515 32),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u115 Z2682 115)⟩,⟨⟨Z300,Z3951,Z300,Z300⟩,(R u82 Z998 82),Z1905,Z2901⟩,⟨⟨(R u65 Z449 65),(R Z4040 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1178,Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,(R u59 Z1357 59),Z2356,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,Z814,(R u98 Z1742 98),(R Z2747 u125 125)⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,Z1044,(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,Z1205,(R u34 Z2131 34),Z3337⟩,⟨Z670,(R (R Z1445 u91 91) u96 96),Z2376,Z3641⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3909,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2782⟩,⟨⟨Z378,Z3994,Z378,Z378⟩,(R u18 Z1077 18),Z2013,Z3004⟩,⟨⟨Z588,Z4109,Z588,Z588⟩,Z1247,Z2240,Z3452⟩,⟨Z721,(R Z1498 u125 125),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3930,(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,Z1874,(R u127 Z2840 127)⟩,⟨⟨(R u1 Z408 1),(R Z4017 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1119 82),Z2046,Z3091⟩,⟨⟨Z620,Z4137,Z620,Z620⟩,(R u18 Z1305 18),(R (R Z2326 u111 111) u125 125),Z3505⟩,⟨(R Z772 u111 111),Z1533,(R u115 Z2626 115),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z792,(R (R u32 Z1632 32) u64 64),Z2700⟩,⟨⟨Z309,Z3957,Z309,Z309⟩,(R u82 Z1009 82),(R u34 Z1917 34),(R Z2909 u128 128)⟩,⟨⟨Z460,(R Z4045 u91 91),Z460,Z460⟩,Z1182,(R u107 Z2093 107),(R Z3229 u128 128)⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,(R u32 Z1399 32),Z2361,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z824 u96 96),(R u107 Z1777 107),(R Z2752 u125 125)⟩,⟨⟨Z342,Z3977,Z342,Z342⟩,Z1053,(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z539,Z4079,Z539,Z539⟩,Z1215,(R u98 Z2152 98),Z3352⟩,⟨Z701,(R (R Z1471 u31 31) u61 61),Z2380,Z3661⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z894 18),(R u34 Z1815 34),Z2789⟩,⟨⟨Z385,Z4000,Z385,Z385⟩,(R u18 Z1087 18),Z2020,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z597,Z4113,Z597,Z597⟩,Z1271,Z2276,Z3463⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1502 32),(R u115 Z2525 115),Z3741⟩⟩,⟨⟨⟨Z275,Z3935,Z275,Z275⟩,(R u115 Z962 115),Z1886,(R u127 Z2847 127)⟩,⟨⟨(R u1 Z420 1),Z4024,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1129,Z2053,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,(R u82 Z1319 82),Z2331,Z3536⟩,⟨(R Z776 u111 111),Z1545,(R (R u115 Z2641 115) u123 123),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z796 32),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z318,Z3961,Z318,Z318⟩,Z1021,(R u98 Z1936 98),(R u59 Z2915 59)⟩,⟨⟨Z497,(R Z4049 u91 91),Z497,Z497⟩,(R u32 Z1191 32),(R u107 Z2102 107),Z3318⟩,⟨Z660,(R u32 Z1411 32),Z2365,Z3618⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3897,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z829 u96 96),(R u107 Z1781 107),Z2761⟩,⟨⟨Z346,Z3981,Z346,Z346⟩,Z1063,Z1985,Z2989⟩,⟨⟨(R u107 Z547 107),Z4095,(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1229 u96 96),(R Z2166 u108 108),Z3397⟩,⟨Z712,Z1478,(R (R Z2458 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3919,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z903 82),(R u98 Z1837 98),Z2799⟩,⟨⟨Z399,Z4009,Z399,Z399⟩,(R u18 Z1095 18),Z2031,Z3071⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3488⟩,⟨Z751,Z1507,(R u34 (R u18 Z2560 18) 34),Z3759⟩⟩,⟨⟨⟨Z282,Z3939,Z282,Z282⟩,(R u18 Z972 18),Z1893,Z2859⟩,⟨⟨Z429,Z4029,Z429,Z429⟩,(R (R Z1155 u31 31) u55 55),Z2057,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,Z4147,Z633,Z633⟩,(R u82 Z1329 82),Z2338,Z3543⟩,⟨(R u32 Z780 32),(R Z1552 u96 96),(R (R u115 Z2646 115) u123 123),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z785 32),(R u32 Z1617 32),(R u115 Z2679 115)⟩,⟨⟨(R Z296 u66 66),Z3945,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z985 18),(R Z1901 u97 97),Z2891⟩,⟨⟨(R u65 Z443 65),(R Z4034 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1172,Z2062,Z3221⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,(R u59 Z1350 59),Z2344,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z808,(R u98 Z1737 98),Z2736⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,Z1038,(R u98 Z1944 98),Z2947⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,(R u32 Z1199 32),(R u34 Z2119 34),Z3327⟩,⟨Z667,(R (R Z1441 u91 91) u96 96),Z2371,Z3635⟩⟩,⟨⟨⟨Z185,Z3904,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2778⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,Z1071,(R Z2009 u111 111),Z2998⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,Z1235,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3434⟩,⟨Z718,(R Z1495 u125 125),(R (R Z2483 u108 108) u111 111),Z3704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3924,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z912 82),Z1854,Z2805⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,(R u82 Z1113 82),Z2043,(R u59 Z3080 59)⟩,⟨⟨(R Z617 u108 108),Z4133,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z762,(R u32 Z1516 32),(R u98 (R u82 Z2587 82) 98),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z789 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2690⟩,⟨⟨Z305,Z3952,Z305,Z305⟩,(R u82 Z1000 82),(R u34 Z1906 34),Z2904⟩,⟨⟨(R u65 Z450 65),(R Z4041 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1179,Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z652,Z4161,Z652,Z652⟩,(R u59 Z1361 59),Z2357,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2748 u125 125)⟩,⟨⟨Z335,Z3973,Z335,Z335⟩,Z1046,Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,Z1211,(R u34 Z2132 34),Z3339⟩,⟨Z671,Z1447,Z2377,Z3642⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3911,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z886 18),(R u34 Z1811 34),Z2783⟩,⟨⟨Z380,Z3997,Z380,Z380⟩,(R u18 Z1081 18),Z2014,Z3007⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,Z1254,Z2241,Z3458⟩,⟨Z722,(R Z1499 u125 125),(R (R Z2487 u108 108) u128 128),Z3735⟩⟩,⟨⟨⟨Z244,Z3931,Z244,Z244⟩,(R Z941 u51 51),Z1877,(R u127 Z2841 127)⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1120 82),Z2047,Z3112⟩,⟨⟨Z621,Z4138,Z621,Z621⟩,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3506⟩,⟨(R Z773 u111 111),Z1534,(R u115 Z2630 115),Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3847,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z793 32),(R u34 (R u1 Z1663 1) 34),Z2707⟩,⟨⟨Z310,Z3958,Z310,Z310⟩,(R u82 Z1010 82),(R u34 Z1918 34),(R Z2910 u128 128)⟩,⟨⟨Z462,(R Z4046 u91 91),Z462,Z462⟩,(R u32 Z1184 32),(R u107 Z2094 107),(R u127 Z3261 127)⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,(R u32 Z1400 32),Z2362,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z826 u96 96),(R u115 Z1778 115),Z2753⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,Z1057,(R (R Z1982 u47 47) u55 55),Z2965⟩,⟨⟨(R u107 Z542 107),Z4083,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1218,(R u98 Z2160 98),Z3359⟩,⟨Z702,(R (R Z1473 u31 31) u61 61),Z2435,Z3670⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3916,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2793⟩,⟨⟨Z386,Z4004,Z386,Z386⟩,(R u18 Z1088 18),Z2021,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,Z1280,Z2283,Z3464⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1503 32),(R Z2539 u97 97),Z3745⟩⟩,⟨⟨⟨Z276,Z3936,Z276,Z276⟩,(R Z964 u91 91),Z1887,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨(R u1 Z421 1),Z4025,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1151 u31 31) u55 55),Z2054,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z630,Z4144,Z630,Z630⟩,(R u82 Z1323 82),Z2332,Z3538⟩,⟨Z777,Z1546,(R (R u115 Z2642 115) u123 123),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3852,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z797 32),(R u34 Z1720 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z320,Z3962,Z320,Z320⟩,Z1023,(R u98 Z1937 98),(R u59 Z2916 59)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1192,(R u107 Z2103 107),Z3319⟩,⟨Z663,(R u32 Z1413 32),Z2367,Z3619⟩⟩,⟨⟨⟨Z172,Z3899,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),(R u115 (R u107 Z1789 107) 115),Z2762⟩,⟨⟨Z347,Z3982,Z347,Z347⟩,Z1064,Z1988,Z2992⟩,⟨⟨(R u107 Z551 107),Z4097,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1230 u96 96),(R u107 Z2211 107),Z3399⟩,⟨Z713,Z1484,(R (R Z2459 u47 47) u64 64),Z3686⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3920,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z906 82),(R u98 Z1838 98),Z2800⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,(R u82 Z1103 82),Z2039,(R u59 Z3073 59)⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3489⟩,⟨Z752,Z1510,(R u34 (R u18 Z2561 18) 34),Z3761⟩⟩,⟨⟨⟨Z287,Z3940,Z287,Z287⟩,(R u18 Z974 18),Z1894,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1157,Z2058,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,(R u82 Z1331 82),Z2339,Z3546⟩,⟨Z781,(R u127 Z1594 127),Z2647,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3826,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z786,(R u32 Z1620 32),(R u115 Z2680 115)⟩,⟨⟨(R Z298 u66 66),Z3947,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z986 18),(R Z1903 u97 97),Z2897⟩,⟨⟨(R u65 Z446 65),(R Z4036 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1176,Z2063,Z3222⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R u59 Z1351 59),Z2345,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z810,(R u98 Z1739 98),Z2739⟩,⟨⟨Z332,Z3969,Z332,Z332⟩,Z1039,(R u98 Z1948 98),Z2948⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,(R u32 Z1200 32),(R u34 Z2125 34),Z3328⟩,⟨Z668,(R (R Z1442 u91 91) u96 96),Z2374,Z3637⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3906,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2779⟩,⟨⟨Z361,Z3989,Z361,Z361⟩,Z1072,(R Z2010 u111 111),Z3001⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,Z1236,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3439⟩,⟨Z719,(R Z1496 u125 125),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3926,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z914 82),Z1866,(R u127 Z2834 127)⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,(R u82 Z1114 82),Z2044,(R u59 Z3081 59)⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R u18 Z1302 18),(R Z2324 u111 111),Z3498⟩,⟨Z767,Z1525,(R u115 Z2623 115),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,Z790,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2691⟩,⟨⟨Z307,Z3954,Z307,Z307⟩,(R u82 Z1007 82),(R u34 Z1910 34),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4042 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1180,(R Z2088 u43 43),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,Z1394,Z2358,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,Z818,Z1746,(R Z2750 u125 125)⟩,⟨⟨Z340,Z3974,Z340,Z340⟩,Z1051,Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,Z1212,(R u98 Z2148 98),Z3341⟩,⟨Z694,(R (R Z1469 u31 31) u61 61),Z2378,Z3644⟩⟩,⟨⟨⟨Z194,Z3913,Z194,Z194⟩,(R u18 Z887 18),(R u34 Z1813 34),Z2787⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,(R u18 Z1082 18),Z2016,Z3016⟩,⟨⟨Z593,Z4111,Z593,Z593⟩,Z1259,Z2242,Z3460⟩,⟨Z723,Z1500,Z2488,Z3738⟩⟩,⟨⟨⟨Z247,Z3932,Z247,Z247⟩,(R u115 Z950 115),Z1881,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R u1 Z415 1),Z4020,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1121 82),Z2051,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1311,Z2329,Z3521⟩,⟨(R Z774 u111 111),Z1535,(R u115 Z2632 115),Z3794⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),Z2710⟩,⟨⟨Z315,Z3959,Z315,Z315⟩,(R u82 Z1011 82),(R u34 Z1922 34),(R Z2911 u128 128)⟩,⟨⟨(R Z483 u2 2),(R Z4047 u91 91),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1187 32),Z2096,(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,(R u32 Z1401 32),Z2363,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z827 u96 96),Z1779,Z2755⟩,⟨⟨Z344,Z3979,Z344,Z344⟩,Z1058,(R (R Z1983 u47 47) u55 55),Z2966⟩,⟨⟨Z543,Z4085,Z543,Z543⟩,Z1224,(R u98 Z2161 98),Z3392⟩,⟨Z703,Z1474,Z2453,Z3680⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3917,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z901 82),(R u98 Z1828 98),Z2794⟩,⟨⟨Z388,Z4007,Z388,Z388⟩,(R u18 Z1089 18),Z2025,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z603,Z4125,Z603,Z603⟩,(R Z1282 u91 91),Z2285,Z3465⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1504 32),(R u34 (R u18 Z2551 18) 34),Z3756⟩⟩,⟨⟨⟨Z277,Z3937,Z277,Z277⟩,Z970,Z1888,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R u1 Z424 1),Z4026,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1153 u31 31) u55 55),Z2055,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R u82 Z1325 82),Z2333,Z3540⟩,⟨Z778,(R Z1547 u96 96),(R (R u115 Z2644 115) u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,Z804,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z328,Z3963,Z328,Z328⟩,Z1025,(R u98 Z1938 98),(R u59 Z2927 59)⟩,⟨⟨Z504,Z4053,Z504,Z504⟩,(R u32 Z1196 32),(R u107 Z2106 107),Z3321⟩,⟨Z664,Z1418,Z2368,Z3620⟩⟩,⟨⟨⟨Z174,Z3900,Z174,Z174⟩,(R u18 (R u1 Z836 1) 18),(R u107 Z1790 107),Z2767⟩,⟨⟨Z349,(R Z3983 u91 91),Z349,Z349⟩,Z1065,(R Z2005 u111 111),Z2994⟩,⟨⟨(R u107 Z556 107),Z4099,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1232 u96 96),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3405⟩,⟨Z715,Z1485,(R (R Z2460 u47 47) u64 64),Z3688⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3921,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z907 82),(R u98 Z1841 98),Z2801⟩,⟨⟨Z401,Z4011,Z401,Z401⟩,(R u82 Z1107 82),Z2040,(R u59 Z3074 59)⟩,⟨⟨(R Z613 u108 108),Z4130,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3491⟩,⟨Z753,(R u32 Z1513 32),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨Z288,Z3942,Z288,Z288⟩,(R u18 Z981 18),Z1898,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4031,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1160,Z2059,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z639,Z4149,Z639,Z639⟩,(R u82 Z1332 82),Z2341,Z3553⟩,⟨Z782,(R u127 Z1595 127),Z2665,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
