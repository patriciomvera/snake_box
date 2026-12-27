import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2538995 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094124061) (lf 1941693) (lf 141838208024582)) (node (lf 100615985488019) (lf 120410416439435) (lf 3244381) (lf 100615985488019)) (node (lf 56628003266567) (lf 118761685926086) (lf 117658213859356) (lf 56628003266567)) (node (lf 97318524493969) (lf 127008828350631) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 5033385995) (lf 4094107681) (lf 3490077) (lf 5033385995)) (node (lf 87421711769747) (lf 1695823) (lf 3375473) (lf 87421711769747)) (node (lf 11879653543) (lf 12765570287955624935450) (lf 126456051843126) (lf 11879653543)) (node (lf 4094107701) (lf 129758144512170) (lf 4094107701) (lf 4094107701))) (node (node (lf 13892968593) (lf 56630151012359) (lf 3359023) (lf 13892968593)) (node (lf 85837127663781805736280084) (lf 114912858316945) (lf 3359103) (lf 85837127663781805736280084)) (node (lf 102816082649227) (lf 14832853149) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107957927) (lf 1990771) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 12013707411) (lf 14564270279) (lf 3547567) (lf 12013707411)) (node (lf 270367) (lf 1089988771796639890) (lf 128652524994576) (lf 270367)) (node (lf 11142112670088899674150) (lf 1585318752055590944) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 33539064487963) (lf 7852679221) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 9799024774) (lf 12685107381) (lf 3162371) (lf 9799024774)) (node (lf 118209782210711) (lf 1053955576194228362) (lf 3490145) (lf 118209782210711)) (node (lf 127005338443943) (lf 118211594469526) (lf 100066161770526) (lf 127005338443943)) (node (lf 63225878470707) (lf 127008761233574) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476885643) (lf 1441185969645944864) (lf 3522847) (lf 11476885643)) (node (lf 102814874558611) (lf 1504253957957607494) (lf 3506545) (lf 102814874558611)) (node (lf 15637815465) (lf 120960977617050) (lf 119859250413626) (lf 15637815465)) (node (lf 93091568025198314593337364) (lf 7315742797) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 11745353863) (lf 127007486189767) (lf 3408183) (lf 11745353863)) (node (lf 1302559) (lf 63228026216531) (lf 3473791) (lf 1302559)) (node (lf 837765199746654346) (lf 778271) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 101167352037526) (lf 1666395641519685682) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12013756563) (lf 15638143177) (lf 3293509) (lf 12013756563)) (node (lf 88521357631633) (lf 5973385237) (lf 1490998) (lf 88521357631633)) (node (lf 11745452199) (lf 194620672491619) (lf 11745452199) (lf 11745452199)) (node (lf 11584834534455803985946) (lf 16443662517) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 4765048839) (lf 516155) (lf 3293443) (lf 4765048839)) (node (lf 50029859676187) (lf 7315529805) (lf 3342691) (lf 50029859676187)) (node (lf 127005875364007) (lf 729175) (lf 119857371365406) (lf 127005875364007)) (node (lf 102816619585683) (lf 15638003880) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10671497355) (lf 1745097) (lf 3260709) (lf 10671497355)) (node (lf 102815008776339) (lf 1712209) (lf 3342709) (lf 102815008776339)) (node (lf 32438747488267) (lf 6241869909) (lf 119860592590926) (lf 32438747488267)) (node (lf 12685090997) (lf 15906726061) (lf 12685090997) (lf 12685090997))) (node (node (lf 783713206245867654) (lf 127007486173319) (lf 3522875) (lf 783713206245867654)) (node (lf 10805829787) (lf 120410953392339) (lf 85771570872336) (lf 10805829787)) (node (lf 7315234859) (lf 6376054863) (lf 7315234859) (lf 7315234859)) (node (lf 466999) (lf 134706483585203) (lf 466999) (lf 466999))) (node (node (lf 46732801122323) (lf 50033081278475) (lf 3457359) (lf 46732801122323)) (node (lf 1482925) (lf 16443416787) (lf 1785946) (lf 1482925)) (node (lf 3288719401) (lf 16242229475) (lf 3288719401) (lf 3288719401)) (node (lf 846779546229620890) (lf 7047159865) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11208417415) (lf 4228341791) (lf 3482023) (lf 11208417415)) (node (lf 32437673615371) (lf 15906480331) (lf 3391851) (lf 32437673615371)) (node (lf 1035923583082487942) (lf 1794139) (lf 102266795671606) (lf 1035923583082487942)) (node (lf 837769598330101906) (lf 1630361895557480490) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11745239175) (lf 47834058006599) (lf 3211559) (lf 11745239175)) (node (lf 120409073868947) (lf 5436465169) (lf 3449251) (lf 120409073868947)) (node (lf 10994520702001000833034) (lf 6241755165) (lf 126458199326806) (lf 10994520702001000833034)) (node (lf 31339772796951) (lf 202317388120144) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 1204243) (lf 5436416071) (lf 3440961) (lf 1204243)) (node (lf 18144022470673) (lf 120410953375891) (lf 102264245534736) (lf 18144022470673)) (node (lf 12684992683) (lf 6241853473) (lf 12684992683) (lf 12684992683)) (node (lf 12416630952) (lf 134156727763122) (lf 12416630952) (lf 12416630952))) (node (node (lf 47830836371475) (lf 129206509478091) (lf 3424599) (lf 47830836371475)) (node (lf 56628003282983) (lf 1761367) (lf 86871887822876) (lf 56628003282983)) (node (lf 401453) (lf 1612345848116297798) (lf 401453) (lf 401453)) (node (lf 102816283967642) (lf 206715166064696) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1138823) (lf 4094074909) (lf 1810621) (lf 1138823)) (node (lf 118208171532435) (lf 129206509461643) (lf 3318163) (lf 118208171532435)) (node (lf 10846928735012546469894) (lf 972895731106496662) (lf 119857237147676) (lf 10846928735012546469894)) (node (lf 97318323159184) (lf 127558852821190) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 1269899) (lf 4094042145) (lf 3359007) (lf 1269899)) (node (lf 87421711769739) (lf 12322848423588720623686) (lf 3441009) (lf 87421711769739)) (node (lf 12416524455) (lf 12765570287405265141786) (lf 128655075131446) (lf 12416524455)) (node (lf 3825639445) (lf 129758144315562) (lf 3825639445) (lf 3825639445))) (node (node (lf 11745353867) (lf 12027664488512367419398) (lf 3506479) (lf 11745353867)) (node (lf 85837127663781805736280076) (lf 1728595) (lf 3383707) (lf 85837127663781805736280076)) (node (lf 129205167055019) (lf 778331) (lf 129205167055019) (lf 129205167055019)) (node (lf 828762948696850582) (lf 64329148424243) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10403111059) (lf 15638012103) (lf 3178821) (lf 10403111059)) (node (lf 2214830097) (lf 1089990970819895442) (lf 1277980) (lf 2214830097)) (node (lf 1360121175547961386) (lf 1585318751787155488) (lf 1360121175547961386) (lf 1360121175547961386)) (node (lf 33539064422427) (lf 7852433461) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 1105927) (lf 103916399599773) (lf 3187075) (lf 1105927)) (node (lf 118209782145159) (lf 5436448843) (lf 3514795) (lf 118209782145159)) (node (lf 100616656707719) (lf 1777753) (lf 102265185058846) (lf 100616656707719)) (node (lf 102816619602099) (lf 1908841) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13624369291) (lf 1441185969377509408) (lf 3178789) (lf 13624369291)) (node (lf 120407060603027) (lf 1504253957890457670) (lf 3391859) (lf 120407060603027)) (node (lf 15637881001) (lf 120960977551514) (lf 126456320278586) (lf 15637881001)) (node (lf 12416622771) (lf 7315742765) (lf 12416622771) (lf 12416622771))) (node (node (lf 13892837511) (lf 127008023060679) (lf 3424567) (lf 13892837511)) (node (lf 86441664369572614550798358) (lf 50033618214931) (lf 3506559) (lf 86441664369572614550798358)) (node (lf 1053937981860438154) (lf 6376087639) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100617260679318) (lf 1666395090623021106) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 14161240211) (lf 1663051) (lf 3342661) (lf 14161240211)) (node (lf 10805805200) (lf 7852499029) (lf 1523770) (lf 10805805200)) (node (lf 96768768688294) (lf 194621209395299) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399648939) (lf 134706416484532) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1237127) (lf 516151) (lf 3326211) (lf 1237127)) (node (lf 50031738724379) (lf 5436448781) (lf 3424615) (lf 50031738724379)) (node (lf 127005338427527) (lf 729173) (lf 126454441230366) (lf 127005338427527)) (node (lf 133603213631667) (lf 1925227) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11745239179) (lf 1745101) (lf 3309861) (lf 11745239179)) (node (lf 120407194820755) (lf 5436465229) (lf 3252619) (lf 120407194820755)) (node (lf 58827831894059) (lf 6241869901) (lf 126457662455886) (lf 58827831894059)) (node (lf 16443187381) (lf 130307833036972) (lf 16443187381) (lf 16443187381))) (node (node (lf 927828394321723526) (lf 127008023044231) (lf 3277117) (lf 927828394321723526)) (node (lf 10805829783) (lf 133605092925651) (lf 86871082516496) (lf 10805829783)) (node (lf 3288702989) (lf 6376054815) (lf 3288702989) (lf 3288702989)) (node (lf 466997) (lf 133605898215603) (lf 466997) (lf 466997))) (node (node (lf 116560313417877) (lf 58829174300683) (lf 3490127) (lf 116560313417877)) (node (lf 12081004712) (lf 14832836821) (lf 1884262) (lf 12081004712)) (node (lf 3288719377) (lf 16242262243) (lf 3288719377) (lf 3288719377)) (node (lf 103366643826858) (lf 206715971502168) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13355901063) (lf 4228309039) (lf 3514795) (lf 13355901063)) (node (lf 50029859659787) (lf 14832771277) (lf 3457387) (lf 50029859659787)) (node (lf 3288670247) (lf 51133398278219) (lf 113261912113206) (lf 3288670247)) (node (lf 1089971177462849682) (lf 130307900334251) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13892722823) (lf 56630687899719) (lf 3309863) (lf 13892722823)) (node (lf 120409073868939) (lf 663629) (lf 3187075) (lf 120409073868939)) (node (lf 102816082665643) (lf 12839352759550854397980) (lf 126458467762266) (lf 102816082665643)) (node (lf 31339772698647) (lf 202317388120112) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 1812127763) (lf 5973352521) (lf 3473729) (lf 1812127763)) (node (lf 2214846493) (lf 133605092909203) (lf 113259361976336) (lf 2214846493)) (node (lf 15906218155) (lf 5973352481) (lf 15906218155) (lf 15906218155)) (node (lf 12416614568) (lf 133605831098546) (lf 12416614568) (lf 12416614568))) (node (node (lf 30238650327047) (lf 120410282221707) (lf 3490135) (lf 30238650327047)) (node (lf 56628540153895) (lf 48934106587207) (lf 100066027552796) (lf 56628540153895)) (node (lf 401449) (lf 1612345848116297766) (lf 401449) (lf 401449)) (node (lf 1548349) (lf 2007277) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 11658617006051033448476) (lf 134156258083004) (lf 1204359)) (node (lf 118209782145171) (lf 129207314768011) (lf 3375457) (lf 118209782145171)) (node (lf 10847144907794660253702) (lf 118761685926038) (lf 126454307012636) (lf 10847144907794660253702)) (node (lf 1466419) (lf 127558852821158) (lf 1466419) (lf 1466419))) (node (node (lf 1400971) (lf 1441185969646010416) (lf 3473695) (lf 1400971)) (node (lf 102815008792731) (lf 12322848423588720623686) (lf 3457393) (lf 102815008792731)) (node (lf 15637749927) (lf 120410684874907) (lf 113262180548666) (lf 15637749927)) (node (lf 7852204085) (lf 129207784521898) (lf 7852204085) (lf 7852204085))) (node (node (lf 13892837515) (lf 12027736546106405347334) (lf 3522863) (lf 13892837515)) (node (lf 103914654638229) (lf 50033618231379) (lf 3408255) (lf 103914654638229)) (node (lf 129204361715851) (lf 778327) (lf 129204361715851) (lf 129204361715851)) (node (lf 101167352135846) (lf 1666395641519816786) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 12013723795) (lf 14564335817) (lf 3195205) (lf 12013723795)) (node (lf 270365) (lf 7852433491) (lf 1294366) (lf 270365)) (node (lf 1360121175547961382) (lf 1859683) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 32439015923739) (lf 1675403390463148084) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 2617434119) (lf 12685107373) (lf 3195139) (lf 2617434119)) (node (lf 1269787) (lf 6241755211) (lf 3162467) (lf 1269787)) (node (lf 127005875314855) (lf 5973401685) (lf 113260301500446) (lf 127005875314855)) (node (lf 102816485367955) (lf 860263) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 13624500363) (lf 178126521466952) (lf 3195173) (lf 13624500363)) (node (lf 102814874558603) (lf 13893198023) (lf 3424627) (lf 102814874558603)) (node (lf 1400875) (lf 120410617757850) (lf 128655343566906) (lf 1400875)) (node (lf 12685058227) (lf 1639370194860736556) (lf 12685058227) (lf 12685058227))) (node (node (lf 13892968583) (lf 127008023109831) (lf 3522871) (lf 13892968583)) (node (lf 10551960982613844549658) (lf 63228026183699) (lf 3539327) (lf 10551960982613844549658)) (node (lf 3288703019) (lf 6376087631) (lf 3288703019) (lf 3288703019)) (node (lf 1515577) (lf 134706483716307) (lf 1515577) (lf 1515577))) (node (node (lf 14161436819) (lf 50033081294923) (lf 3162439) (lf 14161436819)) (node (lf 160532187676712) (lf 14564368595) (lf 1687630) (lf 160532187676712)) (node (lf 1450033) (lf 133606435250403) (lf 1450033) (lf 1450033)) (node (lf 103916399583387) (lf 7852597337) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1368199) (lf 516143) (lf 3350935) (lf 1368199)) (node (lf 32437673615379) (lf 7315628109) (lf 3457383) (lf 32437673615379)) (node (lf 127005875298439) (lf 729161) (lf 128653464518686) (lf 127005875298439)) (node (lf 133602945163411) (lf 1630362445917470794) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13892722827) (lf 14228750536) (lf 3326245) (lf 13892722827)) (node (lf 102815008776331) (lf 5436465225) (lf 3375481) (lf 102815008776331)) (node (lf 58827026554891) (lf 6241869853) (lf 128656685744206) (lf 58827026554891)) (node (lf 12685058197) (lf 7315529777) (lf 12685058197) (lf 12685058197))) (node (node (lf 927837190414745734) (lf 963883583378350214) (lf 3350935) (lf 927837190414745734)) (node (lf 87971601793174) (lf 133604958691475) (lf 95667175669776) (lf 87971601793174)) (node (lf 7315267629) (lf 6375989279) (lf 7315267629) (lf 7315267629)) (node (lf 466985) (lf 134156727894226) (lf 466985) (lf 466985))) (node (node (lf 1237015) (lf 58829979607051) (lf 3539279) (lf 1237015)) (node (lf 1368103) (lf 16443449557) (lf 1917034) (lf 1368103)) (node (lf 401455) (lf 1892455) (lf 401455) (lf 401455)) (node (lf 103366643826842) (lf 206715971502136) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13356032135) (lf 4228309023) (lf 3547567) (lf 13356032135)) (node (lf 50031738740763) (lf 15906480269) (lf 3244397) (lf 50031738740763)) (node (lf 3825541159) (lf 12765570287955625001034) (lf 117659958689846) (lf 3825541159)) (node (lf 1089973376486105234) (lf 130307900137643) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 11745353873) (lf 56630687948871) (lf 3244331) (lf 11745353873)) (node (lf 6862900449933387776138) (lf 663625) (lf 3219847) (lf 6862900449933387776138)) (node (lf 129204361732267) (lf 14832853205) (lf 128657491050586) (lf 129204361732267)) (node (lf 11437260579666835947558) (lf 202317387923504) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 5570224147) (lf 7047094345) (lf 3506497) (lf 5570224147)) (node (lf 2214846493) (lf 133605361344659) (lf 119856431841296) (lf 2214846493)) (node (lf 12685025453) (lf 1585318752055656528) (lf 12685025453) (lf 12685025453)) (node (lf 1531963) (lf 2007157) (lf 1531963) (lf 1531963))) (node (node (lf 47830836371463) (lf 129206375243915) (lf 3391835) (lf 47830836371463)) (node (lf 30239724199943) (lf 12617996333166656897094) (lf 102265050841116) (lf 30239724199943)) (node (lf 401425) (lf 1612345848116068390) (lf 401425) (lf 401425)) (node (lf 4094124085) (lf 2007261) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 25636356158) (lf 1204363)) (node (lf 100615985488007) (lf 981897982156300426) (lf 3440993) (lf 100615985488007)) (node (lf 100617059377319) (lf 118761685827734) (lf 95668115193886) (lf 100617059377319)) (node (lf 32439150206995) (lf 127558852591782) (lf 32439150206995) (lf 32439150206995))) (node (node (lf 1663115) (lf 1441185969646010400) (lf 3490079) (lf 1663115)) (node (lf 120407194837147) (lf 1504253957957607498) (lf 3482023) (lf 120407194837147)) (node (lf 12416589993) (lf 120960977617098) (lf 117660227125306) (lf 12416589993)) (node (lf 7852236853) (lf 1941613) (lf 7852236853) (lf 7852236853))) (node (node (lf 13892968587) (lf 118211393167559) (lf 3391797) (lf 13892968587)) (node (lf 8117414155484147122316) (lf 63227757764691) (lf 3441023) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 778319) (lf 129205167022219) (lf 129205167022219)) (node (lf 101167352135830) (lf 1666395641519816754) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 14161207443) (lf 15638077641) (lf 3227973) (lf 14161207443)) (node (lf 270353) (lf 7852466261) (lf 1425454) (lf 270353)) (node (lf 1360121175480811558) (lf 63229100089443) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 11584834534455804051482) (lf 16443662549) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 4764917767) (lf 12685107357) (lf 3285391) (lf 4764917767)) (node (lf 32437673631771) (lf 6241787981) (lf 3309923) (lf 32437673631771)) (node (lf 100617059360903) (lf 5973401673) (lf 117658348077086) (lf 100617059360903)) (node (lf 133603213615283) (lf 7047274537) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 112711552868493) (lf 1679561) (lf 3227941) (lf 112711552868493)) (node (lf 120409073885339) (lf 114363102478534) (lf 3309941) (lf 120409073885339)) (node (lf 32438747504683) (lf 1810525) (lf 117661569302606) (lf 32438747504683)) (node (lf 16443154611) (lf 15906726093) (lf 16443154611) (lf 16443154611))) (node (node (lf 13892968607) (lf 118211393151111) (lf 3359035) (lf 13892968607)) (node (lf 10551960982613844549654) (lf 12470404365078758055954) (lf 1179664) (lf 10551960982613844549654)) (node (lf 4094009387) (lf 6376087583) (lf 4094009387) (lf 4094009387)) (node (lf 3825655861) (lf 134706483716275) (lf 3825655861) (lf 3825655861))) (node (node (lf 7748434236364146507923) (lf 58829979639883) (lf 3359055) (lf 7748434236364146507923)) (node (lf 1482921) (lf 14832804051) (lf 1753174) (lf 1482921)) (node (lf 3288719405) (lf 15705358563) (lf 3288719405) (lf 3288719405)) (node (lf 102816351084699) (lf 7852597305) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1630343) (lf 516127) (lf 3449251) (lf 1630343)) (node (lf 50029859659795) (lf 14832738507) (lf 3539303) (lf 50029859659795)) (node (lf 819750800968704134) (lf 14564360392) (lf 133051511095326) (lf 819750800968704134)) (node (lf 133603213598867) (lf 1630362445917470762) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 10671497351) (lf 1630279) (lf 3162407) (lf 10671497351)) (node (lf 120409073901723) (lf 663631) (lf 3424633) (lf 120409073901723)) (node (lf 58827831861259) (lf 6241820701) (lf 119861129461846) (lf 58827831861259)) (node (lf 1499191) (lf 7047094321) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 1035941177416278150) (lf 3375425) (lf 1187857)) (node (lf 1318945) (lf 133605361377491) (lf 100065222246416) (lf 1318945)) (node (lf 7315365933) (lf 6241853521) (lf 7315365933) (lf 7315365933)) (node (lf 12416630964) (lf 134156727894194) (lf 12416630964) (lf 12416630964))) (node (node (lf 30238650327059) (lf 120410416455883) (lf 3293523) (lf 30238650327059)) (node (lf 30239724216359) (lf 14564368533) (lf 1982578) (lf 30239724216359)) (node (lf 3288719377) (lf 57731273482279) (lf 3288719377) (lf 3288719377)) (node (lf 103366643761306) (lf 206715971371064) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 2885902347) (lf 4094107697) (lf 3383707) (lf 2885902347)) (node (lf 50031738707979) (lf 8707854109071898132620) (lf 3342701) (lf 50031738707979)) (node (lf 3825606697) (lf 12765570287955625000986) (lf 119858981978166) (lf 3825606697)) (node (lf 4094074931) (lf 129758144512202) (lf 4094074931) (lf 4094074931))) (node (node (lf 13892837521) (lf 47834057990151) (lf 3309867) (lf 13892837521)) (node (lf 1286173) (lf 663569) (lf 3416479) (lf 1286173)) (node (lf 129205167038635) (lf 14832853197) (lf 128658296356966) (lf 129205167038635)) (node (lf 11437260579666835947542) (lf 202317119488048) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 5570453523) (lf 14027399367) (lf 3522881) (lf 5570453523)) (node (lf 2214846481) (lf 981902380739747986) (lf 126453501706256) (lf 2214846481)) (node (lf 1433647) (lf 1585318752055656480) (lf 1433647) (lf 1433647)) (node (lf 33539064487979) (lf 7852679253) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 47832447049751) (lf 129207314800843) (lf 3490139) (lf 47832447049751)) (node (lf 56628540203047) (lf 12617996333166656897046) (lf 113260167282716) (lf 56628540203047)) (node (lf 97318524526737) (lf 1612345298024710182) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124077) (lf 2007229) (lf 4094124077) (lf 4094124077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15060be817509a9 0x108a2a1c2650469 0x151622b84238986 0x222a3c4c308ad) (w 0x940284549804a 0x1526041854880a3 0x5242a5c06303e9 0xa7c012802f0012)) (q (w 0xe8c2a480510582 0x107422f402f84f2 0x5f424b822b00a3 0xde4070821703a2) (w 0x13cc27284e9099e 0x21402084f3071a 0x152401781450012 0xd941e683cf060a))) (q (q (w 0x8d413c83a3073e 0x8dc1268247049e 0xf9c1ff83fd07f6 0x2340fa402f8616) (w 0xb0625c84b6853f 0x12e4251436588b2 0x2222cc3bf096e 0xe7c141845f8026)) (q (w 0xc0418382db079a 0xbe1fd830b005e 0xf341808265062d 0xf9c1fd839f055e) (w 0x128e1b68382892f 0xc1c00982db0011 0x110225bc2690602 0x58c25a854d8986)))) (q (q (q (w 0x139c1c6821707e6 0x12c2a084f309ca 0x153e1ee804d0076 0x222a8c38d07e5) (w 0xe0c01782db0a9e 0xf9c13c8235096e 0xe8409684970506 0x19422f402f87f6)) (q (w 0xbc18483db096f 0x101a017c4970506 0x109c20d84cb8996 0xd2410b854f819e) (w 0x101a2aac0e10aa7 0x13922abc41f0982 0x2404185558aaa 0xf3418480750026))) (q (q (w 0xbe24b8283005e 0xc1403a85490aa9 0x130c2604497862e 0x155620384850a93) (w 0x130c227455986c6 0x156e15f84de889f 0xfec1d1824f092d 0x125e123823504f2)) (q (w 0x46224ac4190929 0x71c09180f3027a 0xf3424b455d8396 0x91c11a8279073e) (w 0xbe1f383fb005e 0x5408b81950011 0xe0c09280f3027a 0x12d224bc2490712))))) (q (q (q (q (w 0x15442a4c4070a92 0x11062a384408abf 0xc9a017c02f09dd 0x99c1c8456184fe) (w 0x158e092839084cf 0x1282017c02f09e9 0x72a2b2c4c10986 0xe060ca83db0702)) (q (w 0xa0e14180250745 0xfec14180170011 0x10a620e84288acf 0x101c266809d019a) (w 0x1276259849c8ad3 0x10be07683ad085e 0x8b41d6849d08cd 0xafc22c8550893b))) (q (q (w 0xf7422cc38d02fa 0xe7a2b5c4f30622 0xfec13f8327079a 0x153425043cd87fa) (w 0x15b60c981f287fb 0x135426c84d70286 0x101c10a82110426 0xfcc25a841f0982)) (q (w 0x137c1a28311071a 0xec1ff83dd0ad6 0xfec01782830012 0x125c1c8441f89ea) (w 0xe241d083db024a 0xb7c20f836d0706 0xf341f483e70ace 0xbc17c84f50506)))) (q (q (q (w 0x5d411542f987f6 0x45c0ed81c6879b 0x49403380f3027a 0x125c1c1838907b6) (w 0xe7c13c82350492 0xa0c1f483e706da 0xfda08bc00507f6 0x45c27942498a92)) (q (w 0xc441ee855e84f3 0x7d213cc34504f2 0x142a141c1970162 0x157220fc5070286) (w 0xa0c28c81950102 0x85c1088213083e 0xffc08b8279042a 0x136208bc00507d2))) (q (q (w 0xc4422c8279807e 0x8442af42838a56 0x107e1a2831109e6 0x7cc1ee828307ba) (w 0x15241f9428387fe 0xd141c68311042e 0xa0c20f852b0a16 0xe841b683cf03e6)) (q (w 0xffc1ee82f9022e 0xbe27a83fb005e 0x33208bc0b30651 0x4cc0b14283813a) (w 0xf3e1f883be85f3 0x1214250822b06c6 0x65c004441f88ae 0x125e0e881bc88b3)))))) (q (q (q (q (q (w 0x97e12f8265060d 0x115a132c1fb053d 0x10c4076429f889e 0x4441c2440f881e) (w 0x8a42a280ce8863 0x504004444f842e 0x141e10781f489ab 0x12222a2c2110451)) (q (w 0x117622e85498916 0x11ca238c4a708e1 0x110e22184738916 0x2220bc4170895) (w 0x11aa225c0a9015a 0x157621a822d082a 0x101a2b3c24d055d 0x9dc19544c7898e))) (q (q (w 0xb5c1804277867e 0x15be02280088ad7 0x111223cc4b908f1 0x4440e54445883a) (w 0x15ce19f82348ae3 0x109a28ec3110a39 0x12241b044278836 0x118c116441b8836)) (q (w 0x3b420a84348aeb 0x8b40d1846b082b 0x10b621680ec8347 0x8a221ac02503f1) (w 0x2c4004445d88ba 0x50c0b54577816a 0xe8e0a183a28af3 0x13ca2bdc19309ed)))) (q (q (q (w 0xd1c276457d86ce 0x16060c880088aff 0x3522c1c36d0741 0x130c23740b38166) (w 0xaa4261c48508df 0x11f625f847c8b0b 0x10922c3c36d07b5 0xa04193442588e2)) (q (w 0x1626164853a88e3 0x101c11485470981 0x14ac10085048983 0xdf61c6837c8a8f) (w 0x12922c5c3670a29 0x3bc0eb458d8832 0x1a40cd41d783b2 0x12b20ecc1f303ee))) (q (q (w 0xa5c14444ad8972 0x7d22c7c329065a 0x12c00445918322 0x16561a484e48b27) (w 0x112625584bf0891 0xfe22cbc04b0add 0x6c40fa4599896a 0x5640a5459b8356)) (q (w 0x10222cec1f503f2 0x4215859f8976 0x9e428545a181da 0xec00442798a4a) (w 0x168e1a284ee8a17 0x139a255c4bf0955 0x110411445a5809e 0x6140e1444182c6))))) (q (q (q (q (w 0x102400045a781ea 0x20400444098816 0xa7c0f4440b810e 0x16a61a184f0853f) (w 0xc0a2d5c1ad0335 0x18c0044303846e 0x107620e84508b5b 0x114601280270749)) (q (w 0x1066252841908b5 0x15ca22dc0490011 0xbd41f544a5867a 0x16be10680f28ae7) (w 0x2e419445b18412 0x126e253849a8b67 0x79a253c1af07d5 0x12fc24c45b58312))) (q (q (w 0x16de0d7819a8933 0x95a1fec3fd02c5 0xc24182825784c2 0x124e25c84928b73) (w 0x8d225cc19d038d 0x3c40c145bb85e6 0x16f612783088307 0x4621fec3fd0779)) (q (w 0x17060e385bf8246 0x167c23145c38396 0x72a231c22d0002 0x64c0fc459f8326) (w 0x15762ae80ec8b8b 0xd8a22ec45d06bd 0x122c25445c7857e 0x172609180f28953)))) (q (q (q (w 0x222e5c2d70609 0x222e6c023002a 0xca22e7c0850116 0xf6a14bc32d052e) (w 0x15541af45d18326 0x9b413884628aab 0xc9c015828884db 0xf441f545d38652)) (q (w 0x2dc0fa43d1835e 0xe640f283ca8bab 0x27410c80ca83cb 0xb2c16284628baf) (w 0x9bc048832088c7 0x86404780ca8bb3 0x133c06c84e28bb7 0x1776126830881b3))) (q (q (w 0x12222efc02f07b1 0xadc1dc44898952 0x17860a385c48953 0x101a2f1c2b506c5) (w 0x56c0a444c5898a 0x11ae235822c8293 0x133223dc48b08f5 0x118422645e5883a)) (q (w 0x101c0df84cd089b 0xc0400d830488c3 0x17a600b82ae8bcf 0x32a2f5c1a507c9) (w 0x159420345ed80fe 0x17be1c683788acb 0xbfa2f8c1270391 0xe122f9c48708f2))))))) (q (q (q (q (q (q (w 0x119c11645f5821a 0x946128838888cf 0x158e1c185630711 0x8b22fbc3170609) (w 0x55424e446988d2 0xb2c162826c82ab 0x16162c283628bf3 0x101a23fc48b08fd)) (q (w 0x222f2c1e70bca 0x93418045fb80ca 0x175e1a785d68bfb 0x17b224bc213092d) (w 0x104400045ed843a 0x104e20980008823 0x3b2000c40d0001 0x10cc076440d8856))) (q (q (w 0x6a622381a881db 0x101a116c4650459 0x1324203442b899a 0x6a625f81a8880f) (w 0x1232210c48b0841 0x12ec23644338976 0x10de25d8436888f 0x10b2000c4bd0001)) (q (w 0x12f4116442d897a 0x11962598466845b 0x1042233c48308ed 0x120c23444118906) (w 0x104e22a841288d3 0x17b21e8c2f107a1 0x804113445586a6 0x1403385c288db)))) (q (q (q (w 0x120e2ab845688ef 0x122e1eb82f107b5 0x104e03e80790825 0x22246c0b50011) (w 0x1b416f44b3822a 0x52e012814a8977 0xfe225ec4830455 0xc221b2c22b06ca)) (q (w 0x109c06544bf84a6 0x120c11344c98996 0x133601880088907 0xc9401185e90011) (w 0x17b6046832a864b 0x10661158419077d 0xc2223bc06d08ed 0x8cc18b45ff802e))) (q (q (w 0xc0403382e2862f 0x8fc1554601860e 0x18161b6839e8c07 0xf522f5c5eb07f1) (w 0xfca169c3e705a6 0xfa41eb43e78bd6 0x17ae14c828887e7 0xcea303c0670011)) (q (w 0xb3a19dc4650902 0x17e1e383c500be 0x552240c08b097d 0xee41df8155852a) (w 0xa341ca44bf871a 0x98c1c24609852a 0x17cc1af42638712 0x182e05781f48be7))))) (q (q (q (q (w 0x7da306c253060d 0xc5a2d5c1f90b56 0x115c1154317845e 0x184605681f68c1f) (w 0x1a40e34613828e 0x8c412586008c2b 0xa26144832a8c03 0x71230bc1b10b91)) (q (w 0x106c26546198326 0x7240d5819c8837 0xa6c2a1461b8396 0x2ac194429b85e6) (w 0xbce05c80088157 0xf122a1c23d0551 0x221e2c4c7095a 0x6440e545918b22))) (q (q (w 0x62e0c580f28c3b 0x17b230fc2dd07b5 0x64c0fa45ed865e 0xf5425d83d68c43) (w 0x188e12683828977 0x189601d80350011 0xbfc17e800f0489 0x9161e88404801f)) (q (w 0x1584195806b0649 0x5ec20a432584fe 0x3ec1bd456182f2 0x1fc06740fb871e) (w 0xb6c0428304871f 0x18a616d83048c4f 0x12ba315c19703f1 0x9741bc44af88d2)))) (q (q (q (w 0x4de09b83988c5b 0x2aa317c11504a1 0xbb417140ab85ba 0x1ac03185dc8c63) (w 0xe0c13485628c67 0xfe41db822a8707 0x1524160845706c6 0xede26584c70aae)) (q (w 0xafc2e38489077d 0x18d616482fe8913 0x7d231bc2c905f9 0x20406a463988b2) (w 0xb5c12383008c77 0x7a620e81e88c7b 0x13ea303c0190c0d 0x68a31fc335041e))) (q (q (w 0x47c0a9829305d2 0xcb2060c0c30182 0x30e16c8309055a 0xc2418582370b09) (w 0x7e208fc347060a 0xdb41d241538286 0xa4e0a381f88347 0x81e105820701e5)) (q (w 0x5be0b781710819 0x5c60fb81ad03f1 0xf520d6c0af03ed 0x7da105c2f505da) (w 0x50c0fb42ad841e 0x82e1b6820a85d3 0x11c17ac04d0011 0xcac03583268b0b)))))) (q (q (q (q (q (w 0x190e08483848c83 0xe941d08299050d 0xa6626182a6850f 0x7d21f3c4af07cd) (w 0x85c26544af832e 0x5d41c683648c8b 0x191e00b830686cb 0x7ca324c10902d5)) (q (w 0x332325c1f700d2 0xca2326c091069e 0xa7c2a2464f894a 0x15163188306853f) (w 0xf6a059c0830165 0x6bc1ed465185ae 0x16820d7c2d707aa 0x6641ed4653829e))) (q (q (w 0x16aa0ccc2d7035e 0x4440e441af8282 0x16f417683068cab 0x5241cf424f849e) (w 0x20c06a4149874a 0x195e134838685db 0x8d232cc24d0711 0x2cc2cb465b8496)) (q (w 0x13b42ca85a90b46 0x48c25c40b3868e 0x46630d811901de 0x3e608080f90b41) (w 0x58225cc17709b1 0x6240de45a1888a 0xc1400b82568b47 0x5c1c442578612)))) (q (q (q (w 0x92c183465d802a 0x197e13b82348497 0x34c06880c30b2d 0x16a42ca857f0166) (w 0xe22059c34509de 0x21c2fd401b8036 0xb82061c1c9038a 0x19c1ec434585de)) (q (w 0xadc14c83628aff 0x143404784fe8533 0xafc26745958a4a 0x198615b82a68b53) (w 0x10fe09c8411087d 0x5aa331c0b703f1 0x7dc32585cd8b9a 0x199e021845a8ccb))) (q (q (w 0x7ca12ac26304a9 0x48c0b541b18362 0x8340ec4669824e 0x19ae17782de83b3) (w 0xe82336c0690395 0x6c209ec13d0762 0x44402a41b18356 0x844275405584ae)) (q (w 0x19be02484e68763 0xbb2151c26f0545 0xb6c2dc46718142 0xbb605882ec8ce7) (w 0xf426746758cce 0x19dc02b80ea8cef 0x19ee08781ca8cf3 0x5a4004861d03ad))))) (q (q (q (q (w 0xec40a0804901a6 0x1872069c3b10cea 0x15c0eb800500aa 0xec402780430cee) (w 0x7e202ac6670106 0x199c058805500da 0x139a02ac3b101a6 0x15602a8057842a)) (q (w 0x17da069c0b703ed 0x75e117823305c6 0x8be05a802503ed 0x148225bc4b703e9) (w 0x8bc25b45f786ce 0x12de10481f2845f 0x172233ac21309d1 0x50c143459b8b36))) (q (q (w 0x172633480f2850f 0xeea334c2b706c1 0x19f60ba8677871a 0x10320d6c20f0359) (w 0x9bc190467f888e 0xe5e09983968d03 0x9a613482610945 0x128e040866d0c75)) (q (w 0x5aa336c31109dd 0x1940ce4683804a 0x3ca0cec1c9038a 0x6440e34685820e) (w 0x5042fd46878102 0x134a344c1f503ee 0x18d2345c0e101ce 0x22c33d46358696)))) (q (q (q (w 0x17661a685d88cf7 0xa0a1aac3550199 0xd4c1c74283869e 0xe3e1a4864486a7) (w 0x1102301c3510c05 0x8541b24441842a 0x86610c828286cb 0xd4a141c34b0c6d)) (q (w 0xd1c330421d843a 0xd4e1a386688697 0x6ba14cc3470531 0x80426041af800e) (w 0x56e0ad83b28c6f 0x186a2ffc0130bfd 0x1405e4645821e 0xcbc19440bd8006))) (q (q (w 0x15760ab855c8cc3 0x18ea1bdc36706f5 0x6540e546698142 0x98c1c8468d8102) (w 0xadc1544263870a 0x20430a863a8723 0x30c08780088c2b 0x95612a83888187)) (q (w 0x71a347c26f0731 0xbc4182469180aa 0x1a0e341800885e3 0x22349c02300a5) (w 0x103c22946958152 0x114e1c683f4881f 0x179a34bc2d707a9 0x2bc195469985ae)))))))) (q (q (q (q (q (q (q (w 0x186400c81c68d37 0x1584235469d8326 0xc2413085ba8d3f 0x4c0e445bb860a) (w 0x8c0fc46a1802a 0x1a9635080088d47 0x71a353c26b0659 0x4440e246a9810a)) (q (w 0x198616186608d57 0x17222e6c0b90b99 0x4ec32541b18362 0x1ab604785028b93) (w 0x1ab2357c07f09d1 0x1fc27746ad813a 0x38e07184ce8d63 0x13e22d1c2110b45))) (q (q (w 0x13a2049c093013a 0x110c15346b18d62 0x1684215444382c6 0xa5c2dd83288b43) (w 0x8442f2429785ae 0x4fe09f856c8b77 0x3522f2c2d70bfd 0x5d411446b38026)) (q (w 0x6542bf81c68d6b 0x15fe2fd857e8d6f 0x69608e81a501d9 0x12f235cc21709c9) (w 0x64c1ec44bd83a2 0x1b403283048d77 0x8be11780d48d7b 0x187a258c5610961)))) (q (q (q (w 0xa141d2461f832e 0x178e18a85e28d7f 0x1a0a128c11304a1 0x1a0e32a81110026) (w 0x1a0c32a80650389 0x98c094812b038b 0x412218c4310222 0x10dc0824683801a)) (q (w 0xa5424e4105881a 0x127632e8254852b 0x1022303c2810c0d 0x7a421540998132) (w 0xd24070848283d3 0xf6c24582de8693 0x120e03d840885bf 0x155a245c2bb0d3d))) (q (q (w 0x10dc206469f8422 0x16d610885b4886f 0x103404ac0950131 0x1de03b84828133) (w 0xf1a167c467059d 0x123c076836907c2 0x71608881c4881b 0xf92241c12b0be9)) (q (w 0xb9e1fa83f905ce 0x18421f2c1d109f5 0x103c10243f98282 0x136a207c19f040b) (w 0x13a2247c2bf056e 0x1ac427245f583a2 0x1ac60ba84c08c23 0x19322b2c565077d))))) (q (q (q (q (w 0x135a360c42b0852 0xe742f546c383a2 0xcdc235402d805a 0xc4c2ba43378672) (w 0xe7604e84c88673 0x3b20cec10d0339 0x11a40e981d503fe 0x3d40e681c88bd7)) (q (w 0xc7a362c1650456 0xa2c190431f86ae 0xccc262841b08fa 0xc860ba84bc8517) (w 0xdba1abc2170ad1 0x74428d447d8966 0x15a607286368967 0xc8a2ecc3350bb1))) (q (q (w 0x13f213ac09b04ea 0x14aa2ecc52d0bb2 0x3742ed463788a6 0x4b41d383fc8bb7) (w 0x1b1e07084e487fb 0x13b2071c0e309c5 0x2940fb46c9856e 0xf9e17583e68d97)) (q (w 0x1562366c0130b3d 0x176c27146cf856e 0xe0c18345db89d6 0x181c2b346d1849a) (w 0x158c13385fd0c02 0x98c12686230706 0x186c00e811884cf 0x3bc0ce401d88ee)))) (q (q (q (w 0x67612683068233 0xe342b1c5570b31 0x15cc17883ea8b33 0xaec15e83e685e3) (w 0x15642aa855f096a 0x15921f3c38d0aae 0x5dc24443eb871a 0x43409483848913)) (q (w 0x15ce15f84d08acb 0x180601b86690999 0x1502303c0890d21 0x8440f3469182be) (w 0xbe610882f883cf 0xa8a1a8c3510a85 0xd3c13a42a3869a 0xd3e032854a84eb))) (q (q (w 0x15fa1a3c3470bc5 0x86c1904543800a 0xc8610984bc8437 0x1b020f4c21103d1) (w 0xdb41ea43438686 0xf3610a83cc87ab 0xd221a6c34d0d01 0x3741a14349842e)) (q (w 0x12f615c82a681bb 0xa222a5c2b906a1 0x163c17082ef0466 0x17fc00b85448467) (w 0x137419a84d08513 0x70e07a81c285c3 0x35401186150d49 0x5dc27045458112)))))) (q (q (q (q (q (w 0x36427241778266 0x15e6083857881b3 0x149a2bfc11104c5 0x15fc27345278622) (w 0x7160e284e68bc7 0x1540c880430185 0x49413340558c0e 0x49631186590da2)) (q (w 0xdf2133c2d7064d 0x1aa22ffc23701ea 0x188e00486078322 0x191a32cc2b706a1) (w 0x17042cf46478026 0x16fc25146818326 0xf407144a38c2a 0x2142e145bf8cd2))) (q (q (w 0x9fc32046158322 0x72c036861a8c83 0x144c25184cc8cd3 0x39c07083eb09be) (w 0x13360ba80d706b6 0x19e22e0c5c10c39 0x2c40fa80d5041e 0x10c00481910102)) (q (w 0xec402b821709ca 0xe3424484ce8d4b 0xa04299448989e6 0x122601884888d53) (w 0x108c06746c189ce 0x5d415b86d1883e 0x1d42a784e48da7 0x19f41d384048dab)))) (q (q (q (w 0x12841ee832f03f6 0x155c2af85550982 0x4b42d046d782ea 0x3d435881fb03ee) (w 0x5d41b281cd0392 0x139c36086d509e6 0x7ec22043658d4a 0x6440fc81f5025a)) (q (w 0x139c0ba83650012 0x138c06e84f086cb 0x2b405d80dd89ca 0x2c406e40ad816a) (w 0x2b400480b90152 0x1b5205dc6a506ca 0x1b421b2c66d0112 0x3aa220c1750b52))) (q (q (w 0x3540188025055a 0x7dc0ad8404855b 0xb8c107861305de 0x197a06ec1d701ba) (w 0x11bc20f41d7848e 0x75c27682b70552 0x5d415680dd05a2 0x19b41838237060a)) (q (w 0x170c1e880ad0616 0x241b28681060a 0x2ec185866d0c2a 0x8ba056c6a509ce) (w 0x138c10780bb814a 0x2b406b80e50d8e 0x2243368488815b 0x1b4c27640dd89ce))))) (q (q (q (q (w 0x1d42728441006a 0x37635284e701ba 0xcac161832f0be5 0x155c20f422f865a) (w 0x1142478541048f 0x1b5c27342ad8062 0x107c23f831e85df 0x2742ab84cb0586)) (q (w 0x19b427884e5060a 0x5d4177830b09d6 0x1572177c4f309ce 0x19f415d81d503a6) (w 0x115c250841f079a 0xc7e0ba85570d62 0xbba123c175048d 0x2b406e86a5055a))) (q (q (w 0xc1c16b801c855b 0xc2c18884ef060a 0x117200ec4e70dae 0xbbe19783410a8e) (w 0x9ac14082990a65 0xa660ba82ef0656 0x75c29982b7048d 0x13bc182830705a2)) (q (w 0x7414c830b0622 0x1a9427380dd055a 0xc4267401d815a 0x7600e80e70d8e) (w 0x35c06ec63b0d8d 0xf9c1ef855e848f 0xfac15e831f0626 0x9fc0a4429982ea)))) (q (q (q (w 0x13cc14c84e68293 0x37400442998d4a 0x7600e829901ae 0xc2c188830509dd) (w 0x1b1c05184e281bb 0x7414c82ad81ca 0xc7e26684e685df 0x9e40b285a703cd)) (q (w 0x88415b8445083a 0x16641f5842b039a 0x79e07080e702ea 0x79c00480a10a09) (w 0x13942d680e5011a 0x384273831f05de 0x1a94056801d0532 0x134a056c043003b))) (q (q (w 0x79e03a80330a9e 0x722110c561066d 0x79c11381cd0d0a 0x13042ab817d08ae) (w 0x7dc0fd8209041a 0x55c33b41e78282 0x11ac2b084150982 0x157c0ea81d305d6)) (q (w 0x8262ab84a10b32 0x14ac28982190a75 0xaec15e820904f3 0x132c21385590aaa) (w 0x1d42ed84e48533 0x13ac2eb84f085df 0xb9a18fc07509ca 0x89c11581a70962))))))) (q (q (q (q (q (q (w 0x7241e081cd07ea 0xe341be80f50c36 0xc1c11b827905cf 0xc2c18884ef063e) (w 0x12d422b80070532 0x124c26584270aae 0x1aa41954279898e 0xaec15e832f0412)) (q (w 0xa6636785590aaa 0x13d427b836703c9 0x9ac14282c305ae 0xd04264832b0652) (w 0x1d417784e509d6 0x12ac24c84cb084e 0x8dc17341e5898a 0x115c00381e5060e))) (q (q (w 0x131c2498557096a 0x13cc18884ef0616 0x7960f382790532 0x7920a2c1450d7d) (w 0x2b600e86a5015a 0x155415d82bd0411 0x8c05641e58ab2 0x89c0e68622815b)) (q (w 0xc44277859103f6 0x13cc2ab845703ca 0xc1c2ff866883cf 0x24042862701ba) (w 0x794185831109de 0x13cc104c4c70926 0x79e05686a503ce 0x50c13cc19103f1)))) (q (q (q (w 0x1404326850e8533 0xc1426584270a6e 0x7960f2830b0622 0xaee29c83110aa9) (w 0xaec182830b0aa9 0x79429d8505066a 0x18c05c80a90162 0x1a94056800900d6)) (q (w 0x10429941e583ce 0x3742ac86cf0ab6 0x79c004806b00c6 0x7405681e50412) (w 0x38427c40ad8d4a 0x38428640dd81ca 0x79e1a0832883cb 0x144a104c0430d8d))) (q (q (w 0x82400442bb81c2 0x826056801d048e 0x22072c0e509c5 0x82415680d70b7e) (w 0x2b4363801d015a 0x8260c885c0803b 0x22123c67901a9 0x1ac1ed42ad8532)) (q (w 0x39c26742e780d2 0x70e0e681c281cf 0x16f2069c02501a5 0x93e002824f05c6) (w 0xc9a144c0050511 0xeea13dc5d304f6 0x2d421a42e382ea 0x120c08c42ef8326))))) (q (q (q (q (w 0xc7e0a184e68233 0x18a21b2c0370011 0xb7408b437d8106 0xeee32d856a822f) (w 0x1a7a1f5c0e10a21 0x19ec27343f58166 0x110615b8530886b 0x18e222ec2150d69)) (q (w 0x11642ce446f87f2 0xc0e16183028913 0xfe61fc869508dd 0x11be12981130711) (w 0x19921c8c0b30721 0x12c6113816d03f6 0x86a263c0b3098d 0x12c4115421b8166))) (q (q (w 0x133605985568963 0xa631080290ad9 0x32a09fc20d027d 0x2cc06740cb8166) (w 0xbf605982fc819f 0xd7a1b1c0b306c5 0x2cc066435f8166 0xc76059831c819b)) (q (w 0xd721b0c0b306c1 0x2cc17f435d8166 0xc8e059832285ff 0xa9a20fc0b3083d) (w 0x2cc15442a78166 0xa9605982a48553 0x113a155c0b30555 0x2cc2a7444f8166)))) (q (q (q (w 0x1406059855489f3 0x1182282c0b30b8d 0x2cc12444618166 0x10ae059842a8493) (w 0x132a262c0b30989 0x2cc20344cb8166 0x132605984c8880f 0x1562007c0b3001d)) (q (w 0x2cc1e245398166 0x106e059841a878b 0x110a2a3c0b30abd 0x2cc2dd44438166) (w 0xc8605983208a9f 0xa2a260c0b30981 0x2cc0f4428b8166 0x1556059856883d3))) (q (q (w 0x1ac21abc0b306ad 0x2cc1f345578166 0x1566059859887cf 0x158a25ec0b30979) (w 0x2cc00e455b8166 0x2b605980ac803b 0xeda2aec0b30d9d 0x2cc1ce43b78166)) (q (w 0x2ce059822e873b 0xa22117c19108bd 0x8dc15442898026 0x7340b681c488bf) (w 0x1176114845d044e 0x157e159833306c1 0x7c006811d0ca5 0x3340b2816300b6)))))) (q (q (q (q (q (w 0x6842148445019e 0x476261836080b7 0x11de00284770b71 0x8a21d6c1330759) (w 0x16e028822b00b6 0x158e02884450d89 0x3b40e781fd0449 0x3f409781310822)) (q (w 0x11140b2816301ee 0x10aa07bc21300a2 0x2d414940fd8852 0x73e2538404825f) (w 0xaa2149c2150aad 0x104615b83630986 0x129e079818b096d 0x18840e381590c2d))) (q (q (w 0x12de0c9859f0b8a 0x139a261c47b0505 0x10941aa455782d6 0x13343074355854e) (w 0x15a62668456884b 0xcbc1b0456b844e 0x16860a184b08b33 0xf3a2d3c58d080d)) (q (w 0xf3e20384250b1a 0xcb22c6c1750849 0x126c20345a984fe 0x16f6036819a8b77) (w 0x132a1b1c2b706c5 0x9bc19145bf88e6 0x146c29185c18592 0x170428b45c38a3e)))) (q (q (q (w 0x144628685110a2a 0x5940b381770971 0x132c21380cc82cb 0x11aa0bbc08f02cf) (w 0xbf2235c30d061e 0x4041bf44b988c6 0x36c236410186d6 0x8ba06dc0c90d72)) (q (w 0x1ae4262422f8046 0xdfe2dd839886d7 0x5821ccc6b90849 0x83c365416182ea) (w 0x145e13585ec8a2b 0xbfa2ddc4c909c9 0x131c23c85010cc2 0x169e2d383be8b83))) (q (q (w 0xe822e3c2150995 0x3f410c43a18286 0x866108839c81fb 0x13920bfc17f09cd) (w 0xe762768057009e 0x1ae22e9c11109cd 0xc221cec39d0192 0x175e12682db010a)) (q (w 0x72a012c0250d45 0x64c2a186b70b36 0x1ac31085c502b2 0x12c34545438d76) (w 0x8962b482248b37 0x2200ac0150d99 0x64c0124569869e 0x150c0d981da804b))))) (q (q (q (q (w 0x71c09180250012 0x150a2e2c1930396 0x17142b4800907fe 0x173200ac015004a) (w 0x3c40ec402583da 0x56e0ad83b301e3 0x193a0ecc31106bd 0x182a118c23105a2)) (q (w 0xa42b443b3841e 0x82600282088053 0x11b213dc47104f5 0x8540b0446d8422) (w 0x11c6108855482c3 0xeb2251c0050945 0x85c02d415182a2 0x85e10a856280b7))) (q (q (w 0x15120bbc21102ed 0x21423b40d181a2 0xeb60e885088423 0x159a201c40303e9) (w 0x9ec004429b8536 0x150e10783f888ef 0x151616d819707b5 0x14a2aac1210be1)) (q (w 0x106a029c005000e 0x146206fc0df0572 0x5f426942b983a2 0x158e0be84c089a7) (w 0x41c2bc81270c31 0xcac1a2832c820f 0xc142d68328824f 0x99c16b85e7050a)))) (q (q (q (w 0xa162a084c084cf 0x7340e3808909c9 0x30612d80c0868b 0xb6c2eb836f07b5) (w 0xd9c2f7425b832a 0x24c27e43db847a 0x24e35685290122 0x139a27ec20109fd)) (q (w 0xf6c29d45678c92 0x19ca29bc53d0a6e 0xdb41734569800a 0x120e24182628af3) (w 0x16b629683670a55 0x14e22e2c5f70a45 0x13427345cd8622 0xe7c1fe83a48baf))) (q (q (w 0x82c134823487fb 0x9a605386b28417 0xc8a2edc04b0d8d 0x16a2f3c2c9013a) (w 0x166c212417382e6 0x139c150839d0d22 0x166e35081cd009a 0x166a2a0c5410849)) (q (w 0x5cc215459b8076 0x17b6002864482e7 0xb7c0358067096d 0x9e20c9c1930ba2) (w 0x16a213cc0090172 0x60a16fc06700c6 0xac0fb418381de 0xae2c181a30802))))))))) (q (q (q (q (q (q (q (q (w 0x5d410a83cf0a71 0x6600c801a8347 0x6e08a84830391 0x4561c2812b04c5) (w 0x4ae16d83810611 0x199a1c0c17d09c1 0x128425f42998532 0x22241c3150626)) (q (w 0x138601b80310ce2 0x1a6a0a4c4510291 0x17419144518682 0x132c23f80970992) (w 0xcbc08e82a6812f 0x476196832904d6 0x9ac2428599064d 0x23406683550846))) (q (q (w 0x1084060411d823a 0xc8e148842e8183 0x15aa18dc31b0549 0x44400e432783a2) (w 0xb7c0044355821e 0x4a4090838685bf 0x4a60ae81b08243 0x13242b581e108c1)) (q (w 0x1aac09481f283c3 0x139a094c11102d6 0x16fc151416b85ea 0x9b411f82a88547) (w 0xd6c1868359063a 0xccc2ba426d861e 0xd6c1a842a98662 0xd7217ac4cb08e6)))) (q (q (q (w 0x4042fc430d8636 0x15d421982ab04de 0x125418682b50566 0x8542e384070a92) (w 0x40611e82c50592 0x856073803d0d8d 0x139c2e384730201 0x13842774101842a)) (q (w 0x1b1c0728101047b 0x8f2080c0d701ce 0x40410a805705ea 0x35c07386c701ca) (w 0x1b1c27080e48203 0x7a210ac0d701ce 0x4c404f80f70446 0xccc159835c813f))) (q (q (w 0x122422c85868263 0x27c27580a50d66 0x27e36380d702be 0x27c11ec03d09cd) (w 0x8fc17d813108c6 0xb2c16186c70472 0xaaa04fc2c909ee 0x180c25c413184e2)) (q (w 0xa9415a82b306b6 0x18141fd83d48473 0x8e4135826f09ea 0x11ec018809f0262) (w 0x1334265848508e6 0x39427486750856 0x13cc16180e70d8e 0x13bc16484f70202))))) (q (q (q (q (w 0x9b417f409f842a 0x164239847b08fe 0x1d401b80090996 0x19d427080d509de) (w 0xc436380d70c02 0x2841b241018d8e 0x28636381010146 0x28201cc03909cd)) (q (w 0x1b1c0728601013e 0x13b204fc0d701ce 0x39c363809f007e 0x39c01f86c6813f) (w 0x3dc0fc84ea8143 0xd2c2218475025a 0xcb413586c902ea 0x242fd805900ce))) (q (q (w 0x19d4274826901aa 0x13c4053803d09ce 0x35c3008031013e 0x13b407386c701ca) (w 0x194427b40318142 0x1414170835e813f 0x119431682a28143 0x4e421f843d0482)) (q (w 0x131c249826f06fe 0x5c42d781f68147 0x35631584f6814f 0x12ba072c56909ed) (w 0x65c17383d707fe 0x406269839881ef 0x54c2734131875a 0x8562f7852a8273)))) (q (q (q (w 0x13da11cc2d709ed 0xfa427b418f831e 0x9061ec84f6847f 0x13da134c36d09ed) (w 0xf041b9426d88b2 0xa8e1e984f684e3 0x13da0cdc3c10335 0xb5427b402f805e)) (q (w 0xaae16e84f6854b 0x13da162c2db09ed 0x65427b4197832e 0xb2e1e08370832b) (w 0x13da16ac5e109ed 0x177c27b42d78b3e 0xb4e16984f685b7 0x13da16ec60509ed))) (q (q (w 0x18f427b42e18976 0x2ae05584f685eb 0x186a0ccc19909ed 0xf040d742fb8782) (w 0xc3625784f6835f 0x13da187c69909ed 0x1a7427b431b8d2e 0xd462b684f6863b)) (q (w 0x13da1acc61909ed 0x179427b435b87e6 0xa5e14b84f686bb 0x4921afc61f09ed) (w 0xf0417841258782 0xd961ea84f685e3 0x19a2144c3c10511 0xf04127436d8782)))))) (q (q (q (q (q (w 0x4661e08118849f 0x13da177c2ef09ed 0xfe427b42e785ce 0x4fe09f84f686e3) (w 0x13da1b9c3bb09ed 0x45c27b437d86fa 0x8ce1e08232822f 0x16da0e7c3c1039d)) (q (w 0xf0428843998782 0x56e1e0815a8777 0x13da00ac01509ed 0xa427b43d3896e) (w 0xf561e085aa8053 0x3c21ebc3c10c61 0xf0409340f18782 0xf662a184f6824f))) (q (q (w 0x13da133c26709ed 0x151427b425b84b6 0x41e08384f687d3 0x13da015c02b09ed) (w 0x4ac27b43f38af2 0x82e10584f68257 0x13da1fcc3c10bd9 0xf042de43fb8b96)) (q (w 0x64e0c984f68783 0x13da210c68d09ed 0xd9c34740f781ee 0xc3426a81f68847) (w 0x2c4024848c861b 0x35c1098326885f 0x116c32581fb05da 0xc2411b83908867)))) (q (q (q (w 0x84c26584730a6a 0x50c22d8083009e 0xe04260443d8866 0x1b40fa81fb0426) (w 0x35c2198143087a 0x10bc22d803d05da 0x3140da80728703 0x1be182806f05ee)) (q (w 0x1b40fa81fb064d 0x1bc0fa40738426 0x192c10380ea80df 0x9c41c2864302d2) (w 0x1cc12b806f032e 0xf417680d7009e 0x116c04183810726 0x35c039403d885e))) (q (q (w 0x156a037c42f05da 0x84c182830b03a2 0x20c01e806f0716 0x7ec2b5403d88b6) (w 0x18740e6816903e2 0x13a430380550322 0x2404182ed01ae 0x10c2178049007a)) (q (w 0x111417c84f4807b 0x1be1c6837a80ab 0xcc4039c2bd0915 0x15ac29c850103fa) (w 0x157429240c5884a 0x18d423c84c681d7 0x26e04d80cc836b 0x140412c82a90812))))) (q (q (q (q (w 0x6d403c807d0a72 0x11da03cc4cb084e 0x1a0c0de41b58156 0x3f428441bd837e) (w 0x156207ec5190a3e 0x98432b41f18622 0xb9c0328296840f 0xf1204fc199013e)) (q (w 0xde20ccc2c705d6 0x3a109c25d0476 0x3e15484470592 0x30a11dc0b5035d) (w 0xa6402181b10162 0x30e21882710286 0x91a027c04f04a9 0x50c0a985150bf6))) (q (q (w 0x14058804f04e2 0x139c061823b08b6 0x5a405880a68287 0x50c08481130012) (w 0x29e27380c30476 0xeda061c1d1044d 0xfe2089c1d10622 0x1cc20d41438116)) (q (w 0x8ee045824e82a7 0x13e2123c0670c49 0x1d434582a1073a 0x165a123c4e5048e) (w 0x674033c24700ce 0x9a40a4419d8bfa 0x93e14d819c848f 0xab2067c429019d)))) (q (q (q (w 0x516087814505e6 0x138212bc2c50011 0xc0c1e540e981d2 0xacc1b0425d86f2) (w 0xa5e04e84f084c3 0x54a0c0c18109cd 0x81419a81538446 0x92a111c17902f6)) (q (w 0x95a105c2350416 0x8d618b83050c1a 0x140429c83350881 0xb7413e82348497) (w 0x9a4169820b075e 0xe0c15183088417 0x163211ac60d04a6 0x16c21542538966))) (q (q (w 0x9f62fa858c84af 0x1ae402b86870ccd 0xf427342998762 0x1ae42bb83b08537) (w 0x12602486b8855b 0x1872156c057055a 0x241d886b90102 0x15c1d881410092)) (q (w 0x7e40218580858f 0xab41d882c70d72 0x7e2024c0570092 0xa6402481c102d2) (w 0x19d402b82ad0762 0x15e11f83648093 0x10aa0b4c0490995 0x1dc15441c18092))))))) (q (q (q (q (q (q (w 0x140421382b50136 0x8fe02484cb0a72 0x139a126c24d0705 0x444210429986e2) (w 0x20e041820a8553 0x65412d839305b5 0xd6c0ed4195858a 0x58e02481628417)) (q (w 0x8a2115c0490455 0x12406542298092 0x33602480cc8197 0x89a0dfc049037d) (w 0x12420f42278092 0xab6024850084b7 0x133215ac04908c1 0x12412442c78092))) (q (q (w 0xb2602484c68493 0x101a169c0490989 0x12426442db8092 0xb9e024853885bb) (w 0x151a176c0490835 0x12426042f38092 0xa2e024828a85ef 0x156a181c04907cd)) (q (w 0x12420c43178092 0xcd6024855c864f 0x12c21b0c049076d 0x12422e43718092) (w 0xdee024842486f3 0xf3a0b2c04902c9 0x1241a143818092 0xdfe024837e8687)))) (q (q (q (w 0x17021c1c0490b41 0x12414243858092 0xe760248562850b 0x5ca1d7c0490ad5) (w 0x1242c641738092 0xede02485408763 0x169a06fc04901bd 0x1241fe43c58092)) (q (w 0x476024811c879f 0xa7a04bc049012d 0x1240b3429f8092 0xf9e02485ba82cf) (w 0x782051c0490145 0x1242e641e18092 0x44e024811287f3 0x7c2061c0490185))) (q (q (w 0x12407e41f18092 0x3ae02480ea81fb 0x6f2112c0490449 0x12403c41bd8092) (w 0x666024819880f3 0x33a062c0490189 0x12404d40cf8092 0x54e02481528137)) (q (w 0x92a111c0490445 0x124129424b8092 0x95e024825684a7 0xeba024c04904f9) (w 0x324049426584ca 0x216042812a8127 0x29a015c1470055 0x5cc268403d807a))))) (q (q (q (q (w 0x5dc0b984d88257 0x139c06e84e50256 0x8a40f181628257 0xa041a0832a828f) (w 0x54023812a82e7 0x8c0228173006a 0x4ae04781e8808f 0x12940eb825f055d)) (q (w 0xcb4195823100ce 0x11c1408007024e 0x5f436140078046 0x70402882f7044e) (w 0x184406584e4808f 0x11401a868a8197 0xabc15882ec806b 0xd4140832b065e))) (q (q (w 0xa0419682d103ae 0x184418880b2824f 0x11400384ef006a 0x154a003c281024e) (w 0x1fc16e403580fe 0x1e01180068167 0x8e00386410011 0x27a093c2390651)) (q (w 0xa40e3417387d2 0x6fa014c57b063a 0x5de0e883f70786 0x206040819501c9) (w 0x6a2072c273026d 0x74c1f18071030e 0x4116842d03fa 0xb72000c1030872)))) (q (q (q (w 0x472038c54f0372 0x30417b4103856e 0xe3c15682ed0692 0x6ec13280cc8183) (w 0xbb208ec169084e 0x11cc15982a7051a 0xce411f413782d2 0x5a4213809b00ee)) (q (w 0x6cc0d5824080ef 0xc1c1eb83088137 0x656185819c830f 0x95a0d4c04109cd) (w 0x157c03b41ab82ea 0xb1c24282190373 0x168c1bb83688377 0xcdc199820500be))) (q (q (w 0x105423384690922 0x841bf405f81da 0x4ec273401f803e 0x78e1b884e68277) (w 0x105c23c817705fd 0x1e426141778582 0xe0c2734079871e 0xa0c12c800e83d3)) (q (w 0x5a415682e708f6 0x81608c857e801f 0xd82114c3110669 0x104c235422d875a) (w 0x95e00785530516 0x5a412b847f04e9 0x97e19a853284af 0x14fc295809d04ad)))))) (q (q (q (q (q (w 0x276289853b0b12 0x1ba12bc0790a79 0x11a40f882f3034a 0x95c1b381990426) (w 0xb9c14782c90926 0x3c29d4199855a 0x7c615e82e6834b 0x1482109c4550b85)) (q (w 0x10dc0de42658606 0x14641a3807684e7 0x1de0b485490abe 0x1e213ac11b04e5) (w 0x13ba13ec4ef0a4e 0x173c2ee4195832a 0xa0e03a85708503 0xcc2e7836d023d))) (q (q (w 0xc5411f411f8222 0xafc12d41bb8376 0x674277423f82fa 0x13aa145c30b0622) (w 0x6ac273428d86ae 0x13c2159c041055f 0xae41b0428d851a 0xa36070828c857f)) (q (w 0x10c20ddc1bb0431 0x9340ce421984d2 0x9360ba82f8833b 0x1560ba80550381) (w 0x59c06f85170979 0x5a4239852509b2 0x103422481bc81bf 0x47c27341bd8876)))) (q (q (q (w 0xcd406f81a30a4e 0xb3a06fc525056e 0xf240df81bd00ba 0x12a41f6805f033e) (w 0x12ac0bc817b052a 0xc5418984a1089a 0xbb41fc8321075e 0xafc16381c106d6)) (q (w 0xae428c82b70436 0xc641ba80c901be 0x1762928393051a 0xfc406d81370675) (w 0x12840bc82950952 0xc54189838108ae 0xadc19a82ed07ea 0x17414683930632))) (q (q (w 0x814273405d89da 0x5ec139405f8356 0xd2a06fc1ff03fa 0xf3c02d826b08ea) (w 0x59a08fc2b702ea 0x47c2734137811a 0x47e02e82690432 0x13bc0cfc6af0aa5)) (q (w 0x9a4146811f013e 0x16a202ec4ed00ba 0x15c41b682fb00d2 0x13416f40698222) (w 0xa34157800700d2 0x1fc0bb406980ba 0x27c1fa8518813f 0xc440ec8485090e))))) (q (q (q (q (w 0x9fc197824f09de 0x1340d184e6823f 0x47c19280230562 0x8e146805d00d2) (w 0x2415583f30b51 0x8c134814904a2 0x8e146805d000e 0x78202ec1cd06f5)) (q (w 0xd0406e406983a2 0x3243638022823f 0x149415b82ec8047 0xc1c03a855282ef) (w 0x8c138805e837b 0xcdc101856080bf 0x11cc22f81bc840b 0xcd418582b702d2))) (q (q (w 0x6f619a831109de 0xd24115818901bd 0x6f4259851b04a6 0xb2420b82c708ae) (w 0x37c06141bd86ea 0x17c0de84ea81bf 0x135a0dec0c90d8e 0x27c10cc23f0566)) (q (w 0x17c16382c90622 0x8c138812509de 0x17e06486c7037a 0x27e00382390501) (w 0x23c100807101b5 0xdca038c2c708ae 0xcfc252833d040e 0x214240800904f6)))) (q (q (q (w 0xa8c14140858472 0xcbc0468329070a 0x13bc18882ad02ce 0x2160888431010a) (w 0x13f40998175053d 0x32408185350b2a 0x8e41a081b481b7 0x36e11c848101b6)) (q (w 0x14d4081c4450499 0x36c27782290382 0x8c146808509ce 0x32436384eb00be) (w 0x1a603f8068810b 0x1d41fd830b06c1 0x36e27481d103c2 0x36c277806909d1))) (q (q (w 0x1a602f828d09d6 0xe12042c0e1010a 0x139a06dc2dd011a 0x73410f865500b6) (w 0x115c0e0836106f2 0xc4406d8075058e 0x214146809f09de 0x1a406486c700be)) (q (w 0x47c055850a80b7 0x1c02d80dd0d16 0x324146805f010a 0x51c04a816e80b7) (w 0x1764292405f819a 0x80409540698a52 0x13f40dd8502810b 0x24c03485b500e2)))))))) (q (q (q (q (q (q (q (w 0x70420e816908fe 0xad40a6840e80d3 0xc84061842301f6 0xae429585ad00ee) (w 0x6dc29485250a5a 0xb2424982c708ae 0x16c064836b0932 0x982034c069017e)) (q (w 0x3b420a8469066e 0x5541c040718406 0x12a41a382b70662 0x1214292817706c6) (w 0x2b203bc2c70942 0xf84111403b8076 0xc8406186370626 0x24e28c82b9057e))) (q (q (w 0x8fc26c80770076 0xe341638457096a 0xe4c02d852b0a52 0xc4403c84408077) (w 0x7203bc4ef07f2 0x1dc27480958286 0x27e02d81ab09ce 0x3408d80990199)) (q (w 0x125c0f081fd03fe 0x62419081d10186 0xb1c22b809f001b 0xb2420b8169084e) (w 0x179c238833a8133 0x74c1ef826b00e6 0xd842a885e9057a 0x764158828f034a)))) (q (q (q (w 0x8ec27783f90622 0xb1c25a8485003a 0x27e150816908fe 0x27c00683570a3d) (w 0x5a421382c708ae 0x26402d82c9082e 0x8a4277403b8076 0x2ae04a84ed013f)) (q (w 0x5ec03d81fd0209 0x154c061849702f2 0x115c29081890642 0x1ee164841707ea) (w 0xd4c1a38313097d 0x12fa056c2b7066a 0xc4c18a815300e6 0xc84061836103fa))) (q (q (w 0x1ec056851b0966 0xe4c0d584e70156 0xfd4250848508ae 0x137a039c05b09d6) (w 0xd042b940ab8082 0xee415883250082 0x21411f80ab071a 0xe7c1d283a7025a)) (q (w 0x1284039814904fe 0xec16584eb07ea 0x254157403b80b6 0x1462020c05b00ee) (w 0x10404c803b00d2 0x1a613e85288083 0x1a41cb83ab0331 0x274336825706ce))))) (q (q (q (q (w 0x13411d84e709de 0x3241b58499003a 0x104150805b0076 0x115c04985288083) (w 0x3f2034c2c7096a 0x1a400680410192 0x109c16384570082 0x16c164841702d2)) (q (w 0x2fc1ef833a801b 0xa3c15e825f0aa2 0x7641fc8311017a 0x139c04a84ef0466) (w 0x7400180050356 0xb1c25a84850192 0x3418c805b0076 0x5e4038833a8083))) (q (q (w 0xc8406180fb0626 0x146407583470c12 0x14ac2d6852502ee 0xb1c24284570a5a) (w 0x2038c2c90926 0x18240bc817b0022 0xd4c1e285ef01ca 0x17140378347056e)) (q (w 0xb1c24285230a36 0xb24249838d0932 0x13d41b3825c8003 0xd8427780750616) (w 0x74408981bf00e7 0x1ec1c680010312 0x105c020804900e2 0x126416484ad0926)))) (q (q (q (w 0x16c01d80c906d6 0xaba000c00d0632 0x3602d801d009a 0x5e40d3867f0485) (w 0x44c31b83150022 0x1bc07d83210186 0x146415c82bf042a 0x115c296852b0b5a)) (q (w 0xb2424982c7096a 0x74410d80de8023 0x115c29081890642 0x1061648417058e) (w 0x782026c2c70431 0x6240e8811300e6 0x44020838d009a 0x124c00082a1001a))) (q (q (w 0x16c01d82c9095a 0xefc0ab83228003 0x74c0ea821f0cee 0xa4c1d8800d871a) (w 0xee14b84ea8023 0xd4c18582f509fd 0x79c327832f055a 0xb1c2428239024e)) (q (w 0x9941aa81c8809b 0x7340e9805f09ce 0x96419d82eb0492 0x1f419482c305fa) (w 0xcbc147807500fe 0xc441fc81d9070a 0x23c18c804d09de 0x109c163848508ae)))))) (q (q (q (q (q (w 0x704222816908f6 0x401d808d09d6 0x22c00e400180b6 0x600081668077) (w 0xd4c185832f04cd 0x17d41d7404d86c6 0xcd424182ec80b7 0x384000405f858e)) (q (w 0x1c615b85248003 0xcbc185830f08ed 0x8e419a8353009a 0x1ce18a81f0809b) (w 0x8606680210695 0x152415681d90329 0x45c2c9407782d2 0x1964279407b865e))) (q (q (w 0x216185864680fb 0xf2c16186a706fd 0x139a045c2c9095a 0x504273408f821e) (w 0x10e02184e68127 0x139a019c03309cd 0xe8c27340998212 0x2ae0d784e6813b)) (q (w 0x139a05ec66709cd 0x161427340bf850e 0x37e34484e681b7 0x139a070c5c909cd) (w 0x57c0a540e58362 0x3b60af84a281d7 0x82207dc15f0291 0x57c2ce40fd82be)))) (q (q (q (w 0x42623784e6820b 0x139a087c15f0421 0xe84273411185d2 0x46e09e84e6822f) (w 0x139a08fc64309cd 0x57c1424025804a 0x41e08384e6824f 0x139a095c15f076d)) (q (w 0xf6427341298252 0x13e02784e68267 0x139a09ec4d509cd 0xf42734141861a) (w 0x50e0a284e6807b 0x139a0a2c2a909cd 0x57c1234095812a 0x52600084e4828f))) (q (q (w 0x16920a5c03100bd 0x169207dc2cb01f6 0x104226849701fe 0x1a40c481b70382) (w 0x3ec0188149036e 0x52c29240698292 0x136a038c52b00e2 0x8f4247817d00be)) (q (w 0x6dc02483210082 0xe4c03880310726 0x2f2020c0690292 0xd84277830b06fa) (w 0x52402081d10226 0x106018821b0062 0x8b202fc1fb05ed 0xc4400740698622))))) (q (q (q (q (w 0x7fc0fe827480e3 0x11341d7837b0b46 0x13ac0e881890382 0x86c018804106ea) (w 0x10c00440fb8062 0x9a432e808301ff 0x10401180fb09ca 0xd6c03680fe8107)) (q (w 0x13c04c80f300ae 0x20c134865d0236 0x3ec020802309ca 0x39a011c0310436) (w 0x2b429f4041847a 0xb1c25084850a6a 0xed402f8404809f 0x7c1a682a7065e))) (q (q (w 0xb9416683dd0146 0x11fc23983cb078e 0xe9c16484ad02d2 0x9bc1ca83a90756) (w 0x133a00fc2d30932 0x44c277405781d2 0x11b40be84e300ae 0xb1c22b81d10642)) (q (w 0x1b1a02bc14909d6 0x702020c0570082 0x15402040578206 0x8e274802309d6) (w 0x522020c1a90d15 0x176c00e40558b4a 0xb1c250800c80bf 0x428982930762)))) (q (q (q (w 0x3620582168003 0x3202cc05901f1 0x70401f80450d22 0x1541c980230002) (w 0x2406b80ec8003 0x11401180550096 0x14fa000c0010292 0x3616384a10022)) (q (w 0x4d429580590011 0x340d0814f05f2 0x1a440b1812b024e 0x401f804502ca) (w 0x1540e084450292 0xec40e181608003 0x5240258000801b 0x542000c02300be))) (q (q (w 0xfbc17183c50522 0x124424f8369078e 0x12b40b1841503be 0x7fc0ea84a1088a) (w 0xb1c0e082c903fa 0xe4c0ba82930762 0x13ac000837500aa 0xb84152856e8023)) (q (w 0x18bc0ce802f06ca 0xe4c02a8269028e 0x8c00881490002 0x111401f81648023) (w 0x15413181c101ea 0x40a482710232 0x1da017c0230022 0x524017800700f6))))))) (q (q (q (q (q (q (w 0xcc42f5402f8002 0x14f403980c50526 0x1dc02b82e7051e 0xbc008805509d6) (w 0x601880010516 0x702008c175042d 0x1044276402f842e 0xc14184830b046e)) (q (w 0x25404485d306da 0x4276404b8002 0x8c025809f00ab 0x1f4276404b8292) (w 0x68a02bc16908e6 0x15602a8059856e 0x51405e404b8096 0x8c04080bc80bf))) (q (q (w 0x8c02f81490096 0x13ba03bc1490096 0x17c03b800100ae 0x15402581490046) (w 0x8e33780088003 0x2025c1230415 0x152c27940018062 0x202ac4ed099e)) (q (w 0x17d40f4405783ba 0x37400082c708ae 0x1de000831f035a 0x2bc0b680dd05ed) (w 0x7cc0fc81fb004a 0x123a012c001063e 0x12840c583bd0302 0x40b682c7004a)))) (q (q (q (w 0x46c1d3855704fe 0xb2c08b8143074a 0x960008077063e 0x941a881070b61) (w 0x96000831f00ee 0x9dc1e8815b0809 0x83c1d9834103ce 0xc1a03bc001015e)) (q (w 0xab4185830100ce 0x7ec0fa81cf065e 0x8c40eb85f5075e 0x7ec02d40678002) (w 0x1ee19781d880b7 0x1f6000806d0b66 0x1f41cc807b0809 0x16c00081f509de))) (q (q (w 0x121413b815b00ce 0x5aa02dc001058e 0x94049805b0172 0x8141a9405b8002) (w 0x14cc19080c3068e 0x79c016824480cf 0x83c22883b30682 0xcaa016c001015e)) (q (w 0x22c13581850806 0x19a03dc00106fe 0x115c03d85c506ce 0xb7203dc2c7090a) (w 0x428d850d023a 0x1f4042833480fb 0x20616d849500de 0x20403e83db09dd))))) (q (q (q (q (w 0x1be16d849500de 0x2403780670a41 0x1ec04681ef0172 0x4b4163848508ae) (w 0x13c000802d09c6 0x4049802500b6 0x37403b802c80b7 0x135a016c02500b6)) (q (w 0x78c0e8823f0352 0x406e82c708ae 0x74c110825a80b7 0xd4c15b82c700e6) (w 0x138c0f180678966 0xb40d680dd00b6 0x4163848508ae 0x1be0c68000805b))) (q (q (w 0x203bc18f0001 0x9b4000407b863e 0x20605c800080fb 0x2041c0b70001) (w 0x7bc0004085816a 0x25605280008117 0x204fc0b10001 0x7cc00040a38152)) (q (w 0x2a60fb8000814b 0x2056c1f50001 0x7e400040af841e 0x2d62bd80008163) (w 0x205bc13b0001 0x65c00040938126 0x2f60c880008173 0x2062c1eb0001)))) (q (q (q (w 0x7b400040e7841a 0x3b616a800081d3 0x207cc2d70001 0x18fc000409d813a) (w 0x35606a800081f7 0x10fa055c0ab0001 0x2fc000410380ae 0x37e06f8000817f)) (q (w 0x2089c18b0001 0xd64000411986a2 0x38607080008237 0x2072c0e50001) (w 0x16c4000411d86be 0x49e22580008247 0x207ec0fd0001 0xa64000412b8b22))) (q (q (w 0x4ee0f18000826b 0x205dc0bb0001 0x4440004105820a 0x4be09780008223) (w 0x209cc1390001 0xd3c0004117822e 0x51611780008287 0x20a3c15b0001)) (q (w 0xf4c0004015802a 0x52e1ea80008293 0x20a8c5d50001 0x41c00040f181e2) (w 0xae0158000820f 0x20a9c2790001 0xbbc00041558326 0x3de07b800082af)))))) (q (q (q (q (q (w 0x2094c1290001 0x4fc000415b82e2 0x57e3318000827f 0x2069c0d30001) (w 0x4f400041338266 0x5060a08000827b 0x20b1c29b0001 0x29c000403d807a)) (q (w 0x5962c08000814f 0x20b5c4a70001 0x141c00040298052 0x7e02b801e8003) (w 0xbda02bc39d09ad 0x40e081814d029e 0x13bc274803500d1 0xdbc08e80da806b))) (q (q (w 0x114a08ec02d004a 0x12d402685330966 0xc6c1ee82c7090a 0x9401a836f02e6) (w 0x32a016c11d005a 0xb2026c1c10852 0x166c00e402d8062 0x6142be83ca8197)) (q (w 0x8cc2c784350586 0x12b400e80050126 0x1d41f3411d8592 0x474046808b0396) (w 0x5400e808f009e 0x1d601680250196 0x1e003859b02a5 0xec0e481cd075d)))) (q (q (q (w 0x22e054823303f6 0x10a401c80cd0201 0x73435040cd8382 0x23c045808d019a) (w 0x5400e8003000a 0x940168075000e 0x100408b40078d8e 0x89a012c2cb0222)) (q (w 0x14405681fb0bea 0x31c050402d8382 0x10140a3829d0352 0xb1c24282ad065e) (w 0x18435e82f10616 0xb4062806f0bf6 0x4f400380250156 0x147428284d6804b))) (q (q (w 0x13bc03481a9043a 0x10a41638485004a 0x962eb80410382 0x9405480af00b5) (w 0x89c03383e4804b 0x70402881fb015e 0xd2016c2c7090a 0x4f406f806d0b72)) (q (w 0x16e012802d015a 0x1c02d82890069 0xaec21183ea80b7 0x4b402d84f503ca) (w 0x9405f82db0936 0x16e00380ab0596 0x2a405780dd0059 0x302012c02500b6))))) (q (q (q (q (w 0x147c27d80fb0122 0x7ec05780c309ca 0x502016c1c100a2 0x4ca02dc02d0bae) (w 0x18606e868b0072 0x94030800700b5 0x136c0dc80ce80b7 0xe409884d709ba)) (q (w 0x8fc16384850382 0xb1c039802d0282 0xc402d8025000e 0x2340b384e4804b) (w 0x15a012c031004a 0x13fa016c55300fe 0x7202bc24b066a 0xb2c06580bf0006))) (q (q (w 0x462001c025000e 0x1ec00181070246 0x32c0124003804a 0xc2c0c2825c80b7) (w 0xd9c1c6803b086a 0x14c429d8537066a 0xb2425682db092a 0xec0c34067803a)) (q (w 0x14bc18880788077 0x8404b810280db 0xec036826f0846 0x10a41b385ef046e) (w 0x12540b484730382 0x2c00282db0936 0x9bc1a5400b803a 0x5a4239800b0a66)))) (q (q (q (w 0x61421a400b80ce 0x162c1ed801f0a1e 0x19c00585130a1a 0x7416d8495009e) (w 0xc01280070062 0xe012801500b6 0x1e07980e701c1 0x8a005c5a50005)) (q (w 0x59200fc085013e 0x8609c866f0086 0x11cc277823d00a9 0x2c001816302d2) (w 0x4f416c858e8007 0x184415a400b80f6 0x4c2011c4e90bea 0x30c28f4025805a))) (q (q (w 0xee0ad80f2805b 0x13bc012c1a90049 0x13e0c0868a8087 0xbda02ac0390279) (w 0x155c019816d01b2 0x6040bf81128067 0x19e01c868a80b7 0x13bc012c1fb0049)) (q (w 0x4e40568271024a 0x10a020c0030082 0x7ec1ff8241058a 0x175c09e8061015a) (w 0x197409e40418082 0x18613880030087 0xd0c016406d8272 0x401a800b09c6)))))))))) (q (q (q (q (q (w 0x140e080510126 0x1040fd84e500da 0x11a005c6c7015a 0x7ec01a82c500aa) (w 0x2c05683ff0482 0x2c00080dc8017 0x1ec03040018162 0x9c409280228017)) (q (w 0xc000818500f6 0xc5c1c884b28047 0x1af41c582370616 0x26412a811f0712) (w 0x2c002806f01e6 0x11cc13880b70006 0x4011807b02d2 0x2e0098234800b))) (q (q (w 0x1a2c277819f0261 0x1f405c80550016 0x40018093000a 0x1a4308844e800b) (w 0x60402985dd09de 0xc003856702da 0x56c1e0811103f6 0x4002814b00ca)) (q (w 0x13bc01280a8800f 0x9c40028003024a 0x3c401d4007800e 0x604029400b800a) (w 0x2c07785670336 0x140008003000e 0x2c0278566800f 0x1e0028003000e)))) (q (q (q (w 0x2e00280e70151 0x2a40fd81330065 0x48400b80090132 0x2c07980d50ace) (w 0xc003800100ee 0x14740074001800a 0xdd427780b30a3e 0x139413881250542)) (q (w 0x175c09e8081011a 0x16001800100f6 0x10a003c0390261 0x413880030102) (w 0xc2c125400b80f6 0x3e03584e3060a 0x42409e80630146 0x1413880010006))) (q (q (w 0xeea009c00b00f6 0x2c00984ef0426 0x140b4842708fe 0xc403d8001011a) (w 0x4f4319804c800b 0xc000808d0bae 0x4f41ae80348017 0x4e00280010102)) (q (w 0x3a003c167000d 0x1c09e813500c6 0x2c00080e9011a 0x2340268013000a) (w 0x4ea002c0310002 0x140008137075a 0x49a002c1c100a2 0x400280dd00ce))))) (q (q (q (q (w 0x4542b281c48003 0x272002c5d30bc6 0x1a842fd80270802 0x57407980e50aaa) (w 0x155c02d81830152 0x14138807b0252 0x1e00180010ba6 0x123c1c3838b064d)) (q (w 0x72400b81cd0d16 0x36c00381450d26 0x4a40b6805b017a 0x174c138807b0aae) (w 0x540018001000a 0xf409940018002 0x160018001016e 0x7ec00280e3008d))) (q (q (w 0xf411e866f0282 0x160008003016e 0x140b180f1014d 0x3fa003c0010006) (w 0x14337800701aa 0x7c00040058002 0x400f8004800f 0x1694138849c800b)) (q (w 0x40b180070042 0x17c00180050ba6 0x60018001000a 0x6ac00040038092) (w 0x50c006400589ca 0x7ec052812d0012 0x1e0b280010526 0x42002c6c70009)))) (q (q (q (w 0x1a005c1c10112 0xa4c22281fb01a6 0xc00280010382 0x14c4038852e800f) (w 0x2c00e837500b2 0x1c00180050002 0xa4c0fd812a800f 0xc00380450002)) (q (w 0x1a440174007800a 0x40038087006e 0x342003c003000a 0x19b402b400b80ba) (w 0xc00081750016 0x140038083012a 0x21404f80090b36 0xc40028003000e))) (w 0xf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(1,1490976),(2,158),(3,115),(10,1499250),(12,127008760848519),(13,1040455771018674311),(14,15436537990),(20,103366442541170),(21,129208119550066),(24,33),(36,12214198304),(37,1017915232558047346),(65,14698143899),(77,115461137539186),(79,10671579283),(90,12282388594),(93,103364831731869),(113,10470162465),(117,128654404575279),(118,1058446528081911922),(123,15167807602),(124,100616455241842),(126,1035928529676689455),(130,1053940179675463727),(135,8486470661088258187311),(141,101167352037490),(145,1548456),(151,129204562944139),(159,129204898603122),(164,100615649935474),(168,120409141166239),(170,1017933376915955826),(171,100615985389682),(175,120408470012063),(176,166029410254886),(181,100616858058920),(274,4026990640),(308,129208120270962),(418,968374537144442910),(472,3758481440),(486,175925618925600),(517,100615985488010),(574,8634098644228005576842),(678,3383599),(762,1491001),(821,995415378779332754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2538995,get4 s2538995 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2538995 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x3dc00480190035 0x2e00382690056 0x1c041840b0291 0x40188048801b) (w 0x3b40ac80ea801f 0x20c006815f02a2 0x3c05a80050002 0x4b40b0400d800e)) (q (w 0x42c22b816b0a9a 0x2407c83cd01ea 0x40448345021e 0x4fc05a812f0192) (w 0x1012004c00b000e 0x6cc04d839b0cd6 0x42c0ed816b0246 0x7407c81c701fa))) (q (q (w 0x2c00481550816 0x14000812f027e 0x34003800f016a 0x27c23e804a8013) (w 0x22408280f9038e 0x2d4002800102ae 0x48a005c007001e 0x73408d8029021a)) (q (w 0x2c0aa836f0762 0x1c00780010012 0xa004c031001a 0x38a001c007002a) (w 0x8940fd80bb007e 0xc06b800102ea 0x1c00a85f5000a 0x12))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h12 h55 h56 h59 h61 h71 h76 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have good : Claims4 f s2538995 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1503 32),(R u128 (R u126 Z3218 126) 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z550,Z1893,Z3745,Z550⟩,⟨Z936,(R (R Z2217 u111 111) u123 123),Z3950,Z936⟩,⟨Z1214,Z2636,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1618 32),Z3456,(R u1 Z212 1)⟩,⟨Z645,Z1958,Z3826,Z645⟩,⟨(R u82 Z997 82),(R Z2300 u61 61),Z4044,(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R (R Z2748 u119 119) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u71 Z336 71),Z1765,Z3536,(R u71 Z336 71)⟩,⟨Z694,Z2041,Z3880,Z694⟩,⟨Z1063,(R u126 Z2365 126),Z1063,Z1063⟩,⟨Z1369,Z2912,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1827 98),Z3620,(R u65 Z440 65)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2114 u97 97),Z3913,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1151 u55 55),(R (R u48 Z2459 48) u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1453,(R u60 Z2969 60),Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u126 Z1533 126),Z3317,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z557,(R Z1901 u97 97),Z3762,Z557⟩,⟨Z950,(R (R Z2222 u111 111) u123 123),Z3964,Z950⟩,⟨Z1248,(R (R Z2646 u119 119) u123 123),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R (R u32 Z1630 32) u64 64),Z3467,(R u65 Z237 65)⟩,⟨Z650,(R (R Z1983 u7 7) u55 55),Z3831,Z650⟩,⟨(R u82 Z1009 82),(R (R Z2325 u111 111) u125 125),Z4055,(R u82 Z1009 82)⟩,⟨Z1311,(R u56 Z2756 56),Z1311,Z1311⟩⟩,⟨⟨(R u71 Z343 71),Z1778,Z3574,(R u71 Z343 71)⟩,⟨Z724,Z2076,Z3884,Z724⟩,⟨(R Z1070 u81 81),(R u63 (R u48 Z2392 48) 63),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),Z3639,(R u65 Z449 65)⟩,⟨Z805,(R u34 Z2132 34),(R (R Z3923 u12 12) u76 76),Z805⟩,⟨(R u71 Z1167 71),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1471 u61 61),(R u126 Z2998 126),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 (R u32 Z1557 32) 63),Z3325,(R u1 Z104 1)⟩,⟨Z622,(R u34 Z1917 34),Z3774,Z622⟩,⟨Z961,(R u60 (R u48 Z2229 48) 60),Z3971,Z961⟩,⟨Z1273,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1273,Z1273⟩⟩,⟨⟨(R u71 Z328 71),(R u98 Z1736 98),Z3493,(R u71 Z328 71)⟩,⟨Z656,Z2011,Z3849,Z656⟩,⟨Z1037,(R u48 Z2330 48),Z4104,Z1037⟩,⟨(R u82 Z1325 82),(R u126 Z2788 126),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u71 Z347 71),Z1791,Z3596,(R u71 Z347 71)⟩,⟨(R u71 Z752 71),Z2091,Z3896,(R u71 Z752 71)⟩,⟨(R u18 Z1083 18),(R u63 Z2399 63),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z2948,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z469,Z1867,Z3684,Z469⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),(R (R Z3930 u12 12) u76 76),(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1494 u95 95),(R u60 Z3091 60),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1569 63),Z3335,(R u65 Z128 65)⟩,⟨Z632,(R u98 Z1937 98),Z3803,Z632⟩,⟨(R Z966 u81 81),Z2276,Z4034,(R Z966 u81 81)⟩,⟨(R Z1282 u81 81),(R (R Z2726 u55 55) u61 61),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u71 Z332 71),Z1751,Z3500,(R u71 Z332 71)⟩,⟨Z663,(R u48 Z2020 48),Z3861,Z663⟩,⟨(R Z1044 u17 17),(R u48 Z2344 48),Z4118,(R Z1044 u17 17)⟩,⟨Z1344,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1344,Z1344⟩⟩,⟨⟨Z406,(R u34 Z1800 34),Z3616,Z406⟩,⟨Z779,Z2103,Z3902,Z779⟩,⟨(R u82 Z1107 82),(R u48 Z2448 48),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z2961 u123 123) u125 125),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩⟩,⟨⟨Z525,Z1881,Z3719,Z525⟩,⟨Z924,Z2170,Z3940,Z924⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2615 u55 55) u59 59),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1512 32),(R u128 (R u126 Z3219 126) 128),(R u65 Z24 65)⟩,⟨Z551,Z1894,Z3756,Z551⟩,⟨(R Z938 u17 17),(R Z2218 u111 111),Z3951,(R Z938 u17 17)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2641 u119 119) u123 123),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u32 Z1620 32),Z3460,(R u71 (R u65 Z231 65) 71)⟩,⟨Z646,(R Z1979 u55 55),Z3828,Z646⟩,⟨(R u82 Z998 82),(R Z2302 u61 61),Z4045,(R u82 Z998 82)⟩,⟨(R u18 Z1302 18),(R (R Z2750 u119 119) u125 125),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u71 Z340 71),(R Z1768 u33 33),Z3542,(R u71 Z340 71)⟩,⟨Z695,Z2064,Z3881,Z695⟩,⟨Z1064,(R u63 (R u48 Z2385 48) 63),Z1064,Z1064⟩,⟨(R Z1388 u95 95),Z2922,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),Z3632,(R u65 Z443 65)⟩,⟨(R u48 Z792 48),(R Z2115 u97 97),(R (R Z3918 u12 12) u76 76),(R u48 Z792 48)⟩,⟨(R (R Z1153 u7 7) u55 55),(R (R u48 Z2460 48) u64 64),(R (R Z1153 u7 7) u55 55),(R (R Z1153 u7 7) u55 55)⟩,⟨Z1455,(R u60 Z2981 60),Z1455,Z1455⟩⟩⟩,⟨⟨⟨Z88,Z1534,Z3318,Z88⟩,⟨Z558,(R u34 Z1906 34),Z3763,Z558⟩,⟨Z951,Z2223,Z3965,Z951⟩,⟨Z1262,Z2647,Z1262,Z1262⟩⟩,⟨⟨(R u65 Z238 65),(R (R u32 Z1631 32) u64 64),Z3488,(R u65 Z238 65)⟩,⟨Z651,(R (R Z1984 u7 7) u55 55),Z3835,Z651⟩,⟨(R u82 Z1011 82),(R (R Z2326 u111 111) u125 125),Z4059,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R u56 Z2757 56),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u71 Z344 71),Z1780,Z3575,(R u71 Z344 71)⟩,⟨Z747,Z2077,Z3885,Z747⟩,⟨(R Z1072 u81 81),(R u63 Z2394 63),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1852,Z3641,(R u65 Z450 65)⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R u34 Z2134 34),(R (R Z3924 u12 12) u76 76),(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1478,(R (R Z3015 u114 114) u124 124),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 (R u32 Z1560 32) 63),Z3327,(R u71 (R u65 Z125 65) 71)⟩,⟨Z628,(R u34 Z1918 34),Z3787,Z628⟩,⟨Z962,(R u60 (R u48 Z2235 48) 60),Z3975,Z962⟩,⟨Z1274,Z2700,Z1274,Z1274⟩⟩,⟨⟨(R u71 Z329 71),(R u98 Z1739 98),Z3495,(R u71 Z329 71)⟩,⟨Z657,(R u48 Z2013 48),Z3854,Z657⟩,⟨Z1038,(R u48 Z2331 48),Z4108,Z1038⟩,⟨(R u82 Z1329 82),(R (R Z2802 u114 114) u120 120),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u71 Z348 71),Z1792,Z3602,(R u71 Z348 71)⟩,⟨(R u71 Z755 71),Z2093,Z3897,(R u71 Z755 71)⟩,⟨(R u18 Z1088 18),(R u63 Z2401 63),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z2958,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z1868,Z3686,(R (R Z511 u66 66) u76 76)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2154 98),(R (R Z3934 u12 12) u76 76),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1190 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z1571 63),Z3337,(R u65 Z129 65)⟩,⟨Z633,(R u98 Z1942 98),Z3806,Z633⟩,⟨(R u18 Z971 18),Z2281,Z4038,(R u18 Z971 18)⟩,⟨(R Z1285 u81 81),Z2733,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u71 Z333 71),Z1754,Z3505,(R u71 Z333 71)⟩,⟨Z664,(R u56 (R u48 Z2025 48) 56),Z3866,Z664⟩,⟨Z1051,(R Z2354 u62 62),Z4127,Z1051⟩,⟨Z1349,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z1349,Z1349⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1810 34),Z3617,(R u1 Z417 1)⟩,⟨(R u32 Z780 32),Z2106,Z3906,(R u32 Z780 32)⟩,⟨(R u82 Z1109 82),(R u48 Z2453 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z2964 u123 123) u125 125),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨Z529,Z1887,Z3722,Z529⟩,⟨Z926,Z2172,Z3944,Z926⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2616 u55 55) u59 59),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1500,(R u128 (R u126 Z3214 126) 128),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1525 u62 62),(R u126 (R Z3228 u125 125) 126),(R u65 Z25 65)⟩,⟨Z554,Z1898,Z3758,Z554⟩,⟨(R Z940 u17 17),(R (R Z2219 u111 111) u123 123),Z3955,(R Z940 u17 17)⟩,⟨Z1235,(R (R Z2642 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R u32 Z1628 32) u64 64),Z3464,(R u71 (R u65 Z232 65) 71)⟩,⟨Z647,(R Z1980 u7 7),Z3829,Z647⟩,⟨(R u82 Z1000 82),Z2320,Z4053,(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R (R Z2752 u119 119) u125 125),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u71 Z341 71),(R Z1769 u33 33),Z3543,(R u71 Z341 71)⟩,⟨Z709,Z2065,Z3882,Z709⟩,⟨Z1065,(R u63 (R u48 Z2388 48) 63),Z1065,Z1065⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),Z3633,(R u65 Z446 65)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z2125 34),(R (R Z3919 u12 12) u76 76),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1154 u7 7) u55 55),Z2488,(R (R Z1154 u7 7) u55 55),(R (R Z1154 u7 7) u55 55)⟩,⟨Z1464,(R (R Z2990 u50 50) u62 62),Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z1535 126),Z3319,(R u1 Z102 1)⟩,⟨Z618,(R u34 Z1910 34),Z3765,Z618⟩,⟨Z952,(R u48 Z2224 48),Z3969,Z952⟩,⟨Z1267,(R u60 (R u56 Z2652 56) 60),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3489,(R u65 Z239 65)⟩,⟨Z652,(R u71 Z1997 71),Z3837,Z652⟩,⟨Z1023,(R (R Z2328 u111 111) u125 125),Z4060,Z1023⟩,⟨(R u82 Z1319 82),(R (R Z2778 u50 50) u62 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u71 Z345 71),Z1789,Z3579,(R u71 Z345 71)⟩,⟨(R Z748 u7 7),Z2083,Z3886,(R Z748 u7 7)⟩,⟨(R u18 Z1077 18),(R u63 Z2396 63),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1394,Z2946,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z452 65),Z1854,Z3642,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2145 98),(R (R Z3928 u12 12) u76 76),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2525,Z1182,Z1182⟩,⟨Z1481,(R u60 Z3085 60),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u63 (R u32 Z1562 32) 63),Z3328,(R u71 (R u65 Z126 65) 71)⟩,⟨Z630,(R u34 Z1922 34),Z3789,Z630⟩,⟨Z963,(R u60 (R u48 Z2240 48) 60),Z3976,Z963⟩,⟨Z1277,(R (R Z2721 u55 55) u61 61),Z1277,Z1277⟩⟩,⟨⟨(R u71 Z330 71),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3496,(R u71 Z330 71)⟩,⟨Z658,(R u48 Z2016 48),Z3858,Z658⟩,⟨Z1039,(R u48 Z2333 48),Z4109,Z1039⟩,⟨(R u82 Z1331 82),(R u56 Z2875 56),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u71 Z349 71),(R Z1794 u97 97),Z3613,(R u71 Z349 71)⟩,⟨(R (R Z773 u95 95) u111 111),Z2100,Z3900,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1089 18),(R u63 Z2402 63),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z2959 u123 123) u125 125),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩⟩,⟨⟨Z512,Z1872,Z3688,Z512⟩,⟨Z917,(R u98 Z2157 98),(R (R Z3935 u12 12) u76 76),Z917⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2594,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z1572 63),Z3339,(R u65 Z130 65)⟩,⟨Z634,(R u98 Z1950 98),Z3813,Z634⟩,⟨(R u18 Z972 18),(R Z2297 u61 61),Z4039,(R u18 Z972 18)⟩,⟨(R Z1286 u81 81),Z2736,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u71 Z334 71),Z1763,Z3521,(R u71 Z334 71)⟩,⟨Z665,(R u56 (R u48 Z2028 48) 56),Z3868,Z665⟩,⟨Z1053,(R u126 Z2361 126),Z4128,Z1053⟩,⟨(R Z1363 u59 59),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1811 34),Z3618,(R u1 Z421 1)⟩,⟨(R u48 Z781 48),Z2109,Z3908,(R u48 Z781 48)⟩,⟨(R u82 Z1113 82),(R (R u48 Z2456 48) u64 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1447,Z2965,Z1447,Z1447⟩⟩,⟨⟨Z530,Z1888,Z3735,Z530⟩,⟨Z934,(R Z2191 u59 59),Z3945,Z934⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2619 u55 55) u59 59),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u32 Z1501 32),(R u128 (R u126 Z3215 126) 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z28 65)⟩,⟨Z555,(R Z1900 u97 97),Z3760,Z555⟩,⟨Z948,(R (R Z2221 u111 111) u123 123),Z3963,Z948⟩,⟨Z1241,(R (R Z2645 u119 119) u123 123),Z1241,Z1241⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R u32 Z1629 32) u64 64),Z3465,(R u71 (R u65 Z233 65) 71)⟩,⟨Z648,(R (R Z1982 u7 7) u55 55),Z3830,Z648⟩,⟨(R u82 Z1007 82),(R (R Z2323 u111 111) u125 125),Z4054,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),Z2753,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u71 Z342 71),Z1777,Z3564,(R u71 Z342 71)⟩,⟨Z722,Z2067,Z3883,Z722⟩,⟨Z1069,(R u63 (R u48 Z2390 48) 63),Z1069,Z1069⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),Z3635,(R u65 Z447 65)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z2131 34),(R (R Z3922 u12 12) u76 76),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1155 u7 7) u55 55),Z2499,(R (R Z1155 u7 7) u55 55),(R (R Z1155 u7 7) u55 55)⟩,⟨(R Z1470 u61 61),(R u126 Z2997 126),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z1536 126),Z3324,(R u1 Z103 1)⟩,⟨Z621,(R u34 Z1916 34),Z3773,Z621⟩,⟨Z960,(R u48 Z2228 48),Z3970,Z960⟩,⟨Z1268,(R u60 Z2656 60),Z1268,Z1268⟩⟩,⟨⟨Z289,(R u98 Z1735 98),Z3491,Z289⟩,⟨Z654,(R (R Z2005 u111 111) u119 119),Z3848,Z654⟩,⟨Z1025,Z2329,Z4103,Z1025⟩,⟨(R u82 Z1323 82),(R u126 Z2787 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u71 Z346 71),Z1790,Z3589,(R u71 Z346 71)⟩,⟨(R Z749 u7 7),(R Z2086 u33 33),(R (R Z3895 u12 12) u76 76),(R Z749 u7 7)⟩,⟨(R u18 Z1081 18),(R u63 Z2398 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 Z1395 32),Z2947,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z455,Z1866,Z3680,Z455⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),(R (R Z3929 u12 12) u76 76),(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1490,(R u60 Z3086 60),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 (R u32 Z1563 32) 63),Z3333,(R u71 (R u65 Z127 65) 71)⟩,⟨Z631,(R u98 Z1936 98),Z3792,Z631⟩,⟨(R Z964 u81 81),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3978,(R Z964 u81 81)⟩,⟨Z1280,(R (R Z2722 u55 55) u61 61),Z1280,Z1280⟩⟩,⟨⟨(R u71 Z331 71),Z1746,Z3498,(R u71 Z331 71)⟩,⟨Z660,(R u56 (R u48 Z2019 48) 56),Z3860,Z660⟩,⟨Z1043,(R u48 Z2342 48),Z4114,Z1043⟩,⟨Z1341,(R u56 Z2878 56),Z1341,Z1341⟩⟩,⟨⟨Z353,(R Z1795 u97 97),Z3614,Z353⟩,⟨Z777,Z2102,Z3901,Z777⟩,⟨(R u18 Z1094 18),(R u48 Z2446 48),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z2960 u123 123) u125 125),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩⟩,⟨⟨Z524,Z1880,Z3704,Z524⟩,⟨Z922,(R u98 Z2158 98),(R (R Z3937 u12 12) u76 76),Z922⟩,⟨(R u56 Z1192 56),Z2598,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1617 32),Z3341,(R u1 Z211 1)⟩,⟨Z638,Z1955,Z3817,Z638⟩,⟨(R u18 Z981 18),(R Z2299 u61 61),Z4040,(R u18 Z981 18)⟩,⟨(R u18 Z1293 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u71 Z335 71),Z1764,Z3524,(R u71 Z335 71)⟩,⟨Z671,(R u56 (R u48 Z2031 48) 56),Z3875,Z671⟩,⟨Z1058,(R u126 Z2363 126),Z4153,Z1058⟩,⟨(R Z1364 u59 59),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1826 98),Z3619,(R u1 Z426 1)⟩,⟨(R u48 Z786 48),(R Z2112 u97 97),Z3912,(R u48 Z786 48)⟩,⟨Z1129,(R (R u48 Z2458 48) u64 64),Z1129,Z1129⟩,⟨Z1452,(R u60 Z2968 60),Z1452,Z1452⟩⟩,⟨⟨Z531,Z1892,Z3739,Z531⟩,⟨Z935,(R Z2193 u59 59),Z3949,Z935⟩,⟨Z1211,(R (R Z2620 u55 55) u59 59),Z1211,Z1211⟩,⟨(R u32 Z1502 32),(R u128 (R u126 Z3216 126) 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
