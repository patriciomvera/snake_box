import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574500 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 15906349229) (lf 14161600663) (lf 3342667)) (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 1585320401054597152) (lf 113259898847256)) (node (lf 121508719763613) (lf 106115557187757) (lf 132507057873101) (lf 119858981978166)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1974497) (lf 15435874405))) (node (node (lf 1663117) (lf 35737416622125) (lf 15101272217) (lf 3457383)) (node (lf 30238247673863) (lf 66524816023607) (lf 1876195) (lf 113260167282716)) (node (lf 720663361889681550) (lf 12953559201) (lf 134706483716307) (lf 126456320278586)) (node (lf 127005875314855) (lf 1504245711217672206) (lf 3383707) (lf 133056611369066))) (node (node (lf 25840603766799) (lf 106114751766673) (lf 990912328639266970) (lf 3375481)) (node (lf 119309428007063) (lf 136901614280857) (lf 127008761233574) (lf 119857371365406)) (node (lf 18143888220177) (lf 13893181639) (lf 2039929) (lf 12885917760)) (node (lf 12416589993) (lf 114912858316945) (lf 3309861) (lf 12416589993))) (node (node (lf 1187857) (lf 3825639475) (lf 123709890978005) (lf 113259361976336)) (node (lf 10671595675) (lf 103366643826858) (lf 9150666052578913616040) (lf 1015843)) (node (lf 123705863954585) (lf 15638077641) (lf 942171) (lf 123159932829786)) (node (lf 129205167055019) (lf 16309199059) (lf 3506487) (lf 129205167055019)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 14094483606) (lf 3539279)) (node (lf 1812127763) (lf 101717107957927) (lf 15101272273) (lf 15369175064)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 1080994218402152620) (lf 128655075131446)) (node (lf 1482925) (lf 14027432139) (lf 3162371) (lf 16108003440))) (node (node (lf 1400987) (lf 62125695688721) (lf 123709622493337) (lf 3342697)) (node (lf 10671562903) (lf 35737953443865) (lf 1892455) (lf 126454307012636)) (node (lf 87421510402190) (lf 869298094524989600) (lf 134156727894194) (lf 136351925076026)) (node (lf 126455515512999) (lf 113813011087502) (lf 3490065) (lf 136355548954736))) (node (node (lf 43432789794823) (lf 132504104607889) (lf 1810525) (lf 3162491)) (node (lf 119309428007049) (lf 9150449853405433594024) (lf 66527500754985) (lf 126454441230366)) (node (lf 53328528777233) (lf 126457663258823) (lf 1693419987324829752) (lf 16241279043)) (node (lf 15637881001) (lf 123709085573265) (lf 3244331) (lf 15637881001))) (node (node (lf 79724190736521) (lf 12416622771) (lf 121510733389981) (lf 128652524994576)) (node (lf 14698127515) (lf 102816283967642) (lf 59930564976683) (lf 119858445107246)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 745531) (lf 128657491050586)) (node (lf 4094009387) (lf 6241853525) (lf 3440961) (lf 4094009387)))) (node (node (node (lf 92919001391241) (lf 1360112928808026126) (lf 66526963769417) (lf 3440993)) (node (lf 99516339658901) (lf 101167352135846) (lf 133606435250403) (lf 133051108442136)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 1657386792527921200) (lf 12214829110)) (node (lf 1368103) (lf 15906513101) (lf 3285391) (lf 1015909))) (node (node (lf 10537279629) (lf 97318524526737) (lf 9150593986187708924056) (lf 3441009)) (node (lf 1253401) (lf 136901614297269) (lf 1612345298024710182) (lf 136349911810076)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 112434676543674628493180980) (lf 123158187999296)) (node (lf 3825541159) (lf 53331750412361) (lf 3440927) (lf 16644014200))) (node (node (lf 13892722831) (lf 92487031319405306755432466) (lf 53332555816989) (lf 3383707)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 132506789404841) (lf 136350046027806)) (node (lf 53330676293657) (lf 7047159881) (lf 16712016057) (lf 13825253454)) (node (lf 58827831894059) (lf 123709085524113) (lf 3457327) (lf 58827831894059))) (node (node (lf 114910844559503) (lf 12685090997) (lf 1008927827197329564) (lf 9664692240)) (node (lf 120409073901723) (lf 35738222026781) (lf 130307900137643) (lf 128654538260526)) (node (lf 106113677861009) (lf 120410416455883) (lf 8389566525) (lf 14630748250)) (node (lf 7315234829) (lf 14295916693) (lf 3547567) (lf 7315234829)))) (node (node (node (lf 109962438312073) (lf 96768768688270) (lf 16711885013) (lf 3539297)) (node (lf 1237015) (lf 1515577) (lf 827491) (lf 95667980976156)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 16175177905) (lf 119859250413626)) (node (lf 56628003266567) (lf 1695823) (lf 3449251) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 6107521051) (lf 3539313)) (node (lf 101715094462613) (lf 101717107875993) (lf 127558852821190) (lf 100066161770526)) (node (lf 53328528793625) (lf 1745101) (lf 1117027414004498644) (lf 128655746220096)) (node (lf 11879653543) (lf 62128917192781) (lf 3178789) (lf 11879653543))) (node (node (lf 11745353871) (lf 133603213631667) (lf 68725987057741) (lf 95667175669776)) (node (lf 32437673631771) (lf 3959775259) (lf 9150666052579048063176) (lf 13825064995)) (node (lf 106113677910173) (lf 14564270279) (lf 1024107) (lf 131955220676686)) (node (lf 12550774955) (lf 8855446076609906966672) (lf 3309875) (lf 12550774955))) (node (node (lf 114910844559497) (lf 16443220149) (lf 1843297) (lf 95667712540696)) (node (lf 86322065875085) (lf 35738221912093) (lf 129207784521898) (lf 11677958190)) (node (lf 352291) (lf 129207314800843) (lf 68726792364093) (lf 131956428636256)) (node (lf 15906218155) (lf 14832803989) (lf 3260741) (lf 15906218155))))) (node (node (node (node (lf 1006706695) (lf 15906218125) (lf 14497235142) (lf 3359055)) (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 15101305049) (lf 119856968712216)) (node (lf 103914386137229) (lf 106115557187741) (lf 132507057873069) (lf 123157516910646)) (node (lf 1417385) (lf 5167996941) (lf 1974465) (lf 15436914790))) (node (node (lf 1269903) (lf 35737416622121) (lf 16711885001) (lf 3506535)) (node (lf 30238650327059) (lf 31339772715033) (lf 1908965) (lf 119857237147676)) (node (lf 87971601793174) (lf 12953526449) (lf 134706483716275) (lf 128655343566906)) (node (lf 127005875364007) (lf 114363102478534) (lf 3211529) (lf 136355146301546))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 120960977617050) (lf 3424633)) (node (lf 101715094446217) (lf 106115288604825) (lf 1908841) (lf 123155906297886)) (node (lf 35736342732825) (lf 127007486189767) (lf 1693419988130267224) (lf 13825065027)) (node (lf 11879653513) (lf 123709085573321) (lf 3326245) (lf 11879653513))) (node (node (lf 82208726765350394861289480) (lf 4094074931) (lf 123709890977997) (lf 119856431841296)) (node (lf 102815008792731) (lf 103366643826842) (lf 1925227) (lf 100067235512366)) (node (lf 106113677910161) (lf 15638143177) (lf 942139) (lf 14630559834)) (node (lf 15772016811) (lf 133605361361107) (lf 3522871) (lf 15772016811)))) (node (node (node (lf 2617434119) (lf 1360113478899417126) (lf 1777753) (lf 3244381)) (node (lf 3422773267) (lf 101717107957911) (lf 1013430876934635680) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1080994217999302828) (lf 131953610063926)) (node (lf 1876141) (lf 14832738507) (lf 3187075) (lf 16241279077))) (node (node (lf 1663131) (lf 62126769446953) (lf 136903762026649) (lf 3244397)) (node (lf 12282175639) (lf 66524816023577) (lf 1612345848116297798) (lf 128653330300956)) (node (lf 1318945) (lf 581699) (lf 134156727763122) (lf 12483264570)) (node (lf 126456052383911) (lf 1712209) (lf 3490073) (lf 16107143280))) (node (node (lf 43433863667727) (lf 8855301943827497320616) (lf 53332555817045) (lf 3187075)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 53330676293661) (lf 1646665) (lf 16712114409) (lf 1015875)) (node (lf 15637749897) (lf 132505178595473) (lf 3326251) (lf 15637749897))) (node (node (lf 97316511015053) (lf 12685058227) (lf 123709890928797) (lf 131951059927056)) (node (lf 120409073885339) (lf 1548349) (lf 7181262891) (lf 123156980039726)) (node (lf 123705863938201) (lf 1663051) (lf 13946297028757492023354) (lf 131956025983066)) (node (lf 3020251149) (lf 14564368595) (lf 3473729) (lf 3020251149)))) (node (node (node (lf 110511187435657) (lf 97318524477583) (lf 53332287234073) (lf 3473761)) (node (lf 117108525703317) (lf 101167352135830) (lf 128658297356515) (lf 136349643374616)) (node (lf 1302559) (lf 1581121) (lf 1657386792527724592) (lf 105565599039546)) (node (lf 56628003282983) (lf 15906611405) (lf 3293443) (lf 1876092))) (node (node (lf 11611021453) (lf 132503030849709) (lf 1794139) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 128108608643271) (lf 10469998620)) (node (lf 53328528793629) (lf 1679561) (lf 136905641320661) (lf 12885729344)) (node (lf 2751782921) (lf 62128917192783) (lf 3473695) (lf 2751782921))) (node (node (lf 96217938927759) (lf 102816619602099) (lf 68725718605853) (lf 83572547584016)) (node (lf 7969822190145161576584) (lf 4094124075) (lf 136904835915977) (lf 10604216350)) (node (lf 53330676293649) (lf 5973286921) (lf 16711884985) (lf 15369617486)) (node (lf 10994736881380184383522) (lf 132505178546321) (lf 3506479) (lf 10994736881380184383522))) (node (node (lf 97316510998665) (lf 12416622741) (lf 1008927827197264028) (lf 85772107743256)) (node (lf 14698373275) (lf 68723839311931) (lf 129758144512202) (lf 131953073193006)) (node (lf 8265006124671624773784) (lf 129206509478091) (lf 8389501021) (lf 15369764960)) (node (lf 11879686315) (lf 14832836821) (lf 3178821) (lf 11879686315)))) (node (node (node (lf 1171597) (lf 96768768655502) (lf 14564368537) (lf 3342691)) (node (lf 17044108140563) (lf 31339772813337) (lf 860261) (lf 100066027552796)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 16175145137) (lf 123157785346106)) (node (lf 88859811120682653817520134) (lf 1504246261309063238) (lf 3482023) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 106114751783057) (lf 121510733439179) (lf 3277173)) (node (lf 119307280507029) (lf 136901614297257) (lf 127558852821158) (lf 102265185058846)) (node (lf 35736342749201) (lf 125358554317000) (lf 1117027414004498612) (lf 131954281152576)) (node (lf 12416524455) (lf 62128917192721) (lf 3195173) (lf 12416524455))) (node (node (lf 13892837519) (lf 102266796671155) (lf 53332555702301) (lf 100065222246416)) (node (lf 50029859676187) (lf 103916399648923) (lf 9150666052579048063144) (lf 14630469667)) (node (lf 123705863954589) (lf 15638012103) (lf 1024091) (lf 133054732320846)) (node (lf 129205167038635) (lf 8855446076609906933904) (lf 3359031) (lf 129205167038635))) (node (node (lf 114910844690577) (lf 9002857885867424759956) (lf 1585320401323098192) (lf 100065759117336)) (node (lf 103914386186389) (lf 68723839311917) (lf 1941613) (lf 102266795671606)) (node (lf 417827) (lf 14698537163) (lf 2040049) (lf 133055940280416)) (node (lf 12685025453) (lf 16443416725) (lf 3293509) (lf 12685025453))))) (node (node (node (node (lf 2617319431) (lf 8707709976289488486540) (lf 14497235094) (lf 3440975)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 15101305041) (lf 123155503644696)) (node (lf 121506572181645) (lf 103916399665309) (lf 130307900154029) (lf 12214640694)) (node (lf 1482921) (lf 6241787981) (lf 1843393) (lf 15705350250))) (node (node (lf 1400975) (lf 35737416622097) (lf 14564270233) (lf 3539303)) (node (lf 30238650327047) (lf 66524279136281) (lf 1941733) (lf 123155772080156)) (node (lf 87971601793166) (lf 12953526433) (lf 133605898215603) (lf 131953878499386)) (node (lf 100067236446375) (lf 114363102478478) (lf 3326217) (lf 15704490090))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 120960977551514) (lf 3449251)) (node (lf 119307280490633) (lf 136902151184537) (lf 66528037642343) (lf 10604027934)) (node (lf 53328528777241) (lf 15503794375) (lf 1693419988130267192) (lf 14630469699)) (node (lf 15637815465) (lf 132505178595529) (lf 3309863) (lf 15637815465))) (node (node (lf 82209907429036952849072140) (lf 7852171315) (lf 123709890977949) (lf 123154966773776)) (node (lf 120407194837147) (lf 103366643761306) (lf 7315742795) (lf 102266258800686)) (node (lf 123705863954577) (lf 14564270217) (lf 876635) (lf 15369715802)) (node (lf 15772115115) (lf 16309248211) (lf 3350935) (lf 15772115115)))) (node (node (node (lf 1122313) (lf 1360113478899417102) (lf 66526963769429) (lf 3318163)) (node (lf 29139004497941) (lf 101717107859607) (lf 1859683) (lf 128653061865496)) (node (lf 8117414157133615939732) (lf 864795044787683500) (lf 1974385) (lf 133053121708086)) (node (lf 1876149) (lf 15906480331) (lf 3195139) (lf 16242221170))) (node (node (lf 1663147) (lf 62126769446929) (lf 123709622395033) (lf 3285391)) (node (lf 12282224791) (lf 106115288719541) (lf 1612345848116297766) (lf 131951865233436)) (node (lf 18144022470681) (lf 614467) (lf 133605831098546) (lf 113262583201856)) (node (lf 126456052433063) (lf 53331750412365) (lf 3244315) (lf 136355683172466))) (node (node (lf 10671497359) (lf 8855301943827363070096) (lf 53332555817037) (lf 3219847)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 108807751488355205353373736) (lf 131951999451166)) (node (lf 35736342700049) (lf 7047028807) (lf 16712114393) (lf 119860592590926)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 3359023) (lf 8560118009301034123400))) (node (node (lf 97316511015049) (lf 12148170901) (lf 123709890863261) (lf 133050571571216)) (node (lf 12550660251) (lf 35738222026805) (lf 130307900334283) (lf 15369355310)) (node (lf 106113677893777) (lf 58829979639883) (lf 8389566573) (lf 133055537627226)) (node (lf 7315234859) (lf 14832804051) (lf 3506497) (lf 7315234859)))) (node (node (node (lf 110512261243017) (lf 96218744414351) (lf 66526963769369) (lf 3490145)) (node (lf 116560313385109) (lf 101167352037526) (lf 133056343867619) (lf 10201563160)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1657386792259289136) (lf 12482797626)) (node (lf 56628540153895) (lf 15906480269) (lf 3326211) (lf 128658296356966))) (node (node (lf 11611119757) (lf 106114751783081) (lf 6241869899) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 128108608413863) (lf 10603487262)) (node (lf 18144022437905) (lf 1745097) (lf 136905641320629) (lf 15369502784)) (node (lf 7046832169) (lf 53331750412305) (lf 3490079) (lf 7046832169))) (node (node (lf 113810124972175) (lf 133602945179827) (lf 68725987057749) (lf 85771570872336)) (node (lf 7969822190145161560200) (lf 4094124059) (lf 136904835915945) (lf 12214255651)) (node (lf 88521357631641) (lf 7047028745) (lf 1121530463204868280) (lf 126457662455886)) (node (lf 102816082665643) (lf 8855446076609906966728) (lf 3522863) (lf 102816082665643))) (node (node (lf 114908697043081) (lf 16443187381) (lf 995415378645057692) (lf 86871619387416)) (node (lf 981886983952629915) (lf 68723570860061) (lf 129758144512170) (lf 133052584837166)) (node (lf 8265006124671490523280) (lf 129207314784459) (lf 8389500989) (lf 126458870415456)) (node (lf 12684992683) (lf 16443449557) (lf 3195205) (lf 12684992683)))) (node (node (node (lf 1269901) (lf 96218677297294) (lf 15101272265) (lf 3359079)) (node (lf 30238247673875) (lf 35737953558569) (lf 893029) (lf 102265050841116)) (node (lf 88521357615247) (lf 12953559225) (lf 1085497268139327664) (lf 12483076154)) (node (lf 100617059377319) (lf 1504246261309063182) (lf 3514795) (lf 15436054630))) (node (node (lf 112711552966797) (lf 132504104607919) (lf 121510733439131) (lf 3309941)) (node (lf 88520954929289) (lf 136901614297241) (lf 1044962122311188646) (lf 105563719991326)) (node (lf 53328528793617) (lf 1630279) (lf 1103514964915290292) (lf 133053792796736)) (node (lf 11342766217) (lf 123709085573325) (lf 3227941) (lf 11342766217))) (node (node (lf 13892968591) (lf 133053122248883) (lf 68725987057693) (lf 102264245534736)) (node (lf 50029859659795) (lf 103916399583387) (lf 8855486620552901755048) (lf 16107044899)) (node (lf 88521357598865) (lf 13490512009) (lf 1024059) (lf 136353267253326)) (node (lf 15772000427) (lf 8855446076609772716176) (lf 3424567) (lf 15772000427))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 1585320401323098144) (lf 102264782405656)) (node (lf 103914386186381) (lf 68723839311901) (lf 68727060930667) (lf 105565330604086)) (node (lf 811043) (lf 15772278987) (lf 2040033) (lf 136354475212896)) (node (lf 15906250925) (lf 14564352151) (lf 3342661) (lf 15906250925))))) (node (node (node (node (lf 2617368583) (lf 1433647) (lf 14497136790) (lf 3457359)) (node (lf 1812111379) (lf 1396146124410372118) (lf 15101304993) (lf 10201374744)) (node (lf 121508719730837) (lf 103916399599773) (lf 1080994218402152652) (lf 15369420854)) (node (lf 1876137) (lf 7315628109) (lf 136355549806784) (lf 16107044965))) (node (node (lf 1663119) (lf 62126769446959) (lf 16711884953) (lf 3211625)) (node (lf 100615985504407) (lf 35737953542169) (lf 2007269) (lf 15369207836)) (node (lf 87971601760398) (lf 12953460897) (lf 134156727894226) (lf 133053390143546)) (node (lf 1035927981531660455) (lf 114363102445710) (lf 3457297) (lf 133057014022256))) (node (node (lf 25840603750407) (lf 132503030800529) (lf 120410617757850) (lf 3539321)) (node (lf 119309428007061) (lf 136901614182553) (lf 66527500755017) (lf 15369224222)) (node (lf 35736342732817) (lf 15503843527) (lf 1693419988130136120) (lf 15704342595)) (node (lf 12416524425) (lf 114912858284177) (lf 3162411) (lf 12416524425))) (node (node (lf 82209907429036952849072136) (lf 4094107701) (lf 121510733455517) (lf 126453501706256)) (node (lf 12550643867) (lf 846779546229620890) (lf 7315742763) (lf 105564793733166)) (node (lf 88521223381137) (lf 15638012041) (lf 876603) (lf 126458467762266)) (node (lf 3288703019) (lf 133055538430163) (lf 3375425) (lf 3288703019)))) (node (node (node (lf 9740205152083657170950) (lf 1360113478899384334) (lf 53332287332377) (lf 3375457)) (node (lf 46731190542357) (lf 100617327796375) (lf 106994141370980030466244642) (lf 131951596797976)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 1657386792527921232) (lf 136351656640566)) (node (lf 125356406571176) (lf 14832771277) (lf 3227907) (lf 16644874360))) (node (node (lf 909820593553129612) (lf 106114751783085) (lf 136903761928345) (lf 3375473)) (node (lf 100066162573463) (lf 101717107974297) (lf 1612345848116068390) (lf 133051376877596)) (node (lf 18144022470673) (lf 811075) (lf 2007157) (lf 119859653066816)) (node (lf 1384489) (lf 62127843434573) (lf 3359007) (lf 16241361010))) (node (node (lf 11745239183) (lf 1466419) (lf 68725987057755) (lf 3342715)) (node (lf 7969822190145161576596) (lf 1531963) (lf 132506789404873) (lf 133051511095326)) (node (lf 53328528744465) (lf 4899528713) (lf 16712114361) (lf 123159127523406)) (node (lf 1400875) (lf 132505178579089) (lf 3440943) (lf 1400875))) (node (node (lf 114908697059465) (lf 16443154611) (lf 1008927827197329612) (lf 136349106503696)) (node (lf 14698143899) (lf 35738222026797) (lf 130307900334251) (lf 126455514972206)) (node (lf 123705863938193) (lf 12175328519691929477186) (lf 8389566557) (lf 136354072559706)) (node (lf 7315365933) (lf 16443416787) (lf 3522881) (lf 7315365933)))) (node (node (node (lf 109962438246537) (lf 96768768688294) (lf 15101272277) (lf 3514795)) (node (lf 116560313417877) (lf 100617260679318) (lf 133056612303075) (lf 86871887822876)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 16175177937) (lf 113262180548666)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 3350935) (lf 131956831289446))) (node (node (lf 13758603405) (lf 97318524493969) (lf 6241869851) (lf 3506545)) (node (lf 84122774184073) (lf 136902151184567) (lf 127008828350631) (lf 95668115193886)) (node (lf 35736342749209) (lf 1876169) (lf 134706483601589) (lf 126456722931776)) (node (lf 7046766601) (lf 62127843434513) (lf 3522847) (lf 7046766601))) (node (node (lf 113811198713999) (lf 133603213615283) (lf 53332555767837) (lf 86871082516496)) (node (lf 1269787) (lf 3959840795) (lf 136904835670185) (lf 12885426211)) (node (lf 88521357631633) (lf 14027399367) (lf 1024115) (lf 128656685744206)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 3277107) (lf 129204361732267))) (node (node (lf 114910844559501) (lf 12685058197) (lf 1008927826794610844) (lf 10200834072)) (node (lf 51129237069837) (lf 68723839311925) (lf 129758144315562) (lf 136351119769646)) (node (lf 319523) (lf 14698520779) (lf 8389369917) (lf 128657893703776)) (node (lf 11611234445) (lf 16443482325) (lf 3227973) (lf 11611234445)))) (node (node (node (lf 1400973) (lf 1450033) (lf 16711950553) (lf 3424615)) (node (lf 30238650343447) (lf 35737953558553) (lf 958565) (lf 105563585773596)) (node (lf 720663361889681550) (lf 12953559217) (lf 1990771) (lf 15369453626)) (node (lf 127005338443943) (lf 1504246261309030414) (lf 3547567) (lf 131957099724906))) (node (node (lf 1171471) (lf 132503030849681) (lf 120960977617098) (lf 3252619)) (node (lf 101715094462601) (lf 106115288703129) (lf 127558852591782) (lf 113260301500446)) (node (lf 53330676293663) (lf 12027736542807803314182) (lf 1117027413064843444) (lf 136352327729216)) (node (lf 15637749927) (lf 132505178595533) (lf 3260709) (lf 15637749927))) (node (node (lf 927837191354318991) (lf 133053390700723) (lf 105181121517887267174711324) (lf 105562780467216)) (node (lf 10404369013426366930962) (lf 102816351084699) (lf 9150634525732254580904) (lf 16241279011)) (node (lf 106113677910169) (lf 14564335817) (lf 942187) (lf 13825441870)) (node (lf 12550791339) (lf 14698586323) (lf 3473719) (lf 12550791339))) (node (node (lf 7674566190327676371080) (lf 31339772698647) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 121508719730843) (lf 106115557187765) (lf 110016824868412175078228012) (lf 113261912113206)) (node (lf 368681) (lf 15772377291) (lf 2040001) (lf 15033401440)) (node (lf 12684992653) (lf 14564253847) (lf 3211591) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a3d9c3e50805 0x197a3dac229045a 0x1ed63da8659044e 0xcea3dbc3b30735) (w 0xd5c1d247b986be 0x10410647bb8752 0x1efe328861c8f7b 0x179c2d7c6510b5d)) (q (w 0x173a3e1c1150f83 0x1df23e2c61f0c8a 0x1a2a3e3c775098a 0x19442f347c9882a) (w 0x4543e083188f97 0x1de420a868e8f9b 0xf041d2468f8f52 0x17be2cf85ee8f9f))) (q (q (w 0x1e6e3cd87c90ee9 0x16d418d859d0bd9 0x1f4606b82e28f93 0x17a43e9c6450c85) (w 0x1f5e1af84308fab 0xcea3ecc4910971 0x19442e647db884a 0x190c32286108fbb)) (q (w 0x150a3efc4810c87 0x16bc3074543898a 0x1ca23f1c1190fc3 0x1aea3f2c76f0ad2) (w 0x150a3f3c6c10ad2 0x194430745438fa6 0x1dac2b487248fd3 0x1d9c2b487208fd7)))) (q (q (q (w 0x17ec30685c08fdb 0x17a23f7c3310302 0x166c31047f18c8a 0x1f2e3e585cc8c43) (w 0x13823f9c379087d 0xf9421f47f5837e 0x1fe61c487b88fef 0x194431747fb874e)) (q (w 0xf041e3833a8ffb 0x16de2cf85b68783 0x13fc2fb863f0c55 0x185c2d444ff8662) (w 0x872315c6370b53 0x96414947ff83c2 0x200e3ee862e9003 0xc6a402c25905c1))) (q (q (w 0x11443564807844e 0x18d42d948098ed6 0x159c38c480b8ba2 0x1fec1d4480d8aca) (w 0x4fc09d86648ff7 0x20460568128901f 0x149a409c2a10501 0x20561f0840507ea)) (q (w 0x101a40bc2750a7d 0xcea40cc35706be 0x9c27b481b877e 0x45a40fc219103b) (w 0xbac3e848219016 0x179c2d98317022e 0x17342e885a10b36 0x4e404f81188b43))))) (q (q (q (q (w 0x1f46134825a8b9b 0x208e2cd85d1041d 0x12ea412c1190b66 0x1f0408c48278346) (w 0x2a409148298632 0x20b605481269057 0x17b4417c6170c29 0x181a419c47f1063)) (q (w 0x16642ee46078c6a 0x20d63f0847e8b33 0x20de38c855b0e55 0x20e607380e90e31) (w 0xc6241dc1551055 0xf0c19d48339066 0x20fe1a383a2907b 0x1f6a41ec4631079))) (q (q (w 0x16143a047db8836 0x17462cd85d09083 0x20aa411c8230bd5 0xef419d484382be) (w 0x211632885da877b 0x179a423c7d50a8d 0x212e1428849908a 0xa142cec59d0bc1)) (q (w 0x16642d8484d8b6a 0x14542cf8638909f 0x16d42ce828690a3 0x167e2cf85d48b3b) (w 0x1df22dac1a3052d 0x214e38187310542 0x3b442ac05b0249 0x2166117818e90af)))) (q (q (q (w 0x175a42dc7930df2 0x16462df82510b22 0x16fe42d82350df1 0x63a2ebc5f30661) (w 0x165c2e145f38f26 0x8c10e45978302 0x216e02c81248b87 0xb8242ec4a70a51)) (q (w 0x2186171885f8052 0x494431c02505d1 0x1f74307486581da 0x20c418c4867841e) (w 0x21ae0f0821690d3 0x13da436c05b0e59 0x124427a486f83c2 0x21ce411831890e3))) (q (q (w 0x183c328c6510c05 0x21de30385b290eb 0x9dc1fc8107012d 0x1c8c2b4876890f3) (w 0x1914302480d901a 0x21f61bd843e90f7 0x21fe17982f10d65 0x220634c82fd0df1)) (q (w 0x462257c4c5095d 0x9b404b48838f92 0x221e234810a910b 0x222625084a70a4d) (w 0x125a445c59b0c65 0x1d82446c02b09ee 0x114e352877f08a6 0x223e0fa820109ed)))))) (q (q (q (q (q (w 0x224625283910a15 0x224e19a833907b9 0x22560c181890595 0x144244bc2250635) (w 0x9403e48999006 0x554091489b803e 0x60c0c482c8913b 0x1c040cb8766913f)) (q (w 0x228e1ef833a9143 0x2296134827105c5 0x42dc864b0b11 0x10542a348a78302) (w 0x22ae1b280169153 0x22b610687cb0631 0x16262c585890001 0x1a4a2c5c3ed08ed))) (q (q (w 0x1b9a457c29f0542 0x110a458c6e30542 0xf1419d48b381e2 0x22de1528546916b) (w 0x12c2454c2a51151 0x128424a48b9832e 0x22ee01584f8892b 0xde41d448bd8052)) (q (w 0x9401384f8917f 0x230e150831a9183 0x17aa301c7fd0c05 0x78410c459b8b36) (w 0x166e2cd86328ffb 0xc5c319c8490505 0x7d40fd8218918b 0x23260dc8218918f)))) (q (q (q (w 0xc5a465c8030419 0xa022eec5dd0fe2 0x118441e47f1832e 0x1bcc112866a907b) (w 0x233e1038227119b 0x1cfa466c7b51199 0xd0420348d1854a 0x111a46ac41d11a7)) (q (w 0x13f428948d787ca 0x1916322861e91b3 0xea244cc899041d 0x118c22248db868e) (w 0x237e01183a491bb 0x10fa470c4630675 0xbd434f48e388c6 0x23961f9833a85eb))) (q (q (w 0x239e1c78819080a 0x1012474c3410745 0xe2c22148eb86b2 0xfd41b2833a91db) (w 0x105c20e833a86cb 0x23c60c182cc91df 0x2382479c3ed0675 0x14bc2a248e188c2)) (q (w 0x23de1bf844691eb 0x144a1dec3c30779 0x21442ea43c39196 0x21460dd81a88bab) (w 0x42247cc2790a7d 0x49247dc0350616 0x123429448fd809a 0x240612c829691ff))))) (q (q (q (q (w 0xb92481c25905d1 0x59409249058602 0x12842494907809a 0x11c419c84728927) (w 0x11ce1dd848088e3 0x101231bc6170c6d 0xfdc293490987ca 0x24361f184431217)) (q (w 0x110a487c3790745 0x23ac204491188ca 0x2126424831a91d7 0x23322c8c5910301) (w 0x1fba489c21f0432 0x1f8423e41f183e2 0x23b647684468fdf 0x125248ac2590a59))) (q (q (w 0xd5c25f4917896e 0xac21f491986c2 0x46248ec4431237 0xc5a48fc283109e) (w 0x211c18b492185fa 0x248e1ae8018908f 0x10a621684290675 0x10b6137827905c1)) (q (w 0x131420a87df0a91 0x249600c80848fbf 0x872493c3470811 0xac46f48c99192) (w 0x24a60ae812691bf 0x18dc30a492b80aa 0x18de12c85288c2b 0x24aa496c0e50249)))) (q (q (q (w 0xf94374492b8152 0x1340ae811e925f 0x24c62ad86f8823f 0x1202499c1e51205) (w 0x6e40d449358762 0x17f62fe8330926f 0x4a22edc7e90bb5 0x24c4374493980b6)) (q (w 0x24f62ae86e49277 0x24ec22386f901e6 0x100c1be8348927f 0x24fc276852707ea) (w 0x18642f78920927f 0x178e2f885e29283 0x1ba22f8c0270249 0x185423d49438ab6))) (q (q (w 0x246c486450f8a1e 0x124429383f71276 0xd24201490d927e 0x24fe1d985129237) (w 0xa424a2c40b0809 0x10fc37449478352 0xcec1c9838d1262 0x24ba486c6ed121a)) (q (w 0x2436486892f9262 0x14c42fd860d0c79 0x131425545fb8662 0x252615982908c7b) (w 0x252e26a81a10975 0x253629a82550a51 0x13022fbc5f70661 0x13da3fac4b90fea))))))) (q (q (q (q (q (q (w 0xdd4471494f86d6 0x25460df84dc91c7 0x10fa4a9c02911d9 0x9bc29f495586ea) (w 0xc5a4abc5270a5a 0xa4a4acc2ab0286 0x256e12c80ab056a 0x21d61ce887508fd)) (q (w 0x10d41ce495d8086 0x24344a984f692bf 0x1ba4376833b06ea 0xfcc21f49539262) (w 0x258e079844692c3 0x13dc22382df1279 0x10fc1bc891a927b 0x259e20b891a92cb))) (q (q (w 0x13ca4a0c94108f9 0x25ae27a8969805a 0x1bca4b6c1910521 0xc5a377c6ef0c7a) (w 0x187a4b7c5490faa 0xdfc21f461f90f6 0x24c4374891b07e6 0x24f437c487b92a6)) (q (w 0x1ba4486887b06f2 0x259243dc52b1262 0x1ba443d83f507ee 0x187243dc9531262) (w 0x11843f9461d8fd2 0x24f618182e28fd3 0x25a24a9c3470805 0x21ec4b2c8710922)))) (q (q (q (w 0x10c08b487b921a 0x25c619e839e92d3 0x14e24b9c29f0635 0x129c29e4539894e) (w 0x14ee253853a8a7b 0x14fa40bc4a7102d 0x128c26d453f894e 0x136625184d889b7)) (q (w 0x138226ec4a309b9 0x129428544e18946 0x141e25285068a17 0x137a284c4a50a11) (w 0xc4c46644df8946 0xd962538364919b 0x132a47cc3f711f1 0x127c29844cb8936))) (q (q (w 0xcae195833e893f 0x74a196c32d06dd 0x126c26641d382f2 0x9460bd8250867f) (w 0x123a0cdc1770335 0xc4c489436f82fa 0x13362c98000891f 0x2298c5950001)) (q (w 0x163c000458d8b1a 0x163e2dc81808003 0x6022c9c5bb0301 0x17040c045958b7a) (w 0x16e62fa83308303 0x15aa198c5f90661 0x19242b545bb8c9e 0x169e31a85a68ad7))))) (q (q (q (q (w 0x171a2d5c6170b55 0x192c2b545bd8c96 0x1636326858c8ad7 0x16e22c9c64d0b25) (w 0x18fc00045b98c9a 0x165631f85948003 0xcc22e0c63f0bed 0x183426643318c5a)) (q (w 0x16962f285a4899b 0x14c22e3c5e50b95 0xcbc1b745318bca 0x128424b432f8932) (w 0x125e25388f886df 0x21ea24cc0291119 0xa2c3e845cb925e 0x17d617883168bcb))) (q (q (w 0x17de18c859b0a25 0x242a2ecc4cd0bb1 0xfbc29645f987da 0x21dc08b460d8a52) (w 0x1bc42ac86f88c2f 0xbec2cb45cb8b96 0x1ed4440831885f7 0x18d629f852a8c5b)) (q (w 0x18fe18d87d50a91 0x23fa30bc6170739 0x7e42854649849e 0x13cc326c4f90c97) (w 0x1f5604c84068c9f 0x132e2c986270995 0x20b22c9c3790889 0xde4327462782c2)))) (q (q (q (w 0xc6c2cd85148c9f 0x26004832a911b 0x12e2195c3e70805 0x241cd48f9868a) (w 0x12444ab4009873a 0x23fe05481208737 0x101a485c49109e5 0xf842934913868a)) (q (w 0x101a4bac3f5125f 0x182c22f49778156 0xc240c7445f8b82 0x182e1f2891c8b83) (w 0x25e646b80e908ed 0xc5c4bdc83108f9 0xccc19a897892fb 0x21ee1f2887b06fe))) (q (q (w 0x11124bcc0e911ad 0x7324bfc0f306fe 0x221406849818022 0x13041ad84ba81a3) (w 0x261613c853e9307 0xcf44c3c0990811 0x1bd42ab86f89313 0xb94135825c9317)) (q (w 0x182c4c5498d85d2 0x264641a8114931f 0x1be42ac887b0de1 0xa943ef499388f2) (w 0x263c4c9898a932b 0x39c172493b9276 0x1b9a4c9c1e5131f 0x22044ac462d8c5a)))))) (q (q (q (q (q (w 0x51c31648818d32 0x18b632c86990dce 0x218232cc1db0a15 0x22c406a825910f2) (w 0x3c448348b18532 0x22c449081310d6e 0x220431686790026 0x1a6424185cb0df2)) (q (w 0x13ca316c6e708ca 0xb9232cc4f90cb2 0xcaa33cc30103b6 0x250a195c335068a) (w 0x1a664c586f90c16 0x189437285ef0c59 0xd1424686ef0aba 0xf943d98957067a))) (q (q (w 0xcd437c86f70dda 0x172c20e85810de6 0x1bac4c586991286 0x218220ec6f91276) (w 0x121c20e45cb84b2 0x107649d86eb0d32 0x1072316c36b0889 0x107649d86eb0b0a)) (q (w 0xcea34cc2590521 0x192a372c46908ce 0x192e27984f90726 0x12ea301c6030a25) (w 0xfc4b846eb834a 0x1fe2376c129080e 0x140427946ef87d6 0x108c20c833a8de7)))) (q (q (q (w 0x1fe626988f88def 0x10ae217842b0675 0x10be1f9838f0f71 0xb823dcc2530525) (w 0x452440c25903b6 0xe3c19d48b1813e 0x24ee12c82e291f3 0xb92305c87b0c15)) (q (w 0xe403e487b911e 0x1bc430586e89287 0x262c49886f90ab2 0x1bc612c89468c17) (w 0x107620e857d0c15 0x1fca305c3470971 0x1552498c3f707de 0x9e417149598532))) (q (q (w 0x262e372844492e3 0x11f2379c3730de5 0x65425646438c86 0xe2c47241958992) (w 0x265e07989328993 0x149a4ccc37d0749 0x26761f0899b8a66 0xe8a3e7c3730f9d)) (q (w 0xefc45a499f86e6 0xf161e288e8916b 0x23ca474c26b04b5 0xfac1f348f38716) (w 0x12e41b187f487d7 0x268e1c8833a9343 0x11cc4d2c6150a29 0xc2408449a78776))))) (q (q (q (q (w 0x26ae1a184949353 0x100a4d6c3410f65 0x27c48f49af8682 0xd8c0e284e09363) (w 0x26d624887f49367 0x26de29f81890a15 0x1c024dcc0e10249 0x3bc4ddc6fb0ad2)) (q (w 0x156438849bd81da 0x27062ab8710937f 0xdfc22383e50e1a 0x26f64de89bf0e12) (w 0x1c044e1c55b0e21 0x8624dec9bd138b 0xb924e3c4f70a32 0x1344dc49c983be))) (q (q (w 0x196c34d86b91397 0x4ac0a9814b027e 0x273e2108406939b 0x1c3a4a0c45d1281) (w 0x78417449d18556 0x275624884f893a7 0xba24ebc55d0df5 0xaac4be49d983ca)) (q (w 0x88c2c749db882a 0x37426649dd8442 0x11b4235833a81bb 0x278613582e893bf) (w 0x1c1c0c749e385ca 0x279e11f821893cb 0x25d24f4c1e105c9 0x1741d449eb8922)))) (q (q (q (w 0x23240d5821c93db 0x1ae24f8c1e313df 0x56c09249f3937a 0x112423e49f581c6) (w 0x27e612b82e093ef 0x27ee35c81390e05 0x1fc04181c31245 0xc2c18489e493fb)) (q (w 0x89c262863e93ff 0x18442b685428c7f 0x11ee262847b0a1e 0x143e48584910c99) (w 0x27922a1c19f042d 0x45a2b6c2bf0586 0x109c34240db81b6 0x1a5a326c29f10a6))) (q (q (w 0x8c22048538292 0xdec1d183a9085e 0x17562ea820e9403 0xf161d183c51035) (w 0x74646c81d11195 0x7ec40dc26b0621 0x280e01684449197 0xc6a502c28f05d1)) (q (w 0xfac203484b9096 0x11141f688f887d7 0x281e1ab88f9888e 0x14b4293826f04b5) (w 0xe9c37784069413 0x10141ac83488ddf 0xf942964a0b8812 0x149c137852c941b)))))))) (q (q (q (q (q (q (q (w 0x7a44534a0f87ca 0x283c12d852c9423 0x77c4c64a1387ca 0x212e14f884a942b) (w 0x12e426081bf0349 0x19363268702942f 0x8943bc83cb0cc9 0xbfc12e4a19844e)) (q (w 0x142a50dc2e505d2 0xd1c2604a1d8726 0xb2e1658328943f 0x281e1d48a070749) (w 0xcea510c0ef0249 0xd1c50b4a23868a 0x6640c988a6944b 0x6662de858e8327))) (q (q (w 0x1284251860b0f05 0x229e11389728f07 0xd1c46d86ef124d 0x1f2e3e5820a8ddf) (w 0x101a493c347097d 0xa024b9c36306b6 0x142a513c5e7108a 0x102c2034a298402)) (q (w 0x28b621884049457 0x13e2517c1970ee9 0x195a1c6c4f5071a 0x1982518c0450096) (w 0x28c651886bf0082 0x1c0a519c3b70a29 0xec0424a2f945e 0x1af409e865e946b)))) (q (q (q (w 0xdd446e4a378e62 0x28e61f2852691bb 0x1c5c35f80d90d41 0x1b3406c86ac9477) (w 0x117423e4a3d8e4a 0x290604f8882947f 0xcea521c50309e9 0xecc1ce4a45933a)) (q (w 0x2926113872c948f 0xe3427a8a2905c9 0x1cb402586bc9453 0x13ec30187b69497) (w 0xecc27c84f506d6 0x19b411d873c8c07 0x293e3c6818e949b 0x63a42cc23510b1))) (q (q (w 0x8c10c4a518e3e 0x295607682e494a7 0x75452bca5305c9 0xf9a52cc6c7031e) (w 0x161a52dc43d07da 0x1b1c0c74a5d939e 0x14a4306881694bf 0x298e321854694c3)) (q (w 0x12ea532c4910981 0x9c41704a678922 0x7040dd821694d3 0x75446382e494d7) (w 0x29a61348a6894db 0x29be1da83bb0eb1 0x29c622784510d65 0x1a0a539c0ed0e35))))) (q (q (q (q (w 0x137a53ac76f082a 0x3c417244df92e6 0x29de46e88ee92e7 0xccc19c83e71459) (w 0x1a8c22e8770945b 0x941724a7194e2 0x235a53cc0ed024a 0x78427c4a7b804e)) (q (w 0xccc19a847494fb 0x114e538845294ff 0x862540c0af0809 0xcea541c1df009e) (w 0x2962542c3cd07a2 0x8040fe81830312 0x2a260748444950f 0x140074a8b86fe))) (q (q (w 0xccc1ed400586a6 0xecc23f43d987b2 0x2a36262851087b7 0xcea547c0130199) (w 0x3ac22143d387a6 0x2a4e22786c09523 0x1f621dfc3bf133d 0x96a4cfc36306b2)) (q (w 0x135425d4a958342 0x134454a84ba952f 0x143c0fc81e514be 0x2a66248890b09f2) (w 0x180a54dc4e10dd5 0x180e36186bd044e 0x2a76360855b0da5 0x14dc54c4a9f86fe)))) (q (q (q (w 0xce430683e10a4e 0x29841494a998922 0x138437582551543 0x72414a4aa3830a) (w 0x14a412d81a10976 0x1004551853f14be 0x2a6419d850112ae 0x7e436381e303ca)) (q (w 0x124454f84f91216 0xa5412d4a99868a 0x15f42bf8602953f 0x1afc19e82190d6e) (w 0x1b3427a81fd1182 0x124454c81dd1486 0x157435d4603868e 0x25ac285838d03ca))) (q (q (w 0x1b4c24886030af6 0x133c19d46039532 0xccc2874a998a02 0x183429a8a9909c2) (w 0x285c52f82550a52 0xb40f181dd1216 0x124426081bf0d8e 0x96a0eec6030fb2)) (q (w 0x2a1e0c481a3150e 0x195c51882291131 0x130c460837d0102 0x180c26081910fb2) (w 0x77427a84fb09f2 0x14a454386b70922 0xcd41b083670a7e 0x1f6426081bf09c2)))))) (q (q (q (q (q (w 0x7f40c486cd0c06 0x13d41c6850b0406 0x291235bc49103ba 0x1f6436386b709a6) (w 0x12440ee838d0c06 0x297c29b892e8d6f 0x1b1c35b8a431532 0x180c3ec84c1037e)) (q (w 0x77624881dd09ea 0x1b4a260c3790749 0x1382301c6bb0aba 0xce41eb46b786c2) (w 0xdb43d243d7866a 0x100c1ad891a9133 0x29160128216925f 0x207a543c0ab0529))) (q (q (w 0x291410d481f83c6 0x7760ee86ce948b 0x22c2551c0ed1021 0x171c30048b1825a) (w 0x1b0a552c32d03a6 0x203e407865702a6 0x2a9e120824513c9 0x352554c46311dd)) (q (w 0x12c37f4aab8122 0xbc40a58832955b 0x20ce251895085e3 0x28da2b6c2b50ad9) (w 0x6cc002480f901e 0x6ce2508498800b 0x2a6224cc3130c99 0x22244ab464d894a)))) (q (q (q (w 0x64e0bb819292a3 0x1aca4abc15113b5 0x14a24edc77f0266 0x122a51bc60d0a7e) (w 0xde45034a99950a 0x1d7c1da8670955f 0xacc156818e9563 0x2ad6252896a9567)) (q (w 0x294a55bc1450d3d 0x260c2704ab98052 0x13143d849838976 0x1644dc4abb8f3a) (w 0x2af629284949373 0x1d3a55fc0270431 0x142a560c665076e 0x63a561c4f5071a))) (q (q (w 0x14942234ac58f1e 0x1644084ac786de 0x190e32185489593 0x21821b3c3670031) (w 0x2ac1494acb85fe 0x298612c8a60959b 0x2b3e51b81a10925 0x23ba568c2590d32)) (q (w 0x6e434c4ad388da 0x12845594ad58de2 0x18ae31580669567 0x63a56bc4a1031d) (w 0xfbc29e4ad984a6 0x19b41db875a87df 0x2b76262854495b7 0x295a56fc1e114ad))))) (q (q (q (q (w 0x3ac2224ae1864e 0x2b961bf896295c7 0xba4172830715b1 0x10241ac88e495cf) (w 0xedc46c48e5880a 0x964129853c95d3 0xba401188c68a7b 0xc045614aeb85c2)) (q (w 0x2bbe46087fe95db 0x2bc656181fd09e9 0xa42579c2290cad 0xb41d24af58346) (w 0x68456c4af7804a 0x12b257cc293052a 0x8d42a14afb898a 0x2bfe19e87b295fb))) (q (q (w 0x156c36083e515c9 0x155c36785590d96 0x78457e4b018da6 0x29a45358ad695fb) (w 0x25c64b886369607 0x2c16014802d11ad 0x63a583c8230629 0x1e140c74b098d12)) (q (w 0x2c2e56b8a368f0b 0x63a586c2b70566 0x65c37f4b0f8ea6 0x1143ad4b118eaa) (w 0x158c2af87229627 0x5240a28652962b 0x65c04f868a962f 0x4d409c86649633)))) (q (q (q (w 0x2c7605681269637 0x20923b9c773031d 0x23942214b1f832e 0x1eca590c3e511da) (w 0x1eca1b1c35b06c6 0x24ba591c35706be 0x17e43d984b306f6 0x235c1b1833b0992)) (q (w 0x24be1f2844311da 0x2c961ed804b0fc5 0x1dfa593c2250631 0x2af41744b298aba) (w 0x258c07981e509f2 0x1ddc2ac877e957b 0x1c6c2548abd1657 0x156c3bf4b299652))) (q (q (w 0x2ca65948b2d8ec2 0x15643b0837f0eed 0x2ca6594877f0ab6 0x204c256852f0c91) (w 0x1f4c2cc86450a8a 0x29842a786368c93 0x2cc61138318965f 0x2bc2599c37509ed)) (q (w 0x142a28cc4f50a32 0x12c4124395872a 0x2cde1fa8538966b 0x434084803b08dd) (w 0x89402088829673 0x233c3da873a9677 0x92e0e0824a8f6b 0xa261708289042d))))))) (q (q (q (q (q (q (w 0x233e18081d91009 0x229a59ec2590a55 0x23c2319c29f0c66 0xbdc17d48f18312) (w 0xbee3288a4685ef 0x115622c84550bf9 0x82a59fc37f09f1 0x7942164b4183a6)) (q (w 0x2d0e31b8259146e 0x2baa208c4111269 0x714522493583be 0x2bae41381a31306) (w 0x4220adc15b14f1 0x3ac2c94b458062 0x2d1e02981248b27 0x86227fc38709fd))) (q (q (w 0x113c23f4b4983c6 0x2d3602e82189697 0xdac5234b4f83c6 0x2af61bf8abc96a3) (w 0x2d4e028837b0749 0x2a5a570c32115c1 0xdcc27b4a97833e 0x14045994b558a02)) (q (w 0x28ce1168a329667 0x16225a5c3bb1695 0xd3419f4589814a 0x162219fc4ad0962) (w 0xcbc19f434d8146 0x127e31d849e867f 0x13e44608029140d 0x18ee0eb84f68b13)))) (q (q (q (w 0x7f60f981fd09ed 0x29121e7c3cf07a5 0x9c0fe43d38346 0x15642ad876896af) (w 0x2d6e2ad872e96b3 0x155c3b64b5d8e82 0x9462ec825096bf 0x1766182830713c9)) (q (w 0x1202461c2251185 0x77c4c747e38fc6 0x2d8619e84be931f 0xb8c17481f50621) (w 0x42d680de96c7 0x464405821081bf 0x82410d841c8b5b 0x82610f803f0322))) (q (q (w 0x22e0bd808b04a1 0x13da0bdc05d1191 0x156c5af42518a0a 0x15642ab87a08a0b) (w 0x2d7e17e86a09017 0x29bc33083b30cd5 0x1dc42b087ae94df 0x135425f45058a0a)) (q (w 0xb94100881a96cb 0x2da61fb853c96cf 0x120422783b50e99 0x2ab435c4b6b88fa) (w 0x22bc4e8867a955b 0x22bc468867e93a3 0x23460258118915f 0x22b25b6c8890f19))))) (q (q (q (q (w 0x24fa5b7c225008a 0x18541ed493f844e 0x26941ed4b71927e 0x113c3314b738766) (w 0x2a4c3694b758ce2 0x1ab417e87aa9527 0xf6c418880696ef 0x257e304895e96f3)) (q (w 0x115e22d84570bf9 0xa5222dc55d0ee1 0x83c18d81910532 0x15dc2b7884696f7) (w 0x2df61d589908adf 0x1f25bfc039021d 0x201c5bb4b818022 0x11743574b83862e))) (q (q (w 0x2e1e137818e970b 0x1c925c4c2eb0409 0x42a5c5c7ab0aba 0x24c0854b8d8076) (w 0x116e2b4845a971f 0x11fa3e2c7c50421 0x954566495f92be 0x20bc4fb4b91855e)) (q (w 0x2e4e018807e93ef 0x2e56447850b09ed 0x2e5e0a581530ca9 0x2e663d585590f3d) (w 0x2e6e3b885650f49 0x95c1714b5996b2 0x1eac2ad876a973b 0x2e8604980d4973f)))) (q (q (q (w 0x6a208fc0e1023d 0x113c3b44ba3837a 0xe441024ba58f4a 0x2ea626b833a974f) (w 0x1a7a5d5c24f050d 0x7cc0c74bad8266 0x29442b38784975f 0x2ec62af87a48f0b)) (q (w 0x1146228883501b5 0x20d6099813d0ca9 0x2ece3d185650edd 0x83c08b8af30d99) (w 0x1c8a579c59f0b6e 0x15643954bb58aba 0x276c3694bb78ace 0x1b2c2ac86d293b7))) (q (q (w 0x2ac0688acc9773 0x20d4429865681a3 0x1c5c02586ba906b 0x1d64114866090a7) (w 0x20de22d88369777 0x17ca5dec4a5031d 0x1eba5dfca510aba 0x2f0e2b18bc18aba)) (q (w 0x2f0c39585570e4d 0x2f1e2ad8662978b 0x19c25e4c55b0ecd 0x13ec1e14bc7978e) (w 0x4bc35243c3839e 0x197406c86549797 0x1d7a51eca3d0452 0x15a43934bcd8aba)))))) (q (q (q (q (q (w 0x4e433f4bcf8ac2 0x158c3b64bd1827e 0x19d25e7cbcf0e32 0x2c225e9c13f02a2) (w 0x4f409c86530482 0x4e409986729613 0x19d40a2869697ab 0x1e240c74bd797aa)) (q (w 0x1a0420a875c97b3 0x2f7620a872897b7 0xed433784150ca5 0x2f7e23e847f17b6) (w 0x2c5c339814f0ca9 0x27540fc890a962f 0x1a5420a87b097c3 0x2f765ee867c97c7))) (q (q (w 0x2f96350845d0ebd 0x120423e844f1561 0x2f7c2278be29563 0xecc3474ab19562) (w 0x11e423e847f17b6 0x4f40a786748d1f 0x195c09c865297cf 0x155c5274be797ce)) (q (w 0x5b4120832897d3 0x2fb61848a4e97d7 0x1f8a5dacbb71769 0x2d0a3f1ca3114de) (w 0xc044404b438922 0x202c5d887ae97df 0x111c292864a9017 0x2ed43d24bb1888a)))) (q (q (q (w 0xa3c5064bb7976e 0x12444c1839b102a 0x1a3a40ac3e51112 0x35c22481150fc2) (w 0xdfc5d88bf1887e 0x20544a38a0b0132 0x4e42c1857f07ca 0x111a5f9c2070162)) (q (w 0xfcc23b4bf197e2 0x11e420587e302da 0xd943f187d700fe 0x8420583f5123a) (w 0x2fc43d98377004e 0x14b42958099096e 0xf9423c82930522 0x4540258a3a86cb))) (q (q (w 0x186437285b70232 0xa3c25f868f068a 0x2474590892f0892 0xf944448bf10056) (w 0x12dc4ba89508d1f 0x26414a89090812 0x15fc1f283650d1e 0xcd41fa891a86cb)) (q (w 0x124c51c89510d1f 0x15fc1f2836586ca 0x2c409c858317e6 0x1a3e34788168faf) (w 0x1a3c295828b1415 0xfdc48e468f87ca 0x20543474975902e 0x2584218468f856e))))) (q (q (q (q (w 0x102420283450056 0x14ac249828b1642 0x222434789750a4e 0x1f5c15b858307ca) (w 0x2b0a15bc0b108f2 0x10c60c18491160a 0x264347c37f17e1 0xf942bf84311416)) (q (w 0x10c42bf83648863 0xadc159858307ca 0x237a15bc1390162 0x6a414a809916fa) (w 0x24c440b436581ae 0xa2c47388de8863 0x11241b284310a56 0x1fcc46b857f102a))) (q (q (w 0xf94444858306f2 0xd1c500895286cb 0x25442fc887c8863 0x15fc21887d78926) (w 0x20561f2888906ca 0x237c40bc89109ed 0x21f61bc88d7160a 0x60c2bf84310fae)) (q (w 0x160c1f28889102a 0xade09c8207056e 0x2dd43b88a7516d5 0x2eea218cbdf1562) (w 0xfd420147d7873e 0x29bc3eb820e902b 0xadc41b47d79462 0x24c61858bea856f)))) (q (q (q (w 0xa544b0c4b70811 0x1f4448881c92eb 0x18d240ec031010a 0x26641d488930802) (w 0x2b3c4a4463586fa 0xab45864893830a 0x1f431a8a6e9293 0x7401184531322)) (q (w 0xc8418180d701e6 0x21844998185037a 0x15fc5a1894715aa 0x252434c82930132) (w 0x96423c858317de 0x28dc4678ad68c6b 0x233e12c8acb0afe 0x233c159857f15a1))) (q (q (w 0xadc12c86351596 0x17ca15bc139040e 0xc2c2e04a0197d2 0x110607484408b83) (w 0x28ee3ad83b50cd9 0x2ac63d585570f4d 0x11f424083b317c9 0x12c5e68852959f)) (q (w 0x155c3af4853841e 0xdec41f4ad58eb6 0x26843fa86b70656 0x12a41a387830c16) (w 0x1ade15b8bc48657 0x2b2a3fac5570f59 0x76417249a184a6 0x45422987ee9597))))))))) (q (q (q (q (q (q (q (q (w 0x24c433c80d701e6 0x1fbe04c847915ae 0xa3c43081e515d9 0x1fbe4d087ef1306) (w 0x2182576c5570be5 0x260c1478a010602 0x1f8c3f7836f1342 0xa2c43047ef8132)) (q (w 0x28a23f7c7ef063a 0x25d2586c67915ae 0xac27c891707d6 0x94c0f28b0d01e6) (w 0x12e21f5c293052a 0x241419e8af90946 0x84406b87d7039e 0x183c2cf8af30ca2))) (q (q (w 0x28c453784810c32 0x141a25cc2950322 0x241410280f3145a 0xc0412081d90066) (w 0xfac1b784b91402 0xfae23c829304a6 0x16dc08b80d71595 0x2ac41d984810c32)) (q (w 0xc745008ad50096 0x15fc3f783eb055a 0x4e415b86b70b06 0x8c58643eb8162) (w 0x26841be81e511b6 0x15fc1f5832b06de 0xfae2c186b7056e 0x12e633c81db1175)))) (q (q (q (w 0x28020d4c1a90529 0x12e4405467984a6 0x12544a386790973 0xab425c8a008cf3) (w 0x81c1f584950cf2 0xca21f5c6b7056e 0x2b520b6c30302da 0x18642db81190096)) (q (w 0x9140b68ab1159e 0x205c41f44b98fc6 0x287c1b7837d03ca 0x68457c80990972) (w 0x12e615981870306 0x12e42828abd1015 0x4e435b83eb0b06 0x79456143eb856e))) (q (q (w 0x19e61a384068973 0x2c42bf87f517c5 0xade1f58415056e 0x1d321f5c1e509f1) (w 0x1fea35bc7170ad2 0xadc30147d7868e 0x1b4a15bc2b71602 0x124c53047ef8aae)) (q (w 0x68454348bb9102 0x19f42ae869492eb 0xca2516c2b71403 0x63a543c1690b82) (w 0x20da565c4a51722 0x25ac5658be106fe 0x157432e4acb8922 0x2b2c5db4acf8ce2))))) (q (q (q (q (w 0xc3c1944acb945a 0x28b44ba8aca95ab 0x2b5c5de896a92eb 0x25d64ba8bc49597) (w 0x45c0c88a3d10a5 0x2642cf85b7052a 0x1f8e24087e30c32 0x25e20d4c0ab0351)) (q (w 0x25e641b885386fe 0x20d45188a6f0fc5 0x20d41b288368fc7 0x160c10389790fc6) (w 0x60c43e883686cb 0x25e42c187e306ca 0xf840de80d086cb 0x6a40558405052a))) (q (q (w 0x81c4bc83650816 0x3465e28975145a 0x6f64a382551595 0x44122889b1039) (w 0x160c4988171037a 0x91456a41bd840e 0x6f40d481850306 0x28b40b88975040e)) (q (w 0x180c5db8bc501a2 0x34415a8a0081a3 0x8a44d340d1856e 0xadc2bf8692837b) (w 0x1ec44ad87f486cb 0xd9606883650afe 0x172c349c5570d21 0x1f8e15b80d10606)))) (q (q (q (w 0x1fd65a18893119d 0x1504068881d84b2 0xadc34a869306ca 0x1bc431a889290fb) (w 0x81c43e869304b2 0x1a541b2854101a2 0x233c0684635856e 0x1a5434986350566)) (q (w 0x1f8c5ea42b3856e 0xace15b86950566 0xade0ec80e71209 0x18d60d081c50975) (w 0x2c343f1c0f30a09 0x150440e89a103ca 0x202c06883650b06 0x3441b28541103a))) (q (q (w 0x61c0558af886cb 0xad406883650306 0x208410643658566 0x2086353818e903b) (w 0x21f618181690651 0xacc1b282b50351 0x60c25c41a9840e 0x256c24a880b0352)) (q (w 0xacc06883650b06 0xace04480de8353 0x3460d48b0101a1 0x1eaa0d4c56914e9) (w 0x48a0dec671037a 0x3440ac80ad01c2 0x63c0158be0856b 0x25ac46084a51022)))))) (q (q (q (q (q (w 0xa4c14a82550342 0xd960688491015a 0x1c841dd845d08f5 0x197434e87250e52) (w 0x2aec0de44b98aba 0x16c4cc41bd8f56 0x15fc25c81bc9127 0x160c1b282b5162e)) (q (w 0x2b448481a8837b 0x3440de840b17ba 0x6a65e28bb70afe 0x2c720dec04d1441) (w 0x6a40688163009a 0x48c01181268353 0x6a40af80a7056b 0x222459041a981a2))) (q (q (w 0x6a21b2c3e501de 0x2b415a41a9864a 0x6a60d480d1056b 0xd9a192cb130cd9) (w 0x80c1ca43678396 0xe5610387b48407 0x272a25cc4a3125d 0x94c4b847b582ae)) (q (w 0x233e5848bd09113 0x2cea27fc49d09fd 0x614568492f8276 0x25ae248852692b7) (w 0x24b24b8c15f1059 0x52c4a0497582b2 0x114609984509283 0xb924bcc0ed0245)))) (q (q (q (w 0xc8640880250642 0x344190811d1545 0x2b40d489790352 0x2a343b540d181a2) (w 0x6a60fc818e823b 0x19f20fcc4c5134d 0xda2190c65d029e 0x3ac49e4979867a)) (q (w 0x19c42ac8668927b 0x19742b486629397 0x1dec2ab877e9443 0x10409780da945b) (w 0x19c43b886b301b7 0x36c3574a3d8da6 0x36e367866d0eda 0x2a3618082ff149d))) (q (q (w 0x2b0a565c3090651 0x6744354ad18402 0x2b560d1898290d7 0x2b0e18081e11585) (w 0x20d43328bcb0d85 0x2bce2ab87aa906b 0x1a9257cc5570f61 0x268451b4b09825a)) (q (w 0x1d824d0c2590926 0xcf43ea4b0d8ab6 0x29442ae85be9627 0x238c477891a8b7f) (w 0x35c5904b1d87ca 0x6fc1954b3b8132 0x1c6a195c60b143e 0x287e3bf860b8aba))))) (q (q (q (q (w 0x1be637c80d10efd 0xf9448e85f912a1 0x47608e876e96d7 0x1ca439281f90e41) (w 0x1c6c2b3877683f3 0x16140688a2c96fb 0x2ca43ba4a2d883a 0x24340688b2c9777)) (q (w 0xac27b850b0666 0x2fbc0f28abd1266 0x28b42c285831342 0x1fd651682590fea) (w 0x1fd420e80d10c15 0xca2068c5850df2 0x77c570460b848a 0x78457883288df3))) (q (q (w 0x2b7c40547f59586 0x2c2a486c323063a 0x67443082ff0602 0x25224d0c2590d32) (w 0x9644d0831d1176 0x1be43fa880a9177 0x34445d84950b06 0x1be445d890c8df3)) (q (w 0x94c42c46f981a2 0x1fd60d1829107a6 0xc7455981d50511 0x2bac25087f50646) (w 0xa2606885830df2 0xc840fc46f9978a 0x16fa0fcc65d17ba 0x8d4117820704aa)))) (q (q (q (w 0xeac4cc8a6e8643 0x2f8c55d89a68b7f 0x7e42ae87ab0ce2 0xdf440b899883f3) (w 0x1a3e1f2868e8feb 0xc845668be703f1 0xc9c11d86f9056a 0xa240688583043e)) (q (w 0xdfc5298bb083f3 0xa245db883703c6 0x160c06881f90df2 0x2d3c34786d2856b) (w 0xc865db88370aba 0xc845a7868f0d75 0x2b340568bb7106e 0x160c15a82930132))) (q (q (w 0xca409580d10512 0x29ea0fcc6f903f2 0xad6582821914a6 0xc86341855b0d29) (w 0x1be415a8289106d 0x7e606881f9063e 0xc9e3d8855d0e51 0x287a347c04f1691)) (q (w 0x7e6144858503f2 0x128442c82551789 0x68c1488aeb07a6 0xa24068858303f2) (w 0x34415a883683f3 0x1be40fc83230512 0x7e6155863e81a3 0xa265e88bd30d79))))))) (q (q (q (q (q (q (w 0x19f2191c14f0cbd 0x28da31fc71302a2 0x96449984931112 0x156c2ae87188df3) (w 0x22ee0298928902f 0x243623c80d10b0d 0x22b24a4c1671689 0xb8c4d0c1cf05d6)) (q (w 0x1f2c18c49a785d2 0x1c4c2b4872e8f97 0x26660288998945b 0x1af2191c3230cfd) (w 0x78c59f4ab3975a 0x2b8610f8a529587 0x1a5a575c1670211 0x2ace559814b027e))) (q (q (w 0x22ae06788ab0195 0x1ec2585c13f1459 0x279a59fc76f0ab6 0x146410c4b45809e) (w 0x85a5a4c1e31182 0x20da5a7c239033a 0xd225d6c5050df2 0x25fc5e24bbd86ba)) (q (w 0x2b944054bcb9016 0xfaa5eacbad178a 0x2f145e58bd50876 0x10ee24a8bad1016) (w 0x23dc21d86f9176d 0x10ec5d683e5175a 0x1d0422e869e8877 0x125445e843a91ef)))) (q (q (q (w 0x10b451b4bad9016 0x10ec12c86370052 0x2dac4068493175a 0x1bc2216cbad0926) (w 0x223c188818514d2 0xac01480e710c2 0x2eb4216883704b2 0x271a406c0d10876)) (q (w 0x271e01580230052 0x10b4486843b101a 0x246c28b84c0901b 0x10fc23b833507e6) (w 0x3a427b850107ca 0x11e401580230052 0x2eb4216890d0876 0x544329442d901a))) (q (q (w 0x39c559443b82a6 0x1f9e58587e68a2f 0x11ba406c3cb1331 0x52432f490d8bf2) (w 0x279a534cb970d3e 0xf2c5a9405780ae 0x279e07789388797 0xe9a585c1df05d1)) (q (w 0x3cc2224b53804e 0x237c2224b6b86ee 0x89c4114b9786f6 0x17c42224bad900e) (w 0x144611385108be3 0x2a8c12c80ed10c5 0x2544479864a90c7 0x51c32948f38bf2))))) (q (q (q (q (w 0x50c0a686549547 0x2a8e55186729797 0x27ba511ca230f65 0xd5c2014bd583be) (w 0x2f7e116865c97bb 0x13da5f0c8c10249 0x12942794be58406 0x9cc04b4be98942)) (q (w 0x2a8a04bc0cd01a6 0x22bc37e4aa39796 0x1cdc58f86fc915f 0x1d0258fc6bd1496) (w 0x4c432a4bcb8aba 0x10c33846558276 0x1a1458d86c297d7 0x4fc39c4b1b97ce))) (q (q (w 0x4fc3974be78eee 0x2f9c3654bef8d82 0x1b0409886a297cf 0x19fc09686bc97e3) (w 0x4dc339412d8d3e 0x2f7e0ab8bde97e7 0x12441c985f908e9 0x128455a4bf592ca)) (q (w 0xccc19a846e956b 0x1a140a6866497ef 0x2fbc3b0443b8876 0x12441c9890c97f3) (w 0x128451b490d92ca 0x27c5924965831a 0x4c45f94b258272 0x1afc09d866097e7)))) (q (q (q (w 0x128c37546618e5a 0x1b0a5fdc4a1030e 0x2acc39886a50262 0x2ff642681149567) (w 0xc8e21d83230e61 0x2ffe2488345142d 0x2aae12d87d11555 0x2fcc33a81430d2d)) (q (w 0x2d7c3af412d825a 0x259e1f6896696bf 0x20725f9c1e509ed 0x2fcc41b4c01839e) (w 0x259c23a83930716 0x29fc2388b5917ea 0x1acc098874088eb 0x199c0cb865a92cf))) (q (q (w 0x25761da895c8ccf 0x29e253fc0e31075 0x2d920acc30302b2 0x25ec4534b65833e) (w 0x2dce1138b7292f7 0x21f24aec13d12b9 0x3fc5854bf58586 0x246a601c2590b96)) (q (w 0x216a1f9c3ed07e6 0xbac52b485b81c6 0x35252bc317043e 0x300c2928a81002a) (w 0x28a41748ad71606 0x3fc1828107060e 0xcec243885b131e 0x11b42c08ab511de)))))) (q (q (q (q (q (w 0x2d640f0847508d6 0xe4c1c5886e81ff 0x263e1f9846e90b7 0x3fc5fb890d10b6) (w 0x23ca55ac83716b2 0x2fee2488bfb17fe 0x1b4a324c2a10c91 0x83c175804b02b6)) (q (w 0x19242f485cf062a 0x2aec11381970542 0x1d043ce87110f62 0x10742ad8b9f0ebe) (w 0x2ad42c08bfb106e 0x56e2c2847516b2 0x56c5a180e70df1 0x56e41b8b5908ea))) (q (q (w 0x11bc1c9838b17e5 0x2fdc41b86f987e6 0x2d640ad8ab5921a 0x2d0e518820c82b7) (w 0x1be64868bf70df1 0x1c2a0adc57d02b5 0x2de23cbc797032e 0x20da5f9c151053e)) (q (w 0x56c55a4bfb83ca 0x15d408e415b96b2 0x19242f48631062a 0x1d9c0cb8227098a) (w 0x16045ff86e90ed6 0x2d6423a89df01fe 0x1dc422d87190eca 0x1dbc380872f0542)))) (q (q (q (w 0x1c645ac86f902b6 0x12b207fc15b08b6 0x73c0cb804b0f8a 0xe2c42d84f70dd2) (w 0x1314246846f0726 0x23cc360876707e6 0x5645fb890d0ed6 0x1dbc07f85850b06)) (q (w 0x1d343b28b5908ea 0x56c380845b0e32 0x21ca08ec57d01ff 0x2fbc0258b710aea) (w 0x2fcc3418a7f0d82 0x1daa18ac72f044e 0x1ba40cb83150af6 0x263c38c844910b6))) (q (q (w 0x2fdc48687610ece 0x1d345ac8475023a 0x56c380845b0ee2 0x15fc07f411d81fe) (w 0x20e449940ff823a 0x116c07f84750e32 0x42207fc15b16b2 0x2134468411d8172)) (q (w 0x1cbc2b2873882b7 0xfce0548a0a862b 0x116e34b81470cad 0xc6a237c0a91251) (w 0x1f7c346447594ae 0x4fc35c46318f2a 0x1f0459846978e06 0x116e32a845a8dd3))))) (q (q (q (q (w 0x46237cc2190839 0xdc441f47198086 0x20e6589839e8f8b 0x42a426c57b0f4d) (w 0x15f43bd485b8062 0x103c20985fc91e7 0x24a60ab892c921b 0xe7a418c8310901)) (q (w 0x16043d3498f96c2 0x1f063e0811694af 0x18bc23f83870a25 0xe7a1dcc3b90c1e) (w 0x113423f4ab58096 0xeec0334b13875a 0x2fbe1c483d496c3 0x2b9a5ffc02d11b5))) (q (q (w 0x2ac3864c0381d6 0x301e2bd87ac980b 0x22400581b11421 0x46408b820f041a) (w 0x6c613385b70b3e 0x14c23b6c4450ed9 0x45c10780890016 0x12c2d787dd11a2)) (q (w 0x134415c89809423 0x20c444b49818342 0x15e62bc87ae9063 0x17bc18d81b10631) (w 0x2cc04381148363 0x167c5bd40878136 0x47c3364b7b8bde 0x1a440a586af02a6)))) (q (q (q (w 0x2a409f86cf02a2 0x4fc0a886cf0d22 0x30260548690823f 0x302e3da866d029e) (w 0x302c35781451811 0x24c41228a4e9813 0x2dc05c809100fa 0x39c0748bce9817)) (q (w 0xb0c15f8a4e981b 0x303660686ae981f 0x2e02608c0310d5d 0xc2c1848a4f048a) (w 0x1abc6088c0b0212 0x42c21780d49817 0x2f065e087269823 0x26a2609cc0f02da))) (q (q (w 0x1ac1228a4f0122 0x474498406b9826 0x302c03580390616 0x1a4433686af181a) (w 0x1b3c09c813d0266 0x47c39e812b1812 0x47640c833a80d7 0xfe40618085071e)) (q (w 0xc2c498810f0212 0x26a63c682410072 0x293c1228bf51789 0x2fb2604c9a90122) (w 0x302406581090022 0x293a5f6c9a9181e 0x244081860b8c16 0x2b2c5274c09981e)))))))) (q (q (q (q (q (q (q (w 0x3024065801100e6 0x1abc4d48c0f17da 0x1b3c09e81330cda 0x47c39e812b0246) (w 0x1cc06549a980d6 0x3e607e80f90652 0xc2408886e50a09 0x32c0088013149e)) (q (w 0x182a07ecc0f0f1a 0x3e407e80fb0122 0x8c03e40f9981e 0x10bc04240fd8186) (w 0x324202460b819a 0x3f40888a5b0c16 0x90401c830b1262 0x19b4357878d01f2))) (q (q (w 0x1cf4095813d0266 0x3e64d4806b023e 0x3f607180e5179d 0x1abc0a4804d0cd9) (w 0x3e4367812701fa 0x3e6035812b1352 0x1b3c336804d024d 0x3e43488139029e)) (q (w 0x442035c12b00d6 0x16143bd407780ee 0x3b44ec40f980d6 0x1abc2328504823f) (w 0x1ac3bd81471353 0x276633680f90e7a 0x1ac3bd804d0c4d 0x4c44d4462793b2)))) (q (q (q (w 0x1ac3bd86270d9e 0x122a313c0f90e7a 0x189c09589a98842 0x14124ecc06b0ef6) (w 0x141c2ae872712fe 0xc45c745078f5e 0x241c36781310d5e 0x15643d04a5b8256)) (q (w 0x6cc01484f91597 0x1cf42838a5b0056 0x2a141e687af01f2 0x1e34313858113b2) (w 0x4420d9c06b0ef6 0x80e28582030402 0x212283cab90839 0x1b3a313c10b018a))) (q (q (w 0x51c357813b1076 0x3e439e81b30cda 0x51c36786af01fa 0x1cf40d9866d0276) (w 0x1344fa40fd81f2 0x19b409b86cf178a 0x1a440a186af029a 0x1dec07c873d01fa)) (q (w 0x384085406b80d6 0x78446440f98062 0x35c21c876c81fb 0x1e8427b81cf103a) (w 0x13ec1b5806b09ca 0x10e416c85ba8367 0x2844106811709d6 0x18e4317859f0b6e))))) (q (q (q (q (w 0x1b7c3a481b30a26 0x2cc20d9c39d00d6 0x15ac2eb44e585fa 0xd7c1ac890e89d7) (w 0xd7e11487bc86b3 0x8722b5c0f10889 0xa3c56c821716ae 0x23240c7476d83be)) (q (w 0x13da3d0c1df14da 0x7fc04247bd96ce 0x2744457483b83f6 0xe7443b8968915f) (w 0x2766224847e92d3 0x27d604f81371095 0x11d252dcbc90f39 0x71426d447583c2))) (q (q (w 0x2d5e116851289b7 0x11f2236c46d1719 0xdb44ae4b67889e 0x1f263e4811692bb) (w 0xd7a5c6c30305c9 0x222c2e8851309ce 0x263a273c2290b66 0x150c10e81c5007e)) (q (w 0x6ac10b498f833e 0x2f2611389f4971f 0x6dc1aa83e903e1 0x1754289847f00ca) (w 0xeec1dc8b6108e6 0x18bc2e9882f0b52 0x6de114820f0fba 0x16420f8c3bb08fd)))) (q (q (q (w 0xecc24043b984c6 0x2d8641781f08b23 0x164a0dac1b50995 0x169422b44cb8dca) (w 0xc1c182818e88af 0x169631e87368b27 0x9724b4c04312d1 0x9c41494bcf87ca)) (q (w 0x6743c48ad917b2 0x45c01f88c697db 0xa6449085e70b5e 0x3b436681310526) (w 0x1cec3d580d705b6 0x2fb418386ad0602 0x30244818ab09813 0x27245f6cbed03ea))) (q (q (w 0x2fb44028ab09813 0x2b6442f4ab183aa 0x2fb40ce87891562 0x2ac614a885f9812) (w 0x85c53581fb17b1 0x77c42f8ad984e2 0x8c4e44ab19562 0x217c0ef8ab1043a)) (q (w 0x3462bf80d090bf 0x2912558c0ed1615 0x217c1468b0b8382 0x13c1264bd997b2) (w 0x2fb60ef8a45043a 0xa345ec82ad030a 0x1f0c18b42ad90be 0x75456c82e097b3)))))) (q (q (q (q (q (w 0x217c146828b055a 0x4c43e642ad8522 0x63c10f82ff0e76 0xbac3c488c714a6) (w 0x8c35680d70d9a 0xba4156819d01ce 0xab642f80991562 0x1cec366813b1051)) (q (w 0x87c42c80590cd6 0x87410b803f009e 0xbac1568253051e 0xab642f80990f12) (w 0xb84172828f0b85 0xab60ef885f055a 0x1c4a2e1cbf10e5d 0x1cc2356c7290542))) (q (q (w 0x89c105478997a2 0x150e11c85428417 0x13e22cdc59b127d 0x22b23e6c37d03c6) (w 0xc6242fc81d05aa 0xb4c16c87c18f82 0xb4e113804b10be 0x2cc216cc3790b11)) (q (w 0x59c54745898b36 0x217e1bc87ba8b37 0x89c1ed81b10c31 0xa7c52048c78096) (w 0x6c430481b29483 0x1e2c3a486df0096 0x212440941b380d6 0x20bc23f48498542)))) (q (q (q (w 0xb8406b8c00951f 0x22d402f4ab1934e 0x1ba408b4ad9879e 0x269c55880d705d6) (w 0x115c00246e9844e 0x19c23f8481069e 0x169c417820f073e 0x17ac2f687dd0ca2)) (q (w 0x2a92002c3b50bce 0xe74032838103d6 0xe060f28a54869f 0x1da22bc3b30fbd) (w 0x12c1d0407780f6 0xebc300832c80f7 0xa121d7ca1100f6 0x208c44b47df853e))) (q (q (w 0x2ad2508c2250082 0xc6c2f38651075e 0x78420e43af844e 0x1ee615787b894ab) (w 0x162e222858b088d 0x96424a8aef1015 0xce42854aa5851e 0xffc2aa84f70a7a)) (q (w 0x2a5c5b284d506de 0x9640c18b4f154a 0x2a9601381df0516 0x272452281fb17d9) (w 0x8c552857b051e 0x8cc0c74a4581a2 0x94c5a78217154b 0x2bbe1ca8b429563))))) (q (q (q (q (w 0x1a1436181370f11 0x1a4c34a42898512 0x1e26055812c8d27 0x1afc3968b5f1051) (w 0x1cec5bb83189687 0x1d7c272872c96bf 0x1d025b2c7590d42 0x1d625bbc7ab044e)) (q (w 0x2dcc35e4a499492 0x2a4c36686bf0d86 0x155c06d4b738d86 0xe8430485b7147a) (w 0x20ec1ca8a311686 0x223c00c817306d6 0x12ec19e836f0156 0x206c0c1891b097e))) (q (q (w 0x66147809904b2 0x16dc18c88d10d79 0x2a4c36140db8bde 0x234443b807a8743) (w 0x21de2ad874c9077 0x253c41d4a3d8ebe 0x100c4a5833d06de 0x142c54e8a3d1236)) (q (w 0xb6c00c830715ce 0x129c056857f0132 0x15f41ea854b0a9a 0x14f419c891d066a) (w 0x9645b4825307de 0x2b045af40198af6 0xdbc55a83950b7e 0x5cc25d833d13fa)))) (q (q (q (w 0x179c055891b0806 0x4542d985af0c0e 0x39c54e8a3d0132 0xb6e06b8023003a) (w 0x247416d801905c9 0xcd419c83d516d2 0x152c12983ef0a7a 0x2b42bf857d0a9a)) (q (w 0x6612c828f0af6 0xdbc0c7894b1235 0x129c00c81e503b2 0xfbc29e83350a9a) (w 0x216a00cc25904a6 0x4ac559880f01ce 0x77c522821c85b7 0x111428243d5851e))) (q (q (w 0x128c5d48ae687df 0x258c23383fd0aaa 0x9c1f7850508d2 0x5cc49244678046) (w 0x162c199838f0156 0x206c0c183ef08e2 0x96400c84671196 0x15fc20e857d0516)) (q (w 0xf5402f801b004e 0xfbe01182e5015a 0x2b41f780ab0511 0x202a1f7c57d0afe) (w 0x12fc3f184951452 0xfec16d446787fe 0x15f45b4853d0032 0x2b42bf83d5083a))))))) (q (q (q (q (q (q (w 0x72c0e2807c8033 0x203c0738ae70062 0x72e251812b1566 0x1b941bb88a31521) (w 0x2b9c28284d71316 0x2b043bc42db8946 0x18241ce837794de 0xe545188b4301b6)) (q (w 0xd861b08bee81b7 0x20c04080bd02e5 0xbc1b580db06c2 0xb6c465881b03fe) (w 0x26412c82e505d6 0x72c1ea841d0af6 0x2b42bf857d07de 0xeac28a8b5e817b))) (q (q (w 0x36e03e807f043e 0x2d7c1ed8ac10a29 0xd9c0b980db072a 0x179c3078b650156) (w 0x4542d985af1116 0x74073845316e6 0x72c05e80d701e6 0x10742be80990986)) (q (w 0x15ec056857f07aa 0x119c2aa40bd87de 0xa3c1458259017a 0x202a00cc0190af6) (w 0x96400c80bd83ca 0x36e12c80bc8033 0x5ce07980e708a5 0x63c011820105c9)))) (q (q (q (w 0x125425984d50752 0x202c1be84f707d6 0x94c12c84a301b6 0x249c24a40db8032) (w 0xa3c12c837d07d6 0x96440580db0032 0x36e45e8a288033 0x72e390855d0f39)) (q (w 0x1d82129c44f12b9 0x1cc2145c71b0ad2 0xe7a129c72d04a6 0x22940c742db876e) (w 0xe241d343618376 0x12d441943678752 0xf5600c8294874f 0x2b5c35083070b95))) (q (q (w 0x1cb414c82b91282 0xf9454843ef81a2 0x255c224844f0e9a 0x250435085cb05d6) (w 0x34439684150556 0xfbc25b8a2a87f7 0x2b340558a37052e 0x10b41fd86811722)) (q (w 0x9643a7875f0eba 0xf121f7c57b0b02 0xf841fdc8b516a6 0x2ffa233c34712a6) (w 0x8c46d4471804a 0x96423882e90056 0x237c1744471885a 0xfd459e44a395ee))))) (q (q (q (q (w 0x2ca43ba846707c2 0x9644b284a3116a 0x17bc59344678af6 0x15ec2388466896b) (w 0x21da1f7c58107de 0x1d7c24989d301e6 0x119e4288259165e 0x153c31b84b7080d)) (q (w 0x11c614684670aa6 0x172c1388a5d0599 0xa340dd8637096e 0x15643ab42cd81a2) (w 0x80443884d78ebe 0x9d40c785cb03b2 0x6ec2338471059a 0x205213ac3ef0ea6))) (q (q (w 0x28dc29f84b70a42 0x2182166c2590312 0x9641668b0f04f2 0x124426b42cd8342) (w 0x3cc51e44678c6e 0x14d40c781d905d2 0x1d4c0d08467059a 0x2b8420e41d984b2)) (q (w 0x16bc2f38b310632 0x1a8435f8131022a 0xba406b80e701da 0x264068872d04b2) (w 0x226c0928660859b 0x1f2c233c12b004a 0x10745d18937044e 0xb340e782dd03be)))) (q (q (q (w 0x344396875905d6 0x96413a82930322 0x96443083ef03b2 0x2c1406e874c83b3) (w 0x1b643a186bf022a 0x66c2e280ad0132 0x22b400384a90b5e 0x89c3e584930bce)) (q (w 0x119c20e8b2f1662 0x7040e38b0b03ca 0xb740fa8b0f035e 0xbac13882cd039e) (w 0x764480869910c2 0x34413e87590e5a 0x124a003c3ef04b2 0x940168b2f11b6))) (q (q (w 0x2a7206ec69903ca 0x179c0cdc5af022a 0x35c0798b5d100e 0x87420e80ed0132) (w 0xa6412c82e90046 0x1f0c36641c78d32 0x1e245ae81c7062e 0x35c07380ed01e6)) (q (w 0x1a6414c80dd05d2 0x26412c85cb05d6 0x2cc4404847e81bb 0x2ae41e4841d1432) (w 0xeac18c821f091e 0x183c2f380230052 0x766566812c838f 0x9640ec819b038d)))))) (q (q (q (q (q (w 0x39c06b85cb05d6 0x3cc5ae80f301da 0xa3404c82590946 0x100448a419b81ba) (w 0x63a0e3c3a90926 0x12dc2948889094e 0xb41d481c70342 0x240c49981f5004a)) (q (w 0x172c12c80dd0336 0xd8456b885c81bb 0x6ec12c890303ea 0x24d4428419b84e2) (w 0xea459784b715ae 0x9c40cd802b0046 0x37414b82930376 0x34400382590b96))) (q (q (w 0x66c49d400787de 0x37612c8293052e 0x1ba20cdc2dd14a5 0x289c40341c78096) (w 0x9d602581b083b3 0x2d62146c3d50521 0x2c145ac429181e6 0xa4448142979016)) (q (w 0x2f62148c80b052e 0xa5e360872f0b86 0x124a0d4c4a50351 0xb3650683e512c2) (w 0x21ca148c291176d 0xb7620e8655119a 0xd8612282c30651 0x1a7c35e812f0cbd)))) (q (q (q (w 0x6f433843d588b6 0x116e0ed8a4287df 0x26021b0c17106c1 0x55c07c4467848e) (w 0x5be0b7846c81f3 0x2842236c1371481 0x126c0da44718276 0x123e07687a0836b)) (q (w 0x12251c13f118d 0x1541d24005808a 0x150421640558792 0x123e02c848e8a6b) (w 0x1f02002c1490009 0x2eda0a4c041044a 0x15065ac853d81e6 0xba22a5c9bf0e11))) (q (q (w 0x2d6440588d7005a 0x2d645db80f3176e 0x1e8c2ac87b08a9b 0x154e072889c8a9f) (w 0x16fe3dd89a30749 0xe9a2e2c1910519 0x2fac369435b86b6 0x8c01388f8874f)) (q (w 0x18fe31f871a8cab 0x1a865eb8b090d09 0x1c023a1c8c101f9 0x4423a9c683013e) (w 0x1ca207ac0f5003a 0x2e3a3c4c67d0556 0x22643b841d783ae 0x1ab635686fa8f43))))) (q (q (q (q (w 0x1f063648add0da1 0x1de43328ac112d1 0x1ddc1b686c30e9e 0x2b021b6c7610e9e) (w 0x195a3bcc39d148e 0x1f0e35e86cd045a 0x17dc2f6857316c1 0x1a62404c22d0632)) (q (w 0x20560ce886b0382 0x1a043ae8bdb03f1 0x115a0fcc7550eb2 0xbf43954457854a) (w 0x22823acc87f0d3a 0x20ce52d81971386 0x2a9207ac0f50219 0x17410e48518472))) (q (q (w 0x13cc0d484f890bb 0x7945ca89928353 0x59c491487786fa 0x1cc2040c0830102) (w 0x187c257487f885a 0x275c38844af873e 0x1cc40a386648c3f 0x1c720a3ca690d4a)) (q (w 0x2f1238ec7910aba 0x2f2a1b1c83706c6 0x2226500863f02a2 0x2f1419e84230f65) (w 0x2f3438b4899906e 0x54c1f78602913b 0x183c23f812b027e 0x1d041d9839f0ca2)))) (q (q (q (w 0xfbe50f88370f56 0x54c30181bd0cb9 0x183c23f812b027e 0x1c4c1d9839f0ca2) (w 0x20dc1f7855d0e4a 0x24b430143ef943e 0x228641b812b027e 0x82418c85750a25)) (q (w 0xdac325848d0962 0x19443df888b0f6e 0x186430786130bde 0x1c4c1d988a107b6) (w 0x2edc224872b0e4a 0x9fc08a48a3807e 0x35c072831b0c06 0x148425884470412))) (q (q (w 0x1edc1b5864b091a 0x17bc2db86510f7e 0x22841ed86190c1e 0x228c2ae87ab0e82) (w 0xfc5db88370892 0x9fc51181ca84ff 0x15f450f847707de 0x11245e285550afe)) (q (w 0xcd419988370af6 0x22741b18899066e 0x25b4258427f8846 0xdac325848d0a46) (w 0x183c32887bf0f6e 0x1d041d988a108fe 0x2f14451855d0f56 0x3445db857b0892)))))))))) (q (q (q (q (q (w 0xdfc2874337807e 0xfbc19b85218396 0x287c23b84230aaa 0x20dc2bd8449178a) (w 0x226419a8333176e 0x187c068889d06c6 0xd644d6427f84fe 0x2f142be827f066f)) (q (w 0x13da13fcbb7106e 0x13740c1850b0052 0xcec2c583f70aaa 0x192c25086e50922) (w 0x2bdc27b435986f2 0xde41ac8393071e 0x10bc46f88d686b3 0xde432584a106b2))) (q (q (w 0x2edc41b857b178a 0x2ddc178435984fe 0x1a3c33843638e82 0xbc420e821f045a) (w 0x1acc2bf874106c6 0x11242ae87930dca 0xecc13f8bb7106e 0x227450f857b1716)) (q (w 0x1a3c32e42f186b2 0x1394404821f083a 0x2edc2bf87130632 0x1a741d9872b1716) (w 0x2e2c1ed86190bde 0xfbe2bf871286c7 0x1d641f744dd9242 0xd8e44e8a1f06c6)))) (q (q (q (w 0x1a741b1814b07dd 0xd64178871f0dca 0x20dc2bd8449143e 0x179447242f184fe) (w 0x11dc1f183f70a56 0x238417886e5178a 0x13da1acc793106e 0x15fc3a04363960a)) (q (w 0x17961628a0087df 0xd641ba839306c5 0x15745db8837178a 0xd8e05c855286b3) (w 0x7ec583803f1285 0x65c1b1810905d6 0xe45a3841d044e 0x17cc30f80e50026))) (q (q (w 0xaf416086030ce2 0x222409f8153058e 0x20dc095857f0e82 0x154e50f82991716) (w 0xfc02981170c05 0x26c15e8a0080a7 0x1241a684cd0c3e 0x180a04dc1171322)) (q (w 0x19c4029809b1252 0x8b411581810b1e 0x107416a82ed05de 0x20dc5bc83170636) (w 0x1574370874b0e3a 0x16dc2f783b30532 0x154c1f783db0c32 0x148450f855d1716))))) (q (q (q (q (w 0x20dc2248bc508ee 0xcd4199857b176e 0x14e44e835904fe 0x14a04dcaff106d) (w 0x2f141ac83370afa 0x26a029cbb7106e 0x183c328839f0846 0x16c44e83b307b6)) (q (w 0x26e5c58bc5007e 0x17bc18d8bdf1259 0x25d438983db0c32 0x60442f87168303) (w 0x20dc22486e50136 0x1c7c2bd8b8b176e 0xbc414c8a1f00a6 0x18642f784dc8137))) (q (q (w 0x1cac44e83db0303 0xbb65c5805b04ff 0x13041d5818108fd 0x1cac5db88370892) (w 0xbc414c8a1f00a6 0x26c34e82ed04fe 0x14c2bd8b8b0892 0x26e1788299143e)) (q (w 0x51413fc5e50e25 0x1344a142ed8296 0xd8c01c810903f6 0xb0432e8bbf0026) (w 0x1c4c4448153058e 0x1a7437280e50afe 0x20dc04d812b05da 0xbc450f80530e3e)))) (q (q (w 0x4fc09c827e8137 0x2edc4298bc484ff 0xeac26042c1906e 0xbb61ed847f0e2e) (w 0xbb438b80510cb9 0x112430783db03e2 0x15ec5c58bb7106e 0xbc404d860304fe)) (w 0x177c053143e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(2,53337301812014360908795231627752177681),(3,133603213631566),(4,100957333674368742474727496),(12,1121499123834839191),(41,136904030240827),(42,1013423729169129617),(43,1085481321395208337),(53,16241279009),(59,66498631664601462463430801),(61,12322780866295170981919),(64,515043206896254627164032450700),(67,708186330525489717430808944659),(69,34456821090472030252523526),(75,65289816399338940839149704),(77,1121519467350147231),(94,16241877163),(104,1581239),(109,1080993118353318058),(110,1094477526070411414),(111,222849156487367541195838472198),(122,544759510679549847462653173908),(124,990879339733221521),(126,1058448728514699406),(127,133605495619790),(142,1026937277300441238),(143,129205167079583),(150,864778000343957537),(163,1008911880117420065),(164,19647258389713345988214801),(172,106115422740637),(173,195611453197918226425913270294),(182,7121285486749087408273),(183,8301958157414907936913),(185,123157852938333),(189,113811198918825),(192,874060930230501262007877238813),(201,255045873673483133110347685906),(202,13208413748962376736809),(204,11031603344631304355874),(205,851283145722814619),(212,1058470170803470504),(216,71946493676246668789299004826024402958),(217,329429887464653593155921912945421123444767),(218,277330306866150144393750085666),(219,153824247165768652291024141555170449432590),(222,120407261962385),(227,463043376061025054576750100511),(229,15436562534),(232,309519165923712734181814820878),(233,1342130966965354539),(235,71032878224385271357874344),(236,279794095989347741577211330592),(238,1058472916629209118),(248,12987016787981905428497),(252,41210936217151951820151936521968410656),(254,129206173704365),(257,72544293924472767756083348),(260,3288653839),(261,11142342363015744405542),(293,8855301948225745174700),(296,1058458625931321514),(297,4543769840547211261093262703976465),(314,71946493708433412669367604883407241247),(319,75262495293025347348733983),(324,1008911880251703329),(325,123159933567072),(326,1121499123901980838),(328,1917111),(331,4422040710329475402731867395538966),(342,1080966727188471920),(345,222849156487367541195838513158),(346,133605361057967),(347,106115422855325),(352,1523869),(357,5030515483387007369400132094394520),(358,8966171582544116768918),(361,34155069282443334821085215),(364,1058471271926030543),(365,12322933991431280402446),(366,4868209155163492134113735046586382),(374,58490798723067114047310055942721585184),(375,1855619950708498618),(376,1121519467350147256),(378,7084252354570109820987),(379,123617277192009961460531234),(381,15237519564973598654478),(394,128657491755072),(400,14630977560),(401,1008911879848984609),(402,8929151952371149299727),(403,16644522104),(405,9150675063626660593871),(406,1486246157188956235),(407,194621209395299),(408,14794739153262386675778),(415,59822521789457141373682874577469112358),(422,14351864157160289329175),(423,30511879724924776257793036509491803417764631289870),(429,131957033328807),(431,11142342353119804121105),(432,869298093518168209),(434,133605360918678),(435,113813212414094),(438,39881586512057762335782982190780121114),(439,16242262243),(443,1080987069696835665),(448,129205234262175),(454,129207784546474),(458,1080969473349263407),(461,74962366992199753001500882),(464,1008926173902381086),(467,711647914283884559),(471,1260136398395972121675823779675341625254739999),(476,2312442301262406305528384630046738),(478,1026944424327389391),(479,1085496716705767622),(480,1026937277300465809),(481,71635164107590728847581198),(482,8892357580805170086086),(485,132505849684113),(487,1085492868750647441),(489,127005875372207),(490,864778000343892001),(491,1080981022584717456),(492,1080987069898670224),(493,12987016787981905813536),(501,129207784521915),(505,1035943376841859225),(509,1085492868750631110),(520,12987052816778052313120),(526,1425454),(532,1026944424662892697),(533,1121521666105114777),(534,136354878382177),(535,125359158403281),(536,871584749101432061770966245408),(541,1008889889078911009),(544,990912328639266973),(552,3579078221848289452046),(553,123159933321309),(554,123315045737123898500644930),(555,299615645461932311582196629529),(557,1085496717980688557),(559,2515266406971510306941989988876316),(563,8892371075658583056529),(566,2398324453952106733582),(567,87421443252366),(568,2398328957002448101393),(569,12987016787981636993041),(570,96722736381154319414001696),(573,309521583996816496009782427728),(583,1026923531458699423),(585,15705358563),(586,16242229475),(587,136355885326525),(588,8265118726203019632697),(591,14757953769650516557876),(593,18777373921610477701906416211834716191),(599,299615645461855750389538013198),(602,15975173134796753993745),(604,133606300934298),(608,1058466322915647630),(612,1026942225639629000),(613,71032804604059206840443037),(619,15705161806),(620,1117024664621465800),(621,1117024664621465777),(623,1117020816128934038),(624,1117024664621220008),(626,96718677764131256539545629),(627,86744597003439445391958033),(629,20605346391834527115220600851666583610),(639,307042076882487431396084695084),(642,1982682),(643,11812429870),(644,131957302050988),(645,131957301805228),(647,8966198612941531087050),(648,13577312604388730609711),(651,7084391984306607366177),(652,129207784317098),(664,1842008533760098310),(666,126456119107681),(668,136355885498580),(669,136355885498548),(670,15705268379),(671,136355885252788),(672,1917083),(673,1085494515534741673),(677,15704965174),(678,1917106),(679,16644915320),(693,990912328102273183),(694,869296444452053046),(695,37783396393906147640672288),(700,1089933789302071357),(708,279807093454649707523289243680),(709,8265127745504016564378),(710,1769950939722170374),(712,12987016787981637378080),(713,1026924631440031901),(714,14647165183078376472610),(715,15089887040847405711394),(716,3449143),(717,65289410557456870878118033),(718,1292563332980850710),(719,3547439),(720,750248187656341085507639566350),(722,886434588447054839993682411584),(723,3481873),(724,3514641),(725,3514649),(726,14206428078128464511811598),(727,3383583),(730,1040432131183337622),(731,3547423),(732,14499591248083033849922),(733,15053101673180065120314),(734,3186987),(735,8744783628215493673102),(736,1026926830597505181),(737,8043645194137707954209),(738,1121499123901980711),(739,3350827),(741,133603280773303),(742,10551974489564368805902),(744,3481903),(746,34155991687194967395319822),(747,14315123807345938333762),(748,6973711533059362496566),(749,2892087),(750,1400655222267117600),(753,3547447),(759,3547457),(760,990912325283471514),(761,98967590600828),(762,11806208973589243494429),(763,34156139261156903793066016),(764,133605831188693),(765,2515308503280075497729613917339700),(766,15052993570294320398402),(769,12483543070),(771,3481935),(773,37887480728195765903539943364824760456),(774,133605831123122),(778,3023201),(779,24181431311140196295327758),(782,2941281),(783,12483739702),(784,3481959),(787,36558171682005433899783182154179158156),(789,111526358554691710335696904),(790,120960977158219),(792,38884584207287975284874406033407541280),(793,279794095952431733781381193750),(794,1040455771018895529),(795,1099011914909311159),(797,1062978718233125037),(798,13208413754460270772294),(799,8265006138415116664865),(801,36573843403009611417452576),(802,3449191),(804,1042418959786412277015595376678),(805,1080993118353596618),(806,8892398125847945208020),(807,8855495625552529318092),(808,3383631),(810,1026941125591105679),(812,8855495625551522644155),(816,7600923336367873310753),(819,8486322008206566809616),(828,127008090218646),(839,129204428857489),(841,16241590296),(843,8264961087019841667105),(844,1094477526137757862),(848,8264852999535111446559),(854,9150449853955188408377),(859,119860593377358),(882,1026942225773822109),(884,463043376060961994285355622414),(885,8560329705972183711912),(886,100953275647418391828496463),(887,1040456872140914830),(888,73450729886136926427529384),(889,1085496717980852429),(891,136904500256972),(892,96768432914478),(908,10551893412126692392977),(929,1058470169796796585),(937,8043600154838469697559),(940,102265050898493),(950,581900734135753303782763856023),(953,1008905284121591904),(956,827011653689239581708784320526),(961,15369625702),(962,1053944579467083944),(964,9150422813657874776121),(971,8855473083357954695207),(973,9150621011629736509529),(976,1053962167894270027),(985,133605361385670),(986,10671595665),(988,842273747780182166),(989,113813011112078),(990,581892876302411263828397621402),(991,3383655),(992,931005871429635980159749652510),(993,8855301933380122583070),(994,1040451924406165709),(995,9150621011627119288416),(996,19647110820264355939172366),(997,19647258394225192691089440),(998,129207784562863),(999,1058459725644046478),(1000,102266998014131),(1001,3449209),(1002,14497136663),(1003,8523422702080093708430),(1004,1094503917638443206),(1005,125358889861273),(1006,3383599),(1007,11437274089914821189654),(1008,2892063),(1009,16241877147),(1010,136354073100408),(1011,8043645209531005018145),(1012,8670983144970466771151),(1013,131956026589296),(1014,126458468450406),(1015,10604142622),(1016,11437445227251558137903),(1017,1058466873409683663),(1018,8855495615104014434446),(1019,133605428519114),(1020,136904701657289),(1021,8412692695292820635790),(1022,1058448728581857422),(1023,1058448728514674830),(1024,1094477526137757846),(1025,3023151),(1026,1094478076094898346),(1027,11806425149669892284448),(1028,309519165554777856006963855377),(1029,1982698),(1030,132506923425937),(1031,1008911880251637793),(1032,100615985512590),(1033,11437526296992653131814),(1034,8966176068551893704873),(1035,14631256189),(1036,14027399318),(1037,864795044317855900),(1038,14508844018487257410519054),(1039,129758144102575),(1040,810742502202245148),(1041,1445681871819423758),(1042,14508844000472858901004302),(1043,1044962122311065775),(1044,19647258394216945615552526),(1045,87971601793177),(1046,87971601784974),(1047,3514721),(1048,240186966941167111731060932625),(1049,1035947773276839975),(1050,1008893188419747873),(1051,1786042),(1052,12323397862743259406350),(1053,23879015370789649801011222),(1054,8412728729038447321295),(1055,127007553347786),(1056,15100510272),(1057,106113543651481),(1058,3383607),(1059,36574286084320138514333728),(1060,36572404367797585294180384),(1061,19647073926779507122053142),(1062,136905438937200),(1063,2547999),(1064,1085492866602901679),(1065,133606435152029),(1066,113810192195738),(1067,113812004143263),(1068,1026926829993599151),(1069,8117288054694580748433),(1070,113811198918822),(1072,12617998514),(1073,133603213631647),(1074,102816283885727),(1075,1589797059895279630),(1076,1589806406616612896),(1077,8670811988390934077609),(1078,864778549226750016),(1079,1062978718233223343),(1080,1094504467595583658),(1081,19647258394225192422604814),(1082,29319845686895725909377038),(1083,8855495615106162057373),(1084,14832607381),(1085,8670879544584166523034),(1086,7121285486749087408281),(1087,9150621011632421527616),(1088,8966176069101918019757),(1089,19647110820264355939139598),(1090,116560246309013),(1091,66196252509633430609363084),(1093,3481969),(1094,34155991687204313848217632),(1095,129206173802669),(1096,131957301846188),(1097,129206576603295),(1098,1116994424628682904),(1099,11806208971939372072977),(1101,792727553399988360),(1102,13825949774),(1103,1116998273120780461),(1107,96718234826095207838384153),(1108,13872496542762679066649),(1109,55616786528941771532173456),(1111,1116998272919207993),(1112,10551785325185745502233),(1113,990912328639144095),(1115,13872496542762075086873),(1116,13208332681418425950255),(1117,788217356233130129),(1118,15772434587),(1119,1058466322848465038),(1120,15772434575),(1121,96718529974000387191210001),(1122,19647258430258388293386262),(1124,96218677321870),(1125,864795044317896860),(1127,54408192786748712834834463),(1128,10551893420373096783894),(1129,118761148981398),(1130,123708951306390),(1131,133605361270938),(1132,13577366650333239574576),(1133,127007486197902),(1134,1058469622188712090),(1135,13960339611),(1136,1026944424931451080),(1137,1058469622188753101),(1138,1026942225169875094),(1139,1026942225169916054),(1140,103916332564659),(1141,14094508182),(1142,120410617782426),(1143,125359426838732),(1144,1116998273120706712),(1145,136905438937184),(1146,1693488158186733624),(1147,864776896872423488),(1148,8412701700842472407194),(1149,7121222423158889595028),(1150,87971601793169),(1151,720663361889706126),(1152,1094477526070509718),(1153,1094477526070542490),(1154,869297544030929050),(1155,123705729695889),(1156,133605361385622),(1157,1094504467595583690),(1158,123314123386405014953541657),(1159,1058466322915647686),(1160,1013430326775750810),(1161,127008090169494),(1163,133056142303399),(1164,127007620407462),(1165,1035946675645563080),(1166,14765744338),(1167,16926990841650492131688462),(1168,11806479192865420607517),(1173,113810125037713),(1175,2398328957001978265617),(1176,869295894763380881),(1180,113810125045910),(1182,986394433817034909),(1183,111225344855148633803726895),(1184,4612122915974116999197),(1185,53199119357155448965939336),(1186,14094090329),(1187,8486331036855090659496),(1188,6936682921528952782993),(1190,1121529913046130869),(1192,1117026313418997970),(1193,127008090243279),(1194,1058466873409683661),(1195,4464548965583463874585),(1196,1121530463204868153),(1197,74962366987671961165291689),(1199,1069686582993772866731728175118),(1201,120410617757883),(1203,864776898683871263),(1204,24181431311140196295327761),(1205,1099011915513651410),(1207,36573843362462369485094944),(1208,106113543643278),(1209,986391685037899935),(1210,986394431937814670),(1211,118760544854169),(1212,8560262142083443261511),(1213,2292152473388800892537029227970585),(1214,29319845722916825407619104),(1215,129207382007995),(1217,9150666051479267508390),(1218,136355885252797),(1219,14094483479),(1220,14093443095),(1221,8412701696994047139994),(1222,1089973926376063130),(1223,100953829121806994521063503),(1224,29319845686869884500394006),(1225,129205234262173),(1226,299615645461932312131952443417),(1227,1094503916765667511),(1228,129206576603281),(1229,1121529913046376658),(1230,136905506963669),(1231,1094503917571219657),(1232,57128054056024804384047118),(1234,1589832797848731696),(1235,463043377573595008880301309966),(1236,1013430876397371545),(1237,1089995918286594247),(1239,118761350357193),(1240,16926990841650492131713038),(1241,1117024664621359281),(1242,614091710584585833374241325254),(1243,9150688574425945243852),(1244,96218006151325),(1245,119859251167286),(1246,12215115830),(1248,12214755382),(1249,12214558774),(1250,14631223350),(1251,132506923163803),(1252,103366643802266),(1253,15704653840),(1254,819708462857895969),(1255,123708346933398),(1256,1116992773347090489),(1257,1058448728716075162),(1258,1094503917571096746),(1260,1585388571379499040),(1261,1008893188419584033),(1262,117269494144196338226946082),(1263,1026944424931295389),(1264,851283146058317978),(1265,102816485294234),(1266,819754099772031030),(1267,120410416078998),(1268,1058449279075868826),(1269,1094503917571219669),(1270,113813011087535),(1271,1035927981598785678),(1272,1058472368484507790),(1273,12214255646),(1274,2398324453952576544793),(1275,1932165742687092768),(1276,1094478076094881962),(1277,8264961087019103297561),(1278,62871485144761566481203340),(1279,7121294492848293650486),(1280,12483493912),(1281,120960977297562),(1282,6899906535768877908119),(1283,8412701699742960402574),(1284,1094498968359354550),(1285,126457931743382),(1286,133605831172274),(1287,133605831172277),(1289,1094498968963334326),(1290,1089973926376104090),(1291,1040455772025569454),(1293,8929093429220057890970),(1294,131957301944492),(1295,15033909344),(1296,119859250855952),(1297,73450766964291902237212876),(1298,1040455772629549230),(1300,8855495625550381531290),(1302,119859653853248),(1303,8486511180284925698087),(1304,927828394320977935),(1305,13577312602188029632529),(1306,62871706577752443885592712),(1307,1117026313418735794),(1308,134156727894235),(1309,8929151952371149709393),(1310,14631419982),(1311,12987070831177165439005),(1313,1085496717980573866),(1315,12322934001327489499150),(1316,8855365002462174257199),(1317,7600923336362504347663),(1318,8929021365024385925136),(1319,1089970077414260850),(1320,837768498281513018),(1321,96768768688283),(1322,129205167022126),(1323,133056007389296),(1324,465521978694990563564387024926),(1325,15436824678),(1327,810742502202261534),(1328,9150679559526753444023),(1329,36574286124867380446691360),(1330,1094503917571063974),(1331,1094503917638443174),(1333,101716571013289),(1334,842269349196808334),(1336,119857237205085),(1337,1008893738108059706),(1338,9150566928848098377817),(1339,8670996659068286476442),(1340,103366643679391),(1341,133605360877711),(1342,1058470170803527855),(1343,102815008792729),(1344,972892980448051352),(1345,102816149790865),(1346,1026944424327389329),(1347,68915892990005414580166809),(1348,120960977551517),(1349,129207382007965),(1350,8929093430319905046642),(1351,1932097572630560800),(1352,990912328639144093),(1354,8523233530552564129959),(1355,1121523315976298665),(1356,68917073743777711762178193),(1357,614090803558139179633424580776),(1358,14631026718),(1359,6863017556719449718934),(1360,9150679559526484951190),(1361,702645114417717281),(1363,7121262966551994310710),(1364,1026944424931451097),(1365,534846318737317434148089176200),(1366,7600878300365559554063),(1367,8670996655768945770638),(1368,596756014607177867081553363110),(1369,1008911880251736097),(1371,7084252339176946802713),(1372,11812593819),(1373,1117019159747502185),(1374,129208053096635),(1375,111612242813098),(1377,129207784661167),(1378,1116991675178483832),(1379,8634098664021563957402),(1380,100617059295386),(1381,133056611459186),(1383,12483428368),(1384,8855504637700055998634),(1385,1026944424931434653),(1386,74962256293718160435437736),(1387,124806650757288),(1388,72846193301957050977468559),(1389,8929151952371149840465),(1391,1058449279075877039),(1393,990912328102273181),(1394,129207314825403),(1395,68915671624569631903293594),(1396,111225787599529898527817745),(1397,56825306493165181198278796),(1398,98967590600819),(1399,747788326878469900157426458666),(1400,1080993118353236138),(1401,16107069552),(1402,1040432681274720431),(1404,16643981427),(1405,13208413754460270772262),(1406,8671010152272834715817),(1408,12550651934),(1409,8375664084311025746090),(1410,16309248171),(1414,123159933067360),(1416,8486430115490425069607),(1417,12986944727088460570656),(1418,15704998003),(1419,702645114417979425),(1420,69518842685763405895426071),(1421,1008893188151312417),(1422,601709891971126391396179230920),(1423,38219483530618670629929661365341126678),(1424,1094500068474699926),(1425,133605361328329),(1426,279803768724178321057532600345),(1429,15705309280),(1430,15034171488),(1431,1094498966815842487),(1432,11806425149670160719904),(1433,1085496717511073962),(1434,23878056036510077672480790),(1435,136355885498585),(1436,4543799557155107736773363735101585),(1437,1094500068473659415),(1439,16644784248),(1440,747805852612901954708832616486),(1442,132502896590993),(1444,15772434607),(1445,106390084321065885076029457),(1446,113811266068650),(1447,1085468127255675049),(1448,12323339334091253866510),(1450,1085496716705767594),(1451,13577312604387119996945),(1452,1917146),(1453,119859653353536),(1454,14631305280),(1457,7084391996402779259034),(1459,12987070831177367224352),(1461,120960977576123),(1462,15369650290),(1463,23878683284360327426474001),(1464,279807093454708262015361998880),(1466,981863890114289680),(1467,1080969472007086127),(1468,279803768724178326555694850080),(1469,1072111387911702669827462397966),(1470,128657894359136),(1471,66497856833787026402918545),(1472,53198971783200660266270860),(1473,96722920708922994317451296),(1474,8928926761944420720733),(1475,1103507265045233832),(1476,8707655931444491026493),(1477,16107651184),(1478,869297543829495962),(1480,133602945179801),(1481,7674566196924947480712),(1483,120960977600719),(1484,16108044400),(1485,15705260156),(1486,1094478076094881946),(1487,16107913328),(1488,65289853400915678606860424),(1490,1053962166686457949),(1491,63173938086708093874684044),(1493,1396214294466838550),(1494,34154552733070276633559054),(1495,1026919682966642856),(1496,73451099037210425460940954),(1497,136355147104376),(1498,15704998013),(1499,1917114),(1500,15704768542),(1501,15436873824),(1502,126457663250569),(1503,102266662387880),(1504,16241868914),(1505,1982523),(1506,1982650),(1507,14630912016),(1508,34154552728566677006180377),(1509,12885426235),(1511,986404329086156979),(1513,711652310518341665),(1514,1035930730847658126),(1515,711654513232846881),(1516,19647258430245742634549270),(1518,118761350373577),(1520,1058470167984726170),(1521,1116976278793887833),(1522,1080993116742566029),(1523,8634085138376321482785),(1524,15772459210),(1529,279803768724178326555627741209),(1530,7121285482350571135129),(1531,123160135155913),(1532,8265123235304366096417),(1533,15772369067),(1534,16926990787607296603275286),(1537,68916852234211894783967389),(1538,1089955232597557302),(1539,133057081180274),(1544,37887237359087562859652910133361606792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574500,get4 s2574500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1408b8b3b0231 0x180c13f871f106e 0x14c50f82f10136 0xbb2177c2ef0b5e) (w 0x1a74177803f0302 0x26c301827f0582 0x112450f82f10532 0x15ec5c58bb7106e)) (q (w 0x14e2be80530e56 0x1fda04dc3b30e49 0x20dc5db818186fe 0x1aca029cbc500a6) (w 0x1f9213fc69d0aba 0xec422a42c180a6 0x1b42176c47d0902 0x1b32177c6750556))) (q (q (w 0x344bc42f18b02 0x28cc03382db0986 0xedc44585a70c0e 0x9cc066400d845a) (w 0x93c2a6406781a6 0x1bf409d865a845b 0x1cbc09d866284e7 0xcde1db8b5685b7)) (q (w 0x2ba21acc2270a25 0xd8e39d865f072a 0x7de0ff81f71009 0x20bc289857308fd) (w 0xc6c2f585ed1116 0xec646b80fe83ff 0xfbe40582570a99 0xd441a9862b0a29)))) (q (q (q (w 0x7c407b806486a7 0x3de1dd85a9105e 0x11561f0841b0809 0x19cc342814b0cfd) (w 0x13760a186a4899b 0x37439e85570e81 0x235c18a4521815a 0x1c4a18ac023004e)) (q (w 0x8c53d45539796 0x142c277887a8b1f 0x2e72277c64b0726 0xbfc4fc45a985fe) (w 0x13cc1e184f88bcb 0x19ac09d86cc8787 0x9cc35c462b8e76 0x192e1be89ec84e7))) (q (q (w 0x19764f5899f0675 0x43a331c5590e71 0x256018809504ee 0x9de11280410361) (w 0x19ae3ce82fd0d51 0x1b022a8c5510519 0xeec40442db85b6 0x1c761cc80068d53)) (q (w 0xc6c18b821f1711 0x8141c9810e8e3f 0x1c5db403d807a 0x1072102c3991016) (w 0xf1427747b79192 0x3cc20083df09ee 0x2fa44b1897f03ca 0x1c74405850506f2))))) (q (q (q (q (w 0x2b6443b881a8fcb 0x8041c9883f00ba 0x12541728aaf05d2 0x3cc4f383df09ee) (w 0x258c4bf81e507d6 0x1f941bc8be901a2 0x1c7638e880b0a0a 0x189425847e5978a)) (q (w 0x217e38e88369013 0x2c8243bc37b0fed 0x10f4473487b8046 0x81443d8aaf074a) (w 0x10f63f2837b10ee 0x62c25284f30f09 0x10f40c684a1030e 0x10f642f871d06f6))) (q (q (w 0xeac41e8991143d 0x180c09680d711be 0x2b405588d710a6 0x1c7406888770892) (w 0xde45f4843d0132 0x81438e8bc510be 0x10f602e8bd4840b 0x1cd436381310d4d)) (q (w 0x170c2b0806a894b 0xf3419d83df08aa 0x2ac20283d507a2 0x12940968ab30842) (w 0x156c2e143d181a2 0x259c252848b11c2 0x4ac096842107a2 0x25a279c0d11566)))) (q (q (q (w 0x10141f684f306ba 0x2ac4e784210916 0x4b4559812b07a2 0x15a435143d181a2) (w 0x1a9e2ac86b289e7 0x1a8c0f289d51579 0x155c2ad827f0d5e 0x111453846c78d66)) (q (w 0x1b1c355471d8892 0x1a8a363c6b30ab2 0x1a9c355855b06fe 0x89c37c46a78d66) (w 0x1a9c36346ab843e 0x1b1e292898c8d4f 0x260a28dc51b0975 0x11ea37cc4bb0392))) (q (q (w 0x15c418b447b8816 0x11f453186190bde 0x13d656884f48e6b 0x1e1647484970a55) (w 0x1f96070804d0241 0x272424781df13c1 0x217e1b3833a907b 0xcd420c83e11235)) (q (w 0x21ee5ee891a90ef 0x16e250805b0fad 0x217a0abc1570fc9 0x1e8a3c1c3470f06) (w 0x11fa3ebc4150afe 0x13b425e47e5934a 0x13d45788ade897b 0x1f8c17244ed83c2)))))) (q (q (q (q (q (w 0x2bf4546885f83c2 0x202a444c4ed092a 0x3dc2e94899955e 0x104114835f103a) (w 0x34405e898c81ef 0x174e4d984be817b 0x49205ec7e30179 0x7c240ec04d01da)) (q (w 0x2262433c22910ce 0x22663c6850501e6 0x22fa42ac0ef10a9 0xcac1a3836f00a2) (w 0x2f605e8bc48657 0x11241d58b970eb5 0x20bc23e84810b22 0x54437a88070bda))) (q (q (w 0x105405e873d0556 0x228e2b787ae9143 0x255c452c5710f5d 0xaac20a88a314c6) (w 0x2f439e869102a2 0x22b604f88d09147 0x7bc2ddc5970b75 0x8143ad8b710aea)) (q (w 0x2cc415482a70e1a 0x1e2c36f8807114e 0x2f439e81510dea 0x17bc426880b09c6) (w 0x1d6a0f7c053059e 0x15ec3d383db1332 0x7bc30c847f0756 0x1cf434881511016)))) (q (q (q (w 0x228c3d68433017a 0x15d64518c0683df 0x16ea45ac5770f5d 0x1f2c2c4857303da) (w 0xa9c1468191116a 0x1e2c36f82990552 0x202c271843302a2 0x1cf41138053059e)) (q (w 0x8143ad86f5017a 0x16260ff87ae8553 0x1bd405e873d044e 0x1cf40a882a90766) (w 0x2134102875b017a 0x1abc06b88b08553 0x15ac57184450d9e 0x103c20984ea8b77))) (q (q (w 0x24fc2c881ff070e 0x5443c587490766 0x1cf4113880b09c6 0x16ea0ffc6f5017a) (w 0x20bc0ff875b06f2 0x17ac2f685af1116 0x15d43d388a70bce 0xb3c154870d053e)) (q (w 0x7bc224880b00a6 0x1bd421988a30f5a 0x2f439e869102a2 0x17140db41ef8a0a) (w 0xa6414f82a70e1a 0x1bd43c587490dbe 0x6de05e873d02a2 0x19442d3834f0419))))) (q (q (q (q (w 0x2de42f385eb0fba 0x14c16781b7112e 0x138c21988a10f5a 0x544022880b0a0a) (w 0x2f439e82250d22 0x7bc33683bb0dea 0x1c3414f8588836f 0x2f439e8151040a)) (q (w 0x1a441dd81b70eb6 0x1cf40f7866d044a 0x20c20dbc6f5017a 0x7fe0a882ab082a) (w 0x16ec02942a9980e 0x7fc23f87ad0892 0x20bc2f385af0a0a 0x54414f88970bda))) (q (q (w 0x7fe37a80bd0e7a 0x83c0cb83470f31 0xeac48784c1007e 0x225c2f387dd03fe) (w 0x8141bc870d053e 0x5443ad880b0a0a 0x7bc33682250d22 0x7fe37a80bd0e7a)) (q (w 0x1cf433683b50551 0x1e9c0ff86f5017a 0x6de34881ef036e 0xcd41a184bd0789) (w 0x7fe2c0877a83df 0x15f43d642a9836e 0xd3e39e83438556 0xfc55780f11789)))) (q (q (q (w 0x73c1af820d0d9e 0xde41ac84fb09ee 0x17ac28287dd1116 0x1e9c1a788970bce) (w 0x6dc3bd878d0552 0x19b40a686f5044a 0xd3e05e873d0d22 0x18042e38bc303a5)) (q (w 0x1941c181eb065a 0x169c219820d073a 0x17ac28287dd0ca2 0x89427188970bce) (w 0xd0c37a80bd0e7a 0x1dec1a7875b064a 0x19b40a686f5036e 0x19605e873d0d22))) (q (q (w 0xfc23688930d9d 0x141410284c10e1a 0x1a4403283ab044a 0x19b437a80bd0e7a) (w 0xcb456d8a56865b 0x1960db877b00ca 0xcf406b8a770fa9 0x12c46883af022e)) (q (w 0x138c3c687490dbe 0x179c2d785050866 0x1bd415487a7100e 0x1cf40db877b00d6) (w 0x5940de432d817a 0x1414032832d0d9e 0x1b3a196c1b70ef6 0x1c3402a803f08da))))))) (q (q (q (q (q (q (w 0xf2410283790982 0x89c282832d0eb6 0x1dec37a82a90f4e 0x2f439e8691036e) (w 0x6dc479405580ca 0x1a4402a82ab0f5a 0x15640580bd0e7a 0x5fc0f5800f00c5)) (q (w 0x16342e485a303a6 0xb7400580890002 0x1041af88290292 0x25fc4054001844e) (w 0x32007cbc50a0a 0x2154336875b064a 0x2f1402a8421103a 0x1e344708487090a))) (q (q (w 0x119435784e50bd6 0x1e9c37a87af001e 0x1ac05e873d0b02 0x4336400d8a0a) (w 0x15405887490dbe 0xd2c5e1880b09c6 0x1f7417e878d11c2 0x13942f585a70bce)) (q (w 0x1ebc00784650d5e 0x1cf42c087a70dea 0x1b3c282806b017a 0x2640664001801a) (w 0x18e0e388d1110a 0x1d6c48789ab0c9d 0x1b3c000801300c6 0x13942f385af001a)))) (q (q (q (w 0x118423284630d5e 0x3c242848711c2 0x16043d78bc50f4e 0x202c282806b0842) (w 0x2f439e86f50f1a 0x11740d9400180aa 0x1b7c1d984a30892 0x43bd878b0e92)) (q (w 0x1bd405e873d044e 0xb641958494801b 0x202c286878d00a6 0x3e006875b0a0a) (w 0x3c00688990eb5 0x36006875b00a2 0xf1c48789ab0cb1 0x1e341bc84cb0666))) (q (q (w 0x3e5e285051016 0x1824224862d148d 0x1d6c02582750946 0x1abc5e280eb001e) (w 0x1d2436f8505001a 0x4035877b0f16 0x2f439e82270a1a 0x59c313400d8dea)) (q (w 0x1e9c406880a801f 0x12541f54063801a 0x202c1bf8bc51016 0x6d42a240658a0a) (w 0xc6c45282630442 0x1b7c150891f062e 0x194254804b001a 0x10442f385b10fa6))))) (q (q (q (q (w 0x1bd446885af0c1e 0x1ac031875b0ef6 0x301405e873d0002 0x13da031c0550132) (w 0x140c0ed808986fe 0x119c5e287b9149e 0x5fe405850500aa 0x6ce150856f0e69)) (q (w 0xd1419d81e51665 0x102c202840707be 0x1e343d78bc50366 0x202c000806b0ef6) (w 0x1c3405e873d0a0a 0x343d3806302fe 0x112443a406380ca 0x196223844306d6))) (q (q (w 0xdac30789d9087d 0x35c08b86170b5e 0x18c603406580ca 0xaca006c00d0f4e) (w 0x21cc41481490016 0x186423f845d0aee 0x2e020822504ee 0x1d2436f82cf0f5e)) (q (w 0x1ac3bd86f50f16 0x19b400080bd0e7a 0x2f141d58433001a 0x117c0f680f680c7) (w 0xfa42b9838709fe 0x11cc0f8835906a6 0x3de02082250776 0x1b7c3d78bc30015)))) (q (q (q (w 0x1ac006866d0866 0x2f439e80010ef6 0x2e3a4878b0dea 0x245c0f7898b0b15) (w 0x13dc46f84950966 0x243c0128b3309f2 0x2c51d84c106f2 0x186431c80f70f4e)) (q (w 0x1e2c3a486df04ee 0x1ac3bd86f50f1a 0x19b400080bd0e7a 0x202c21984e3001a) (w 0x6f2005c50500c6 0x1b3c02a800d82ba 0x55453c40638016 0xbcc17e87270d5e))) (q (q (w 0x15405e873d05d6 0x1c9a07bc00b0d9e 0x1b3c02a855d14fe 0x5263d780558016) (w 0x18c30c84b50cd9 0x1abc22e850508fe 0x1ac3bd86f50292 0xeac05e873d0002)) (q (w 0x5263d780f70f5e 0x202c23f88931475 0x89418c85ed105e 0x1ac37a80630cda) (w 0x2c36780bd0e7a 0x1abc22e80f70292 0x1414000877b00aa 0x15e428940018f5e)))))) (q (q (q (q (q (w 0x1e3441e400b8c5e 0x20a202ac0ed0002 0x21ac39e803f043e 0xbac3b680d101fa) (w 0x1e344f489d3131a 0x1f8c00081df0132 0x202c02a86cf00d6 0x18e18c873c80ab)) (q (w 0x2f0205ec23f0f4d 0x17bc2fa40f780aa 0x8f403141498c32 0x11fa031c001043e) (w 0x179c30783190016 0x8c411b8a4e8017 0x81412e41558002 0x9740d18abc82ff))) (q (q (w 0x294c10b89d304d6 0x14145e28adf03c2 0x17720d9c0011016 0x2f20dac8130542) (w 0xe640008a3b0766 0x17b42b98a8e817b 0x1e9c18c85f70f5e 0x4030823f149a)) (q (w 0xbac0d9821f00d6 0x61417f824c80c3 0x2d4443741b783f6 0x17dc00584fb0ca2) (w 0x8d407e873d007e 0x428681b7149e 0xbac10f880b00d6 0x6cc05e806103f6)))) (q (q (q (w 0x1ebc5c2847e8017 0x17b4527882f060a 0x2c3d380630472 0xbac0358001017a) (w 0x5fa005c1b303f6 0x1d6c07989d304d6 0x440585050016 0x2c07989e88017)) (q (w 0x2f14282880b0002 0x2b2a030c1ff0017 0x18e3d780011112 0x7840aa80f313c5) (w 0x263c12640bd8002 0x179c32880bd15b6 0xbac0fd83190a0a 0x1d6c40581e110be))) (q (q (w 0x1e9c10f806b0002 0x1845e080630e7a 0x84c20f85d280c7 0x18c1a386ef0cf2) (w 0x1dec3c68bc100aa 0x15603080010016 0x13b40f08917042d 0x18e07b8bc5080e)) (q (w 0x4005877b0906 0x1ae405806100aa 0x18402a80630001 0x2dac5e240559016) (w 0x1e34477806b0a0a 0x156005877b00aa 0x13b2030c1fb1605 0x44058bc50b02))))) (q (q (q (q (w 0x15424a800b0ef6 0x34407685208003 0x2bd403082e08017 0x1a3202ac1a3042e) (w 0x14aa030c6950ab2 0x1a52031c3f707da 0x16645d5406b8aae 0x2f610785cf05d2)) (q (w 0x263446b89d516b1 0x4ac5bd860881ef 0x55605681230dda 0xf942ac8ae50d19) (w 0x1a4c34a83211402 0x6ce532800082ff 0x6de225844d0bad 0x2f4c18987b50999))) (q (q (w 0x20e3c43b0d0a 0x233c16541eb941a 0x28020f6c0d10256 0x2a020f7c26f127a) (w 0x14ec29f83e507ea 0x1ed4068857f03de 0x28020f7c1c70cfe 0x1a4c1f2852b04ae)) (q (w 0x2a443e841f183de 0x11a405788e483ff 0x1a241f2852b03fe 0x7b412283290d26) (w 0x19d406881f10afe 0x71c33f812b0f6a 0x28020f6c1ef0d0a 0x71c33f81ed0606)))) (q (q (q (w 0x9c46b869283db 0x7b458d897501ca 0x2c5a0f6c1c70cfe 0x7b45eb81ef837a) (w 0x5fa0f6c6850256 0x129c5c341f1813e 0x8de296800083ff 0x211cc2071449)) (q (w 0x28dc000423d9646 0x9362948000847f 0x9ae1a3802b13d9 0x12542af8a7d0f45) (w 0xac21e80070002 0x2d32135c26b0732 0x278c1728ac503f6 0x2eca0bdc26b02f6))) (q (q (w 0x17dc27d886f11ae 0x1cfc3d4813b076e 0x87c42c88510cde 0x87410b804f004e) (w 0xb94175817b0eba 0x1e3c4f1848f0da2 0x14943a18bb284d7 0x9be0bd80991416)) (q (w 0x9ba13bc59d0e31 0x1d7409d827711ae 0x123c36882e9049e 0x644387878f13c6) (w 0x2a0c3378219004e 0x9ac48181ab0372 0x1494514426f82f6 0x235c50585831766)))))))) (q (q (q (q (q (q (q (w 0x1ac409782770132 0x19bc137873f0606 0x6e410c8a83004e 0x1b4413581910356) (w 0x5ec3ae878f091e 0x240c38782e513c6 0x1414097c2e9049e 0x864561880a8433)) (q (w 0x1d02097c12f092a 0x2ec417442198cc6 0x1fc00e801f06fe 0x25fc24288e10026) (w 0x156c39c85c30b1e 0x259c5e587130ab2 0xf54252812b0262 0x7655986a7025a))) (q (q (w 0x160400e8b010c05 0x15643ca401d9566 0x71e0e3867e84d7 0x9be32b81370ca5) (w 0x9bc0a6813b0ce9 0x9de2d2873a84df 0xaa61cd853712d5 0xace1bd86e50881)) (q (w 0x2165c8710001 0x95400042dd87ca 0x95e12b800084ab 0x2179c5270001) (w 0x124400043258a56 0xcb628f85388657 0x21a1c51f06dd 0x1494000434b8a46)))) (q (q (q (w 0x97628f825c869f 0x21a9c51f07cd 0xf8c000435987c2 0x97e28f825e86bf) (w 0x212cc2590001 0x235c000436f8a66 0xebe28f84948707 0x21dac9510001)) (q (w 0xe6c00043c79202 0xf863ec80008737 0x21f1c5f90001 0x267400043e58c1a) (w 0xfd6485800087cf 0x2207c7b30001 0x26d400044138de2 0x10ee50980008867))) (q (q (w 0x221fca0f0001 0x147c50d44418a1e 0x119e28f8a1488bf 0x2239ca610001) (w 0x18dc000448f9472 0x125640280008923 0x2251c6990001 0x282400044a592b6)) (q (w 0x12d658280008967 0x225ec8010001 0x242400044cb9102 0x12e625c8000899b) (w 0x2272cb210001 0x253400044eb965e 0x13fe4ea800089f7 0x2287caa10001))))) (q (q (q (q (w 0x147c5e245139722 0x148e58e80008a43 0x21b2c3650001 0x218c00042b5856a) (w 0x3fe07f80008a4b 0x2293c7f70001 0x288c00045298b96 0x14b632480008a57)) (q (w 0x2299c9030001 0x1c000453794ce 0x14e628f8b36800f 0x263206ec0dd0001) (w 0xb34000453b8a3e 0x141628f8504859b 0x228fc51f1015 0x60400045459336))) (q (q (w 0xec61d880008303 0x22afc8530001 0x205400041f783ee 0x15d62d480008ae7) (w 0x22bcc5e50001 0x1e1400045898cba 0xc5618a80008b17 0x22c6c9970001)) (q (w 0x21dc000445588aa 0x18e03180008b1f 0x200ec01d0001 0x2f8c3bf40018552) (w 0xb745b6883c8553 0x168e0768ac908ce 0x3f45368ad71691 0x77c4f185a316b2)))) (q (q (q (w 0x27c22d1c0ed00b2 0x167408d45a580b2 0x1c0c09e89f28237 0x1c0c09986b88b3b) (w 0x169e34d8585137a 0x169c37e813113e5 0x4ac5c945a78d36 0xc42d345a98b4e)) (q (w 0x2a142448ba08b77 0x170e1848aa68913 0x170c37e80f90d2d 0x1c1c06a842f00ee) (w 0x23fa03bc5a70256 0x1bf434b80e10256 0x122403b8091154e 0x1c1c2d485bb00fa))) (q (q (w 0x1c0203bc5a70256 0x9c22280f98ab6 0x1bf4194810701f6 0x1c4388804d0d2e) (w 0x4ac2d3848900ee 0x8c60840718e0e 0x4ac38385bb00e2 0xec2038c0770b4e)) (q (w 0x9c011810b1382 0x169c095803100a2 0x155c1d8448980ee 0x1bf434b848b0b53) (w 0x9c0118085154e 0x1c4409580bb0062 0x144026809100e2 0x170e03b85a70912)))))) (q (q (q (q (q (w 0x2a9c37e84210d2d 0x4ac2dd80848b8b 0x170c06985c500e2 0x1dc2448091009a) (w 0x442038c5a70256 0xb0c55389ff0c16 0x169c0958707057e 0x92a03bc0c70182)) (q (w 0x92e03e807f079e 0x227c34b88bb009a 0x1f6c01d80770dfa 0x1c1c210841b084e) (w 0x1c406085a70256 0x9c4073830c80ef 0x11ac44f810b0222 0x3062d3812b0afa))) (q (q (w 0xc4c06087b50d2d 0x1c405c85bb0b4e 0x1f401181088183 0xafc1618aa713fe) (w 0xc3605c85a70256 0x9c01185a90215 0x169c388812b00a2 0x122603885bb0172)) (q (w 0x26e457581fb0495 0x1fc542869701c2 0x1bf4060848900fa 0x4ac38380b9061a) (w 0x3062dd80710b4e 0x1fc54281270d2d 0x33404985bb0e0e 0x169c03b812b0182)))) (q (q (q (w 0xb240e08084824f 0x13434b857d150a 0x1c43838313024e 0x33404980670b76) (w 0x169c03b812b0182 0x8c01e811c824f 0x27fc042807d004a 0x1bf4161856d154e)) (q (w 0x3340338093024e 0x1c403b85bb0182 0x19e2d3812b0e0e 0x27fc37e804d0d2d) (w 0x9401e40718b4e 0x1c1c08480930676 0x1bf201ec5a70256 0x169c01e89ff139a))) (q (q (w 0x1c4575403d8e06 0x169c01e89e50122 0x1b400880130046 0x3a01ec06700d2) (w 0xf44ef848b0046 0x1c1c037806d00d2 0x19c00985a70256 0x2ab40e88708807b)) (q (w 0xac37186ab09ee 0xf341018ab90052 0x4ac04183ab0792 0x1c2c4de85a70e22) (w 0x26a2034c5850dfa 0x176437d806900f2 0x4ac01e801101f6 0x19c00989df0b02))))) (q (q (q (q (w 0x2a62034c7070b4e 0x4c4ef8093018a 0x1d4214848a80db 0x1be00989df0076) (w 0x1bc08880690215 0x4ac38389df00da 0x1a603380130b4e 0x1bf434b80e111fd)) (q (w 0x442d3812b13fe 0x1b6034803d00ce 0x38409080b71291 0xf403385a70256) (w 0x158407f406f80da 0x1e4039810911be 0x1bf405f80b70652 0x4ac034806f0d2e))) (q (q (w 0x169c372870100da 0x1c603380130e0e 0xcec1e0838b0749 0xf44e080ff08aa) (w 0x4c38385a70dca 0xca201ec07100ce 0x4ac04880c3154e 0x15b419440718b4e)) (q (w 0xf4088803900e6 0x1bc34b86fd00e2 0x4ac033806900da 0x16142ce403d8b4e) (w 0x9ca033c03d0cb6 0xf601e8067137a 0x26f437e81370d71 0x27ec01e867b0b0a)))) (q (q (q (w 0xf601e867b137a 0x1baa033c3750a4d 0x11944e2406989da 0x1be16e8a9080db) (w 0x1c02038c32b09d9 0x1c44036855b00de 0x1472036c9c10c3e 0x54c510406f8486)) (q (w 0x1c6a039ca2d0516 0x1d6389869d0296 0x1de15f82c3031d 0x1cc203cc15109b9) (w 0x1e60e38079156e 0x1d82041cbd70d85 0xc52060c6a30266 0x94013853b09fe))) (q (q (w 0xc52062c00b01da 0x14ec505834f0786 0x65c05e809905d2 0x2c37e80c50e6e) (w 0x9432f8395076e 0xe64076804d004e 0x143402c886d0dce 0x14bc247400b807e)) (q (w 0x2b9430f4059891a 0xdfc1c140c585ba 0x316062854a819b 0x1d02070c2a1062d) (w 0x107208ec75905ea 0x156c3c941218b46 0x119454841278eca 0x49c576848e82a7))))))) (q (q (q (q (q (q (w 0x6340c384a70942 0x13f45b841278316 0x49c1fd4187889e 0x84015810a8317) (w 0x59e0b3885a831b 0x47608e87590e25 0x7463328b7508fd 0x80e44782e7106d)) (q (w 0x2242121c4c50ba9 0xe8c27b834f0406 0x23040c58023004a 0x9320c5c35906fa) (w 0x10040c54203936e 0x62c1be83a88317 0x5a4085418b8802 0x62e282818a8497))) (q (q (w 0x24640d281831121 0x9432a83af09ee 0x22fc1bc82d90c96 0xde41e28127121e) (w 0x8140c582dd07be 0xb720c5c1270802 0x62c5ac818b0a3e 0x9ce1d788c08317)) (q (w 0xeec46c86151695 0x124c28284b28593 0x254c21e89ef03c6 0x78e02e818b01a2) (w 0x49c1ff841b0ff5 0x1eec15981e285cf 0xb9c4a989ef005a 0x49c0c580d100ba)))) (q (q (q (w 0xd04212840283c7 0x26ba159c1270566 0x62c20142f58316 0x92c2c58108861b) (w 0x1412189c16901a2 0x344057818b0566 0xed41fb810e862b 0xb94249801f05e6)) (q (w 0xe8e18180e71326 0x24429f8aab0649 0x43c08483f9016e 0x7c00d87f4874b) (w 0x2fc4a143a9806a 0x7f41288a8707ba 0x237c01487f50306 0x7f609381690046))) (q (q (w 0xc7c05b81cd031d 0xc4c184888f063a 0x124c1d481fd074a 0x15fc26c83a30966) (w 0x78c4a981ad02d2 0x16140c580d105ea 0x7c5f241ad824e 0x160c18a81ac839b)) (q (w 0x12ca0d6c0d1015e 0xb40158b8d062a 0x254c0d6837d0926 0x162a0d6c0d10316) (w 0x42412583030a0a 0xdc159816901a2 0x78c01182e683c7 0x6b405d84270fb6))))) (q (q (q (q (w 0x49c06880af0316 0x23a44c28324835b 0x141406880ff01ea 0x109c0b480e701d2) (w 0x221c41b41e38836 0xdc0b481090606 0x78c09387db03fb 0x34405783fd0176)) (q (w 0x1b9448e40bb835a 0xcec43e883707be 0x2fc0fe80150386 0x5609380d1015e) (w 0x9ea0f1c1270b81 0x7f6207825f065a 0x7f2125c35301fd 0x2fda0fec0d108be))) (q (q (w 0x15fc1d881fd0b0a 0x5c19a835d0042 0xc40b4810d0212 0x42401a801f031e) (w 0x5a405f801503c6 0x2ec0d680d1015e 0x23ec03b4015824e 0x2bc0b4801501aa)) (q (w 0x5609380bb01a2 0x2eda086c50501fd 0xbc086837f171a 0x7cc498805f021e) (w 0x5a4194822f006a 0x842bf83a4805f 0xb741c184b5171a 0x148201ac16901a2)))) (q (q (q (w 0x24401a825d127a 0x65c257403581a2 0x1fb43f582c10d6e 0xda419e83451376) (w 0xf641bb82e50676 0x43c2c2801f006e 0x28c401a850501fe 0xd840e28235083a)) (q (w 0x5a4194802f031e 0x2dc05c80bb035a 0x2bc00a80930122 0x20da00fc12701a2) (w 0x41c181854d1516 0xc0c06888e9002a 0x39c41b4015803e 0x160c00a801f81d2))) (q (q (w 0xbe1f78bb6802b 0x1f6a01ac1270675 0x49c4734037824e 0x2de09383bc80bf) (w 0xe6a05cc12711dd 0x49c0c740bb824e 0x5a609386f6820f 0x1b920c7c127085d)) (q (w 0x49c21541ad824e 0x7ce093843283c7 0x281a0fec12711f1 0x49c42c4251824e) (w 0xace0938a8484bb 0x2b9a160c1270991 0x49c47242e7824e 0xc5609384e48627)))))) (q (q (q (q (q (w 0x14aa18ec1270a45 0x49c5694325824e 0xcee09389de865b 0x300a1b4c127079d) (w 0x49c2c9437d824e 0xe8e0938bae8737 0xb621d2c1270781 0x49c55842d9824e)) (q (w 0xef609385be8753 0x16221e0c12710a1 0x49c00043c3824e 0x1de09380768003) (w 0x19e2093c1271551 0x5a40c5c9530316 0x1d2c2ad8744878b 0xed41f1891c879b))) (q (q (w 0x2644c843cf85ba 0x23d202fc05f07bb 0x26418a43e38986 0x1564572874687ef) (w 0xf343a5855705ba 0x1c542ae874a879b 0x107c0c543cd879a 0xfee1958a2487f3)) (q (w 0x17e22483ab00bd 0x18ea1fec0ad06c9 0x2d3c56b43ff8a06 0x11ca1ffc3ff09f2) (w 0x63c41f441b9606 0x2d2450b441f8316 0xcd405d44298656 0x7fc521857d03e6)))) (q (q (q (w 0x6fc19582f3046e 0x7ce1ac81b307c2 0x101c269828f0405 0xf0c0f980350c9a) (w 0x6cc19582cb071a 0x11020f9c42907c2 0xf9432684e10666 0xfd40d4825509f6)) (q (w 0x6fc19581f3005a 0x6fe21481b307c2 0xcac1c683450069 0x7fe1ac81f3837e) (w 0x138414780690965 0x142c0c184051306 0xe341e182cb0b02 0xcac0f983e5066a))) (q (q (w 0xfd2034c1ff0afa 0x11020f9c069005a 0x7cc27883390b02 0x95437541ff80d2) (w 0x6a2101c32b030a 0xcac29b8203152a 0x1be40c28a9e8353 0xcac0d4835b09c2)) (q (w 0x143c0c28a9a8353 0x2d240f281a9047e 0x14042be80bb0802 0x13c40df832b006a) (w 0x1a60ff806903e6 0x1a60348345037d 0x2d9a05dc4771239 0x119424541a98fc2))))) (q (q (q (q (w 0x13dc2778520837f 0x79429d41f38a3e 0x147c282852101e6 0x7cc26784bf140a) (w 0xe4c01a8345080e 0x2b944bf84f707be 0x14140f280f306fe 0x7ce205851f0a42)) (q (w 0x147a0ffc0f30a75 0x141429081f3157a 0x1484079850483e7 0xba400c8af88407) (w 0x2ac03581e50556 0x155c06887410a3e 0x22200cc5210406 0x344282881b0402))) (q (q (w 0x640f282e50526 0x1484101851f0532 0xdf40d08abc80d7 0x6414a81e500d6) (w 0x148428f85050532 0xbac4be877e8033 0x25fc4c9844908ca 0x147c28280d10e82)) (q (w 0x6429081f30aae 0x14843de851e80d7 0x1ac0f2837f05d2 0x1484068851f0a0a) (w 0xacc24540898406 0x10840a9846507be 0x4fc34a86710efe 0x4ac1e881370276)))) (q (q (q (w 0x148428281130112 0x2262ab80d10e82 0x2e433883b702a9 0x23740b28af316ee) (w 0x1d0428f85050b02 0x48c102875f01a2 0x1b4c408803f015a 0x55610185570112)) (q (w 0x89444b80b10009 0x1d043c8867102ea 0x4ac102875f01a2 0x1341e6877f0d66) (w 0x4ac00c806b02aa 0x1b4c05688110246 0x1610185570112 0x11141ff888f1439))) (q (q (w 0x7844f189e910de 0x80c002841d06fe 0x7fc290851f0a0a 0x1dfa002c5050a42) (w 0x210200cc7410b0a 0x1ae09c877f026e 0x147c29081e50009 0x1ffc07e81aa800b)) (q (w 0x29b44f181068113 0xe0a07ec1e101fa 0x60c0eb415586f2 0x197c09a86bc82cb) (w 0x5ba09ac26f0cfe 0x112c2fd416f812a 0x620bac3cd089a 0x6635981450286))))))))) (q (q (q (q (q (q (q (q (w 0x4940a6804d178d 0x4ac0ac80e30e82 0x1ac36941ab906e 0x6600c81ab00d7) (w 0x50c35980e51221 0x1ac16e85850e82 0x1d0402689748287 0x53c0a886b30ce2)) (q (w 0x1ac0a1877f028a 0x2d620a1c019000a 0xf8c126414f80d2 0x6442a6832b0a6e) (w 0x1f4c1418285049e 0x14f418a41518b32 0xf0c48941ab96b2 0xd6420241d7806a))) (q (q (w 0x2fea0ebc3c303ae 0xcac0eb838d096a 0x7ce062870083af 0x9320ffc4930875) (w 0x452101c24f0a5e 0x2662126c283109e 0xac514426f874a 0xbce0f284ff0656)) (q (w 0x11fa06dc1e501b5 0xf34298435b86ee 0xcc61e6833086f3 0x17f21bec3cd0bad) (w 0xf342dc438d879a 0x64e1e681928727 0x37a1a6c3cd0699 0xf3404540df879a)))) (q (q (q (w 0x6c61e681b08117 0x9d21e1c3cd1219 0xf341764275879a 0x6de1e681b685db) (w 0xc5a1e6c0e70a65 0x234417585af0bce 0x2e621e8c0990a52 0xf7e5cf82dd15ca)) (q (w 0x20e04181130d41 0x1de21f0c0ed0a2d 0xa44f743e38732 0x81402e837b11b6) (w 0x94602e837b04a2 0x2b3c301813d143d 0xebc16c851e87cb 0xdec1c18445083e))) (q (q (w 0x28bc020811a87eb 0x20d4301805f0cca 0x2640c488910796 0x18c189824f04b6) (w 0x31429382dd0fd2 0x13041d783bd0722 0x8141bd82d909ee 0xa406b8251083a)) (q (w 0x3bc079802301d2 0x2c5421d402987ea 0xfd4079820500c7 0x8c46d80290926) (w 0x110a014c37b07ea 0x167c108411b85ba 0x12c427b8625039e 0x8320c4c48d0926))))) (q (q (q (q (w 0x1f22128c225008a 0x14d212dc9a701ae 0xf443a042d98952 0xb343b8437b81a2) (w 0x1e941bd83c70aca 0x1ec416c879d0656 0x13ac12d8b770af6 0x3443a082590532)) (q (w 0xb3639580070096 0x3cc01584ff1735 0x15ec29987b10a6a 0x20942d68b77039e) (w 0x12f425180990322 0x1c02580d1059a 0x2ac34a402b8e56 0x96c14c82ab097a))) (q (q (w 0x16042be8b770f62 0x1d0412c802b0efe 0x1cac003804b01a2 0x17cc2be84a48057) (w 0x14a40f28307060a 0x7d4294425b879a 0x96c15782b90be6 0x7434a877f079a)) (q (w 0x1d040898137027e 0xac20e41f581a2 0x7d412c85b504b7 0x12c00342cd8e56) (w 0x45c01f87fd083a 0xc160ef805485b3 0x34447880ab0599 0x149436984730926)))) (q (q (q (w 0x96418242cd8e56 0xf4400343058926 0x9c42f981bb078e 0xb34182841d0a52) (w 0x3443a085250da6 0x9c639584730532 0x274c20d81fb0335 0xac20e81e105c2)) (q (w 0xae138872b04b2 0x9c4015811f0da5 0x47a015c72b04b2 0xb64369419b84b2) (w 0xc5c2f385af0336 0x14cc17581fb01ae 0x3443a081db0996 0x786167825a8337))) (q (q (w 0xc6410f87fd0a99 0x45401185af0bce 0x77c175853301ae 0x96414985290132) (w 0x7860f080d10e82 0xaec2f9819b0a99 0x78414c802b0562 0x2d8a0cdc259059e)) (q (w 0x344294830701da 0xac415d85f304b2 0x66c36982cf0056 0x1ec438e89568057) (w 0x1ed4483877f0af6 0x1f2c5b78b770ce2 0x73c0ef802d083a 0xbac076869505d2)))))) (q (q (q (q (q (w 0xa4c2948191014e 0x1b4c003802b0946 0x3443a082590336 0x4ac12c88648057) (w 0xae01581f50da6 0x37a0cdc21f041d 0xe05a80870006 0x21e389813f0d75)) (q (w 0x37e369813f0e81 0x35616381e301a9 0x12c032c3b300c9 0x78604c8286827f) (w 0x20bc208834d036d 0x6de22786e10f22 0x18620f1c3d30839 0x10341be41f58362))) (q (q (w 0x180c4c98bb8841f 0x180a12dc13917ae 0x4e45eb825b0606 0x25d401384468273) (w 0x4ac0f782dd01ca 0x156c0ac86a283df 0x5140f78019106e 0x148200cc0050272)) (q (w 0x22544984139859e 0x7b4190414581a2 0xa2a00cc4790032 0x39600c80e301ca) (w 0x945c68019143d 0x39609580e5024a 0x7b61678a7311f9 0x2caa0f7c0190515)))) (q (q (q (w 0x7ba11dc23b0d1e 0x199409581ed037a 0x5fc07286a50282 0x2c6a072c5850032) (w 0x39400c85850476 0x287c49e8b0c83df 0x5143b982690efe 0x1dcc18483290032)) (q (w 0x64095857f028a 0x8ee00c8b2a828b 0x5b600c816d143d 0x4e412dc5371775) (w 0x96e2ab825a84d3 0x5b40e481bb0efe 0x161400c81450476 0x4241368860828b))) (q (q (w 0x5b607383090062 0x6ee12082450ee6 0x6ea0e4c5610ec1 0x9a45be41bb8b0a) (w 0x1c6c06884db034e 0x75c20081b2834f 0x15fc0d38b7d0002 0x6ec38d81a50272)) (q (w 0x91412085850ee6 0x34409581450492 0x20a00cc1ef0032 0x6607280190b0a) (w 0x39400c85851635 0xe240fe88368033 0x40c0078425006e 0x32c07d80d310f2))))) (q (q (q (q (w 0x441618bf5002a 0x4ac00c824506c2 0x30c4a18076801f 0x17ca008c32901ea) (w 0x10ea03bc3090616 0x20e0688ad70a42 0x1dc56b85570875 0x3c06883090616)) (q (w 0xafc007808280ef 0x6409580770652 0x30c40c80848107 0x3a40878109035a) (w 0x640418039002a 0xe609580770652 0xec59c80230101 0xfb41258035074a))) (q (q (w 0x3d420284070b36 0x3240c78a348077 0xee07a803b006e 0x41412583a50109) (w 0x8c5bf8ad680ef 0xd4c03b8011047e 0x24c06380c3080a 0xafc3e882c50076)) (q (w 0x161400a80d10652 0xe4007812b0032 0x158c2bf823e8023 0xc2c4748a5115ae) (w 0x3c06880110612 0xafc15b81068023 0x3c00c801110fa 0x5b412081068023)))) (q (q (q (w 0xe6008800f0256 0xee0c788df01fd 0xec12f853904f5 0x424088842701d2) (w 0x24400a8031019e 0xe408380d1057e 0x904007812b0032 0xc245df40398022)) (q (w 0x4412080390606 0x4cc3b9400f801e 0x212008c82114be 0xdc064889b174e) (w 0xe0c59640398066 0x90403e8023004e 0x156c06040338066 0xcc05f84cd0077))) (q (q (w 0xe400280190256 0x4ac12080190652 0xd8400889db0266 0xce2c28019001e) (w 0xce019800f0d4d 0x2a7201cca590c05 0x190425687c100b2 0xa042ef88450c42)) (q (w 0x1aec0ed82e1049e 0x1b240cb84c50aba 0x145dc86d103ba 0x1b344ed8039083a) (w 0x34401e82990b06 0xcc1208329058a 0x641b080110256 0x180a008c585001e))))))) (q (q (q (q (q (q (w 0xc3a019c0110602 0xcc008800f1602 0x3c2ab89da8023 0x4cc35340338b0a) (w 0xe42c28a1e8073 0x2b9201cc011001e 0x4cc595803b05ba 0x3c01c89db0d4e)) (q (w 0x4601980110b0a 0x9fc50f81330c05 0x2182007c585001e 0x3c17f800504ae) (w 0x54455400f8022 0x4ac04882bf030a 0x161400788350032 0x3c00a88348023))) (q (q (w 0x4f436940338b0a 0xf9201cc77f0ce2 0xd7400b81c317ea 0x4ac01980d3080e) (w 0x161400788350032 0xce15b83e4802f 0x3c0088107106a 0x3c1f2403b8b0a)) (q (w 0x6b403340598b0a 0x145dc8a9d00cf 0x2f1c033866880ef 0x142ac8077027a) (w 0x6400b8037084a 0x5e2c2800f106a 0x6e400b825b1655 0x20d402c887d038a)))) (q (q (q (w 0xec2c2800f0032 0xb0c0198106802f 0x161400888350032 0x3c01c8017001e) (w 0x8c416400f8b0a 0x64007812b1086 0x460eb81aa801f 0x21c38d4017800a)) (q (w 0x8740e083a28033 0x156c16d40338436 0xee3f3828a8073 0x2a8a02cc0df0efd) (w 0x19e095882b037a 0x5fc0a081bd0cbd 0x3c033869f1056 0x11942f840678256))) (q (q (w 0x19e09580ef00ce 0x100a03bc9670da5 0xbd446a407d86b2 0x1084245833b0103) (w 0x4ac09a880f07aa 0x15c20e4083801e 0x21604a810a80af 0x602043cb450839)) (q (w 0x24641b8bb708ca 0x3c144812d0a42 0x19e0338836812b 0x15740a14095812a) (w 0x3c04a81c70c7e 0x55c2798074812b 0x28b4145814b00e6 0x254054800f06ca))))) (q (q (q (q (w 0x72033c0670a42 0x1ce033800f0122 0xec2b3855f17cd 0x148400e80730032) (w 0x2e4a00cc00f00ce 0x6b4009823d004e 0x4ac075811b0706 0x3c4078ab30512)) (q (w 0x156c02c403b8032 0x14007803b17f2 0x105c19680848077 0xfc415940598062) (w 0x92a033c48b0216 0xcec232846b0102 0x54c5ad406780ce 0xc4035805900ce))) (q (q (w 0x2c4096813501ce 0x3c01d80190256 0x122c04982b280e7 0x9429d407582ce) (w 0x4c040807f01fe 0x2ac03a84850676 0xc40338153080a 0x108400c812b01ce)) (q (w 0x1400e40138076 0x3c039817f0026 0x2bbc401836280eb 0x77c0f2841d0e72) (w 0x3c10c407f839e 0x25dc3638402810b 0x14179409185d2 0xe7c302864504ee)))) (q (q (q (w 0x36c2468091067a 0x10842be873f010a 0x197c1db804301ce 0x1d04330807f0c56) (w 0x1af42c0807302fe 0x6403a83d50076 0x73439c4043801e 0x24c0c6810b0ab2)) (q (w 0x10c04180b7090a 0xf542c080e70e82 0x4ac039817f00ea 0x10e01d8019001e) (w 0xcec24583c90071 0x1fba039c0290256 0x1cc00e86a70262 0xec021800f0102))) (q (q (w 0x4b40b7813480e7 0x108420b84830172 0xec007812b00e6 0x237c1e483d480e7) (w 0x64007807301ce 0x4c33840738076 0x1b4c035813b02fe 0x3c039806b80ee)) (q (w 0x3c03540738086 0x280c29d406b8086 0x46c01c407586a6 0xd5c4bb840300ea) (w 0x4d4210806b0032 0x16041eb8485001e 0xe203ac0730076 0xf5c03a803516d6)))))) (q (q (q (q (q (w 0xec24280730b02 0x39c035800f0032 0x43424540398032 0x4d42108039037e) (w 0xec039800f0256 0x4dc0a98a9c8073 0x164018817f00ce 0x4ac07380390026)) (q (w 0x4e01d80430032 0x1ac00985570039 0x3dc3334013801e 0xfc2d1841d017a) (w 0x2b401e8099024a 0x4c09580190246 0x2c39d401d829a 0x94054817f003a))) (q (q (w 0x4940918395004e 0x4ac00780ed120e 0x6400985a3083a 0xf84091401d8b02) (w 0x1e40a380a903da 0x64009800f0256 0x1ed41914025803a 0x4c00e802514fe)) (q (w 0x2eda007c00f0032 0x3b44214013859e 0x1d5a009c0130e46 0x2d6416e8029027e) (w 0x97455f4019801e 0x6420e81df12c6 0x1e7c00986cb07de 0x147c16e8bb70b06)))) (q (q (q (w 0x1f5c346401396b2 0x176c2c840198026 0x160c127879f0506 0x1e8c152800f0a9a) (w 0x34438480130d1a 0x9604c8010803b 0xecc318851f003a 0x1e8c15285830f3e)) (q (w 0x1a340688709001e 0xa43ab80190026 0x156c3d240138afe 0x127a009c0130ed2) (w 0x2341aa83850662 0x28fc45b8549011e 0x2cc05a848108fa 0x21142d5882f0c82))) (q (q (w 0x147c12782830bc2 0x6620a82a50a9a 0x107200ec2330839 0x29b420e403183aa) (w 0xee07e841c8073 0x151201ec0710839 0x11d420e404386be 0x344117816480b3)) (q (w 0x5e40bb821080cf 0xcbc1bc861a80d7 0xeb422c847e80e3 0x1d61e182ec80e7) (w 0x1de03982a70b2e 0xa3c29b88bd0971 0x20dc19581d703d6 0x1484195843b0a42))))) (q (q (q (q (w 0x10341764079906e 0x1fe0398411071a 0x1b72040c0a50231 0xc92041c1770416) (w 0x2162308463024e 0x1dfa03cc079176d 0x1ec4046c5350b02 0x161c2328a8a811f)) (q (w 0x1e404786b3176e 0x23e39580d9106e 0x187c15083f71189 0xb5c16a808f0f62) (w 0x148406b88370e56 0x24629685e8811f 0x24e5ec82d10499 0x13c0e689fd081d))) (q (q (w 0x121c24280ab06fe 0xb740c08a0b024e 0x222c5198acf012b 0x81444e81170b66) (w 0x2541d340ad976e 0xb4c20e8587015a 0x227404687ab1576 0x81439587b1176e)) (q (w 0x23c29080790226 0x11240c0408d906e 0x52413f409587b6 0x149c224846908fa) (w 0x108401b877f06ea 0x27c34a84cd0816 0x1c4415080930132 0x2340ff872b0f62)))) (q (q (q (w 0x148403c808f106e 0x332047c817011b 0x1ca2049cbb501ae 0x1e245ec40ad8a6a) (w 0x119404c80ab023a 0x287c0c088e30626 0x24c5da82dd015a 0x1e4290808d011e)) (q (w 0x124a049c08d0aba 0x1e421d838306fe 0x35c0498521011e 0x2f642af811c815b) (w 0x10ec24980ad0d5a 0x1e404780930a42 0x149c234869c815b 0xdc38d83751282))) (q (q (w 0x133433e840b0842 0x124c0568099013e 0x23429080790876 0x24c35686fb011e) (w 0xd203cc08d0aba 0x41a046c03711a6 0xa4c14a8255033a 0x1e603c8552811f)) (q (w 0x24e16e88eb0639 0xc6a03cc00f00f1 0x26c38b40ad8456 0x2b614e80ac8137) (w 0x462024c0490101 0x194430c85b71072 0x108c19240818c1e 0x1ea058c333066a)))))))) (q (q (q (q (q (q (q (w 0xad420e40b386d6 0x10ec1958bb6816b 0x2de41b852101a2 0x12a40c584190f05) (w 0x2df42b380128173 0x4e0098776817b 0x44c18a80150d4d 0x3642b1883701ae)) (q (w 0x25544fb8622802b 0x280419e80370956 0x27c2668409128a 0x1fca05fc2dd0132) (w 0xcf444e890f00be 0x1914307863d012a 0x2fc08a85b10b5e 0x72c5c58abb064e))) (q (q (w 0x34421d82dd091a 0x2eec41b8053016e 0x157400a81f3016e 0x2f406885630ad2) (w 0x17e0be8070802b 0x562c1800f0029 0xa1c14282610115 0x20da023c197008e)) (q (w 0x82428a40718052 0x1943df888b095a 0xb743078613091a 0x34441b80950876) (w 0x131403887170e36 0x14c39480b70e42 0x1c404d8005002a 0x5600a87250e36)))) (q (q (q (w 0x54249806316b1 0x23200ac0d1016e 0xd41a08037061a 0x454023811880c7) (w 0x52023c5b70bc6 0x562c28583001e 0x1d9c3b78afb0ed5 0xdc41c785268117)) (q (w 0x34430f408d8f8a 0x2de45e8be08137 0xfca05ec0150c05 0x72c22b8a0105ba) (w 0x227441b83271716 0x287c05e852100e2 0xcac05b40718afe 0x160c05e852100e2))) (q (q (w 0x20bc04a4071976e 0x34403889f2816f 0x62c3cd4015802a 0x265450040718816) (w 0x2b3a05fc1cb064e 0x58c5c580bf0776 0x5600a80bd02be 0x2f6195843b106d)) (q (w 0x15fc29080d1002a 0x562c18bb7143e 0x107205fc19d0839 0x87420e40c1842e) (w 0x31e0ef841c8187 0x1072064c1a30839 0x85420e40cb846a 0x33e109841c819b))))) (q (q (q (q (w 0x107202ec05d0839 0x67c20e404f809e 0x366118841c81a7 0x107206dc2070825) (w 0x119c20e40df90de 0x39e1038a1681cb 0x1072074c25d0839 0x29ac20e40f594a6)) (q (w 0x3ee3ff841c81ef 0x107207ec81f0839 0x81c4a34103904e 0x426581841c820b) (w 0x1072085cad50839 0x1a3c20e410d938e 0x44654b841c821f 0x1072089c9e90839))) (q (q (w 0xab420e412393a6 0x4ae3e6841c824f 0x1072096c5430839 0xea420e413195ea) (w 0x4d642e841c8267 0x107209bc3c10839 0x10f420e41398ae6 0x4f6276841c8277)) (q (w 0x107202ac0550839 0x5ec20e412f825e 0x50e2d2841c8283 0x10720a2c20707f5) (w 0x59420e40898112 0xce019841c828f 0x1072033c0670839 0x3c00a408f811e)))) (q (q (q (w 0x180a00ac5850136 0x26e00a807980f2 0x18a05bc0b70bd9 0x542a9414988aa) (w 0x3be07781548297 0x1efc14289891171 0x2b3a0a6c197108a 0x38444b811d0f6a)) (q (w 0xb74246814d0bce 0xa8413e80150876 0x72c0a188370a42 0x3c0a5809b04fa) (w 0x1a5204dc053064e 0x2f404d411d8292 0x151a04dc52104fa 0x178c3e982810406))) (q (q (w 0x4aa05ec6190c22 0x2eda095c1450656 0x16c11c409b8136 0x16e1e2818b0672) (w 0x1141db84e90739 0x62a0a1c251066e 0xfc236414b884e 0xd1c34a86d306ce)) (q (w 0x9f40a5805b078a 0x19c43d0896880b7 0x2e20a9c6d30ebe 0x187a05cc3c50666) (w 0x183c04a409b8136 0x58e16e806482af 0x5600a805300f1 0x26a029c07300e9)))))) (q (q (q (q (q (w 0x20dc290801507fa 0x52039c2cf002b 0xf7c00a40758276 0x26e55e801480f3) (w 0x95c00a413b8a3e 0x59e0ed801482cb 0x520b6c1e50029 0x3cc00a416f94aa)) (q (w 0x3ae075801481e7 0x52078c0f10029 0xb7c00a40ed81da 0x38e071801482ef) (w 0x520bdc3030029 0xb8c00a417d85ca 0x63617480148303 0x520c7c07303a5))) (q (q (w 0xc400a419d84b2 0x31e06380148063 0x520cfc3070029 0x264c00a41a38b42) (w 0x36e06d8014834b 0x5206fc0df0029 0x39400a41a792c6 0x6ae4b9801481cb)) (q (w 0x520d6c9050029 0xe400a40fb81f6 0x6ce23980148073 0x520dcc2e70029) (w 0x124400a41bb95ca 0x6fe24a8014837b 0x2d020e0c4a30029 0x132c00a41c380e6)))) (q (q (q (w 0x71e2758014838b 0x52084c1090029 0x56400a41cb94fe 0x7361f5801482b3) (w 0x520e9c5330029 0x47c00a41138226 0x48e0918014823f 0x520eac8b30029)) (q (w 0xe6c00a41db8ad6 0x7965c6801483bf 0x52093c1270029 0x1c00a41ed8702) (w 0x7be1468014800f 0x52099c1330029 0x14a400a40dd81ba 0x5ce0b9801483e7))) (q (q (w 0x520fec45b0029 0x16400a41ff8dd2 0x7de0fb801480b3 0x5209cc1390029) (w 0x15e400a42038aea 0x81e2c68014840b 0x5209ec13d0029 0x149400a42098aa2)) (q (w 0x15602a80148427 0x52097c12f0029 0x50400a421593c6 0x48609080148283) (w 0x5210bc8570029 0xf400a400b8016 0x86e1e68014807b 0x52044c0890029))))) (q (q (q (q (w 0xbcc00a403b8076 0xae0158014843b 0x52001c0730005 0x1cc1dc4015856e) (w 0x11e03980468457 0xe601c87b7020d 0x103c083835d01a9 0x5a401a819f0202)) (q (w 0x23b405788790176 0xb740be83150236 0x10fc1e7804301e6 0x31c09d809b0926) (w 0x7ba039c09b0522 0x141205fc2bb017e 0x5bc5ac40d580e6 0x20bc1ad413b80e6))) (q (q (w 0x6442568623021e 0x4f426280c1091a 0x29c45ac8b9f14b6 0x1d403981e501d2) (w 0x161c09d8215025e 0x3a60398b2d001e 0x3d2087c1770a99 0x8140338ad70196)) (q (w 0x3a42c388bd02de 0x19e0398b5901aa 0x11fc01f82fb0c1d 0x35c21c84370076) (w 0x10d41ee40cb8766 0xfc1a786171416 0xc82074c03b0246 0x8c044413b813e)))) (q (q (q (w 0xecc06580e90113 0x1e409e87710ebe 0x1aa40278bc68197 0x1e401d811305d6) (w 0x15fc5ae80cb0112 0x19c03980750a0a 0x35c01f803a80cf 0x2d62065c1150232)) (q (w 0x3c0398a9d00ce 0x1d4a033c073165a 0x16bc06580990292 0x1cbc15080590bce) (w 0x5bc5aa87010b06 0x26404f811c81d3 0x1642f385af0196 0x1c442c187410542))) (q (q (w 0x2d5428280e90ab6 0x5bc0a0807300ce 0x19c2bd8073153a 0x160c02b880e81d3) (w 0x15e0b7806701d2 0x6dc1a6820f08f9 0x20bc06584111626 0x1642f385ed0b5e)) (q (w 0x1d7c3d887410542 0x1c4437087710f22 0x1fc051837881d3 0x16bc41780cb0092) (w 0xa8402c85e70bda 0x1dbc36d87630e5e 0x3a42ad87010e9a 0x19c02b8583153a))))))) (q (q (w 0x1cc2bd8b2d00e6 0x21c407404980ce 0x19c0b785830092 0x722024c07316b2) (w 0x15e024842d00e6 0x15c0e9810d0b0d 0xa4402480d102de 0xac40f740578092)) (w 0x2fc01880cd020e 0x63 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150643533480057020530),(1,26127463994133958685521289706493861065037524942863),(2,115),(3,12281856078),(4,100957333674368742474727496),(5,864778549227036736),(6,120407194804369),(7,33),(8,15503376498),(9,128657894416490),(10,12953428125),(11,1892502),(12,4746383458970722347661785047441430),(14,132503030833198),(15,1286299),(18,15503081495),(20,1794255),(21,12281938034),(23,1917109),(24,1121496924005982254),(25,833264898251276334),(26,14228750536),(27,14564294809),(28,810741401750978606),(29,129202952192046),(30,1080993118688264238),(33,1121520566727778418),(35,1072090532207275337998464704534),(36,1035951071812632622),(39,9731956782),(41,1010265462141132823406800273433),(42,8523418179786486661166),(43,1117019166458757166),(45,616563962667712650341970739247),(46,13892706350),(47,513468638280433670),(48,15704719384),(49,116562125750425),(50,542281209981927381692559122446),(52,129208120254578),(53,166029410197518),(54,123707273224246),(55,8892393620597372199057),(56,9150593980686123450457),(57,1035951074295660590),(58,126457730220078),(59,3925101312742167678799194081404364583195639833),(60,16107061360),(61,12322780866295170981919),(62,118761551609970),(63,1010265462141227400649450840096),(64,106695672934762270240792590),(65,11142914320168420458531),(66,1040455223813562482),(68,1058472368484343854),(69,886440030384621486984829550630),(70,1040451924339040370),(71,6789226072424991047726),(72,794794079433583558814008270886),(73,71032878418063696914989170),(74,871580820128997449764218462240),(75,65289816399338940839149704),(77,15772467419),(86,11806425149669825126432),(88,1121523315506749554),(89,12323339315397743992863),(90,120408335335470),(91,794828537693303872720472760352),(92,136904701501582),(93,8265127749902600339612),(94,874053976508912225204654497830),(95,136901479964718),(96,96768433111086),(97,93469629595694),(98,120408737988662),(99,1400878),(100,127005875298350),(101,10552595981365210767382),(103,97317987409966),(104,1581239),(105,127004935774254),(106,1035951070201667630),(108,97318390079534),(109,8486331036854419079215),(110,100615649935474),(111,129758144315438),(112,11806461178467179749408),(113,10671595675),(114,100065893834798),(115,1040455772025569327),(117,14698127515),(118,1302683),(119,1058466322848145522),(120,14698143899),(121,1794203),(122,96768433020974),(123,101716235460654),(124,119858982264886),(125,129203757498414),(126,129758144102446),(127,121510666289266),(129,1044962122311065646),(130,8486331036855090610223),(131,12081004712),(132,1022418831782789166),(133,74962256293718160435380270),(135,15704875163),(136,1121523315976249390),(137,129205233991726),(141,120960977158258),(143,15772041375),(144,1302574),(145,129204562903086),(147,131953677172782),(149,1058472919918100594),(150,1085494515199189038),(151,9150620981943056924718),(152,1040432681274720302),(153,8892154900677513232430),(154,113810863341614),(155,132503232192558),(156,1058446529088340014),(157,981868285341720599),(158,131957167767598),(159,542281209981927381693565763615),(161,7464753769368126177029977337618449),(162,8671010159969080066095),(163,8671005642625155178542),(164,932357283320610930),(165,136904701501593),(166,124829338971646061747560495),(167,127008694288498),(168,127247965455200005283831830),(169,4746623651377128834870728966012954),(170,1058466322848104562),(171,1020133624843243082752113369120),(172,12953313437),(173,195611453197918226425913270294),(177,542252195762256630592366174222),(178,12148170866),(179,15772000427),(180,16711885004),(182,1925291),(183,15771983918),(185,15033655389),(186,2515308503280075556285756197109812),(189,12953559197),(190,12617859226),(191,1245208),(192,12617924762),(195,2535581007247682051848164851703840),(196,4787218187493858706623236904632334),(197,15503917263),(198,11946770586),(199,163834346438699),(201,31133529438104465258635282),(202,13208413748962376736809),(204,11031603344631304355874),(205,1360184397399375886),(206,12282388594),(207,12684992669),(209,91582698169463164836765710),(210,15772123293),(211,14698561738),(212,10588994101595125514272),(213,120409141100703),(214,106114483306650),(216,8782530966035846037480816169443342),(217,1117016964818460786),(218,36572404390318332344320032),(220,824252201572737178),(221,15772377298),(222,134155586691186),(223,103366375325810),(224,101167352037490),(225,91284894117780385517895718),(226,1058449278807416946),(227,124257230577778),(229,10671595673),(230,15772434634),(232,106393737249296278226206736),(233,100616723710066),(234,120960977617055),(235,129208119640178),(236,279794095989347741577211330592),(237,120960977551519),(238,1058472916629209118),(239,12684951709),(240,1396198901304148006),(241,127005875372078),(245,124259512238194),(246,15772123295),(247,136901547188390),(248,83566574952471),(249,12617965682),(250,7159938197743712403565036066562062),(251,100616924930162),(252,41210936217151951820151936521968410656),(254,132506923581613),(255,53801368229771473083162638),(257,106115020046450),(259,129207314604146),(260,136904835522726),(261,11142342363015744405542),(265,12282224754),(266,12148097178),(267,13892845727),(268,15705047104),(269,100616723734642),(270,131957167808626),(277,282280554353289553171869614098),(278,1916979),(283,124258908258418),(284,1040455772629549103),(289,299615645461855733345564278798),(294,16926990841650492131721238),(297,4543769840547211261093262703976465),(309,128658296512614),(311,129206845038737),(313,129208052473971),(314,8782530970267713599941270992846879),(324,1008911880251703329),(328,1917111),(331,4422040710329475402731867395538966),(340,1117015863091757145),(352,121510599155912),(356,309519165923789312967666040849),(357,1062978720179241074),(366,14698569842),(375,9150296712868308394014),(376,123705662242846),(379,123617277192009961460531234),(394,120406859235442),(400,14630977560),(405,129208120270962),(415,59822521789457141373682874577469112358),(417,15705333875),(421,134705409581170),(423,124808731189362),(431,120410819158130),(432,869298093518168209),(434,120407194779762),(436,132505379938449),(438,39881586512057762335782982190780121114),(439,136905641074802),(443,1080987069696835665),(444,224852409729030),(449,120410080493682),(457,1769969634775760968),(458,1080969473349263407),(464,1008926173902381086),(471,15436898419),(472,995408780903792754),(474,1117016966630621298),(479,1085496716705767622),(482,136904701501644),(487,136354610241650),(492,1080987069898670224),(493,12987016787981905813536),(497,100953570727747032017616910),(499,136904366006386),(507,120406858940439),(508,136904701649103),(519,120411020378226),(536,871584749101432061770966245408),(552,3579078221848289452046),(553,123159933321309),(554,117108257243250),(555,299615645461932311582196629529),(566,2398324453952106733582),(567,87421443252366),(568,2398328957002448101393),(573,537303760446339025694892982352),(583,134155586986098),(585,15705358563),(587,136355885326525),(588,8265118726203019632697),(602,14698242162),(604,128107802738802),(614,120411019985010),(619,15705161806),(623,1117020816128934038),(627,86744597003439445391958033),(634,1080993118353334442),(642,1785971),(643,11812429870),(644,131957302050988),(645,131957301805228),(648,13577312604388730609711),(649,100617461899378),(652,129207784317098),(653,1085494518957351078),(662,1042382087290659613793833115686),(666,126456119107681),(667,1058473471284396146),(672,1917083),(677,15704965174),(678,1917106),(679,16644915320),(695,37783396393906147640672288),(711,1121522765348323442),(712,12987016787981637378080),(714,14647165183078376472610),(715,15089887040847405711394),(716,3449143),(719,3547439),(725,3514649),(726,14206428078128464511811598),(727,3383583),(731,3547423),(734,3186987),(742,10551974489564368805902),(744,3481903),(753,3547447),(759,3547457),(771,3481935),(782,2941281),(793,279794095952431733781381193750),(794,1040455771018895529),(801,36573843403009611417452576),(808,3383631),(821,1035913683047817277),(851,1277980),(853,765690009562390577),(889,1085496717980852429),(911,792352958149339777467081490464),(937,8043600154838469697559),(971,8855473083357954695207),(986,10671595665),(991,3383655),(993,8855301933380122583070),(995,9150621011627119288416),(997,19647258394225192691089440),(999,1058459725644046478),(1006,3383599),(1007,11437274089914821189654),(1010,34155991763780352531103776),(1016,11437445227251558137903),(1018,8855495615104014434446),(1020,136904701657289),(1027,11806425149669892284448),(1028,1945611670450126886),(1030,132506923425937),(1041,1445681871819423758),(1042,14508844000472858901004302),(1047,3514721),(1049,1035947773276839975),(1053,23879015370789649801011222),(1058,3383607),(1059,36574286084320138514333728),(1060,36572404367797585294180384),(1061,19647073926779507122053142),(1075,279803768724034196522601160718),(1076,1589806406616612896),(1081,19647258394225192422604814),(1085,1035946675645587662),(1087,9150621011632421527616),(1089,19647110820264355939139598),(1093,3481969),(1094,34155991687204313848217632),(1097,129206576603295),(1108,13872496542762679066649),(1110,86441110935733452277014553),(1111,1116998272919207993),(1118,15772434587),(1120,15772434575),(1121,96718529974000387191210001),(1122,19647258430258388293386262),(1125,864795044317896860),(1128,10551893420373096783894),(1134,1058469622188712090),(1142,120410617782426),(1147,864776896872423488),(1166,14765744338),(1167,16926990841650492131688462),(1168,11806479192865420607517),(1173,113810125037713),(1175,2398328957001978265617),(1180,113810125045910),(1183,111225344855148633803726895),(1184,4612122915974116999197),(1195,4464548965583463874585),(1196,1121530463204868153),(1199,1069686582993772866731728175118),(1207,36573843362462369485094944),(1208,106113543643278),(1213,2292152473388800892537029227970585),(1219,14094483479),(1224,29319845686869884500394006),(1228,129206576603281),(1232,57128054056024804384047118),(1240,16926990841650492131713038),(1246,12215115830),(1249,12214558774),(1250,14631223350),(1253,15704653840),(1256,1116992773347090489),(1262,117269494144196338226946082),(1274,2398324453952576544793),(1285,126457931743382),(1303,8486511180284925698087),(1310,14631419982),(1313,1085496717980573866),(1315,12322934001327489499150),(1316,8855365002462174257199),(1317,7600923336362504347663),(1325,15436824678),(1329,36574286124867380446691360),(1336,119857237205085),(1338,9150566928848098377817),(1348,120960977551517),(1358,14631026718),(1366,7600878300365559554063),(1373,1117019159747502185),(1379,8634098664021563957402),(1387,124806650757288),(1416,8486430115490425069607),(1420,69518842685763405895426071),(1423,38219483530618670629929661365341126678),(1426,279803768724178321057532600345),(1429,15705309280),(1430,15034171488),(1432,11806425149670160719904),(1434,23878056036510077672480790),(1439,16644784248),(1452,1917146),(1453,119859653353536),(1454,14631305280),(1459,12987070831177367224352),(1468,279803768724178326555694850080),(1472,53198971783200660266270860),(1473,96722920708922994317451296),(1484,16108044400),(1487,16107913328),(1490,1053962166686457949),(1494,34154552733070276633559054),(1500,15704768542),(1501,15436873824),(1502,126457663250569),(1507,14630912016),(1508,34154552728566677006180377),(1511,986404329086156979),(1529,279803768724178326555627741209),(1534,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x45c18c803f0d55 0x16dc2ad86c10e5e 0x114c1ed86190bde 0x86c01580d705d6) (w 0x3440b78123037e 0x15ec093819d000e 0x15c06a807316b2 0x156c01540578092)) (q (w 0x35403980570ec2 0x126090800f0092 0x15e230835f0885 0xb741da81bb0925) (w 0xe202bc04900ae 0x39402b4039842a 0x2d6202cc50500af 0x32a033c16f00ae))) (q (q (w 0x12b431285b7130e 0x3040c88a5b098a 0x142c1998349153a 0x4bc0a3807501fa) (w 0x4f403c834f091a 0x164033818d00ae 0x5ac43d848a80e7 0x3fc50580af0842)) (q (w 0x1cc06788cb026a 0xec09e834f0b0a 0x5f40c680570092 0x15c5ac805900ce) (w 0x3d202bc0490b02 0x3cc02b40598a32 0x15e044805680cf 0x3c02b806716b1)))) (q (q (q (w 0xbac0e7817c80af 0x1242be805680cf 0x9cc0e940578242 0xee0b780570076) (w 0x141c28981fb020d 0xebc09c816f037e 0x1ce02b803b117a 0x1cbc3b782ab052d)) (q (w 0x42404780990ab6 0x141c03981fb02fe 0x6fc2be82eb0056 0x26c45e83af003e) (w 0x5bc02b804901a2 0x15a01dc03b01ae 0xee090803b0522 0x9c01e838316b1))) (q (q (w 0x394063803b0072 0x197c129872e8093 0x247a02bc7390e82 0x2d45ac40738132) (w 0x41c09b82010596 0x31c096817d042a 0x12601d804901ca 0x12203ac16f021e)) (q (w 0x3d2043c50501e6 0x122044c04900ea 0x21c01d803d0a82 0xec1958058811f) (w 0x74017810680b3 0x23c02c812d0112 0x12403a80870076 0x42c31a81e28093))))) (q (q (q (q (w 0x142c46e850480b3 0x7ec01380df0b0e 0x5bc06880c102fa 0x32402c834301f6) (w 0x3ec011803b0092 0x12402c80c90686 0x31c02a40758076 0x12402c8075033a)) (q (w 0x42428d40558076 0x304099801d0262 0x12402a80c9018e 0xb2432b401d8076) (w 0x1f0c36186cb0d82 0xe5a024c6cd0da6 0xd2c2aa81690762 0x142408884d501ee))) (q (q (w 0x9c0be819f03be 0x15f402783d90036 0xec01c818d00ba 0xd41a787f880ab) (w 0x5a401d807d0806 0xd141f3803480b3 0xec41cb8059096e 0x232c10080c10076)) (q (w 0x6c1ec80550622 0x15f402e804f004e 0x63401e801d0afe 0xec063803902fa) (w 0x8c05c401b810e 0xe600d803b003a 0x41c01180d30185 0xbf4434404f8076)))) (q (q (q (w 0xdb40a9805708fe 0xddc07981730092 0x3d406b821f01b2 0x15f400f86a7009e) (w 0xec01e801d0afe 0x21c01c80c70036 0xf4017401b801e 0x15ec043803b0036)) (q (w 0x6e4465401b803a 0xe606881230226 0xe41a182090205 0xc40e980bf0182) (w 0x3240f782b10066 0x8c00d803b003a 0x740f782b10066 0x48401d801b0192))) (q (q (w 0x1c443f8879c8037 0x7a40cc81c2803b 0x89c056820b1662 0x5e404186d68047) (w 0x1124544869a8063 0x291c1ed845d06d6 0xc5a019c6190c12 0x884111807705ee)) (q (w 0x179c307803980a6 0x16f40c782108077 0x6c411089dd0326 0x1e1a01ec59f00d6) (w 0x12624d849d0a22 0x1cea027c0d110fd 0x73c0d5400b8016 0x167c598820d05d6)))))) (q (q (q (q (q (w 0x1f7c34040558bde 0x2bc0eb40579622 0x27c0cb815a80b3 0x1af437e872d0e6e) (w 0x22b45888bc880bb 0x17602e867e80eb 0x2114556804b00ad 0x201c11385e71106)) (q (w 0x26406b80dc80af 0x1c00d88d1022e 0x1c00d804b000a 0xa7c37f4077800a) (w 0x1402c40838d02 0x28bc019871080b3 0x12c5d68b191066 0x1bfa019c8070bde))) (q (q (w 0x16bc019868100ea 0xce02b88070bce 0x1afc36180951539 0x201c2f6882f0066) (w 0xa2400d805900ba 0x46a019c00500f2 0x112447b8b5d01d6 0x1bf4396867f164a)) (q (w 0x1e400d86bd0e62 0x55c5174075800a 0x234459a85af1066 0x1262043c0050036) (w 0x19616e84cd00ca 0xc843a9829f1385 0x14043809900ca 0x1e400d804b044e)))) (q (q (q (w 0x1ae2032c083000a 0x1d40328675053e 0xce14480590066 0x183c0f3859700a5) (w 0x65c2d78b1f0b5a 0x1734151829b013e 0x1d04525873700ba 0x1cc437e872d0cfe)) (q (w 0xa2435e86d70e66 0x1e0401c879c80cb 0x56c51781970d16 0x183c2f3804b1106) (w 0x1c4203ac8d10b5e 0x1c14381867b0072 0x179c307806b00ea 0x23442d985af0ba2))) (q (q (w 0x19ca01cc04b1106 0xc5420580eb1282 0x1a1434a8321099a 0x1ae04c8005013e) (w 0x1c44062855b0ea5 0x6c01c800500d6 0x18a4454833e80d7 0xc5c17b85710c36)) (q (w 0x88c31286470bce 0xa144fa8047108a 0x2c443aa875f013e 0x1b643a786810dfe) (w 0x138c002806b0ea2 0xea035c50d0036 0x1d64258285108a 0x93c0a6848d03d5))))) (q (q (q (q (w 0x211454e828105ba 0x1b1435a80050076 0xee00d81970da6 0x17b4417837900a5) (w 0x274050803b0636 0x1b24369819700ea 0x19d435f86c30d72 0x6c03586b50d8a)) (q (w 0xec2bd89d08077 0x16403282890066 0x17240c740338036 0x2c7c2d681e70b2a) (w 0xa8c0f8829b032e 0x19fc525873700ba 0x1af436b87330dfa 0x248434d403b8036))) (q (q (w 0x1e5a029c71100da 0x179c029815b0b02 0x14e46880570b5e 0x15e38880c501f1) (w 0x1400d805303e2 0x27d42c08a4880a7 0x14c34086ff1622 0x164019803b0036)) (q (w 0x89c178405389c6 0x2a7202ec01b1096 0x65c02e80990126 0x14c33a86b90d92) (w 0xcc01d801b000a 0x2742029c4e300b2 0x16401d80530afa 0xce007803309c6)))) (q (q (q (w 0x9e427a8a43020d 0x7040f9816d0342 0x1419581bd038e 0x156c103872e8077) (w 0xcc002802b000a 0x8440e7821a8057 0x6140c181910622 0x1406d81c103e6)) (q (w 0xbac0f940538036 0x179c0298299062e 0x1dc2d985af0ba2 0x6c00280070096) (w 0x2dc54e405d8076 0x196002801b100e 0x1b342bd85350da1 0xec002800700ca))) (q (q (w 0x73c3e540658d86 0x1b3418882270436 0x6140c1819105d6 0x36c0e081f30af6) (w 0x174032829905de 0x6c00282890056 0x1e202ec0330076 0x179c0298299100e)) (q (w 0x1dc2d985af0ba2 0x14003801b0096 0x141038a9c80cb 0x160401d802b00ca) (w 0xae007803300ba 0x1cc06240338432 0x15345ac8011049e 0x196116863280bb))))))) (q (q (q (q (q (q (w 0x152c030829f00b9 0x135c002801b0096 0x17601982890056 0xe601c829f00c1) (w 0x6c01c809f00c1 0xa2401584d70a96 0x2ee2019c05d0066 0x1e2019c0330056)) (q (w 0x152c0f880650b02 0x6c01580050432 0x2ee4007803302fe 0xae01582910056) (w 0xce002857b0439 0x2d7401cc2dd0375 0x1ae10c805d800a 0x7ac18a824f03c1))) (q (q (w 0x3b4092406d81e2 0x11240ed400b8016 0xc8442589c480e7 0x89c00780991066) (w 0x63401f89a080eb 0x20e00d81290302 0xc845968bf31389 0x2302043c0e308a6)) (q (w 0x4a45058083069e 0x1ac03c8227001e 0x1401580330036 0x1ac00d8075010e) (w 0xac01c803300f2 0x1401c8a3d000a 0x1df43e3852c8067 0x6c3818a2f0eea)))) (q (q (q (w 0xcc2c34075800a 0xdbc4ac8b788067 0x23b401a84490582 0xe0c058811b0972) (w 0x1400d80f105ba 0x50c0e84035801e 0x1944445882f0f6a 0x17b45d28a710fba)) (q (w 0x201c5bc85e70bd6 0x2712041c3b3001e 0x61c3414087853e 0x20c04386950d1a) (w 0x1e4007801b006a 0x1ac0198b2b000a 0xd601984d70056 0x2ec0d581010249))) (q (q (w 0x46c476802d004e 0x2d6407882dd0706 0xcc01580350b1e 0x76c5ac402d800a) (w 0xe4c2ff800906d6 0x11241c383e906a2 0x2de449f8591111a 0x179c32882270766)) (q (w 0x222c02485ed105e 0x2600788070bd6 0x1c0c012c02500c9 0x6c00780050d0a) (w 0x1a0401286fe806b 0xac25480350012 0x22bc019801b00d6 0x1403c800f005a))))) (q (q (q (q (w 0x1b40cb8008804b 0x1d45ac81f9137a 0x17a442280250926 0x3c03c88070bce) (w 0x6c035802b000a 0x15ec01688af0066 0x93c17588c48013 0x75c04c811f03da)) (q (w 0x114a012c005001e 0x2f1c23e802d8f6a 0x212c2f08225105e 0x5d2019c00f050a) (w 0x255c4b78265098e 0x60201ac847036a 0x8aa024ca0b069e 0x178c3df801d032a))) (q (q (w 0x11f417c86190c1e 0x1240718a710d4e 0x3c002801b091a 0xbac3708791137a) (w 0x11f401684308093 0x27401a8049017a 0x1dc415480330132 0x1400787b10f22)) (q (w 0x6c4198a5b137a 0x15c4531402d8642 0x1dbc53a856f12ae 0x3c190802d0ab6) (w 0x144de8039004a 0x960028039165a 0x231425a82eb0355 0x2d64008824f0132)))) (q (q (q (w 0xb600780050a9a 0x26f201ac4b50355 0x244578025005a 0x752016c02b00d6) (w 0x2f3c2478035092e 0xbe2a6802f16b2 0x9401680358926 0x22bc035802b000a)) (q (w 0x1401c40098012 0xb62be8008804b 0x22c256855b1575 0x212c04e80a100be) (w 0x179c3df883314b6 0x138c03c8227100e 0x1604002801b00d2 0x22bc004806b02fe))) (q (q (w 0x26f40078025005a 0x21408d402d8056 0x2640324049800a 0x5fc0628079062a) (w 0xb4007806b000a 0x160401580f10036 0xb45ac40098012 0x1410940098012)) (q (w 0x2d62004c0090056 0x462015c0090052 0x1cbc3a0809f0352 0x1af433f86fd0e62) (w 0x1960fa8b66805b 0x1a1434386770d06 0xfe400d805b08da 0xfc00283c5011a)))))) (q (q (q (q (q (w 0x16e0c5840b0172 0x1c0438180650e21 0x6c02d86d50e0a 0x2341fc8399000e) (w 0x2e401f8005078a 0x1b0a02dc18b0816 0x19d435c83a112f6 0x102c016822700b6)) (q (w 0x62c03c808d007e 0x6c1fc83c50172 0x140048399000e 0xa4004402d8af6) (w 0x27d2032cb5d00b7 0x6c19082271066 0xe64003806d938a 0x4ec4e14075800a))) (q (q (w 0x16c03a40838ea6 0x19400280790012 0x15ec02d8a9d005a 0x6c0a2802a805b) (w 0x240028399000e 0x35c0aa872e80eb 0x65c10c8bfd0ab6 0x1d0404f80750e6e)) (q (w 0x6c35e867f0dfa 0xe64003802d115e 0x2f1a042c0050012 0x21e00d892f101a) (w 0x22bc02d806d00f2 0x1c0168075010a 0x16e00280090732 0xe6400381f10189)))) (q (q (q (w 0xe64003805b0106 0x2d6202dc0050012 0x16c249806d879e 0xb6002802d00ea) (w 0xb402dc0291539 0x3ba016c00f0012 0x20e3a08b5b000a 0x764042c24f023d)) (q (w 0x2e7c1908833053e 0x1c4de80750036 0xb401480050732 0x15ec04180898012) (w 0xae015802d0012 0x24e2041c08900c9 0xcc04c808981da 0x16045dd8b3f082a))) (q (q (w 0x6c01c83211066 0x1d401588af005a 0x1940028399000e 0xb44de80830012) (w 0x140048399000e 0x14015806c8013 0x3c03a80090926 0x2406880588013)) (q (w 0xb62bf80088057 0x28f459f82a502b5 0xc8400d809f1066 0x344015802d004a) (w 0x115c36140338012 0x19d435f86c90da2 0x160c03c802b0066 0x15c01680050012))))) (q (q (q (q (w 0x161400480d1000a 0x1614004402b8012 0x2d640b18b2a8067 0x196135879c80b3) (w 0x142c1805900f1 0xac00d804b0012 0x2ee4019802b09ae 0x344095402b8056)) (q (w 0x16ac0014033800a 0x93400c85b10bc2 0x1b840a889b10506 0xa94127809f0f22) (w 0x18459585650ab2 0xcc009854f0a9a 0x15fc2c284a900e2 0x2ee4002802b0012))) (q (q (w 0x15c004802b0066 0xe00480d1000a 0x27c2a480470c8d 0xc8426282a5082a) (w 0x2eec0148a5b167e 0x1e4001802d0036 0x14004802b0b06 0xac02d80090b0a)) (q (w 0x24068800500ae 0x142c1821c8007 0x190a02bc0090057 0x2cb426282a5082a) (w 0x296c59f832108a6 0x56401c8583173e 0xb402b8009000a 0x6435940578006)))) (q (q (q (w 0x184595854f0f22 0xc0ac80110132 0x4c2ac802d000a 0xbc249800900ae) (w 0xc068802d00ae 0x242c28009000a 0xb61d588928033 0xa017c0d700cd)) (q (w 0x6400480d1137a 0x2044af4003801e 0x1d7c02583b304ea 0x89c3c886e10ee2) (w 0xf6c2bb88728013 0x12c1d980811066 0x6c0048a3d044e 0x1e45ae8003084e))) (q (q (w 0x2654e8b2d000a 0x73200cc0050439 0x5242028373069e 0x140ff88250132) (w 0x15e00d82270006 0x123419e80471011 0x5241f3807d0132 0x1045e387cf00c6)) (q (w 0x20cc52d8057007e 0xc21380050036 0x244e2800500f2 0x2602e8019004a) (w 0x2a7200cc0d71321 0x20ea004c0250012 0x73419e8a3d06d6 0x75c0a2809901ce)))))))) (q (q (q (q (q (q (w 0x94002832b0036 0x242023c00503ba 0x1403c4057898a 0x20cc02b8a5a80b3) (w 0x6c59f82a1100e 0x1644e28b5d000a 0x260128009008e 0x6140c1821b0621)) (q (w 0xaf40f9810502da 0x140ce80030036 0x242c380478076 0x28f202bc57b0013) (w 0xa1c2ef860700f6 0x93c26885370322 0x411b836b020e 0x39c19e8401039a))) (q (q (w 0x7f400d81d70132 0x2401280050656 0x8e401289c500ae 0x6002801b0656) (w 0x137c083850300dd 0x12c430e807e80b7 0x101c19e805f06f2 0x1400184e3006e)) (q (w 0x38417b807e80c3 0x130c29685e90c22 0x1dc403085010a3a 0x19e00286db0ec6) (w 0xf407082630039 0x12c431285ef0bc6 0xdc203833d00be 0xc15084e30036)))) (q (q (q (w 0x45a00ec791000a 0x16c40708211005e 0x130c29685e90b9e 0x156c00e85010a3a) (w 0x296c0d7824700ce 0xda405280a30096 0xc0ad809908aa 0xa842388bc7000a)) (q (w 0x66a017c01b1066 0x6c280851d0346 0x1b6c3b18060806f 0x59401b801d0ab6) (w 0xda401784df00b6 0x26405180a508aa 0x11c4025815b178e 0x2cb44198a5b147a))) (q (q (w 0x2cfc1508003000a 0x945ae89c50036 0x7602b80010012 0xdcc01f833d0311) (w 0x140437987cf077e 0x11c404c8bc70292 0xc00d82a1010e 0x271452d8b3f000a)) (q (w 0x945ae801b1066 0x7402b80010012 0x13a000c025153a 0x7dc0b385030e3e) (w 0xae415781c715ae 0x17442f380530532 0x1dc02585b30b5e 0x15ec00380030036))))) (q (q (q (q (w 0x400480050076 0x15f4000c025153a 0xa840258bac8013 0x1e44198b3f147a) (w 0x1a4002801b0b02 0x240008005004a 0x7601289c500ba 0x2eb2017c3c91331)) (q (w 0x10459f88330542 0x6c03c802f178e 0x742c0800500d2 0x4004802500ba) (w 0x2a72004c025138a 0x26004801d804a 0x2d7421080ab0999 0x59c0e282010e3e))) (q (q (w 0xabc0d98ad703ee 0x179c02982990572 0x12c2d985af0ba2 0x14003800300ee) (w 0x74023803b0036 0x600780010012 0x1e426b813f0035 0xc002814b05ba)) (q (w 0x11da003c57b1656 0xb7448e81a70716 0x1c24980050086 0x18c41d84d68013) (w 0xe0c476833d06d6 0xc21382dd081e 0x1424980430036 0x1400480eb07ee)))) (q (q (q (w 0x2d62003c001000e 0x1e00380098002 0x1c00ec0011771 0xcf40598ac6800f) (w 0xa1c0c884bf0976 0x16c42d985990c0e 0x3cc25c824f11a2 0x4404c802909ae)) (q (w 0x42a680050036 0x45ac8005018a 0x124c00283ce8023 0x2400380110002) (w 0x41484007803a 0x122003c00f000e 0x1c5ac800981e6 0x15f400340118002))) (q (q (w 0x2d640088493079e 0x1ca000c001000a 0x18641f1847f06d6 0x11411380550c12) (w 0x2d6459589cb0776 0x1405481d6800f 0xd92008c0010006 0x7600180050152)) (q (w 0x46008800116b2 0xbe000892b0005 0x25a006c00d0005 0x109c2c78407177a) (w 0x57400280a90396 0xde0ae82170006 0x8a01dc0010006 0x19ac13389bd032e)))))) (q (q (q (q (q (w 0x167c5c183190062 0x1f9430c849b0bde 0x40e5801b08fe 0xe42298b2d0006) (w 0x138c00080030396 0x4401d8395000a 0xddc011c06b0036 0x1403c80110076)) (q (w 0x401680228063 0x8e00280790062 0xecc26282a11119 0x28f452d8b3f138a) (w 0x2c113800d165a 0xc0ae802f00b2 0xb6008801b0002 0xb2011c0230b0d))) (q (q (w 0x440008003006e 0xbe0118b58805b 0x86426b80071731 0x8c016802f0052) (w 0x1e00780010036 0x8e001804d08dd 0x114411402d8002 0x2cfc51e88331186)) (q (w 0x2d74017cbc7044a 0x15ec00d8039137a 0x1c0168001000a 0x15ec003402d8022) (w 0x4008802d006a 0x2a40444007800a 0x3c00380010006 0x2e0b0800a800f)))) (q (q (q (w 0x1a008c00500d1 0x214424402d8afa 0x344e28833167e 0x4400d8059044e) (w 0xc00080070016 0x1c008809a801b 0xc401789c48063 0x6c001800b001a)) (q (w 0x40038011005a 0x1a006c0070b02 0x14003814f0012 0x93c11388488013) (w 0x2e642a5854f032e 0x2c2be80650a9a 0x1c00080030036 0x1c2c08009001a))) (q (q (w 0x40038161042e 0x372003c00f0006 0x400380a701da 0x15fc000c003000a) (w 0x41c18f8b80800f 0x5f40d680270042 0x3cc25a81a70406 0x40b8800505ba)) (q (w 0x139c46840098006 0x135c5cc89cb07ee 0x3cc002801b1772 0xddc0128013001e) (w 0x2600085830012 0x1dc2005c02b0001 0xf6c228808108f6 0x2cb452d8a3d0766))))) (q (q (q (q (w 0x1a9c51e804b167e 0x24003801b08a6 0x1c0bd81a4800f 0x2c54e800500f2) (w 0x160c00780010012 0x219c5cf40078002 0x114c5968bc71066 0x2e00d800101a2)) (q (w 0x296c41982290485 0x4068801b178e 0x240038b58801b 0x1a004c01d000f) (w 0x2a400b40118046 0xfc00580070006 0x1c0ac800312e2 0x3c00880090002))) (q (q (w 0xa4003c0010b06 0x6b404c80188013 0x5b422a83ab0fea 0x2a74137899900a2) (w 0x1400380010006 0x24596800908a6 0x41a005c00916b2 0x1400f80150406)) (q (w 0x2c0bd83610002 0x1600780010006 0x4004803316b1 0x104006400b800e) (w 0x2f1c59f8b9f0776 0x1400d8a9d165a 0x2c00480010afe 0x85a002c0010b06)))) (w 0xc003800502be 0x85850002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h69 h95 h107 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574500 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1120 82),(R u107 Z2211 107),Z3670⟩,⟨Z402,(R (R Z1363 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3928⟩,⟨Z713,Z1528,Z2782,Z4040⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u128 (R u127 Z3298 127) 128),Z4141⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1184,(R u107 Z2256 107),Z3789⟩,⟨Z520,Z1401,(R u98 (R u82 Z2577 82) 98),Z3949⟩,⟨(R Z772 u111 111),(R u128 Z1648 128),Z2946,Z4059⟩,⟨Z952,(R (R Z1984 u47 47) u55 55),Z3341,Z4159⟩⟩,⟨⟨Z308,Z1222,(R Z2324 u111 111),Z3858⟩,⟨Z601,Z1436,(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨Z788,(R u107 Z1777 107),Z3071,(R Z4078 u126 126)⟩,⟨(R u82 Z1007 82),Z2041,Z3495,(R u82 Z1007 82)⟩⟩,⟨⟨Z353,(R u18 Z1290 18),Z2356,Z3906⟩,⟨(R u69 Z646 69),(R (R Z1495 u95 95) u125 125),Z2699,(R Z4015 u126 126)⟩,⟨Z810,(R u98 Z1837 98),(R u63 (R u61 Z3136 61) 63),Z4124⟩,⟨Z1064,(R u107 Z2093 107),Z3578,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3688⟩,⟨(R u1 Z417 1),Z1369,(R u128 Z2478 128),Z3933⟩,⟨Z718,Z1538,(R Z2801 u126 126),Z4045⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3317,Z4146⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1192,Z2262,Z3800⟩,⟨(R u107 Z545 107),Z1411,Z2594,Z3955⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1653 u95 95),(R (R Z2960 u123 123) u125 125),Z4063⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3397,Z4163⟩⟩,⟨⟨Z318,Z1228,Z2329,Z3865⟩,⟨Z611,Z1442,Z2656,Z3975⟩,⟨Z792,(R (R Z1795 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),Z4097⟩,⟨(R u82 Z1011 82),Z2046,Z3521,(R u82 Z1011 82)⟩⟩,⟨⟨Z380,(R u82 Z1316 82),Z2364,Z3913⟩,⟨(R u69 Z653 69),(R (R Z1499 u95 95) u125 125),Z2710,Z4024⟩,⟨Z815,Z1850,(R u63 (R u61 Z3140 61) 63),Z4128⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3616,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1155 u31 31) u55 55),Z2240,Z3760⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2525,Z3937⟩,⟨Z723,(R Z1552 u126 126),(R (R Z2881 u55 55) u64 64),(R Z4049 u126 126)⟩,⟨Z917,(R u98 Z1943 98),Z3324,(R Z4151 u126 126)⟩⟩,⟨⟨(R u69 Z275 69),Z1211,Z2275,Z3828⟩,⟨Z565,Z1424,(R (R Z2620 u55 55) u59 59),Z3959⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),Z2990,Z4070⟩,⟨(R u18 Z972 18),Z2016,Z3463,(R Z4167 u126 126)⟩⟩,⟨⟨(R u69 Z330 69),Z1260,Z2333,Z3881⟩,⟨Z615,(R u61 Z1454 61),Z2680,Z3979⟩,⟨Z796,(R u34 Z1813 34),(R u128 Z3115 128),Z4106⟩,⟨Z1038,Z2055,Z3540,Z1038⟩⟩,⟨⟨Z389,(R u82 Z1325 82),(R Z2378 u126 126),(R Z3917 u126 126)⟩,⟨Z660,Z1503,Z2736,Z4029⟩,⟨Z820,Z1880,(R u61 Z3184 61),(R Z4132 u126 126)⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3620,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1179 u95 95) u119 119),(R u107 Z2252 107),Z3764⟩,⟨Z512,Z1394,(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u128 Z2900 128),Z4055⟩,⟨Z936,Z1958,Z3333,Z4155⟩⟩,⟨⟨Z287,Z1215,(R u61 Z2296 61),Z3832⟩,⟨Z594,Z1428,(R (R Z2641 u119 119) u123 123),Z3964⟩,⟨Z784,(R u98 Z1739 98),(R Z3012 u126 126),Z4074⟩,⟨(R u82 Z997 82),Z2025,Z3488,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 Z340 69),Z1274,Z2343,Z3900⟩,⟨Z621,(R u61 Z1467 61),Z2694,Z3993⟩,⟨Z806,(R u98 Z1827 98),(R u63 (R u61 Z3126 61) 63),Z4110⟩,⟨(R u69 Z1057 69),Z2061,Z3560,(R u69 Z1057 69)⟩⟩,⟨⟨Z398,(R u82 Z1332 82),Z2435,Z3922⟩,⟨Z702,Z1514,(R (R Z2752 u119 119) u125 125),(R Z4033 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,Z3197,Z4137⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3637,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1121 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3680⟩,⟨Z403,(R (R Z1364 u31 31) u59 59),(R u128 Z2473 128),Z3930⟩,⟨Z714,Z1529,Z2783,Z4041⟩,⟨(R u82 Z906 82),(R u34 Z1912 34),(R u128 (R u127 Z3299 127) 128),Z4142⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1187,(R u107 Z2257 107),Z3791⟩,⟨Z524,Z1402,(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1650 128),Z2947,Z4060⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3352,Z4160⟩⟩,⟨⟨Z309,Z1224,(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z605,Z1437,Z2647,Z3972⟩,⟨Z789,Z1778,(R (R Z3092 u59 59) u64 64),Z4079⟩,⟨(R u82 Z1008 82),Z2042,Z3496,(R u82 Z1008 82)⟩⟩,⟨⟨Z374,(R u18 Z1293 18),Z2357,Z3908⟩,⟨Z647,(R (R Z1496 u95 95) u125 125),Z2700,Z4017⟩,⟨Z811,(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63),Z4125⟩,⟨(R u69 Z1065 69),Z2096,Z3579,(R u69 Z1065 69)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u55 55),Z2223,Z3745⟩,⟨(R u1 Z423 1),Z1370,(R Z2483 u111 111),Z3934⟩,⟨Z719,Z1540,(R Z2805 u126 126),Z4046⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3318,Z4147⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1200,Z2265,Z3813⟩,⟨(R u107 Z548 107),Z1413,(R (R Z2615 u55 55) u59 59),Z3956⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4064 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),Z2011,Z3437,(R Z4164 u126 126)⟩⟩,⟨⟨Z320,Z1230,Z2330,Z3866⟩,⟨Z612,Z1444,Z2670,Z3976⟩,⟨Z793,Z1799,(R u128 Z3108 128),(R Z4101 u126 126)⟩,⟨(R u82 Z1012 82),Z2047,Z3525,(R u82 Z1012 82)⟩⟩,⟨⟨Z382,(R u82 Z1319 82),Z2368,Z3914⟩,⟨Z654,Z1500,(R u61 Z2720 61),Z4025⟩,⟨Z816,Z1852,(R u61 Z3149 61),Z4129⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3617,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z185,Z1161,Z2241,Z3761⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3938⟩,⟨Z724,Z1606,(R (R Z2883 u55 55) u64 64),Z4050⟩,⟨Z924,(R u98 Z1948 98),Z3325,(R Z4152 u126 126)⟩⟩,⟨⟨(R u69 Z276 69),Z1212,Z2276,Z3829⟩,⟨Z588,Z1425,Z2623,(R Z3960 u126 126)⟩,⟨Z781,(R u98 Z1735 98),Z2994,Z4071⟩,⟨(R u18 Z973 18),Z2019,Z3464,(R u18 Z973 18)⟩⟩,⟨⟨Z334,Z1262,Z2339,Z3895⟩,⟨Z616,(R u61 Z1456 61),Z2681,(R Z3980 u126 126)⟩,⟨Z797,(R u34 Z1814 34),(R u128 Z3116 128),Z4107⟩,⟨(R Z1048 u5 5),Z2056,Z3542,(R Z1048 u5 5)⟩⟩,⟨⟨Z391,(R u82 Z1328 82),(R Z2379 u126 126),Z3918⟩,⟨(R u69 Z664 69),Z1504,(R (R Z2747 u119 119) u125 125),Z4030⟩,⟨Z826,Z1881,(R u61 Z3185 61),Z4134⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3632,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1180 u95 95) u119 119),(R u107 Z2253 107),Z3774⟩,⟨Z513,Z1397,(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u128 Z2903 128),Z4056⟩,⟨Z941,(R (R Z1979 u47 47) u55 55),Z3335,Z4156⟩⟩,⟨⟨Z288,Z1216,Z2307,Z3847⟩,⟨Z595,Z1429,(R (R Z2642 u119 119) u123 123),Z3965⟩,⟨Z785,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3013 u126 126),Z4075⟩,⟨(R u82 Z998 82),Z2031,Z3489,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1282 u73 73) u81 81),Z2344,Z3901⟩,⟨Z622,Z1479,Z2695,Z3997⟩,⟨Z807,(R u98 Z1828 98),(R u63 (R u61 Z3127 61) 63),Z4111⟩,⟨Z1058,Z2062,Z3572,Z1058⟩⟩,⟨⟨Z399,Z1337,(R (R Z2456 u47 47) u64 64),Z3923⟩,⟨Z703,Z1515,Z2753,Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),(R u69 Z1893 69),(R u128 (R u127 Z3295 127) 128),Z4138⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3639,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1126,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3683⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),(R u128 Z2475 128),Z3931⟩,⟨Z715,Z1532,Z2789,Z4042⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u128 (R u127 Z3300 127) 128),Z4144⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1190,(R u107 Z2258 107),Z3792⟩,⟨Z529,Z1404,(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1651 128),Z2958,Z4061⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3359,(R Z4161 u126 126)⟩⟩,⟨⟨Z310,Z1225,(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z606,Z1439,Z2652,Z3973⟩,⟨Z790,(R u107 Z1780 107),(R (R Z3093 u59 59) u64 64),Z4083⟩,⟨(R u82 Z1009 82),Z2043,Z3505,(R u82 Z1009 82)⟩⟩,⟨⟨Z377,(R u18 Z1297 18),Z2359,Z3909⟩,⟨Z648,(R (R Z1497 u95 95) u125 125),(R u61 Z2708 61),Z4018⟩,⟨Z812,(R u98 Z1840 98),(R u63 (R u61 Z3138 61) 63),Z4126⟩,⟨(R u69 Z1069 69),(R u107 Z2102 107),Z3613,(R u69 Z1069 69)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1153 u31 31) u55 55),Z2235,Z3756⟩,⟨Z471,Z1375,Z2488,Z3935⟩,⟨Z720,(R Z1548 u126 126),Z2859,Z4047⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3319,Z4148⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1202,Z2267,Z3823⟩,⟨(R u107 Z557 107),Z1421,(R (R Z2616 u55 55) u59 59),Z3957⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4067⟩,⟨(R (R Z969 u67 67) u81 81),Z2013,Z3445,Z4165⟩⟩,⟨⟨(R u69 Z328 69),Z1234,Z2331,Z3868⟩,⟨Z613,Z1446,Z2673,Z3977⟩,⟨Z794,(R u34 Z1802 34),(R u128 Z3109 128),Z4104⟩,⟨Z1021,Z2052,Z3536,Z1021⟩⟩,⟨⟨Z385,(R u82 Z1322 82),Z2370,Z3915⟩,⟨(R u69 Z658 69),Z1501,Z2732,Z4027⟩,⟨Z817,Z1866,(R u61 Z3182 61),Z4130⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3618,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z187,Z1167,Z2242,Z3762⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),(R Z3939 u126 126)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4051⟩,⟨Z926,(R u98 Z1950 98),Z3327,Z4153⟩⟩,⟨⟨(R u69 Z281 69),Z1213,(R u61 Z2284 61),Z3830⟩,⟨Z590,Z1426,Z2630,Z3961⟩,⟨Z782,(R u98 Z1736 98),Z2995,Z4072⟩,⟨(R u18 Z983 18),Z2020,Z3465,(R u18 Z983 18)⟩⟩,⟨⟨Z335,Z1265,Z2341,Z3896⟩,⟨Z617,(R u61 Z1457 61),Z2682,Z3983⟩,⟨Z804,(R u34 Z1815 34),(R Z3121 u123 123),Z4108⟩,⟨Z1051,Z2058,Z3543,Z1051⟩⟩,⟨⟨Z392,(R u82 Z1329 82),(R Z2380 u126 126),Z3919⟩,⟨(R Z667 u73 73),Z1510,(R (R Z2748 u119 119) u125 125),Z4031⟩,⟨Z829,Z1886,(R u61 Z3186 61),Z4135⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3633,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1181 u95 95) u119 119),(R u107 Z2254 107),Z3784⟩,⟨Z515,Z1399,(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨Z752,(R u128 Z1645 128),(R Z2908 u119 119),Z4057⟩,⟨Z948,(R (R Z1982 u47 47) u55 55),Z3337,(R Z4157 u126 126)⟩⟩,⟨⟨Z293,Z1217,Z2309,Z3848⟩,⟨Z596,Z1430,(R Z2643 u119 119),Z3966⟩,⟨Z786,Z1746,(R Z3016 u126 126),Z4076⟩,⟨(R u82 Z999 82),Z2039,Z3491,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1285 u73 73) u81 81),Z2345,Z3902⟩,⟨Z631,Z1481,Z2696,Z4009⟩,⟨Z808,(R u98 Z1829 98),(R u63 (R u61 Z3128 61) 63),Z4112⟩,⟨(R u69 Z1059 69),Z2063,Z3575,(R u69 Z1059 69)⟩⟩,⟨⟨Z400,Z1341,(R (R Z2458 u47 47) u64 64),Z3924⟩,⟨Z705,Z1516,Z2755,Z4035⟩,⟨(R u18 (R u1 Z840 1) 18),(R u69 Z1894 69),(R u128 (R u127 Z3296 127) 128),Z4139⟩,⟨(R u82 Z1115 82),(R u107 Z2200 107),Z3641,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1129,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3684⟩,⟨(R u1 Z411 1),(R (R Z1367 u31 31) u59 59),(R u128 Z2477 128),Z3932⟩,⟨Z716,Z1534,(R Z2800 u126 126),Z4043⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R u128 (R Z3316 u126 126) 128),Z4145⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1191,(R u107 Z2259 107),Z3794⟩,⟨Z544,Z1406,(R u98 (R u82 Z2587 82) 98),Z3954⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1652 128),(R (R Z2959 u123 123) u125 125),Z4062⟩,⟨(R Z965 u81 81),(R (R Z2009 u111 111) u119 119),Z3395,Z4162⟩⟩,⟨⟨Z317,Z1227,(R (R Z2328 u111 111) u125 125),Z3864⟩,⟨Z607,Z1440,Z2655,Z3974⟩,⟨Z791,(R u107 Z1789 107),(R (R Z3094 u59 59) u64 64),Z4093⟩,⟨(R u82 Z1010 82),Z2044,Z3517,(R u82 Z1010 82)⟩⟩,⟨⟨Z378,(R u18 Z1299 18),Z2362,Z3912⟩,⟨(R u69 Z652 69),(R Z1498 u125 125),(R u61 Z2709 61),Z4019⟩,⟨Z814,(R u98 Z1841 98),(R u63 (R u61 Z3139 61) 63),Z4127⟩,⟨(R u18 Z1077 18),(R (R Z2115 u73 73) u97 97),Z3614,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z1154 u31 31) u55 55),Z2236,Z3758⟩,⟨Z472,Z1381,Z2513,Z3936⟩,⟨Z721,(R Z1551 u126 126),(R (R Z2880 u55 55) u64 64),Z4048⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),Z3321,Z4150⟩⟩,⟨⟨(R u69 Z244 69),Z1210,Z2269,Z3826⟩,⟨(R (R Z559 u67 67) u73 73),Z1423,(R (R Z2619 u55 55) u59 59),Z3958⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2965,Z4069⟩,⟨Z970,Z2014,Z3460,(R Z4166 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),Z1235,Z2332,Z3872⟩,⟨Z614,Z1447,Z2679,Z3978⟩,⟨Z795,(R u34 Z1803 34),(R u128 Z3110 128),Z4105⟩,⟨Z1023,Z2053,Z3539,Z1023⟩⟩,⟨⟨Z386,(R u82 Z1323 82),(R Z2376 u126 126),Z3916⟩,⟨(R u69 Z659 69),Z1502,Z2733,Z4028⟩,⟨Z818,(R Z1877 u5 5),(R u61 Z3183 61),Z4131⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3619,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1177 u95 95) u119 119),(R u107 Z2250 107),Z3763⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3940⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u128 Z2899 128),Z4053⟩,⟨Z935,Z1955,Z3328,Z4154⟩⟩,⟨⟨(R u69 Z282 69),Z1214,(R u61 Z2286 61),Z3831⟩,⟨Z593,Z1427,Z2636,Z3963⟩,⟨Z783,(R u98 Z1737 98),Z3001,Z4073⟩,⟨(R u18 Z986 18),Z2021,Z3467,(R u18 Z986 18)⟩⟩,⟨⟨Z336,Z1268,Z2342,Z3897⟩,⟨Z618,(R u61 Z1466 61),Z2693,Z3987⟩,⟨Z805,(R u98 Z1826 98),(R u63 (R u61 Z3125 61) 63),Z4109⟩,⟨Z1053,Z2060,Z3559,Z1053⟩⟩,⟨⟨Z395,(R u82 Z1331 82),(R Z2381 u126 126),Z3920⟩,⟨Z680,Z1513,(R (R Z2750 u119 119) u125 125),Z4032⟩,⟨(R u18 (R u1 Z833 1) 18),(R u69 Z1887 69),(R u61 Z3187 61),Z4136⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3635,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1182,(R u107 Z2255 107),Z3787⟩,⟨Z518,Z1400,(R u34 (R u18 Z2561 18) 34),Z3946⟩,⟨(R Z771 u95 95),(R u128 Z1647 128),Z2912,Z4058⟩,⟨Z950,(R (R Z1983 u47 47) u55 55),Z3339,Z4158⟩⟩,⟨⟨Z300,Z1218,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z599,Z1432,(R (R Z2645 u119 119) u123 123),Z3969⟩,⟨Z787,(R Z1770 u43 43),(R Z3017 u126 126),Z4077⟩,⟨(R u82 Z1000 82),Z2040,Z3493,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1287 u73 73) u81 81),Z2354,Z3903⟩,⟨(R Z643 u5 5),Z1490,Z2697,Z4011⟩,⟨Z809,(R u98 Z1836 98),(R u63 (R u61 Z3135 61) 63),(R Z4113 u126 126)⟩,⟨(R u69 Z1063 69),(R u107 Z2091 107),Z3577,(R u69 Z1063 69)⟩⟩,⟨⟨Z401,Z1349,(R (R Z2459 u47 47) u64 64),Z3925⟩,⟨Z707,Z1527,Z2778,Z4038⟩,⟨(R u18 Z890 18),(R u69 Z1898 69),(R u128 (R u127 Z3297 127) 128),(R Z4140 u126 126)⟩,⟨(R u82 Z1119 82),(R u107 Z2205 107),Z3644,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
