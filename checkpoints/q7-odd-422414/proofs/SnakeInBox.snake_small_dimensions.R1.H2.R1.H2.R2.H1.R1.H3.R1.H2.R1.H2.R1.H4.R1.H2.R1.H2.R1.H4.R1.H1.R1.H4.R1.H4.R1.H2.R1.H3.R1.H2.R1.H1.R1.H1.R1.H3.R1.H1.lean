import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136349106503696) (lf 155655) (lf 155655)) (lf 819750800968704134) (lf 6241755211) (lf 139104127639725)) (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 8855446076609906966672) (lf 1693423836756607032)) (node (lf 17044108140563) (lf 16443220149) (lf 121510733373595) (lf 3359023)) (node (lf 121508719730843) (lf 1532079) (lf 15705358563) (lf 3228003))) (node (node (node (lf 10134610055) (lf 119857237147676) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 1695823) (lf 13577380161131920359472)) (node (node (lf 96217938911367) (lf 138553901154406) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688721) (lf 16309182611) (lf 139104597410012)) (node (lf 1253401) (lf 31339772813337) (lf 68725718556701) (lf 3277113)) (node (lf 10551960965571011592206) (lf 13893181639) (lf 1908841) (lf 3539307))) (node (node (node (lf 5033287691) (lf 136350046027806) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 53331750412365) (lf 1666395090623021106)) (node (lf 114910844559501) (lf 32439284424723) (lf 1728711) (lf 3195139)) (node (lf 50031738724379) (lf 33539064422427) (lf 139103322218653) (lf 3211591)) (node (lf 88521357631641) (lf 15638012103) (lf 136905372803241) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 123157785346106) (lf 86321394720907) (lf 86321394720907)) (lf 90673421238059478307651596) (lf 114912858316945) (lf 13724936103172250435636)) (node (lf 10403094675) (lf 1089971177462849682) (lf 16711852185) (lf 3522845)) (node (lf 120409073885339) (lf 33539064504349) (lf 70925010313297) (lf 3473755)) (node (lf 12081004712) (lf 129206509478091) (lf 129207784521898) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 1035927981531652230) (lf 7315628109) (lf 132507057627309)) (node (node (lf 87420906365067) (lf 138552290541646) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510351) (lf 63228026200147) (lf 16712016057)) (node (lf 30238650327047) (lf 31339772698647) (lf 120960977617050) (lf 3506479)) (node (lf 8117288054694580748428) (lf 1433759) (lf 57731273482279) (lf 3408231))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 12322848423588720623630) (lf 132506789224625)) (node (node (lf 6420178585566483398790) (lf 138555109113976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524493969) (lf 6241820755) (lf 1139544861982818492)) (node (lf 84122774184073) (lf 66524279021593) (lf 123709890977997) (lf 3473723)) (node (lf 720663361889681550) (lf 15503843527) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 9597722763) (lf 1490998) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 44535523123217) (lf 134156727894194)) (node (lf 7674638247921714299016) (lf 11289668611578937106450) (lf 14094483606) (lf 3326211)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3359055)) (node (lf 123705863954585) (lf 1908937) (lf 1925227) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 132506252353743) (lf 139104664576213)) (node (lf 12013723795) (lf 4094074931) (lf 16711753881) (lf 3490079)) (node (lf 120407194820747) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3244381)) (node (lf 56628540153895) (lf 129206375243915) (lf 62129722712109) (lf 83572547584016)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 13758980237) (lf 1135037413930401964)) (node (node (lf 96216999387271) (lf 136354072559706) (lf 96216999387271) (lf 96216999387271)) (lf 11745452199) (lf 1522279351851835410) (lf 68727329366077)) (node (lf 10671562903) (lf 1396146674501730326) (lf 53332555817045) (lf 3277107)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 92918464454791) (lf 102265185058846) (lf 92918464454791) (lf 92918464454791)) (lf 58827831877675) (lf 114912858267791) (lf 132506722107568)) (node (lf 7600842271574514024582) (lf 132503030800529) (lf 1745107) (lf 8658067577)) (node (lf 10268876937) (lf 136901614297269) (lf 121510733455517) (lf 3309885)) (node (lf 53328528793629) (lf 1035941177416278150) (lf 13282196222757367775272) (lf 3457393))) (node (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (lf 1053944579064422538) (lf 62128917192781) (lf 2007157)) (node (lf 1204243) (lf 102816485367955) (lf 1843401) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 12685107355) (lf 9298167940976408625308) (lf 3539279)) (node (lf 123705863938193) (lf 50033081294923) (lf 1630362445917274154) (lf 3219847))) (node (node (node (lf 25839664226311) (lf 1835104) (lf 25839664226311) (lf 25839664226311)) (lf 15906349229) (lf 123709085556881) (lf 139104664330421)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 51133398212635) (lf 3227941)) (node (lf 6862900449933387776138) (lf 103916399599773) (lf 15101206689) (lf 3375457)) (node (lf 10847144907794660253702) (lf 129207314768011) (lf 68727060930605) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 15906611405) (lf 62129454063665)) (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 133605361361107) (lf 14020102025498824769596)) (node (lf 12282159251) (lf 100617327796375) (lf 68725718605853) (lf 3424567)) (node (lf 17044242358287) (lf 56630151028807) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 900812294652559497) (lf 123155906297886) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831861259) (lf 114363102478478) (lf 63228563054643)) (node (lf 114908697059469) (lf 32439284441139) (lf 2007253) (lf 8658034785)) (node (lf 32437673631771) (lf 1116994424628740264) (lf 139103322218709) (lf 3227973)) (node (lf 18143888220177) (lf 7047094345) (lf 132506789404841) (lf 3391859))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 53331750363153) (lf 68727329415221)) (node (lf 5570224147) (lf 133602945163411) (lf 1646745) (lf 3211535)) (node (lf 102814874558611) (lf 12550824091) (lf 6376087631) (lf 3342675)) (node (lf 160532187676712) (lf 58829979607051) (lf 129758144512202) (lf 3473789))) (node (node (node (lf 25840603750411) (lf 1982578) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349391) (lf 132505178546321) (lf 1135043461982617780)) (node (lf 99516339658901) (lf 16443154611) (lf 12765570287955624935450) (lf 3211559)) (node (lf 8043618172539877081226) (lf 139100905906333) (lf 194620672491619) (lf 3490145)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 139104396091627) (lf 123154966773776))))) (node (node (node (node (node (lf 141838208024582) (lf 138548129792016) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981531660455) (lf 7315497035) (lf 130307900154029)) (node (node (lf 43433863536647) (lf 126457662455886) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899384334) (lf 8855446076609906933904) (lf 1693423836756508728)) (node (lf 17044108140551) (lf 16443154581) (lf 120410684874907) (lf 3408175)) (node (lf 121506840682637) (lf 1532063) (lf 16242229475) (lf 3309923))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 44535523106831) (lf 132507057856721)) (node (node (lf 113810124955783) (lf 136355146301546) (lf 113810124955783) (lf 113810124955783)) (lf 11215841098488869093392) (lf 133605361344659) (lf 139104597409980)) (node (lf 31338296188951) (lf 66524279136309) (lf 105180088500219139439820828) (lf 3359035)) (node (lf 10805829787) (lf 127007486189767) (lf 66528037642343) (lf 3178861))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 62127843434573) (lf 134706483716307)) (node (lf 114910844690577) (lf 63225878470707) (lf 1728663) (lf 3227907)) (node (lf 32437673615379) (lf 32439015923739) (lf 139103053717661) (lf 3342663)) (node (lf 88521357631633) (lf 13490512009) (lf 1080992019110232232) (lf 3342709))) (node (node (node (lf 95117487743115) (lf 126456320278586) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 123709085573321) (lf 139104933028083)) (node (lf 12013707411) (lf 1089973376486105234) (lf 16711950537) (lf 3359007)) (node (lf 102815008776339) (lf 68723570860085) (lf 53332555735073) (lf 3490139)) (node (lf 1368103) (lf 113813212455051) (lf 1941613) (lf 3473791)))) (node (node (node (node (lf 9799024774) (lf 123155503644696) (lf 9799024774) (lf 9799024774)) (lf 1384489) (lf 14027432139) (lf 139104127393965)) (node (node (lf 96216999387275) (lf 123159932829786) (lf 96216999387275) (lf 96216999387275)) (lf 11879702695) (lf 63227623530515) (lf 136905574121656)) (node (lf 10256632912558071889926) (lf 30239992635415) (lf 120960977551514) (lf 3522863)) (node (lf 8117414157133615939732) (lf 102266796621982) (lf 1612345848116297798) (lf 3424615))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 12322848423588720590862) (lf 132506990739664)) (node (lf 7600842263877932630150) (lf 132503030849705) (lf 7852433491) (lf 1139544861982818492)) (node (lf 10268893333) (lf 11511025036863824265240) (lf 139103322218715) (lf 3506491)) (node (lf 1318945) (lf 13893165191) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 62128917192783) (lf 134156727763122)) (node (lf 7674638256168252850316) (lf 11289920813158069854226) (lf 1843413) (lf 3350935)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 9298167940976811344028) (lf 3408207)) (node (lf 123705863954577) (lf 1646729) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 123709085573265) (lf 139104664576181)) (node (lf 12013756563) (lf 7852171315) (lf 1117015867118911640) (lf 3522847)) (node (lf 120409073901723) (lf 11658900734476825231388) (lf 12987084341976450596896) (lf 3293533)) (node (lf 30239724199943) (lf 129207314800843) (lf 68726792478797) (lf 85771570872336)))) (node (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 14832771277) (lf 1135039063399170220)) (node (node (lf 113809185431687) (lf 138553095848026) (lf 113809185431687) (lf 113809185431687)) (lf 11745452175) (lf 14698586323) (lf 68726792364093)) (node (lf 10268893319) (lf 1396146124410372118) (lf 53332555817037) (lf 3309875)) (node (lf 1302559) (lf 1745101) (lf 128108608643271) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 1294366) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488267) (lf 113813078204559) (lf 1085497268139327664)) (node (lf 44531361898509) (lf 797232803100295312) (lf 14832804051) (lf 8658067569)) (node (lf 10805780617) (lf 101717107875993) (lf 139103053766861) (lf 3350935)) (node (lf 18144022437905) (lf 1646665) (lf 13282196226605859799080) (lf 3482023))) (node (node (node (lf 11476787339) (lf 128655075131446) (lf 11476787339) (lf 11476787339)) (lf 1417261) (lf 53331750395921) (lf 68727597867123)) (node (lf 1812111379) (lf 133603213615283) (lf 2040033) (lf 3514795)) (node (lf 87421711769747) (lf 103916399648939) (lf 6510338139) (lf 3162451)) (node (lf 123705863905425) (lf 58829979639883) (lf 1630361895557480490) (lf 3375485))) (node (node (node (lf 25840603766799) (lf 1884262) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 132505178579089) (lf 1135043461982863540)) (node (lf 86321931657363) (lf 12416622771) (lf 50033349713947) (lf 3260709)) (node (lf 8043618172539944263826) (lf 139100906021037) (lf 123709823778976) (lf 3408225)) (node (lf 10847144912192706764806) (lf 1053962173398221003) (lf 13429734148749316948012) (lf 1179664)))) (node (node (node (node (lf 9597689991) (lf 102265050841116) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 14832738445) (lf 13577380161132188991568)) (node (node (lf 96217938911371) (lf 136354475212896) (lf 96217938911371) (lf 96217938911371)) (lf 26941189365777) (lf 133604958691475) (lf 14020102025498287898684)) (node (lf 10671546503) (lf 12282290327) (lf 68725987057749) (lf 3506487)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 1044962122311188646) (lf 3441003))) (node (node (node (lf 1138699) (lf 126454441230366) (lf 1138699) (lf 1138699)) (lf 10994736881380184383498) (lf 114363102445710) (lf 1666395641519816786)) (node (lf 97317584773263) (lf 63225610018867) (lf 1745045) (lf 8657969249)) (node (lf 50029859676187) (lf 1531963) (lf 123709890928797) (lf 3260741)) (node (lf 53328528777241) (lf 5436416009) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 13624500363) (lf 1523770) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 62128917192721) (lf 68727597867093)) (node (lf 3422773267) (lf 133603213598867) (lf 2039961) (lf 3211543)) (node (lf 120407060603027) (lf 12550758555) (lf 6376087583) (lf 3359067)) (node (lf 1417385) (lf 12175328513094859710474) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 43432789794827) (lf 2031736) (lf 43432789794827) (lf 43432789794827)) (lf 26941189316623) (lf 132506252353681) (lf 2039929)) (node (lf 117108525703317) (lf 12685090997) (lf 12765570287405265141786) (lf 3326247)) (node (lf 51131384569883) (lf 851282596235411612) (lf 194621209362531) (lf 3514795)) (node (lf 127005875364007) (lf 1053962173398212746) (lf 132507057873101) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 1035923583082487942) (lf 6241787981) (lf 139104396091597)) (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 8855446076609772716176) (lf 16712114409)) (node (lf 30238650343447) (lf 1499191) (lf 120960977617098) (lf 3440943)) (node (lf 121508719763613) (lf 1499311) (lf 16242262243) (lf 3342691))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 43435743043599) (lf 132507057856689)) (node (node (lf 113811198697607) (lf 138554169589866) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 1089990970819895442) (lf 139104597278908)) (node (lf 10330428900450345598996) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 10805829775) (lf 15503794375) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 5033385995) (lf 1425454) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 53331750412361) (lf 133605898215603)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 1630359) (lf 3260675)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 139103053652125) (lf 3162443)) (node (lf 123705863954589) (lf 1712329) (lf 1117020816129196200) (lf 3252619))) (node (node (node (lf 112709673787531) (lf 128655343566906) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 132505178595529) (lf 136905641320661)) (node (lf 14161191059) (lf 1482805) (lf 15101141145) (lf 3408159)) (node (lf 120407194820755) (lf 33539064438813) (lf 12987084341976450695248) (lf 3539291)) (node (lf 30239724216359) (lf 129207314784459) (lf 68727060930667) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 14832738507) (lf 1135039063399415980)) (node (node (lf 113809185431691) (lf 128657491050586) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 63228026183699) (lf 2072701)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 120410617757850) (lf 3244337)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 1612345848116297766) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 138548935098396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747504683) (lf 12322848423038629232654) (lf 132506990739632)) (node (lf 7600842271574581174410) (lf 132503030849681) (lf 7852499029) (lf 1056863)) (node (lf 10805780631) (lf 11511308765289616048152) (lf 123709890977949) (lf 3522875)) (node (lf 18144022470681) (lf 127007486173319) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (lf 837765199746654346) (lf 53331750412305) (lf 1099011914909499570)) (node (lf 7674638256168252850312) (lf 11289920815357093109778) (lf 2040021) (lf 3416479)) (node (lf 50031738707987) (lf 12685107379) (lf 9298167940976811278492) (lf 3457359)) (node (lf 88521223381137) (lf 15638012041) (lf 1630362445917470794) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1687630) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 132505178595473) (lf 139104933028053)) (node (lf 14161240211) (lf 4094107701) (lf 1794139) (lf 3178789)) (node (lf 120409073868947) (lf 103916399665309) (lf 15101305041) (lf 3342685)) (node (lf 56628540203047) (lf 120410416439435) (lf 68726792478765) (lf 86871082516496)))) (node (node (node (node (lf 2617434119) (lf 138548666662936) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 15906513101) (lf 1974385)) (node (node (lf 96217938927759) (lf 126458870415456) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 16309199059) (lf 14020102025498824900700)) (node (lf 12282175639) (lf 12282388647) (lf 68725987057755) (lf 3359031)) (node (lf 18144022454295) (lf 14228750536) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 110511187435657) (lf 113260301500446) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 114363102478534) (lf 1990771)) (node (lf 44533509398543) (lf 1080961229026328744) (lf 16443416787) (lf 8658067553)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 121510733389981) (lf 3547567)) (node (lf 53328528793625) (lf 5436416071) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (lf 3288703019) (lf 62127843418129) (lf 66528306159669)) (node (lf 1812127763) (lf 133602810945683) (lf 1843353) (lf 3547567)) (node (lf 87421711769739) (lf 103916399648923) (lf 6510338127) (lf 3277139)) (node (lf 1008894837821505688) (lf 50033081278475) (lf 130307900137643) (lf 3391869))) (node (node (node (lf 43432789811215) (lf 1917034) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 132506252353737) (lf 1117027414004367540)) (node (lf 99516339626131) (lf 12685058227) (lf 12765570287955625001034) (lf 3309861)) (node (lf 8043618172539944263818) (lf 139100906021021) (lf 1859683) (lf 3440993)) (node (lf 127005338443943) (lf 981897982156300426) (lf 13429788191944845393964) (lf 113259361976336)))) (node (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 15906480269) (lf 13577380161132188991536)) (node (node (lf 113810124955787) (lf 138553498501216) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688749) (lf 16309248211) (lf 139104664395965)) (node (lf 12282224791) (lf 828762948696850582) (lf 68725987057741) (lf 3522871)) (node (lf 10551960966121102983182) (lf 1468216364308684806) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 113813011087502) (lf 1666395641519816754)) (node (lf 97316510998665) (lf 63225878454323) (lf 16443482325) (lf 3162371)) (node (lf 32437539397651) (lf 33539064487979) (lf 139103322218701) (lf 3293509)) (node (lf 53328528777233) (lf 14027399367) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 7453250302387237781643) (lf 113262180548666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 123709085573325) (lf 68727597867061)) (node (lf 5570256915) (lf 837769598330101906) (lf 16711950549) (lf 3522841)) (node (lf 102814874558603) (lf 846779546229620890) (lf 6375989279) (lf 3391835)) (node (lf 1482921) (lf 12175328519691929477130) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 43433863536651) (lf 2064508) (lf 43433863536651) (lf 43433863536651)) (lf 25841409253391) (lf 8855446076609906966728) (lf 1693423836756607080)) (node (lf 954862087250813074) (lf 16443187381) (lf 121510733439179) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 1135011022429913260) (lf 194621209395299) (lf 3539297)) (node (lf 127005338427527) (lf 1679437) (lf 132507057873069) (lf 128652524994576))))) (node (node (node (node (node (lf 1204359) (lf 1245208) (lf 1204359) (lf 1204359)) (lf 1035927981128999046) (lf 7315529805) (lf 139104396091565)) (node (node (lf 81605370651179753903570950) (lf 131955220676686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11879702699) (lf 1728595) (lf 16712114361)) (node (lf 30238650327059) (lf 31339772796951) (lf 990912328639266970) (lf 3457327)) (node (lf 6936696433977169445004) (lf 1499295) (lf 1892455) (lf 3359079))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 12322848423588720623686) (lf 132507057660081)) (node (node (lf 113811198828687) (lf 136355548954736) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 1744981) (lf 139104060407996)) (node (lf 10330428900450345598984) (lf 66524279136281) (lf 123709890978005) (lf 3440955)) (node (lf 10671579279) (lf 13490512007) (lf 62129454243881) (lf 3309933))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 62127843434569) (lf 134156727894226)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 14161600663) (lf 3293443)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3342667)) (node (lf 88521357598865) (lf 15638077641) (lf 1117024664621220008) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 131953878499386) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 114912858284177) (lf 136905641320629)) (node (lf 10403111059) (lf 3825639475) (lf 16711950489) (lf 3473695)) (node (lf 102815008776331) (lf 68723570860077) (lf 12987084341976450695200) (lf 3178845)) (node (lf 56628003282983) (lf 120410282221707) (lf 62129722712141) (lf 3539327)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 15906480331) (lf 1080994218401956012)) (node (node (lf 87420906365063) (lf 131956025983066) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 1522266157712302098) (lf 68727329366109)) (node (lf 10268893331) (lf 1396146674501828630) (lf 1810525) (lf 3162419)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 114912858300559) (lf 132506990543024)) (node (lf 7600842271574581174406) (lf 132503030833297) (lf 6241820693) (lf 25636634718)) (node (lf 10268893321) (lf 101717107974297) (lf 139103053766869) (lf 3178813)) (node (lf 18144022470673) (lf 15503777927) (lf 13282160193960348811304) (lf 3408241))) (node (node (node (lf 13624254603) (lf 123157516910646) (lf 13624254603) (lf 13624254603)) (lf 1053937981860438154) (lf 62127843434513) (lf 133605831098546)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 1745049) (lf 3449251)) (node (lf 50031738707979) (lf 12685107371) (lf 9298154428528259072156) (lf 3490127)) (node (lf 123705863938201) (lf 1663051) (lf 1630362445917470762) (lf 3187075))) (node (node (node (lf 1171471) (lf 1785946) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 132506252353741) (lf 139104933028021)) (node (lf 14161436819) (lf 7852204085) (lf 51133398278171) (lf 3195173)) (node (lf 120409073868939) (lf 139100906021045) (lf 15101304993) (lf 3318163)) (node (lf 56628003266567) (lf 129206509461643) (lf 68727060930637) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 14027432077) (lf 62129722695729)) (node (node (lf 113810124972175) (lf 128657893703776) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 14295916691) (lf 14020102025498824900668)) (node (lf 10671546515) (lf 12282388631) (lf 53332555816989) (lf 3408183)) (node (lf 18144022421519) (lf 1630279) (lf 127558852821190) (lf 3359083))) (node (node (node (lf 900812294652502150) (lf 119857371365406) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026554891) (lf 936862535504150670) (lf 64329148424243)) (node (lf 97316511015053) (lf 1466419) (lf 1810645) (lf 8658034801)) (node (lf 1269787) (lf 833265998702641304) (lf 139103053766813) (lf 3178821)) (node (lf 53328528793617) (lf 7047028807) (lf 132506789404873) (lf 3539313))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 4094009387) (lf 62128917192777) (lf 68727329415253)) (node (lf 3422740499) (lf 133603213631667) (lf 2040009) (lf 3383707)) (node (lf 120407194837147) (lf 12550824107) (lf 6510338079) (lf 3293523)) (node (lf 1008894837821472912) (lf 58829174300683) (lf 129207851638955) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 1966192) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 123709085524113) (lf 1135041812513849524)) (node (lf 117108525670547) (lf 12148170901) (lf 12765570287955625000986) (lf 3326245)) (node (lf 8043618171440365453450) (lf 139100905971869) (lf 63229100089443) (lf 3473761)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 13429788193594314162220) (lf 119856431841296)))) (node (node (node (node (lf 13355786375) (lf 113260167282716) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 8707854109071898132620) (lf 13577380161132188794928)) (node (node (lf 113811198697611) (lf 128658296356966) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688745) (lf 14698569875) (lf 139104127525053)) (node (lf 12282159239) (lf 1515577) (lf 68725987057693) (lf 3211577)) (node (lf 10551960966121102950414) (lf 1468229558448218118) (lf 127008761233574) (lf 3506539))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 1712209) (lf 1666395641519685682)) (node (lf 114908697043081) (lf 63225475784723) (lf 16443416725) (lf 3187075)) (node (lf 32437539397643) (lf 33539064487963) (lf 123709890863261) (lf 3342661)) (node (lf 53328528744465) (lf 1646791) (lf 136905372803273) (lf 3228021))) (node (node (node (lf 42333143965709) (lf 119859250413626) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 132505178595533) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 1089973376620331187) (lf 15101239449) (lf 3244315)) (node (lf 120407060603019) (lf 1548349) (lf 1843297) (lf 3440987)) (node (lf 1482925) (lf 120410416455883) (lf 1062978719843958954) (lf 3408255))) (node (node (node (lf 25840603750407) (lf 119860592590926) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417126) (lf 8265082710607389065360) (lf 13872528070710125199416)) (node (lf 1237015) (lf 12685058197) (lf 121510733439131) (lf 3457325)) (node (lf 121506840682651) (lf 1532087) (lf 133606435250403) (lf 3162467)) (node (lf 127005875298439) (lf 5436448843) (lf 139104127639757) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ae3f982a11089 0x10e2456c3c50729 0xa02457c43d077a 0x1f743c348b180e6) (w 0x1b8e3ee86e29167 0x66a45ac7cb0e09 0x14c05448b78296 0x22ee23084389173)) (q (w 0x1f2c3e448bd8132 0x23062bf8596917f 0x1c02461c4d90729 0x1f2c3ba48c58fba) (w 0x19f23bac56b0f92 0x1b8c3b847c98b46 0x1aba464c19f118f 0x1f1a465c6d70fb6))) (q (q (w 0x1f743ed48cd8fba 0x23463578771119f 0x22cc3e348d38ad6 0x23562d187c90b16) (w 0x1bd246bc7dd0e45 0xe340ec873d0ede 0x1e36368878c91b3 0x233c3e348db8b22)) (q (w 0x1c5246ec6af119f 0xfac28248cd919a 0x238610e85c691bf 0x22b2471c49d0a09) (w 0x239621d88ad8816 0x239e23084670729 0x1baa474c0eb0c9d 0x8ac2ed48eb8daa)))) (q (q (q (w 0x1ce43e287a491db 0x9fa477c38d0bea 0x190c2ec48f183da 0x231646287ac91e7) (w 0x1f9a3f2c7e50d5d 0x1bae37586af0daa 0x23d638387b30dcd 0x23de22d81bf0ad5)) (q (w 0x10f247cc14b0339 0x8d414048e591ca 0x23f616d800a91f7 0xb2c37687cf0e1d) (w 0xbf433c470f83b2 0x19741b1869691ff 0x16b430e49018d62 0x117c1ca4903853e))) (q (q (w 0x241e47a819c920b 0x24260da8105033d 0x21f2485c2f305b9 0x243643788710a56) (w 0x1772487c5f90c55 0x12c445649118bf2 0x142c28485731227 0x1da43e28738922b)) (q (w 0x192a3b4c523071a 0xdd442d49178cc6 0x1f5c3b9491990fa 0x1dec3bc491b8faa) (w 0x1d363d9874c923b 0x1c243a7c77b0e9d 0x1b3e3678718923f 0x2a490c8c70ad1))))) (q (q (q (q (w 0x24960ad892382be 0x1dc43adc7dd0eb5 0x24a6369872a924f 0x1b94495c7d70e49) (w 0x24a64948762925b 0x24be0ac815d0015 0x24c60a981550015 0x1aba499c3a90869)) (q (w 0x11742b947e18fc2 0x139426f83950a7a 0x14f429c8394926b 0x24e61f6886c926f) (w 0x24ee29983df0a15 0x1c1a49ec4cf1185 0x240b9493f8da2 0x11741ca417382ea))) (q (q (w 0x2a4a0c86d02eb 0x25160b2894382d2 0x1eda38dc6d30e35 0xc4a3dbc6210daa) (w 0x1f8a38dc6e90e36 0x1c1e35787070f66 0x1b5438549478506 0xe524a5c2831293)) (q (w 0x1f5c3ea494d8a66 0x1b4e36986e8929f 0x76438f87d10ddd 0x254639b838c8dd3) (w 0x1b2e0ec86cb0ded 0x10f237bc3ed0a15 0x2740054953898e 0x91c2ee495590da)))) (q (q (q (w 0x255e3318648848f 0x1d224acc57f0bb5 0x256e3b887498fba 0x1d724aec475126d) (w 0x1ac443d495f8fae 0x258e1d0843a92c3 0x15ca4b2c6b710f5 0x21dc1ca893708de)) (q (w 0x25a63a686e692cf 0x25ae35a86b11135 0x21ea4b6c6050c5d 0x1c624b7c8710d72) (w 0x10341ca4719916a 0x22d622e8573086a 0x163a4b8c3ed0a09 0x15dc41e49738b46))) (q (q (w 0x25de29a818892eb 0x25e610c821d0c61 0x18bc31683c70b89 0x20ec09c882492f7) (w 0x1bac0cf482590c6 0xf141e4863092fb 0x260636887b092ff 0x260e02c85dd0b09)) (q (w 0x208c44e85191115 0x99413885dc930b 0x26263ee8796930f 0xeb421d498b8f8e) (w 0xda411a8348931b 0x26463e587ba931f 0x14c06247278e4e 0x178c3164993809a)))))) (q (q (q (q (q (w 0x265e1d5802c932b 0x2a4ccc4930729 0x10ea4cdc11b022e 0x1c64186499d887e) (w 0x1c661618235050a 0x1bb44cfc7cf0d79 0x8dc4d0c1d90006 0x194c42049a3845e)) (q (w 0x1ee63eb87b8934b 0x210a4d3c2350509 0x1af400149a5934a 0x253c3d746bd8d7e) (w 0x1ebe329863e8d7f 0xe52381c7d70e05 0x39c00549a988ca 0x1b5439649ab8042))) (q (q (w 0x1cb62ba85d88dab 0x16424d6c3270d01 0x235c3e949af83da 0x15c02c85e09363) (w 0x26d61f5843c9367 0x26de02980550bc1 0x26e622d82a10c41 0x176a4ddc5a30d05)) (q (w 0x194435049bd8bf2 0x27062fc86a0937f 0x14144a6c52f1299 0x271625c86749387) (w 0x26fa4e3c1ed0e31 0x1a924dfc63b0bc6 0x272e28789c98ca2 0x1ca44e6c7b30f39)))) (q (q (q (w 0x1a9c18086a0939f 0x274e161834693a3 0xd224eac2350ba1 0x1e624e7c5d1139e) (w 0x15dc2e949d78fae 0x276e2f186a693b3 0x17343dd87cb0f35 0x1b541a247bb8c76)) (q (w 0x277e2db862a93bb 0x1e62462c8c50501 0x7b418647038e06 0x278625e86a68f33) (w 0x1d4e39b87cf0ea5 0x1d124f1c6510d01 0xfac28647458f9e 0x26ee35689ba93cb))) (q (q (w 0x250a4f3c5e50d35 0x27a6282850b01da 0x21ea4f5c62b10ed 0x1a9c43e49ed864e) (w 0x17441af83690bc6 0x132c1ca49ef8692 0x27ce26483a113e3 0xfb41ef800b093e)) (q (w 0x27d6419855b10de 0x2c2ad83ed10dd 0x27de08e81191066 0x27d64fb838713e9) (w 0x15744fbc3871065 0x27d44fdc86d13f3 0x27de2ab89f693eb 0x27cc4fec4b10729))))) (q (q (q (q (w 0x27d443849ff89a2 0x10ec43649f593ee 0x132425888ad13f2 0x27d401180270056) (w 0xac011843d13eb 0x127428649f793f6 0x28062f2861e93f7 0x10f23c5c7cb0f15)) (q (w 0x118c4a047cb8752 0x14a42854a0390da 0x10d424983a1072a 0x281e0288438940b) (w 0x124c0058a03140a 0xe52502c86d093e 0x14a421b8a098742 0x282e286897100a2))) (q (q (w 0x1412506c5290729 0x14a42824a0f8a4e 0x464509c9f31423 0x282e5078a0b0016) (w 0x28145058a0f1405 0x155c2ad887110de 0x27e443683871066 0x20724fac9f513ee)) (q (w 0xe2410449f786d2 0x282e2658a0293f3 0xac2644a158842 0x12dc1ca4a17804e) (w 0x286e20983c51433 0x20cc50b89450a19 0x154c2ab8a1d90de 0x285650a8a1f90e2)))) (q (q (q (w 0xe52510c0a70871 0x156c4378a0f1422 0x288421a88330742 0x24cc50f89f50412) (w 0xac21b4a0f942a 0x28545078a1f8046 0x15742ac8a1c941f 0x10d2507ca0f10da)) (q (w 0x28c4aa4a158742 0x156c419495590da 0x2814104886f1442 0x21b45018933143e) (w 0x28162658a0f13ea 0x21f250ec4d10729 0x1944329835f0d4a 0x1f1c3928681068e))) (q (q (w 0x1c5438b86d70d9a 0x5ac42d82c3061a 0xc9c294850b026e 0x1344403887b072a) (w 0x78c35684d509a6 0x20cc26589f51092 0x21bc24e88790aba 0x1b365078a050ab2)) (q (w 0x2554436802b0879 0x155c4198555093e 0x1b34438855310de 0x104c5044715941e) (w 0x1c544f48439087a 0x20cc24f849312aa 0x15542ab886f10da 0x283c36688710aa6))))))) (q (q (q (q (q (q (w 0x1c561ef89f08d9b 0x155c2ad887110de 0xe8410483891066 0xac36689f50752) (w 0x15be2b785088e2f 0x124c00583e70729 0x8241d2856f093e 0xac4a281a90712)) (q (w 0xe5429385088e4b 0x266c1f389f9074a 0x21bc4a28725098e 0x15542ac883310e2) (w 0x27d438b886d0aba 0xec238bc02b0d9a 0xac2198725877e 0x27e6206850893d3))) (q (q (w 0x27a41d284cb072a 0x21c44378165093e 0x15742aa85591066 0x10cc02a886d0016) (w 0x1c5e366802b0e2e 0x1574438871510d9 0x132408b88330aae 0x1c5638b86cd093e)) (q (w 0xe541f085850b2d 0x132410e84a1092e 0x20cc053899b0402 0x21bc2ac855b10da) (w 0x2c38b89f50e2a 0x21c24f4c6cd00aa 0x283e2a98a0589a2 0x1344419855710e1)))) (q (q (q (w 0x21bc24f84c9022e 0x2c38b89e9141e 0x8224f4c6cd00aa 0x8264fa89e9052a) (w 0x21c414aca0b0875 0x21bc2ac855310da 0x2c10487170e2a 0x27a61e2843a8e2b)) (q (w 0x21b4502c5551409 0x82438b871513d2 0x21bc2a988708e2b 0x21b421d83ed08c6) (w 0x82438b86cd140a 0x24e44374a058e2a 0xa5249cc5530aaa 0x82438b82958842))) (q (q (w 0x1b3438a893910e2 0x21bc1f389f08413 0x24e44388a050ab2 0x21b238ac6cd0e2a) (w 0x285a104c7150412 0x10ec10486cd1226 0x1c5610480230e2e 0x211443a80770e31)) (q (w 0xc9c1f287f310b6 0x21ec0e583830712 0x6a443c8807072a 0x127426a84d109a6) (w 0x78c50b84930a06 0x8c36689f51092 0x15744198209004e 0x1564437855510e2))))) (q (q (q (q (w 0x27aa104c71510da 0x1f1c34189bb0b42 0x1e5c4f746cd8dae 0x88c2e247158e46) (w 0x21dc38bc62b0c5e 0x1e742e885e30bca 0xda41a487290da2 0x1c6625c83948da3)) (q (w 0x1c8e43881a30ae5 0xf7c43781730aa6 0x21b42ac886e8e53 0x28723cbc3e107ca) (w 0x155443889bb8996 0x27fc43849eb90da 0x27ac1f5886f0aa6 0x1c8c41949eb8f2e))) (q (q (w 0x1034436855d0aaa 0x103420587290816 0x155c4a288328e47 0x27cc43884c90756) (w 0x1c8c1fb83f90a06 0x1322391c9eb00b2 0x140c49287298756 0x27c60e2857293df)) (q (w 0x103420588711066 0x21bc1fc85530ab6 0x20cc2ae886c93eb 0x1644fa815713de) (w 0x5ac41949ef93d6 0x16443683fb0aba 0x2816394800a93eb 0x283e02c850302da)))) (q (q (q (w 0x21bc2ad83831065 0x27bc39189f5141e 0x167c439472393d6 0x1e5c43a8585138e) (w 0x130443d8395064e 0x1dc43c84d309a2 0x2114424849d0926 0x1fcc403856f10b6)) (q (w 0x7241c18389070e 0x21c443781a90396 0x15742aa85591066 0x265a2b7c7230412) (w 0x127c1ca800b0796 0x1e5e1ef83ed0926 0x265e1ca84b70a11 0x8243cb84c9077e))) (q (q (w 0x15bc43683df0e46 0x27ae27183948f2f 0x1b5c35087c713c5 0x1b4438a832710fa) (w 0x134c1d4823510f6 0xf840a0843b10ea 0x201c206840b081e 0x216c4228849103a)) (q (w 0xe1c0e281c913fe 0x13440d483830712 0x154c2ad88711066 0x15bc436879710de) (w 0x15be1e786ad0e46 0xe3c1c981a51169 0x15bc2ad88330866 0x26ea368c86f13fe)))))) (q (q (q (q (q (w 0x1b4636886d787be 0x21bc419849f12a9 0x132438ac5530aae 0x108421986d110e2) (w 0x6942b946d18ade 0x132425884fd115a 0x21c42ae88330ade 0x21b42ac886f0aaa)) (q (w 0x27e44dd44fd8da2 0x944a2800b093e 0x20cc2b7805509fa 0x21bc2aa88710aba) (w 0x13f6368886d0ab2 0x160c4e385e110e9 0x1dc193824d10e6 0x211442481db0b3a))) (q (q (w 0xe241c380390452 0x25140b5802d10b6 0x1fcc41981a902d2 0x15c450184710aba) (w 0xe3c43c84fd0412 0x68c2854039900e 0x21b42ae883309fa 0x13f401c84370ae6)) (q (w 0x8d442d403990f6 0x157421a886c82d7 0xe42b981a51066 0x26ec27e84d509a6) (w 0x142a104c49d0926 0x157441984fd034e 0x127401c82091406 0x124c4dd84d309aa)))) (q (q (q (w 0x8262ee88748073 0x10f201cc0390991 0x127c436883312aa 0x21c426485550aae) (w 0x10d201cc4fd0072 0x10f44aa84971406 0x21b427e855310e2 0x21bc2ad88330ab2)) (q (w 0xe5201cc4c90072 0x13241e2856f8966 0x21b421a80390826 0x14a44dd46d189fa) (w 0x21c43cbc86f0e47 0xe436885550ab2 0x2c0768a128073 0x13f421c802500a2))) (q (q (w 0x1412368c86f0072 0xe443784c109fa 0x149e2938a0c916b 0x20cc4a283a7116a) (w 0xe4368886d0aba 0xe1c42446d190de 0x1b443cb850a938f 0x10e2368c4fd10de)) (q (w 0x21b427e8573034a 0x1b442ad88330ab2 0x15d42ed88748f2f 0xa142c8822b046a) (w 0xc9c36687010f0e 0x134c20c880710f6 0x1bc0f689bb09aa 0xe1c21c885b1092))))) (q (q (q (q (w 0xe41cb86ad0706 0x156c4198a21108a 0x1564436893310e6 0x1ab63cb84fd0da2) (w 0x156445a46cd9416 0x1ab63568a1b0d9a 0x1432366ca1b0a15 0x251436684390e2a)) (q (w 0x13f42ab88330756 0x1554436855310de 0xe6356803910e2 0x266c49c809d12a5) (w 0x155443685571066 0x5a4286803910e2 0x155c419899b1272 0x21d227ec03910e2))) (q (q (w 0x1b3643986ad8aee 0x10da368c72309f9 0x132c4dd894107be 0x39c005802909a2) (w 0x1574284886d1356 0x13f401c899b1066 0x1b4428440298da2 0x13f402c850489fb)) (q (w 0x1732014c6d10052 0x130c01c44fd937e 0xf8c21b40298052 0x21c443684c51376) (w 0x15644aa899b0aa6 0x21bc2ad8833022e 0x21c450580390052 0xa443785590aa6)))) (q (q (q (w 0xe64e685d08053 0x187a0bac46302e9 0x11a421a4463918a 0x1c063db870a8da3) (w 0xe34001899f0e6d 0xae416089a08e17 0x1cde18086788e2b 0x15ca3c3c4750729)) (q (w 0xd7c3534797878a 0x22d625c86a08f6f 0x153249cc6b510f9 0x15aa2a5c54b0726) (w 0x1274284454d88b6 0x1ed63bd87b49283 0x254e29983e50a15 0x10d24cfc4bd0c8d))) (q (q (w 0x14ac35249ab87d6 0x278e1df84c8937f 0x14324f7c8c70acd 0x1f5c37249f593f2) (w 0x1abc467868093f3 0x159a505c653119f 0x257c3ef4a0d91a2 0x284e35784f5141f)) (q (w 0x28762a986b50a2a 0xf461e883d50e15 0xfda1eac2710d41 0x287e284850500b2) (w 0x1902510c4190c21 0x19f2511c5d30686 0x1732512c5a10ca2 0xf0c01b4a278bca)))))))) (q (q (q (q (q (q (q (w 0x16d431843c3803e 0x1d764fc875c9453 0x27e60a584f9116e 0x28ae27284df0729) (w 0x1e1a4f5c4dd13d5 0x4ec27c478788de 0x9b45104a2d87a6 0x1d82510c6310c56)) (q (w 0x174c27a879d0f66 0x231c2b5476187a6 0x1d4226819d0f3b 0x168c3ba8682945f) (w 0x32c00d80368eeb 0xea4264401b819e 0x28ce28a84f89463 0x159a503c059140d))) (q (q (w 0x1d1a51ac4f7124e 0xc1ed86c90e66 0x28e62ff85d8946f 0x25c21d4a3b87c2) (w 0x1de63da8778947b 0x1ed62d284570c35 0x186a3cec79d0335 0x16e42cc4a3f8896)) (q (w 0x11142b54a4183ee 0x291610c82049487 0x1aba523c6eb116d 0x14545064a498fbe) (w 0x1f543eb87de9497 0x1f5e34a87d58d5e 0x4d239fc73f0719 0x1f4c34b47df805e)))) (q (q (q (w 0x293e375819a949b 0x1ecc3f1c7e30d5d 0xb74004824c94a3 0x295636a87e694a7) (w 0x1c7252bc6af0696 0xc3c3f3871d8e6a 0x10fc21a4a598d5e 0x10e4012843494b7)) (q (w 0xeac010843c94bb 0xda41a34a5f8e52 0x298e2348a5c94c3 0x1592532c71d0625) (w 0x1f6c3ee8a678ee2 0x23743e447db8d5e 0x29a60a58a568fbb 0x186c3d8ca510f61))) (q (q (w 0x29ae2d1858a94a3 0x29b62de81f70b31 0x29be33382cf0c91 0xe32538c4c10b2d) (w 0x112c3ed47398e72 0x29ce1d6859e8fb7 0x23862cb88e10b3d 0xd2a53ac6630d41)) (q (w 0xf945084a778296 0x199c167864a9423 0x29ee0a584f894f3 0x29f6264811509d5) (w 0x141239ec73d0719 0x15d43234a7f87ca 0x193c17c86789503 0x23743414a838c8e))))) (q (q (q (q (w 0x2a161f289c291bb 0x16ca477c25d11dd 0x2a1e2c585910422 0x18ba544c45f0e2d) (w 0x1d4c1c64a8b84c6 0x1d8e3bd87628ea7 0x1aba3bdc16f0a19 0x14bc3504a5594aa)) (q (w 0x176402d83f4951b 0x29541a34a8f8bb6 0x2a4629c86a094ab 0x283c27b4a938cd2) (w 0x24dc3504a0f8d5e 0x2a5e132824c952b 0x16d43154a9986a6 0x2a7603a897c9537))) (q (q (w 0x1f2254fc0750339 0x155c48447c98d6e 0x26b635c89ac9213 0x28ca45bc55b116d) (w 0x1aec47b4a338aa6 0x240e35b890291ef 0x153246ac6b711a9 0x1574517454d8d76)) (q (w 0x292e2a98a4a945f 0x28d23cec5570f39 0x1ae43ba4a358aa6 0x1b1e36380028eeb) (w 0xa364c6c90005 0x1b0c00146c18d82 0xe36280028d87 0x762362c6ed03b1)))) (q (q (q (w 0x1bc40ec46ed8dde 0x1bc637981d88ddf 0x9820ecc6f503b1 0x1cec1c642618dfe) (w 0x1abe3f386ae871b 0x1b72130c7b304c1 0x1cd437046dd8e6a 0x1bce3e7877e8dc3)) (q (w 0x1bb2360c7d10d81 0x1f143c046ed8fa2 0x1bfe3e287be8deb 0x1bba361c7c50d85) (w 0x1f1439c46ef8f8a 0xe3d580028e6b 0xe32378c7ab0de1 0x1dbc3ab438d8f56))) (q (q (w 0x1cee3b7876a8e73 0x1cf2363c76f0d8d 0x1ccc37d473d8ede 0x1b2639986c88df7) (w 0x260a399c55b13f1 0x6dc517475780ae 0x1dbe35a8a4a8ed7 0xb723bfc4d30e2d)) (q (w 0x9342cf81df03fe 0x3bc0058357075e 0x1eae1d7800a8f03 0x171431847b381de) (w 0x1efe308826d03b6 0x18ba3e2c14114c1 0x181438b47cf8832 0x16a42d588d88fa3)))))) (q (q (q (q (q (w 0x23661a085d08fcf 0x142a4c1c6c70e25 0x12cc4cf49f987ce 0x192425a864e933f) (w 0x25a64b4819c945f 0x1541fc4a4b885a 0x298621d843507f3 0x18ac318826d0c21)) (q (w 0x1a94138860e9543 0x2a02548ca911547 0x15d43274a81890e 0x2a9e0e88572954b) (w 0x93a554c53f08e2 0x121c3254aab80a6 0x10a2557c2b7155b 0x25a603a844f12d2))) (q (q (w 0x2a9615b84871549 0x1a9a558c5b51441 0x9a41594ab3881e 0x18ac31786a70b72) (w 0x47c0054ab58c0a 0x121c2844ab78232 0x132255dc1371573 0x12341e84abd875e)) (q (w 0x2b063ea8698957f 0x13da561c5e30d29 0x18de34c87c50c6e 0x1a92562c4b50d49) (w 0x99c3094ac786ea 0x1764565c5e11593 0x17cc39e87a6959b 0x262c51345f384be)))) (q (q (q (w 0x262e32985770f92 0x140c5038a5d0015 0x2b462f2861a959f 0x19b4551caa30d41) (w 0x2b561f58acc95a7 0x18de28c81410c6d 0x2b5e09d851909ed 0x19d256cc3010d4d)) (q (w 0x26443af4adb8602 0x63407080fc8ebf 0x942644add8322 0x1a8456d86a695bf) (w 0x2b8620685d895b7 0x284a3a9c7530921 0x85c2d74a1387a6 0x150c2a283948b5f))) (q (q (w 0x1902572c6a715c7 0x1b2c3d44ae78aea 0x22d625b88b48f53 0x2ba615882af03c1) (w 0x1a52575c8b515b5 0x16dc2cb4aed8bca 0x2043644aef874a 0x2bce2ba863c95e3)) (q (w 0x15fc57ac3a50b2d 0x2be63aa849095ef 0x2bee31783c70c59 0x15ec24887390f05) (w 0x2bf61e4862a8923 0x176257fc57f1505 0xbbc32f4b018afe 0x1254323465f8d06))))) (q (q (q (q (w 0x2c0a582c4b91607 0x197c33e4b038cd2 0x2c1e33586488cbf 0x16bc3404b09859e) (w 0xf942ec45af8cfa 0x127c4914b0b8bf6 0x1322491c5050a16 0x10440634b0d8226)) (q (w 0x2c4608f8abc961f 0x23ba589c49f0015 0x168c30d86210812 0x102420085cc91df) (w 0x2c5e3658794962b 0x2c6634c891b0acd 0x16dc4f1831b0b39 0x194c5764b1b874a))) (q (q (w 0x2c7e1f8850a963b 0x2c862cf83c10b31 0x2702591c3510d4d 0x2a3a479c5f911e6) (w 0x2c962bf8b01081a 0x243a490c9210335 0x1922593c3c50792 0x2a594c66b05a6)) (q (w 0x3c2595c113021e 0x1e1c2b94b2d81e6 0x2cc62f18632965f 0x17842ec82410c25) (w 0x17be2f7861a9667 0x2cc259ac4cb165d 0x16dc5504b318b42 0xf3c2854b37871e)))) (q (q (q (w 0x10541c98ada9673 0x2cf626889369677 0xe5259fc60515b5 0x2b225a0c5350a62) (w 0x2b262ec85e10832 0x234a468c8d10ad1 0x246c34d4b438896 0x246e28f83690ad2)) (q (w 0x1a825a2c02b0401 0xf3c27e4b478c0a 0x13f6284850b090e 0x2d162cc8b450b2d) (w 0x283257ac5bb15e9 0x11cc3154b498a1e 0x17ec2ec4b4b8bf6 0x2d3e2df8394969b))) (q (q (w 0x2d4626b84cd0729 0x178430180570499 0x16ec2cb4b538bb2 0x13a4270839496ab) (w 0x13a62ff839489c3 0x1a2a5abc15b0a11 0x28e25acc66f0662 0xdbc3524a3987ca)) (q (w 0x17fc5914b5b8cde 0x264431d4b5d92a6 0x16842cb4b5f8fc2 0x2d8e2d0858e96c3) (w 0x18045b2c3790d4d 0x2da613182b296cf 0x243a5b5c5750bb5 0xde40f04b6d8f0e))))))) (q (q (q (q (q (q (w 0x122455f4b6f86ee 0x2dc621f8630957f 0x18ca5b9c4a30c9d 0x4140cd4b75855e) (w 0x1064207850496ef 0x2dee2998a7496f3 0x2df624e8b7916a1 0x2b425bfc4130729)) (q (w 0x2df45bd4ad18896 0x181c3514b7b96a2 0xe543028a7496fb 0x2e0e2ba85de9703) (w 0x170a31bc3690c6d 0x17ec1ca4b858446 0x2e261d48596970f 0xe525c5c4b111bd))) (q (q (w 0x99c1264b8d87c2 0xe5c2bb858a971f 0x2e4e046800a9723 0x1d141ed4b958126) (w 0xbac33043db92a2 0x237a175c63b0c82 0xe523a2c4bd096a 0x1de430f4ad395a6)) (q (w 0x2e665a0850a972f 0x2e6e32c82bb0c79 0x2e761ca85ff15b5 0x17845cfc0530871) (w 0x12dc5c54ba187de 0x2d361f08b4c9717 0x237c28580ed159d 0x194c34c4acf87d6)))) (q (q (q (w 0x2e961c885489747 0x7a62d581e90b19 0x162a5d3c3cf0871 0x8c1004ba9872e) (w 0x2eb62068a189757 0x2ebe3f2876309f1 0x10e25d8c06f0871 0x5b42864bb387de)) (q (w 0xf8445d4bb58946 0x2ede207862a9177 0x2ee622f85b51266 0x26a25ddc3e10869) (w 0x119450a49a988be 0x2c9c45a8394942b 0xfe421d48b58bf2 0x29821fcc3a91266))) (q (q (w 0x103c3df4bbd8742 0x2efe17a82dc8f7f 0x1c5a5dbcbb71541 0xf3c21e47bf8f7e) (w 0x2f0e2fc8afa9783 0xb222b7c40d0add 0x1cf43e042c98e22 0x186c3bc856a8e23)) (q (w 0x162c2d08aa08e7b 0x10ec21c839707be 0x2f161d6843c8f83 0x29ca5e3c2390ba5) (w 0x7fc2ce4bc983fe 0x2d5e2518b569797 0x2f360ff83ad0b39 0x28c25e7c4b10949))))) (q (q (q (q (w 0x23825e8c0ed01ce 0x2cfa5e9c5970792 0xe8c5aa4b3f8726 0x2f5610c820096ab) (w 0x183a5ebc4150729 0x1de43104bd98726 0x2f6e230893c8ef3 0x18825eec1530351)) (q (w 0x2aa44dd4bdf8b46 0x24a6494834897c3 0x29825cec9371739 0x2f8e1c783bf164e) (w 0x1cca5f2c60516a1 0x286c3504be7820a 0x15cc271893697d3 0x2fb630289ba97d7))) (q (q (w 0xd225f7c74f0f3d 0x10643154bf18daa 0x12c450f4bf3872a 0x11744f54bf5872a) (w 0x1a84342862a97ef 0x9b43514bf98c0a 0x19de25c867697f7 0x2e5c2a64bfd8d16)) (q (w 0x88c2e34b9788b6 0x50427b4bff8792 0x23862bf88e09803 0x1a6a601c57f0bc1) (w 0x12c44724c0586d2 0x10e2603c7290756 0x1b22604c08d08da 0x1b1a605c143028e)))) (q (q (q (w 0xe52606c1450292 0x25b2607c53f0a76 0xf8445e496d88e6 0x8c1468bd49823) (w 0x2d862ba8b60851b 0x1a925eac57f1609 0x3b42824c1385ea 0xb543264c158a16)) (q (w 0x305e2fd89ba8c9b 0x30662b3892709e9 0xf0a32fc7110cbd 0xf0e06380cb0442) (w 0x1c460c680e10321 0x33c11483cd0035 0x9a413686a68037 0x2c042bf8aca9837))) (q (q (w 0x30761e483949597 0xb4e16986670c91 0x18ba540ca81144d 0x156c0ce4c1f84d2) (w 0x6f440b4c218276 0xeac049843a9847 0x309e4a68508984b 0x10f450d80510a0d)) (q (w 0xa5a614c3ed086a 0xdec0ed8269040e 0x30a62498c289857 0x30b60ed82a712f5) (w 0xa0a617c9490501 0x285448247018e02 0x8d44624905886a 0x99c30848c59402)))))) (q (q (q (q (q (w 0x30ce205847e9863 0x2dfa61ac0e90015 0x2dfe286850b0966 0x193c32382f905b9) (w 0x23a625088e8986f 0x1a5a489c9130875 0x1c942644c398bda 0x30f624e864e9877)) (q (w 0x127432382f90c9d 0x310612b89a0987f 0x127461f82dd0c9d 0x265e4fa8996987f) (w 0x165c2cf821d0401 0x31162508b2c9887 0x2632623c4b10e51 0x278c4cb4c498146))) (q (q (w 0x1762625c49f132f 0x17425c7c5e1171e 0xf242ce47038e06 0x313e1d4859e989b) (w 0x10f421c83bd16fd 0x31461d48c42877b 0x1a9435184190a91 0x1c9e393863e98a7)) (q (w 0x31561e785e30bb9 0x121262bc5a10b19 0x10f421c83a10826 0x18fe3dc863e890b) (w 0xc3262cc94904fd 0x244c5184c5b8586 0x2392489c3a90f96 0xef262ec4b10982)))) (q (q (q (w 0x5946254c5f87da 0x132401287249897 0x8c012859e8e4b 0xe3c1e28bbc98c3) (w 0x318e4bf8394977b 0x31960ab85370a15 0x309a633c43f174d 0x10ea634c3950932)) (q (w 0x2a862328aa10782 0xe442978ac5184d 0x31ae2da8598958b 0x31b615c83630689) (w 0x2e1a637c3a3126d 0x1be40f94b8792fe 0x16fc3154c718d82 0x242c60e868a98e7))) (q (q (w 0x177c1a982dc983b 0x1a84351840d05ea 0x191c0778b510bfe 0x184a1a9c6630c92) (w 0xcdc0ed821f0c62 0xe5445683c90d16 0xb4c2ed85e109c2 0x3bc1a98c1d06ae)) (q (w 0xb4e58286490c8e 0xcde2ed840f0bc1 0x1412484c11885 0x7f43d9859e8bbf) (w 0xb740ef824d0016 0x170c2ef80ef06ae 0xb740ee838f0bf6 0x177e077833706ae))))) (q (q (q (q (w 0xa44317859f0b85 0x102c12684c1050e 0x1a2c2ef85d907d2 0xb7448581dd03be) (w 0xb4c1c7833706ae 0xb4e324864701de 0x170e03b80850fd9 0x170c41a80730fe9)) (q (w 0x1aec225873c8b87 0x1cf6042897c8bbf 0x21c441981b70fe5 0x1e663cc88448f67) (w 0x176a485c51f0acd 0x112c2144c1d8bfa 0x186c225886c98eb 0x28fe35d8a3e98ef))) (q (q (w 0x20ca4eec9dd0d5d 0x129263cc86d010a 0x23fa27fc4ff0966 0x184263dc649145e) (w 0x18463168631082a 0x58e0b181670015 0x166263ec57f0b3d 0x278433a4c7f8afe)) (q (w 0x320630085da93c3 0x221a339c9e10ce5 0x20b2443c44d08b6 0x17124f0c5150a2e) (w 0x1e1c31845c58792 0x32163a484289907 0x15ea643c5f90c59 0x109a644c6cb0f0a)))) (q (q (q (w 0x128461d4c8b87a6 0x14344fa83f6991b 0x323e24b839487ef 0x2784410851f1125) (w 0x324633186a293c3 0x27ea649c57710a1 0x10643074c9580aa 0x2ab63288aac992f)) (q (w 0x32661c783910a9d 0x1a924c2c9e11309 0xe524f0c6a3192e 0x152223bc47108ee) (w 0x2b8c2098937129a 0xe3c2414c97897a 0x112c2b444818902 0xbf417986488907))) (q (q (w 0x326e2d1861c85e7 0x2cda64ec2b103c1 0x270259bc3910f0e 0x1a9a56cc5f915b2) (w 0x18b264bc6a3192e 0x181c60f4c9f8b6a 0x328e28b8a0c9943 0x1a8a652c05902e1)) (q (w 0x1902653c66f06de 0x87c3194ca99322 0x32b65f286a09957 0x2d42657c5f90d45) (w 0x19bc3504cb197f2 0x32d61e984f89967 0x294265bc4790729 0x2d42528c6b30bca))))))))) (q (q (q (q (q (q (q (q (w 0xf242e34cb9881e 0x173a65dc689044e 0x145441b4cbd846a 0x2bde1e48af6906f) (w 0x2d1265fc5bd0b31 0x8f60ed823d0b8e 0x32e62ed8cb90bc1 0x33062fd85b70729)) (q (w 0x7ee0fd837f0499 0x193a661c50f0d4d 0x1640bc4cc58942 0x33261f58438998f) (w 0x25ac44e86b91151 0x24e649c8870913b 0x25ae57183790d55 0x236e2bb88db0fc5))) (q (q (w 0x171a5d7c141175d 0x1eb430d43c7878e 0x14a41f385069997 0x14e430786aa999b) (w 0xe3c515460f8726 0x11a423d85c2999f 0x1a2c25c8b8699a3 0xe3c5504b878c22)) (q (w 0x18462e086109543 0x24f25bbc1ad16ed 0x17fc3534cd380d6 0x335e29f857299ab) (w 0x177248ac52d1229 0x212a66cc40b082a 0x19c41ca4cdb810a 0x1a9420a871899bb)))) (q (q (q (w 0x337e1e28a1b192e 0x13fa670c1cb0ae5 0x19a454644ff81da 0x29ee2ad8a7a951b) (w 0x31ca500c6b31401 0x1ac45d14c7388ca 0x279e35989e69747 0x2b5a516c5591459)) (q (w 0x157454f4ad78ab6 0x23e62ad88f8953f 0x177a5f1c3c517c5 0x1aec24145df8aaa) (w 0x2b4635d8ad08907 0x1f72308c1db0c21 0x1ac450547dd8d6e 0x1d862ac87609417))) (q (q (w 0x25a23edc6bb0fb5 0x1aec5cb49698aba 0x31de35d8c76972f 0x2ba0fdc1fb0639) (w 0x1ed2056c0ad000a 0x155463a40af8d76 0x120e2aa84828f6b 0x1f6a58ec6b71639)) (q (w 0x156450947db8aaa 0x246e35a891a9427 0x23125aec53316b9 0x1adc47748c58d66) (w 0x28bc33c864891df 0x2b7e0108ade98eb 0x5c6002800702e1 0xef2671c5770b19))))) (q (q (q (q (w 0x102c1fa4ce587d6 0x33a60ab886e99cf 0x171a675c1bb1039 0xcaa676c5991642) (w 0x225238fc6ed0e3e 0x16c1264cef8896 0x932678c5db0bb2 0x2564580805b04c6)) (q (w 0x16c658b85b099e7 0x220267ac3010d15 0x2e8a67bc7f9089e 0xcdc3094cf986d2) (w 0xf4c1044cfb8bb6 0xf4c27d4cfd879e 0x34061e985d299ff 0x2df21e6c3cd006d))) (q (q (w 0x26ea681c6070ce6 0x194c42b4d058a7e 0x34262d1867e9a0f 0x1b225e2c0a51789) (w 0x5842854d0b8206 0x1dee1f8877a9a1b 0x1afe4f386bf1401 0x2862687c6730d45)) (q (w 0x280250cc4c9077e 0x2f6433a4d11889e 0x2e8a5ecc9e11a1e 0x1a623eac6b10faa) (w 0x1d8c3e984f7155a 0xc3a556c7e51196 0xcd40f04d138586 0x1d3c2164d158662)))) (q (q (q (w 0x16c4fd4d178fca 0x7b44a54d1980ae 0xf561ea86a49297 0x4dc24387270695) (w 0x23e2393c50b0a0a 0x208268dc0750dd6 0x67447c8d1d8272 0x8d438188fa9a3f)) (q (w 0x34862da8b448e07 0x273a691c6630d15 0xf4c44549cf846a 0x52c68e4d259102) (w 0x211c11a88529a3b 0x34a635c88d09a4f 0xa443086b91419 0x6f40dd87e89a57))) (q (q (w 0x1fa635c88d28377 0x34b60a0814b102d 0x23e2697c95f1459 0x10a2698c28111ea) (w 0x34c248fc281123e 0x31643574d3180e6 0x18c2699c1ed18b3 0x12744cb4d3588da)) (q (w 0x27ec1e48bac932f 0x232269bc49d0a12 0x292a464c483010a 0x1acc3f14a4b8aba) (w 0x9fc01f8c409a73 0x4e45bb4c418506 0x32061208c809a77 0x34f649c866f12dd)))))) (q (q (q (q (q (w 0x2b5a440c0851101 0x1ac2a34ad78eba 0x21da69fc18b030e 0x7b444f48ab9156) (w 0x350614188fb10a6 0x32f26a1c21f0569 0x88415a4d458bca 0x13e26a3c0cb018e)) (q (w 0x9b40654d499252 0x143c0c64d4b84e6 0x52c039819c9a9b 0x34c611a8d309a9f) (w 0x33ea2f7c4510bdd 0x146c39f425384a6 0x1e0c2bd4cfb8a3a 0x29ce0fe8a729aa3))) (q (q (w 0x1b2a0f8c01503e1 0xc8c3654d53845a 0x1840c34d55864a 0x2e9e0378ba69aaf) (w 0x30526acc9cd0b9d 0x1d0c1cf4d5b87d6 0x35761f58a5c873f 0x357e04683ed0871)) (q (w 0x1a2a6b0c1470d79 0x7d465f4d638b6a 0x17946ac8d38997f 0x2fc65f886ae9acb) (w 0x17724cac5a11329 0x35a62fd8d6787c2 0x35ae2fd83e50bb9 0x13e26b6c28f0871)))) (q (q (q (w 0x1af26b7c69b0b96 0x8ac14b4d718212 0x35d622e8a2a9ae7 0xd1c395891d0acd) (w 0x155c1b481390a3e 0x1454490472b8d6a 0x155e35a85570296 0x2532490c5b9190d)) (q (w 0x145c6004d7795f6 0x198625586609af3 0x6426bdc4dd165d 0x137c23b4d7d8976) (w 0x198c3524d7f8ae6 0x360e1b286c49b03 0x2a7a684c6b71a11 0x10fc54d46eb8dd6))) (q (q (w 0x361e1cb8b629b0b 0x16342c883b70b65 0x25fc20c83949b13 0x7941864d8b8c5e) (w 0x6641894d8d864a 0x50c6b04d8f850a 0x7ac0f286c51ac3 0xd146368d8f06ce)) (q (w 0x1b5438e894914ae 0xc944d04d8f8d5e 0x35c60838d709b23 0x27aa4eec23513b9) (w 0x15e26c9c5730a7e 0x19026cac6c50de6 0xd4a330c63d0cc2 0x195431e4d978afe))))) (q (q (q (q (w 0x36663c181d90af2 0x1b1a6cdc2990505 0x18ba6cec07f00f2 0x11ec2b94d9f8bf2) (w 0x11ec5534da18396 0x362e25b8d8a9b47 0xa026d2c4690c61 0x15c1de4da791ea)) (q (w 0x29ea6d4c5e1136e 0x9b42ee4dab87a6 0x18245a74dad84c6 0x32da304c62f0c62) (w 0x18263048b4f88e6 0x109a65bc2350689 0x1cfc1ee8399088a 0xbec35143dd8e8e))) (q (q (w 0xd7c35542fd85fa 0xf245c247478a1e 0x15fc5844b859a46 0x36c623c89de9b5f) (w 0x18c23d4c7a90bed 0x2b926d9c5b708f2 0x1e546c44ae59b62 0x2a9e2968aa69b63)) (q (w 0x2dca6dac08511f1 0xf4c4ea4b7385b2 0x35fe0e98d7e93ab 0x1ad428a89ef1a9d) (w 0x2e1e5c3862c9b6f 0x21f46dcc76f10dd 0xb364c182cc9b77 0x224645485151121)))) (q (q (q (w 0x54636186df02a1 0x63a166c0db0599 0x145434c46c3809a 0x9c41348c9e8dbf) (w 0x211463c897c9153 0x112c3ff49839066 0x16723fac8870fea 0x145456048878b7a)) (q (w 0x170415886309583 0x336c4174dbd88da 0x27b64f6880699b7 0x359a6dfc085033d) (w 0x2e342ec4d678bfe 0x1ec63d886209b83 0x1b6a4a3c1ed128d 0x2dc2085c10b0d82))) (q (q (w 0x1dc3f946db8b42 0x1de42414b7190da 0x14543fb47798896 0x104c23f4dc39006) (w 0x20de41b88429b8b 0x30826e3c6bd0f45 0xadc52a4dc991d6 0x21fc0a0881e9b97)) (q (w 0x373610c862c903f 0x17ca6e7c6d31841 0x17ce34a8699080e 0x23444af83ff09f1) (w 0x6326e8c5131492 0x1c0bc4dd380d2 0x1ac0c44dd5800a 0x374e1bc8dd29baf))))))) (q (q (q (q (q (q (w 0x376620f8711198d 0x14c46edc0fb0311 0x377e07c81349bbb 0x31a6f0c2190199) (w 0x37640c64de380c2 0x37961618a549bb3 0x13da6f3c4450ac9 0x17426f4c4f9157e)) (q (w 0x286c0c449db93b6 0xa6403780ca9bd7 0x37be288873e9bdb 0x6226f8c2af1001) (w 0x1b1a137c37d04de 0x30cc54d4df3829e 0x37ce0a68df29beb 0x370248cc9191039))) (q (q (w 0xcb26e0c3950bfe 0x8d4534432d8dd2 0xb5e15b82d710b6 0x29da374c1b11039) (w 0x145c40e4a69846a 0x37de3028a9a94ef 0x782516c5171459 0x37ee1118df984c6)) (q (w 0x1d926fec1ed19c5 0x1d9651681b11b92 0x25a61e9813b12d1 0x219441e8d4f0ff9) (w 0x6c40db87ea945b 0x38061008cec9bff 0x1fb66ff8c230fd9 0x314205803508f9)))) (q (q (q (w 0x178c2314c238196 0x6bc41144638456 0x2236516888c9bff 0x32f2516c7d313cd) (w 0x6dc6db4e038aee 0x38160da88069b6f 0x31c2703c37703c1 0xa8431082830b5a)) (q (w 0x20140df87ea8b5b 0x38c07e41bb8376 0x21fc03b87f68fd7 0x20161f58b8e8fef) (w 0x33c232fc4ad0cbd 0x2c14541487f8bf2 0x23fe3a288fe9c13 0x17233cc7450cf1))) (q (q (w 0x103c3174e0b881a 0x13aa706c3f91266 0x57c2834e0f8726 0x384e1d48bd29c23) (w 0x32163b8844d1909 0x278270ac24b0bc1 0xefc2754bfb97f6 0x168c46e4e178992)) (q (w 0x386e1d488e49c33 0x332a70ec39714f9 0x1f743ed88cb0d1e 0x197a665c44b0b46) (w 0x1f743e3845108ae 0x168c46587e9141a 0x206c09d885e8cbf 0x388610b871e9c3f))))) (q (q (q (q (w 0x26e22d6c0150b59 0xac10249b98b46 0xe342f880ae8057 0x197419587210de2) (w 0x1f1c3e488dd0cb6 0x232c3d685a30bde 0xe362d187b08657 0xa0c0a381430b59)) (q (w 0xa8422d897d033a 0x1f9436981b700e6 0x1abc3d689491372 0x15dc27e41b79196) (w 0x16b611a89d889fb 0x17943eb45ef879e 0x7dc11185988be3 0x1bc648382808cbb))) (q (q (w 0x21a2390c6530fb9 0x5a44cb47b19a56 0xf3611483cc8f93 0x322a434c2771155) (w 0x154c6bc48ab8ab2 0x27662aa8a42920f 0x379a521c6b71935 0x1adc4dc4c8b8d72)) (q (w 0x2a4629c8a909373 0x36da64dc1df1a05 0x6bc4b44d038aa6 0x23262aa88c892d3) (w 0x2b02395c1b10e55 0x157439e4ac18d6a 0x345e2ac8d168e7b 0x28322aec55d0dd5)))) (q (q (q (w 0x33243e046eb8d6a 0x328e2a98ca28f83 0x322a4ecc6b913b1 0x1ad436f4c8b8aaa) (w 0x32d62ac8cb48dbf 0x353a548c6691521 0x1aec3bc4d2b8ab6 0x182615786088ef3)) (q (w 0x37a22a9c5531581 0x156468d4ac18ab2 0xf762aa83dc8ab3 0x10a216bc55b05ad) (w 0x2f3c56f4555889a 0x346e13381e08ab7 0x35f26a7c3971369 0x6b44144d798a76))) (q (q (w 0x137c5974d7d907e 0x240c4808c8889bf 0x2312644c5e51a8a 0x14ac2b948c5889e) (w 0xb2600182c89b6f 0x1fb43fc8dff1071 0x228632f88a08fdb 0xe726becd7d1021)) (q (w 0xa2421c4de78e86 0x2abc60042898bba 0x37a646b875b068e 0x37fe24e8a111375) (w 0xd1a462c2a11189 0x26ea711c3690272 0x146467c447188e2 0x1fc40398c2099f3)))))) (q (q (q (q (q (w 0x7ca610c85f1036 0x1bb438786f90002 0xa1412d82e9041a 0x8d447d8a690692) (w 0x1b94373892b127e 0x308441840018296 0x1bb603b88fa83e7 0x46432584b91c2d)) (q (w 0x20ca37cc4a105b2 0x86c102470f9c0a 0x21f439088788437 0x29a60df87f28e43) (w 0x1c86439872110ed 0x812450cdb91141 0x23fc33c831d03ba 0x154e32985528cf3))) (q (q (w 0x142428280590015 0x2284287849d0df2 0x18d42af8877141a 0x12f432547218e42) (w 0x28642a883171143 0xe1c387872091ff 0x21d41158b6a8e43 0x178c2f2827f0b1a)) (q (w 0x1e3448181e7053e 0x34e41958981127e 0x484439887d0b46 0xe143908845060a) (w 0xcae0af8b9883cf 0x279a0f3c1e710ed 0x24bc40e47218a2a 0x58e0b188330362)))) (q (q (q (w 0xe52481c5e30d51 0x1bda497c3a11276 0x37ba37bc86d0a1e 0x15ac2b386c908ae) (w 0x374c6a344578202 0x145c40e81cd00c2 0x15ac2b3843f0a1e 0x1bc03f8457100e)) (q (w 0x1dc436987f311f2 0x232c3f281b71ba2 0x20cc437814b148e 0x6de01d884510b6) (w 0x374a5b5c08d1765 0x351c01a8bb395c6 0xc140db4c21818e 0x6de0f3837f070e))) (q (q (w 0x6dc5068b430ded 0x2b8c6ed8394836f 0x234610846708c2 0x1444477446780c2) (w 0x1ed41cc83d30aca 0x31e4436844b0856 0x20cc0d8881d08ce 0x26e43f983870e1e)) (q (w 0x1f943b887ad0e9e 0x1a34439886f1196 0x201a37bc1ab108a 0xa641c648ef94d2) (w 0x21b402a8c230896 0x14dc03084670a16 0x1ecc41981b1103a 0x157c43983870e1e))))) (q (q (q (q (w 0x79c0db86f70356 0x1e422b810a836f 0x1dc436988f900fe 0x291c46587e51ba2) (w 0x16b443a410b8296 0x143c28583cf07d6 0x232c3b885670cbe 0x21b222bca4913ae)) (q (w 0x42c43784571686 0x1a3418283871066 0x2c068885b108a 0x374c703818a88af) (w 0x119e019803515c6 0x7840348379030d 0x119c09a832f0666 0x4340d8881d01e6))) (q (q (w 0xe1c38787b31066 0x21cc00584570356 0x6dc1bf81e70abe 0x3cc0e68134836f) (w 0x10dc5c8887488af 0x2d0c21f886d16d6 0x1e2c2d187e90cbe 0x1eb44dc87f30fc2)) (q (w 0x21cc422868d1196 0x20722d6c05900a2 0x42c28b883302a6 0x17bc43a410b81a2) (w 0x42c43788df182a 0x197c5a1850f10da 0x275c076868d141a 0xc142d6800b1492)))) (q (q (q (w 0x42e439885b108a 0x9a401a8ae30d51 0x178c06580c71a8e 0x1eb41c68a43087e) (w 0xa7438f45ad9196 0xbbc32885ad053e 0x168c18288dd0fba 0x1eb44dc87f30242)) (q (w 0x6ac43988451196 0x1c3c41981b1103a 0x42c0258051070e 0x115c10d831c8b5b) (w 0x3ac1c3870f02e6 0x1ba441945ef81ce 0x1ba60b2815b0d53 0xc7c4dc85ef0fe5))) (q (q (w 0x1ba446588dd0f5a 0x168c08585ad0016 0x322085c84510e6 0x6da2d6ca450436) (w 0x21dc0f3837f0216 0x6de24a864a8217 0x21ba0f3c1cd030d 0xe1408545ef94ee)) (q (w 0xe1c6ab86a88217 0xb8c17a82f70356 0x1bde29b85088dd3 0x21b253bcbb303c1) (w 0x2e4643a886f19fe 0x63a5d9c035018d 0x42c43d4c2185ee 0x2e7e02d8b9e8217)))))))) (q (q (q (q (q (q (q (w 0x21cc43c88db10e9 0x33fe3b7887c9847 0x355e42d8a471065 0x21b208ec0ff023a) (w 0x36d447c85d3174e 0x21d441982350aee 0x1f94369838710b6 0x1fa421f8a4913ae)) (q (w 0xdfc4398879108a 0x36d65e78c3a974f 0x1fa421f8ba1023a 0xdfc5d385830012) (w 0x355e07f8d56823b 0x20ca08ec3850239 0x276a6e8c87505ae 0x277452b835f09e2))) (q (q (w 0x276e15b850f046a 0x22323e8c7d10729 0x87c158831d13b6 0x18c43038a4503c2) (w 0x2c243e883c90c56 0x355c21f885b19fe 0x16040858a0d0fd2 0x29244eb87e50da6)) (q (w 0x2ef43e8488d908a 0xe1c582888c93b7 0xdfc08e8581111b 0x2894487411d870a) (w 0x22fc287843f1382 0x28963f08a0d0fd2 0x47608e810b19fe 0x2c5dec2d91989)))) (q (q (q (w 0x33165d3811d0b02 0x21fc4de82651935 0xdfc2c18cff1aaf 0x2a2267fc10b198a) (w 0x24f426c8a898bf6 0x128408c86f91876 0x157c6628cff0016 0x296a08ec11d0216)) (q (w 0x117c3e846f9879e 0xe1408e4a5b8726 0x33162fe8c2c823b 0xc7208ec11d10dd) (w 0x321c4bd821d044e 0xc745228cff8bf2 0x26f4132887e948b 0x19f459886969ba7))) (q (q (w 0x13f627e88749663 0x2894287899113ae 0x21e450687e11492 0x1a7c6bb4a2590e6) (w 0x21d41f88b129aef 0x142c2438b5f0aee 0x194c506850f0a12 0x474439887910fa)) (q (w 0x37be4bc82049bb7 0x472609c2f91825 0x28960858ddb144a 0x13f643984fd10f1) (w 0x2d2408e89411449 0x21f428f881c9283 0xe144224a25941a 0x38960af8a249bb7))))) (q (q (q (q (w 0x3894005815b1449 0x21ba512c9411b76 0x355a5d3c385174e 0x28942c18ba7070a) (w 0xc725d3c37f0216 0x281c0054e259bde 0x38a607f89829c4f 0x21cc42d8e0310f1)) (q (w 0x29244eb884510ea 0x287c2498adb0bc6 0x380e59f83851c4e 0x12e435282fb06f5) (w 0x37bc3038e17063a 0x3b40ad8aeb127a 0x2cfc70180eb01ce 0x2834469850f087e))) (q (q (w 0xe141bf855f1282 0x380e0858a25174e 0x2b64353815b06f5 0x176461685010016) (w 0x380c2fc8d571366 0x160c512837f174e 0x21ba512c9410216 0x1604512837f111a)) (q (w 0x2d24282488d870a 0x23a424e800b00b2 0x25045128581111a 0x10be21783f4911b) (w 0x17ec24e88ff0a09 0x15c0af85dd0bf2 0x25042af800b00b2 0x474512888d0216)))) (q (q (q (w 0x306c2808dac91ff 0x291467f821f03c2 0x19e461d4a458cd6 0x39c076864b148a) (w 0x250408588ff01d6 0xe1408e8a25111a 0x157c57487b2823b 0xcbc374831c8cf3)) (q (w 0x32c2d6867906fe 0x36d4030846d011a 0x157c3d981ab0016 0xe1c38781150d52) (w 0x21bc2a9887c8b5b 0x6ac69f835f10f2 0x154e354855f0f66 0xcbc19984d914ed))) (q (q (w 0x3cc08a846708ae 0x16b407984cf0aa6 0xe1c38787b30d52 0x4740d5810b0abe) (w 0x36d42368a0688cf 0x4542af87b30016 0x19e469a45538e1e 0xc7419783330b8a)) (q (w 0x3b461d846d1bde 0x1ecc08a855301d6 0x157c23383870e1e 0x30ea199c11d0216) (w 0x13dc1e784871812 0x3532233c5151466 0x121c5f884f706be 0x374443a864f046a)))))) (q (q (q (q (q (w 0x52c524895f0b02 0x11b45b545539066 0x143c1e788f28b5b 0x30ec24384f709f6) (w 0x119c43e85530b5a 0x216c43788330296 0x154e0308a4912be 0x154a2d6c46d13b5)) (q (w 0x6ac085800b022a 0x1aa42af87b30e1e 0x31122a9c11d070e 0xdfc2a982d9021a) (w 0xe1c422870f0d52 0x2e422a9c333023a 0x37442d6864f090e 0x133c488886f0b02))) (q (q (w 0x42c437846710fa 0x2c6638057022a 0x157c3d9870f026e 0x4740b18a4912be) (w 0x1a04328864a82c7 0x86c09a4467863e 0x3840768467063a 0x1f1c0b180eb01ce)) (q (w 0xe1c38788451196 0x4740d583330aa6 0x58e1f38b9881c3 0x1aa438784d9127a) (w 0x47407083870016 0x14dc6ab84fc8437 0x2f459843338b06 0x62c0c4835f017e)))) (q (q (q (w 0xc7c22b80351682 0xccc43e86531416 0x1f1c3e9899113ae 0x21e446587e11492) (w 0x4342af87b30356 0xe1c354870f01e6 0x474070821b06fe 0x160454140bd8216)) (q (w 0x1424286853707e2 0x6ac0308ddd093a 0x1aa42af87b30e1e 0xb640868b2c817f) (w 0x2f405f800b0946 0x3841c386a90e1e 0x56c00540bd823a 0x1aa449280bc817f))) (q (q (w 0x2f608e80e1070e 0x1fca070c99f0a8d 0x2f2086c81d037a 0x11b46af40bd870a) (w 0xfac5bf89aa823b 0x311c2528728837b 0x1c2ad421b800e 0x167465d831c8667)) (q (w 0x6da233cc4f0c8a 0x15421d41b78cd2 0x5d424a89f289fb 0x323c4f9455388ba) (w 0xf9c282455b89a2 0x132c26887d08b5b 0x27e22e2c46909a6 0x16b450f467982d2))))) (q (q (q (q (w 0x287c1f885048b5b 0x134c59d89ba87e3 0x1ef661787bc8dd3 0x1c5a446c3e11375) (w 0x13444468933182e 0x1174548817491ff 0x10341fc491188d2 0x1dc46249419266)) (q (w 0x132c6ff8b9c918b 0xe4c24c8a1e93e7 0x289604e81a893f3 0x2c7a40fc81f0691) (w 0x263c4234a3382d2 0x18424c7c8531032 0x34842da85990432 0x29161e285268c23))) (q (q (w 0x1eba53bc52713f1 0x17e45474ab99572 0x2cb620a85d8963f 0x224a598c9ed1091) (w 0x22964528889196a 0x20e259dc40d07e5 0x225c4058d2517ce 0x6b44194b49909e)) (q (w 0x35220d6c81d100e 0xf4c014814106d2 0x32d41a089e6974f 0x27343b187d30ba2) (w 0x1acc69c87e51196 0x20ca5f3c0290bca 0x1d6c43788751b56 0x302601485670ee2)))) (q (q (q (w 0x159260dc0291419 0x20cc2258a7b124e 0x21d401483d310ee 0x236465a4c2d90de) (w 0x23664c4875b07a6 0x2ab60148dcb1559 0x15fc20c899f0a9d 0x504556454f964a)) (q (w 0xe3c1c88546955b 0x174c55284f4985f 0x235c1e98235196e 0x235e01489890eb6) (w 0x113403b8c850ad1 0x121c50e4aa58052 0x7b43838284988b 0x10640704c858052))) (q (q (w 0x1f3a070cb250afe 0x106438b47cf8826 0x36b43e74c8f8826 0x323c2a34cc7881a) (w 0x257c65a887499ff 0x2f9a6afc0291492 0x2f9e43b887507a6 0x2ab26afcd5f10d9)) (q (w 0x112c5334aad86d2 0x21d443885e511b2 0x2366014886d10ee 0x1734568839716c1) (w 0x1d244c489811156 0x179422587d30fb2 0x21da3ecc3d313ce 0x41446449e78d66))))))) (q (q (q (q (q (q (w 0x13443bf48c9836a 0x2584556881c8eff 0x3414287886f09a6 0x1bc47d887494cf) (w 0x70408881a9108a 0x4dc0a588330712 0x24e43578d5f1292 0x3842a5850f0052)) (q (w 0x362c14c8c2f09d6 0x12dc53385470826 0x2b461c488448383 0x2f9a5b0cc2d10e1) (w 0x384287886d0382 0x21da0e0c86f14ce 0x236443a88d7145a 0x21b45b0886f15a2))) (q (q (w 0x143c07081c11562 0x24e425b85470826 0x332c43941c194ce 0x21ec38b887110ee) (w 0x104c43680291272 0x12dc2a38c2f0832 0x191a46cc1c114ce 0x1f4c34c8651188a)) (q (w 0x1faa34cc3d311ae 0x1fcc69f864f05ee 0x6ac0df8137090e 0x21c43758d5f1426) (w 0xa443a88071272 0x21c443a869906be 0x21b449c8389108a 0x70425b854b0b02)))) (q (q (q (w 0x143c53388d909b6 0x1c3c60442f790de 0xbdc287886d10e2 0x236426d8a671272) (w 0x1a663ed887685ef 0xa641158d331091 0x21cc6c585dd070e 0xe2442286990052)) (q (w 0x143c49c886d10e2 0x106420681c105ee 0x12dc53385470826 0xbde3878a0c8383) (w 0x236426d81c110e2 0xa4533850f1272 0x1bae2f289d48383 0x1f6c40881b5107d))) (q (q (w 0x289a0dac029141a 0x70443e47eb87a6 0x284c60088268383 0xa4524895f0052) (w 0x25964b2887691b3 0x2122516c0291195 0x299e0148b3114b2 0x21c25b0ca0d1115)) (q (w 0x3a43274be78d52 0xab46d94c09986e 0x10645818548985b 0x2e92622cb250afe) (w 0x1aec43b4ba5871e 0x23be47788709a67 0x1c5a6afcb270729 0x34b41a34dab992e))))) (q (q (q (q (w 0x19f46f881e09b67 0x164c32386510cd6 0x1f4431585a10b72 0x132450d84b71b16) (w 0x21b446c844d090e 0x232c48e87c70aca 0x152420c896f0fca 0x13ac088850f10e2)) (q (w 0x70459e84b7174a 0x25bc5068be70052 0x143c0e08b3d10e2 0x311464748d98052) (w 0x23644374db5974a 0x12dc59e85491b6a 0x150443848d98382 0x28626e5c1c111b2))) (q (q (w 0x174c24385751812 0x8d443683d31426 0x275c287833b10ea 0x21141c380291492) (w 0x24f417b896f0712 0x15044b785450a1e 0x23640e08dcb0052 0x23642a288b510de)) (q (w 0x1a6443642f78382 0x2cf417b850f10e2 0x2f9c5a442f78382 0x8d442283850712) (w 0x208c69281411a92 0xa426d84d3112e 0xdec1348d8a8d33 0x2a6c2c0895705ea)))) (q (q (q (w 0x7043318c530676 0x12dc2a484190826 0x207a46cc2f709a6 0x1df43b886d511ae) (w 0x112c43b481f846a 0x15945a4c86d11af 0x21d2604c0291a66 0x2abc27b481f903e)) (q (w 0x1df436a8d2d1b66 0xe2401487710eb6 0x2364604881f108a 0x12dc629835f0d32) (w 0x70417b84d30cc6 0x5046f444f78a1e 0x2b8c27b886e8d33 0x13de17b84d70382))) (q (q (w 0x30023adc4d310e1 0x121c40e81411252 0x78411582f50c96 0x243c2e085dd130e) (w 0x207e014835f0cc6 0x207434cc0290d31 0x1d6c40f8c090ee2 0x21bc3adc35f0cc6)) (q (w 0x15242098419081a 0x13dc33184b718a6 0xbdc269850f0382 0x70417b84d715c6) (w 0xbde4b0887c8383 0x20744198d2f1491 0x13de014886d10ea 0x216c1c182f70a1e)))))) (q (q (q (q (q (w 0x1944540481f8382 0x29242f88a1313ae 0x323c4dd45f187a6 0x24a60e0885a91b3) (w 0x21dc4398b311c31 0xdfc01482f710f6 0x153c49488d909aa 0x153e64c854b103e)) (q (w 0x21ba40fc4d50359 0xa42f8454f8a9e 0x215c09d8b768be3 0xa4409882b1082) (w 0x20c456b81f291b3 0x7ce42f886b1036 0x1fbe3fd81ed0fdd 0x31e44398c851091))) (q (q (w 0x152c269854e92c3 0x14fc59b83948a97 0xf4c552453b8a76 0x21143f888610a7f) (w 0xe0c2a7c85d10ca 0x2ac427547f18712 0x217a4c3cc2f096e 0x143c0e187f10706)) (q (w 0x14ec49c81ab0382 0xe043d847f18a96 0x70429d81ab0a1e 0x1f3c618862e8f63) (w 0x12cc4504a8196d2 0x104c55887b08967 0x152c29d84b70a8e 0x1c1e01487068f63)))) (q (q (q (w 0x17447e83af0059 0xa0c54081e306ba 0x362c51082990b72 0x143c2a78707108a) (w 0x21142e18b611272 0x4cc09687b1015a 0x151c2098987039a 0x2cec0e0850f096e)) (q (w 0x60c0bf81850356 0x1fc42a5853b1272 0xe04494412d8052 0x21d429f87f282ff) (w 0x2834438418390da 0x1a412741858052 0xa44f7424f80c2 0x61649c81848a7f))) (q (q (w 0x153e287854b0a76 0x136c2a38413130d 0x14ec4384707896e 0x1b7c1af8d3e8f63) (w 0x1324253865b0256 0x37422083970ea6 0x322c214842d026e 0x1dc43a68487196a)) (q (w 0x1f8c509895f129e 0x31e41e98a491196 0x1c3c43e887b10ea 0x21143d883830f66) (w 0x21b449c86350a1e 0x153c0e0853b10b6 0xa42a5812d02fe 0x152c29d870710de))))) (q (q (q (q (w 0x14ee5098874825b 0x21b22a5cd050a95 0xbdc54184870a76 0x4b42c0899f0a1e) (w 0x14ee1c18928825b 0x4b4269850f0309 0x21c426d870e830b 0x4b426981850a9f)) (q (w 0x216a096c86f0a76 0x17c443b41858702 0x21b417b887d10ea 0x221a32dc12d0a1e) (w 0x7f42cf46df83ea 0x196c437459f875e 0x143c35985f08cb7 0x21ac433885d10ca))) (q (q (w 0x1c1e269865a8be3 0x6d23a9c9e710f9 0x1d4c438838309b6 0x196c2f8850f10da) (w 0x21bc09687070382 0x6d62ba8b8e825b 0x219a2f8c4b719fd 0x104c20c87170fb6)) (q (w 0x38443084b70a8e 0x143c42e854b185e 0x91a32dc12d0382 0x196a123c419081a) (w 0x30bc2f847078702 0x17c6096854b01c2 0x7b41158b830b19 0x21ec42489610b46)))) (q (q (q (w 0x1f843c5887710e6 0xa41c18845113a 0x12dc2a38419081a 0x17c409680e10cb6) (w 0x196c1bf87070a96 0x8ac49c89608be3 0x103420c85dd0706 0x151c4948247108a)) (q (w 0x4b42a580e1096e 0x142618e24848f 0x78412682cf14f2 0x17746d685c11a2a) (w 0x106420687cf0c56 0x12dc1c285470826 0x91c2a580e10be2 0x143c3ed40e1825a))) (q (q (w 0x2184070885d10ce 0x91c1bf854b0382 0x2d42096cb3d01c3 0xa43f042478a8a) (w 0x143c4b784f68a97 0x21bc09689290706 0x17c61c18be689ef 0x14f432dcaf70729)) (q (w 0x3842bf8c451606 0x113c03b87008e0f 0x1c0643b87f310d2 0x15f42fa86f50f49) (w 0x22cc4c0858d147e 0x1de43b88777053a 0x7b443b85a30906 0x152442283fd1b6a)))))))))) (q (q (q (q (q (q (w 0x18d428784b70702 0x21b42e480e10d1a 0x17c4438887b10e6 0x13dc38389291092) (w 0x1364387412d825a 0x28641c08e2889ef 0x21d450984870706 0x15f6014886d0a1e)) (q (w 0x20cc46484d9100d 0x143c6af838310ee 0x21c443685430a8a 0x21140708ae30a82) (w 0x24a42a2857d0702 0x1504424886f12de 0x13da2bec0e1025a 0x21c4571857d0706))) (q (q (w 0x38409685411252 0x13de0148a0e825b 0x2e122bec5f91b55 0x25a441c45f1843e) (w 0x208c44b88990ff2 0x60c43745f59116 0x348a0c1cd330376 0x1bd60f085c11956)) (q (w 0x21b406781830be9 0x16f46918d43044a 0x7820c1c1d5108a 0x255a2fac37306de) (w 0x17d40c18581069a 0x104c20d853b0dea 0x152434f836f06e6 0x24a428784b718a6)))) (q (q (q (w 0x38409684d30cc6 0x5fe09684db02fe 0x21da0c1c4d30259 0x21a443881bb0ef2) (w 0x170431541bb90da 0x168400d81ba8deb 0x20746e488328037 0x21c4604877d10de)) (q (w 0x348c11280cf0b86 0x75437a85f10036 0x78426d853b17ce 0xdbc1b984130836) (w 0x12dc62985490d3e 0x143c1c088450306 0x5fc38386631252 0x4b412380e1025a))) (q (q (w 0xdfc494401b81c2 0x26c43e2401b8036 0xa40cd40e199f2 0x5fe014819e825b) (w 0x159a0c1c0290ad5 0xa40ce419b8052 0x67e01481a0833b 0x13e20d0c02911ed)) (q (w 0xa427a41bb8052 0x896014856883ab 0x13ea123c0290ac9 0xa4214441b8052) (w 0x10ae014842a8853 0x10b2213c029084d 0xa44be442d8052 0x13e6014854c89eb))))) (q (q (q (q (w 0x1dd227dc0291415 0xa452c453b8052 0x159601488ce8a9b 0x29222b3c0290d5d) (w 0xa43f245698052 0x17c601487e28ad7 0x293a357c02914ad 0xa431b46f58052)) (q (w 0x1c1e014891a8c6f 0x234a3a9c029172d 0xa45d747758052 0x1ec60148a508ef3) (w 0x2d7a3e2c02911b5 0xa446847e18052 0x1f7601487dc8fc7 0x1f5a3f2c029123d))) (q (q (w 0xa468f47d78052 0x1f5601487d48fe3 0x34ea411c02914a9 0xa43f4486b8052) (w 0x221e0148d288fd3 0x3592445c0291a71 0xa46b7489d8052 0x22ce01489dc9143)) (q (w 0x3162464c0291b1d 0xa44a348cb8052 0x23460148982919f 0x2a72469c02917e1) (w 0xa46f248db8052 0x197e014865e91ef 0x3862378c0290de1 0xa4665491b8052)))) (q (q (q (w 0x15560148554923f 0x2372485c0291215 0xa405e48dd8052 0x24a60148c22817b) (w 0x2c624a3c0291721 0xa408549698052 0x25f60148b428217 0x291a1c6c0290719)) (q (w 0xa46df49838052 0xa60148c18930f 0x327c6b186070ced 0x267e6e7856a8cef) (w 0x18ba4d8c3d30e05 0x32da4eec5fd1b5a 0x21d440e885b06d2 0x188c54749e790fa))) (q (q (w 0xf7c499462388de 0x24cc2308b5093df 0x283603081889417 0x1f92507c3811089) (w 0x10ea51fc3d3046a 0x2142154a47811a 0x110428982249493 0x294609c819c949f)) (q (w 0x60a52acda702fd 0x1c2a52bc6e30ee2 0x1c2a06ec4a901ba 0x28c2257c4af01a6) (w 0x256c1124a59893e 0x2a6c1368a2892b7 0x494069812c94f3 0x28b43b840d38202)))))) (q (q (q (w 0x2a7650d80ce9503 0x159a060c0c10321 0x2abe0cf8aa591d6 0x33a558c4e5126d) (w 0x2b5e03581890262 0x2c6603081550311 0x1aba59dc1dd0b8d 0x102c2174b43846a)) (q (w 0xf141df89aa885f 0x22c615088b096bf 0x1fca5b0c1b3100d 0x1d7c20d4b77889e) (w 0x11a43e0475f8c82 0x2e1605e887a9707 0x24625c8c65310f9 0x10a248cc14b0276))) (w 0x1d7420d4b9780ea 0x2ebe6e385f68ebb 0xbde49c84d305ed 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,220453289410566),(13,133605495619790),(20,38689205310399632244293664),(21,1035937327380496551),(28,1914089222441615402),(86,927837191354318991),(87,13577312604388663763017),(94,74961887142613322904313953),(95,986374640459923590),(96,544756790596415182150296567953),(105,86448526531346436739768339),(110,28110587807869520008265734),(112,37783396492986988307562525),(133,74962256289190918019350625),(134,85771571437601),(142,1085487920612253835),(150,1288047087694594070),(168,27202970889757340920266758),(177,8080597252170094690443),(181,102261762416683),(184,837756402579759239),(185,981886983952629915),(186,123709286916303),(191,1288047087694561294),(193,1585337444088807456),(194,1433658),(205,1585337444088905760),(206,1288047087694594062),(207,1288046537603203086),(208,1585329197751148561),(214,86871888822305),(218,8670879544034477555811),(219,139104530112690),(221,1558296054712582170),(222,8670956116774760267930),(224,1094496220117319739),(234,1558296054712647754),(236,222104838832168),(243,56825306493165181198278796),(244,13208413748962376736809),(248,10847144907794660253719),(249,41875103893079899000691297442077204512),(253,571983915489858026226276548746),(260,129755929460842),(269,1089990970483851399),(274,12987084341976316379168),(286,5030631863957386563715866889134251),(291,1585337444088905808),(295,8633859946850014077069),(297,9298240006267967193133),(304,128452353101016640017219596),(311,5111711970866114490478215791067284),(324,71335294263840300300902575),(326,100067437764751),(330,123708951281806),(356,17531416866987303042629638),(358,34456525915544701768908806),(361,9187577560622870315190),(363,601694174053453080856019460127),(373,921139219441970303187357958226),(377,133605830893749),(379,2064513),(382,139104060121269),(405,986399382491603083),(406,4427475311459307946008),(409,133055537864839),(411,129207784546474),(425,9335174031210683580598),(454,4722911480553876881456),(463,1837524727892598790),(478,986402131404865678),(481,62871485144761566481203340),(483,1117024664621293736),(486,128103306305670),(488,27506161805062804009533446),(490,139104597278893),(493,32039633624114613744893962),(494,67797402372312750923445173886997069834),(504,8117553796213143863435),(507,8634062630277010899082),(508,8634116677870720508108),(525,1558295504352788506),(531,1504246261309063238),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(535,981899631356141706),(555,55616380669045303061651592),(561,586835264922934209310628372494),(563,4929219814729464436649060711317654),(568,15101206673),(571,123709286916241),(576,1080987069898670224),(577,12987016787981905813536),(578,72543814313632103021019278),(584,4206317070399232958482),(599,28110329535413350150782982),(601,133605495578802),(623,1085491220019675289),(624,16711778457),(628,1139541013624946888),(634,576478346570022926),(635,576511335945879578),(636,1585329197751205905),(637,68727597850680),(638,936862535571259531),(639,133055739748507),(659,123709890977992),(669,36574175471427284195803168),(671,1292603468309823520),(677,3440768),(678,576491542320398358),(679,136904231338017),(681,1094498418536603798),(682,12322861933837510909966),(683,309514329630138465305336471574),(684,38688983890906357032017937),(685,1013423729303273619),(686,4722722284834474115089),(690,70376865300536),(691,3539072),(692,3408000),(693,3506304),(695,121510196502728),(702,76473708761182573486997692),(719,127008761045127),(726,8634067138824709456011),(727,931039717589282765553613455432),(728,36271648864101102147436584),(737,927828394320977935),(738,1139543212312764623),(751,4169450606599229530144),(759,119857237205085),(760,3473536),(761,63140926257732844179407098236942032968),(762,139100906021032),(772,1121528812594897041),(775,626471413208890032881357258924),(776,623997044324487282064853745838),(785,596758131924656327539518218446),(795,7708172398800220013494626989596701),(799,1878064824006098994),(806,9003105606938620502163),(813,1094503917571178700),(814,1040455771018895529),(815,316950131222090942203143397408),(816,921139219441970303187357696050),(825,9150688575525389566132),(827,616567288468577138173910843565),(828,990912328303370379),(844,1022612225890252600466699935773),(852,86871888371745),(854,128650578813027),(855,576493191252230170),(862,213856219643910),(863,37783101309053563100954672),(864,216055242899462),(865,66497856824778177679360139),(866,213308745809960),(867,222652312666118),(868,224851335921670),(869,224853617901608),(870,128658296430691),(871,3449143),(872,1085491219147604166),(873,3514655),(874,3547451),(875,123709756661963),(877,132502963167313),(878,3547417),(879,1121523314097250473),(880,3547421),(881,3383583),(884,1139543761732993233),(885,896306371543924372040243961903),(886,91277847339953085911261201),(887,218256548134952),(888,14508844018487257410519054),(889,3187043),(890,576478346570055702),(891,1139531116342124698),(892,113812741693515),(893,3350823),(895,3252597),(896,72540862415688911043289126),(897,32644945066125572801159182),(899,37782916796570231252451357),(901,3099395317538511470598),(903,86871619936289),(904,8117414157133615882380),(906,17833685210871661313736710),(907,9150670557827942711496),(908,16443343048),(909,1292563332980850710),(910,3547447),(911,2103172047373022330904),(912,114852565058373787260248124),(913,15101305051),(914,1035943376841785487),(915,544759813427198308464242081834),(916,115462613680263),(917,4612122900030191558685),(918,129758144315491),(921,27808651491856696322809878),(922,218258695880776),(923,1135043461982617789),(924,3318099),(925,3318109),(926,4722722293080878473238),(927,224306009833544),(930,1103511116020621519),(931,1139544861981777981),(932,3383631),(934,3481935),(935,3514703),(937,4169450602747650113553),(939,1090000867430719627),(941,23112771413865797096586031300520264548514798460987),(942,1292583126337929242),(943,34760233285631686878838810),(944,32342381650910976496230442),(945,3514715),(946,32342344752912628957028366),(948,29017651170518961222123548),(949,4722803375466290036753),(951,68725987041312),(954,70375254392864),(956,4722780864068108902429),(957,1058466323049701515),(959,1085497268005249232),(960,69823804961424090900816010),(963,132506252378321),(965,3449191),(966,3481959),(971,123709823721632),(972,11437765008663691845682),(974,38689205256323997699883030),(980,37480832969660159670714408),(981,127006948868234),(983,13651153631026661179442),(984,563012083009781840),(985,123155906691105),(986,12322934001327489499150),(987,139104060407869),(988,3416435),(989,35063092006408789468790858),(990,1670861853187981326),(991,623996742093032377856596467912),(992,7261726632732959085979889155498082),(994,4722884455657577693222),(996,1094495116645810315),(997,127007486197902),(999,132505983885488),(1000,76473708761179823500034248),(1002,563016481593065532),(1003,576529479565672540),(1004,4685546137609459657245335354990652),(1005,62128917282895),(1006,66528239034471),(1007,55616491349509745386070151),(1008,576524531696156754),(1009,576514084792041504),(1010,24181431311148993462222862),(1011,36573880323514957748928556),(1012,66526963695648),(1013,109412398870107956041179215),(1014,1008893188419747873),(1015,8486322008206566809616),(1016,86446239585456102966550542),(1018,1080977169931051089),(1019,8043708236831480209423),(1026,71032730817082911062605962),(1039,123705662603297),(1041,576493741612089370),(1042,8486340030308973068315),(1051,9298140884736309698590),(1076,131951059410991),(1077,10551803352778528759833),(1087,76473450479738993033724076),(1088,8265069139324829949967),(1091,544988887400448032),(1093,28455182449),(1094,129207717454027),(1096,9298276025712023183453),(1102,563012083009732650),(1104,63145347830456800377835441619514777626),(1106,856730678146176996341057290266),(1108,1121528813870096557),(1109,12322906976431257542726),(1110,14228791499),(1111,113813011112078),(1112,11142342353119804121105),(1113,4722848401019082522671),(1114,139104396075212),(1115,10551947470165694996502),(1116,6420237140058287759494),(1117,1058459725644046478),(1118,932357836364963985),(1119,3449209),(1120,1094503917638443206),(1121,14228750489),(1122,37783101309046414865981457),(1123,2892063),(1124,316950431165883833704062992415),(1125,576487143736950822),(1126,3088695),(1127,4722830383871055749134),(1128,7600842271573506523158),(1129,576493741612023834),(1130,4464634545523806453830),(1131,131947905556559),(1132,708176662587380121594640662619),(1133,4722722284834474082321),(1134,70376865202232),(1135,1058466873409683663),(1136,74962367014719950362837190),(1137,133605428519114),(1138,116562125701262),(1139,116562259992721),(1140,133605830647955),(1141,3547423),(1142,129758144512043),(1143,123155504037921),(1144,11142297321521979711530),(1145,76473524293741835720483018),(1146,2482463),(1147,4722884429816101527578),(1148,10551947470165694996494),(1149,11142315338119512449038),(1150,1094477525801844870),(1151,9150670557277851353295),(1152,14020088512500382261301),(1153,1139544860908814445),(1154,1085484072322023622),(1155,12765583798204147130397),(1156,10551974489564368805902),(1157,12987084357369814319133),(1158,121504357154906),(1159,1139543212648366288),(1160,9335147004664445804751),(1161,127007485771918),(1162,1013430323420307610),(1163,1139547611231568050),(1164,851248505401106459),(1165,576527280341049400),(1166,3514721),(1167,38690238458684245210308687),(1168,9335137998015349260457),(1169,990912328102027398),(1170,120407060603014),(1171,2892123),(1172,8929278100440655380518),(1173,3416379),(1174,2580767),(1175,9335038906177552965786),(1176,87421711769734),(1177,127007553347786),(1178,1139534414675706009),(1179,139103322218696),(1181,1139531116141191322),(1182,1671321),(1183,3481903),(1184,8634116679520659046607),(1185,986375739971616902),(1186,120407194820742),(1187,12766200861180406939674),(1188,3547439),(1189,15975344268833882234894),(1190,139103053766856),(1191,3416445),(1192,213310893555784),(1193,1139539913039519898),(1194,87420973473870),(1195,1139547611231699122),(1196,1094504467595583658),(1197,12359895043470191624224),(1198,1139543211977187537),(1199,3416411),(1200,69520835506141548071215146),(1201,114363102470286),(1202,16644964481),(1203,9335065927774847107184),(1204,38690238436157450241933344),(1205,9335151509361906786461),(1206,1139543210634641553),(1207,16644833409),(1208,990912328639307915),(1209,13208413754460270542886),(1210,8633787858466026315806),(1211,66196252509633430609363084),(1212,132505111175335),(1213,9150670557827942449320),(1214,576522881220599840),(1215,16174882992),(1216,3481969),(1217,4722776342873476685846),(1218,1135030266030686301),(1219,10551893420373096783894),(1220,3383659),(1221,37783396492999086157127754),(1222,1040445877024571527),(1223,6369256027706776000641441565368346),(1224,3449203),(1225,6494024117452704669832),(1226,132502963200105),(1227,133605360877718),(1228,120410684883144),(1229,10671546506),(1230,113812742193233),(1231,4722776328030002585614),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,9298275992726473170974),(1235,11142315338119445266446),(1236,132505379938511),(1237,1058466322915647686),(1238,13872496542762679066649),(1239,13208332681418425950255),(1240,267427390608980068933149515790),(1241,129207784136843),(1242,1058466322848465038),(1243,129207784038539),(1244,111225640025575111036100625),(1245,1843404),(1246,1139543212648317098),(1247,1139544861244612796),(1248,1139544862318485724),(1249,1139531116342493384),(1250,136355885498548),(1251,1302582),(1252,139102986403957),(1253,139100838338653),(1254,3481963),(1255,32644945066126123295170586),(1256,139104060407989),(1257,11585073225236054728730),(1258,109411771653779054783848495),(1259,3416427),(1260,12987052816778052313120),(1261,5132063720829772909830683678605519),(1262,1085496716772851885),(1263,1085497268072218825),(1264,9335151511563211866284),(1265,14094508182),(1266,1058466323049865370),(1267,94909975052706117683920943),(1268,113812943978638),(1269,16711950540),(1270,136349642858551),(1271,1040451924406165709),(1272,1013430876397363357),(1273,9335169523212338553032),(1274,120410617782426),(1275,85770296074299),(1276,8966171583096624423118),(1277,133605361270938),(1278,14161641672),(1279,123708951330966),(1280,13577366650333239574576),(1281,123709286916174),(1282,945869731268804746),(1283,114363102093451),(1284,116562125750471),(1285,1121523314701451409),(1286,66496823744058005491163275),(1287,1531950),(1288,1058469622188753101),(1289,4722848418613416312911),(1290,132505044336841),(1291,14094229639),(1292,121510129402006),(1293,1810641),(1294,563003285842837578),(1295,8634067138824709456076),(1296,9298244509318241820880),(1297,7505387856700126030729720984199195),(1298,7637672709877644050571),(1299,13356005721448725102666),(1300,1121528813870252208),(1301,15101165721),(1302,3383424),(1303,133605831123122),(1304,127007687565462),(1305,1058466873409265803),(1306,38689205310399632243949594),(1307,32039412254177976394006534),(1308,1139539913509396685),(1309,1139539913509298381),(1310,936862535235395729),(1311,264946674421302480245042307086),(1312,1085494518957400233),(1313,13577348635934797389872),(1314,123709890978001),(1315,936862535235281035),(1316,12322785372643577421855),(1317,23879015370781403396653070),(1318,15200693646216236204092),(1319,106390194929469433955590176),(1320,10551803340134145040398),(1321,56221766037669437796352171),(1322,14508844018487257410486286),(1323,1292603468309725216),(1324,1040451924338589843),(1325,76473708761179823164465352),(1326,114363102478471),(1327,115462614106247),(1328,8634058125577939419334),(1329,1085491219147604103),(1330,1950088878576943126),(1331,9150404799263593086998),(1332,79171347030041),(1333,13208413754460270772294),(1334,1121523315976364201),(1335,1121529913046130869),(1336,127558852821203),(1337,1040455772629491847),(1338,1139547611231781084),(1339,73450877631245545411035336),(1340,1121528813870252205),(1341,12765561280205473407007),(1342,74961665912330613857763511),(1343,1058466873409683661),(1344,2891904),(1345,9298276039463033012434),(1346,9335110967620082966728),(1347,891425031574052344718489616454),(1348,74962293205222906998137032),(1349,1085497266528428203),(1350,1139544312226996437),(1351,8707921672962785788108),(1352,76473524289237686672859340),(1353,1139544312227045589),(1354,1139544861982859464),(1355,851282595832750218),(1356,851278747542053002),(1357,1121528814205984976),(1358,8154253602084701175944),(1359,10551893412126692425745),(1360,9298244509316563935374),(1361,9335151511563212128460),(1362,2351232),(1363,1013430326641533073),(1364,123708816728209),(1365,1053937981860438159),(1366,73446966471072129072193565),(1367,576477796478664718),(1368,139103322218649),(1369,1139531665762771132),(1370,626470506182420868841535291536),(1371,12282159242),(1372,916142128071627735384957280306),(1373,120960976576539),(1374,127007687098503),(1375,34759974995184208725999622),(1376,856689267197407851383156326406),(1377,14020592919508079771740),(1378,1139531116543705242),(1379,1139544860908806301),(1380,9298240006267967611082),(1381,76171292834334579537576138),(1382,9298240006267967471818),(1383,1058466873409667279),(1384,1302574),(1385,76473745650166570851860680),(1386,76171182131347190535807180),(1387,4462645157823652441288706662539409),(1388,1139543212648267957),(1389,9335169527061367455956),(1390,544757697290793403921059741836),(1391,14094033031),(1392,1062978719844114637),(1393,139103053611165),(1394,76473450484245341574242449),(1395,1666456664415027250),(1396,132503232192657),(1397,1139547061408858332),(1398,114852675792886373922201692),(1399,132506655146185),(1400,15089792453708613804042),(1401,1666456664482406450),(1402,136904701657289),(1403,133606435250377),(1404,1801502528748806162),(1405,132506990485680),(1406,132506990543049),(1407,76171477315286115515269330),(1408,1094504467595583690),(1409,139104530219221),(1410,16309305557),(1411,1139544311555596466),(1412,1139544311555612853),(1413,1085496717980950733),(1414,115462009725063),(1415,62871706699349633019265160),(1416,127007687368839),(1417,120410684342406),(1418,1630361895557636173),(1419,198465338834984),(1420,66496823753066854013345931),(1421,1085494517883805879),(1422,114852565094406983399596124),(1423,76473450479738995181469900),(1424,127008761258150),(1425,1139540462862295195),(1426,73450951463264434129682638),(1427,139104396075209),(1428,1139544311555645621),(1429,10268893322),(1430,1058470171273437386),(1431,1085491220020101280),(1432,136351656902713),(1433,76171182131347189529133243),(1434,132506252443808),(1435,9298244509318174744777),(1436,120960977158219),(1437,1117024664621220021),(1438,16980386013),(1439,9335169527061703000269),(1440,121510733349021),(1441,4722848400468722704410),(1442,8560329705972183711912),(1443,1139544862318362829),(1444,131955220553809),(1445,1085496718383489169),(1446,1085496717980852429),(1447,132505379938449),(1448,2040012),(1449,71032730754029767500349595),(1450,1121523315976560841),(1451,1094495670428213395),(1452,1139547610493149365),(1453,1139547609687875765),(1454,1139539913039519931),(1455,129207314800841),(1456,83565098557457),(1457,1612416766616059942),(1458,1139540462862180509),(1459,1139539913106366621),(1460,797232803033186448),(1461,1058460275534078091),(1462,9335137998015416770772),(1463,139100905865373),(1464,113259361722383),(1465,1094498968963309715),(1466,8892393620597372199057),(1467,79172421165135),(1468,130306826453197),(1469,139104933011675),(1470,1139544862318100653),(1471,986403230916870298),(1472,76473745663681218024734920),(1473,7261726632733180496448369571192930),(1474,9150620989088540393569),(1475,76171514199765411257778348),(1476,127558852821199),(1477,129207314849999),(1478,1058462474557808840),(1479,8670987639222433071242),(1480,138546586230899),(1481,932325396946477190),(1482,113809252556943),(1483,12322785372643845726225),(1484,986399382491603098),(1485,13651153627726985224245),(1486,76473708765686172778922184),(1487,114363102224523),(1488,1058470171206344843),(1489,14020088512500852293692),(1490,1008927827197239452),(1491,309517351981630540618521722909),(1492,1612398074985767010),(1493,819750800968704143),(1494,14832722120),(1495,307042983687456023622700843014),(1496,114363102478351),(1497,62871558931738411075223692),(1498,1094495119531794579),(1499,9298244509318241714379),(1500,1121528813870244045),(1501,1058460275534569670),(1502,133605830877331),(1503,851282596369686674),(1504,113812742193227),(1505,1139543212648112304),(1506,1040445326933483655),(1507,13355924648406880313355),(1508,1040455772629557383),(1509,1044962120432017543),(1510,1044962121035997319),(1511,133055538421906),(1512,127007485812883),(1513,1117024664487215302),(1514,133606435250389),(1515,130306356682952),(1516,626472622208523650349258932396),(1517,114912857890961),(1518,5903674262249538740366),(1519,111225898316026437949849648),(1520,15100780689),(1521,1139543211507310793),(1522,139104932995309),(1523,123155906789409),(1524,139104597410001),(1525,1139547610023592096),(1526,139104396091617),(1527,2974031),(1529,8892375600151817486536),(1530,8634067138824441004232),(1531,136904298864847),(1532,9335174030110165172429),(1533,9335151511563211866289),(1534,9298280542513306992820),(1535,136355549880497),(1537,1094503917571096746),(1538,114852675792881974466011165),(1539,113809520967815),(1541,1842004685268148230),(1542,1824007878944710662),(1543,123709890822301),(1544,1058459725644292241),(1545,139102986346675),(1546,120960977551507),(1547,132507057873121),(1549,70375254491168),(1550,1085496717980573866),(1551,1085497266528559277),(1552,66497856869826268782346380),(1554,114363102011527),(1555,1139531116342476954),(1556,986405430275653771),(1557,38219138714800128892264596842663231622),(1558,1085494517279613073),(1559,1135030266232520905),(1561,8265082710607321956496),(1562,98416425255046),(1563,8966135548799832473746),(1564,114852675792886373519163437),(1565,1035943376841785478),(1566,133605831172274),(1567,8966135553747634798738),(1568,6125438744705404038538038238920710),(1569,8523413684433464967302),(1571,117111881121927),(1572,1040445877024710791),(1573,120407194779795),(1574,127007083511974),(1575,127008761307302),(1576,8523413689381267292294),(1577,76473561110659443088392348),(1578,129204025663563),(1579,1612416766616289318),(1581,11437499272096421175334),(1582,14161666190),(1583,986402128183541899),(1584,127008760782983),(1585,132505379897520),(1586,1139531115805270173),(1587,113808983597131),(1588,9335146996416699236506),(1589,1121528813870399654),(1590,11585118260682304167978),(1591,9335092956520846581959),(1592,30829600828698431366184966),(1593,1121528814205788361),(1594,9298276039463032750258),(1595,13577731441903123890273),(1596,113260301246479),(1597,9298276039463032791218),(1598,1094503917571063974),(1599,1094503917638443174),(1600,1139539913509134509),(1601,1085495068646342832),(1602,4722830383870988599310),(1603,1139543212648366256),(1604,4237642543515028428393852329292736487647207468),(1605,12987052816778924777545),(1606,8966153560996902494342),(1608,1139547611231781052),(1609,8486321992267675230262),(1610,1094495116310208651),(1611,1139540462124204220),(1613,9335169527061702738093),(1614,1085466478122467473),(1615,1121528814205984944),(1616,1139543210836074669),(1617,576514084724539421),(1618,7490215850328657715346),(1619,1139547610761617589),(1620,1896078671618916402),(1622,1139547611298930908),(1623,1139544862318485692),(1624,1139547611097432272),(1625,1139547610761887925),(1626,12765628834750780792858),(1627,11585037196439035723823),(1628,136904970092714),(1629,16108036281),(1630,13355929156955920621615),(1631,1121523315976298665),(1632,8892398125847945208020),(1633,139104060145757),(1634,9150670557278186627245),(1635,1085496717645291693),(1636,1058466322915647630),(1638,8302021236950171861131),(1639,15101141145),(1640,8892344068353730928655),(1641,86321931624589),(1642,1139539913106628796),(1643,1013424279126278301),(1644,129206643695786),(1645,7600878300365559554063),(1646,1139545409590984885),(1647,16980254908),(1648,1013430876397363345),(1649,13208386729564038815782),(1650,1058466322848104590),(1651,981899631557959818),(1652,87421711769690),(1653,85768416796697),(1654,9150666051479267508390),(1655,8486511142352177471567),(1656,8707921672960638042284),(1657,73450951463264431780536494),(1658,1121523863249158325),(1659,8265069165717538734161),(1661,1837537373954220104),(1662,1062942976655351883),(1664,13355924648408021327914),(1665,37782510941167466200686609),(1666,15101304989),(1667,9150404784419448447030),(1668,13872496542763753201720),(1669,15089576277628300705802),(1670,990912328102273181),(1671,9335169527061367193780),(1672,111225787599529898527817745),(1673,11437499272096421175318),(1675,4722776353871411855374),(1676,133605361016971),(1677,130304208887976),(1678,981870484633411611),(1680,75264524642109965081100456),(1681,1139547611231748280),(1683,8633913996085943459883),(1685,86441553675605619815735313),(1688,264946673646399610962649014289),(1689,16107184225),(1690,1085495067438088337),(1691,133606300934298),(1694,134705208270977),(1696,747786514375139103323181146126),(1698,109412398870107956040917039),(1699,594274089419844137426158207116),(1701,8744693534779314937998),(1702,6936696433977169379421),(1703,1058466322848006215),(1704,222109000056931),(1705,15089702393262884872232),(1706,1842038771873669164),(1707,626472622208528154501192302766),(1708,1914089222441812010),(1709,1058466873409659027),(1710,1058466322915647623),(1712,1751932692720738310),(1713,1121530463808970936),(1715,1139539912234213546),(1716,1085496716705767594),(1717,1085496717511073962),(1718,936862535503978671),(1720,1751930493697449994),(1721,792729752825872427),(1722,123709085573273),(1723,9335137990317962666160),(1724,8301994203254759858316),(1725,1121528813467697312),(1726,8855148809893817745441),(1727,123709823328401),(1728,1139547611231649980),(1729,14314948153214964662301),(1730,1121528814205984849),(1731,1612416773058781222),(1732,891425031574052344718489354278),(1733,132505983910064),(1734,11437526291494759424041),(1736,299598718729367594470465421318),(1737,1121520016233332893),(1738,3911169165217732329512),(1739,9335174031210683621558),(1740,8195009592078595304595239553302568),(1741,1360184397399375886),(1742,1823983689688825871),(1743,1139543212648169648),(1744,1085491220019667089),(1745,1085491220019650705),(1746,1085495068646301872),(1748,8670987648569691422859),(1751,9335147005214604058805),(1752,1010267275345448851108805279782),(1755,1139534415481405600),(1756,119855156830240),(1757,138553095626784),(1758,1121528812259319953),(1760,9335110971468507898056),(1761,9298140877039728304144),(1762,8265136755452319170704),(1766,1085497268139008167),(1769,76473450479738993235148974),(1770,981886983952621703),(1771,66498483964537087903039633),(1772,321263112565330333312722423503567937839244),(1773,1499182),(1775,55617266144289887205113992),(1776,62870378371646739346210952),(1777,62870046285209169762017416),(1779,1837511533753065478),(1781,7711459685072970612876),(1782,7674566190327541407759),(1785,1824007880823758854),(1786,5050916749743348250800121921994896),(1787,9335174030110903369933),(1788,98967926169768),(1789,128105185681579),(1790,108203104088588605979025455),(1791,133606435201243),(1792,614090803558139169737283010694),(1794,83569393541151),(1795,1139514621117661341),(1796,1135043461848514770),(1797,66800715464475091397607563),(1798,72846414748459278496555184),(1799,1117015866649149592),(1800,8117553796212875042955),(1801,1117024664487215311),(1802,1058470170803527819),(1803,9150593983438795243670),(1805,127007821783182),(1806,74961665912330613857640519),(1807,8043618171433854951451),(1808,3874072990348069928984),(1809,11585118260681968443421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67249cc40d07e9 0x20ca5f8c75111d6 0x1ecc3f988751a62 0x302669988709803) (w 0x2d1c1c5840d1ad9 0x306619d8c0905ee 0x1a8c1c28ca10565 0x18ac34285c11832)) (q (w 0xbdc5a889a90c5e 0x30662698c09099a 0xe241598ca116f9 0x18ac60c86850b82) (w 0x2d444d486050c5e 0x134c60484cd05ee 0x1a8c1b981e096fb 0x216a60cc2f7194e))) (q (q (w 0x1a142e08c1916fa 0x2d444d486050c56 0xbdc26984cd1812 0x18bc1478ab496fb) (w 0x24dc1ca8e1b0c0a 0x11a426584d10fa2 0xbdc5be896f12ca 0x2df62e08c18851f)) (q (w 0x78260ccc6f14c1 0x1a9c4e88c239942 0x138c6044c3185ee 0x2ec70d4c4592ca) (w 0x26ec1c986050c5e 0x15cc17b84d312ca 0x17144b24c59851e 0x17162698c5905ee)))) (q (q (q (w 0x36f417b8be51861 0x17144b7828f1812 0x11b42358c088b8b 0xb441ae4c31851e) (w 0x2aac005870310b6 0xf3c280806f0126 0x2f8c48288e5148e 0x1a7c1ca8875077e)) (q (w 0xbdc2f186050bf2 0x12dc30481e10532 0xab4422896f1b7a 0xa3c61885c51b16) (w 0xc741c542d19812 0x10e4262802b012e 0x1a8c5d682f5086a 0x31cc54d82fd194e))) (q (q (w 0xab40f08d3d05a2 0x36f425b8d8b0c12 0xa3c17b896f1812 0x24da015cc310b8a) (w 0x1714015852b17c6 0xe52147c2f71862 0xac29c853d188a 0xa3c17b8c310b8a)) (q (w 0xa3e26989648057 0x1fe2168c02b10d9 0x12a42b087350892 0x19841a18cb50836) (w 0xa9c37f81e105ca 0x17dc42287a5055a 0x22ac6808231046a 0x1d3c3b189d70f72))))) (q (q (q (q (w 0x1a342c5878f0f12 0x18544b7867b05ee 0x15dc16883d31812 0x1234163875e85fb) (w 0x8e41188bae8893 0xd243a38cb4891b 0x1e7c36a87630a03 0x11242468d010f42)) (q (w 0x18ea2b0c3d30d1a 0x1e6c3b08991095a 0x12344a88d010912 0x15840a7814d0d7a) (w 0x1a3417e83990736 0xb44604861505ee 0x12b43dd42fd8aee 0x1e6c4c884ef05d6))) (q (q (w 0x8e428042eb8b9a 0x5342244501829e 0x106c17581d48893 0x1b243e1873f0912) (w 0x641cc85010892 0x1e2c3b1858d0b16 0x1e843cd879f0daa 0x1a142e082fd0b9a)) (q (w 0x1814317862b0b42 0x1a342bb8b5107fa 0x25bc33d8c0905ee 0x2d1a175c2d107a6) (w 0x21e43318b510382 0xac17b886f05d6 0x2fd20e0cc0912de 0x70426b894d17f2)))) (q (q (q (w 0x25bc01582f710ea 0x160a0e0c8731812 0x1a8c2ec886f0eb6 0x143c2a2840d129a) (w 0x17e44878bf90d0a 0xbdc0e08b27116a 0x706604896f0056 0x25bc315868516f9)) (q (w 0x70442d8be51812 0x706604896f05ee 0xbdc0e08be51535 0x2dc20e0cc0912de) (w 0xdfc42d42eb8056 0xff61a68c9685fb 0xe1c54c85dd1801 0x30cc13b82f7192e))) (q (q (w 0x3bc613886f0056 0xb8c16f800901d6 0x29d414c83fd10b6 0xbdc50d86271966) (w 0x7041e2896f1812 0x8ac11a820881df 0x86418e80ff14aa 0x1a1c41987b303c2)) (q (w 0x325c350838704d2 0x286c3138cb30532 0xf146198c0905ee 0x25bc077802b0382) (w 0x252c3a840ef85fa 0xf4c2cc842910e6 0x21bc2ee88750b0a 0x2c8c10c850b069e)))))) (q (q (q (q (q (w 0xb4464b826903c2 0x32cc53a8299087e 0x18a417b8a1b0c4e 0xf14619896f1812) (w 0x3bc424802b0382 0x8ac3de863c8413 0x21d443f85dd0aea 0xe2c632886f147e)) (q (w 0x1a84134865106f6 0x82442d82c3192e 0xac61980ef1092 0x9dc1e2843f05a2) (w 0x29d443c8cb30532 0xbdc4b78c090c4e 0x32cc57481c11436 0x30244b782f70c4e))) (q (q (w 0x2d3a077c1c11436 0x30244b78209899a 0x1a1431642d18382 0xb4423f84150d42) (w 0x25bc01582f701de 0x7041e28a1b1812 0x3bc10482ea81df 0x3be0e08c0912de)) (q (w 0xa9c1558cb303c1 0xbae604896f05ee 0xbac3168685168d 0x2114168847f082a) (w 0x70450d83c501de 0xac17b896f1812 0xbda077c4cb0057 0x15c430a847512ce)))) (q (q (q (w 0xd220e0c0ef0056 0x1f42168c25f04b2 0xf2407781c10b0e 0x3be17b802b09a6) (w 0x3bc43985b91845 0xbdc35389d10382 0xbdc5f681c10c56 0xac17b8b3d0056)) (q (w 0x70623b857281df 0x3bc14742eb8396 0x376c424402b8056 0x6a41c480aa81df) (w 0xbde5f88428851f 0x309c1e781371495 0x181c5b243fd8a0a 0x52c3ae88f88893))) (q (q (w 0x1586039819c8a03 0x350443188cf108d 0x171649683488b83 0x2a3a314c5f9192d) (w 0x1a9a330c5d90816 0x181c4de8cc704ca 0x18f44c8854a8d3f 0x1c0e28782248dff)) (q (w 0x2ab23a3c9810be1 0x18fc2b447518a32 0x1d6e042819e8c7f 0x17c23aec1af0ab9) (w 0x303c26f40398072 0x14540cd475f999e 0x15561e985548ec3 0x18c205cc0b91bd5))))) (q (q (q (q (w 0x11cc06747898b72 0x3cc0c4479b80d6 0x1e8617d8cf48f3f 0x1eee0ee81df0569) (w 0x29323dec9cd0be1 0x1f0e2f286b3145a 0x35fa496c1c91269 0x112c0c149359562)) (q (w 0x259628b81ba9297 0x278231cc6390835 0x320a4b3c1df0cde 0x14e649b85390b6e) (w 0x15aa3afc1cf0ebd 0x286c353496f8e9e 0x160c2dc890f0bf2 0xf4c01c49e18b0a))) (q (q (w 0x291e1e9841a8073 0x21ca525c40d0869 0x8c44d04a4d94d6 0x6741a4803f001e) (w 0x24ac2b586d30dea 0x110c39f4a558ad2 0x147c3f14443888e 0x5044b244478d6a)) (q (w 0x29ae6c5857292cb 0x25423ebc6530fad 0x2eb2229c45308b2 0x116621c843b077e) (w 0x14224f9c4d113e5 0x15a2547c505194a 0x1ef42e94aab8056 0x208453d881a8ba7)))) (q (q (q (w 0x52c43347bd902e 0x3814438481b911e 0x223e53285669043 0x25ee0ed860712f5) (w 0x2372532c2c30d5d 0xac46548dd8056 0x2ac622d8774955b 0x9942ed4b238d76)) (q (w 0x2a9447c4b658d4e 0xfbc12485e096fb 0x2a96552819c975f 0x26a44a687451381) (w 0xfac6d44bed88ca 0x2c3e2058b0e97e3 0x243a5fac1051305 0x24f2600cd9f0446))) (q (q (w 0x2f0c3144c09871e 0x1542174c239b3e 0x30c60ac8186885f 0x30229dc44b0a75) (w 0x21421640c18186 0x311650d8d8a8187 0x20e237fc5770dfd 0x27aa387c70f1042)) (q (w 0xac2b549eb9552 0x31961f485dc98b3 0x283241bc8371071 0x6ac5f387b302ba) (w 0x1fd467b889898df 0x6ac06287b28feb 0x1f2c1f7858498e7 0xf4c17b4c83989e))))))) (q (q (q (q (q (q (w 0x52c000819c991f 0xed41db861a8003 0x3296075800a9933 0x32ae21e840b0875) (w 0x6ec3de83691125 0x1b94495895f068e 0x2412372cd1d0fe2 0x132227ec9a909fa)) (q (w 0x1ef61d484a10232 0x21d443986ff10f1 0x14cc59f46ff8056 0xeac1ef843c9127) (w 0x124c613492b814a 0x1ba46db4cb38722 0x19a424c864a998f 0x33d637b8be69997))) (q (q (w 0x207441981af0fe5 0x33fe331864699f3 0x3072410c1211041 0xe4c54842418482) (w 0x242e35a890a9523 0x27c233cc5290cf1 0x70c58c4c1d8a82 0x1d8635a87609633)) (q (w 0x2f24a5c6bb1295 0x25c42d640bd8d72 0xfc64b883f08b5b 0x25a235cc519174d) (w 0x11a447f46b58d6a 0x25a60158b8491ff 0x2b5a1c6c6b70719 0x1aec48f4971839a)))) (q (q (q (w 0x119e2338a30923f 0x10e2533c02b14cd 0x2f256bc46b012e 0x1adc48d40bd8cf6) (w 0x246e01589288d6f 0x1f5a33bc1df0ced 0x1aec4be46b18d62 0x1f5e26989f28d77)) (q (w 0x2342311c4690c45 0xea423348d18056 0x15b62b686e888cf 0xb5a374c02b12c1) (w 0x14543ec42d78056 0x1a9420c8c908fb3 0x13240b287aa9253 0x59624e87c9132e))) (q (q (w 0x30923d5c3af17a5 0x1a7428447c991ce 0x318470d435186a2 0x2f5c21c469d98a2) (w 0xd9c61c4961915e 0x294409c85c492fb 0x75409b8d4c8b8b 0x179438341d58836)) (q (w 0xfce20583f293e7 0x2dfe028805516fd 0x216c4198c790a01 0x37ec3154b8590de) (w 0xcdc2fd86610c5e 0x2024082884c974f 0x5cc02581909013 0x9bc0c5417382f2))))) (q (q (q (q (w 0x16e46e6859884df 0x30e6193856497af 0x672523c14b148d 0x193a3f8c7f11c3e) (w 0x5e216dc4a105b6 0x1541fd4d1580a2 0x347e41b87e29a3b 0x34960d5818d17cd)) (q (w 0x21da694cba7163d 0x21b4439887b0a76 0x21a4378453b90e2 0x1ed467b4d2d8b86) (w 0x2fbc2144cf78852 0x295c0ce4bef8b9a 0x115e087845694af 0x216a68fcd1f1071))) (q (q (w 0x21bc43687f30ab2 0x34be41985598056 0x20e2378c22b0de1 0xac54048819102) (w 0x34c608780f09503 0x1f420b9c1730315 0x2b0c2ee47d18cc6 0x14543b9824d129e)) (q (w 0x194443e876103b6 0x245c1c2870f040a 0xe1c08c831d0c96 0xac1bf87bd05b2) (w 0x21c4250800710da 0x1c3c5fa420590de 0x2b0e403802b1066 0x15d42a5878b0b21)))) (q (q (q (w 0x21145c78d3383da 0x45c26483970712 0x216c004802b1586 0x176468d85e09587) (w 0xcae1f6832a9a73 0x186421b83970b1d 0x321447881ed00de 0x11a45cf4619887e)) (q (w 0x34f626887169a77 0x143c28a89c110f9 0x2a5e54b85dc9a7f 0x2fce25b8a1b17e5) (w 0x21c246bc8d7048d 0x2040bf410d821a 0x199c53782d29a83 0x3b407589169a87))) (q (q (w 0x304c4fe864a9a93 0x33ea4fec1e10cd6 0x304e0cd8183088a 0xaa615282a903c1) (w 0x30c23b4c4090ed1 0x1e5c38c4c3181e6 0x160432747198a82 0x1e5e16c84a10f7a)) (q (w 0x3823dec5b517e5 0x2f7c43d40e18586 0x2f7e015887710e6 0x277a6a6c3d30851) (w 0x8d44694d5f8c0e 0x21dc35b88729acb 0x3ac07181889adb 0xaac49042e385c6)))))) (q (q (q (q (q (w 0x17c44e685cc9243 0xac437887507a6 0x1fcc4348d109adf 0x27ec00d4d1190ee) (w 0x32360038c8c9b17 0x363e119807d1909 0xffe1ff84070b99 0x83e10b820f0b19)) (q (w 0x28a210bc60116c9 0x23a2203cc9f082a 0x24cc00d46018afe 0x18143538533081a) (w 0xfe61fc801a96cb 0x127450b8b1b0401 0x78433586a507f2 0x357c2ce89790516))) (q (q (w 0x22d41d285b712fe 0xe9666f8b65072a 0x21c21fccb0b174d 0x214a2dbc80719d6) (w 0x8d4478497f9926 0x2d9644988b4942f 0x2e9e5c58b5f0729 0x159c47588b70309)) (q (w 0x4142af88210056 0x542649c8071092 0xc446898011007a 0x1c74484812d01a6) (w 0x1a043e688eb0dba 0x243c43e86531216 0x20840158183087e 0x612069c1050abe)))) (q (q (q (w 0x546082871d1a26 0x33243f98c151729 0x21dc5a481a107d6 0x10fc28785a101a6) (w 0x1f340c1819b0d06 0x324c43781510efa 0x2cc4424887b0056 0x34e403855f1042)) (q (w 0x12ba0a8c02b0acd 0xc4400880790776 0x24240968127024a 0x54447586dd0e3a) (w 0xac0c1819b080a 0x2a04082855f1042 0x212440380d3108a 0xf8448240d39662))) (q (q (w 0xea4092c93d099e 0x136426d8a88824f 0x49e4368127127a 0x17720d0c575135d) (w 0x321442243bb982e 0x10e4037802b0526 0x8ac234893310e6 0x17ec54544af8776)) (q (w 0x464149855b049a 0x2c257884906fe 0x298c21c83bb1a76 0x68442443bb88d2) (w 0x1c141bf85d90f16 0xa641318281049a 0x686422822b0c5e 0x265a257cc0f13e1))))) (q (q (q (q (w 0x2b7c4a28c951336 0x10bc6cf455b893a 0x1dfc43846dd91e6 0x10bc1fa8a1d081e) (w 0x36ea217c86f079e 0x26ec4038871037e 0x10bc2ee85fb127a 0xa6443486dd10fa)) (q (w 0x1bc64288cf0456 0x31f443980050056 0x1fcc05088450046 0x28c2ad801b011e) (w 0x271c56f8487004a 0x10be37e823a837f 0x9540a48c0d0296 0x1dfe64288cf155e))) (q (q (w 0x67c424814b05f9 0xac2b388eb0efe 0x6cc1c0855885fb 0x20cc04880a50fe6) (w 0x156626a8807037e 0x21bc01581050efd 0x2cbc6b6477f900e 0x13dc0d581230a1e)) (q (w 0x216c0a58b7d05fa 0x21143bf884906fe 0xac2e4806f0ab2 0x6fc4198873001a) (w 0x2b7c24384b110de 0x134c43d84d5100e 0x1566011802518fa 0x21b43b5814b0309)))) (q (q (q (w 0xac04880a50fe6 0x21c443781bf1066 0x65417e41858ab2 0x4ec40e83751b76) (w 0x334c692419590de 0x2cc429d477f8e1e 0x2dc03586dd127a 0x6140df80ad15be)) (q (w 0x15644388dbb0036 0x1f36011802518fa 0x2ec59886dd0a75 0x36043e6818d039a) (w 0x20740ca877f1b76 0x172403781370276 0x2b7c4378833001a 0x2b4422855910e2))) (q (q (w 0xdfc00d8185037e 0x8c0128c7d10e6 0x24fc6cd86dc8177 0x67452b86e71692) (w 0x20cc015806f1b76 0x15644388adf037e 0xdfc42481ed0036 0x8c0128c7d10e6)) (q (w 0x4ee05d8185108a 0x13da0cac37519a9 0x24f40ca887d0a2a 0x2ec09d8be70e1e) (w 0x2b7c243886f0056 0x6c0df855910e2 0x10ac1cc83d08177 0x1d3c2b185110836)))))))) (q (q (q (q (q (q (q (w 0xbf427b80d712be 0xd7c41185690ad6 0x21cc0158be70efe 0x4ee419814b10e2) (w 0x2d2428a88f310f9 0x2e1452b8a35079e 0x216c6ea814b0276 0x21b4056801b0176)) (q (w 0x3401585c900de 0x121c43781bf1066 0x31f42ac887115be 0x6144228023004a) (w 0x140437c8a56815b 0x22d443b40bb8296 0x4ee21f845b1776 0xa1414182550475))) (q (q (w 0x30343be86fd1292 0x4ec52b81830292 0xdfc42481ed1b76 0x1fcc3d980bb10b6) (w 0x61442280ad0126 0x2b7c243855910e2 0xac2e4806f10de 0x6fc4198873001a)) (q (w 0x2b6011802518fa 0x2b405dc49d15bd 0x2fe02880be8277 0x28aa0c2c4e50a4d) (w 0x6565f381ad1422 0x2c0748601132d 0x4ec2bf89b7187a 0x1c3c29681ac837f)))) (q (q (q (w 0x3fc02a8b2b09ea 0x1bc4cb89fb0a12 0x12742ad88330056 0x21f41b486b485fb) (w 0x28444a6850f10e2 0x2e9c5af88df032a 0x216c32587250ca2 0x20740b680eb01ce)) (q (w 0xbf402880bf0016 0x6fc24e855b0276 0x1c3c5f081ac817f 0xe0405484f502db) (w 0x2cac419802b00de 0x3fc09d800b022e 0xa4c6b489ba832b 0x216c0a58aae837f))) (q (q (w 0x3fc08b8833032a 0x2fc437802b00de 0x1f420cac13b0016 0x1d8469f887d0972) (w 0xac1dd88710336 0xf463698c5885fb 0x52c0378501833e 0x14ee42d80bf10de)) (q (w 0x192c27586870409 0x21da102c4a105b2 0xeec43d85598fba 0x12fc328820509a6) (w 0x212416c80f10c96 0x21cc403853b020a 0x108426484330742 0x2c25081950e4a))))) (q (q (q (q (w 0x25ca29dc0bf0276 0x2abc2f883090f1a 0x49c42488771ada 0x135443d887112d2) (w 0x1bc0a5853b09b6 0xe5c439886f0056 0x65439284210992 0x216c09d800b0942)) (q (w 0x1e344d74127817e 0xac4b485f11092 0x814424453b90e6 0x14ec26d84cd1586) (w 0x1284439886f10e2 0x2cc2102c4210016 0xeec43d8d6d070e 0x15d410284d309aa))) (q (q (w 0x20cc0538845171e 0xe841cb80bf024e 0x65439284c90866 0x49e09d800b0942) (w 0xb6c4248d331089 0xe5c093837f0702 0x2c25081950992 0x49e439813b0056)) (q (w 0x21c426a8b611a5d 0x1fcc436802b0ed6 0x20cc437885b0296 0x27c04d808b0702) (w 0xbf443b409b817e 0x295c371845b0ee2 0xac43887b3033a 0x15620cac7f31066)))) (q (q (q (w 0x3ac3258651037e 0x65407684d310f6 0x2641df84310866 0x4dc64684c9014e) (w 0x2c09380ed01ce 0x21bc09d806f0136 0x290a04dc873017e 0xeec43b88690e8e)) (q (w 0x21cc01584d310f6 0x29e04d88450bc6 0x211443b88690ea5 0x114a0cac7f30136) (w 0x1f8c27a88491ae2 0x129c28a8b5112d2 0x17e450a839510fa 0x21c43d981951ad2))) (q (q (w 0x1542ee85e3014e 0x1fcc05488b90076 0x21bc09d802b00de 0x29e419809b017e) (w 0x21cc6b485fb0341 0x192c25c8395072e 0x39c26483a101d6 0x1dba054c00b01da)) (q (w 0x136c43e88710e1e 0x235443d8d4909a6 0x10c421980a910ee 0x13242ba8651072e) (w 0x3b407388e90c96 0x234005812701d6 0x21bc09d806f014e 0x26e439809b017e)))))) (q (q (q (q (q (w 0x29e2fc8ae1163d 0x31ac64f82191a41 0x39e2d18dfc8153 0x49e2ec84630bc1) (w 0x4ee3f9875f16c1 0x243a0cacbd50cb5 0x104c28241a18c52 0xf1424e847f1866)) (q (w 0x3f417f818c837f 0x237a102c00900c2 0x339424c81711682 0x16845d442198722) (w 0x21dc4348a0085fb 0x10ce3a386208777 0x2972229c6631251 0x2f32231c413081a))) (q (q (w 0x1994325447f8b6a 0xc5c65583950932 0x2f342dd83ad0042 0xb8a24cc0bb1226) (w 0x105c18e824d03be 0x32ec26d81d719b2 0x237c24984d3072a 0x29401081711682)) (q (w 0xdfc4d580930146 0x12642c289b5037a 0x2f241d681ff000a 0x865e6847f0b76) (w 0x1455b84670435 0xe1c387417183fe 0x11fc010817085c7 0x7cc37288328043)))) (q (q (q (w 0xc740c482b7130a 0x29bc3448dd501fa 0x16043158a7506fe 0x10441718845179e) (w 0xf3c1ef8bbb081e 0x28c052802303ae 0x135c243856f00de 0x309452e8b5109b6)) (q (w 0xeac3948c47180e 0x134c0108007023e 0x29622f8b508043 0x2ac43f940218042) (w 0x21c408f8c470f92 0x84269802b10ee 0x8426d82e28043 0xcbc6ef402189a6))) (q (q (w 0x1fcc27c887681fb 0x47c394417190e2 0xfbc5cf85dc823f 0x7ce40f8be683af) (w 0xf8c0328b9f00b9 0x15ca032c08d140e 0x36746a8432f9aea 0xeae11a88fb11e2)) (q (w 0x1bcc6ce8c850af5 0xa7414f86c503b2 0xeae11a8d450756 0x119e0aa80890351) (w 0x30da23fc0971225 0x1e1a24ccc43098e 0x101c5a844c789ba 0x2eac0138c0689bb))))) (q (q (q (q (w 0xe5227ccc4f18a2 0x2bdc5d6453b9956 0x6c1d484351282 0xa24126455b9436) (w 0xf842fd89dd0c5e 0x1932144c45f1ad2 0x41445b456f8942 0x128408b8a308b77)) (q (w 0x386c051809d0016 0x46c08b89428c43 0x12740b2862993ea 0xb745df8c208c9b) (w 0x119e0e184668cb7 0x132229dc3a90a75 0x191c325859301d2 0x183a343c6850b27))) (q (q (w 0x11dc38c8d7900d2 0x183e2a085731552 0x137e667852709bd 0x306a344cbf11009) (w 0x181c35346b58056 0x111439f46dd86e6 0x293c60d87750a22 0x28b2372c56b123a)) (q (w 0x36420d46e78056 0x15ac3b181450dea 0x143c4ad84288ad7 0x1bce2868509079e) (w 0xf3c3b887030a09 0x4dc0ce82f70dc6 0x35dc4e042f78de6 0x117622e8bba8de7)))) (q (q (q (w 0x288a37cc1411039 0x122c3204703879e 0x1e9435e8735057e 0x185c2fb87a90f46) (w 0x104009825d042a 0x338c14288cb076e 0x17c43c685671292 0x174c20185690f72)) (q (w 0x15d45e942bf8aee 0x15a61b487d48917 0x22aa38cc6530f85 0x15dc3f5472992de) (w 0x1d4e522801a8e8f 0x1ace35983691045 0x1f5447b84ef0c7d 0x21e23b5c6530586))) (q (q (w 0x158c0dd477f98fa 0x144c4a84427884e 0x81458c45138a22 0x2c6425d82048ac7) (w 0x114c43c420582aa 0x12ee03583c288a7 0x239c1ca83a11479 0xd4e1a988788f47)) (q (w 0xeaa3d2c2351191 0x273416182b90582 0x159c2f887a51292 0x159e29a8b508757) (w 0x18fa3e4cc3d10f1 0x1f361618a651576 0x1f4642087e91071 0x2cd23f5c52b1831))))))) (q (q (q (q (q (q (w 0x4144034805967a 0x20862958508903f 0x21e2455c4690871 0x1e1c317464f8c9e) (w 0x232653b8878916f 0xd1a465c7150689 0x21e246ac361057a 0x245c43c48f3964a)) (q (w 0x242e00d8a749213 0x21e248bc3d30859 0x1c6443b4929991a 0x1faa4a0c87d10ea) (w 0x21455247eb8a7a 0xac21949438056 0x9ac1348adc8867 0x25be526887692b7))) (q (q (w 0x271e1f68b411c21 0x2994161827d111d 0x256443c427d8056 0x25662bf8d42911f) (w 0xac61c89cb1835 0x127624e88789397 0x21e2167c2cf10f1 0x199c43c42d585aa)) (q (w 0x19ae33588788ccf 0x21e2324c64910f1 0x192c43c46478c8e 0x15fe2bf88788c97) (w 0x21e233ac6350ce9 0x18d42c248fd91fa 0x191632288788b0b 0xb82321c64310f1)))) (q (q (q (w 0x18d425242e18c6a 0x60e0158182894b 0x21e20cdc02b0335 0x19a443c46638cc6) (w 0x1a0601586808cd3 0x19f2341c02b0d05 0xac33f467d8056 0x125624a88788cff)) (q (w 0x21e224dc49b10f1 0x128443c44a38946 0x187e015861e8943 0x1a5230dc02b0c35) (w 0xac34d46958056 0x1876015861c8d37 0x89234bc02b0d2d 0xac12342258056))) (q (q (w 0xb7e31a82de848f 0x21e2332c66510f1 0xac27a42d985b2 0x1d5e31a875689eb) (w 0x160a4eec9fb10f1 0x18d44e245838c6a 0x27c65418878938b 0x21e22a6c02b0a99)) (q (w 0xac3ce49fb94ea 0x280654988788f3b 0x21e250eca9110f1 0x18d456d4a2395fe) (w 0x28b658188789457 0x1592460c8c110f1 0xac2d745658056 0x152e015854a8b5f))))) (q (q (q (q (w 0x284a2f8c02b0be1 0xac3574a138056 0x28be51788788d5f 0x1bd251aca8d10f1) (w 0xac31b46f58056 0x291658088788c6f 0x21e2526cb7b10f1 0x18d45ce4a4f976a)) (q (w 0x298e31a8aea94bb 0x21e253ac635167d 0x2c1443c48e191c2 0x2a065ea887894ef) (w 0x21e2541cb5710f1 0xb4c43c4a89987e 0x1dd6015877485a7 0x21e2545cacb10f1))) (q (q (w 0x18d43394a8d98d2 0x13fe31a84fe8ce7 0x1f123bcc02b0ef1 0xac3f047c58056) (w 0xbce17988788fc3 0x21e2548cc7b10f1 0x31d443c495792ae 0x1f8e01587e29527)) (q (w 0x21e2552c6351935 0x2c1c43c4aa99922 0x2ac631a8d0e955f 0x21e2561c63517b1) (w 0x30dc43c4acb9a46 0x2b8668c887895b7 0x21e2411c02b1045 0x265c43c4aeb9a6e)))) (q (q (q (w 0x2bfe5948878932f 0x2282580c02b1a2d 0xac45948a18056 0x2c0e6c088789167) (w 0x21e2582ccf310f1 0x2c2443c4b079b5e 0x29be53788789613 0x21e258fcd9710f1)) (q (w 0xac2ae4b259806 0x233e01588ce8abb 0x1cf22f9c02b0be5 0xac469473d8056) (w 0x236e01588da91a7 0x23da16bc2d710f1 0xac32f48f78056 0x2ca66ff88788cbf))) (q (q (w 0x246a59fc02b1809 0xac085491b8c6a 0x2d5e5de88788217 0x21e25afcb7310f1) (w 0x18d46ab41b7836e 0x260e015898296c3 0xcca449c6351125 0x18d410d43338c6a)) (q (w 0x154e2a988788437 0xa22b6c6350ad9 0x23a443c40298056 0x6e00d887891d3) (w 0x21e25b9c02b1909 0x238c43c49f993f2 0x1c06015870091c7 0x13da34cc69910f1)))))) (q (q (q (q (q (w 0xac3a844f78056 0x18d433b475190f2 0x170601585c08cef 0x21e25bdccff10f1) (w 0xac5324b819702 0x29560158a5494cb 0x2fd23aec02b0eb9 0x31fc43c4b858056)) (q (w 0x267e015899e973b 0xe22e9c02b0ba5 0xac65140398056 0x278631a89e09753) (w 0x1bfa5d5c63517f9 0xac64c46ff8c6a 0x2ef631a8bce976b 0x21e25dfc635198d))) (q (q (w 0xac31f416582ca 0x2f3666588788c7f 0x25f25e7c6351905 0xac52b497d8056) (w 0x235e01588d694af 0x21e230cc02b0c31 0xac5a14bd59b16 0x2bb60158aec9687)) (q (w 0x2df25ecc02b1871 0xac6094b7d8056 0x2ff60158d1e97eb 0x21e23cbc79710f1) (w 0x27f443c42db85b6 0x14fe015853e93fb 0x21e2601c02b1b1d 0xe9443c455b8ab6)))) (q (q (q (w 0x2bde57b8878874b 0x35922b7c56f10f1 0x180443c4c058056 0x164e2c988788c03) (w 0x21e20cac19510f1 0x2fc43c46218c42 0x2b60568878817f 0x21e2372c02b0dc9)) (q (w 0xac09344998932 0x6fe0df8878824f 0x21e2609ce0910f1 0x193443c49119222) (w 0x86610c88788c9b 0x21e231ac63516c9 0x26c43c46878d0e 0x2ee05d88788137))) (q (q (w 0x15aa17bc02b05ed 0xac15f456b8056 0x12ce2598878857f 0x21e2394c02b0e51) (w 0xac3b547538ea6 0x1e9601587a48ed7 0x1f321d5c02b0755 0x242c43c402b8056)) (q (w 0x21e64ac88788f9b 0x25da0c2c1851afd 0xf2c016490b839a 0x13ae70b84eb0982) (w 0x251a4accb4917bd 0x15dc6804977890e 0x21cc437886d16cb 0xfde24e83f697bf))))) (q (q (q (q (w 0x14641b488a10691 0x143c3db43698282 0x1b0e02b86c28f6f 0x1a9c352860519b9) (w 0x17c42bb8d589143 0x21b435c881c982f 0xbc431f46b990ea 0x54436a82bd196e)) (q (w 0x1c440bc818c9833 0x3086037899c9837 0x21944318dfd108d 0x182e305896a984b) (w 0x25ae42482c30dfd 0x21cc43a8dfd1091 0x21b45a48728986f 0x30f61618b429873))) (q (q (w 0x2b020cfc081033d 0x31643b1891d1916 0x30fe28786b49583 0x383a623c5e30d2d) (w 0x147c2b44c69871e 0x2e8c3b4869698eb 0x135459847698ca6 0x31f609880c698f7)) (q (w 0xe5426588b508f9 0xf1424e840b143e 0x1e7c0054c7f91c6 0x3ac3254c839262) (w 0x9a41be40eb81da 0xbee17d8338990b 0x192a19cc1ab0ae5 0x1bc27a4c8b856e)))) (q (q (q (w 0x32461f28d0c991b 0x1f8a649c5150fc5 0xf14315468f8d1e 0x32564a686070792) (w 0x238a64cc26912f5 0x26a45a787871866 0x1a9c1348afb1942 0x32563038a35192a)) (q (w 0xa9c4228077119d 0x66c4384c9b8532 0x1b9c3b8850f0a56 0x11e623c8b749943) (w 0x16fc23c810d1941 0x14dc2958607129a 0x2dd434283d496eb 0x2dd435382690c5a))) (q (q (w 0x3264552462d8c0e 0x287a5bacc950c5a 0xe246138a8f17a2 0x22cc1ea84b5108a) (w 0xb0c43a8d77072a 0xde41b9835f1126 0x9a43038b7515f6 0x216c64a862d154a)) (q (w 0x32543168aa506e6 0xf5664a862d0c6a 0x18b60ef83731561 0x16da5bac06f119d) (w 0x43460f8473127a 0x6ac40283790c0e 0x26a457e871688e7 0x1a8c00d855b0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x11cc3038aa50d4e 0xd464b4afd87aa 0x22403180c50196 0x2faa031c607055e) (w 0x25760d58d7b12ba 0x94413a806d1279 0x6ac1c480630706 0xabc61185b717ce)) (q (w 0x18e3038473021a 0x1122036c5bf08f1 0x1b6303806d15c6 0x63409b8b4315a1) (w 0x201c2a284e084a3 0x2bf4031806d14d2 0x9441358c9e84eb 0x2d9c328887512d6))) (q (q (w 0x216c16182750d56 0xe0c3038aa9060a 0x11cc031806d0f66 0x257443881ab15fa) (w 0xa9c690406395fa 0x21ca036c1db193e 0x1cc4674251942e 0x150435a887084d7)) (q (w 0xde430386a70a1e 0x37cc0ec427580c6 0x269c10981eb10de 0x22d2239c2350502) (w 0x286c31544798d3e 0xe044228c370b42 0x11e442d83730d4e 0x1e2c2c18607060a)))) (q (q (q (w 0x136c40644798a96 0x1a8c328896a89c3 0x23dc115835f137a 0xc14437814114ca) (w 0x11e42c183d50c0e 0x1b20a0c275103a 0x1a8c552865115e6 0x1be443744798c0e)) (q (w 0x11e41af89d30b7f 0x50413a83050586 0x152c4c881510daa 0x11d45d2447987aa) (w 0x22a42c281a10d4e 0x181c03685b51536 0x18b423c885a80db 0x5041ea827500da))) (q (q (w 0x1f8a036c3050c0e 0x9d403183d50bde 0x21c4303862f087e 0x104c2ad87168283) (w 0x15240368ba51552 0x1a9c1ea86a3097a 0x9d4303814104d2 0x6863b882248283)) (q (w 0x504269853912f5 0xb040388a3688eb 0x233c64d823300be 0x23c40be83470376) (w 0x16fc43987f304a2 0x1b544af886f103a 0x54455589490dc2 0x143c13a806307aa))))) (q (q (q (q (w 0xa9c42282af0532 0x357c49b405f88ea 0x6a02fc14100be 0x5041ea805f08d2) (w 0x9a445b405f80da 0x181c500805f0d4e 0x216a02fc06d0282 0x19442b240638dba)) (q (w 0x17c42d83730d46 0x13944f6417d8c0e 0x18c49b817d04a3 0x21ec0a084d300be) (w 0x21ea02fc14109a6 0x2aa435186510aca 0x1b4303805f06be 0x1b4554893704a2))) (q (q (w 0x181c02f835f0d4e 0x152452d801a80c7 0x18c5d286a3097a 0x2aa413a86a707aa) (w 0x1b4303805f06be 0xd7c35383d50ab6 0x17e036860700be 0x18e18781f10619)) (q (w 0x1b61578069019d 0x31320a0c4d90e1d 0x9f4280417d877e 0x19040da887483e3) (w 0x266c4f184871426 0x21b4437850f1272 0x6d61c4854b1322 0x184128c3cb018d)))) (q (q (q (w 0x212416181b50112 0x216c3d18387078a 0x21c41ca8a690706 0x15040d5870f100e) (w 0x6d62a285370a86 0x6d60da8b3d0b6d 0x1b140f2829f0505 0x33d213ac1971ae2)) (q (w 0x3a44cb427d9042 0x3a654487c911d2 0x295a153c6511915 0xab4203430f826e) (w 0xdce2b586bc868f 0x21bc1dfc51510f9 0xb7e17a82de87ab 0x892203c9910a95))) (q (q (w 0x257c5554475924e 0x12f6448889a88f3 0x215a29cc94110f5 0x22fc367867f0622) (w 0x15164fb887c8a87 0x305a303c68d19d2 0x96411d462b8bca 0x1b863a685f08c5b)) (q (w 0x9aa37cc299119d 0x135440f426b8542 0x22465c987b2901b 0x10de04688e7086d) (w 0x226e02780590311 0x216a454c1cd1419 0x370c11245458a8a 0x143c3f147f98ff2)))))) (q (q (q (q (q (w 0x249e21f8c92916f 0x17c2069c0d31065 0x226c5f3495d927e 0x2ecc1ca489b8356) (w 0x23421b83e3009e 0x27cc43e404f91ce 0x21c443a887710b6 0x133c47243e3903a)) (q (w 0x129400d4437898a 0x19c705818c898b 0xe4c29a84c480cf 0xfe65a683f88a6b) (w 0x2882472c44d0855 0x303c597497b8826 0x360a4e9c393071e 0x4f445986bd06c2))) (q (q (w 0x7ac61e82c3027e 0x10645a849ed83ca 0x2d424f9cb031552 0x2e2c48249f79772) (w 0x652482c3a907d6 0x265a506c57f1616 0x7e43bf4a3781fe 0x15fc53b869c94b7)) (q (w 0x117622e89ba8d3b 0x367a297c52f15a5 0x290458389bd1bf2 0x2a440fd4a418afe) (w 0x32b20fdc1df059e 0x1bc4894a698cc6 0x286c4994a8981fe 0xa561d482949523)))) (q (q (q (w 0x15fc52284151665 0x5d433283c695e7 0xcdc2fe83f5131a 0xd5c0f08d39111e) (w 0x191c3278adb05f2 0x1c00288c1043a 0x1dfc0ff857f18c2 0x1a0446c880885f3)) (q (w 0x1c2445f85430da6 0x1944419827f0e0a 0x1924598838303a2 0x98c14c8b050566) (w 0x3304317822b0f02 0x238419b846f166a 0x135400d8af7072a 0x78c17c8a81052a))) (q (q (w 0x3184460821d0b42 0x7f442280050afe 0x7f6269877f03fe 0xa4414ac3370329) (w 0x7f42bf8c430efe 0xbe62bf829483fb 0x33042e3838f1515 0xb3c5378b09145e)) (q (w 0xbe402d8a451a72 0x1dfc460821d0afe 0x15fc5e9435783fa 0xc543428648878f) (w 0x7ec549446f8afe 0x188c18d83151482 0x1dfc2bf846f078e 0xa541ab81fd1182))))) (q (q (q (q (w 0x17fc0ca41fb8afe 0xa560ba866083fb 0x2e3218ac4c103f5 0x744697431b8746) (w 0x2a640d5837b0712 0x27442b9864f069e 0x23cc18a86a7042e 0x291402d82950636)) (q (w 0x7ec2bf81fd1402 0x134c51141fd85f2 0x7ee0fe81fb0982 0x15fc0ee82cf1689) (w 0x34e40fb82dc83fb 0x7f62bf8b9d03fa 0x6720fdca8103f5 0x342a10bc07b0292))) (q (q (w 0x51457842958202 0x85c14a812d09ea 0x21c4403870f0dca 0x5160a888eb1066) (w 0x193a17cc8c70ec1 0x1b342e942d785ae 0x121c16b43158b92 0x1ba40a58479128e)) (q (w 0x160427684211066 0xf4c11a83150b92 0x1edc60242d7870e 0x13b440e85bf0ef2) (w 0xd5e5a7862e8637 0x1bac43b837b94ee 0xf4c18a85c90b02 0x275c5b9842116e2)))) (q (q (q (w 0xa6401c85e31556 0x212411a81ed155a 0x1a9a1e3c87305ae 0xa7c465835f0036) (w 0x1604276837b10ee 0x10845b88c030b92 0x54436a8b730106 0xa6401c825d0bc6)) (q (w 0xb5c42481ed155a 0xc541e3887d10e6 0xc6a12ec3d3046a 0x8d435c887d07a6) (w 0xe216bc4210b92 0xe611a82d70bc6 0x2eaa16bc5ff16a1 0x7dc5ce85bd066a))) (q (q (w 0x180c5a841f78b7a 0x7de16b81f703c2 0x16c44198bb51491 0xa7414f85150c0e) (w 0x187c34a8697031e 0x26044a786510606 0x1dcc3d0868b0e92 0x168440e87710eee)) (q (w 0xb8c2ef87070306 0x21dc499886d1692 0x10642078415083a 0x2d4426d88710bf6) (w 0x7dc172833109a6 0x19ec2f1837f10b6 0xb5c43e8ddb0b0e 0xfac5968d5c831f))))))) (q (q (q (q (q (q (w 0xfac4ee41f795aa 0x1fcc0d9883285c7 0x46452c41b3900e 0x15fc51c81948233) (w 0x21bc1df80288637 0x2da4317402990e2 0xf3c01481ab161e 0x23842fd8a450cc2)) (q (w 0xa60fd857f066e 0x374a169c68505a5 0xa42fc86a7069e 0x127426282d311c2) (w 0x7fc00e81f9090e 0x23043bf84c9066e 0x2bdc54081951c36 0x1c1d78c610b3e))) (q (q (w 0x7d40f0401d8afe 0x1654487823d19e2 0x1b541a2885a8053 0x33541af81710efa) (w 0x7d619b822b0192 0x8f61c7869f0479 0x4d40d5829303e9 0x16e41148223044e)) (q (w 0x2e7411e8cf103c2 0xadc16a80e30052 0xb6c5ab864f0992 0x1f340058c690942) (w 0xf8420883e9081a 0xcdc2ff8a450816 0xc6c0ca81fb071e 0x288a014c01d0afe)))) (q (q (q (w 0x4d62bf84a114ee 0x7d616e8b3b03f9 0x7d454981dd1c01 0xe3c19b840f0492) (w 0x4d4005857f032a 0x2c2078e15003a 0x4d40ca857f0bf6 0x49c40d41f5803a)) (q (w 0x1fd44348d2d0b86 0x19741148d250192 0x2a4c0f0837d03fa 0x21142bf89b703f6) (w 0x23d43f841279066 0x1b0c4368085050a 0x78c39b83031a4a 0x7741678ced0c92))) (q (q (w 0x7d41c38833024e 0x1345ea88450bf6 0x92c52284151742 0x15c02d82490486) (w 0xe4c00e81350016 0x15fc0ca83370456 0x29bc0f0404d83f6 0x2b6a02dc57f14da)) (q (w 0x92c02d8c430982 0x7400482490486 0x1342bf8195066e 0x76c529405b8052) (w 0x2e7416a82910402 0xb6c5ab86870c9e 0x13402d800b0942 0x15fc0ca8337003a))))) (q (q (q (q (w 0x32943e440298052 0xcdc0148ae1132e 0xa62bf801d032a 0x136041807d0d79) (w 0x19f202dc1c317b9 0x1604074407d8b52 0x29e0538ad8824f 0x4d615b86510c91)) (q (w 0x111410b8d710a25 0x31643ba86b50da6 0x29e0538d2883eb 0x6c2a4841300c9) (w 0x7f64738b6a83f7 0x7401383af0efd 0x204419388dc803b 0x215426984d5114e))) (q (q (w 0x8063708a48804f 0x6bc44c81850ffd 0x20a441f8d7d0362 0x88e4ae88fa835f) (w 0x33a113c10f1431 0x303a114c43f0532 0x25c0d4423d89ca 0x45c01441c7838e)) (q (w 0xa462438ae68487 0x8f60e7823d065d 0xa4e4dd853d0ae5 0x1532167c4a11a61) (w 0x7ca153c565054e 0x77c4ad42d38326 0xc0e2108cf685ab 0x21c20d8c1b11751)))) (q (q (q (w 0x294218dc7f31646 0xfb44ee432787a2 0x1441f688ae865f 0x104c5034331865e) (w 0x12741c38009151e 0xcd6197815f06fe 0xe5425983171431 0x57c5478331066a)) (q (w 0xdfc197849d0012 0x30a427e4317870e 0x4ec67c432f8752 0x1b342c5413b8f66) (w 0x142c4128a210b42 0x20cc09d819d0656 0x31642a586d30f16 0x1bc028809d0862))) (q (q (w 0xcbc50a811d062e 0x21c209dc39707da 0x60e62c891d0306 0x26a424989c7021a) (w 0x4744558439087e 0x60a198c3ed142a 0x10d44488183887e 0xcc404e813b0da2)) (q (w 0xdfc1f68009000a 0x2fc419785828277 0x187a09dc3170276 0x29442f1843f04f2) (w 0x21d436985dd1992 0x234c6028c591302 0x21f4419881d1116 0xe14422887710b6)))))) (q (q (q (q (q (w 0x4dc2a2813b07da 0x7cc0b4805100ae 0x1c64420432f82d2 0x6b4421883d09ce) (w 0x33941c381af17ce 0x27467c42d385a6 0x4ec18b82d3011a 0x216c193881c811b)) (q (w 0x1bc04e88330277 0x317c2a2832f011a 0xf1421a408d865e 0xfb419583a1013b) (w 0x272046c37f011a 0x142c659894d125e 0x27a204ec08d07da 0x21da169c94d0742))) (q (q (w 0x26a447381750636 0x141424981f3140e 0x2341c383ed05a6 0x23604e805102be) (w 0x25844e88c2b0d4d 0x22bc4e1894d0926 0x23402b815f0702 0x27c00283ed0f96)) (q (w 0xc5e47b8848813b 0x151409b831b90b6 0x57c0468381013a 0x184c3138296864f) (w 0xb740ee81df040e 0x16042a885dd0966 0x238c07485270826 0x15c0af809d064e)))) (q (q (q (w 0x10e44578009000a 0x27c1f687cb0702 0x27c1f683bd011a 0x10d41e28b7e813b) (w 0x14342608c5f07da 0x1b8c0d0409f87da 0x17745c589608343 0x27c028805707da)) (q (w 0x205c2238842840f 0x1f143fd43279072 0xc9c2b087fd0fde 0x124c4e18c590da6) (w 0xe5c21f89a901d2 0x22ac3f688af0872 0x2341f6811d087a 0x5bc028815f026e))) (q (q (w 0x81c2c0809f02d2 0x49a08ec09d108a 0x23404f816f040e 0xd7c16986a68657) (w 0x32f41a488590bc6 0x214c693898f108e 0x1440af813712fe 0x2aac4eb81510daa)) (q (w 0x81c046809f02de 0x1f12169c09d108a 0x7b436485a51bce 0x30f44338863184a) (w 0x363426d88a2865f 0x23dc46a82791882 0x203c0f68a650586 0xcbc44f8865104e))))) (q (q (q (q (w 0x3c1698107020a 0x1c7436a878b033a 0x152c37a86d31292 0x10841958c5902a2) (w 0x21140af81370076 0x5bc103811d013a 0x3a2169c08d013e 0x20bc41e8831187a)) (q (w 0xb1418943318b02 0x1fc0f6832f066b 0x7c4280886310ca 0x152c3c581510e3a) (w 0xa7446a827483e3 0xcbc2e08865104e 0x7c40838109032e 0x152c4a486d50f16))) (q (q (w 0x21240d7832b02a2 0x81c08e833105a6 0x2114046803b0842 0x5bc0af8137013a) (w 0x1443e5809f02d2 0x2a028c3ed013e 0x1b22046c0511ab6 0x1274284409d80f6)) (q (w 0x4760178b0e813f 0xa220afc3af1795 0x5a622f85fb03ae 0x15120b7ca1b1775) (w 0x137a0b3c16702aa 0x14ac56c41978392 0x75e1eb8bc6835f 0x21da0b5c16b10e9)))) (q (q (q (w 0xddc06041f1855a 0xbda060c6a90552 0x305a103c0850896 0x68447c4275857e) (w 0x4dc0ce41a18a2a 0xb4e6348ba68513 0x2e1a195c5890c79 0x66a197c5b50cee)) (q (w 0x2282198c517123a 0x1f8a1a4c37715c6 0x1d3c22084290802 0xac43c4437b98b2) (w 0xefe08086c68743 0xf1e437814b10b5 0x1cf21e8c5150d61 0xa943d943d7820a))) (q (q (w 0x316c0918312854b 0x6e441641238586 0x6e440043ed9006 0x38440e44319056) (w 0x10d6360874081c3 0x1f7a223cd710a01 0xb0c31f446f8226 0x12ce07f831088f3)) (q (w 0x137e6c68d950c79 0x7ac3628d61088d 0xa0c119822d03ca 0x8ce0a889490502) (w 0x2d0221bc4371225 0x88c430444789b2 0x2ec00d4223912e 0x155443a40ab8156)))))))) (q (q (q (q (q (q (q (w 0x21bc43887f3015a 0xccc62c874f00de 0x18bc43b40ad90da 0x1d3c07c8c850606) (w 0x31645318189031a 0xf3c2078411115a 0x14d405689971732 0x1354267886d021a)) (q (w 0xe0c604893d15be 0x23c05184db034e 0x6ac08d800700de 0xc0e5de84c8815b) (w 0x21c43f98b7111c9 0x1d3c181839709cb 0x21b400384e798b2 0x55c1c48845180e))) (q (q (w 0x46c05681a9021a 0x1d3c27244fd8356 0xe5c272c86d18b2 0x121c01489468a27) (w 0x145e62c87630992 0x251c20d85fb19f9 0x2dcc434822b10de 0x14f662c8763119e)) (q (w 0x14f43fb84250835 0x1d8c272851710e6 0x144c264848718b2 0x55c27e84cf072a) (w 0xe24422886d021a 0x6a409b83871092 0x46c0568c071812 0x17ec4ac44e58356)))) (q (q (q (w 0x216c50b88750bba 0x1eb4478822b10e2 0x21240a889490dce 0x105c06244fd908a) (w 0x13f443940c5819a 0x6ac0628299161e 0xe1c1c484db127a 0x1354272802f0706)) (q (w 0x139608d80ad180e 0x13f662c8763128d 0x6a409b81650052 0x301c1d784c9090e) (w 0x46c0d580ad09ca 0xd7c4e485448a27 0x216c16188f70c7e 0x144c18184ff02ae))) (q (q (w 0x13941d784c9090e 0x6a44248383026e 0x1c0d580ad070e 0x13ec1f640ad8236) (w 0x15cc59884310ada 0x16dc40384d305d6 0x6ac0d484ff02ae 0x237443d43ed8962)) (q (w 0x167426985a11662 0xfb4047802311de 0xebc18184c9015a 0xfb61c380070236) (w 0x21bc43a844f147d 0x255442d87f310ee 0x13f2218c86900de 0x4dc0d38c07090e))))) (q (q (q (q (w 0xa41d784c9093a 0x9a272c11b07da 0x1684434843f0866 0x23bc2ce8b350ae6) (w 0x8c05180ab108a 0x6a41c38389011e 0x140d583ed09ca 0x9e1d780ad0236)) (q (w 0x28e4dd85290665 0xa041158cd90ae5 0x25240518b3510d2 0x26ec03781ab02a2) (w 0xe1c2e040a391de 0xe0c050884500de 0x13442938b3510d2 0x211405181511292))) (q (q (w 0x23c47781ab0142 0x2861998027015a 0x28e42d8c3d10e9 0x11c40bb87230ae5) (w 0x2ae003800517c2 0xe0c1c380a31091 0xe2442281a9026e 0x28e0d5811b0142)) (q (w 0xc0c67383a7095d 0x46c003800502ae 0x1fcc0dc881c87db 0x23bc40383ed09cb) (w 0x2e3c60381a9015a 0x9c2c180050146 0x46c05083830712 0x12ec1fa43ed8356)))) (q (q (q (w 0x16dc0ab830319ce 0x28c5c783ed0156 0x6a41c48383180e 0x140d585830142) (w 0x9c056811b000e 0x121c20d886e8143 0xfd403583c30992 0x4dc00283cf19ce)) (q (w 0x16dc0ab8c590ec6 0xe0c0d480ab015a 0x6ac08d808f180e 0x1604179868a8147) (w 0xad433385fb0c4a 0x107c01882d503c2 0x1ac63480c70196 0xf2c6f082028063))) (q (q (w 0xc45a8839509d6 0x6c1c48387004e 0xe0c05585b702ae 0x6ac60381a9015a) (w 0x132425880a3011e 0x2b72018c11b0142 0x1774126826503be 0x11f4035841509fa)) (q (w 0x12c40188b4f078a 0xe2400284c9090e 0x16dc0ab801b026e 0x6a405683830156) (w 0x46c04781ab180e 0x21d2018c0a30142 0x9961af8203980a 0x1eec1268add0bba)))))) (q (q (q (q (q (w 0x1ac20a80c505aa 0x21140d5847d0726 0x21ca15ac85b0b6e 0x12e432582b70f32) (w 0x1c7424a84cd1662 0x2d3c15a42d582a2 0xb541ca806b018e 0x28c018801f074e)) (q (w 0x4dc2db81570036 0x6a44248c070156 0x23c1c383890706 0x2b408d80050356) (w 0x21ca00fc0a1004e 0xe1c4248b71119e 0x2cd44228869004e 0x28408d85530ea6))) (q (q (w 0x7c0d580ad11de 0x15cc231801a8063 0x7c47780a11376 0x6ac1c48031015a) (w 0x132c2c089f08147 0x28c24e8b2909a6 0x23bc1c480310526 0x2b401380a1003e)) (q (w 0x335c4dd401f8356 0x9e00f81f30356 0x1c3c3d9811d1279 0x7c0d588e3004e) (w 0x5045a040278176 0x7cc0138d050063 0x111c5f34027803e 0x286391801f0e1e)))) (q (q (q (w 0x290c67740a38672 0x140c20f85e30c3e 0x940118adf0b3a 0x170407e81e08157) (w 0x160c43b8b8f0562 0x44c002859d0156 0x1b9c3d680250046 0x2b7c281841f04da)) (q (w 0x24c43681511292 0x58401384db10f6 0x1bc14c8091108a 0x1ac06780a1018e) (w 0xbc0d58be7127a 0x7c05187b30e1e 0x2ac3128bfe8157 0x28456f8503083e))) (q (q (w 0x1ac06380cf09b6 0xbc0d58be7127a 0x7c05187b30e1e 0x32441ba89408157) (w 0x2b61af801f17ce 0x88c1e787b510ed 0x31644a9874f1732 0x78415880ad190a)) (q (w 0x242c0c680f904d2 0xa64422886d0156 0x33c03780910126 0x24f443d806b018e) (w 0x9c0d584db09b2 0x1ecc0178be70142 0x9e00f80a30e1e 0x63410f826903c1))))) (q (q (q (q (w 0xbec0c840a1819e 0x78407c80fd08de 0x136c089806d0562 0x1ac0d5802f019e) (w 0x13543d98be7127a 0x22cc42d406d803e 0xadc322833710ea 0xd7c134831d049a)) (q (w 0xdfc0bc8c1b0142 0x21140118007000a 0x31c04880cf0f76 0x1ecc5f3806b0356) (w 0x23ec563885a8143 0x107c4a4826d0c1a 0x21d41fd81510c86 0x2dd443980290b36))) (q (q (w 0x1b45ff80a11092 0x1456f83330a6a 0x136c0898027000e 0xa64012802300de) (w 0x24c0488845019e 0x1ac0d5802f018e 0x13543d98be7127a 0x2f840d94027803e)) (q (w 0x1c3c048c1ad00db 0x9e00f80270127 0x6cc050c4d50f65 0x5b2055c01f0147) (w 0xbe00f80ab005e 0x2ae26a801f0121 0x31443982990719 0x10fc0d58025075e)))) (q (q (q (w 0x24f426d887b005e 0x1c3c2678b4f10ee 0x7c01380ab0f66 0x2ac586870e804b) (w 0x247c43840ad803e 0x136c43d887d0177 0x2d3c43b88e710da 0x2ac3d9870f099e)) (q (w 0x21ba07ec01f004e 0x166c2ba8bef07a6 0x76c03780230b8e 0x1794642837d018a) (w 0xa40c4887501f2 0x10fc0d584a502f2 0x136c1e28be7005e 0x21dc473886d082e))) (q (q (w 0x21f43d984cf169e 0x1a8407e8873000a 0x1c0138a1b082a 0x44c49e8025015a) (w 0x8e00f80ab0e1e 0x238c329848b0fc1 0x21f407e88730046 0x9405684870d42)) (q (w 0x22b426d887b1436 0x133c5a7893d082a 0x2ac01387b30e1e 0x1f1c33e4023803e) (w 0x7e42cd85a10dce 0x2ac38784db10f6 0xebc2648643003e 0xde40f087dd10e6))))))) (q (q (q (q (w 0x194418087370cea 0x21ec0898be70046 0x133c5a7887709b6 0x9c05587b30e1e) (w 0x35344374023803e 0xb40378c590e9e 0xebc57981f910ea 0xbc21f80bb10e6)) (q (w 0x2d3c43b84db10f6 0x34343d988e710da 0x9c26788ad1436 0x1c3c089837510fa) (w 0x8c1b6837103c2 0x9600f80ab17ce 0x944398bbd1579 0x34341ba887d0176))) (q (q (w 0x44c5f380070046 0x22b426d887b1436 0x2d3c43b88e710da 0x2ac3d9870f099e) (w 0x752011c01f004e 0x21d41e98c590ec6 0x132424384a515e6 0x21bc05d8873075e)) (q (w 0x1c3538d0d10fa 0x22b426d887b0226 0x21b45a78877082a 0x8c3d984cf11ce) (w 0x24f420b81ab1436 0x2ac3878be7004e 0x11e442d4025803e 0x2b40ff84871092)))) (q (q (w 0x21cc2d083af0b3a 0x1f1c32980bb0cfa 0x271435586e710fa 0x3e40128c1b11c6) (w 0x21b443b80230322 0x239c4568417082a 0x133c49e887b169e 0x2f9c3d98a1b09b6)) (w 0x7c01380ab0e1e 0x248c00fc1ab000a 0x8e5f3803117ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,220453289410566),(13,121510666289266),(14,129208119517298),(15,1105953),(16,136903090692231),(17,1008926726611517473),(20,129208119640178),(21,66499000275189672045895722),(28,5755866086190589894703),(38,1751943688910684175),(39,64080706283422559432220811),(40,14698537099),(45,5866771763054372855950),(47,139104395567159),(49,767611684168065468537604784168),(50,936862535705043083),(51,507612241893141447603477659787),(54,1013396788114292769),(62,1693419988130259017),(70,1058466873409659014),(72,123705662570529),(73,10604445729),(77,8671005656367842320498),(78,15089792453708613804038),(79,120960977158258),(80,86871687430177),(81,10604380193),(82,136905372606671),(83,9335137998015014060238),(84,75264524664630714949877934),(87,13577312604388663763017),(92,63172277740117775260721295),(93,8264704361503338061903),(94,1035928528602734689),(95,129207314276466),(96,42041298014323205693955144838523133985),(97,12322780866295170981919),(105,74962071605563656122556513),(110,28110587807869520008265734),(112,47152719195987748139262007),(115,886401642377635721902182293551),(116,1017933924792713330),(117,134150821666930),(119,442414),(133,9150666050926625734753),(134,123155772473377),(140,1040451924338860179),(143,115462613950599),(145,93695994037013331371630617),(146,1085496716705710233),(147,8634112174819372351602),(150,1288047087694594070),(154,124252666609715),(157,837755294745616398),(162,1008893188150878287),(168,432),(175,127558852468871),(177,8080597252170094690443),(178,1040451921117364338),(179,1134994527674785853),(180,1085496716705767610),(181,128655343083563),(182,86871620329505),(183,1058467422360150214),(184,1585399025263312928),(185,4462669911486872350414054800654482),(186,123709286916303),(190,15503794342),(191,1288047087694561294),(193,15034097696),(194,123709756219537),(199,1121526615115620535),(202,129208120082546),(203,1085491219952558233),(205,193520556802080),(206,1288047087694594062),(207,10551893411576601034759),(208,309514329630138465305336471566),(214,86871888822305),(215,9335137998014946959541),(216,53332421107741),(217,86871620321313),(218,1139532211961094177),(219,139102516559986),(221,1558296054712582170),(222,8670956116774760267930),(223,8265127748253063970930),(224,1013430876665806993),(227,7637668203529170501777),(234,856711332602670283501880361034),(235,13355924648407215857675),(236,222104838832168),(243,56825306493165181198278796),(244,13208413748962376736809),(248,97318524297328),(249,10604478497),(250,29319808788890781904789527),(251,76171182131347190535807111),(253,554663938795119336446716108914),(254,1058462474557333643),(256,360331405596942367),(257,1053875302113337370),(258,66496823753066854281781387),(259,542281209981927381693565763615),(260,136905372606609),(263,1612345298024603689),(267,10551947481160811274251),(268,4766908538978287230469930816168050),(269,981898528287678579),(273,70730425426523139070091278),(274,1585320401323032608),(275,995410980061257875),(276,5903611202507966652465),(281,17833685215377460434296846),(286,123708950945945),(288,1085496717980688557),(289,1058472916696588402),(291,193520556802128),(295,8633859946850014077069),(296,7674750846158937112716),(297,9298240006267967193133),(302,8485984209099603533871),(304,128452353101016640017219596),(306,1053946220613328922),(309,4169428061659701960721),(311,623988277582909994478114914452),(314,307043890308155370335036063782),(318,9335038905074752634913),(324,1288114707726852110),(326,100067437764751),(327,510079659085119510680716787846),(328,1666456670857748530),(329,139103322112160),(330,1841989291702673418),(338,8264938578374802260001),(339,7748177509188844838934),(340,98967926202513),(351,2515303550009019421672902249234470),(356,17531416866987303042629638),(358,34456525915544701768908806),(359,6567734528705788272754),(360,1414190210337841178),(361,9150643529632370516120),(363,139104932962539),(364,100617327632498),(365,124257364500594),(367,851282596369686643),(368,819754100241612915),(369,1058466322848104562),(373,1013430876665798801),(379,542281209391555010140188172302),(380,1292601819042373664),(382,1612416773058781282),(385,981893580485443699),(391,5718927555996428787726),(394,1035891143395065898),(395,819718358127042586),(397,837769593967050778),(403,76170591488721168286089246),(405,111829918476949987696984103),(406,4427475311459307946008),(407,76171514199764861501964403),(408,1932097572563058717),(409,119856365101171),(410,11437499269896189689875),(411,129207784546474),(412,123709823778849),(419,9187564043224904753297),(420,1139543210299138205),(424,9335156003616356540603),(425,9335174026812032729202),(427,1085497266796888209),(436,940939013525403961419945697309),(441,117571393598228069070487558),(445,436892599731879950),(454,544997684231667760),(463,1837524727892598790),(464,1085494517749325969),(466,9335137995815051034738),(469,37783101309035419481268255),(477,111230030490288337657135151),(478,986402131404865678),(479,14942002325038624227334),(483,119859249930267),(486,128103306305670),(488,4612231017211466883163),(490,138553095626845),(491,2914833287466285522969),(493,32039633624114613744893962),(494,67797402372312750923445173886997069834),(497,623994323983093671377293148192),(504,990912328639283339),(505,1053962173599563979),(507,8634062628074497851506),(508,1085496717980836020),(510,42041298039091981039655947453574930446),(511,1630361895557537869),(515,371),(525,1558295504352788506),(531,7018540696129529389610611375349786),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(535,14905446625006609326090),(536,4868357726708106533661317839052847),(537,62129386946608),(538,179771359182854),(539,127007485796494),(545,1837530776011939919),(547,121510732996761),(548,1139543211641249949),(553,1139547608681250930),(555,6789108968389117878408),(556,121509995208846),(558,129207717454022),(563,716158662482206859),(568,15101206673),(569,411097322873742724565879870324358512861198),(570,1562802403186180128),(571,123709286916241),(575,1040445324047597713),(576,1080987069898670224),(577,12987016787981905813536),(578,72543814313632103021019278),(582,2515296122368783587787465577086982),(584,4206317070399232958482),(586,14295916658),(588,4685796223563058870448514441199730),(589,117112149532786),(590,14698569842),(592,14161174642),(593,120410684416114),(599,1013424278790725789),(601,1396198901371297830),(606,9298276029017134923869),(610,8154442781860782784658),(611,136905372737745),(622,136905372786864),(623,4126059831970073725397927969633190445918314540),(624,136904633532440),(626,85771570913305),(627,4543799555340316991744273820540975),(628,1139541013624946888),(634,17594266599438),(635,50583642456090),(636,8523413689381267292328),(637,68727597850680),(638,1053962173397221402),(640,17044175241230),(659,123709890977992),(663,626472924366164547869290889416),(668,9298276037814301646908),(669,1040448076048302222),(671,157786428899360),(674,138550948626493),(677,420),(679,136904231338017),(681,1013424829016227954),(682,100949253977952506867752974),(683,309514329630138465305336471574),(684,131949516456039),(685,127008425853042),(686,355801964828901393),(688,10551749296938616569873),(689,4462655047742924050855373231497355),(690,8121122872),(691,136904030511261),(692,4612231017210392829981),(693,409868250168680467),(694,139103322120307),(695,1099002566040248434),(702,76473708761182573486997692),(703,129208120270962),(705,15436898419),(706,15705333875),(713,9003060573691125588082),(719,127008761045127),(726,1053963273782313099),(727,113652309244507547402813512),(731,123155772538913),(733,86441553675610017862246425),(735,119857236893723),(736,747786514375157185341655736334),(737,927828394320977935),(738,18136064199188913963900942),(745,58830449360938),(759,119857237205085),(760,424),(761,7707625169460437423097580949741640),(762,139100906021032),(768,1058472916428152946),(772,1121528812594897041),(773,9335151492319476555933),(775,626470204061668936626499461265),(776,623997044324487282064853745838),(780,59489078611643519304379446552884011050),(781,1657386792527921232),(782,1657386792527921200),(783,1657386792527724592),(784,1040448076047966322),(788,986403780873674903),(789,4612203994514123972650),(790,10994750418568285085706),(794,9335169526511544524915),(795,940939013525403965817992208413),(796,104576326593708772664172570),(799,63779392602162),(801,134705409843314),(804,134155586650226),(805,134154512908402),(806,1040451924204445810),(807,124258908258418),(813,544749839051600474697813344396),(815,37481165033591828967596064),(817,139104933027954),(818,136905641074802),(820,139104664330354),(821,139104664068210),(825,9150688572223633391731),(826,1117027411990839411),(828,1013430326440222859),(830,206716307144808),(831,1693419988130267192),(832,206716307144760),(833,206716307046456),(836,8670987648569691291822),(839,4612212999513684181024),(843,1711436585663037500),(844,1022612221130992629449635618845),(845,1711436585126035516),(846,8671010159969080557682),(854,128650578813027),(855,32438948806682),(856,563016481593196636),(857,4612194957624229470234),(858,6510313504),(859,66528037625912),(861,62128917176352),(863,37783101309053563100954672),(864,216055242899462),(866,213308745809960),(867,222652312666118),(868,224851335921670),(869,224853617901608),(870,128658296430691),(871,3449143),(873,3514655),(874,3547451),(875,123709756661963),(877,132502963167313),(878,1139543211641364653),(879,1121523314097250473),(880,335),(882,1837521980388663328),(883,413),(884,8486430115495793778730),(885,896306371543924372040243961903),(886,91277847339953085911261201),(887,218256548134952),(888,51683349887643250088689678),(889,76473561187229983072297136),(890,17594266632214),(891,1139531116342124698),(892,797193762584780814),(893,3350823),(895,1053968764427460658),(896,8855085730906832756774),(897,7505387883296789250697935456788507),(901,3099395317538511470598),(903,123155906756641),(904,8117414157133615882380),(906,17833685210871661313736710),(907,9150670557827942711496),(908,4612231017211802509372),(909,1292563332980850710),(910,3547447),(911,2103172047373022330904),(912,114852565058373787260248124),(913,15101305051),(914,1035943376841785487),(915,544759813427198308464242081834),(916,481935193277063238),(917,4612122900030191558685),(918,129758144315491),(921,27808651491856696322809878),(922,218258695880776),(924,3318099),(925,3318109),(926,355810211233259542),(927,224306009833544),(930,1103511116020621519),(931,896306371617738378730550288463),(934,3481935),(935,3514703),(936,563012631691485213),(939,1062974317032202355),(941,10551893420373029634070),(942,355801414938869777),(943,132506251927705),(944,1585335794821455904),(945,3514715),(946,32342344752912628957028366),(948,63140865400600210088290008187105935388),(949,37783396492986988374745143),(951,68725987041312),(954,6510215200),(957,1058466323049701515),(963,132506252378321),(964,1085494517749383337),(965,3449191),(966,3481959),(971,1053956124540297330),(973,72845344589573134576918664),(974,3579028655864109285398),(975,66496823744058005826723980),(977,954876934147530897),(978,37782879731931553494065183),(980,37480832969660159670714408),(981,1117024664487215239),(983,13651153631026661179442),(984,563012083009781840),(985,123155906691105),(986,12322934001327489499150),(988,3416435),(990,1121528813870358728),(991,623996742093032377856596467912),(992,7261726632732959085979889155498082),(993,563013732679901244),(994,517972787932479526),(996,124259512238194),(997,127007486197902),(999,132505983885488),(1000,9150593953743256158238),(1002,563016481593065532),(1003,139103993340123),(1004,571966081251154743316013768764),(1005,62128917282895),(1006,66528239034471),(1008,63779392733266),(1009,53332488618016),(1010,24181431311148993462222862),(1011,36573880323514957748928556),(1012,66526963695648),(1013,76473192207307015183794383),(1020,871585958248666644077842006032),(1026,139104395993248),(1028,8043600154838469697559),(1030,123698749366295),(1039,83566574952471),(1040,1139534415481421978),(1041,32989308665882),(1051,9298167939323516395550),(1076,131951059410991),(1077,10551803352778528759833),(1084,1121525515335147634),(1087,76473450479738993033724076),(1088,8265069173412978876431),(1091,544988887400448032),(1093,28455182449),(1094,129207717454027),(1095,1062978720179241074),(1096,67707483562114764608946209),(1097,9335169526510470668403),(1101,67707963380129261694312481),(1102,563012083009732650),(1106,856730678146176996341057290266),(1108,66496713050082214595928203),(1109,1085491219147604110),(1112,11142342353119804121105),(1113,481918149437308975),(1114,139104396075212),(1115,121502545084448),(1116,6420237140058287759494),(1117,1058459725644046478),(1118,932357836364963985),(1121,14228750489),(1122,37783101309046414865981457),(1123,2892063),(1124,70730462468694406227099762),(1125,6368825186185023938097789209231366),(1126,3088695),(1127,463901001410535438),(1128,927837191353401366),(1129,32989308600346),(1131,1585399016740061263),(1133,355801964828868625),(1134,8121024568),(1135,1058466873409683663),(1136,74962256311735308865028210),(1137,120960977551474),(1139,116562259992721),(1140,124255217016946),(1141,3547423),(1142,129758144512043),(1143,123155504037921),(1144,11142297321521979711530),(1146,2482463),(1147,517946946456313882),(1149,11142315338119512449038),(1150,842271545871089778),(1151,1117025214511456463),(1152,14020088512500382261301),(1153,1139544860908814445),(1154,1085496718316495055),(1155,12765583798204147130397),(1156,1139547609016713330),(1158,121504357154906),(1159,1139543212648366288),(1160,9335106467318923386994),(1161,127007485771918),(1162,1013430323420307610),(1163,12322906976431190360078),(1164,851248505401106459),(1165,1053968764359983142),(1166,3514721),(1168,9335137998015349252265),(1170,120407060603014),(1171,941321048107474976),(1172,1035941174060408946),(1173,986402131606364295),(1174,1139534414675697817),(1176,87421711769734),(1177,127007553347786),(1178,139103321661585),(1179,139103322218696),(1180,995415378242396298),(1181,1139531116141191322),(1182,1671321),(1183,3481903),(1185,355810211233259546),(1186,120407194820742),(1187,12766200861180406939674),(1188,3547439),(1189,1585329197751590944),(1190,139103053766856),(1191,3416445),(1192,213310893555784),(1193,1139539913039519898),(1195,1139547610090455154),(1199,3416411),(1200,1067469673812541582),(1201,114363102470286),(1202,12765583798203610259485),(1203,9335174029561348718773),(1204,1117019163707097185),(1205,8634112154473709068347),(1206,1139543210634641553),(1207,13208949747138566045766),(1208,544756488992145071750031548561),(1209,13208413754460270542886),(1210,8633787858466026315806),(1211,12766200861180743499802),(1212,132505111175335),(1213,9298244509318241820877),(1214,14020088509751536082989),(1215,8634112154473641828406),(1216,3481969),(1217,409860003831472150),(1218,1135030266030686301),(1219,10551893420373096783894),(1220,3383659),(1221,37783396492999086157127754),(1222,1040445877024571527),(1224,3449203),(1225,6494024117452704669832),(1226,132502963200105),(1227,120406859235442),(1228,120410684883144),(1229,10671546506),(1230,113812742193233),(1231,409845160357371918),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,9298275992726473170974),(1235,11142315338119445266446),(1236,132505379938511),(1237,1058466322915647686),(1238,13872496542762679066649),(1239,13208332681418425950255),(1240,267427390608980068933149515790),(1241,129207784136843),(1242,1058466322848465038),(1244,111225640025575111036100625),(1245,1843404),(1246,1139543212648317098),(1247,1139544861244612796),(1248,1139544862318485724),(1249,1139531116342493384),(1250,136355884990579),(1253,76471494611385895008600089),(1254,3481963),(1255,32644945066126123295170586),(1256,139104060407989),(1257,1085491219013042333),(1258,109411771653779054783848495),(1259,3416427),(1260,12987052816778052313120),(1261,5132063720829772909830683678605519),(1262,120410080493682),(1263,1085497268072218825),(1264,9335137993614417010803),(1265,14094508182),(1266,1058466323049865370),(1267,94909975052706117683920943),(1269,136904298438801),(1270,34760565182894980355907613),(1271,1040451924406165709),(1273,139104932561010),(1274,120410617782426),(1275,136905372786895),(1276,8634067138824910782578),(1277,1139547610761887858),(1278,76472675576862014193336434),(1279,123708951330966),(1280,1139540463198052466),(1281,123709286916174),(1282,945869731268804746),(1284,116562125750471),(1285,1121523314701451409),(1286,1085496718316494962),(1287,1531950),(1288,1058469622188753101),(1289,481935743771099215),(1291,91277847448039477437923375),(1292,121510129402006),(1293,1810641),(1294,9335133493865563725938),(1295,8634067138824709456076),(1298,7637672709877644050571),(1299,13356005721448725102666),(1300,1121528813870252208),(1301,9335169523761758765171),(1302,139103389261938),(1303,124259109585010),(1304,127007687565462),(1305,1058466873409265803),(1306,1139540462795399282),(1307,120406858940439),(1309,1139539913509298381),(1310,936862535235395729),(1311,264946674421302480245042307086),(1313,13577348635934797389872),(1315,104576031409769848825667615),(1317,995409880751382726),(1318,139104932814962),(1319,986399381619105906),(1322,2170366398229017461856369264246802),(1323,3579028655864109285390),(1324,1040451924338589843),(1325,8671010155020405497970),(1326,76473708734155476956676211),(1327,115462614106247),(1328,8634058125577939419334),(1329,1139547061006073971),(1330,517946396431958042),(1331,1116992773346967574),(1332,1139547611097432178),(1333,1085491219214500000),(1336,127558852821203),(1337,1040455772629491847),(1338,9335169526510537777267),(1339,15168348274),(1340,1121528813870252205),(1341,12765561280205473407007),(1342,74961665912330613857763511),(1343,1058466873409683661),(1345,990912325082046578),(1346,9335110967620082966728),(1347,891425031574052344718489616454),(1348,127007484731407),(1350,9335038901779036323954),(1352,127008425763018),(1354,1139544861982859464),(1355,71335294236808805858263178),(1357,1121528814205984976),(1358,8154253602084701175944),(1359,10551893412126692425745),(1360,9298244509316563935374),(1361,9335151511563212128460),(1362,9335169526508390031475),(1363,1013430326641533073),(1364,1139547610761625714),(1365,416),(1366,26391433527334),(1367,1139534962686836850),(1368,9335169523759611019379),(1369,1139531665762771132),(1370,626470506182420868841535291536),(1371,12282159242),(1372,916142128071627735384957280306),(1373,120960976576539),(1375,34759974995184208725999622),(1376,299616249703458678612812840966),(1377,626472622134709627167352127603),(1378,1139531116543705242),(1380,9298240006267967611082),(1381,1139547610493157490),(1382,9298240006267967471818),(1383,1058466873409667279),(1384,1302574),(1385,76473745650166570851860680),(1387,1013423729169129617),(1388,1139543212648267957),(1393,139103053611165),(1394,76473450484245341574242449),(1396,132503232192657),(1397,128107802738802),(1398,14020088509751939129436),(1399,132506655146185),(1402,136904701657289),(1404,1801502528748806162),(1405,132506990485680),(1407,1139534963089514610),(1408,409871001766641678),(1413,1085496717980950733),(1416,127007687368839),(1417,120410684342406),(1418,1630361895557636173),(1419,198465338834984),(1420,8117283551094550700171),(1421,1085494517883805879),(1422,114852565094406983399596124),(1423,9335174026812368273522),(1424,127008761258150),(1426,1058472919582457970),(1427,139104396075209),(1428,129207717552242),(1429,10268893322),(1431,1085491220020101280),(1432,136351656902713),(1434,132506252443808),(1435,9298244509318174744777),(1436,120960977158219),(1439,14020088505352482938909),(1440,121510733349021),(1441,481917599077490714),(1443,1139544862318362829),(1444,131955220553809),(1445,1085496718383489169),(1446,1085496717980852429),(1447,132505379938449),(1448,2040012),(1449,71032730754029767500349595),(1450,1121523315976560841),(1452,1139547610493149365),(1453,1139547609687875765),(1454,1139539913039519931),(1455,1017933924591100018),(1456,626472622171607639805522198643),(1457,1612416766616059942),(1458,109412029908202684592807978),(1462,9335137998015416770772),(1463,139100905865373),(1464,113259361722383),(1465,463901001343385614),(1466,644071375254192175),(1467,79172421165135),(1468,130306826453197),(1469,1139547610090717298),(1470,409860003831472142),(1472,76473745654662473360932978),(1473,7261726632733180496448369571192930),(1474,3357573164031870754841),(1476,127558852821199),(1479,8670987639222433071242),(1480,138546586230899),(1482,113809252556943),(1483,12322785372643845726225),(1484,986399382491603098),(1485,13651153627726985224245),(1486,1058473471284396146),(1487,114363102224523),(1489,14020088512500852293692),(1494,14832722120),(1495,1058470171138973835),(1496,114363102478351),(1499,9298244509318241714379),(1501,1058460275534569670),(1502,119860928594035),(1503,9335065932174168686707),(1504,113812742193227),(1505,1139543212648112304),(1506,1040445326933483655),(1508,1040455772629557383),(1510,1139531116543623282),(1511,8523328098445674242163),(1512,127007485812883),(1515,1085497268072366249),(1516,66528238559257),(1517,114912857890961),(1519,109416273159295822887477290),(1520,15100780689),(1521,1139543211507310793),(1522,139104932995309),(1523,123155906789409),(1524,139104597410001),(1526,9335137998014544224463),(1529,132506722214088),(1530,15054128499941815476256),(1531,136904298864847),(1532,9335174030110165172429),(1533,9335151511563211866289),(1534,76170591758938245439946782),(1536,1139543212648169641),(1537,3800385095994014294027),(1538,481918149437284378),(1539,113809520967815),(1541,1842004685268148230),(1542,1824007878944710662),(1543,123709890822301),(1544,1058459725644292241),(1545,1135043460707532914),(1546,120960977551507),(1547,517973337956999210),(1548,4243233067197262110767),(1549,4462669911486872350414054800588938),(1550,1139534414742806685),(1552,113812741693455),(1553,1139543212648005808),(1555,1139531116342476954),(1558,1085494517279613073),(1559,1135030266232520905),(1560,56826413324833400894414988),(1561,8265082710607321956496),(1562,98416425255046),(1563,108207494967663784778072111),(1564,8855364955734205489222),(1565,1035943376841785478),(1566,4243233054552609906714),(1567,14831853600),(1569,8523413684433464967302),(1570,16175046832),(1571,1711498158918238268),(1572,1040445877024710791),(1573,120407194779795),(1575,127008761307302),(1576,8523413689381267292294),(1577,76473561110659443088392348),(1578,129204025663563),(1579,1612416766616289318),(1580,428),(1581,11437499272096421175334),(1582,14161666190),(1584,127008760782983),(1585,132505379897520),(1586,1062978718434410635),(1587,113808983597131),(1588,136354475909272),(1589,1121528813870399654),(1590,11585118260682304167978),(1591,67707963308071667656384545),(1592,30829600828698431366184966),(1593,67706339863979995392180257),(1594,4612231017210728374301),(1595,13577731441903123890273),(1596,113260301246479),(1597,136354542829625),(1598,62870046267196970477142156),(1599,9335043413625605308530),(1600,1139539913509134509),(1601,544741980185123670825773383814),(1602,1135011022429913265),(1603,1139543212648366256),(1604,4237642543515028428393852329292736487647207468),(1606,78617229123606),(1607,264946674421302465400494309390),(1609,563003285842821152),(1610,1139543211574141042),(1614,1085466478122467473),(1615,1121528814205984944),(1619,1139547610761617589),(1620,1896078671618916402),(1621,113813212414094),(1623,1139544862318485692),(1624,1139547611097432272),(1625,139102919499930),(1626,12765628834750780792858),(1628,136904970092714),(1630,13355929156955920621615),(1631,1121523315976298665),(1633,139104060145757),(1634,9150670557278186627245),(1636,1058466322915647630),(1638,8302021236950171861131),(1640,8892344068353730928655),(1641,86321931624589),(1643,1013424279126278301),(1644,129206643695786),(1645,7600878300365559554063),(1647,16980254908),(1648,1013430876397363345),(1650,1058466322848104590),(1656,8707921672960638042284),(1660,86871888756769),(1661,1837537373954220104),(1662,1062942976655351883),(1665,37782510941167466200686609),(1666,15101304989),(1667,9150404784419448447030),(1668,13872496542763753201720),(1672,111230030490288337657126959),(1673,11437499272096421175318),(1674,8043618172539877081231),(1677,130304208887976),(1678,1053962173398212751),(1680,75264524642109965081100456),(1682,67707963312575267686416417),(1685,86441553675605619815735313),(1687,8043708259925788590112),(1688,7748434236364347834515),(1690,1085495067438088337),(1694,9150670557827942850768),(1696,10551893412126692392967),(1698,109412398870107956040917039),(1699,594274089419844137426158207116),(1701,8744693534779314937998),(1702,12322906976431257542670),(1703,1058466322848006215),(1705,15089702393262884872232),(1706,1842038771873669164),(1709,1058466873409659027),(1712,1751932692720738310),(1713,1121530463808970936),(1715,1139539912234213546),(1716,1085496716705767594),(1717,1085496717511073962),(1719,1053962166820683855),(1720,1751930493697449994),(1721,792729752825872427),(1730,1121528814205984849),(1731,1612416773058781222),(1732,891425031574052344718489354278),(1734,11437526291494759424041),(1736,299598718729367594470465421318),(1737,1121520016233332893),(1740,8195009592078595304595239553302568),(1742,1823983689688825871),(1744,1085491220019667089),(1745,1085491220019650705),(1746,1085495068646301872),(1752,1010267275345448851108805279782),(1756,119855156830240),(1757,138553095626784),(1758,1121528812259319953),(1760,9335110971468507898056),(1762,8265136755452319170704),(1769,76473450479738993235148974),(1771,66498483964537087903039633),(1772,321263112565330333312722423503567937839244),(1773,1499182),(1777,62870046285209169762017416),(1781,7711459685072970612876),(1782,7674566190327541407759),(1786,5050916749743348250800121921994896),(1787,9335174030110903369933),(1790,108203104088588605979025455),(1795,1139514621117661341),(1798,72846414748459278496555184),(1801,1117024664487215311),(1802,1058470170803527819),(1803,9150593983438795243670),(1806,74961665912330613857640519),(1808,3874072990348069928984),(1809,11585118260681968443421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c0ad827d10f9 0xf9c49e402597ce 0x7c012800b004f 0x3212012c0230e1e) (w 0x184454818d01f2 0x9e013870e805b 0x111c0c582f504dd 0x2c079849f1a62)) (q (w 0x1c3c00f81ab004e 0x94492868d17ce 0x8e00f8be70046 0x96011806d09aa) (w 0x940d6818519f1 0x45c62540238046 0x26ec666800a804b 0x201a013c025003e))) (q (q (w 0x2514013402f89aa 0x7c4a24027803e 0x11dc3918ce08063 0x135440381b90fe6) (w 0x124c0188915103a 0x2a013c1ab004e 0x8c0128031803e 0x15426c8b9880db)) (q (w 0x2ae0d581110352 0x21cc0be8b410409 0x1c7409181e303da 0x211440388ef02a2) (w 0x942056c1ab0712 0x2b404f8b41078a 0xe1c04480611092 0x1b405588ef10b6)))) (q (q (q (w 0x1b601180270356 0x4440d480890015 0x7c03685b7021a 0x8c01381ab004a) (w 0x8e00f8023128a 0x252421582290505 0x9e62c81510e9e 0x21bc21683d310e9)) (q (w 0x180401c887480db 0xb9426f40ab90de 0x21ec62986510cea 0x23dc116835f0a8a) (w 0x2ac53282c3187a 0x5442a5871d1322 0x7c4368c3b0b0e 0x212409b885b0046))) (q (q (w 0x2ae07685b7099e 0x23a4531854511ed 0x22ec2c08459081e 0x2ac23f88e70872) (w 0x278c267839509b6 0x216c0d383871092 0x4440868389108a 0x5dc07681370b6e)) (q (w 0xe5c03640ab8046 0x128449484c90486 0x17744f184e880db 0xf3c24388750456) (w 0x241c65a8a650a8a 0x17bc2df831b12ca 0x1d3c3b1806d103a 0x2c43784cf18b2))))) (q (q (q (q (w 0x2124436806f10e2 0x2ac1c381c70352 0x216c011801f0356 0x1b62db8111021a) (w 0x21d42ee85ff1279 0x15c02c88f702ce 0x10e2055c137187a 0x1a6c45240ad91ce)) (q (w 0x15144c287d30ec6 0x17ec30286e718b2 0x107c2f18d4b1a8e 0x3160638035072a) (w 0x80a07ec2650d4d 0x10542ee80fd0a8a 0x2b406283c5072a 0x8c05584cf03f6))) (q (q (w 0x21241c4884510b6 0x12c02c8137070e 0x1b404481a900ae 0x6ac2db8111021a) (w 0x16615b88b28097 0x21bc43a891710d9 0x2a036c4c9072e 0x31643a7806d092e)) (q (w 0x6a40378023003e 0x12c00f89310356 0x90c16f818a80db 0x3dc07887251432) (w 0x2c02d8153092e 0x7c0d5899b00da 0x1b61c9804b070e 0x21241618b5114cd)))) (q (q (q (w 0x12fc32540ab8726 0x6c24a8b190cb6 0x3fc088885b0156 0x240aa846700c2) (w 0x12c1c3802300da 0x2cc4153887a80db 0x2f3c43940ab899a 0x2ac09181e303da)) (q (w 0xe2442281510e3a 0x130c4cd880710b6 0xe1c42480ff0222 0x2a055c06d012e) (w 0x2ac062c46700b6 0x12c00f806d012e 0x25c00f80c480db 0x239c03287a28157))) (q (q (w 0xda055c0ab1336 0xde06380cb0442 0xda062c1550ac5 0x6d42a38c2f0826) (w 0x22403080c50036 0x7c0d581111336 0x385c54d88d6818b 0x1904396887481fb)) (q (w 0x21cc07e84871426 0x1c744c8812303da 0x1b9c0a8854b0ee2 0x24e400d84190586) (w 0x21bc43688070a1e 0xf3c370842c81fb 0x30e443a410d80de 0x9c41be85ff0c0a)))))) (q (q (q (q (q (w 0x13241cb810d083e 0x6340c482ff01ca 0x69c04a884501fa 0x216c01b800b10da) (w 0x212400f81ab10de 0x2ac0628467070e 0x1ac1c7802300da 0x54c3cf40958096)) (q (w 0x7c0d58c8281fb 0x21d2086c06b08ce 0x219208ec2c31166 0x47442e885f1426) (w 0xb7c6988487152e 0x54c07981e706be 0x24e400d84190016 0xe24422810d0a1e))) (q (q (w 0xe1c424801f012a 0x1b405580c508ce 0x256025806b0046 0xd7c54b811d1089) (w 0x2c0d587110712 0x119c1c38849003e 0xc62338030821b 0x21b448487d910f9)) (q (w 0x21bc63480e310ea 0xe240c4835f152e 0x3f443b84a11252 0x43401881530e22) (w 0x102c5a7841510b6 0x6ac03580950826 0x1b405580c508ce 0x32a2018c04b0046)))) (q (q (q (w 0x4745c7854b0aea 0x394161818b06be 0x278c42284870942 0x6ac0a983950712) (w 0x8c1fa83871092 0x278c1ca409588ce 0x7c04a800a81c7 0x31442d84670156)) (q (w 0x12c011806d0156 0x24f40da40958062 0xc404a801b0a8e 0x1b402580230156) (w 0x554512403190e2 0x16140b7893c80db 0x28c462883a90942 0x7c18288cf10e6))) (q (q (w 0x318a04ac84511de 0x25414c88690f9e 0x54c0d484cf00de 0x1b41c388490016) (w 0x7c0d58389108a 0xa3a04ac8ef0222 0x2c00f81ab02a6 0x2ae4778111003e)) (q (w 0x241c484e71089 0x25400d886d0156 0x10c204ac8ef0222 0x9c41be85ff0c0a) (w 0xbfc1c488450012 0x6a40248189031a 0x8c04a88ef0222 0x6ac01880ab02aa))))) (q (q (q (q (w 0x11cc60240c58096 0xc8c43a85c10536 0x15945eb87f310b6 0x10ac1cb84c90c86) (w 0x31640a8874f1292 0x2d1c0f0887b0ca2 0xe24422837914d2 0x1bc1c3884910da)) (q (w 0x6240c682ff06be 0x120421f80530bba 0x12402a80c5083e 0x4440d581550352) (w 0x12c04a80ab11de 0x91a086c0310046 0x1b9c3b8887107aa 0x154062841f087e))) (q (q (w 0x6ac0aa81a90092 0x25405588ef0222 0x47601880230096 0x2d1c08684db1389) (w 0x31420f8481023a 0x6240c682ff00aa 0x23bc08881a90092 0x2ac0aa8023012a)) (q (w 0x24f402581ab0062 0x21a2024c03111de 0x10e2055c2990c5e 0x24cc43980ab16ea) (w 0x3f4208841d082e 0xe1c424893d0016 0x1241c4806d108a 0xc44778111012a)))) (q (q (q (w 0x8c00f81ab0096 0xa041158cfc8063 0x21bc5018b710852 0x5443a78949087e) (w 0x5d420a886918b2 0x201c2728cd713a6 0x8c0d5839309aa 0x26ec1c488450062)) (q (w 0x6c2b940498062 0x15a443e404b8356 0x1b642d881d10f6 0xa4c19c850f1a0a) (w 0x12e02584d30356 0x13444dd8411006d 0x25c56b801f0356 0x8c23884d50096))) (q (q (w 0x7cc018c0490062 0x13540d9404997c2 0x21d2024c0310092 0x223c43a404b8e52) (w 0xc6c1008dda812b 0x2ac300804a8157 0x10fc00f83970762 0x8c1e3886d10de)) (q (w 0xd7c0c484d91066 0x24f420b8a1b0322 0x2f9c38780f30356 0x3b426480310092) (w 0x24f450d84170312 0x1c3c0d5810f01e6 0x12e018804917ce 0x5cc35580f90ce9))))))) (q (q (q (q (q (q (w 0x145418d887d06be 0x6ac5de87db14fa 0xf1c438886f17ce 0x136c26c88330046) (w 0x21ca055c0310e1e 0x31e41c68a3f012a 0x31cc14c82a9108a 0x3e40988d1500ae)) (q (w 0x1c3c0d581731a4a 0x184436886f10b6 0x13f202bc7b317ce 0x67c38a409591c2) (w 0x84c18386d304aa 0x316441188d30866 0x42c2d186b71092 0x31ca062c87b10e6))) (q (q (w 0x2114037887d0182 0x1f6c60285010a2a 0x132407f812f0256 0x238404a8875090e) (w 0x2ac02b835f018a 0x21c4437885b087e 0x21dc4198023078e 0x18401d886d169e)) (q (w 0x2f9c00f804b0016 0x21ec50d84d90f66 0x1c3c49e841509b6 0x336201dc0310092) (w 0x80443a88450492 0x24f401d83970e52 0x8c437870f087e 0x12c005883310da)))) (q (q (q (w 0x133c00f80310092 0xee01880490e1e 0x1eca025c6650c95 0xec018870f17b6) (w 0x6cc11e8cf880af 0xc401d805708d6 0x15e04c88448077 0x21c204ac13714c9)) (q (w 0x135443d801f017a 0x8ac2ba83368157 0x1bc1cb8b730b22 0x152c3c588bb1776) (w 0x37b44d340c183da 0x7b40608875142e 0x5444a480ab1092 0x21cc42d81ab108a))) (q (q (w 0x1364267839500d6 0x13545f3803b0146 0x262c43b40ab8062 0xddc180856f10fa) (w 0xab41528c1b03c2 0x21d42c083cf0066 0x22f406380cb08b2 0x2c05580991822)) (q (w 0x8c00f81ab00ca 0xe54035887b10e6 0xec05184d9099e 0x5b401884d517ce) (w 0x24a051c0310146 0xf4443840ab8062 0x8d416180ee8183 0x21d42bb8b650c7a))))) (q (q (q (q (w 0x194c55587b913ae 0xabc67840c590f6 0x168443b8633055a 0x160c01d867d0fba) (w 0x3142f186530f66 0x1f1c43e887b0182 0x28c43688730dce 0x12442d802310de)) (q (w 0x31dc43840c58062 0xaa406540fd8b46 0x376420f83771a3a 0x173411a85e3108a) (w 0x21d42bb83d316ca 0x21b4437885b0356 0x42e5f387b300d6 0x2b8c08585ff1455))) (q (q (w 0x31426784d9127a 0x2f9c4398aab13ae 0xec01880230092 0x24a2024c0ab0146) (w 0x2ec43b40c5821e 0x107c2ff85fb10fa 0x20ca05dc87b07d2 0x24f405d8875148e)) (q (w 0x1844398c590ec6 0xec61d84870f66 0x8c437885b0036 0x2ac062800b10da) (w 0x1240f9801f0146 0x233c42240bb8062 0x31c14c82a900de 0x18407c8129019e)))) (q (q (q (w 0x345409780c68217 0x454424810b0312 0x21cc00580610176 0xec00f81ab0f66) (w 0x8c00d803103e6 0x28c0558049018a 0x153a024c0ab09aa 0x126024803109a6)) (q (w 0x3112051c7db10e1 0x143c0518877055a 0x3882051ca9110da 0x20cc63c867d0466) (w 0xa6412f83630f8e 0x13ec35887d50dce 0x28c42280b10196 0x6c26d887b0ca6))) (q (q (w 0x21f4035840d1522 0x303c571839510b6 0xc4011801f0356 0x133c00481210076) (w 0x1242055c50f0092 0x6ec20d85cd0952 0x3164555876313ae 0xfec1e9841f0bc6)) (q (w 0x242c3860110ea 0x21b4437813701a2 0x21f43028d468177 0x21241c280c10162) (w 0x6ac2f1827111ee 0x2202058c35f003e 0x2c043a78763084e 0xe1418b40d198b2)))))) (q (q (q (q (q (w 0x107c1e780d1108a 0x21b41cb80bb0162 0x216c437887b0992 0x4dc0768bd106be) (w 0x6240c884d509b6 0x13641ca80ab00d6 0xec01880230356 0x124267810f0012)) (q (w 0x7cc01880a101e6 0xab442240a18062 0x31f2058c9cf0157 0x6ac69281911a2a) (w 0x17ca05dc7b317ce 0x21c4100844b088a 0xf4c4a784891066 0x21140688aab09ee))) (q (q (w 0x61c0518397026e 0x6ac09781310992 0x2a44436850f0f66 0x2b8c43e8653175a) (w 0x136c43d8be709b2 0x5401340d189aa 0x21c41e3875b1582 0x132436983971066)) (q (w 0x21140c3812b18b2 0x31c037808b1a2a 0x21b400d84c501a2 0x2ec2878bad1522) (w 0x133c024803b0356 0x21ec011886f09b2 0x284005806109b6 0x13543d98be7003e)))) (q (q (q (w 0x2e8c43e40278062 0x2ee5f3850f15c6 0x178c2ff89d510e9 0x2ec20f8971005a) (w 0x6ac55589d7129e 0x1ecc5f3806110b6 0x178c14c89b0805b 0x2c9420f897110ea)) (q (w 0x21b4422802d0036 0x154029808b1a2a 0x12401d806f1122 0xe54011886f10b6) (w 0x136c43d84cf09b2 0x7c050800b00c2 0xc426a87b317ce 0x1832045c02706be))) (q (q (w 0x107c1e985e30162 0x22a444d8875026e 0x184437801b0052 0x2c643687b317ce) (w 0x107a05dc5e30181 0x1ecc5f380611136 0x28c01688448183 0x2ec0608bad0302)) (q (w 0x9a45b7887d0162 0x21b4019812f0262 0x22c29d80c70196 0x21ec030802706be) (w 0x216c437800b072a 0x136426d8be70f66 0x6ac05084d5099e 0xec0188023003e))))) (q (q (q (q (w 0x8e01880930092 0xd41e280551bc5 0x27d41138b410016 0x58424e809f13ba) (w 0x2f9c387801f0356 0x632013c0230f66 0x5740fe80610036 0xb3a016c0230356)) (q (w 0x2c47e815901e6 0x2f9c3878023003e 0xd649e870e8063 0x1bc43986f9019d) (w 0x177402e8b25082a 0xe04422803507d2 0x212412580610356 0x784019815d06fe))) (q (q (w 0xc4016837106da 0x1c3c0118be7004e 0xb638784cf0f66 0x224400d841f1279) (w 0x9c004801f00ba 0x2f9c018806102ba 0xd63d9870f0046 0x1d2c4a7872110e1)) (q (w 0x183401a843f1a9a 0xb443a886f10ee 0xdc41af886d00de 0x6c692837510fa) (w 0x2400f805d1122 0xc4030815d004e 0xd65f380230f66 0xd45a782b1019d)))) (q (q (q (w 0xdb407d81e10066 0x6c6928c6f06e2 0x7c0d5805d1122 0x57400480270e1e) (w 0x2f9c01880610046 0xdb40c340358f66 0x1afc43e403b81f2 0x2141af8375106e)) (q (w 0x6c1e987e51a4a 0x37ac07d88e710da 0xa64158843f10ee 0x7840198993018e) (w 0x8fc1228053108a 0x21d4013886f0456 0x1ecc030803b005a 0x1c3c5f3803102ba))) (q (q (w 0x37aa024c1ab0046 0x31c1f988e701f6 0x2824027405d8066 0x61c033801b01f6) (w 0x1740f08371031a 0xec024803500aa 0xc40ae8061005a 0x1c3c01181ab004e)) (q (w 0xd72013c7b317ce 0xc61bf802d85c2 0x30c4005815d047e 0x6ac0ef806906e2) (w 0x2f9c3878023003e 0xc201ac0270f66 0xc60d580230076 0x21ba024c2b10f35)))))))) (q (q (q (q (q (q (q (w 0x21d40b18c650176 0x21ec02488770e32 0x6ac26c84db127a 0x784019815d004e) (w 0xd7c3d9870f006a 0x2f9c011837510fa 0xec00480270062 0x8c3878be702ba)) (q (w 0xd3c69240098356 0x3ec1e283950826 0x2402980c71bd6 0x57401d81e10066) (w 0x2f9c38780230356 0x2a72004c0350f66 0x7840198457043e 0x564079803b0312))) (q (q (w 0x7c0d580090016 0x1ecc5f3870f0046 0x2f9c3d98cd3006a 0x48404840098e1e) (w 0xe0c004802f0012 0x13436240098046 0xfd42d08b4a803f 0x9342ba85dd0b1a)) (q (w 0x7b402f887f0bf2 0x36ec3ba8b49108a 0x152c12e878b10ea 0x21c4424886d10de) (w 0xe0c1c380090b0e 0x55c6038389108a 0x23c0e1811b0352 0x744bb40238016)))) (q (q (q (w 0xebc3b183030992 0x8c08d887318b2 0x70c0d4813702ae 0x2c08d808f180e) (w 0x9e2ff89fa8047 0x8e1c1802310b5 0xbe1fa89391bad 0xe5403584190311)) (q (w 0x2d3c1ab86310792 0x21bc12e88748063 0x216c0178b8f10da 0x24a461d858301ca) (w 0x70c0128007108a 0x45c02d809702a6 0xd635d886c8067 0xee43b800910e2))) (q (q (w 0x12608b805b012e 0x10642ee86b50445 0x62412683950a1e 0xa3405b82af02fa) (w 0xbc02480310532 0xe1c004849701ca 0x54c0e18025108a 0x45c02d809700de)) (q (w 0xe0c1c480230066 0x2ba417a8186805f 0xc6071803100d6 0x2d3c51486091939) (w 0x3cc07a80f71c2e 0x2dc2c986308093 0x12e40c5818905be 0x3c405c8031096e))))) (q (q (q (q (w 0xe0c1c381c30092 0xec08b815300b6 0xe241c18033005e 0x8c08b805b012e) (w 0xbe12880368047 0xbc0e18a1b0409 0x18404480050386 0x1601184670222)) (q (w 0xbda011cc5d0991 0x1a3432f402f893a 0xce0fa89828063 0x237201bc0811815) (w 0x1f12024c7750db6 0x174a026c0110026 0x2112027c043008a 0x34c43840538dbe))) (q (q (w 0x16e2bf80a680ab 0x17643b81f11451 0x316a030c76f1029 0x19e2d08683119a) (w 0x1a6428865f10ad 0x2063358377195d 0xa2044c2ad06ad 0x250c422408b81fe)) (q (w 0x774159408f870a 0x308c6578ae50ce6 0x782048c5f9154a 0xf4c1b9409393a2) (w 0x1b4c10b885312a2 0x8ac469409798b2 0x28e40688488143 0x29e254800315f1)))) (q (q (q (w 0x2c64c18a8916f9 0x2b8c35283491389 0x49440a40b795de 0xb2c6ce87128173) (w 0x3065258a608177 0x19a063c2ab0f11 0x19e6278b8903c6 0x295a065cd710d89)) (q (w 0xfbc55b40cf80de 0x1172068c9130f96 0x135443840d38752 0x21242dd8033100e) (w 0x21b40a8808f11d6 0x39642d83c710de 0x21ba067c0cf086d 0x24072885b0162))) (q (q (w 0x28742a081c08163 0x110428e822481cb 0x1bcc25a8c2681db 0x224c6118bc3072a) (w 0x3d636386fc81e3 0x2baa07bc44d0ee9 0xc6461a8b9d1366 0x15fc014801d0f92)) (q (w 0x10fc18740fb8162 0x24cc26c81bd00de 0xfac16983a901a2 0x2fb44a68ace81a3) (w 0x436548808c8217 0x142a087c43f0fd1 0x21b44a18137187e 0x17741438afa8223)))))) (q (q (q (q (q (w 0x207208ac5f9129a 0x45443e872b088e 0x45642d88490586 0x230a08bc5f91455) (w 0x194c393822b1ad6 0x1414249811710fa 0xb0c43d80b1022a 0x376c02a885b1092)) (q (w 0x2c40c98111108a 0x302c1cf411190e2 0x27640618115802e 0x1b9c62c87710e9e) (w 0x45e43689430e7a 0x45c6ed893d00a9 0x64c08883cf07ca 0x21ec42d80b10b0e))) (q (q (w 0x4460588a0d10e2 0x21dc08bc6bb10e1 0x21c2088c86d0222 0x346058811101a2) (w 0x6f421f8137019d 0xfac1d4893309b2 0x64c0688055019f 0x346058811110e2)) (q (w 0xef45e286010015 0x3442bf80bf0d12 0x2c408883eb00a2 0x30c1da811481a3) (w 0x1d3c28583cf0852 0x4ec62c81370a5a 0x64c63c873d1286 0x216c06880b10b0e)))) (q (q (q (w 0x15145d1411190da 0x143c296852b121a 0x1fca08ac55f09da 0x2a08dc807126a) (w 0x14241f8815b0b3e 0x121c40e85751422 0x194c3d78e230c7a 0x1b5408a87d710fa)) (q (w 0x152c0a887d31322 0x21ec05880d10dce 0x376c42d88490586 0x3ec088c111108a) (w 0x2c4088857f01d2 0x34600480d101a6 0x224c50f8aef1331 0x5463840fb8b0a))) (q (q (w 0x50c47d89a7041a 0x23c63c873d028e 0x161c0c983051bb6 0x560a8894910da) (w 0x253440e8c7510f9 0x44642d8aef1682 0x19fc62d821100c5 0x1e945fa86fb1aaa)) (q (w 0x18e161865312fa 0x1614058811101f5 0x54424806310fa 0x1f1c3e9854b0d9e) (w 0x21d443686e70ee2 0x161c068885b10f6 0x44635d887680c7 0x24436887100c6))))) (q (q (q (q (w 0x14408c800a80c7 0x4762c281199792 0x10fc4f741238162 0x19c5988775127a) (w 0x3442c280b1024b 0x21c443d885b00c6 0x2cac59841299092 0x21ec028806714b2)) (q (w 0x19e539800b1092 0x2c4031811d0251 0xff2031c00901a2 0x253404289f91c3a) (w 0x12741c28b1b108a 0x127455b8a30823b 0x4dc04f412980a2 0x1ad437a850f0257))) (q (q (w 0x4be24e8a3101fe 0x4c654185ad0015 0x278c07f853f130d 0x2c44098850f1682) (w 0x30144224131893a 0x143c0cd4141870a 0x5564a68a1e82a7 0x173c0acc5750c91)) (q (w 0x8c44be85ed0ca2 0x15142e2881c82bb 0x2c4031811d0262 0x21d442d823510e2) (w 0x64c63c886d01a2 0x2d24017411d9bb6 0x21c40588063023a 0x376c0c98c7910da)))) (q (q (q (w 0x2c403181290012 0x30b44b68154805f 0x1bd208ec38b055a 0x1b2201bc4f5006e) (w 0x4c601b8109020e 0x2fd443e811d0221 0x15d43f981d70262 0x216c074849d01ee)) (q (w 0x2aac4eb884910ea 0x1b9c3b8886d0326 0x34405880630012 0x21c4097802f10e2) (w 0xbe00480b100c6 0x34442d801510e9 0x18e2958bbe802b 0x48a00ac0090029))) (q (q (w 0x54094801501a2 0xa2c0be40158162 0x299a088cc63072a 0x20743af811d903e) (w 0xb0c07d887d1c46 0x216c01780b1022a 0x1b9c3e9884910f6 0x5406881510daa)) (q (w 0x1814063809281f7 0x32544fc81110f0e 0x74c3f940938a56 0x4e44358a9f100e) (w 0x207c46d87f2818f 0x31c40e875f03a2 0x2cdc4648527165e 0x64c07d838b0126))))))) (q (q (q (q (q (q (w 0x21b442d802f0162 0x5462c86d31092 0x474424409381a2 0x31c0e7881c81f7) (w 0x10045cb82a2818f 0x110c38685230c3e 0xc946aa86ef0eda 0xd8c1b384a909f6)) (q (w 0x179458e8e230f5e 0x18c43e85390756 0x13b416180fb018e 0x216c017855f0162) (w 0x2124436887510f6 0x1b4c37387d30f5a 0x152c4c88c590e9e 0x5406881510daa))) (q (q (w 0x46a031c09310ee 0x44609c886b0eba 0x1572072c1d101c9 0x207407287f30256) (w 0x212442d852b0222 0x1e142bd889c81cb 0x3ec37a80370686 0x21f426a8849103e)) (q (w 0x24c43b806301ca 0x21d44368c590da6 0x344058858710b6 0x26ea01bc015005e) (w 0x384c01780b11126 0x18e06880370b0a 0x24e39186d711c5 0x21f43d280671089)))) (q (q (q (w 0x1442c282c300c6 0x21d442d80b1006e 0x24c00a884901a2 0x2401780b1006e) (w 0xae328802a802b 0x174c2e6856b0919 0x10244c18b7d001e 0x2112017c5cd14f6)) (q (w 0x121c38140379ae6 0x160c1c2868880c7 0x24e09b8ce480cf 0x173a058c6530fb9) (w 0x33ea072c2310bda 0x2c9c2be40fb815e 0x46e0e8860e8223 0x4761ff85e70c35))) (q (q (w 0x48e4de82871845 0x3c440e82ab1c0d 0x234c09b83c70272 0x3314115812306be) (w 0x216c2c18b61137a 0x32f46ed4123802a 0x4a412f87a88253 0x216c59886b5162a)) (q (w 0x1e2c1078aab13ae 0xbb400a88730a96 0x1bd4065871e8253 0x305c023834104ae) (w 0x152c3c5820f0b9a 0x1024443412b85da 0x4ac12f87a907fe 0x216c17681290242))))) (q (q (q (q (w 0x83c55589d710f6 0x54439854b0f16 0x4dc59c83c68243 0x142c1e34129862a) (w 0xe1418d4155826e 0x1ad4287815502c3 0x32f42e68845079e 0x1b3455589d710b6)) (q (w 0x4a4168416390ea 0x1bfa094c85b04b2 0x4a43d48655057a 0x58c35a850f162a) (w 0x1b3443a820f0242 0x21cc43d885b0246 0x152c3c5861510fa 0x2aac4eb81510daa))) (q (q (w 0xaac0f04121802a 0xf1c0d780f102cf 0x4441af88d3026e 0x2d844de8cc50456) (w 0x3c642d80150b06 0x1bd40ec8103077d 0x4ac023834104ae 0x1e2c10785cd182e)) (q (w 0x1a9a088c2ed0a96 0x100c53d812b921a 0x178c12f87a90812 0x21f41af82ed0222) (w 0x2aac4eb8c590ec6 0x5b62a5878b041e 0x5be1e3852b02a9 0x208c06b82bd14a9)))) (q (q (q (w 0x18c41041738dea 0x5d609b83c702de 0x21d4107816d02e6 0x48443880f10d9a) (w 0x185443e887310b6 0x275c2a589910f16 0x1a0a078c0151556 0x36436381d90b56)) (q (w 0x1bfc320800f0caa 0x95c19e86f5033a 0x173460b80470682 0x1b9c3e3887310b6) (w 0x152c4c88c590da6 0x21d43668aab13ae 0x207429b8a2a808f 0x4dc1e38139158a))) (q (q (w 0x330c35a412190b6 0x21f41af80470bc6 0x4e429b881c808f 0x216c1688129078e) (w 0x14942538a2a8253 0x21f442d814b0272 0xb1c246416d8a1e 0x234c411819d001e)) (q (w 0x1e9c39d816d0dea 0x4a435a8b150bee 0x216c02381630bc6 0x3164369861510f6) (w 0x2aac4eb81510daa 0x21d400a86cd01e2 0x21b2023c87d0246 0x194445589bf1ade)))))) (q (q (q (q (q (w 0xcf40ce86ff00de 0x173460b83cf0682 0x275c62c86d310e6 0xd7c43a86cd1556) (w 0x4a6095887c81e3 0xf3c2e588ab17bd 0x1bc09484ed005e 0x3c42f18121033a)) (q (w 0x1b4c30a885b06be 0x2aac4eb8c590ec6 0x48c43a80150d9a 0xbe023887110fa) (w 0x152c4c8817510b5 0xc6a078caab13ae 0x21c401780f10282 0x48c3668875008e))) (q (q (w 0xbe43e801510b6 0x26ac0378b7d10dd 0xe5c08780478876 0x152c3c5887b12de) (w 0x1a22078c86d10e2 0x4dc1e38ce50132 0x29ec28887348133 0xa8c1e7886f0e1a)) (q (w 0x1bc13d84391992 0x25cc1068099033a 0x116c02387f3072e 0x186c12d843f08a2) (w 0x168c42d80af1486 0xf1c31c86ae815f 0xf3c1f5822b10de 0x1d8c42d85d90bb6)))) (q (q (q (w 0x9e46ed412198b2 0x264469819d0636 0x186c057845b0fe6 0x3c409085e31486) (w 0x160c43886bb10da 0x21ec43b85a310b6 0x1b4c37387ad10e6 0x152c3c58c590ec6)) (q (w 0x4ea04cc015005e 0x108c14987f303a2 0xe5c023886d089e 0xbc43b887d10b6) (w 0x2122057c43f0132 0x1fcc49a8385103e 0x67413d80b5108a 0x3c662c86d30dea))) (q (q (w 0xfac5538b7710d9 0xf1c09c816f103a 0x10fc057897301e2 0x168c42d8a430c36) (w 0x1eb4439887b10ee 0xbc2a5878b0dce 0x2be43e8099002a 0x14ac35084b51455)) (q (w 0x3c609b83c71042 0x1042018abf07b5 0x13dc53d83b30912 0x4a4353850f126e) (w 0x157c62c876310fa 0x23b446941238bc6 0x674007812306be 0x2bc2f180f10dea))))) (q (q (q (q (w 0x216c2c185c90132 0x5462c86d310fa 0x1bdc03181548133 0xf1c09c881d0a6e) (w 0x152c4c8885b026e 0x2fea031caab13ae 0x211437f82970ca2 0x216c1158235067a)) (q (w 0xc52057c35f10ea 0x2112078c06f1782 0x3c411a80af02c2 0x25bc1cb885b006a) (w 0x21dc2d1858d03c6 0x1bc2a5878b10e6 0x1b3443a8063033a 0x2be62c86d310fa))) (q (q (w 0x32f460b8299006d 0x207c04b40379486 0x211449a84a9070a 0x34bc4a38399196a) (w 0x4743b1886d18f2 0x1eb40c98aab13ae 0x168c2c680190dce 0x6742a5878b10e6)) (q (w 0x18c37a8c590da6 0x6643786cd10ea 0xe5c00c8cab13fd 0x67403786f501fe) (w 0x1b3462c86d300c6 0x83c33f401990ea 0x1a841af865102e6 0x64276852b0252)))) (q (q (q (w 0x2bc43880370bc6 0x78c031819d00de 0x1b3443a896f0b1a 0x1b4c3c589d70132) (w 0x2aac2d187ad0f8e 0x21dc3738c590a96 0x21ec42d887d005e 0x1f5200cc01510e6)) (q (w 0x121c19f85090a1e 0x264432987e10c7a 0x2ae2017c1370a96 0x1ac434b850f067e) (w 0x212201bc1370ca6 0x1b24098800d12d2 0x178c090886d17ea 0x51c0a1802f006e))) (q (q (w 0x6443d885b0b06 0x264437387d30ee2 0x2fd2017c0150a96 0x2124033886d013a) (w 0x1f8431e80d90586 0x1b9c3b8865310b6 0x19e007854b1322 0x146c1b387e70cf9)) (q (w 0x1ac434b89010a3a 0x1f4c3e3865310b6 0xb1c36440978dce 0x21b43578bf500f6) (w 0x178c2ed81210456 0x6740078067012e 0x1dbc437802f0dea 0x64439885b0b06))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c373877110f6 0x34f2017c01518b2 0x21b403a8429087e 0x178c3f983cf07d6) (w 0x207401b8da30a16 0x4dc1e38139022a 0x1b9c3e9887b10b6 0x152c4c88c590e9e)) (q (w 0x223421c4037802a 0x2f84697846900cf 0x64c4378637103a 0x1d8c37387d310b6) (w 0x67403781510daa 0x311a04ccc590da6 0xab46d1862f0a8a 0x2a7c42287f308f6))) (q (q (w 0x1a340c9886d18f2 0x11a4664409d833a 0x1bc04c8115013a 0xbc4388037033a) (w 0x1f4c43d80190ca6 0x156462c86d30dce 0x21ec00c865310e6 0x146c3f3402f802a)) (q (w 0x25c2f5819b0cfa 0x25f43e3877110e6 0xaf437387d30ca6 0x12a43b4403790b6) (w 0x52c09c833f0faa 0xe146958844812f 0xda440e8be10fe6 0x26643a885b10de)))) (q (q (q (w 0x6740c98c791bb5 0x1d8c34680991706 0x1bc43881510daa 0x25ac01b8097033a) (w 0x1e2c3e3807d10ea 0x1b343f088730a96 0x1f4c329802f0dfe 0x216c43d80190dce)) (q (w 0xde00a8c590da6 0x14e468485e50221 0x1b3443a803710ee 0x2aac3e389d7005e) (w 0x54439885b0dce 0x21ec00c86530d1a 0xbe36486e48033 0x27a01bc9a90875))) (q (q (w 0x2f0c54640978a6e 0x190c6e9409992a6 0x2762fc89c10d4e 0x2be47389630729) (w 0x276a078c1691169 0x4462c08a2d1352 0xf0438b411581e2 0x19a08ec5f9121e)) (q (w 0x2c9c38b40678aa6 0x47c00541218bf2 0x47e5af8051093a 0x22442241238b02) (w 0x4a60df81208113 0x4844a6810b18fd 0x42e07f849d13c6 0x1b22095c43f159d))))) (q (q (q (q (w 0x3605e8bf5001a 0x11a455087bf1155 0x4ee1c280e8817b 0x21b44a1803301dd) (w 0x216c43783c7022a 0x21f4019c0150032 0x34bc63c808881df 0x2df43c3811d008e)) (q (w 0x17e407788711402 0x216c00c819310fa 0x1cca023c86f002a 0x22628a855718ce) (w 0x212453580c7103d 0x2114369838503e2 0x250c4c18c5908f6 0x216c0c9886d1a5e))) (q (q (w 0x23fc30a83c710de 0x11e0238db910e2 0x21cc43d80190cbd 0x21c400a804710ee) (w 0x11e43788710ede 0x31e442283850145 0x21bc4c18b7d0326 0x11c033804710b6)) (q (w 0x260c5be80ff00de 0x11e437885b0032 0xcc033c65f10ed 0x21ec00c8dbb0d1a) (w 0x29a019c01510e6 0x251c65a807b01b2 0x3c43a83c710da 0x216c437898316fa)))) (q (q (q (w 0x2f2051cc590ec6 0xd7c52a40a78222 0xbbc19481010d4a 0x1f7435b88070ca2) (w 0x21d4268893709aa 0x2f843f940c790b6 0x1ec440e8a43016a 0x31c43e83690bca)) (q (w 0x28c05388770b46 0x1d8c36a803310e2 0x54403787ad0fa6 0x260c5be86e718b2) (w 0x21bc1e3804710ea 0x21cc43d885b0032 0x11240b34033802a 0x26437b8537013a))) (q (q (w 0x4c442440478102 0x3643e8bf5001a 0x51c0a1881d008e 0x1dc442d81370272) (w 0x2fd443e40478dce 0xe14424810b0262 0x250c0ce884500f6 0x1dc436980470dea)) (q (w 0x21ec42d86e718b2 0x21c40198019002a 0xd443b404790da 0x11e43880470103) (w 0x8643a280eb0015 0x26605f8ce500a2 0x26a4473848511c5 0x64c1f58cc90132)))))) (q (q (q (q (q (w 0x640238099817e 0x6459440478066 0x32023c0470066 0x51c0a1881d012e) (w 0x1dc442d81370272 0x4ec422400d8dce 0xcc43d800d1286 0x5402385810032)) (q (w 0x25e08f80e8801b 0x64019800d10da 0x3602380150b02 0x4e4284852d1039) (w 0x1274074808f026e 0x21c404b886d10b6 0xcc0238581001a 0x1a6a006c0150032))) (q (q (w 0x3200cc1bb18aa 0x17ec5a8400d8012 0x2fa43368b4e8067 0xaca023c5f9121e) (w 0x29e451489790516 0xab45ac8d20811f 0x29e451483a103c2 0x65204bc2090b6a)) (q (w 0x21e42bf809d87f2 0x5f45f989fc8147 0x28a46fb808f043e 0x23e2da8acb14f2) (w 0x51c60582951a81 0x2d61cd80c2814f 0x2d42019c0330c5d 0x2d3c0194027804e)))) (q (q (q (w 0x135c3de4033855a 0x31e1f28b508187 0xff2075c0c30a16 0x2bd41cb894d0982) (w 0x2b2428540ef8b2e 0x31e0638c148203 0x2145bc8d8505ed 0x12741c2884516a2)) (q (w 0x21fc1318c228217 0x25a08acdd3137a 0x11e2da80470b0a 0x121c26b8a8516a1) (w 0x25e2ba85850c82 0x2de447183471be9 0x16d45a8897b0716 0x15fc26b8a4d093a))) (q (q (w 0x184405411d81d2 0x782030c4db1012 0x30843ba411f83f2 0x133429d413b89ea) (w 0x130c61a864e8283 0x58636387308297 0x2dec4ab84a105b9 0x18f4255848e82c7)) (q (w 0x12f435a41678c82 0xbc4362806103d2 0x95c11c863d1ae2 0x23dc1618a650aee) (w 0x4142a589910f16 0xcc40b340618dea 0xbc4397875506d6 0x8e431e8d710006))))) (q (q (q (q (w 0xb0c532857704ae 0x31642a5899111ee 0xe37a8109020e 0x5b626788bb015d) (w 0x35c17480bb0339 0x2d0c60286f50da6 0x5a45a840bb98b2 0x5ce1db839c82df)) (q (w 0x42408384350739 0xb1415d89a282eb 0x1b3c27a831300fe 0xb9c16641778a96) (w 0x7b403f83130622 0x1b1c2174179807a 0x2dcc467804304aa 0x60608381090332))) (q (q (w 0x1ec0ce80450f69 0x4b40bc817e808b 0x1b6203dc8eb0e3a 0x21e00780870d82) (w 0x2e5421f88b71ab5 0x26ba096c9b51356 0x19444814179857e 0x13bc278863f0ba2)) (q (w 0x5fe55589d70a1e 0x2cc13041858d6a 0x2ce64488fb06ce 0x27bc1ef841311c5) (w 0x3064279834a830f 0x6260a886d5057a 0x20fa04ac22b0129 0x64641a88390d76)))) (q (q (q (w 0x9601287ab0015 0x15e43c28d5509f5 0x194c3b5863d06ce 0x152c4c882c30b0e) (w 0x5e60bc8cbc832b 0xd9409e801f134d 0x22cc61e89ed06c2 0x7e0a889490586)) (q (w 0x16043268153143d 0x277a09ec0e9093a 0x178c1e789c3078a 0x15d42c08cbd0ba6) (w 0x275c11a80e9093a 0x135c0a041539556 0x179428f8b3e8333 0x143c0958984833f))) (q (q (w 0x316448e819b0eea 0x305c14c89948257 0x69e11a8a171bfa 0x194c62d832b0cfd) (w 0x341459a41a98586 0x6b613b88b88357 0xe2a0d7c2770565 0x9dc55a41b384ee)) (q (w 0x6e613b8b52836b 0x31420ddc2771885 0x9dc46841bd84ee 0x70613b8b60837f) (w 0x4520e1c2770d11 0x9dc308411584ee 0x73e65f8844838f 0x93a0e8c59f1089))))))) (q (q (q (q (q (q (w 0x2ebc42241d384ee 0x76e495884483af 0x13e2054c2770151 0x9dc24c41dd84ee) (w 0x79e539884483bf 0x21120f8c2770d39 0x9dc54b405d80ba 0x7e6490884483e7)) (q (w 0x2112048c2770121 0xa4446f40338066 0xd9c1a241fb8386 0x264419184df045a) (w 0x152c27d871d0daa 0x5720fec2c302a2 0x32d202cc36700b2 0x1dc6a6415d88ea))) (q (q (w 0x344194077889e 0x160c0e18ad083ff 0x7b41cb89728403 0x116c3f98ad1147a) (w 0x176c2f1861b087e 0x21c18942038b46 0x2b440f689b916e6 0x8ac532814f029a)) (q (w 0x1eb438e878b0406 0xb0c37381510a96 0x21cc438887710de 0x160c0ff800d10b6) (w 0x21ec0ff82010842 0x704568403b8076 0xee0ff85830076 0xc2043cad103fd)))) (q (q (q (w 0x21ec43888770012 0x243a018c03b10e6 0x1e2c2c685a1021e 0xee43981ed0a96) (w 0x28d40948b4f0241 0xec438410f8bf2 0x21c08a857510f6 0x21ba018c0090062)) (q (w 0xe5c0968a3d124e 0x7b44dc858f0fe6 0x168c4c0878d15a2 0x21c443b887d1116) (w 0xee01881ff10e6 0xec094c08110e1 0xb8a01dc87b0012 0x6a46dd812b02ae))) (q (q (w 0x1c7437387c710e2 0x21f42a5899102a2 0x5a449e412b90b6 0x7fc182812b1662) (w 0xee01888730076 0x163c5b985ab1aa5 0xae4364839b001e 0x1c74186831101ae)) (q (w 0x7b42a5878b02a2 0xb04364412b9806 0xd9c5b983450106 0x300c0958d55045a) (w 0x1dc436a8bf5010e 0xec43686e702a2 0x216c439887110fa 0xc643d80090062))))) (q (q (q (q (w 0xc3201dc1c50355 0x1f1c6848c5b026a 0x15d40a8871d0dce 0x1e2c2d181ed0b1a) (w 0x1c0443640838a96 0x20c598892d126a 0x21cc43b81ed0b46 0x315c5b6412b860a)) (q (w 0x160c4398a0103da 0x4ac2fc81150aea 0xc42a5878b10b6 0x62096c08703fe) (w 0x21bc2df85190142 0x31643b186e70fa6 0x31ec0414019903a 0xc4182885b10e6))) (q (q (w 0x2ca400c4083810e 0x1f1c0d4803b0a8a 0x26440a8871d0dce 0x21f4439885b0a96) (w 0x65c2a280188143 0x21f40508b310ebe 0x7fc018830510b6 0x66096808310ee)) (q (w 0x21ea018c12b10b5 0x28ec5a840198032 0x201a050c5830107 0x21bc5c2812b89b6) (w 0x216c0508099025b 0x21dc43880350032 0x6204cc0091066 0x293400d40a18142)))) (q (q (q (w 0x2b4404c414d804e 0x1dd421f8a3c829f 0x21c44d7839702e2 0x1e2c373877110e6) (w 0x2841a985750a96 0x640a783050132 0x35c07a40998252 0xfc00782570476)) (q (w 0x23c462d830d0622 0x262007c1ed119e 0x26600c84d30012 0x344c050c1050255) (w 0x1bc049886e829f 0x28427a89830dea 0xf72049c8330032 0x114649851b0262))) (q (q (w 0x21b45a480ed0906 0x21dc43e88330126 0x2642e4887310e2 0x54447586e70ee2) (w 0x24e42d8c590e9e 0xfac0fb8ac90119 0x55e568809281db 0x160c04c81c31b75)) (q (w 0x240ab88710102 0x364a040c01909a6 0x2ca20abc1c517ee 0x260a0b4c0930102) (w 0x216c049886f101a 0x24e568883302d2 0x21cc05f8d4f135d 0x1e2c04081c30aea)))))) (q (q (q (q (q (w 0x21b2040c0930a96 0x20409440939296 0x20604c88711b76 0x2404084d30031) (w 0x26600c816f0103 0x133407b80330fe5 0x20404c887110da 0x36ea019c0090032)) (q (w 0x644388b511616 0xcc0408583022a 0x18a45a840818012 0x15d44d783970992) (w 0x152c3c580e9093a 0x1fca07bc3050366 0x113440e8169800a 0x3dc4378c930ea2))) (q (q (w 0x21c4436814d10fa 0x6cc04c885b10e6 0xc1401980190102 0x2061fc8b508067) (w 0x6426980090065 0xce56888328033 0x5c204cc01901a2 0x17bc35a40f7800a)) (q (w 0x7ec5a487e8829b 0x316c0f1817d129a 0x26440a8871d0586 0x207463a887d0a96) (w 0x1b9c3b880f7029a 0x17720b7c01910e2 0x17fc4a983e5012a 0x5340b78b31127a)))) (q (q (q (w 0x3dc40e8c7510fa 0x21ec43886e70ee2 0x34404c8833060a 0x307204ac85b0032) (w 0x28cc012416f8ada 0x65431e886f0aea 0x34140b7887d0ca6 0x264443d82c30b92)) (q (w 0x344419885b0a96 0x2972012c0950032 0xe3c4dd416f8996 0x2aec437416f82de) (w 0x3843d786b30a1e 0xb0c0b7887d00da 0x152c4c8887b012a 0x9440e885b10ee))) (q (q (w 0x16fc18d40258012 0x32bc571894d06be 0x18f43288b271382 0x264442d81150aea) (w 0x194c0fe406d8a96 0x1724182806d10fa 0x216c16180190b0e 0x9643d80250132)) (q (w 0x74014824303bd 0x20cc04c806d8afe 0x94182801901a2 0x1aec041886c804b) (w 0x101c04b4095804a 0x4b442d82c3004a 0x216c4198877012a 0x2d440124095804a))))) (q (q (q (q (w 0x2660378198812f 0x2fa204ac09510e1 0x7e448781e10cde 0x2542da805f0bf2) (w 0x6401283050366 0x1a9c51981f2812b 0x25c2ff853307ca 0x17ba068c09515a2)) (q (w 0x1dc435a8171000a 0x21c404a80d10dce 0x16d40c1890e812b 0x2400c8025012a) (w 0x2a04ac02509a6 0x30544d981b903a2 0x2c2c1f281011592 0x34604a8019012e))) (q (q (w 0x190409b84870a19 0x152c4c882c314ca 0x216c2ba822b0bae 0x25c1f280d10bba) (w 0x1904161885a81c3 0x2de4243854b1322 0x25c068857501c2 0x3466dd8870812f)) (q (w 0x25604b8009012a 0x4c204bcdb910e1 0x1d3c0a888eb008a 0x134c04a404598b2) (w 0x15c3f94095804a 0x21bc2ab808908b6 0x226438887d10ee 0x79c0eb814b0051)))) (q (q (q (w 0x25418281f10afe 0x3a443740298032 0x21f45a4855701c3 0x22c014885b10e2) (w 0xc140128b1f1066 0xa600c80950afe 0x254014806d15a2 0x9426983050032)) (q (w 0x21e404e40298012 0x9404a857f0052 0xe4429740198032 0xa60ed8b50804b) (w 0x2d441c783df1385 0xf3c0ad850c80db 0x1b343958a27103a 0x21c443e803310ea))) (q (q (w 0x2c4c036800b10ee 0x275c014885b0586 0x1440ff80191556 0x1b3403180028053) (w 0x64439887110ea 0x216c0c880038d1a 0x11407d848280db 0x21b441988750bca)) (q (w 0x21cc438887d10ee 0x1b437387ad0ee2 0xa600c802910b6 0x11642d80031065) (w 0x21c41e3806110e9 0xa400c830510e6 0x24419804510b6 0x134c006402995a2)))))))) (q (q (q (q (w 0x18656880459066 0x11c414940298052 0x185c65e406d8396 0x21d43668c37142e) (w 0x216c182887310ee 0x152c3c581511292 0xa400c8aab13ae 0xa400a80328053)) (q (w 0x50402b8170802b 0x1b9c3b88b5500af 0x1b9c3b888710126 0x161400a84d310ee) (w 0x5600480190052 0x2072045c3050366 0x384c436801f01ee 0xa42c2887b1b1a))) (q (q (w 0x54438e86e70ee2 0xb0c00c88750116 0x2b4a04ac01510b6 0x21ba04ec94d1276) (w 0x16145aa809d030a 0x254049813710ea 0x1b9c3b8802910e2 0xd7c61e823510ee)) (q (w 0xb0c00c88751166 0x3072049c01510b6 0x21b400f881d19be 0x161443d8e131b1a) (w 0x22cc1af81510e3a 0x16fa04ac2c310ea 0x4dc5aa8157013a 0x14ac01589be813b)))) (q (q (w 0x1dc08d87f28057 0x21b4015886f0b7e 0xd7c0498095013a 0x21d411a8c3d1166) (w 0x1d3c014858510ee 0x22c00c801518b2 0xeea014c85b0586 0x1443b87f308b6)) (q (w 0x22c37387ad10e2 0xb0c0a886d513ce 0x216c43a802910fa 0x21ba015c0150032) (w 0x143c27884870a0e 0xf3c09b8b1d0f5e 0xef 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,5132019149848652497346158341128223),(2,123155973906577),(4,33),(6,16644522015),(7,51513710409124042249651836107134205999),(10,1080966172868272174),(12,15772106807),(13,121510666289266),(14,129208119517298),(15,284758550716163460821070184477),(16,136903090692231),(17,113812742258830),(18,76473745650166570784825548),(19,1139547610694778994),(20,9335133467469901389856),(21,8855446063959415119904),(22,465521978768795551508016021619),(23,29319808788878136581373958),(24,42041865998560410488331000448094232623),(25,376862),(26,113257281757216),(27,1085484072321990798),(28,5755866086190589894703),(29,132506251944093),(34,15101018270),(35,9335174030110902853747),(36,8892123343589384585248),(37,1121513419297931378),(38,517972787932028935),(39,58830448975883),(40,14698537099),(41,1121523314097201198),(42,74962071794728035014606963),(43,7140024747169024690166265918373920),(44,940943842255763620476385353773),(45,76473450479741743960539250),(46,9187518994580220280878),(47,139104395567159),(48,15101018158),(49,76471420797393502849982491),(50,936862535705043083),(51,72540124514406264438792224),(52,5030607089134385638533765771214880),(54,139103321710737),(59,63145834600858439151636209643603509275),(61,8782565639842110285384908540207126),(62,1693419988130259017),(64,1121528814138835124),(65,1139547610694828239),(67,16644522030),(68,41875550200192758091608814368653041686),(69,1080966175754444855),(70,1058466873409659014),(71,76473745654668520405991538),(72,5132063720829809807805934358913071),(75,123159933067296),(76,136904701501455),(77,8671005656367842320498),(79,120960977158258),(80,136892888899607),(81,1121528814138876018),(82,136905372606671),(83,1012721393246394804471865761817),(84,75264524664630714949877807),(85,132503030603822),(86,954876934013198478),(87,954876934147416206),(88,563016481593237607),(89,1432403508107330042181900375915180327583513747116402656373032150712337),(90,100949106322925775902466055),(91,626472622171589625407146795123),(92,76171219024824891184480280),(93,282282669899700414925699801114),(94,623996742093032377857737351310),(95,129207314276466),(96,8634071641874446803142),(97,136905372786909),(98,1035941174261735538),(99,1121525514597261459),(101,16624648679265192862998538),(103,581901642010817707564226314271),(104,138553499271200),(105,129208120254671),(110,28110587807869520008265734),(112,1017915782581862490),(113,116562327077014),(114,13356005718149585920045),(115,886401642377635721902182293551),(116,1017933924792713330),(117,9187564045425673199770),(118,9298240006267967594703),(119,42041886261163275779932306602937540622),(120,1139543212648161466),(122,164378196393990),(123,12987588814958067163168),(126,111229440473698957228081255),(133,41377110001514480187194548656328146975),(134,8671010166567828275334),(135,5132063720829809803322130102337650),(136,626472622171603138407065837682),(138,9335137998015013797935),(139,123152886259744),(140,1040455773435060407),(142,41377110001515992673049020350783012978),(143,1040430481513177223),(144,9335169526511544615120),(145,8634112174820781645938),(146,2765606863079965457879929202870990242339807264),(147,8634112174819372351602),(148,131956429406240),(149,2039832),(151,69823546688956921161187359),(154,124252666609715),(157,7637843812570435411990),(158,58490778440663556648361966088410112032),(162,1008893188150878287),(166,119857237205024),(167,93700938016628864895606815),(168,432),(169,42041724006834578470345452400509673519),(170,990902981178417179),(171,1121520016166215837),(172,134152364900451),(174,264948488252807814700314394650),(175,127558852468871),(176,174273801043974),(177,76473745587089785239273586),(178,1040451921117364338),(179,111838108831314865574789138),(180,123155973906448),(181,128655343083563),(182,1058459722154385550),(184,1585399025263312928),(185,1468231208118312966),(186,23576710133417695275835402),(187,19109822793423367188100046196108943382),(188,4036922185888840249218562394648995687376961574),(191,5131915129939209256279175743225883),(192,262474420308425731350280232983),(195,1040451924339040370),(196,284758551158957378383563317290),(199,1121526615115620535),(204,136904701501582),(205,193520556802080),(206,1288047087694594062),(207,114852565058373787259985949),(208,309514329630138465305336471566),(211,7261850426733050246319304941690927),(214,6309498121124226056239),(215,797231703320035375),(216,53332421107741),(217,102266796490799),(218,626470506182420868841535045679),(219,139102516559986),(221,8523413684433464639535),(222,8523413689381266964527),(223,927828387811295254),(225,8670987648569691291695),(227,623997044324487282064853745711),(231,1121523315976249390),(233,8633846428353745231919),(234,856711332602670283501880361034),(236,222104838832168),(238,8523413689381267243055),(244,13208413748962376736809),(249,71335294236808805857968175),(250,29319808788890781904789527),(255,16644522142),(259,542281209981927381693565763615),(260,136905372606609),(263,1612345298024603689),(267,10551947481160811274251),(269,981898528287678579),(288,1085496717980688557),(297,9298240006267967193133),(302,8485984209099603533871),(309,4169428061659701960721),(314,307043890308155370335036063782),(324,1288114707726852110),(326,100067437764751),(356,17531416866987303042629638),(363,139104932962539),(364,100617327632498),(365,124257364500594),(373,1013430876665798801),(379,542281209391555010140188172302),(380,1292601819042373664),(382,1612416773058781282),(394,1035891143395065898),(403,76170591488721168286089246),(406,4427475311459307946008),(407,76171514199764861501964403),(409,119856365101171),(410,11437499269896189689875),(424,9335156003616356540603),(445,436892599731879950),(464,1085494517749325969),(466,9335137995815051034738),(477,111230030490288337657135151),(483,119859249930267),(486,128103306305670),(491,2914833287466285522969),(497,623994323983093671377293148192),(507,8634062628074497851506),(508,1085496717980836020),(539,127007485796494),(545,1837530776011939919),(553,1139547608681250930),(589,117112149532786),(590,14698569842),(593,120410684416114),(599,1013424278790725789),(601,1396198901371297830),(611,136905372737745),(622,136905372786864),(624,136904633532440),(634,17594266599438),(637,68727597850680),(659,123709890977992),(668,9298276037814301646908),(674,138550948626493),(677,420),(682,100949253977952506867752974),(685,127008425853042),(688,10551749296938616569873),(691,136904030511261),(693,409868250168680467),(702,76473708761182573486997692),(703,129208120270962),(705,15436898419),(706,15705333875),(727,113652309244507547402813512),(733,86441553675610017862246425),(735,119857236893723),(737,927828394320977935),(745,58830449360938),(759,119857237205085),(760,424),(762,139100906021032),(773,9335151492319476555933),(780,59489078611643519304379446552884011050),(781,1657386792527921232),(782,1657386792527921200),(783,1657386792527724592),(784,1040448076047966322),(789,4612203994514123972650),(790,10994750418568285085706),(794,9335169526511544524915),(805,134154512908402),(815,37481165033591828967596064),(817,139104933027954),(820,139104664330354),(828,1013430326440222859),(830,206716307144808),(831,1693419988130267192),(832,206716307144760),(839,4612212999513684181024),(843,1711436585663037500),(844,1022612221130992629449635618845),(845,1711436585126035516),(854,128650578813027),(858,6510313504),(861,62128917176352),(866,213308745809960),(867,222652312666118),(868,224851335921670),(869,224853617901608),(870,128658296430691),(871,3449143),(873,3514655),(874,3547451),(878,1139543211641364653),(883,413),(884,8486430115495793778730),(885,896306371543924372040243961903),(886,91277847339953085911261201),(888,51683349887643250088689678),(890,17594266632214),(895,1053968764427460658),(901,3099395317538511470598),(909,1292563332980850710),(910,3547447),(924,3318099),(927,224306009833544),(931,896306371617738378730550288463),(934,3481935),(935,3514703),(939,1062974317032202355),(943,132506251927705),(944,1585335794821455904),(946,32342344752912628957028366),(954,6510215200),(957,1058466323049701515),(963,132506252378321),(965,3449191),(966,3481959),(971,1053956124540297330),(974,3579028655864109285398),(984,563012083009781840),(988,3416435),(992,7261726632732959085979889155498082),(993,563013732679901244),(994,517972787932479526),(996,124259512238194),(1000,9150593953743256158238),(1002,563016481593065532),(1008,63779392733266),(1009,53332488618016),(1012,66526963695648),(1013,76473192207307015183794383),(1020,871585958248666644077842006032),(1026,139104395993248),(1039,83566574952471),(1076,131951059410991),(1088,8265069173412978876431),(1112,11142342353119804121105),(1113,481918149437308975),(1114,139104396075212),(1117,1058459725644046478),(1122,37783101309046414865981457),(1123,2892063),(1124,70730462468694406227099762),(1125,6368825186185023938097789209231366),(1127,463901001410535438),(1134,8121024568),(1141,3547423),(1146,2482463),(1149,11142315338119512449038),(1150,842271545871089778),(1154,1085496718316495055),(1156,1139547609016713330),(1158,121504357154906),(1159,1139543212648366288),(1160,9335106467318923386994),(1164,851248505401106459),(1165,1053968764359983142),(1166,3514721),(1174,1139534414675697817),(1178,139103321661585),(1182,1671321),(1183,3481903),(1185,355810211233259546),(1186,120407194820742),(1188,3547439),(1190,139103053766856),(1193,1139539913039519898),(1195,1139547610090455154),(1199,3416411),(1200,1067469673812541582),(1203,9335174029561348718773),(1209,13208413754460270542886),(1210,8633787858466026315806),(1214,14020088509751536082989),(1215,8634112154473641828406),(1219,10551893420373096783894),(1220,3383659),(1222,1040445877024571527),(1224,3449203),(1227,120406859235442),(1229,10671546506),(1230,113812742193233),(1231,409845160357371918),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,9298275992726473170974),(1235,11142315338119445266446),(1236,132505379938511),(1238,13872496542762679066649),(1239,13208332681418425950255),(1245,1843404),(1246,1139543212648317098),(1248,1139544862318485724),(1249,1139531116342493384),(1253,76471494611385895008600089),(1254,3481963),(1259,3416427),(1264,9335137993614417010803),(1265,14094508182),(1266,1058466323049865370),(1267,94909975052706117683920943),(1269,136904298438801),(1270,34760565182894980355907613),(1273,139104932561010),(1274,120410617782426),(1275,136905372786895),(1277,1139547610761887858),(1282,945869731268804746),(1285,1121523314701451409),(1287,1531950),(1291,91277847448039477437923375),(1293,1810641),(1294,9335133493865563725938),(1302,139103389261938),(1303,124259109585010),(1304,127007687565462),(1307,120406858940439),(1309,1139539913509298381),(1313,13577348635934797389872),(1318,139104932814962),(1319,986399381619105906),(1325,8671010155020405497970),(1327,115462614106247),(1336,127558852821203),(1338,9335169526510537777267),(1339,15168348274),(1343,1058466873409683661),(1345,990912325082046578),(1347,891425031574052344718489616454),(1354,1139544861982859464),(1357,1121528814205984976),(1361,9335151511563212128460),(1364,1139547610761625714),(1365,416),(1366,26391433527334),(1367,1139534962686836850),(1368,9335169523759611019379),(1369,1139531665762771132),(1377,626472622134709627167352127603),(1382,9298240006267967471818),(1384,1302574),(1387,1013423729169129617),(1388,1139543212648267957),(1396,132503232192657),(1398,14020088509751939129436),(1407,1139534963089514610),(1419,198465338834984),(1422,114852565094406983399596124),(1424,127008761258150),(1427,139104396075209),(1429,10268893322),(1432,136351656902713),(1435,9298244509318174744777),(1441,481917599077490714),(1444,131955220553809),(1446,1085496717980852429),(1447,132505379938449),(1448,2040012),(1453,1139547609687875765),(1454,1139539913039519931),(1455,1017933924591100018),(1457,1612416766616059942),(1464,113259361722383),(1465,463901001343385614),(1469,1139547610090717298),(1470,409860003831472142),(1472,76473745654662473360932978),(1474,3357573164031870754841),(1476,127558852821199),(1480,138546586230899),(1485,13651153627726985224245),(1487,114363102224523),(1496,114363102478351),(1499,9298244509318241714379),(1501,1058460275534569670),(1510,1139531116543623282),(1516,66528238559257),(1520,15100780689),(1521,1139543211507310793),(1522,139104932995309),(1524,139104597410001),(1530,15054128499941815476256),(1532,9335174030110165172429),(1534,76170591758938245439946782),(1536,1139543212648169641),(1538,481918149437284378),(1541,1842004685268148230),(1542,1824007878944710662),(1545,1135043460707532914),(1547,517973337956999210),(1553,1139543212648005808),(1561,8265082710607321956496),(1563,108207494967663784778072111),(1566,4243233054552609906714),(1567,14831853600),(1570,16175046832),(1572,1040445877024710791),(1575,127008761307302),(1580,428),(1581,11437499272096421175334),(1584,127008760782983),(1589,1121528813870399654),(1590,11585118260682304167978),(1596,113260301246479),(1600,1139539913509134509),(1603,1139543212648366256),(1604,4237642543515028428393852329292736487647207468),(1606,78617229123606),(1607,264946674421302465400494309390),(1615,1121528814205984944),(1619,1139547610761617589),(1621,113813212414094),(1624,1139547611097432272),(1625,139102919499930),(1628,136904970092714),(1630,13355929156955920621615),(1640,8892344068353730928655),(1644,129206643695786),(1645,7600878300365559554063),(1647,16980254908),(1650,1058466322848104590),(1661,1837537373954220104),(1665,37782510941167466200686609),(1667,9150404784419448447030),(1672,111230030490288337657126959),(1677,130304208887976),(1685,86441553675605619815735313),(1687,8043708259925788590112),(1690,1085495067438088337),(1698,109412398870107956040917039),(1701,8744693534779314937998),(1706,1842038771873669164),(1712,1751932692720738310),(1713,1121530463808970936),(1715,1139539912234213546),(1716,1085496716705767594),(1717,1085496717511073962),(1720,1751930493697449994),(1731,1612416773058781222),(1732,891425031574052344718489354278),(1734,11437526291494759424041),(1736,299598718729367594470465421318),(1740,8195009592078595304595239553302568),(1742,1823983689688825871),(1744,1085491220019667089),(1746,1085495068646301872),(1752,1010267275345448851108805279782),(1756,119855156830240),(1757,138553095626784),(1758,1121528812259319953),(1760,9335110971468507898056),(1762,8265136755452319170704),(1773,1499182),(1790,108203104088588605979025455),(1795,1139514621117661341),(1798,72846414748459278496555184),(1801,1117024664487215311),(1802,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x55c4f58d1110d9 0x1744015807710f6 0x279c11a8c3d0bca 0x1eb443b887510fa) (w 0x54436a86e70fa6 0x2aac4eb854b1322 0xb0c0458019002a 0x56004802910b6)) (q (w 0x255c0b182f512cd 0xa600a8019060a 0xae5a883930c41 0x21cc438865f10f5) (w 0x2443b80150d1a 0x594028899a80ef 0xc1407b814d027a 0x24740ff8077002a))) (q (q (w 0x1de438801918b2 0x1bb2045c40f12c1 0x2403b40938542 0x182c0298e0680ef) (w 0x2d441d4838f08a6 0x4143ce40538cc6 0x2d2426d8095900e 0xd7c34c8770813b)) (q (w 0x114c40e85ef00ae 0x2745a88053071e 0x21c4526886f078e 0x160400a866310b6) (w 0x20cc03b80190052 0x6ca029c00915a2 0x160400a83050056 0x6402980770052)))) (q (q (q (w 0x1862029c0090252 0x1ec407e85d1079e 0x21f443d85a30bca 0x5444a487ad10e6) (w 0x2aac4eb854b0f16 0x1b9c43a823510ee 0x21c42d801900a6 0x21ec02c8c8880af)) (q (w 0x21d402b858710fa 0x1eb43e989d710ee 0x5404386e71556 0x15e00c805310b6) (w 0xc1403bc0e91b71 0x1604438887d002a 0x22204ec01900a6 0x136c0c38807020a))) (q (q (w 0x4dc04a408996a2 0x2562b3809f09b6 0x21bc1e3851502b9 0x21b45a483e3012a) (w 0x27456888330112 0x21d402b885b002a 0x21c4029887d0032 0x231c2dd40898012)) (q (w 0x61c403886f0ec2 0x21ba04fcb5109b6 0x31e41f180950342 0x2740c9809f1692) (w 0x15c43e88710112 0x5442d801900a6 0x23140b483e2812b 0x20cc015886d1692))))) (q (q (q (q (w 0x216c00a809d012a 0x6443a887700ae 0x224438805310fa 0x14e030802b8012) (w 0x15e0ff84d30055 0x24d443680930fe5 0x6940454061925a 0x19442b986a11546)) (q (w 0x15c4888bd90fd6 0xac00c8015143a 0xbac01c890c8113 0x21b404987f317c2) (w 0xc403088070112 0x216c43b887510f6 0x1a3402b80530abe 0xac00c8015143a))) (q (q (w 0x2ca018c1511292 0x21a43f983bb1486 0x382030c5e5046a 0x18456b886d0dd6) (w 0x17942ba85d1079e 0x5443d887d1a8a 0x1eb42f880570056 0x275c0a889490fa6)) (q (w 0x21d411a88771556 0xc1400c80310dce 0x21d2018c05310b6 0x138c54a85e3197a) (w 0x216c01486630aea 0x2aac4eb802b002a 0xa600c80530062 0x1154038813f0e15)))) (q (q (q (w 0x148447d861d0772 0x1fcc602869b0582 0x279c40e88690776 0xac0ab8ad70a8a) (w 0x1b9c3e987ad00ae 0xf3c0a886d51292 0x179442d82350ba2 0x21dc43a802910fa)) (q (w 0x14c0188aab13ae 0x4d43e140578032 0x34444f5854513ce 0x35142ba805710da) (w 0x216c43b887510fa 0x1b9c3d680150056 0x2aac4eb81510daa 0xa400c80530062))) (q (q (w 0xa60e48804802b 0x1ad40bf812510dd 0x21ec18281a710e6 0x1e2c0a88949046a) (w 0xd7c61e85850a96 0x216c00a82c31166 0xae00c8875010e 0x207405b81a710e5)) (q (w 0x2524015886d003e 0x36342c2854b0f16 0xd7c43d81510e3a 0x216c00a82c31166) (w 0x2400c8875010e 0x974088886c803f 0x1552015c86f10ea 0xac310886d16e2)))))) (q (q (q (q (q (w 0x133c002886f0fe6 0x20cc42d830502a6 0x21d462c874f001a 0x7c00a80870032) (w 0xe4436400590e2 0x21bc01584cf0c42 0x216c00a830502a6 0x21d4043800d1066)) (q (w 0x7e438801f0032 0x251400584a30a11 0x7a018cc4900a2 0x443644005800a) (w 0x9fc39f82c1007a 0x12b44598c0511f6 0xd7c14c84050772 0x272c02487e90d6a))) (q (q (w 0x201c4d688dd0012 0xc1443880051662 0x1f1c42d823510f6 0x21c0a889490dce) (w 0x1600c801510ea 0x316c01d89ed1039 0xaa008c1510e3a 0xa4598801102a6)) (q (w 0x20cc0438005060a 0x216c00c8875001a 0x15c40da401f802a 0x1b4402855b1376) (w 0x5400c830502a6 0xa45988011003e 0x21d44198087000a 0x3400c830510b6)))) (q (q (q (w 0xc140934005802a 0x32f415b8158803f 0x1a841af85e31166 0x143c65840298d4a) (w 0x21843ba86b5087e 0x27ca015c005002a 0xf64ab816305ea 0x2a2024cb170b65)) (q (w 0xc019405397ca 0xc142c0803d0056 0x358a001c0050032 0x78c3378c5b063e) (w 0x16140e7859903c2 0x23a019c5b500be 0x21c43ba843f00ba 0x6400180330c2a))) (q (q (w 0x5401581510e3a 0x7b40bc4003800a 0x21d443986cd046a 0x152c55589d70f16) (w 0xac34680190067 0xc142c0803d0006 0xa201ec0050032 0x275c43a8871187e)) (q (w 0x14c2c286631556 0xc140158003007a 0x134c00280150032 0x1bfa001c009000a) (w 0x216c161887b1722 0x123a002c0190006 0x2e1439c86f50286 0x83c19681d9020a))))) (q (q (q (q (w 0x19640728641029e 0x1b3443e88330cae 0x1c7443a86ff10e6 0x2aac4eb878b02a2) (w 0x152c4c882c30cf6 0x64001885b15a2 0x1a4465e4005800a 0x1bfc36680331166)) (q (w 0xb0c55589d710ea 0x2400c800510b6 0xe5c5b18bb6800b 0xa64d480370872) (w 0xc14438807710f9 0x6400180050b02 0x64002801e8057 0x7e022802a800b))) (q (q (w 0xf2c066403395a2 0x36840e5886f0a4e 0x21b45b8825d08f6 0x16fc602403780de) (w 0x2f40ab80050a8a 0xa64037802b006e 0x21cc11a8a1716e6 0x5444a4801510ea)) (q (w 0xcc42d80190006 0x16ba002c009003e 0x1e543f4867d0772 0x194c6c6897d0d96) (w 0x161c00a86150586 0x1b9c3e987c7000a 0x1b5411a8c6d0e3a 0xc43e885b02a2)))) (q (q (q (w 0x143c21f8030803f 0xc35a8dbb0fd2 0x794259402b800a 0x1643658d5502ca) (w 0x2aac4eb871d0fa6 0x54436a823518da 0x36ec373877117ea 0x1400f802b10da)) (q (w 0x7e001887d10b6 0xb0c598875f13cd 0x6400183050022 0x34419885b002a) (w 0x16fc29380308023 0x11a42578545180a 0xc0028b3710b6 0xfda015c0150032))) (q (q (w 0xe542b986790346 0xc646485270f0e 0xc4437803b0071 0x2cdc008802b10da) (w 0x20cc43d801f10e2 0x1b54006800510b6 0xc00a887502a2 0x3600480870032)) (q (w 0x2a6c5db896110d9 0x1dd43f9843f089a 0xcbc25c80ab051a 0x78c62d831f1ac6) (w 0x16d4182858518d6 0x34ba008c1510e3a 0x1374568811d0156 0x21c4008830513ee))))))) (q (q (q (q (q (q (w 0xc002800d10b6 0x134c0048019002a 0x243f14011801a 0x7940f588cb0d26) (w 0x21c447d827f0082 0x327c21f84c70532 0x32f42e985e31536 0x71c11a857501ca)) (q (w 0x252436a89d70022 0x21d443e81511556 0xc00a830510b6 0xe00680050032) (w 0x366ed80059092 0x12a008c3930049 0xe1c0ff40158936 0x22ec5a84019800a))) (q (q (w 0x960d9800c803f 0x70c00c808301a1 0x7ca015c00d0b06 0x104c2ff8453173e) (w 0x9c5a88d6707c2 0x9e0158019001a 0x154420980bf0871 0x128c00a89e502b6)) (q (w 0xfac046800b05b2 0x5600c802100a2 0xbe4695801f0fe5 0x21c443e886f0136) (w 0x5400c800d1066 0xac42d8027004a 0x359c50581ac802b 0x9e5a8819907c2)))) (q (q (q (w 0x640128021001a 0xfac086402b802a 0x5400c80250042 0x2eec21f81a08063) (w 0x2d440cc83a900de 0x20cc438887d10de 0xac00a801910b6 0x5600c84d30062)) (q (w 0x52015c4d30031 0x1bc05640158012 0x22c4008819d0fe6 0x21f41e7894900c6) (w 0x18ac2e986d302a2 0x21d40b586cd18b2 0x3400a88731066 0x582008c01910ee))) (q (q (w 0x17a4163836b00fe 0x6240d88b7d07b2 0x174c60b8c051686 0x21c436683c710de) (w 0x21cc419887502d6 0x3400a885b10ee 0x342018c68d0022 0x2a008c0310022)) (q (w 0x64010805116be 0xf1c05d40318b02 0x34001885b10ea 0x4400a80250062) (w 0x23d44d340119066 0x1bc1e381e3033a 0x16140cc8119189e 0x21d442d8019001a))))) (q (q (q (q (w 0x20742878a828063 0x26243e9819f15da 0x192c43e86511a8a 0x2d7c25185751212) (w 0x84028800b05b2 0x21bc04c80008067 0x21d443880310066 0x64001885b10ee)) (q (w 0x161c0068015004a 0x128c48440118022 0x84028800b05b2 0xac00888328063) (w 0x2d345a840118012 0xae00c80110b06 0x2d4422f853317f1 0x2ec2019c0190022))) (q (q (w 0x1dd41e7819d087e 0x5ac4388315078e 0x3462c86d310ea 0xa02019c0330056) (w 0x1f04317806f0532 0x1b3460b85e3014a 0x1e2c0a8894910e6 0x216c43a82350a96)) (q (w 0x3401580190022 0x27dc01980d10066 0x42015c0110032 0x26a4060403381e2) (w 0x2dec53b84c11702 0xc45f180330b02 0xc60088019004a 0x2c0328d030fe5)))) (q (q (q (w 0x117c43e887110de 0x48c42d879716a2 0x440158031002a 0x3400c80250042) (w 0x865db8438802b 0x6400889f70029 0x2400c84d31066 0x561c380048023)) (q (w 0xe5c21d40118022 0x21c400880348033 0x323c437402590ee 0x1d4008886d078e) (w 0x20cc43687f310ea 0x134c012402b8022 0x16002838703fe 0x31e4437800110e9))) (q (q (w 0x44001885b1066 0x1600480048003 0x18ea012c4db03fd 0x21f425681150d9a) (w 0x160c292844501ba 0x1d9c3ba86b517ea 0x358460587b9132e 0x4dc0a38139078e)) (q (w 0xdec48e80ff0206 0x6fc4a181451556 0x21b442d800518b2 0x201c0088c7910e2) (w 0x7fc269800d004a 0x55437840259066 0x2d446198dc519b2 0x243c643829909ae)))))) (q (q (q (q (q (w 0x1400880470b6a 0x1614077802a8063 0x11c3f9844d0062 0x21c443680050b6a) (w 0x94006801118f2 0x1d5c538402b83fe 0x31c07582f70016 0x2a6c21f81a110de)) (q (w 0x21b42da818f02be 0x21f400880031092 0x2fd2018c0050186 0x1b4c48e819d014e) (w 0x31ac0f182850e12 0x201c018858502d6 0x31e4015887d09b6 0x216c002886d10e2))) (q (q (w 0x440ff8025001a 0x1405180008057 0x2124438810b0b0e 0xc015800d10da) (w 0x940ff80050022 0x2441981ff09a6 0xe19d8001802a 0x1643b8a4310f5)) (q (w 0x2006ca0f0001 0x23f4000401186de 0x961aa8000802b 0x8ea015c3750001) (w 0xdfc00040318006 0xde1c180008067 0x201cc3590001 0xd34000403b86b6)))) (q (q (q (w 0x1161a78000807b 0x2025cb5d0001 0x2d6c0004057949e 0x176653800080b3) (w 0x2030c77b0001 0x3854000406395fe 0x1b61a8800080cb 0x2038c5f50001)) (q (w 0x90400040759902 0x20e16d800080ef 0x2043c0030591 0xc31640898dba) (w 0x601680008117 0x1ea016c0030301 0x25fc32040038006 0x1ee08380d701b2))) (q (q (w 0x270a046c49d1825 0x278c071894d1566 0x2164683863a811f 0x1e4c543409392fe) (w 0x10ea04acd7102ea 0x2662bb802105fa 0xe5c21e85d51561 0x7b45b9897300de)) (q (w 0x21cc43d88490dd2 0x1142f8878d0456 0x2b0a04dc877001a 0x26c0228ab104ce) (w 0x21ec058887c8137 0x26c04ec87710e6 0xb6016819c8137 0x163c30d83971339))))) (q (q (q (q (w 0x2dcc2d181ed00de 0x1eb4439887b1092 0x21dc2f8878d0dce 0x1ba42ed809f8bc6) (w 0xb601684f48147 0x9e42ed85e30009 0x17244398849005a 0x1eb462c86d31066)) (q (w 0x160c05180058dce 0x21d204dc09b001a 0x21cc43d884901ce 0x26c43b85f10f1a) (w 0x31e204dc009001a 0x1724016806f003e 0x20cc62c86d30136 0x7e006884910e6))) (q (q (w 0x169c13a80a102ed 0x7c43a8c371236 0x212413581ed0fe6 0x1a3404d883310e6) (w 0x21dc00685f10f1a 0xc34190812a803f 0xa7c14e81d90576 0x7b42a586cf155a)) (q (w 0x8ac12980308147 0x15ac6ce86fd0146 0x22ec4378acd079e 0x1bc63c807901da) (w 0x21cc135802d0fe6 0x316436985c90b06 0x29641988490147 0x1d1c15d875902cd)))) (q (q (q (w 0x4240ba89a30d92 0x169c11b817700f6 0x7b431587c50b4a 0x21f443a8c370d9a) (w 0x29e2f8878d10e6 0x2aac3dc89d71092 0x7c43b80a51066 0x7e004809b001a)) (q (w 0x26f42fc80451561 0x1bfa04dc01f0b06 0x4244d182bb0caa 0x1f1413a817700f6) (w 0x21d461b81ed0b56 0x20cc439887b1092 0x152c4c885f10f1a 0x34346809b014b))) (q (q (w 0x2a61fc88b48137 0x8dc6c48d710f25 0x78413a820b02ee 0x1b340f6805f135e) (w 0x20cc439884910ea 0x17c43c6868d0c2a 0x3404d867b0152 0xb204dc01f0b06)) (q (w 0x25a016cc590da6 0xe5c2c785a11b4a 0x17c43c680ff0046 0x2cc2011c06f03da) (w 0xac43f94097927a 0x339404b83110046 0xb4039806f169a 0x152c36781ed0b92)))))))) (q (q (q (q (q (q (q (w 0x1dc0f08c79001a 0x26c43e8583003e 0x21cc00685c9005a 0xc32011c8491066) (w 0x76203bc2bb0646 0x8bc2bb86c703d2 0xb403d8109046e 0x17c43c684f516e6)) (q (w 0x1b3c0f680771322 0x1b246d840978a96 0x1ec0848215046e 0x264427a88cf16e6) (w 0x1e340f6858d0a96 0xc2427d407b8be2 0xc9410a867e8153 0x1dc14182851346))) (q (q (w 0x11b400c40ab8152 0x1cc63c87f31236 0x21ec0f6809700de 0x268200cc00d10e6) (w 0x174c02685ed0082 0x1f42020cb73182e 0xa646d28631087e 0x4c1cd88cf106a)) (q (w 0x168416280411346 0x7a44d7863d00ee 0x210c4ba81ed1bfa 0x20ec4d28841107a) (w 0x1b3c2f8878d0032 0x4e006854b1322 0x1f5434b840901b9 0x6606f808705d2)))) (q (q (q (w 0x640f780170f89 0x1b4c27a819d009e 0x264431e87d318b2 0x1b9c3e3807d0a96) (w 0xba467d87d4802f 0x2f404386c9109e 0x1bc03f807919b6 0x18f403e80df002e)) (q (w 0x25fc42b8d0710a6 0x2144417809310b2 0x152c3e389910026 0x7c00680230dce) (w 0x5cc2c640178136 0x1fe200cc1ed135e 0x10ec21f8cd108da 0x8e037800d19ca))) (q (q (w 0x13627a810509c1 0x1cc4418dbd0ff5 0x20400b404f810a 0x1ea03bc583003e) (w 0x2d4203dc02d0aee 0x17c43c680290726 0x1f6006806f03da 0xb9c10789a30081)) (q (w 0x1bd4188831301b6 0x37f43e283b7012a 0x1f444288890aee 0x1ec03f808500f2) (w 0x1e3433d861503da 0x342a586cf0be2 0xf32026c04d0083 0x406480070266))))) (q (q (q (q (w 0x9c468d82731a96 0x11b415780210c5e 0x13c44187fb03c2 0x134037808500e6) (w 0x122003c00d0082 0x233c5b98215045e 0x142424387e08043 0xc9c2e685310d1e)) (q (w 0x33441e78bfd1072 0xa404c843d087e 0x342f889cd0f1a 0x20ec4ba8843107a) (w 0x824319402980de 0x2ba421285cd0bc6 0x8401485c3106a 0x16841cb83b71736))) (q (q (w 0x25d40f68dfd135e 0x1c41d883d1086 0x152c3c689cd1322 0x185400680770be2) (w 0x7c00b867b0136 0x5e2368098800f 0x1e00480071091 0x2bc338809f0d45)) (q (w 0x21a413c86e91476 0x7e0378011001a 0x7c556822b0009 0xb40f680070b06) (w 0x16439800d0b92 0x1c00282d700b9 0x2740518876800b 0x2124419800d000a)))) (q (q (q (w 0x7e1db8174800b 0x1a3400889670149 0x26444e680a68043 0x8443b85f10a96) (w 0x3400288491066 0x7b45564005800e 0x17c449f82808043 0x1061158cb88053)) (q (w 0xc602180f50061 0x342c180410041 0x34d46c380228083 0x8e0068c790fe6) (w 0x7b400280410532 0x17c43c68c59123a 0x1724439802d00e6 0x15ac6c84041801a))) (q (q (w 0x1a5c4378257001e 0x21ec63c865319ca 0x17c449f86e70fa6 0x1fc037854b0d9e) (w 0x172443e802d00f2 0x178c1e7800d0042 0x8411585db0bc2 0x7b4011400f801a)) (q (w 0x17c43c68c59123a 0x104007829900e6 0x160c00382e5000a 0x342e48873005a) (w 0x8e0838334801f 0x82007c00f1065 0x26f4611822b0532 0x34439800f0022)))))) (q (q (q (q (q (w 0x212400280070b06 0x8dc0f280ca801f 0xa414184f5045e 0x62008c5f1127e) (w 0x21436487430d5a 0xfc0f6802300fe 0x1e3401088cf1066 0x662a586cf0be2)) (q (w 0x31e443a80170fe5 0x185403d807300de 0x19ec41985f10f1a 0x21cc00780050026) (w 0x311402c4013801a 0x1a3400c80a50532 0x1400388730026 0x24424800d001e))) (q (q (w 0x1fcc0b68806800b 0x1bc37a81050ac2 0x4dc62c86d3033a 0x4dc0ce8c79001a) (w 0x3462c86d3000a 0x1f12003c8491066 0x1e3443a8dfd003e 0x1e443981ed0be2)) (q (w 0x4dc37a8943033a 0x20cc006815111d6 0x164248007000a 0x21b2003c1991c25) (w 0x14003800f810a 0x4e006806f0b0a 0x1fcc236898d0379 0x1614006807300de)))) (q (q (q (w 0x140068013001e 0x1c63081bc8027 0x24d408b4007801a 0x4144038877002f) (w 0x21b427a800d10d2 0x340a889490506 0x21ec32a86808033 0x1b9c3e3801109b6)) (q (w 0x4627a8105100e 0x21dc008801710d1 0x34082886d100e 0x1c27a80190612) (w 0x4200bc8750b0a 0x252427a82830612 0x311453a401182a2 0x201c0088299127a))) (q (q (w 0x5c2c2800d00a6 0x4c43a84f5020a 0x464248833000a 0x250c40e89190121) (w 0x18d4437886d133e 0x20cc002868d001a 0x4e0068c790022 0xf141ca804519b1)) (q (w 0x2fa40d7866d13c2 0x14c64f8a9b008e 0x3402f85f90026 0x24f2009c0050022) (w 0xaec362401792a6 0x6614f829d1b32 0x187c32084890885 0xa4141808b0616))))) (q (q (q (q (w 0x1e0c37e85790032 0x85c6068d710d92 0x4dc403801710de 0x23ac08381091322) (w 0x250c1eb87ad1292 0x1b9c0a884f50a96 0x20cc2e48587001a 0x21ec009887710da)) (q (w 0x20cc00780050022 0xf5c0954013801a 0x20cc00bc86d001a 0x12c19940138026) (w 0x340cc8b51004e 0x6600980050022 0x359c5dd84610359 0x10dc49e80cf0666))) (q (q (w 0x20cc006805510e2 0xea400880d30032 0x464248013000a 0xc2009c0a109e9) (w 0x66141828504aa 0x35408480a91292 0x21b44a181bf02a2 0x1724006887b10fa)) (q (w 0x3c4198011002e 0x4a00bc833001a 0x2009c00d18f2 0x63407c80f303a6) (w 0x5ec40e81cd0316 0x14e458e835f0a1e 0x21d443b88071a22 0x1eb443e813710f6)))) (q (q (q (w 0x13d408286e70fa6 0x3462c86d3033a 0x44009800f10da 0x2aa000c00d002e) (w 0x1c7443d88750ca6 0x5444a486e70f8e 0x71c43e8109020e 0x3c2c284f5001a)) (q (w 0x3400880050002 0x1a000c833002e 0xc2c00c400f8b0a 0x28c42ba84870c82) (w 0x41c084819d000e 0x1b4c4a4899101fe 0x31640a8854b09ea 0x1e00785c9001a))) (q (q (w 0x34c0cc843700a9 0x4e03780050002 0x3c0028001000e 0x204a003c0050002) (w 0x2eec3f0893d0ca6 0x12c40de89a90aea 0x28c410d80b9090e 0x41448283a913ee)) (q (w 0x1c00684f501fe 0x4c00280110002 0x2e2410e81dc800f 0x1c2c2800f989e) (w 0x20cc0028001001a 0x52401740019092 0xcc000400581aa 0x1e1f780648003))))))) (q (q (q (q (q (w 0x601b80090001 0x2c9c2ee8b4f1865 0x78433480451802 0x2b6404489c10d4e) (w 0x42fc810f0036 0x41400181508023 0x38c01d8d6a8007 0x6fa009c49d132e)) (q (w 0x240068849103e 0x5e01b80331066 0xe8c590811f0375 0x2abc51780751b82) (w 0x4019800d0afe 0x7841d68a5a8033 0x18c0038075002a 0x1e000857f0032))) (q (q (w 0x2d4455480451ad1 0x6da00cc0010bf2 0x26a42be801b807a 0x400c812108ca) (w 0x41409d4019800e 0x20cc403884910e2 0x7e00b83a90066 0x201c424800310e5)) (q (w 0x4019800d1066 0x26a400d8cde8007 0x127452f401b8002 0x861f580570016) (w 0x7c4dd8c8d1955 0xcc42481050752 0xc00b8833100e 0x2252001c0370012)))) (q (q (q (w 0x3441d8883040e 0x40288020802f 0x740308014803f 0x42bf849d0f92) (w 0x7626d8002802b 0x20cc0ce819b1101 0x1e443c788eb123a 0x44c2648397135e)) (q (w 0x4dc046800b0aea 0x29fc4fa89c30a1e 0x5c49e84d907ca 0x127443b80c500c2) (w 0x3400e80030002 0x5e00f8849002a 0x2c08984cf0025 0x424e80c500c2))) (q (q (w 0x7c00b80150006 0x3c01a400b8066 0x15fc006887110ee 0x197c439400f8002) (w 0x21c443d868d0002 0x21dc068801d001e 0x3002007c0330016 0x2aa44fd80711436)) (q (w 0x16a009c5f90002 0x42003c001000e 0x2c00780070026 0x342003c00f0032) (w 0xa003c0070016 0x24003800b89aa 0x40978034800f 0x752007c87110ee))))) (q (q (q (q (w 0x13c40358919039a 0x5c40ce85ef09de 0x10dc49e806f0d6a 0x21c400186bb10da) (w 0x1b9c3b8887710de 0x2aac4af8c590da6 0x342008c68d001e 0xe92007c011001e)) (q (w 0x401c803d1966 0x6fc07f808e8023 0x2f34325812f00da 0x34000849d0022) (w 0x21b40fa81be8027 0x6d41d08070802b 0x24f426783a50036 0x4c437855b002a))) (q (q (w 0x21c400680030002 0x1b41d24013801e 0x12740088bcd0c96 0x6d2008c00f0002) (w 0x6c70680710562 0x3449e84cf074a 0x5e000855b0006 0x206401584cf0749)) (q (w 0x5c66d884b0eca 0x214c0008003001a 0x213c008884d000e 0x28da007c00f0026) (w 0x40df8c790512 0x460068c590da6 0x400881871279 0x3e00780d10006)))) (q (q (q (w 0x23a008c71b130d 0x4407f8a37004a 0xadc000849d001a 0x1445958a048023) (w 0x21cc0f6801110da 0x424e8003001a 0x451680830f92 0x212400780070b02)) (q (w 0x1c2c08001011a 0x19a001c01d001e 0x21cc43780150222 0x34000887110f6) (w 0xc00e800f000e 0x2d400240118d1a 0x212c0ce84f507a6 0x162f8874d19b6))) (q (w 0x14088806910ed 0x2134429868d0002 0x3164369800d10a2 0x3c0038011109e) (w 0xc0688003003a 0x2c00480331066 0x6e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h107 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z964 u81 81),(R u34 Z1910 34),Z2788⟩,⟨⟨Z318,Z4105,Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),Z2061,(R (R Z3094 u44 44) u59 59)⟩,⟨Z513,(R u82 Z1332 82),Z2311,Z3536⟩,⟨Z707,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),Z1958,(R Z2884 u55 55)⟩,⟨⟨Z343,Z4157,Z343,Z343⟩,Z1192,(R u107 Z2106 107),(R (R Z3224 u125 125) u128 128)⟩,⟨Z565,Z1397,Z2348,Z3585⟩,⟨(R Z750 u31 31),(R u107 Z1777 107),Z2647,Z3809⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3979,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨Z395,Z1247,(R u108 (R u107 Z2198 107) 108),Z3319⟩,⟨Z628,Z1455,Z2371,Z3644⟩,⟨Z804,(R u98 Z1828 98),Z2691,Z3848⟩⟩,⟨⟨⟨Z275,Z4056,Z275,Z275⟩,Z1100,Z2041,(R Z2991 u50 50)⟩,⟨(R u65 Z437 65),(R Z1285 u81 81),(R u108 Z2265 108),Z3458⟩,⟨Z654,Z1506,Z2449,Z3738⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1881,(R (R Z2752 u119 119) u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z969 u81 81),(R u34 Z1922 34),Z2795⟩,⟨⟨Z328,Z4113,Z328,Z328⟩,Z1158,Z2070,(R u108 Z3117 108)⟩,⟨Z529,Z1349,(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z719,(R u127 (R u95 Z1599 95) 127),Z2598,Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R Z1982 u55 55),Z2904⟩,⟨⟨Z347,Z4167,Z347,Z347⟩,Z1214,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨Z593,Z1414,Z2357,Z3594⟩,⟨(R Z772 u111 111),(R u107 Z1789 107),Z2655,Z3817⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4035 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,Z2018,(R (R Z2960 u123 123) u125 125)⟩,⟨Z402,(R Z1256 u17 17),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3327⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2377,Z3680⟩,⟨Z810,(R u108 (R u98 Z1839 98) 108),Z2700,Z3860⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R u82 Z1113 82),Z2045,Z2997⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),(R u108 Z2269 108),Z3465⟩,⟨Z659,Z1510,Z2459,Z3745⟩,⟨Z926,Z1888,Z2757,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u98 Z1938 98),(R Z2804 u114 114)⟩,⟨⟨Z332,Z4131,Z332,Z332⟩,(R u95 Z1166 95),(R (R Z2088 u33 33) u43 43),Z3195⟩,⟨(R u107 Z545 107),(R (R Z1366 u31 31) u59 59),Z2330,Z3559⟩,⟨Z723,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z173,Z3965,Z173,Z173⟩,Z1032,Z1991,(R (R Z2910 u119 119) u128 128)⟩,⟨Z352,Z1227,(R u108 (R u98 Z2145 98) 108),(R u63 Z3265 63)⟩,⟨(R u108 Z606 108),Z1424,Z2362,Z3603⟩,⟨Z781,(R Z1795 u97 97),(R Z2671 u50 50),Z3829⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1075 u81 81),Z2025,Z2965⟩,⟨Z406,Z1267,(R u108 (R u107 Z2254 107) 108),Z3335⟩,⟨Z643,(R u95 Z1476 95),Z2381,Z3688⟩,⟨Z818,Z1854,(R (R Z2724 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z306,(R (R Z4070 u32 32) u96 96),Z306,Z306⟩,(R u82 Z1120 82),Z2052,Z3010⟩,⟨Z455,(R u18 Z1306 18),Z2285,Z3491⟩,⟨Z665,Z1534,(R u108 Z2479 108),Z3758⟩,⟨(R Z940 u17 17),Z1898,Z2768,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),(R u98 Z1948 98),Z2878⟩,⟨⟨Z336,Z4137,Z336,Z336⟩,Z1182,Z2096,(R Z3200 u61 61)⟩,⟨(R u107 Z554 107),Z1381,Z2339,Z3575⟩,⟨Z735,Z1752,(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3972,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1043,(R (R Z2008 u111 111) u119 119),Z2932⟩,⟨Z383,Z1236,(R u108 (R u98 Z2157 98) 108),(R u63 Z3270 63)⟩,⟨Z621,(R Z1442 u96 96),Z2367,Z3635⟩,⟨Z788,(R u34 Z1811 34),Z2680,Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),Z2029,Z2972⟩,⟨(R u1 Z421 1),Z1277,(R u108 (R u107 Z2258 107) 108),Z3384⟩,⟨Z650,(R u95 Z1485 95),(R u63 Z2396 63),Z3706⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,(R (R Z2747 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨Z314,(R (R Z4076 u32 32) u96 96),Z314,Z314⟩,Z1132,Z2056,(R Z3017 u114 114)⟩,⟨Z497,(R u82 Z1323 82),(R Z2300 u61 61),Z3500⟩,⟨Z670,Z1546,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3762⟩,⟨Z953,(R Z1903 u97 97),Z2781,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3917,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z965 u81 81),(R u34 Z1911 34),Z2789⟩,⟨⟨Z319,Z4108,Z319,Z319⟩,(R (R Z1154 u31 31) u55 55),Z2062,(R (R Z3096 u44 44) u59 59)⟩,⟨Z517,(R u82 Z1334 82),Z2320,Z3538⟩,⟨Z712,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),Z1965,Z2897⟩,⟨⟨Z344,Z4160,Z344,Z344⟩,(R Z1203 u32 32),Z2109,(R (R Z3225 u125 125) u128 128)⟩,⟨Z571,Z1398,Z2351,Z3589⟩,⟨(R u95 Z753 95),Z1778,Z2652,Z3810⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,Z2014,Z2946⟩,⟨Z399,Z1248,(R u108 (R u107 Z2200 107) 108),Z3321⟩,⟨Z630,Z1464,Z2374,Z3651⟩,⟨Z805,(R u98 Z1829 98),(R Z2696 u114 114),Z3849⟩⟩,⟨⟨⟨Z276,Z4059,Z276,Z276⟩,(R u82 Z1103 82),Z2042,Z2992⟩,⟨(R u65 Z440 65),(R Z1286 u81 81),(R u108 Z2266 108),Z3460⟩,⟨Z656,Z1507,Z2450,Z3739⟩,⟨Z917,Z1882,Z2753,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3931,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z970,(R u98 Z1932 98),Z2799⟩,⟨⟨Z329,Z4124,Z329,Z329⟩,(R u95 Z1160 95),Z2074,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z536 u43 43),Z1355,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z720,(R (R u95 Z1600 95) u96 96),(R (R Z2615 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨Z349,Z1215,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨(R u108 Z595 108),(R Z1415 u32 32),Z2358,Z3595⟩,⟨Z777,(R u107 Z1790 107),Z2656,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2019,(R (R Z2961 u123 123) u125 125)⟩,⟨Z403,(R Z1259 u17 17),(R u108 (R u107 Z2250 107) 108),Z3328⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2378,Z3682⟩,⟨Z812,(R u108 (R u98 Z1840 98) 108),Z2710,Z3861⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,(R u82 Z1114 82),Z2046,Z2998⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),(R u108 Z2275 108),Z3467⟩,⟨Z660,(R Z1526 u32 32),(R Z2460 u44 44),Z3747⟩,⟨Z934,Z1892,Z2761,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R u98 Z1942 98),(R Z2805 u114 114)⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,(R u95 Z1169 95),(R u107 Z2091 107),Z3197⟩,⟨(R u107 Z547 107),(R (R Z1367 u31 31) u59 59),Z2331,Z3560⟩,⟨Z724,(R u98 Z1739 98),Z2623,Z3793⟩⟩,⟨⟨⟨Z184,(R (R Z3966 u32 32) u96 96),Z184,Z184⟩,Z1037,Z1997,(R Z2911 u128 128)⟩,⟨Z357,(R Z1229 u96 96),(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨(R u108 Z609 108),Z1428,Z2363,Z3613⟩,⟨Z782,Z1799,(R Z2673 u50 50),Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4045,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1076,Z2026,Z2966⟩,⟨(R u1 Z411 1),Z1268,(R u108 (R u107 Z2255 107) 108),Z3337⟩,⟨Z645,Z1478,(R u63 Z2385 63),Z3697⟩,⟨Z821,Z1866,(R (R Z2726 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z308,(R (R Z4073 u32 32) u96 96),Z308,Z308⟩,(R u82 Z1121 82),Z2053,(R Z3013 u114 114)⟩,⟨Z486,(R u82 Z1316 82),Z2294,Z3493⟩,⟨Z667,Z1535,(R (R Z2485 u111 111) u128 128),Z3759⟩,⟨(R Z941 u17 17),(R Z1899 u97 97),(R Z2776 u50 50),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),(R u98 Z1949 98),(R Z2880 u55 55)⟩,⟨⟨Z340,Z4139,Z340,Z340⟩,Z1185,Z2100,(R Z3201 u61 61)⟩,⟨(R u107 Z556 107),(R u95 Z1384 95),Z2341,Z3578⟩,⟨(R Z747 u31 31),Z1765,(R Z2644 u123 123),Z3805⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,(R Z1048 u17 17),(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨Z387,Z1239,(R u108 (R u98 Z2158 98) 108),(R u63 Z3272 63)⟩,⟨Z622,Z1447,Z2368,Z3637⟩,⟨Z790,(R u34 Z1812 34),Z2681,Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4050 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2031,Z2977⟩,⟨(R u1 Z423 1),Z1280,(R u108 (R u107 Z2259 107) 108),Z3424⟩,⟨Z651,(R u95 Z1487 95),(R u63 Z2398 63),Z3733⟩,⟨(R u82 Z906 82),(R Z1875 u33 33),(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨Z315,(R (R Z4077 u32 32) u96 96),Z315,Z315⟩,Z1135,Z2057,Z3071⟩,⟨Z498,(R u82 Z1325 82),(R Z2302 u61 61),Z3506⟩,⟨Z681,(R Z1547 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3763⟩,⟨Z961,(R Z1904 u97 97),Z2782,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z966 u81 81),(R u34 Z1916 34),Z2793⟩,⟨⟨Z320,Z4109,Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),Z2063,(R u108 Z3111 108)⟩,⟨Z518,Z1341,(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨Z713,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),Z1971,Z2898⟩,⟨⟨Z345,Z4161,Z345,Z345⟩,Z1211,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z588 u44 44),Z1403,Z2354,Z3591⟩,⟨(R u95 Z758 95),(R u107 Z1780 107),Z2653,Z3813⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4019 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,Z2016,Z2958⟩,⟨Z400,Z1251,(R u108 (R u107 Z2205 107) 108),Z3323⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),Z2375,Z3661⟩,⟨Z807,(R u108 (R u98 Z1836 98) 108),(R Z2697 u114 114),Z3854⟩⟩,⟨⟨⟨Z277,Z4060,Z277,Z277⟩,(R u82 Z1107 82),Z2043,Z2994⟩,⟨(R u65 Z441 65),Z1288,(R u108 Z2267 108),Z3462⟩,⟨Z657,Z1508,(R Z2456 u44 44),Z3741⟩,⟨Z922,Z1886,Z2755,Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R u18 Z971 18),(R u98 Z1936 98),(R Z2801 u114 114)⟩,⟨⟨Z330,Z4128,Z330,Z330⟩,Z1161,Z2083,Z3177⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3547⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,Z1025,(R Z1984 u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨Z350,Z1218,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨(R u108 Z598 108),(R Z1420 u32 32),Z2359,Z3596⟩,⟨Z778,Z1791,Z2665,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1070 u81 81),Z2020,(R Z2962 u123 123)⟩,⟨Z404,(R Z1260 u17 17),(R u108 (R u107 Z2252 107) 108),Z3331⟩,⟨Z637,(R u95 Z1474 95),Z2379,Z3684⟩,⟨Z814,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨Z289,(R (R Z4067 u32 32) u96 96),Z289,Z289⟩,(R u82 Z1115 82),Z2047,Z3003⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),Z2276,Z3488⟩,⟨Z663,Z1532,(R u108 Z2472 108),Z3749⟩,⟨Z935,Z1893,Z2762,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3939,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R u98 Z1943 98),Z2859⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,(R u95 Z1172 95),(R u107 Z2093 107),(R Z3198 u61 61)⟩,⟨(R u107 Z548 107),(R u95 Z1378 95),Z2332,Z3572⟩,⟨Z725,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3800⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,Z1038,(R (R Z2005 u111 111) u119 119),Z2912⟩,⟨Z363,(R Z1230 u96 96),(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨Z612,Z1429,Z2364,Z3620⟩,⟨Z784,(R u34 Z1800 34),Z2678,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1077 18),Z2027,Z2969⟩,⟨(R u1 Z417 1),Z1271,(R u108 (R u107 Z2256 107) 108),Z3339⟩,⟨Z646,Z1479,(R u63 Z2390 63),Z3703⟩,⟨(R Z826 u96 96),Z1867,Z2736,Z3874⟩⟩,⟨⟨⟨Z309,(R (R Z4074 u32 32) u96 96),Z309,Z309⟩,Z1126,Z2054,(R Z3015 u114 114)⟩,⟨Z491,(R u82 Z1319 82),(R Z2297 u61 61),Z3495⟩,⟨Z668,Z1536,Z2488,Z3760⟩,⟨Z950,(R Z1900 u97 97),(R Z2778 u50 50),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3946 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R Z2881 u55 55)⟩,⟨⟨Z341,Z4140,Z341,Z341⟩,Z1186,(R u107 Z2102 107),Z3222⟩,⟨(R u107 Z557 107),(R Z1391 u123 123),Z2343,Z3579⟩,⟨(R Z748 u31 31),(R (R Z1768 u33 33) u43 43),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨Z391,Z1242,(R u98 Z2160 98),Z3317⟩,⟨Z624,Z1452,Z2369,Z3639⟩,⟨Z792,(R u98 Z1826 98),Z2682,Z3841⟩⟩,⟨⟨⟨Z244,Z4053,Z244,Z244⟩,(R u18 Z1089 18),Z2039,Z2978⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),(R u108 Z2261 108),Z3439⟩,⟨Z652,(R Z1498 u125 125),(R u63 Z2402 63),Z3735⟩,⟨(R u82 Z907 82),(R Z1877 u33 33),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨Z316,(R (R Z4078 u32 32) u96 96),Z316,Z316⟩,Z1141,Z2058,(R (R Z3092 u44 44) u59 59)⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2307,Z3524⟩,⟨Z695,(R Z1548 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3764⟩,⟨Z962,Z1905,Z2783,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3925 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z967 u81 81),(R u34 Z1917 34),Z2794⟩,⟨⟨Z322,Z4110,Z322,Z322⟩,(R u95 Z1157 95),Z2064,(R u108 Z3113 108)⟩,⟨Z524,Z1344,(R Z2324 u111 111),Z3540⟩,⟨Z718,(R u127 (R u95 Z1598 95) 127),Z2594,Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R Z1979 u55 55),Z2901⟩,⟨⟨Z346,Z4163,Z346,Z346⟩,Z1212,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z590 u44 44),Z1404,Z2356,Z3593⟩,⟨(R u95 Z764 95),(R u107 Z1781 107),Z2654,Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,Z2017,(R (R Z2959 u123 123) u125 125)⟩,⟨Z401,Z1254,(R u107 Z2211 107),Z3325⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2376,Z3670⟩,⟨Z808,(R u98 Z1837 98),(R Z2699 u114 114),Z3858⟩⟩,⟨⟨⟨Z282,Z4061,Z282,Z282⟩,(R u82 Z1109 82),Z2044,Z2995⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R u108 Z2268 108),Z3464⟩,⟨Z658,Z1509,(R Z2458 u44 44),Z3742⟩,⟨Z924,Z1887,Z2756,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1937 98),(R Z2802 u114 114)⟩,⟨⟨Z331,Z4129,Z331,Z331⟩,(R u95 Z1163 95),(R (R Z2086 u33 33) u43 43),Z3194⟩,⟨(R u107 Z542 107),(R (R Z1364 u31 31) u59 59),Z2329,Z3553⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,Z1027,Z1988,(R (R Z2909 u119 119) u128 128)⟩,⟨Z351,Z1224,(R u34 Z2135 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u108 Z600 108),Z1423,Z2361,Z3598⟩,⟨Z779,(R u107 Z1792 107),(R Z2670 u50 50),Z3827⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4041,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u81 81),Z2021,(R (R Z2964 u123 123) u125 125)⟩,⟨Z405,Z1265,(R u108 (R u107 Z2253 107) 108),Z3333⟩,⟨Z638,(R u95 Z1475 95),Z2380,Z3686⟩,⟨Z816,Z1852,(R (R Z2722 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z300,(R (R Z4069 u32 32) u96 96),Z300,Z300⟩,(R u82 Z1119 82),Z2051,Z3004⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2283,Z3489⟩,⟨Z664,Z1533,(R u108 Z2474 108),Z3756⟩,⟨Z936,Z1894,Z2767,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z2872⟩,⟨⟨Z335,Z4136,Z335,Z335⟩,(R Z1178 u119 119),(R u107 Z2094 107),(R Z3199 u61 61)⟩,⟨(R u107 Z551 107),(R u95 Z1379 95),Z2333,Z3574⟩,⟨Z729,Z1746,(R (R Z2641 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3971,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1039,(R Z2006 u111 111),Z2922⟩,⟨Z382,Z1235,(R u108 (R u98 Z2154 98) 108),(R u63 Z3269 63)⟩,⟨Z618,(R Z1441 u96 96),Z2365,Z3632⟩,⟨Z786,(R u34 Z1802 34),Z2679,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1081 18),Z2028,Z2971⟩,⟨(R u1 Z420 1),Z1274,(R u108 (R u107 Z2257 107) 108),Z3341⟩,⟨Z648,(R u95 Z1484 95),(R u63 Z2392 63),Z3704⟩,⟨(R Z828 u96 96),Z1868,Z2745,Z3875⟩⟩,⟨⟨⟨Z310,(R (R Z4075 u32 32) u96 96),Z310,Z310⟩,Z1129,Z2055,(R Z3016 u114 114)⟩,⟨Z492,(R u82 Z1322 82),(R Z2299 u61 61),Z3496⟩,⟨Z669,Z1545,Z2499,Z3761⟩,⟨Z952,(R Z1901 u97 97),(R Z2779 u50 50),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),Z1955,(R Z2883 u55 55)⟩,⟨⟨Z342,Z4153,Z342,Z342⟩,Z1189,(R u107 Z2103 107),Z3223⟩,⟨(R u107 Z558 107),Z1394,Z2345,Z3582⟩,⟨(R Z749 u31 31),(R (R Z1770 u33 33) u43 43),(R (R Z2646 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨Z392,Z1245,(R u98 Z2163 98),Z3318⟩,⟨Z626,Z1453,Z2370,Z3641⟩,⟨Z795,(R u108 (R u98 Z1827 98) 108),Z2690,Z3845⟩⟩,⟨⟨⟨Z262,Z4055,Z262,Z262⟩,(R u18 Z1094 18),Z2040,(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),(R Z1283 u81 81),(R u108 Z2262 108),Z3445⟩,⟨Z653,Z1500,Z2435,Z3737⟩,⟨(R u82 Z910 82),Z1880,(R Z2751 u125 125),Z3882⟩⟩,⟨⟨⟨Z317,Z4104,Z317,Z317⟩,(R (R Z1151 u31 31) u55 55),Z2059,(R Z3093 u59 59)⟩,⟨Z512,(R u82 Z1331 82),Z2309,Z3531⟩,⟨Z701,(R u127 (R u95 Z1592 95) 127),Z2525,Z3765⟩,⟨Z963,(R u34 Z1906 34),Z2787,Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
