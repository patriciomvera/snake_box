import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 155655) (lf 68723570860061) (lf 139104933028083) (lf 12885688384)) (node (lf 47832447049751) (lf 15638012103) (lf 8658067553) (lf 16913309820)) (node (lf 1368103) (lf 66526426882073) (lf 136349106503696) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 1117024664621449416) (lf 1597603) (lf 92487031319405306755432466))) (node (node (lf 11208351879) (lf 4362592303) (lf 7986667575) (lf 15435874371)) (node (lf 1269787) (lf 15906480269) (lf 3326245) (lf 1269787)) (node (lf 3825541129) (lf 68725987057741) (lf 131951596797976) (lf 3825541129)) (node (lf 4353710855362368126998) (lf 139104127639757) (lf 16643981347) (lf 4353710855362368126998))) (node (node (lf 25840603766799) (lf 106115489988768) (lf 8255332459) (lf 15435874382)) (node (lf 18144022470673) (lf 62128917192777) (lf 3293533) (lf 18144022470673)) (node (lf 1433647) (lf 1859683) (lf 128653330300956) (lf 1433647)) (node (lf 35737953542169) (lf 62129856946225) (lf 105565330604086) (lf 35737953542169))) (node (node (lf 5570453523) (lf 1876169) (lf 139104127525053) (lf 15435874400)) (node (lf 106113677893785) (lf 16443449557) (lf 10939924496) (lf 106113677893785)) (node (lf 62125695688721) (lf 4353927054535982596134) (lf 827422) (lf 62125695688721)) (node (lf 4501284810151336230938) (lf 67627817787475) (lf 13087752250) (lf 4501284810151336230938)))) (node (node (node (lf 1204359) (lf 68723839311917) (lf 1117027414004498644) (lf 128655746220096)) (node (lf 100065692762246) (lf 1663051) (lf 8658034753) (lf 136354877866086)) (node (lf 88859811084653856798556166) (lf 136903761928345) (lf 10939990040) (lf 88859811084653856798556166)) (node (lf 133603213598867) (lf 130307900334283) (lf 786467) (lf 133603213598867))) (node (node (lf 110511187435657) (lf 4228341791) (lf 4722911483303528562776) (lf 16107044931)) (node (lf 10537361547) (lf 495439944778039310) (lf 3211577) (lf 10537361547)) (node (lf 32438747488267) (lf 16980353237) (lf 10940022812) (lf 32438747488267)) (node (lf 101717107957911) (lf 1135039063399366860) (lf 100067235512366) (lf 101717107957911))) (node (node (lf 25840603750407) (lf 614467) (lf 68727732084829) (lf 16643981390)) (node (lf 35736342749209) (lf 132505178546321) (lf 3309933) (lf 35736342749209)) (node (lf 4058562945784431820814) (lf 8929260084949279064226) (lf 138548935098396) (lf 4058562945784431820814)) (node (lf 94300641405253634983526424) (lf 62129454063665) (lf 12214517814) (lf 94300641405253634983526424))) (node (node (lf 14161207443) (lf 1026937276964864194) (lf 139104060407996) (lf 16643981408)) (node (lf 105563922071696) (lf 65426915254343) (lf 105562780467216) (lf 105563922071696)) (node (lf 106114751783057) (lf 127558852821158) (lf 16107044894) (lf 106114751783057)) (node (lf 103916399648923) (lf 4501537042520553046066) (lf 12483076154) (lf 103916399648923)))) (node (node (node (lf 1335435) (lf 139100906021021) (lf 8121147495) (lf 639043)) (node (lf 119307817394327) (lf 1679437) (lf 3162371) (lf 136355146301546)) (node (lf 127005875298439) (lf 1810587) (lf 10201096216) (lf 127005875298439)) (node (lf 3825639475) (lf 129758144315562) (lf 15435874339) (lf 3825639475))) (node (node (lf 11476770955) (lf 1581121) (lf 136905641238745) (lf 16643981379)) (node (lf 2213753419977885646860) (lf 44535523155985) (lf 3293509) (lf 2213753419977885646860)) (node (lf 129204361715851) (lf 139103053717661) (lf 10469531676) (lf 129204361715851)) (node (lf 101167352037526) (lf 7584210991) (lf 13087653934) (lf 101167352037526))) (node (node (lf 79174434898054) (lf 1728707) (lf 68727329235005) (lf 15435874390)) (node (lf 35736342732825) (lf 12470512450370236071954) (lf 3309941) (lf 35736342732825)) (node (lf 96768768688270) (lf 958565) (lf 12214255646) (lf 96768768688270)) (node (lf 136902151184537) (lf 4722875450107657584688) (lf 126456051843126) (lf 136902151184537))) (node (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 1056879) (lf 15705350250)) (node (lf 417827) (lf 531472590289027094) (lf 9664380944) (lf 417827)) (node (lf 105564995960976) (lf 66528037642343) (lf 11678277678) (lf 105564995960976)) (node (lf 103366643826842) (lf 134156727894226) (lf 131953878499386) (lf 103366643826842)))) (node (node (node (lf 873787397950750854) (lf 138551150198940) (lf 7986896983) (lf 786499)) (node (lf 7969822190145161576596) (lf 14027432139) (lf 3178789) (lf 138554572243056)) (node (lf 3288670247) (lf 120960373571738) (lf 10201333784) (lf 3288670247)) (node (lf 7852204085) (lf 68727060930637) (lf 16107044899) (lf 7852204085))) (node (node (lf 13624500363) (lf 4722659250934043246624) (lf 136904768684216) (lf 704590)) (node (lf 8117414157133615939724) (lf 53331750412305) (lf 3293511) (lf 8117414157133615939724)) (node (lf 7315234859) (lf 576514084792107088) (lf 10469769244) (lf 7315234859)) (node (lf 35737953558569) (lf 7449927759) (lf 131953073193006) (lf 35737953558569))) (node (node (lf 114910844690577) (lf 1679555) (lf 4722929499900524331068) (lf 16643981398)) (node (lf 53330676293661) (lf 6241820755) (lf 83572547584016) (lf 53330676293661)) (node (lf 35737416622125) (lf 2007269) (lf 1597470) (lf 35737416622125)) (node (lf 67624059232307) (lf 132506990739632) (lf 136351656640566) (lf 67624059232307))) (node (node (lf 30238650343447) (lf 7047159881) (lf 974959) (lf 16242221170)) (node (lf 1859747) (lf 53332287348809) (lf 126453501706256) (lf 1859747)) (node (lf 32439284441139) (lf 132506789404873) (lf 12483584058) (lf 32439284441139)) (node (lf 35738222026805) (lf 2007157) (lf 12885450816) (lf 35738222026805))))) (node (node (node (node (lf 286739) (lf 35738221977629) (lf 136905641320661) (lf 12885729344)) (node (lf 100615582834835) (lf 14564335817) (lf 8658067521) (lf 128658296356966)) (node (lf 30239724216359) (lf 66526963769417) (lf 138548129792016) (lf 30239724216359)) (node (lf 102816619585683) (lf 1925227) (lf 639011) (lf 102816619585683))) (node (node (lf 11208417415) (lf 4362592287) (lf 2039929) (lf 15436636262)) (node (lf 32437673631771) (lf 61028331806791) (lf 3211559) (lf 32437673631771)) (node (lf 7046897705) (lf 53332555702301) (lf 136349643374616) (lf 7046897705)) (node (lf 4353710855362368028694) (lf 139104396091597) (lf 16644333688) (lf 4353710855362368028694))) (node (node (lf 43432789811215) (lf 106115221553312) (lf 8255332411) (lf 15704342606)) (node (lf 35736342749213) (lf 53331750363153) (lf 3318163) (lf 35736342749213)) (node (lf 61026184060971) (lf 63229100089443) (lf 131951865233436) (lf 61026184060971)) (node (lf 66524816023605) (lf 62129856716849) (lf 12214362166) (lf 66524816023605))) (node (node (lf 12013707411) (lf 1745101) (lf 139104597410012) (lf 15704342624)) (node (lf 106113677893777) (lf 14564368533) (lf 95667175669776) (lf 106113677893777)) (node (lf 35737416605713) (lf 4353927054535982366758) (lf 1875998) (lf 35737416605713)) (node (lf 4501284810151336165402) (lf 67627817787443) (lf 12482887738) (lf 4501284810151336165402)))) (node (node (node (lf 1335431) (lf 68723839311901) (lf 1135041812513980628) (lf 131954281152576)) (node (lf 1253401) (lf 12175328511995280900106) (lf 8657969249) (lf 138553901154406)) (node (lf 100617059360903) (lf 119311240331416) (lf 100065759117336) (lf 100617059360903)) (node (lf 837769598262853778) (lf 130307900137643) (lf 1335392) (lf 837769598262853778))) (node (node (lf 109960827576454) (lf 4228309039) (lf 4722911483303528562744) (lf 16107724912)) (node (lf 12550643867) (lf 495439394686681102) (lf 3178821) (lf 12550643867)) (node (lf 58827831894059) (lf 16980353229) (lf 100066027552796) (lf 58827831894059)) (node (lf 100617327796375) (lf 7584211051) (lf 102266258800686) (lf 100617327796375))) (node (node (lf 43433863667727) (lf 680003) (lf 68727732084797) (lf 16912449614)) (node (lf 53328528793625) (lf 114912656949392) (lf 3285391) (lf 53328528793625)) (node (lf 4058562945234340462606) (lf 8929278099347788546210) (lf 286750) (lf 4058562945234340462606)) (node (lf 106115288719513) (lf 4722875450107926216784) (lf 12214599734) (lf 106115288719513))) (node (node (lf 12013756563) (lf 1630279) (lf 1139544861982818492) (lf 16912449632)) (node (lf 1335331) (lf 531473140380483654) (lf 9664225296) (lf 1335331)) (node (lf 132504104607919) (lf 127558852591782) (lf 16241279006) (lf 132504104607919)) (node (lf 103916399583387) (lf 134706483716307) (lf 15369453626) (lf 103916399583387)))) (node (node (node (lf 1597579) (lf 139101174472861) (lf 8121147479) (lf 1597518)) (node (lf 101715631349909) (lf 6241787981) (lf 3285391) (lf 138554169589866)) (node (lf 819750800901554310) (lf 1728715) (lf 13087473688) (lf 819750800901554310)) (node (lf 4094074931) (lf 129207784521898) (lf 15436374118) (lf 4094074931))) (node (node (lf 10403045515) (lf 35738222010417) (lf 136905574121688) (lf 16644595832)) (node (lf 121506840682651) (lf 53331750412361) (lf 3342661) (lf 121506840682651)) (node (lf 129205167022219) (lf 139103053652125) (lf 13087506460) (lf 129205167022219)) (node (lf 100617260679318) (lf 7449960551) (lf 11677646894) (lf 100617260679318))) (node (node (lf 44533509398541) (lf 1859779) (lf 4722929499901061333084) (lf 15704342614)) (node (lf 53328528777241) (lf 16309199059) (lf 3342709) (lf 53328528777241)) (node (lf 96768768655502) (lf 1876195) (lf 12482723870) (lf 96768768655502)) (node (lf 136351858475160) (lf 132507057856721) (lf 128655075131446) (lf 136351858475160))) (node (node (lf 117108525703317) (lf 127007083520135) (lf 1007735) (lf 16107044965)) (node (lf 1368227) (lf 1777753) (lf 9664462864) (lf 1368227)) (node (lf 131953275027600) (lf 108807456308923179341512744) (lf 12214255651) (lf 131953275027600)) (node (lf 103366643761306) (lf 134156727894194) (lf 133053390143546) (lf 103366643761306)))) (node (node (node (lf 4765048839) (lf 138551351550108) (lf 7986896951) (lf 1597536)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 3195173) (lf 136355683172466)) (node (lf 3825541159) (lf 1810525) (lf 15369175064) (lf 3825541159)) (node (lf 7852236853) (lf 110016382146554406048989228) (lf 16107462768) (lf 7852236853))) (node (node (lf 112710479126669) (lf 106115557171377) (lf 8389615731) (lf 786510)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 3162443) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 576514084792107040) (lf 10469810204) (lf 4094042157)) (node (lf 35737953558553) (lf 7449927727) (lf 136351119769646) (lf 35737953558553))) (node (node (lf 7674638247921714299016) (lf 1745091) (lf 4722929496601989447740) (lf 16912449622)) (node (lf 53328528744465) (lf 7852466261) (lf 85771570872336) (lf 53328528744465)) (node (lf 35737416622121) (lf 1892455) (lf 639006) (lf 35737416622121)) (node (lf 67624059232299) (lf 132506990543024) (lf 138550679928886) (lf 67624059232299))) (node (node (lf 47830836387863) (lf 5973286921) (lf 576527830432464958) (lf 16643981413)) (node (lf 434217) (lf 66526963769431) (lf 128652524994576) (lf 434217)) (node (lf 32439284424723) (lf 136904835915977) (lf 12886237248) (lf 32439284424723)) (node (lf 35738222026797) (lf 68727597867123) (lf 13087801408) (lf 35738222026797))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723839311925) (lf 139104664576213) (lf 15369502784)) (node (lf 100615582834823) (lf 15638077641) (lf 8658034801) (lf 131956831289446)) (node (lf 30239724199943) (lf 66526963769369) (lf 85772107743256) (lf 30239724199943)) (node (lf 133603213631667) (lf 61030211084387) (lf 1335374) (lf 133603213631667))) (node (node (lf 13356032135) (lf 4228341815) (lf 66528305946681) (lf 15704342595)) (node (lf 10537361555) (lf 495439944778072134) (lf 3162419) (lf 10537361555)) (node (lf 1400875) (lf 68725987057693) (lf 138548666662936) (lf 1400875)) (node (lf 4353710854812276670486) (lf 1080994218402152652) (lf 16912449571) (lf 4353710854812276670486))) (node (node (lf 43433863553039) (lf 1597507) (lf 8255266875) (lf 16107044942)) (node (lf 53328528793629) (lf 62128917192721) (lf 3211625) (lf 53328528793629)) (node (lf 4058562945784431853606) (lf 133606435250403) (lf 133051376877596) (lf 4058562945784431853606)) (node (lf 66524816023593) (lf 70926084186161) (lf 13087719478) (lf 66524816023593))) (node (node (lf 10403111059) (lf 1876173) (lf 139104597409980) (lf 16107044960)) (node (lf 106113677861009) (lf 16443482325) (lf 100065222246416) (lf 106113677861009)) (node (lf 35737416572945) (lf 4353927053985891008550) (lf 15435874334) (lf 35737416572945)) (node (lf 4501284809600976371738) (lf 64329148424243) (lf 12482953274) (lf 4501284809600976371738)))) (node (node (node (lf 1597575) (lf 106115557187741) (lf 1135043461982748884) (lf 136352327729216)) (node (lf 88520954929289) (lf 15772262603) (lf 8657969217) (lf 131957099724906)) (node (lf 127005875364007) (lf 1810643) (lf 102264782405656) (lf 127005875364007)) (node (lf 1089971177395601554) (lf 129758144512202) (lf 1876003) (lf 1089971177395601554))) (node (node (lf 5033517067) (lf 4228309023) (lf 4722911483303528431672) (lf 16241279043)) (node (lf 12550627475) (lf 1712209) (lf 3195205) (lf 12550627475)) (node (lf 102816082649227) (lf 14832738461) (lf 102265050841116) (lf 102816082649227)) (node (lf 101167352135846) (lf 7584211047) (lf 105564793733166) (lf 101167352135846))) (node (node (lf 96216999387275) (lf 1630403) (lf 68727732019293) (lf 786518)) (node (lf 53328528793617) (lf 1728595) (lf 3195253) (lf 53328528793617)) (node (lf 97318524510375) (lf 860261) (lf 1335326) (lf 97318524510375)) (node (lf 136902151184567) (lf 4169459615997977296944) (lf 12214640694) (lf 136902151184567))) (node (node (lf 14161436819) (lf 47834058006599) (lf 1056891) (lf 15436914790)) (node (lf 319523) (lf 531473140380483606) (lf 13087408144) (lf 319523)) (node (lf 132503030849681) (lf 127008761233574) (lf 16643981342) (lf 132503030849681)) (node (lf 102816351084699) (lf 134706483585203) (lf 126456320278586) (lf 102816351084699)))) (node (node (node (lf 1335443) (lf 105565801365660) (lf 8121147447) (lf 704579)) (node (lf 119309428072601) (lf 7315529805) (lf 3293443) (lf 133057014022256)) (node (lf 1035923583015338118) (lf 1728667) (lf 10201186328) (lf 1035923583015338118)) (node (lf 7852171315) (lf 1941613) (lf 15704342563) (lf 7852171315))) (node (node (lf 11476787339) (lf 4722659250934311747616) (lf 136905574121656) (lf 16912449603)) (node (lf 121508719763613) (lf 44535523123217) (lf 3162439) (lf 121508719763613)) (node (lf 837765199679471754) (lf 1135028616360984732) (lf 10469621788) (lf 837765199679471754)) (node (lf 1515577) (lf 7449960527) (lf 11677728814) (lf 1515577))) (node (node (lf 2951695242168969052172) (lf 11953940565911115726914) (lf 4722929499901061333052) (lf 16107044950)) (node (lf 35736342732817) (lf 16309182611) (lf 3187075) (lf 35736342732817)) (node (lf 96218677297294) (lf 1908965) (lf 12885426206) (lf 96218677297294)) (node (lf 136352328261784) (lf 132507057856689) (lf 131953610063926) (lf 136352328261784))) (node (node (lf 116558702747794) (lf 109964519030918) (lf 1007727) (lf 16108003440)) (node (lf 1400995) (lf 53332287348821) (lf 9664503824) (lf 1400995)) (node (lf 131954281685136) (lf 108807751456828358694338600) (lf 12215148598) (lf 131954281685136)) (node (lf 102816283967642) (lf 134156727763122) (lf 136351925076026) (lf 102816283967642)))) (node (node (node (lf 11208302727) (lf 4362592315) (lf 7986798679) (lf 1597541)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3260709) (lf 138554706460786)) (node (lf 3825606697) (lf 68725987057749) (lf 126454038577176) (lf 3825606697)) (node (lf 1499191) (lf 139104396091627) (lf 16241279011) (lf 1499191))) (node (node (lf 112159850864778) (lf 106115490054320) (lf 8389615723) (lf 827470)) (node (lf 1318945) (lf 62128917192781) (lf 3162451) (lf 1318945)) (node (lf 7315267629) (lf 576514084792041504) (lf 15369207836) (lf 7315267629)) (node (lf 66524816023607) (lf 7449731119) (lf 138550143057966) (lf 66524816023607))) (node (node (lf 5570224147) (lf 1679561) (lf 139104664527037) (lf 827488)) (node (lf 53330676293657) (lf 7852499029) (lf 9663922192) (lf 53330676293657)) (node (lf 35737416622097) (lf 57731273252903) (lf 704542) (lf 35737416622097)) (node (lf 2287666513556575436826) (lf 132506722107568) (lf 105565599039546) (lf 2287666513556575436826))) (node (node (lf 47832447000599) (lf 14027399367) (lf 8658067577) (lf 16644874360)) (node (lf 10773348927599370633250) (lf 53332287348761) (lf 131951059927056) (lf 10773348927599370633250)) (node (lf 63225878470707) (lf 136905372803273) (lf 1597475) (lf 63225878470707)) (node (lf 35738222026781) (lf 112434528969722038816768052) (lf 12885540928) (lf 35738222026781))))) (node (node (node (node (lf 1138823) (lf 35738221912093) (lf 139104933028053) (lf 126456722931776)) (node (lf 83573018345606) (lf 15638143177) (lf 8658034785) (lf 133056342933606)) (node (lf 56628540203047) (lf 136903762026649) (lf 10200793112) (lf 56628540203047)) (node (lf 133602945163411) (lf 4501501009324950700074) (lf 1335382) (lf 133602945163411))) (node (node (lf 84122371432583) (lf 4228341807) (lf 66527500640313) (lf 15705071722)) (node (lf 102814874558603) (lf 495439944778072078) (lf 3277107) (lf 102814874558603)) (node (lf 32438747504683) (lf 12839492372788570325020) (lf 10469228572) (lf 32438747504683)) (node (lf 101717107957927) (lf 1135037413930598604) (lf 16912769148) (lf 101717107957927))) (node (node (lf 25840603750411) (lf 581699) (lf 2072701) (lf 16241279054)) (node (lf 18144022437905) (lf 132505178579089) (lf 3309929) (lf 18144022437905)) (node (lf 4058562945784431853582) (lf 8634112179769926238370) (lf 136349911810076) (lf 4058562945784431853582)) (node (lf 66524816023577) (lf 62129722499121) (lf 12214452278) (lf 66524816023577))) (node (node (lf 12013723795) (lf 1876181) (lf 139104597278908) (lf 16241279072)) (node (lf 88521156264080) (lf 16443416725) (lf 102264245534736) (lf 88521156264080)) (node (lf 62126769446929) (lf 127558852821190) (lf 15704342558) (lf 62126769446929)) (node (lf 103916399648939) (lf 67627683307571) (lf 12483035194) (lf 103916399648939)))) (node (node (node (lf 1204363) (lf 139101174472891) (lf 8121147507) (lf 138551351017536)) (node (lf 101715631349911) (lf 15772246155) (lf 8657838145) (lf 133056611369066)) (node (lf 127005338427527) (lf 1810635) (lf 105563317338136) (lf 127005338427527)) (node (lf 1089973376418857106) (lf 129758144512170) (lf 1335397) (lf 1089973376418857106))) (node (node (lf 10403029131) (lf 4228243487) (lf 4722911483302723125304) (lf 16241942642)) (node (lf 12550627467) (lf 53331750412365) (lf 3260741) (lf 12550627467)) (node (lf 129205167055019) (lf 16980353181) (lf 105563585773596) (lf 129205167055019)) (node (lf 101167352135830) (lf 7584211023) (lf 11677491246) (lf 101167352135830))) (node (node (lf 96216999387271) (lf 1663171) (lf 68727731888189) (lf 1876054)) (node (lf 53330676293663) (lf 47834460741651) (lf 3277173) (lf 53330676293663)) (node (lf 96768768688294) (lf 893029) (lf 11677319198) (lf 96768768688294)) (node (lf 136901614297241) (lf 4722875450107926020144) (lf 15369420854) (lf 136901614297241))) (node (node (lf 46731190542357) (lf 56630687948871) (lf 1056887) (lf 15704342629)) (node (lf 352291) (lf 531473140380385302) (lf 9664315408) (lf 352291)) (node (lf 132504104607889) (lf 1908841) (lf 16912449566) (lf 132504104607889)) (node (lf 103366643826858) (lf 133605898215603) (lf 128655343566906) (lf 103366643826858)))) (node (node (node (lf 1597587) (lf 138551351550138) (lf 7986896999) (lf 1597526)) (node (lf 6789122479188201341064) (lf 6241755149) (lf 3350935) (lf 136355548954736)) (node (lf 1035927981061849222) (lf 1663131) (lf 10201251864) (lf 1035927981061849222)) (node (lf 4094107701) (lf 68727060930667) (lf 15704809578) (lf 4094107701))) (node (node (lf 11476885643) (lf 4722659250934311682080) (lf 136905573990584) (lf 16913031292)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 3211591) (lf 8117414157133615939732)) (node (lf 1053937981793255562) (lf 53332555800657) (lf 10469687324) (lf 1053937981793255562)) (node (lf 35737953558581) (lf 7449960495) (lf 15369355310) (lf 35737953558581))) (node (node (lf 2951695242168969052168) (lf 1646787) (lf 4722929499901061201980) (lf 16241279062)) (node (lf 53328528777233) (lf 1089987672217763986) (lf 3219847) (lf 53328528777233)) (node (lf 1450033) (lf 1941733) (lf 548894) (lf 1450033)) (node (lf 1531963) (lf 132506990739664) (lf 133053121708086) (lf 1531963))) (node (node (lf 1237015) (lf 5436416071) (lf 1007679) (lf 16241279077)) (node (lf 1466531) (lf 66526426882133) (lf 15369109520) (lf 1466531)) (node (lf 1466419) (lf 136905372803303) (lf 12482723875) (lf 1466419)) (node (lf 1548349) (lf 133605831098546) (lf 138550948364346) (lf 1548349)))) (node (node (node (lf 10134610055) (lf 4362592311) (lf 7986798647) (lf 1876163)) (node (lf 7969822190145161560200) (lf 14027432077) (lf 3309861) (lf 138555109113976)) (node (lf 7046832169) (lf 53332555767837) (lf 128653061865496) (lf 7046832169)) (node (lf 4353710855362368127014) (lf 132507057873101) (lf 16241680498) (lf 4353710855362368127014))) (node (node (lf 1171471) (lf 106115490054304) (lf 8389615675) (lf 1876046)) (node (lf 18144022470681) (lf 53331750395921) (lf 3277139) (lf 18144022470681)) (node (lf 4094009357) (lf 576514084523606048) (lf 126454307012636) (lf 4094009357)) (node (lf 66524279136281) (lf 1974385) (lf 102266795671606) (lf 66524279136281))) (node (node (lf 3422773267) (lf 1745097) (lf 139104664395965) (lf 1876064)) (node (lf 88521223381137) (lf 16443416787) (lf 9663963152) (lf 88521223381137)) (node (lf 62126769446959) (lf 61029808136231) (lf 786462) (lf 62126769446959)) (node (lf 4501284810151336230954) (lf 1990771) (lf 12482797626) (lf 4501284810151336230954))) (node (node (lf 47830836371475) (lf 14564270279) (lf 8658067569) (lf 16912449637)) (node (lf 1867938) (lf 66526426882121) (lf 133050571571216) (lf 1867938)) (node (lf 92487031301390908245950482) (lf 1080992019110461640) (lf 1335363) (lf 92487031301390908245950482)) (node (lf 68723839311931) (lf 112434676543674628493180980) (lf 12885606464) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8627981610b69 0x1a8e0b081670b59 0x1a8c271815f09d1 0xadc1d782a48d47) (w 0xeb41d786408d4b 0x1aa614182688d4f 0x19a2355c15d0471 0xd9a356c66106e2)) (q (w 0x6f421646af868a 0x1ace067833e8d63 0x1ad610f81bd033d 0x1ade12782530719) (w 0x175214cc2990d51 0x4bc0aa46a98d62 0x1ae609281f28d63 0x1aee042810b0361))) (q (q (w 0x8e235ec18503dd 0x36c19f46bf82be 0x89c2d646c1858a 0x17041168554844f) (w 0x104420986508d87 0x1a2420e86588d8b 0x10842ec46c58d8a 0x10542e446c78826)) (q (w 0x1742364c6c70cb2 0x1a22365c411082a 0x1b2e36585d9083e 0x16aa366c12b028d) (w 0xcfa2d5c221043a 0x179c2fa86cf85f6 0x109c1e846d18bca 0x62213c239067e)))) (q (q (q (w 0x1292369c0f70312 0x5fc24c84a589aa 0xdc4217417f81fa 0x1b5e1ce83d68dab) (w 0xddc36cc10d06d1 0x1b7620083f48db7 0x8da36fc39d0719 0x87411b46e18446)) (q (w 0x89611285528dc7 0x1b9605280a90031 0x1b9e2ee848f0bcd 0x1b92374c4830cd5) (w 0x1b9605585e10af2 0x1bae2d386370031 0x15ee2fd857b0031 0x162e2c5861b0031))) (q (q (w 0x15e62f085790031 0x128412a84970965 0xd5c1ac84628bc3 0x196c209869e8ddb) (w 0x17142ba80188ddf 0x1bc621085da8b8b 0x1762379c32b04d1 0x1bd62e585c905f6)) (q (w 0x172c30081bd0cd1 0x12a426b849a8def 0x104c33444a981fa 0x73c0d746f98c9a) (w 0x173c2ba80fe8df7 0x193c2c380fe8aeb 0x1a042d380fe8b0f 0x115a37ec20f0b4f))))) (q (q (q (q (w 0x124c25346ff8876 0x952249c49d0302 0x3dc0f744a78956 0xd6423244ab81ea) (w 0x12ac07f870186ae 0x156a381c5a70957 0x1282382c569075e 0x154224bc0fd092e)) (q (w 0x100421b44a1843e 0x10dc1ac80fe8e0f 0xd641f9470981e6 0xdc0f7470b86a6) (w 0x5ac11e470d83e2 0x1c4620083f28e1f 0x1a62389c345071d 0x1a6238ac68b06ee))) (q (q (w 0x10ca2dec5bd02d6 0x11f433447178802 0x121c2b647198902 0x122c334471b8abe) (w 0x121c306471d890a 0x1224334471f8c02 0x176238fc71f091e 0x6b2390c5cb090e)) (q (w 0x193a391c0f301ee 0x1c8c07f472585de 0x19f4209864e8e47 0x15941dc855a8e4f) (w 0x7fc0fe85488e53 0x1cb621d847a8e57 0x1cbe2f681fd0a7d 0x1cc62a281fd0be5)))) (q (q (q (w 0x1cce2aa82210a9d 0x1ccc111822f0b59 0x934129836c8b5b 0x1cd611182388e67) (w 0x19ec0e4c4a90391 0x15c42d880188953 0x18e41dc86508b63 0x184c2c280188e6f)) (q (w 0x198424386888b0b 0xd4c1ac83f08e73 0x1cf611781488e77 0x195a08ac0f30229) (w 0x1a5a39fc41d082e 0x1c7638e8665090e 0x1d061aa83590869 0x1d0e0418183035d))) (q (q (w 0xa0e141828707b9 0x16ce2d982fb0b75 0x68a2ddc3fb0859 0x82c11a474580fa) (w 0x1d26180842c8e8f 0x10b23a5c17d03c1 0xd5c1d3474d860a 0x1d3e092814a874f)) (q (w 0x1424c84d50921 0xfec2b6449181fa 0x1d4e0ab83da8ea3 0x11623a8c7510add) (w 0x55c11b4755872e 0x1d660fb82348eaf 0x4040d1475b83e2 0x1d7e0ab82388ebb)))))) (q (q (q (q (q (w 0x1d860dd81bd0a45 0x10b235cc1f70d71 0xd4c1a44763837e 0xe5422a434981f2) (w 0x1d9e0de82388ecb 0x8d23b4c39d071d 0x5f40cf476b83fa 0xfe40fb8466833f)) (q (w 0x1dbe1ce84628edb 0x18ca3b8c1bd0aa9 0x1bca2fdc5fb037a 0x41c0a446f38652) (w 0x1dd603c81a08ee7 0xe542344777837e 0x12f626a84bc8ef3 0x12ea3bdc3f90859))) (q (q (w 0xfec32544bb89aa 0x1dfe1b7842e8efb 0x16e62dc815d09f9 0x16e23c0c14102be) (w 0x4ac0a245b98d46 0x1e0e0df860c828b 0x51a1cbc397079d 0x41c1b04785808a)) (q (w 0x142400c478786de 0x1dec1fa45098a26 0x1e261fa86468a27 0x5e60bc817b0921) (w 0x6ca0bdc1d3047d 0xdc41e841d3830a 0x1e2e0c281f48923 0x11a22f0c5e101f9)))) (q (q (q (w 0x1004231478d83ee 0x1e4622f821a8f1f 0x183a1a3c353068d 0x9d23c9c481091e) (w 0xb1419f479584fe 0x1e660fe86e28f2f 0x1e6e23b846d0469 0x1e7623682fd0675)) (q (w 0x1e7e2d4804109c9 0x6541f1849301f9 0x124e23982ec832b 0xfda3d0c31b0675) (w 0x103c23d47a3830a 0x1e9e1a283f08f4b 0x10223a3c4830e8d 0x122411a440987da))) (q (q (w 0x1eae1bb83dc8f53 0xf723d6c0e1047d 0x8e4217815706de 0xae419f47af838e) (w 0xdc4182842e8f63 0x1ec17e82ee8f67 0x1ede1de847a8f6b 0xfca3dcc3a10719)) (q (w 0xa3c1c947bb830a 0x1efe03e82ee8f7b 0x15c62db857101fd 0x1e2a3e0c08105dd) (w 0xacc19f47c38266 0x1f1e182833a8f8b 0xcea3e4c26f05dd 0xee423d47cb864a))))) (q (q (q (q (w 0x1f3e10687ac8f9b 0xabc259c4b304a9 0x1f4e21f847a8fa3 0x16a23d6c2130f59) (w 0x941b445a9845a 0x1f5e1a083928fab 0xcf23bac22d0ee9 0xc043b147d9855a)) (q (w 0x114e1fc84528fb7 0xcea3eec2b7079d 0x8c08a47df85e6 0xbba3f0c1ad035e) (w 0x9bc17547e380f6 0xda401282748fcb 0xddc21947e786ce 0x1fae379878e8fd3))) (q (q (w 0x9523f6c37f0871 0x10341f844b18962 0x1fc602182a68fdf 0x1a923f9c0430551) (w 0xca423147f584de 0x153e2d4854e8653 0x9a22d4c20d03e1 0x8c0d647f7851a)) (q (w 0x94c1a447f9835e 0x18e03180748693 0x63a03ac0f9068d 0x3cc089418f81ee) (w 0xd1e1ac840a8227 0x9d21a5c0f90695 0x3dc0c64275849a 0x4d607a8134831b)))) (q (q (q (w 0xb5a09bc0f5026d 0x3cc08b42d784a2 0x62e07b818a822f 0xe92205c3590819) (w 0x93c14c43a586ae 0xe061aa83808533 0x16e21d4c3570751 0x9343ca440d8462)) (q (w 0x10261ac84088b73 0xffa1b9c34d06e5 0x123c35943ff86a2 0xa2e124828a8d67) (w 0xff21bac34d06e9 0x3c40c043fd86a2 0xe6e1a7839a8303 0x422168c24b05a1))) (q (q (w 0x91c138410981da 0x1b0624586c084e3 0x1e5a3cac6fd0e05 0x3c40bf47978916) (w 0x1fee11d872282ff 0x652254c5a10951 0x8b40d0419586a2 0x1ffe247833a8ffb)) (q (w 0x1cb2400c4210f81 0x121c3d948038906 0x201617e87be8f67 0x3fa213c489084d) (w 0x1254002400b8016 0x125624c80fc800b 0x3f224cc49b01f9 0x127c07e449b893a))))))) (q (q (q (q (q (q (w 0x1276256825481fb 0x12d212ac4af04a9 0x135c266449f89aa 0x126626b8498895b) (w 0x126a24ec4d70939 0x132c12a449b8996 0x12be26184b884ab 0x1225ac4c30981)) (q (w 0x130c25840058986 0x3ce07980188963 0x6207cc0f90031 0x3d400c40eb81d6) (w 0x3de07b801881eb 0x6225cc57f0031 0x153400c44c18b1e 0x132e2c980188987))) (q (q (w 0x62266c59f0031 0x14a400c44d58b36 0x14a62d1801889af 0x622a6c5970031) (w 0x4407f401989c2 0x5600a80fe8023 0x1d207fc58101fd 0xd4c1a5407584a6)) (q (w 0x102616f84088697 0x3aa07cc25301f1 0x91425c40eb8afa 0x12e630e84c0848b) (w 0x130a07fc61f01fd 0x188c26544c18ab2 0x132e31784cc8987 0x135a266c62b09a9)))) (q (q (q (w 0x18cc29444d58a66 0x1386313854c89af 0x1ad200cc4ed0031 0x83c25544ed882a) (w 0x65607881948a53 0x1eca299c0cd0f61 0x1084402454d8822 0xbfc17b84b08ab3)) (q (w 0x4400580f68aff 0x163e01b81368b03 0x3f22c9c1ff0dc5 0xb7c1fb457f8afe) (w 0x2043fe42df87e6 0x166e1da847a8b2f 0x8d22cfc3a707ad 0x10f423d45a3838e))) (q (q (w 0x18ae10484968c3b 0x1fc2317c4030fd1 0x4440d846b58576 0x1fa63af83da8f67) (w 0xf723f8c41508f5 0x11ea402c3770eae 0x124c23d4807888a 0x1ec176480980f6)) (q (w 0x84079480b8602 0x16ee20785ba901b 0x131a407c3af08f5 0x1db421648118962) (w 0x12c4264476d846a 0x13141b9439b8736 0x110423d44c98932 0x2056221847a9027))))) (q (q (q (q (w 0x1d1a40bc1730485 0xe942314819836a 0x206e0bb81f0874b 0x1ffa40ec1570481) (w 0x48c1b9481f81b2 0xcc419982688247 0xcce1bc83668663 0x9f6140827d07ad)) (q (w 0xa161ed828507b1 0xe32410c16f07b9 0x6641ff4823868a 0xb420ccc429085e) (w 0x17617582ef00ba 0x48e21481230859 0x20961cf828d0719 0xbb2413c0cf0469))) (q (q (w 0x9cc1b6482987c2 0xa041b442738222 0xadc19f428186da 0x20b60da82349057) (w 0x7d2417c0ab03e1 0x29c0f94831831a 0x115a41ac1331067 0x6140d64425884a)) (q (w 0x20e6209847a906f 0x201241dc16f0485 0xadc19e47d98fb2 0xdd64088374900b) (w 0x118a012c0250225 0x941b348118746 0x63c0d9402586d2 0x20fe1798436907b)))) (q (q (q (w 0xce618e82f50671 0x9fe1b3827f0fcd 0x2106184830704d1 0x10e2421c1d10485) (w 0xa343dc484583a2 0x211e15687aa8f73 0x1f62424c2d507ed 0x2143d9484b83fe)) (q (w 0xe7e1cf82688f67 0x9a2426c3770229 0x73c012484f880e 0xfec37f48518872) (w 0x214e10781ee8dff 0xff20bfc19102fd 0x21421fec4b109a2 0x13440cc485186ee))) (q (q (w 0x5dc0d641998962 0x118c21883d689a3 0x55c11e48558746 0x2166170834690af) (w 0xc9422b485b886a 0x217e0b9823c90bb 0x1a6011806901e5 0xcfa430c125028d)) (q (w 0x11ea431c2a905d2 0x1f2c29548658d8e 0x21a617e833e90cf 0x17623ffc3250ffd) (w 0xadc213486b838e 0x21b609781f4884f 0x16fa1cbc3ab072d 0x10f43aa486f887e)))))) (q (q (q (q (q (w 0x21c63ab81508eab 0x8d2439c15f046d 0x125243ac1c3040a 0x8d243bc15902b6) (w 0x3f20e0c1f90382 0x171a43cc15902b6 0x2ac0f9487b8f62 0x21fe0b5814e90fb)) (q (w 0x22062e883b90b8d 0x54a441c16d02a1 0x2f43d0488582da 0x88c247847a910f) (w 0x7cc03581ee9113 0x179c0c2866680d7 0x149a445c43f0876 0x4ac1c3488d81ae))) (q (q (w 0x223e0808148870f 0x3da3aec75d06d9 0x62c1fb489180ce 0x22561a183649127) (w 0x55244bc10d0361 0xdb244cc0f501e6 0x3543cc489b8226 0x227609a839281ab)) (q (w 0x130a44fc32f0a69 0x57c37148a1820e 0x22963a0867c9147 0x77a1b0c36f06c1) (w 0x40426848a78256 0x22a61bb836889a3 0xe7a455c2090bc1 0xd0c1f4439f8506)))) (q (q (q (w 0x79c1868466915b 0x1b40c583130726 0x22be20083f307e2 0xa6e1c7829b0725) (w 0x22c6022804b09b9 0x22c42ad804109dd 0x22ce15d83d09163 0x22d6117822b0aa1)) (q (w 0xbb245bc48b1055 0x14d245cc0810842 0x22ee2f1855b0146 0x17c42b480a30a85) (w 0xe341ab8580917b 0xfc403682510626 0x9bc15548bf87e6 0xa6c1d4838e9183))) (q (q (w 0xea600584ca8537 0x15e2461c6790022 0x23162f580110016 0x53a112c2250aa1) (w 0x4400580f501e6 0x158c00848c781fe 0x158c00548c98982 0x15d411688c99192)) (q (w 0x232c2b180149197 0x2032465c575045a 0x20360a8814f0066 0x16fa466c1cb1195) (w 0x2312467c22d0452 0x233c11248c5802a 0x153e45a854e844b 0x203245ac0ff01e9))))) (q (q (q (q (w 0x54463406b80d6 0x1ae03581f2901b 0x128636182230941 0x1b0e2b180151191) (w 0x2c00880150af5 0x2140d948c78c0a 0xb7c20548c98216 0x88c46342df87e6)) (q (w 0x2336466840b8d86 0xf641ee829d074d 0x233e15c833c874f 0x89c2ee48d1864a) (w 0x234e1408274844f 0x17fa46ac34506d9 0xda246bc60704de 0x9ac1b648d9868a))) (q (q (w 0x237615c86ce91b7 0x237e15c82c50c89 0x89a0d9c0f30365 0xaec15442278b56) (w 0x1b0618286c08b57 0x1f1a470c39d07b1 0x1df432347c7864a 0x238e20084648efb)) (q (w 0x171a022c0450551 0xe7409b48e584de 0x23a6097839291cf 0x23ae307821f0bb5) (w 0x23b6272821f09d1 0x7ca477c3250a4d 0x8c0a948f18436 0x6c40d68891003e)))) (q (q (q (w 0x23d6379846891e7 0x10d421b828706fd 0xb8412f87ec86ff 0xf421bfc37f068e) (w 0x84443e47ed8762 0x23de107823c90fb 0x1b3a47cc46d067d 0x123c11c48fb890e)) (q (w 0x23fe1bb83d891fb 0x9a2480c39d08c9 0x121c34f49038592 0x180238cc7190cd6) (w 0x6b2374c7930dd2 0x16cc2da4793839a 0x16d615682a88b67 0x2292482c1cd0871))) (q (q (w 0x1462483c65f05f6 0x19a2484c2fb0602 0x2426484852305fa 0x242e32683050a2d) (w 0x1962486c26f06c5 0x18e2484c9091216 0x53a485c51505fa 0x19c0c74035806a)) (q (w 0x54a033c1b1035a 0xb841cf4035806a 0x63e21c83a7086a 0x99c1aa830b0865) (w 0xe7e130835904cf 0x12ec145802d028d 0xe641248339094e 0x122c3f683cf069a)))))))) (q (q (q (q (q (q (q (w 0xadc15382a904da 0x91c1368374805b 0x1de41e7428b869a 0x28c0f043398636) (w 0xedc23d43758402 0xe9e1db86cc8733 0x1a21a5c2530695 0x72c2ba406984a2)) (q (w 0xca620283288977 0xe5a2c9c4830b25 0x542c046cd88fe 0x1bfe23e86fe8b03) (w 0x7023bcc47d10e9 0x122c40241c1843a 0x22ce1d788b290eb 0x1fba1c3c445070d))) (q (q (w 0x11f42dd47ef8e76 0xff61a883fc8b77 0x1f6a3ffc0d90ffd 0x9bc14547db8842) (w 0x1e9623e87a48517 0x115a487c48b101d 0x121c2d144838906 0x2176240885c8b47)) (q (w 0x1f4a110c221028d 0x122c3aa4911843a 0x22561d988948eab 0x1b42489c487067d) (w 0x12243f446d18e3a 0x1ebe24487ae8fd3 0xb23aec4150eb9 0x874425402d8762)))) (q (q (q (w 0x160607f8580843b 0x1e921c3c3b7070d 0xebc35a47a58876 0x202e209880a8d6b) (w 0x22522d1c0dd0b45 0x10743e4484b882e 0x876247821c912b 0x1123ecc48f0fb1)) (q (w 0x2312022c26f0572 0x42c41e48c58bd6 0xb3e16784b0907b 0x1abc1a287d504e9) (w 0xa7614e82ca84eb 0xf741aa880d0ae1 0x192c15c85028fab 0x136c15c8534922b))) (q (q (w 0x137415c855a922f 0xd541ab83d89233 0x192c137868a9237 0x4407f80f2923b) (w 0x24361b8890c923f 0xa061b482810701 0xe3409ac0390269 0x4d44114369871e)) (q (w 0x1bc2f041358e26 0x1c4e3bd846480df 0x18ea490c3770869 0x1b0a15dc4f30576) (w 0x85423342298452 0x4400a88989247 0x249607f88998016 0x2c008801509ad))))) (q (q (q (q (w 0xdb2494c67d124f 0x1dec23348d391a6 0xfe419784668ef7 0x246c406492b885a) (w 0x5c2bc492d82d6 0x241642d8904925f 0x15c2141c2830615 0x7c2185c6c3045e)) (q (w 0x163c0f8493180ca 0x24ce496830a8b1f 0xb7a49ac22f0d85 0xbec2af4937830a) (w 0x19e41fd86809273 0xfec461493b8cfa 0x4400a84d70dd6 0x3e249dc93b0016))) (q (q (w 0xd4c0058011002a 0x24fe00a80f2927b 0x7d24a0c32510e9 0x16040fa4943815e) (w 0x251e0278154928b 0x61441b8023035d 0x252e2c081ae9293 0x21404d494d8046)) (q (w 0xd1e0c28346929f 0x7d24a8c10b02a9 0xc042dd406580ca 0x254e2c081f08b77) (w 0xcea4aac26f0ab5 0x1f7c21c495785f6 0x1d160df874492b3 0x14224adc43b07d1)))) (q (q (q (w 0x2c28d8011002a 0x4842f045098a36 0x8e419e8297027e 0xbd402a8057046e) (w 0xae4247853305f2 0xbd42f0495d8086 0xa5c09f812104f6 0x8dc11c86b3067a)) (q (w 0x156247805500ae 0x54008800b09c1 0x2c07a40578ce2 0x24f416f4121802a) (w 0x161213dc1cd027f 0x18fc00a80110016 0x178611481e2852f 0x8f423283d50869))) (q (q (w 0x25861a1838692bf 0x924b1c1ad0ae9 0x22b4261496586ee 0x67420d817d12ca) (w 0x3fc079893d12c6 0x15c0f785790882 0x2c46180f50ed2 0x160407f80150022)) (q (w 0xfe41ac8401127a 0x229a456c70f12be 0x229e0be84430452 0x229c43fc87f0ae1) (w 0x23140fb876900ae 0x1c4446180f5041e 0x2c079893d0b02 0x108c45280150022)))))) (q (q (q (q (q (w 0x3cc4b188ad01fe 0x442c080150016 0x229e07f8423114a 0x78a456c4010869) (w 0x110c3a5495f888a 0x258e16382688e97 0x1f524b3c26f0f69 0xe5410788c5070e)) (q (w 0x130c1a183d307aa 0x5400584cb06ee 0xd5c2c087110022 0xf4e1ce8057127a) (w 0x231440683870ae1 0x130c1a183d303de 0x3d41ca83d506ee 0x132c1ce805701fe))) (q (q (w 0x1c4400880150016 0xe1e49e83570b02 0x2c07a80f310fd 0xd5c00a80ff0022) (w 0x258442988c487a7 0xf4c0a080250986 0x1c4426580f5070e 0x160400a800b00ae)) (q (w 0xe7449e80ff0022 0x229c0e68357072a 0x107c083819e870f 0x214c462819f8456) (w 0x3d426187111186 0x7342ba81b501ee 0x8ae45380ff127a 0x62c388819f1185)))) (q (q (q (w 0x15d40da81d707a7 0x21fe453893d039a 0x17ac232c20f08c9 0x2c1ac866d10fe) (w 0x2312115c3870456 0xd64336846507a6 0xe1c0da822b0022 0x229c49e81cd0aea)) (q (w 0x74413082668457 0x229c115801506b2 0x24f40e6814112ca 0x24b42b8422b914e) (w 0x17ba115c22b04cf 0x1a1a1c3c4430882 0x1e428b43d3883e 0x106c0d040798102))) (q (q (w 0x2c2c5451782fa 0x6243fc011002a 0x5400584d501ae 0x1ec2e440d78022) (w 0x13ca03cc0790a16 0x62063c0c70196 0x197c43f48a78022 0x5400584c290ff)) (q (w 0x230a4b4c66d0022 0x41c344496b802a 0x12c155496d8bb2 0x25c61dd826f12df) (w 0x6924b9c0810345 0x41c3a249758102 0x25e6061823492ef 0x1cf24bdc3bd0c75))))) (q (q (q (q (w 0x1cd24bec3bd0096 0x204326497f82ba 0x88c36149818abe 0x106c21086569307) (w 0xcec1fc883e930b 0xd54219498788ae 0x1a8c305443386b2 0xedc32146a38f02)) (q (w 0x5a41204781877a 0x94412d87ee9313 0x6141fa47ef84a6 0x9bc1dc82a89317) (w 0x263e18e84b0931b 0x21f2315c2050c55 0xc742594991825e 0xc0c3e249938642))) (q (q (w 0x1f16190898e8607 0xa02033c3df00cd 0x21404c498f821a 0x26561b787ec8133) (w 0xe6a4cbc3250a6d 0x109419d49998586 0x8d418184971326 0xc943aa44258ef2)) (q (w 0x1de621f88888eab 0xb24420862f04d1 0xdd2317c7ab058e 0x62a1bac43f0452) (w 0x123c11b499b80da 0x20fe41f833a933b 0xfd24cfc2850de5 0x8408b49a1861a)))) (q (q (q (w 0x11ec0ec81a08043 0xe7447f41178452 0x1d2e114874a9347 0xf3a4d2c40108cd) (w 0x110c32b43cf875e 0x26a60af8592934f 0xd1409a83d50049 0x26ae3668652826b)) (q (w 0x4a4082810302f1 0x8a41cc4105824e 0x4a61a288ae824f 0x258a0bcc2dd07fd) (w 0x258e14283998652 0x124d6c39d07b6 0xf6a002c049008e 0x1e42ae4047873a))) (q (q (w 0x26be1a288d28093 0x8a42c981590849 0x10960ff843f091e 0x228a4d8c7c510f1) (w 0x209a451c48f03fe 0xb1c48149b3836a 0x77c02f817e9207 0x23ca02fc22903c6)) (q (w 0x103c32b417f806a 0x269414383308caf 0x1b82143c707115a 0xb6c1ff433183ee) (w 0xf72479c42b085e 0x10e24dac3790592 0xdee0e7837b0612 0x1c1a213c15f084d))))))) (q (q (q (q (q (q (w 0x61c42449b785e6 0x63e0c783d89093 0x183c325815d0f09 0x1e160de823487b3) (w 0x23ae30785db11d6 0xcec17d88cf0c91 0x104c20c869a9373 0x1d6c0bb84ec9377)) (q (w 0x13b60a98101037a 0x13b44dec7b10bf9 0x1922276c4a110f6 0x2ac27687b18f62) (w 0x241c49344ed817a 0x3a437484ed05f6 0x165c0bb875a89db 0xf740de877e924f))) (q (q (w 0xae446f85fd0b8e 0x26fe374833f055a 0x1ec24e0c2b90c91 0x26fe36386e9137e) (w 0x6dc0dc816301f9 0x1524e1c235046e 0x824102849702ca 0xcf44c987c51386)) (q (w 0x15b44e0c9c1040b 0x19ec2d0860d0d3e 0xbec17c86f50c62 0x2f4276803f137e) (w 0x1d9a4e2c4a10dd2 0x1ae40a349c782ba 0x1ba443d46b9846e 0x27244e389bc9393)))) (q (q (q (w 0x1ba43d884a10dd2 0x6dc0dc88aa9393 0x81439a86e1057e 0x15b40ae80411157) (w 0x19ec2d0860d0d3e 0xbe417a86f50c62 0x27142b889c905f6 0x271625086e9017a)) (q (w 0x128443d87671379 0x19223b3c7b102ae 0x15b4455887b8086 0x19ec2d0860d0d3e) (w 0xbe417a86f50c62 0x27140ab876705f6 0x22ae37480bd0942 0x5fe006810b02fd))) (q (q (w 0x29e09680a71289 0xa5a419c12d1065 0x26f619f89458572 0x26f2198c3311065) (w 0x29c26b48338dd2 0x113c37049bd82fe 0xcf415482e908f6 0x10432482b9077a)) (q (w 0x241c4de857102ba 0x26f64c182fb0ada 0x1d0c35d833109ad 0x15b44de817102ae) (w 0x20cc17d860d0d3e 0x2f407488ab0e86 0x114419d48338dd2 0x6f4228c42d046a))))) (q (q (q (q (w 0x2f427288ed1157 0x104c27485030dd2 0x29c00c48ed85f6 0x13fa053c4f702fe) (w 0x229a0bfc8370e5a 0xef427b817f129a 0x29e27780a709c6 0x1d0c35d83310031)) (q (w 0x260c053817102ae 0x13a405e84dd01d2 0x140420988ed0e86 0x29e37488330a06) (w 0x1ba40bfc767137d 0x54c08089728663 0x18c44e04153836a 0x1d7a271c5a10cf6))) (q (q (w 0x54c2d94833836a 0x138c01f88330082 0xbec17c86f50ada 0x1b1c46686e90662) (w 0xbec41989be82a7 0x233437481530d3e 0x183417d817e82a7 0x29c37480bd02a6)) (q (w 0x5fe476850082a7 0x24ec216415382a6 0x2f40da84508663 0x20ce35585708b67) (w 0x6ca2d9c6e90b65 0x3fc00a800b0022 0x1d7c40641b38b02 0x16cc4198681036a)))) (q (q (q (w 0x1ba405e841305f6 0x16ce4638929036a 0x104c17d89370661 0xcc60da8929127a) (w 0x16ce05388cd0b65 0x54c2d984f70365 0x219a053c0a7011e 0x14aa0a9c2fb1156)) (q (w 0x114417d81bd0ffe 0xbec25086c70dd2 0x1d7e10d81f08b67 0xf240ab83dd0d31) (w 0xab4217823906de 0x176c0de8833867e 0x1ba417d85b310cf 0x24a42d9c4a10d8e))) (q (q (w 0x2f405380df1157 0x14bc17d87ca91db 0x219a4a6c60f0c1a 0x54e25082fb02a6) (w 0x1ba405e88ed1299 0x250a433c0a701be 0x1354476c12d0b02 0x1aec3a187ff0a7a)) (q (w 0x1a0447686ea937b 0x1aec3a182fb137a 0x4b4026887091db 0x1a7c2a384d70416) (w 0x1d0c37486bb11da 0x4043a748719306 0x15123a7c1ad03ea 0x1d3c0c288ed8e5a)))))) (q (q (q (q (q (w 0x1ba429a804b077a 0x252447649bd8ae2 0x2bc29a84d5077a 0x1ba429389bd0826) (w 0x260c43885710e86 0x23b617d87ff0826 0x1d3a478c13311e1 0x192c02583bd0b02)) (q (w 0x1a044c188710ae2 0x1a4a4dec8ed0ade 0x11ec1a484410726 0x6bc0d881ed0222) (w 0xef44a480850d3a 0x2bc18b864b0dd6 0x1ba420988ed137a 0x260c43885710e86))) (q (q (w 0x1a441db861c91db 0x20dc4a480f30f86 0x1f0e34f86330ae2 0xede34883b71005) (w 0x44434483bb1005 0xeda401c0850362 0x1a6c40184d711e2 0x15c43a186e90f86)) (q (w 0x23b434f898310e2 0x19221dbc0bd01be 0x26ec0c2874f0096 0x21c42b883b708f2) (w 0x37c476856d1306 0x2bc07943b7817a 0x1f0e31988371292 0xcc017875700b5)))) (q (q (q (w 0x21419e84d7055a 0xbe4c180bd011a 0xe4c137884b0d21 0xc5c34483490c92) (w 0x40434d84d70222 0x6bc0d881ed015e 0x82c1db87c3005e 0x23b434f8547064a)) (q (w 0x1d0c06f86e9017a 0x1ba405e8867129a 0xce05380df005f 0x23340da86e908a1) (w 0x1ba44a682fb0826 0x16c419860e80b7 0x6d4374841305f6 0x1d1c2a3405b919a))) (q (q (w 0x16c306808d8d3e 0xcc0da88cd03db 0x21fc05e80a701be 0x139415c85c68067) (w 0x1f142cc80fc814f 0xe541a7813d07b6 0x9dc1fe83b788aa 0xbbc15683c30496)) (q (w 0xc840ab833f1172 0xbc2228c081063a 0x16623abc2470496 0xecc07e859106ee) (w 0xf043ab839b0f8a 0xfe422a834f027a 0xbcc17c84370872 0x15d404081b708a2))))) (q (q (q (q (w 0x4744c38321063a 0x11462118889046e 0x164607880ed0349 0x127c00d835f04e1) (w 0xd441f284a7034a 0xf0c1518277076e 0xcfc45c82ef055a 0x1d5c0ab831d0642)) (q (w 0x3c41f443b78102 0x264c1cd8497070a 0x11541a7813d0782 0xbcc17c843707f2) (w 0x2040db8757076e 0xc7411b8575023a 0x11444c388890642 0x4bc2b84385904e))) (q (q (w 0x1e7c0ae8220876f 0x13942e9812f0ae2 0x5742b84221824a 0xf0633784f5025e) (w 0x21e41dbc3b709f5 0x12f416880031386 0xc7413b87c5094e 0x22e4177833f0642)) (q (w 0x6dc04087570676 0xe11b83c1046a 0x4f41e382950735 0xeda09ec45b067a) (w 0x125a13bc15902c6 0x4f44c982770b22 0xbe417a843707f2 0x6dc1e0800305e6)))) (q (q (q (w 0x1d5c11b8235023a 0x10f421d82210102 0x7c40fb838508ea 0x1602001c98303ea) (w 0x574370411d8e82 0xe08e80028443 0xa13bc0a70679 0x1ba401980bd01be)) (q (w 0xc8608e80328007 0xbe417a82bf0965 0x2ac0014385867a 0x99401e40038d86) (w 0x7cc05d80310b02 0x2f4055875b0eb2 0xc0da80931306 0x218a001c0df0dd2))) (q (q (w 0x11e405385c70086 0x1544018c42109ca 0x2f400180938842 0xe2d380df0dd2) (w 0x106434387b30995 0x73c08e40a7883a 0x21400888b4876f 0x2ac1db81f5035e)) (q (w 0xcc0e787430e82 0x100c03140038006 0x175a04dc4370136 0x261a1e0c4210832) (w 0x86c0f743c78416 0xf963a0800a8437 0xd3e22d834f0279 0xfa61fb83e501f1))))))))) (q (q (q (q (q (q (q (q (w 0x261c10583e509a9 0x100e00584d487cb 0xf963a083e5064a 0xf94228c43b1185) (w 0xdc18a80ad07d2 0x114a01bc6e90436 0xed415784370736 0xbcc17c82f5075e)) (q (w 0x1d5c19d853b0a6a 0xcf44c3820b0412 0xda104c08108f6 0xc01980bd0642) (w 0xbcc38a84388643 0x169a1cdc33b10ea 0x1d1c29543218642 0x1d1c29e840287cb))) (q (q (w 0xfa62d380af015a 0xc05e8321036a 0x4b426a43219306 0x108411182088807) (w 0x1ff411981468413 0x4bc2b884538096 0x88c0fb81f3024a 0xbd41fe813c88ab)) (q (w 0xcf419d82b3055e 0x1e6c0db813d846e 0x14ec29a854108aa 0x20421082230a62) (w 0x10f423a875f02ee 0x10dc1fc834e87fb 0xcec17982f905ea 0x82c1a7c757046e)))) (q (q (q (w 0x82421e83fd08ab 0x1084111842307be 0x11542a243fd8102 0xff4104843d0876) (w 0x82604084210446 0x15c4399816d0c5d 0xef4080853f0a86 0x11ec0d283b9075e)) (q (w 0x204210875f02ee 0xe2447f43fd8e82 0x15042b888d302da 0xef4080853f0a86) (w 0x6941dc83af076a 0x1b418c853508f6 0x1d7c0c681770012 0x14d41fe80810842))) (q (q (w 0xff609789468713 0x57c29f862f0a85 0x55c1fe8571020e 0x340d282370202) (w 0x23c40bb818909aa 0x108411186e90ebe 0x113c2a085450102 0xc941c4843d0876)) (q (w 0xc8437480bd0412 0x1d0400180e90446 0xc941e342098066 0x88c1a743898a56) (w 0xfb41f788be878f 0x2104146831907db 0x9c1e380770136 0x23c40c485c5001a))))) (q (q (q (q (w 0x82c19287410ebe 0x10f42e984730a56 0x1ba41c4843b0bae 0xc8401980bd0412) (w 0x165a04dc00301d2 0x8260bb81898842 0x26c0da875f07ca 0xc8400180bd0446)) (q (w 0x10d41fc885c8137 0x19043ec86448643 0x1ca21e3c3bb0762 0x82c23d87050fb2) (w 0x1ba4210821f0a4e 0xef41e3421f817a 0x26e04d86c2878f 0xf96040842108a5))) (q (q (w 0x9b613682f905dd 0xdfa04dc09b0b4d 0xdfe3a0810d1106 0x29c1f7c7b70ae1) (w 0x14d426a89490d76 0x73c4c344538e86 0x2bc229820b064a 0x1ba405e8983039e)) (q (w 0x1d0c35d840288a7 0x11560c2875e8807 0x116e34387d90d29 0xb9c07b8027129d) (w 0x1d0c21b834704b6 0x10641f74027839e 0x7cc29a85450806 0xb9e37481f70416)))) (q (q (q (w 0x13541da88f10a81 0xdfc0aa43ef8a6a 0x130a1bfc04d025a 0x9c1dc8091112e) (w 0x15c435d837f0b0a 0x73c3a180bd078e 0x191c43a845a804f 0x9c23d841d0832)) (q (w 0x1aec2b84027817a 0x14d43a183bd07de 0xc942a2841908f6 0x1ba417380e9004e) (w 0x114c3af8455039e 0x252426a40279306 0x6141d442e78a8a 0xdfe0e787430e82))) (q (q (w 0x6bc03b8325069d 0x2bc173820b06fe 0x73c3a186e9017a 0x10ec21e847308ee) (w 0x16043af4027804e 0x73c3a0802705cf 0x2bc00586ea804f 0x9c0e787430e82)) (q (w 0x26c0e7874105ce 0x21fc46380330006 0xddc3ef88448007 0x14d43208645064a) (w 0x11ec1de83bb0762 0x9c3db864a804f 0x472013c5710062 0x16f4406403383a2)))))) (q (q (q (q (q (w 0xcea173c3af0137 0xc944dc437f8dea 0x1edc29a864b09de 0x14021f7c6c70753) (w 0x100e4dc833b05f6 0x114e1da83ab0c89 0x11562a389170d9d 0xc9434f89150d9d)) (q (w 0x2f422ac40308aa 0x1c6407280e108b7 0x237c27d40338066 0x7bc387812f08a6) (w 0x261c23d81f7067a 0x127c48a833c893f 0x17441bb85d4893f 0x39405e849e894f))) (q (q (w 0x5ac406449f83a2 0x14d423d83af0a86 0x11ea298c423114a 0x14c4192864b05ce) (w 0x9c0a08031093e 0x229407280e1017a 0x9e01981d10846 0x94c39e8157031d)) (q (w 0x9ac1b583670202 0x114154868b0e2a 0x2294020864b122a 0xce34c85030846) (w 0x122c019809b0ae1 0x39401384710902 0x1b0c0e88423114a 0x1c641f78570804f)))) (q (q (q (w 0x9c38c845a8067 0x13f2013c0e501c2 0x10646f84ef056e 0xddc32082b909f1) (w 0xcec17988450082 0x9bc14b4045867a 0x41c422836f06c6 0x9dc19d804505e6)) (q (w 0x1040b587d4808b 0x1142b8833d055a 0x116239847508da 0xbcc1a2870906d9) (w 0xaa419f853f04d6 0x15042a28043131a 0xc9426d89170a6a 0x11d4236843d0876))) (q (q (w 0x38405e80450b4e 0x26e0e8802701ca 0x23bc26e88cf0ab5 0x38405e809b0ade) (w 0x26e013846d01ca 0x9c04d846d08b5 0x9e46580e501c2 0x247a04dc1cb0239)) (q (w 0x26c0d781ad010a 0x9c0e587410e86 0xeec320418f8006 0xee43364277877a) (w 0xd5430f863f0fce 0x1152173c35304c2 0x2f40c783638e32 0xe00180e501c2))))) (q (q (q (q (w 0xd9414481250fad 0x41c13789710296 0xc43f418f8842 0xd964ab860c8007) (w 0x13b43b382fb0c91 0xc18d88cf007e 0x138a1f7c0bd0dd2 0x165c0de87b105f2)) (q (w 0x128437480bd07de 0x18ac1c242f98d8e 0x18c433d85a10f62 0x8842cb81bd0372) (w 0x233c2fe82f90ae2 0x1ba4001831b017a 0xc6c05e837f0d8e 0x47400181770dd2))) (q (q (w 0x2040de81a085f3 0x1b1c30785db0d3e 0x5dc250811d05f2 0x25320bfc11d02fe) (w 0x4740bf80df1156 0x25320bfc0bd0dd2 0x156a17cc6e90b66 0x5fc361437f877a)) (q (w 0x2d405981f082ff 0x10dc17988868167 0xc440f887910dd2 0x2d6001817f0166) (w 0x4bc34883b51111 0x1a6c21d87b70ae2 0x253425082f90c92 0x1a7a17cc6c70dd2)))) (q (q (q (w 0x253436382f902a6 0x7d437480bd016a 0xc440f8879107ea 0xc0bf80b3061a) (w 0x87c3a88482816b 0x15bc2aa85510876 0x1e441fa80b50ad6 0xc3418881f103ee)) (q (w 0xc18d817f0166 0x5fe21e85da816b 0x2d40da82090ae9 0x2cc188875e816b) (w 0x1b0c00180b50167 0x87e1728346816b 0xc6c05e81cf107d 0xc05a821f0dd2))) (q (q (w 0x1ba418d8402816b 0x2d405e800301be 0x87c01780e8843f 0x6d40f6402f816a) (w 0x2d410f80bd005e 0xbc4c18364805f 0xc18d80bd016a 0xe00180b30dd2)) (q (w 0x39405e809b06c5 0xbe001802701c2 0x6b4048870906c5 0x9c0e5802f035e) (w 0x2f400180e101ca 0x10742e8400390fe 0x22dc2ea402f8842 0xef41d886448137))))))) (q (q (q (q (q (q (w 0x19144b886848167 0x1d84435850a816b 0x1d843c1850e83db 0x1e403e8506843f) (w 0xbe63c0847a80fb 0xddc21c43478ae2 0x3fc008812086c7 0x2ec1d0803c8243)) (q (w 0x6340078071026e 0x160201ec9a508d2 0x24f438840bb8866 0xe161dd877286cb) (w 0x13721f7c1bd0b2d 0x1a42201c56d138e 0x1e5a22dc697073a 0x1cec33c448385f6))) (q (q (w 0x128643081ee893f 0x844055803d03e1 0xf6074887d065e 0xe741eb805911c1) (w 0xeec059864106ee 0x160202cc3bd0f02 0x9bc42544e386ae 0x142e129884089db)) (q (w 0x2ec39d853187e2 0x10043c7830d0656 0x190c22086468b23 0x11ec47c82b70b67) (w 0x15c41a5889b016a 0xf5c14680090782 0xc6421882890532 0x1d0442086f308c6)))) (q (q (q (w 0xc2418380950b72 0x2b403680bb05e6 0x16440c68009002e 0xf402c80bd09c6) (w 0x7ba036c0030ae2 0x204c34a40958b1e 0x210205ac3c10d1a 0x26cc14cc43701fe)) (q (w 0x117443980b50746 0xd5c2b8809503ee 0xc1e09081ee816b 0x6d414c443186ae) (w 0x10c40fb845d046a 0xd5c1b280b50742 0x15c401e8059017a 0x7c205ac06d0006))) (q (q (w 0x1e3a1d0c4690622 0x25aa218c4011342 0x11ec22084638cf2 0xe3a271c3c100ae) (w 0x1bb22c7c93d0242 0x24f42c7838d061e 0x1b405a843109c6 0xc2b8803d00b2)) (q (w 0x1f7201ec87f118e 0xf4361406d82be 0xec41ce8644807b 0x11ea05ac3bd0f02) (w 0x10419f45918b66 0x16e6020833c8b67 0x11a2dec93d115d 0x123c463461f855a))))) (q (q (q (q (w 0xf601e862b90fe 0xc6401c838b026d 0x119c0f884690812 0x21f419782110156) (w 0xf9c1fc87888717 0x5dc45c842d059a 0x6f417d81a108f6 0x156c2e386490102)) (q (w 0x1b434b46798d8e 0x1c1615b88f88d9f 0xbec36388650d52 0x1754382847a8d53) (w 0x119c382c1f70f0a 0x1b1c18886a907f2 0x165c2b446a985f6 0x1752384c1bd0d7e))) (q (q (w 0x7c40bb8709084e 0x109e17d86a90e0a 0x1b3e1ca86c70d9e 0x1c1617d83110ef5) (w 0x1e8423384090631 0xe60f981370072 0xbec36381bd0e0a 0x2c2e24409812a)) (q (w 0x102401c80af015a 0x1aca01cc2fb012a 0x1e142ba4409855a 0xe74494803903ee) (w 0xd5c05a86790d9e 0xc6c3c640398ae2 0x1a5c0af88750dc2 0x2cc33c84270ada)))) (q (q (q (w 0xef414b44278d8e 0x1c4c0fb878488cf 0xf6a367c2fb037a 0x1b3c2ba44098812) (w 0x1b1c05e80391252 0x66407d83728e0b 0x131409183e107fe 0xabc12a849d099e)) (q (w 0xcec16c826f056e 0x1edc45c82ef067e 0x1704040830305f6 0x17e42aa85fd0c1a) (w 0x111c05e87050c06 0x239a07dc6c70ae2 0x7dc1d081ef0e1a 0x5dc0af8665046a))) (q (q (w 0x1bdc04087fd0e6a 0x3ec2af86010b96 0x2f401e871f0d8e 0x252a01ec5710006) (w 0x160404a40fb8122 0xe8604881b286e7 0x441f0c0f30359 0x160407f83ff8016)) (q (w 0xf40e787430e82 0x180e38089528bf3 0xe74382c44109c1 0x104c26684cb08f6) (w 0x3e426b806d0f46 0x2d44a580850b0a 0xc540578469072a 0x1b638087430622)))))) (q (q (q (q (q (w 0x26ec2c281330b21 0x15c403686028267 0x11ec38284ca80db 0xef43d183930826) (w 0x1fe42c280f909ae 0x2bc18b81eb03d2 0x12c3a744d7862a 0xa5c382c6c30b23)) (q (w 0x11043384709830a 0x230c1ab838f08f6 0x1c3e4dd81b3127a 0x132c26184ed09c1) (w 0x79c3a1870e89db 0x234c137866c8e1f 0x160449e89070e4a 0x1ca617d87c88e4b))) (q (q (w 0x2140d5c1ab0e49 0x26ec14b870f00ee 0x7d438281328e4b 0x119c38487250ff2) (w 0xc2b8806d09ae 0x17e438f88c70e86 0x6ca099c87f007a 0x8d446347058e02)) (q (w 0x23c38281f70e13 0x17e438f8133036a 0x16b400180bd007a 0x23e09081f4807b) (w 0x7dc11041338b02 0xf601e85868b5b 0x57c15b83391009 0xc8c18f84b28673)))) (q (q (q (w 0xede1db85908967 0x71424b83030965 0x8dc10182070472 0x21e418184b08bf3) (w 0x1c9618f83230406 0x179c399c1ff0441 0x15239dc66b09e6 0x76c0a34747836e)) (q (w 0x1b8a3a8c2210e9f 0x50e23a81e30286 0x192a1a0c3410f0d 0x1cce2f184ef0e66) (w 0x20415c826d0409 0x177c2f484e70bee 0x882102c5bf0aee 0x10fc28183d903b6))) (q (q (w 0x1ccc10283bd0f6e 0x161c39d88b10062 0x10fc3db42058dd2 0x15bc210891087b3) (w 0x8142a9837f0aa2 0xdfe2c380bd0dd2 0xae40ae874712fd 0x15dc2ef85e909ce)) (q (w 0x16fc2f386e70bc6 0x16b423447339162 0x2d61de80b509de 0x13e22d6c15d0ea1) (w 0x13ec27f818f0252 0x111422185ad09de 0x175239dc8b108f6 0x26943b781f710e6))))) (q (q (q (q (w 0x110c2e985d70802 0xc439d847b088a 0x1cea3a3c32f016a 0x2d43a385cb0842) (w 0x9ac2da4747865e 0xddc1b586630dae 0x4040838661074e 0x13cc332815d0e7a)) (q (w 0x123c246863b0b96 0x22c4399874708e2 0xdfc2c380bd01d2 0xf42b882270d86) (w 0x10f440c834e86ff 0xef4192820b08f6 0x17dc29684210102 0xd3e2df85e30aa6))) (q (q (w 0x192c29a8325078d 0x1f4c32543c7877a 0x1a2c4da82748b6b 0x1a7434c818f0e2a) (w 0x110c0ab815f0d26 0x1edc370843f088a 0x15ba36bc4210096 0x10842da86d70fa6)) (q (w 0xe223a8c72b078e 0x176c295843f1032 0x25621a7c34f0ea2 0x125c2f684b306ee) (w 0x1cd40818107036a 0x17a42ef85770e7a 0xcf442385ec8713 0x125c4b984b3020e)))) (q (q (q (w 0xe240ab815b0466 0x80c10383390be2 0x17a42ef857703ee 0x12c210808104da) (w 0xcf417a87d08673 0x6dc24b84b30676 0x1b8411a815902b6 0x1084040826d0672)) (q (w 0x15dc2ef85e90a5a 0xce62df85e30aa6 0x6d421a83410c81 0x8d42008129115e) (w 0x111422186430c8e 0xd0629a81fd08f6 0x7660ed81d907c9 0x63c3e089b70d1d))) (q (q (w 0x63e025842104de 0x1a34347862f0d05 0xb1c28541db8c4e 0x1a1c02388af0e0e) (w 0x268c34a43898d0a 0x76c094c3890252 0x6d43a0818f0713 0x1b8411a815702be)) (q (w 0x1edc222844303b2 0x63e36184210682 0x4a402382ad1319 0x173c22284430ba6) (w 0x4ac1c441298baa 0x22240f1841d0832 0x55c0af81b50252 0x7f405186e3046a)))))))) (q (q (q (q (q (q (q (w 0x171c2a8852b0096 0x16419c818f0b9e 0x37c2b880bd069e 0x63c0fe86d680b3) (w 0x157c2f38539077a 0x2f402c863b0b96 0x10c202cc0df0ae2 0x7841ce866702ee)) (q (w 0x178409586630e96 0x14e433281fd0146 0x123c24685cb0abe 0x16423686e90dce) (w 0x89c2b8837f01be 0x1e1202cc03d0b0e 0x16b4277850103b2 0x14ca1a0c8b108f6))) (q (q (w 0x172c2e384e50dea 0x3a419780b50682 0x1c7c05e82050e66 0x100a05ac5870d8e) (w 0x15c405a8551017a 0x16438f803d044e 0x154c0fe8784816b 0xd06293856d0aa2)) (q (w 0x10b445c80610329 0x1cd42cb815902b6 0x17d43db82fb037a 0x22ec0a141958bc6) (w 0x23ac34f437f8cf2 0x1cac1bf87b7087e 0xdfa1c4c6c7032a 0x11a1bfc53503fa)))) (q (q (q (w 0x1a4422d869b12c6 0x6f42fd88a50d2e 0x55c0af8235036a 0x110c0ec84450dc2) (w 0xe241bf83bd0f6e 0x8d20cac6c7032a 0x1bdc2f383bd022e 0x1c7c04081950c76)) (q (w 0x125c25941178d8e 0xcec0e281c302b2 0x7f418182350dc6 0x16fc2ec86f50a56) (w 0x15cc2e185cb0b8e 0x1c7c2c381170b9a 0x1c7c05a80df0682 0x89c2b880bd00b2))) (q (q (w 0x231202cc8c7007a 0x46c0e440b5807a 0x8e40a48203040e 0x16043f04117846e) (w 0x1d0421c83770237 0x10044904195839e 0xd0620c881483b3 0x10e21bfc43f130d)) (q (w 0x2cc320837701f6 0x73c3a083bd0776 0x192c4ae85028713 0x7e431a867f0b4a) (w 0x100e05e86e303fe 0xdec3d5829d11fd 0x140c3e9841d09f2 0x100c0ab840d02ba))))) (q (q (q (q (w 0x100e39586e2853b 0xc9420e821d0c81 0x192c2da85350c8a 0x1a641928986843b) (w 0x261c1cd44318a86 0x4ac13a86268737 0x17c1bd83770c5e 0x67429d853f0a8a)) (q (w 0x76a02fc1cf0e82 0x1a74095837b04ea 0xc940f1868b0e2a 0x8d41cd805f0146) (w 0x10c439581cf0e82 0x1cac23d841d0832 0x8740ad815902ae 0x8760e7840302be))) (q (q (w 0x8741cdc43f0b4d 0x2f414e80df0807 0x257214ec5710712 0x13fc2ce862d0cee) (w 0x7dc0fc89a50c8e 0x652218c6e30682 0xcbc218840d01f6 0x73c3a080bd01d2)) (q (w 0x2d414e85710712 0xf4113858700b2 0xc34195853081f7 0x1cc44d287070802) (w 0x1d04371834103ee 0x18bc3234195839e 0x184c20e84190c82 0xe7418487ea8863)))) (q (q (q (w 0xc2632386430e0e 0x10c423d8443088a 0x1d0402586130c8a 0x1c42218c15f02ae) (w 0x1a1434a868d068a 0x107420c812b02ee 0x7f444481e303c2 0x1cc221ac543117a)) (q (w 0x23820ecc72f03b2 0x76c0d687f9109a 0x78c0f0812b02ee 0x1d0411a805f0146) (w 0x10640ec805f839e 0x15c421a847b083a 0xe8438341d9839e 0x76e0e787410d2a))) (q (q (w 0xa62184c6130611 0xcec156831b10aa 0x1c1c20082f30d66 0xa660e78741017a) (w 0x23fc156898d0d0d 0xa64347839d008e 0x110c22281db0612 0x5640ad843103b2)) (q (w 0x37c0ca815702be 0x2f41c4829d01f6 0xf42c382270ae2 0x2d402c81cf0e82) (w 0x6440e440b58d86 0x14e405181e1046a 0x5740ad84f301be 0x10fc0ff86e302b2)))))) (q (q (q (q (q (w 0x19740ce80bd0116 0xa1c33340fb8b12 0x574371834103ee 0x1d0405e84f301d2) (w 0x106402f40e98c36 0x210202fc47b083a 0x198c3838047058e 0x17c22184450cce)) (q (w 0x57c0ac815b0cca 0x14e40fe86e302ae 0x3ec33580e901be 0x15c405e863b077a) (w 0x1d042118587044e 0x179c30d8059039e 0x2d42af803d016a 0x139c15c86b280bf))) (q (q (w 0x125c259833a816b 0x80c10381c501d3 0xcea07dc2370472 0x3a20e4c2fb0e4a) (w 0x724074c2350386 0x14b407d815902b6 0xbec18180b501be 0x15dc2ef85e90bc6)) (q (w 0x2d62c380bd0bea 0x50a07dc4670ae1 0x14d445d814383fa 0x14044ae86488393) (w 0x7e4318867b0b42 0xa1e3a7888883b7 0x1b8c45881db0826 0x104c3db41db817a)))) (q (q (q (w 0x11c15689128533 0xa6422284fb053b 0x13bc17d84250a06 0x13ac26f84f50a02) (w 0x55c0ae815b081a 0x2d42c380bd03b6 0xf42b8822700be 0x12c14341db81f6)) (q (w 0x7f42a385350826 0xc262c9864a858f 0x2382163c2c7046d 0x11ec22285410efe) (w 0x151c2a1841305f6 0x55c39581fd0466 0xca43fb434182be 0x116c3488391050a))) (q (q (w 0x110c22281250d36 0xdd40f081dd0d3e 0x28c11a84a90322 0x19f431985470d2e) (w 0x3a618180e88323 0x19fc2d2864b0a92 0x190a1c4c2fb0c6a 0x15021d0c645008e)) (q (w 0x172023c543008e 0x21e425e84b1048e 0xd34214405d90ee 0x28c0ee442586a2) (w 0x109402e80ef01e2 0xe841818047063e 0x1acc0e182ad0526 0x57c0ab82350676))))) (q (q (q (q (w 0x11141c482fb0826 0x64441c843f0886 0x57c0ac815b0682 0x76c06f82c702ae) (w 0x2f404580b501f6 0xf42c382270ae2 0x11e02f8059033a 0x12c1de874f08f5)) (q (w 0x198a02cc0bd046e 0x11143358667135a 0x13cc23d843f0886 0x55c0af815d0cca) (w 0x179c31d83bd00b2 0x11c32f861b0df2 0x17c01e82270ae2 0x15b446e84dc808f))) (q (q (w 0x17c023855b017a 0x1e6429340598b0e 0x154c05e805901be 0xe6202cc03d008e) (w 0x3a202ec39d0592 0x155c2b081fd05f6 0x37c293856d0a96 0x5640ae815b09ba)) (q (w 0x2f42ad855300b2 0xf42c382270ae2 0x11c2af804700be 0xf4247887e807b) (w 0x11e17d8532807b 0x231a02cc39d0b1d 0x223c0d8403d807a 0x2d62c0836480bf)))) (q (q (q (w 0x37e067848f0dc1 0xbd419d40e982ba 0xafc16184b30962 0x6e402a849701fa) (w 0x8844bf8203040e 0x13bc29a85c702ba 0x18442c1863d1162 0x33c24782230c72)) (q (w 0x94c126836681df 0xcdc4ca843881e3 0x82c325419185e6 0x1a420dcc535078e) (w 0x18a0edc65311da 0x18e04e809705c6 0x25e05780ad0b09 0x7763a080ab0265))) (q (q (w 0x88c2ba8421124d 0x6d42c380cf091e 0x4f20eec0ab03ba 0x1a7c0db80df1362) (w 0x9b4318867b0b42 0x2041f7859707ca 0xef4067848f0446 0x89e11181468407)) (q (w 0x123c119844b0859 0x21e43e2833a858f 0x1ea2164c0cf091e 0xb1c164c2c90386) (w 0x17643db8303044e 0x15cc2e185db0dea 0xf7c1c182030b9a 0x5dc0c68125026e))))))) (q (q (q (q (q (q (w 0x33c24781f103e6 0x88c2b8804b077a 0x1c1c586c90156 0x1f1409e418d8012) (w 0x1a7c43c843b087a 0x6f40db867b0b42 0x9b43708757046a 0x123c11180810f6e)) (q (w 0xc0c164413d819e 0x176c37a85d901be 0x4f42e685730b86 0x33c247818d03ee) (w 0xe2c36482230ae2 0x5dc1198596831b 0x4f40fb81f10d72 0xef4067848f0446))) (q (q (w 0x20d436941b78096 0xb2406f41f383e2 0x174c3f781f303ee 0xc0c21d843d0bae) (w 0x176c37a85d90f6e 0x6dc2e685730b86 0x15c4067848f031a 0xe2c36480ab0446)) (q (w 0x63614b858703ba 0xeda0dbc8a50b01 0x2ac0eec3bd039e 0x1a6a0f9c2230ae2) (w 0x11ec21d844f12ae 0x33c247822301be 0x19d2101c9bb077a 0x55c0af85811236)))) (q (q (q (w 0xef42c881850406 0x230a101c5a70446 0x15c41de89290f4a 0x7c40c281830b4e) (w 0x89e11180ab0716 0x89c0fb87a91251 0x88c2b88203036a 0x161c1c580ab019e)) (q (w 0x63614b818d03e6 0x1aac02a8197046d 0x18d42d2867f02ba 0x123c1118503122a) (w 0x229a02ac04b019e 0xda0cbc00b002a 0xde0678447023a 0x7ce0f581e90435))) (q (q (w 0x24f41c9871109c5 0x7ac0f9848f0446 0xc5c1de870303d2 0x63414b80370ae2) (w 0x22b415b84a6806f 0xf04431841d0bb6 0xdc09941e98842 0x12ac1f440378e82)) (q (w 0x123c111823503ee 0x165c2ba41eb819e 0x1d620f9c1f102ee 0x80e067848f0446) (w 0xbc43188470ba9 0x7cc0ab815f0842 0x6d40f582030472 0xef4067848f006e))))) (q (q (q (q (w 0xa5c11185710096 0x1a7a01bc587031a 0x54c09e85470416 0x24a209ec0cf091e) (w 0x15c409e80390d9e 0x4f6067848f0446 0x17e415680390ea5 0xcec35981530d52)) (q (w 0x170c29586f50bb2 0x123c09e85cd0ae6 0x88c2b883bd019e 0xdc364818d052e) (w 0x109c0ab840883d7 0x17640a980390d72 0x123c0f5813d0dea 0x15c402583bd019e))) (q (q (w 0x1b240c682970446 0x45a01bc587006e 0x3ac25c803982ba 0x18a09ec4d50032) (w 0x2143fc81b1003a 0x18e10580e8803b 0x110437586df09c1 0x132c26688890876)) (q (w 0x45c3d1815f014e 0x135407584b901f2 0x22c18a80af062e 0x674067848f0446) (w 0xcd418c40eb8e86 0x94412d824f04b2 0x88c0ee857082a7 0x108c0e7801d01d6)))) (q (q (q (w 0x15c402583bd007a 0x77601b818d052e 0x33c476801d01d5 0x6d402d808c81d7) (w 0x88c247845501d6 0x135c036408d819e 0x2b424782230ae2 0x1c140d4830681d7)) (q (w 0x3ac0da823503ee 0xf4188808d0dda 0x12c1de80cf091e 0x1152046c2230ae2) (w 0x1a7a075c0cf091e 0x3ac47681db0c3a 0x61407b89bb11e2 0xf43a1801d0b22))) (q (q (w 0x15c41de80cf091e 0x77404681530446 0x3ae14b818d006e 0x151c34f820b104d) (w 0x123c07581b500b6 0x6340ee8223019e 0x1c3c03b81aa80b7 0x16440c289bb00da)) (q (w 0x15c41de848f003a 0x1d64301406d8446 0x23402d806d036a 0x33c247803d03ba) (w 0xdc0c682970446 0x259426140378b0e 0x2c00a893d0022 0x274005808880b7)))))) (q (q (q (q (w 0x10dc20382690052 0x7fc36b40299082 0x22649e83f680db 0x2104134837d0871) (w 0x171445084ec811b 0x93c44e88931136 0x9441268013002e 0x2762b88253001a)) (q (w 0x15d205cc2170171 0x8142d388c500da 0xa5c2b883bd019e 0x88c24780370b0e) (w 0x88c3a3873280db 0x230a075c0cf091e 0xf0444488c50886 0x29418a818b0dba))) (q (q (w 0x138a0a9c571077a 0xd9416b8319051a 0x88c0c5802904c6 0xcbc37683bd091e) (w 0xa619786ed002a 0x1ff4388817d0995 0x4400584210102 0x15d449e80150b02)) (q (w 0x54c01481b5118a 0x1b419786ed01d6 0x15c401e8297013a 0x27a014c0370b0e) (w 0x23412f80730056 0x262015c7411082 0x2104046802b00e6 0xf6a015c1cf0e82)))) (q (q (w 0xdec08d406d82e2 0x2da046c1cf0e82 0x234134807305ca 0x1d044208217086e) (w 0x2344274073839e 0x73c3a08841086e 0x26600580f2811b 0x1d0404ec58107fd)) (w 0x16e204fc015039e 0xeb891e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1135009921240342615),(2,122406174417886809864421391),(5,1867911),(8,1867915),(10,1867923),(12,657604719695413264),(14,6789226065828324253831),(16,126456052375695),(18,1044962122311057582),(19,623980117370530091627346403415),(20,5050795415296896488140965853798431),(21,5050916740070576450148757440503952),(22,20771479608897131142595451676482985998),(23,126456051982423),(24,450653700352287011271025623071),(25,343045835616004701714837128560408533647392),(26,96768768655499),(27,58035339207496222070284319),(28,95791933793075145086470973862587797571438025864519694),(30,105564794527897),(32,131951059804241),(34,41376136324515432342217785514943766560),(35,38690090776630969214689297),(36,100065759379479),(42,5111523784331814604614284993749023),(43,1917034),(44,139104396075236),(45,9187564041574093799526),(46,626471111014333122620109111441),(47,455617248347785962607578832910),(49,37782510824067277745528849),(50,842270998262898835),(51,837770698042949747),(52,116009685147786),(53,7158183480145401471146),(54,8892393607402158932112),(55,136125575894832257351907518491613175422997),(57,2810232850151560925946770095062172497003888793),(58,15705358563),(60,100065758928919),(62,819738700904062999),(68,16309174450),(70,76473745488014991550693529),(71,125356876382362),(73,55011438031285035555545120),(74,1053945679448522926),(75,102814740168782),(76,1026927378876743818),(77,72542264228618128427761696),(78,1026927380017897618),(79,1121521664561438873),(83,599218596354023787987507011671),(89,16107036719),(90,139104933011684),(92,623988277804297944960393756812),(93,16711876787),(99,79167052046361),(106,4722659249284238778385),(107,1026906486611910689),(111,436884902009765919),(116,3578961117263935299601),(117,8855085727059414622240),(119,450657327719942575878616506399),(120,15571148995),(121,873790146729820294),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(125,1425519),(126,14905419600110310195234),(127,195),(130,2028404386284037923464322595741730),(132,10847144907794660253702),(137,100067236438150),(138,126455515504774),(139,95791933793075145086470973862890508650696448464322574),(142,16711614643),(144,1867947),(145,7301984406539018407394448899768392),(147,4722915986902551584815),(148,189339822764443115663152310535930905821081795817816078),(153,15302353050),(154,601711705544336743432958910638),(155,128654538793098),(158,956386480825762077079993735337431561684431699984156655630),(159,138555110088882),(161,2596423271603467399427358529396762),(162,33249407921889691860066342),(188,13724936101522781741108),(189,9150454358654328242328),(191,1135007169910759478),(192,11289920815357093109778),(196,391843957598208031),(199,1551071827903340357851292635478764597857931588280215003168),(200,5050775591933518584233117515907119),(202,189339822786745218668080585875139528279673119179145248),(203,15302000656),(204,1427416492866919709398011996156749585058431042),(207,4243215040154167599151),(217,15302320278),(219,12349497464),(220,41875732573487002789958103801402875936),(224,4722659249284574347289),(228,30907715274843664332136149819781931040),(233,1094477526070509718),(236,3840267840043586674221855203740194833184379867940221762166106555839182747859624919071),(244,2776693255281649751411508835660103265384923150),(246,1116992773347090489),(258,41874576550437457169100309453145899039),(260,806192165813674015),(270,103679292219796353873678542838334347336352151367072355144326971423),(271,1116998270905163831),(272,38688024574639534145527825),(274,12483739711),(276,516155),(277,139104932995265),(290,80273610948675),(298,14794739153262386675778),(307,16174817326),(312,12027736546106405347334),(313,1040455772226904199),(314,1094503917638443208),(315,15435948079),(317,9298253493974353764530),(318,132506990485703),(319,1044962122311344322),(320,1117024664487215270),(321,1085486821436424344),(322,132506990485680),(323,160631556039179679847885345156007932977166),(325,297137346941367964621597106216),(331,78),(332,38690127778205507690938415),(333,1135039063265132714),(334,626470506329796615211603132448),(349,79172421288017),(359,1002761658176755697778466242579),(360,1522279351851835410),(367,1135043461848514738),(371,1876079),(380,8633652754326502228015),(385,4722911471756173189152),(388,9297510329658636632096),(389,1425471),(400,616564264050621861547152474141),(404,139104530301141),(408,623996740100563315670330908759),(409,1085494518957547718),(412,189339822786743857538105797311423959833207269570764832),(416,2765504762084635172953350018067359225415606319),(419,8633859923208165048382),(420,16242229475),(421,16242262243),(423,23021427483939262114786420435324306103276419801120),(432,8596714223584733315110),(433,1121528813870317752),(434,139104933011634),(436,1062978719843827886),(441,1053967669748261038),(442,562982392370028573),(447,5050775591933961306090334843265056),(448,136355549880520),(450,3800308532600855977998),(451,128655343706227),(453,1139547057717362845),(459,4722929494952654798896),(461,16912441403),(463,16711983256),(464,9334989346784066486350),(466,9335151511563212128460),(467,3947882487389555646478),(468,2810231481045710988527568180553646899701604384),(480,133053121749079),(487,4722875449006535335984),(489,1089997561647743031),(492,38690238445154751878750255),(496,58639691477385238230941830),(502,133606435086515),(510,8670811983992216232071),(513,12656163601049359603720525248576689654124082043163045097898015),(517,1572927),(518,1080959577744744497),(537,16711983320),(552,133050705879163),(553,16107036779),(554,623996738956680505276966297632),(557,9335169524304802873450),(561,1982578),(562,1139544861982597307),(563,909359),(577,4464621025927757037585),(584,38690090848701209247350832),(585,553991138517336086),(586,14315123789751604543522),(587,15089887040847405711394),(588,14499591230488700059682),(589,14794739135668052885538),(590,14499591248083033849922),(591,15369650290),(592,465521978620906287563681423374),(594,3186995),(597,16980082875),(598,3219829),(599,3318087),(600,14942313105852063088706),(601,123314123386407213708361757),(602,3318109),(605,106115288473654),(608,80273610948638),(609,1035908187906162790),(612,2271889873848535090615370251567138),(613,1089951383434608754),(614,1080944184179867760),(616,101167351095335),(618,702641815480746012),(624,1053922586415644778),(644,1245208),(649,601702334265841999153923293240),(651,4243030392569445408790),(660,16980123835),(665,4722803380417313628177),(678,4464621029226963206169),(679,12215238719),(684,436896997308817433),(696,1425454),(698,1490998),(700,837749804301860922),(701,864771402066083904),(703,20106601897586841678289148997976522786),(704,1867955),(707,86),(709,80273610948704),(711,15839617252),(713,562985691509030944),(717,4722915986902551748670),(719,9298244509318241714380),(721,4464548950739855573017),(723,2064508),(724,869297544366366874),(725,4169459600052776476686),(728,783706608773414958),(729,8855085744102180585504),(733,4612231017210057261081),(734,1139547611231772854),(782,4722929497701635416126),(783,1139543212647907409),(789,1572993),(811,133049028108374),(848,783705507583754289),(849,8855301942176215605295),(850,508960089509019718),(851,15435964527),(854,1117019159009239136),(855,1094503917638443206),(856,1058448728514674830),(857,436897547735801887),(858,508950193568473105),(859,15839617219),(861,828762948495417479),(862,1094478076094898346),(863,38689795484596856347287584),(864,544997683828563985),(865,30),(866,16644882551),(867,136351656632407),(868,16644489335),(869,136354878374007),(870,563012083009585200),(872,9150666026730457088032),(873,8965991420966902775942),(874,38690090871220856651710520),(876,1044962122311065775),(877,9187564043226314105007),(878,1139547611231568050),(882,86322065752122),(885,1134987379708313724),(886,16980418780),(887,138555109113975),(888,1135007169977966679),(889,1139536064882999490),(890,136351656386614),(891,1116998272918749241),(892,16643973216),(893,1121496924475826326),(894,106115557187708),(895,563016481593065532),(896,16980418748),(899,1139547611231617208),(900,7084126219145658695712),(901,16309330098),(902,103366643826827),(904,1139547611231699122),(905,626468993438311981215732400184),(907,1139547611231748312),(908,16913465473),(909,16644055070),(910,16644964481),(912,136351656714294),(913,15302328503),(915,16644874359),(916,36574359938868021761269782),(917,1134992872366907451),(918,4722929497701970985022),(922,4722659247634971361311),(923,15435948118),(924,136354877939814),(925,1551071827903206519347378250019970189399887624508868395039),(927,16241320039),(928,16711983288),(929,842274297670213779),(930,36574359866791184122036249),(932,38690090871222504845148185),(933,517946946456313882),(934,38690090871222505516236825),(938,4612194984015662907421),(939,64877025058838),(942,571996609764109536384279568406),(945,38690090871222504912248857),(946,8744333220418295857212),(948,1139543212648317098),(949,38688024583653332080656413),(950,42041297813759992265004813484311380000),(951,1139544862318485724),(952,864757652734271518),(954,4353683833214512390169),(955,36574359754197344811474969),(956,37783285790007846851010591),(958,1135040155125456974),(960,15704383535),(965,1094477526070542490),(967,1139547611231781084),(969,1121502422369714342),(970,12953542780),(974,4538335941879778246681),(977,1094498968359362743),(978,563016481593212990),(979,1099011915513651410),(980,4464404833902378024992),(981,1121528813870252208),(982,1139516820946133145),(983,4888575734110755161662079082168345),(986,4353868498392762802201),(987,4722915986900672561199),(988,139103993348301),(989,1099011914909311159),(990,129207784259723),(991,4353827965996116664345),(994,122408351372412926619615298),(995,38690238458675444352000025),(996,4353895520541424082966),(997,4722929486155286315037),(998,4722915986902283313214),(999,869297544769020057),(1001,4722929497701635047483),(1005,4722911482202070376473),(1008,1035929081647349934),(1009,4353827965996116467737),(1010,4353895520541424107599),(1011,1044962122311205058),(1012,596758433233301061579059953696),(1014,4722875446807511826479),(1016,4722915988552020377655),(1017,4058644027621698166801),(1018,4169428084752130891850),(1020,101167352135815),(1021,1026926830597628081),(1022,4353683833214512390166),(1023,563003285641371677),(1024,396364600662482975),(1027,4722897968105995616315),(1028,2596440616365392222227651262406681),(1029,544983389170819097),(1030,15302262959),(1031,4722915986902954401854),(1032,1139544862318362829),(1033,4722897970854976380990),(1035,8855306451275415290000),(1037,103366643630131),(1038,106115489857585),(1039,436899747295928349),(1040,1085495067505336465),(1041,1094504467595583690),(1042,132506923581645),(1044,37178822911735626803634198),(1045,4722875442959758254112),(1046,6825871803763126665248),(1047,103366643826845),(1048,8929066404872709161106),(1051,1094477526137757862),(1052,4722915988552020582462),(1053,1085473625417711761),(1054,73146875099735434166681735),(1056,9187505488733100589209),(1057,1121502421899804825),(1058,1121523865061171353),(1060,133605830877331),(1064,75264524642109967362801817),(1065,1139516821147631786),(1067,106115490054193),(1068,138554908754137),(1069,9298280542513307263160),(1071,8855306453475109748880),(1073,2596443092245802834380429461815310),(1076,4722803379867624931353),(1078,1058448728716075162),(1079,837769594638655542),(1082,508960090381475872),(1084,122105197422654854925770786),(1085,1116958680366063631),(1087,96),(1088,126456051916854),(1089,1085463728873414798),(1090,1085463728604979342),(1092,4501537039220809932831),(1093,824257146489102432),(1094,702614870398582801),(1096,873796744135131270),(1097,8966135548799832473746),(1098,463919145969901590),(1099,1040432681274695830),(1100,125357346119822),(1102,8670987639222433071242),(1103,139103052611612),(1105,37783101264002722010882080),(1106,15369437304),(1108,1121528813870399654),(1112,9664061455),(1113,4722875446807444717585),(1114,94018043199622),(1115,508960090113040416),(1116,396364601467789343),(1117,102265051004955),(1118,1080966175620202523),(1119,134156727967970),(1120,4058747614811778531342),(1121,16241541234),(1122,1523770),(1123,1572928),(1124,824256600088977543),(1125,1491007),(1127,4722803382616336891921),(1128,38690238350579157690458129),(1129,127008760971398),(1130,1094503917571063974),(1131,1035933472713662528),(1132,1094503917638443174),(1133,127008760971335),(1137,1139547611231781052),(1138,819711762869313590),(1140,1058470170803527855),(1143,702630267856855070),(1145,7545373322689643506665528953864244),(1146,9335115476166841483452),(1147,1139516821147680944),(1149,544988887064903712),(1150,3578961118364051046432),(1152,1139544862318485692),(1153,8892357580805304238225),(1154,76171514204269011489194167),(1156,16644243545),(1157,83569393999950),(1158,299617156988200271334299263014),(1159,4501537040870077489214),(1162,1134986279256858705),(1163,702640713217220636),(1164,79171347423262),(1165,16175112368),(1166,1135033558256771143),(1168,1121530463808970936),(1169,9335151500565276999836),(1170,15302254734),(1172,2031736),(1173,626454485184778473095643725880),(1174,16174817455),(1175,878304191180750906),(1176,846779546229465235),(1177,16174817343),(1178,516143),(1179,9298276039463032807607),(1180,66526426882078),(1181,138555110080629),(1182,227),(1183,1026927378876678278),(1184,4612194978516896579613),(1185,102816283967627),(1186,6510223377),(1188,1094477526137757831),(1189,125356675096726),(1192,824254950485901447),(1193,125356943564954),(1194,56630687883294),(1195,4722911471757045719072),(1197,4612217506962810355762),(1199,3947882487940049616922),(1200,4243237584543737667631),(1203,35667112144807742734065689),(1204,1884262),(1205,16242212978),(1206,9150620988537844391975),(1207,4058639521273291857951),(1209,35666521691354353029660703),(1210,35666521691353802938302495),(1211,299617156619161784526542594073),(1212,38688024583653881836462109),(1213,7449870383),(1214,355810761995763743),(1216,6442901527),(1218,16241319991),(1220,869298093920878737),(1221,1099011913835569335),(1222,463918595744325646),(1223,9150666051479267631279),(1224,1139539910891790493),(1227,702630267856855126),(1228,152464613262206036424844822986513319297041),(1229,116010960470195),(1230,3578961118364319481888),(1231,76473450484243694521696432),(1235,133049162055739),(1236,4612194960923368480800),(1237,8633639238577670455344),(1238,626471111014333122619102331025),(1239,1094503917570801798),(1245,136355683164247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab426681570f55 0x218c45180df0986 0x1bac3e981ff083a 0x3400980170af2) (w 0x12c1de80cf091e 0x15208dc2230ae2 0x37c23d80eb089e 0xac02086a310c6)) (q (w 0x12c1de80cf091e 0xae08d82230ae2 0x2a405280f707c1 0x2dc038809c80ab) (w 0x1b435180df03ee 0xcb405c82a1053e 0x2c02a85710056 0xae0e7811b0e82))) (q (q (w 0x1cc01d832d0171 0x46c00580550056 0x27a015c1cf0e82 0x1c4201dc1cf0e82) (w 0x22240f280a702ee 0xc64222812b0142 0x93c44e857909c2 0x341288013002e)) (q (w 0xac197803b04a6 0xa40e78297077a 0x161c1118571007a 0xd3c1024029806e) (w 0x33c24782230ae2 0x50c0c7402b8b0e 0x22ec2e380ef0a6a 0x33c24782230bc6)))) (q (q (q (w 0x13940fe82208077 0x88c018873b0a56 0xc61de80cf091e 0x6d409481e908f5) (w 0x45c11a815702be 0x17342b9852b03fa 0x12c19c8031031e 0xac223803b077a)) (q (w 0x123c11185710116 0x108c01b8587019e 0x18c296402b8052 0xdfa018c5f709ce) (w 0x136c281803b864a 0x15c4018872b01d2 0x872018c0cf091e 0x178c0dc864b087e))) (q (q (w 0x156067848f0446 0x1541de84031189 0x123c11185710062 0x178a018c1cf019e) (w 0x123c11183bd0392 0xe42964055819e 0x88c2bb85e909ce 0x1540ce80cf091e)) (q (w 0x85423440399162 0x18e046832b0746 0x18c00980170279 0x15401c8195081a) (w 0x88c2b8808b1162 0x67421180cf091e 0x18c009892e8073 0x12c08b815f0be2))))) (q (q (q (q (w 0x15dc2f485e30a5a 0x108c067848f0116 0x88c2b88467033a 0xcec18d892280ab) (w 0x1a54200870705e6 0x1b60af80cf091e 0x4c127889d0c4d 0x1114036806304a6)) (q (w 0x5640ad81d90886 0x1540ca815702be 0x74018803908ce 0xf4014802b039e) (w 0x33c24782230ae2 0xa6200ec0370b0e 0x12014c48f0446 0xa1c15e82c1059e))) (q (q (w 0x123c1118493067e 0x227c234402b819e 0x10a2018c1f703fa 0xf74258836f05ba) (w 0xcec35982ad055e 0xc0c17d81c310f2 0x8d40ab80cf091e 0xf611182868073)) (q (w 0x1114322839d0c85 0x1403f847b0056 0x160c308848f0446 0x71407e803d0c7a) (w 0x7ec0fc803111fa 0xbec20980cf0446 0x1902002c63d0b06 0x1411b402b8d5e)))) (q (q (q (w 0x88c2b8848f0612 0xf411b4005819e 0x88c2b880050096 0x1620980cf091e) (w 0x2222018c4130ef1 0x1741d0403d8826 0x110c22286470c86 0x13bc018864b007a)) (q (w 0x55c309863f0c8a 0xcea018c15d02be 0x20e4221842d02f2 0x169433f849b099e) (w 0x8cc49582fb0826 0x7dc1a081f903fe 0x104c067848f0446 0xf60ad815905f6))) (q (q (w 0x19fc31a80390d31 0x33c24782230b4a 0x48a01cc15f0826 0xb6416e82eb04de) (w 0xcec15784b3064e 0x125c25a84c50d66 0x104c0e188790932 0x56c0ac815f05f6)) (q (w 0x8d4067848f0606 0x156067848f0446 0x16542cc89ad0b39 0x1762c6857d09be) (w 0x18a4312861f067d 0x19cc14e866e80c7 0xe402e806300aa 0xa42218445087e)))))) (q (q (q (q (q (w 0x57c0ae8031007a 0x24a417d800502ae 0x161c00e80fb118a 0x33c2478571006e) (w 0x5dc250400590fe 0x7604084210ffa 0x7bc38687f901e9 0x77c268814a8053)) (q (w 0xde15b83968063 0x1b0a01cc27f10a1 0x5c2654005800a 0x195c32c400d801a) (w 0x44407c403d9376 0x10f4346405580ea 0x6f4324405d8d32 0x1bc432d40638b8e))) (q (q (w 0x194420f85c880db 0x5426a402f805e 0x2672038c0110016 0x1064343407381b2) (w 0x133203fc73f0ca2 0x22e008800b002a 0x2361f8899b07e5 0x27e31d83bd0289)) (q (w 0x231a01cc3770071 0xc540994005800a 0x29608088da8143 0x14ba053c31703e9) (w 0x105c2e840a9818a 0xf4c2eb40b78836 0x2e61a380b7816e 0x37e462844500ad)))) (q (q (q (w 0xe1c2f984450d1d 0x3ae05b82f881d3 0x3be10787010b01 0x3a404ac20f012a) (w 0x3ae2b8800501d6 0x5f42c389750ad1 0x122c2ea81070be2 0x1044c6865481f7)) (q (w 0x83c11f80e51162 0x191434a868501f6 0x3ee24580b70456 0x5f42c389750ad9) (w 0x44624387210bea 0x5bc08bc8b10291 0x44408dc8f702ae 0x3ec38e896d0d36))) (q (q (w 0x15c43c08005090e 0x258207dc0eb016e 0x172c083809f078a 0x69204fc22b0cca) (w 0x39408b41119302 0x83c47b823f02ae 0x172c083809f0bce 0x41c0be8110813f)) (q (w 0x46c2f341118b96 0x41c04f871d0222 0x198c2e586670cc2 0x1e0400280eb01f6) (w 0x11ea04fc0b70ae2 0x3ae05b878101d2 0x3ee34d819f0be9 0x1ce407d848710fd))))) (q (q (q (q (w 0x74429480eb0e42 0x15c4002809f036a 0x3ae42d8844813f 0x2e421d84410d25) (w 0x187434e40b9813e 0x15c43c080b90d1e 0x3aa05cc09f016e 0x3ae083834306c2)) (q (w 0x176c345869d0d26 0x74405b87810902 0x3ac33040fb8e32 0x3ec33185cb0cce) (w 0x27c05c871903a2 0x15c43c08005016e 0x2de0748346813f 0x2e605b83c10b0d))) (q (q (w 0x3ae1e0841b0b91 0x2e605c85290009 0x174c349841b0e59 0x1e0405c88130f02) (w 0x2da05cc0eb0ae2 0x2de05c85d7130a 0x1edc21e85290d39 0x2dc4c2868f0ae2)) (q (w 0x1405c85d70c8e 0x1a341158690816f 0x22f40f240b98d26 0x17c4095817d0f5a) (w 0x3ae0e8822b0baa 0x694080800b11a5 0x5f42c3808101f7 0x1c6c2ec85f50cfa)))) (q (q (q (w 0x11bc236857101d6 0x122c24384810172 0x141a5809f016e 0x1c6401c86988173) (w 0x3ae240848b0c6e 0x2e434a822b0d35 0x14245848701d6 0x2e605b809f0696)) (q (w 0x197c237898101f5 0x199207dc66702fa 0x19ac38c847f0072 0x172c07d85e68073) (w 0x2dc04f834b0172 0x2dc29480ea8173 0x141a5809f0172 0x186c294803881d7))) (q (q (w 0x27c05b80b901d6 0x23201cc0050696 0x1114321409f8802 0x1b2417c40b78bc6) (w 0xe404684010ae2 0xa0400581128173 0x2e649e80b881d7 0x3ee2fa84450d21)) (q (w 0xbec07d81d10e0d 0x11142a9411185e6 0x33426d41138ace 0x37c05c4117818a) (w 0x46e11589288173 0x24f408d809f0e39 0xe400280b9090e 0xe1204fc0050a52))))))) (q (q (q (q (q (q (w 0x15c42ba805b1162 0x1d04421816f02ae 0x49c46240b983a2 0x46e36580df00ae) (w 0x941aa858105bd 0x27c2b8811b127a 0x2e600280390172 0x23408dc3590b01)) (q (w 0x17ba093c93d05be 0xe1402d4129887e 0x8f40ab85710aea 0x39445880e10432) (w 0x27c0e887410ae2 0x161a02dc0050172 0x39402d813388aa 0x1405c80bd01c2))) (q (q (w 0x12042d3405b813e 0x16e04f805b0173 0x2c00880370999 0xa5c02b85a7002a) (w 0x74442181570e82 0x4f6002809f00b6 0x50e222843d0bed 0x51624584810d31)) (q (w 0x52e2f183a70c85 0x54e2df84450ba5 0x51409e81270071 0x1a3209ec09f00b6) (w 0x13f20adc5f10256 0x57627d85030d9a 0xcf40b0844d0a05 0x1e0402e87ed0796)))) (q (q (q (w 0xdbc23d8041028a 0x1e042d982f3108a 0x5142c38093028a 0x2f407080e50266) (w 0x1402d8145027a 0x167a02dc09f0ae2 0x98413283550596 0x9041b9816f00bb)) (q (w 0x233c00c413d841a 0x2c0088297064a 0x5bc03880d7002a 0x7443a085a71086) (w 0x4fa00cc005027a 0x4fe48d813d8b02 0x24f416f805d0b01 0x6209fc13f02de))) (q (q (w 0x1409f85a70902 0x196c30e86528033 0x161a0b8c6c9027f 0xe400c81798006) (w 0x19d200cc05b013e 0x1d5433a4037806e 0x15c09e818b8a7a 0x9040fb820d0dfa)) (q (w 0xc540fa418d9086 0x24f4090858107ee 0x4f20c7c1d10e82 0xa5c02b85a7006e) (w 0x63c0c68157028a 0xe404f805b0032 0x10f42b74037800a 0x1d5432940398ace))))) (q (q (q (q (w 0x7dc03686550a6e 0x51409f81d1047a 0x1e040a281710f02 0x1b44d5865482e3) (w 0x10409f817102ae 0xdc07080e50006 0x27c02d8019028a 0x21fc2b88781000a)) (q (w 0xde20985868033 0x28c29e405b88f6 0x6bc04186c3013a 0x3fc0f181df02ee) (w 0x37c02b88c50256 0x72c11f81f70f5a 0x13ec023865280db 0x121c32186910ace))) (q (q (w 0x246c39140478d22 0x20e00280190396 0x27624383a70be9 0x11ea04fc7270e45) (w 0x27404f813f81be 0x8ac023808302ae 0x39445881cb0f02 0x142b8801900da)) (q (w 0x14cc0c888748107 0x13ec023848b02c2 0x276321868d0ace 0x11ea0b0c7410e45) (w 0x27e00281cb013e 0x11142f28111067d 0x2743c0809f01d2 0x20c0208161017a)))) (q (q (q (w 0x72c2b8806d01ca 0x257a04fc019000a 0x122c2f8815b117a 0x20c04e81f7013e) (w 0x1eb403680bd01ca 0x15c400280190396 0x15c41d386d0813b 0x20c04e885e813f)) (q (w 0x140e5806d01ca 0x20ea036c5710032 0xec023408381ca 0xee2f786930a82) (w 0x11e08b888d09b9 0x1a4c2a082010075 0x174391403b8bde 0x6402ec1cb0106))) (q (q (w 0x1b3204ec06d000a 0x15c2d38675056e 0x90c0ab8723052e 0x1400c81cb01ca) (w 0x205a074c09d00da 0xc2088c1cb01c2 0x218c2f240318256 0x51423d80310bc6)) (q (w 0x4ae0a188b10082 0xe9c0a588b30be1 0x24404f884506de 0x8f40ab815d047e) (w 0x22c43c0812b03ee 0x4440a280470076 0x10400280190396 0x15c4036809d01d2)))))) (q (q (q (q (q (w 0x7dc11e815700be 0x22c4023803b0256 0x2740a280e90222 0x72c2b8878100da) (w 0x17201dc0050032 0xec0028019012a 0x2244057895280bb 0x83c0148701010a)) (q (w 0x17c014c1cb0e86 0x23dc0ab87810c4e 0x83c11f80e51162 0x218c487406d8396) (w 0x3426684410916 0x4c30b86130f46 0x214014825304a2 0x10405e87430f02))) (q (q (w 0x83c11f80e51162 0x22c402f806d0396 0x23dc11f815701ca 0x72c2b88781041e) (w 0x17401d80050032 0x169c0c58056801b 0x39411f81f70e46 0x18e2009c1cb0f9e)) (q (w 0x195432d85371282 0x11c12180030053 0x17e0e587cf0026 0x3402f801302e5) (w 0x1400c803b00ba 0x7dc42b83a6801b 0x21fa009c4450062 0x130a006c30b001a)))) (q (q (q (w 0x2c00a8011004a 0xda41ab83d5070a 0x15c400cc575127a 0x140a012c1570a9e) (w 0x4d434540318fa6 0x10fc221869d131a 0xee01882b908f6 0x139c29688d10bed)) (q (w 0x9201dc03b00bb 0x90c2b880831162 0x1902012c005001a 0x5f41c28647026a) (w 0x192c2ad853506ea 0x55c2b885e30b8e 0x28c3a584ca80bf 0x1c400a8011011a))) (q (q (w 0xda41ab845d0016 0x15d449e88c50d86 0x1411f87ad03ee 0x20e221856a80db) (w 0x482036c06d0019 0xda414d809186ae 0x31443a4095927a 0x254006409d864a)) (q (w 0xda2012c06d004a 0x178a036c39d127a 0x38410c405d80ba 0x17c01d8586812b) (w 0x342a785711162 0x2f400280e101ca 0x39405e85870126 0x1b404a823d000a))))) (q (q (q (q (w 0x2e4002800d004a 0x230a01dc00d00da 0xd5c22e8015011a 0x2314221893d06d2) (w 0x342c3809308f6 0x94072854f017a 0x1a5202fc005047a 0x175445e874b0b7a)) (q (w 0x17c245871d0be2 0x384006823d03ee 0x17e01d8005004a 0x24e2c3809308f5) (w 0x17c00280e502e5 0x24a02fc0250076 0xa2c1e84093828a 0xcfc3f9810305f6))) (q (q (w 0x233c18f832312fa 0x176c32586990a92 0x514020843f0062 0x161c361805d08e6) (w 0x86411e81570126 0x2f401d805f028a 0x15c401280e501c2 0x2662018c0050a9e)) (q (w 0xcec16d82950272 0x115c22c81e3067a 0x1b43258201064a 0x18f429a88bb09de) (w 0xec405985e30c22 0xc42388475077a 0x38405e800d0706 0x153c2b8802501ca)))) (q (q (q (w 0x86411e4031800a 0x784082814902ae 0x19ac21f820103c6 0x18642c4865d00da) (w 0xef429c85e70b96 0xdbc1e6403b8c76 0xe44330839506d6 0x494080810704d6)) (q (w 0x51c0a487f30512 0x199435082bb0d6a 0x157c1de80a30076 0x172c2f3853909e6) (w 0x39445880310c76 0x15c4006802501c2 0x1d92012c0050a9e 0x49c2d3858f1276))) (q (q (w 0xc612081f703a2 0xee072816f1236 0xec02ec39b1189 0x1c6402e80308077) (w 0x161a018c91b03a2 0xc407080bd0066 0x1b40e887190076 0x14006854f004a)) (q (w 0xc6006806d00ba 0x22c401881570031 0x1c642a785710076 0x3401281d100da) (w 0x161a00cc87f000a 0x130c26682890fea 0x5400880eb0726 0xda41ab81210016)))))))) (q (q (q (q (q (q (q (w 0x6414b893d10fe 0x14006802503a2 0xe4c18b808e8033 0x246c49e81210b02) (w 0x384120402582de 0x5e41214031841a 0x5422840338a52 0xee0e886fd027a)) (q (w 0xea202fc1790481 0xec43f858701ae 0x74438c86c900be 0x246c01885290066) (w 0x1141904031804a 0x169c08b83d5064a 0x163c43f858700e2 0x1f3c01281f70d86))) (q (q (w 0x233a019c22b0e82 0x13c432683250902 0xc29b865b0c72 0x8ac019823f017a) (w 0xce3e780250062 0x83c1ce87010b1d 0xee002800d0032 0x1b0c43f81170265)) (q (w 0x1f3c019803b0e32 0x15c40068019004a 0x161a019c0050a9e 0xa5c36183bd003a) (w 0xcc0da823b0976 0x9401881571162 0x142a78571001a 0x27429e401d8032)))) (q (q (q (w 0x169c14d81210cea 0x1b0c14b893d10fe 0x19d2012c20d041e 0x12c0908587005a) (w 0x24f443f86c30536 0xe0c2948795052e 0xb4013881c805b 0x94294887f0b0e)) (q (w 0x142a78571001a 0x14e200cc01d0032 0xd5c391401d8182 0x72c012c93d06d2) (w 0x9e002800d0032 0x1f9c1c781e70fc1 0x3fc130835506ae 0x1302016c723127a))) (q (q (w 0x40404b85b112fa 0x6b43fc81f10e1a 0x161c38080028063 0x8f40ab80310b02) (w 0x9c3a1802d047e 0x1400c81cb001a 0x33c065850e8007 0x33c06e8506800b)) (q (w 0x660658508801b 0x9e06580c50a09 0x9c28380d30a4d 0x8f40b780e6804f) (w 0x1c04391402d847e 0xee33a808a8067 0x24a402b839d0e25 0x17e40385e2808b))))) (q (q (q (q (w 0x6641b783710055 0x9ac323879d063e 0x1ed416082bd0886 0x190c209833f08f6) (w 0x18f430885350c92 0xae49a882b0bc6 0x1c6290882b0a29 0x12c009c01300ad)) (q (w 0x83c14b8025118a 0xc2012c9350282 0x55c2c081af1262 0x940194031847a) (w 0x22e1378684804b 0x1edc01d806d01bd 0x161c14b84131056 0xc484820f1252))) (q (q (w 0x104c02f408f8282 0x24d432286490056 0x1a141fc87a68057 0x9bc3a486950d1a) (w 0x1ed42218445059a 0x17c4209847b1012 0x1c4015882b0d2e 0x24d422381410006)) (q (w 0x17e20989288057 0x11ec022838301bd 0x12ac49a802b00be 0x5040018909036a) (w 0x24d401281cd011e 0xc1432440258b0e 0x94361402b8a2a 0x504001802708ce)))) (q (q (q (w 0x116209813e804b 0xc484882b0075 0x161a02fc2970282 0x17c1ce8929008a) (w 0x504197838b08d2 0x940e68213126a 0xce1098032808b 0xae4280830509b1)) (q (w 0xae19d833d0056 0x119c01280450065 0x1b0c0a080030032 0x13dc0cb4025918e) (w 0x104c02e87b68067 0xa5c0e685871252 0x17e4cb865a808b 0x1bbc038c3250a8d))) (q (q (w 0xc94325408f8826 0x6436140938a6a 0x18e415c84f08033 0x139c20983d8812b) (w 0xb4204ec2b91252 0x48c13883fb0002 0x12dc23d84bf0776 0x95421f82ef098e)) (q (w 0x104c3e2849d00f6 0x18442f1880b0586 0x13bc324863d0a2a 0x5040018909013a) (w 0xc7402083bf0526 0x246411f80e3012a 0x2424015833f122a 0x38c05e81410006)))))) (q (q (q (q (q (w 0xae0228161047e 0x27634c83250a85 0x27e19d80931056 0xc04f82fd0a11) (w 0xac01680290282 0xc022823f017a 0xae427b40298282 0x2422015c723052e)) (q (w 0xc015833f02c2 0xadc33a402b8282 0xcfc19d80930062 0x8f40b7823f01c6) (w 0x24242198030805b 0xc015802d05e6 0x252015c0290282 0xb619f81cd0662))) (q (q (w 0xa5c415816f0075 0x1a7a018c0e30482 0x208434c404580e2 0x10bc216836f0892) (w 0xef415b847b008a 0xc402f8093011e 0xcfc19d82ad005a 0xa40a080031212)) (q (w 0x6401581cd036a 0x4a014c1410006 0xd5c02583bd06d2 0x1b0c49e88c5052e) (w 0x2292009c1410e46 0x169c284853d0f8e 0xc009820d0e46 0x16a009c0290282)))) (q (q (q (w 0x174014c297077a 0x10ec014402b9252 0x24f4494893708c6 0x4c0e6802b0b4e) (w 0x4e0a080030032 0x6606680db0a0d 0x6426e80cb09b1 0xa617e851c8033)) (q (w 0x4a015c13d12d5 0x4e01288c7126a 0x11ea012c1430251 0x1604388402d926a) (w 0x1a3422285f08063 0x17e13787e280b7 0x960a180250d25 0x4407f800b127d))) (q (q (w 0x23e208890e80e3 0x24e00a80f30f25 0x169a04ac3250a79 0x25437f409f8876) (w 0x4e1188012812b 0x30648a8325122d 0x34e29082fd0ca9 0x35e28682fd0bc9)) (q (w 0x231203ec19d00f9 0x10844b940db8422 0x38e209874881c3 0x10b2072c4150e89) (w 0x104421740e7890e 0x3ae0e6890481d3 0x145a070c22d01c1 0x8bc3db41058452))))) (q (q (q (q (w 0x13c42098500820f 0xde01b89288223 0x159208bc0ab0b51 0x9bc2f1412592aa) (w 0x111428641278bda 0x9441f841298a3e 0x2c00880928257 0x1d0421180ff036e)) (q (w 0x1d5c30a4093839a 0x5407988d28267 0x2e07f800b0022 0x462f282fb0bcd) (w 0x1a9c34283b90c89 0x19841dc863a802b 0x4d61dc864a81ff 0x11c279801d0abd))) (q (q (w 0x11e05f8538803b 0x256a09cc43b020d 0x190209ec3fb0686 0x4d4345413f876a) (w 0x24a417d887e826b 0x20c2a941438b0e 0x231422184628107 0x51e22185ec828b)) (q (w 0x5262f384430ccd 0x1a5c32a82fb0cc9 0x56e22185f48297 0x269c008415d8d36) (w 0x5760a4815d05f6 0x5862f384450cc5 0x5360d6814d03dd 0xdc407441718b02)))) (q (q (q (w 0x14006855481d3 0x177406e850c801b 0x5ce0e3854c81bb 0x19020bcc12d1285) (w 0x2a42aa418b916e 0x4c609887bc8153 0x636097818303e9 0x63e19f83c30471)) (q (w 0x11ea0c8c4430bc5 0x33c293418f831e 0x156a054c0a901b2 0x15920cac5fd019e) (w 0x220a0cbc607019e 0x93c07b4199809a 0x63409781f50726 0x636230899e81ef))) (q (q (w 0x1a0a0cec8d70bf9 0x10fc093413f827e 0xee43214127923a 0x231a09fc13f0766) (w 0x33c302419f819e 0xd5c1eb41ab8ac6 0x1f402441b986aa 0x94400b88928093)) (q (w 0x87c2e0407d84a6 0x121423e86988387 0x114c1d7868c838b 0x76602184da8393) (w 0x76e23e847f0d2d 0x157a0eec0430a05 0x6600c8519018e 0x1822063c1950c75))))))) (q (q (q (q (q (q (w 0x15520cac663019e 0x77e297850f017e 0x1d720f0c0c90a09 0xed430441e3837e) (w 0xee430341e58bfa 0x5dc3ba41e98bfa 0x114c0e4864283d7 0x7160e2869e8393)) (q (w 0x157a0f0c0c303c1 0x2a430085390186 0x18ec1da86628153 0x7c641688968187) (w 0x24a20f9c39d0509 0x620fac87f090e 0x149a0fcc0bd1312 0x77c0f0850701a2))) (q (q (w 0x7160ed81c481a3 0x8d40ab81f700d5 0x76e06688ce80d7 0x156a035c06b0471) (w 0x19220efc5fd0e6a 0xed434841e18efa 0x7c4a841fb8c92 0x4ae129812a83ff)) (q (w 0x1542100c7e30aa9 0x802024c0790092 0x6242ad4079833a 0x1742100c6390b8e) (w 0x80e32885650312 0x860a7802102a1 0x4820a8c0431319 0xadc35942058e02)))) (q (q (q (w 0x11dc236876c8417 0x1960c18064842f 0x22da0c1c1851285 0x294178421985fa) (w 0xdac33040a5834a 0x1f8a10dc26b04de 0x7b40e1421d84d6 0x87e35b86268387)) (q (w 0x14e2110c0f10fcd 0x18ac30085e70ed6 0x89e315847a8447 0x8be1ce86b711e9) (w 0x17f2119c12f00d5 0x55c0ef423f80c6 0x17f428a814f0192 0x156c0e681cf021a))) (q (q (w 0x102c23d41df836a 0x5c411e42418c56 0x8e41e4833e82e3 0x4bc14d4243885e) (w 0x9561fc80e6849b 0x132212cc12f0ed1 0x21641b1411f823e 0x6f43d4425b9242)) (q (w 0x98e24087ca84bf 0x712113c231044d 0x5d20e2c62b039a 0x4b401a8155009a) (w 0x160028600806b 0xbc20aac3010f7d 0x22dc2f841758102 0x85e239821684db))))) (q (q (q (q (w 0x1dd20f9c1f3045d 0xf8c3ed422f8376 0xd5c235427f88da 0x6a408e428586b2) (w 0x21e0018086823b 0x157c002c0c90009 0x4e2006c00d0a32 0x193431d866b0832)) (q (w 0x136209cc55f0cce 0x106423141a985fa 0x1992145c47b050f 0x6ac32f40d381a6) (w 0x10415d86648357 0x6c412d8114851b 0x55c0028238822b 0x246c2b186050a36))) (q (q (w 0x7342c0840b0c56 0x47408a81b5039e 0x6e2002c185000e 0x160413082650596) (w 0x16002812d0332 0x1d0407581a70069 0x4740c281b306aa 0x181406486be806b)) (q (w 0x160436185710816 0x7340e285090076 0x4740d881b5039e 0x69c3a0894a8193) (w 0x1401a811d0192 0x1d040e7839e800b 0x222c1d8802c806b 0x199c3358665081e)))) (q (q (q (w 0x614016c0130cd2 0x1242064c0ef0e32 0x263c162866d075a 0xd4c33e865f0066) (w 0x15c40b881690076 0x55c07787190192 0x4c2b840c9847a 0x8f4064816b10fe)) (q (w 0x4e2064c0ef0e32 0x3bc38c81850026 0x15a075c92d0ae2 0xa6c207866d027a) (w 0x118c49e81b7131e 0x6140bb85810b4e 0x4540168570822b 0x61406481e701d6))) (q (q (w 0xe3a016c0ef0e32 0x3ae33880c9825e 0x24ec284840f0e99 0x72c231887f1252) (w 0x61438c802d036a 0x7340db402d81de 0x4a016c02d0846 0x83404a40ef890e)) (q (w 0xd4c3dd846303ee 0xd641ab84650d02 0x53411e40958cfa 0x121c00985b7012a) (w 0xb4391867d0cbe 0x5ac48d40958126 0x45436a8674822b 0x15c420786d90cda)))))) (q (q (q (q (q (w 0x121c009830508c6 0x19f432f851b0f76 0x24c1a9835906aa 0x4e04a81cb036a) (w 0x2034090823b03dd 0x24a407785708273 0x4c09c80ef90fe 0x4e0168093012a)) (q (w 0x24240fc84870675 0x11a418d87230396 0xc341f8402d8e02 0x4e622f893d012b) (w 0x243a09ec7fb1019 0x8a401b8139028a 0x1bb408a8675118a 0xb409e863f027a))) (q (q (w 0x1b04284402d8026 0x5a40e5803b0066 0xd5c406872302d6 0xaa2016c929005a) (w 0x23c14b403785d2 0x24a44c7805d12d2 0x8a449e8093005a 0x99c01d8013118a)) (q (w 0x24c077887f0282 0xd8c17082828027 0x4740d8402d9242 0x24e3858120811f) (w 0x1e8a077c1850f16 0x3d607a80f904a2 0xdca08ac47300bd 0x110402b411d841e)))) (q (q (q (w 0x6b209ec4630273 0x4dc032408f811e 0x1e8c03a80f9021a 0x21a034c13d00d2) (w 0x20dc034812d001e 0x60c09e8949035e 0x252441b81af00d2 0x25e42bd4069827a)) (q (w 0x1bac26084d5041e 0x11dc23686e5015e 0x1c22043c1f703ae 0x7dc10780d1036a) (w 0x8d413d860e81a3 0xe42a48525017e 0x4f423b846d01a2 0x1a40da8057087a))) (q (q (w 0x21c04280ab03ee 0x4f435e878b00ca 0x1a40da8057087a 0x39a032c13d0126) (w 0xd6404c406985f6 0x1543d183f304a2 0x74c07780af015a 0x182202ac13d00ca)) (q (w 0x144a032c5dd088a 0x1ec2494087859a 0x33c22285e68127 0x13ea032c065032a) (w 0x37a04cc4e7088a 0x11142a0405580aa 0x84c4c440af8a5a 0x4a405780990006))))) (q (q (q (q (w 0x19406580c5019a 0x9405e81610226 0x196108882e804b 0x7405489890239) (w 0x2a41078701017a 0x15a012c02500ca 0x94032c5a7087a 0x2be499840a804b)) (q (w 0x25ba05fc40107e1 0xebc2d540c5877a 0x3462108174819b 0x47a08ec22d0345) (w 0x10743e6411f869a 0x4b6242842e8253 0x90a09bc48f031d 0x8a40f841418912))) (q (q (w 0x5c6244847a829b 0x5d6118862b046d 0x4f2074c48501d1 0x5fc2e940898112) (w 0x11cc236876282ff 0x1a4421e869e8307 0x83c1028852831f 0x24a0cac06501be)) (q (w 0xd9409e40938602 0x24f41f9419980ca 0x1c41b641a7827a 0x344135826f0d12) (w 0x19242ec867d059a 0x6642b681a707d6 0x24a20ccc055027a 0x4f40cc80650dba)))) (q (q (q (w 0x69e3b885508333 0x8d413c8193023d 0x5640af842b085a 0x47439a818901da) (w 0x255c2e5411f8102 0xc34044415988da 0xd440cd857e835b 0x1cd408f82350276)) (q (w 0x20408e810301da 0xbb417d860081db 0x23ca081c08108e6 0x128c256849d069a) (w 0x9a414880ed0212 0x4640fb8193050a 0x8e411a801b04de 0x11b4070818905e2))) (q (q (w 0x204223847308ee 0x6e45c82ff05ee 0x40c00d824701a1 0x654032802507be) (w 0xb4c16682510332 0x6e0d6813d0112 0x22dc2ea82551021 0x108c37a85cb08e6)) (q (w 0x15400d85cf04d2 0x9440cc8065004a 0x6b409e808905a6 0x19401282168037) (w 0x1542e081ad0332 0x108c02a86f5032a 0xb3406840ed8332 0x1ab2081c0ed0112))))))))) (q (q (q (q (q (q (q (q (w 0xbec211814b06ce 0x40408e410986de 0x10ac1358108823b 0xe941fc83eb0206) (w 0x19409e847308da 0x9740d680890332 0x4741b541038036 0x9ac137866106f2)) (q (w 0x11cc08180d10102 0x3b400d8089059a 0x3b445c819905f6 0x155200dc089059a) (w 0x9400d8939042e 0x6b40cc819500ca 0x173c05080de8037 0x66400d81bd0112))) (q (q (w 0xbec37b40a180aa 0x69c05085c11172 0x15404482cd0036 0x6e0cc8423032a) (w 0x22600d81950bf9 0xbc2050c35d04e1 0x18ea030c0a100c2 0x28600d819905f6)) (q (w 0x9402a8063042d 0x6c0cc842300ca 0x22e2031c0a10112 0x4f4239846d010e) (w 0x9402a8158810f 0x156031831b0332 0x22402a81bd010d 0x403040878332)))) (q (q (q (w 0x134c25288f30302 0x3f424b8495095e 0x8e408c8193040e 0x2040708189046a) (w 0x19742c48539037a 0x11b404382fb05fe 0x4f41ef847308ee 0x37c0eb8447004a)) (q (w 0x194031832f0036 0x156c0cc808900aa 0x22dc02d40018036 0x600085868037) (w 0x179a012c1dd0add 0x157202ac66b087e 0x179a02dc565083a 0x11c28c406181ba))) (q (q (w 0x3c0284047804e 0x22dc34b400f8012 0x19600988ca80c7 0xee434440878816) (w 0x2441c940898c92 0x22c3224091871a 0x174404085648117 0x16fc22185d68143)) (q (w 0x3861f382ec81bb 0x852076c86f0bb5 0xe7c38088a503a2 0x4ac211832f0de6) (w 0x98405a40fd8802 0x42619782148207 0x51402e810301f9 0x40e1a2809081fb))))) (q (q (q (q (w 0x466273843f0a05 0x51402e86ed0169 0x239405040fd81fa 0x49417682eb1172) (w 0xdc409640a185d6 0x47e0df8188823b 0x624092c1770001 0x4ee18087ae825b)) (q (w 0x4f6009821302f5 0x8020acc3b500ad 0xa1c2c3417b847e 0xbbc15186b28303) (w 0x93c1c9419388f2 0x8cc0cac12f04a6 0x180406a85e68333 0x10cc05a419b8a72))) (q (q (w 0x54615c8150816b 0x20f20d3c2fb05d5 0x9ac2ac40098012 0x43e0878280835b) (w 0x22a2004c0850011 0x1982042c071127a 0x6fc0f540298052 0x6c617d8262835f)) (q (w 0x1ac20dbc89110d9 0x1dba00fc023003e 0x4c4634023831a 0x9ac46a8462831b) (w 0x71643d85008373 0x18ac11580b910fd 0x72e16f84628173 0x21fa0e6c3f708c5)))) (q (q (q (w 0x1ff20e8c03b0916 0x3c431141d382fa 0x7d405c81d081e3 0x23604684628173) (w 0x11ea0e8c3f308c5 0x2e42cd41dd8172 0x254376803083cf 0xb3405240318802)) (q (w 0x5dc239847707e2 0x5fc2c380390102 0x407e81850062 0xd642c080008063) (w 0x190a018c93d0062 0x282052c64b087a 0x2fc16680b505e6 0x1a0a050c1850b0e))) (q (q (w 0x294137891d087a 0x417980ba814b 0xe40bf808105de 0x1d423980a1014a) (w 0x3f40c285870062 0x32c36140318002 0x2860cf86c28073 0x41a052c0b9101d)) (q (w 0xee44b440bb8172 0x1ec17e8192817f 0x5fe0f080e6820f 0x118a0cfc0b90fe1) (w 0xfd423141e187e2 0x7c61a2846283d7 0xd2a0fac6d308c5 0x2e411c41f987be)))))) (q (q (q (q (q (w 0x81605c833e8403 0x118a103c0b90675 0x1014231420f8802 0x84e05c842c8423) (w 0x10aa10ac0b9085d 0xb54231422d8172 0x8d605c833c8467 0x118a0c2c18508c5)) (q (w 0x2e439a4187830e 0x8e61ef8348846f 0x14ca11dc7a308c5 0x1e3c231423d8172) (w 0x48e05c81228487 0x118a128c32908c5 0x2e40e042539046 0x95645f84628383))) (q (q (w 0x118a06ac0b901a9 0x1eec231425b84ea 0x9c6471846284bb 0x118a071c0b901c5) (w 0xf7c01e42759316 0x1fe1ef807e807b 0x52213cc7a708c5 0x2124231414987be)) (q (w 0x5161ef814484f7 0x572041c3df0105 0x2e40a6415d87be 0x76e05c81da829b) (w 0x118a035c0b900d5 0xfb4231407d80fa 0xa163c584628507 0x118a095c12b08c5)))) (q (q (q (w 0x236423142878e2e 0xa4e05c88688523 0xf3a094c0b90251 0x2e40ef42958172) (w 0xf7c05c828a83bf 0x25604a84628517 0x118a07ac0f508c5 0xf7c41840ef81de)) (q (w 0xa6e38584628533 0x6620c0c3df0301 0x40c23141998172 0x3761ef80dc8207) (w 0x2205cc0b90335 0x2d4231400987be 0x66e4d78462816b 0x5fa018c03108c5))) (q (q (w 0x55c0ba417f87be 0xa7618d820682eb 0x17c42f388b70bc5 0xa8615c8204853f) (w 0x782076c0ed03b9 0xfe410942bb859a 0x8361068952857b 0xcca116c3f90459)) (q (w 0xab4149427d84fa 0x9e013855e8583 0xe74128827d04d1 0x3b213ec1f1104a) (w 0x882076c5bf0452 0x1922110c26106aa 0xe04078417f82fe 0xd4c11040f184ae))))) (q (q (q (q (w 0x30c17d81fa8443 0x179c06b829e83f7 0x141448b829281af 0x6a60d484f28453) (w 0xa3212bc2211019 0xa4a14fc2ad0f56 0x18406b42c58572 0x88449e800a80c3)) (q (w 0x35e0ac82968017 0xeec33880c90ae1 0x5661ab83530766 0x18fa110c40b0f49) (w 0x158a163c675075e 0xadc4b4898d0096 0x18fc12d85870ae2 0xd4c04f805d0192))) (q (q (w 0x197c1ab835504c2 0x1cc29e404b8cea 0x231c38081f701b6 0x15c40af865f0816) (w 0xd5c1a981d70192 0x12e0258675118e 0x18fc12d87e512d1 0x127c2c38143059a)) (q (w 0x98402580fd028a 0x14f2025c47306aa 0x36c179831b103e 0xd5413882870486) (w 0x4e432f88c706ae 0x19c421e8681088a 0x36412f40738096 0x102c0fb80db0a7a)))) (q (q (q (w 0x10f434084450cbe 0x231c33e85cf0ce2 0x4e403980df04ba 0x1c041a9804b06b2) (w 0x12c338843d0d02 0x244187876e8097 0xd641a9809f0272 0xd4c04a86ec80e7)) (q (w 0x2561ac804b00e6 0x10f433883130121 0x1cc24f80950b4e 0x15c2025c3530096) (w 0x18fc165816d0176 0x9841eb891b0d86 0x12c1ab835504ca 0x9742e785870842))) (q (q (w 0x902039c35306b2 0x88433e40958096 0x36e1de863e81b3 0x1cc01a857101b2) (w 0x5643d240d98b4e 0x19f406c86d912d2 0x102c1aa8353006a 0x77201ac5a700e6)) (q (w 0x12c205857101b6 0x12c0b682ca8097 0x173c20d83d71236 0x9941308073006a) (w 0x15c201ac35706aa 0x266c24f404b81b6 0x6ac2c940d98536 0x246c0ab85a7118e))))))) (q (q (q (q (q (q (w 0x1bb201ac0350bd6 0xd406dc7010212 0x193a084c1d7006b 0x1cc04a81438832) (w 0x35a039c1090bd6 0xd5c1a9804b0192 0x25201ac03500e6 0x193a039c035058e)) (q (w 0x2560398969083a 0x35e2e784210c9d 0xd541a980950db2 0x6ac4d4409580e6) (w 0x36c2d380950ae2 0xd433a88c70bd6 0xd4c0a1825c806b 0x1cc06b803506b2))) (q (q (w 0x3640a281dc806b 0xd40098529044a 0x106c06c407385ce 0x4c2e7852900e6) (w 0xa0c3384073806a 0x27c21e829b093e 0x3aa04ac0730b4e 0xd5c1a9804b0756)) (q (w 0x12c04a81dc8097 0x19401a404b8cea 0xd400980d680cb 0x254032804a812b) (w 0x174052863e8097 0x19d404a804b044a 0x12e03980350026 0xf5c48d816f0595)))) (q (q (q (w 0xd5c1aa826504c2 0x1ff201ac0350096 0x55c11b404b824a 0x10f40ee405d836a) (w 0x154c065850c80cb 0x25601a880c80e7 0x210204fc03504d1 0xd42c040d7806a)) (q (w 0x36e01a894a81b3 0x162075c0350b1d 0xd40904059806a 0xae01a802a8213) (w 0x240a090c0351131 0xd40d94125806a 0x56601a89248287 0x7ca038c03500e1))) (q (q (w 0xd4042415f806a 0x8e01a8022810b 0x9f20b7c0350419 0xfe40f54035806a) (w 0x6ce0f386108357 0x92c12380d10c29 0x31606285ae81a3 0x97c0ab81f702bd)) (q (w 0x155a0afc1bd0402 0x91c0d340d181a2 0xdbc11641a78496 0x92412386a4837b) (w 0x79e31486190c22 0x7ae084893d0725 0x184412482470189 0x8060f886da83e7))))) (q (q (q (q (w 0x1bec35d81870489 0xbf403b8511039e 0xa3c20e82eb0266 0x91c10081eb0c42) (w 0x3442e181f30496 0x18542ab81e70c32 0x79c05781b2830f 0x2be0c380310c4a)) (q (w 0x2bc20e800b0c41 0x104c0d340af8c2a 0x18c20c3c6190c2a 0x18a2057c187015e) (w 0x225c1b185af0762 0xbf43188511039e 0xbac0d3807705e6 0x92c12386150266))) (q (q (w 0x61e23c80d10b86 0x2bc31084170265 0x3440a185c28267 0x1852099c13300ee) (w 0x102c0ee80af0832 0x2be06885c30026 0x61e09981870c31 0xfc314888509d5)) (q (w 0x2be0c380ae834f 0xaac35282b9034d 0x4341248247054a 0x4cc30884750c32) (w 0x31406885c3015e 0x92412385570c22 0x3dc05680f2815f 0x3160858131032a)))) (q (q (q (w 0x6440ad890d0b0d 0x11d408080c501fa 0x3461ad823908e6 0x5240ae820b0105) (w 0x3f422180130bba 0x25c07b410b8322 0x7c0a140978262 0x2304326401f812e)) (q (w 0x55c00f8295056e 0x53c1ca8289007e 0x4bc06488e90d62 0x8e423a80d10216) (w 0x14a4300401f86b6 0x10842ba403f8cd6 0xea04bc0130b0e 0x7e0a38139003e))) (q (q (w 0x772064c0cb0cd5 0x7c40e540d18062 0x326064856e81ef 0x7c414881bd03a1) (w 0x68c0bb81010002 0x4a2085c4150342 0x21c0684133810e 0x51e04381dc81a3)) (q (w 0x46c0e6418781fa 0x40c12a83130323 0xa4328410383e2 0x8cc0c881e08053) (w 0x3c4098828101e6 0x3c61ad81f1021e 0x43e4c688fb0d11 0x64608788fb0389)))))) (q (q (q (q (q (w 0x6440d1c8fb0c91 0x646146801d0b0e 0x161c0c888fb0ad9 0xc078828d003a) (w 0x57405240f190fe 0xa3420c82050296 0x52e0438587003a 0x13bc32484830c89)) (q (w 0x21fc00e85870296 0x21fc14688fa8297 0x2920aec587003a 0x3ec066823d05d2) (w 0x1a5c2b68501038a 0x52c07881a302ba 0x21fc00e8587051a 0xba40ee40cd810e))) (q (q (w 0x3aa078c0870552 0xefc1da81fb08b6 0x56c1ce825281d7 0xa9c078828901f6) (w 0x8f4022810f01d6 0x14040e282b903b6 0x21fc00e85870ada 0x7f40a64045819a)) (q (w 0x812075c18d00ee 0x11443f82fb003a 0x3ac27240f18b0e 0xa8c27c880105de) (w 0x16404c40eb8772 0x137407581dd0232 0x3c448b82b909ce 0x161c02282fb0826)))) (q (q (q (w 0x33443f8003003a 0xea022c297010e 0x10640ee80cd875e 0x23ba075c087016a) (w 0x96012832503b2 0xebc0ee82e90552 0x8d417980eb013a 0x21c00e828d040a)) (q (w 0x77401b8204813b 0x21409a4037810e 0xc94042853e81d7 0x3044c6803701d6) (w 0x2144b44025804a 0x3ae14b80450772 0x2d4095881101ad 0x3ac0ee8419041e))) (q (q (w 0x27400e831b004a 0x21fc02280fd052e 0xca012c0870b0e 0x7401282350572) (w 0x141a012c29710fe 0xce2af855b058a 0x2942b8892d0cc9 0x4c2e584210176)) (q (w 0xb43324045810e 0x88c0ab8167036a 0x198402286010172 0x10c07e898d0526) (w 0x2c2016c0870b0e 0x14c0b1816500de 0x2bc0fe80d50382 0x14c022860080a7))))) (q (q (q (q (w 0x162432e85e70146 0xb415c82b50562 0xa2016c0fd0b0e 0xae4102898d0016) (w 0xcc021802d0a32 0xa62c3801d004a 0x192c029822b0bf9 0x10413182bf0586)) (q (w 0x160c2f188bb0526 0x18ec48585150c7a 0x9400e85870052 0xa411485388053) (w 0xa6012801d0b0e 0x21c30081c70445 0x5f40d580e2805b 0x172c3bb81bf02ee))) (q (q (w 0xbb4166802d0026 0xa4c2f386f90cd2 0xcc03d80291212 0x21c2c3801d004a) (w 0x5840a48034805b 0xa8c33081dd00aa 0x186c37c82ef112a 0xa342c3807b0c76)) (q (w 0xcc0168945010e 0xa4484801d0b0e 0xa8428a402d804a 0xa4484802d0a32) (w 0x262014c025003a 0x48c0ee83f90ede 0x140417787290546 0xacc15b85870222)))) (q (q (q (w 0xa7a016c087040a 0x13a427c81fd02ea 0xb407e822b0252 0x30418f84b1098e) (w 0xacc15782070636 0x136c03d8205051a 0x136427384dd09ea 0xa427984ef0352)) (q (w 0x21c2c3801d004a 0xa8c0ee401d815e 0x9604384210ab2 0x192014c0bf028d) (w 0x21c0d0402d810e 0x1060b4860a8067 0xa2a022c08b0f69 0x41c0ee4053810e))) (q (q (w 0x21c33286550a42 0x1754012820480cb 0x34c065860b0026 0x15a4322852100ca) (w 0x25da012c6650caa 0x21c12f4065810e 0x26604381a480df 0x1e9204ec0870f51)) (q (w 0x21c3f440a3810e 0x2be04387ae814b 0x1d72058c0870b45 0x21c07240b5810e) (w 0x2ee04381368173 0x1aa060c08702e1 0x21c0f1406b810e 0x356043822681a7)))))))) (q (q (q (q (q (q (q (w 0x66206bc0870281 0x21c0cf40e5810e 0x3c6043813a81d7 0x42a087c08702bd) (w 0x5dc0194087810e 0x9e02380268217 0x1a2023c41302a9 0x104439440698826)) (q (w 0x46606582928223 0x452032c41100c9 0x104c078412385fa 0x4a620e814681e3) (w 0x16c0a3412b89f2 0x4d603f814680b7 0x1d0c079800502f1 0xc0e786bb011e))) (q (q (w 0x4bc0b68020800b 0xfe415d4021849a 0x1060b6804081e7 0x33e2ee80cf0aa5) (w 0x51a09bc43b028d 0x22c023413b805e 0xab405741418a42 0x148c065856c815f)) (q (w 0x52e055816e8197 0x51a0a6c443028d 0x40a34155827e 0x56e0cb866082af) (w 0x25ea067c0cf0bcd 0x42c000415d8072 0x57e08080b88217 0x58e14982a30fc5)))) (q (q (q (w 0x21b2037c1f700dd 0x2ac40d416581b2 0x1ffc2f185350312 0x1ec31d81bb020a) (w 0x3f402940ab8c72 0x142417e858682cf 0x4de09b85a682d3 0x85a0b4c16910fd)) (q (w 0x196c06081c7053a 0x196432685ff0146 0x51a051c013007a 0x16434b416f807a) (w 0x192409c88b700b3 0x10ec2d381690cd2 0x5d641480e282e3 0x5a40c68171038e))) (q (q (w 0x1f243444171807a 0x75406d41918c92 0x5bc0b880770026 0xca03bc1690146) (w 0x176429481c301c2 0x1242c3803d0bea 0x9fc08f40338886 0x5d2041c0dd0106)) (q (w 0xcc04185290386 0x1240a3843b0b4e 0xf40b480770b0e 0x1de06586688067) (w 0x32429480730291 0x1dc075843b0886 0xcc00680130aea 0x1924083856c8067))))) (q (q (q (q (w 0xb0407840738c1a 0x2ec012801300e6 0x1cc23a803d038e 0xcc00981690b0e) (w 0x8541b7821a80ef 0xef42b8810d05de 0x18ec07f807b038e 0x63403b855f0cd2)) (q (w 0xcc01e81690b0e 0x15b40b1864880ef 0x171c0b185508107 0x1dc2c38083037e) (w 0x28e0b4803d0066 0x15d2064c1630bc5 0x161c02480c9020a 0x5a401e803300ee))) (q (q (w 0x34c09f40c98146 0x32e08781f9035a 0x169c04e81f70155 0x41c01285c70196) (w 0x20c02484750176 0xf401980770b0e 0x5fa04ec0a302d2 0x2740b185fd0a52)) (q (w 0xcc01e81690192 0x27636180a30b0e 0x179c2dd80e5007d 0x6fc1de857103a6) (w 0x19a42e580c30c76 0x161c024809d0abe 0xce019803d00ee 0xce019803910fd)))) (q (q (q (w 0x1e00380710335 0x9d201ec0af0525 0x202c07183f9059a 0xd4031403f838e) (w 0x1c6324863300c7 0x9e203bc9670d11 0x104c04982cd057a 0x1b0c0a3809d838e)) (q (w 0x28e2098169031a 0x741fc832f0edd 0x944052812501ce 0x761c1839d043e) (w 0x35c022c4130089 0x104c0e3801d0146 0x5a401989290b0e 0x15a40b98564814b))) (q (q (w 0x5a40e3801d014a 0x24a42c380a30826 0x4c0b480790066 0x24a42c380a30826) (w 0x112c034401d8066 0x104c0a381c70162 0x181c21f813280d3 0x169c03485dd0bfa)) (q (w 0x4c01980a3003a 0x1b0a00ec5871252 0xcc00e88c7007e 0x762c389290026) (w 0x104c0b480af0231 0x40c281690036 0x40c28113016e 0x740c684130182)))))) (q (q (q (q (q (w 0x6e01989290b0e 0x191200ec0730cb1 0x2ec2c38107007a 0x634361801d038e) (w 0x5a400d847508f2 0x9cc04f401b8026 0x9ec3dc82110b16 0x186c0f8800704f2)) (q (w 0x76177864c800f 0x58413780070cc1 0x15404982cd003a 0x157c03d803f028e) (w 0x193401981690c76 0x6c30086690df2 0xd401540078026 0x18ec07f83af0cca))) (q (q (w 0x6c30d80070186 0x1e009800d0066 0x2d200dc16b00d9 0xd7c05c401d83e2) (w 0xfe0d6801c8057 0x171c03e80350135 0x154401989670ba2 0x161c36380ed0b8e)) (q (w 0x51a01ac169000e 0x161c363803502a6 0x1642d34035800e 0x354149843f056e) (w 0x190202cc5f50c92 0x274022821901d2 0x1a42d3810f028e 0x7b402c86c302d2)))) (q (q (q (w 0x1c2c386c70066 0x18c3244045806a 0x1dc0a3843f0b4e 0x1662fa86490ada) (w 0x156201fc1bf007d 0x6c0114063833a 0x22c2ac401b9202 0x8c1b8818a8047)) (q (w 0x60c10a83f90036 0x6fc0a3803f00c6 0x8e0df80868037 0x6c01181270ab1) (w 0x5a40228059028e 0x1f402485870d8e 0x6e01a80070066 0x44a011c0fb028d))) (q (q (w 0x8c0df8147025a 0x161c36380350036 0x1c2ba401b800e 0xd601f80708047) (w 0xfe01a820901ed 0x169c08780d70281 0x7b401f819100d2 0x161c363803302d2)) (q (w 0xfe01180070092 0x161c01981690069 0xd601180070092 0x2642ac81010371) (w 0xcc01a80f702ee 0x1c02485870d8e 0x14a403140358046 0x16608a8606808b))))) (q (q (q (q (w 0x4bc0b5815f029d 0x45c0d8853e80c7 0x161c091820302ee 0x1142d381bf00b2) (w 0x19432040458b0e 0x18c08e864480b3 0x17f432080590ae2 0x6440df8147008a)) (q (w 0x1b1c0b4803f006a 0x6c00380490b0e 0x62201ac6c30046 0x429481770386) (w 0x161c3638147031e 0x51c0d78000807f 0x1c2c386c7007e 0x6e01a80230036))) (q (q (w 0x15b40df810b028d 0x1b1c01180350036 0x6e00380490b0e 0x9ac00e802b0c81) (w 0x24b40f24023837e 0x1e042b881c9007a 0x1b0c0b185590046 0x12400d85750106)) (q (w 0xcc00385870d8e 0xd74330401b82d2 0x21c10a80b9008e 0x8e3348147037e) (w 0x30c07f821d0039 0x172c2af81bf0046 0x5a4024801b0cd2 0x1c2c386c70066)))) (q (q (q (w 0x25200ec0390037 0x5741d785710082 0x4f40a58055028e 0x3401380190462) (w 0x161c05e86c70c76 0x1424003801b003a 0x2c4b38968800f 0x660c08587052e)) (q (w 0x18ec005805f0cc1 0x161c0c081690032 0x107400589688033 0x29c048401b8b0e) (w 0x24f406c81090062 0x6400ec007028e 0x66003801b030e 0xebc0be822f0bf9))) (q (q (w 0x11d4012857500c2 0x17412b401b88f2 0x8e0c6810d00ce 0x1c01180850035) (w 0x214059401b8032 0x1c00d80238ae2 0x77c047401b8032 0x6ec0354027821a)) (q (w 0x6542fe80270b8e 0x940e483af025e 0x11e423a8007010a 0x1c01180190036) (w 0x41c14b401b8032 0x8e0f4873701fe 0x23a200dc0190036 0x722012c165062e))))))) (q (q (q (q (w 0x640038103010a 0x1b0c00c80230036 0x14a40b3400d801a 0x106409b8587000e) (w 0x3200cc00d0b0e 0x3f200dc147012e 0x6400d8473003a 0x2140664019800e)) (q (w 0x1e00c8007052e 0x3400a827704cd 0x1e28480070032 0x180437b80e50bcd) (w 0x2040c9817a801b 0x1ac200cc17d0b0e 0x3140a181ff00a2 0x6e09888c5025e))) (q (q (w 0x762f6815109cd 0xc5c0ac800f0531 0x178a007c12f11d2 0x6c11c800f003a) (w 0xe4a00ec2390b0e 0x48400b824f116a 0x4c4003800900a2 0xbec00c88808013)) (q (w 0x2409a81e90112 0x161c00e81d70886 0x1c001800b0472 0x179c00d800e8013) (w 0x8e40a680070006 0x2c00480ff00fe 0x240b680948013 0x4ca00bc0070006)))) (w 0x161c2f685e3003e 0x33 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(1,1425561),(2,9298280516122008019097),(3,152),(4,9150643512035150553119),(5,231),(6,614089290961820451464339210272),(7,71032730672953978352959603),(8,102262702284858),(9,1581239),(10,16108011631),(11,9150670557275635998751),(12,72544035516921804625961018),(16,623992812678254208251904516241),(18,129207784399023),(20,126452025442383),(22,68727396483179),(23,15436529783),(27,302090618624732396830691950606),(29,1966192),(37,70726698877953485316546582),(41,67077927714903),(43,1917034),(45,126452025376798),(55,851246854389030944),(58,15705358563),(63,15436013683),(70,1099002566376079474),(80,12885696545),(84,12886179873),(95,15435948111),(98,8670987630975894544551),(99,12885540897),(103,105565598990369),(104,1121524957995483246),(108,179),(111,15704998011),(114,8670811983985437507616),(119,102816619380850),(121,124252666609747),(122,56524034345510701504708722),(124,124804368777350),(126,16711630971),(127,15435948128),(136,4464575989931483717654),(141,2007219),(148,67077592113239),(149,8486150859330327076880),(152,129207784300683),(154,126452025417838),(156,15704481907),(157,126456052007022),(159,15705358447),(161,1499286),(162,12483256435),(163,8188248174),(166,64878904459323),(168,3800466176182080233489),(170,128658296488054),(171,128654806794350),(172,1433742),(173,126456722931745),(188,102816284008587),(189,1116998272918601778),(194,102816619585650),(195,136901680873582),(202,129205704024239),(203,1035933474257379361),(219,581890458266250536892253683846),(230,124258908258418),(245,1925322),(250,7158178972145177116786),(265,545000433883217976),(284,15436898419),(285,1017928977057505394),(287,1116998272918601785),(300,9335137998015013806255),(310,72542411802570718104207392),(317,124257096065138),(322,842273747041992818),(331,78),(510,8670811983992216232071),(609,1035908187906162790),(660,16980123835),(698,1490998),(707,86),(723,2064508),(861,828762948495417479),(865,30),(866,16644882551),(891,1116998272918749241),(1078,1058448728716075162),(1087,96),(1115,508960090113040416),(1123,1572928),(1124,824256600088977543),(1140,1058470170803527855),(1149,544988887064903712),(1172,2031736),(1174,16174817455),(1182,227),(1216,6442901527),(1224,1139539910891790493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x50c18b83fd036d 0x4c40ca88e9018a 0x8e400380030032 0x178c008826c8033) (w 0x22dc0bd40118bea 0x21b417d81770076 0x4447483171252 0x161c11c80070006)) (q (w 0x2c00480170032 0x1c0018019001a 0x53400b80090016 0x2c03f8017002a) (w 0x14010800e8013 0x8e4003819504b2 0x3f403f8028800b 0xc0048005052e))) (q (q (w 0x61a002c00b000e 0x24002801500fe 0x1c00180250016 0x16361800b0472) (w 0x4e4005807f02a9 0x26440544005800a 0x10ec22185a7019e 0x1400380030272)) (q (w 0x31a004c00b026a 0x2c00481970772 0x3fc0044005800a 0xa002c00b000a) (w 0x260028007125a 0x106400a8145028d 0x36004800b0b0e 0x542c3843b00a5)))) (q (q (q (w 0x3429485a70012 0x1982002c0050016 0xc4c0e640098252 0x1449e80d903d6) (w 0x3e0a88500801b 0x4ac15c8043006d 0x340aa4011817e 0x3406f800b0d8a)) (q (w 0x440268158802f 0x161c20e86410986 0x3403a827b01fa 0x73c35d80050016) (w 0x51c0038003002e 0x2c00680fd027e 0x3f409f805b002e 0x2400b800b001a))) (q (q (w 0x2c006813f0b0e 0x4fc09d801701fa 0x5c07e800b001a 0x24094815a8013) (w 0x3409f801701fa 0xa12004c5870016 0x3e407a823b062a 0x2b40774011800a)) (q (w 0x6140bc88c90022 0x460038003000a 0x7d200bc2b911f5 0x140ac804f009a) (w 0x6e08885868033 0x7600480110ae9 0x13e2007c00f0d11 0x3e00780170036))))) (q (q (q (q (w 0x1bc46340178b0e 0x5c00c892903de 0x1c0018195025e 0x161c00e80810016) (w 0x20400740178012 0x444311400f8b0e 0x400789290032 0x20400b813f028e)) (q (w 0x161c0038003003a 0x24008800b005e 0xbb407982128003 0xbec04080e500ea) (w 0x17f432485c7047e 0x1c00180050002 0x44005802f0b0e 0x12a000c6c30012))) (q (q (w 0x3fc4c0814701ca 0x18042af85cb0dee 0xbc00380030002 0x600480110016) (w 0x14006813f01a1 0x24008800b005e 0x643f80a10002 0x5408d800d02ad)) (q (w 0x1449e892d011a 0x2c01780070006 0xb2001c0010026 0xbc0068057027e) (w 0x14a42d380130016 0x10006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h84 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1510,Z2992,(R Z4070 u112 112)⟩,⟨Z531,(R u98 Z1828 98),(R u63 Z3267 63),Z4152⟩,⟨Z917,Z2233,Z3916,Z917⟩,⟨Z1260,(R Z2699 u84 84),Z3992,Z1260⟩⟩,⟨⟨(R u65 Z126 65),(R u63 Z1562 63),(R u63 Z3037 63),Z4091⟩,⟨Z618,(R u98 Z1950 98),Z3496,Z618⟩,⟨(R u18 Z984 18),Z2343,Z3936,(R u18 Z984 18)⟩,⟨(R Z1364 u155 155),Z2787,Z4013,(R Z1364 u155 155)⟩⟩,⟨⟨Z308,(R (R Z1656 u95 95) u128 128),(R u63 Z3135 63),(R Z4108 u103 103)⟩,⟨Z779,Z2028,Z3747,Z779⟩,⟨Z1129,Z2488,Z3956,Z1129⟩,⟨Z1406,Z2863,Z4035,Z1406⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1737 98),Z3223,(R Z4135 u112 112)⟩,⟨Z815,(R u98 Z2157 98),Z3899,Z815⟩,⟨Z1192,(R Z2616 u179 179),(R Z3973 u79 79),Z1192⟩,⟨(R Z1470 u157 157),Z2918,Z4052,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1515,(R Z3015 u90 90),Z4074⟩,⟨(R (R Z564 u79 79) u107 107),Z1852,(R u63 Z3271 63),Z4156⟩,⟨Z940,Z2269,Z3921,Z940⟩,⟨Z1280,Z2732,(R Z3999 u112 112),Z1280⟩⟩,⟨⟨Z185,(R u63 Z1569 63),(R Z3092 u188 188),Z4095⟩,⟨(R u109 Z653 109),(R (R Z1983 u47 47) u167 167),Z3582,(R u109 Z653 109)⟩,⟨Z1037,(R u109 Z2361 109),Z3942,Z1037⟩,⟨Z1370,(R Z2805 u86 86),Z4017,Z1370⟩⟩,⟨⟨Z317,(R u34 (R u1 Z1666 1) 34),Z3183,(R Z4112 u103 103)⟩,⟨Z783,Z2056,Z3816,Z783⟩,⟨(R Z1154 u151 151),Z2538,Z3960,(R Z1154 u151 151)⟩,⟨Z1418,Z2878,(R Z4039 u107 107),Z1418⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R Z1745 u66 66) 98),(R (R Z3227 u125 125) u128 128),(R Z4139 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),Z2178,Z3903,(R (R Z827 u79 79) u112 112)⟩,⟨Z1216,(R (R Z2642 u119 119) u123 123),(R Z3977 u79 79),Z1216⟩,⟨Z1479,(R Z2934 u185 185),Z4057,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1536,(R u63 Z3023 63),(R Z4079 u103 103)⟩,⟨Z598,Z1905,Z3317,Z4160⟩,⟨Z963,(R u111 (R u109 Z2306 109) 111),Z3926,Z963⟩,⟨(R u18 Z1290 18),(R (R Z2750 u119 119) u125 125),Z4005,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1606,Z3111,Z4099⟩,⟨(R Z692 u142 142),Z2015,Z3639,(R Z692 u142 142)⟩,⟨Z1065,Z2374,Z3947,Z1065⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2815 63),Z4021,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 (R u65 Z1694 65) 98),Z3196,(R Z4118 u107 107)⟩,⟨Z789,(R Z2089 u45 45),Z3848,Z789⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),(R Z3964 u79 79),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1439,(R Z2884 u184 184),Z4044,Z1439⟩⟩,⟨⟨Z486,Z1769,(R u63 Z3234 63),Z4144⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2196 u47 47) u171 171),(R Z3907 u107 107),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2652,Z3982,(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4061,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1551 u86 86) u90 90),(R u63 Z3030 63),(R Z4085 u112 112)⟩,⟨Z614,(R u98 Z1932 98),Z3488,Z4164⟩,⟨(R u18 Z971 18),(R (R u109 Z2327 109) u125 125),(R Z3931 u112 112),(R u18 Z971 18)⟩,⟨(R u18 Z1303 18),Z2767,Z4009,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1631 u160 160),(R (R Z3122 u123 123) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z721,Z2020,Z3649,Z721⟩,⟨(R u18 Z1083 18),(R (R Z2456 u47 47) u176 176),(R Z3952 u112 112),(R u18 Z1083 18)⟩,⟨Z1399,(R u63 Z2823 63),Z4030,Z1399⟩⟩,⟨⟨Z399,(R u98 Z1731 98),(R Z3201 u190 190),(R Z4122 u107 107)⟩,⟨Z793,(R u34 Z2122 34),Z3895,Z793⟩,⟨Z1184,(R u98 (R u82 Z2587 82) 98),(R Z3968 u79 79),Z1184⟩,⟨Z1454,(R (R Z2907 u119 119) u128 128),Z4048,Z1454⟩⟩,⟨⟨Z518,(R u34 Z1813 34),(R u63 Z3241 63),Z4148⟩,⟨(R u82 (R u65 Z866 65) 82),Z2228,Z3912,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,Z2679,Z3986,Z1236⟩,⟨Z1501,Z2965,Z4065,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1512,Z2994,Z4071⟩,⟨Z541,(R u98 Z1836 98),(R u63 Z3268 63),Z4153⟩,⟨Z922,Z2240,Z3917,Z922⟩,⟨Z1273,Z2700,(R Z3993 u103 103),Z1273⟩⟩,⟨⟨(R u65 Z128 65),(R u63 Z1563 63),Z3071,Z4092⟩,⟨Z621,Z1964,Z3500,Z621⟩,⟨(R u18 Z985 18),Z2344,Z3938,(R u18 Z985 18)⟩,⟨(R Z1366 u155 155),Z2793,Z4014,(R Z1366 u155 155)⟩⟩,⟨⟨Z309,(R (R Z1657 u95 95) u128 128),(R u63 Z3137 63),(R Z4109 u103 103)⟩,⟨Z780,Z2029,Z3756,Z780⟩,⟨Z1133,Z2499,Z3957,Z1133⟩,⟨Z1407,Z2869,Z4036,Z1407⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),(R Z4136 u112 112)⟩,⟨Z817,(R u98 Z2158 98),Z3900,Z817⟩,⟨Z1196,(R Z2619 u179 179),(R Z3974 u79 79),Z1196⟩,⟨(R Z1471 u157 157),Z2919,(R Z4053 u103 103),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1516,(R Z3016 u90 90),Z4075⟩,⟨Z565,(R Z1877 u45 45),(R u63 Z3272 63),Z4157⟩,⟨Z960,(R (R Z2271 u107 107) u112 112),Z3923,Z960⟩,⟨(R Z1282 u90 90),Z2736,(R Z4000 u112 112),(R Z1282 u90 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u63 Z1571 63),(R Z3093 u188 188),Z4096⟩,⟨(R u109 Z654 109),(R (R Z1984 u47 47) u167 167),Z3632,(R u109 Z654 109)⟩,⟨Z1038,(R u109 Z2363 109),Z3944,Z1038⟩,⟨Z1381,(R u63 Z2808 63),Z4018,Z1381⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1668 1) 34),Z3184,(R Z4113 u103 103)⟩,⟨Z784,(R (R Z2059 u103 103) u112 112),Z3823,Z784⟩,⟨(R Z1155 u151 151),Z2539,(R Z3961 u79 79),(R Z1155 u151 151)⟩,⟨Z1426,(R Z2880 u184 184),(R Z4041 u112 112),Z1426⟩⟩,⟨⟨(R u65 Z449 65),Z1746,(R Z3228 u125 125),(R Z4140 u112 112)⟩,⟨Z830,(R (R Z2191 u47 47) u171 171),Z3904,Z830⟩,⟨Z1217,(R (R Z2645 u119 119) u123 123),(R Z3978 u79 79),Z1217⟩,⟨Z1481,Z2946,Z4058,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1542,(R u63 Z3024 63),(R Z4080 u103 103)⟩,⟨Z603,(R u34 Z1916 34),Z3324,Z4161⟩,⟨(R Z964 u84 84),(R u111 (R u109 Z2313 109) 111),Z3927,(R Z964 u84 84)⟩,⟨(R u18 Z1293 18),(R (R Z2752 u119 119) u125 125),Z4006,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1617,(R (R Z3118 u123 123) u128 128),Z4100⟩,⟨Z701,Z2016,Z3641,Z701⟩,⟨Z1069,Z2375,Z3948,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2817 63),(R Z4023 u107 107),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z369,(R u98 (R u65 Z1695 65) 98),(R Z3198 u190 190),(R Z4119 u107 107)⟩,⟨Z790,(R u109 Z2096 109),Z3849,Z790⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z3965 u79 79),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2897,Z4045,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z498,Z1782,(R u63 Z3237 63),Z4145⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,(R Z3909 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2670,Z3983,(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4062,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1552 u86 86) u90 90),(R u63 Z3031 63),(R Z4086 u112 112)⟩,⟨Z615,(R u98 Z1937 98),Z3489,Z4165⟩,⟨(R u18 Z972 18),Z2329,Z3933,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),Z2776,Z4010,(R u18 Z1306 18)⟩⟩,⟨⟨Z288,Z1643,(R u63 Z3125 63),(R (R Z4105 u103 103) u112 112)⟩,⟨Z722,Z2021,Z3661,Z722⟩,⟨(R u18 Z1087 18),(R (R Z2458 u47 47) u176 176),Z3953,(R u18 Z1087 18)⟩,⟨Z1400,(R u63 Z2824 63),Z4032,Z1400⟩⟩,⟨⟨Z402,(R u98 Z1732 98),(R Z3203 u190 190),(R Z4123 u107 107)⟩,⟨Z795,(R u34 Z2131 34),Z3896,Z795⟩,⟨Z1187,Z2594,(R (R Z3969 u79 79) u103 103),Z1187⟩,⟨Z1456,(R (R Z2909 u119 119) u128 128),Z4049,Z1456⟩⟩,⟨⟨Z519,(R u34 Z1814 34),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z4149⟩,⟨(R u18 Z891 18),Z2229,Z3913,(R u18 Z891 18)⟩,⟨Z1247,Z2681,Z3988,Z1247⟩,⟨Z1502,Z2966,Z4066,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1513,Z2997,Z4072⟩,⟨Z546,(R u98 Z1837 98),(R u63 Z3269 63),Z4154⟩,⟨Z934,Z2242,Z3918,Z934⟩,⟨Z1274,Z2701,(R Z3994 u103 103),Z1274⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1566 63),Z3087,Z4093⟩,⟨(R u109 Z651 109),(R (R Z1979 u47 47) u167 167),Z3553,(R u109 Z651 109)⟩,⟨Z1023,Z2345,Z3939,Z1023⟩,⟨(R Z1367 u155 155),(R Z2802 u86 86),Z4015,(R Z1367 u155 155)⟩⟩,⟨⟨Z310,Z1659,(R u63 Z3139 63),(R Z4110 u103 103)⟩,⟨Z781,Z2031,Z3794,Z781⟩,⟨(R Z1151 u151 151),Z2525,Z3958,(R Z1151 u151 151)⟩,⟨Z1412,Z2874,Z4037,Z1412⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1740 98),(R (R Z3225 u125 125) u128 128),(R Z4137 u112 112)⟩,⟨Z820,(R u98 Z2160 98),Z3901,Z820⟩,⟨Z1199,(R Z2620 u179 179),(R Z3975 u79 79),Z1199⟩,⟨(R Z1473 u157 157),Z2922,(R Z4054 u107 107),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1529,(R Z3017 u90 90),Z4077⟩,⟨Z596,(R u109 Z1886 109),(R u63 Z3273 63),Z4158⟩,⟨Z961,(R u111 (R u109 Z2303 109) 111),Z3924,Z961⟩,⟨(R Z1285 u90 90),(R (R Z2747 u119 119) u125 125),Z4002,(R Z1285 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1572 63),(R Z3094 u188 188),Z4097⟩,⟨(R u109 Z663 109),Z2011,Z3633,(R u109 Z663 109)⟩,⟨Z1063,(R u109 Z2364 109),Z3945,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2811 63),Z4019,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1689 65) 98),Z3185,(R (R Z4115 u107 107) u112 112)⟩,⟨Z786,Z2064,Z3843,Z786⟩,⟨Z1156,(R u34 (R u18 Z2557 18) 34),(R Z3962 u79 79),Z1156⟩,⟨Z1427,(R Z2882 u184 184),Z4042,Z1427⟩⟩,⟨⟨(R u65 Z452 65),Z1751,(R u63 Z3232 63),Z4142⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2193 u47 47) u171 171),Z3905,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1218,(R (R Z2646 u119 119) u123 123),(R Z3979 u79 79),Z1218⟩,⟨Z1490,Z2948,Z4059,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1547 u86 86) u90 90),(R u63 Z3025 63),(R Z4081 u107 107)⟩,⟨Z610,(R u34 Z1917 34),Z3325,Z4162⟩,⟨(R Z966 u84 84),(R u111 (R u109 Z2315 109) 111),(R Z3928 u103 103),(R Z966 u84 84)⟩,⟨(R u18 Z1297 18),Z2753,Z4007,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1629 u160 160),(R (R Z3119 u123 123) u128 128),Z4101⟩,⟨Z713,Z2018,Z3642,Z713⟩,⟨(R Z1070 u86 86),(R Z2381 u112 112),(R Z3949 u103 103),(R Z1070 u86 86)⟩,⟨Z1394,(R u63 Z2820 63),(R Z4025 u112 112),Z1394⟩⟩,⟨⟨(R Z377 u136 136),(R u34 (R Z1729 u2 2) 34),(R Z3199 u190 190),(R Z4120 u107 107)⟩,⟨Z791,(R u109 Z2109 109),Z3866,Z791⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3966 u79 79),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2898,Z4046,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z1794 u103 103) u107 107),(R u63 Z3238 63),Z4146⟩,⟨(R u82 (R u65 Z862 65) 82),Z2224,Z3910,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2671,Z3984,(R (R Z1234 u84 84) u86 86)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4063,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1557 63),(R u63 Z3035 63),Z4089⟩,⟨Z616,(R u98 Z1943 98),Z3493,Z4166⟩,⟨(R u18 Z981 18),Z2341,Z3934,(R u18 Z981 18)⟩,⟨Z1341,Z2781,Z4011,Z1341⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1654 u95 95) u128 128),(R u63 Z3126 63),(R Z4106 u103 103)⟩,⟨Z777,Z2025,Z3697,Z777⟩,⟨(R u18 Z1089 18),(R (R Z2459 u47 47) u176 176),Z3954,(R u18 Z1089 18)⟩,⟨Z1401,(R u63 Z2826 63),Z4033,Z1401⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),Z3221,(R Z4133 u112 112)⟩,⟨Z796,(R u34 Z2134 34),(R Z3897 u79 79),Z796⟩,⟨Z1190,Z2604,(R (R Z3970 u79 79) u107 107),Z1190⟩,⟨(R Z1468 u157 157),(R (R Z2910 u119 119) u128 128),Z4050,(R Z1468 u157 157)⟩⟩,⟨⟨Z522,(R u98 Z1826 98),(R u63 Z3265 63),Z4150⟩,⟨(R u18 (R Z900 u2 2) 18),Z2230,Z3914,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1248,Z2690,Z3990,Z1248⟩,⟨Z1503,Z2989,(R Z4067 u103 103),Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1514,Z3003,Z4073⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1839 98),(R u63 Z3270 63),Z4155⟩,⟨Z935,Z2265,(R Z3919 u79 79),Z935⟩,⟨Z1277,(R Z2722 u181 181),(R Z3996 u107 107),Z1277⟩⟩,⟨⟨Z172,(R u63 Z1568 63),Z3091,Z4094⟩,⟨Z652,(R (R Z1982 u47 47) u167 167),Z3559,Z652⟩,⟨Z1025,(R Z2354 u45 45),(R Z3940 u79 79),Z1025⟩,⟨Z1369,(R Z2804 u86 86),Z4016,Z1369⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1663 1) 34),Z3177,(R Z4111 u103 103)⟩,⟨Z782,Z2053,Z3799,Z782⟩,⟨(R Z1153 u151 151),Z2537,Z3959,(R Z1153 u151 151)⟩,⟨Z1413,Z2875,(R Z4038 u103 103),Z1413⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1742 98),(R (R Z3226 u125 125) u128 128),(R Z4138 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2163 98),Z3902,(R (R Z825 u79 79) u112 112)⟩,⟨Z1202,(R (R Z2641 u119 119) u123 123),(R Z3976 u79 79),Z1202⟩,⟨Z1478,Z2931,(R Z4056 u112 112),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1530,(R u63 Z3019 63),Z4078⟩,⟨Z597,(R u109 Z1898 109),(R u63 Z3274 63),Z4159⟩,⟨Z962,(R u111 (R u109 Z2304 109) 111),Z3925,Z962⟩,⟨(R Z1286 u90 90),(R (R Z2748 u119 119) u125 125),Z4003,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1573 63),(R Z3096 u188 188),Z4098⟩,⟨(R u109 Z664 109),Z2013,Z3637,(R u109 Z664 109)⟩,⟨Z1064,(R u109 Z2365 109),Z3946,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2814 63),Z4020,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1692 65) 98),Z3187,(R Z4117 u107 107)⟩,⟨Z787,Z2068,Z3847,Z787⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),(R Z3963 u79 79),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,(R Z2883 u184 184),Z4043,Z1430⟩⟩,⟨⟨Z472,Z1763,(R u63 Z3233 63),Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2195 u47 47) u171 171),(R Z3906 u103 103),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1228,Z2647,(R Z3980 u79 79),Z1228⟩,⟨(R (R Z1495 u95 95) u125 125),Z2958,Z4060,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1548 u86 86) u90 90),(R u63 Z3029 63),(R Z4082 u107 107)⟩,⟨Z612,(R u34 Z1923 34),Z3328,Z4163⟩,⟨(R Z967 u84 84),(R u111 (R u109 Z2317 109) 111),(R Z3929 u107 107),(R Z967 u84 84)⟩,⟨(R u18 Z1299 18),Z2755,Z4008,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1630 u160 160),(R (R Z3120 u123 123) u128 128),Z4102⟩,⟨Z720,Z2019,Z3644,Z720⟩,⟨(R Z1072 u86 86),Z2446,(R Z3950 u107 107),(R Z1072 u86 86)⟩,⟨Z1395,(R u63 Z2821 63),Z4027,Z1395⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1730 98),(R Z3200 u190 190),(R Z4121 u107 107)⟩,⟨Z792,(R Z2114 u107 107),Z3868,Z792⟩,⟨Z1182,(R u98 (R u82 Z2586 82) 98),(R Z3967 u79 79),Z1182⟩,⟨Z1447,(R (R Z2906 u119 119) u128 128),Z4047,Z1447⟩⟩,⟨⟨Z512,(R u34 Z1800 34),(R u63 Z3240 63),Z4147⟩,⟨(R u82 (R u65 Z864 65) 82),Z2226,Z3911,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,Z2678,Z3985,Z1235⟩,⟨Z1500,(R (R Z2964 u123 123) u125 125),Z4064,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1560 63),(R u63 Z3036 63),Z4090⟩,⟨Z617,(R u98 Z1944 98),Z3495,Z4167⟩,⟨(R u18 Z983 18),Z2342,Z3935,(R u18 Z983 18)⟩,⟨(R Z1363 u155 155),Z2782,Z4012,(R Z1363 u155 155)⟩⟩,⟨⟨Z300,(R (R Z1655 u95 95) u128 128),(R u63 Z3128 63),(R Z4107 u103 103)⟩,⟨Z778,Z2026,Z3703,Z778⟩,⟨(R u18 Z1093 18),(R (R Z2460 u47 47) u176 176),Z3955,(R u18 Z1093 18)⟩,⟨Z1404,Z2859,Z4034,Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1736 98),Z3222,(R Z4134 u112 112)⟩,⟨Z814,(R u98 Z2151 98),Z3898,Z814⟩,⟨Z1191,Z2613,(R (R Z3972 u79 79) u112 112),Z1191⟩,⟨(R Z1469 u157 157),Z2912,Z4051,(R Z1469 u157 157)⟩⟩,⟨⟨Z525,(R u98 Z1827 98),(R u63 Z3266 63),Z4151⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2231,Z3915,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1259,(R Z2696 u84 84),Z3991,Z1259⟩,⟨Z1504,Z2990,(R Z4068 u107 107),Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
