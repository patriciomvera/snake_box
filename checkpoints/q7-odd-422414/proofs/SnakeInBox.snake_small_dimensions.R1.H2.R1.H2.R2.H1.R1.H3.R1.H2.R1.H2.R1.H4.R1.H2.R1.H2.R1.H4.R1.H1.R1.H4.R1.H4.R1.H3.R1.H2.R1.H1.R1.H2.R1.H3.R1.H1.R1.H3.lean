import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1778678 : Store4 := (node (node (node (node (node (lf 155655) (lf 133605092909203) (lf 133057014022256) (lf 155655)) (node (lf 118208171532435) (lf 7315677259) (lf 118208171532435) (lf 118208171532435)) (node (lf 4058562945234340462606) (lf 16980345020) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 68723839311901) (lf 131951999451166) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403029131) (lf 1777753) (lf 10403029131) (lf 10403029131)) (node (lf 102815008792731) (lf 70926084153393) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607919) (lf 8657969217) (lf 132504104607919) (lf 132504104607919)) (node (lf 4228243487) (lf 102266795671606) (lf 4228243487) (lf 4228243487))) (node (node (lf 87420906365063) (lf 14698504347) (lf 87420906365063) (lf 87420906365063)) (node (lf 990895282651824268) (lf 68727597867061) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 101717107859607) (lf 117657408552976) (lf 101717107859607) (lf 101717107859607)) (node (lf 127007486173319) (lf 117660629778496) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 12013723795) (lf 1802456) (lf 12013723795) (lf 12013723795)) (node (lf 10847144912192706764806) (lf 2040024) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 105565532897432) (lf 100066027552796) (lf 105565532897432) (lf 105565532897432)) (node (lf 114363102445710) (lf 126458199326806) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 1204363) (lf 7852499029) (lf 138555109113976) (lf 1204363)) (node (lf 118209782210711) (lf 68727060930637) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688294) (lf 1056831) (lf 96768768688294) (lf 96768768688294)) (node (lf 138551351550138) (lf 100067235512366) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 11476885643) (lf 16711884953) (lf 11476885643) (lf 11476885643)) (node (lf 120407194820755) (lf 4722875450107657584688) (lf 120407194820755) (lf 120407194820755)) (node (lf 131954281685136) (lf 3195173) (lf 131954281685136) (lf 131954281685136)) (node (lf 4722659250934311682080) (lf 119858981978166) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 113811198697611) (lf 68725718605853) (lf 113811198697611) (lf 113811198697611)) (node (lf 10671571086) (lf 8121147447) (lf 10671571086) (lf 10671571086)) (node (lf 100617260679318) (lf 86871619387416) (lf 100617260679318) (lf 100617260679318)) (node (lf 126458200121478) (lf 131954281152576) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 14161436819) (lf 7718363235) (lf 14161436819) (lf 14161436819)) (node (lf 127005875298439) (lf 2072819) (lf 127005875298439) (lf 127005875298439)) (node (lf 279256166205636634) (lf 1277980) (lf 279256166205636634) (lf 279256166205636634)) (node (lf 44535523123217) (lf 138552827412566) (lf 44535523123217) (lf 44535523123217)))) (node (node (node (lf 11208351879) (lf 4353854988144777773078) (lf 11208351879) (lf 11208351879)) (node (lf 972878684850667668) (lf 7584210991) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1450033) (lf 909375) (lf 1450033) (lf 1450033)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311))) (node (node (lf 9664831626) (lf 423388948615282714) (lf 9664831626) (lf 9664831626)) (node (lf 8043618171440365453450) (lf 16174940336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816619585683) (lf 3178821) (lf 102816619585683) (lf 102816619585683)) (node (lf 12953551032) (lf 138550679928886) (lf 12953551032) (lf 12953551032))) (node (node (lf 113811198828687) (lf 138553297944732) (lf 113811198828687) (lf 113811198828687)) (node (lf 35736342749209) (lf 7986667575) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (node (lf 14631395466) (lf 117661569302606) (lf 14631395466) (lf 14631395466))) (node (node (lf 30238650343447) (lf 4353927054535982366758) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288670247) (lf 1990843) (lf 3288670247) (lf 3288670247)) (node (lf 12685107371) (lf 100066161770526) (lf 12685107371) (lf 12685107371)) (node (lf 16174948497) (lf 1966192) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 13356032135) (lf 118761685926086) (lf 13356032135) (lf 13356032135)) (node (lf 50031738724379) (lf 7449927759) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446957) (lf 8658067569) (lf 62126769446957) (lf 62126769446957)) (node (lf 4228341807) (lf 131953073193006) (lf 4228341807) (lf 4228341807))) (node (node (lf 25840603766799) (lf 121510733373595) (lf 25840603766799) (lf 25840603766799)) (node (lf 121508719730837) (lf 531487984525656114) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074931) (lf 86871082516496) (lf 4094074931) (lf 4094074931)) (node (lf 1630279) (lf 1523770) (lf 1630279) (lf 1630279))) (node (node (lf 936845489248256140) (lf 6376054863) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35736342700049) (lf 4722911483303528562776) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115288719513) (lf 133051108442136) (lf 106115288719513) (lf 106115288719513)) (node (lf 4058707078016750108686) (lf 136353267253326) (lf 4058707078016750108686) (lf 4058707078016750108686))) (node (node (lf 87421443301523) (lf 15503769766) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094042157) (lf 576529479565672508) (lf 4094042157) (lf 4094042157)) (node (lf 846779546229620890) (lf 117658348077086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 63228026216531) (lf 131956831289446) (lf 63228026216531) (lf 63228026216531))))) (node (node (node (node (lf 141838208024582) (lf 119861130453138) (lf 136355548954736) (lf 141838208024582)) (node (lf 118209782145171) (lf 60480388087850) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524510351) (lf 1056887) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115557187741) (lf 133051511095326) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10403045515) (lf 66526426882073) (lf 10403045515) (lf 10403045515)) (node (lf 120407194837147) (lf 4722875450107926216784) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607889) (lf 3162371) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121))) (node (node (lf 96217938927759) (lf 990912328639266970) (lf 96217938927759) (lf 96217938927759)) (node (lf 1302559) (lf 8121147507) (lf 1302559) (lf 1302559)) (node (lf 101167352135846) (lf 1179664) (lf 101167352135846) (lf 101167352135846)) (node (lf 127008023044231) (lf 119859653066816) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14161207443) (lf 1802448) (lf 14161207443) (lf 14161207443)) (node (lf 100617059360903) (lf 2039992) (lf 100617059360903) (lf 100617059360903)) (node (lf 136351858475160) (lf 102265050841116) (lf 136351858475160) (lf 136351858475160)) (node (lf 113813011087502) (lf 131955757547606) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 9799024774) (lf 1761367) (lf 9799024774) (lf 9799024774)) (node (lf 118209782145159) (lf 68727060930605) (lf 118209782145159) (lf 118209782145159)) (node (lf 96768768688270) (lf 974943) (lf 96768768688270) (lf 96768768688270)) (node (lf 1135012671898730652) (lf 102266258800686) (lf 1135012671898730652) (lf 1135012671898730652))) (node (node (lf 13624369291) (lf 136354006220952) (lf 13624369291) (lf 13624369291)) (node (lf 102815008776331) (lf 1974480) (lf 102815008776331) (lf 102815008776331)) (node (lf 1466419) (lf 3326245) (lf 1466419) (lf 1466419)) (node (lf 4722659250934043246624) (lf 1490998) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 96217938911367) (lf 16980353243) (lf 96217938911367) (lf 96217938911367)) (node (lf 10671538318) (lf 7986896999) (lf 10671538318) (lf 10671538318)) (node (lf 1515577) (lf 95667712540696) (lf 1515577) (lf 1515577)) (node (lf 6107553867) (lf 133053792796736) (lf 6107553867) (lf 6107553867))) (node (node (lf 10201768082) (lf 1892455) (lf 10201768082) (lf 10201768082)) (node (lf 100067236438150) (lf 2072795) (lf 100067236438150) (lf 100067236438150)) (node (lf 279256166205571098) (lf 126454307012636) (lf 279256166205571098) (lf 279256166205571098)) (node (lf 62127843434513) (lf 1785946) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 13355835527) (lf 4353854988144777674774) (lf 13355835527) (lf 13355835527)) (node (lf 972878684850667656) (lf 909415) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737416622097) (lf 778303) (lf 35737416622097) (lf 35737416622097)) (node (lf 4362592303) (lf 119858445107246) (lf 4362592303) (lf 4362592303))) (node (node (lf 1171471) (lf 423388948615217178) (lf 1171471) (lf 1171471)) (node (lf 8043618172539877081226) (lf 1990771) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 133602945163411) (lf 3342661) (lf 133602945163411) (lf 133602945163411)) (node (lf 12953551024) (lf 105565599039546) (lf 12953551024) (lf 12953551024))) (node (node (lf 7600842263877932630150) (lf 6376087639) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35736342749201) (lf 2039929) (lf 35736342749201) (lf 35736342749201)) (node (lf 66524816023605) (lf 1245208) (lf 66524816023605) (lf 66524816023605)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823))) (node (node (lf 47830836387863) (lf 1892550) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959808043) (lf 1794235) (lf 3959808043) (lf 3959808043)) (node (lf 12550824107) (lf 102265185058846) (lf 12550824107) (lf 12550824107)) (node (lf 131955422773392) (lf 1982578) (lf 131955422773392) (lf 131955422773392)))) (node (node (node (lf 9664798854) (lf 118761685926038) (lf 9664798854) (lf 9664798854)) (node (lf 50031738740763) (lf 7449927727) (lf 50031738740763) (lf 50031738740763)) (node (lf 62126769446953) (lf 8658067521) (lf 62126769446953) (lf 62126769446953)) (node (lf 4228341791) (lf 133052584837166) (lf 4228341791) (lf 4228341791))) (node (node (lf 43433863553039) (lf 14832853147) (lf 43433863553039) (lf 43433863553039)) (node (lf 990878240020267148) (lf 16309182643) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1499191) (lf 102264245534736) (lf 1499191) (lf 1499191)) (node (lf 56630687948871) (lf 131953878499386) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10134659219) (lf 6376054815) (lf 10134659219) (lf 10134659219)) (node (lf 160532187676712) (lf 4722911483303528562744) (lf 160532187676712) (lf 160532187676712)) (node (lf 136902151184567) (lf 136349643374616) (lf 136902151184567) (lf 136902151184567)) (node (lf 114912858267791) (lf 138552290541646) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 87421443301511) (lf 15503769766) (lf 87421443301511) (lf 87421443301511)) (node (lf 1433647) (lf 576529479565541436) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 119857371365406) (lf 1548349) (lf 1548349)) (node (lf 50033618214931) (lf 133056342933606) (lf 50033618214931) (lf 50033618214931))))) (node (node (node (node (lf 1138823) (lf 133055269986450) (lf 138554572243056) (lf 1138823)) (node (lf 100615985488007) (lf 60480387891242) (lf 100615985488007) (lf 100615985488007)) (node (lf 97318524477583) (lf 1056879) (lf 97318524477583) (lf 97318524477583)) (node (lf 139101174472891) (lf 136350046027806) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 11476787339) (lf 16711885015) (lf 11476787339) (lf 11476787339)) (node (lf 120407060603019) (lf 4722875450107926216752) (lf 120407060603019) (lf 120407060603019)) (node (lf 105564995960976) (lf 3350935) (lf 105564995960976) (lf 105564995960976)) (node (lf 4722659250934311747632) (lf 113261912113206) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 96217938911371) (lf 1810525) (lf 96217938911371) (lf 96217938911371)) (node (lf 17044242358287) (lf 8121147495) (lf 17044242358287) (lf 17044242358287)) (node (lf 101167352135830) (lf 133050571571216) (lf 101167352135830) (lf 101167352135830)) (node (lf 117661570228358) (lf 1572928) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 12013756563) (lf 1769680) (lf 12013756563) (lf 12013756563)) (node (lf 127005875364007) (lf 16711876792) (lf 127005875364007) (lf 127005875364007)) (node (lf 136352328261784) (lf 105563585773596) (lf 136352328261784) (lf 136352328261784)) (node (lf 1712209) (lf 133055269191766) (lf 1712209) (lf 1712209)))) (node (node (node (lf 9597689991) (lf 52232641470487) (lf 9597689991) (lf 9597689991)) (node (lf 7896026202252887867526) (lf 925807) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96768768655502) (lf 974911) (lf 96768768655502) (lf 96768768655502)) (node (lf 138551150198940) (lf 105564793733166) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 13624500363) (lf 1794139) (lf 13624500363) (lf 13624500363)) (node (lf 120407194820747) (lf 1974448) (lf 120407194820747) (lf 120407194820747)) (node (lf 63225878470707) (lf 3211559) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115557171377) (lf 133053121708086) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 113810124955783) (lf 14832853149) (lf 113810124955783) (lf 113810124955783)) (node (lf 87421510402190) (lf 7986896983) (lf 87421510402190) (lf 87421510402190)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410416439435) (lf 136352327729216) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 10470203538) (lf 4353927054535982596166) (lf 10470203538) (lf 10470203538)) (node (lf 126455515504774) (lf 2072763) (lf 126455515504774) (lf 126455515504774)) (node (lf 279255615845777434) (lf 133051376877596) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 16174948559) (lf 126458467762266) (lf 16174948559) (lf 16174948559)))) (node (node (node (lf 11208417415) (lf 4353854987594686316566) (lf 11208417415) (lf 11208417415)) (node (lf 972878684850651272) (lf 909391) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 62126769446959) (lf 576525630872207422) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362592287) (lf 1425454) (lf 4362592287) (lf 4362592287))) (node (node (lf 43431850270731) (lf 423388398255423514) (lf 43431850270731) (lf 43431850270731)) (node (lf 103914386186389) (lf 531488535422451794) (lf 103914386186389) (lf 103914386186389)) (node (lf 133053122240658) (lf 3187075) (lf 133053122240658) (lf 133053122240658)) (node (lf 12953518256) (lf 113262180548666) (lf 12953518256) (lf 12953518256))) (node (node (lf 97316511015049) (lf 6376087631) (lf 97316511015049) (lf 97316511015049)) (node (lf 35736342732825) (lf 66528440393785) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023593) (lf 126454038577176) (lf 66524816023593) (lf 66524816023593)) (node (lf 4058707078566841499718) (lf 1687630) (lf 4058707078566841499718) (lf 4058707078566841499718))) (node (node (lf 47832447000599) (lf 1892518) (lf 47832447000599) (lf 47832447000599)) (node (lf 102816082649227) (lf 138554707230906) (lf 102816082649227) (lf 102816082649227)) (node (lf 12550824091) (lf 105563719991326) (lf 12550824091) (lf 12550824091)) (node (lf 1728595) (lf 2031736) (lf 1728595) (lf 1728595)))) (node (node (node (lf 10201669766) (lf 118761685827734) (lf 10201669766) (lf 10201669766)) (node (lf 87421711769747) (lf 7449731119) (lf 87421711769747) (lf 87421711769747)) (node (lf 62126769446929) (lf 8658034801) (lf 62126769446929) (lf 62126769446929)) (node (lf 4228309039) (lf 136351119769646) (lf 4228309039) (lf 4228309039))) (node (node (lf 43433863667727) (lf 14698569931) (lf 43433863667727) (lf 43433863667727)) (node (lf 990895282651873428) (lf 16309174450) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4353710855362368126998) (lf 105562780467216) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 127008023109831) (lf 136351925076026) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 10403094675) (lf 6375989279) (lf 10403094675) (lf 10403094675)) (node (lf 1368103) (lf 4722911483303528431672) (lf 1368103) (lf 1368103)) (node (lf 136901614297241) (lf 138548666662936) (lf 136901614297241) (lf 136901614297241)) (node (lf 114363102478534) (lf 119861129461846) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 100615985504407) (lf 66528037642343) (lf 100615985504407) (lf 100615985504407)) (node (lf 4058562945784431853606) (lf 576529479028670524) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 35738222026781) (lf 1294366) (lf 35738222026781) (lf 35738222026781)) (node (lf 133605361377491) (lf 136354877866086) (lf 133605361377491) (lf 133605361377491))))) (node (node (node (node (lf 1204359) (lf 133055538421906) (lf 136355683172466) (lf 1204359)) (node (lf 118208171532423) (lf 8389533805) (lf 118208171532423) (lf 118208171532423)) (node (lf 792729753094504590) (lf 1056863) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 139101174472861) (lf 138549069316126) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 13624270987) (lf 14564384921) (lf 13624270987) (lf 13624270987)) (node (lf 102815008776339) (lf 4722875450107926020144) (lf 102815008776339) (lf 102815008776339)) (node (lf 131953275027600) (lf 3178789) (lf 131953275027600) (lf 131953275027600)) (node (lf 4722659250934311747616) (lf 117659958689846) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 113810124955787) (lf 68725718605901) (lf 113810124955787) (lf 113810124955787)) (node (lf 10671571094) (lf 8121147479) (lf 10671571094) (lf 10671571094)) (node (lf 101167352037526) (lf 136349106503696) (lf 101167352037526) (lf 101167352037526)) (node (lf 126457663250566) (lf 126456722931776) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 14161240211) (lf 14765719760) (lf 14161240211) (lf 14161240211)) (node (lf 127005338427527) (lf 16711876792) (lf 127005338427527) (lf 127005338427527)) (node (lf 1531963) (lf 113260167282716) (lf 1531963) (lf 1531963)) (node (lf 44535523155985) (lf 136353804124246) (lf 44535523155985) (lf 44535523155985)))) (node (node (node (lf 10134610055) (lf 4353854988144777773126) (lf 10134610055) (lf 10134610055)) (node (lf 828746454143238280) (lf 7584211047) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96218677297294) (lf 909407) (lf 96218677297294) (lf 96218677297294)) (node (lf 4362592315) (lf 113261375242286) (lf 4362592315) (lf 4362592315))) (node (node (lf 86321394720907) (lf 423388948615282762) (lf 86321394720907) (lf 86321394720907)) (node (lf 120409073901723) (lf 16174940336) (lf 120409073901723) (lf 120409073901723)) (node (lf 11289920813158069854226) (lf 3162419) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 106115490054320) (lf 136351656640566) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 113811198697607) (lf 16980353181) (lf 113811198697607) (lf 113811198697607)) (node (lf 35736342749213) (lf 7986798679) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023607) (lf 113259898847256) (lf 66524816023607) (lf 66524816023607)) (node (lf 13826089098) (lf 138551351017536) (lf 13826089098) (lf 13826089098))) (node (node (lf 1237015) (lf 4353927054535982596134) (lf 1237015) (lf 1237015)) (node (lf 126456052375686) (lf 1990875) (lf 126456052375686) (lf 126456052375686)) (node (lf 12685107379) (lf 95668115193886) (lf 12685107379) (lf 12685107379)) (node (lf 14027448465) (lf 1884262) (lf 14027448465) (lf 14027448465)))) (node (node (node (lf 13355901063) (lf 119311441748119) (lf 13355901063) (lf 13355901063)) (node (lf 1269787) (lf 909359) (lf 1269787) (lf 1269787)) (node (lf 62125695688721) (lf 8658067577) (lf 62125695688721) (lf 62125695688721)) (node (lf 4228341815) (lf 126455514972206) (lf 4228341815) (lf 4228341815))) (node (node (lf 43431850270727) (lf 14832853195) (lf 43431850270727) (lf 43431850270727)) (node (lf 121508719730843) (lf 531488535422320690) (lf 121508719730843) (lf 121508719730843)) (node (lf 133053390676114) (lf 3219847) (lf 133053390676114) (lf 133053390676114)) (node (lf 178126521466952) (lf 119859250413626) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 936828446616682632) (lf 6376087583) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35736342732817) (lf 66528306077753) (lf 35736342732817) (lf 35736342732817)) (node (lf 66524816023577) (lf 131951596797976) (lf 66524816023577) (lf 66524816023577)) (node (lf 4058707078566841466894) (lf 133054732320846) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 47832447049751) (lf 15503769766) (lf 47832447049751) (lf 47832447049751)) (node (lf 12483649674) (lf 576529479565672540) (lf 12483649674) (lf 12483649674)) (node (lf 12550758555) (lf 113260301500446) (lf 12550758555) (lf 12550758555)) (node (lf 50033618231379) (lf 2064508) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 9597722763) (lf 118211594469526) (lf 9597722763) (lf 9597722763)) (node (lf 87421711769739) (lf 1974385) (lf 87421711769739) (lf 87421711769739)) (node (lf 106114751783057) (lf 8658034753) (lf 106114751783057) (lf 106114751783057)) (node (lf 4228309023) (lf 138550143057966) (lf 4228309023) (lf 4228309023))) (node (node (lf 87420906365067) (lf 14698569883) (lf 87420906365067) (lf 87420906365067)) (node (lf 990895282651873420) (lf 68727597867123) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4353710855362368028694) (lf 113259361976336) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 118211393151111) (lf 113262583201856) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 10403111059) (lf 14832836817) (lf 10403111059) (lf 10403111059)) (node (lf 56628540203047) (lf 4722911483302723125304) (lf 56628540203047) (lf 56628540203047)) (node (lf 136902151184537) (lf 95667980976156) (lf 136902151184537) (lf 136902151184537)) (node (lf 114363102478478) (lf 1753174) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 100615985488019) (lf 66528037642313) (lf 100615985488019) (lf 100615985488019)) (node (lf 4058562945784431853582) (lf 16980353213) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 68723839311931) (lf 126454441230366) (lf 68723839311931) (lf 68723839311931)) (node (lf 120410953375891) (lf 138553901154406) (lf 120410953375891) (lf 120410953375891))))))
set_option maxRecDepth 65536 in
private def p1778678 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a136c2c504d9 0xe62205c3f90522 0x102e205828f0536 0xb6208ec11d0355) (w 0xe22206c27d058a 0x3f2207c1930322 0x6641c6441181be 0x63c0c883a08827)) (q (w 0xb1416383e0882b 0xa3414983f8882f 0xff416783e687f3 0x3cc07f4417882e) (w 0x64c0c7838a8833 0xc9c19a832e8837 0x332097c0db025e 0x9f413843278112))) (q (q (w 0xcbe13e82de84e3 0xaaa20ec17f034d 0x39413a441f83da 0x108e02880c88843) (w 0xe92212c0450015 0xe22213c38900a2 0x63c0d44429884a 0xb9e11482e68857)) (q (w 0xdea216c3f502be 0x6340d8442f84a6 0x6dc19283328863 0x6f40ee44338656) (w 0x95412c83dc886b 0xddc12d83d0886f 0x97412c83788873 0x94c1f544398872)))) (q (q (q (w 0x2a21ec3df0877 0x1106054843f815a 0xdd60c7819b06e9 0x23e0ac807d011d) (w 0xcaa221c2ed07ed 0x322192c0db064a 0x1e4063432b808a 0x2a223c0a7088b)) (q (w 0x29c0054449808e 0x114066444b8156 0xe32227c0ab089b 0xe8c0288451833a) (w 0x6442134453877e 0x332213c4530326 0x2a4063445380a2 0xc6c18b83cc88ab))) (q (q (w 0x11660de81e088af 0x1b222dc1ed07a9 0x96c1ef40b98172 0x16c05c445d86fa) (w 0xdbc0cd838a8173 0x6840cc837286df 0x2d4036436f86de 0x1f404780c700ba)) (q (w 0xde2036c1590362 0x95c1ee408f885e 0x9e2047c08f04b6 0x39408740b581ca) (w 0xfec0fc83ec84f3 0xf0c0fc83ca86e7 0xf621eec2f305e2 0x42a1ecc38504ba))))) (q (q (q (q (w 0xf92024c04901ea 0xe6207ac2cf0596 0xb721f6c28d052e 0x6040d3442f857e) (w 0x118611182dc88bf 0xbda141c2870505 0x3cc0804463850e 0xc8a232c313061e)) (q (w 0x83409e4323866a 0xbea106c313056e 0xa1c17e42b7857e 0x119e0e481e2866b) (w 0xc1c20e4469839a 0x53c1ad441d8626 0x3cc1ce414d829a 0x54416e43bd877a))) (q (q (w 0x11b602680ca88d7 0x6aa106c2bf0419 0x5f40d341ab829e 0x1192237c313060e) (w 0x1d409e446581be 0x11c6026800a827b 0x47618983070239 0x87a239c22305bd)) (q (w 0xa1c1534475838e 0xb6e13e82da854f 0x11de00a8019043d 0x87a23cc05103bd) (w 0xafc15a447b837e 0x11fe03280c688fb 0x76c06544818292 0x120e06f826e83b7)))) (q (q (q (w 0xaa2242c27d0549 0xa1c15144878222 0x122602881e28547 0x194245c0ed0291) (w 0xfaa246c07f018e 0x15a247c3d504aa 0xc8c198401d803a 0x120a001c1b70006)) (q (w 0x15e187830b04fa 0xf42191c03f0191 0xcc621b83d304a6 0x3241e8c05f0195) (w 0xf7c12c83d4886f 0x10ce21980da8907 0xc52248c0470195 0xc6c22f44938586))) (q (q (w 0x125618f81a688bf 0xa24bc09b0465 0x87a001c1fb03ee 0x28c06441f7837a) (w 0x1266037821283f7 0x6da24dc0770425 0x9f413641b78666 0x5460a882de84db)) (q (w 0x772199c1bb03a9 0x6d224ec1df0026 0x5fc17e449f8296 0x12860f6849c85fb) (w 0x7760ee849d0391 0x50c0a2801501d9 0x9d400c81c4893b 0x70413d44a384e6)))))) (q (q (q (q (q (w 0x5b604d816c894b 0x9f4162831d05b1 0x11be06a846e894f 0x832238c04708e1) (w 0xb4424d420d858e 0xcdc19480da8937 0xca612b849681b7 0xcca12dc25b0935)) (q (w 0x8ba199c2930396 0x5fc21543378396 0x8d60e582348857 0x74224bc2950629) (w 0x7b41314027804e 0x12a603182028937 0x31c05d805b00d5 0x12b60e1821e8957))) (q (q (w 0xbda257c0810015 0xa0611782b50502 0x2a118c0990461 0x11c2258c08500fe) (w 0x12ce06380c900fe 0x10ba25ac0110015 0x10406544b78586 0x12ee15f84a68973)) (q (w 0xbe225ec1570239 0x21406544bf850e 0xa540e581d48983 0xa2c144843283ab) (w 0xb5c24381b48513 0x49c0da428b8296 0xb6414582de8867 0x2fc02e806a8517)))) (q (q (q (w 0x56421942d98182 0x130e009821e890f 0x6ca262c1f5045d 0x18c10344c7830e) (w 0x6ca10cc21d0432 0x22c25644c98246 0x118e15f8462895b 0x9ca265c1c30439)) (q (w 0x2e404a44cd8372 0x6ba049c1b10126 0x64075409582b6 0x52205cc27504e6) (w 0x21407480eb826e 0x132e04584ca835f 0x83a267c1bd04e5 0x46c192420f83f2))) (q (q (w 0x9c0f041198232 0x322013c1bd086a 0x129208dc1e30056 0x17c0fb41bd81d2) (w 0x7e4108405f80ce 0xc9603f80c683c3 0x8ba21ac2cd041d 0xc2415b44d183f2)) (q (w 0x1356113821c89a7 0x2a26bc157075d 0xa3415344d98052 0x136e077810e854f) (w 0x32226ec0f7021d 0xb340f044df8142 0x138601880ba83c3 0x2a119c1cb0465))))) (q (q (q (q (w 0x3bc26e44e380c2 0x122226dc4db0052 0x20422a44e583a2 0x7fe0ff847488ab) (w 0x46a273c0e5028d 0x21c257411b808e 0x47606c811c895f 0x31a260c04d0981)) (q (w 0x2b406440818102 0x13ae07680ea89d3 0xfd219dc1170675 0x133c1f744ed85c6) (w 0x9be134826e89df 0x71e10f8013038d 0x13ae275801101d5 0x13c6008801304f5))) (q (q (w 0x23600280090119 0x832279c4b10199 0x214271420d825a 0x51227ac1470286) (w 0x23a23fc07f08fe 0xc1c21744f78962 0x27c06444f98616 0x23413c81c889f7)) (q (w 0x32c002811b0052 0x5dc087408d8192 0xec01e83388237 0xddc01c833e82ef) (w 0x6ec0eb403982ee 0x103c22883a282ef 0xcfe05080c68673 0x31c064807b0849)))) (q (q (q (w 0x114602580ca884b 0x2a422244fd80f6 0x42401184b4888b 0x6741ca44b58216) (w 0x65c1d544ff8756 0x1092281c1590a03 0x13f42254425888e 0xeac0cf837d084a)) (q (w 0x109628183b902b2 0x4d60bc82f10269 0x5e60ac842509fd 0x109618481eb054d) (w 0x6561be81950789 0x12c005444782f2 0x5e60bc83c48a07 0x3b2281c0450a05))) (q (q (w 0x32c236850580a2 0x141600885048a0f 0xe3422581990765 0xeca1c6c0e501d2) (w 0xe8c07381970896 0x31a1c6c38d0672 0x104c1d9450980fa 0x142e12484d28827)) (q (w 0x9ea286c0c7088d 0x10a406441c5838a 0x143403e807b00f2 0x5e40c88193088e) (w 0x112c27e840e80f3 0x1e4223818f0742 0x71a03dc1790322 0x29c1dc427b895a))))))) (q (q (q (q (q (q (w 0xe5403e8450881f 0xee4055800b0326 0x1e40bc818f081e 0x2c203cc44700f6) (w 0x224065407b83fa 0x10a6112816482f3 0xe520fbc1f70a09 0x3941dc84478332)) (q (w 0x5240bc81f7038e 0x224005806700ca 0x7dc01180ca83ef 0x106c20941f78112) (w 0x75e0f581d68827 0x7de04481f7018d 0x9ea0b2c07902c9 0x3ac23680cb0576))) (q (q (w 0x2240fb80070292 0x12b600880ca8837 0x7de0fb80890836 0x10541d981970745) (w 0xe8e28083b8832f 0x21c22543b383ee 0xecc20dc0cb0192 0x20605380808a0b)) (q (w 0xecc04085030a09 0x143607181488a0b 0x106e04085030835 0x40e08181710365) (w 0xbcc10384290435 0x22403c808105e2 0x5c61d985050672 0x10601f80410015)))) (q (q (q (w 0x81a19cc15b09fd 0x32c009821f05e2 0x87e1798081010e 0xce60b885050671) (w 0xe4e1c9819d0751 0xe6a214c2ed0765 0xd7c1cf839d0a16 0x87e10f83b28a1f)) (q (w 0xeb2288c25104c1 0xd841d783b10a16 0x5ec0c1850f033a 0xbc419c842902e2) (w 0x31c04482f30726 0x20410f800b0156 0x9409a85050766 0x2ac06380c90112))) (q (q (w 0xecc040821f0016 0xc4418482a8826b 0xeac0cf837c82e3 0xaa605380c8843f) (w 0x13fc19cc5030191 0xd840c883648727 0x32c00a811a86c3 0x13fc281800b09fe)) (q (w 0x3ba1b2c3930156 0xf0a077c0070946 0xf521c9c3a90322 0xea61a183f1084a) (w 0xebe1e781910761 0xcda154c2a906c9 0x6441e083c307ba 0x109c04083130756))))) (q (q (q (q (w 0xec61b282f30552 0x16c1d8824509c1 0xd940538009018e 0x16e27f82a90086) (w 0x6441e083dd045d 0xe4c0e582490756 0xd8417683af05e6 0xd94040831300b6)) (q (w 0x42202dc2a9084e 0xea41fb40ef81de 0x20407781110242 0x13fc15480510086) (w 0x40c1b282ed00b6 0x87c27f82a900b6 0x3c00a810c80b7 0x3be18c82a2802b))) (q (q (w 0x242081c319097d 0x504083409180f2 0x47c0f94107836a 0x41e01481070242) (w 0x2c2151c08d0015 0xa8c08380b70476 0x32c064807f010a 0x2de110826104ca)) (q (w 0x2c192809d0319 0x2dc025804505fe 0x32a05bc22104c2 0x14404681078962) (w 0x6cc090811f03e6 0x14040b381f7016e 0x66c1be822104ca 0x2de03f8480811b)))) (q (q (q (w 0x2360c7808d0789 0x90a0fbc489077d 0x9408441cd839a 0x50c0308136804b) (w 0x2341ca4061828e 0x47c00d408d8332 0x140a049c1b50126 0x32c04880c700ba)) (q (w 0x98202ec19700fa 0x1e427e805d0126 0x6640b38221072a 0x66c1be405d811a) (w 0x94086405d80ba 0x7b40f88038804b 0x1840b7814280f3 0x2462258326811b))) (q (q (w 0x6c2049c0510195 0xc4c11a410982be 0x5be14b831482bf 0x12a211ac2970831) (w 0xc6c2154217842e 0xa8e18c82a68487 0xcd2153c317056d 0x94c0f042a98632)) (q (w 0xade12a833283c3 0x6ba199c317096d 0x3c13d41af800e 0xcd618b849284f7) (w 0x8ba17dc31b05f5 0xa34077422f84a6 0xa2e18e828a86c3 0x118a1b2c2530869)))))) (q (q (q (q (q (w 0x95424b4393863a 0x83e129820e8753 0x742129c25309a1 0x130a11cc02b0472) (w 0x60417d43af801e 0x9b6147826c85f7 0xa9a145c27d0515 0x3dc08543b18492)) (q (w 0xc4c186821281ef 0x2c03484748767 0x3b2034c135028a 0x2360468137000e) (w 0x51a076c15b0369 0x50c2718137801e 0x50e0868025028e 0xdd41e7c15b05c5))) (q (q (w 0x5dc1e043dd8a02 0x106609a83c702ef 0x1096065814105c5 0x2741924427821a) (w 0x62c21385030853 0x14040b3841305d2 0x62e28080ed07ba 0x1096280842507b9)) (q (w 0xefc19e81bb03ad 0x109401980510086 0xc4c18880e5078e 0xb8c09a83c10792) (w 0x62c04a81670826 0x63c28082ad07ba 0x1fc099814883af 0xf740eb810d0a06)))) (q (q (q (w 0x62c04a81670826 0x39420c40958a02 0xc4c1888149028a 0x1404281807f0066) (w 0xefc021833d03d6 0x59c209837500a2 0xc94280418b831e 0xab41e4818b00ca)) (q (w 0x63c0b384130a06 0x7e40af418b86ea 0x33404b84410786 0x104c28080e306ea) (w 0x6ec24c818f02ce 0xf2c02e8313061a 0x43407283c7012a 0x59c20985010316))) (q (q (w 0xa40344095831e 0x2541e08089064e 0x42c1ba818f03a6 0x62c08680e301ca) (w 0x2560b384130a02 0xdd20afc1c909c9 0xb423341c98196 0x72403f80890016)) (q (w 0xdd40c78095077e 0x43407180e50216 0x59c20985010316 0x136204ac50101da) (w 0x140c086810b01c6 0xcbc1e3406580ca 0x5240a2838d0296 0xf3402e830d0612))))) (q (q (q (q (w 0x25415683c900ca 0x14041ba81670826 0xa425a4065831e 0x194042807f0016) (w 0x59c20983750a02 0x6e40dd81f680cb 0x39401683c70766 0x140c005810d0216)) (q (w 0x214044807f0782 0xdd4280805d00de 0xb60c781670826 0x3b61ba8065019a) (w 0xb42808165028d 0x1a40bb410b812a 0x14041898311078e 0x104c22983bf03d6))) (q (q (w 0x1a61ba818f02ce 0xcf403480e50215 0xcc021804b008a 0x104c032802d01da) (w 0x63c0b383750792 0xdfa016c2ad0a02 0x1961c08385065e 0x66c18683090096)) (q (w 0x2c04a82ad00ba 0x18c15e40698296 0x50c03481330292 0x140413a8025021a) (w 0xc34184806480c7 0x254156805d0336 0xc2419740658296 0x2a02ec05d061a)))) (q (q (q (w 0x1404032804b016e 0x184086802504ea 0x96280816700c6 0xe0404a805d0709) (w 0x94072837f055a 0xb424f819b0a02 0xffc13e840880bb 0x18e0da802c80c3)) (q (w 0x31c06580230015 0x98c17f825080cb 0x2a428381b303e6 0x39403280c7013a) (w 0x10c156802d01c6 0x9403181410196 0x6641ca805d0a02 0xb608882a2804b))) (q (q (w 0x5c202ec0990465 0x2a031c0250222 0x2da032c4f501c6 0x14040838503020a) (w 0xcf2034c447004a 0x11e41df81eb003a 0x32c015802100fa 0x11400281e50192)) (q (w 0x762238501031e 0x11e41ea81eb0685 0x1140f280c90056 0x111c034801d023e) (w 0x10c065401d804a 0x66c00e837c8087 0xfec13e8406803b 0x7600e806280d3)))))))) (q (q (q (q (q (q (q (w 0xf12031c15b07e9 0x13b42808063031e 0x25602280ca80c7 0x7413e842107dd) (w 0x7622380630a02 0x63c1e2812107e1 0x7600e8447004a 0x83a012c1350289)) (q (w 0x72c14240638376 0x41609082ac81db 0x4141be81a10729 0x42e0d0837c820f) (w 0xfd41f982bf07ed 0x47e0ad82f1021b 0xc241f882db07dd 0x52c08383f5061a))) (q (q (w 0xe54210811f02b6 0x50e13482b8823f 0x51620282bf0801 0xaa20b2c1810551) (w 0x4409b416782f6 0xc6415f82f8826f 0x2242734171850e 0x5ae00e816a82ef)) (q (w 0xe820c5c01d0469 0xab20c7c01d033a 0x97c1554199835a 0x6860e583288337) (w 0x72603b807106a1 0x30405e80210061 0x1400880f6817b 0x95412b83768183)))) (q (q (q (w 0xd3403983a681ef 0x3cc07641c98392 0x1741b440ed852e 0x93c22d848f07d6) (w 0xbac17683b903da 0x66418082ab048a 0x66601d834280bb 0x3cc0f683d501fe)) (q (w 0xa5c09183b90556 0xab40888121072a 0xbb41ca818f05da 0x6c20ebc2ad0242) (w 0x484174849d011a 0x176176805d055a 0x3741dc80f301f9 0x444090839504ea))) (q (q (w 0xa5c02e82ed055a 0x1761568121072a 0x174046c01d0771 0x4fa02ec1d705da) (w 0x740b4407780ee 0x75e00780c682d3 0xbe2073c0e70949 0xb5c17c41eb85aa)) (q (w 0x27c19141f7854a 0x8d600e8314841f 0xaba128c28d0505 0x4b40b4428383e2) (w 0x3b614380ec825b 0xcc20b4c01d02dd 0x28c04e800b009a 0x5be06380cb0046))))) (q (q (q (q (w 0xde2142c1f104c5 0x9a412842a58392 0xabe00e849284a3 0xab215cc2c307c9) (w 0x55c20e42d58222 0xb6e0ae82e685af 0xb9e16382cd080d 0xf54251829907dd)) (q (w 0x53426b834c85f3 0x72403a8348829b 0x1c059420b8416 0xae41f340b3800a) (w 0x53c1fa42b985ce 0xb341fd42e78756 0x50a07ac0f507c2 0x3cc0b64143859a))) (q (q (w 0x5a60b483b882db 0xf7a17fc33b0775 0xcd41f94313858e 0xcbe08583148653) (w 0xca61fb832907e9 0xcee16182c507f5 0x100a165c2cb080d 0x101c1fe83bd04a2)) (q (w 0xb2c1fe42518812 0x50413a42cb8676 0xcf615c832e8677 0xd361f9849307e9) (w 0xfba1a8c2870909 0x8d41dc4375858a 0x4de09b800a86ef 0x13d201fc03f09d1)))) (q (q (q (w 0x12e21bcc00b01d2 0x1040bc437f810a 0x5e615d81488083 0x8c029805f0015) (w 0x17e003848c80a7 0xcd2054c0a90649 0x14c0654381803a 0x32a1c2c089018e)) (q (w 0x224012438d89d6 0x82e09d820a804b 0x1da0eac25503a9 0xb1c230407785a2) (w 0xe8618e8484858f 0x3fa08fc10b023d 0x64c0d240ff853a 0x6ae0c881aa874f))) (q (q (w 0xe8203bc19f00ed 0x954119419f851e 0x5b600e816c8467 0xb1a0d5c31f0355) (w 0xd5c20183e3028a 0x95607d8432828b 0x60c1abc1270365 0xece10383ae8743)) (q (w 0x131a189c31307e9 0x11fc09b43bb8222 0x22406380cb0046 0x67e143819e826f) (w 0x514217822306aa 0x3ec1ab43558572 0x924269833486af 0x5ec1b483f507d6)))))) (q (q (q (q (q (w 0xe8420582f306ae 0x184239433581f6 0x10241ae840500c3 0x88c03482de86af) (w 0xd64034c4070802 0x9540a58357066a 0x45c0cf42238572 0xf9c1a083e107c6)) (q (w 0x992111c22307d2 0x5040ed422b8456 0x8ac0f9827504e6 0x3ec24382230866) (w 0xf840cf83e28283 0xd5412841db87d2 0xe0417f422381f6 0xb7c11181da85bf))) (q (q (w 0x121c20582550296 0x76e0a080fb04a2 0x76c1f4806106b9 0x52c0a282b904a2) (w 0x3ec243814104aa 0xd6403483e480c3 0xae412a814b00c2 0x31a030c0fb090e)) (q (w 0x10cc0d7843f0676 0x18417a80a901f6 0xec41f540618282 0xda41f983f707ea) (w 0x1a60d8817b0306 0x4341fa82c707bd 0xbcc034814b06a6 0x32c02a81b480d3)))) (q (q (q (w 0x15603e815900da 0x5061db824906c5 0x51601f80a90015 0x15403482b906ed) (w 0xa441f8406180c2 0x5161bf814482b3 0x6a030c15900c1 0x1b4065800d00aa)) (q (w 0x6e034800d80fa 0xa741ea81ed0455 0xfd41dc801d0926 0xfcc030801b001a) (w 0x361e78297067a 0x7e417682310771 0x92c12783eb06d2 0x6e1f98301048a))) (q (q (w 0xf7c00d818502d1 0x361e7800d0572 0x34178831302d1 0x6e08f8314801b) (w 0x4341fb84bf07e1 0x341ca405582f6 0x4440cf83ee80c3 0xfd421083f100d3)) (q (w 0x6ca030c3f700c2 0x186030805580aa 0x184036c1050729 0xbc40464061801a) (w 0x18620b831500c2 0xd82034c0690369 0x1a41fa407d83ca 0x182034c3f707e2))))) (q (q (q (q (w 0x341ca842107f2 0x184006806c80c3 0xe7c1a8839680c3 0xcba0acc399073a) (w 0x1841f682cb026e 0x17c020812682d3 0x1841f682cb0036 0xfb4088815902d2)) (q (w 0x17e09a810a8037 0x81a00dc01b00a9 0x31c04081c7015e 0x15603080890196) (w 0x24200dc2f10035 0x51c03280e3008a 0x22401281350262 0x32c0288054804b))) (q (q (w 0x6e00d80610112 0xc5400d811f00d1 0x23417882cb07f2 0x6e1ba83f9062a) (w 0xfd202ac2c50469 0x124c1f9401b8036 0x1841f681370216 0x81c13d4065872a)) (q (w 0x32c02080af00a6 0x14e0448081018e 0xe5402f83ed0651 0x62a032c06100ca) (w 0x1a61ea83b9007a 0x8c003807b075d 0x80409982bc80f7 0x8c03d800b0103)))) (q (q (q (w 0x1ee04480c70196 0x14c1ca810b0651 0x18417883ed099e 0x70c13b40538036) (w 0x27c005809181d2 0x3a60448429018e 0xfdc1ea80ed07d5 0x133c17783b907e2)) (q (w 0x184029839500ca 0x108400d40538036 0x6bc1c2401b80a6 0x6e00d83f480a7) (w 0xca2032c0e900f5 0xca202fc13700be 0x1b414b805f020e 0xe202fc01b00c2))) (q (q (w 0xe6019807908b2 0xe601c81230505 0xfba03cc4ef07a9 0x1561dc83f500aa) (w 0xbc403dc395052e 0x407040e980be 0x3c406d812f065a 0x5ac08080f90272)) (q (w 0xa5c079818b02da 0xdf41f580390136 0xe5403281070772 0x3a413582f105de) (w 0x18409d805f0566 0x600d81050036 0xfe402a801b85da 0x41400d807a8073))))))) (q (q (q (q (q (q (w 0xabc1f9401b8072 0x31c020840f07ea 0xe54006808900a6 0xdbc1a6400d8036) (w 0x417683ed001a 0x6c210800105d2 0x4da000c00100ba 0x6e4136400d826a)) (q (w 0xe610384748037 0x1062268453039d 0x8e015802308cd 0xbcc075800f09b9) (w 0x3e003800505de 0x132a029c08508a1 0x7440f14055844a 0xcc402681c100bb))) (q (q (w 0x17e02a8005011e 0xd9c1da846f069d 0x5741e283df04b2 0xde4051814b02b6) (w 0x17c17981bd0872 0x156003800500aa 0x78a007c0e3001d 0x1c07580190482)) (q (w 0x11741778085009a 0x17e003838c809b 0x13421c808500aa 0x136179800f05de) (w 0x22c112823f0435 0x6402e404d809a 0x11b202ac1750292 0x14047833109ee)))) (q (q (q (w 0x2ca032c04d00c3 0x5d40a4407b8196 0x87400c801300f6 0x134032808b044a) (w 0x6404280c68033 0x894170401988ba 0xf4a00cc019009b 0x19607b837b04ba)) (q (w 0x1c17784ad01d5 0x2bc063407b810a 0x1ee22e808500f6 0xfbc1f8810d094d) (w 0xbbc00c822107ea 0x1ec04581bf043a 0xdf412e83d48033 0x6617580190137))) (q (q (w 0x12c07580af064d 0x2ce045800701c6 0x13ac23b823f064d 0x2cc045800701d6) (w 0xbbc00c82f300f6 0x11ec11e84a08033 0xd3a059c07b0116 0x26a06dc34904ba)) (q (w 0x17a00cc0190166 0x3c00c82ef0116 0x1ec04882f300f6 0xfaa00cc061001f) (w 0x3c02fc37d04ae 0x440bc83ae80c3 0x18400c808b0196 0x6404580ca8023))))) (q (q (q (q (w 0x1c1d9406180c2 0x64007801100c2 0xe1c12e83da800f 0x11c01180c8801f) (w 0x23c00384f70023 0x123405840198662 0x31c0b7804700a2 0xcc400c82f10196)) (q (w 0x17a00cc007011e 0x18617780190112 0x2a03dc2ef00bd 0x1c03d80810922) (w 0x1ee177801900c2 0x2c15d80950915 0x1ec03284750402 0x1c177801900c2))) (q (q (w 0xfdc1c983f48033 0xbda030c3f107e6 0xfdc1438307021a 0xe0c12e83d680cb) (w 0x20617583f680f7 0x88404084bb07e5 0xc1c086840c8103 0xfc404083f48117)) (q (w 0x206130801907de 0x23e175824500c1 0x1172040c0190102 0x24602f8081009a) (w 0x11c23440958152 0x24400380950016 0x25622080c6808f 0x24400380470112)))) (q (q (q (w 0x11e040804d0906 0x4604880070021 0x1c06580510919 0x12c4040c0070016) (w 0x202008c0910022 0x124404880110112 0x4604880110112 0x11d401c80670649)) (q (w 0x11c00883310112 0x107c00380190122 0x660ab83328023 0xe604480070129) (w 0x7fa023c0110905 0x4404d40818106 0x11417984ea8107 0x2040fe83270016))) (q (q (w 0x20c04484750882 0x123c0088047000e 0x26c26780118022 0x123c01c804788ba) (w 0xe6008826b09de 0x2b40e640818906 0x1c041c00b040a 0x11c05480810072)) (q (w 0x8ec22480c88123 0x11c00380910152 0xbbc01c843d0102 0x20427783de800f) (w 0x44003843b04d6 0xdc412e83a4800f 0x11ac06d4011800e 0x89411383d9057e)))))) (q (q (q (q (q (w 0xc2c18382610442 0x3c03d80110872 0x22c1f8400f85d6 0x22c1fa401187de) (w 0x89426783ef07e2 0x98c22e81ed0442 0x17c13082eb001e 0xe610582a4801f)) (q (w 0x3e02f82ef001d 0x3a023c22507e9 0x1ee1558225011e 0x1961f882e100c9) (w 0x1ec12582450556 0x19203dc2ef001e 0x7b412f824b048a 0xfbc13e80ee80cb))) (q (q (w 0xc3c1f883f707ea 0x3c032809a8103 0x3e22e82ef00f6 0x884113815106a5) (w 0x3e007805e80cb 0x17e00780870971 0x91417782ab00c1 0x98c24780618496)) (q (w 0x22e22a800a80f7 0xfc413e806504c9 0xeac013841f07de 0x1c185830707ea) (w 0x8e40ef402780f6 0x98a032c00f0192 0x10f4013806180c2 0x584171402780c2)))) (q (q (q (w 0x994112843c80c3 0x894241407b804e 0x772047c02704ca 0x19411b80510172) (w 0x894131800f000e 0x1ec047802704ca 0x1961138260804f 0x7b40f284cf0101)) (q (w 0x6a03dc48f004e 0xba41f9821904d2 0x1ec1fa84ef07e2 0x123c01381ed04be) (w 0xd4c06c84bc8037 0x98402383f10686 0x123c01381ef03da 0xfc203dc01b00ca))) (q (q (w 0x88402384ef0516 0x6c03d83c504c2 0x7b40f2830b061e 0x13421e8027091e) (w 0xbec1b4401b887a 0xee203dc245049a 0xd4c06c82d705e6 0x4341a1807b00ca)) (q (w 0xfd41f882ef03e2 0x1961fb801b004e 0xbcc1f784650771 0xec00383ab0172) (w 0xd0c1568121072a 0xf541f8802703e2 0xee00d8065078a 0x1961a2811d06b1))))) (q (q (q (q (w 0x13e41a3811d06b5 0x1960328007029a 0xb740a5802d0369 0x9c0f2830b060e) (w 0xfc02f808a805b 0xec14f81f3001e 0x6c175801b004e 0x2bc04384da8077)) (q (w 0xe5402880c90196 0x133c1f7826900ae 0xeac1f882ef07e6 0x1c01d81ed07ea) (w 0x13400d8027001e 0x83201fc4830077 0xfcc1dc84310296 0x5941e282ef05e6))) (q (q (w 0xfd41d583f706d2 0x91401d800707be 0x7b41f8824d0496 0x15e013801b007e) (w 0x17e01381ed07e1 0x7bc032407b807e 0x53c03d8027007e 0x2e409480c080cb)) (q (w 0x1c008808304ea 0xfc0f781ed0076 0x88417782f3004e 0x3c222805704c2) (w 0xbbc0d180650036 0x15c13082210036 0xf14086802c8023 0x6c177807b0022)))) (q (q (q (w 0xeac02b82610442 0xbac1fb83f5000e 0x1c03040118036 0x42003c1a30022) (w 0x1440fd402d85c2 0x45c0d98395031a 0xd0c1fb82a30222 0xf1401f81ef00be)) (q (w 0x9c0f2800f000e 0xbac00d82f30036 0x8a401640078036 0x2a003c0070022) (w 0x4c005400f810e 0x274007821d0196 0x1c18a400f8a22 0x3c04f85108023))) (q (q (w 0xba4288400f85d2 0x3c25780c68037 0xb607980fe804f 0xab41ea83b90222) (w 0x2241ca818f03e6 0x994063832b0066 0x9c191801b09f6 0x100a007c2f1001e)) (q (w 0x1c00083170632 0xf540d0837c8037 0x3e007824507d6 0x9e1d5807106a5) (w 0x3e178800f0771 0x3a01dc007066d 0xa1c17e403f8336 0x91422b83f1078a))))))))) (q (q (q (q (q (q (q (w 0x3c17483f7044a 0xaa41f84057807e 0x58c0b381b080bf 0x89c1f883f70036) (w 0xba401f8245044a 0xbc41dc8057001e 0x6e0038234801f 0xfd201fc4c50435)) (q (w 0x1c01f405786ea 0x1961138264807f 0x84a038c2c907e9 0x1c10a407b800e) (w 0x20e00382108103 0x124a043c00703b1 0x1c24b408b800e 0x2460038280811f))) (q (q (w 0xa000c0070001 0x21c0f38035006e 0xe0dd81cb056e 0x20a003c1cb010d) (w 0xe41b840358606 0xeaa01bc0830392 0xc0c1ef8353027a 0x31c01b40398612)) (q (w 0xaf4101821700ce 0xf3c11482210606 0xde11282ef07be 0x8a4112814b0071) (w 0xdc01cc2e30256 0xe415e4037879e 0xde1e7803703ea 0xe61fb831b0789)))) (q (q (q (w 0x19e181807500f5 0xb8417480370071 0x2640b5403787e6 0xd603a803480f7) (w 0x19a041c1bb07dd 0x92401d40678376 0xfc418c83f68077 0xbc04f80ba812b)) (q (w 0x21e01980868133 0x332040c06f0101 0x3402d409b8236 0xf1419083f0801b) (w 0xfd418f83c4815b 0xd60fc80348167 0xfba056c41f0159 0xbac25183eb00c6))) (q (q (w 0xdc11283df07aa 0x2b401c83030166 0xde05982e10442 0xf5201cc2970021) (w 0x53c24a4063883e 0x2ce14d8410815b 0xf1205dc173021d 0x7e40a140c18326)) (q (w 0x1427884dc8197 0x23206dc0e5038a 0x3a609d80e180b6 0x5602480150015) (w 0x12602883d10845 0x12c4005847100a9 0xe2c05780ab014e 0x12cc1be8389003a))))) (q (q (q (q (w 0x3a41be8389071e 0x29e1e7800080ab 0x3a606080af8612 0x382075c2f10759) (w 0x5202ac05501d2 0x107c004844f0252 0x2bc04984b1011a 0x5602a837d01c2)) (q (w 0xc8c01482790045 0x14404280890962 0x1541be80150086 0x65200ac3d501c2) (w 0x87c00a80c3015e 0xfd200ac0150186 0xf3c011c3f1063a 0x8c0534029814e))) (q (q (w 0xfd418b83f68087 0xf5420f802880ab 0x2360ce80b28053 0x152049c28f04e1) (w 0x7401640a7830a 0x2be1668010805b 0x6a2001c2990005 0x24a059c1a3006e)) (q (w 0x29c01b4093858a 0x3a602a8000814f 0xba41f940ed85d6 0xf4036802281df) (w 0x84058403d8052 0xdf40c380c9086e 0x132402c8055014e 0x3b401181f10246)))) (q (q (q (w 0xa40cc806c8043 0x8c019803d0042 0x44401640218002 0x3cc03d817b0366) (w 0xfac1b482ed0772 0x1b401080ed01d2 0xeec02a40338052 0x840148001005a)) (q (w 0x61dc803300da 0x10c00082ed01d1 0x65410f8001879e 0xa616480108043) (w 0x652016c1150729 0x93c1b44033826a 0x10e17883f2807b 0x1661e280d30685))) (q (q (w 0x1b605181d703f5 0x1ee17881bd01e9 0x401b80150071 0xe603d81d3072a) (w 0x17400b80bb0291 0x1401c804f01c6 0x33c1b4403985e6 0xfca027c37d078a)) (q (w 0x1341ef405d85de 0xb241fa82d100f7 0xd2c00c839c8147 0x29e01d835e8033) (w 0x4c00b809b035d 0x4e07280b5038a 0xf140c880eb032d 0x26e1788412802f)))))) (q (q (q (q (q (w 0x36a058c0c10736 0x5da05ac01503a6 0x108405840338066 0xcc0094017802e) (w 0x52009c01503a6 0x3041c881f9014e 0x5c01082b30026 0x8941138018814f)) (q (w 0x540e5803f0442 0x3041af8249078a 0x8400980a70112 0x65a00bc0170566) (w 0x5e00b801980b6 0x2d2009c2f10025 0xe42009c0130066 0x540e580c104a6))) (q (q (w 0x30404d839b001a 0x6401080130826 0x12ac00f84b0801b 0x28426f8509018e) (w 0x14c00540138826 0x2dc19c801f813e 0x34122801301ca 0x3601080170032)) (q (w 0x4e010809d003d 0x5e00984f30041 0x6602584290015 0xf1420a8021002e) (w 0x8420a80130656 0x11426f4013878a 0x7e02d8012802f 0x7c00b801909bd)))) (q (q (q (w 0xea009c0210026 0x8b41f0836b06e6 0x94009800d002a 0x332006c2f10042) (w 0x5400bc311010e 0x7a400140198042 0x2c1918345056e 0x7e400c807f010a)) (q (w 0xbc401081cb045e 0x5400681bb0492 0x8401283de8007 0x72c0dd80168033) (w 0x7e40408021002a 0xc340dd800306da 0x341788013002a 0x12c428640038032))) (q (q (w 0xc0ba80ab0896 0x52001c05b0042 0xc9419c400d8466 0x5404b800c802b) (w 0x84009822d0282 0x7400183c5082a 0xc06083948007 0xc00083a28007)) (q (w 0xe001800100b6 0xd41ef400d8752 0xbb407983b88027 0x541128054802b) (w 0x660f083ea802f 0x5412f82ab0129 0x19c24d83d4803f 0xeac1a980b907de))))) (q (q (q (q (w 0x88407d8229012a 0x400b83df003e 0x5402a8037002a 0x541708054802f) (w 0x2e41f74015802e 0x6cc01b40178002 0xdc07d8016803f 0x5c06f83aa802f)) (q (w 0xc1407e80370002 0x5415681110612 0xc14181826e802f 0xdc00083aa8043) (w 0x2341508020804b 0x541f883ef01be 0x405c8025002e 0x25407780fb006e))) (q (q (w 0x4840114015802e 0xdc00a8395003e 0xbac03a8018802f 0xeac110822507be) (w 0xba41f9835305c2 0xdc00b80010212 0x8c0d682e2802f 0x5c00a83950242)) (q (w 0x8940094017806e 0xbac17083eb0442 0xba41f9842d06a6 0x8a009c2d3006e) (w 0xeac00b8013055a 0x252009c0370002 0xdc00a83950242 0x4c04a40158026)))) (q (q (q (w 0x4c00a82ac8027 0x32008c0110027 0x4c047400d8026 0x5e009801a802b) (w 0x54c0aa828903ed 0x6dc08c8013034a 0xc4004806a8037 0x11f2004c2d9017a)) (q (w 0x4c014401f83f2 0x8e00981a68043 0xe9a012c0130115 0xacc08640298026) (w 0xce15980f48063 0xfca01ac0130121 0x4c057400f801e 0x4e00981ea806f))) (q (q (w 0x4201dc2910021 0xa64008403f851e 0xf601e8300808b 0xda2025c2930021) (w 0xda2029c35301aa 0x1561e2834301ae 0x2a02dc29507a9 0x2ac19540498092)) (q (w 0x19c073804880cf 0x83c00540498946 0xfac001844280cf 0xee4179801d0772) (w 0x1bc0204003803a 0x119c0af80190056 0xb8402880390442 0xfdc018800d07aa))))))) (q (q (q (q (q (q (w 0x9a40fc82b505da 0x10841ef83ef0066 0x7602183eb0836 0x884245806f0031) (w 0xfd41ea82e10072 0x32c00f800d0256 0xfac1fb83ef04d2 0x3602183df059a)) (q (w 0xc401a824504c1 0x6e41b2822105c2 0xb340fc83f704e6 0xf7c1f5801d001a) (w 0x11c170400d8086 0x9240c082a707ea 0x34044833f06d2 0x10c1f583c507ee))) (q (q (w 0xc008400d85da 0xd0a00fc2cd003b 0x14c06c842900ce 0x1304011802b86a6) (w 0xc1e2801f05f2 0xb8c0a582db07be 0x5f401e83f6803f 0x2a018c17b02fe)) (q (w 0x1ac004809906fe 0x14c22f40098852 0xce00183c506d2 0x91412f82ab00bd) (w 0xfdc0c480330012 0xb8c0a5801f01de 0xee401882db05c2 0x752004c3c5001a)))) (q (q (q (w 0x7941ea84a30106 0x7e1ef82ab03da 0x6c131827f00f9 0x91410482470582) (w 0xfc41548103051a 0xc07783f7003e 0x6e1e2803107d6 0x7c1f8828d006d)) (q (w 0x6c1ef83eb0006 0x341dc800907ea 0x108401f83ee8013 0x7e001803b072a) (w 0xaac0f6804507a9 0xce001842107de 0x44c15881f10685 0xa6c03c40358222))) (q (q (w 0xde0018011053a 0xfc401b80330729 0xa14092401f803e 0x133c210800f055a) (w 0x1341fa80570586 0xa2007c009003e 0x3bc1fb82870026 0xc402683f50586)) (q (w 0x3400f83c50772 0xe54004800f07e2 0x15c210802d0842 0x7c00783f1009a) (w 0xfc2004c3c50012 0x1a2006c115006a 0xc4c16184cf0086 0xa2007c00d07ea))))) (q (q (q (q (w 0x10c1fb83b902fe 0x52c1ef82cd01de 0x3400782e3009a 0xdf41e28421072a) (w 0xb3c03d400f8012 0x3c009c3ef00ae 0xee400c8042801f 0x34403980230062)) (q (w 0xd4c110814b07be 0xb6c17082e3009a 0x241be8003078a 0xa6403183f08013) (w 0x5c1dc4019851e 0x5e1f78019001e 0x1641a981f100c9 0x7e1be83c501a2))) (q (q (w 0x6400b80250085 0xc1f7800907ea 0xab40f881248013 0xec1f840178556) (w 0x242108395002e 0xb9a004c003001e 0x88403b814b05ca 0xf7c1d583c504b6)) (q (w 0x9d406e8009099e 0x8cc1228266801f 0x4fc01380c5044e 0xb241f581d503ca) (w 0xb9c1d5804d07ea 0x3c1ea84a3009a 0x2413a80dd078a 0x9a007c4cd0006)))) (q (q (q (w 0xb9c09f806f09aa 0xeac00183c5009a 0x52c17182e68047 0x18411482e0804f) (w 0x64277805a8053 0x3c00383d4805b 0x1e1f583ef09de 0xf1416a801f0355)) (q (w 0x3e01483f50756 0x3c1f88093000d 0xf7c01181b9005a 0xb241e2802700ee) (w 0x241d5802907ea 0x841fa40078186 0xc00480290756 0xfd4164801c801f))) (q (q (w 0xfba00fc3ab0052 0x374007801904ea 0x10c1dc4007800e 0x2401483f50036) (w 0x86016800e8037 0xee404b80310259 0x6c17c80490846 0xdf41d583c50042)) (q (w 0x641f780b9000e 0x2b2003c00f0012 0x90a004c3b90062 0xfdc0b883f105aa) (w 0xf141dc803105d6 0x1c02e804d07ea 0x22007c00705e6 0xf14003800305e6)))))) (q (q (q (q (w 0x2609d802907ea 0x2ca00cc2f3000d 0xf141dc80310006 0xb3c02540198032) (w 0x341ca842107de 0xf7c00483ab0032 0x2600183c5001e 0xd4c01580d106f9)) (q (w 0xeac0148070801b 0x3e00e80130842 0x1c027814500a9 0x1b400540198012) (w 0x9402e400b8152 0x3441a982db07ea 0xc004800b06fa 0x1c00f8019078a))) (q (q (w 0x6240b880428007 0xd0c01780bf02f6 0x14241fa837d01a6 0x14052800d05b6) (w 0xbac1fb8009078a 0xc0038019049a 0x3c00f801707e2 0x1614683f08007)) (q (w 0xc002841f00b5 0x407080108007 0xc20f83f1051a 0xb4426783de800b) (w 0xc00083ab0026 0x28c1d54005800a 0x52003c0030002 0xf54001800101c2)))) (w 0x7000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778678 : (runProg 5 (evenMask 217) (s1778678,get4 s1778678 0) p1778678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h80 h95 h97 h112 h114 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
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
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u53 := (R (R u114 Z4144 114) u117 117)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1778678 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2106,Z4162,(R u1 Z9 1)⟩,⟨Z551,(R u53 Z2706 53),Z551,Z551⟩,⟨(R Z1155 u151 151),(R (R (R Z3229 u118 118) u122 122) u128 128),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1516,Z3977,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z225 65),Z2223,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z647,Z2877,Z647,Z647⟩,⟨Z1217,(R u63 Z3273 63),Z1217,Z1217⟩,⟨(R u63 Z1573 63),Z4034,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z331,(R u125 Z2322 125),Z331,Z331⟩,⟨(R Z723 u80 80),Z2978,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1375,Z3907,Z1375,Z1375⟩,⟨Z1791,Z4068,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z446 65),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z941 u17 17),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3944,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4118,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z2134 34),Z4167,(R u65 Z28 65)⟩,⟨Z557,Z2767,Z557,Z557⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z3236 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1548 u86 86) u90 90),Z4017,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u112 Z2268 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z657,(R Z2884 u184 184),Z657,Z657⟩,⟨(R (R Z1234 u84 84) u86 86),Z3489,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R Z1630 u160 160),Z4040,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨Z342,Z2339,Z342,Z342⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z3025 63),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3919,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1796 u97 97) u100 100),Z4075,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z452 65),(R u53 Z2499 53),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z963,(R u127 (R u125 Z3151 125) 127),Z963,Z963⟩,⟨(R (R Z1470 u61 61) u157 157),(R u114 Z3954 114),(R (R Z1470 u61 61) u157 157),(R (R Z1470 u61 61) u157 157)⟩,⟨Z2018,Z4123,Z2018,Z2018⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2193 u171 171),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z614 u80 80),(R u63 Z2815 63),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1182,(R u63 Z3245 63),Z1182,Z1182⟩,⟨(R u63 Z1560 63),Z4023,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R (R Z2299 u61 61) u173 173),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨Z669,(R (R (R Z2911 u116 116) u118 118) u128 128),Z669,Z669⟩,⟨Z1273,Z3632,Z1273,Z1273⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z4049,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z346,(R (R Z2380 u102 102) u106 106),Z346,Z346⟩,⟨Z783,(R u63 Z3037 63),Z783,Z783⟩,⟨Z1404,Z3929,Z1404,Z1404⟩,⟨(R (R (R Z1903 u97 97) u102 102) u117 117),Z4103,(R (R (R Z1903 u97 97) u102 102) u117 117),(R (R (R Z1903 u97 97) u102 102) u117 117)⟩⟩,⟨⟨Z518,(R Z2619 u179 179),Z518,Z518⟩,⟨(R u18 Z971 18),(R u127 (R u125 Z3163 125) 127),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u125 Z1482 125),Z3964,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨(R u112 Z2057 112),(R u114 Z4146 114),(R u112 Z2057 112),(R u112 Z2057 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2217 u111 111) u123 123),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z628,(R u63 Z2823 63),Z628,Z628⟩,⟨Z1197,(R u63 Z3266 63),Z1197,Z1197⟩,⟨(R u63 Z1568 63),Z4030,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z308,Z2311,Z308,Z308⟩,⟨Z716,(R (R Z2938 u61 61) u185 185),Z716,Z716⟩,⟨(R u18 Z1293 18),Z3897,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1746,(R u114 Z4058 114),Z1746,Z1746⟩⟩,⟨⟨(R Z403 u80 80),(R u63 Z2399 63),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z794,(R Z3092 u188 188),Z794,Z794⟩,⟨Z1426,Z3937,Z1426,Z1426⟩,⟨(R Z1984 u167 167),Z4112,(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩,⟨⟨Z539,(R (R (R Z2645 u116 116) u119 119) u123 123),Z539,Z539⟩,⟨(R u18 Z1087 18),(R (R Z3199 u61 61) u190 190),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1494 u95 95),Z3970,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2076,Z4154,Z2076,Z2076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2112 u97 97) u106 106),Z4163,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z554,(R (R (R u53 Z2722 53) u61 61) u181 181),Z554,Z554⟩,⟨Z1158,(R u63 Z3233 63),Z1158,Z1158⟩,⟨Z1529,Z3978,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z231 65),Z2233,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z648,(R Z2880 u184 184),Z648,Z648⟩,⟨Z1228,Z3317,Z1228,Z1228⟩,⟨Z1606,Z4035,Z1606,Z1606⟩⟩,⟨⟨Z334,(R Z2324 u111 111),Z334,Z334⟩,⟨Z724,(R u63 Z3019 63),Z724,Z724⟩,⟨(R (R Z1389 u95 95) u123 123),(R u114 Z3911 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1792,Z4069,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z447 65),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z960,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z960,Z960⟩,⟨(R (R Z1444 u84 84) u90 90),Z3945,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4120,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2170,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z558,Z2768,Z558,Z558⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z3242 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1549 u90 90),Z4018,(R Z1549 u90 90),(R Z1549 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2273 u100 100) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z658,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),Z658,Z658⟩,⟨Z1235,Z3496,Z1235,Z1235⟩,⟨(R Z1631 u160 160),(R u114 Z4043 114),(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨Z343,(R u112 Z2358 112),Z343,Z343⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 Z3029 63),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1394,Z3922,Z1394,Z1394⟩,⟨(R u53 Z1866 53),Z4076,(R u53 Z1866 53),(R u53 Z1866 53)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z2594,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R (R Z964 u81 81) u84 84),(R u127 (R u125 Z3153 125) 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1471 u61 61) u157 157),Z3955,(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩,⟨Z2021,(R u114 Z4126 114),Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2195 u171 171),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z616 u80 80),(R u63 (R u53 Z2817 53) 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1190,(R u63 Z3246 63),Z1190,Z1190⟩,⟨(R u63 Z1562 63),Z4024,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z300,(R (R Z2300 u61 61) u173 173),Z300,Z300⟩,⟨Z670,Z2912,Z670,Z670⟩,⟨Z1277,Z3641,Z1277,Z1277⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z4050,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z349,(R u63 Z2394 63),Z349,Z349⟩,⟨Z785,Z3071,Z785,Z785⟩,⟨Z1407,(R u114 Z3933 114),Z1407,Z1407⟩,⟨Z1958,Z4104,Z1958,Z1958⟩⟩,⟨⟨Z519,(R (R (R (R Z2641 u113 113) u116 116) u119 119) u123 123),Z519,Z519⟩,⟨(R u53 Z1038 53),(R u127 (R u125 Z3166 125) 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u125 Z1491 125),Z3965,(R u125 Z1491 125),(R u125 Z1491 125)⟩,⟨(R (R Z2060 u100 100) u102 102),(R u114 Z4148 114),(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R Z2219 u111 111) u123 123),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z634,(R u63 Z2824 63),Z634,Z634⟩,⟨Z1200,(R u63 Z3268 63),Z1200,Z1200⟩,⟨(R u63 Z1569 63),Z4031,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z310,(R u125 Z2312 125),Z310,Z310⟩,⟨(R Z719 u80 80),(R u125 Z2957 125),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1341,Z3902,Z1341,Z1341⟩,⟨Z1763,Z4061,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z2401 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z3093 u188 188),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1427,Z3938,Z1427,Z1427⟩,⟨Z1991,Z4113,Z1991,Z1991⟩⟩,⟨⟨Z543,(R (R (R Z2646 u113 113) u119 119) u123 123),Z543,Z543⟩,⟨Z1129,(R (R Z3200 u61 61) u190 190),Z1129,Z1129⟩,⟨Z1500,Z3971,Z1500,Z1500⟩,⟨Z2077,Z4155,Z2077,Z2077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2114 u97 97) u106 106),Z4164,(R u65 Z24 65)⟩,⟨Z555,(R (R (R u53 Z2724 53) u61 61) u181 181),Z555,Z555⟩,⟨Z1161,(R u63 Z3234 63),Z1161,Z1161⟩,⟨Z1530,Z3979,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z232 65),(R u112 Z2255 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z653,(R Z2881 u184 184),Z653,Z653⟩,⟨(R (R Z1229 u84 84) u86 86),Z3328,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z1628 u160 160),Z4038,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z340,Z2329,Z340,Z340⟩,⟨Z735,(R u63 Z3023 63),Z735,Z735⟩,⟨(R (R Z1390 u95 95) u123 123),Z3915,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1794 u97 97) u100 100),(R u114 Z4072 114),(R (R Z1794 u97 97) u100 100),(R (R Z1794 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z961,(R (R (R Z3121 u116 116) u122 122) u123 123),Z961,Z961⟩,⟨(R (R Z1446 u84 84) u90 90),Z3946,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2011,Z4121,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2183,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z562,(R u63 (R u53 Z2808 53) 63),Z562,Z562⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z3243 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1551 u86 86) u90 90),Z4019,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),Z2276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z659,(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),Z659,Z659⟩,⟨Z1248,Z3500,Z1248,Z1248⟩,⟨Z1643,Z4047,Z1643,Z1643⟩⟩,⟨⟨Z344,(R u112 Z2359 112),Z344,Z344⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z3030 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1400,Z3923,Z1400,Z1400⟩,⟨Z1893,Z4077,Z1893,Z1893⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R Z2615 u179 179),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R (R Z966 u81 81) u84 84),(R u127 (R u125 Z3154 125) 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1473 u61 61) u157 157),Z3958,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨(R u112 Z2045 112),Z4127,(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2196 u171 171),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z617 u80 80),(R u63 (R u53 Z2820 53) 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1191,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z1191,Z1191⟩,⟨(R u63 Z1563 63),(R u114 Z4027 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z304,(R (R Z2302 u61 61) u173 173),Z304,Z304⟩,⟨Z703,(R (R Z2933 u61 61) u185 185),Z703,Z703⟩,⟨(R (R Z1285 u81 81) u90 90),Z3866,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z4053,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z385,(R u63 Z2396 63),Z385,Z385⟩,⟨Z789,Z3075,Z789,Z789⟩,⟨Z1412,Z3934,Z1412,Z1412⟩,⟨(R Z1979 u167 167),(R u114 Z4107 114),(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩,⟨⟨Z522,(R (R (R (R Z2642 u113 113) u116 116) u119 119) u123 123),Z522,Z522⟩,⟨Z1063,(R u125 (R Z3175 u117 117) 125),Z1063,Z1063⟩,⟨(R u125 Z1492 125),Z3966,(R u125 Z1492 125),(R u125 Z1492 125)⟩,⟨Z2064,(R u114 Z4150 114),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R Z2221 u111 111) u123 123),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z645,(R u63 Z2826 63),Z645,Z645⟩,⟨Z1202,(R u63 Z3269 63),Z1202,Z1202⟩,⟨(R u63 Z1571 63),Z4032,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z320,(R u125 Z2319 125),Z320,Z320⟩,⟨(R Z720 u80 80),(R (R (R Z2962 u113 113) u122 122) u123 123),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1364 u155 155),Z3903,(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1789,Z4063,Z1789,Z1789⟩⟩,⟨⟨(R u65 Z437 65),(R u63 Z2402 63),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z917,(R Z3094 u188 188),Z917,Z917⟩,⟨Z1430,Z3939,Z1430,Z1430⟩,⟨(R (R Z2005 u111 111) u119 119),Z4114,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z544,Z2652,Z544,Z544⟩,⟨(R Z1151 u151 151),(R (R Z3201 u61 61) u190 190),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1503,(R u114 Z3974 114),Z1503,Z1503⟩,⟨Z2102,Z4156,Z2102,Z2102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2115 u97 97) u106 106),Z4165,(R u65 Z25 65)⟩,⟨Z556,(R u53 Z2755 53),Z556,Z556⟩,⟨(R Z1176 u95 95),(R u63 Z3235 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1542,Z3980,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2256 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z656,(R Z2883 u184 184),Z656,Z656⟩,⟨(R (R Z1231 u84 84) u86 86),Z3488,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z1629 u160 160),Z4039,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨Z341,Z2337,Z341,Z341⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z3024 63),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3916,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1795 u97 97) u100 100),Z4073,(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z962,(R (R (R Z3123 u116 116) u122 122) u128 128),Z962,Z962⟩,⟨Z1447,Z3949,Z1447,Z1447⟩,⟨Z2015,Z4122,Z2015,Z2015⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2191 u171 171),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z612 u80 80),(R u63 Z2811 63),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z3244 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 Z1557 63),Z4022,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z275,(R (R Z2297 u61 61) u173 173),Z275,Z275⟩,⟨Z660,(R (R (R Z2909 u118 118) u119 119) u128 128),Z660,Z660⟩,⟨(R Z1259 u17 17),Z3553,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4048,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z345,(R u112 Z2371 112),Z345,Z345⟩,⟨Z780,(R u63 Z3035 63),Z780,Z780⟩,⟨Z1401,Z3928,Z1401,Z1401⟩,⟨(R (R (R Z1901 u97 97) u102 102) u117 117),Z4078,(R (R (R Z1901 u97 97) u102 102) u117 117),(R (R (R Z1901 u97 97) u102 102) u117 117)⟩⟩,⟨⟨Z512,(R Z2616 u179 179),Z512,Z512⟩,⟨(R (R Z967 u81 81) u84 84),(R u127 (R u125 Z3162 125) 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u125 Z1480 125),Z3963,(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨(R u112 Z2046 112),(R u114 Z4142 114),(R u112 Z2046 112),(R u112 Z2046 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2200,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z618,(R u63 (R u53 Z2821 53) 63),Z618,Z618⟩,⟨Z1192,(R u63 Z3265 63),Z1192,Z1192⟩,⟨(R u63 Z1566 63),Z4028,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z307,(R u125 Z2310 125),Z307,Z307⟩,⟨Z707,(R (R Z2935 u61 61) u185 185),Z707,Z707⟩,⟨(R (R Z1286 u81 81) u90 90),Z3868,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4055,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R Z401 u80 80),(R u63 Z2398 63),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z791,Z3086,Z791,Z791⟩,⟨Z1413,Z3936,Z1413,Z1413⟩,⟨(R Z1983 u167 167),Z4111,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z531,(R (R (R Z2644 u113 113) u116 116) u123 123),Z531,Z531⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R Z3198 u61 61) u190 190),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨(R u125 Z1493 125),Z3969,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨Z2065,(R u114 Z4152 114),Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z2222 u111 111) u123 123),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z646,Z2859,Z646,Z646⟩,⟨Z1216,(R u63 Z3271 63),Z1216,Z1216⟩,⟨(R u63 Z1572 63),Z4033,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z328,(R u125 Z2321 125),Z328,Z328⟩,⟨(R Z721 u80 80),Z2966,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1366 u155 155),Z3906,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨Z1790,Z4067,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2472 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z935,(R Z3096 u188 188),Z935,Z935⟩,⟨Z1439,Z3943,Z1439,Z1439⟩,⟨(R (R Z2008 u111 111) u119 119),(R u114 Z4117 114),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z550,Z2664,Z550,Z550⟩,⟨(R Z1153 u151 151),(R u125 Z3213 125),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1504,Z3975,Z1504,Z1504⟩,⟨Z2103,Z4157,Z2103,Z2103⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778678 ok1778678)
