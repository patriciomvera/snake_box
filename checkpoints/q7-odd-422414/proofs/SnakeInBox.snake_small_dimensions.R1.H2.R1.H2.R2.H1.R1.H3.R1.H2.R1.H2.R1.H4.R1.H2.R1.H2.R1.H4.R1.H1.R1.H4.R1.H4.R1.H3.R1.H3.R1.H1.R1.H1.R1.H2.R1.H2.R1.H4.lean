import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723839311901) (lf 132506789224625) (lf 1876163)) (node (lf 47832447000599) (lf 13893214411) (lf 136905574121656) (lf 47832447000599)) (node (lf 10994466657705893576714) (lf 119311441649815) (lf 3326251) (lf 10994466657705893576714)) (node (lf 6863008549520194945170) (lf 132506789404873) (lf 1597603) (lf 6863008549520194945170))) (node (node (lf 11208417415) (lf 576496490458316848) (lf 134706483716307) (lf 126458199326806)) (node (lf 414364153013288980) (lf 114912858300615) (lf 2072701) (lf 414364153013288980)) (node (lf 12685025453) (lf 1117012018962530504) (lf 524304) (lf 12685025453)) (node (lf 4353710855362368126998) (lf 16846266571) (lf 113261375242286) (lf 4353710855362368126998))) (node (node (lf 1155085) (lf 1876173) (lf 139104933028083) (lf 16913309820)) (node (lf 1417379) (lf 132505178595529) (lf 1139544861982818492) (lf 1417379)) (node (lf 131403384938639) (lf 14765719760) (lf 524312) (lf 131403384938639)) (node (lf 66524816023607) (lf 16980517101) (lf 15369420854) (lf 66524816023607))) (node (node (lf 360314359609671688) (lf 7896134315035445444742) (lf 7986896999) (lf 360314359609671688)) (node (lf 127005875364007) (lf 7852466261) (lf 4722915986902753198142) (lf 127005875364007)) (node (lf 132503030849705) (lf 4353927054535982366758) (lf 1597468) (lf 132503030849705)) (node (lf 103916399648939) (lf 7449927727) (lf 133053390143546) (lf 103916399648939)))) (node (node (node (lf 1597575) (lf 138551150149804) (lf 1085498367919390896) (lf 16644595832)) (node (lf 12282159239) (lf 1679437) (lf 8389615731) (lf 12282159239)) (node (lf 102815948431499) (lf 118761685926038) (lf 3318163) (lf 102815948431499)) (node (lf 7852236853) (lf 136905372803273) (lf 1876131) (lf 7852236853))) (node (node (lf 22541666230281) (lf 1663171) (lf 138005018468531) (lf 138552827412566)) (node (lf 1237135) (lf 113813078204559) (lf 4722929499900524331068) (lf 1237135)) (node (lf 61026184060967) (lf 4501428942383386017818) (lf 737296) (lf 61026184060967)) (node (lf 101717107957927) (lf 16846184651) (lf 15369355310) (lf 101717107957927))) (node (node (lf 1171471) (lf 47834058006599) (lf 139104664576181) (lf 138553901154406)) (node (lf 1876137) (lf 1080978823360118984) (lf 1056863) (lf 1876137)) (node (lf 1071953480082833550) (lf 8929260084949279064226) (lf 737304) (lf 1071953480082833550)) (node (lf 66524816023577) (lf 16980484269) (lf 136351656640566) (lf 66524816023577))) (node (node (lf 10403111059) (lf 14027399367) (lf 7986798647) (lf 10403111059)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 8658067569) (lf 8486285992611741450374)) (node (lf 131953275011240) (lf 131407143526567) (lf 1875996) (lf 131953275011240)) (node (lf 138001260109979) (lf 16175194319) (lf 13825065024) (lf 138001260109979)))) (node (node (node (lf 1335443) (lf 4228341815) (lf 65428794531891) (lf 15369617486)) (node (lf 963870385950048390) (lf 14832771277) (lf 8255332411) (lf 963870385950048390)) (node (lf 12550791339) (lf 66526426882073) (lf 3252619) (lf 12550791339)) (node (lf 12685090997) (lf 8855486620552901755048) (lf 16241680498) (lf 12685090997))) (node (node (lf 2885787659) (lf 11953940565911115726914) (lf 1126034063570387122) (lf 16241279066)) (node (lf 352291) (lf 1071971074416656526) (lf 139104664527069) (lf 352291)) (node (lf 4058562945234340462606) (lf 16980353229) (lf 16241278992) (lf 4058562945234340462606)) (node (lf 828762948696850582) (lf 1126030764565872810) (lf 136351119769646) (lf 828762948696850582))) (node (node (lf 13892706443) (lf 127007486189767) (lf 9298276040563618513076) (lf 136355683172466)) (node (lf 1026919682631073954) (lf 63228026183699) (lf 1007711) (lf 1026919682631073954)) (node (lf 62126769446959) (lf 1876195) (lf 16241279000) (lf 62126769446959)) (node (lf 136351858475188) (lf 132507057627309) (lf 13087752250) (lf 136351858475188))) (node (node (lf 14161240211) (lf 15638077641) (lf 4722911483303528562744) (lf 14161240211)) (node (lf 12416524455) (lf 9003002018649834406036) (lf 8657969217) (lf 12416524455)) (node (lf 100617462112403) (lf 1071984270166999206) (lf 16643981340) (lf 100617462112403)) (node (lf 1126003273486450842) (lf 1958063) (lf 15435874368) (lf 1126003273486450842)))) (node (node (node (lf 11208302727) (lf 4722659250934311747632) (lf 4501537042520553046066) (lf 136353267253326)) (node (lf 50031738724379) (lf 4058707078566841499718) (lf 16980598971) (lf 50031738724379)) (node (lf 3020251149) (lf 16711885015) (lf 1335312) (lf 3020251149)) (node (lf 16443220149) (lf 16040960171) (lf 102266258800686) (lf 16443220149))) (node (node (lf 11476885643) (lf 1679561) (lf 68727597867123) (lf 16108003440)) (node (lf 1466531) (lf 62127843434513) (lf 1139548161054703836) (lf 1466531)) (node (lf 131403519221927) (lf 6376054863) (lf 1335320) (lf 131403519221927)) (node (lf 101167352037526) (lf 1126030763894587562) (lf 13087719478) (lf 101167352037526))) (node (node (lf 113811198697607) (lf 127008023109831) (lf 8121147507) (lf 113811198697607)) (node (lf 127005338443943) (lf 1089988771796639938) (lf 974911) (lf 127005338443943)) (node (lf 35737416572945) (lf 1892455) (lf 11677319196) (lf 35737416572945)) (node (lf 4501284810151336230954) (lf 7584211047) (lf 12483076154) (lf 4501284810151336230954))) (node (node (lf 12080816274) (lf 1663051) (lf 136905641238713) (lf 12080816274)) (node (lf 12416524425) (lf 4353854988144777674774) (lf 3178789) (lf 12416524425)) (node (lf 102816619585683) (lf 1071983720075411622) (lf 12215148598) (lf 102816619585683)) (node (lf 1548349) (lf 1974385) (lf 16912449600) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 139100906021045) (lf 1085498367919587536) (lf 15436636262)) (node (lf 12282159251) (lf 113813212455051) (lf 136905573990584) (lf 12282159251)) (node (lf 102816082665643) (lf 118211661586583) (lf 3350935) (lf 102816082665643)) (node (lf 8929043885775664726162) (lf 132506789404841) (lf 13825761358) (lf 8929043885775664726162))) (node (node (lf 13355901063) (lf 614467) (lf 134706483716275) (lf 131955757547606)) (node (lf 414364153013288972) (lf 114912858300559) (lf 4722929499901061333084) (lf 414364153013288972)) (node (lf 15906250925) (lf 4501428942933745877066) (lf 1597456) (lf 15906250925)) (node (lf 4353683833214512447510) (lf 16846266539) (lf 117659421818926) (lf 4353683833214512447510))) (node (node (lf 15944059559947) (lf 1876181) (lf 136905641320661) (lf 131956831289446)) (node (lf 1482915) (lf 16174948559) (lf 1056891) (lf 1482915)) (node (lf 792729753094504590) (lf 1859683) (lf 1597464) (lf 792729753094504590)) (node (lf 66524279136281) (lf 16175177933) (lf 126456051843126) (lf 66524279136281))) (node (node (lf 1204243) (lf 8486430125394151096454) (lf 7986896983) (lf 1204243)) (node (lf 127005338427527) (lf 14564368595) (lf 2056431) (lf 127005338427527)) (node (lf 97318457409704) (lf 4353927053985891008550) (lf 13825064988) (lf 97318457409704)) (node (lf 103916399648923) (lf 7449731119) (lf 136351925076026) (lf 103916399648923)))) (node (node (node (lf 1204363) (lf 4362592315) (lf 1085498367650955440) (lf 16913031292)) (node (lf 14429642887) (lf 14027432139) (lf 8389615707) (lf 14429642887)) (node (lf 12550774955) (lf 118761685827734) (lf 3162467) (lf 12550774955)) (node (lf 12416622771) (lf 136905372803241) (lf 15436374118) (lf 12416622771))) (node (node (lf 11275411590) (lf 1728707) (lf 133605898215603) (lf 1876058)) (node (lf 10403111055) (lf 131405532684431) (lf 139105067245805) (lf 10403111055)) (node (lf 4058562945784431853606) (lf 1810525) (lf 1875984) (lf 4058562945784431853606)) (node (lf 101717107957911) (lf 16846184619) (lf 126455514972206) (lf 101717107957911))) (node (node (lf 43431850270727) (lf 56630687948871) (lf 139104933028053) (lf 133057014022256)) (node (lf 1482925) (lf 1728595) (lf 1056831) (lf 1482925)) (node (lf 1071952929991475342) (lf 827491) (lf 1875992) (lf 1071952929991475342)) (node (lf 136901614297269) (lf 15906480301) (lf 138550679928886) (lf 136901614297269))) (node (node (lf 12013723795) (lf 14564270279) (lf 7986667575) (lf 12013723795)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 8658067521) (lf 8486322021408760414342)) (node (lf 1466419) (lf 127008828350631) (lf 15435874332) (lf 1466419)) (node (lf 138001260044443) (lf 16175194287) (lf 14362001472) (lf 138001260044443)))) (node (node (node (lf 1597587) (lf 4228341807) (lf 64329148555347) (lf 126457662455886)) (node (lf 1269787) (lf 15906513101) (lf 8255135803) (lf 1269787)) (node (lf 11745452171) (lf 14564384981) (lf 3187075) (lf 11745452171)) (node (lf 12416622741) (lf 9150634525732254580904) (lf 16644333688) (lf 12416622741))) (node (node (lf 10403045515) (lf 1646787) (lf 1099011914909499570) (lf 16643981402)) (node (lf 811043) (lf 1071971074416623758) (lf 139104664527037) (lf 811043)) (node (lf 97318524510375) (lf 138553297895628) (lf 16643981328) (lf 97318524510375)) (node (lf 101167352135846) (lf 1071986468854513834) (lf 138550143057966) (lf 101167352135846))) (node (node (lf 113811198697611) (lf 113812943986823) (lf 9150688575524852891828) (lf 138554706460786)) (node (lf 1368103) (lf 133605092925651) (lf 1007679) (lf 1368103)) (node (lf 62125695688721) (lf 1908965) (lf 16643981336) (lf 62125695688721)) (node (lf 136351858475176) (lf 139104127393965) (lf 113262180548666) (lf 136351858475176))) (node (node (lf 14161436819) (lf 15638143177) (lf 4722911483303528431672) (lf 14161436819)) (node (lf 15637749927) (lf 1761367) (lf 3162371) (lf 15637749927)) (node (lf 133602945179827) (lf 8781695141208057757862) (lf 16912449564) (lf 133602945179827)) (node (lf 1126003273486385306) (lf 16040911055) (lf 16107044928) (lf 1126003273486385306)))) (node (node (node (lf 10134610055) (lf 576496490592567352) (lf 4501537042520552914994) (lf 138552290541646)) (node (lf 12550627475) (lf 4058707078566841499662) (lf 2056435) (lf 12550627475)) (node (lf 11879686315) (lf 136903762043081) (lf 11677319184) (lf 11879686315)) (node (lf 1499191) (lf 16846266595) (lf 11677466670) (lf 1499191))) (node (node (lf 13624369291) (lf 1745097) (lf 68727329415253) (lf 16241279077)) (node (lf 1859747) (lf 14027448525) (lf 1139548161054703804) (lf 1859747)) (node (lf 131403519221903) (lf 1810649) (lf 11677319192) (lf 131403519221903)) (node (lf 100617260679318) (lf 1941613) (lf 113261912113206) (lf 100617260679318))) (node (node (lf 13892968591) (lf 118211393151111) (lf 8121147495) (lf 13892968591)) (node (lf 100616656707719) (lf 963886882651390098) (lf 909407) (lf 100616656707719)) (node (lf 62126769446953) (lf 65427854647335) (lf 12214255644) (lf 62126769446953)) (node (lf 4501284810151336230938) (lf 7584211023) (lf 15369453626) (lf 4501284810151336230938))) (node (node (lf 14228553877) (lf 50033081294923) (lf 136905641107641) (lf 14228553877)) (node (lf 15637881001) (lf 4353854987594686316566) (lf 3227941) (lf 15637881001)) (node (lf 133603213631667) (lf 1908841) (lf 12482723875) (lf 133603213631667)) (node (lf 35738222026781) (lf 132507192074449) (lf 13826023502) (lf 35738222026781))))) (node (node (node (node (lf 1204359) (lf 139100906021037) (lf 1085498367919587504) (lf 16107724912)) (node (lf 14429642899) (lf 13893197963) (lf 136904768684216) (lf 14429642899)) (node (lf 96218878664843) (lf 118761685926086) (lf 3178821) (lf 96218878664843)) (node (lf 8929061900174174208146) (lf 136904835915977) (lf 14362632278) (lf 8929061900174174208146))) (node (node (lf 13356032135) (lf 811075) (lf 134706483585203) (lf 133055269191766)) (node (lf 1269911) (lf 131405666967751) (lf 4722929499901061333052) (lf 1269911)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 13825064976) (lf 15906349229)) (node (lf 4353710855362368028694) (lf 15906463915) (lf 11677679662) (lf 4353710855362368028694))) (node (node (lf 24740957921293) (lf 1026937276964864194) (lf 136905641320629) (lf 133056342933606)) (node (lf 1417385) (lf 16174948557) (lf 1056887) (lf 1417385)) (node (lf 1071953480082866342) (lf 13060754226330580041762) (lf 13825064984) (lf 1071953480082866342)) (node (lf 35737953542169) (lf 16175177901) (lf 131953610063926) (lf 35737953542169))) (node (node (lf 3422773267) (lf 8486466154191170060422) (lf 7986896951) (lf 3422773267)) (node (lf 127005875298439) (lf 14832804051) (lf 2048238) (lf 127005875298439)) (node (lf 131953275027628) (lf 128108608643271) (lf 14362001436) (lf 131953275027628)) (node (lf 138001394393267) (lf 1974511) (lf 138550948364346) (lf 138001394393267)))) (node (node (node (lf 1335435) (lf 4362592311) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 14429905047) (lf 14832738507) (lf 8389615675) (lf 14429905047)) (node (lf 11611234443) (lf 118211594469526) (lf 3244397) (lf 11611234443)) (node (lf 12685058227) (lf 132506789159081) (lf 16107462768) (lf 12685058227))) (node (node (lf 13422895238) (lf 1859779) (lf 1126034063570518226) (lf 15435874394)) (node (lf 10335993998) (lf 1071971074416656582) (lf 139105067245789) (lf 10335993998)) (node (lf 4058562945784431853582) (lf 68725718605853) (lf 15435874320) (lf 4058562945784431853582)) (node (lf 101717107859607) (lf 16845988011) (lf 131953073193006) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 56630151012359) (lf 139104933028021) (lf 136355548954736)) (node (lf 1876141) (lf 63228026200147) (lf 1007735) (lf 1876141)) (node (lf 1450033) (lf 893029) (lf 15435874328) (lf 1450033)) (node (lf 136901614297257) (lf 139104396091597) (lf 12482773050) (lf 136901614297257))) (node (node (lf 14161207443) (lf 15638012103) (lf 2039929) (lf 14161207443)) (node (lf 8486322024707295297670) (lf 14564368533) (lf 8658034801) (lf 8486322024707295297670)) (node (lf 63225878470707) (lf 131407143297191) (lf 16107044892) (lf 63225878470707)) (node (lf 846779546229620890) (lf 1958119) (lf 737344) (lf 846779546229620890)))) (node (node (node (lf 873787397950750854) (lf 4228309039) (lf 64329148424243) (lf 131955220676686)) (node (lf 50029725442067) (lf 15906611405) (lf 16980599027) (lf 50029725442067)) (node (lf 12550758539) (lf 136903762043093) (lf 196624) (lf 12550758539)) (node (lf 16443187381) (lf 9150666052578913616040) (lf 16912769148) (lf 16443187381))) (node (node (lf 11476787339) (lf 1679555) (lf 1126033512673722546) (lf 16912449626)) (node (lf 1368227) (lf 1071970524325265550) (lf 139104664395965) (lf 1368227)) (node (lf 97318524510351) (lf 6376087639) (lf 16912449552) (lf 97318524510351)) (node (lf 101167352135830) (lf 1126030764565676202) (lf 102266795671606) (lf 101167352135830))) (node (node (lf 11745222791) (lf 127008023060679) (lf 9298262528114529304756) (lf 138555109113976)) (node (lf 56628540203047) (lf 118211795902611) (lf 974959) (lf 56628540203047)) (node (lf 35737416605713) (lf 1941733) (lf 16912449560) (lf 35737416605713)) (node (lf 136351858458792) (lf 9298240007367613317292) (lf 117660227125306) (lf 136351858458792))) (node (node (lf 7748434236364146507923) (lf 14564270217) (lf 4722911483302723125304) (lf 7748434236364146507923)) (node (lf 12416589993) (lf 4353854988144777773126) (lf 3293443) (lf 12416589993)) (node (lf 102816485367955) (lf 1044962122311188646) (lf 11677319203) (lf 102816485367955)) (node (lf 9224218816401005428890) (lf 16040911023) (lf 16241279040) (lf 9224218816401005428890)))) (node (node (node (lf 11208351879) (lf 576496490592567344) (lf 4501537041969656250418) (lf 14362034262)) (node (lf 12550627467) (lf 4058707078566841466894) (lf 16846315707) (lf 12550627467)) (node (lf 12684992683) (lf 16711885013) (lf 12214255632) (lf 12684992683)) (node (lf 30239992635415) (lf 15906660555) (lf 11677491246) (lf 30239992635415))) (node (node (lf 13624500363) (lf 1876169) (lf 112434528969722038816768052) (lf 16242221170)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 1139548161054572732) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 1810641) (lf 12214255640) (lf 96218744414351)) (node (lf 1515577) (lf 68727060930605) (lf 117659958689846) (lf 1515577))) (node (node (lf 927837190347636870) (lf 127007486173319) (lf 8121147479) (lf 927837190347636870)) (node (lf 127005875314855) (lf 1089987672217763986) (lf 909375) (lf 127005875314855)) (node (lf 62126769446929) (lf 4353927054535982596166) (lf 12482723868) (lf 62126769446929)) (node (lf 4501284810151336165402) (lf 7584210991) (lf 126456320278586) (lf 4501284810151336165402))) (node (node (lf 1237015) (lf 50033081278475) (lf 136904835801273) (lf 1237015)) (node (lf 8560118009301034123400) (lf 119311441748167) (lf 3309861) (lf 8560118009301034123400)) (node (lf 133602945163411) (lf 66528037642343) (lf 12483584058) (lf 133602945163411)) (node (lf 68723839311931) (lf 132507057856721) (lf 14362894422) (lf 68723839311931))))) (node (node (node (node (lf 1335431) (lf 103916332548268) (lf 8892402629997261095088) (lf 16241942642)) (node (lf 118209782145171) (lf 927853687049044106) (lf 2056315) (lf 118209782145171)) (node (lf 11745468587) (lf 972895731106496662) (lf 3342667) (lf 11745468587)) (node (lf 1482805) (lf 136904835915945) (lf 1335386) (lf 1482805))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 138005018599635) (lf 136353804124246)) (node (lf 1269903) (lf 114912858267791) (lf 4722929499901061201980) (lf 1269903)) (node (lf 1433647) (lf 4501428942933745811482) (lf 14362001424) (lf 1433647)) (node (lf 4353710854812276670486) (lf 16040878251) (lf 11677769774) (lf 4353710854812276670486))) (node (node (lf 42333143965709) (lf 1630279) (lf 139104664576213) (lf 136354877866086)) (node (lf 1482921) (lf 16174948553) (lf 1056879) (lf 1482921)) (node (lf 1071953480082866318) (lf 16309346531) (lf 14362001432) (lf 1071953480082866318)) (node (lf 35737953443865) (lf 16980484301) (lf 133053121708086) (lf 35737953443865))) (node (node (lf 10403094675) (lf 8486466157489704943750) (lf 7986798679) (lf 10403094675)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 8658067577) (lf 6715398561535624495238)) (node (lf 131953275027624) (lf 128108608413863) (lf 737308) (lf 131953275027624)) (node (lf 102816351084699) (lf 16175194343) (lf 1597504) (lf 102816351084699)))) (node (node (node (lf 1597579) (lf 4362592303) (lf 1990771) (lf 13825163342)) (node (lf 118209782145159) (lf 15906480331) (lf 8255332443) (lf 118209782145159)) (node (lf 102816082649227) (lf 1777753) (lf 3342709) (lf 102816082649227)) (node (lf 16443154611) (lf 136904835670185) (lf 16241279011) (lf 16443154611))) (node (node (lf 13423149193) (lf 696397) (lf 1126034063570518194) (lf 16107044954)) (node (lf 319523) (lf 936862535504150670) (lf 139105067180253) (lf 319523)) (node (lf 4058562945784431820814) (lf 16980353237) (lf 16107044880) (lf 4058562945784431820814)) (node (lf 100617327796375) (lf 1126030764565872842) (lf 133052584837166) (lf 100617327796375))) (node (node (lf 11745222795) (lf 118211393167559) (lf 136905641074869) (lf 138554572243056)) (node (lf 1876149) (lf 63228026216531) (lf 1007727) (lf 1876149)) (node (lf 35737416622097) (lf 958565) (lf 16107044888) (lf 35737416622097)) (node (lf 101717040857256) (lf 139104396091565) (lf 12482797626) (lf 101717040857256))) (node (node (lf 12013756563) (lf 14564335817) (lf 4722911483303528562776) (lf 12013756563)) (node (lf 11879653543) (lf 16443482325) (lf 8658034753) (lf 11879653543)) (node (lf 102816619602099) (lf 1071984270166999238) (lf 16241279004) (lf 102816619602099)) (node (lf 1126003273486450858) (lf 1958095) (lf 1876032) (lf 1126003273486450858)))) (node (node (node (lf 9597689991) (lf 292768064666533936) (lf 4501537042520553046098) (lf 133054732320846)) (node (lf 50029725442059) (lf 1695823) (lf 2072827) (lf 50029725442059)) (node (lf 6862972516324592599178) (lf 14564384969) (lf 229392) (lf 6862972516324592599178)) (node (lf 12685058197) (lf 16040960227) (lf 100067235512366) (lf 12685058197))) (node (node (lf 13624270987) (lf 1745091) (lf 2007157) (lf 15436914790)) (node (lf 1400995) (lf 1712209) (lf 139104127525053) (lf 1400995)) (node (lf 97318524477583) (lf 6376087631) (lf 229400) (lf 97318524477583)) (node (lf 828762948696850582) (lf 1126029664382959786) (lf 12214337590) (lf 828762948696850582))) (node (node (lf 13892706439) (lf 118210990497927) (lf 9298276040562678857908) (lf 13892706439)) (node (lf 100617059377319) (lf 133605092909203) (lf 974943) (lf 100617059377319)) (node (lf 62126769446957) (lf 2007269) (lf 1335324) (lf 62126769446957)) (node (lf 1531963) (lf 1957999) (lf 12482986042) (lf 1531963))) (node (node (lf 15944596496403) (lf 8560262142083443769480) (lf 136905641238745) (lf 15944596496403)) (node (lf 15637815465) (lf 4353854988144777773078) (lf 3350935) (lf 15637815465)) (node (lf 133603213615283) (lf 1071984270166769830) (lf 11678277678) (lf 133603213615283)) (node (lf 1126002723126591642) (lf 16040714415) (lf 16643981376) (lf 1126002723126591642)))) (node (node (node (lf 13355835527) (lf 576496490592534576) (lf 138005152948403) (lf 15369683030)) (node (lf 102264984453258) (lf 4058707078016750108686) (lf 2056379) (lf 102264984453258)) (node (lf 15906218155) (lf 16711885001) (lf 12482723856) (lf 15906218155)) (node (lf 4353710855362368127014) (lf 15906660523) (lf 13087653934) (lf 4353710855362368127014))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 112434676543674628493180980) (lf 16644874360)) (node (lf 1384611) (lf 14027448521) (lf 1139548160517701820) (lf 1384611)) (node (lf 131403384971407) (lf 1777873) (lf 12482723864) (lf 131403384971407)) (node (lf 35737953558553) (lf 13429734148748914294828) (lf 12214550582) (lf 35737953558553))) (node (node (lf 360314359609671692) (lf 127008023044231) (lf 8121147447) (lf 360314359609671692)) (node (lf 100617059360903) (lf 1089988771729391762) (lf 778303) (lf 100617059360903)) (node (lf 132503030849709) (lf 4353927054535982596134) (lf 524316) (lf 132503030849709)) (node (lf 4501284809600976371738) (lf 7449927759) (lf 131953878499386) (lf 4501284809600976371738))) (node (node (lf 47830433718279) (lf 12175202411205714526218) (lf 136905574121688) (lf 47830433718279)) (node (lf 1400875) (lf 119311441748119) (lf 3326245) (lf 1400875)) (node (lf 133603213598867) (lf 136905372803303) (lf 1335360) (lf 133603213598867)) (node (lf 68723570860061) (lf 132507057660081) (lf 1597530) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195e0a9815d0b35 0x195c28d81510a41 0xf641ed86128caf 0x2bc059835e8cb3) (w 0x196e1378244815f 0x197615a82690561 0x16aa32fc45b06b9 0x16b2330c64307ba)) (q (w 0x198633083d907c2 0x87a331c14f043d 0x199e0df866582ba 0x11ba334c34706dd) (w 0x165a335c37d08b6 0x87a336c20f041a 0x3c40da466f8392 0x19ce1ec84e08ce3))) (q (q (w 0x19d610681c1033d 0x19de114822d075d 0xe5233cc1bd0369 0x6c159467b81e6) (w 0x19fe145865a8cfb 0xa0c00a46818566 0x1a0e127825b048a 0x4aa342c1110295)) (q (w 0x37c0dc468781aa 0x1a2e0a8821e8d13 0x11ba346c1fb0ad9 0x84c2cd468f86f6) (w 0x82c10685b48d23 0x116c22e86208d27 0x191c23386268d2b 0x1a0415a46958d2a)))) (q (q (q (w 0x116c22f85c28d03 0x172423486468d2f 0x82c2cc46978d2e 0x5fc00a4699841e) (w 0x234056469b8172 0x1a7e0ca84568d3b 0x138c20582930809 0x9a4137830a8d43)) (q (w 0x1a961be83608d47 0x139c353c37d08e9 0xaf412246a988b6 0x602355c26904c6) (w 0x47c25d46ad8316 0x7f410d46af823a 0x1ace1e084028d63 0x19fa35ac2c30805))) (q (q (w 0x3841b846b785c6 0x17f42c280148d73 0x165c02d85ba8d77 0x1afe02780148d7b) (w 0x1b062cb85b90af2 0x165430586bf0b65 0x1b0e105821c8d7f 0x1b162eb848b0bc9)) (q (w 0x161e2ff85870029 0x1b1e31a83350c51 0x1b262ca860b0029 0x1b2e2f3857f0029) (w 0x15f62e8857d0029 0x912366c2590559 0x183a367c331065e 0x1872368c5a500b6))))) (q (q (q (q (w 0x12ea369c3370672 0x33c1aa8357040e 0xfdc27246d5819a 0x17a41fb859a8daf) (w 0x1b6e15d82448db3 0x16fa36ec5ef0bd2 0x18aa36fc5bd066a 0x52370c61f066a)) (q (w 0x12e22c4c2450b12 0x1952371c35506ae 0x12e2372c62908ba 0x1b9e12284530526) (w 0x15e62dc85790029 0x17ac2de81c10c4d 0x1bae07081ba8dd3 0x51a376c0f301a1))) (q (q (w 0x122425346ef80b6 0x187c2c280d08de3 0x19042ca80d08b0b 0x175422e85e28b2b) (w 0x2f427b84fe8de7 0x54019814a89ef 0x7cc0f7806f0352 0x110424144ff8206)) (q (w 0xd5c22286ec8deb 0x1bb605a8483090a 0x7da37bc357085d 0x14436546f9806a) (w 0x14402785a08df7 0x2d405c81ba8dfb 0x27404d85868dff 0x27402780ac8e03)))) (q (q (q (w 0x1bee37d85e88e07 0x1c16113822b0619 0x52383c2150b35 0xed2384c09d0136) (w 0x2b2385c49f0222 0x11642fa470d80b6 0x118c2fa470f8bee 0xf5c27247118bd6)) (q (w 0x1c56220842e8e27 0x17da38bc3470761 0xd0238cc4eb09ce 0xe243678245058a) (w 0x1c6e24184850896 0x11fa38ec2cf0649 0x13c42fb471f8882 0xdfc2d6472189da))) (q (q (w 0x89c13247238b56 0x180c1ec86048e4b 0xa0c15d82b08e4f 0xfdc00a824500a6) (w 0x3841fa83768e53 0x1cb6070814a8e57 0xacc1588265007a 0x15ca397c05307ee)) (q (w 0x1382398c1fd03f6 0x7ec2b547338912 0x7ec2f047358bba 0x43c0a547378ade) (w 0x17b416785f48e73 0x156410085b28e77 0x1cfe1f185e88e7b 0x8b41bc47418b36)))))) (q (q (q (q (q (w 0x126c39d4743844e 0x15dc2cf80148e77 0x17ac19a85ec8e8b 0x1c1437f80148e8f) (w 0x18341ef86208dff 0x17ec2c180148e93 0xd441ab842c8b07 0x1d3608781468e97)) (q (w 0xb54184474f80a6 0x1d4e05a80e88ea3 0x102420282710725 0x63c20f81848eab) (w 0x119c23086248eaf 0xd4c1ab84808eb3 0x1d760bc81b48eb7 0x1d7e08e81250769))) (q (q (w 0x1d861aa829307a9 0x5a23b1c43908e5 0x80410d47658236 0x74c06381d08ecf) (w 0x137c264866283a3 0x1da60b681da83a7 0x58a3b5c005013d 0x74c294476d81ea)) (q (w 0x1dc60b684188edf 0x1dce04580850029 0x7c23bac4c90d4d 0x13ca3bbc18b0322) (w 0x427c84f38a26 0x80410e44f9817a 0x1dee0a7812c8ef3 0x1c923bec1ff0de1)))) (q (q (q (w 0x8c159477f84d2 0x1e0e0e181a48f03 0x1dfe15a877f0561 0x1e1626f84c90d61) (w 0x87a3c3c1f90435 0x1e2e0a48789829a 0x1e360df81c10aa5 0x9123c7c1c308e5)) (q (w 0x35409847918582 0x1e4e03e80ac8263 0xd2605d83510691 0x1e5601c803b0771) (w 0x87a3cbc0d5025d 0xf041d847998382 0x1e760fd821a8f37 0x12e23cfc16d033d))) (q (q (w 0x70430447a18782 0xbac22947a38bce 0x12fc0cc84b88f4b 0x47409081468f4f) (w 0x1eae07781468f53 0x12fc25c819908a5 0x1ba60cd86e88f5b 0x100a3d7c2c10565)) (q (w 0x7e410e47b18702 0x1ed60e081d28f67 0x186a3dbc2ef097d 0xb0c1a047b98872) (w 0x137c26486648f77 0x16b40a7852e8ccb 0x1efe09381510f7b 0x1dd23dec6570f79))))) (q (q (q (q (w 0x10dc238477589ae 0x1f0e32b812e8f83 0x3b23e2c1c30bed 0x17ca3e3c3f707e6) (w 0x8405647c38f86 0xbb403d47c980ae 0x9120c9c0750326 0x1f3618b87cb8502)) (q (w 0xa8c1a087cf8626 0x93c18982448fa3 0x1f2a3e9c30d0612 0xc34184824f0626) (w 0x2b401d801500e2 0x17bc2f387d10fab 0x1f463a3808d0afe 0x17a43ebc3370bd9))) (q (q (w 0xc2a3e8c7d10fb3 0xc2a3edc317049e 0xb8c17283410542 0x1f763ed87d3048a) (w 0x179c3ee828d0fa1 0x1d1c3ec808d0bde 0xc3417187cc8fa3 0x843a380250616)) (q (w 0x17a42f785e70fa2 0x1a8c36e47cd8fae 0x1f342f38297055e 0xc2c18682e3003a) (w 0x1f640108747004a 0x1f7e19d83088fa3 0x3bc07986a10f85 0xaac2cd875309ca)))) (q (q (q (w 0x136c056804900b6 0x1f4c3e880d309be 0xc3412c85e70bde 0x1d1c04687d70bd2) (w 0x19c633887528d43 0x17a437d805b00de 0xfbc15847c3811a 0xaec35087c30fc3)) (q (w 0x179c18687d304b2 0x17a43e887cd0bde 0x1a863a3808d0fae 0x61416986dd0fc1) (w 0x1d4c06380f1036a 0x1c242f487db0f9a 0x1c437d85e70afe 0x2343eb87d10d42))) (q (q (w 0x6140da47c38e8e 0x5a423f80cb03aa 0xb4c17382c30722 0x1ca40a382b10626) (w 0x17bc3e180d707ee 0x1c242f487db0f9a 0x1b2c01c85e70afe 0x1f4435080710df6)) (q (w 0x1ca63a3808d0fae 0x1f0e1f982590569 0x1d1c03886fb0e52 0x1f5c2f487d10f9a) (w 0xfcc36647298d42 0x6d407880e90d9b 0x16c16a80730dba 0x1a8439480ad0df6))))))) (q (q (q (q (q (q (w 0x15fc2f3808d0fb6 0x17a43e887cd0e8e 0xafc36e46a18fae 0x157a36ec5e90bce) (w 0xdf4238472983fe 0xbc42fb84370386 0x3c40798079090a 0x15042f880eb018e)) (q (w 0x1f4c182808504b2 0x17bc2f384d70992 0xc4c35085b70afe 0xe43d547cd8e8e) (w 0x17cc19e87cc8fa3 0xaec14b86dd0586 0x8401283068f9b 0x1d1c36e83130f9a))) (q (q (w 0x9418647cd852e 0xba412247e38042 0x16c1fb82b08fcb 0x15fc3f4c0ed0fcf) (w 0x1d1c3e686cd0d42 0x7401282ae8fd7 0x1f643e687eb0fdb 0x1fae12782ac8f9b)) (q (w 0x1b343f3805701d9 0xcdc2f486dd0562 0x1a843a3857f0bda 0x15c37d47ef89c6) (w 0x1f4405646fb8bd2 0xc0c36580ed01d6 0x1bec15a802504b2 0xb542f683370bd2)))) (q (q (q (w 0x1d1c2bf84e30fde 0x13923e6c7cd0d42 0x9418547d18f8e 0x17a43e880210fdf) (w 0x15fc18985ed066e 0x1f363e686a10e8e 0x1b7436687ed0fd1 0x1a843a3857f0bd2)) (q (w 0x1e0c2fb47cd8f9a 0x1f363eb87cc8fa3 0x51c01e87730fa9 0x1d1c2bf85ef0bce) (w 0x3b407580ef0f9a 0x1a843a3857f04b2 0x11fc2fb47d5804a 0x1f623f4c4370872))) (q (q (w 0xfc407647d58faa 0x1a842bf87d506da 0xaa43ec40ed804a 0x1f2a076c7cd01da) (w 0x17a43b9830d05aa 0x3b42f785ed066e 0x15fc3e68037002a 0x1f6a154c7470bce)) (q (w 0x15fc2f382870ee6 0xaa411c87cd0e8e 0xc1a154c7cd006e 0xacc36e82d50626) (w 0x17b419b85e90f8e 0x3b435087470ee6 0x179c2bf80150552 0x1f5c2f487cd050a))))) (q (q (q (q (w 0x1f8c35b830a8553 0x1f343a385ef0bce 0xc1e154802101da 0x15042fb81c30ee9) (w 0x17cc187831906db 0xfcc1f4830b0be2 0x16dc3a383070566 0x8400e80ed0d42)) (q (w 0xe4a076c7d90552 0xaa6201840901ee 0xc1e18983170489 0x6f40e181b90b6d) (w 0x1ade12d830c8d43 0x1e0a3e3c7750be5 0x9123c1c4df09ae 0xa043ee47cd863e))) (q (q (w 0x179c2f683350bd6 0x3140ea47d58bde 0x1fc63b185f88fdb 0xeec25147f38bea) (w 0x1f563ea87d88feb 0xaec3ecc3070615 0xdb42db47f7855e 0x6ec2f9830f0632)) (q (w 0xab42f883e90682 0x1cc16a86dd0d9a 0x17ac3fb86fb01da 0x179c2f787d5066a) (w 0xc342f683370bd2 0xdb62f683350bd6 0x1a8c3fbc2e50489 0x17bc2f38291061a)))) (q (q (q (w 0x1a8435447f986da 0xcc42a085f70bf2 0x17cc18783070632 0xab42f883e90616) (w 0x179c2f487f90d9a 0xdb43ea80ed0bde 0x11521b6c7470fae 0x1aa623f8485032a)) (q (w 0x17dc26b84c908e5 0x10e424d85f48ff3 0x17e23fcc5f70ff2 0x13943fc87fb892e) (w 0xcdc2f4836d0556 0x3b42a085f70d42 0xac41f487c68ff3 0x15042fb86a10ff2))) (q (q (w 0x3b41a0830f0632 0xcdc2f486cd0be2 0x1f542f683350bd6 0x54c20485f28f8f) (w 0x91414a812f029a 0x136c19d830905ca 0x1f543f3859b09be 0x1243ed85e70bde)) (q (w 0xcd42f587c70a42 0x17b419b85e90556 0x1cc3ef47f986da 0x1fe406a85b70376) (w 0x1f9c2cd80ed0df6 0xcdc2f486cd0be2 0x1f542f683350bd6 0xcdc2f487e10f8e)))))) (q (q (q (q (q (w 0x5923e3c7d50bda 0x3f20b2c167018a 0x67c1b081bd06f6 0x6ec2db816d01aa) (w 0x136c26b80c7030a 0x91c076857f09be 0x3f62e685f506da 0x1a8423884390ff5)) (q (w 0xe4423f85f706fa 0x13942a0802d01fa 0x9a42f784d70992 0x1c242fa85f10be6) (w 0xe40a581650b36 0xa9c2f3857f002a 0xb0c076836d054a 0xb4c17380ad0f8e))) (q (q (w 0x96c18987d305aa 0x1b742f785e704b2 0x17a415d836d054e 0xb63eb87470f8e) (w 0x354016807d0f05 0x11fc1bd836081fb 0x166c06a80fd0bee 0xf4341814b05de)) (q (w 0x3b426d84d70562 0x1bec2a0808d0b6e 0xb42bf8773010a 0x17a412c85f1048e) (w 0xd042f385ef066e 0xdec24240fd8bda 0x135c0d28361037a 0x1f440b2c4df09b6)))) (q (q (q (w 0x17c407e86d901aa 0x137c26b824704b2 0x150404685b700fa 0x17b419b85e9005a) (w 0x59e06a878281fb 0xaba0cfc18b039d 0x1dcc2f480fd050a 0xcdc37d857f0bce)) (q (w 0x3f601685ed010a 0xc041838283055d 0x1dcc2f485ef01fa 0xcdc37d857f0bce) (w 0x3f601685ed010a 0x11fc24180fb0721 0x17c40b385f7054f 0xa1415a86d907e6))) (q (q (w 0x1f42f7830505ce 0x1bec2bf85e70ee6 0x150404685b7010a 0x1b7418982bf005a) (w 0xcdc2f480fd0586 0x1f40b2436d8bda 0x3dc2424165805a 0x52c082816901ea)) (q (w 0x3540b246838292 0x59607686830b36 0xcf403c87c105e1 0x52c0828169018e) (w 0xdf40b3859b0292 0x13240b285f70386 0xb403e80ed09ae 0x17cc36e85410df6))))) (q (q (q (q (w 0x1e619b85e90586 0x17c2076c1130295 0xc0c12c82a500f2 0x1b74189836d048e) (w 0x1dcc04285b701fa 0x17b419b85e9011a 0x1d1c016857f0bce 0x1e615f86da805b)) (q (w 0x3f61fb805b0569 0x5961f482c30559 0x1822152c49f075d 0xc642dc854302ce) (w 0xc14301807d011a 0x59e11383f30e0a 0x1d0c1b780f301cd 0x18240e187750c06))) (q (q (w 0xc3c18c85b90a86 0x16043828305011a 0x59c004822d044e 0x3f43a281650c0a) (w 0x89c2ff83350bfa 0x59e004800f0026 0xdb62c383350d75 0x522bfc6710375)) (q (w 0x59a29cc5430a72 0x18aa0b3c2290456 0x1412350c611066e 0x13ce118800109e6) (w 0x1b6e25a819908ad 0x1b7630c83370c65 0x160a05fc0bf0029 0x912384c587066e)))) (q (q (q (w 0xd5c3544747858e 0xcdc2dd478388fe 0xcdc2a447c18b7e 0xd0c21747c78a8a) (w 0x1f560bd81ba8fa3 0x1b4c30783350c19 0x1f7e0bd81f68faf 0x10dc25347e189c6)) (q (w 0x1fee17584b88ff3 0x1ff62d083390b45 0x1ffe2ea83350bad 0x200630e80990ac9) (w 0x200e26f84c9043d 0xfa4292814f0b41 0xcd431648058f7a 0xcd42d248078c42))) (q (q (w 0xcd42a448098b46 0xcb4254480b8a8e 0x188c19a862e901b 0x12d40cc8208901f) (w 0x204e13582609023 0x1b0a40ac2ef0859 0x130c10d481783f6 0xc6c23f481989a6)) (q (w 0x3ec241481b871e 0x124c317481d88fe 0x1c5e1f68716903f 0x2086043808f0029) (w 0x208e24e817b0869 0x6d21b5c36b0691 0x1164270482582e2 0x9ec13e84f2904f)))))))) (q (q (q (q (q (q (q (w 0x13ce18c830884f7 0x86a3b3c4eb0ecd 0x13c4270482989de 0x20b61bf840a9057) (w 0x1f323d6c4e30f59 0xb143a347cd863a 0x20be24d82dc8e8f 0x20c60c7819903dd)) (q (w 0x12e2419c49d09c9 0x9641864835892a 0x1eae3d5814a906f 0xcc158483987ee) (w 0xf8c270483b8076 0x20fe13c8328907b 0x210629d81c908e9 0xeba421c45b09c1))) (q (q (w 0x10ba422c281078e 0x122c2d2484782f6 0x212e04082f89093 0x1662426c07d05f1) (w 0xf042d9484f83e2 0x214627684e70b5a 0x1f7e24d81150fbd 0x214e06e838306e1)) (q (w 0x16b242ac24b05f1 0x126c27248578cd6 0x139242dc3ef10b3 0xdf432f485d87de) (w 0x16ac2d6866110bf 0x218e1fe847e90c3 0x1392432c1c308e9 0x21a62168867872e)))) (q (q (q (w 0x1a6a435c48b09c1 0xb241a0486d822a 0x21c627283e510df 0x8fc24d82eb05de) (w 0x21ce42d849b10d2 0x21d60c0800b022d 0x138243bc34310c1 0x215c2d5487988ce)) (q (w 0x21ee3b3855890af 0x21f60ff809903b5 0x21fe18280230611 0x1682440c8670869) (w 0x221643088838496 0x221e158801f0559 0x197a444c85f0b61 0xc443c7488b848e))) (q (q (w 0x223601182b48f1f 0xc12447c3110a75 0x992448c87f04c6 0x45a132c2ad110e) (w 0xa9a449c03510da 0x108c44488958632 0x15dc44983b90686 0x16b424d859f0b52)) (q (w 0x108e1f786610b56 0x2224449c3190681 0x91c21184350686 0xab4158888704ca) (w 0x16b424d859f07de 0x165a211c6610b56 0x1a642cd484b9096 0x5ec44bc4e11113))))) (q (q (q (q (w 0x92c29d884b1133 0xd042d1830f08ce 0x16a40c784571126 0xcdc2d9848b09d2) (w 0x16ac2d6849b10d2 0xf2c21185a10cc2 0xf1c1e182950526 0x16a42cf8245051e)) (q (w 0x843a9442390e6 0x2202425c1b3036a 0x108e2d2849b0846 0x9406e886d10e9) (w 0x115c1c3836f06e2 0x10d41dc818f01a2 0x108c1a383ed085a 0x91414783c70796))) (q (q (w 0x167c2d4857710e6 0x7f40ec43cb8936 0x108e17382a683b3 0x992434c24b05e9) (w 0xa4c1a0486d87de 0xc641228873852a 0xc3c17a487585a6 0xb2c14a82930682)) (q (w 0x22061f787fd0b46 0x226e12287cd0845 0x119c1f788831101 0x1ff443448818b46) (w 0xc3c44082650b42 0xa3c14a82930682 0x168c23382cb1136 0x16a42cf83cb10ea)))) (q (q (q (w 0x218c1a048758b56 0x9143e682e705ca 0x167c2d488750786 0x10dc33548758796) (w 0x165a440c5b10cd7 0x10bc44c886590ca 0x169429d83371102 0x16c41be845b1092)) (q (w 0x1684440c30f0b66 0x126c1cb83ef0682 0xa541e385b110a2 0x144c28248518526) (w 0x1392118c2310a16 0x16b4330849b10a2 0xbd2282c5ab10ea 0x168429d824b0622))) (q (q (w 0x1394285c45b07de 0x91416988090b46 0x126c2cf85a90a0a 0x21d42d883cb0596) (w 0xf9427243cb8b56 0xf2e24d83cb0a0b 0x6d2289c0f50371 0xfb442c485180da)) (q (w 0x12121e5c3cb10eb 0x220e1c3837101e2 0x10ba44cc0dd06e1 0x98244ec44502e6) (w 0x227e1b78371004a 0xde2450c25d06f1 0x11fa33dc36f0cf6 0xb9c23f48a386fe)))))) (q (q (q (q (q (w 0x229e0498324914b 0x2242454c4411069 0x167c24d831910ba 0x73437681b29157) (w 0x1b3c45446ed81a2 0x167c2d484e90b66 0x1e41408264915b 0x166a457c24507de)) (q (w 0x198427048b18e7a 0x122c2d584671167 0x22d4336859a916b 0x167c45787fd0b46) (w 0x16b445688ab0b52 0x22a245ac5a50796 0x22d445bc5b30662 0xf2c2d4859f048a))) (q (q (w 0x22e60798390916b 0x22b445948bb890a 0x16ac23383cb0b5a 0x22c43fc48b38916) (w 0x22b4444817b0862 0x126c25083cb0b5a 0x22f619685589163 0x1ff445a88b31162)) (q (w 0x168c2d4859f115e 0x22dc2d2848b1156 0xf2c2d4859f048a 0xab41a1888a9157) (w 0xfbc14082bb075e 0x16b41be86610936 0x63c22b488b8b56 0x16c2458c42d086a)))) (q (q (q (w 0x1284458834310c2 0x2192430c5a90936 0x2184123830d011a 0x16c41be845b09da) (w 0xc3c29d85ab0b5a 0x9141e5888b1122 0x22ac2d885a90b3e 0x197e125865e90c3)) (q (w 0x19842cf88af0b42 0x16ac2d685b106fa 0x22ac25088b10686 0x21842d185a90936) (w 0x2244187846e90c3 0x1b3c41a843710ba 0x16a42cf83cb0936 0x16c41be845b09da))) (q (q (w 0x16cc2d585ad1156 0x13b4237486590c2 0x16c4445c37d08b6 0x223e2d185b1111e) (w 0x223a459c6570439 0x21943678835086e 0x16ac1e588610b66 0x16b445585a90b3e)) (q (w 0x219643c85a290c3 0x216243cc3191121 0x2186430888f87ca 0x16a43e68505054d) (w 0x2184221823f0b3e 0x92c1ae48ab8936 0x22de1f282a8916b 0xfbc3dd8877075d))))) (q (q (q (q (w 0xc1444882470542 0x11ba150c3410b3e 0x16b429d837d0622 0x168c272845b07ca) (w 0x16c41e5849b0542 0xbac21b85ab1156 0x2182150c86105de 0xf9444248778626)) (q (w 0x10b41a185ab07de 0x21dc2d184e50936 0x126c15088ab0b62 0x168c1be865e90ef) (w 0xf942d088910b5a 0x16ac2cf83d707de 0x10b41a188ab0b62 0x139443b849b0542))) (q (q (w 0xc4c44842a18936 0x1a640bd866c8cbf 0xebc01e828690ef 0x23433648858762) (w 0x111c1978834917f 0xa8427385b31183 0xf2c43088ab0b62 0x218636788348543)) (q (w 0x1392455c2590609 0x126c15088c387da 0x23161bf84028543 0x16842d28337114d) (w 0x231e27484e0914f 0x7dc2ac832d114d 0x13a444b85a50916 0xcdc2d5845b0b5a)))) (q (q (q (w 0x126c2d2848b0b42 0x16cc1f783d70596 0x167c1e5842110c2 0x10ac1d383e50b52) (w 0x119c43448978542 0x225418785a30ffa 0x108444b85b1054e 0x16ac15082cb0b52)) (q (w 0x1ff61f283ef0b42 0x8fc44d850b0b61 0xa84165859f0b52 0xfbc2d0833707ca) (w 0x20440f8450b8b56 0x204624d88890216 0x6d40dd80f101d1 0x225e02e80ac81d3))) (q (q (w 0x2c036889b80e2 0x167c28582db000a 0xfbc2d185a50542 0x16b425088808a17) (w 0x72441448818b56 0x16cc33588609193 0xd042d8830f1102 0xedc146828b1126)) (q (w 0xf5c2d583cb0936 0x16843fe83e50b5a 0x142c169824507de 0x19ae2d4859f0542) (w 0x220627088770b35 0xcc42d9848b07ae 0x109444a85b108b6 0x167c16982450b56))))))) (q (q (q (q (q (q (w 0x2042465c5a50b52 0x122c19582cb114e 0x232c21783310b66 0x16842d283370cd6) (w 0x1ff424d83e507de 0xa8428582d3048a 0x3a2408c5a90b3e 0x3a618581bb004a)) (q (w 0x13842348597011a 0xf5c2d585771022 0x91419885b30916 0x232c2d4859f05a6) (w 0x16842d283370a16 0x204615083e507de 0xc3c18c88570b61 0x10bc21b8811114f))) (q (q (w 0x1ff41f2849b1196 0xfbc2d085a5066e 0x2202408c2a10a16 0x16c4245845b066e) (w 0x109443088950b66 0x167c2d283d70b56 0x940dd48818b52 0x1dcc2cd830b0cda)) (q (w 0x15dc4448115002a 0x91c14e47738b3e 0x208408686ec9197 0x16c42cb844501d2) (w 0x16a42bb845b08d2 0x87a074c5ab0b3e 0xf5c270410d837e 0x7e4459859a8aef)))) (q (q (q (w 0x15dc24585b3097e 0x16b424d877301d2 0x16842d2833707ca 0x10bc21b88a707de) (w 0xb5c33588111102 0xa841e5849b0a16 0x1ff41f785a107ca 0x22b427685b081d3)) (q (w 0xf2c1f285ad01d2 0x8b41a440e990b2 0xd26113836a8543 0x39a0c2c0b90309) (w 0x8ac16d40e7816a 0xdae1ab845285b7 0x99a1e5c35708a9 0x89c1304267844e))) (q (q (w 0x60e05c818284c3 0x45a16ec22b05b9 0x8a41434117816e 0xb6611582d8850f) (w 0x3aa16fc22b05bd 0x89c13140eb816a 0x11461ab845084c7 0x1a7a0c0c0b90301)) (q (w 0xd5c22b445386ae 0x115e114867e88ab 0xe521c8c3530721 0xd541ea439586a6) (w 0xe4e1a9839287ab 0x1d5a285c0b90d59 0xd5c3d245778172 0x19fe11388128cd7))))) (q (q (q (q (w 0x1b6a34fc49b0e2d 0x8ac41746ad85de 0x2c605881008db7 0x9fa080c34f087d) (w 0xd3c21e427f8446 0xefe1a683be869f 0x1d3a059c0b30689 0x13c076434587ee)) (q (w 0x10f611386aa81db 0x1f4a21fc00f0e5d 0x88c13d46ab8e0a 0x9ee24583228447) (w 0x1c6a27fc0c109fd 0x13ac39946ed8eb6 0x1c6e38287dc8e2f 0x1b9a397c46b09c1))) (q (q (w 0x13c34146e78dc6 0x627a80008d07 0x2f227ac4fb0179 0x144427a40bd89fa) (w 0x6284800089eb 0x5227dc5030a01 0x30c00a40b5816a 0x2ee05d80148187)) (q (w 0x5205bc0b70029 0x30400a40b98172 0x13f62c580148183 0x52280c5910029) (w 0x155c00a45038b1a 0x14462c980148a13 0x34200ac5190029 0x340684007800e)))) (q (q (q (w 0x4600880d0801b 0x2ca068c58101a1 0x1ab2059c34b044a 0x8b405d422586ae) (w 0x34630080d08177 0x13f2076c3f101d9 0x181c28044fd8c06 0x140e30285028a03)) (q (w 0x1442284c5610a11 0x148c00a45118c12 0x146622f8674802b 0x165a21fc003087d) (w 0xc3c42041b7836e 0x155e12382ac8a47 0x11fa074c87501d1 0x6ac285458187f6))) (q (q (w 0x163624a84e48b17 0x2e22c8c01d0375 0x15622c9c00d000e 0x180619583250132) (w 0x166a33ac2950811 0x1b42bf46ad89d6 0x11a42704733800a 0x7f4361474f8b2e)) (q (w 0x16c4277859a8eaf 0x1e961e682a88ee7 0x10d23e9c2e51029 0x13923eec42f05ce) (w 0xfcc27247fd87ce 0x168419b85a49023 0x205639e821c9027 0x2ea406c1ff1019)))))) (q (q (q (q (q (w 0x1382410c0890106 0x195c337482f890e 0x1b416d48418a76 0x229e03982da9103) (w 0x872456c7890811 0x1c3a248b383fa 0x10c2466c00d0022 0x72423948cf8596)) (q (w 0x1e763ce859891a3 0x6d23e8c16b0fa1 0x20a2469c17d0106 0xc3246ac4bf03f2) (w 0x1cf425348d784be 0x93414e48d98b36 0x88a025c3df0096 0xcac46c424d85a2))) (q (q (w 0x16bc21c85a5091e 0x91419785b301d2 0x1392168c59f0b52 0xb442d848d987d2) (w 0x236e1a1841685a3 0x91417782e9054d 0x230c168859f0b52 0x127c2cc48dd8a0a)) (q (w 0x238604c832491bf 0x1022471c48f09c1 0x86c2cd48e5878a 0x127c2cc888903fe) (w 0x156419785b3037a 0x237417782d10906 0x167c2d4824505d2 0x237614282b085a3)))) (q (q (q (w 0xb22473c16b0835 0x23a6168834110ba 0x123c1968201094d 0x1d12476c43911d7) (w 0x166a477c0890106 0xf52475c43911d6 0xf6c27048f1823e 0x23d6046830a91e7)) (q (w 0x2d242bc43910ad 0x11643b148f7803a 0x12f40fc82208ec7 0x72432b87630b66) (w 0x12f247cc5ad0b36 0x72435347878f0e 0xbac47c853a91f7 0x16a412288e9061e))) (q (q (w 0x16bc2d882d10b3e 0x72443d48e981d2 0x21a6167886890f7 0x87a474c50511d1) (w 0x116447948f9837a 0x23fe24884e091fb 0x1e72480c49f1111 0x240443d85b30932)) (q (w 0x166c2ac853b0392 0x1df23cec5b111d2 0x804464477d865a 0x232647985ac90f7) (w 0xc74168885d10e1 0x1e742cf85a9048a 0x23a61fd88a490e3 0x16a4122831d10dd))))) (q (q (q (q (w 0x23ce3ce82d10b3e 0x20be4388901105d 0x12140de86b10b35 0xf7c41746b186fe) (w 0x166435885ab08c2 0x168407485af093e 0xc7443888f31202 0x1e742cf85a9048a)) (q (w 0x20be24b85b28d63 0x22ca358c8710d62 0x237c2d6859b0cae 0x1ac43dd882f1202) (w 0x91418e82d110e2 0x1ac63ce859f0b52 0x12642cc81fb0439 0x166c32b885d102a))) (q (q (w 0x1eec2d684df0ab2 0x1e743588813063a 0x167c2d4824505a2 0x1ac6039873285a3) (w 0x23ac2d9473385ba 0x16a42cf86cf0ab2 0x1e7607485af0b4a 0x1b9a40ac199097d)) (q (w 0x156447585b30f4e 0xb4411f859f0526 0x1b9e07485af0b62 0xd023d3c19906d5) (w 0x16942d8879d0dce 0x20bc47585588dcf 0x16bc2d885a50dce 0x7c18646e781d2)))) (q (q (q (w 0x1a3e34784028f3b 0x1a3a417c8fd0b59 0x21c621c84590786 0x1e9e25c87a7097d) (w 0x2332459c28d075d 0xba43fd48cd8b52 0x24c04c884e8ff7 0x237e46185aa909f)) (q (w 0xc2c182806d05b9 0xefa47ec25511e7 0xd0c20c43bf8a1a 0x240612a836e8a1b) (w 0x240e13682690805 0x241620482710809 0x22c2334c3ed0cd1 0xeba483c49b068e))) (q (q (w 0x242e1f68909868e 0x125422382d30859 0x1126224842e888f 0x235a359c3e50d65) (w 0x9b41b848d7811e 0x1f84419490d86f2 0x242414688848fc3 0x97c1854909868e)) (q (w 0x24460c68182921f 0x24560fb891383e6 0xc1248bc2570489 0x9cc35949199206) (w 0xf0448c891b84de 0x108425d491987ca 0x1bc0da491d910a 0x72439e821a923f))))))))) (q (q (q (q (q (q (q (q (w 0x24862d8859b0a76 0xee4152810b07a9 0x249608581f29247 0xd0416382c505a1) (w 0x8ec13488f2924f 0x23f611d88fc9253 0x24ae11c823b0665 0x100c1bd85230b35)) (q (w 0x24842d483cd0f5a 0x16bc11f85b108b2 0x1b9c247882f067e 0x16c42d782d10b4a) (w 0x248448d89268a47 0x1b9c42085ac8dcf 0x148e29185b10b36 0x2214373c3810541))) (q (q (w 0x125c1e083e50d66 0x169424788c9105f 0x148c3678331067a 0x248414b85a90b3e) (w 0x148e2d885af08b2 0x11d2420c17b0365 0x814466492d837a 0x87c28287bc925f)) (q (w 0x16c429d859b0392 0x148e4908523092a 0x86a498c7bd043d 0xa544784933837a) (w 0x243a478c3af0772 0x22c18549358116 0x24e612b830a926f 0xdc41b7802501cd)))) (q (q (q (w 0x6e40c581849277 0x224072893d8376 0xc2c02488ca927f 0xb8c22b4941815a) (w 0x250e1e183ae88af 0x9124a2c3890489 0xdba18ac31b062a 0xe144804947870a)) (q (w 0x243e047890e9203 0x25261b7826b113d 0x228c4a5c2ef0d51 0xa4432d494d86fe) (w 0xe24354465b85d2 0x1fdc448494f8476 0x254e1e1840292a3 0x12024aac0f51199))) (q (q (w 0x12fa4abc44d0396 0x60a4acc3c9040a 0x256e0f781f300de 0x237a4aec3ed0541) (w 0x238c2d7495f88c2 0x5e40dd49618b4a 0x25960e5848292c7 0x105c46683431105)) (q (w 0x12124b3c437089a 0x25ae1c38969839a 0x12124b6c4971185 0xf941c5840501ea) (w 0x46c0b1496f8782 0x25ce195892692e3 0xa942cc8601124d 0xa844b9832304f2))))) (q (q (q (q (w 0x8fc1e186a906fe 0x16a41f2894f05a2 0x16bc1678523091e 0x8fc16849738b4a) (w 0x25cc46449758476 0x16942d78463091e 0xf7c1ed87229193 0xebc00286da8e47)) (q (w 0xa34150887904c6 0xf94493837f0786 0x9b416889750b3e 0xa2c1468892924f) (w 0x166c32b875692e7 0xfb41b282a50b32 0xa5c49385ad0b66 0x9b4168887312e6))) (q (q (w 0x25d42d486a911e6 0x25de29188c90b46 0x25e61c880c70795 0x9b44938977112a) (w 0x23242d186a911e6 0x25d429182970b52 0x4741a183b09193 0x12e421b8967082e)) (q (w 0xb4436783c7097e 0xfb424b85a90b3e 0xf241a18884924f 0x11fc21b8967082e) (w 0xfb44938239070a 0x148c24782970b3e 0xb3c23188c9092e 0x165a442c5a50b5e)))) (q (q (q (w 0x72c493c53b0102 0x23324b3c44d0906 0xf1c1e482d1071e 0x5ac0ce81b692ef) (w 0x1f421b84790836 0x9e41db419d81a6 0xcac46683230d5e 0x25dc0ce84b9103a)) (q (w 0x118c24b848f12ce 0x118c1bd8361059e 0x6de0e68926833b 0x16641db8099107d) (w 0x12fc4ac811d0ab2 0x156241fc3c9092e 0xcac25a8325109e 0x5ac0db88cd107e))) (q (q (w 0x11fc24284370836 0x118c24b848f12ce 0x92c17d819d059e 0x22142d582a107be) (w 0x16bc2d28463059e 0xeba0cec8c90a46 0x11842d583ed06ca 0xb441e3897309c2)) (q (w 0x16bc247872304da 0x169447988c9092e 0x148c0ce85a312ea 0x6de3a386b2833b) (w 0x6dc2d683db12c1 0x16a44ba88c9033a 0x232424b895f0b3e 0xb34126419d8b5e)))))) (q (q (q (q (q (w 0x10ec0328222849b 0x9342478417083a 0x88e24f84e480cb 0x1392126c1790e89) (w 0x118443442cd892e 0x2cc21d8230882f 0x6d40b5841d0836 0x1f404082490b2e)) (q (w 0x11f420b82f705ea 0xc3c247859d0b4e 0x167c2d487cd0512 0x168c16784630a76) (w 0x16bc0ce85230632 0x92403240b38b4a 0xbd4191832500fe 0xb3c231848f05ee))) (q (q (w 0x1fe3a3895280cb 0x25241a188bd00c9 0xa5c2ba85a707da 0x168c29d859f061e) (w 0x16bc0ce85230632 0x2522032c0b30b4a 0x12e421b847711b6 0x16cc24b83c70d9e)) (q (w 0x123c14b83ed00ca 0x167c2d487cd063e 0x105c2d582cf08c6 0x67418783190b46) (w 0x19629185af0b4a 0x7c2059c44512c9 0x5dc218419d82f6 0xf144aa4231888a)))) (q (q (q (w 0x9261f284030816 0x24ba144c3cf0975 0x23d42cb443b8322 0x15d623384690b46) (w 0x10ba2cec3331125 0x1922d3c42d114e 0xfb4480483f8936 0xc7c2ba484f868e)) (q (w 0x15d6074884f0b56 0x25d42ba82690b39 0x148c03280e90472 0x168c23388de8aeb) (w 0xf6c270883f0aea 0x9222bac5b31092 0xe2423f8485088a 0x167c2ba85ad0e8e))) (q (q (w 0x3a418f89750b52 0x23d2124c52300ca 0x11042bac47f04da 0x194074831f0492) (w 0x16ac391874f0a46 0xc7c220847f070a 0x924291806501d2 0xe142d5872310ca)) (q (w 0x3a418f844108fe 0x1676124852300ca 0x25dc0c58867085d 0x124c2cc843b0976) (w 0x207424184950b3a 0xc7c220847f0b4a 0x924291806501d2 0x92613c855680cb))))) (q (q (q (q (w 0xecc08d8035022d 0x19841e18409054a 0xfbc36682b10542 0x92419145238502) (w 0x9641b7424985ea 0xb3c17a455787e6 0x1c8e21b86f08b3b 0x45a3a7c0850ea1)) (q (w 0x113c241483f823e 0x96c33e830a9093 0x8ec22582a68cfb 0x21961eb82cc909f) (w 0x7c2434c2e70489 0xf1c3d3488580d6 0x23ca453c497048a 0xac245ec23b049e))) (q (q (w 0xa044a148c9806a 0x10e437848df87de 0x55c0ad84f691eb 0x56e00e80e682af) (w 0xc22480c26d0559 0x100a493c2d7010e 0xfa41bf86cd051e 0xa04156492f857a)) (q (w 0x1e4615e87909287 0xc223f5c2c10fd5 0xa04436494985ae 0x9e413d486d8472) (w 0x246c3fd824484f7 0xa343fb47fb8782 0x254e1c2847e8fef 0x22824aac16b0839)))) (q (q (q (w 0x9741bb48a181ca 0xb8c16e495f81ca 0xc2c03688aa92c3 0x9cc33d496584b2) (w 0x10dc20d496786de 0x8fc1e687a692ef 0xfcc12889468f4f 0x25ee07780e6928f)) (q (w 0xc124bec2cf05ed 0x5924bfc24f05ae 0xaa442b4981848e 0x1e418c82590b62) (w 0x16a403285a112ea 0x92242bc30f0b3e 0x9262d182cf08c6 0x10e44a187f510ad))) (q (q (w 0xc6418b83070b62 0x1942d0897500f2 0xcb4244859f0b52 0x9242ac85b30b4a) (w 0x16844ba8079061e 0x12242cf85a900ca 0x15642d985a5065a 0x103c29188e28493)) (q (w 0x1e436685ab08c2 0x16842cf85a912ea 0xccc14685a500ca 0x25d403c82490682) (w 0x1942d0859f0b52 0xa9430085988a47 0x23ac2d886a906ca 0x9941568873081e))))))) (q (q (q (q (q (q (w 0xd04199828d0472 0x16a44ba80790492 0xb3c03285a10b3e 0x15642d985a50912) (w 0x2482124c5230b46 0x1e41998341063e 0x16a403285a112ea 0x16bc07482390b3e)) (q (w 0x1942d083ef0492 0xd9618885b08493 0x922291c6cf114d 0x1942d083ef059a) (w 0x926258847e80cb 0x1b3c300c3890806 0x113424147f58682 0x229e177824490af))) (q (q (w 0x1ab62d986ad00c9 0x194471c4f10b35 0x248620b85aa91d7 0x24824c1c8eb0b59) (w 0x168c2d7840306fe 0x1f3418c80e9079a 0x16a42cf830f063e 0x16942d4859f0fea)) (q (w 0x1ab403287730b42 0x125c25c47f59306 0x1d1c225832f07fa 0x112c23f85a90b3e) (w 0x1dcc2d4859f0e8e 0x1ab44c187f5067e 0xf942d643fd80ca 0x16b21fec3fd11d6)))) (q (q (q (w 0x4840b147f591c6 0x100c07b84770982 0x16b41f483cd0812 0x1b3c15d859b09e2) (w 0x16a42cf831f0f9a 0x1dcc35683fd00ca 0xfa430048e380ca 0xff42cd84f10b5a)) (q (w 0xd042cf85a90d9e 0x1dcc356806511c6 0xb0c3fa460180ca 0x1961fe80650c02) (w 0x12021fec2eb0795 0x20c0c246018332 0x11d2356c1b30372 0xe523b9c4d90996))) (q (q (w 0x19ea3fac27301ee 0x1b405a48e3868e 0x96c18548eb8042 0x260e08781f29243) (w 0x26161ed83dd0d79 0x7da4c3c1c90b91 0xe405b49898222 0x26361a383b89317)) (q (w 0x1a024c7c2b30b75 0x1adc12d830b05c6 0x264e08a81f69323 0x23fa4cac1510439) (w 0x6340fb48ff88c2 0xffc159499783e6 0xf6c4c2898e87ff 0x234429e498f87ae))))) (q (q (q (q (w 0x1354263830f0b6e 0x172c18f85c90872 0x9bc1ed85c50d66 0xf7c2e186690b8e) (w 0x1ff2468c27304d6 0x4dc4bd4999892a 0xf8435e497b803a 0x25ec1ce83730b86)) (q (w 0xf5c156840b0806 0x26142e243738b76 0x23442dd868106e6 0x8ec139826b04de) (w 0xdce1eb85c10b72 0x128e26784c70945 0x10e4251832d0ab5 0x171c1dd83c10b96))) (q (q (w 0x128c21c868e8947 0xf5c263830f0947 0x125c2e585c709aa 0xc642e4468f8a0a) (w 0xf7c2dd468f8d1e 0xdfc2e1886d0d7b 0x16e418e87cd00fe 0x1a3e34783d70b82)) (q (w 0x172c34784a30b91 0x131c1878505092e 0x16fc2e384d507ae 0xbac171842c8947) (w 0x16ec42d84a28d1f 0x165a468c5c307be 0x1a7c2dd813307c6 0x9141e188df0812)))) (q (q (q (w 0x23441a383790d1e 0x17042dc84a30936 0x1712251c37307ae 0x128e19f84a3131e) (w 0x1d5a2cbc11103e5 0xd1c34748d1829e 0x26160af814692f7 0x52a4c7c0530569)) (q (w 0x16724cdc83901d6 0x13542518247061e 0x16742de499d89b6 0xc3c2e18259133f) (w 0x128c12384db09aa 0x26862df849b0b8e 0x21b41e183190551 0x26742de49a38586))) (q (q (w 0x17042dc89a3060e 0x126c2e3837307ae 0xf642e283590b7e 0x52a1b9c7131342) (w 0x103c1a4499d804a 0x268e24c84be9343 0x269618e807f0f99 0xf5c2e085b906fe)) (q (w 0xf6c2e283df0b86 0x1e824d3c3730b76 0x3641b849a9892e 0xe8e1d184e49357) (w 0x131c18782c510e1 0x17144d385c907ae 0x171c24b85cb07b6 0xdce1b985bb0936)))))) (q (q (q (q (q (w 0x16fc1b98307133d 0x17042dc849b0b8e 0x91c26d84d5061e 0xaca1b9c7130946) (w 0xb8c44044a380b6 0x27404d85788e27 0xec4147828690e3 0x5fc0f848818772)) (q (w 0x269e07980ea933f 0x7ba4d6c0d90289 0x10224d7c1f300de 0xa5415449b18242) (w 0x25f6231897c9367 0x11fa4dac0f9005d 0x25e4153494b9296 0x63c0c149798d52))) (q (q (w 0x26e60e4868a936f 0x23ae18288eb0615 0x6ea4ddc1bf03a5 0x6fc10d49bd92aa) (w 0x270626f84c9137f 0x4844e1c18d0411 0x27060fd89c0938b 0x1adc4e3c9610615)) (q (w 0x1ac05c49c984b6 0x10b40c781809397 0x115c18549cd886a 0x96c35b80fd0566) (w 0x273e135826288af 0x1d5a4e8c30d0612 0xfac0a349d382ba 0x275e07081b893ab)))) (q (q (q (w 0x52a4ecc1c90ee9 0x3f24edc0b7016a 0x115a4eec2270452 0x115e1fb805b0116) (w 0xac412c803d1335 0x4324efc3f70566 0x39a4f0c4df0992 0x39e1b7837901e6)) (q (w 0x10f4154828f0561 0x278e0a78816887b 0x96c35b82e30615 0xee441f83ae93cb) (w 0x151c0428538907f 0x27a612c837893cf 0x6d24f5c25901cd 0x1d4c06380f1030a))) (q (q (w 0x271c18649ed927a 0xd8e1a1836293df 0xb724f8c3ef0599 0x1adc4f2800510b6) (w 0x27961f782228d6f 0x4324f9c75b0c7d 0x155c31b49f582a2 0xc2a4fbc35106a6)) (q (w 0x27e6201890304e6 0x27ee139826d0615 0x73a4fec04d025d 0x27fe241881d0322) (w 0xc34184801f139d 0x7400f8378939f 0x280e0a8812c9403 0x281604480830d75))))) (q (q (q (q (w 0x281e001800b0121 0x272a504ca050159 0x282e0dc81b30112 0x1eba506c2011051) (w 0xdc2129c3e904a6 0xb0439247af86fe 0x14a44dd880a941f 0x8724ddc335005a)) (q (w 0xb40fd8a11829e 0x5e43ff85290ace 0x137c2648083036a 0xf4e1e984be9427) (w 0x6d404f81e910b9 0x284c2c380210f92 0x1f5c4dd85bf1416 0x18ca3e4c3350bfe))) (q (q (w 0x7240e949bb8cde 0x285633185289427 0xdb6044808306d9 0x285e31884390c69) (w 0x1f240de8a150059 0x1f2619a84df0992 0xfbc50ac2850efd 0x1c941574a198006)) (q (w 0x1b843e6831f0506 0xabe3eb80510006 0x53c26f84c911f1 0x286e01683350a52) (w 0x1dbe01683350edd 0x286250ec26d0e49 0x28863eb8a1f80a2 0x120c22587790c69)))) (q (q (q (w 0x137c2648079067e 0xbbc1a04a238bfe 0xa0c12287cd0906 0xfcc1c28a230562) (w 0x1dbc0e486331442 0x1f2402885ff0dc2 0x53c40585670fae 0x286c01683350a52)) (q (w 0xa0c1f982b08edf 0x121419f87cd055e 0x14419a85ff0dc2 0x1dbc50d87d70f92) (w 0x14a4405814f1376 0xcd426f84c9005a 0x1dbe1358724855f 0x6fc3e4c4df0ecd))) (q (q (w 0xb4405836d0dbe 0x1ffa50dc3350ace 0xcd42b384991382 0x1b1c272880b005a) (w 0xfdc1b686df1436 0xdb615787d71012 0x1ffc38080250f15 0x137c26481bf1382)) (q (w 0xacc405802d0ace 0xdb405687d707ee 0x202436983350da2 0x79c0dd478b855e) (w 0x94510c14b1437 0x2b41fb82b30e02 0x132433c821a9447 0xb43ff81fb09be)))))))) (q (q (q (q (q (q (q (w 0x288c04f806f0ace 0x2b43eb878b0b7e 0x1b4c19a86d106da 0x203a1b6c2af1012) (w 0x18cc481831111f6 0x13942428333095e 0x287411d826b0682 0x6b4070843f100e)) (q (w 0xf4056814b140e 0xdb4001803b0506 0x135c26482b10566 0x20241fb86d30da2) (w 0xb419a87d7055e 0x132433742839016 0x23e4242436d89be 0xe441b686330cf3))) (q (q (w 0x27842df80d701c2 0xabc40484df0992 0x57419f82bf1016 0x1f5c14182c3101e) (w 0x1e2e01683350a52 0x3dc07a833f0909 0xb0c0a5811b02d2 0xfdc3c581490506)) (q (w 0xabc36887d71012 0x5744dd86d3066a 0x202c14182c3101e 0x132419a802d0a52) (w 0x13e2141c7d709be 0x282021c043008a 0x211a022c09500ee 0x100a03bc4990882)))) (q (q (q (w 0x2861f480958712 0x6341db81e10301 0xf1c41a84bb051a 0x8ac18a85a68303) (w 0x10bc21680730302 0x27ca0c0c68f0882 0x60406780c9039e 0x81425d418188da)) (q (w 0x62c1a985930792 0x120c40e847f0a16 0x10b411580730302 0xee20c0c441085e) (w 0xa72147c3b1051e 0x1c1c2db42af8496 0xc642d344f98cda 0x32c08b450b8d1e))) (q (q (w 0xf941e283b08cdb 0x1b46278864e8d1f 0x120a369c3330681 0x67e217881d033e) (w 0x12340ec450b8a16 0x34003850083b3 0x1c2be47078c7a 0x161a3c5c5db001a)) (q (w 0x3aa3ffc00d000e 0x201e0a3814307ea 0x203e26f84d3064d 0x1c05b80b50289) (w 0x23da41ac0d1001a 0x23de0a381450066 0x7ca3c5c0110f15 0x26bc47b49bb813a))))) (q (q (q (q (w 0x20d6008883493c3 0x13fa4f0c9e103e5 0xb3c20d44ff8242 0x281e17282dc93e7) (w 0x1c00680110d95 0x1f742294a238bde 0x1543654453885e 0x289e1f58144944b)) (q (w 0x30a514c09b0159 0x6ea515c04f00aa 0x13c5124a2d80de 0x41402a80b6944b) (w 0x57c51383eb0292 0x1f5420d85f4945f 0x1b2a20dc4d909a6 0x7c2518c09b013a))) (q (q (w 0x1732519c1f7023a 0x3942cd8a310426 0x28c42e64a3581c2 0x13e42db80e30422) (w 0x1a442e64a35946a 0x28de48682608d23 0x17aa51cc34706f1 0xdc251dc5f10496)) (q (w 0x6440f74a3d868e 0x3d40788144947f 0x256e102895a9483 0x52a1b5c7b706d5) (w 0xf241d847b7820e 0x40c3d481f29487 0x28fe0c58a3e948b 0x291e07a80f10285)))) (q (q (q (w 0x1d521b5c36b08a1 0x42228c0cd078a 0x15fa524c09b0bb6 0xc640ea4a4b946a) (w 0x1aac189843c949b 0x178c47d85df087b 0x14fc2ee8a490396 0x1364265820b0bb6)) (q (w 0x98c1fb830f01e2 0x9ac03781bb01c2 0x234038830d0612 0x98c1fb843c9493) (w 0x10f6186830904d6 0x10f4527c6a70be5 0x17bc51181cb0bee 0x13642658a490be2))) (q (q (w 0xc2418780f1037a 0x1bc0dd80e100e2 0x32c526443d811a 0x1bc0dd80f1087a) (w 0x23437f80710612 0x292634c8a4a887b 0x1bfc03781bb087a 0x38402e443d811a)) (q (w 0x10f2528c9cf1497 0x234524443d814e 0x294e0e58a229493 0x2956449871f0665) (w 0xb741f8858d0da5 0x98c11c823b04d2 0x3844e8800b0616 0x10f404681a91492)))))) (q (q (q (q (q (w 0xfc436d84e494af 0x2c4e88a5705c6 0x2924070808d087a 0x108c03c46db8352) (w 0x5a406580cd03aa 0x23dc19f82c30612 0x1b6c1fb883b0cba 0x2c3828a4901c2)) (q (w 0x10f4019803b0072 0x108e0d480f1011a 0x1b6e26f84d30649 0x3b4348c6990d21) (w 0x1aa2211c43d0846 0x27ec1a0847f095a 0x293418582631252 0xb5c2ed843d83aa))) (q (q (w 0x50427280f105aa 0x16c4e780730376 0x1a74046804f0dfe 0x27ec1c94a498846) (w 0x29663a3840a94af 0x18402580290085 0x177c15c815d00be 0x72c2e68a5714b2)) (q (w 0x1c1426f8a49030e 0x176c2e780630092 0x174c29f857b0bb2 0xb542ee855d0a3e) (w 0x6ec09b814101e2 0x1bfc02d89cf00e6 0x108c34e808d009e 0x10e15c829c8053)))) (q (q (q (w 0x147c2e984df09ba 0x3d407d8a5880c3 0x177a031c31303aa 0x91c18c806300c2) (w 0x62c0398309061a 0x1c1407083f50376 0x16c2ed808d0092 0x13c37f80290d3a)) (q (w 0xa604684230d3a 0x3ec4d683ab06e1 0x13940c581d501ea 0x18607083f50376) (w 0x4dc52b8a59149d 0x1cc0dd80f10282 0x17dc03089cf0be2 0x132c18783130632))) (q (q (w 0x17bc38281bd09b2 0x82c046869d00b6 0xd04195832480c3 0x24a404c84df09a6) (w 0x17b40dd80e104c6 0xc2c49382cb00e6 0x82c2af80610612 0x16c02786ff0052)) (q (w 0x1a4404684230d3a 0x1860c581ba8053 0x18e34881d501be 0x1eda0c3c09f0159) (w 0x1540c3442387e2 0xa400180050d22 0x8442db4029811a 0x2742524c6930b9a))))) (q (q (q (q (w 0x1012527c3f507ee 0x3c40754a578782 0x296e0a3814500aa 0x292252ec2d713a1) (w 0x6440f64a5f8052 0x298652381cf0316 0x298e3f18025138d 0x28fc271849d0296)) (q (w 0xb5c0c8843c94cb 0x29440f681f705aa 0x6ec07880e1027a 0x10f6005800502f2) (w 0x297a0c9c1930611 0x23437f4a678222 0x1b2c106887094d3 0x6ea438c09b0dfe))) (q (q (w 0x9d44da4a6b81be 0x1b0213ac30b004e 0x49c02a8a25041a 0xfc424f88808d83) (w 0x13c34e8a60936b 0x29944384a61813a 0x62c0c881ed014a 0x29843608a47039e)) (q (w 0xb72438ca5f14ce 0x95c1848391114a 0x29340ea83f507d6 0x291c0bd814b04ea) (w 0x15453580df14ca 0x2984438808d0dfe 0x258a438ca5f14ce 0x742452c00514a2)))) (q (q (q (w 0x298418488a50632 0x26c056805b14ce 0x746438808514be 0x73c21e80cd0411) (w 0x138c24c81911482 0x74403981f703da 0x26c04280ad00b6 0x74652f8a6710e2)) (q (w 0x233221ec2d50489 0x1bfa438ca23041e 0x297a452c09d14c6 0xc6418548cd893e) (w 0x27404d86ff004a 0x233451f81f703aa 0x23452f80f10352 0xb22466c1d109f2))) (q (q (w 0x14413183410ffa 0xb94185801f0dfe 0xb7411d823f05c6 0x2b40f289630faa) (w 0x2340dd8a5f03c6 0x98a523c1d109f2 0x7c37f80511186 0x291c184830d04d6)) (q (w 0x258c0f181e5015a 0x13e404681bb14be 0x127c0f941e383a2 0x297c46681e3014e) (w 0x291e0f484e483cb 0xb2420d83fb0fd1 0x291c25e83410bf2 0xb9c4ba820f0bea))))))) (q (q (q (q (q (q (w 0x281c16e82fd047e 0x7a40b584cb0596 0x1bfc12b825b0376 0x2343ea8963013a) (w 0x1fc42fb441b89f2 0x1fa626c84cb0bea 0x16c42d987630b5d 0x12f43f484cb041e)) (q (w 0x21e4187833b0cd6 0x95c12f841b0612 0x7a437f827504b6 0x6f40f2869d013a) (w 0x297c4b187d50e0a 0x13e404681bb0316 0x78e46681e303a2 0x79601a801f0dfd))) (q (q (w 0x79c37f87e30375 0xc340f2869d013a 0x5e40c94275811a 0x64e04682750136) (w 0x5e4519877710e1 0x258c078849f09f2 0x74427c808d0136 0xfb41bb427594be)) (q (w 0xb8c3ea82dc8837 0x79437f830b003a 0x64c04680ad006a 0x297c0e884f903c6) (w 0xe9c41941e584ea 0x19ae0ea8195085e 0x19ac0e5810b10e1 0x9418582e305ba)))) (q (q (q (w 0x79c37f81bb01e2 0x9d40f2809d03d6 0x13e404681e30326 0x2b20c9c1d114be) (w 0x60c0f841d1803e 0x7964e5889683c7 0x78a0e8c08b03a1 0x12744cf41e38eee)) (q (w 0x19ae3dc861684eb 0x1d8e29a84390a61 0x1b6a3dcc49d13dd 0x110425d46db859e) (w 0x13940f5814a8fc7 0x1fa610181ee83d7 0x170a3f8c1111369 0x1a1244bc5f1041a))) (q (q (w 0x4441dc468587e2 0x233e21b88ce919b 0x267e50080e30291 0x26d600d80210291) (w 0xa824c2c3f11309 0x28ce1da83b30936 0x22e2523c1070d1d 0x2936240848304e6)) (q (w 0xf2c175823b1175 0x20543d048bb949a 0xf9c3d847a18782 0x205636784be8f63) (w 0x29461bf83e70809 0xe4a470c49311c1 0xe4e204840d07ce 0x12ea52fc7470681))))) (q (q (q (q (w 0xb3c4704a618782 0x23cc002826294c7 0x9cc1ca4a6585ba 0x129a533c47d01f6) (w 0x9ac3344a6b8656 0xe1c1b84a6d84e6 0x1c5624a871494df 0x29c62f183110a7d)) (q (w 0x16da539c3f109c9 0x1442108c2110416 0x282a53ac5390622 0x1cc0c24a77816a) (w 0x10960c7842514f3 0x15de0eb857714e5 0x29ee2f4824b06c1 0x15dc03780ad00b6))) (q (q (w 0x6e406980e10be2 0x82c26e84d9036a 0x1b2c0d780ec8aef 0x29f610580890106) (w 0xd0452f82711171 0x17e40ff8a6b1173 0x134c26584410886 0x10dc2af85e70bde)) (q (w 0x12b45394a6b8416 0x29fe24182ef0796 0x9c41c8840113a9 0x275453f834093ab) (w 0x29f40d980e114d6 0x1b2c0548a23020a 0xdec2bb80890106 0x82c2f58483090a)))) (q (q (q (w 0x22e419586f08aef 0x17e40d981ff01c2 0x11340c7844f0bea 0x17bc26585770166) (w 0x10dc105855f0bce 0x282a2bbc4850906 0x15dc06b86f181da 0x1b2a2bbc20b0bce)) (q (w 0x22e6041808901da 0x2645198279101d 0x17e42f68123065a 0x13940838497028a) (w 0x72c511855f07e2 0x203e2bb81cd0416 0x1cec1a1841d0be9 0x6ec1bc816b02fa))) (q (q (w 0x289402d80a904c2 0xe1427287b700aa 0x1364269880f07ea 0x82c0e58a230bd6) (w 0x17b2407c577039a 0x139424b85f90efa 0x29ae10584cb07e2 0x157c23f85f5086e)) (q (w 0x8fc1644a7d8416 0x1aa41a08a7f8476 0x1a0c3654a819296 0x6ec0418089145e) (w 0x29f41f884e5083e 0x288c2f3880f08fe 0x82c2bb81cd0396 0x126c53585f4883f)))))) (q (q (w 0x1a0e105843709ca 0xe42407c0fd0bd1 0x16c15982710586 0x11fc1bd8a1d14f6) (w 0x17ac26e84d90d06 0x17c4069855f0bee 0x38406f83f10416 0x17dc2bb81cd083e)) (w 0x84418785eb0622 0x20fc20b0a82 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(20,968376186882678847),(22,778304),(33,34156213111191290666688526),(34,3394610770115943407635),(37,3800452661534907310087),(48,833266548525547670),(49,614074481362280254979976519743),(50,95663820357678),(59,9335174031210079281335),(60,1026937277300465858),(63,72846562326920965626896578),(74,9187564047075276095689),(80,9187564045973885411529),(87,531485236149411875),(88,1342097980676988938),(89,1121529912375042229),(90,873790146729820294),(91,873792345753075846),(92,873796743799586950),(93,124804368777350),(94,14905419600110310195234),(95,873791246241448070),(96,873793445264703622),(97,873797843311214726),(104,107214464712872),(115,71939609680754869359984774),(116,133604085973038),(117,1035927981128999046),(118,11745411211),(126,113813011087535),(128,13724936101522781667380),(134,4722659250933976137753),(139,837765199746654346),(152,33249260347934903093248014),(171,123616834470152191827386402),(173,819750800968704143),(178,132505044336838),(179,13893132383),(192,9335178538109382705334),(193,1089971177462849682),(194,1089973376486105234),(195,837752003862053002),(201,14429921343),(206,9224466514930870706330),(207,75567051303474945685389494),(219,9335137996365880787138),(232,118210855911559),(233,427877702486581265),(236,4611978786491987279914),(241,619043166591594869076782170258),(242,62266837853094002950226054),(245,8781492448434473623694),(264,12214329403),(273,1949883),(274,136355885326525),(280,9224493566766748229813),(292,9335174027911947329752),(294,56524034381554891686461486),(297,1085481323139809415),(304,963883583378350214),(305,1035941177416278150),(306,589328979830612178112720994498),(307,1035945575865442438),(314,1094478076094660755),(317,7489941095562720534610),(319,1486230763086635018),(321,14362075223),(323,113263389532298),(324,9335178535360469106861),(327,1126030763894612138),(336,16242229475),(338,1071986468854513851),(339,75264635363109006095352008),(340,614091106047893552814687387848),(343,33249260492067685570043918),(358,2072814),(360,918844286824349742),(364,133055269994707),(365,117661972979858),(366,133055135768722),(367,133055269986450),(387,1026940026482163906),(394,9187505488733838868674),(418,932347939015483531),(420,133056142303399),(423,13724918087124272185396),(433,8375353294700218466342),(434,9150368735829206351897),(437,75567014414489848808702132),(438,544987786076618777),(441,119309226336310),(456,1080992019110232232),(457,74962293209714411527602344),(458,1117024664621220008),(465,15973851307),(479,1783487032405360684),(485,1135041812513849524),(489,9335178522163913654445),(490,1135039063399170220),(510,1135041812513890484),(511,72846562349427417951903886),(523,34760417766588171598618703),(525,127558852591782),(527,963866533497921595),(529,96218878623886),(530,134704335896755),(541,76471531802160004332847150),(542,68916704768357243050016915),(543,64685206127272410331078795),(547,1139544311555875029),(548,9335178534809706602674),(552,74962293218733703799611560),(553,76171551124784806201073842),(554,1135043461982617780),(555,1026938926433427591),(593,1071971074416623791),(633,136903627784342),(634,14647165183078376472610),(635,15089887040847405711394),(636,12215238719),(637,3350827),(638,1035908187906162790),(639,41543202562141549476718963977211977862),(640,1089951383434608754),(641,1080944184179867760),(642,2048241),(644,80273610948636),(645,9224493567318718955702),(646,8375371313497647243314),(648,1116972981198831736),(649,824256049930616982),(652,544971292731129894),(657,76473708765682323615711426),(668,80273610948632),(683,1044962122311327951),(698,9187577545778120958135),(700,819735405792378934),(702,837749804301860922),(703,8486326530506415587462),(704,9187577559523627040977),(705,927821796849270862),(706,963869287847886934),(707,80273610948698),(708,64080595611984007657504902),(709,837771247530205330),(710,16980533486),(712,824256598411174023),(713,68915929865480813025755282),(714,1135006073687965820),(715,1126003273486426266),(718,35667554853156912508887110),(723,9224471048769685340372),(768,1121523863249158325),(811,11677868081),(812,126457662546031),(813,1026942225639678146),(814,1071970524325290126),(815,69521167687175055829696706),(816,131956831797359),(817,4722659250934043238417),(818,508958989057720337),(819,38689795484596856279998481),(820,133606233923782),(821,9298248997517256466510),(822,837769048171569290),(823,4722911454162846089241),(824,69519986937908557633470598),(825,38690127764709004070862910),(826,8892402621749313249456),(827,137454927315139),(828,75264192533108759976198192),(829,614090803816416130059610947782),(830,8781623074816718921863),(831,977398780709625990),(832,589328375478400849638631948430),(833,9039976549040490242077),(834,102816082608270),(835,33249260347934903160397866),(836,828762948495392903),(837,4722875425365827190831),(838,1080925487582650427),(839,1126032413161791658),(840,12483674175),(841,102266795728959),(842,136354878636151),(843,136354878374007),(844,102266258858047),(845,8965991420966902775942),(846,118209782169742),(847,133606502359210),(848,15369617503),(849,118211527385238),(850,36574359983911165934223398),(851,38690090871220856651710520),(852,76171514204269013838266580),(853,8412683686994054316182),(854,8929061902373466046630),(855,1139548161054187691),(856,1035943925054292115),(857,139104396050640),(858,1085498367919587535),(859,118211392749703),(860,8781695141208057634991),(861,963850593868234838),(862,927841586246377526),(863,9297816617319285096494),(864,819751349247926335),(865,576496490458341424),(866,138550948356154),(867,138552827412575),(868,1134987379708313724),(869,80273610948672),(870,1040449725382910154),(871,1139536064882999490),(872,1135039056150757441),(873,1135025867581948108),(874,139105000005818),(875,16778911919),(876,131396874534958),(877,4243165518152533008410),(878,136353267253343),(879,117659958763574),(880,15369683039),(881,139105000005852),(882,1135043459901522039),(883,1090003616613032137),(884,1117010361103884343),(885,1040432131183337622),(886,9335174030109896622264),(887,1071970522580246698),(888,873799495061987494),(889,1117010367815278650),(890,1139547611231617208),(891,1126033512875180210),(892,9224214307851964899467),(893,80273946034240),(894,78624410157102),(895,7932924192900087103622),(896,102814740168794),(897,102816082477195),(898,14430003350),(899,8929034874177625145458),(900,927821796849270879),(901,1071986467243778223),(902,113811198787734),(903,136355683164224),(904,133055269232704),(905,119311374639255),(906,1139547611231699122),(907,37783285812532993759649854),(908,16644055165),(909,8412683685344585539734),(910,36876480672772091640733722),(911,1139547611231748312),(912,16644055153),(913,9039481125597178724412),(914,1035945575462789254),(915,131956831969391),(916,68723772203067),(917,1044962120432017583),(918,8781690611216728539278),(919,38690127728669760617431095),(920,138542827675707),(921,8929260076152112210094),(922,1035930175722233917),(923,1089973372055986237),(924,8781492448434473517195),(925,137994548437056),(926,1135002767971557422),(927,113257147269167),(928,113261375512640),(929,130857387450534),(930,783706608773414958),(931,1085492868750647490),(932,1035945575864721494),(933,137455262802130),(934,8781492448984833310859),(935,118761685950611),(936,972895731307430035),(937,1035923583082487942),(938,614091106047893552814687125672),(939,576529476142719024),(940,133055269232743),(941,16711983288),(942,842274297670189203),(943,1126030762283868333),(944,1135039063399211180),(945,1135040155125456912),(946,131953275003048),(947,562985691710423069),(948,36876480528639309231087642),(949,102264984387719),(950,101716705263788),(951,1035947225669755014),(952,36876591452328370553446455),(953,544992735422570552),(954,4464621029226829250616),(955,1126002723596443802),(956,4722929468561355571229),(957,33247858395380902785064974),(958,38690238436167345779466269),(959,71939572733228475556675718),(960,8781587041617827709063),(961,9298280542513307254996),(962,563002184586190904),(963,626473226745130303683765452856),(964,797207507151339576),(965,8412553066109837049914),(966,136343804387383),(967,38690090871222504845139993),(968,8892357580805304344770),(969,10335928343),(970,1126030763894202507),(971,33249260347934903160397838),(972,4722911454162846146608),(973,9335178533711000649898),(974,968389378673074311),(975,35667554709024130099240998),(976,1139548160853246133),(977,136352528539703),(978,5132063720829920483788770644697288),(979,76473782579687914745856205),(980,1071960626908471438),(981,1071952929991499918),(982,626472622208519147851827871956),(983,9187564047074940698790),(984,1085497268072218825),(985,851250702679785520),(986,4464539943540130963473),(987,1071952930192801934),(988,9261233907786281304210),(989,132505916866767),(990,131953072807985),(991,131945757810735),(992,113261912252470),(993,1040449725315760270),(994,1116927895785627673),(995,13825204248),(996,563002184586166301),(997,8412670174545636294850),(998,1121521666105114818),(999,8412692696942088118466),(1000,1126034063569477683),(1001,1126033512673812693),(1002,1094477526070509718),(1003,14362984543),(1004,8412683683694915371158),(1005,118211393167510),(1006,1126033512673747122),(1007,1094477526070411403),(1008,1094477526070542490),(1009,9335178538109382787260),(1010,8412710712439907877058),(1011,114363102478511),(1012,9335178504020361101482),(1013,8892402618450711232713),(1014,136351858458797),(1015,972895728220422279),(1016,1017926778034184330),(1017,623994924534829826915877519416),(1018,1117024664621359281),(1019,8412710709141305884866),(1020,9039481125597648486460),(1021,76473782548155019162124482),(1022,16779190503),(1023,8412526040113757700186),(1024,117653516017691),(1025,52231164854320),(1026,1076455973688188977),(1027,55012618834602977764950150),(1028,117659421892654),(1029,14362075160),(1030,38690238463185095252992029),(1031,909835988124680256),(1032,16779108559),(1033,113261375381550),(1034,76473782525637019884339388),(1035,576496490391142429),(1036,67624327675960),(1037,1121530462063894697),(1038,136905573990569),(1039,131949650640955),(1040,124806851911818),(1041,1094498968359362743),(1042,828762948898046099),(1043,38690127778220902934364222),(1044,544971293200973880),(1045,36876591438814822623879230),(1046,9187564047074940551344),(1047,626470808782756609677913039042),(1048,1126034609567867050),(1049,16309403835),(1050,71939498793112749145948328),(1051,1040449725517127830),(1052,932341341543014542),(1053,1071971074416271499),(1054,38690127764698557099524143),(1055,75566645394017988109516938),(1056,1094477526137757862),(1057,38690127778218153685532734),(1058,9335178532060927746253),(1059,9224471048769685119159),(1060,1121515068766748853),(1061,8486331036855090659496),(1062,5571448186699267104838),(1063,76473745650164372365574357),(1064,950360688727310483),(1065,8892402627248079167657),(1066,35667112131297494145032214),(1067,1139547609419415733),(1068,1990894),(1069,1990863),(1070,2048207),(1071,4464621033075656900678),(1072,76473561196237732686921922),(1073,9187577559523492823249),(1074,2072687),(1075,16779157731),(1076,9039931532844889342146),(1077,38690238445171796456726590),(1078,8486466158589753532610),(1079,8855428066059688181960),(1080,810743601982406719),(1081,15906570445),(1082,1990887),(1083,1094473127419191359),(1084,75264118741673954950840514),(1085,4612230989720588623897),(1086,37783433278372801751171101),(1087,118761685926023),(1088,9224444017824729743498),(1089,9187550532427432263849),(1090,9224218816399394660499),(1091,1071971074416656519),(1092,102266258841646),(1093,544999334170386520),(1094,8781582535269421269127),(1095,1990897),(1096,69521204589670402503540930),(1097,136903963369680),(1098,75264635363109006095343816),(1099,126456051843135),(1100,8781695141208057634985),(1101,63778437826938865701699718),(1102,9224493566767821938869),(1103,589329584920792352575284904130),(1104,8781690634858376126599),(1105,1121530463808970968),(1106,599227965676834873488121708690),(1107,9039931538342447481026),(1108,1139547611231781084),(1109,1040450275608510671),(1110,596759038729620384823781081144),(1111,69521647307025671484145858),(1112,623997346814237133501460283602),(1113,9224444023323630477517),(1114,35667370430758769427931215),(1115,74962293209726508034818248),(1116,824254950217539648),(1117,5111783787408652626005323712725159),(1118,1089989871509561545),(1119,968369587530244159),(1120,139104530301141),(1121,2048231),(1122,9187564047075276284112),(1123,37783433399998032659595326),(1124,8781587041621250498699),(1125,7342299588977828159502),(1126,9224444017824461447343),(1127,1126033509451735123),(1128,4722929468561154236433),(1129,133603012305043),(1130,626473226449982394656121929784),(1131,1040449725516931207),(1132,16779190479),(1133,8375371313497647243346),(1134,1071971074416165003),(1135,1126032413162070221),(1136,3468402267056396263453),(1137,614091710584599344173123436742),(1138,1085498366040080557),(1139,6604483882421530288210),(1140,75264524678133266622603473),(1141,7969961822627082592394),(1142,38690238458685343916367901),(1143,824254399454986286),(1144,76171551088753260403335370),(1145,1089989871509602502),(1146,4722929499351238279228),(1147,71938244396500788295458962),(1148,833236304170303536),(1149,316949224417041257690812653593),(1150,1089998117913944265),(1151,38689869474257676955795515),(1152,8781699632162026373321),(1153,1085498367919333575),(1154,1085498367919333552),(1155,76171477315283916290687186),(1156,619043470667944881778157273282),(1157,1126033513344983242),(1158,1071983720075436198),(1159,1040450275608289415),(1160,1089975025887764626),(1161,619043166554678859631886024850),(1162,75566792792319196128297106),(1163,68916704772860842610278535),(1164,1139543211306008777),(1165,139104395927753),(1166,42041906570809676284964344706729787580),(1167,828762947153215635),(1168,972895730904776839),(1169,623997346519066709222982500539),(1170,1126003273486409882),(1171,1094493471136735379),(1172,1089989871509577929),(1173,16913244361),(1174,6825871834553210699864),(1175,9187564043225576104141),(1176,8855220852088854003768),(1177,833236304170303548),(1178,127008090284167),(1179,118761685827719),(1180,972895730502123655),(1181,71939646596776408078729384),(1182,8929061901822569136274),(1183,8929264565456209068167),(1184,534855082416361340200658010191),(1185,1071971074416681158),(1186,75264524651118265860980930),(1187,1121523315976560841),(1188,1094493471136465043),(1189,76171514204269013838307544),(1190,623997044361412295409798979800),(1191,76171514204273961640591561),(1192,4665518776298919826448509499408578),(1193,1121530463137759433),(1194,6604483882421463040082),(1195,1139547610493149365),(1196,1139548159443689645),(1197,626473226671194738295756398762),(1198,16242303203),(1199,8781695141206782566535),(1200,133055471313042),(1201,842273746773524627),(1202,1040450275608486035),(1203,614090803816416130059611087046),(1204,1121523865061089449),(1205,1121523315305275561),(1206,2072807),(1207,1139547611097399465),(1208,97318457401512),(1209,136903627743435),(1210,117109666349102),(1211,9039454100151123722290),(1212,5111783787408652626005325860470984),(1213,1126033513009324245),(1214,4243174525351855054870),(1215,8966090515553747280019),(1216,132505044336711),(1217,9224218816400803971211),(1218,1085463729074946190),(1219,9150404751430072582169),(1220,1126002723126632602),(1221,873792346357121158),(1222,9224466542421614346410),(1223,8781582535272575656075),(1224,589328375404591348195609657479),(1225,1126002723126460555),(1226,4722875425365827223599),(1227,1126002723327918234),(1228,139104530342119),(1229,589328979572240649896141635718),(1230,8781546491630270398599),(1231,8781690634856295686279),(1232,124807925784691),(1233,1139540462862303419),(1234,75264524673638464094937282),(1235,1049465169229701254),(1236,139104597450972),(1237,8781695141208057569449),(1238,8781690607368437842089),(1239,1126003273486385299),(1240,8892402629995650326701),(1241,5030634340744122614717987021234376),(1242,1071953480082710663),(1243,1103514961828012178),(1244,38690090848676467483992089),(1245,1126003273486385291),(1246,453136230334535913870138818642),(1247,4722659250934311739417),(1248,3505174140419878133785),(1249,138551150141612),(1250,138551150141617),(1251,8929192521607073153170),(1252,8929192519404828639367),(1253,873796744135131270),(1254,75566829861463123251609746),(1255,8486470663288824971407),(1256,8486470663288824971398),(1257,4722929494949836054545),(1258,70428415436174596618125454),(1259,1040432681274695830),(1260,36574175471426185221120025),(1261,71938244391981243870298246),(1262,13893132463),(1263,532377088673105276788441964678),(1264,619041957887140688030858600618),(1265,4722659249284171669521),(1266,1695931),(1267,680119419028553752),(1268,8781690634858913194150),(1269,589329282504820464735093112966),(1270,599232499111764944048062873734),(1271,1089989320612429970),(1272,2072783),(1273,36876591452328370083913778),(1274,38689795484596856280178713),(1275,125908511481958),(1276,72846562344928217042329750),(1277,128107534688406),(1278,33248374904215516744040465),(1279,1121530462130905270),(1280,1071983720074961031),(1281,34156212980577554080808974),(1282,963870935705796694),(1283,133055739748498),(1284,7896030706951422820438),(1285,873799495061913738),(1286,4612230989720588845085),(1287,72846267097940547285344390),(1288,4722659250934311673873),(1289,4464539943539593912337),(1290,71939572733228471530119302),(1291,1135040155125456986),(1292,1035945575932084363),(1293,6899906536318566621334),(1294,1049465171377447046),(1295,126458200187019),(1296,589315982734204546948254580878),(1297,98967590600768),(1298,96217066496064),(1299,1085464278964977830),(1300,102814404731022),(1301,873797845257437327),(1302,824250001677009043),(1304,102814740168768),(1305,1071986469122949290),(1306,1040423333545902143),(1307,589329282504815960586850713734),(1308,1094505566838505638),(1309,1035945567341568064),(1310,1094505566905884838),(1311,1126002723596443818),(1312,1071958427885191337),(1313,9335178532060927467690),(1314,75566645218362758362513550),(1315,1126032413161808045),(1316,12483739711),(1317,69823066965553753801965702),(1318,75264635363109006095089831),(1319,8818512056613516525702),(1320,1121528814205984944),(1321,9187311815255278288960),(1322,616567590367923111554600009932),(1323,1139543212849692848),(1324,72846562326920965626806448),(1325,71939572602610340723024042),(1326,73450730012249808406995078),(1327,8892357585203820658882),(1328,1139548161054744764),(1329,34760085716187645504610333),(1330,599232500218713724553526886600),(1331,131957033476281),(1332,968374534997622918),(1334,133606166700233),(1335,9187550532427431878822),(1336,1116994968142667834),(1337,2048175),(1338,9150242661980829327447),(1339,7158165463545855164550),(1340,1089987120784113843),(1343,131955691233486),(1344,623997044361407792359927382222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec0b487bb04c5 0x281c0c282dd0196 0xfc427288f70852 0x289437f869d0072) (w 0x1cc06b80e101be 0xc2c18481b50372 0x179c20f808d0052 0x84410581d7061e)) (q (w 0x107e0c781b28053 0x1cb2214c6ff0d75 0x9b4448457787ea 0xd40a2472d860a) (w 0x29ae1f882cc945f 0xa60eb80290d21 0x5224efc05313bd 0x126c2854a2f945e))) (q (q (w 0x27404d84288a17 0xaca53dc08d0d3a 0x2b250eca1d13aa 0x12543f14a7d810a) (w 0x1d76041875c8fc7 0x2b23a6c04f0e99 0x27743f84a83813a 0x2a0c542c0b50176)) (q (w 0x26c5424a299452 0x27742c14a83813a 0x43c4e54a85816a 0x1392543c1f103e6) (w 0x13ec2834a8987ea 0xa0e179828289f7 0x281a17fc2ff0e25 0x126c485450780e2)))) (q (q (q (w 0x1c2e1f8870a8e27 0x2312485c49b12f5 0x23450248c587ce 0x1fde11587f692f7) (w 0x2562502c4eb0ead 0xfbc4a14959892e 0x281e1f282cc9287 0x6022c9c0110b25)) (q (w 0xb040504181892a 0xb0627388f48143 0x26b247ac33512f9 0x1b0427c497d87ea) (w 0x261608389848d83 0x1e824d6c3e514ad 0xfcc4f447a1892e 0x21f6245887c93d3))) (q (q (w 0x105a494c26f1251 0x8f44a74417866e 0x295e231859c929f 0x22c2504c69d1411) (w 0x1234406474b8e96 0x213e121884e901b 0x24fa3fdc4970ff5 0xf944d248b1800a)) (q (w 0x266e1fb899a927f 0x274a4d2c00313bd 0x127c49149d389e2 0x277e10689f49247) (w 0x29324f5c3f313d5 0x31422849f58eb6 0x1e3e235878e88a3 0x23b2413c4e7104d))))) (q (q (q (q (w 0x126c48448ed89ce 0x293627584a69213 0x1d5a03fc3e500fd 0x8cc417475789d2) (w 0x2a2e19a8328905f 0x432546c20f0259 0x244c8410d841a 0x76610581d89323)) (q (w 0x23ea547c3eb09c9 0xce417a48fb89de 0x2a4e107868a9523 0x22b250ec3f71439) (w 0x125c48e48ad89de 0xec401e8286923b 0xfa43f54a95875e 0x164e06885928fd7))) (q (q (w 0x22f252bc33514ad 0x13ac4684a978636 0x277e27889de91a3 0x209a228c3e508a1) (w 0xfb448448278912 0x20be11c882e9213 0x238a19ac3350b39 0x116c47d459d87da)) (q (w 0x23ee2788a9291c7 0x287252ac31914a9 0x8ac48e4a1d9072 0x1e2e2ed878a923b) (w 0x11563ee8455085d 0x24f23cec01b0f39 0x8045264a9381be 0x217a54dc5e51533)))) (q (q (q (w 0xc3b5485f87b2 0x269a54ec0ad0ed7 0x1b2a4d3c02506ce 0x209254fc00f0026) (w 0x23942c948258106 0x209450581b501ae 0x20c005801307d6 0x17bc1c58a5311cb)) (q (w 0xfac20483c50816 0x132c49688e494a7 0xdec2f7802909b2 0x294c2fb83eb0816) (w 0x82c10881d70d22 0x3ec1d1840491cb 0x6ec083818b1446 0xfac10581451416))) (q (q (w 0x2c00981d70d22 0xbd21d1c2110106 0x17ac01484df09b2 0x51a496c20b0326) (w 0x17a402d82b5075a 0x1cec49682470496 0xfac0c985eb09ca 0x1a4410880e10be2)) (q (w 0xa1a496c20b03ae 0x28cc02d8a538516 0x288c1e28107028e 0x38406b892d104a) (w 0x1a441f5820b0746 0x2394108800b03ae 0x92c42680ac8747 0x17c401484df09b2)))))) (q (q (q (q (q (w 0xe434e85eb01c2 0x51c0a480df0d96 0xe8c512821107d6 0x209610581d70d22) (w 0x23963f38a0f01f9 0x1a7447288250bd1 0x37c3658039007a 0x28940a4814701c2)) (q (w 0x75c34883eb0746 0xbe21d1c2110416 0x6d2412c4df09b2 0xd5454a492d831a) (w 0x2a861a88241141f 0x1bfc551c07313a1 0x1d4a552c193036a 0x1012553c185000a))) (q (q (w 0x1922554c35306aa 0xc2a555c61b0496 0x6c0dc4aad84c6 0xabe15785ea955f) (w 0x27d2558c1930be2 0x4145114ab381c2 0x37c55986cb088a 0x28940a4814701ae)) (q (w 0x1c421a4ab591a6 0x14841258042956f 0x10e024805b0bd2 0x2ae6041817d0375) (w 0x10a55dc149144a 0x1a4410584df09ba 0x41c0a3404383ae 0x7342f58a230086)))) (q (q (q (w 0x17cc55a81930396 0x2aec07085f10746 0x82c10881d70d22 0x288c08280c08087) (w 0x41654f817302fa 0x6ec0da80e11561 0x20c02484df09ba 0x148415c8211144a)) (q (w 0x75c348805b0bd2 0xb3445d4ab18416 0x5c42f780e10352 0x28942f98ab10422) (w 0x2ad610581d70d22 0x73455dc1071445 0x8440b881450d5a 0xe8c2f980431562))) (q (q (w 0x82c0eb8691144a 0x10e02183a3156a 0x1bc0da81cb1575 0x35c05680390d96) (w 0x75c348821101be 0x92c4268ab18416 0x51c01484df09b2 0x10c0a480e10be2)) (q (w 0x82c0eb86910422 0x1a7401c8aa4956b 0xa5c55a85eb011a 0x37c07081470416) (w 0x1a4410880430292 0xf43bf4ab583ae 0x2ac4041808d0d96 0x51c1058ab50bd2))))) (q (q (q (q (w 0x10c0a480df01c2 0x10e0eb86910422 0x2ac60eb83f10d21 0x21542f540438086) (w 0x213255ac07d011a 0x92c01484df09b2 0x75c34883f50be2 0x213610582130db2)) (q (w 0x37c01c8a9f0171 0x1bc5128149028e 0x6f435385f09577 0x132c0dd81b5146a) (w 0x2aec2fb802909b2 0x10c1d185f31562 0x82c10881d70d22 0x2af613c8a8a9577))) (q (q (w 0x1b2c55fc03911ed 0x2aec0448083153e 0x2ac40eb86910422 0x92c4074abb8416) (w 0xf42f88825048e 0x1b2c0a4814701c2 0x23404185eb144a 0x844014807d0112)) (q (w 0x82c55881d70d22 0x2b0655d80ad101f 0x75407d88cb0e55 0x13740dc81bb0316) (w 0xae4024821109be 0x1c342f48ac10a42 0x82c2f98abb101e 0x75c34880430746)))) (q (q (q (w 0x17c455282ae8087 0xae410884df09ba 0x75c348870d0bd2 0x38402142af8416) (w 0x1540278521055e 0x2aec4078ac10092 0x82c0eb85f30d22 0xe52021c3a30422)) (q (w 0x2da157c371121a 0x132c35343958106 0xa43b943a389b2 0x197434e87248d4f) (w 0x1dce01e8039056a 0x37c04689c713a1 0x8ec16e480f81c2 0x21ba407c80f04c6))) (q (q (w 0x21be11d823f05ca 0x45a465c0291115 0x2aee1d883af007a 0x2b06109820b0b35) (w 0x94a561c37f0901 0x37c05a425380ae 0x2240314ac59416 0x276a031c21103ae)) (q (w 0x2a2a563c0830112 0x5c40d94ac9859e 0xec414783d49597 0xcac53185ec87ab) (w 0x2b3600889da94c7 0x1c00680110a21 0x37c2114acf8c7e 0x2b0451282110d96))))))) (q (q (q (q (q (q (w 0x1cec1da44238416 0x17b419688e107e2 0x52a568c03b0abe 0x84405681ad109a) (w 0x82c0c985eb1582 0x130436c8682909b 0x1f8c2fa8a63082e 0x2b442af85ed0bf2)) (q (w 0xa410984df109a 0x17c421181230242 0x2b0408d8a250aee 0x3d410881cb1446) (w 0x82c0c985eb0086 0x4e451680ac8847 0xde209cc0830276 0x1cec20e413b946e))) (q (q (w 0x17ac26c84d309ca 0x6ec0be85f502d6 0x16c09d83430106 0x3d40e58a230f6e) (w 0x10c56081390416 0x64c21180050422 0x213639d8a908d07 0x17c4150824b0762)) (q (w 0x17ac01484d90d06 0x5f4091811b0326 0x16c2f480830376 0x3d40e58a230f6e) (w 0x84402184230272 0x2af2341c20b1582 0x82c2698a330e76 0x2b404985ed09ca)))) (q (q (q (w 0x4e4341813701c2 0x46c09184230106 0x17dc2f581cb1446 0x844105819301ea) (w 0x247a09ccac10086 0xc50a44238106 0x2b1c211870c8d07 0x247e4ee805b158a)) (q (w 0x1d844ea89570b25 0x1f9c04681b50246 0x20e414286831466 0x247c02d80030ee6) (w 0x84410986d90bd2 0x17bc1fc8ac10086 0x109455942138416 0x6d40dc80df13a2))) (q (q (w 0x2b0410881d7011a 0x2134272442587f2 0x10942f5824b07e2 0x13641ac8213052e) (w 0x84e1058ac10052 0xfd407087430de1 0x84410582130be2 0x4e410585f71582)) (q (w 0x1aec4bd87048273 0x126c21842138012 0x5a40918a32884b 0x108c562803b0d07) (w 0x37c0998a9f015a 0x275c0dc813701ae 0x2b0402182110416 0x17c2099cab107f2))))) (q (q (q (q (w 0x62c1be81bb01c2 0x6f407a81d50d4e 0x10c108820b0266 0x4ce09c846d1582) (w 0x82c56082111172 0x1b6642a85e88d4f 0x104c1a184330be9 0x10dc17b835f0596)) (q (w 0x6bc2f888cb06fa 0x17ac35380d301c2 0xa426f84dd09b2 0x1f409c8ac10416) (w 0x4ce1088133011a 0x4e631284390c51 0x6ec03180830185 0x844505818b0396))) (q (q (w 0x17cc0b0815f1446 0x82c0218ac10266 0x3843a180ed00c7 0x1122209cac10422) (w 0xa44124433892a 0x84434e85eb0496 0x1e4c10584130be2 0x17cc56088e50bd2)) (q (w 0x84434e84130266 0xa1436c44498416 0x17ac01484df09b2 0x2b403e82110d3a) (w 0x2b1c10584130be2 0x2b041088449015a 0x17ca224c20b153e 0x1a9e10581330586)))) (q (q (q (w 0x217236cc1930369 0x1b642f58a8b0e76 0x2b1c13c81710bda 0x1a9c41d87e713b6) (w 0x288c10884d30bd2 0x4cc2f9816102be 0x82c54f80431582 0xcd2353c4490126)) (q (w 0x17d219ac02909b2 0x17b4125833510b2 0x17c41088aa50bd6 0x1a9c14b820b0826) (w 0x84440782de8de3 0x92c19a473b9582 0xcd44e885ea866b 0x17b442c85f50e76))) (q (q (w 0x1bc400580390296 0x82c20985f11582 0x2ad435382970892 0xa426f84d90d4e) (w 0x82c20985f10422 0x20c0b881ba8053 0x8440148a25026e 0x17cc0b0815f1446)) (q (w 0x82c0218ac10266 0x2406f80628053 0x2b0410880290006 0x4cc10585f28053) (w 0xa6560802907d6 0xb02021c107144d 0x12740f74063865a 0x4de0bd84528267)))))) (q (q (q (q (q (w 0xa22105c3cf097d 0x6d2108c3cf06d6 0x4405d424d849a 0xcd61a88007001a) (w 0x2d2209c16f0b25 0xb9c1e544498022 0x14c415c861688a7 0x15bc19686308d4f)) (q (w 0x1cee17789788de3 0x1dce1c882711201 0x127c08883f113c1 0x8a411a8922901f) (w 0x25741db4825845a 0x5ec099484d876a 0x215601181b88267 0x5ec42080210369))) (q (q (w 0x36c20981b49173 0x126425d48cb8042 0x240624f83b091cb 0x1f921b5c36b11c9) (w 0xc24186870504d6 0x1f9600e8aae8e0b 0x248e138826f0909 0x6d24aec0df0295)) (q (w 0x27560bc81ed00d2 0x28561ea81230761 0x6ca516c0870369 0x3742094a3781c2) (w 0x129a531c1b50372 0x1212467c325119e 0x275a545c48107fa 0x122420c4a91811a)))) (q (q (q (w 0x28fc5208334953f 0x72c0e68334954b 0xf2c173887e955f 0x80c0f84ab187fa) (w 0x279c3824ab58932 0x152c14687f7050a 0x1f9c468853a957b 0x19f44f2853f157a)) (q (w 0x24ac28a854107de 0x128440582830632 0x150447685369583 0x14e418482d70aa2) (w 0xa0c158805113ce 0xcec405867d0a92 0x1f6a476cac10aa6 0x23b41428abd13ce))) (q (q (w 0xcec40582830cfa 0x1bd43c648ed87de 0x23429e8803037a 0xfdc40288bd0fb6) (w 0x202c18b8541052e 0xacc054830a957b 0x1b3c1278317157a 0x152c40588ed0aaa)) (q (w 0x1502476c33d0a86 0x23b43e34abd9532 0xbcc04589e691db 0x4400380b693cf) (w 0x3400385829583 0x16ea568c6110022 0x772569c61301aa 0x222403241dd8052))))) (q (q (q (q (w 0x2b5624b84ba9113 0x1e6e1f284970f35 0x1da256bc4410901 0xf9c49d47698922) (w 0x11a406a879e95b3 0xdfc56c4adb842a 0x2b76026861695b3 0xd8256fc4690c89)) (q (w 0x682570c0d508d2 0x1e7a571c16d08ca 0x44383479f8052 0x2b961f383708e0f) (w 0x1f420edc02903b5 0x11c428c835f086e 0x1f460bb843286bf 0x4ca521c10b1485))) (q (q (w 0x20c5624ae78216 0x2bae01484e095d3 0x2bb6232846b0c49 0x2bbe1ab835308fd) (w 0x1efe3df86570be5 0x2bc627884ef0c99 0x8b411582370e95 0x2bd61ee879695e7)) (q (w 0xa72218c17b0861 0x1fb257bc24b07be 0x13ac2f547ed8196 0x15940ff84a915f3) (w 0xcac48183bb091a 0x594122826b14be 0x143a30fc61f0bfa 0x103c356415782ae)))) (q (q (q (w 0x2bf6502862895f7 0x28123a4c74909c1 0x3645374aff829a 0x86a537c3f1068e) (w 0x7f42758b018052 0xefe27a83be9607 0x187a27ac48d15d5 0xb0c2fe82650476)) (q (w 0x10d43ee82da8c3f 0x2c1e0e08b02960b 0x151a584c49b14e5 0x17ac5818b0b837e) (w 0x76a586c5d50b7a 0xe0c4d648019002 0x2c461c48a58961f 0x1da2589c49514e5))) (q (q (w 0x2c4c31447698052 0x5b44004b0d961a 0x16f458686250922 0x17ac2ea856503f6) (w 0x125422084bc9003 0x2c4e0b681da961b 0x1d2258ac1fb1601 0x54450247498fae)) (q (w 0x13ac0148932962f 0x53c2934b1983fa 0x263624d898c9637 0x4a609484d50f3d) (w 0x27f23cfc343153d 0xd1c0c04a9f81aa 0x2c7e2258790963b 0x102228cc0d50a31)))))))) (q (q (q (q (q (q (q (w 0x1592590c3c107ca 0x7e40ed4b2383f6 0x2c6c014821683b7 0x17ac5858b230b46) (w 0x85e40085bd0baa 0xed608d81230769 0x102420583d11289 0x28bc4da89ca87a3)) (q (w 0x102e07089d70366 0x22ea400c02911fd 0x12ea0c7c9f5031e 0x189247fc1950322) (w 0x3ec44c494588b2 0xd1c0b984329133 0x11d417081008867 0x6f4205410188e2))) (q (q (w 0xa4502821b029a 0x1e12170c1fd09d6 0x2c6c10e44758392 0x17540fe802909d6) (w 0x187a3c2c6290bd6 0xb0c43684090742 0xa428287490bfa 0x1d6431484eb091a)) (q (w 0x216457e814d0c42 0x17f417085d50bd6 0x85c2f585d50c52 0x28140ae852685c3) (w 0x175431482e10c46 0x1e142d142e18bd6 0x912166c2cd05c2 0x35c35642e1871a)))) (q (q (q (w 0x1d261f282cc8c3f 0x188c59184f10d85 0x1b0e2f585d50e92 0x1b0c1f88b1b0b45) (w 0x2a32166c2cd0bd6 0x122431846c3809a 0x117423186508e93 0x7dc08e82088f0b)) (q (w 0x122c467486d83e2 0x1d262458748919f 0x29424fac4371499 0x120a502c1250242) (w 0x2bf6187897792ee 0x2c2e329848f0c69 0x2c2a58dc0590295 0xf8430947498e92))) (q (q (w 0xdda591c3e31617 0x4944e14b25870e 0x119c2e14b2783e6 0x20f45854b2988d6) (w 0x6fc40c483d89c2 0x14740df85149033 0x1e344c3853c9617 0x1e343e28540930f)) (q (w 0x1504107853a8f8b 0x2f60e380bc9657 0x71e068800d1581 0x1dea560c4410b4d) (w 0x8a43e5477b81fe 0xf843cb47cb854a 0x2cb60e0868a8f2f 0x1b0a383c63d0e0d))))) (q (q (q (q (w 0x81410546c3829e 0xf8c1ee86148417 0x17a40268520965f 0x1d1410786ca9663) (w 0x16bc20b85aa9667 0x193a59ac5a50b42 0x27ca59bc56d0402 0x18d24f9c4d5099e)) (q (w 0x3743564b39891a 0x34c0de81b89677 0x121259ec12f043e 0x89c1b74b3f86fe) (w 0x2ec5824b41845a 0x2d16209884a9687 0x1a2e10d868b166d 0x2d1e00684131569))) (q (q (w 0x98a59cc4931671 0x8145734b498006 0x2411380e69697 0x7ec28b4b4d845a) (w 0x2cb62778b2c969f 0x1e163c289450c4d 0x2516007801309f9 0x2d46327848b0c5d)) (q (w 0x2ca431084690b79 0x188423186449653 0x83c10e46218eb2 0x2d4e04e80b48eb3) (w 0x3400380110a05 0x2d5e14684be96ab 0x13825acc1250761 0x123c2f64b5b89f2)))) (q (q (q (w 0x2d7e47a85ec96bb 0x71a5b0c3cd1189 0x2d9607b8b638236 0x2d9e23284610b85) (w 0x2b7e5b38adf0b8d 0x1b125b4c5931609 0x123432946c59672 0x12242f0448d8922)) (q (w 0x1782246c48d0bca 0x18c259cc48f0926 0x2ce659c85d70922 0x2dae2e2845f0c99) (w 0x2db629e84690a99 0x2dbe2a4848f0aa1 0x2dc62df84930b69 0x2da6008833516d1))) (q (q (w 0x2d523ffc0110ffd 0x92c3214b558c72 0x1ffe31587fe96e7 0x1c4a42bc1cb10ad) (w 0x16125bac98d023e 0x1342944b7788ba 0x11743264b798c1e 0x164c38a4b7b8c46)) (q (w 0xf941e08aba8e2b 0x2dfe00d87d496fb 0x27425c0c3ed0445 0x2e0e0dc830d004a) (w 0x2e162ee845b0bc5 0x2e1e22c845b0c89 0x19ea5c4c4610ca1 0x9644fb896711fa)))))) (q (q (q (q (q (w 0x39421448fd86b2 0x31c59d4b8b927a 0x2e1c5c486469677 0xdbe1a9836e970f) (w 0x192c5c4c4590c99 0x2e3e2308642971b 0x11225c8c2590615 0x112600680d1000e)) (q (w 0x2e4e2e984930c1d 0x1a0240fc81f0bbd 0xfcc3e186818452 0xc0433f4b9584b2) (w 0x1a0415a467f8046 0x4bc1ad829c8d03 0x54e0a983e109c2 0x212e4258aa70d59))) (q (q (w 0x27a553c45b0c6d 0x119c3114b978006 0x3945054b998c86 0x10ac1ba4b9b94ee) (w 0xc02b818686eb 0x259444d4187800a 0xc2417988b11716 0xb2c470442b811a)) (q (w 0x2b7656e85309137 0x1b625c5c3e50445 0x127421846d9811a 0x1efe09387be8863) (w 0x2632429c3e710a5 0xfb45ba498d87da 0x77e01481de96eb 0x84a43ec02910f9)))) (q (q (q (w 0xbcc53d4213801e 0x211e24e884694f7 0x8c235cc3f50d71 0xce457b4231893a) (w 0x2c6e1fb8b1a95ef 0x2a9203fc24100fd 0xfd42054aa587e2 0x198e10786628817)) (q (w 0x1d525bec49716f9 0x127409b47559552 0x247e1fb891e826f 0x842496c1911259) (w 0xb8c43742118196 0xdae24c836a90df 0x2c421a6c34d077d 0x8543cb43bf8476))) (q (q (w 0x1b0e1f186c28f2f 0x4b2588c2151659 0x83c10c4b2d87c6 0x1e661068798973b) (w 0x22ea1e8c0cd07a1 0x1d6c0c748bb8eb6 0x231e24488c6831f 0x128a109c0130425)) (q (w 0x8d403f44a387ee 0x2b8e0148ae280ff 0x1e621dfc233077d 0x1fe4153479989de) (w 0xe560448394973f 0x1f7a5d0c0510171 0x2344524ba3813a 0x1e7400f89c6914b))))) (q (q (q (q (w 0x271e08f81c68f3b 0x2e96293845d0a65 0x2e0a5bbcb77159d 0xde253cc1b514f2) (w 0x124c2944ba78752 0x25b43304ba98a3e 0x2eb6115842c9757 0x21341d883ef050d)) (q (w 0x175653885d4975f 0x15ca538c1ff00c5 0xcb42ae4bb18132 0x92c3164bb38bae) (w 0x2bda5dac2f911ea 0x2ee60268bb78572 0x18b25ddc12507a9 0x2e25dec56b0132))) (q (q (w 0xfd41574bbf82f2 0xf7c30a4bc181c2 0x138432cc6590c86 0x44441289e09787) (w 0x1552412c3f1093e 0x1d0c2054bc58872 0x186a205c0e107ea 0x14c50c4bc787be)) (q (w 0x37c0278a7a9433 0x64c0bc81b9158a 0xbcc109808d0db2 0x2f261f88222958b) (w 0xac25e5c08d0369 0x4d61f88a33026a 0x23f230fc0c70c3d 0xdd40dd48fd87e6)))) (q (q (q (w 0x2f1c324437594ce 0x1774249862c94cf 0x177c1ec85dc978f 0x2cb60268b2c979b) (w 0x71a5e7c1791459 0xf643234bd18206 0x2dc1ea4bd38c9a 0x2f560e488fa87ab)) (q (w 0x1f525ebc08312c5 0x15fa5ecc17b0ce2 0x1d825edc179010e 0x51c51982b10246) (w 0xfc4089828500a6 0x1d74381850297bb 0x17cc10785ac97bf 0x6ec039893c97c3))) (q (q (w 0x5e4338896297c7 0x7cc1028b468ce3 0x27744ed4be58932 0x2f940848b4697cf) (w 0x7c40bc80b6968f 0x123c3074be583e6 0x26c2844be98c2e 0x26c2814beb813a)) (q (w 0x124c2c34bed813a 0x124c2f64bef8afa 0x6240ab810097e3 0x6f4238821b043e) (w 0xd2c49e81b9081e 0x2bc352885f01a6 0xc2c12380af86fa 0x55e1fb82b48203))))))) (q (q (q (q (q (q (w 0x7da0c4c08712c5 0x17321a5c11102f2 0xfc441946a597e2 0x2fc6351826290bf) (w 0x1c325f9cb170ca9 0x124c3194bf58106 0x92c30b4bf78bc6 0x8ec1718aac97f3)) (q (w 0xf446442e385ba 0xbe45fc86449193 0xb8c4e84aad91ea 0x2fe637d869c85c7) (w 0x8423d2c7a50489 0x125c5be879b023a 0x2e43cd845497f7 0x126c05d80b70186))) (q (q (w 0x58406b814488ab 0x281c2fc4bfd87d6 0x300650386c497ff 0x300e3cd811d16f9) (w 0x174a4c1c98317c9 0x2142602c5dd07be 0x1ac44f6485180e6 0x30260fd81dc980f)) (q (w 0x2ada605ca3b0bd1 0xa8c1434ab780de 0x303618c890e8547 0x9745d3cba70569) (w 0x1f5c1f9881100ae 0xb32606cc0d01ca 0x303e14187d713ca 0xb9c27285811129)))) (q (q (q (w 0x141c16e81e91126 0x95c3b587d50376 0xc241858aef004a 0x3034607808f0632) (w 0x15c5044581800a 0xa0c2c080030fae 0xc2c00f8a08981b 0xa0c606808f0632)) (q (w 0x278a2c0c0030b02 0xdb429f49e38992 0x205c2b84c0d8bc6 0x278c29b4c0f8992) (w 0x3034607836d0a2a 0x16c41b6853a93c7 0x22e21b6c7bd13c6 0x3d45e84137826e))) (q (q (w 0x221a4f1c1490296 0x2f4600483ef00f2 0x1daa606c7bd1005 0x1f5c02b8a0913ca) (w 0x6ea608c2830006 0xb4c48b41e983d2 0x24183887f0616 0x30443b5869c90ff)) (q (w 0x18b419b8612922f 0x272600289c89827 0x2f423cec0050f39 0x21825e8c23f0502) (w 0x1852430c239078e 0x1f1a60ac62f066e 0xb42c086dd17aa 0x2f4460a823901d2))))) (q (q (q (q (w 0x1606608808f10fe 0x37c02a87d5122d 0x1606608808f0b02 0xfbc55d8055122d) (w 0x3341aa86a1108e 0x126c2c0835106ae 0x282c3de88f88b03 0x245c452802d0fe2)) (q (w 0xa844e4879d0d3a 0xc26f84c90b02 0x30440478009000a 0x21fe19b85288b03) (w 0x19ae3358337142d 0x245a4e4c88f0b01 0x16045c589c90f3a 0x2e6a2c0cc11011e))) (q (q (w 0x23c004800306ea 0xc4c16e825f01ca 0x160446b8005121e 0x109c3fe43759822) (w 0xb741ba83e706f2 0x235c487825f0626 0x14608858101ca 0x134454d855c84bf)) (q (w 0xfdc02d8be686eb 0x160608781f6884f 0xdd61ba87311499 0xaca46bc85b0fad) (w 0x23446b490f806e 0x27263678340922f 0xaec03c82d30d55 0x5f416b8434942f)))) (q (q (q (w 0x2aee60785e29537 0x86c3328b4f0a3d 0x1b744ec87c6969f 0x3054609830f0632) (w 0x276642d802d11ae 0xc5c36e8bd501d1 0x2bc36e4b9b8632 0x8e44fd84a114aa)) (q (w 0xd0412382631256 0x2f643e38b9b0616 0x136c26f84c91612 0xb4c60a8c1309ae) (w 0x245c46b89d105ae 0x2be42d802d04be 0x1a8c13189d90615 0x97c48b88d7015e))) (q (q (w 0x10f435540af90b6 0x1ac221ec7db0026 0x2fc418544d78dae 0x235e015827689b7) (w 0xdd248bc31915dd 0xc5c45e437589a2 0x213c03c89c893b3 0x8ac113830494ab)) (q (w 0x2fc0ea8a769737 0x2fd43384bd18186 0x97c35d82cd0136 0x2f9e1418a1f12f6) (w 0x15fc155806f0d39 0x135c27286d7061a 0xdb2155c08d04be 0xb412f8bf517b6)))))) (q (q (q (q (q (w 0xeb4158436d97ce 0x1fb40b4833f028e 0x15fc0dd805b01ae 0x1c403784230612) (w 0x1bfc15584e306da 0xaae5f3808d04be 0x295415382e712f1 0xaac18c8aef0612)) (q (w 0x27641418213011a 0x23da155c0af17ce 0x27b441c83f70d06 0x1a7453d803b0072) (w 0x84c155800b00a2 0x2bc12f8be7011a 0x13245a742ab8506 0x108e24c836d89be))) (q (q (w 0xc6454089fb12f1 0x6440f6836c89af 0x139421184d703aa 0x50406b813d005a) (w 0x1c40dd81bd0d3a 0xb5403986b110a2 0x305404689d105c6 0x2bc15586a10fae)) (q (w 0x10e41ba40af84be 0xaae24f82cc8283 0xdb61a983550805 0xdd618383c30551) (w 0xb0c1f4836d0632 0xbcc109808d0fb6 0x2e82211c0af17ce 0x1f9c158857f0d62)))) (q (q (q (w 0x108c3dd83090fee 0x23410987db06da 0xb0c1f48be705e6 0x1f5c211c0af04be) (w 0x174c19b85d689af 0x23de1f280ae8dff 0x276631a83370c35 0x224c35088f706e9)) (q (w 0xd0418b82f30426 0xdd621184d7015e 0x27e636784af13f1 0x2956185892b04c5) (w 0xc6418b89b3060d 0x23dc27289f914aa 0x23410986a106ea 0xbcc21180af04be))) (q (q (w 0x1a84183437589ae 0x98c04682130616 0xbcc1ba82c7058a 0x97c057842309ae) (w 0xdbe1b78966815f 0x2372155c2830555 0xaac408437580a2 0x1b1a211c0af0557)) (q (w 0x127424c81391532 0x13442b2802d059a 0x108c3eb41398506 0x23ac05d89e88847) (w 0xc1a26bc25912ca 0x8a401b84d71286 0x27dc36682590566 0x2bc1ac825f07e6))))) (q (q (q (q (w 0x21fc29248dd8846 0xb40e4866510ff 0x23de36e8c150f8e 0x259e46e84231126) (w 0x1a744d9ca4b0375 0x5ec04e86f89497 0x1cc4d946f994f6 0xb9416e869d0016)) (q (w 0x97c19d83090a0e 0x108c46e808d015e 0x259e057887512ce 0xcde2b183370acd) (w 0x22b41e689d90ece 0x137c36e87c70392 0xd04183889311ba 0x108c1798213005a))) (q (q (w 0x259c05783e706da 0x1b743358a4c9367 0xcdc016894d0402 0x276419584d10676) (w 0x1ff404689f911ba 0x259c1f3836d1366 0x2bc21182f30426 0x1b72211c0af10ea)) (q (w 0xb417388a310f6 0xc1c18483370f8e 0x108c26f82c50e8e 0x2bc1798213011a) (w 0x108a335c9d90d42 0x1cc525487b867e 0x29fc16e800b00e2 0xc24211825f0cd6)))) (q (q (q (w 0x97e057808d10f6 0x2aea335c8c3015d 0x25d4451814f1426 0x2c16e886f05ce) (w 0x12645f180e10856 0x1f1c264866b04be 0x21ec184802d10fe 0x1f6212fc08d015e)) (q (w 0x97c15d89f704b2 0xd64179808d0426 0x1f5c12fc423015e 0x10ae44c8b3a8847) (w 0x2bc12f82ab0845 0x23e40dc40af8936 0x2be057866a84bf 0x17142e587570b69))) (q (q (w 0x108e11487ce8557 0x89c335c3c3060d 0x108c36681650552 0x1f3e1f787bb062e) (w 0x19f4366828509ad 0x91243dc3ef0fb3 0xc6418b863f0c12 0x2016402821e91bb)) (q (w 0xaa24b3c3191735 0x25d614682950d9a 0x45a39dc73b054d 0xa5415283b31192) (w 0xf2c12280cb051a 0x19224d9c3ef05de 0x20a24fcc56b141a 0x1dd401684df166e))))))))) (q (q (q (q (q (q (q (q (w 0x137c50689d89427 0x3c0098708941b 0x1eb445647098012 0x1eb601684df079a) (w 0x1eb4526c6651829 0x1b740168313141a 0x1f043e2887f066e 0x1a843848307015e)) (q (w 0x137c3b389d88f5b 0x295619b802d141b 0x295424a83cd11a9 0x1eb4526802d09be) (w 0x21fc3e28709060e 0xb43e086a10dba 0x19ac45647ad815e 0x19ae26f83e506da))) (q (q (w 0x137c3358a1313f1 0x1f02335c02d061e 0x1f2419b48d5815e 0x1c243678a5493f3) (w 0x23b436e81c30d42 0x261a3d6c7ad11aa 0x27e246ac02d015e 0x1b7405787c10382)) (q (w 0x2724509c9d9005a 0x1f5c35087ad0e12 0x137c4c387668f5b 0x2a060168a55815e) (w 0x2aee2e285190c85 0x2cee32a8a550ae1 0x16c24a4c0851291 0x1eb2299c53303a6)))) (q (q (q (w 0x27043c54b4f90b6 0x30c05f850913ca 0x19f418480850af2 0xfbc1ba8167015e) (w 0x2fe1a088ed005a 0x1f9c12d83a51335 0xe96057805b0946 0x1d8c29a8a990a2d)) (q (w 0x198c16844d189a2 0x13244ba88b7074a 0x2724268887b07de 0x2bc4c387ad02ce) (w 0x2d3c01683410656 0x1b5c1d6899a85a3 0xe96057805b0fce 0x2fc18480850181))) (q (q (w 0xfbc33e837502ce 0x19f41d28930817f 0xb41f784df0992 0x261c168816710f6) (w 0x2cec3d680af005a 0x1eb40b3802d1392 0x14ac3328b5485a3 0x33c06480cd06da)) (q (w 0x2bc016898705a2 0x19aa168c7ad07de 0x59c5a783130a46 0x261c3d684230d9a) (w 0x2bc4c38533015e 0xb43d684230fce 0x70c3ba863689a3 0xdb42a58b550aae))))) (q (q (q (q (w 0x3341a9863f0b82 0x134406783510192 0xfbc05782d1061e 0x21421e42d18f5a) (w 0xf5606083d489a3 0x17f44e48a550c51 0xb4414186e10aca 0x2a042b2452b805a)) (q (w 0x1e1a299c2d10506 0x85c24c832105d6 0x1b3c374802d09be 0x17f437085330d8e) (w 0xa0c26480af0dbe 0x2932168c52b05a2 0x125425788f31206 0x21fc3eb83170476))) (q (q (w 0x14ae0e988128643 0x1392299c7b51025 0xb41a0892b0642 0x1f5c168831711aa) (w 0x29341f5852a8643 0xb4190887f0a57 0x2a43ed432191aa 0xb44190824f0566)) (q (w 0x74e0e988088ccb 0x189c195813909c9 0x74a09cc2830cca 0x4e41a0826b0946) (w 0x70c1908527005a 0x2bc36f82d11016 0x4e614186650c4e 0xa5c26f84c91009)))) (q (q (q (w 0xb44c3832107ee 0xf5209cc0af0272 0x2aec2d641c38176 0xb464c3821e83a7) (w 0x27643e08201137d 0x137c26483370f8e 0x11fa190c02d015e 0xce42dd43d593ea)) (q (w 0x151a293c0af0b7a 0xc8219cc5450672 0x96c49b462790b6 0x19ae4f282168ccb) (w 0x33c06481cf0eb5 0x67c43384ba8d8f 0x1104057833b13fe 0x7e44df46e1892a))) (q (q (w 0x224c58685270672 0xb426f84c90dc2 0xab219cc6270272 0x1b3c13683ef073a) (w 0x27fc0cf84bb045a 0x2bc363833b08fe 0x189c24a81390882 0xa0c335419f8672)) (q (w 0xce40cf8893015e 0x283419b419f8272 0x23b405787c1037e 0x14ac27242ad805a) (w 0x23cc136847f095a 0x6fc156832f0d9e 0x1c2443f87c10fae 0xcec01680af0d42)))))) (q (q (q (q (q (w 0xab60cf813911da 0x4e415688930fad 0x279433683b2855b 0xccc2418873039e) (w 0xe943fb82e51366 0xe2c1508375017e 0x252c33283e9129a 0xab40b38a971392)) (q (w 0x67c09c80af0d8e 0x21ec39d40bf8676 0x59c54b89c9017e 0x1b1c19d82ad033e) (w 0xab205fc0af0272 0xa0c05f821713ca 0x1f242b240bf815e 0x2bc36f81bf0506))) (q (q (w 0x4e405f88931016 0x2364498419f805a 0x6fc26f84c90dae 0x18a424c80af0dbe) (w 0xa0c4058217033e 0x224c156802d015e 0xcf405fc139017e 0x12644e086fe8273)) (q (w 0x2bc3e083eb09ca 0x1f1c0168a130a66 0x2bc3e0887f066e 0x12120cfc8f70dba) (w 0x220c1bf844f039e 0x27e2156c3e71146 0x1f043e3802d037e 0x27fc5864337815e)))) (q (q (q (w 0x218c26043398882 0x2bc3a3844b13fe 0xcdc4ec8a4d017e 0x1f1c43f802d037e) (w 0x1a843eb819f0632 0x4e405787c10e12 0x67e087899a8273 0x91219bc2690609)) (q (w 0x2b8a1d2c6390c0a 0x4c4e643b38102 0x2e72264c22d0456 0x1443e144df83f2) (w 0xb0c47e84d70752 0x59e3328167017e 0x1b24284832d0281 0x5062c385010a22))) (q (q (w 0xc841618bdd1819 0x2bc0168987017e 0x50601686270282 0x19042ed84750a95) (w 0x59c0a084d10c7e 0xaec19f802d0cca 0x85c31380bf0642 0x2b20a0c0af0506)) (q (w 0x2174190416780ae 0x270429c41418282 0x2bc2be85790a12 0xaae05782aa88eb) (w 0x155429f87570a9d 0x1ef440182ab037e 0x14414287c317ba 0x2bbc268802d08ea))))) (q (q (q (q (w 0x85c0a083190cca 0xb0c15d80af0506 0xc82016c0bf0642 0x2a52016c02d13ca) (w 0x1cc0fb40af8782 0x4e44f8802c817f 0x16da09cc4e1005b 0x2ec431a41418f8a)) (q (w 0xaae4d388ea8507 0xc8600f801b0615 0x19321eac48707a9 0x17c223ac4e709d2) (w 0x98a268c5b708d2 0x23434e830b0642 0x149e04589ca89c3 0x21aa295c89b1121))) (q (q (w 0xcca299c02d0052 0x24241a382950fa6 0x19ae1a88a0e8c4f 0x19d2336caff0811) (w 0xf7c2f846758522 0xf7c31646a18bd2 0xa5445b46dd8c1e 0xed433a42918522)) (q (w 0x11a42df46df851a 0x1ba61c589688dc3 0x24ac2708b9704c5 0x17c237fc08d0616) (w 0x9ea384c5f708b6 0x1f4c3a588f10596 0xcac1eb8659068e 0x1b14575427b805a)))) (q (q (q (w 0xb4447847503ae 0x224444d856a8e97 0x116c195892b0c4e 0x126c447827b0e96) (w 0x14ac2b8427b805a 0x126c195892b0c4e 0x2baa13dc02d04f6 0x1964299474b805a)) (q (w 0xa443a8bc28a67 0x223c23a81d70d8a 0x21d4316845b005a 0x189a13dc27b0c66) (w 0x223c29984758936 0x184c23485ba8a67 0xcac4958b9e8eaf 0x11d444781d70d8a))) (q (q (w 0x13423b1c27b15de 0x252437f876303fa 0x134623a853303ae 0x14b2299c06b0b15) (w 0x2bbc153458b82ba 0x13a427585f2854f 0x134644784d10ec7 0x1dd632184690b89)) (q (w 0xcac49587f9054d 0x18bc27481d70d8a 0x11d42f681fd111e 0x15ca13dc27b09a2) (w 0x18d4195892b0a56 0xcec016827b08ea 0x11d622d864284f7 0x1e5a268c04d0029))))))) (q (q (q (q (q (q (w 0x1b8431644e9809a 0x1b8622d85708a57 0xc923c3c73503f6 0x13bc30c47ad805a) (w 0x13bc2f647b58bd2 0x2bc42f947c18c66 0x2d2418547218e42 0x1f1e270808d013e)) (q (w 0x19323e4c93313ad 0xfb42c6447588ea 0x29cc41e88888fa7 0x124c0eb80290936) (w 0x1f5e016827b0fa6 0x9ec3eb8a070e41 0xb424983248faf 0x2643708bbc864b))) (q (q (w 0x23418482cb064a 0x9ec19587d30d2e 0x1b860eb8786864b 0x2412192c3250fad) (w 0x15223c3c3c107ca 0x29cc31788891372 0x75c014849b140e 0x17b43e0802d04f6)) (q (w 0x1e92192c3250c66 0x2a9c31f47a587ca 0x1f4e04789388f83 0x73c2c6839711fd) (w 0x1f5e4fd808d0302 0x207423f8aef0d9e 0xc9424d86f50882 0x84073432584f6)))) (q (q (q (w 0xd1c12a890d0616 0x2464122425587da 0xf041f2866b123a 0x200e18b86ce8ff3) (w 0x75c24d86d58daa 0x17ca13dc27b064a 0x259c57943258d1a 0x9ec10984c88d1b)) (q (w 0x9ee24d82f303ae 0x1c6432a84ef0bf1 0xa4418389508e33 0x201624d83e51542) (w 0x1bfc4448b110b69 0xb413d849b14e6 0x24ac19d889105ae 0x9ec2e6849b0c4e))) (q (q (w 0x197e172865e9013 0x9ec2f188090bbd 0x24ac24d8627100a 0x196434b8b5a9013) (w 0x1fbc5ec480b805a 0x202c3f7c08d0faa 0xa54146870b0e32 0x1552405c33b0666)) (q (w 0x17e40a884d30cde 0x202c2458b510caa 0x1c2c07488050e32 0xccc14a828d1012) (w 0x24ac24d86270cbe 0x202e10789949013 0xa54146870b01d2 0x201432f862f0666))))) (q (q (q (q (w 0x159c2f682010c4e 0x1c6440486350bae 0x2026495827b0936 0x204e31a84eb0bd9) (w 0x193c2e589df0aa9 0x1be4214483d8bf2 0x185237cc2f3011a 0x19642f487571056)) (q (w 0x35428e4867805a 0x13a42db486b8a5a 0x4c243dc5210be2 0x156c2b58517009a) (w 0x1964433887b0ef2 0x1bfa433c7630f7e 0x1de42f646ff8fde 0x1d8c433848b0ace))) (q (q (w 0x1bfc27c883d0f7e 0xfc407f892b01d2 0xa9c21083af076e 0x1fdc1998295111e) (w 0x189c43c865f05ae 0x24ac404831915de 0xb419140e98936 0xfd406c8b24852b)) (q (w 0x1d8c36885f881b3 0xc8e08780b6854f 0x86c0a681f913c1 0xd7e0e0835e8843) (w 0x189e32180d50b89 0xd7a368c3e50dbd 0x35450385df06fa 0x222412a83e30bba)))) (q (q (q (w 0x178c277845f14e6 0xb42e685b50ba6 0x206c3eb847e8dbf 0x1b7c22086ff8dea) (w 0x3a42ed88030d9e 0x95236fc49b04f6 0xd54544824514da 0xd1c48484470662)) (q (w 0xcd212ac0e90936 0x80c10281b7071a 0x20143fc8a950cd6 0xcc424d83c107ca) (w 0xd7a1c6c0e9065e 0x1854309837d15a6 0x1a5c2f486190b76 0x14ba1afc6590e42))) (q (q (w 0x24c2223c643153e 0xe3453587210f8a 0x19ae07482550dbe 0x1d8e29087bf13f9) (w 0x196433585f101aa 0xe34535806506be 0x126c07482550dbe 0x544168435f805a)) (q (w 0x1c841af85b70b8a 0x1b7c1c68a6b00ca 0x13e401680e904aa 0x87a12ac0e914d6) (w 0xcd438a42d18842 0xc6437f86ce86bf 0x6041a884410936 0x100a12ac0e904aa)))))) (q (q (q (q (q (w 0x262a1c6c3e50716 0x200c0ce81330fa6 0x211c1ab82250d9e 0xe409942259536) (w 0x2340804421833a 0x2e1450385df09de 0x1b54493896d0bba 0x173407484a10936)) (q (w 0x22241f186910bc6 0x9ec2e982551612 0x1f4c37c4101805a 0xd443678803124e) (w 0x404074849b044a 0x15d4367410184aa 0x126c2ed84410daa 0x3a4080825504f6))) (q (q (w 0x1bd417f81b4844b 0x5ec2188b4b155e 0x404112844100ee 0x167a074c0e904aa) (w 0x1c4c38589450a32 0x208c2bc82290bce 0x5ac004800f0026 0x1824116822b086a)) (q (w 0x1a3421684b10882 0x3a4116822b0ba2 0x2992074c49b04f6 0x40607488910cbe) (w 0x89622f84650ca1 0x8942e384590b91 0x9ee01682f484ab 0xbe217ac02d064d)))) (q (q (q (w 0xb417d42f9805a 0xbde01682f685f7 0xa6a17fc02d0651 0xb414e429b805a) (w 0xa660168298853b 0x1c5a14fc02d053d 0xb44134327805a 0x15d6016872e8653)) (q (w 0x2502025c02d0095 0xb4400465f805a 0x19601680648cd7 0x2222346c02d11c1) (w 0xb446746d5805a 0x1bfe01688c68dbf 0x20aa27ac02d09e9 0xb4421470b805a))) (q (q (w 0x19ce01686728e27 0x54a38ac02d0e39 0xb45da4153805a 0xb60168aac8e2f) (w 0x17d238ec01b12b9 0x1b3c397c65309d6 0x1cba3bcc63d0c0e 0x231445747d7879a)) (q (w 0xc743e687d70fdf 0x18f43bc87bb1126 0x1eea3bcc2c30c0e 0x2541c4894f0492) (w 0xfa41618779063e 0x113407a87068ef3 0xe24091847f090a 0x18f418f83bf012a))))) (q (q (q (q (w 0x12f40c887068faf 0x914225881d0906 0x181c31e83cd079e 0x18f430389c88ff3) (w 0x2040da85c69003 0x1c1c0c6802d00fa 0x11dc23e84c10242 0x102446286310716)) (q (w 0x1f341e685510806 0x224c3128801061e 0x18f426287d70d9e 0xb639787790c0e) (w 0x224c4a7894d0201 0x181c31e86250632 0x112c3fc84b888fb 0x1de622589a88c4b))) (q (q (w 0x18f43a382c70d9e 0xf94397802d0c0e 0x8ec18e8624805b 0x1f5e1168bac8c4b) (w 0x16da3fccaf90c51 0x1552400c5cb09d6 0x17c2401c54109d6 0x9ea402c64909d6)) (q (w 0xd443a3427b898a 0x13ac2f74809845a 0x13ac2f3481b8c82 0x20417c48278c16) (w 0x20f601288549057 0x13ac30d804d0a69 0x3d45b448439662 0x48c23f8485088a)))) (q (q (q (w 0x2bbc1df80950712 0x186c27585e8877f 0xb6447802c90ab 0xc160b287f70609) (w 0x235a433c24b05f5 0x234044826784ce 0x7c00b827690f7 0x1b3c3e683be90ff)) (q (w 0x169c1a883e51012 0x11043eb832f0662 0xe2436743bf892a 0xefc18c8aef08fe) (w 0xefe24a84410fae 0xb3c441c32d0d19 0x4041f486749113 0xcce5cd8a5f0666))) (q (q (w 0x256a33ac01b0f39 0x654229479d8932 0x2a22229c8a3167e 0x7e4405489b8932) (w 0x13642628666918f 0x199e2a885f50a62 0x112c0e780f514b1 0xe6c52848cf832a)) (q (w 0x13940e782ad01ea 0x65446786a911ab 0xdfc18c88a3167e 0x2b7c333864b07ce) (w 0x18f40cd822515da 0x1e2452842258c0e 0x6f40ca8707078a 0x121445186e90bea)))))))) (q (q (q (q (q (q (q (w 0x8942e384d9098a 0x181c31e893f06fe 0xb145b0466786fe 0x1b3c050882e8d53) (w 0x1c1c1e7863d1126 0x1ba430386ed0396 0x171c33386210632 0x12643e34789844a)) (q (w 0xcf443c862505aa 0x1e2416182c70e8e 0x188418c86070c7a 0x189611285c70cce) (w 0x13843e388a503d1 0x11fc1fd84e5011a 0x1d1c43c82d505ce 0x171c303863d0586))) (q (q (w 0xc64312894f044a 0x1cca0f4c6670c42 0xc243fb82e50fce 0x11f444983fb811a) (w 0xc64312894f03d2 0x199c322862108ce 0x7a611285c70c7a 0x181c31e86cf0e75)) (q (w 0x194c24c881088fb 0x18962b782010e6e 0x199e0e5841f0905 0xc7c4eb802304c1) (w 0x3664b581cd01b2 0x1e4270807105b9 0x18f4351889505ce 0x23418481e90c0e)))) (q (q (q (w 0x188418c82250b8e 0x1a9c32f861689c3 0x224c23e85070fb6 0xc64046830909c2) (w 0x7a432584d50c42 0x97a23ec2250b8e 0x14c40ae867906ce 0xc64046830b0bea)) (q (w 0x7a432584d9098a 0x97e23e82250b8e 0x57426c84c511f1 0x16bc56e812e86cf) (w 0xd9c0dc89d701a6 0x171c26a84d902ba 0x192c2fa8531044a 0x15ba1b3c47d03d2))) (q (q (w 0x25b432944d58402 0x11f4262880b09aa 0x15da270c1e90c96 0x3640278a2f0eca) (w 0x138403283f501c2 0x97c23e81e909b2 0xd9c04480830a02 0x3662fa82250b8e)) (q (w 0x87212fcb811161 0x17d4298815d0c4a 0x7a4325847d01b2 0x101206cc4d9098a) (w 0xf9c3fe8ae50736 0x62c1c1883483d3 0x2a440dd81e90fda 0x192c03283e701c2))))) (q (q (q (q (w 0x136431e815d029e 0x171c04685f5170e 0x53406c8785044a 0x19bc2a841e98a62) (w 0x17d432884d903d2 0x16ba06cc4c501b2 0x5c451641e98cc6 0xd9e0438750844b)) (q (w 0x21a21cdc08f1241 0x101624284830712 0x2b0a23ec0f50c3d 0x2f220fc1cb083e) (w 0xf9c41640bd838a 0x141e1e789b089c3 0x1382312c44b1145 0x2742337c8c50246))) (q (q (w 0x4e233cc0050d62 0x25c17a46b187ba 0x27424f8992812f 0xa4e149884c8e67) (w 0x2afa39bc3db0271 0x29ac032473b8016 0x1c2e107870a8ea3 0x8623b2c20f0be9)) (q (w 0x19442a881f90392 0x13c40a8831d097a 0x12f617582e90eca 0xbac25e89a90c95) (w 0x80440542e985d2 0xa8e14582a2897b 0x14c23b2cb3d0b8d 0xf743854789829e)))) (q (q (q (w 0x1f6e024829e8e17 0x1fde1a082b70531 0x17da416cbb70be5 0x134c187831112ee) (w 0x6ac0b5854109b2 0x17ac2f682cf0e66 0x28c43ef85f5011a 0x23d404180890d96)) (q (w 0x1b2c3ef85f50bda 0x20c04485eb1462 0x15fa3efc07d011a 0x22e445245918b22) (w 0x233e06f868490d3 0x17d40bd83631609 0x13642f58c0b0db6 0xd8e2f885ed09ba))) (q (q (w 0x21741b1819310d1 0x24c24f80d3146a 0x17aa46bca310136 0x1a40fb46db8db6) (w 0xb3c17d48e182f2 0x23b618882f891d7 0x1b7a478c2b90539 0x23c36546df865a)) (q (w 0x23e61fa837891ef 0x6d406f81790169 0x127c2e649098372 0x1fc42e6490d8052) (w 0x27140a1491d8052 0x24c6196855e9243 0x2622499c49f0eed 0x1ac27c8937893e)))))) (q (q (q (q (q (w 0xa42e6809b0106 0xa56167829480d7 0x43c52287ab0019 0x24440bb800c9273) (w 0x29143d58021016a 0xfc43428597126e 0x1b04052849f0222 0x17342f385ef09f2)) (q (w 0x2d7a035c06b0052 0x1f7c03540b58622 0x21c2035c0290b9a 0x38406e892d023a) (w 0x1f7e3ea87e1033a 0x6d214fc279053d 0xc3c52b492d839a 0xc51480ec9283))) (q (q (w 0xa42e682a1123a 0x251614b840f00d6 0x17324a8c1eb0159 0x24724adc02913ca) (w 0x103c1508945009e 0xfd4111491d8bd2 0x257601485cd128b 0x17344ae89e51239)) (q (w 0x24c42fc491d8052 0x24c45ff882c92bb 0x256c2f48b310db6 0xbcc05680930a42) (w 0x24742cd85ed00d6 0x2c9c42646db8be2 0x28c43658037006a 0x1482416c0290b9a)))) (q (q (q (w 0x14142f9895b976e 0x16440bc86fb121a 0x17342f886db0092 0x247427c806b0052) (w 0x2436161866e8db7 0xa42e68b810db5 0xd8c5a5895c8db7 0x2b4049809b146a)) (q (w 0x34c24e85ed05e6 0x1ac01485cd0faa 0x164451a87de86c7 0x13e43ea817b093a) (w 0x21c41b180290b9a 0x5ec0da892d0396 0xa42e6806b09f2 0x164606f8a2886c7))) (q (q (w 0x17d424e8a7306c5 0xa5c01485cd0db6 0xe7c46085f886c7 0x10c4217893105b6) (w 0x65451f809b11ae 0x6d407881d50eee 0x17b4179817b0faa 0x1ac01485cd093a)) (q (w 0xd1c51d82f88863 0x13e404087030fe2 0x150418884310b6e 0x173403582f309b2) (w 0xd8c2fb82970052 0x2172035c6db0bea 0x17d403585e9093a 0x1ae01485cd0db6))))) (q (q (q (q (w 0x4740c880f11445 0x1f543f0819d036a 0xa42e6849d02f6 0x10c643481b886c7) (w 0x28c404587b914e5 0x173404d806b0bd6 0x10c236dc4f90052 0x1b6c218c08b0136)) (q (w 0x1ac2f581931462 0x1a1236dc0290b9a 0x13e405386db004a 0x17ac0c98a310862) (w 0x1b6e01485cd00d6 0x3745a3849f1059 0x6e436c85ef05c6 0x1f9402e808d06c6))) (q (q (w 0x2f3c5fc8297158a 0x17ac36d869d0326 0xd8e01485cd00d6 0xa42e686db126d) (w 0x1fca3efc36309f2 0x5fc2fb81411136 0x1b044e7830f0632 0x132c056870d0612)) (q (w 0x1ac2f586db09b2 0xd8c27c80290b9a 0x5040d147f38fbe 0x3ac06581691586) (w 0x1eac4db818301a6 0x138c24e81470296 0x5ac2db819309b2 0x2a4042808b00fa)))) (q (q (q (w 0x17ac3ef8527021e 0xa42e685e700d6 0x201a0d1c36309f2 0x201e4e189c5018a) (w 0x2a1c0c683f11271 0x22c05485270346 0x1b6c2f385ef0fe6 0xa42e6806b0bd6)) (q (w 0x1fce3ef836309f2 0x43c5438a6b100d 0x2b404585270346 0x1f7c3f980730d82) (w 0x179c36d836309f2 0xa42e6806b0bd6 0x68e247813880d7 0xb1403f83830f49))) (q (q (w 0x6da1b1c239047e 0xcb438a42e185c2 0xdfc49f88a28a4f 0x209c14087cc8d83) (w 0xff236dc7191036 0x58c24087df818e 0xdfc48684e10eda 0x103c36d82650fce)) (q (w 0xb1418f8319005a 0x206c38c88270f9a 0x9ea36dc2a707d2 0xc3c0168813059e) (w 0xa9c38c83190ff2 0x1b6c18c87f91556 0xdfc49f427b8e32 0xa9c40d882704f6))))))) (q (q (q (q (q (w 0x105c42a427b8e32 0x204c1bf85f1115e 0xc7c187802d127e 0x209c18c87f9063a) (w 0x13ac153881b0e32 0x252c3dd427b84f6 0x1c64016840f1036 0xa5236dc2a704f6)) (q (w 0xe24132881304f2 0x1eec195894d0db6 0x209c26182c307d2 0xa9c016840f1036) (w 0x9963fc827b0e32 0x200a143c28d050d 0x13ac2f242958102 0xa5417d46db8b9a))) (q (q (w 0xb3c346855e852b 0xbee38c82a7005a 0xbec275868d0ae5 0xa9c0168813059e) (w 0x88c36d42fb8e32 0x9ec1a0832b05f6 0x131414a42fb8ff2 0x77e04981de852b)) (q (w 0x1fe4275caf71009 0x12415b826510aa 0x10dc46d889e8fe7 0x130c3f988039146) (w 0x9ec38c802d098a 0xa9c17d82c704ca 0xb3c40947f3904e 0x1c64153802d0fe6)))) (q (q (q (w 0xdfc27547f38ff2 0x1fe438c80490fe6 0xbec15b826510aa 0x261441a44eb854e) (w 0x120c200844f1096 0x1ba424f8485167e 0x340038acc8fe7 0xa7241ac985105b)) (q (w 0x72c41a80651086 0xa5440086e90fe6 0x215420784cb098e 0x209c3a382b704ca) (w 0x9ec27582fb1036 0x1fe42728813059e 0xa5638c82a7005a 0x92c402837f1005))) (q (q (w 0x130c40982cf052a 0x9ec38c802d098a 0xb1c13288550ff2 0xf9441382a705f6) (w 0x23a41a04265854e 0xf9c448810114be 0xaac0a4429587d2 0xaae52d8a2b0226)) (q (w 0x73c1558adb00c9 0x201426587c71002 0x207420281bd05aa 0x127c36d847f0802) (w 0x21e41738863152a 0xb0c15082c50e8e 0xb4207894f052a 0x209c40d827b04ca))))) (q (q (q (q (w 0x2352155c2a70e32 0x2cfc2278309011a 0xa5415588a308a6 0x994016840f129e) (w 0x209c3a3871904f6 0x192155c2a71036 0x73c57080c3134a 0x131c1fd80851002)) (q (w 0xe2c1bd88050996 0x91c14a867d1296 0x209c4a68101060a 0xb4207894f1036) (w 0x120c1728309054e 0x994155834105de 0x1db2162c27b0e32 0xb560e780cb00b6))) (q (q (w 0xf2c065805b02c5 0xfec16a42fb8906 0x9144b982b105f6 0x253408082c50666) (w 0x252c1c58827052a 0x253c40d82ab0682 0x9ec016840f04ca 0x27c4132c2a70e32)) (q (w 0x192c27885f484f7 0x2843c887ee852b 0xaae150879a854f 0xb165aa84f11445) (w 0xb560a686ef0f79 0x1c8217dc2791591 0x13bc5114305863e 0x13bc36543cb959e)))) (q (w 0x125421644018a22 0x17bc2f38244880b 0x17321d2c3a509e2 0x157a216c5df09e2) (w 0x18ba227c56d09e2 0x188a275c5ed09e2 0x99236dc5eb09e2 0x719892e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(20,516155),(22,136905371951218),(33,1085464278965002406),(34,3394610770115943407635),(37,463914747386011655),(48,833266548525547670),(49,4612231017210325729309),(50,11677450286),(53,524351),(59,9335174031210079281335),(60,1026937277300465858),(63,132506722140365),(74,9187564047075276095689),(75,4501419935183594037259),(80,1121528814205788361),(87,76473782548160517324259532),(88,1342097980676988938),(89,1121529912375042229),(90,4464630027627910078486),(91,873792345753075846),(92,873796743799586950),(93,124804368777350),(94,122105197422657603369189401),(95,9224322399191897948307),(96,873793445264703622),(97,873797843311214726),(104,107214464712872),(108,16241320050),(115,71939609680754869359984774),(116,133605495595214),(117,1035927981128999046),(118,11745411211),(126,113813011087535),(128,69521389061617488005497026),(130,601694174053664785228046057536),(134,576496490122706969),(139,837765199746654346),(148,34760712756848120325087279),(152,33249260347934903093248014),(153,1094478076094898346),(154,71335109796399563205386415),(155,76171477315281164759916679),(156,576527830432464958),(157,71939609680763667063554182),(160,136351656181817),(169,21270122666335881140438523609698410510),(171,932356186829086862),(173,819750800968704143),(178,132505044336838),(179,113809789468807),(192,1139547611231699126),(193,1089971177462849682),(194,1089973376486105234),(195,113811936952455),(196,968376736504135827),(199,623997044361407791257462661287),(201,14429921343),(206,9224466514930870706330),(207,569514986882342018429739950214),(209,4722897970854976249918),(219,9335137996365880787138),(225,623997346519066691626903617670),(227,1026919682631098536),(232,118210855911559),(233,594280738807008908822534692914),(236,562985691509047338),(237,851247403742150682),(238,549472143847800858),(239,698125016411553834),(241,619043166591594869076782170258),(242,62266837853094002950226054),(244,73146432130146144822427665),(245,8781492448434473623694),(261,9335178533709792370861),(264,76473782579687914745594029),(265,13087727702),(267,117660227911766),(273,1949883),(274,968375087236817043),(280,1121529911972421813),(292,9335174027911947329752),(294,463045192032726535539801505838),(297,132505044328583),(298,136355683680375),(303,133056410607751),(304,963883583378350214),(305,1035941177416278150),(306,2064513),(307,4706088545755149215797724698706054),(314,1094478076094660755),(317,1695873),(319,1486230763086635018),(321,138546787082267),(323,121509860958346),(324,9335178535360469106861),(327,1126030763894612138),(328,74962293182703810289180872),(329,9224462022877323542698),(330,133057014145138),(332,495439944778072134),(333,495439944778072078),(334,495439944778039310),(335,914291202797912078),(336,16242229475),(337,114912589373578),(338,1071986468854513851),(339,616566986052641299475461693634),(340,614091106047893552814687387848),(341,1139543762806816938),(342,75264524642109967363121334),(343,74962256325246109491724454),(352,563016481593065532),(354,1080962878159519873),(358,14362820694),(360,41543202562141549107725508762447364152),(362,8855509125902761467953),(364,133055269994707),(365,117661972979858),(366,133055135768722),(367,133055269986450),(368,76473450448206100268859561),(369,73148498557346151113310342),(372,626473226671329863322577674287),(378,549489738181591066),(379,531473140380483606),(380,531473140380385302),(381,7489927596308643373082),(383,549489187821797402),(386,131955959603329),(387,1026940026482163906),(394,9187505488733838868674),(400,118761685377159),(401,7158178969948368552070),(402,131948912025659),(403,4612217506412718727230),(404,563016481593212990),(409,5111763976740803816161729043824816),(410,124806650757288),(411,972895731106586825),(412,9335174031209676865718),(418,932347939015483531),(420,133056142303399),(421,9224214310602153345171),(422,33853944681719847509622818),(423,13724918087124272185396),(431,76473745663674068514472104),(433,76473708761178723518529705),(434,9150368735829206351897),(435,972895731307700371),(437,76473708765686720051503284),(438,132507124932816),(439,74962256325246109492125894),(441,119309226336310),(442,130855844044939),(454,1121528814205796521),(456,1080992019110232232),(457,74962293209714411527602344),(458,873798944500670602),(461,972895730905047175),(465,4464621029226359283768),(466,1080980472493310081),(473,4243142982560129671193),(474,1126030762283770029),(479,1139547611231822045),(485,1116991675178483841),(488,616566986126356214876518875309),(489,9335178522163913654445),(490,621521163913794005111881080892),(509,40213812391270004075166613182692786359),(510,1135041812513890484),(511,72846562349427417951903886),(512,1116972981198831745),(514,1139544862452629714),(517,1040432681274704047),(521,8412557571359201657000),(523,4243215057748501389391),(525,127558852591782),(527,9187564043223428407462),(528,9224466514930870706315),(529,1026940026482188491),(530,134156727763122),(531,932341339932147846),(532,6752183951195412414550),(533,73148793777319922036564137),(534,131953878638650),(536,7932942225992777425031),(537,1139544311891157173),(541,76471531802160004332847150),(542,8412683685344585105555),(543,64685206127272410331078795),(547,4868347791148453765398086013026351),(548,1026919682631073959),(551,16107184156),(552,1117025214175510701),(553,76171514204273961841918163),(554,74962367019201004297076870),(555,1026938926433427591),(570,1117024664419229808),(574,8929061901823307538601),(582,138554706968699),(593,114363102445743),(606,4722929494949835956253),(612,1126033510593151158),(616,5387070839944347246607),(618,1089939836951339069),(619,69823436044572409723961478),(621,69521204589669852747317382),(623,6973445756352400326703),(624,1121528813870252208),(628,3800385093794521276433),(629,16107184218),(633,136903627784342),(634,576529479699906619),(635,15089887040847405711394),(636,12215238719),(637,2711851),(638,1035908187906162790),(639,41543202562141549476718963977211977862),(640,1089951383434608754),(641,1080944184179867760),(642,2048241),(643,9335137999663073304749),(644,80273610948636),(645,1121530463943147702),(646,8375371313497647243314),(648,1116972981198831736),(649,824256049930616982),(652,4464575972337149952047),(657,76473708765682323615711426),(659,37783433386475137605541914),(661,126456051982426),(665,102266997989527),(668,80273610948632),(683,1044962122311327951),(698,4722915982503162921015),(699,1040432130981970062),(700,819735405792378934),(702,837749804301860922),(703,8486326530506415587462),(704,9224214307853374275723),(705,927821796849270862),(706,963869287847886934),(707,80273610948698),(708,64080595611984007657504902),(709,1035890043547820081),(710,16980533486),(712,6899906538517656944782),(713,1026919683100868776),(714,1135006073687965820),(715,1126003273486426266),(718,74962367014717751138255046),(723,9224471048769685340372),(746,1117010367815032890),(768,1121523863249158325),(783,8929061902373466005673),(784,133056343752823),(786,9335174030110903435477),(787,8855473083357954695207),(811,11677868081),(812,131956832059503),(813,1026942225639678146),(814,1071970524325290126),(815,65289927052778483911098447),(816,131956831797359),(817,576496490189807633),(818,118761685901447),(819,1121515066753458342),(820,133606233923782),(821,576523981604839483),(822,72846562344924363180482619),(823,1121528813870252205),(824,69520134534379144305860742),(825,4722915986902954598462),(826,133055336538247),(827,137454927315139),(828,69521167655635012883234963),(829,614090803816416130059610947782),(830,8781623074816718921863),(831,119310837670039),(832,71939498959765728715653262),(833,72544330862995813078220968),(834,102816082608270),(835,33249260347934903160397866),(836,828762948495392903),(837,76171181649373509183799343),(838,414381199000559645),(839,1126032413161791658),(840,12483674175),(841,102266795728959),(842,136354878636151),(843,136354878374007),(844,102266258858047),(845,8965991420966902775942),(846,118209782169742),(847,133606502359210),(848,126457662529600),(849,118211527385238),(850,12483256384),(851,1089984367172657233),(852,1139547611097522381),(853,8412683686994054316182),(854,8929061902373466046630),(855,1139548161054187691),(856,4722915986902954262575),(857,139104396050640),(858,1085498367919587535),(859,118211392749703),(860,1044962122311065775),(861,963850593868234838),(862,927841586246377526),(863,9297816617319285096494),(864,9187577559523090268354),(865,355820107844632593),(866,16912957563),(867,16711983286),(868,1134987379708313724),(869,80273610948672),(870,1040449725382910154),(871,1139536064882999490),(872,1126032412826509485),(873,1135025867581948108),(874,12483674158),(875,16778911919),(876,118209782366271),(877,131955757686870),(878,126457662529626),(879,5071204093573932203134266942660634),(880,9150620953899537244219),(881,139105000005852),(882,1135043459901522039),(883,1090003616613032137),(884,1121528812863414441),(885,1040432131183337622),(886,9335174030109896622264),(887,1071970522580246698),(888,133049296502877),(889,1117010367815278650),(890,1139547611231617208),(891,1126033512875180210),(892,75566829811910882765193350),(893,80273946034240),(894,78624410157102),(895,4612217506412920422462),(896,102814740168794),(897,102816082477195),(898,8412710711340798935190),(899,1089970077414260850),(900,136354877857856),(901,549504033309073455),(902,113811198787734),(903,136355683164224),(904,133055269232704),(905,4722915988552020713534),(906,4501523518525920698394),(907,69517588577404914498134038),(908,2056321),(909,8412683685344585539734),(910,8781474434036232544391),(911,1139547611231748312),(912,16644964481),(913,9039481125597178724412),(914,1035945575462789254),(915,131956831969391),(916,68723772203067),(917,1044962120432017583),(918,70428415467721786926940354),(919,138554706501746),(920,138542827675707),(921,12550815883),(922,1035930175722233917),(923,4722915986902954401854),(924,8781492448434473517195),(925,8781523974182225010827),(926,1135002767971557422),(927,113257147269167),(928,113261375512640),(929,130857387450534),(930,783706608773414958),(931,1085492868750647490),(932,16913416315),(933,576527830432464955),(934,1071959527463968907),(935,118761685950611),(936,16979050542),(937,1035923583082487942),(938,74962293218737005958398120),(939,1035941176207663182),(940,576496490458251311),(941,16711983288),(942,102816686727315),(943,1126030762283868333),(944,1135039063399211180),(945,72539607816393525679218726),(946,329418256800820112649392842729008528744462),(947,562985691710423069),(948,517946946456313882),(949,12483518599),(951,1035947225669755014),(952,36876591452328370553446455),(953,72544330876522007136649384),(954,1080990366620901488),(955,1126002723596443802),(956,1139547611097432277),(957,51685637364989677113843726),(958,38690238436167345779466269),(959,71939572733228475556675718),(960,8781587041617827709063),(961,9298280542513307254996),(962,136355683942519),(963,139104395796656),(964,1089933786348920879),(965,837768498281513018),(966,136343804387383),(967,4722911482202070376473),(968,8892357580805304344770),(969,10335928343),(970,1126030763894202507),(971,463901001410535438),(972,66524816007216),(973,139104396001450),(974,76473487157030168680571050),(975,8375384824296529354802),(976,139104395952309),(977,136352528539703),(978,5132063720829625326867595944067266),(979,76473782579687914745856205),(980,1071960626908471438),(981,1071952929991499918),(982,549489738181656602),(983,9187564047074940698790),(984,1085497268072218825),(985,851250702679785520),(986,136353267327054),(987,1071952930192801934),(988,9261233907786281304210),(989,132505916866767),(990,131953072807985),(991,16106528815),(992,136354878759031),(993,1040449725315760270),(994,16643465271),(996,571983612963129092403693600828),(997,589330793735931501662757781691),(998,1121521666105114818),(999,74962293173692212585300175),(1000,1139544311555645621),(1001,972895730502393991),(1002,1094477526070509718),(1003,137455330025667),(1004,71939609635728220680216770),(1005,644075225155715142),(1006,1126033512673747122),(1007,1135041812513890473),(1008,1094477526070542490),(1009,1139547611231781052),(1010,101167351849095),(1011,114363102478511),(1012,9335178504020361101482),(1013,1085485721589465289),(1014,16644513965),(1016,1017926778034184330),(1018,1117024664621359281),(1019,8117540230430156472390),(1021,9335137994166119268546),(1022,16779190503),(1023,98967590600794),(1027,623978908260229533159916683398),(1028,132506386596049),(1029,576522879072960559),(1030,4722929492202801815581),(1031,873801694353686703),(1032,16779108559),(1034,76473782525637019884339388),(1035,576496490391142429),(1036,553978492321456153),(1038,136905573990569),(1039,131953878589552),(1040,124806851911818),(1041,1094498968359362743),(1042,9298239980426826743983),(1044,544971293200973880),(1045,4353827965996116664345),(1046,589328374629706489465985630350),(1047,9335142504911968256201),(1048,1126034609567867050),(1049,16309403835),(1050,596759038434409457844330233998),(1051,1040449725517127830),(1052,932341341543014542),(1053,1071971074416271499),(1054,109413756493959),(1055,75566645394017988109516938),(1056,1094477526137757862),(1058,9335178532060927746253),(1059,1099011914909311159),(1060,1121515068766748853),(1062,1126032963588931754),(1063,9335174029561080512725),(1064,116010826260627),(1065,1085494518957400233),(1067,1139547609419407541),(1068,1990894),(1069,1990863),(1070,2048207),(1071,16308986031),(1072,9335151513212076794050),(1074,2072687),(1075,4353895519991332724758),(1077,1035927973007777808),(1078,9298285015872874889370),(1079,131955691249870),(1080,810743601982406719),(1081,15906570445),(1082,1990887),(1083,1094473127419191359),(1085,4706088545754927845858890942316695),(1086,562999985160208413),(1087,8560262142083443318919),(1088,9224444017824729743498),(1089,562999986703786013),(1090,9224218816399394660499),(1091,1071971074416656519),(1092,4612203982418153529373),(1093,544999334170386520),(1094,8781582535269421269127),(1095,1990897),(1096,69521204589670402503540930),(1097,136903963369680),(1098,75264635363109006095343816),(1099,126456051843135),(1100,8781690634856899731625),(1102,9224493566767821938869),(1104,8781690634858376126599),(1105,1121530463808970968),(1106,73147945028910507017592978),(1107,9039931538342447481026),(1108,1139547611231781084),(1109,1040450275608510671),(1110,596759038729620380975490383928),(1112,1089998115900416135),(1113,9224444023323630477517),(1114,35667370430758769427931215),(1115,74962293209726508034818248),(1116,1094477526137757831),(1117,623997044361407791257462669479),(1118,1089989871509561545),(1119,968369587530244159),(1120,139104530301141),(1121,2048231),(1122,1121528814205984976),(1123,851250705901035567),(1124,1071971074416402571),(1125,68915671629080378624761991),(1126,9224444017824461447343),(1127,842273747377438855),(1128,562985691509022737),(1129,133603012305043),(1132,16779190479),(1134,977399330868134008),(1135,1126032413162070221),(1136,9224214310601817776275),(1137,4464621029226359300121),(1138,1139544861982556347),(1139,6604483882421530288210),(1141,4353949565386219896854),(1142,4464643538427194843158),(1143,824254399454986286),(1144,4169459600052776476686),(1145,1089989871509602502),(1146,517963990832963606),(1147,7932924193449842917440),(1148,1040455772025512102),(1149,62126769504303),(1150,74962330121229603585056975),(1151,1139548160517415093),(1152,1071986468854390954),(1153,1085498367919333575),(1154,1085498367919333552),(1155,76171477315283916290687186),(1156,58639802162356030840946826),(1157,133606166700245),(1159,8781587041621317828747),(1160,1089975025887764626),(1161,619043166554678859631886024850),(1162,75566792792319196128297106),(1163,16711983319),(1164,1139543211306008777),(1165,139104395927753),(1167,932346290217803914),(1168,76169300311222052193616014),(1169,136903225057464),(1170,1126003273486409882),(1171,1094493471136735379),(1172,133055337078985),(1173,16913244361),(1174,1121496924475957398),(1175,9187564043225576104141),(1177,102816753819802),(1178,127008090284167),(1179,102816284008602),(1181,71939646596776408078729384),(1182,8929061901822569136274),(1183,9187564043776204415170),(1184,977344347165614150),(1185,114363102503110),(1186,15503679663),(1187,1121523315976560841),(1188,133605160050835),(1189,76171514204269013838307544),(1191,9298280542513911234761),(1192,8781492448434473582734),(1193,1121530463137759433),(1194,6604483882421463040082),(1195,1139547610493149365),(1196,139102986395821),(1197,4169428079254035759118),(1199,8781695141206782566535),(1200,133055471313042),(1201,842273746773524627),(1202,1040450275608486035),(1206,2072807),(1207,1139547611097399465),(1208,97318457401512),(1209,136903627743435),(1212,5111783787408652626005325860470984),(1213,100615448510550),(1214,1040428282691272873),(1215,8966090515553747280019),(1216,132505044336711),(1217,619028659481759492426704306310),(1219,136351656190009),(1222,133606166577322),(1223,8781582535272575656075),(1224,71939498950755776856178823),(1226,4722875425365827223599),(1227,1126002723327918234),(1228,139104530342119),(1229,69520872399639044158505094),(1230,8781546491630270398599),(1231,8781690634856295686279),(1232,124807925784691),(1233,1139540462862303419),(1236,139104597450972),(1237,8781695141208057569449),(1238,139104396050608),(1239,1126003273486385299),(1242,1071953480082710663),(1243,1103514961828012178),(1245,1126003273486385291),(1246,453136230334535913870138818642),(1249,138551150141612),(1251,1067478468093370536),(1253,873796744135131270),(1257,563012080190840849),(1258,6936818046012461760659),(1259,1040432681274695830),(1261,71938244391981243870298246),(1262,13893132463),(1263,508942495712141337),(1265,589328374371474593181169139854),(1266,1695931),(1267,118207634554904),(1268,1040455773166624934),(1269,69823804979453883109982342),(1270,599232499111764944048062873734),(1271,1089989320612429970),(1272,2072783),(1273,4280162600086766542898),(1275,125908511481958),(1279,1121530462130905270),(1280,1071983720074961031),(1281,34156212980577554080808974),(1282,1121528813870096557),(1283,2072817),(1284,824243403734728790),(1285,873799495061913738),(1288,4722659250934311673873),(1290,76171551088753260402974890),(1291,73450656225275166661820566),(1292,1035945575932354699),(1293,6899906536318566621334),(1294,576949579437753854169768378502),(1295,126458200187019),(1296,589315982734204546948254580878),(1297,98967590600768),(1298,96217066496064),(1299,1085464278964977830),(1300,6899870505321450553478),(1301,873797845257437327),(1303,1071953480082833547),(1304,102814740168768),(1305,1071986469122949290),(1307,1040432681274720431),(1308,1094505566838505638),(1310,1094505566905884838),(1311,1126002723596443818),(1312,1071958427885191337),(1313,9335178532060927582381),(1315,1126032413161808045),(1316,12483739711),(1317,4685768994926860601659807998492806),(1319,8818512056613516525702),(1320,1121528814205984944),(1321,114912791191690),(1323,517963990832963654),(1324,72846562326920965626806448),(1326,73450730012249808406995078),(1327,8892357585203820658882),(1328,1139548161054744764),(1329,69823878640316744065187990),(1330,599232500218713724553526886600),(1331,1135033563760001135),(1332,968374534997622918),(1333,2072751),(1334,133606166700233),(1335,1121529913381609641),(1336,4612231017210325721117),(1337,2048175),(1338,9150242661980829327447),(1339,7158165463545855164550),(1340,4908912641489139218137072927146134),(1341,968376736503939206),(1342,118207835955342),(1343,131955691233486),(1345,842269348794163334),(1346,6457112607209724887118),(1347,619028659481759488027248484486),(1348,16779108527),(1349,9298280542513306992820),(1350,4058576456583313965070),(1351,16779190447),(1352,1040449723772100783),(1353,73146875099735434166681735),(1354,9224444023323630354636),(1355,1121529362552316105),(1358,102264648876167),(1361,69521167655632812249342086),(1362,75566239389998634444882090),(1364,132507124932784),(1367,1121521114201645228),(1368,9298262528113656627335),(1369,75264635363083714307678375),(1370,1139513522210095258),(1371,1126033512673271955),(1372,133602945056915),(1374,4612235521359775768600),(1376,76473782584192063122358484),(1377,1121530463808970936),(1378,968376736504209471),(1379,71938244428025984411877514),(1380,4501523517975896342554),(1381,828762948898177171),(1384,927840490828922958),(1385,8486430115490425069607),(1386,139104597409980),(1387,1139547611231748280),(1388,75264524642109965081100456),(1389,4243215040154167599151),(1390,1089984367172116495),(1392,4058752127206894788655),(1393,517946396499173398),(1395,1094478076094898349),(1396,7158165463547801428106),(1399,16711983320),(1401,1135044561695826115),(1402,34155954712645875041427470),(1405,6863017558368784269427),(1406,616549754653358691810852618290),(1408,576496490458341432),(1409,68723839295544),(1410,9224466535823403532434),(1411,563016478237351991),(1412,1990831),(1413,100059920670736),(1414,1139547611231649980),(1415,1139543212379472041),(1416,544997681681326127),(1417,4501523500931586908186),(1418,576496490391207965),(1419,563012080190840879),(1420,101713214709819),(1421,932341341542989959),(1422,1139547611231740086),(1423,626472924550663518751311913154),(1424,139104395854000),(1425,126457662529583),(1428,126458199982199),(1429,11677458456),(1430,2914864813214439653393),(1431,131955220668463),(1432,113253993013263),(1433,783706608773414975),(1434,73148498516796158119698478),(1435,1135039055009423421),(1436,16241868923),(1438,3712052378169726105797230275715086),(1439,1121528813870317752),(1440,130857454854339),(1441,75566829807402332852404358),(1442,569521333742904006832356163752),(1443,76472970648196653763477643),(1445,1139544308938367149),(1446,1071983717994905774),(1448,138554572234864),(1449,7158178965549248299142),(1450,1080962878159519856),(1451,9335178530960006799548),(1452,9224444017823588917418),(1454,8255332416),(1455,517962341498224662),(1457,1026919682966642856),(1458,1049464069583937707),(1459,126456051982451),(1461,1117024661198004336),(1462,126456051982360),(1463,16241352728),(1464,102266796204086),(1465,8855473044873370263623),(1466,133606166577325),(1467,9150548929847785488503),(1468,113255737843727),(1469,1117024663345487984),(1470,9335137993064527020204),(1471,8965959893569615552647),(1472,1892539),(1473,69521167673662056447795350),(1474,1117019163908300858),(1475,136355684073591),(1476,1117024656970113136),(1477,1974459),(1478,1117025764601946224),(1479,1080990362393010288),(1480,1040450275608486038),(1481,113262180917326),(1482,69823878775441777262977166),(1484,1080990368768385136),(1485,14497276099),(1486,4722659249834531618863),(1489,133603213631627),(1490,136353804115984),(1491,75868876871442393124356238),(1492,12483256336),(1493,139104328466543),(1495,75566793013019769407094922),(1497,102262970753082),(1499,4169428079254035374094),(1500,4169428079254035619857),(1501,623997346519066715271772741802),(1502,126450682781723),(1503,7158178974346951868550),(1504,74962256293718160435437736),(1506,1134973634403524632),(1507,126456320450662),(1508,1532079),(1509,118209849516210),(1510,1080990366889271354),(1511,968376736571383955),(1512,9150458859502760444038),(1513,1117024664419237999),(1514,544997681681260569),(1515,102816619479187),(1516,73450729886136376067539078),(1517,69521167570066619963170950),(1518,9298240003517913096331),(1519,594267742928275589939755794544),(1520,131953073193023),(1521,8929174493463661822102),(1522,619028659481759492425294889094),(1524,133054732394574),(1525,102814740168732),(1526,1080966725309087856),(1527,837749804301860987),(1529,76171476761276279998079023),(1531,136351925100664),(1533,76473708765689471380701358),(1534,1085468127255675049),(1535,16174252096),(1536,16174760059),(1537,9335137993064728445102),(1538,1035941176476033082),(1539,599232500034115663481835536518),(1540,4501298320399321505818),(1541,1035945575864393792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2400780130801 0xdfc1f38b408803 0x150404085b68edb 0x8dc11f87fa8f8f) (w 0x50211bc2650486 0x7ec3b44141930e 0x32406683ca8fdf 0xcc43d343cb819e)) (q (w 0x100438c83cb0ff6 0x1b3c4d4471984ca 0xf9433b835308ee 0xcfc13283c10d66) (w 0x99424b8719063e 0x12fc09081c688ef 0x2c8434f87a10706 0x246c3d283c10d66))) (q (q (w 0x99424a8237067e 0x103c01683cb0802 0x190a11bc33b08ee 0xb3c17b433b89e2) (w 0xcee19d85f08797 0x9ec2f484f10c29 0x11de4b6833a8803 0x22a414a84eb082e)) (q (w 0xc6436d830f078e 0x1c8418e83a50662 0x8dc2008265060a 0xc1660587f6846f) (w 0x99426181db097d 0x10b404c816d092e 0xa5422785ed04ca 0x29fc49483a510e6)))) (q (q (q (w 0x76e11b834104f6 0xa745988a7300c9 0xc7613d84cb098e 0x195c07f8b310259) (w 0x131c539884d00ca 0xc7232bc27b0996 0x23cc12381db0932 0xd0415b833914fe)) (q (w 0x1c8411b827b04ca 0x12b418e41db8b6e 0x91c13682b908fe 0xcbc07488f30a42) (w 0x8dc13d82650d9e 0x1c842f985e70bde 0x1c452582628e33 0xb74002800b00e6))) (q (q (w 0xc241d288731152 0x23453f830b0d46 0x99438c834103b6 0x76e390823704f6) (w 0x17cc13284970cad 0x195e4b6826484c7 0x288a351c0f10835 0x11fc22686a30792)) (q (w 0xb241c282691246 0x1c8413d82650682 0x254a351c23710e6 0x99435186cf0962) (w 0x179c2f78721046e 0x994255831c8d47 0xc72255c5210572 0x11fc1388341095e))))) (q (q (q (q (w 0x213c60583a50956 0x99413188730d46 0x76c390823704f6 0x98e2f985210572) (w 0xae413d8c0b0639 0x99424a85f30a42 0x994131896d063b 0x92c14c41db83b6)) (q (w 0x91c14c4263898e 0x103c13186db11e6 0x8dc29082b9098e 0x99419782790be6) (w 0x3a418e426383b6 0x9ec1ac8263052a 0xc12131c26508ee 0x25b413c84c71252))) (q (q (w 0xa2c1d282710e3e 0xd0413d8a7f03b6 0x994390823704c6 0x98e026829a83b7) (w 0xa6612586570675 0xc1614e804d0ea1 0x132c26382990a5e 0xadc0ed84f104ca)) (q (w 0xc1214cc2370682 0x994182c4cb098e 0x14bc11b8341056e 0xb1218ec1db09e2) (w 0xce405981cd024a 0x23cc37a88a9161a 0x188c53f831d048e 0x1c8413d82650532)))) (q (q (q (w 0x8dc1a081db09e2 0x994182852e8167 0x11da14cc1db09e2 0x99436d82990496) (w 0xd0c1ae833a8533 0x1c7c560837b070a 0x1c8426384c5092a 0x18e4302832f0d9e)) (q (w 0x2cc0ed84f1046e 0xa7c1db430584ca 0x11e4356429f898e 0xf2414f86af0216) (w 0xd840698667058a 0x13145398065009a 0x8dc29784cb098e 0xe3c1bd82a10676))) (q (q (w 0x99405986cf0e42 0x76c27886390c0a 0x19457085c4863b 0xdec24b8a73063a) (w 0x76c27884cb098e 0x2a7218ec33b04ca 0x99c162810b10fe 0x1c840e6887b053e)) (q (w 0x1b3c14c82b7046e 0x76c27886390c0a 0xa8413d82650166 0xa7c22385c4853f) (w 0x29cc03287bd009a 0x121429784cb098e 0x11fc25684b1089a 0x76c2788305063a)))))) (q (q (q (q (q (w 0x99405982370e42 0xaa14fc26512da 0x9dc20d80f90032 0x92c19d8385090a) (w 0xa6415b829f048e 0x2cc3678721046e 0x13c431c860504ca 0x79200cc6db03b6)) (q (w 0x7cc53581f1022a 0x1eb43468093085a 0x113c275832b0986 0x11fc25684b504ae) (w 0x9ec07488f304da 0x1c8400c86cf065e 0x13c431c86050166 0x3e6132823703b6))) (q (q (w 0x17140f18ae30859 0x1f40468085014a 0x6f407c82cb0e0a 0x11fc24284b5095a) (w 0x3a414a88f304da 0x1b3c19783310032 0x13c430286390166 0x9ec132872103b6)) (q (w 0x661328a07046e 0x11fa059cb9b0bf9 0x205207cc8a30e5a 0x3e425684b515de) (w 0x9ec13289191736 0x1de452f40f9846e 0x1b3c19e882e83b7 0x79653282d883c7)))) (q (q (q (w 0x95e24b83e50ced 0x131426188e703dd 0x23141ab8746852b 0x12c43d886ce8533) (w 0x4c00a429f8682 0x9242064015801e 0x228c3128298856f 0x15fc03780ac8533)) (q (w 0x20c005800500ba 0x18440ed87b4858b 0x64200827b0bf6 0x2520edc265046e) (w 0xe2419e83eb0492 0x8dc2fd81db0d9e 0x9ec3da82650c22 0x1e7204ac0190802))) (q (q (w 0x2b6c56885d30236 0x11fc0de80f5089a 0x16ec04a80650dda 0xe2419e82b70996) (w 0xb420781db0d9e 0x184411b85fb0f6a 0x6430982650802 0xa5454e409584f6)) (q (w 0x183413382cf10fe 0x21ec16282dd01f2 0x12d4256811b02be 0x11fc56884370962) (w 0x103c04a86e912ae 0xadc307832f005a 0x17ec3678389067a 0x9ec3da81db0c22))))) (q (q (q (q (w 0x99411b80190802 0xb414f88a2805b 0x1ed420081db067a 0x8dc00c85fb0c22) (w 0x168200cc26504f6 0x2944292815f0cc6 0x642f48ad1079e 0x6f4451844d12de)) (q (w 0x251c2c4402d967e 0x440068007079a 0x1e4433788c5066a 0x25bc1ab844d005a) (w 0x18941bf83e71682 0x2745a3402d9146 0x3e624c89ae812b 0x2c7a0edc0190271))) (q (q (w 0x19dc40a423786ae 0x13e403242498782 0x99e24b88d884cb 0x9ee00280891279) (w 0xa561d7828b1529 0x7e41028b010ba5 0x120c0de84970512 0xa26374885715a2)) (q (w 0xa7e5918a470b41 0x291c2d086630a49 0xa42488138856f 0x110415082b6858b) (w 0x1ba442b8ad10512 0x1b4408e84be856f 0xe2412283cf0f36 0x17ec15b81bd090a)))) (q (q (q (w 0x1104150844b0c22 0x2b4400c85e90512 0xb413386e910ae 0x83409c4289892e) (w 0xa242dd87570bd2 0xade00c802d04ce 0xf0415083bf1151 0xa1c4d442d9805a)) (q (w 0x26b2182c3c1075e 0x1134568838b02c2 0xa7c3cd8113060a 0xf5c59185a105b2) (w 0xb41338497056e 0xade0c08be8853f 0x23fc19a82051725 0xa844b786f50fc6))) (q (q (w 0xa2424b83c1056e 0xb614f802d04ce 0x2c2133c11105a1 0x1962058c27f09f6) (w 0x8141e9427f868e 0x67624e819c8513 0x127c331826700c9 0x64430042678032)) (q (w 0xade24e8a88853f 0x151a16cc07105b5 0x17ac0a88019021a 0x60a086c5a30b7a) (w 0xfc416842db80e6 0x88c10b42d18222 0x2392086c10d07e2 0xc1624c82031062))))))) (q (q (q (q (q (q (w 0xc7624c88ff06d5 0x1b3c197838114b1 0x188c5c582168673 0x196c4b7410d821a) (w 0xf0424f84bf06d6 0xa841c186b3018e 0x2b0c1fe8b3e842f 0xd760e088288677)) (q (w 0x23fa1b0c09305e9 0xb621c1c4990782 0xf8409c42d985ca 0xe3e5ae85f48713) (w 0x1a1449b80211395 0xede0ae8816874b 0x3aa1e6c0991811 0xaa075c14b0f56))) (q (q (w 0xddc15980f1002e 0xe14128848504ee 0x2d5200bc3f3063e 0x6d2015c203040a) (w 0x18e42098b550322 0x37c5f6427781ae 0xf4e1f8890086ef 0x4741bb87e10542)) (q (w 0x9de0708277024a 0x40c0f681a917bd 0x2b21bbc27701be 0xddc20981ed027a) (w 0x2fb413b80d70c72 0x4845aa427781be 0xdde0c881451482 0x5e428180550d09)))) (q (q (q (w 0x9dc0dd82770e06 0xfd4500857684ef 0x140c5f6858087fb 0x100613b80830112) (w 0x100428184e30e99 0x3d413b80830112 0x10b613b81ab16aa 0x9da223c169145d)) (q (w 0xcc0f6444b8106 0x6c22580c3021e 0x64413b81ab0c0a 0x111c2718a3e8067) (w 0x52a225c0c7021e 0xe5451f844d89c6 0x181421680330896 0x7b2019c277035a))) (q (q (w 0x138c4f183770156 0x9dc0d581ad0c72 0x100401981030196 0x18ba019c2770356) (w 0x153c31183110796 0x9dc326807d011a 0x10040bd8b8d0c96 0x6bc5f681ec8157)) (q (w 0x13c13b871d0296 0x1c7401989d50a06 0x18c2b6410384ee 0x192c317810303f2) (w 0x138c24c849d0c9e 0xe52031c64d0156 0x9dc3028063021e 0x9dc3028ae880c7))))) (q (q (q (q (w 0x66455940ab8066 0x35c0f68b471176 0xcc13b8639035e 0xc5f687e100c6) (w 0x2ac087804f0aee 0xc3c47a862e8207 0x4845aa80f7090a 0x50c0b784e303e6)) (q (w 0x192c08181b30296 0x2fb402786230fc2 0xcc13b807d011a 0x2ac087800300c6) (w 0x178c0e085cc8067 0x1ccc08a891280c7 0x40e232874a8157 0xb213bc3111055))) (q (q (w 0x118406c43778ff6 0xa9e1e182a68797 0x78a200c8c7097d 0xa6a0f1c63d0c0e) (w 0x1a4442429b95ba 0x2c8407b86b2885b 0x1c1c24787fe8897 0x6dc373879a889f)) (q (w 0x18f430386cf065e 0x7e41e389a2836f 0x1e24174821d048a 0x2ce426984c3090e) (w 0xe3c303863d0e92 0x181c31e86cf0682 0x2f5432842e98e92 0x246c3258b6f063e)))) (q (q (q (w 0xb442d744778e92 0x19445b781c908ee 0x134c2618487063e 0xa6a168c6071672) (w 0x16ba14dc6a7099e 0x9e414d831f94d6 0x2fa43a48487109a 0x11de53587488537)) (q (w 0x4b2168c2d105d1 0x1d92174c4cf09a6 0x12dc0f980a513be 0x1e2417480ff0536) (w 0x78c56e864b071e 0x133c26984c3090e 0x2ce20f1c7491672 0xba61f7829b8446))) (q (q (w 0x6dc22589711641 0x2dbc17481e2836f 0x78e1c782d10682 0x6f40e484850ca1) (w 0x9c42a8847991f6 0x181c31e86cf0cb6 0x78c325838f0e92 0x9bc138847888ff)) (q (w 0xb241e3840084df 0x192c3a484c3090e 0xba43258b6f04de 0x78e1c781e308fe) (w 0x121c16387b30491 0x1e2431e84d30986 0xd02137c74907ca 0x78c13782d1036e)))))) (q (q (q (q (q (w 0x6de0938749071e 0xfc40a380ef0d09 0x6dc18f41e38222 0x81422741b78e92) (w 0x9be3a48b390406 0x121c1378925089d 0x130c10f42719672 0x1941c782c982a2)) (q (w 0x3ec4d6862f09a6 0x11dc037827101ea 0x60c0db848f0e92 0x12fa0c1c1bd0316) (w 0x3044268057050e 0x113c04a810b0792 0x18ac3a4848704de 0x62c0db848f0bfe))) (q (q (w 0x9c659c818302f2 0x133c26181511679 0x124269847700ca 0x26b431742d1871e) (w 0x9c407a80fb05a2 0x6ac0db848f0e92 0x23ec31741838306 0xb46405862e84e3)) (q (w 0x17fc08a87e5016d 0x7e450842e982f2 0x121c38081f30a52 0x6dc2478b390986) (w 0xe3c269847700ca 0x123c59c82e90fca 0x7ca0c1c183036e 0x2dba174c911014e)))) (q (q (q (w 0x121c4d781f91032 0x123c0c185bf071e 0x121c1748b39036e 0x2a32174c1831672) (w 0x121c4db8a610f7e 0x11dc0328749099e 0x60c1c7804909a6 0x2ce417481e101fe)) (q (w 0x1942678a028307 0x3fc1c7804909a6 0xa5218fc47705d2 0x112c530836b046e) (w 0x18bc1f283c1042e 0x60c0ba8011063e 0x17fc3158749090e 0x78408581b7091e))) (q (q (w 0xa8a0bacb3905d2 0x5345874183806e 0xebc07f82a1151a 0x9bc2258183109a) (w 0x11dc03284cf090e 0xf941c7804909a6 0x14a2137c7490782 0x134c24381ef0ef6)) (q (w 0xb42151c049099e 0x5d415181f904de 0x123c59c84c3071e 0x134c23b8065036e) (w 0x134c261899482eb 0x9bc503862e84df 0x11dc03281b7091e 0x1d241c781f909a6))))) (q (q (q (q (w 0xa8e08a89ba84df 0xe5453184771689 0x17fc243826f0546 0x123c3158b390216) (w 0x36c38042d1836e 0x282a0d8c1f10362 0x79c5f282e981b6 0x17fc1ca82d10362)) (q (w 0x9bc15181b7091e 0xba20d8c4871672 0x6c407c85870bfe 0xa8c0db848f0e92) (w 0xb462438b3904de 0xa845d7828d12b1 0xf244268a0b01ca 0x5bc2c382d10ffe))) (q (q (w 0x1d240d881ef01f2 0xa8c0db848f0bfe 0x3e62438b3904de 0x6c631789df071d) (w 0xb22146c3ed0535 0x94c3e5429b89a6 0x298415282ef050e 0xa8c1f283c1097e)) (q (w 0xa3415081b104a7 0x11dc032862b0e92 0x3e42df8b6f09a6 0xa8c0db848f0b0e) (w 0x3e62438b3904de 0x3e404d842d0159 0x9bc59c8175090e 0x26b414d862e81f3)))) (q (q (q (w 0x42c00880fb01ea 0x121c04d89af0eee 0xed20bac1bd0c56 0x29443ff829714a6) (w 0xa8410b802d118a 0x94c47f831d08f6 0x18ac1f283c114c2 0x161c13882a30bfe)) (q (w 0x123c3a4838f02ea 0x134c23b8065036e 0x121c59c826f0546 0x164a016c0f9037a) (w 0x2ff451380f982be 0xfc4466417582de 0xb3c57e88f48363 0x1f40b584630b0e))) (q (q (w 0x5ec0bc85010356 0x6de0bd802d12f6 0x4e210bc02d0271 0x12242a842538cc2) (w 0x118c06c426f8aaa 0xa1e12588ea84e3 0xa362fa8b5f0bd5 0xa2619884990511)) (q (w 0x6da145c28b0525 0xe2403241b78112 0x8dc20142938032 0xf9c3d7423787d2) (w 0xa9624f868e8537 0xa92164c20f00d5 0xe2c15085930212 0x5bc0bd8a8b0676)))))))) (q (q (q (q (q (q (q (w 0xa960db81ab0eb6 0xaaa168c2c90271 0x12cc11b867f0836 0x120408a849903e6) (w 0xa9404a838b0dd2 0x6ac0bd875b013a 0x2560db800f035e 0x1ce211bc01905a1)) (q (w 0x183a152c05107ee 0x16b2155c71711ea 0x16aa168c01905a2 0x19426c8b8110ce) (w 0x169442e85a1059e 0xba624f85af0b46 0x6424f88c70545 0x2bf414642e985d2))) (q (q (w 0x17ac38885ed059e 0xa3601682e90bea 0x25b4426875f0ec1 0x19845978375050a) (w 0x16b413882d107ae 0x454016828d0c46 0x5ac076849f0546 0x6bc0d5807d02f6)) (q (w 0x2560db808d012a 0x8720dbc3190905 0x145a138c5f3166e 0x4441e9428d8402) (w 0xba622d867285a3 0xc760788777038d 0x2a1218fc76d0c09 0x16c0a48345136a)))) (q (q (q (w 0x834035433187ee 0xa44f285988677 0xe2e24c885c868b 0xd9604a836511e9) (w 0x16ea1a2c3450b41 0xcec01485b513ca 0xd161648344871f 0xed60f687a902d1)) (q (w 0x10fc495826b0681 0x2774135c08d158e 0xf4e25183f700b6 0x134c1e983610e19) (w 0xd863f382790942 0x1c0406f8a1b1635 0xf4e01485d70e1a 0x16c4ee836104d6))) (q (q (w 0x9ae25184a107ee 0x15da1b0c5910d09 0x2345638a190226 0x10061fb805b13ba) (w 0x106e07680e117b9 0x97c375806f016d 0x1c3402d89dd0aee 0x19c39182f084bf)) (q (w 0x178420d809f00e2 0xcf42ed8b0900f2 0x10043868361067e 0x16c4ee84cb0052) (w 0xed2033c2c30942 0x43c15287ab035e 0xa963818331013a 0xd141c7806704d5))))) (q (q (q (q (w 0xa92033c06b0402 0x9ae00583f700b6 0xd1401482c31766 0x1eec13542a5871e) (w 0x2342bb85d70ede 0xa9425183d31192 0x16c1c780290006 0x9ae195834507ee)) (q (w 0xe3c1358ac707a5 0xd141fb805b13ba 0xe3a033c067065a 0x7aa135c3450802) (w 0x1c0c04d850901be 0x19c135870d0aba 0xe3c1fb805b0052 0x1dac3864067868a))) (q (q (w 0xb3417d877e83d7 0x1bc2eb86d904d7 0x178412f81eb13b6 0xa44f285e50b1a) (w 0x16c1fb89dd09a6 0x6120f5c70d0126 0x5a42c686d90196 0x1eac2bb82c30e4a)) (q (w 0x20ec2f280fd0cba 0x1c0c01d873b0072 0x1c340f580030016 0xfdc02d89dd0052) (w 0xd141c780670802 0x276c06f8a208077 0xa42e985fb0136 0x2b401d8345071e)))) (q (q (q (w 0x174c49b834480cf 0x26c0bc803b0052 0xe3c014803b0ba6 0xec03380550b06) (w 0x1c0c1a283f1068a 0xa401d85d3068a 0x186418882aa80cf 0x52c27181f7012a)) (q (w 0x1f4562860d09b2 0x2743f086170a8a 0xa42e9810f0aee 0x22404185830dfa) (w 0xd14093838f00ce 0x120c30c41eb8076 0x66447a830f0622 0x138c3d4860f15a2))) (q (q (w 0x6bc0d681f703da 0x1f8430b81eb01ae 0x151437e809d021e 0x1f404480830b06) (w 0x174c562860d00ce 0xd14093838f0076 0x8a415a403b8052 0x2540dc4067844e)) (q (w 0x9401187d48333 0x7b6245871283d7 0x1bda12fc01d16fd 0x1f8408e831d066a) (w 0x644078817b093a 0x2ec1158822854b 0xe9c41142ab816e 0xbc624e88e100da)))))) (q (q (q (q (q (w 0x6d40dd82a50339 0xda45ec419d82f6 0x6ec0ce8ab707e2 0x5ec24e800505e2) (w 0x4cc0a884de854b 0x27941d386150bd2 0x6401d83f100ca 0x6d40de88331716)) (q (w 0xc2c58242f182f6 0xa94102813708f6 0x6541ab800703d6 0x6d4078849d085e) (w 0x1c573817b0376 0xd5c0dd80f11066 0x6d424e842f032a 0x20cc1528b5302f6))) (q (q (w 0x208c11581bb033a 0xaaa09bc17b05e2 0x2d0a0cac7e11746 0x2240468195013a) (w 0x4dc152817b093a 0x81438341379066 0x6660cc81b2832b 0x271a178c0db039a)) (q (w 0x8fc03f42fb86aa 0xcae18988dc80ff 0x165a198c49d0841 0x1104202433f893e) (w 0xda61fb86ee868b 0x28f200bc2bf002d 0x127c15142bf87da 0x6c624f81b08547)))) (q (q (q (w 0x2f6a1c7c43b0da9 0xfdc4c743b5800a 0xdd61f7837487a7 0x202a1a5c49f0695) (w 0x3c39d440589e2 0x108624f8a428837 0x26aa216c3db11e1 0x904430442f87ea)) (q (w 0x10fe00286708877 0x12f2227c76d0d81 0x1db414c447789e2 0xaa61b682a88533) (w 0x252a1b6cb9b1121 0xb0c3e7447995de 0x4c61f0813088f7 0xa4223fc49d0df1))) (q (q (w 0x125c05742918472 0xb8606482e0815f 0xd8a0d1c4630345 0x34441643638482) (w 0x125601481da81a3 0x40219cc3e70671 0xf9441a41019736 0x2ae00580aa8957)) (q (w 0x1a2a138c01904e1 0x2bbc4bc44ad841e 0x54e15c8152895f 0x1f22258c06b0ec5) (w 0x83c59e44b38052 0x12d62778138841f 0x10ea25bc0190439 0x13b4174443b846a))))) (q (q (q (q (w 0x4c610a813085d3 0x2ba10ac2410521 0x8d41b140af87ca 0xd8e04d88a48523) (w 0x922043c0870cf1 0x127c0554249892e 0x54e02681528157 0xfea258c3e30961)) (q (w 0x80c19a43fb917a 0x40444944bd840a 0x60c51944c58632 0x131e07088f88307) (w 0xa542048b650805 0x178a147c28f0786 0x25f214ac53f0392 0x144a217c42f01ee))) (q (q (w 0x18c2da40ef81de 0xa3e14780ae80c7 0x137e2da84690bb9 0x13ae58681251151) (w 0x1cc42ae82010bc9 0x3e60b080f889df 0x58630c83df0c8d 0xee2278c0490261)) (q (w 0x232217dc3af05f6 0xd021d7c3e90586 0x76a154c2a9062e 0x229c1a044fb80d6) (w 0x1fc227893f002e 0x1baa00bc37f0586 0xd0c150841d02d6 0xf642f8441d881e)))) (q (q (q (w 0x9454245138be6 0x1a0a28bc6850136 0x5a2294c05b1072 0x5a6294810701de) (w 0x52420d8025016d 0x27a1b4c05b06d2 0x1c414b805b0a2e 0x2340b4441b8cb2)) (q (w 0xe41428a191336 0xf5c1b4841b0006 0x1c432c805b0e4e 0x3f4142809e8073) (w 0x198432c80710072 0x5a637886528073 0x181a1b4cb730c29 0x17d220dc5d10922))) (q (q (w 0x176a28bc5cd0922 0x2c72294c62b0926 0x31c14f83910866 0x1f5c29486ce8723) (w 0x10ce01684870882 0x3a45c988b50599 0xd0c1cb839d0ee6 0x133426781cb0302)) (q (w 0xe145e3837b1802 0x20741af802d0866 0xf243e6871f0dea 0xb424384410fae) (w 0x1f8c219823d0472 0x86c3524239805a 0x7e426984c3037a 0x9cc37a42398472))))))) (q (q (q (q (q (q (w 0x10cc11c8ad7072f 0xe3211cc6c5005a 0x2274285438d8786 0x20721cec2fb088a) (w 0x11043eb86e30f9a 0x1b1445483c7090e 0xe42219c239005a 0xd7c0c8829f072e)) (q (w 0x2c3437183c10866 0x8e436284eb1152 0x2fdc11cc487005a 0xe460de8bca853f) (w 0x93c3c8890f0fd5 0x22e45ec424f87d2 0x10ce1ec858a872f 0x1b3a222c09905e9))) (q (q (w 0x2072261c5690ac2 0x7ec2f444cd8882 0x230417045478ac6 0xa8c5d742e18782) (w 0x25b41e4810b0542 0xa2610282890932 0xaac3f187ed1171 0x4cc19882a5023e)) (q (w 0x47e10282891066 0x15ac03282590e55 0x2972144c3d907ba 0x103c4a74331800a) (w 0xa9e11f82a68b03 0x1334577819106bd 0x17ca0c8cb0d0dea 0x1ac149435f8d66)))) (q (q (q (w 0x17c42db8465091e 0x643a081388527 0x127c0fb458980d6 0x1b2c2c4883700e6) (w 0x119424782930156 0x2b420786750b6e 0x7dc5448aa28527 0xa4c3868a25093e)) (q (w 0xa4e056840f0cea 0x27ac1f983ab09c9 0x19409885f10b12 0x19d414980ff0222) (w 0x103c03585b708ca 0xa4e0568049091e 0x62424f810b0639 0x17bc01a80b7179e))) (q (q (w 0x103c14986750bce 0x2e041714189815a 0x258c37d82970cea 0xc76046819d0d3a) (w 0xb8c426812514c5 0x1bec3658297006e 0x7dc0f981790352 0x17d42f785ed0312)) (q (w 0x7424f808d033a 0x58a0c4c69d063a 0x28e218ecb210896 0x1efc57a444b87da) (w 0x97c5ff85b70be6 0x17c402486a50916 0x1942f6801d0896 0x97e00f806b00aa))))) (q (q (q (q (w 0x6428281530be5 0x97c03580650be2 0x7400f844b0936 0x148400286fb00aa) (w 0x112e34d893684bf 0xd7e1bd837d06bd 0x2ba0c8c4eb0321 0xf9424b83c11166)) (q (w 0xa4e14985ec86fb 0xb242d5809b0695 0x13f401485dd112e 0x177416485ab0e06) (w 0x1541b0448f8052 0xb242d5848f06c3 0x123e44b80290bba 0x9641e9c28507a5))) (q (q (w 0x5b44f944d789ae 0x29b412245898872 0xf94124458b9216 0x165e1f9895e8b23) (w 0x1bec044802f004d 0xe1c12e80e5052e 0x17dc2f88597070a 0x1b2c2f5845d08ce)) (q (w 0xbe0448166804f 0x27c38643858126 0x17ca1c3c6cb0112 0xa5c01d85978d62) (w 0x221a2ccc6a50032 0xe1417f82790586 0x1ff217fc5f5059e 0xfbc072825d174e)))) (q (q (q (w 0x166442c82fe84bb 0xa5c01d806507de 0x1b2c1c386a50bda 0xe1614b86fa85ff) (w 0xa5c01d825d0b2d 0xe242f8425d8032 0x4dc016838504ba 0x6414b803b00ca)) (q (w 0x17ac01382ff0d96 0xe1602c88ce84bb 0x9c17f86cb04ba 0xfcc45040278bd6) (w 0x1924100856a84bb 0x4dc5c0862085ff 0xe141294387852e 0xe1c01680190076))) (q (q (w 0xe1614b81371702 0xe161c283e90445 0x6e40dd80fb0825 0x14549438786a6) (w 0xe241d6888c8713 0x16406f8b1b0dae 0xc641cd459787ee 0xc04f802e8737)) (q (w 0xbe1cd8385000a 0x1b1204fc01b0f01 0x6721c2c9f113ca 0x208c582807100da) (w 0x122c2aa439b82f6 0x14c0cf45998a92 0x3842b5419f8006 0x16861ee83d900ca)))))) (q (q (q (q (q (w 0xcfe49b89c3067d 0x158a2dec4590dfd 0xf641ed856b09ae 0x1ddc43644d78ac2) (w 0x16f62de85708ac3 0xeac26b87f50289 0xa2411186d70b2e 0xf742ac83d70b42)) (q (w 0xf6c2b183f911fa 0x1572144c3d90ad6 0xa242ad89e50ee2 0x116420788fd0686) (w 0xfe41ed85630ae2 0x159a144c3d90ad6 0x1baa26bc5650b12 0x10e44f9816b0802))) (q (q (w 0xf6c2b183dd0ab2 0x156c2b383d90ad6 0x135e2b2855d09ae 0x135a1d8cbbb0761) (w 0xf6c2b1828913ca 0x15c424484390b7a 0x119443a80d88513 0x15960cd869709af)) (q (w 0x159e232888f01b1 0xa6e22483350535 0x27ac0ad80211321 0xcdc1b6415b93d2) (w 0xb2c441856a866f 0x19242958893066e 0x11ac08680e90322 0x66c34b846501b2)))) (q (q (q (w 0x11ac086831908d2 0x36442d819b0d2e 0x21441b42cb88ca 0x15c02880bb05ae) (w 0xb2a295c351172a 0x254445844d789ae 0x131c09d801f0046 0x13e22c4c3f501c2)) (q (w 0x83452485c7056e 0x13fc55242b780d6 0x1a140888055028a 0x3b42f08a0b093e) (w 0xa41fa80e1068e 0x16ba27fc22d056e 0x13fe16484ff068e 0x5ec24e86d90735))) (q (q (w 0x165e16486910b5e 0x2d8a2d0c1931521 0x22640a486eb0316 0x20f41fe801f0046) (w 0x1ae41a985a10276 0x165c1fa80e1098e 0xec14b82b709fe 0xa5c2d08588803f)) (q (w 0x42c44042b78076 0xc011849f070e 0xa5c1bc83710276 0x103c15b86910076) (w 0x26c2b04371803e 0x127c1c3c7330e8a 0x1a441b880e50352 0x7c20782b707da))))) (q (q (q (q (w 0x9321b8c2c90942 0x2d64209424d91de 0x93439982a3022a 0x127c2d480dd01ca) (w 0xde441e813a81bb 0xdc406e803b052e 0x103c15b869107da 0x37209dc2c9003e)) (q (w 0x64c04681b907da 0xb2415b86910276 0x27ba06ec01f081e 0x2345e781b90692) (w 0x25540da413b8326 0x3940d48386849b 0x26f4348849f0592 0xd0c26c848b049a))) (q (q (w 0x1a4409d85a3059e 0xb24250840f01ba 0xd94399424d803e 0x93403e88ef0a76) (w 0xb24348813b0b46 0x4ee00f840f01ba 0x122c16682cf0839 0x936076882109b2)) (q (w 0x1a144b180550175 0x16840768821049a 0x7c06e813b01c2 0x3765e484f8803f) (w 0x2e200fc01f1492 0xd2c076868500aa 0x224056413b926e 0x6ec06f8a82849b)))) (q (q (q (w 0xb3e41087f0856f 0x24821a4c03b052e 0x2744c181f7035e 0x224007804f021e) (w 0xd2624f84a10692 0x6741a5c2a10fe1 0xdc601d8365852e 0xdc404d80bb0fe1)) (q (w 0xd2400f803b052e 0x6e40de822086e3 0xadc0f38143029a 0x37c03582010996) (w 0x2b41a4837100aa 0x50e1a4837100aa 0xd9601d870306c9 0x50c1b2836117d5))) (q (q (w 0x50e00f83490e06 0x7c01d82970695 0x2a1a1a4c70310be 0x3ac27181f7100e) (w 0x8342dc8003021e 0xe9405480a500d6 0x16e41a480a50152 0x1ac10684a10286)) (q (w 0x5cc58240eb803e 0x405e82208287 0x25a000c15d0996 0x114025800104fa) (w 0x14fc01d82b90916 0x173c2ec857b0a3e 0x122c25483bd0052 0x157400f85dd0996))))))))) (q (q (q (q (q (q (q (q (w 0x1ac25084ef1766 0x6da000c02901d6 0x250424140458326 0xf140c184088097) (w 0x1e2c255810702be 0x92c02581cb039a 0x10e42f18045059a 0x177401d88590bc2)) (q (w 0x176c0358693003e 0x42ef83f10ba2 0x129c21b802901d6 0xa45d984cb0916) (w 0x1ac25080eb09de 0x31410482a28003 0x1f940b787530e8a 0x2b40da81b9087e))) (q (q (w 0x11634882c904ca 0x1f445f82870b45 0x1ac2d5803b09b2 0x12e00f80010592) (w 0x146c5c5842d0b59 0x1240c985a30496 0xec02580ad008a 0x1284348801f0b56)) (q (w 0xe5200fc0010592 0x16bc3f0819d022a 0x1a44164859f04ca 0x7e000801f008b) (w 0x16bc43b849d0dbd 0x1ac39e85590996 0x1284348801f0126 0x10c2025c2c90002)))) (q (q (q (w 0x12c38a85a30326 0x24c04d809d0e8a 0x122c2ac832d003e 0x434882c904ca) (w 0xb8c33a869c8003 0xa5c2d1808d076a 0x1a4416482650076 0x4e200fc045081e)) (q (w 0x8bc1a7404b8002 0x129c27b834d0a1e 0x86c0e481c50952 0x8040b4863b0b1e) (w 0x17d400c86530ade 0x25e1fc848d0aa2 0x123404b87370c95 0x209204bc01901b2))) (q (q (w 0x4441f883b1142a 0x432940bd893e 0x5be24c80eb8c62 0x171c12686071306) (w 0x6ea0c1c5f5041a 0x171c08780d7072a 0x17d4164820d0b5e 0x4740758ab5038e)) (q (w 0x181c31e81f103ee 0x43e01485e102de 0x171c4c180550305 0x17d4164820d0b5e) (w 0x78401485e10c0e 0x43c01485e102de 0x15402785008307 0x171c06b813a836f))))) (q (q (q (q (w 0xb24383820d0b5e 0x7cc0c682050bea 0x17840b786070306 0x35e075810f0052) (w 0x171c28081b7119d 0xb24106809d0b5e 0xa42f0806f0bea 0x22415b40eb81ae)) (q (w 0x26c2d785c70a02 0x17d4164820d013a 0x3ac06b80290bc2 0x3ae01686b081af) (w 0x43e06b80d9042d 0x2cfc35987df02c5 0x13841bf866f1586 0x17d40de81c90ca2))) (q (q (w 0x4ee2d783e10c8a 0x17d4298801903d1 0x5be1c2813882c7 0x36416181630276) (w 0x4ee2a8801901ae 0x6406b80d902dd 0x16bc09d864b07ba 0x185c1f182168277)) (q (w 0x6406b80d90276 0x141c108413b8b5e 0x640874163863a 0x5be535813a821f) (w 0x17d20c1c6730c95 0x6c342418d843a 0xeb453941b78042 0x6360a6818c8377)))) (q (q (q (w 0x2c20e2c0990c61 0xbd408c8031008e 0x49c31880a303ba 0x5a409d81c5052e) (w 0x194c2b781ff0a62 0x25a018c5e1091a 0x17d406b815502b2 0x35c2fa8531043a)) (q (w 0x7fc01886170e5e 0xc62b786530bc2 0x31410380a703c5 0x652023c13b018e) (w 0xffc3f840978406 0x38c15080bd05a2 0x52c0a38501004a 0x25c053809b013a))) (q (q (w 0x11c09d83f10222 0x25e06b818c808f 0x1baa051c7870491 0x251409d40a78316) (w 0x38e15d89428163 0x2c6058896d0061 0x17d208cc1211549 0x51e0b7865309aa)) (q (w 0xc419f8047101d 0x181c04b8409078a 0x4ec1f5816f0032 0x43c1ef86170586) (w 0x60c0a380b10c8a 0x36400c80b10c8a 0x622018c02d01ae 0x4640f740479462)))))) (q (q (q (q (q (w 0xfd40708145146e 0x1a140bc8a24812f 0x1e5436540b181c2 0x24dc04b80690e3a) (w 0x44424f80b10dd6 0x28942bb409787ea 0xe52058c6eb0106 0x1bac05881130bce)) (q (w 0x35e1ed82c48163 0x9a4203842d0be5 0x12412382610a42 0x17a41cf81490e56) (w 0x226407780fb1482 0x62c03781d50e1a 0x3b44e58a0b17a2 0x3842f3846d1162))) (q (q (w 0x36604b80b107ea 0x17a206bc0d70061 0x3e42f980d700b6 0x288c08387b7028a) (w 0x640b886ad039a 0x17341fa80e10bde 0x17dc38880970162 0xf6c3a540ef81b2)) (q (w 0x17cc22380270bd2 0x61406380cb083e 0x6406c85f701de 0x2c42e683f501c2) (w 0x166c38880970a2e 0x267c07d8104804f 0xfd4070840b028a 0x288c091869e818f)))) (q (q (q (w 0x5cc06380f716c6 0x3842f782bf068e 0x5c451540c78162 0x2c42f785e70b26) (w 0xc2418c870e81b3 0x1cc41b85e901ae 0x1ab40c285f30a66 0x15dc06c80cb02be)) (q (w 0x2c42e680e10032 0x1ce04b80c708fa 0x2d8c0b888f71279 0x17bc23e80730226) (w 0x31c058809701c2 0xf6c3fe85f280e7 0x17a41d5870f0e96 0x164c41b8899039a))) (q (q (w 0x14cc0c5810717c6 0x9c039840b028a 0x173405880c70a2e 0x3842f78019012e) (w 0x144c013c59b07ea 0x222a039c3f907ba 0x155204bc523178a 0x15342a481ed13e2)) (q (w 0x150c18382810d9a 0xc642a984ed0a96 0x11ea058c5450076 0xf6405840c7842a) (w 0x1b342a680c70a9e 0xc642a280790502 0xc4c2a58543060e 0xf1c2cc82e88163))))) (q (q (q (q (w 0x166435840c78aa6 0x13b422d81f9097e 0x2c240328151043a 0x152c2a18307018e) (w 0x126c18c855309da 0x1504058829701d2 0x31c5398b2a818f 0xc2063c54d0936)) (q (w 0x154c2a1854b012e 0xc4c18b830f018e 0xaa204bc3190a9a 0xf943a382150786) (w 0xc1c18c80970a9e 0x25e189854b0a86 0x155421c84e708dd 0x21d4018852308b2))) (q (q (w 0xc642a98317061e 0xc4c183807f06f6 0x1fe04b854b0a86 0xc642a983290061) (w 0x2c403f854f07b6 0x167417e89068163 0xc642a584a10162 0x1fc04b8313062e)) (q (w 0x15542c6852280ff 0x25c1f6831300fe 0xc5c2a585430632 0xa45c0853e80ff) (w 0x111203fc09700fe 0x8342a04097865a 0x152453885368163 0x13d206bc553018f)))) (q (q (q (w 0x139c547853b07c2 0x126c29f855308b6 0x15342aa80d70062 0xcda06bcb8b0a7e) (w 0x1eec1a08a5f05a6 0x25fc127853881b3 0x9bc025854881df 0x152c06c80190796)) (q (w 0xf7c2aa807f0a86 0x1502025c54d0a8a 0x3a44a740f78ece 0x35c03f804b0202) (w 0x8ec077894e8097 0x14e207cc5430a96 0x25cc15880511292 0xfa433e80f9048a))) (q (q (w 0x12c2a182c300fe 0x109207dc0d70a96 0x7ca082c2ef05ca 0x20ec1d7849d13fe) (w 0x4144e585330356 0xb9417784f30906 0x19f43dd854301f6 0x1fc02582c307d2)) (q (w 0x6f407b40fb81ae 0xa5c01d82ef0906 0x14f2082c07f0f76 0x1f9c29d879707f6) (w 0x25cc0a682b10092 0x3ec08282450666 0xfa433e80f90a6e 0x35c02587bb0586))))))) (q (q (q (q (q (q (w 0x1fc2a1854b0a9a 0xb0c3ec404b8aaa 0x9bc55e40d787ce 0x154c018832d0872) (w 0x3da07cc5370aaa 0x6f42aa85370002 0x1fc02580f9167e 0x12e02588750a92)) (q (w 0x3a41f4867d01dd 0x364367832f067a 0x150c2a5804b1332 0x22f441740d980fe) (w 0x297c06c87470d9e 0x12c2a1854b00fe 0xcbc3dd80ae81df 0x12c15080ef047e))) (q (q (w 0x12a057c0d900fe 0x2caa025c0af12da 0x2c429f853d158a 0x13a42a240af8052) (w 0xc2c2a0815104b6 0x1534025854f0a7a 0x3aa058c07f126a 0x1fc058830b03d6)) (q (w 0x64057804b0a9e 0xc2a058cbc90a76 0x2c41e58b6d03d6 0x26c29c89350a9a) (w 0xed2058c9e700fe 0xc84214805d12ca 0x1e5c2a640d985e6 0x1402e896501d7)))) (q (q (q (w 0x153c2a0853b02a2 0x36429e80490096 0x2f244f380b1015a 0xc8429c40ef80fe) (w 0x1fc05880ad01de 0x14f2058c51513ce 0xf7432f40eb81d6 0x2a402885450572)) (q (w 0xae402f40ef813a 0x54407587c30a8a 0x27c42cc405f8a82 0x15143e18b6d0272) (w 0xfc020805f009a 0x153c1ee8019015e 0xae4131403f8096 0xfc13c82850a8a))) (q (q (w 0xfe025854f07ba 0x1532020c0af1659 0x1042a287c30d0e 0x14f401f80ff007a) (w 0x27428a80ef14f6 0xf740a880b10006 0x153c03f8bc90a76 0xf62a080af0096)) (q (w 0x153c28a83b70a6d 0x14fc2a080190096 0x2643b4403d807a 0x1060c08030807f) (w 0x6c2025c88f0061 0x18ca02fc22d0452 0x1274018407f91ea 0xfa416182b0815f))))) (q (q (q (q (w 0x3ae21a80308163 0x89c11481650bf5 0x3de2c6803081df 0xc207cc8750061) (w 0x2de45db40fb90b2 0x41e02a824c820b 0x1792087c3310061 0x6439b41198002)) (q (w 0x10e0af80428247 0x2b4a081c0190205 0xb12026c86b009a 0x5dc01841398032) (w 0x51e24d80308277 0xc20aac3470061 0x6410f41598d36 0x5a600c821882cb))) (q (q (w 0xc20b7c40f05b9 0x6423941718882 0x5de00c847082e7 0xb7a0c0c2d30061) (w 0xb5c0184183881e 0x62600c84a4830b 0xc20bdc17b0061 0x5fc018418b8886)) (q (w 0x5f60be803082ff 0x1c420c6c0190435 0x103c3874195881e 0x71620782a08363) (w 0xc20e3c40f0f05 0x20cc01841e19046 0x7a6454803083c7 0x15d20f6c7d50061)))) (q (q (q (w 0x230401841ff8032 0x81e20788f28407 0x1df2106c6690061 0x234c01842158032) (w 0x86600c878e842f 0x203210dc7dd0061 0x103c458421d8032 0x8862078928843f)) (q (w 0xc2117c5a70061 0x643354247924e 0x9362078a968493 0x27b2127c85b0061) (w 0x103c49e4261881e 0x1de03b803084c7 0x12ba134c50b0061 0x6440b426f881e))) (q (q (w 0xa86207847884fb 0x2e7213ac2750061 0x103c10842a98032 0xafe45c80308423) (w 0xc2162c8470061 0x210401841338266 0xb5e3f1803085a7 0x2ac216ecaf30061)) (q (w 0x103c1b542df881e 0x8c6118803085cb 0x213217ac7d10061 0x2c3401842fd881e) (w 0xc7637a8030861f 0x63a190cb1d0061 0x6427a418f881e 0xcc64c680308653)))))) (q (q (q (q (q (w 0x198a199ca6f0061 0x103c59a433d8032 0xd062078784867f 0x18821a3c0190eb1) (w 0x2dd40184349881e 0xd362078b868697 0x54a1a7c40f14f1 0x2c2401841538032)) (q (w 0xdae2078bae86cb 0x187a1b8c40f0919 0x103c1b1437b881e 0xe1e21d803086c7) (w 0x2fea1cac40f180d 0x103c33a43a5881e 0xec62078be2875f 0xc21dac4550061))) (q (q (w 0x103c17143b7942e 0xef6207842a85c7 0x9521e2c0190965 0x3a40184255881e) (w 0xf2e5a5803081d3 0xc21fdc47f0061 0x103c22943fd8992 0x9ee207827a87ff)) (q (w 0xc20d1c0190345 0x6410744078fc2 0x79620781e4841f 0xc21a2c3450061) (w 0x6458a43bf877e 0x2ae20780aa8817 0xb209bc1370061 0xaac018402d881e)))) (q (q (q (w 0x6760ce80308557 0x2452145c40f0515 0x103c4b0441d881e 0xa961528030884b) (w 0xc2214c0190959 0x13ac01841eb83d6 0xb8617080308857 0xc2216c4cd0061)) (q (w 0x103c20d4397872e 0xe761ce80308837 0xc20a1c1430061 0x14ac01844318b16) (w 0x10ee00c86b0886b 0x58a00cc01904a5 0x97c0184163881e 0x97e207838884a7))) (q (q (w 0xc21c4c40f0b11 0x112c01841918322 0xb6e20782da8883 0xc21cdc39b0061) (w 0x9fc018440f9572 0x2dc40e0829e8063 0x28e1f280a284ff 0x76a221c3250bbd)) (q (w 0x943dc444588c2 0x22c00284e512a2 0x5be437816e888f 0x111a225c3d703b5) (w 0x76a223c3f100aa 0x19640ed44538676 0x16fc00085ca88ab 0x11be0df818c88b7))))) (q (q (q (q (w 0x1fc2238c46503b5 0x26c04e80bb084e 0x10742204473888e 0x111c24f811100be) (w 0x12da23cc19b08e6 0xc344d08145029a 0x1c3419d82930fe2 0xb6c52789af03f2)) (q (w 0x11cc4cb819b03ee 0x44423c8085088e 0x514544810e828b 0x11cc23c80850e1a) (w 0xbb40cb807a821f 0x43a03ac30900ea 0x2fc527407b893e 0x1d205fc4e5027e))) (q (q (w 0x2140bf8275030a 0x43e534857880eb 0x2140568447017d 0x1ec087849f08e6) (w 0x21f42af407b888e 0x17340b680bf8bda 0x43e07c85f91792 0x76a09fc14d02c9)) (q (w 0xb40ed414584aa 0x7960f2836c832f 0x16cc03280010b49 0xa408c85d684eb) (w 0x138c0738b668233 0xb6e23885c48527 0x16d2176c1a30b7d 0x62206ec02901ba)))) (q (q (q (w 0xb425a41898776 0x172406e83730b6e 0xbb21b6c31904aa 0xdb408680dd06e6) (w 0xbb6231819681bb 0x82a05ec1550179 0x814172420b8932 0x130c26042e58196)) (q (w 0x95e1e7825686db 0x2b620f2c22103c9 0xdce0628a5102be 0x114a223c40b0ac5) (w 0x1732229c02d0ace 0x10842ee4473831a 0x291c132447987ae 0x114c23c826587c2))) (q (q (w 0x114e0e284970336 0x2ef42b587ef0be1 0x71424b819b04ca 0xb4081426588a6) (w 0x996132845308f3 0x84421b850d06e5 0x12e21b9c3cf0976 0xa2c21b8245065e)) (q (w 0x1e6c11683430832 0x48408e8507120a 0x3340cd816d06e6 0x9941f38497079e) (w 0x1642145c02d0ace 0x231450282c7858e 0x11ca197c3cf019a 0x264319434380c6)))))))) (q (q (q (q (q (q (w 0x7e4145834286e7 0x99419782e50422 0x66c1e7833b092e 0x9961b985708423) (w 0x1142145c3bf0855 0x3340cd83fd0672 0x75c108828b092e 0x159c43281da85cb)) (q (w 0xf94456432f8676 0xcbc14f86a504fe 0xf3c0eb833b0336 0x3341728121058e) (w 0xe4c139840c858f 0x4841fe874714be 0x66c0eb82c7097e 0x80c24b80cd018a))) (q (q (w 0x316108828b079e 0x486145820b0685 0x5de2f8835f02ed 0x81425d843706ba) (w 0x1b3c3d884970686 0x159c19d80c50242 0x3341e782030e8e 0x1f140cd82110516)) (q (w 0x632062c2110516 0xa2c06285f70f8a 0x179a062c33b0422 0xa2c06287a3031a) (w 0x17da062c2110676 0x1ec421b856702ee 0xbbc12b87470d9e 0x33424b84bf0976)))) (q (q (q (w 0xf3c06281f905ae 0x4fc22841218422 0x1b3c3d8833b0242 0x12ec17782570e8e) (w 0xb5c0668497097e 0x8441e780c503f2 0x7e410882d70f8a 0x3a2062c3cf018a)) (q (w 0xb4129412193e2 0x166c035843a827f 0x7b41d7819482ef 0x5da105c01b003a) (w 0x6c0f6820b005a 0x94a00eca25003a 0x1ac2db813f08e2 0x1bec512859b07c6))) (q (q (w 0x6540cb401d803a 0xf8c0358047080e 0xf8c27d40479462 0x1074198413f8b36) (w 0x5de01a8037090e 0x5dc09f84650661 0xd402385b71462 0x166c00e86cb006e)) (q (w 0x17c209fc6fb144a 0x11c2db813f0f2e 0x7436580350f7e 0xfe451286fb0b36) (w 0xf6c2ef401d8092 0x4fe21c8218808f 0x15da0bbc3db0b89 0x17e20cac6eb03ce))))) (q (q (q (q (w 0x1842105c4ef0e52 0x68c2c242118d6a 0x21c416885da8347 0x3241aa83510052) (w 0xb4210cc0cd019e 0x88a129c35106aa 0x118c01682190896 0x32406780cd0b0a)) (q (w 0x88e1a88357058a 0x90431f832b038d 0x80416083530486 0x16541118569065a) (w 0x33406780c91446 0xd441ab82c50c56 0x10940ea8b828447 0xf9c1f480870202))) (q (q (w 0x11b422c843b0c72 0xb406780c9047a 0x94c0328351058a 0xd5c27286e30432) (w 0x40604682230932 0x40431f832b15dd 0x13941eb81a30482 0xd4416282230932)) (q (w 0x33406780c906ae 0x288a080c62b0432 0x33406780c9031a 0x68e3ad81bd0432) (w 0x7f40fd836d0c81 0xd541ab823d03f2 0x4042ed81a30447 0x32406780cd1446)))) (q (q (q (w 0xd440a3822e8347 0x112a11ec24306ae 0x8640ed42418432 0x19435c863684a7) (w 0xd4412983dd07b2 0x15a212bc21906a6 0x139424b859514e2 0x18fc5bb823d0482)) (q (w 0x4042ed85290346 0x18ac06480cf019a 0xd3c0de81688347 0x100c55482c3029a) (w 0xd4c1a886b907d6 0x176c111821906aa 0x33406780c91446 0xf844fb861082d3))) (q (q (w 0x8f610c81db07c6 0x1941f5816901f5 0x86412b8639047a 0x116407c4169811a) (w 0x14a40b489170c7e 0x245c3e081a30202 0x40429481a302d2 0xf7c10886388203)) (q (w 0xd541a983d707b2 0x190409086e282d3 0x18ac243802d0916 0x18fc22f82528243) (w 0x8ba0d1c5c10d8e 0xd44243802d0242 0x68a090c24306ae 0xd72090c1210202)))))) (q (q (q (q (q (w 0x24ec5e485db0446 0x4841eb81690c6e 0x4042e086c70c7e 0x324511835306a2) (w 0x32610c80cd019e 0x10ea047c08f04bd 0x3362ef85dd08c2 0x1732067c7bd096d)) (q (w 0x18b2080c20b09de 0x137a090c62f07b2 0xf4c4ed41698596 0x8ac036808b0606) (w 0x1b40c1805b07ee 0x52c0dd80fc8347 0x60404880210046 0x1b41fb805b0346))) (q (q (w 0x86064822b00f2 0xea44f582930031 0x22c181885d056a 0xec1f78183005a) (w 0x84161806d052e 0x242010c0a9049e 0x2a4159402380da 0xfbc04f80230606)) (q (w 0x60c07d40218042 0x1b4010808d07de 0x4ac026812c8043 0x32412240239646) (w 0x1b606486aa809b 0xc1a03cc0c90e35 0x32433d40918192 0x3f606487468153)))) (q (q (q (w 0x2252095c0c90d01 0x3243e6412d8192 0x4606480108303 0x1a006c0c90019) (w 0x32418a40078192 0x68e064893e8307 0x26420ddc0c908ad 0x324209420b8192)) (q (w 0x86606488ca8423 0x10f2111c0c9076d 0x324211422f8192 0x90606488b6847b) (w 0x113a121c0c90955 0x32406842458192 0x94e0648b6281a3 0x112212bc0c906ed))) (q (q (w 0x3240ba42738192 0x5e064801682eb 0xa3a145c0c9054d 0x324218428f8192) (w 0x56e064815a8527 0x28a14dc0c90535 0x8640cc40a38192 0x2e42064c0cb0396)) (q (w 0x60c010c8ab0042 0x7e405140cb925e 0x7040b2835d029a 0x62e0c5804c829b) (w 0x82153c49303b5 0x16410542b38632 0xaba02cc3f7036e 0xbd4210842f04e6))))) (q (q (q (q (w 0xfd405e81110642 0x38c04840bd82aa 0x84189812a8123 0x1b32071c3f304b2) (w 0xfb4073412b847a 0x82e178800681cf 0x14ba11ec0330bbd 0x44403280ff0d86)) (q (w 0xe2c26985f30c2a 0x49c00c427396a2 0xa411e8be0855f 0x1ac53586988053) (w 0xad603e82f8847b 0x462160c37d0f41 0x8f65c08119847a 0x6e41cb8363003d))) (q (q (w 0x464179808d1792 0x23c428d401f847a 0xb2401d84dd0092 0x4543cd8029015a) (w 0x16ac00f85a30496 0x2740e2803b0592 0xb2413a823d0232 0xb140d78732858b)) (q (w 0x2d5c17e42c58232 0x81408583c906d6 0x2ccc10c82750932 0x7141648119058a) (w 0x23b45954219847a 0x6640dc85b100fa 0x92c08c84d90432 0xb242d5801f0b46)))) (q (q (q (w 0x11200fc03b047a 0xb2415f8745013a 0x10fa00fc01f0232 0x8f408c801f0106) (w 0x1c0c02f8908803f 0x462022c119003e 0x1140d7801f126e 0x6bc04e82ce835f)) (q (w 0x46400f803b052e 0x23d42ff41af808a 0x1d744e5897b14ea 0x664022808900fa) (w 0x6bc0d9811905a6 0x7e00f81af01da 0x1b2424c82870735 0x22441087010002))) (q (q (w 0x64c01d84d900fa 0x46404d809d003e 0xa5c0e287f0808b 0xec1ac8119013a) (w 0x6bc0bd82b6835f 0x238a022c119008a 0xe0c2d880290622 0x3c41e58335155e)) (q (w 0x64c03581ed0736 0x9d424c801f1656 0x82a035c1190592 0xc4408f85b10192) (w 0x105c59581190592 0x2ccc13a85a500d6 0xb2401d804511de 0x11608c809b013a)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,13087326224),(11,1121528813870244034),(12,8855473078960579854398),(14,842253404264603712),(15,12349530175),(16,127008090284239),(17,69520835506088766144372778),(19,127005874454574),(20,131953677172799),(21,9335133469124001595504),(22,1007731),(23,136903090692231),(24,1080988718964031599),(25,1080966727188471920),(28,8855473099305840238703),(29,639039),(30,1761304),(31,4243160997508596293661),(32,1139547610090487922),(33,132502896615590),(34,824243950872879167),(35,1080966172600033338),(37,1974386),(38,116561924391106),(44,968387731888922759),(47,13087760559),(48,833266548525547670),(49,1116994974383554617),(50,11677450286),(51,130855776837774),(54,968389382498779286),(57,100612898152512),(58,968376734557823090),(59,9335174021861613166706),(60,968387733030002838),(61,118210050777226),(63,9150125555743046950934),(67,8486470661088258408595),(71,7932937721842857205875),(72,977399330532540610),(74,1121499123834839191),(75,4612235507614672707613),(79,1071971074416238727),(80,1121528814205788361),(81,139104395690160),(83,8523229028602338467990),(84,74962256325246109491986630),(85,842273196212314227),(87,16845856882),(88,132505044336782),(89,14497112150),(90,4464630027627910078486),(91,873792345753075846),(92,873796743799586950),(93,124804368777350),(94,8855477589711059804274),(95,68723772186674),(96,873793445264703622),(97,873797843311214726),(98,139104395567159),(99,563016481592795160),(100,1121499123834855559),(101,9187564043225576104130),(102,594280738954348670929697456175),(103,1080959572443119676),(104,8781460923237484789902),(107,8892371093803612364994),(108,534855083633995103041322344586),(110,119309226369078),(113,127008023109774),(115,8523413684433464967302),(116,121510464962674),(117,1126024165750882418),(118,11745411211),(119,16174833742),(123,16980492402),(124,1892466),(125,1949810),(126,132505379938498),(128,16912957501),(129,549502383840256055),(130,510065452140415437517313400849),(131,100617059254407),(134,14362787926),(135,1135034111434948663),(139,837765199746654346),(140,1523775),(144,131956831281242),(145,549504033309188158),(148,34760712756848120325087279),(149,1040450825364308175),(150,9187577558973267239112),(152,463901001343385614),(153,846779546565165170),(154,71335109796399563205386415),(155,102816619053134),(156,64878904459323),(157,102816485367922),(159,4612231017210057252889),(160,16644489273),(161,75566202618106577855594610),(162,9150404782770046746686),(163,2056306),(166,9335137935332045471799),(169,36876406926321044676796433),(170,15504007282),(171,932356186829086862),(172,7158178972145177116786),(173,589329282504820464735093113000),(176,1117019165250486383),(177,626473226892798892348353658995),(178,35738289111088),(179,113809789468807),(180,1035930181091385399),(183,1080979922871271539),(184,139104933027954),(185,545000433883217976),(186,72844680538322124993282214),(187,1080963973576777782),(189,102816619585650),(190,100617327632498),(191,102816350888050),(192,136903761952962),(193,1121515618656944322),(194,118211661160562),(195,113811936952455),(196,1067421839351775292),(197,9187582042779671871602),(198,35738289143864),(199,623997044287575753677247668339),(200,1139547609688113266),(201,14429921343),(202,69822365989283351690920078),(203,64878904459326),(204,1121499123901980838),(206,842273745968218226),(207,8486434621845811880075),(209,1121528813937434818),(216,136347428741184),(219,102816082485383),(221,118211392954503),(225,623997346519066691626903617670),(226,15436898419),(227,9298280537014675341427),(232,118210855911559),(233,594280738807008908822534692914),(236,562985691509047338),(237,67078129041470),(238,549472143847800858),(239,698125016411553834),(240,1017928977057505394),(241,15973441650),(242,69521204589671502216544371),(244,1139547610761887858),(245,896319142465953906),(246,842273746773524594),(255,549499633517707319),(257,139104060350578),(259,972895731240714355),(262,127558852591730),(263,55313890766023093968560142),(264,842273747646120104),(265,13087727702),(266,4612208499212188868637),(267,101167351881842),(269,1126024165952209010),(270,563009333156601885),(271,1040433780785995891),(272,118211527385203),(273,7933041317829701451890),(274,968375087236817043),(279,968387733029568659),(280,1121511768487010418),(283,67078129041455),(284,16711630971),(286,1892415),(288,9150670557827942711496),(289,8892204440823505682574),(290,136905574195431),(291,972895729294139506),(292,63229301415995),(294,1121514518608420979),(295,1695858),(297,98967926169768),(298,136351656632435),(299,9335174030109091315790),(302,1040455772629557383),(303,6863013050369096867955),(304,569508639874179046496250413171),(305,6863013045421294633075),(306,136347495391259),(307,71938244445979903808438289),(308,1121530462801936498),(309,323987032954560452126490319833164541550618),(311,623997044287575771271648575603),(312,1135039055009398832),(313,1080966726382739568),(314,16912859182),(315,4464643538427195088921),(317,837770147146031219),(318,35738087718941),(319,837769594503962681),(321,138546787082267),(324,9150148073742861320220),(325,9187564033879190380738),(326,68723839311888),(327,76473782548160517324259508),(328,1139547061341495465),(329,1040450824625995890),(330,1116994966531817529),(332,9335174030111239102680),(333,9187564043223227007144),(334,495439944778039310),(335,12483256440),(336,9298280537015010918515),(337,12617998475),(338,1076463127560872050),(339,531485235276660795),(340,292766964886405167),(341,56524034345510701504708722),(342,75264524642109967363121334),(343,8855473050373008637999),(345,136904701567183),(346,680108420825276486),(347,6899906540167461298326),(352,1139543212044173493),(356,516143),(358,14362820694),(362,8855509125902761467953),(364,121510397894811),(365,72542264341222964734050366),(366,1135044561695432818),(367,9298262513267900473459),(368,9335137980970435944562),(369,69521167655616869062197363),(372,549505682576826430),(374,63229301284926),(379,531473140380483606),(381,9224444017824461389992),(382,1126029662772084851),(383,1135033556780195901),(386,1139540460647653546),(391,1139547609687883890),(398,1139547609419415666),(399,136904701403248),(401,7158178969948368552070),(402,131948912025659),(403,4612217506412718727230),(404,68727396483131),(405,119311441690744),(409,1121523312553697394),(410,124806650757288),(411,8486475169637500330190),(413,516151),(414,35737886384145),(415,69520835470089108868227118),(416,136353804116083),(418,1139547610090717298),(419,35738154827823),(420,126458199466099),(421,127007150415986),(422,136354877857907),(430,544971293200973879),(432,842273747377504391),(434,1433714),(435,972895731307700371),(436,8855473096552094556231),(439,74962256325246109492125894),(440,138550948356211),(442,13960339595),(445,6863017558368448749683),(450,1695867),(451,139104597155954),(452,69823804974949733793914995),(453,16980238523),(454,1121528812326723753),(455,9334903783343110029358),(456,118209782366265),(458,569516195771272647961903939699),(459,69520134538887693346193522),(461,9224389968030856568946),(462,75567051276444000461324402),(465,4464621029226359283768),(466,76473708761177622731669619),(472,7785363769252576936051),(473,4243142982560129671193),(474,74962293020529138156486770),(478,71939609680748272357286003),(482,69822218379288215059660859),(485,1139513522344271986),(486,4501415417289308979229),(488,616566986126356214876518875309),(490,621521163913794005111881080892),(509,7932942225440538411122),(510,1126007121710071922),(511,76171514199764863649734771),(512,113811735830679),(514,62126769537071),(515,842273747041992818),(517,35738087784477),(519,100616455217266),(525,107214866964595),(526,75564763627946491797192819),(527,9187564043223428407462),(530,119311172780147),(531,932341339932147846),(532,1135039051855233071),(534,1139547609419292786),(537,1035890044151799857),(538,69823841881953629843873906),(541,549504033309048879),(544,58639802121807688792850546),(545,131953878499389),(546,549502383840616510),(547,927784408554364984),(550,1130499725147291790),(554,8855473096552765898814),(557,138550679429174),(567,292768064666525721),(570,1117024664419229808),(571,563012080190742557),(572,63229301055543),(583,126453904359487),(586,67078129041467),(593,114363102445743),(600,1080907345573568550),(603,35738289143856),(606,1139535512979595432),(609,139103053611036),(610,9187514494833112236232),(611,1040455772025577647),(616,5387070839944347246607),(619,7986438199),(621,69521204589669852747317382),(631,138550947881021),(632,644071375254183978),(633,136903627784342),(636,12215238719),(638,1035908187906162790),(641,1080944184179867760),(642,2048241),(644,80273610948636),(648,1116972981198831736),(649,131956831281216),(652,4464575972337149952047),(659,37783433386475137605541914),(668,80273610948632),(675,113254932652091),(683,1044962122311327951),(688,9298285015873210433690),(690,16643973175),(700,819735405792378934),(702,837749804301860922),(703,8486326530506415587462),(704,9298280541962477576307),(705,927821796849270862),(707,80273610948698),(716,16912441368),(746,1117010367815032890),(787,8855473083357954695207),(812,131956832059503),(815,65289927052778483911098447),(816,131956831797359),(818,118761685901447),(822,72846562344924363180482619),(836,828762948495392903),(842,136354878636151),(843,136354878374007),(846,118209782169742),(848,126457662529600),(850,12483256384),(852,1139547611097522381),(859,118211392749703),(860,1044962122311065775),(861,963850593868234838),(862,927841586246377526),(863,9297816617319285096494),(866,16912957563),(868,1134987379708313724),(869,80273610948672),(873,1135025867581948108),(878,126457662529626),(880,9150620953899537244219),(882,1135043459901522039),(884,1121528812863414441),(885,1040432131183337622),(889,1117010367815278650),(897,102816082477195),(900,136354877857856),(901,549504033309073455),(902,113811198787734),(914,1035945575462789254),(921,12550815883),(922,1035930175722233917),(927,113257147269167),(929,130857387450534),(935,118761685950611),(937,1035923583082487942),(938,74962293218737005958398120),(947,562985691710423069),(948,517946946456313882),(949,12483518599),(950,136905372786883),(951,1035947225669755014),(954,1080990366620901488),(955,1126002723596443802),(959,71939572733228475556675718),(966,136343804387383),(969,10335928343),(972,66524816007216),(973,139104396001450),(975,8375384824296529354802),(987,1071952930192801934),(989,132505916866767),(990,131953072807985),(991,16106528815),(995,100061397123095),(1001,972895730502393991),(1005,644075225155715142),(1011,114363102478511),(1012,9335178504020361101482),(1015,4243043903368260198426),(1022,16779190503),(1028,132506386596049),(1032,16779108559),(1036,553978492321456153),(1039,131953878589552),(1040,124806851911818),(1044,544971293200973880),(1051,1040449725517127830),(1055,75566645394017988109516938),(1058,9335178532060927746253),(1060,1121515068766748853),(1064,116010826260627),(1065,1085494518957400233),(1070,2048207),(1074,2072687),(1080,810743601982406719),(1086,562999985160208413),(1092,4612203982418153529373),(1097,136903963369680),(1110,596759038729620380975490383928),(1121,2048231),(1128,562985691509022737),(1135,1126032413162070221),(1143,824254399454986286),(1149,62126769504303),(1153,1085498367919333575),(1167,932346290217803914),(1173,16913244361),(1174,1121496924475957398),(1177,102816753819802),(1178,127008090284167),(1179,102816284008602),(1187,1121523315976560841),(1195,1139547610493149365),(1197,4169428079254035759118),(1201,842273746773524627),(1206,2072807),(1208,97318457401512),(1213,100615448510550),(1216,132505044336711),(1229,69520872399639044158505094),(1230,8781546491630270398599),(1249,138551150141612),(1257,563012080190840849),(1259,1040432681274695830),(1262,13893132463),(1263,508942495712141337),(1266,1695931),(1268,1040455773166624934),(1269,69823804979453883109982342),(1272,2072783),(1283,2072817),(1284,824243403734728790),(1285,873799495061913738),(1294,576949579437753854169768378502),(1295,126458200187019),(1300,6899870505321450553478),(1305,1071986469122949290),(1312,1071958427885191337),(1323,517963990832963654),(1331,1135033563760001135),(1332,968374534997622918),(1333,2072751),(1336,4612231017210325721117),(1337,2048175),(1339,7158165463545855164550),(1342,118207835955342),(1348,16779108527),(1351,16779190447),(1367,1121521114201645228),(1380,4501523517975896342554),(1381,828762948898177171),(1386,139104597409980),(1393,517946396499173398),(1405,6863017558368784269427),(1409,68723839295544),(1411,563016478237351991),(1413,100059920670736),(1416,544997681681326127),(1417,4501523500931586908186),(1419,563012080190840879),(1420,101713214709819),(1425,126457662529583),(1428,126458199982199),(1429,11677458456),(1431,131955220668463),(1432,113253993013263),(1439,1121528813870317752),(1446,1071983717994905774),(1448,138554572234864),(1459,126456051982451),(1461,1117024661198004336),(1464,102266796204086),(1468,113255737843727),(1469,1117024663345487984),(1470,9335137993064527020204),(1472,1892539),(1474,1117019163908300858),(1476,1117024656970113136),(1477,1974459),(1479,1080990362393010288),(1481,113262180917326),(1484,1080990368768385136),(1490,136353804115984),(1492,12483256336),(1493,139104328466543),(1500,4169428079254035619857),(1502,126450682781723),(1503,7158178974346951868550),(1504,74962256293718160435437736),(1507,126456320450662),(1508,1532079),(1510,1080990366889271354),(1512,9150458859502760444038),(1513,1117024664419237999),(1514,544997681681260569),(1515,102816619479187),(1518,9298240003517913096331),(1526,1080966725309087856),(1527,837749804301860987),(1529,76171476761276279998079023),(1537,9335137993064728445102),(1538,1035941176476033082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4641648b810b55 0x654247406b808a 0x47e08c808900aa 0xa5c05d838909f9) (w 0x27400f81930076 0x1ac08f81190136 0x3942d5406b808a 0x2ec41081ed056e)) (q (w 0x1ac0bd80af0736 0x7c0c982c9008a 0x11608c809b013a 0x168c35d897b06c1) (w 0xb2404e809b008a 0x11600f81930232 0x258c35d406b820e 0x4643818a2901cb))) (q (q (w 0x64c16485a300d6 0x11340fb4107803e 0x20c0d681ab0646 0x17f40228119020e) (w 0x64c16485a300d6 0x1ac0724107803e 0x168c083804f12f6 0x7c08c81930592)) (q (w 0x1264000862881cb 0x2efc02281f70c3a 0x4642fe8107009e 0x64c16485a300d6) (w 0x4f4072411f803e 0xb242d18107023e 0x462072c01f0326 0x42c341078222)))) (q (q (q (w 0x7c0de83a28223 0x67208fc0e50622 0x46401d8297067e 0x65616480e5008a) (w 0x8f42d5824b056a 0x39401d84d90622 0x67608382c91656 0x16c40e681cb0019)) (q (w 0x4641648109033a 0x2b2006c107003e 0x114164800d11de 0xa5c19f400d820e) (w 0x42616480e50076 0x21c418881cd0b61 0x39408c810b032a 0xd4477801f1656))) (q (q (w 0x24cc08382c9001a 0x11400f8119047a 0x16c41888108801b 0x2cac2038871039a) (w 0x127c3bb80e50592 0x7c08c8045001a 0x2b413c87da806b 0x6ac01a812505fa)) (q (w 0x137424f81f703e6 0x4640068407003e 0xb242d5824b008a 0x4645c0803b01ca) (w 0x18240e68210806b 0x13f4364811f040a 0x2ec2c383890002 0x1c0c0148bbf0a72))))) (q (q (q (q (w 0x7cc0bc81ab02ea 0x64c01d829703ee 0x4640068407003e 0x601a806b008a) (w 0x2f5c16481110d7d 0x138c24c814b009e 0x3401a806b0002 0x6a449b40018232)) (q (w 0x11408c801f0002 0x12641c781f0801b 0x3c402281190592 0x3400f80010352) (w 0x6164800d04ea 0x116c24c8a7309f1 0x608c833b0002 0xb04147400d83b6))) (q (q (w 0xa65658afa803f 0x1fa201ac0010341 0xf2c003c0070422 0x15fc06d8b5104e6) (w 0x121c0bd803303da 0xb440f808d01f2 0x4237854e8067 0x171424381ef03f2)) (q (w 0xee13985f30066 0x153a022c38b16a1 0x17cc01985c51032 0x181405c82a303f2) (w 0x1ae016803b02fe 0x7e42f987bd068d 0x74a072c00100ca 0x1934019800300f6)))) (q (q (q (w 0x1ec072830f0be6 0xec0b580e916a2 0x1ac001802d008a 0x2042001c02d01f2) (w 0x16432c4033815e 0x1bac032403b8cc2 0x17cc221818c808b 0x49c2bf40598002)) (q (w 0x1ee1f0800c80d7 0x11ba072c1ff0c45 0x2cbc02240f18002 0x422a40458cb2) (w 0x1160008044820f 0x1982067c70d019d 0x21f4327410981f2 0x44607f82d48217))) (q (q (w 0x6d208cc0e1081d 0x11424f89f10ac2 0x33c2f9411f82f2 0xf1402e40cf8002) (w 0x177c22180cf0cb2 0x20c2f980ad023e 0x102a067c00b000a 0x171408fc5f3037e)) (q (w 0xf5c009826682eb 0x5d42ef85f3037e 0x14bc06785c50ada 0x772067c0010a9e) (w 0x133c1eb84b70222 0x1142f984430002 0x2fb42ef811f0b8a 0x33c049806900de)))))) (q (q (q (q (q (w 0x1162a780050ada 0x33e1eb82810561 0x15b2088c1bd0679 0x11416d411f8816) (w 0x5d6000862f0926 0x2c48f81bd00b1 0x83a02cc17503ae 0x1bc34e80490f7a)) (q (w 0x17cc02280050afe 0x14ba037c00100ca 0x1bc41b88510222 0x5d42f9805900ca) (w 0xa9a02cc24f0002 0x18bc022806f8002 0x85c0de811e8223 0x188c2f9811108c6))) (q (q (w 0x7fc2e2411180b2 0x11402c86230222 0x166000862f0926 0x20c04280e50b89) (w 0x18bc249804500b2 0xa9c31740598002 0x17434e40e58002 0xc245c78071078a)) (q (w 0x1640058005048e 0x1bc2f981d70886 0x166041862f008a 0x46403287bd0551) (w 0x193423a8b890392 0x75c22180590632 0x153c022806f0be6 0x3e202cc0010c5e)))) (q (q (q (w 0x1643118b9908c6 0x166317804500de 0x11945b5818509e5 0x135c072406f8b8a) (w 0x16602280590b8a 0x724041892d0c99 0xac078818d0b8a 0x153c24c81f103f2)) (q (w 0x402c85df0136 0xac5a881da8057 0xae2f98001008a 0x14015819702b1) (w 0x177c022800b0026 0x1712015c00100b2 0x11ac23181e3054a 0x11602c85df0c46))) (q (q (w 0x2b45c4831901b1 0x2145e4807500de 0x177c04d800b008a 0xd72015c02b00b2) (w 0x3e432c40458002 0xe001881e80b3 0x592037c001025d 0x425b40758002)) (q (w 0x39600081a481b3 0x69a078c0010319 0x419341118002 0x4be0008828823f) (w 0x22b20acc0010ecd 0x403241658002 0x5d600082e880cb 0x9c20a9c00102a5))))) (q (q (q (q (w 0x421d41798002 0x66000801882ff 0x48a0c2c0010511 0x40a241238002) (w 0x8e0008022828b 0x65a0c6c0010889 0x417641938002 0x33600080cc832b)) (q (w 0xaba0a6c0010299 0xac0e140018002 0x320cbc605015e 0x67c00c419d8eea) (w 0x19431380e48033 0x6720d0c7750b8a 0xc006419d8cb2 0x29ac084800c834b))) (q (q (w 0xec5ee81968213 0x341eb866100b2 0xc07c84750212 0x96c0ce403b8632) (w 0x67202cc00303d6 0x62084c00307f6 0x42414b81370eea 0xac00180590a06)) (q (w 0x6607c803b0616 0x153c0df81b70341 0x6403e85f301f2 0xee14b81370b8a) (w 0x67c28180690881 0xa5c09b80190c0a 0x6fc2a7403b8076 0x1f42f9803b0342)))) (q (q (q (w 0xa5c09b85c50032 0xc41b740338066 0xc0400683d70cb2 0xee05e86588063) (w 0x2bc0d28a890ee9 0xc201dc0330076 0x64001831916d6 0xf8c0d240038066)) (q (w 0x1945b580330c2a 0x6fc21440318076 0x3a40c885c50a9e 0xec03280030062) (w 0x6404680330be6 0x660cd81688007 0x9da018c0af0735 0x1264003403388ba))) (q (q (w 0xee0a3839c800f 0x58a00fc497003d 0xd340064059892e 0x2be11c800c80d3) (w 0x63205ec3e30019 0x38420f4109805a 0x1bc1ad829c826f 0x58e0de80f080df)) (q (w 0x7040b984150069 0x5a634a800c806b 0x320b9cb230019 0x2f2412f41978692) (w 0x6e1f880fb0036 0x5240dc80f501a1 0x344030868881a3 0xfc406f801b0f6e))))))) (q (q (q (q (q (q (w 0x3e4591401b8112 0x34619a82fa80c3 0x37e05b814707f9 0x34c08881df0f25) (w 0x6760b6846501fe 0x6741fa822706f1 0x37c05b841b0176 0x1d0a0cec57d0af2)) (q (w 0x2dc1fa819d027a 0x2ec0cd80e70336 0x1422073c0b7044e 0x2c5c18f860914e2) (w 0x20fc24b85870d92 0x131c365806507da 0x89c05d80e70b72 0x39e2be80b70452))) (q (q (w 0x37c263834b022d 0x8a411380bb01ce 0x3bc30240df816e 0x37e5c080de81cf) (w 0x35402487930221 0x2da088c4690262 0x444032413d80be 0x15e40b581e7027a)) (q (w 0x2ec07f82ab01d6 0x37c27e80b70456 0xf5c0c9411189c6 0x37c27e811108c2) (w 0x161c5f783cc8223 0x76430584bf0986 0x2ec075816b0d96 0x9242be822b0466)))) (q (q (q (w 0xfc408b8399023a 0x138c1eb81110afa 0x37c27e80b701fe 0x45e1c2800c8223) (w 0x13f403283e10211 0x121c006410981be 0x4c42688064823b 0x8a441f82ab0af2)) (q (w 0x19408481470176 0x2dc06f84fd0222 0x13c4033413d81fe 0x20fc155857901fe) (w 0x2ec1148111028e 0x19406f84fd0212 0x2ee05b813d0bf6 0x4262be8bef0929))) (q (q (w 0x2ec05b89dd0bf5 0x4f602f8bee8223 0x119c23482130b71 0xf7c00684fd033b) (w 0x4f406f84fd0222 0x3205dc0b70176 0xf6c31740df88b2 0xf6c30d41118c1e)) (q (w 0x29c4eb413d8c9e 0x67e2b2800c814f 0x8d4179832b0165 0x686597800c8167) (w 0x6162b981850ad9 0xc320d2c3dd0271 0x320d3c30b084a 0x3d412941a98032))))) (q (q (q (q (w 0x7a207ac1490296 0x57c0324149878e 0x57e58c8b3e8297 0xbda0cac1950219) (w 0xa040c54035806a 0xd601a807e8317 0x170a03fc3bd1781 0x2ec1dc41ab8d7a)) (q (w 0x170a05dc0130452 0x275a0d6c5c507b2 0xf1403240f581ea 0x38405380f4835f) (w 0x6ce08080f081eb 0x2c0a06fc02d01bd 0x4ac06b41b78392 0x2c1c30d40d78586))) (q (q (w 0x17a42e986190b76 0x50c1a580d08257 0x51c0aa800b050a 0x9441c0820c81a3) (w 0xed40be821b009a 0xb74149802101a2 0x51c429825d11be 0x19b2068c3e702aa)) (q (w 0x50e21c81fd0312 0x48c2ef41898586 0x44400641238ba6 0x70e0ae80748373) (w 0x24601082590121 0x5740e9c27d0ab5 0xfd407a41d78a3a 0x7661b2806481eb)))) (q (q (q (w 0x5120edc8d10c35 0x5dc2dd414586e2 0x776263806482ef 0x19203fc3f500fd) (w 0xa453b41df87ea 0xf9400f402981c2 0x78e0168068803f 0x79e0e28a6b0749)) (q (w 0x1e20f4c4971089 0x10cc06c41eb8502 0x7ce244814283e3 0x1920fcc29105c1) (w 0x70c28f41ff87d6 0x82e54780648387 0xac2106c3df0ac5 0x7ae1f7822303d6))) (q (q (w 0x642108c1cb0449 0x320a4c1490306 0x86611c821796ce 0x1e6c5be811b0145) (w 0xc6c2c040a39806 0x7360e6837a8237 0x57e06e815f0b95 0x85610a841110f9)) (q (w 0x2a2023c0470ba5 0x86e1168233044e 0x32a111ca710b95 0x42c2b640cb8eda) (w 0x19341ed86188217 0x55c4ce899a844b 0x3c05d415787ee 0x21f42b140bb8012)))))) (q (q (q (q (q (w 0x32114c3db0c36 0x1f9c032423382ee 0x836106856a846b 0x2c4a11ec2390351) (w 0x44c0324247977a 0x15602a80648227 0x19202ec12700b9 0x49c33040e181c2)) (q (w 0x13e02780648497 0x192029c05300c9 0xfdc032405b80b6 0x94e093875284a3) (w 0x192076c0ed00c9 0x49c130425b9336 0x6ee0dd806484bb 0x19212fc12713d5))) (q (q (w 0x2904032426193ba 0x9c6386806484cf 0x192139c4a300c9 0x1ae40324275943a) (w 0xa1e199806484ef 0x19209ac13500c9 0x49c1ca42899792 0xa465ee8064851f)) (q (w 0x28a149ca6b00c9 0x29cc03240a3824e 0xa9e0938970853b 0x21a121c24300c9) (w 0x1bac0324087824e 0xaae20080648553 0x56a157c127072d 0x49c02c415b824e)))) (q (q (q (w 0x17e02f806480b3 0x192021c04300c9 0x109c032410f821e 0x46608c80648563) (w 0x19215ac1271755 0x29c0324137826e 0x6e00d8064814f 0x192093c1271699)) (q (w 0x3d403241cd839a 0xa6014806481eb 0x1920abc15700c9 0x23c032407f80fe) (w 0x23e11680ba80cb 0x172c1948b67049d 0xade43e856c8177 0x3215fcb11103d))) (q (q (w 0x13bc02242c1903e 0xb1e43281a8858b 0x902164c2c50a25 0x157c10e83bb1206) (w 0x1a8416182730bda 0xb141eb85cd0bf2 0x87616381a90592 0x17742f88b070c91)) (q (w 0xb1c0d4821d07c2 0x70e0e185de843b 0x87414982bf0d49 0x80c07e81648483) (w 0x23c01686a504fe 0x66c12083e50782 0x874362821d090e 0x8745e981a8843b))))) (q (q (q (q (w 0x281c0d4c21d053e 0x18cc04b85708483 0x584161823504f2 0x641208655001a) (w 0x1ec0d4821d0bc6 0xa7c10e86470032 0x6a611e8097843a 0xeca0a4c0e90291)) (q (w 0x4149421d837e 0x8d600c80970472 0x6a211ec2390001 0x8e40814241979a) (w 0x9fe28985cd012e 0x9bc042823f045d 0xc64332824d0562 0x4040f8810a810b))) (q (q (w 0x8e400c800d0242 0x5b413f8097046a 0x6411e81d90482 0x7a412b410b812e) (w 0x125c047829707ca 0x44c0ab41e987ca 0x1022029c28500a6 0xf0c15e8281026a)) (q (w 0x1d3c026411387ca 0x6ec08d81830562 0x1ec2f8413584c2 0x55e04f818680f7) (w 0x24ac0ab81350e49 0xf940cd805304e6 0x6043dd82570586 0x25c14b80ef0226)))) (q (q (q (w 0x42c1f280fb0216 0x17941f0811e80a7 0x47e00c85dd0b9a 0x47c00683e1048d) (w 0x640e281e90202 0x25c08580530472 0x14e08583e501f6 0x47e08082830ed1)) (q (w 0x299c36e887d0419 0x6a4602816d003e 0x4d60e280530216 0x42c09a81470415) (w 0x25c11c801902e6 0x12440cf401980a6 0x1e640ae851e80a7 0x4f204bc5e30bbe))) (q (q (w 0x34088822514e2 0x25b40878097030a 0xfb410d8091005a 0xd204bc0190aca) (w 0x15942ea853f0102 0x17340cd8097021a 0x15043e380b4806b 0x66c08685f7016b)) (q (w 0x43e0e084468217 0x9c429b80930fdd 0x1f6571807d0102 0xf6c192803f0ad9) (w 0x1f41128111021e 0xd4085878d0272 0x66c04b810d0aca 0xfe4b68018806b)))))))) (q (q (q (q (q (q (q (w 0x17342f1814d0069 0xd4080812e806b 0x66c2f185cd00c6 0x18e0cd80b4806b) (w 0x157c2fc8a710bd9 0x25b4080804500fb 0x102a022c0350032 0x17dc2b8819b0282)) (q (w 0x177a01ac035008a 0xd42f185cd1622 0x15940d285f2808b 0x40a04bc045006a) (w 0x70424880750252 0x1d604b8045006a 0x159403a817f0c99 0x1160228491006a))) (q (q (w 0x17da029c0530b99 0x1cfc048810d00c6 0xd400c819b00a6 0x178c0a6814480a7) (w 0x1142b281390336 0x66c095406380a6 0xb0c02c407587c6 0x179409f853e80b3)) (q (w 0x174c048810d00b2 0xf8c00c83ed0336 0x25e022803500c6 0x1d416181f3023d) (w 0x641f68097029a 0x18c0298045006a 0x43410e8552808b 0x1142f186190122)))) (q (q (q (w 0x66c029806307c6 0xd409380350032 0x3e400c83ed0336 0x3e400c40358032) (w 0x14e0bf85de808b 0x48a031c4650371 0x6fc29f40758472 0x173408080f10b9a)) (q (w 0x2fc2fc4097807e 0x3640ae8534816b 0x21f429b40bf8c9e 0x2d405f821d0a92) (w 0xfc04b816d0202 0x6401a82b3021a 0x1c2c2ef40978336 0x5e3b68016816b))) (q (q (w 0x25e01a8019012e 0x25c23280750069 0xadc0b6822880eb 0x5b40318479027a) (w 0xd401f823900ea 0x1e7c1564063812e 0x66c2e685f902da 0x71c122843708ca)) (q (w 0xdfc3b681a3007e 0x6cc03180350032 0xdfc0d18b3f037a 0xfc00c80630eda) (w 0x62c01d4019806a 0x64022403584d2 0xee21a80208033 0xfe0ff814b07a1))))) (q (q (q (q (w 0x632022c2ab01e9 0x27c405d40638472 0x1d600c85b5035a 0x33a04bc38500d1) (w 0xe4135806d0576 0xe1412880970242 0x9c4049805b0036 0x48201cc0750556)) (q (w 0x1dfc13c800d1592 0xa4404282cd0692 0xe1412880390526 0x9c4049805b0036) (w 0x94407d80750556 0x1b604c85268073 0x27c424385bf0b96 0x244166829d01f2))) (q (q (w 0x156c2dc85b50072 0x16c02240758032 0xe603a8039008b 0x2c40ab83ad04b5) (w 0x94402d829d0586 0x251c01a40758072 0x95c0af8155050e 0x94414b80cb0516)) (q (w 0x16e42da85b70072 0x172a01ac0750032 0x25b407c84870312 0x1d401a85c9053a) (w 0x16d42db803904a2 0x212402640358032 0x13203ac11b0306 0x21608d818306ce)))) (q (q (q (w 0x120424282eb0099 0xeb41d082750142 0x90c0e580750efe 0xa4c017825100ce) (w 0xe2026c20b0226 0x8ec369406783ce 0xa0403c876f0e4a 0xb0c00d80b104e6)) (q (w 0x16c01a80390556 0x734026406780ce 0xd401c805b00ce 0x11401a4039849e) (w 0x2dc411b40358072 0xd412580190d2e 0xe1412580688073 0x2340f54045806a))) (q (q (w 0x1361f78147011e 0x2f44041817d00d5 0xd40268a1f00b7 0x1140a3808f0072) (w 0x1adc0b4404d87de 0xd4125804d0112 0x16a026c039070a 0x23c026805700a2)) (q (w 0xfbc01a8045028e 0x1ec01a40398072 0x3ea022c3850e12 0x1922026c3e9069a) (w 0xb0c07d80590286 0x45c1f085dd0c8e 0xe41f48035009a 0x34201cc045070a)))))) (q (q (q (q (q (w 0x153a022c039140e 0x1f4385864f036e 0x27c41c2803500a6 0x173414a812e809b) (w 0x14e063855480a3 0xe8431a898114ad 0x72418881650286 0x404028807d00a6)) (q (w 0x3bc06b84e5059a 0xfcc14b804d0586 0x3e401c89f1070a 0x994293404d8072) (w 0x193402286330ae2 0x24432a82cd162e 0x17dc2f1803513e2 0x172401c83850c12))) (q (q (w 0x97a026c019009a 0x15c01d80a9008a 0x840718313062e 0x116422e82cd04b2) (w 0x13401c83f3006a 0x2441a080f88043 0x84304804d0072 0x8411c80cc8043)) (q (w 0x9242f84039806a 0x8e405a80348077 0x11615982cd08c6 0x92c026c2190041) (w 0xf840264051806a 0x13601a80190b86 0xe3420482a71465 0x21414083c3057a)))) (q (q (q (w 0x32c046821304ba 0x27c4017803505e6 0x14e01083e901f6 0x4e201dc03b0b99) (w 0xe601c80350496 0xc64046828f0611 0x14401780390692 0xe61278021006a)) (q (w 0xd42f883e10075 0x94c0b18a0a8077 0x40414581810dd2 0xd4051837500a6) (w 0xec01781c50586 0x84026829701de 0x1712017c24f0072 0xd400c85b70e16))) (q (q (w 0x3201cc0210472 0xe411c85f300e6 0xbc15982cd08c6 0x11401740398042) (w 0x15b201dc0390042 0x1c2c327862f00da 0xec01c8239006a 0xacc166846313e2)) (q (w 0xd61278021005e 0x17142ad815104f9 0xe600c85b70b6a 0xd40108017005d) (w 0x98c07082e2802f 0x8600b8065011a 0x190a017c0ed0a05 0x13c05c40358492))))) (q (q (q (q (w 0xee07a82a900aa 0xea022c0170341 0x19640f1404d811a 0x1964031404f802e) (w 0x197a028c04f002e 0x13cc29680710572 0xd2418c8021011a 0x1442e18613015e)) (q (w 0x13c00b86590032 0x13c01a85de809f 0x41a01ac0170cb2 0xd40ec404f802e) (w 0x23426d8892806b 0xd2028c31901d2 0xa540e140398072 0x1a940a9852080a7))) (q (q (w 0x5c2f985e90be2 0xb8c012826280ab 0x5c0468087034e 0x124c5bc820e804b) (w 0x1efc32c808d0e16 0xe40298035002e 0x124c0828ba880af 0xb340278b93178e)) (q (w 0xd400b805300ae 0x5c32c80550582 0x5c32c80af006a 0x2e143708404809f) (w 0x13c01a870908ea 0x15639a840480a7 0x148459882b900dd 0x19642f985e90be2)))) (q (q (q (w 0x74202bc7bf002e 0x23418580510ed6 0x118423382cd0632 0x941a44051802e) (w 0x14402a8056804b 0xd401c804f00a6 0x13c02980510c86 0x47427240358072)) (q (w 0x77c00b801902ee 0xeac14e4039806a 0x208405381d504ce 0x9ec03f80ed0052) (w 0x13e01a80e103be 0x8ca01cc1d90072 0xe2028c0170032 0x8e40284053815e))) (q (q (w 0x20c0d740398072 0x6c07685830a8e 0x5c029804707b6 0xd401c802701c2) (w 0xec044802e808f 0xe407080470056 0x5c0d0802f806a 0xe424880f88073)) (q (w 0xbc38580350b9a 0x11e4b683708073 0x11c028c0f90069 0x11201cc0350072) (w 0xbe0178039103e 0x1b9201cc25503b1 0x2343798ba513a6 0x13c08c80f70076))))))) (q (q (q (q (q (q (w 0x77c0178039004e 0x1345bd4039806a 0x6401c85c50056 0x3e201cc02f006a) (w 0xee01a802f0362 0x25b422c8bf30bc5 0xbc01c803b00a2 0x2e2407c4039806a)) (q (w 0xe601780350072 0x642db81d70b69 0x3841d884f28077 0xb3401a803b011a) (w 0xee01c802f08c6 0x642db81d30b69 0x1c402e8a08808b 0x234279816f0016))) (q (q (w 0x24d401d87bf008a 0x5c23182cd0632 0x3e401c802f006a 0x234279403b806a) (w 0x5c231816f059a 0xec2e2802b01f2 0xd400c802f0072 0xac1f6821a8057)) (q (w 0x7f4305402f806a 0x1c2c2318405068a 0x11b411c80b3059a 0x174430281dd005e) (w 0x8ac11385b90bce 0x6401a802b045a 0x17a44ad85f08057 0x5c00c81aa805f)))) (q (q (q (w 0xe60218334806b 0x9e00c80270b6d 0x4dc07081cd0071 0x57c2da403984ee) (w 0xa4c013802b0032 0xe6015837f0072 0x1ba414c83cf0535 0xdfc4ab86a90302)) (q (w 0x10e59181928077 0x11610a896d0ca9 0x9e00b80270d41 0x15c424a80450699) (w 0xb406f85e30c66 0xa7424b8222808b 0x642da85bf0ab6 0x7c5388a66808f))) (q (q (w 0x71460286dd041a 0xa2026c02b002e 0x25b4076810102c6 0x9c02680e1043e) (w 0x1442014c045008e 0x3840d780ed0106 0x17240b081fb0036 0x9c01485710bc6)) (q (w 0x6e02280170032 0x174c292896d03b5 0x6c591873f07c6 0x86400dc017008a) (w 0xa600b8172804f 0x8e401c8035042d 0x4407e803e806b 0x8418c821106ce))))) (q (q (q (q (w 0x6c01a81cd0056 0x86057801a8023 0x1b7201ac0110692 0x30141498a671112) (w 0xb3400b8035041a 0x4600d80390022 0x5c0088b23004d 0x8e40148010804f)) (q (w 0x9c00880250036 0x7ec0b18b3e804b 0x16dc2da80dd0ab6 0xffa013c02b0032) (w 0xa601d84f30632 0x183c19681a307a9 0x174c2b185470c36 0x8439f83e312da))) (q (q (w 0x943fe837f002e 0x46015801b0022 0x118c166808d0051 0xac00d80270022) (w 0x12c0154011804a 0xf7c08440118022 0x5c2fd860308ce 0x3c0098a69059a)) (q (w 0x6400885b90012 0x89c05e81dc8037 0x5c1168bef0bf6 0x6c3b6860908ba) (w 0x2453482cd0056 0x442dc800f0026 0x5e09d80118032 0x4200cc49f0021)))) (q (q (q (w 0x274008401b822a 0x9604d80108043 0x42013c1ef0021 0x7dc008402983ea) (w 0xd60bd80108057 0x4201cc2050021 0x7b4008403b83c2 0x11603b8010807f)) (q (w 0x42023c9e50021 0x8c4008404d8266 0x1465c58010809f 0x42029cb810021) (w 0x1ccc00840558512 0x166182801080af 0x4202dc0ab0021 0x12f400840638546))) (q (q (w 0x19e0cc801080cb 0x42034c0950021 0xa94008406b883a 0x1be157801080db) (w 0x42018c0310021 0xf2c008405f80be 0x7600e801080e3 0x42039c0c90021)) (q (w 0x1c0084075977e 0xe0018010800f 0x362003c039000d 0x16dc2ad85cb0402) (w 0x794173812c8023 0xe618c8221066e 0x8ec150826d040d 0xc6401c84c51126)))))) (q (q (q (q (q (w 0x19e0c780668073 0x1e6c1e080590669 0x155c079815a80b3 0x4b203bc3f313d2) (w 0xc6403987d305be 0x29f405b806a80e7 0x16c00c805500ba 0x83c00e85f280b7)) (q (w 0x153c23b8536803b 0x1e621481bf0aaa 0x69a03dc1310be1 0x1f6002808b03a2) (w 0x2c461808d05c5 0x15402d869d00ba 0x1414597405b8032 0x16c00c8055032a))) (q (q (w 0xad44b6819680ff 0x2160168055140e 0xae03a80b70055 0x1a402883410341) (w 0x49417e8037015a 0x6c02b80631386 0xb402a80850056 0x2b200dc01900b6)) (q (w 0x6c005808300ba 0x2e023805500fe 0xcf4078828d0a69 0x1efc03c80108037) (w 0xde03e800a8057 0x2c2a02dc7bf0045 0x8e011801b029e 0x8c2db8b3100f5)))) (q (q (q (w 0x71402a805b003e 0x6403580ff1186 0x2011c00b000a 0x59c016809f0586) (w 0x64461802307de 0x434231800b00aa 0x1efc00e4001806e 0x6446180511646)) (q (w 0x59c00280ad0092 0x15400580010112 0x30c10480268003 0x8405c80c1016e) (w 0x13f2002c001004a 0x141f1896d031a 0x9401080550b06 0x1600c8001005a))) (q (q (w 0x17c42908bb90be5 0xd24021400b8bd2 0x5bc27980191186 0x6446181c5003e) (w 0xac005810c803b 0x6446180510072 0x2cc401785ea8017 0x6f403381b48043)) (q (w 0x1efc0bc80210036 0x74005805100e6 0x9402a88c3014a 0x600080050032) (w 0x154029834d02e5 0x60238001005a 0x13c1cf82d90051 0x1940e78ad5002e))))) (q (q (q (q (w 0x51c18e842d0322 0x602002c04102e2 0x1664006400b870e 0x66000804a802f) (w 0x6e2e581590ab5 0xa00ec8fb0005 0x7402a400393be 0x35425840218002)) (q (w 0x402a80f90be2 0x51c28285b70bd2 0x208403740238002 0x1c4022896d155e) (w 0x401a805700aa 0xfc06984b0804b 0x17a402a808d004f 0x9a014c00100a2))) (q (q (w 0x15c01480311042 0xd42f4805500a2 0x1932011c0230002 0xf2013c3690066) (w 0x15402580230006 0x2c00240038002 0x1662002c00102e2 0x140068b5113be)) (q (w 0x14c01180031652 0x402a80610096 0x40a480108007 0x2c00280108017) (w 0x12c00185c502a2 0xe011800100aa 0x40a385050041 0x1600181410046)))) (q (q (q (w 0x2e02a88fb004d 0x15400588fb0a9d 0x16415387548017 0x1541e081f9018a) (w 0xbfa008c3e50002 0x20407880e501aa 0x2c008801700aa 0x3e45918005021a)) (q (w 0x504011800100aa 0x152002c0030aca 0x2e2e4853d17aa 0x7c101880902c9) (w 0x171400d83e50782 0x50400285c90016 0xe01180010006 0xd402a83910039))) (q (q (w 0x6f421440058002 0x13406d80068017 0xc404483a7007e 0x15c012800517a2) (w 0x3dc000806d006a 0x1e00080030046 0xc4410800b0369 0x15401a8057000a)) (q (w 0xc01180070002 0x6000824f0032 0x240004003845a 0x1e1158000800b) (w 0x2004c00f0001 0xec2dc400b8026 0x460ce8000801f 0x5ac30485190bcd))))))))) (q (q (q (w 0x182c2dc80eb068a 0x121c016848b0076 0x42ff80530c06 0x2ca009c0070006) (w 0x4c28185fd02ea 0x1400080530c06 0x52009c00b0012 0x140c2fd80131772)) (q (w 0x2400580530c06 0x402f8001000a 0x11ac231800e8027 0x1e00180070002) (w 0xa5c007c0510025 0x121c42e800e8027 0x440bf80e6802b 0x17f453480770c06))) (q (w 0x14000800f002a 0x2400580030026 0xf8402986028007 0xc003800d0002) (w 0x55002a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h117 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1516,Z2904,Z4090⟩,⟨Z522,(R u117 Z1881 117),(R (R Z3119 u123 123) u128 128),Z522⟩,⟨(R Z1046 u53 53),Z2205,Z3525,(R Z1046 u53 53)⟩,⟨Z1282,Z2679,Z3992,Z1282⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1632 u16 16) u160 160),Z2946,Z4118⟩,⟨(R (R Z694 u16 16) u142 142),Z1985,Z3177,(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z1113 82),(R Z2273 u76 76),(R (R Z3903 u72 72) u96 96),(R u82 Z1113 82)⟩,⟨(R Z1364 u155 155),(R u117 Z2734 117),Z4022,(R Z1364 u155 155)⟩⟩,⟨⟨Z247,(R u98 Z1740 98),Z2992,Z4152⟩,⟨(R u82 Z902 82),Z2043,(R Z3229 u128 128),(R u82 Z902 82)⟩,⟨Z1174,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3925 u76 76) u96 96),Z1174⟩,⟨Z1401,(R u117 Z2781 117),Z4043,Z1401⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1794,(R u63 Z3029 63),(R (R Z378 u16 16) u136 136)⟩,⟨Z961,(R u34 Z2131 34),(R (R u63 Z3247 63) u191 191),Z961⟩,⟨Z1215,(R Z2619 u179 179),(R Z3948 u78 78),Z1215⟩,⟨Z1478,(R u63 Z2824 63),Z4062,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1552 u78 78) u96 96),(R Z2909 u128 128),Z4100⟩,⟨(R u79 Z555 79),Z1905,(R u63 Z3125 63),(R u79 Z555 79)⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),Z3756,Z1057⟩,⟨(R u18 Z1306 18),Z2690,Z4004,(R u18 Z1306 18)⟩⟩,⟨⟨Z158,(R u98 (R u65 Z1692 65) 98),Z2957,Z4123⟩,⟨(R u80 (R u79 Z755 79) 80),Z1997,(R Z3201 u190 190),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1136,(R Z2302 u173 173),(R (R Z3908 u72 72) u109 109),Z1136⟩,⟨Z1369,(R u117 Z2743 117),Z4027,Z1369⟩⟩,⟨⟨Z300,Z1751,Z2998,Z4157⟩,⟨(R u82 Z909 82),(R Z2060 u72 72),(R u63 Z3235 63),(R u82 Z909 82)⟩,⟨(R Z1180 u95 95),Z2538,(R (R Z3930 u76 76) u109 109),(R Z1180 u95 95)⟩,⟨Z1413,(R u117 Z2788 117),Z4048,Z1413⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1826 98),(R u63 Z3036 63),(R u65 Z443 65)⟩,⟨Z966,(R u98 Z2154 98),(R u63 Z3266 63),Z966⟩,⟨(R (R Z1234 u72 72) u96 96),Z2633,(R Z3954 u78 78),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1492,(R u127 Z2840 127),(R Z4067 u96 96),Z1492⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z1566 63),Z2916,Z4107⟩,⟨(R Z562 u76 76),(R u98 Z1942 98),(R u63 Z3137 63),(R Z562 u76 76)⟩,⟨(R u117 Z1064 117),Z2233,Z3854,(R u117 Z1064 117)⟩,⟨(R u82 Z1325 82),Z2696,Z4012,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u34 (R Z1729 u2 2) 34),(R Z2961 u123 123),(R Z4130 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2008 u111 111),Z3220,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1155 u151 151),(R u112 Z2369 112),(R Z3915 u72 72),(R Z1155 u151 151)⟩,⟨(R Z1388 u95 95),(R u117 Z2748 117),Z4032,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z341 79),Z1778,Z3013,Z4165⟩,⟨(R u82 (R Z916 u66 66) 82),Z2083,(R u63 Z3239 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1191,(R u98 (R u82 Z2577 82) 98),(R Z3937 u76 76),Z1191⟩,⟨(R (R Z1443 u76 76) u96 96),Z2795,Z4052,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1837 98),(R Z3093 u188 188),(R u65 Z450 65)⟩,⟨(R u82 Z998 82),Z2166,(R u63 Z3273 63),(R u82 Z998 82)⟩,⟨Z1264,(R Z2642 u123 123),(R Z3959 u78 78),Z1264⟩,⟨(R Z1496 u95 95),(R u127 (R u117 Z2847 117) 127),(R Z4073 u96 96),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1628 u160 160),(R Z2934 u185 185),Z4112⟩,⟨Z628,(R Z1979 u167 167),(R u127 Z3154 127),Z628⟩,⟨(R u18 Z1082 18),(R u112 Z2255 112),(R Z3899 u72 72),(R u18 Z1082 18)⟩,⟨(R u82 Z1332 82),(R u117 Z2730 117),Z4018,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),Z2966,Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,(R Z3224 u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1162,(R u63 Z2399 63),(R Z3921 u76 76),Z1162⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2752 117),Z4037,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z345,Z1789,(R u63 Z3019 63),Z345⟩,⟨Z950,(R Z2111 u109 109),(R u63 Z3243 63),Z950⟩,⟨Z1199,Z2594,(R Z3943 u78 78),Z1199⟩,⟨(R Z1469 u157 157),(R u63 Z2811 63),Z4057,(R Z1469 u157 157)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1852,Z3112,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1010 82),(R Z2195 u171 171),Z3488,(R u82 Z1010 82)⟩,⟨Z1273,(R Z2646 u123 123),Z3984,Z1273⟩,⟨Z1500,Z2859,(R Z4078 u96 96),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1533,(R Z2906 u128 128),Z4092⟩,⟨(R u79 Z550 79),Z1882,(R (R Z3120 u123 123) u128 128),(R u79 Z550 79)⟩,⟨Z1051,Z2211,Z3613,Z1051⟩,⟨Z1285,Z2680,Z3994,Z1285⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z2947,Z4120⟩,⟨(R (R Z695 u16 16) u142 142),Z1988,(R Z3198 u190 190),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1115 82),(R Z2297 u173 173),(R Z3905 u72 72),(R u82 Z1115 82)⟩,⟨(R Z1365 u155 155),(R u117 Z2735 117),Z4023,(R Z1365 u155 155)⟩⟩,⟨⟨Z249,(R u98 Z1742 98),Z2994,Z4154⟩,⟨(R u82 Z903 82),(R u112 Z2045 112),(R u63 Z3232 63),(R u82 Z903 82)⟩,⟨(R Z1176 u95 95),Z2488,(R Z3927 u76 76),(R Z1176 u95 95)⟩,⟨Z1404,(R u117 Z2782 117),Z4044,Z1404⟩⟩,⟨⟨Z406,Z1795,(R u63 Z3030 63),Z406⟩,⟨Z962,(R u98 Z2145 98),(R u127 Z3254 127),Z962⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z2620 u179 179),(R Z3949 u78 78),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1479,(R u63 Z2826 63),Z4063,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z1557 63),(R Z2910 u128 128),Z4102⟩,⟨(R u79 Z556 79),(R u98 Z1932 98),(R u63 Z3127 63),(R u79 Z556 79)⟩,⟨(R u117 Z1058 117),(R (R Z2221 u111 111) u123 123),Z3765,(R u117 Z1058 117)⟩,⟨(R u82 Z1316 82),Z2691,Z4006,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 (R u65 Z1694 65) 98),Z2958,(R Z4126 u109 109)⟩,⟨(R u79 Z761 79),Z2003,Z3208,(R u79 Z761 79)⟩,⟨(R Z1151 u151 151),Z2329,(R Z3911 u72 72),(R Z1151 u151 151)⟩,⟨Z1370,(R u117 Z2744 117),Z4028,Z1370⟩⟩,⟨⟨Z307,Z1763,Z3003,Z4162⟩,⟨(R u82 Z910 82),Z2064,(R u63 Z3236 63),(R u82 Z910 82)⟩,⟨(R Z1181 u95 95),(R u34 (R u18 Z2551 18) 34),(R Z3933 u76 76),(R Z1181 u95 95)⟩,⟨Z1424,(R u117 Z2789 117),Z4049,Z1424⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1827 98),(R u63 Z3037 63),(R u65 Z446 65)⟩,⟨Z967,(R u98 Z2157 98),(R u63 Z3268 63),Z967⟩,⟨Z1235,Z2636,(R Z3955 u78 78),Z1235⟩,⟨Z1493,(R u127 Z2841 127),(R Z4068 u96 96),Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1568 63),Z2920,Z4108⟩,⟨Z618,(R u98 Z1943 98),(R u63 Z3140 63),Z618⟩,⟨(R u117 Z1065 117),(R u112 Z2250 112),Z3866,(R u117 Z1065 117)⟩,⟨(R u82 Z1328 82),Z2697,Z4014,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1730 98),(R Z2962 u123 123),(R Z4131 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2009 u111 111),Z3221,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,(R (R Z2380 u78 78) u109 109),(R Z3916 u72 72),Z1156⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2749 117),Z4033,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z342,Z1779,Z3015,Z4166⟩,⟨Z917,Z2093,(R u63 Z3240 63),Z917⟩,⟨Z1192,(R u98 (R u82 Z2583 82) 98),(R Z3938 u76 76),Z1192⟩,⟨(R (R Z1445 u76 76) u96 96),Z2799,Z4053,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1839 98),(R Z3094 u188 188),(R u65 Z452 65)⟩,⟨(R u82 Z1000 82),Z2170,Z3317,(R u82 Z1000 82)⟩,⟨Z1265,Z2643,(R Z3960 u78 78),Z1265⟩,⟨(R Z1497 u95 95),(R u127 Z2849 127),(R Z4075 u96 96),(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1629 u16 16) u160 160),(R Z2935 u185 185),Z4113⟩,⟨(R u79 Z656 79),(R Z1982 u167 167),(R u127 (R u117 Z3161 117) 127),(R u79 Z656 79)⟩,⟨(R u82 Z1103 82),Z2257,(R Z3900 u72 72),(R u82 Z1103 82)⟩,⟨Z1341,(R u117 Z2731 117),(R Z4019 u96 96),Z1341⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z2971,Z4147⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2039 112),(R Z3225 u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1165,(R u112 (R u80 Z2474 80) 112),(R Z3922 u76 76),Z1165⟩,⟨(R (R Z1393 u95 95) u123 123),Z2753,Z4038,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z346 79),Z1790,(R u63 Z3023 63),(R u79 Z346 79)⟩,⟨Z951,(R Z2112 u109 109),(R u63 Z3244 63),Z951⟩,⟨Z1200,Z2614,(R Z3944 u78 78),Z1200⟩,⟨(R Z1470 u157 157),(R u63 Z2814 63),Z4058,(R Z1470 u157 157)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1854,Z3113,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1011 82),(R Z2196 u171 171),Z3491,(R u82 Z1011 82)⟩,⟨Z1274,Z2647,Z3985,Z1274⟩,⟨Z1503,Z2891,Z4080,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1535,(R Z2907 u128 128),Z4096⟩,⟨(R u79 Z551 79),(R u117 Z1894 117),(R (R Z3122 u123 123) u128 128),(R u79 Z551 79)⟩,⟨Z1052,(R (R Z2217 u111 111) u123 123),Z3632,Z1052⟩,⟨Z1286,Z2681,Z3996,Z1286⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1669 1) 34),Z2948,Z4121⟩,⟨(R u80 (R u79 Z751 79) 80),Z1990,(R Z3199 u190 190),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2299 u173 173),(R Z3906 u72 72),(R u82 Z1120 82)⟩,⟨(R Z1366 u155 155),(R u117 Z2736 117),(R Z4024 u109 109),(R Z1366 u155 155)⟩⟩,⟨⟨Z261,(R u98 (R Z1745 u66 66) 98),Z2995,Z4155⟩,⟨(R u82 Z906 82),(R u112 Z2051 112),(R u63 Z3233 63),(R u82 Z906 82)⟩,⟨(R Z1177 u95 95),(R Z2511 u53 53),(R Z3928 u76 76),(R Z1177 u95 95)⟩,⟨Z1406,(R u117 Z2783 117),Z4046,Z1406⟩⟩,⟨⟨(R u1 Z423 1),Z1796,(R u63 Z3031 63),(R u1 Z423 1)⟩,⟨Z963,(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z963⟩,⟨(R (R Z1232 u72 72) u96 96),Z2623,(R Z3950 u78 78),(R (R Z1232 u72 72) u96 96)⟩,⟨Z1480,(R u127 (R u117 Z2834 117) 127),Z4064,Z1480⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z1560 63),(R Z2911 u128 128),Z4103⟩,⟨(R u79 Z557 79),(R u98 Z1936 98),(R u63 Z3128 63),(R u79 Z557 79)⟩,⟨(R u117 Z1059 117),(R (R Z2222 u111 111) u123 123),Z3813,(R u117 Z1059 117)⟩,⟨(R u82 Z1319 82),Z2692,Z4010,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u98 (R u65 Z1695 65) 98),(R Z2959 u123 123),(R Z4127 u109 109)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2005 u111 111),Z3209,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1153 u151 151),Z2339,(R Z3912 u72 72),(R Z1153 u151 151)⟩,⟨Z1375,(R u117 Z2746 117),Z4030,Z1375⟩⟩,⟨⟨Z310,Z1765,Z3004,Z4163⟩,⟨(R u82 Z912 82),Z2070,(R u63 Z3237 63),(R u82 Z912 82)⟩,⟨Z1182,(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76),Z1182⟩,⟨Z1429,Z2793,(R Z4050 u96 96),Z1429⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1828 98),Z3071,(R u65 Z447 65)⟩,⟨Z969,(R u98 Z2158 98),(R u63 Z3269 63),Z969⟩,⟨Z1248,Z2639,(R Z3957 u78 78),Z1248⟩,⟨(R Z1494 u95 95),(R u127 (R u117 Z2843 117) 127),(R (R Z4069 u96 96) u109 109),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 Z1571 63),Z2922,Z4110⟩,⟨Z625,(R u98 Z1948 98),(R u127 Z3151 127),Z625⟩,⟨(R u117 Z1069 117),Z2252,(R (R Z3895 u72 72) u76 76),(R u117 Z1069 117)⟩,⟨(R u82 Z1329 82),Z2699,Z4016,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1731 98),(R Z2964 u123 123),(R Z4132 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2010 u111 111),Z3222,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1158,(R u63 Z2394 63),(R Z3917 u72 72),Z1158⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2750 117),Z4034,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z343 79),Z1780,Z3016,Z4167⟩,⟨Z935,Z2094,(R u63 Z3241 63),Z935⟩,⟨Z1196,(R u98 (R u82 Z2586 82) 98),(R Z3939 u76 76),Z1196⟩,⟨(R (R Z1446 u76 76) u96 96),Z2805,Z4054,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z455,(R u98 Z1840 98),(R Z3096 u188 188),Z455⟩,⟨(R u82 Z1007 82),(R Z2191 u171 171),Z3325,(R u82 Z1007 82)⟩,⟨Z1267,(R Z2644 u123 123),Z3981,Z1267⟩,⟨Z1498,(R u127 Z2850 127),(R Z4076 u96 96),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1630 u16 16) u160 160),(R Z2938 u185 185),(R Z4114 u109 109)⟩,⟨(R u79 Z658 79),(R Z1983 u167 167),(R u127 Z3163 127),(R u79 Z658 79)⟩,⟨(R u82 Z1107 82),(R u112 Z2261 112),(R Z3901 u72 72),(R u82 Z1107 82)⟩,⟨Z1355,(R u117 Z2732 117),Z4020,Z1355⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),Z2989,Z4148⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,(R Z3226 u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,(R u112 (R u80 Z2476 80) 112),(R Z3923 u76 76),Z1167⟩,⟨Z1394,Z2768,Z4039,Z1394⟩⟩,⟨⟨(R Z349 u72 72),Z1791,(R u63 Z3024 63),(R Z349 u72 72)⟩,⟨Z952,(R Z2115 u109 109),(R u63 Z3245 63),Z952⟩,⟨Z1202,(R Z2615 u179 179),(R Z3945 u78 78),Z1202⟩,⟨(R Z1471 u157 157),(R u63 Z2815 63),Z4059,(R Z1471 u157 157)⟩⟩,⟨⟨Z512,Z1867,Z3117,Z512⟩,⟨Z1021,Z2198,Z3495,Z1021⟩,⟨Z1277,Z2652,Z3986,Z1277⟩,⟨Z1504,Z2897,Z4082,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1547 u78 78) u96 96),Z2908,Z4098⟩,⟨Z554,(R Z1900 u109 109),Z3124,Z554⟩,⟨(R u117 Z1053 117),(R Z2218 u111 111),Z3670,(R u117 Z1053 117)⟩,⟨Z1288,Z2682,(R Z3998 u109 109),Z1288⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1689 65) 98),Z2955,Z4122⟩,⟨(R u80 (R u79 Z752 79) 80),Z1991,(R Z3200 u190 190),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1129,(R Z2300 u173 173),(R Z3907 u72 72),Z1129⟩,⟨(R Z1367 u155 155),(R u117 Z2739 117),Z4026,(R Z1367 u155 155)⟩⟩,⟨⟨Z262,Z1746,Z2997,Z4156⟩,⟨(R u82 Z907 82),(R u112 Z2054 112),(R u63 Z3234 63),(R u82 Z907 82)⟩,⟨(R Z1179 u95 95),(R u117 Z2525 117),(R Z3929 u76 76),(R Z1179 u95 95)⟩,⟨Z1411,(R u117 Z2787 117),Z4047,Z1411⟩⟩,⟨⟨(R u65 Z437 65),Z1798,(R u63 Z3035 63),(R u65 Z437 65)⟩,⟨Z964,(R u98 Z2151 98),(R u63 Z3265 63),Z964⟩,⟨(R (R Z1233 u72 72) u96 96),Z2630,(R (R Z3951 u78 78) u109 109),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1490,(R u127 Z2837 127),(R Z4066 u96 96),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z1562 63),Z2912,(R Z4104 u109 109)⟩,⟨Z558,(R u98 Z1937 98),(R u63 Z3136 63),Z558⟩,⟨Z1063,Z2223,Z3849,Z1063⟩,⟨(R u82 Z1323 82),Z2693,Z4011,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u34 Z1723 34),(R Z2960 u123 123),(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2006 u111 111),Z3211,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1154 u151 151),(R u112 Z2367 112),(R Z3914 u72 72),(R Z1154 u151 151)⟩,⟨Z1381,(R u117 Z2747 117),Z4031,Z1381⟩⟩,⟨⟨(R u79 Z340 79),Z1777,Z3007,Z4164⟩,⟨(R u82 Z914 82),Z2076,(R u63 Z3238 63),(R u82 Z914 82)⟩,⟨Z1190,(R u34 (R u18 Z2561 18) 34),(R Z3936 u76 76),Z1190⟩,⟨(R (R Z1441 u76 76) u96 96),Z2794,Z4051,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),(R Z3092 u188 188),(R u65 Z449 65)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),(R u63 Z3271 63),(R u82 Z997 82)⟩,⟨Z1262,(R Z2641 u123 123),(R Z3958 u78 78),Z1262⟩,⟨(R Z1495 u95 95),(R u127 (R u117 Z2846 117) 127),(R Z4072 u96 96),(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1627 u16 16) u160 160),(R Z2933 u185 185),Z4111⟩,⟨Z627,Z1958,(R u127 (R u117 Z3152 117) 127),Z627⟩,⟨Z1070,(R u112 Z2254 112),(R (R Z3896 u72 72) u78 78),Z1070⟩,⟨(R u82 Z1331 82),(R u117 Z2727 117),Z4017,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1732 98),Z2965,Z4142⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3223,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1161,(R u63 Z2396 63),(R (R Z3918 u76 76) u78 78),Z1161⟩,⟨(R Z1391 u123 123),(R u117 Z2751 117),(R Z4035 u96 96),(R Z1391 u123 123)⟩⟩,⟨⟨(R u79 Z344 79),Z1781,Z3017,(R u79 Z344 79)⟩,⟨Z948,Z2106,(R u63 Z3242 63),Z948⟩,⟨Z1197,(R u98 (R u82 Z2587 82) 98),(R Z3942 u78 78),Z1197⟩,⟨Z1447,Z2806,(R Z4055 u109 109),Z1447⟩⟩,⟨⟨Z460,Z1850,Z3111,Z460⟩,⟨(R u82 Z1009 82),(R Z2193 u171 171),Z3328,(R u82 Z1009 82)⟩,⟨Z1268,(R Z2645 u123 123),Z3982,Z1268⟩,⟨(R Z1499 u95 95),(R u127 Z2852 127),(R Z4077 u96 96),(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1631 u16 16) u160 160),Z2945,Z4117⟩,⟨(R (R Z669 u78 78) u109 109),(R Z1984 u167 167),(R u127 (R u117 Z3165 117) 127),(R (R Z669 u78 78) u109 109)⟩,⟨(R u82 Z1109 82),(R u112 Z2266 112),(R Z3902 u72 72),(R u82 Z1109 82)⟩,⟨(R Z1363 u155 155),(R u117 Z2733 117),Z4021,(R Z1363 u155 155)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),Z2990,Z4150⟩,⟨(R u82 Z901 82),(R u112 Z2042 112),(R Z3227 u128 128),(R u82 Z901 82)⟩,⟨Z1171,(R u112 (R u80 Z2479 80) 112),(R Z3924 u76 76),Z1171⟩,⟨Z1400,(R Z2776 u53 53),(R Z4040 u109 109),Z1400⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1792,(R u63 Z3025 63),(R (R Z377 u16 16) u136 136)⟩,⟨Z960,(R Z2116 u109 109),(R u63 Z3246 63),Z960⟩,⟨Z1212,(R Z2616 u179 179),(R (R Z3946 u78 78) u96 96),Z1212⟩,⟨(R Z1473 u157 157),(R u63 Z2823 63),Z4061,(R Z1473 u157 157)⟩⟩,⟨⟨Z521,(R Z1875 u53 53),(R (R Z3118 u123 123) u128 128),Z521⟩,⟨Z1023,Z2200,Z3496,Z1023⟩,⟨Z1280,Z2678,(R Z3988 u96 96),Z1280⟩,⟨Z1510,Z2901,(R Z4084 u109 109),Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
