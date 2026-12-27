import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 10994736873683535806474) (lf 53332287348761) (lf 86871887822876)) (node (lf 10671497359) (lf 12685090997) (lf 132506789404873) (lf 16241770610)) (node (lf 3246879176145877778440) (lf 576496490458316832) (lf 136905641320661) (lf 15435874405)) (node (lf 53328528793617) (lf 14027415695) (lf 3350935) (lf 53328528793617))) (node (node (lf 10134610055) (lf 15906218155) (lf 68725718605901) (lf 11678236702)) (node (lf 7674638247921714299016) (lf 66524279136281) (lf 129207851638955) (lf 105565599039546)) (node (lf 50029859676187) (lf 1745101) (lf 2039929) (lf 136355548954736)) (node (lf 123708011454623) (lf 16175079633) (lf 3162443) (lf 123708011454623))) (node (node (lf 2885804043) (lf 35737416572945) (lf 4722803383716721393744) (lf 1425571)) (node (lf 14161240211) (lf 549472143847866394) (lf 7584211047) (lf 128655746220096)) (node (lf 121506840682651) (lf 5973352521) (lf 8255266907) (lf 121506840682651)) (node (lf 1400995) (lf 118211795902611) (lf 85771570872336) (lf 1400995))) (node (node (lf 86321394720907) (lf 1466419) (lf 133056612294818) (lf 16107462768)) (node (lf 30238650327047) (lf 68723839311901) (lf 4501537042520553046098) (lf 14362312790)) (node (lf 423355959239426062) (lf 1679437) (lf 909407) (lf 423355959239426062)) (node (lf 783718705347707014) (lf 1761367) (lf 85772107743256) (lf 783718705347707014)))) (node (node (node (lf 1204363) (lf 129204227498123) (lf 66526963769417) (lf 102265050841116)) (node (lf 10671480967) (lf 16443154581) (lf 136905372803273) (lf 12885426230)) (node (lf 101715631349911) (lf 12953526449) (lf 134706416484532) (lf 16643981413)) (node (lf 35736342732817) (lf 13960265870) (lf 3309861) (lf 35736342732817))) (node (node (lf 13355901063) (lf 15906349229) (lf 123709890928797) (lf 10603749406)) (node (lf 1204243) (lf 106115288703129) (lf 129758144315562) (lf 123157785346106)) (node (lf 32437673615371) (lf 14430052551) (lf 16712106216) (lf 16644014200)) (node (lf 106113677893777) (lf 123709085556881) (lf 3277139) (lf 106113677893777))) (node (node (lf 9597722763) (lf 132503030849709) (lf 123709890896033) (lf 12483584058)) (node (lf 99516071190675) (lf 103916399648939) (lf 62129856946225) (lf 12885917760)) (node (lf 121506572181645) (lf 13490512009) (lf 4722929499901061333052) (lf 121506572181645)) (node (lf 1384611) (lf 133055135768722) (lf 9664118800) (lf 1384611))) (node (node (lf 112710479126669) (lf 92487031319405306755432466) (lf 1892455) (lf 1335420)) (node (lf 118207768879251) (lf 106115557138589) (lf 134706483716307) (lf 15704342618)) (node (lf 10671579287) (lf 7315529805) (lf 8658067553) (lf 10671579287)) (node (lf 3825606697) (lf 4353854988144777773078) (lf 10200989720) (lf 3825606697)))) (node (node (node (lf 1105927) (lf 6862972516324592599178) (lf 4501428942933745877018) (lf 123155772080156)) (node (lf 79724190736521) (lf 531455546046693398) (lf 1117024664621220008) (lf 15033172022)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 8121147479) (lf 133056342933606)) (node (lf 53328528744465) (lf 62128917192777) (lf 3162419) (lf 53328528744465))) (node (node (lf 92919001391241) (lf 97318524510351) (lf 121510263619740) (lf 10604027934)) (node (lf 10134659219) (lf 136902151184553) (lf 110016382146554406048989228) (lf 131953878499386)) (node (lf 87421711769739) (lf 118210990497927) (lf 136905574121656) (lf 87421711769739)) (node (lf 123705863905425) (lf 132505178546321) (lf 3228003) (lf 123705863905425))) (node (node (lf 10403045515) (lf 132503030849681) (lf 123709823778976) (lf 737315)) (node (lf 117110136348821) (lf 1548349) (lf 132506789224625) (lf 14362034262)) (node (lf 8117414157133615939724) (lf 1044949476249747592) (lf 1056891) (lf 8117414157133615939724)) (node (lf 1482921) (lf 6241853525) (lf 9664413712) (lf 1482921))) (node (node (lf 1171471) (lf 133603213598867) (lf 128108608413863) (lf 1425475)) (node (lf 118208171532435) (lf 1581231) (lf 134156727894226) (lf 1015898)) (node (lf 18144022470681) (lf 13758980237) (lf 8658034753) (lf 18144022470681)) (node (lf 12416589993) (lf 14430126278) (lf 10201284632) (lf 12416589993)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 53332555817045) (lf 133051376877596)) (node (lf 114910844559501) (lf 35737953558581) (lf 61030076801099) (lf 16107044918)) (node (lf 828750302635278472) (lf 811075) (lf 7986896951) (lf 133056611369066)) (node (lf 88521357631633) (lf 14027432081) (lf 3293509) (lf 88521357631633))) (node (node (lf 900812294652502150) (lf 11745419407) (lf 6376087639) (lf 133051511095326)) (node (lf 10403111059) (lf 1116998273120764072) (lf 132507057627309) (lf 117660629778496)) (node (lf 837756402579759242) (lf 127008023044231) (lf 8389615675) (lf 837756402579759242)) (node (lf 352291) (lf 63228026216531) (lf 3252619) (lf 352291))) (node (node (lf 13624369291) (lf 132503030800529) (lf 106993846205060452603936802) (lf 15435874339)) (node (lf 47830836387863) (lf 68723839311931) (lf 132506990543024) (lf 128657222615126)) (node (lf 18144022454295) (lf 13758980235) (lf 1007727) (lf 18144022454295)) (node (lf 56628540153895) (lf 14295916693) (lf 131951059927056) (lf 56628540153895))) (node (node (lf 9731956875) (lf 12416622771) (lf 127008761233574) (lf 1425509)) (node (lf 963857191877664902) (lf 1433759) (lf 133605831098546) (lf 131956428636256)) (node (lf 18144022437905) (lf 15906611405) (lf 3162371) (lf 18144022437905)) (node (lf 15637881001) (lf 118211594469526) (lf 131951596797976) (lf 15637881001))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 66526426882121) (lf 10940022812)) (node (lf 11745239183) (lf 12416622741) (lf 132506789404841) (lf 16644423800)) (node (lf 88520954929301) (lf 576496490458251296) (lf 136905641320629) (lf 15704342629)) (node (lf 53330676293663) (lf 13960298694) (lf 3178789) (lf 53330676293663))) (node (node (lf 11208351879) (lf 12685025453) (lf 68725718605853) (lf 10603642910)) (node (lf 7674638256168252850316) (lf 66524816023605) (lf 129758144512202) (lf 12482797626)) (node (lf 50031738724379) (lf 14228750536) (lf 4722911483303528562776) (lf 16107143280)) (node (lf 88521223381137) (lf 15101206673) (lf 3195211) (lf 88521223381137))) (node (node (lf 5033287691) (lf 62126769446929) (lf 4722803383716721393696) (lf 442403)) (node (lf 14161436819) (lf 549472143847800858) (lf 7449960551) (lf 131954281152576)) (node (lf 86322065875085) (lf 5436416009) (lf 8255266875) (lf 86322065875085)) (node (lf 1466531) (lf 133604958691475) (lf 86871082516496) (lf 1466531))) (node (node (lf 112709673787531) (lf 32439284441139) (lf 827491) (lf 16241279011)) (node (lf 47830836371463) (lf 106115557187741) (lf 4501537042520553046066) (lf 15033172058)) (node (lf 423355409148067854) (lf 5436448843) (lf 576527830432464990) (lf 423355409148067854)) (node (lf 1035920284480454790) (lf 48934106587159) (lf 86871619387416) (lf 1035920284480454790)))) (node (node (node (lf 1335435) (lf 129205167055019) (lf 66526963769369) (lf 105563585773596)) (node (lf 11745222791) (lf 31339772796951) (lf 136905372803241) (lf 548918)) (node (lf 101715094462601) (lf 12953526433) (lf 136355885252788) (lf 1015909)) (node (lf 53328528777233) (lf 13557612686) (lf 3326245) (lf 53328528777233))) (node (node (lf 13356032135) (lf 15906218125) (lf 123709890863261) (lf 117658348077086)) (node (lf 1812111379) (lf 136902151184565) (lf 129207784521898) (lf 12483076154)) (node (lf 50029859659787) (lf 15503794375) (lf 136905574121656) (lf 50029859659787)) (node (lf 123705863938193) (lf 132505178579089) (lf 3342675) (lf 123705863938193))) (node (node (lf 10403029131) (lf 132503030849705) (lf 15101296848) (lf 12886237248)) (node (lf 117108257235091) (lf 12550824107) (lf 62129856716849) (lf 737347)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 4722929499901061201980) (lf 6936696433977169445004)) (node (lf 1417379) (lf 133055269986450) (lf 102264245534736) (lf 1417379))) (node (node (lf 112711552966797) (lf 102816485367955) (lf 4353927054535982596166) (lf 1425462)) (node (lf 87421443301511) (lf 106115557073053) (lf 134706483716275) (lf 16107044954)) (node (lf 10671546511) (lf 14027432139) (lf 8658067521) (lf 10671546511)) (node (lf 11879653543) (lf 4353854988144777674774) (lf 102264782405656) (lf 11879653543)))) (node (node (node (lf 1006706695) (lf 8633913990596238000266) (lf 4501428942933745811482) (lf 126454307012636)) (node (lf 97316511015049) (lf 531455546046595094) (lf 1925227) (lf 827446)) (node (lf 720660063086346376) (lf 581699) (lf 8121147447) (lf 136354877866086)) (node (lf 53330676293657) (lf 62128917192721) (lf 3350935) (lf 53330676293657))) (node (node (lf 110511187435657) (lf 11879702671) (lf 6510338139) (lf 126454441230366)) (node (lf 10403094675) (lf 136902151184537) (lf 132507057873101) (lf 133053390143546)) (node (lf 102814874558611) (lf 15503909063) (lf 8389615731) (lf 102814874558611)) (node (lf 123708011454617) (lf 8855446076609772716176) (lf 3309933) (lf 123708011454617))) (node (node (lf 11476787339) (lf 106114751766673) (lf 15101198496) (lf 1335386)) (node (lf 954862087519248530) (lf 35738222026805) (lf 132506990739664) (lf 123159664394326)) (node (lf 8117414155484147122316) (lf 1663051) (lf 1056887) (lf 8117414155484147122316)) (node (lf 1482925) (lf 6241820693) (lf 123154966773776) (lf 1482925))) (node (node (lf 17043571204107) (lf 837768498751226002) (lf 127558852821190) (lf 14362722390)) (node (lf 118208171532423) (lf 1581215) (lf 134156727894194) (lf 15033213024)) (node (lf 18144022470673) (lf 14832771277) (lf 8657969249) (lf 18144022470673)) (node (lf 11879653513) (lf 118211594469526) (lf 123155503644696) (lf 11879653513)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 53332555817037) (lf 136349911810076)) (node (lf 114910844559497) (lf 35737953558569) (lf 4501501008774590709802) (lf 16241279030)) (node (lf 828750302635262088) (lf 11953940565911115726914) (lf 7986798679) (lf 136355146301546)) (node (lf 123705863954589) (lf 15101206729) (lf 3342661) (lf 123705863954589))) (node (node (lf 1138699) (lf 792729753094504590) (lf 6376087583) (lf 136350046027806)) (node (lf 12013723795) (lf 1531963) (lf 130307833036972) (lf 12885639232)) (node (lf 837756402512576650) (lf 1035945575462789254) (lf 8255332459) (lf 837756402512576650)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3187075) (lf 417827))) (node (node (lf 13624500363) (lf 132504104607889) (lf 133606435250403) (lf 15436374118)) (node (lf 47832447000599) (lf 68723570860077) (lf 132506722107568) (lf 131955757547606)) (node (lf 52228882915351) (lf 129206375243915) (lf 1007711) (lf 52228882915351)) (node (lf 127005338443943) (lf 16443482325) (lf 133050571571216) (lf 127005338443943))) (node (node (lf 87420906365063) (lf 12685058227) (lf 1908841) (lf 15436464230)) (node (lf 963857191810515078) (lf 1581121) (lf 2007157) (lf 133055940280416)) (node (lf 35736342749209) (lf 15906480269) (lf 3187075) (lf 35736342749209)) (node (lf 15637749897) (lf 53332287348821) (lf 133051108442136) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 66526426882073) (lf 11678220316)) (node (lf 10671480971) (lf 16443187381) (lf 136904835915977) (lf 1425532)) (node (lf 84122774184073) (lf 576496490189815840) (lf 134706483601589) (lf 16107044965)) (node (lf 35736342732825) (lf 114362766901390) (lf 3227941) (lf 35736342732825))) (node (node (lf 13355835527) (lf 15906250925) (lf 68725987057749) (lf 102265185058846)) (node (lf 7674638256168252850312) (lf 66524816023593) (lf 129758144512170) (lf 117660227125306)) (node (lf 32437673615379) (lf 1630279) (lf 4722911483303528562744) (lf 136355683172466)) (node (lf 106113677893785) (lf 16174948497) (lf 3244363) (lf 106113677893785))) (node (node (lf 2885902347) (lf 106114751783085) (lf 4722803383716721328160) (lf 1335350)) (node (lf 7748434236364146507923) (lf 549471593488007194) (lf 1648379043718709350) (lf 133053792796736)) (node (lf 121508719763613) (lf 14027399367) (lf 8255135803) (lf 121508719763613)) (node (lf 1859747) (lf 133605092909203) (lf 10939924496) (lf 1859747))) (node (node (lf 112710479093899) (lf 63225610018867) (lf 893029) (lf 16241680498)) (node (lf 47832447049751) (lf 103916399665309) (lf 4501537042520552914994) (lf 827482)) (node (lf 10805829783) (lf 7315497035) (lf 8658067577) (lf 10805829783)) (node (lf 1035923583015338118) (lf 65426781003799) (lf 10939990040) (lf 1035923583015338118)))) (node (node (node (lf 1335443) (lf 129204361715851) (lf 51133398278171) (lf 117658213859356)) (node (lf 11745353871) (lf 31339772698647) (lf 1080992019110232232) (lf 14362001462)) (node (lf 101715094446217) (lf 12953460897) (lf 8121147507) (lf 128658296356966)) (node (lf 53330676293661) (lf 1712209) (lf 3244331) (lf 53330676293661))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 123160135106764) (lf 10603937822)) (node (lf 3422740499) (lf 136901614280857) (lf 1941613) (lf 126456320278586)) (node (lf 50031738740763) (lf 13490512007) (lf 16712106168) (lf 50031738740763)) (node (lf 123708011454621) (lf 132506252353737) (lf 3318163) (lf 123708011454621))) (node (node (lf 11476770955) (lf 106114751783057) (lf 123709823778976) (lf 14362001443)) (node (lf 99516339658901) (lf 12550824091) (lf 62129722499121) (lf 15033172035)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 4722929499900524331068) (lf 8117288054694580748428)) (node (lf 1482915) (lf 1744981) (lf 105562780467216) (lf 1482915))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 128108608643271) (lf 12483674170)) (node (lf 118208171548823) (lf 864795044787683500) (lf 134706483585203) (lf 16241279066)) (node (lf 720663361889681550) (lf 14832738507) (lf 8658034801) (lf 720663361889681550)) (node (lf 12416524455) (lf 4353854987594686316566) (lf 105563317338136) (lf 12416524455)))) (node (node (node (lf 1543626759) (lf 3288703019) (lf 4501428942383386017818) (lf 128653330300956)) (node (lf 97317584773263) (lf 531454995955236886) (lf 61030211084363) (lf 15435874358)) (node (lf 828750302635278484) (lf 614467) (lf 7986896999) (lf 15436054630)) (node (lf 53330676293649) (lf 15101206733) (lf 3178821) (lf 53330676293649))) (node (node (lf 756688309946753158) (lf 11745452199) (lf 6510338135) (lf 128653464518686)) (node (lf 12013707411) (lf 136901614182553) (lf 132507057873069) (lf 136351925076026)) (node (lf 102814874558603) (lf 14430036103) (lf 8389615723) (lf 102814874558603)) (node (lf 7084274890716363292816) (lf 1728595) (lf 3211631) (lf 7084274890716363292816))) (node (node (lf 13624270987) (lf 132503030833297) (lf 1859683) (lf 15033172003)) (node (lf 1237015) (lf 35738222026797) (lf 132506990739632) (lf 14362124374)) (node (lf 8117414157133615890572) (lf 12175328511995280900106) (lf 1056863) (lf 8117414157133615890572)) (node (lf 98967590600866) (lf 14832804051) (lf 126453501706256) (lf 98967590600866))) (node (node (lf 17043571204103) (lf 1089970077883973778) (lf 127558852821158) (lf 1425498)) (node (lf 711652314142883974) (lf 1532079) (lf 134156727763122) (lf 126458870415456)) (node (lf 35736342749213) (lf 15906513101) (lf 8657969217) (lf 35736342749213)) (node (lf 15637815465) (lf 14430126230) (lf 126454038577176) (lf 15637815465)))) (node (node (node (lf 11208302727) (lf 12684992683) (lf 68725987057755) (lf 10469998620)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 130307900334283) (lf 16643981366)) (node (lf 1269787) (lf 1679561) (lf 7986798647) (lf 15704490090)) (node (lf 123705863954585) (lf 16174948553) (lf 3162439) (lf 123705863954585))) (node (node (lf 2885787659) (lf 1450033) (lf 6376054815) (lf 10604216350)) (node (lf 14161207443) (lf 32439015923739) (lf 131957301805228) (lf 123158187999296)) (node (lf 33537319477275) (lf 1646665) (lf 8255332443) (lf 33537319477275)) (node (lf 811043) (lf 102158438020455122562727954) (lf 3219847) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 7084346957107568115856) (lf 128658297348258) (lf 15704809578)) (node (lf 30238650327059) (lf 68723570860061) (lf 1990771) (lf 133055269191766)) (node (lf 423355959239458838) (lf 15772246155) (lf 974959) (lf 423355959239458838)) (node (lf 127004935774343) (lf 16443416725) (lf 136349106503696) (lf 127004935774343))) (node (node (lf 96216999387271) (lf 12148170901) (lf 66528037642343) (lf 15704899690)) (node (lf 1253401) (lf 35738222010417) (lf 68727597867123) (lf 136354475212896)) (node (lf 53328528793625) (lf 8707854109071898132620) (lf 3293443) (lf 53328528793625)) (node (lf 1400875) (lf 53332287348809) (lf 136349643374616) (lf 1400875))))) (node (node (node (node (lf 1335431) (lf 129205167038635) (lf 66526963769429) (lf 10469425180)) (node (lf 11745222795) (lf 16443220149) (lf 136904835915945) (lf 12482723894)) (node (lf 101715094462613) (lf 12953559225) (lf 136905641074869) (lf 16241279077)) (node (lf 53328528777241) (lf 13960298638) (lf 3260709) (lf 53328528777241))) (node (node (lf 11208417415) (lf 12684992653) (lf 68725987057741) (lf 105563719991326)) (node (lf 7674638256168252833928) (lf 66524816023577) (lf 1062978719843958954) (lf 12482986042)) (node (lf 50029859659795) (lf 12027736542807803314182) (lf 4722911483303528431672) (lf 16241361010)) (node (lf 123705863938201) (lf 132506252353741) (lf 3342667) (lf 123705863938201))) (node (node (lf 5033385995) (lf 97318524526737) (lf 4722803383716452892704) (lf 12482723875)) (node (lf 86321931657363) (lf 12685107379) (lf 1974385) (lf 136352327729216)) (node (lf 103914386137229) (lf 15638012103) (lf 4722929499901061333084) (lf 103914386137229)) (node (lf 10773348927599370633250) (lf 117661972979858) (lf 11678122000) (lf 10773348927599370633250))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 958565) (lf 16644333688)) (node (lf 87421443301523) (lf 103916399599773) (lf 4501537041969656250418) (lf 15435874394)) (node (lf 10805829775) (lf 6241787981) (lf 8658067569) (lf 10805829775)) (node (lf 3288670247) (lf 4353854988144777773126) (lf 11678187544) (lf 3288670247)))) (node (node (node (lf 89070240874630) (lf 129205167022219) (lf 4501428942933745877066) (lf 10469720092)) (node (lf 6420178585566483398790) (lf 531455546046693414) (lf 1117020816129196200) (lf 737334)) (node (lf 101715631349897) (lf 106115288670369) (lf 8121147495) (lf 131956831289446)) (node (lf 35736342700049) (lf 62128917192781) (lf 3326251) (lf 35736342700049))) (node (node (lf 110511187370119) (lf 97318524510375) (lf 123160135041180) (lf 123155906297886)) (node (lf 3422773267) (lf 106115288604825) (lf 68727060930667) (lf 128655343566906)) (node (lf 87421711769747) (lf 127008023060679) (lf 16712007864) (lf 87421711769747)) (node (lf 106113677861009) (lf 123709085524113) (lf 3195235) (lf 106113677861009))) (node (node (lf 13624254603) (lf 132504104607919) (lf 15101296800) (lf 14362632278)) (node (lf 117108525703317) (lf 846779546229620890) (lf 132507057856721) (lf 16241279043)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 4612235521360850026556) (lf 8117414157133615939732)) (node (lf 1417385) (lf 5973385299) (lf 117657408552976) (lf 1417385))) (node (node (lf 918828892453707914) (lf 133602810945683) (lf 128108608643239) (lf 12886327360)) (node (lf 118207768879239) (lf 1581243) (lf 133605898215603) (lf 16643981402)) (node (lf 1318945) (lf 15906480331) (lf 8658034785) (lf 1318945)) (node (lf 15637749927) (lf 118211661586583) (lf 117657945423896) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 3020251149) (lf 1810525) (lf 131951865233436)) (node (lf 97316510998665) (lf 1515577) (lf 59930564976683) (lf 15704342582)) (node (lf 828746454143238280) (lf 680003) (lf 7986896983) (lf 131957099724906)) (node (lf 88521357631641) (lf 16174948557) (lf 3227973) (lf 88521357631641))) (node (node (lf 900812294115631238) (lf 11745452175) (lf 6510338079) (lf 131951999451166)) (node (lf 14161191059) (lf 864792845361676440) (lf 130307900154029) (lf 12483264570)) (node (lf 837756402579759250) (lf 15503777927) (lf 8389615707) (lf 837756402579759250)) (node (lf 8265006124671624741008) (lf 63228026200147) (lf 3285391) (lf 8265006124671624741008))) (node (node (lf 11476885643) (lf 106114751733905) (lf 63229100089443) (lf 15033720928)) (node (lf 30238650343447) (lf 35738222026781) (lf 1085497268139327664) (lf 126458199326806)) (node (lf 1302559) (lf 15772262603) (lf 1007735) (lf 1302559)) (node (lf 1368103) (lf 16443416787) (lf 128652524994576) (lf 1368103))) (node (node (lf 87420906365067) (lf 3825639475) (lf 127558852591782) (lf 15033811040)) (node (lf 963857191877664914) (lf 1532063) (lf 1099011914909499570) (lf 128657893703776)) (node (lf 53328528793629) (lf 14027432077) (lf 8657838145) (lf 53328528793629)) (node (lf 12416524425) (lf 14430027926) (lf 128653061865496) (lf 12416524425)))) (node (node (node (lf 13355786375) (lf 11611234445) (lf 53332555816989) (lf 10940039198)) (node (lf 7674566190327676371080) (lf 66524816023607) (lf 130307900137643) (lf 1015862)) (node (lf 32437673631771) (lf 1745097) (lf 7986667575) (lf 133057014022256)) (node (lf 123705863954577) (lf 14027399313) (lf 3342663) (lf 123705863954577))) (node (node (lf 1812062219) (lf 35737416605713) (lf 1843297) (lf 1425443)) (node (lf 12013756563) (lf 549472143847866410) (lf 7584211051) (lf 126456722931776)) (node (lf 3394471143134332141580) (lf 5436416071) (lf 8255332411) (lf 3394471143134332141580)) (node (lf 1368227) (lf 133605092925651) (lf 83572547584016) (lf 1368227))) (node (node (lf 42333143965709) (lf 8855301943827363070096) (lf 133056343859362) (lf 16107044899)) (node (lf 47830836371475) (lf 68723839311917) (lf 64329148424243) (lf 136353804124246)) (node (lf 423355959239458830) (lf 128656552321162) (lf 974943) (lf 423355959239458830)) (node (lf 127005338427527) (lf 1098999269653364884) (lf 9664692240) (lf 127005338427527))) (node (node (lf 9731956871) (lf 16443154611) (lf 136905372803303) (lf 16107552880)) (node (lf 3246879176145877778452) (lf 576496490458316848) (lf 68727329415253) (lf 15033401440)) (node (lf 35736342749201) (lf 14027415751) (lf 3326211) (lf 35736342749201)) (node (lf 58827831877675) (lf 66526963769431) (lf 10201563160) (lf 58827831877675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae2e382430cdd 0x19fa396c50f08d5 0x572397c67b0982 0x10cc0c18731825a) (w 0x1cce377863b0d6a 0xe1a39ac053011d 0x1ce604187378732 0x149239dc2430609)) (q (w 0x4b4354473d853e 0x1d0622d84728e7f 0x1d0e23e850f0a45 0x1d16373812d0d59) (w 0xa3a3a3c4c10ac5 0x7bc2484749853e 0x1d3628985248e97 0xc8a3a7c0210711))) (q (q (w 0xf9a3a8c399073e 0x3943984753864a 0x185a3aac4350306 0x82c312475785ae) (w 0xe7c1c4420b8c42 0x1d6e07783f68eb3 0x1d762a085430d4d 0x1d7e28785110dad)) (q (w 0x1d8625f84c30e1d 0x1d7c389851b0dbd 0x1d8e096815e8ebf 0x144433947658306) (w 0x147c34e47678d06 0x144c34647698a22 0x1a523b4c7690dbe 0x1c4a3b5c50f0a26)))) (q (q (q (w 0x1dae3b5869d0a3a 0x1db621984370c59 0x1db4371843b0c5d 0x60c0bf85d28edb) (w 0x70c138800e8edf 0x16462dd85908ee3 0xfda17fc2d905fd 0xe5c1914773868a)) (q (w 0x35c0b04775868a 0x9e4139477782fa 0x1dee16c83008ef3 0x114a3bec5690306) (w 0xbc4310477f8742 0x69c317478185e6 0x1e161d684528f07 0x1ada3c3c4390c59))) (q (q (w 0x1bfa3c4c6a70a6e 0x194c007478b8ad6 0x1e36334800e8ca7 0x3a325c64b001d) (w 0x192400746578cae 0x1e3e19983828c93 0x4de09c8009026d 0xb0209cc3950645)) (q (w 0x147c344479184c2 0x191400747938d72 0x1a3414f86de8c8b 0xffc34e47958d72) (w 0x1bf23cbc6910d1a 0x1e6634886bd053e 0x7523cdc5330a95 0x165418d464f8c9e))))) (q (q (q (q (w 0x19a633481d48f3b 0x1e7e31585110c75 0x1e8631185130c75 0x16060e385810b15) (w 0x1bf22c5c0850c95 0x12923d1c6910a26 0x159436347a588b6 0xee420847a78ad6)) (q (w 0x1b6c23f86d68f53 0x1eb607481168f57 0xe241c18055011d 0x1abc2a286e88f5f) (w 0x1e1c315475d8eba 0x10f421d86d08f0f 0x12fc31a47878f0e 0xb5c30e47b18c6e))) (q (q (w 0x14cc2b147b385b2 0x181417086848f6b 0x18ec21d86ee8f6f 0x1eee320800e8f73) (w 0x129a3bac77509b5 0x1ef61ab8203096e 0x123a3dfc3c107e9 0x135626c84d50696)) (q (w 0x1c5e26184c10e2d 0x1f0628d85150db9 0x1f0e33f84bf0cf9 0x1f1633983ff0d05) (w 0xeca3e3c3750979 0xe223e4c31f0642 0xb8418047cb866e 0x1f3e13382c08f9b)))) (q (q (q (w 0x1f4602680530139 0x149a3e9c1f104b9 0x12bc2a347d58816 0x1f660fc83508faf) (w 0x1f6e07980f1001d 0xa523eec2dd0a99 0x16ec2bc47df84ce 0x71c00085830fc3)) (q (w 0x1f962ad84e28fc7 0x15e62bd85790001 0x15322bdc2a10fa9 0xa41c447d5895e) (w 0x1fa627d85488fcf 0xc0a3f5c16f0601 0x75c14947ed847a 0x1fc611e83048fdf))) (q (q (w 0x1fce14e829f0bf9 0x1fd6335829f0cdd 0xc8a3fbc2a10a4d 0x105c2a347f9873a) (w 0x117e0e2845e8ff7 0xc123fec4ad0a91 0xb5c18047ff853e 0xa3a401c5551003)) (q (w 0xa7c313428f84ce 0x201e13384e6900b 0xa42404c0d70521 0x39c007480b84ce) (w 0x16ec2d0480d81d6 0x203e1d0844a8b43 0x2046044808d0f75 0x19fa409c5550e75)))))) (q (q (q (q (q (w 0x59c22948158e56 0x206615086c6902f 0xfda40dc32907ed 0xc8c1ea844b06fe) (w 0xe2a40ec81b07ea 0xe6c09c481f8666 0x208602883868273 0x182a411c3290645)) (q (w 0x2341c3482585ba 0x20a61948382904f 0x97a044c0890b15 0x7d4247425f83a6) (w 0xfe22c5c4d309b2 0xbe4337482b866a 0x1aec21d882d8c4e 0x20c62568546905f))) (q (q (w 0xc8a419c1390705 0xa14284483587aa 0x139241bc5290a5e 0x594227483984ce) (w 0x20f613c82b69077 0x14a429681f90919 0x21060f08474907f 0x128c25582210f8d)) (q (w 0x21161d083829087 0x16522f2c5e5001d 0x165618d80010fc2 0x113a3f0c2870a15) (w 0x3a423c3f507aa 0xeb419141c98392 0x114c1b9844e875b 0x212e2aa83049093)))) (q (q (q (w 0x213633984390ce9 0x213e2f784390be1 0x2146335829d0bcd 0x1b22429c4230a99) (w 0x111a42ac5690aee 0x1641c548578726 0x13c242cc08502da 0xb5c181485b87b6)) (q (w 0x14a40fc852c90bb 0x21863fa829090bf 0x218e21e80d902b9 0x158a432c2d90581) (w 0x1ea2433c4330ad2 0xd1423b48698a8a 0x116c278486b8696 0x1f362b587cc90db))) (q (q (w 0x12ea437c5710601 0xd2401c487186f2 0x136a1a4c1f7003e 0x4b4209487388fe) (w 0xeb61d383ac90eb 0x136c269822510e1 0x21de08f815c90e3 0x21e629b841d0825)) (q (w 0x158a410c0591041 0x1cbc33d887b8a1e 0x75425a849090fb 0x75243fc5050a02) (w 0x20fc13c8881896a 0x1a12441c52d10be 0x3941f548858aca 0x2226072815c910f))))) (q (q (q (q (w 0x11d2445c5370d09 0x1074221488d8906 0x224623d846a911f 0x1812449c17d0bcd) (w 0x152421182d102a6 0x10742a348958a8e 0x1884398866c912f 0x13ec44b86849133)) (q (w 0x166c18d488b9116 0x226e29c85628b37 0x223244ec88b0ced 0x22360ea84bd03ba) (w 0x21fc239802b08e9 0x13c4282888d039e 0x19fa446c32108b6 0x227e40787438e86))) (q (q (w 0x1cbc450c47d0e59 0x220441f48a38cfe 0x14b2440c26d10be 0x2ec44088a58ef2) (w 0x220628084f507ea 0x14dc27d84ad112d 0x115439648a78d0a 0x12f423e82210956)) (q (w 0x19dc407867f0e5e 0xf6c1f88325114e 0x19ea396c67b0642 0x64c18048a99146) (w 0x1e0433748ab85b2 0xbbc430866a915b 0x22be335867b0a3a 0x1e41c383a50979)))) (q (q (q (w 0x9cc0c081d30b8e 0x190431088af1132 0x226621982610642 0xbdc33788ab0cd9) (w 0x179c150868505e6 0x354335889901da 0x111244cc3f50176 0x226400748af871a)) (q (w 0x1cb427a83f50176 0x19d432088810d06 0x114c0d988609133 0x147407a88a90742) (w 0x218606a867b0cd6 0x2141c383a11145 0x2ec192800f10c2 0x226433b83f507e2))) (q (q (w 0x13c427a845504c2 0x190444086830e5a 0x14a2396c6750cf6 0x140441f84cf899e) (w 0x1102430c33b0706 0x22663428881883a 0x228e33782d90cd9 0xe0c3e2838d1131)) (q (w 0x158a430c8610676 0x22c634288998a6e 0x22c2459c2ef0cd9 0x218433b88450e5e) (w 0x19cc426833b0a36 0x1cb633a867b0e5a 0x842430c20f0ee1 0x158a45ac2730012))))))) (q (q (q (q (q (q (w 0xb7416048b78a36 0x22ee1ae800e9173 0x13c245ec3f50176 0x19ea45fc49d114e) (w 0xbdc310489f913e 0x227e44f86769183 0x1a0c1ed84fb117e 0x127427886750a02)) (q (w 0x230e3978562917f 0x1a1429b88c5901e 0x225629b8894918f 0x22fc3e288c70ced) (w 0x143c1ed8675109a 0x127427885010d06 0x190427c88bd0cf6 0x19ea396c72d093a))) (q (q (w 0x48c16048bf8e86 0xa41fa48c785ba 0x22dc33948c987e2 0x19d429b884d0cf6) (w 0x219245bc72d1192 0x941c148cb825a 0xe3422048cd870e 0x2346010838a919f)) (q (w 0x228a415c82b066a 0x228e310878105ee 0x22043e28501099d 0xe341d086771056) (w 0x22dc2b0872f119a 0x20ae34286750e5a 0xf6c27d888b113d 0x19da440c5010d06)))) (q (q (q (w 0x14dc44087c5118a 0x23243af8685109a 0x1274278850107b6 0x1cb425686751056) (w 0x1fde20287f68e5b 0x2102415c86104e5 0x210622d81cf10fe 0x210425e880f1139)) (q (w 0x223419084ad0cea 0x116c27883db0c82 0x116c441472d8e5a 0x1a0c28084f109ea) (w 0x1cb6320872d110a 0x158a420c4fb0a8d 0x1cbc33f887f8ace 0x220633d866b0a3a))) (q (q (w 0x220e2e380810c41 0x22361c188cd0675 0x220244ec1810889 0x12cc21988818a6e) (w 0x227e39683230d0a 0x22de02988610421 0x21ee41f887b0d05 0xdd444f844b0ced)) (q (w 0x227e396832306f2 0x234e1ba83790895 0x227c33a48d58646 0xac43088b4913f) (w 0x142c243847308ea 0x13e4255827f03aa 0x12dc44f845b09e2 0x1904396832306de))))) (q (q (q (q (w 0x227e16c82be8e5b 0x1a1245ac12d0821 0x20fa440c4331102 0x19da46bc32307ae) (w 0x133c44648819102 0x15a421988ce91b3 0x1f1444688db883a 0xc8c1df83d711b2)) (q (w 0x1cb444084b30d0a 0x107420748818cee 0x22041a986850a6e 0x19dc39683b50866) (w 0xefc46a48818cea 0x220446988d691b3 0x133c22548dd8e5a 0x12cc19183d707aa))) (q (q (w 0x133e440872d11ba 0x103a46ec8d31101 0x12ac21188df86a6 0x143c45848e18c0a) (w 0xc8c1df8675109a 0x2214396872f11ba 0x133e33d84cf0d06 0x12cc19183d5101d)) (q (w 0x133e3968881099e 0x12aa440c7c50885 0x12f4207822106a6 0x7b429748b18642) (w 0x1de20f6c48708ea 0x140c279852d0596 0x12ac32081ed03aa 0x2376191836f096e)))) (q (q (q (w 0x140c19184b703a9 0x7b429688e387ae 0x147c33548e588b6 0x165e2cb831a91cf) (w 0x30c267845b11b9 0x229c27988b10e5a 0x116c1da8433083a 0x1cb43428537099e)) (q (w 0x8ac0a988e0914f 0xf5416682cb058e 0xf1c13981d507b2 0x238c27980c304f2) (w 0x23640f688e5109a 0xed429b88a70cee 0x1cb434284cf08b6 0xf1a163c6750c82))) (q (q (w 0x222c27980c30f1e 0xc8c1b7837508b6 0xb36267872d095a 0x11cc23a802b1175) (w 0x73c11084910956 0x11d419b81e09117 0x20aa453c49108e6 0x74422d8473066e)) (q (w 0x7bc3a984789057 0xcdc23c47539056 0xd7400781dd1057 0x116c3a984aa83bb) (w 0x13cc22d88a703ba 0xf5c33987670f8a 0x190416683c3077e 0x133c22d872d076a)))))) (q (q (q (q (q (w 0x11e20eec433058e 0x2252166c4730e96 0x2dc34284f309f6 0xde41bd80c10186) (w 0x1cb42568323078e 0x19d23a5c4cf08b6 0x236439641dd83ba 0x7760ee86770e96)) (q (w 0xc841e1888b0979 0x116c396864103ba 0x77633a82c7099e 0xe1a163c47f0a51) (w 0x3c1ae84ab116e 0x8c1c4474b88b6 0x116c3a5833708f2 0x19dc3e288da8e97))) (q (q (w 0x12d4320880f0e96 0x19d427982c70d0a 0xf0c1df83d707aa 0x1cb40ee84b30646) (w 0x14a20eec4cf08b6 0x12cc23f832307ae 0x1a0c34285670cfe 0x1cb426781dd110a)) (q (w 0xa840d985e683bb 0x2262267c66b0fea 0x224c310472d8e5e 0x3c3ed80e90e97) (w 0x65445647538c82 0x10cc44c47db8302 0x19ec335851d0d0a 0x1f34337488b8e5e)))) (q (q (q (w 0x222e44586749127 0x188433a843b02c1 0x114c038816702de 0x35409c8357070e) (w 0xc8c445867707ea 0x19b409682c49117 0x229e43a866c912b 0x1a12458c0d702b9)) (q (w 0x146c39648bb8ace 0x10d633984350cf6 0x19d2396c02d013d 0xd5c4464435886a) (w 0x236e191813911b3 0x22ec44584350cee 0xc6a21ac6850cfe 0x9fc285431b8b32))) (q (q (w 0x21222ccc4f109f2 0x140c27a488b8342 0x122c10d81d5116e 0xe1c46684d309b2) (w 0x22de1ab83970952 0x23760be81931159 0xc8c0ee8641116d 0x65444148b7886a)) (q (w 0x3a42f348838306 0x162a470c40b07ea 0x10d419181dd072e 0x10742224435916e) (w 0x12a410788a4916f 0x232405d88bd001e 0x20fa452c64107ea 0x96c2e348e38a02))))) (q (q (q (q (w 0x23960c181810cde 0x33c19d801f0225 0x179c3028389101a 0x19bc0c9818d1106) (w 0x5bc47286210f02 0xc14337480d8c82 0x14b414b830911d3 0x223411e835d101a)) (q (w 0x774471850109b2 0x171c3ed8444901b 0x2034475c38d074a 0x15a420e884d11c6) (w 0x23a2406c6770d0a 0x114c11e830902de 0xc2614b83a109b2 0x1e04474c0e50521))) (q (q (w 0x19ac184856b0cde 0x20fc29682970d0a 0x2294339851b101a 0x13d4130867b03ba) (w 0x19b2184c4350a02 0x2244294480d9182 0xc2618486749123 0x128a43ac54510e9)) (q (w 0x1d0a452c8c9117a 0x8440e7821b09aa 0x128c252835d0596 0x1f1433d86830c82) (w 0x77432084eb114a 0x2272275c4fb0612 0x179a3a1c5c7083a 0x1884076866b0af6)))) (q (q (q (w 0x162c1c683a50e86 0xfd41f883251152 0x15ee33d86830a1e 0x22fc3a1c8cf0b15) (w 0x1a0c0ee857b0f8a 0x1a1420e84fb0612 0x19d427584f908aa 0x15ee29b867489d7)) (q (w 0x19dc407889d90fa 0xf6c184868309d6 0x19d2275c4350d0a 0x10ec33a48a58866) (w 0x19dc41d88bf8c42 0x230642683f5114a 0x13ae21a83db09d6 0x9840fe82cb1129))) (q (q (w 0x21f629b887c912b 0x225433688a3057d 0x14dc13081fd0596 0x10743a1887c912b) (w 0x162a3a1c68303ba 0x21f644c872f0742 0x203609081231019 0x19ec341850f10f9)) (q (w 0x1d0a43ec1dd0612 0xc2443e86770f8a 0xc340a547438d0a 0xe841d2842f04ba) (w 0x9ec45484d507be 0x9cc1c381d104fa 0x15c029804d0412 0x22f400784a9041e)))))))) (q (q (q (q (q (q (q (w 0xfc446480bb064a 0x774320874307ea 0xc2434184350642 0x13ac278845509ea) (w 0x614401404d8cea 0x1fd421485e70c0a 0x19bc46080ed0cda 0x18843c083f505ee)) (q (w 0x2134219843b0cee 0x1a0c21a804d0cea 0x7f415f404d8612 0x10be072866a80af) (w 0xc2434188850099 0xb2410e8210809b 0xdb41b5844a843b 0xc2619983f08593))) (q (q (w 0x1e9434288950ce9 0x1340ee845b09f2 0x10d623f84d2809b 0xc1226ac5690d09) (w 0x203430244eb853a 0x146c46246418822 0xf54426867b0ce6 0x1a1433a85370646)) (q (w 0x71422e4743809a 0x7860df81e088bb 0x11820f2c1bf03c9 0x70c13a4461838a) (w 0x8460e0821084eb 0x78a109c1c10425 0x70c13941e3837e 0x1de60e1877884e7)))) (q (q (q (w 0x204240ac2fb1029 0xf6c3f04811810a 0x8760e1821c8fc3 0xd52100c1b90401) (w 0x6ec1344355862a 0x12c623284b084d3 0xeea1dec3170779 0xc4c19343bb862e)) (q (w 0xc9e0de84588627 0x1efa22cc4370eed 0x10ec398477781d2 0x21e6219887890fb) (w 0x1d922b9c57310ad 0x14643f24765886e 0x215e29b88668fcb 0x110a433c537081d))) (q (q (w 0x14e443248958aee 0x223e219888e90cb 0x221a44cc43702b9 0x147c2b148878a3e) (w 0x15f62be80009153 0x71a000c57f0001 0x16140e3457f8b06 0x16162c381c68b07)) (q (w 0x13120e3c589038d 0x16ec2ce44c58b6a 0x16262de85ae8b0f 0x16c22cec5bd0b45) (w 0x16e42c145a38b72 0x165e2dc85968b07 0x15f22c2c5b70b09 0x16b418d457d8b5a))))) (q (q (q (q (w 0x163e2c9858e8637 0x3a000c5930001 0x73400741bf837e 0x7160e2800e839b) (w 0x3a0e0c1c1001d 0x72c00741c38386 0x164e30f800e8397 0x3a2d6c65b001d)) (q (w 0x198400745af8cca 0x16d6301800e8b63 0x3a2dbc667001d 0x171400745b98cba) (w 0x1e00381d4801f 0x752005c00b03a9 0xc64193400d801a 0x15ac17f41d588c6))) (q (q (w 0xc66289874885ff 0x21d2193c43d1111 0x15a444745bb8876 0x171621e88868b7b) (w 0x19fa301c43910d1 0xf543a18567101e 0x1341918685077e 0x13a416484a28c3f)) (q (w 0x187c19088da8cb7 0x198640684108cbb 0x14dc20b842b0c81 0x112c1d3887a8c83) (w 0x1a1429b867b0c82 0x1996026861f076a 0x13430f81dd0cb5 0xe1c02987ba8cb7)))) (q (q (q (w 0xd5c25488cd0ccf 0x19923a1c72f074e 0x1341e287430cb6 0xe1a32dc1dd0c3e) (w 0xe541ab86659022 0xe0a3a1c43b0c42 0x1d0c32d4749864a 0x196e30f804d078a)) (q (w 0x1a14186856b0cdd 0x19fc1d384d908a6 0x77432e865b1176 0x1de2186c6750c3e) (w 0xcdc166852d0596 0xf5c0e084f3101e 0x16c19183d50786 0x128c02687a50592))) (q (q (w 0xc3618681dd08b6 0x150430fc4c30ac5 0x146c32dc30d0cfa 0x19ec19183bf0ce6) (w 0x73c24784da8cbb 0x162c247c4bb044a 0xc3422e84f08e87 0x11f4267852490d3)) (q (w 0x143c2b2880f0cfe 0xf6c3428683089e 0x19ec43484fb0a02 0xe8446b44cf8646) (w 0x112c32e88850d06 0xefc42683d50cea 0x70a267c323099e 0x196a32ec00b000e)))))) (q (q (q (q (q (w 0xdb41c3465b8a1e 0x18841ca88110896 0x196e061865b0876 0x13ca43ac5410ac5) (w 0x133c186845d0cb6 0x1a0c434867b0cea 0xe9c320844a8cb7 0x10ec33286208c83)) (q (w 0xed427980c30c82 0x1a141d3844b06da 0xc34267845d107e 0xf1c06184f28c83) (w 0x196c32088688ccb 0xde426c46418cea 0x179c404866a8cb7 0x19bc44581b30c42))) (q (q (w 0x154c13086850ad6 0x1a0c29682971092 0xc3422e84f3110a 0x19ba320c4cf0c82) (w 0x152c17082dd1166 0x150420b842b0c0a 0x1a1427d867d0cea 0x21a6267830d0c82)) (q (w 0x133c43483950895 0x21ee16c830290d3 0xb02443c51d0cd5 0x22143414889825a) (w 0x104c24b854e910b 0x48c16e85410586 0x19f420b842b0c0a 0x19b4342855509f6)))) (q (q (q (w 0x19bc1d382ef0896 0x1a142b3856b0cfe 0x190443484cf061a 0x22ec33f44978cea) (w 0x112c1d3c3a7099f 0x216e1ea885a8c83 0x21a627983d709f1 0xe84445c7c30ac5)) (q (w 0x1882447c67d0a82 0xbdc03888b382be 0x231c1a9866d070e 0xd7a45ec80d0826) (w 0xe241c188c180aa 0x114c0b788bc918b 0x1a1420b88e7111e 0x98433e86750a82))) (q (q (w 0x22f6289866a911f 0x223c46bc3090ce5 0xc24426488f89ea 0xf6c302888f11b7) (w 0x158a447c42907aa 0x20ec07a48ed91ce 0x113c1fa88c90206 0x23b433940b5816a)) (q (w 0x23be3b385628207 0x203c05a87c30205 0x19f42a084f507be 0x89425d40b5861a) (w 0x2d21efc4d309b6 0x125c1868323111e 0x12ee13d8272816b 0x23ba05ac0b50ce9))))) (q (q (q (q (w 0x1a143e185350612 0x19f405a8501101e 0xc3424b8323111e 0x1f0c43a867c816b) (w 0x19d440788e710eb 0x223c05a83bf0ce6 0x2d618684970646 0x2d446d83bf1099)) (q (w 0xc0a05ac323092e 0xb74429488f8f6e 0x23be28082c690a7 0x22ca478c3bf0611) (w 0x18140388167101a 0x5bc1b6842b070e 0x2d41ca88490896 0x22ce4288304901b))) (q (q (w 0x1362479c17302b9 0x1c3dd47f18fe2 0x13d247ac00b001a 0x48443148f7876a) (w 0x21c623f887090c7 0x1fb623f87ed09b5 0x158a47cc0e502c1 0x10bc3c048fb8a86)) (q (w 0x23b63e188ec885f 0xfe2406c80d0ce9 0xe2440880f1078a 0x10ec31083950666) (w 0x2d44068675109a 0xfe626780b5892e 0xc8c1fc88ef1109 0x1a0a1fcc497016a)))) (q (q (q (w 0x1a1433f856510e2 0xe9c24b830d1176 0xfe2186c0b507f2 0x2d618680b50c82) (w 0x1434186c53d0ac5 0x2d434086750e5e 0xe9c21d8780874f 0x1edc2a543a78cea)) (q (w 0x105c1d383f98cde 0x13f433a853d0852 0xc8c34280b50d02 0x1ea21d3c6830742) (w 0x3540ae44978a7a 0x48424b867307ea 0xf5420b81a10c42 0x1a0433a84290c0a))) (q (q (w 0xfe40b78323016a 0x14f4214841708a6 0x2d434084fd0cea 0x14921fcc3230d0a) (w 0x3b42f3866b0542 0x213421d83f50c42 0x143433a83d507f2 0x1a1405a868109fa)) (q (w 0x19ec33f847d0646 0x133e418858a87f3 0x14f420b83a707f2 0x1a0434184fd0cea) (w 0x235a1d3c685016a 0x105c29e86610772 0x115427043f98c0a 0x19d41fc83a68c83))))))) (q (q (q (q (q (q (w 0x1a04191842907aa 0x23cc3c04661816a 0xe9c46d86608f53 0x20fa1d3c32307aa) (w 0xfe41d3832307b6 0xc8c33a842907aa 0x20fa1fcc0b50d02 0xf6c1ea83f911b6)) (q (w 0x224a1fcc3a70646 0xe84229816f0616 0x1814342852d052e 0xc8c1ed83f90852) (w 0xac447a43a7874e 0x218c2f342ab8556 0x5bc0d081b30c42 0xfe609184108563))) (q (q (w 0x108c330c2e10a95 0x1a0c27e87b78a7a 0x13f43db866e901b 0x218e11084bc8f6f) (w 0xe9c22748858956 0x22ee27d84e09127 0xc6e258831b0b65 0x1543dd42198432)) (q (w 0x16ce1da83e68963 0x158a46bc2970609 0xa9c40948db8a7e 0x21be16c886e91e7) (w 0x19aa47ec3b909c1 0x240618688ff8a32 0x228c33788510601 0x5bc0ab819d0342)))) (q (q (q (w 0x240e06c81609147 0x19ac09080d70f51 0x6cc0d685e70c0a 0x42cf83128f53) (w 0x69c0b788b28b3f 0x235e46b852c920b 0x19fc3958905111d 0x228c31087a90cde)) (q (w 0x5bc1d185c70d0a 0x1a02395c80f0896 0x1cac33a47a99202 0xfd2395c3a71126) (w 0x484458488f876a 0x228c34248938cd6 0x113c33a843b0c42 0x10421d3c3a70e56))) (q (q (w 0x103a395c1210846 0x63444a48a38a7a 0x22c646f84a2912b 0x103a480c0ed07e9) (w 0xed44584905876a 0x179a458c04d08b6 0x13f42a349078326 0x242625681dd0d02)) (q (w 0xfdc1f880bd0791 0xfda486c32f1217 0xd14269490f865e 0xb7c0e34911868e) (w 0xb7e1df83f4838f 0x1662489c25b09b5 0x116c251491588b6 0xdc61b8809e922f))))) (q (q (q (q (w 0x1d4c07980ef0e95 0x11ec48987f48e97 0x148e2e385230a4e 0xc02197c32f07e1) (w 0xc7c02647538306 0xcbc02647f5922a 0x1f5e27e87d6865f 0x774110831d0979)) (q (w 0x244e22d89170956 0x11d248cc27f04e5 0xfda48dc479068e 0x3a43dd491d8672) (w 0x31c062491f81de 0x248e1d6844a9243 0x244c3fa83531209 0x241618f890c8feb))) (q (q (w 0x57420880d5111d 0x243640a8304911f 0x249618f8489106d 0x218a493c2970601) (w 0x218e25184ab06f2 0x8023f6c8af0fd9 0xfda2c1c5830b1a 0xac0f0458d81e6)) (q (w 0x7b4457c47508e6 0x24ae25984a29253 0x11ca496c4890645 0xfec220492f890a) (w 0xf6c41b4425884a 0x24ce23f82c71263 0x14b249ac4b309a5 0x7c447a49378a12)))) (q (q (q (w 0x10be21783ea9273 0x20da49dc06f0141 0x1a0249ec31f0696 0xa1c284493f861a) (w 0x250e1a988a29283 0xe9a483c9070cdd 0x128a4a2c31f0642 0x744284494788da)) (q (w 0x1a024a4c83f091a 0xeb449a48ff91fe 0x12140ee88b0926b 0x221e443867a9163) (w 0x1fb24a5c45b1251 0x4b443c47ed85b2 0x253625c88f490f3 0x241a420c4af1081))) (q (q (w 0xaae47a82ab055a 0x24e2483c0670139 0x24e626984db096a 0xf7a332c66509e1) (w 0xd4c3a4494f9272 0x117c495872e8e93 0x103a4a8c3570f1e 0x19ea3a4c3e70e92)) (q (w 0x19f426187c308fe 0x2556199847292a7 0xc8a4abc3b907cd 0x3c43df495986ae) (w 0xc8c3b186211022 0xe0c1c3832900e2 0x256e11082108f7f 0x12ac25182ef00a6)))))) (q (q (q (q (q (w 0x1e3c441845f0cde 0x115c235495d870e 0xe0c3c783250cf6 0x83c3bb87ba92bf) (w 0xc8c22c84ab0bce 0x1e3c194807108be 0x18841c18387119a 0x1efc33682f70cd6)) (q (w 0x24fc4a9895112ba 0x5ac48f80f48f7f 0xfdc1c483c10042 0xc2448283330646) (w 0x15f40e3854a82d7 0x5c0ec826509be 0xa4c148840f0256 0x2a429e888f08b2))) (q (q (w 0x247c07a85e710a2 0x19e41fa88c901aa 0xd741a9863f0ce2 0x19bc17b86210cd6) (w 0x1d3c1fb401785de 0x5c33640a9866a 0x3c4310874b0b76 0x2a43dd83c107ea)) (q (w 0x19ec39789250646 0x1efc1a9835d02d6 0x1a0449f895312a2 0x253c39740178d0a) (w 0xf5c1908309127e 0x14a429788370a0e 0x1e41c54017802e 0x1fc03c87ba82d7)))) (q (q (q (w 0x71c46f838a838f 0xf5c1e082c70f92 0xc2419983b51216 0x1cd20ecc6810a7a) (w 0xe2c25380211022 0xed41e0840f06a6 0x1cba132c3f107ee 0x23fc00b81d911d6)) (q (w 0xd5200bc7a90cee 0x22b20ecc79d0b42 0xc941f681591106 0x171a0acc383070e) (w 0x19bc0a5819500ce 0x181415982ab019e 0xb4409e852d10be 0x151c2a6832309f6))) (q (q (w 0x5bc08e8685127a 0x10441a98158827b 0xee429e8445081e 0x165c27f84e082b3) (w 0x168c26281d50722 0x11c1aa85a50b3a 0x19e4207841106c6 0xee40ac853d0ce2)) (q (w 0x56634284690926 0x7641b083650279 0x103c20885e7008e 0x111422083fd0802) (w 0x19c433c8685084a 0x1a041dc853d0cee 0x24fc3408159071a 0x19dc47f80170ce6))))) (q (q (q (q (w 0x237c44640478926 0x1a041dc853d124a 0x23ac339893f0e5e 0x5c49f80470e5e) (w 0x19ea00bc67711fe 0x11844a984c31252 0x23fc49f80170cfa 0x12c41c440178cea)) (q (w 0x11e199878f0152 0xc4a09ec72f0619 0x6e1f483e70036 0xfda0acc3b90e91) (w 0xc241998047017a 0x19cc3e28158808f 0x1a0c2868677008e 0x566340853d002e))) (q (q (w 0xf040e389430715 0xccc1da890b0f92 0xaae33a86810612 0xe3415587c50881) (w 0x19d400b867702b2 0x5c341850d027a 0x9920acc6750d02 0x14f428689090c82)) (q (w 0xed41d2868509fa 0xc2448280471216 0x99634086750666 0xaae18f83291215) (w 0x12ac189c053070d 0x1d2c221436186ba 0x1eec1e083f511c2 0x162c259832306c2)))) (q (q (q (w 0x23ac22f86830152 0x99634182650556 0x1f141dc88cf0e91 0x14f40ac82650ce6) (w 0x1a0c28686770cea 0x179a0acc681002e 0x99620583f7123e 0x1eea1b2c3571255)) (q (w 0x19da212c3610152 0x129e023838d0882 0x129c132800303c1 0xccc4aa847903de) (w 0x118400b86830cee 0x14ec3a4426582b2 0x143433a83b90cfa 0x32c06244df919e))) (q (q (w 0x1a0426f86728197 0x138627e879a89bf 0x19dc13287c509bd 0x9960ac80170d06) (w 0x99426fc61f0cf5 0x14340ac867d0a76 0x5e34080170d06 0x19d20acc3290099)) (q (w 0x1cbc443826590ae 0x11041c68685008e 0xf0c191457d8cee 0x1eec2cec04d0b2f) (w 0x71a2d0c3370656 0x1d041c484850b3a 0x244c1b083570b42 0xc94235459d88b6))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc2be810288d7 0x19fc1c985c70b3a 0x5c33b8441071a 0x222a081c6850af6) (w 0x11c33d866b0a3a 0x23b22bec67d0a6a 0x15f4339867d0a6a 0x1a140818441071a)) (q (w 0xc8a081c6830cee 0x171c1cc839f11e2 0x1fd21ccc7db008e 0x1d9c43a86850a6e) (w 0x40c29084a70cea 0x40c342889d002e 0xf141a584248207 0x116c1978741059a))) (q (q (w 0x15ec342432f8666 0xe341cc8444884b 0x239c42b4399808e 0xe6433986850cea) (w 0x168445887408733 0x244c1ab835d0cea 0x1a0c21283990f86 0x10961a383828733)) (q (w 0x1eec253c35d070d 0x1404278457d838e 0x5660ac83f08b3b 0x99634282650ced) (w 0xe7c1c4832d0af9 0x39c089439f838e 0x15ec44388c28afb 0x19dc00b86850732)))) (q (q (q (w 0x19d419788748733 0xcbe29087c5117a 0xcbc39788bd04c9 0x19dc00b81030732) (w 0x9961ab87368207 0x1fe2197c36f09a5 0x13a44aa4399872e 0x15ee23f82c70612)) (q (w 0xc8c1ce848907bd 0xe5c05486668b43 0xefc0ee83230952 0x20a22d1c159078a) (w 0xf141fa45a5873a 0x19f429a861e8c7f 0x199e23f894a8c3f 0x24e233cc31d11b1))) (q (q (w 0x1cde294852f0a06 0x19d429b87490ce5 0x140c0f8894c8e93 0x14bc26984db07be) (w 0x14d426f847f058e 0xd742d1474b8cfa 0x2a439b87bb0912 0xefc1cc8159078a)) (q (w 0x15ec26f474f82b2 0x1a0c3a7867d0a6a 0x1d3e05d877889bf 0x1a14335851d09bd) (w 0x137e341857b0cf6 0xed433a835310cd 0x1cdc244804d111a 0x239c342874b0cce))))) (q (q (q (q (w 0x23ac34184df0ce6 0x137e08180170cee 0x216a2bdc1f109b5 0x23041c4466788ba) (w 0x13239bc3330f1e 0x21f23a5c323077e 0xefc1cc479b81ca 0x2312023c309008e)) (q (w 0x1d2a3d4c31d0652 0xe0a2d1c5a306ae 0xca405483890962 0x5641e285a3073a) (w 0x11c33d850f0c3e 0x5661b7848e808f 0x1d22023c0470d09 0x1341da87c50ece))) (q (q (w 0x13629087c5119e 0x96c26c836f1189 0xe241c188830cde 0x10be192842e84b7) (w 0xf7a247c7db0a45 0x13c4236832f865e 0x220c1c3848f09f6 0xc942d9842f0cde)) (q (w 0x110c3ed85c704b6 0x14843e287670ce6 0x162a12dc685009a 0x96c446815982b2) (w 0x233c342804d0a42 0x2202026c5210f8a 0x229a12dc0470a42 0x188433a82ef0a6e)))) (q (q (q (w 0x220c04083530cde 0x1f6c2e383890706 0x1884064857c885f 0x12d4472825911ea) (w 0x10bc1a389110eea 0x5bc1ce831f073e 0x171c46e85e70066 0xd1c46240c98fb6)) (q (w 0xc7434280c907be 0x11c026825b073a 0x137c08180170cee 0x11e1b68834802f) (w 0x19d2026c47f12a9 0x5c33b8685083a 0xfdc05e8308802f 0x7ac23b40c98666))) (q (q (w 0x121c15a852e8207 0xe7e195892e84b7 0x114a217c3b907d1 0x6ac247c9450272) (w 0xf141f844b1802e 0x240c33944df8652 0x148e09c844a8a43 0x5a2bec017128a)) (q (w 0x2054459448f891e 0x127c3b882ce8b47 0x168c1ef84d306ba 0x19b420783b90d02) (w 0xd1c19686730b76 0xe1c1c483530652 0x5c1d389450272 0x1eba196c6850a6e)))))) (q (q (q (q (q (w 0x14842d1c3290152 0x18842f3832d00e2 0x5140cd81a70cde 0x123c0b781ad0282) (w 0x105c21583a70cea 0x5c4a281390afa 0x4f433a41418962 0xdb43c7867b0a2a)) (q (w 0x4e422581410862 0xc3209ec017128a 0x19ec28a84dd12a2 0x5c4a281390f1e) (w 0x19f44a9895e828b 0x134c2c5847b028a 0x1e3c33d8515027a 0xdb4469831d0cea))) (q (q (w 0x4e422581410862 0x20da09ec017128a 0x222c3db8683128e 0x22341c188d309ba) (w 0x112c218836d063a 0xac428b89450272 0x1a1433a848f0a66 0x5c09e86730c0a)) (q (w 0x24cc40641458282 0x2234158866f028a 0xc741b6813d0ce6 0x19d4247844b0862) (w 0x181400b89450272 0x4f634284dd0282 0x112a0a2c4dd1249 0x5044a281390862)))) (q (q (q (w 0x4f434080b5063a 0xca41f84017802e 0x4f62c88268816b 0x14ba0a0c3db0645) (w 0xee445142698616 0xc3626a80168563 0x179c0b788930ce9 0x18140d086210366)) (q (w 0x19fc1d08453035a 0x1a142b5866f0ace 0x5e1868677002e 0x6fa186c45b0599) (w 0xfda196c027017a 0x4bc32243a7866a 0x123e27a869a825f 0x12aa258c2a70d39))) (q (q (w 0x4c409744d588b6 0x13ec27e848e825f 0x14861218302891f 0x22bec5350fa9) (w 0xc8a2c8c1250252 0x112c215c42b0852 0x107e20f88948b67 0x1ce22e3c51511b5)) (q (w 0x2c322461f86ae 0x8cc26c466d801a 0x19b6003866c8cdf 0x1a1a33ac2f90c45) (w 0x21c1c5467b90fa 0x19fe0ed84748cfb 0x1142341c36b06bd 0xba433644518746))))) (q (q (q (q (w 0x2cc0aa473985d6 0x7bc0f140b382a2 0x245c22d88848e93 0x9b428184f28e97) (w 0x10be28b842e8ecf 0x5340a7822700d9 0xaa4157866c844f 0x48421d815e8eeb)) (q (w 0x1ede19583228f5f 0x8ea0c5c18b0c01 0x1fc1c447bb847a 0x24c429447bf866a) (w 0x1f164a488368f87 0x14a23eac37506c1 0xcb41fb47db9176 0x1fbc23c47f587e2))) (q (q (w 0x155414e83008fdf 0xa7414847f985ae 0x204605d81c2901b 0x20a627c891909e1) (w 0x2032341c6830711 0x90c43d480d8abe 0x21460eb8294906f 0x1db243ac1d31275)) (q (w 0x7bc0f0476d85f2 0xfda440c47308f2 0x6143fc48838666 0x21760c4885c8ff3) (w 0x204a442c0c70229 0xd2c2974813831e 0x222e22a8806910f 0x223e255895b0945)))) (q (q (q (w 0x11e2449c90f0645 0xbcc41748958666 0x228e1998880913b 0x229e41787b30601) (w 0x19da456c7e90a59 0xc8a33bc76d114a 0xd1c1fb476d9036 0x8c0128478914b)) (q (w 0xf7c1a383888047 0x11fc23a43df873a 0x22ce21481389163 0x22f622788bb88a6) (w 0xe8c22948c18cee 0x213417c87869187 0x233e14e87cc909b 0x12aa46cc48909a5))) (q (q (w 0x226a46dc4a506de 0x6042e648dd8ace 0x129246fc6bd0c4e 0xbd40ee48e1896a) (w 0x19743bc8207094a 0x30c42f852d04f2 0x1c8a0eec4f309e2 0x29c2d148e58aea)) (q (w 0xbbc45282b70212 0xd2c1a782f705ea 0x8940ee831f0cca 0x1de410384a50456) (w 0x217c29682790cba 0x13cc27880c30a52 0x168e29c889e83bb 0x3400580070c91))))))) (q (q (q (q (q (q (w 0x239e1ea83c8914b 0x34003800b0b25 0xb84211857c91d7 0x23b621185468afb) (w 0x11d247ac45b08f1 0xf541e348ff88b6 0xbe01781129207 0xc8a484c3ad09b5)) (q (w 0x13f42ed490f8782 0x140409c49138bbe 0xe4e1c988b6923f 0x10c245bc4fb11ed) (w 0xc8a47bc31d063e 0x23aa1d4c3a9075e 0x2382494c24b0492 0x147c311492b8406))) (q (q (w 0x18f429b862c925f 0x24e642d844a9263 0xfc249dc0330225 0x15141fc493f88da) (w 0x250e28c862287f3 0xc8a4a2c3b909cd 0x107431643b18762 0xa9c2b28526928f)) (q (w 0x9cc004888e9293 0x2184475894b83b6 0x116c27884f90a06 0x140c0f688ea929b) (w 0x116c3ea494f88b6 0xd743a5835d122e 0x13cc16380c30b26 0x1f5619b845b129e)))) (q (q (q (w 0x245c2c983570b2d 0xcdc3ea82210412 0xf0c2c945978656 0x12ac46d835d0646) (w 0xcac19b845b0b2e 0x121e24384748b2f 0x245c25b894d11d6 0x140c19188db06ae)) (q (w 0x116c2cb84f10a02 0x180225bc32b066e 0x18b40a9853711da 0xd842c945978182) (w 0x142c143859686c3 0xd8405b866509f6 0xdec1ba863d0b32 0x245c2b684ad06f2))) (q (q (w 0xc841b283570c6e 0xf9a1b0c63b08b6 0x1d2c407862f07fe 0xf0c3c3859306ba) (w 0x116c42d862b076a 0x120c4a5847486f7 0x1d2c110886111d6 0xf9e22d89170956)) (q (w 0x87c0a988c70c01 0x14dc1308211043a 0x120c26b421d8c4a 0x874495892911d6) (w 0x20c4252421d893e 0x203c317841d043a 0x8761ae85370aca 0x8ac11481530c01))))) (q (q (q (q (w 0x14dc25684bd10a6 0x1244457421f8c7a 0x2522114c1cf0406 0x178c31786270816) (w 0x7ec08b893905e2 0x8440ed847503f2 0x87c3d2822911d6 0x204405f8625043a)) (q (w 0xdfc1ae85930ee2 0x18b431e856507ce 0x13c427d850507ba 0xc8c42d886906f6) (w 0x12dc31d879f06c2 0x116c19983370656 0x30c139421d864a 0x8a62258676843f))) (q (q (w 0x8ae25984810645 0x8ac248831d0e95 0xc1068880866f 0x164a1b0c21d08b6) (w 0x13cc10880c303be 0xdee281876709e2 0x9b42c981df0421 0xf9e27884f30186)) (q (w 0xdec1f38505066d 0x7bc110849f11d6 0x8743a0845b08f2 0x1cf4313433786c2) (w 0x1d0423d821105de 0x18ec31e856509f6 0xdec1f387a10c46 0x87423c836103a6)))) (q (q (q (w 0x1e0c0a7448188b6 0x48c20b841d0c02 0x178c29c8415081e 0x18b431587870fee) (w 0x82c2c983c50182 0x188c3d0848103be 0x166431e83b50aca 0x13ec28282870512)) (q (w 0x74c1bd83e70c76 0xd8410e845b08f2 0x82e19b891706a6 0xf1c19bc0051101) (w 0x82c475820307ae 0x87423c874103de 0x87c27987f508b6 0x82c475820706c2))) (q (q (w 0x1d0422d847903de 0xcdc139421f843a 0xcdc10f84f8866f 0x82c4758203040e) (w 0x1d0422d847903de 0xbd41394207843a 0x142c279862103a6 0x11e40f78491063e)) (q (w 0x12f40e9821d0e82 0x116c10384a511b6 0xc8c28081dc8417 0x236c10e8741090a) (w 0x82e105845b040e 0x178c15080db0fdd 0x2204013801d022e 0x76315862308f2)))))) (q (q (q (q (q (w 0x164c027805902a5 0x214c300801d03be 0x1e8431283bf0c5a 0x9ec13c827d09e2) (w 0x14142b2893104da 0x18ec475885b10d2 0x82c23f88e10456 0x1d0423c81ef0c7a)) (q (w 0x129425684ab043a 0x21a200ec45b040e 0x238411588eb04de 0x8743a0847903de) (w 0x7422d8207094a 0xc7c280830c822f 0x166424283228417 0x1d0406184f10416))) (q (q (w 0x116c10388db043a 0x12f200ec117003a 0xc8c242850b03a6 0x45c00e84f310d2) (w 0x1d0410384a511b6 0x4ea00ec45b043a 0x20c1c3411780b2 0x14e431e42078746)) (q (w 0x12bc456420b8c4a 0x1af210fc567043b 0x114a115c8550f16 0xd2c248426d8342) (w 0x13c405d891884f3 0x9ee43483bf07ea 0xf7a13ec01d0c71 0x163c2d34337863a)))) (q (q (q (w 0x170c0ca862e86c3 0x95c336437b8ede 0x10ec34743df84a6 0x1206066811a87cf) (w 0x188c0c0844f0d21 0xbc433544b785e6 0xa040b4814a89af 0x5a606684810226)) (q (w 0x163e07380eb0c89 0x25022cbc3e11099 0x30447345a787b6 0x71e04181c68c43) (w 0x21ea1bdc37b11bd 0x3432e473d8ad6 0xe761ce88d88cbb 0x10ba270c56509c1))) (q (q (w 0x10ec39547678872 0x1dbe29b88c68e57 0x255a3b1c43b0ec5 0x10f447c47838a2e) (w 0x1e2e2b488aa887b 0x214a24bc439092d 0x14ec3eb479f8a72 0x76618a81d88a77)) (q (w 0x5a23d0c575106d 0x159c2a34169832e 0x1f562b5854a832f 0x10523ebc56710f5) (w 0x10cc22247ef8872 0x15f62ba857c8fef 0x111a418c4bf10fd 0x15942b148378ade))))) (q (q (q (q (w 0x1fc62b887f090a7 0x1f6a42ac4330885 0x1407c47db8a32 0x14dc39540f781ee) (w 0x1cae21c878281f3 0x107a29dc56d0a75 0x15dc43d441f8866 0x20c629a88308f07)) (q (w 0x1fb2158c4390561 0x5dc30e44398aee 0x142c27947ed8dfe 0xb843ea486190d2) (w 0x21fe26088a090f7 0xae01584710e91 0x11c61c383530fdd 0x11d623a891b0921))) (q (q (w 0x164a3f7c3b90fdd 0x12f2450c08b010e 0x16da455c4a511b6 0x16de003800b001a) (w 0xe2456c0b901e9 0x20c0504039869e 0x231e21184e08143 0x125e0908423092d)) (q (w 0x1c005800d0389 0x238600681be91bf 0x239e39184fd0e3d 0x23ae30d84230ddd) (w 0x1092476c3db0f89 0x1d9a212c48d0696 0x89425248f9880a 0x22dc2a549199156)))) (q (q (q (w 0x130431948b78822 0x18e400e86349253 0x205e40b83889283 0x2072290c2e10a41) (w 0x59c0b2838706da 0x213c33b84530cee 0x59e2f8843b0bc6 0x14862aa81890a41)) (q (w 0x178c29082f30bd9 0x17c42ff85e10876 0xe8c2fc84290b7e 0x19dc0b383a10272) (w 0x2c00385b882cf 0x1c0e04521801a 0x47c307484f801a 0x252e2a182c29293))) (q (q (w 0x25223e7c53f0f9d 0x20d44644949825a 0x253628e8710906b 0x17be07280d70bdd) (w 0x253e13385190521 0x1802147c519051d 0x18224a8c123025a 0x36435249538242)) (q (w 0x1a324abc5eb0c4a 0x3662f785e901b2 0x256e0bc817d0ba5 0x2c00680070b59) (w 0x257e1d284da92bb 0xfd24b0c0e50525 0x5ec18049639022 0x3bc0e04965853a)))))))) (q (q (q (q (q (q (q (w 0xab407a496781d2 0x10b24b4c0090006 0x10b60a7814b00d2 0x14ba41cc3b91071) (w 0x147c36e496b88fe 0x24139496d8a32 0x17d40bd863292df 0x25ce0ce845292e3)) (q (w 0x5bc0d6873d0d71 0xd1c26d8453047a 0xc3c2984975908a 0x15ac27d86df0d72) (w 0xb742a6854f0aca 0x12b429c89750c1a 0x114c49184171222 0x2114191834709b6))) (q (q (w 0x1c43b1430f875a 0x1b743e087b4875b 0x1b7e0ef882a8a9f 0x1b5a3dac0610295) (w 0x1f0628e896d08b6 0x2182415c4bf11b9 0x4a42bc497583a6 0x25de11e873c8253)) (q (w 0x14e4161812d0da1 0x130446e497985b2 0x14ae23f852a92f7 0x76e22d81db090d) (w 0x121e16c856b0601 0x7f431589790d71 0x1fae3f5845292f3 0x226a4bcc9790d49)))) (q (q (q (w 0xe2244dc7870ad6 0x19be337858b1222 0xe84446831f061d 0x12b43f484f2861f) (w 0x15ac29c87a508b6 0x1274187491185b2 0x1b4c1d086790cde 0x15ac16c862b0ea6)) (q (w 0x19ba187c91109e6 0x15ac29c83a10ffa 0x18ac3a986d305b2 0xc3c27d856b05b2) (w 0x25d4455430f9222 0x1b5c3c3897a8cdf 0xc3c36d866f08b6 0x1faa187c6b90f2a))) (q (q (w 0x15ac3be86d30742 0x1b5c26086db05b2 0x12cc1ab84a88cdf 0x14bc280892c8ea7) (w 0x19bc14b87530a5a 0x19be36b84c10db6 0x226a3f5c7870ac5 0x19be36c862b0cde)) (q (w 0x116c25687e903b9 0x14e4187866f0f4a 0x1b6435c82d90ad6 0x129427d87fc861f) (w 0xc3c3b487c103ba 0xb642b585390d1a 0x1b42187c6d90d72 0x129616c85391112))))) (q (q (q (q (w 0x1a3435c86dd04ce 0x202c0ad82c08cdf 0x15ac29c854f02b7 0x1b74133896d05b2) (w 0xc3c337862a8a9f 0x1b4c46185ce861f 0x173e0b7818302fe 0x1b4e35c866f890e)) (q (w 0x136c25c824b0c9d 0x14042d08399086a 0x1e5429587ab0a06 0x1b6c36b86d3052e) (w 0x14ae24984bf0986 0x114c22784290751 0x1b5c28e87ea8c9f 0x1ae42b585390d1a))) (q (q (w 0x114a295c62b0a56 0x5fc3d046d382de 0x19be337862a8db3 0x14e44b5821d0db5) (w 0x87614b82d90ad6 0x87e297821f0f55 0x14ac337821d0f29 0xeea10ec30f0d72)) (q (w 0x139c2c284ff0b52 0x7fc092812d09c6 0xb6429c85a30582 0x115c2a7829b0532) (w 0x193436a86d70986 0x99c4b6862b0d72 0x14ba1ddc68d0dba 0x121c14b87950f56)))) (q (q (q (w 0x11a435c84bf0b9e 0x158c133815a89c7 0x1ae416c856b0a72 0x1a3436e896d0c56) (w 0xa5c10f879482b7 0xeec23484e302b6 0x14e44bc830f043a 0x18ac35286b905b2)) (q (w 0x8761d0897282b7 0x87e27c8869078d 0x56a187c29f090d 0x6b4227415b85f2) (w 0xe4e2b383928777 0x1ae20adc2f102b5 0x1a940ad8261094a 0x3842bc415b8c56))) (q (q (w 0x56e17c815a894b 0x56a21bc4370e61 0x15c43ff415b85e2 0x13fe2bb830289c7) (w 0x14c2295c5750609 0xb02298c2b50916 0x1224484454f8a7e 0x56e0ad86e08aeb)) (q (w 0x15e616c856b124d 0xc8a2c2c357070d 0x56c33945a386f2 0x4a6092812882b7) (w 0x12922d4c1ad08a5 0x36431540dd81ba 0x19361d084da894b 0x22da337c1b3089d)))))) (q (q (q (q (q (w 0x1e4429c841d025a 0x12a236dc539025a 0x24b2398c21b044a 0x12e626c84db0972) (w 0x12e41d8c3ab0761 0x1e5606a887c8f23 0x114a3d0c0670145 0x249c29747ab8362)) (q (w 0xe8c0d584528f83 0x1fae0d8844e8fd3 0x1ff630c84fd0c39 0x1c5e3b087170e19) (w 0x1ba23b0c29f0601 0x1bb229ac5350a6e 0xb9c33647ff8a66 0x74494488985ca))) (q (q (w 0x1ffa00ec7b10c6e 0xc9c34f47ff8a6e 0x22de27d87d49137 0x13b627684ef03b9) (w 0x1baa277c51f11d1 0x14f439348e9897e 0x1a523ffc7ff0de2 0x136a28dc51f0a36)) (q (w 0x24461d2848b04b2 0x12c63f984b10bd1 0x1fce3f988190bd9 0xf8406c80db0bc5) (w 0x2066005884e87c3 0x1042427c2ad0a59 0xf8e221815d07c6 0x249e2ee829f0b91)))) (q (q (q (w 0x17423fbc41d0fed 0x18f2494c5df083a 0xb843914947928e 0x1d8431d49758c2e) (w 0xa5c29747618c46 0x4b42a283e292f3 0x1aec3cd862687c7 0x25f608f832692f7)) (q (w 0xc9a4bfc5390de1 0x39434749818306 0x49c2ca46d18da2 0x152c1b482189307) (w 0x9543d042198a8e 0x261603887ae8f43 0x106c22283630825 0xc002813a930f))) (q (q (w 0x1e861d287a09313 0x5324c5c12d0d0d 0x334088498d80d2 0x25fe2a2897e931f) (w 0x27a4c8c48309b5 0x12bc0cb499380c2 0xab4281852c932b 0x1bc42a0871c932f)) (q (w 0xa7c2db45358a6a 0x33c08d45418cda 0x1b5c28e868c8b6f 0x99c4a2451b8a36) (w 0x1b5e09885b88d1b 0x13c427980c30ef1 0x26660bb860a8ef3 0x20624cdc53f0d41))))) (q (q (q (q (w 0x14642d7421b8436 0x19b4003800b001a 0x267e4a18638933b 0x268628c85150d29) (w 0x25364d0894d0d35 0x268e32e800d043d 0x26960bb81810b81 0x87a23ac1e108e9)) (q (w 0x25c1be421f8cba 0x1fb431e409b8136 0x1adc3b1863c86fb 0x26940c585c28fdb) (w 0x1e264bf87888317 0x25fe29f85390e4d 0x25fc35b85330d65 0x269e0b98610934b))) (q (q (w 0x17b24d4c3270c5d 0x178a4d5c18302fa 0x17aa4d6c1830326 0x17d24d7c5f10a8a) (w 0x87a4d8c5e90a3a 0x194a10fc00d11be 0x26ce006800b000e 0x26d60be81770bc1)) (q (w 0x26d42f181870c01 0x6040c885e2830f 0x170c0be85be8323 0x94c18841918322) (w 0x21f437841a98352 0xdb402e49b58d6e 0x1fb63f686f0936f 0x1bc20d4c2eb0351)))) (q (q (q (w 0x1c424dcc6b7025a 0x1c924ddc50d0a1e 0xd740b549bd8a2a 0xccc48282cc82d7) (w 0x26ec4de8712920b 0xc241eb890a9377 0x83c25549bd8666 0x2c00388e0937f)) (q (w 0x21dc43e860e91c3 0x17ac20086a49383 0xe60fd80388803 0x2582450c08d1141) (w 0x10cc1c949618a3e 0x1f7629c87dc8727 0x20e218dc4650635 0x68c46144658a7a))) (q (q (w 0x15d618f85749073 0x149a346c53d0d19 0x10cc21749c38ade 0x10ce21986da885f) (w 0x1a32232c51f08c9 0x9543c8468d8a3e 0x10ce2b4843284ab 0x17aa36dc2211031)) (q (w 0x17423c8c5fb0a7e 0x1aa240cc5cb0a8a 0x231a4e2c6e310fa 0x5c430e48c785ba) (w 0xffc35449c78c7a 0x130c38846a58d4a 0x130c38a49c98e32 0x269c31749cb8e3a))))))) (q (q (q (q (q (q (w 0x1b820c5c18b0ba6 0x1ab22e9c6ff07fe 0x1ba24d3c6af0986 0x18424e6c6e70986) (w 0xe4c2e549cf82e2 0x12a411883868727 0x2746130876e8463 0x274e2fd81710c31)) (q (w 0x1ab2423c8470751 0x1bd24eac6b10982 0x1ad24ebc6f90982 0x1a9435a49d98a7e) (w 0x25444a4862c8d4b 0x21fe192887e93b7 0x277639084c10e25 0x189a4efc1c11155))) (q (q (w 0x13d24d6c9ab135a 0x68c3da49e187b6 0x278e03c84a68f6b 0x52a4ccc9990c4d) (w 0x132c18249e58346 0x151435d44cb888e 0x132c2b149e78d42 0x6340c186008997)) (q (w 0x60c31949999332 0x60c2c949e98d7e 0x60c4f349eb8c96 0x27be019809e93db) (w 0x139a2c0c2d50b01 0x1b020ddc1bb037a 0xc4a0dec6bf0986 0x70c430431380b6)))) (q (q (q (w 0x162a273c1c5039a 0x23141c1831d06de 0x27ce16c87d493e3 0x18d24fac41d09fa) (w 0x82a4fbc6330986 0xcc19d49ed93da 0x1b9c21d86328677 0x1bc421d863c93f3)) (q (w 0x164c21d865293f7 0x1bac21d863693fb 0x280602a838893ff 0x280e2f8843b0bc5) (w 0x19dc1df83ef1065 0x4e41f78a011067 0x4e2502c677077e 0x243c1fa4a0785be))) (q (q (w 0x10ec31a490f9036 0xf640894a098dd2 0x1bb421d86389417 0xfc450289fc941b) (w 0x162c1bc874293fb 0x129a3a1c9f10652 0x71444a44a7810a 0x27c619980c90fea)) (q (w 0x1902502c38900aa 0x23c409c4641876a 0x28460d9882e941f 0x20ba509c0d7129d) (w 0xf9c3114a158e76 0xd7405489f087cf 0x10ec3124a178f1e 0x19041844a198d4e))))) (q (q (q (q (w 0x1e1c2ad855f120a 0x28445014641941a 0xf9c33b82a1053e 0x113c501c5250543) (w 0x27e423e855f0aaa 0x28344fd84fd0c82 0x8a41d089ff0f72 0x10ec2e146418cee)) (q (w 0x42407a443b8ba2 0x22541fb852d004e 0x1e1c19989bd0192 0x22fc17a8a189423) (w 0x115c27d87e504ce 0x118450889f9107e 0x24f41f38a0d1412 0xc143dd881487cf))) (q (q (w 0x207c250830b105e 0x42423780f50042 0xfdc2968529052e 0xccc4de80c91422) (w 0x3260b787870aaa 0xf5c1f8837f1085 0xf9c064845f107e 0x113c40783a30272)) (q (w 0x19dc320844b127a 0xf8425240c98f0e 0x1cdc1ac89f087c3 0xa8422743e78f1e) (w 0xefc18488e30f72 0xe841cd87870272 0x32633b80c90452 0x19dc11483a30875)))) (q (q (q (w 0xbc40b78a148877 0x10ec33b8555089e 0xe844ff80c9117e 0x218a064c6770452) (w 0x7dc15b422988be 0x14bc2948285021e 0xcac242826906a2 0xdb439b410f88a6)) (q (w 0x19dc1d087430f1e 0x27fa0fbc7870192 0x105c50481f70a76 0x3244fd8a0d0f72) (w 0xde43c7858a8877 0x285c26744a586da 0x105c2ad85550742 0x3244fd84fd0f0e))) (q (q (w 0x114a267c7b90cee 0x19dc2af85551406 0x13f450b89f908fa 0x133c4ff87b913f6) (w 0x28343c382ab0876 0xc241bf82288a77 0x14ec09c83d507e2 0x19dc155843b099e)) (q (w 0x10ee50687870192 0x133e2af85550a49 0x21c45f453b88fa 0xf1402381c3070e) (w 0x133c27d84f109e6 0x11f422e80c90542 0x10ec05483e713f2 0x1ee40fb89ff0f0e)))))) (q (q (q (q (q (w 0x1e1c3d4867708a6 0xefc18486668387 0x32433b81c30272 0x218a0e1c7870876) (w 0x7de42d8599008e 0xbd417888a71431 0xa842d9847d917e 0x19dc3dc855502de)) (q (w 0x27f2150c67708a6 0xca426f881b0152 0xa863c3843b0542 0x116c1f8887f13f1) (w 0x27fc0fb83bf08aa 0xa841d0839b0272 0x19dc3dc843b0386 0x242a0e1c7870192))) (q (q (w 0xa5c29683db08d6 0x283422b855f0ac2 0x1e1c0e187c308f6 0x5bc2aa847d0192) (w 0x28244fc85b308a6 0x1e1c33b80a907ce 0xa86476883e83ef 0xe1c26c8233117d)) (q (w 0x8ce064836d06f2 0x20fa21dc85b0191 0xc8c11989ff1082 0xf9c22e81f70876) (w 0x105c2ad85550152 0x3244fd87870386 0x8c426c41f79412 0x21d2119c36d06f2)))) (q (q (q (w 0x6d415b808304a2 0x3d401c80090616 0xf6c1fa852d0212 0x22fc119832307aa) (w 0x32422987c30916 0x70c0fb80a90b66 0x13d201cc7870cee 0xf9e1fa852d0e9e)) (q (w 0xbd419183bf07b6 0x32401c88bf0466 0xe63c381c303ee 0xe1c2548237117d) (w 0xf6c191836d06f2 0x7dc50b8039107e 0xe60e187870192 0x3d20fbc1a711ed))) (q (q (w 0x137c40d81f70152 0x32422980390556 0x20fa01cc7870cee 0x7de1ea83db0612) (w 0xe84119c39b0272 0x3243c381c30072 0x32617980398cee 0x70e01c826d0ced)) (q (w 0x9b60c2818f0b81 0x5bc0ce84b10f99 0xe221dc0390cee 0x11f6486846b85f2) (w 0x239c38c857d0dd9 0x184a267c7fd09fa 0x1f5417089750a76 0x18fa267c55b099e))))) (q (q (q (q (w 0x108c267453b81e2 0x133e30b87230dd6 0x114c2afc16507e9 0x17022b0c6770072) (w 0x156c48985df10f6 0xc8c1ea85608afb 0x129633b844b094a 0x70c417855508f9)) (q (w 0xe4229819f02de 0x20bc25884a50cee 0xe4229819d0386 0x3c4487447d8cee) (w 0x72c4ef44a58072 0x183421d86e08ac3 0x20bc0cd847d0b2e 0x19dc01c84530386))) (q (q (w 0x10ee17b815a8387 0x56c23ec2f70071 0xe419488168b33 0xe421d81c30cee) (w 0x1fe435841c38b2e 0x15f62be85dc8877 0xd22b0c1c50ac1 0xd626d835103e6)) (q (w 0x14a20f9c4b10609 0xcd42c64351916e 0x1f322c6c039066b 0xe40d0882f02de) (w 0x66c30286850cee 0x1982302c6770072 0x14b434f860709f6 0x11ac3028297053a)))) (q (q (q (w 0x20bc0cd855b0aaa 0x6740d08167082e 0x112c33b81c30072 0x70e33b84530cee) (w 0x19dc2adc19d089d 0x11c41946058072 0xccc18489f110b2 0x1634224839b0072)) (q (w 0x1a62306c1c30cee 0x13dc1308813101a 0x281c1ea83db01aa 0x70c33b83a10272) (w 0x3f4258860d08ba 0x9b446785c08c1b 0xe8c2e485df0856 0x18340e186770736))) (w 0x306c039113a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,1425502),(13,807172572689305748580954947656),(14,1094506661450473502),(17,127008760782983),(21,15637995687),(23,7416311777694326096007),(26,596757224307841808043638653062),(28,1294431),(35,121510196502728),(38,1121528813870399703),(43,770182610516664370),(68,864778549428609088),(77,71334740848004539675189385),(80,7674638264414590042248),(84,14430109831),(89,8117414157133615882380),(90,14430126281),(100,1581151),(101,64383048328715367900954771),(108,117657944973335),(110,117570471175457090184601610),(123,117658348617879),(124,562999986703556637),(129,1044962120431968425),(135,1121523315909460169),(139,914332989542064274),(148,117570471193471488694116358),(151,716158662817660982),(155,102265185861787),(156,15101231313),(158,14352080331592878678034),(160,134705007132872),(162,136905372541043),(172,74962293200719307437859016),(173,14362820694),(179,121506236194840),(180,6678437513345541177480),(181,129205905006731),(195,711654513232846881),(197,1008893188419747873),(200,711652313672720417),(203,4612235521361185701980),(212,869295894763380881),(221,549504033443430435),(222,1053968769527701568),(223,91819019944070),(224,94018043199622),(225,1704031),(226,124804368777350),(227,9799082127),(228,92918531571846),(229,95117554827398),(230,99515601338502),(234,194620672491619),(236,32040223946946570214768650),(237,9187573052624927580329),(238,1121530463943221474),(240,95668787273862),(241,126455112851590),(242,126455515504774),(246,136904701657257),(249,9150269678076404564000),(251,9187559534128390643912),(256,1342130966025822218),(259,123708615549073),(261,102265185591326),(264,837765199746654346),(265,1053944578930204810),(268,1427417854162500322854617336213607913999630402),(269,98967926169768),(270,132506251944089),(271,1094492369276207272),(275,544755278406032920444406988938),(276,8929305124794045014218),(277,15033958529),(280,8707921663066107158703),(281,9187559536327816569041),(298,1121528812594897041),(301,136904701190297),(303,8855301946026721869968),(306,129206374768782),(308,136904768495777),(310,702640711069343769),(313,102266662445202),(314,133052988022930),(316,1117024664621293736),(317,1094498968695120058),(318,1058472916629209118),(327,517946396499173414),(336,9187568551774012547272),(341,16242106569),(344,517964540790104138),(355,136905574195431),(356,15101173963),(358,9150666051479267770566),(367,133605092925590),(383,562985691509096496),(388,15503909074),(390,74962367014719950362837190),(391,4612230989720387510304),(393,13960044683),(396,544971292731129894),(397,277331515939597768003812868140),(403,391843406298734618),(406,116009685147786),(407,1085496168627699915),(410,14429708423),(411,132506856267918),(413,69521130730605173451858054),(420,109413823348873),(424,75264192123277897162563644),(426,1486246156249423882),(432,2711851),(434,132506923581645),(440,62871706699349633019265160),(445,1008911880251637793),(446,1008893188419584033),(457,460557220555862567430465732640),(460,16174973137),(462,136905372827849),(463,136904701657289),(467,14429634695),(468,123709286916241),(470,644064778452729887),(472,132505379938449),(477,123709823656093),(478,12470512453668838203410),(495,869293696008462390),(496,963857191876878359),(497,2596388618048186549767325564010527),(499,9187577560621528006842),(508,3468402267056396263453),(512,7896044216647773003834),(527,436899197540114461),(530,1080992019110248616),(533,123709890822301),(534,554661217604986372478236524689),(535,4243188036150737166358),(537,73446855664506345412321311),(538,1121528814205984976),(539,3579078210303484485654),(540,41377110001486067257503549450413891616),(541,594267438040093162421562351641),(542,391843406298734606),(552,123709823385745),(556,436879402505281550),(558,15705358563),(559,16242229475),(560,16242262243),(562,4280162589091381600311),(565,1433695),(568,62869382044766838754787354),(570,74962256293718159831400582),(574,1531999),(576,6789217058629136621704),(579,562985691509096480),(583,7748434220419281494070),(587,4612203982418153299997),(594,118211191398495),(595,129206576210059),(600,136349642924089),(603,8117436675124839587857),(604,9187564032779745624237),(605,103916332540050),(610,1765472634030342246),(613,21270122678718304475098229727021170720),(615,40214015230224038932356868875443773496),(618,1094503917571096746),(619,1581110),(623,133605092827283),(624,563016481593065532),(625,544971292731113504),(627,1117026308049682566),(629,4722659247085215547417),(630,1121529913650340019),(631,391843957598208031),(639,436884902009765920),(653,15436791927),(656,1053941280395296874),(657,15101296852),(661,508942495779258400),(664,1121530463808463001),(666,1917051),(669,133605092483219),(672,9150395803062139101241),(679,517946946456272922),(685,123709823377561),(687,118211594166431),(688,1080993112984207494),(697,4169401061505165950993),(698,1121528813467541680),(700,833234654902837280),(701,1085495067505270953),(702,614091405253668022991733661712),(703,14315123789751604543522),(704,1012665177679282912195445588002),(705,262473513392650549699564290058),(706,129206576586894),(707,3187015),(708,3219811),(709,9150670557827942711496),(710,14429511775),(711,716156463526002742),(712,123615100291544634567647238),(713,711649014735487006),(714,2028448957264014187361744988487686),(715,778327),(716,14362075222),(717,15052993570294320398402),(718,1121529913046376658),(719,252561531298705554139634548742),(720,1121528814071611596),(721,130306960687304),(722,132505581207753),(723,134706416558269),(724,123709018349725),(726,1035908187906162790),(727,1089951383434608754),(728,1080944184179867760),(729,123709018407069),(730,702641815480746012),(731,7859141725703172726920),(732,1053922586415644778),(733,414381198463688735),(734,563003285842886688),(738,396364600662482975),(739,4722884457306845331515),(743,963817603619627039),(745,1008923972597653593),(754,684627416971264024),(759,963853886832238615),(769,4243165518152532975642),(770,14765203551),(774,74962366987690654942617625),(783,129206375014545),(784,133055739748507),(799,133605092409491),(802,80273610948662),(804,837749804301860922),(805,864771402066083904),(806,132506722246832),(807,123705796829329),(809,80273610948698),(811,1008886590141939808),(813,1085489020191482032),(814,98968060395688),(818,1099011914909532372),(820,98967590600828),(822,98967590600758),(823,123709823656089),(826,11744493598),(827,1835103),(828,1058472370632261837),(829,6862598652675005603862),(830,111063963394187),(831,1044962122311000233),(833,1053953926523633802),(838,4243192539750297198647),(850,9150593984536695742522),(872,117653784223767),(873,15101198369),(875,70728027219221609805037674),(876,4612194960923368349713),(877,130304208887976),(879,127008761045127),(907,131957100691567),(917,517963990832963654),(918,62870046267194771252543623),(919,131956831797359),(920,129206173704365),(921,74960263716537147117281302),(922,6420237140058287759494),(924,869298643206905910),(925,4722875425365424341009),(926,562985691509030944),(927,8264979067335235330075),(928,1094503917638443206),(930,1035930175721955355),(931,4722915986902954598494),(932,128108541042822),(933,8966198612941531087050),(934,4722911482203211235383),(935,102266997989527),(936,14228791441),(937,132506923409578),(938,29319808824925078294028319),(939,8855139778499468304443),(940,110514207334542),(941,118210788794503),(942,15704998011),(943,136354878636151),(944,74959230563730791508213790),(945,409860003831472142),(946,3579078213603831308302),(947,517963990832963606),(948,16644751479),(949,16644882551),(950,118211728736406),(951,562999985160208413),(952,1094477525801844870),(953,118211527385238),(954,869296444452053046),(955,118211795427475),(956,1099011914909302969),(957,4722929468561154310176),(958,4612122903329330626591),(959,16175079584),(960,1581086),(961,4612122903329330561056),(962,132506252288160),(964,1523835),(965,4612122903329330626585),(966,80273610948732),(967,127008023118026),(968,1089973374606598168),(969,117660630048832),(970,680093575471693855),(971,1117015867252219958),(972,1117015865775882297),(973,3357699267022003896351),(974,14315123807345938333762),(975,4722929492202801815581),(976,8892109854235006476430),(977,136354475204704),(978,1094504467595583658),(979,136352327803005),(981,123709018022033),(982,7932928698149116207240),(983,409845160357371918),(984,1080992564033478686),(985,85766269542459),(986,56825306493165181198278795),(987,127007821758663),(990,1058470171004756141),(991,118211459817607),(992,9187523454194013405216),(993,136905439903965),(994,9187568551774012473544),(995,131957301846188),(996,1080987070167130256),(997,127007552815239),(998,562985691307573277),(999,517946946456313882),(1000,6494024117452704669832),(1001,7084382987553988771984),(1003,4612194960923368488992),(1004,7674750867052342616200),(1005,75264192109763250392547383),(1006,4722929492202868924445),(1007,4353949547791886106646),(1008,136355885326525),(1009,2028404384168011861222355525255174),(1011,114359343890567),(1012,15100780689),(1013,123709823328401),(1014,837756400431267854),(1015,4501523517975896342554),(1016,72846488431799445993488416),(1017,1116998270905163831),(1018,118210788909194),(1019,4722929486155488034848),(1020,3505174140419878133785),(1021,8154037410059590205548),(1023,1982587),(1024,4722659249284775673885),(1025,3505174140419945267229),(1026,7084261359569871495198),(1027,36876591447815424003498039),(1028,4353683833214512390169),(1029,4353949547791953354774),(1031,16175079644),(1032,98416425255046),(1034,1080959577744744497),(1036,102264246067216),(1037,14430052502),(1038,1013428127350218902),(1039,127008023068814),(1040,13959913611),(1041,118211728736455),(1042,7084252354570109820987),(1043,114362766712991),(1044,1094498968359354514),(1045,4612217505313006010427),(1046,12885426206),(1047,12885680192),(1048,563014832191529054),(1050,995413728840712327),(1051,4464548966684519170080),(1052,123705595469969),(1053,123709823377559),(1054,864792845294567576),(1055,1121530463741853896),(1058,132506252296390),(1059,8302003221998886633617),(1060,15101173920),(1061,427877702486589472),(1062,1753183),(1063,136905573703833),(1064,752166012648308758),(1065,4612235524110300332126),(1066,4722803382617142657056),(1067,563014831990120539),(1069,133605831188693),(1070,4722659249284238778385),(1071,16712106153),(1072,1117026313418735794),(1074,562985691509047322),(1075,4612109407376003186762),(1076,133605831123122),(1077,127007620407462),(1078,1099011915513651410),(1079,4612230989720387518496),(1080,9187564044875917402320),(1081,1121528813870252208),(1083,3468253615829677219862),(1084,4612122917623988445215),(1086,409860003831472150),(1088,1040455772025503878),(1089,15503909014),(1090,6789122481387425939603),(1091,136903225057464),(1092,851283145185796150),(1093,68611041800172174246895671),(1094,1035945575999684808),(1095,8670987639222433071242),(1096,75264634813603872468910150),(1097,1040449725651320982),(1098,127008761372838),(1099,38690238463189494440665179),(1100,436866758121570326),(1101,558494184697487386),(1102,10671087680),(1103,4612235493320014839850),(1104,96217066496030),(1105,1040455773166354566),(1106,837768498281513018),(1108,4722915982503632887863),(1109,1080993118353195178),(1110,711653963477475462),(1111,1044962122310992040),(1112,1121528813870399654),(1113,123709890896029),(1114,36875705900513246224801823),(1116,4612235490020875804698),(1117,123709890494621),(1118,15100805277),(1120,10738704479),(1121,15100805265),(1122,128656820764870),(1123,4612231017210325721117),(1124,14430126215),(1125,37783433278374451018612767),(1126,13960298631),(1128,111063963197575),(1129,15906644173),(1130,130307229122760),(1131,9187577497389541752864),(1132,1121528814205796553),(1133,129207784546474),(1134,4612217505313207337019),(1135,124806650757288),(1136,98967590600871),(1137,9187573055373639852232),(1138,131950053392449),(1140,131948845293658),(1141,1116978477884440669),(1143,1121529914053157077),(1144,133606166683861),(1145,36574175435380891769315345),(1146,1094503917571063974),(1147,14832705692),(1148,4464630029828476837910),(1149,4722897968105995878459),(1150,36876591452328370553708631),(1151,1094503917638443174),(1152,118211594150041),(1153,121510397894802),(1154,9150675063626660593879),(1155,53199119357155448965939336),(1156,1085495068646342832),(1157,133055337103558),(1160,136905372278929),(1162,9150679564477508780242),(1163,1094504467595583690),(1164,1080993118353236138),(1165,127008761258150),(1166,127008022642823),(1167,1121531013698953425),(1168,63475173277808086433841299),(1169,132506252443860),(1170,136905439977673),(1171,1116971876787626000),(1172,79171347521552),(1173,1085496717980590253),(1174,1121528814004502732),(1175,86869405261854),(1176,10604208158),(1177,1121529364297343197),(1178,8892389116998885998797),(1179,1121529362350801076),(1180,1094498969366208720),(1181,7416311777694326096017),(1183,1049465722005807314),(1184,1040418382992457758),(1185,86869405491230),(1186,36876591447815424607707186),(1187,86867928915998),(1188,85765866643483),(1189,481918149437243418),(1190,16242229367),(1191,517946396499173398),(1192,711654509138894875),(1193,6862891406993494630427),(1194,127558852821207),(1195,7896044219949998620695),(1196,129206845006024),(1197,1008885483583037465),(1198,1035926881885814886),(1199,132506721845393),(1200,391843957598109727),(1201,968389380619190406),(1202,4722659249834464370713),(1203,968367938397724810),(1204,9187311814154826997899),(1205,136905372786872),(1206,133055269232695),(1207,102266662445195),(1208,8486213926217247629345),(1209,123709018071193),(1211,797205857883873312),(1212,16712007737),(1213,58034268904477848517402656),(1214,3209999211442194341917),(1215,16241352763),(1216,3579060199205053390874),(1217,136128068440738034159215693611858126782470),(1218,644064776640782365),(1219,316949525873647335261576888346),(1220,102265185853575),(1221,837719562094108699),(1222,66498483964537087903039633),(1223,55617266144289887205113992),(1224,1085494517749383337),(1225,62870046285209169762017416),(1226,4612235521361185693788),(1227,136905506594969),(1228,864778000343506977),(1229,864793391291850816),(1230,1089970077414260855),(1231,133051511136286),(1232,15436013683),(1233,8966135550998452994216),(1234,16241868923),(1235,1053968769125048378),(1236,67705675501939922676482074),(1237,864774697848676383),(1238,864778000075071521),(1239,102264782938136),(1240,126454038716440),(1241,98967590600794),(1242,837737702559571990),(1243,66800715464475091397607563),(1244,102262903136283),(1245,136355684073591),(1246,134706416640215),(1247,1058470170803527819),(1248,5755807521800093687830),(1249,4464643554371925901368),(1250,8264979067331275907094),(1251,711654511353274393),(1252,1089999768120082543),(1253,128658296504431),(1254,128658296397914),(1255,8264843959342521901081),(1256,806213058883444765),(1257,8928926776787827171359),(1258,1080990366889271354),(1259,1080990369439408224),(1260,1116994970424639603),(1261,86871888060443),(1262,1117024664419237999),(1264,1094496219781808306),(1265,129206576095371),(1266,56825306493165181198278796),(1267,105565599522880),(1268,8486367051903113371681),(1269,58034269170230913495998497),(1270,7084387480704832512033),(1271,62871558931738411075223692),(1272,127008022544518),(1273,4612235521359776063547),(1274,309521886523473348041890078779),(1275,1053968767246000158),(1280,114362834010251),(1282,8523364150336531513478),(1283,1094498418939273366),(1285,7859263322892843270280),(1287,1094501718145294545),(1289,4243016880121228550169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc1d084cf0e41 0x1cec2be44cf8386 0x1554258826d099e 0x3f40e186770746) (w 0x1184482842b113a 0xe6c1d080390c1a 0x133e0e18677082e 0x59c48083d50271)) (q (w 0x70c33b8039099e 0x19dc50781c2899f 0x1a6421d86168afb 0xe40cd81c30742) (w 0x1fe42e5443b8cee 0x155418282430b82 0x66c0b781c30746 0x155621d86770072))) (q (q (w 0x155434e88f30b91 0x70c33b83a30876 0x200c2f0443b82de 0x12c423e843b0bd6) (w 0x66c0b784cf0c0a 0x19dc22786770072 0x166401c889d099e 0x10ac227443b8b2e)) (q (w 0x118417c88a2899f 0x15562c680390afa 0xe40fb883b07e9 0xe6c2aa883f07ae) (w 0x10ec33b81390742 0xd7c1c541f78386 0x7de0fb884c8877 0x212a2aac0db129d)))) (q (q (q (w 0x11ac40a88c104da 0xe8c1d0844902ce 0x20bc25881c30cee 0x59450340c98192) (w 0x113c0e180390cee 0x4e2064c0c90cee 0xe842be80c911c6 0x3260e186770736)) (q (w 0x326064859702b5 0x12ac25182090f8d 0xccc1bf845f111e 0xe4235816507ee) (w 0x19dc0e183a103ee 0x59e2cb815b0192 0x1584184835d0451 0x1294227858d07aa))) (q (q (w 0xe841ca81f70272 0x59c0fbc1c30cee 0x11f42cb815b0192 0x46414180d28193) (w 0x281c0fb40d38226 0x67417b815b01da 0x70c33b80390192 0x3262b180398b2e)) (q (w 0xfda0b3c7f30d11 0x2702012c0250042 0x5d42e041c38072 0xe445a41f782fe) (w 0x8a63c186268413 0x6442f9895b0c5d 0x1bdc0c186c08323 0x18b40c186ba84db))))) (q (q (q (q (w 0x9b613686348893 0x182c2f681710c4d 0x11ae0bd85e082e3 0x110a23ec03911b9) (w 0xa7c3bd44438072 0x21f2252c56b0d1e 0x140c163456381ae 0x16364bb84d88afb)) (q (w 0x196a224c4490dc5 0x122c4d9459786e6 0x170628e868e8b33 0x1816363850f0d7d) (w 0x1a5a306c0770b71 0x1b0a320c70d0a3a 0x1a6232dc5670ad6 0x1722330c70f0a3a))) (q (q (w 0x9439646678a3a 0x111601c84448cef 0x12a2235c17508d5 0x170437346858422) (w 0x104601c84108b83 0x18ba386c3310eb5 0x266435e861102ea 0x20a405d84f88c23)) (q (w 0xe40ae470f87ea 0x31c074811282bb 0x8262a282088e33 0x1b22396c7570d85) (w 0x15c63d387290ae2 0x11ac2f181850c01 0x5d4364417182e2 0xe43a3446b8c3a)))) (q (q (q (w 0x1bc42b586ba8e6f 0x1d0e1ea89e08e77 0x103a0afc03902bd 0x77c23c440f8072) (w 0x239436441df8672 0x67c22943398cb6 0x6242e1419f875e 0x60c31d465b8c02)) (q (w 0x60c31147478dfa 0x7dc32d47578d22 0x144c28c872483ef 0x1a6c286869c8cb7) (w 0x75c11d475b8cb6 0x584149823d00e2 0x5823bdc039060a 0xe422341618072))) (q (q (w 0x58e01c8162888f 0x1102209c0390825 0xe41f544418072 0xfb601c83ec87d7) (w 0x10521f4c03907d1 0xe443344158072 0x15ce01c85728f07 0x22a23c3c03910ed)) (q (w 0xe442947a78072 0x10e601c84388f53 0x5a2e3c0390b8d 0xe400d40178072) (w 0xfe601c83f88037 0x20da3dcc0391061 0xe447d47bb8072 0x1f5601c882a8f8f)))))) (q (q (q (q (q (w 0x261a1f1c03907c5 0xe426547e58072 0x132e08e84148073 0x1fce2a883530825) (w 0x4843f98985070d 0x1dfc0b781a10c72 0x10ac30c84170742 0x1c9c2b586c50dda)) (q (w 0x188a3fcc925101e 0x1ae206cc0d907c2 0x1a221f0c6e10ad6 0xfaa370c69f0ad6) (w 0x140c4d147fd81b6 0x7c410f46658cca 0x894294852f0a06 0x200e2ba88d90912))) (q (q (w 0x1cc625a873109b1 0x203631e856b0c4d 0x168a370c4ef0dc1 0x134e29484d30a02) (w 0x13d414b82610dc1 0x11c21885010a5a 0xf84406888d06da 0x203c269847f0856)) (q (w 0x20f427a45a38ff2 0x1b8628083d50a5a 0x1b84191836d1119 0x122c23f85a3033a) (w 0x114c40787f909a6 0xd20cec7f91006 0x6ac0d384890652 0x11c1f840358856)))) (q (q (q (w 0x4843f9436d908a 0x105c17c84d3901a 0x2a401a861d002e 0x203c0ce873b08a6) (w 0x3a431f45a38ad6 0x81c04381b50f1a 0x5c2d18387104e 0x114c05480350ad6)) (q (w 0x81e407819d0ff2 0x182c0b787af1019 0x14ec04445a380e2 0x22622983870b46) (w 0xb2440e816509a5 0xd4103860b0112 0x1fe40ce84530152 0xe8439d880f082e))) (q (q (w 0x184c16e86ac806b 0x57443e89528113 0x248c2cb843082cb 0x81e1788016833b) (w 0x4b437d89d31131 0x1acc4c4844f029e 0x14b4177830b060e 0xc244de883507b2)) (q (w 0x267c1c4836b0646 0x35407980ef0042 0xccc37682ab074e 0xb7632d894d12da) (w 0x8f4183c23b002d 0xa7423084a1060a 0x267c2fd847902f6 0x3bc01080270d8a))))) (q (q (q (q (w 0x154c1d382dd01e6 0x3ce4a6896d0666 0x16ec37d841d0e4d 0xbd42ed86b30746) (w 0x154c46b871f0486 0x1bb4230888106a6 0x231432d89bd058e 0xc8407989f106ba)) (q (w 0x25344b683331216 0x5d40a6861885bb 0x13c02c82dd02de 0xaac02380f313e2) (w 0xc24199890b07b2 0x18e216ec96d129a 0xccc44082dd05f2 0x3cc4f8835d08c2))) (q (q (w 0x220216ec96d129a 0x27c41ae846105e2 0xccc07982dd0d8a 0x1a02079c94d12da) (w 0x253407983330cfa 0x944f842dd92da 0x3cc40f82dd09a7 0x5a079c94d12da)) (q (w 0x1840a642dd85f2 0x168e17a80168b2f 0x1b12142c285056d 0x1c40b045bb85e2) (w 0x196e1a987828c27 0x1652370c1a31109 0x21ca055c3d30156 0x1b721e9c435044a)))) (q (q (q (w 0x3cc34d45959106 0x18e417c868081e7 0x11023d7c1830f07 0x1a022b7c56f07fe) (w 0x4b40b145bb8b76 0x1ebe3d785ba8fe7 0x113a3fcc2f10d01 0xe6c4b9480382de)) (q (w 0x10ac0bf8639101b 0x1ebc37d81890c32 0x204e2ed87f90d8a 0x1e0a40ac0791325) (w 0x1bec41c861902ea 0x204c3fc86c50f5e 0x1e0e3d786fb1006 0x67e227819f0855))) (q (q (w 0x200e03081310299 0x18e42ed819f0c31 0x17ec0bd818f030a 0x1bec3fc86c50f06) (w 0x12420cfc16f0f5e 0x5e42f6461983a2 0x1a0e341838a8d8b 0x1eea37dc3b9081d)) (q (w 0x14f40644783871a 0x13743e1880e8a7b 0x8ac19c8571006a 0x1fe61a982b08f5f) (w 0x223439d83530df5 0x105c49987af0912 0x13742a883a1101e 0x8ac2b88339006a))))))) (q (q (q (q (q (q (w 0xe8411543e187c2 0xf542af45518672 0x8ac2a8844b08a6 0x15ac3c6455f87c2) (w 0x15441f080a90c96 0x1bc12880a08e77 0xadc0e98969002e 0x4241a4855f036a)) (q (w 0xf541ed83f50a5a 0x122c2d984530642 0xf84492836d0f86 0xce42b8803509ba) (w 0x1be11585510896 0xab43e9808d0369 0x23a050c09503a6 0xadc006821d0492))) (q (q (w 0x6d2050c0950142 0x74c12e808d0f5a 0x25429685090512 0x25401b873b0142) (w 0x67419182c9070e 0x2a422985b300de 0x154422587c30916 0xd426e83e1124a)) (q (w 0xde19c85710456 0xfd40e98109126d 0x21c1e481b504ba 0x25401b8009010a) (w 0xc8c0ce82c9070e 0x16cc3e1848b00de 0x24942a884530896 0x15c401a84dd07c2)))) (q (q (q (w 0x1a2201ac22b0672 0x10d433c40378f36 0x1be1ce83990646 0x13ba042c48b0af5) (w 0xd4c3f7408d84ce 0x216042852e8143 0x113a0b3c4b102cd 0xa744a741ab8356)) (q (w 0x8ae01a80c8843b 0x5960e181650d4d 0x3220e1c4c30ded 0x5ec275425d8a7e) (w 0xd541b082008513 0xce61f2815c8403 0x13621a4c2f70c55 0xb40524355874a))) (q (q (w 0xd240ad436180fa 0xbbc0ad43498b9e 0x133a1a4c3490d72 0x84089436d8f0a) (w 0xb405380a50286 0x1a41d580a6873b 0x14a4142852e8757 0xf862b380c8850b)) (q (w 0x3221f2c3a30f55 0x69c1b644358a66 0xf5406083c689d7 0x153424a841289df) (w 0x56c17a86728a7f 0x157e0b383008aa3 0x10400a81ff0fc5 0x560ae815f1296))))) (q (q (q (q (w 0x7fe1fd83fd0b35 0x1a72115c2fb0455 0x14e42a6457189c2 0xa7c350457b85b2) (w 0x1ec406445cf8d6a 0x4b4358462b806a 0x26ac35e46738dd6 0x1ae628c80c88cf3)) (q (w 0x1bb2202c4050ff9 0x67c44180d510fa 0xbe431c82f50d66 0x3cc1f087268e77) (w 0x1cec4d287110982 0x127c10943e185ea 0x84e11d83130442 0x136c26c83330e92))) (q (q (w 0x9443df83870712 0xbd41f0871f074a 0xf3c1de42218106 0x1ba1dec3eb07da) (w 0xb64393406f8966 0x3542ca43cf8d66 0x18e40cf887d0f36 0xf3c18143e185ba)) (q (w 0xc0e17d8035033e 0xb7431c812d0dd9 0x88436e8327079f 0x90c34085db0d36) (w 0xb7431c819f0606 0xac10942218d66 0x257c1aa83870712 0xae1d282510106)))) (q (q (q (w 0x84e110871f002e 0xa5c14f896b0e49 0x35407285948607 0x8ac4e4816106ab) (w 0xb7431c819f01e6 0xc941de86dc87d7 0xa4c0eb8479112a 0x4942c885ab0606)) (q (w 0x198c36783e102ba 0x18e41aa819f01e6 0x1d411589c905ba 0xb7431c80f307d6) (w 0x1acc34d84610e3e 0x49610985db0442 0x84e1ae820d0955 0xca419187770b5e))) (q (q (w 0x117c1d3836507ee 0x35c1aa86dd0bf6 0x67c0ae832701aa 0x1a0434d82dd0c72) (w 0x88438f8125079e 0x3941f641258d66 0x49609285ba833f 0x496092897f0d65)) (q (w 0x24ea110c36b06e1 0xa7440443038346 0xdc6099814a86ab 0x19721dec1af014d) (w 0x5ec33c43cf8492 0xf864d685f30c5e 0xf220d5c42b0355 0xd6c25443eb87ae)))))) (q (q (q (q (q (w 0x136e4a3862e88f3 0x18441bd81350b2d 0x136c222459182de 0xd7423045958c5e) (w 0x1cda2d5c895103e 0xe4c35345af8a1e 0x3e21c9c6b10d6e 0xce649781210672)) (q (w 0x16ca2ddc41d07c5 0xe222edc529123e 0xe221b5c38b06d6 0xabc18845fb8106) (w 0x5cc2e6463984ae 0x182e0fb860b0c4e 0x43a331c3211269 0x6bc31c410f8736))) (q (q (w 0x6660cc8802835f 0x14f231cc31f11c5 0x6e42c1453d8a2e 0x30e06183f48b07) (w 0xe21cec1a30739 0x15b42d740398aee 0x2ee05d80c28aef 0x1a061c56b0af5)) (q (w 0xe222bdc2af0552 0x201431145af8c26 0x14ae121852a8cf3 0x1aa234dc0ef074d) (w 0x17ca359c6ff0a72 0x19fa367c187139e 0x12c0aa44838906 0x1ad2025c13b026e)))) (q (q (q (w 0x32209bc5eb054e 0x136c207467f8a26 0x1894114863c8dbb 0x17cc2b186a88453) (w 0x158e31786e30d22 0x13e22f9c6670ba9 0x842333c3c50176 0x9c427c46ed92de)) (q (w 0x1d1c3634271878a 0x19e633c863a8e23 0x1c822e7c5cf0d0d 0x1c7e34c86c3053e) (w 0x1ab6343851d0d59 0x1e2a300c76f0c01 0x10da392c5e3053a 0x1cde35d85ed01ae))) (q (q (w 0x189c31b82430b85 0x3a406242298452 0x182417086b6818b 0x12c0a742e18f66) (w 0x92e12583ce8097 0xf3e25186db0955 0xb1c08781410895 0x50623f83a10cc6)) (q (w 0xb1e36184c10d7d 0x1c8c331c4c10e29 0xb6413387268db7 0xf3a162c2c3058a) (w 0xdea0f6c45b03da 0x140c0ee43cf85e2 0xb6429c83508e4f 0x11410a858286a3))))) (q (q (q (q (w 0x1692022c2c1057e 0xafe19483991402 0x18d239dc2f107c1 0x31c1b847478f72) (w 0x1d2627d899486e3 0x1f603e802d120d 0xf5409c8a010f1d 0x7da3b7c3330612)) (q (w 0x1aba0fbc16f1186 0x104a3c2c6b1097e 0xa0c08941238246 0x254430442838232) (w 0x4864a486a70242 0x1e2e2f8829d0d75 0x1eae344817f0b91 0x174635d817f0ba1))) (q (q (w 0x185a3d6c98b0d1d 0x1e3a0bac63702ea 0x25623c7c0a9140a 0xc8403747af8652) (w 0xefc4b1886880df 0x1b1c16c87288f67 0x1de63bc852c8f7f 0x1a423e1c5690a8d)) (q (w 0xd0c05547d39352 0x3a4077864a8157 0x8de11b80168687 0x5a3f1c3ff07d1) (w 0x193c0b8408b8116 0x5843fec16f07c2 0x189c03882f5011e 0x22c32580f10686)))) (q (q (q (w 0x1fcc350434381aa 0x35407886270686 0x22c32586bb00e2 0x22c32583c507ea) (w 0x18da045c017010e 0x3c636185d902fe 0x1b121a1c7ab0c45 0x16fa362c5cd09d6)) (q (w 0x1b140bd817f09d6 0x1eae1ae867c8d8b 0x15ba3f9c9f10666 0xffc3c14803883a) (w 0x1ec075816c8f07 0x2016096841481d7 0x1b523ddc3ff0f75 0x118c372870711fa))) (q (q (w 0x18b2231c7ff08ce 0xf7419144678ba2 0x5c21eec8870a5a 0x1f9a2e8c16f117a) (w 0xde40a846d58042 0x12a2035c06b045a 0x172116c35d0626 0x20841ac80630626)) (q (w 0xf94308406380f2 0x230a189c60b02e2 0x7dc308437982de 0x133406141f785f6) (w 0x97a061c73d088a 0x7ec248425f83a2 0xe9436a41fb869e 0x15a4264854c869f)))))))) (q (q (q (q (q (q (q (w 0x1a4c34580148993 0x9dc0dc80ad0516 0xb0c160815d0482 0xb642a1873d0602) (w 0x1f8427a40ad8ad6 0x59c24341b98976 0x154c3df83008517 0x1772160c5130d8e)) (q (w 0x63c3d1861b0c9e 0x5bc2898193030a 0x147c4418550830b 0x6142fe80ed0ed6) (w 0x154428982f30d8e 0x3b444141858a3e 0x13363b5851f0aa2 0x61426681670581))) (q (q (w 0x144c17b82f30d6a 0x22c20c2c5130c76 0xc8a160c8e111be 0xccc3c744cd86d6) (w 0x150c47883988a87 0x1464079851f0aa2 0x1a2e12480168ad7 0x13de296874f09ed)) (q (w 0xd641c38087002d 0x14041f34707872e 0x1d3e19183e7877e 0xfd22d2c35d0b4a) (w 0x13de1df850109ee 0x1c1c2d2845d0b42 0x1464079851f0aa2 0x16962b5876b0576)))) (q (q (q (w 0xc8c05484df0b59 0x842383c3e70732 0x12cc39884d90462 0x8461cb875306ae) (w 0xe5c46686670b59 0x1474383821108ba 0x147c2a882bb0b4a 0x15ac3b5851901e6)) (q (w 0x257428187788ccf 0xdbc24584d90d16 0x11741cb8667065e 0x169428e87070422) (w 0x147c2a882bb0ed6 0xcbe2b5851901e6 0x1afa042c48b0109 0x18ca245c19505e6))) (q (q (w 0x170428c80f30866 0x147438a86bf05b2 0x2a41ae85608a07 0x137c1a5845d084a) (w 0x20fc3bc885f0a52 0x1464079851f0aa2 0x10963b5832f0576 0x155c2a987fb0a45)) (q (w 0x140427d851d0e2a 0x1464079876b084a 0x117444b86f488bb 0x1c5421284fb0b82) (w 0x11762a985570a3a 0xbc4134842d0e69 0xb6404486bf0bb6 0x12a40fe82c305a2))))) (q (q (q (q (w 0x2c41ab812d070e 0xfd419186330172 0x16b41e284df0a76 0x12bc320822d0152) (w 0x15442ab845d095a 0xcbc33082bb0a3e 0x140428e87150b82 0x1464079876b084a)) (q (w 0xd5c0e786848113 0x16b426f8323091a 0x190411682f10152 0x147c2a884ad095e) (w 0x1c5419786610576 0x146407985010a3a 0x151c212876b0112 0x155c2a985030113))) (q (q (w 0x170420e842509f6 0x65a058c51d0e2a 0x16b20cbc6610aae 0x12bc32084a70152) (w 0x1074058853b032e 0x1464079851f0aa2 0x1c542e0832f0cc2 0x2c621284fb0a3a)) (q (w 0x147438a855713e5 0x1afa0cbc42509f6 0x148c20b81970112 0x155c2a980b10dea) (w 0x140427d851d0e2a 0x1464079876b084a 0x18cc0c084448113 0x1d442f9838d0aa6)))) (q (q (q (w 0x22409c86f5083a 0x3cc3b584250a02 0x147438a85c10a32 0xe342a984448163) (w 0x22409c86f5083a 0x3cc3b584250a02 0x147438a85c10a32 0x1bd42f980b10916)) (q (w 0x147404481390ea2 0x3cc3b584250a02 0xccc26640898a32 0x3ce18483bf0163) (w 0x65e1df893f09ed 0x9a617482eb0019 0xcbe1f8846d0e1d 0xfc4197846d04e1))) (q (q (w 0x10962b487f6865f 0x5840ae80750251 0x49617a812480eb 0x1a02216c1490235) (w 0x17c1004125824a 0xb0c2098217007a 0x16c341403d827e 0x7d4081405f8716)) (q (w 0x1dbc41a89f08207 0xd44b2413f889e 0x6cc22941f585f6 0x8063f485be8367) (w 0x1ee2091c4230245 0xbc42f342178a1a 0x5bc20b844e88bb 0x59c16c84870a96)))))) (q (q (q (q (q (w 0x11742fe85650bda 0x168c4d785ff0bd6 0x12b43ee85e088bb 0x17ac2b2858b0856) (w 0x203c1d084170b46 0x1792236c5fd0bfe 0xc7c15fc4df057e 0x4941d080a908da)) (q (w 0x17f42ff845d09fa 0xc7c15f892488bb 0xc2c3e685ec857f 0xf6c296829702de) (w 0x6d2185c77f101e 0x2542f3824f104e 0xc8c0ce82c9070e 0xafc21585e10616))) (q (q (w 0x203c3bf83a10152 0x150a04ac5ff08ba 0x179a04ac0950742 0x1fcc00b419d85f2) (w 0x12fc26085f70bea 0xed444585e8849f 0x17d400b88c903be 0x17e412e84c1049e)) (q (w 0x9760928035012a 0x49412e85190bd1 0x80212ec5eb0f22 0x178c2f6817102fe) (w 0x116c0ef4171833a 0x93c2fb85f5002e 0x150a0cec4bf0982 0x65c242832306e6)))) (q (q (q (w 0x1f020efc41706a2 0x17ac16c8171006a 0x90c2df42018bda 0x8040cb87d70752) (w 0x17b42ff81df0896 0x17e412e81710bd6 0xd42af4197812a 0x17b42ff82d90bda)) (q (w 0x5c60cb81710bd6 0xd40cbc9b10191 0x5c404a85f9033a 0x179a0b8c25d135e) (w 0xbbc0b8c17105ea 0x99c45c85fe83bf 0x1e242f48201824a 0x114c0d085e3023e))) (q (q (w 0x17ac0b885a90bc2 0x150c0cb424f83be 0x93c0ce85ff0ace 0x77c3c480950bf2) (w 0x17a431c8200832f 0x178c08f81390f12 0xeec2f0844f0342 0x5c404a81970466)) (q (w 0x5920cec1df0bd6 0x178c0ce888301aa 0x113c1dd816f0342 0x5c404a81970466) (w 0x21f42f1419783be 0x3540b781a10be2 0xe6c1ca8883027e 0x4fe0b881df0bd6))))) (q (q (q (q (w 0x178c3c380d5140d 0x5bc0d681a10bc2 0x6760b881df0bd6 0x1d0c2ff89d10bc1) (w 0xe6c09c85f10856 0x77c2f5819d089e 0x6742e38124833b 0x17ac09f85f50982)) (q (w 0x2542fc856d03be 0xfe204ac1970bfa 0x3541fa85f1076a 0x5bc225841702ba) (w 0x17840d085e3023e 0x5c404a8453035a 0x139204ac1df0bd6 0x99c27087cf081a))) (q (q (w 0x4fe29c851309fa 0x4920b8c25112bd 0x106c3ce419791ea 0x10cc092419d8832) (w 0x77e2b985c88343 0xe1a04ac0d70129 0x13e409242018742 0x93e17986228467)) (q (w 0x1a3a04ac0950bdd 0x81c01a425d8cf6 0x492064c0c9006b 0x15f416042bf8c7e) (w 0x7e408d42c187a6 0x18da0fcc1fb0922 0x14fa0fdc63d0e8e 0x5fc35f42c9806a)))) (q (q (q (w 0x5ec2df42ef8baa 0x5fc2f1430b8b86 0x1f3a185c30b031e 0x24c4064435185b2) (w 0x2454282886c872b 0x99c14c804487a7 0xd435c404583d2 0xfe63d2812483d3)) (q (w 0x19fa206c0350869 0x9bc092441b806a 0x10ce279812484df 0x49221ac4f10249) (w 0x116c092445d89ea 0x11b626e850888b7 0x1182242c7710249 0x13a4092446189ba))) (q (q (w 0xc1601a83048917 0xf2213ac4dd04e9 0xd422343c989ba 0x110e01a8442888f) (w 0x1492246c0350a4d 0xefc0924491806a 0xf0e1e18124877f 0x4921e5c4dd0795)) (q (w 0xd42a643c5878a 0x133601a8548894f 0x1102222c0350889 0x14040924441806a) (w 0xc0601a830089bf 0x1e9a22fc4dd08bd 0x245409244e5806a 0x13c626e890a89d3))))))) (q (q (q (q (q (q (w 0x492279c8ef0249 0x216c09244f58e82 0x13e6434812489ef 0x492280c0350f3d) (w 0x13741554503922e 0xc3618681248557 0x492282c03510a9 0x1d2c09241dd83ba)) (q (w 0x143626e87c48a13 0x169a291c03510b9 0x1374310452589ba 0x14e649c81248a4f) (w 0x1f1a29dc8610249 0x9ec092453f806a 0x150e414812484f7 0x49226ac4d50249))) (q (q (w 0x7409241db83b6 0x151e01a8760803b 0x8621f1c03507c5 0xd43f24219806a) (w 0x152e26e899c8a93 0x24122a6c4dd1375 0x13744d2455389ba 0x139e27381248aaf)) (q (w 0x1d6a2afca070249 0xd40f9456589ba 0x159e01a877a83e7 0x492150c4dd0541) (w 0xd429e44ed89da 0x87e10f81248a7b 0x492144c0350511 0xd440045698cca)))) (q (q (q (w 0x15b647f81248ad7 0x16ea2b9c0350e99 0x13743ff457d806a 0x169e26e85aa8b4b) (w 0x4921f5c4dd07d5 0x7b4092459d8b3a 0x16ae393812483db 0x1652162c4dd0589)) (q (w 0x9c40924595806a 0x6e60dc812484e3 0x118a01ac0350185 0x3cc09240c389ba) (w 0xf9e1f3812481e7 0x492231c7b30249 0x1de409242df85be 0xcbe197812489bb))) (q (q (w 0x492045c08b0249 0x1d3c09245bb8e86 0xb0616081248b7f 0x4922e1c9970249) (w 0x249c2e6412587a6 0x171e39686b087a7 0x11122edc51d0191 0x23a437445e1871a)) (q (w 0x1a5c25f86988bcb 0x18540bb86348bcf 0x133625684cc8bdf 0x17ce31182f30d11) (w 0x1a7a310c177049d 0x10c3f7440d881a 0x135e26b86888087 0x51c06787510779))))) (q (q (q (q (w 0x181c39c80310236 0xc44179862302ee 0x17ca0bbc16f0566 0x163a0c9c17d0326) (w 0xef60b6809f00c2 0x188630386210d21 0x114c0b983a30b91 0x188c303816f0c42)) (q (w 0xde42e4462185e6 0x1a240c686910312 0x11320c4c6070c42 0x1d5c26b418d885a) (w 0x5bc088858f06f3 0xef43ab8688885b 0x10b4066814307be 0x27c0528061031a))) (q (q (w 0x1d5a1dec18902de 0xc44322868901d6 0x5bc0a38143018e 0x46c216c18900c2) (w 0xea204cc09902de 0x6240b780990b6e 0x135e0b7811a8133 0x16de11182f705d9)) (q (w 0xf742a8856f0d39 0x5b420b837301da 0xe340c4816f02a2 0x4c42c7811887bb) (w 0x1a243ab85b707ba 0x1a4426b80cd07be 0xef404c809d1072 0x191204cc18902de)))) (q (q (q (w 0x1d4203dc07700f6 0xf760c483bd819e 0x14405c80210c89 0x5bc1ee811a8b6f) (w 0x188641c875687bb 0x18e60c483df0d12 0x5bc053818d0859 0x63626b83dd0312)) (q (w 0x6340c480cd0c71 0x26426b80c700f6 0x3ac32240998312 0x163c08980c70286) (w 0x18840c4806102de 0x62403387750d12 0x5bc32740eb8132 0x88c17641438312))) (q (q (w 0xbdc0b489e5031b 0x163c03b8131013a 0x5bc17d81430eae 0x26408380eb0312) (w 0x2742db814a80ef 0xaa415783df0e72 0x41e083818902de 0x1a22098c64f0ead)) (q (w 0x3ac04c810700ee 0xbdc17f868680ef 0x27c11e83a90eae 0x26414b869f013a) (w 0x1dc08980cf01d6 0x4c2083c18902de 0x44c063810700f6 0x41e0c4816f00ee)))))) (q (q (q (q (q (w 0x2643ba807d0cd5 0xa0c083868907be 0x1f60c4816f00ee 0x105c3b9856f0aa1) (w 0x14403581510646 0x1a4403e864500a6 0x29c04e838d0752 0x1dd41ef869d0e72)) (q (w 0x41c34482b3055e 0x44c14180cf018e 0x5bc04c80eb00ee 0x14c03540778312) (w 0x33c06383230c8a 0x1ae0c4816f0296 0x1d5c03d80e71109 0x1ac39c86890572))) (q (q (w 0x1ae0c4816f03a6 0x1d5c03d80e70229 0x279414082e90d12 0x5bc035866d019a) (w 0x1da4246406b8312 0xa5c1fa848f0f2e 0x30405f87390622 0x1d5c32286890172)) (q (w 0x1a74035812f00a2 0xcc0c4869f02de 0x2440498031005a 0x2043ab406b80ee) (w 0x1a4403581770d12 0x62441c80770126 0x1ee41c818880d7 0xc8c11183730145)))) (q (q (q (w 0x6e414384df0cda 0x15c203ec4bb08ba 0x240c03e85250a5a 0x39c0cc8061082e) (w 0x42c08280ed0b1e 0x1a243ab812f02da 0x5bc16887391112 0xb401981890d3e)) (q (w 0x1ec03580770062 0x4143da858e80fb 0x6240b7812f02da 0x1f40358077005a) (w 0x12da035c07b06f2 0x1de03585c902de 0xd0c0ca855b0d21 0x1ac2e480770d12))) (q (q (w 0x1a44406842a80ef 0x6243448343032a 0x1ee03b806b0b92 0x1f63488181049d) (w 0x1ac0c488b30b92 0x1f203bc07b00ee 0x172403d80770366 0x63c2f9406b80d6)) (q (w 0x10ac1d785c902f2 0x6240b7844f08a6 0x1a4203bc06b0bd2 0x1ac2f480770326) (w 0x1dc145868880ef 0x1f6243869e80f7 0x2060d688bb0775 0x1a1a048c2f50cd5))))) (q (q (q (q (w 0x1ee34f85a300f6 0x24e06a888301b1 0x1a2434c824303e5 0x172403b83bb101e) (w 0xe6c2d440998fd2 0x1ee04c842b00f6 0x22f204cc6750cd5 0x268420640d98336)) (q (w 0x39e34a86990982 0xbd42ba89770d0d 0x203c215866b00f6 0x6b40d386890d3e) (w 0x39c1b680e700ee 0x25ac14b807c81cf 0x57417a87ac80fb 0x1dc45e81a70126))) (q (q (w 0x19ac07380d90c46 0x36436c86228127 0x1a7c34c87e90b92 0x36634380810d12) (w 0x16cc04284890509 0x36404083a109d6 0x39e0d388bc81b3 0x24406c807b80f6)) (q (w 0x3663c480c88123 0x253a075c4fb0921 0xc0435040ed853e 0x4be4ed87ce820f) (w 0x46a098c5cf0601 0x3a0a1c57b005a 0x6a0b4c6570302 0xab4452401b8772)))) (q (q (q (w 0x5de27e846482db 0x3220c4c78b129d 0x2094364418f897e 0x1304064419385c2) (w 0x66609687ce832b 0x66e14f83ff0071 0x1e40d6c9eb0cad 0x1d441c241b986f6)) (q (w 0x53430541f380f2 0x21ac079422382de 0x70c37a40f38b4e 0x14402482228387) (w 0x13c02c814c8447 0xe2a0d3c1a7049f 0x68c2cb428b8c26 0xbb60c186c28573))) (q (q (w 0x32217fc5d30e51 0xb8435043438eba 0x89c0c541938326 0xdb600e839485c3) (w 0x146c06485a30f11 0xc841af8027032e 0xa401080030716 0x2f41e583c701f6)) (q (w 0x1bac26086e686f3 0x5bc1cac87d070b 0x1cbc17a89d5089e 0x65c28d836d06f2) (w 0x354481838b06be 0xc1e383210042 0x3ec01483cb004e 0xecc36a436d817a))))))))) (q (q (q (q (q (q (q (q (w 0xc8418f80fb06da 0x1b1a1b6c0bd078e 0x8ea1bcc7e30e66 0x14a426e84d10942) (w 0xe2c1bd89c506f2 0x35417a82f10daa 0xde60108029004e 0x5a170c16f05c1)) (q (w 0x203c2a883b506f2 0x240c1e383d706da 0xf2c01381970a36 0xde605e80fb0052) (w 0x8401480030875 0xebe2f086d48753 0x5c17a813b05c2 0xea41bc862f128e))) (q (q (w 0x3ec001836d101e 0xf1c1ec83211206 0x215c31e42e1817a 0xdb6317801d0c5a) (w 0x1b8a1bcc7e30e25 0x260a1d4c6ef0fc6 0x105420184210256 0x1bfc29b83e9081e)) (q (w 0x1bf432a86cd0de6 0x13041bc43b38dc6 0x215c17f83e886f3 0x154406a83a906f2) (w 0x200c39142ff8a36 0xecc17f86eb0e42 0x20fc28d855101aa 0xd7c0cb851b06da)))) (q (q (q (w 0x1b541c5838d06a6 0x9c0088003076a 0xc7c1e580210052 0xf1c1eb83cd0642) (w 0xb8448187eb069e 0x4605e80fb01ee 0x2f43a881c70711 0xa600883bf07de)) (q (w 0x5a417a887d0c91 0x35445080870ca6 0x3bc0148017017a 0xe642b040f78022) (w 0x3dc1c5838906ba 0xefc1f780bd01de 0x10741d740f78022 0x1a9c03a879c838f))) (q (q (w 0x109c36586510dca 0xf4449489b9083a 0xb86222815d088e 0x64406a85630b2a) (w 0xc8c19e838d0052 0xefc1f7802106d6 0x5c17a80110152 0xa605e80f701ea)) (q (w 0x3de4e281211131 0x188c2f1821d0c49 0x6dc11380f70c4e 0x35417a813b05e2) (w 0x2f407a80030322 0x18bc4a383ae843b 0xc8410e8016844f 0xa427883d507b2))))) (q (q (q (q (w 0x53210ec01107de 0x10dc324414d834a 0x168c00b87ab0cae 0x194c1ae828a834b) (w 0xe3421241a5834a 0x18f42c9835d0706 0x6960d2862f0c5a 0xe2c02880490299)) (q (w 0x5a42c9404986ba 0x6941bd818b0092 0x2f406a821d01de 0xa427883d507b2) (w 0x12aa024c01107de 0x1e3420e814d8cb6 0x259c0e286570ca6 0x4405e83b501de))) (q (q (w 0x71c2d186b68317 0x27120d2c0d510fa 0x69606a81a50b46 0xbd417881890d4d) (w 0x89c0d2868f002e 0x62c07a802901aa 0x5f42f54189817a 0x6643c041a58c4a)) (q (w 0x5f42f841c787c2 0xb44025421d8c5a 0x61c0b782bb038e 0x132c0a741c7843a) (w 0x71c0d2814f85c6 0xf642d28187043a 0xe2c1a983e102de 0xf540c580f50042)))) (q (q (q (w 0x13c40c48077017a 0xed4008802907de 0x1aa41688198830f 0x1b8c367814f0096) (w 0xe2c1a981870c5e 0x62c07a83e10042 0xed40c4816f00ee 0xf541ec85a5017a)) (q (w 0x441f7802909e2 0x441f7804902d6 0x188c2ed86328053 0x12601489f70a6a) (w 0xcb4269886b0161 0x4f20a7c3ef0f1e 0x2bc0ce8277057a 0x10542078293052a))) (q (q (w 0x14a40c240af8936 0x255422a848b015e 0x75c1a9833d0696 0xed4079881f0162) (w 0x18b431786290c62 0x228400b40af877e 0xe643d8814f015e 0x14d405e80d5077e)) (q (w 0x1e3c01486350c46 0x2be008804907de 0x1e043128679129d 0x228c0fd804d05ea) (w 0x11844a18895004e 0x3543118049015e 0x1aea024c0290022 0x2be43e86ef01da)))))) (q (q (q (q (q (w 0x1ad42e784fd0ae5 0xdec4da825d015e 0x13423d82f505e2 0xe9423084731146) (w 0x273411586ba809b 0x159c35040af90fa 0x2be12e80af0b9e 0x14c417883cf1342)) (q (w 0x78c17a808700be 0x14d41d2804d03ca 0x13c419088c50fea 0x2c645181e4809b) (w 0x1842076c02705ea 0x2c407680f705e2 0x1e41c580590572 0x3d4462804d0f92))) (q (q (w 0x12406a87f5004e 0xa423080bd07d6 0x13c41ea83d90642 0x1842013c01107de) (w 0x20fa026c16f049e 0x134057852909a2 0x17c11d82f1118a 0x35400b80870cfa)) (q (w 0xfac15580490a6a 0xf541ec8321017a 0x22544d083ef09e2 0xa42308011004e) (w 0x192422b8806809b 0x234432285b90b5a 0x14d41da804d06be 0xfbc2788321017a)))) (q (q (q (w 0x4401388951342 0x9e2d1802908c2 0xb82026c0d50b5d 0xdac19189c5067a) (w 0xe343a8816100e2 0x3542d1804d077e 0x441f780270092 0x166103837a809b)) (q (w 0x4401383bf0ea2 0x27bc191405f809a 0x1e40f98359009e 0xefc02f8059009f) (w 0x3d400883ef004e 0x1340b780bd0006 0x1363a8804e804f 0x642027c0890d59))) (q (q (w 0x1a0a02cc16901de 0x35402c816100e2 0x12401483ef017a 0x1a0a024c011004e) (w 0x9c02480170106 0x9e00883ef0052 0x5cc32580810b69 0x2284007816102fe)) (q (w 0x35403880210106 0xfbc3418027017a 0xf94047400f8022 0x3c341802101ea) (w 0x9c00883ef017a 0x23c17a8648801f 0x114c0b781b10ec6 0x164c07a80710ca6))))) (q (q (q (q (w 0xa605e80270042 0x71401483810955 0x3c05e80210382 0x15040b785668053) (w 0x20fc22780170c96 0x27c4322866f0a96 0x7040e481cb039a 0x2f406a80f50b26)) (q (w 0xe2c1cd80470742 0xe2409c83bf07ae 0x441f78029004e 0x117c48c823a8093) (w 0xb444a7810680b3 0x6d40b3807b02a6 0x1b422782f102de 0xe8c41f80590406))) (q (q (w 0xf641cd80470742 0xbd409c83bf07ae 0xadc296827880b3 0xbc411d825f0206) (w 0x16423b88950942 0xdac1c582f50276 0x4e41eb83a10746 0x12407780170712)) (q (w 0x354196800f0052 0x9c00883ef017a 0x182c0d3838a801f 0xbd405740298446) (w 0x14b42b285530c56 0x1184014844f0212 0xefc1ec83d70cde 0xe8c09c83a1008e)))) (q (q (q (w 0xe2402d85350736 0x5c3d580870cfa 0x9c007800301ea 0x2f406a801107de) (w 0x460ca86f8801f 0x2d4007c2dd001d 0xa600783f0804f 0x11e03289b702a1)) (q (w 0x1f0a024c04f0191 0x2ac0804059883a 0x220a02fc36701fe 0x18a2032c309001e) (w 0xc54402407b85f2 0x1ee03d8545062e 0x1b2a040c47b01d5 0x19c417a86a300f6))) (q (q (w 0x4e426f827880f7 0x19741fc84b50f96 0x8cc2a1827f0596 0x1427a81ef086a) (w 0x8e0cb845b0046 0x14e427683a10619 0x23e22d831f09f2 0x8c0478065078d)) (q (w 0xf0c2ce4023800a 0x4e41d082790157 0x2be0f781bf0712 0x242a1808f078d) (w 0x65c17a8239015e 0x8c22d888109ea 0x236c3db402380ca 0x14e2047c02308b6))))))) (q (q (q (q (q (q (w 0x8c26a80af86fe 0x2562047c45b011e 0x2bc28180230656 0x2be011845b0a06) (w 0xc8427b880f0a11 0x23c057849f08b6 0x116c0e888ae8163 0x235405740b584e6)) (q (w 0x8bc45740bd8162 0xd1c284890903d6 0x8c22d831d1236 0x2c404780af093e) (w 0xf040654023817a 0x17340bc8626811f 0x1542057c30b0bda 0x2c619283330b8a))) (q (q (w 0x5e437f87e90bbd 0x2f631e89c702fa 0x116c2b680810865 0xa4c13081d70a6a) (w 0x13a2040c5130522 0x116c00483c508c6 0x9cc30c80b48197 0x14ec0e88474816b)) (q (w 0xc7446d820d016a 0x116c2a183bf1126 0x2d648e80cb0ac2 0x2d2075c2df1125) (w 0x12cc2b0836f137e 0x247406580eb08b6 0x32c0e0805b0a06 0x116c07588db123a)))) (q (q (q (w 0xd6c2d581ec80b7 0x16e02d845b01d6 0x8d40f081cf0dd9 0xcbc119856d04de) (w 0x16c0e083c504e2 0x116c07588db123a 0x2d617b863680b7 0xfc09380190b3d)) (q (w 0x5840ae83ed07fa 0x1ec1dc85170ece 0xfe07287668033 0x2d2065c38d0881) (w 0x1fa437c40b58306 0x284a075c0f10306 0x3a415f40ed853a 0x1ac416c81f481e7))) (q (q (w 0x146440586b081eb 0x11741ed850a81ef 0x1a644c086c281ff 0x3161e280c48207) (w 0x1e72000c07b0001 0x1ec2cd410780f6 0x49e03d831a8213 0x4a206ec07b01b9)) (q (w 0x1ec10c412980f6 0x5603d80148277 0x1d209ec07b03fd 0x1ec0ce407580f6) (w 0x17e03d805e829f 0x1ee37c80b50d85 0x482015c2f50055 0x144420240b582ae))))) (q (q (q (q (w 0x54e288819a8243 0x5a61bd86c50c15 0x3220b5c06502b5 0x3943ef41798a9a) (w 0x1ec407285e6830b 0x62625f8614830f 0x263a0c5c55703d1 0x95c12986690af6)) (q (w 0x1b240168069013a 0xdf40c081830bbe 0x64631e816f0dfe 0x1e3438683231092) (w 0x2f42ff82df02de 0x943c64199857e 0x21220ccc199057e 0x9a4059419b82de))) (q (q (w 0x64404e878d0062 0x17fc0c186c902de 0x6042ef806902fa 0xdcc1be863d0dfe) (w 0x177c034816f0146 0xdf431e86ff0302 0x1b2412680168323 0x52c29383f4833b)) (q (w 0x1e3406382690166 0x644053807f0062 0x6640b78751033a 0x60c36480690642) (w 0x177c0be85ff06fa 0x18f40cd86ff0302 0xc8c198878c80ff 0x1e3205bc0cf016e)))) (q (q (q (w 0x44c191801f0eee 0xfdc1fa80b70606 0x7e03f816f06fa 0x5bc00f88470365) (w 0x60c3f486fe803f 0x18f400f86c908d6 0xfca00fc0bd0bfe 0xd341a287190792)) (q (w 0xeec0d9842b0852 0x60430e86c90dfe 0x7c2ef817302fe 0x5bc0cc80bd0bfe) (w 0x8b4108401f8c7a 0x32203fc3970966 0x1d7c06440b79396 0x17fc46585f0817b))) (q (q (w 0x18dc075817482e7 0xb42d840eb8d86 0x68c08a8119018e 0xa7406b80f682eb) (w 0x354441815a8303 0x3de33980f7064e 0x1ac2020c0410b05 0x17620c8c6730f9e)) (q (w 0x37401d807302ea 0x197c0af815d01aa 0x1c1414b829b0afe 0x6042fc86730cbe) (w 0xbec2e382d505a6 0x17a01dc6b10322 0x110c22380130256 0x5f4080815d08b2)))))) (q (q (q (q (q (w 0x1cea009c40b01ae 0x5c07e843f05f2 0x3f623d849080bf 0x81c080c2dd06f5) (w 0x1a3422d4175887e 0xc4089417d88aa 0x64617686368303 0x66635081830c49)) (q (w 0x66e31e81830d91 0x1a820cec2b50235 0xdea0d1c6bb025a 0xa0a0d2c247048a) (w 0x1c420d3c0ef005a 0x33c19141b189c2 0x6fe10580c88367 0xfd20e2c751014d))) (q (q (w 0xba069c0d31416 0x106c03b402f81de 0x2941bb809c838f 0x1c19887d88393) (w 0x1e03480670646 0xdea0e5c16f0ced 0x5bc0e581cd88a6 0xf820e5c335040e)) (q (w 0x5bc0e581cf88a6 0x73a0e5c335040e 0x73e19a820702de 0x11342158149005d) (w 0x44c0678006805f 0xdec01681a70232 0x72c0e780ef005e 0x1e19a820702de)))) (q (q (q (w 0x5bc00384530c21 0x1bd2003c335040e 0x664354402f93d2 0xdec267860a8293) (w 0xd3419a820702de 0xb43fe4199800e 0xb619a82070332 0x66619a82070ba1)) (q (w 0x44c00380cf0271 0xb40b7819901de 0x5bc0cc80ef01a6 0x1da002c02d000a) (w 0x9b2069c7b90a3a 0xc00f80d30952 0xdd4110891d005e 0x69c08c81f10436))) (q (q (w 0x9438683230392 0x44c06783b101d6 0x18441f0802d01de 0x5bc103837b000e) (w 0x1aca001c335000a 0x66c37f400593da 0x544066818c800f 0x175a00fc0610572)) (q (w 0x215a012c94102fe 0x1474035402d8982 0x644016800680d7 0x194017806b0892) (w 0x1ac008820707c2 0xdec1d28065005e 0x4616e820707c2 0xe8c05780e70c15))))) (q (q (q (q (w 0x4616e82070022 0x732013c0271035 0x1b4a016c20702de 0x20c00b406b8022) (w 0x3be015801681a7 0xb406484c101d6 0xbc388850f0022 0xb610382dd00d6)) (q (w 0x1c41f874901d5 0xc4019800b0f42 0x1e44f1881504da 0xdec30883e102de) (w 0x3cc0d6406b882e 0xf8400185c300d6 0x1e6103816f08a6 0x45412a82ad0019))) (q (q (w 0x3ae07480c70eee 0x1684089c507109d 0x6b44f1806b00c6 0xaac150891101d6) (w 0xf841bd86110006 0x1e4103816f08a6 0xc8c060898c80c7 0x3a4063877707ea)) (q (w 0xfac192889080d7 0x1e628a83f507ee 0x14b402582870319 0x115c03c810b020a) (w 0x2054051826d0986 0x6b40dc806113c6 0x184400182ab00d6 0x18c1f0802f06f6)))) (q (q (q (w 0xb4103816f08a6 0xc8a017c2dd0022 0x45c11280cf0136 0x63400f800b02aa) (w 0x205405180310066 0x5bc0d681b900c2 0x3cc1bd861107c2 0xc031802f0b86)) (q (w 0x5bc008845307c2 0x194016820705ba 0x31c06240118f12 0xc0d684850266) (w 0x81c30883e10022 0xc0dc805c803f 0x18400881350012 0x81c1bd8611003e))) (q (q (w 0x334172814a805b 0x7c41de811a805f 0xc43e8809f0067 0xbc10280530016) (w 0x7c09a837b00c2 0x4410383e10c22 0xcc04e404b82de 0x132019c031013e)) (q (w 0x11c026c0cf1046 0xcc00582e70296 0xbc025802d00aa 0x5bc00f813500c2) (w 0xdec30883e10022 0x9d4167401f840e 0x6b409a8205005b 0x74c03382e706e2)))))))) (q (q (q (q (q (q (q (w 0xf84008800302de 0x7c103837b0c22 0x44017802c8067 0x9641d5402d82de) (w 0x9b42668478808f 0x1c42025c4fd042e 0x1ec00f804b10be 0x2c1f08031008e)) (q (w 0x5bc308837b0066 0xc842368011040e 0x81c00f85a5000e 0x67420b81b0808f) (w 0xf84018816f0b22 0x1c023804d06f6 0x7c1bd802d05a2 0x4d4017800b0012))) (q (q (w 0x4410383e10c22 0x1a004c03302de 0x81c03b85190f72 0x9b412c807b003e) (w 0xc4004820f0fa2 0x5bc09a802f0016 0xdec30883e10022 0x32004c033040e)) (q (w 0x3a4063802f0302 0x5bc00481ad0266 0x18441f080110006 0x26019820706f6) (w 0xc8c006826b011d 0x3a406383030062 0x1a40d687190266 0xdec019800900c2)))) (q (q (q (w 0x81c0b783e10c22 0x1b4c001c0110006 0x182a004c0030746 0x5bc0018009117a) (w 0x5fc33c4003840e 0xbdc001400987a6 0xb7413640038022 0x31c08d400b887e)) (q (w 0x8430680fa801b 0x441de81108023 0xc04e80a7001a 0x148415782570062) (w 0x5bc00582eb05d2 0x340a3811a801b 0xbac29082af0062 0x36005816f05d2))) (q (q (w 0xaa418880970901 0x6bc0b780670a42 0x3ea008c00b001a 0x6a40a181150dae) (w 0x6a429080cd13ca 0x340d7800302de 0x16e200fc0110016 0x32c051839d00a2)) (q (w 0x5bc4f28155082e 0xacc38d83ff0022 0x148412980030692 0x340d7801f0552) (w 0x4340e240218016 0x14841298021019e 0x6bc0b7801f0552 0x7e008800b001a))))) (q (q (q (q (w 0xacc154860301fd 0x279408e84ef082e 0x2fc05c86e9022a 0xdc405989e50d5e) (w 0x34008801f018e 0x2c001834902de 0x3402f85f6801b 0xbcc005400d82ea)) (q (w 0x482005c00d0bde 0x125c303400d864a 0x1aa421786a68023 0x6c2c3814e803f) (w 0x110c223872b067e 0x8639f86e28037 0x253c016c2fd0089 0xc626484fe805f))) (q (q (w 0x1792017c02f0e79 0x11fc0b840338f36 0x11e4ea80c8808b 0x4f406f80e30001) (w 0x600d80190a92 0x6e38984c30e35 0x1aba025c4c30d2d 0x1ba434b86c10eaa)) (q (w 0x1a7c3cd86b6809b 0x4434740518de2 0x24430340118122 0x14e16c88c70f9e) (w 0x1eb400080430ec5 0xee40dd86910d0e 0x82000c5a50a2e 0x407283270032)))) (q (q (q (w 0x169428b80c30376 0x1a52000c5510772 0x185a00cc6990982 0x92426c40438312) (w 0x1c8c25f871c80ab 0x1bdc28f87b880bb 0x17e34886f90dfe 0x151a030c2c70191)) (q (w 0x121a031c62705b2 0x1ee434c40678cf2 0x13941a440698d2e 0x1e6244842a80d7) (w 0x1bc203dc1930601 0x1a9c35d86ef094a 0x1a741a88728811f 0x56a04bc12d0d8e))) (q (q (w 0x26e06a80e500b6 0x27e096809d82ba 0x28e23480650001 0x1f4a053c6a50b79) (w 0x1e0c23840b387fe 0xfc348876300e2 0xee409681570166 0x29e05386a8807f)) (q (w 0x39c2f5895711f1 0xee407c8609014e 0x1ad40ab806502b6 0x14c44d40b38d6e) (w 0x56c01b812d007e 0x1694059809700ca 0x14e3cd815a807f 0x29a04bc36f0fe1)))))) (q (q (q (q (q (w 0x25c46240b38046 0x17aa04bc3a1108a 0xc940b284eb0242 0x39405980a7012e) (w 0x1ad435b86870b9e 0x25e0ad803f0d42 0x2ce0cb82390711 0x49410f824b1321)) (q (w 0xcac19183c309f2 0x139c1b2892b0166 0x2ce22d86df0426 0xf0c0928483043d) (w 0x1b7c27380b30732 0x2ce22d892b0426 0x1a4205cc79b0d39 0x226c05c830f0afa))) (q (q (w 0x129a05cc037025a 0x108c09180c9092a 0xb6434b80910c0e 0xdc3c480510f36) (w 0x25c3b4815b0172 0x5c01f80650166 0xb64266858c806f 0x23a01fc3a109fa)) (q (w 0x3bc0b44037806e 0xde01b8157011f 0x3da04bc0650d49 0x2ce01b86990e3e) (w 0x25c2e780390d51 0x1a3c0a9816a812f 0x28c37786eb0dc6 0x67a051c5a5006e)))) (q (q (q (w 0x194192815b0772 0x172c1d180830712 0x1a1c2e780170a56 0x2e605180b30aca) (w 0x172412185230c0d 0x1940ad83270126 0x2840ad4093825a 0x1d8c0388065070e)) (q (w 0x2e404983a3025a 0x24e05185a50166 0xa7c03286d1129d 0x24c35386ef0d1e) (w 0x1dc3cc808c8127 0x60c1a481570292 0x17e2046c0930006 0x17aa050c0f107ca))) (q (q (w 0x253a051c5cb1072 0x11c2004c0770012 0x5c00483a30106 0x3940fb80a3025a) (w 0x16940ab83b900ee 0xc0bd817f0692 0x17c2004c08d0126 0x234004846707ca)) (q (w 0x260ab809302f6 0x21f4046c0e502d5 0x1a8435d86890127 0x1dc0bb86c88147) (w 0x1b1c05180030692 0x2600486bb0d42 0x322059c09b0101 0x1943b440b98f0a))))) (q (q (q (q (w 0x1ac40598096817f 0xdc35a86870b9e 0x25e0048023017e 0x2401b809f0d31) (w 0x3a402d40b3812e 0x2404f869c8183 0x1b84303409f812e 0x21f406a81df083e)) (q (w 0x1e6432280c10f2e 0x8c14b829f0962 0x1b7c04f80b3012e 0x27e004845b0426) (w 0xe634887970071 0x2760968545013a 0x19404e809f002d 0x2401180970166))) (q (q (w 0xdc05c4097817e 0x27604b875d017e 0x1be4032810302b5 0x27e04e812d006e) (w 0x52059c0930d39 0xe4406f81090b02 0x1eec43e85490832 0x1a4c321869707c6)) (q (w 0xa7c3cc82a3054a 0x1e6c01c40c1825a 0x2cc032815b0182 0x25c3ae80bf013e) (w 0x37c00a4039813a 0x1a5c303887d05ae 0xa9434986430122 0x56096829f0546)))) (q (q (q (w 0x24c048856b0c0d 0x2cc032815b002a 0x5604b809d0072 0x1940ad808102a5) (w 0x1bac011809b0dc6 0x8aa01cc6ef053e 0x1a3c01c875d0bca 0x2401b80bf002a)) (q (w 0x1da41a140158146 0x6cc0fc40398006 0x20622d856d1236 0x17da049c18f04d9) (w 0x75c040409787ca 0x58c038826512c2 0xdec010879901ca 0x5bc01b802307c2))) (q (q (w 0x60c00481570626 0x54001834900ee 0x55c04986f88043 0x1d7400187690306) (w 0x5ec0ab80a08103 0x5401080388127 0x12fc04b80248073 0x8404080930072)) (q (w 0x55c00a803702f6 0x1d6416640218012 0x3940b180b100e2 0xdec35e83ff00ee) (w 0x240ab802308b6 0x8436380370346 0x2600a80030692 0x2436084bf038d))))))) (q (q (q (q (w 0x844f386c70d86 0x1b0a004c037002a 0x114405740158faa 0x1b22010c16f01ce) (w 0x5635086c1002a 0x1c6a012c9a70191 0x6e2a6801b0a7e 0x1a5201bc00902f1)) (q (w 0x153402340398096 0x15344ec80c8808f 0x206193815a8097 0x1a72049c417094d) (w 0x1ca4243873d005a 0x124c2ab87090d6a 0x131c09d8444812f 0x10744e18409080e))) (q (q (w 0x13f4355854d0b9e 0x155c00486b70d4e 0x10204dc0970926 0x1d8c18c82c503ce) (w 0x1f3c16a82d304ce 0x26e4385869f09c6 0x25c24985570de2 0x27d425240418136)) (q (w 0x26c04b85570082 0x25e3cc84868083 0x10602086a90dfe 0x1c8a04dc557008d) (w 0x155c2a68715032a 0x12e4ee804a813b 0x27d404fc3850191 0x274004804b0a9a)))) (q (q (w 0x1042ab80090136 0x1bfc26087a88097 0x12c37e86f50df2 0x155c004854d0082) (w 0x155c2a680248083 0x155c2a680b6804b 0x92025c0090082 0x6e00480410036)) (q (w 0x6c064830f0071 0x942ab854d0096 0x253a00dc0090082 0x13ac35b869f012a) (w 0x9627585ff054e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,554661821993906511273955426335),(1,1761313),(2,8265006138415519850529),(3,1008911880251473953),(4,1117019714067316767),(5,128649974784033),(6,896282852139130905),(7,1728663),(8,8301597846350477049887),(9,2454419179369517882660587839938585),(10,8855491103258988953664),(11,174),(12,131956831281206),(13,614085966415834492645188829215),(14,1080950779638833182),(15,67706708605176995234922518),(16,8302025730651040489505),(17,129208120254578),(18,4888617843718574441527275554349087),(19,1761481),(20,14430027927),(21,16174669969),(22,2474738729894763290553621693259825),(23,20771662172869205277412538938439237654),(24,2535603291982294453977865255354400),(25,594281945112999017728685899807),(26,37783101264017565820608544),(27,74960485203567921918230559),(29,4868238853331764740568018046943263),(30,20272877098946426643629218290368462865),(31,4888617825281164406804920198979616),(33,1080992563899260956),(34,1121528813869981841),(35,74962256289192566481379386),(36,1035930177064779831),(38,70729244834907922505588767),(39,126456320417847),(40,837737706250567711),(41,64684393948038086174965791),(42,1085497266528444589),(43,770182610516664370),(44,4612235521360850067547),(45,1058472920454709362),(46,131957099823215),(47,1080992568462540887),(48,8855473088856184504384),(49,74960485077468777860562974),(50,1892567),(51,614076293754624231534078722078),(52,1080992561818943542),(53,963837397849006113),(55,1121528814138736845),(58,117570212826463366564462609),(59,442401),(60,9187564044325758935197),(61,7084387479601428234272),(62,75264524642021446139691040),(63,132506923409594),(64,7896044163317096505370),(66,136905372598441),(68,126451823632439),(69,968379482598424640),(70,1040433772195209239),(71,1085473073916026911),(72,15100780598),(73,995364245313781820),(75,614085966415559762622558986272),(76,442398),(79,1080990362594361434),(83,614085967227491237387712282656),(84,14430109831),(85,1121520566324584562),(86,309517350985362219609727647761),(90,102265050619931),(92,8855491099956159103034),(93,14429872275),(94,1117019165787373678),(100,8188248174),(105,1187983),(108,12483215470),(110,14351814606019314769930),(115,15100780697),(118,4243043903368260214809),(119,1974417),(120,8855301933380123099169),(122,594267438519785069531676008473),(126,1049405241550602296),(128,123158188392481),(131,1747451636638908488),(135,136904701649097),(137,136903493329049),(145,4612235507614672707613),(147,33853944816845430664527916),(148,14351832620417824284678),(151,5829873752060033720375),(152,74960485203536582145425440),(155,9150422813657874776121),(159,37783396492986988374745143),(160,1121528814138876129),(162,136905372541043),(164,8265006138415519318049),(166,71032730596361443035799634),(172,74962293200719307437859016),(173,14362820694),(174,17594266632214),(175,17594266632206),(176,17594266599438),(178,837755294745616406),(179,136352327991353),(182,75262495293066586417733690),(185,45943682443676308497227800),(186,9664471073),(190,71032915320488666857955383),(194,35667554821614120716255263),(195,8855491084562257862679),(197,102262299803703),(200,8855301933377975492641),(201,105565599793213),(208,37783138157505163148353567),(209,864793387331739675),(210,8264938578374802260001),(213,123708481183889),(222,1053968769527701568),(223,837756400029253662),(224,94018043199622),(225,1053968771675185248),(234,194620672491619),(236,32040223946946570214768650),(237,9187537021625127215218),(238,1121530463406276722),(244,67077927714871),(250,292766964819157017),(253,1080992564033536030),(256,132506252296334),(259,193),(260,414381199000559647),(261,102265185591326),(265,129207784300683),(271,963869287847886962),(276,594269254159224477484390285342),(280,8707921663066107158703),(281,124258908258418),(283,1400975),(301,136904701190297),(317,1017931727581429874),(318,1058472916629209118),(322,1121523863450353816),(324,292764215570325529),(327,517946396499173414),(341,14430052467),(344,517964540790104138),(352,9187564043225106022514),(355,1080990367291924544),(356,309521886154502435021900972058),(366,159),(367,118211795402866),(375,8486367044206531452959),(384,35738154893344),(386,35737886392352),(387,96768433111182),(391,4612230989720387510304),(393,105563720744993),(403,391843406298734618),(411,132506856267918),(412,47757182096774669063684125),(413,69521130730605173451858054),(417,128655343665262),(420,14362001441),(426,4353724365611158724633),(432,62870636662092568835793031),(434,132506923581645),(445,1008911880251637793),(450,131956831281242),(457,8855274904082622922784),(458,72544035179083653254995990),(460,16174973137),(463,136904701657289),(467,14429634695),(470,644064778452729887),(482,118211661160562),(496,1008911880251703329),(498,15100747921),(499,1121514519010951282),(512,7896044216647773003834),(519,549489738181656650),(520,549489738181656602),(521,549489738181591066),(522,549489187821797402),(530,563003285842821152),(533,123709890822301),(539,3579078210303484485654),(540,5050916748228279694518374927654944),(542,391843406298734606),(545,53332488683552),(546,53332488618016),(548,1008911880251195425),(557,129208120270962),(559,15436898419),(560,15705333875),(574,563014832191553595),(579,562985691509096480),(581,134705409843314),(594,4612231003464685543456),(604,9187564032779745624237),(610,1765472634030342246),(621,123155906273310),(623,136905641074802),(627,1116972981198831730),(629,132506251927705),(633,1121528813870293106),(634,1058473471284658290),(640,563009333156601885),(642,436899747497443360),(646,9187559539075991535731),(653,15436791927),(656,1053941280395296874),(657,292766414593564689),(670,63229301317719),(678,136354877857907),(679,517946946456272922),(680,1753174),(682,4243142982560129671193),(683,12483256435),(687,1013428127685329010),(688,1080993112984207494),(691,3549842615918109361077195423080470),(692,75263971163218862876721266),(699,67078330392679),(700,833234654902837280),(703,14315123789751604543522),(705,32040223802813787805122570),(706,129206576586894),(708,3219811),(709,9150670557827942711496),(713,711649014735487006),(716,9187564044322738634842),(721,187),(729,123709018407069),(733,121510330515570),(734,563003285842886688),(735,9187446934790850691186),(736,15436013658),(737,136901345615986),(743,1116998273186873401),(744,1013415479879073825),(765,114362498277521),(768,47758325821928834941206558),(770,1117019164310954048),(783,129206375014545),(802,80273610948662),(804,837749804301860922),(806,132506722246832),(809,80273610948698),(811,1008886590141939808),(817,126452159619183),(822,98967590600758),(828,1116998271307816990),(837,16174686381),(845,14429659271),(854,126456320417850),(872,117653784223767),(877,131956831387759),(878,67705675619035713823653918),(879,127008761045127),(893,4501523518525920698442),(907,131957100691567),(914,391234996207448426106092707870),(919,131956831797359),(923,475414917845687994584991531039),(926,562985691509030944),(930,1035930175721955355),(942,15704998011),(945,409860003831472142),(946,3579078213603831308302),(949,16644882551),(950,118211728736406),(955,118211795427475),(958,4612122903329330626591),(959,16175079584),(962,1080992565912526906),(963,265729972281516054),(964,1523835),(966,80273610948732),(969,117660630048832),(970,680093575471693855),(973,3357699267022003896351),(982,102258205515803),(983,1058464124160794823),(984,1080992564033478686),(988,68727396507755),(990,1058470171004756141),(999,517946946456313882),(1005,75264192109763250392547383),(1014,837756400431267854),(1015,4501523517975896342554),(1020,914293952449568855),(1031,16175079644),(1032,98416425255046),(1036,102264246067216),(1038,1013428127350218902),(1046,12885426206),(1050,995413728840712327),(1052,123705595469969),(1055,1121530463741853896),(1064,752166012648308758),(1074,562985691509047322),(1079,4612230989720387518496),(1080,9187564044875917402320),(1084,4612122917623988445215),(1086,409860003831472150),(1094,1035945575999684808),(1101,558494184697487386),(1103,4612235493320014839850),(1106,837768498281513018),(1109,1080993118353195178),(1110,711653963477475462),(1112,1121528813870399654),(1117,123709890494621),(1125,37783433278374451018612767),(1129,15906644173),(1133,129207784546474),(1141,1116978477884440669),(1147,14832705692),(1168,63475173277808086433841299),(1173,1085496717980590253),(1174,1121528814004502732),(1184,1040418382992457758),(1186,36876591447815424607707186),(1191,517946396499173398),(1198,1035926881885814886),(1205,136905372786872),(1208,8486213926217247629345),(1212,16712007737),(1213,58034268904477848517402656),(1214,3209999211442194341917),(1229,864793391291850816),(1235,1053968769125048378),(1239,102264782938136),(1244,102262903136283),(1253,128658296504431),(1254,128658296397914),(1258,1080990366889271354),(1259,1080990369439408224),(1262,1117024664419237999),(1267,105565599522880),(1268,8486367051903113371681),(1275,1053968767246000158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x187408f87cf0d3d 0x1ca435b80250326 0x1b6c01b40258036 0x962ab8009004a) (w 0xde0128533006d 0x1ad42fe80ed0d39 0x12b4049880e8073 0x1774291823d09b2)) (q (w 0xe427583e50c36 0x14cc35a82d90742 0x193201cc01b004a 0x4dc182823d01fa) (w 0x64c098404189fa 0x242a6804109d6 0x10601280390036 0x940208533007d))) (q (q (w 0x11f200dc0390036 0x153435a872113ba 0xfe29980468073 0x21bc01c829f0031) (w 0x6c01c803f006e 0x32200dc009004a 0x242a6801b1336 0xde00d86c8804b)) (q (w 0x49a01cc01b0345 0x111422183690682 0x104416d83b700b2 0x107434482670a9e) (w 0x130c27e899b0d42 0xe435d86bf0982 0x6c01286c7006e 0x9c21540378012)))) (q (q (q (w 0xee41fa815a8073 0x8041a98415076a 0x5740af80d500e2 0xdc35e81a31336) (w 0x6c0128009058e 0x32200dc01b0d76 0xc8a012c0090ed6 0x9201bc32905be)) (q (w 0x564100403f8f12 0x2482020c3a1066e 0x19241e280bb01d2 0xe341c380a906ba) (w 0x10740b0844500e2 0x191c35580130bd6 0x203a009c9a70d0e 0xd8c20740398072))) (q (q (w 0x3741fa8107076a 0x1114204840701aa 0x1aa420e85bd0026 0x191c35585590072) (w 0x4e35a89d50d0e 0x1c42f5800d0711 0x29c21e84eb0742 0x2d4095801302b6)) (q (w 0x1ad44ea86870d4e 0x1ebc1c3400d823a 0xe640af807107ee 0x2040ae80d505be) (w 0x269c2e7800d0d0e 0x6c01f86b713aa 0xdc1fb400d8012 0x26e40ae80d50027))))) (q (q (q (q (w 0xd5c1cb8386806f 0x55c3f6803700e2 0x272c38a84c10e46 0xdc44d815a806f) (w 0x2400d803f1372 0x11e16c81a0806f 0x1bba025c5850645 0xdc00d86fd008e)) (q (w 0x6843474047801a 0x16624382d9053e 0xb7c19483990095 0x11c02c80968097) (w 0x11e00d800d006e 0x186c475803d0bb9 0x7d42fe84eb07ca 0x1564377869d025a))) (q (q (w 0x21c100403d85b2 0x162c3bb849d09ce 0x10c4015827b036a 0x203c2298027106a) (w 0xae03f83a10072 0x23dc09183531119 0xa7c275880f0c0e 0x121c1d0855902ce)) (q (w 0x124c01e802b094a 0x3401b80170036 0x11c0ab8009007e 0x27341d680408057) (w 0xfc00680470056 0xc3c00c402b8012 0xac4ee800d006e 0xfda006c03f0012)))) (q (q (q (w 0x22c21b80d50096 0x1aec350868900a6 0x104c20b880e8057 0x1d8c038820106a6) (w 0x279c0d186bb0d42 0x6c006802b0d7a 0x3430289e700c2 0xd5c40e401b8012)) (q (w 0x322015c55f070e 0x18144f3801b037a 0x17ea006c009001a 0x20c05283610676) (w 0x275c00b8251074a 0x2400180bc8037 0xbbc1f28970806f 0xf94078403982ae))) (q (q (w 0x55c0028036807b 0xf841bd801b001a 0xc0b7800902ae 0x26ba002c00d0306) (w 0xf200dc8191072 0xe426085d109d6 0xc4c002801b004a 0x5ec0bf800902ae)) (q (w 0x11f43644005801a 0xfc04782c68037 0x55c004800d000a 0x3604282c0800b) (w 0x362012c1450645 0x137c29640378a2a 0xf60eb81848073 0x3e00788110465)))))) (q (q (q (q (q (w 0x183a01fc00300d5 0x5bc3bf404181ce 0x2e00586f6808f 0x1db2025c7170091) (w 0xa619183290052 0x1cba024c7890091 0x80c00b405385f2 0x1863de801680b3)) (q (w 0x5a035c61f002d 0x76c00b40719256 0x20e11880168103 0x5a043c567002d) (w 0x1b7c00b408b8426 0x1160228016811f 0x5a02ac055002d 0xc1a44017834a))) (q (q (w 0xc28f81be8007 0x1942a840938982 0xb640498300812b 0x81c31386250c7a) (w 0xb6409f862c8127 0x3bc1bd40978c7a 0x18dc312863d00c6 0x19e40498207000a)) (q (w 0xb7410380050c66 0x1b0c163801a80c7 0x6e02782070d42 0x189c312830f0c79) (w 0x18ca049c207000a 0x1dfc31b409b8aee 0x24c105816f0136 0xb74103800500c6)))) (q (q (q (w 0x18c16e863a80c7 0xc9a031c207000a 0x18da049c2070346 0x155204dc6330982) (w 0x24c313409d853a 0x27540244093840e 0x28e43e86ba8143 0x81c16384870e29)) (q (w 0x13043be8722814b 0xb1c4eb80a1014a 0x296024809b040e 0x13c04f841d0061) (w 0x198c10382c705b2 0xb1c04d80a50076 0x1e24103804913ae 0x1122018c2dd0142))) (q (q (w 0x26a01dc0030a7a 0xec4eb82c70306 0xc616e8031040e 0xfd441f83d70a19) (w 0x35407285510556 0x1e240f4809b072a 0xee16e80a100c6 0x5bc010c8bb0041)) (q (w 0x81c0108312813f 0xb7401d816f0062 0xb640d083848043 0x1244eb801d0db6) (w 0xc601080a10036 0x20fc11b848b11b5 0x9c01583f50026 0x8406a80e50aa2))))) (q (q (q (q (w 0x741c2887d00c6 0xc4010804913aa 0x14c04d401385ba 0x1244eb82c70306) (w 0xc4a00ec013040e 0x7416e8031813e 0x52a009c2070026 0x6dc036852d0502)) (q (w 0x3bc28380d10eee 0x22c19188a50c92 0x76103836500e2 0x1922014c3e70051) (w 0x7201dc7770d36 0xf041fa8165115a 0xe3404280a90c92 0xec2f580d7084a))) (q (q (w 0x1aa41b2808b0646 0x18c35386250d6e 0x20c26c401d8026 0xee259839706ae) (w 0x4c22f81450039 0x1fe4446401d80c6 0x12d402a4053871a 0x514029844480ab)) (q (w 0x742a886a7083a 0x18c00986a90d6e 0x1ddc34d878c803b 0x14c1aa85fe80a7) (w 0x14e10386c90c7a 0x12ac1a988790b25 0x1a6c0e086530cae 0x1cdc35e406d8eee)))) (q (q (q (w 0x20c07681728107 0x1c94317408384ce 0xc8c03680830c4e 0x5141918053028a) (w 0x99c3c4804f040e 0x18c009803b003a 0xc9a029c45f0116 0x532036c63d1372)) (q (w 0x141c2cc405780ae 0x1e6c012852d0a5e 0x96072894f052e 0x15a041c1fd0299) (w 0x9426d862d0772 0x1b44bd82d900e2 0x81c01d80530aa2 0x18c009845f0f12))) (q (q (w 0x7a00ec01d04ce 0x15442f5840101b6 0xb7400e401f8d52 0xe4496852e803b) (w 0x1544028863c8073 0x229402c808680a3 0x170c01c8297056a 0x1a840318013009e)) (q (w 0x10042de4053840e 0x189435380e500a6 0xe2029c5510d52 0x24c2a840398af2) (w 0x18c009807f0052 0x4c03f82dd0072 0xb74028805300c6 0x4c00e807f0052))))))) (q (q (q (q (q (q (w 0x3bc080401d80c6 0x4c103801d00a3 0x81c03d86a0803b 0xf6c2968297025e) (w 0x5142d983230326 0xec229816f101e 0x18c009801d0742 0xa12029c2dd040e)) (q (w 0x87a02bc1b500f2 0x3bc02b85c300aa 0x203c02982dd0052 0x81c01d808508a6) (w 0x4c00e83a100c6 0x76016873c8027 0x4a014c2dd0c49 0x25c31d402d80ca))) (q (q (w 0x4c00486270c4a 0x522029c2dd040e 0x1e6103805785ba 0x81c00482dd04f9) (w 0x1122004c01300a6 0x107437d405382fa 0x1e2435486b70d4e 0x1bc44dc87ee80f7)) (q (w 0x81c4bd889f0c7a 0x154403d82670f12 0x1fe45581fd05ba 0xba043c9450de1) (w 0xbe372862d0da2 0x21c2a8849302fa 0x99c2a8851912f6 0x1fc16e809388aa)))) (q (q (q (w 0x1ec0098789040e 0x1b7203fc55106a6 0x11241dc87ef025a 0xd4c03d807f05ba) (w 0x1fe2a88789040e 0x4ac0ec838f0889 0xfec01480e502ba 0x1aac249850507fa)) (q (w 0x1adc354841d0d62 0x4c03285510d4e 0x1544103807b00ae 0x24a02bc01300ca) (w 0x128c02b82dd00a6 0x81c032855100fe 0x14e25e80130f12 0x18ba02bc3930d51))) (q (q (w 0x1bc203dc2070452 0x25ec017c79b005e 0x81c03d802d0aa2 0x1ac02b87890926) (w 0x1ac08082dd00a6 0x28a029c053040e 0x4c1038627011a 0x25ac12d816c80af)) (q (w 0x240298065003e 0x136c21c401f8026 0x75404380250c5e 0x62c4bd84c50b12) (w 0x1e242348493040e 0x154403784c70a32 0x4c029800900ca 0x40416e801f04ce))))) (q (q (q (q (w 0x14c0098207008a 0x107421c401f8012 0x154416e897a804b 0x11610386a1005a) (w 0xb7403280010c49 0x600984690d4e 0x14e378879b0c79 0x532017c02f0aa1)) (q (w 0xbc31684db0772 0x154400f805900a6 0x424980450126 0x81c0098789005a) (w 0x824313400185ba 0x1aec16e841d0772 0x81c35086bd0d92 0xa3a016c0010006))) (q (q (w 0x75c0a6846f12f2 0x136c1dc80d3060e 0x11241bd8007002e 0xb740c180590006) (w 0x3944288306800f 0xdec00b862f01a6 0xb7402c8003040e 0xb403c8267000e)) (q (w 0x14640048013040e 0xa22000c001003e 0x39c2e585eb0486 0x43c07281650356) (w 0x1942a882070d42 0xa400980090002 0x1b42a840038d62 0x17c2003c01300ca)))) (q (q (q (w 0x5e3cd897d0082 0x18b42f180e70c01 0x15c003809d002e 0x4c00080650aa2) (w 0xe16e800304ce 0xc16e82070061 0x2400981410002 0x18419140018002)) (q (w 0x3c02d80ab0ad2 0x204047808b0ac2 0x4004845b073e 0xd1400640038026) (w 0x13d41b284df0646 0x116c001847f03ba 0x600980090002 0xe03280330aa1))) (q (q (w 0x62c3c280210f62 0x642003c2dd0002 0x2c25f86f905ba 0x3e10380310013) (w 0x4003818b05ba 0x4e00080b8800f 0x4a00bc0050051 0x81c00b40138f12)) (q (w 0x147c04a86ac802f 0x147c04a40138026 0x8616e8636803f 0x20b2004c009007d) (w 0x52014c207000a 0x1e4a00ac2070002 0x81c00d801500ca 0x43ae804a802b)))))) (q (q (q (q (q (w 0xb600083428037 0x12fc00082070099 0x6c01680650aa2 0xbc16e8940805f) (w 0xb400d8007097e 0x4c001801a800f 0x17e2001c001005a 0xc010402f81ea)) (q (w 0x19400d4003800e 0xe001851f0aa2 0x1e2a880650111 0x1bdc37f805f0f72) (w 0x400980030df2 0x1d7410380088007 0x10a001c0030002 0x17da004c0e70f0e))) (q (q (w 0x17416c84bf03ea 0x61c004805d005e 0xb438b80650aa2 0x4c001801503f6) (w 0x1a001c2dd0002 0xe00980030a3e 0x3c000875d007e 0xe16e80010006)) (q (w 0x81c0de84871395 0x72003c001134e 0x1d42bf40098e06 0x4e11f873c801f) (w 0x2192007c28d001d 0x3c14a80e10252 0x1c042ea80130afe 0x99c00484c30cb2)))) (q (q (q (w 0x27da004c29b0532 0x1c004800f85ba 0x6f44d3800301de 0x1d7402789cb040e) (w 0x27a2003c0490002 0x1240e184c305ba 0x410380070016 0x2402380068013)) (q (w 0x1cc3b240078006 0x1cf410a82410b06 0x232c09682630586 0x1d7438185d7139a) (w 0x6f44d389cb05b2 0x402480ef040e 0x107416440098006 0x2426189cd0e8a))) (q (q (w 0x269c4e582d90eba 0x81c0008049037a 0x1a2c2dd84b88013 0x170c290800b8896) (w 0x2572009c0850bee 0x130c2fa85c30016 0x232c0fa82610026 0x70c1d08085139a)) (q (w 0x272c16c875d0012 0x402481bd134e 0x1c0318003040e 0x1e0008049001e) (w 0x5bc0ba877f0385 0x402480ef000e 0x7c01640078006 0x21c42254009800e))))) (q (q (q (q (w 0x1416e863c8017 0x14033400f840e 0xa400b800f040e 0xc028800f85ba) (w 0x11c0074013840e 0x1aea007c0030026 0x189c35e80e5086e 0x1942a882070d42)) (q (w 0x12643ed4013800e 0x1a9c20e83b90562 0x1d7435786b70d52 0x403285510012) (w 0xc003800f08fe 0x118401e88b0802b 0x18f4012862c802f 0x157400a80170c5e))) (q (q (w 0x4c03285510012 0x40018007001e 0x3427983988013 0x1c001800f0012) (w 0x81c028400985ba 0x2a004c0090006 0x1c00780010742 0xd2000c0090006)) (q (w 0x1a4434f868f083a 0x81c34486870d32 0xe00080770002 0x1e01587950d1d) (w 0xd5c46982370951 0x146c01385bf000e 0x143c480370192 0x6434a8687040e)))) (q (q (q (w 0x404c80010006 0x1702003c00100ee 0x1a7c03484af0a02 0x1a6434b80910c0e) (w 0x400180070d0e 0x8c008869e800f 0x1c032815b0c46 0x2616e80010006)) (q (w 0x1a7c03483390d1d 0x181c003806502b6 0x400480030122 0xe000807705ba) (w 0xe9c1fa83c10c89 0x1e347843701aa 0xee420e80830585 0x1c0ad868f0f5a))) (q (q (w 0x1a1c34f82d90f12 0xc8c22f808b0d12 0x1401d8001028a 0x1a443118003040e) (w 0x1a1c34480390002 0x188c002803b0d3e 0x1e0008003040e 0x1c433681130861)) (q (w 0x114c0da844b010a 0x14077803b0742 0x24400182070c46 0x19b2004c001000e) (w 0x2422f85c300aa 0x2440428453036a 0x1407780070742 0x400182070c46)))))))) (q (q (w 0x1f4001400785ba 0x434382070d12 0x1404c4007800e 0x160008207000e) (w 0x172434f87ad0159 0x81c344800301de 0x1400086970d0e 0x403b80010132)) (w 0xb46 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h91 h95 h97 h103 h108 h109 h114 h126 h184
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1046 u23 23),Z2230,Z3940⟩,⟨(R u103 Z335 103),(R u82 Z1325 82),Z2679,(R Z4031 u23 23)⟩,⟨(R Z590 u140 140),(R (R Z1629 u31 31) u160 160),Z2994,Z4141⟩,⟨Z786,(R u103 Z1988 103),Z3328,Z786⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),Z2337,(R Z3963 u23 23)⟩,⟨Z402,Z1404,Z2745,Z4050⟩,⟨Z622,(R u98 Z1739 98),Z3071,Z4163⟩,⟨Z813,(R u103 Z2045 103),Z3661,Z813⟩⟩,⟨⟨(R u1 Z206 1),Z1199,(R Z2456 u176 176),(R Z3982 u23 23)⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u157 157),(R u63 Z2811 63),Z4074⟩,⟨Z701,(R u34 Z1810 34),(R u63 Z3138 63),Z701⟩,⟨(R u82 (R u65 Z862 65) 82),Z2094,Z3896,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z275,Z1235,(R (R Z2539 u97 97) u114 114),Z4010⟩,⟨Z529,Z1516,(R Z2933 u185 185),(R Z4123 u126 126)⟩,⟨(R (R Z749 u31 31) u143 143),Z1905,(R u63 Z3244 63),(R (R Z749 u31 31) u143 143)⟩,⟨(R Z964 u91 91),Z2170,Z3918,(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1059,Z2240,Z3945⟩,⟨(R u103 Z344 103),(R u82 Z1334 82),Z2690,(R Z4035 u91 91)⟩,⟨Z597,(R u95 Z1637 95),(R (R Z3016 u114 114) u126 126),Z4149⟩,⟨Z791,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3495,Z791⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2368,Z3967⟩,⟨Z406,Z1432,(R (R Z2750 u119 119) u125 125),Z4056⟩,⟨Z632,(R u103 Z1777 103),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4167 u126 126)⟩,⟨Z817,Z2052,Z3703,Z817⟩⟩,⟨⟨(R u65 Z221 65),Z1212,Z2476,Z3986⟩,⟨Z488,Z1478,Z2863,(R Z4078 u126 126)⟩,⟨Z715,(R u98 Z1829 98),(R Z3199 u190 190),Z715⟩,⟨(R u82 Z901 82),(R (R Z2115 u97 97) u109 109),(R Z3901 u91 91),(R u82 Z901 82)⟩⟩,⟨⟨Z288,Z1260,Z2594,(R Z4016 u126 126)⟩,⟨Z542,Z1538,Z2946,(R Z4128 u109 109)⟩,⟨(R u95 Z762 95),(R u34 Z1917 34),(R u63 Z3267 63),(R u95 Z762 95)⟩,⟨(R u18 Z981 18),(R Z2193 u171 171),(R Z3923 u91 91),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨Z88,Z1070,(R Z2299 u173 173),Z3952⟩,⟨Z380,(R (R Z1364 u31 31) u155 155),(R Z2699 u114 114),(R Z4041 u91 91)⟩,⟨Z612,(R Z1658 u128 128),(R u63 Z3024 63),Z4155⟩,⟨Z795,Z2028,Z3553,Z795⟩⟩,⟨⟨Z184,Z1158,(R (R Z2380 u109 109) u126 126),Z3973⟩,⟨(R u65 Z434 65),Z1438,Z2776,Z4061⟩,⟨Z646,Z1781,(R (R Z3123 u108 108) u128 128),Z646⟩,⟨Z821,Z2056,Z3769,Z821⟩⟩,⟨⟨(R u65 Z231 65),Z1218,(R (R Z2485 u111 111) u128 128),(R Z3997 u109 109)⟩,⟨Z504,Z1500,Z2904,(R Z4114 u109 109)⟩,⟨Z721,(R Z1850 u108 108),(R u63 Z3232 63),Z721⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),(R Z3908 u109 109),(R u82 Z907 82)⟩⟩,⟨⟨Z300,Z1280,Z2630,(R Z4020 u23 23)⟩,⟨Z551,(R u127 (R u95 Z1588 95) 127),(R (R Z2959 u123 123) u125 125),(R (R Z4132 u109 109) u126 126)⟩,⟨Z778,(R u98 Z1938 98),(R u63 Z3271 63),Z778⟩,⟨(R u82 Z1007 82),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3930 u109 109),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),Z2330,Z3958⟩,⟨Z395,Z1395,Z2712,(R Z4046 u91 91)⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1669 1) 34),(R u63 Z3031 63),Z4159⟩,⟨Z805,(R u103 Z2041 103),Z3639,Z805⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1172 95),(R u63 Z2394 63),Z3978⟩,⟨(R u65 Z443 65),(R Z1442 u91 91),Z2795,Z4068⟩,⟨(R Z668 u109 109),Z1792,(R u63 Z3128 63),(R Z668 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z3854,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1227,Z2511,Z4005⟩,⟨Z519,Z1504,(R (R Z2909 u119 119) u128 128),Z4119⟩,⟨Z725,(R u103 Z1882 103),(R u63 Z3238 63),Z725⟩,⟨Z926,(R u98 Z2152 98),Z3914,Z926⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R Z4026 u23 23)⟩,⟨(R Z563 u91 91),(R u127 (R u95 Z1599 95) 127),(R (R Z2964 u123 123) u125 125),Z4137⟩,⟨Z782,(R u98 Z1948 98),Z3317,Z782⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3936,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,Z2231,Z3942⟩,⟨(R u103 Z336 103),(R u82 Z1328 82),Z2680,(R Z4032 u23 23)⟩,⟨Z592,(R (R Z1630 u31 31) u160 160),Z2995,Z4143⟩,⟨Z787,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3488,Z787⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1113 82),Z2339,(R Z3964 u91 91)⟩,⟨Z403,Z1407,(R (R Z2747 u119 119) u125 125),Z4051⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3092 u188 188),(R Z4164 u126 126)⟩,⟨Z814,(R u103 Z2046 103),Z3663,Z814⟩⟩,⟨⟨(R u1 Z207 1),Z1202,(R Z2458 u176 176),(R Z3983 u91 91)⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u157 157),(R u63 Z2817 63),Z4075⟩,⟨Z702,(R u34 Z1812 34),(R u63 Z3139 63),Z702⟩,⟨(R u82 (R u65 Z864 65) 82),Z2100,Z3897,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z277,Z1236,(R u34 (R u18 Z2551 18) 34),Z4011⟩,⟨Z530,Z1529,(R Z2934 u185 185),(R Z4124 u109 109)⟩,⟨(R (R Z750 u31 31) u143 143),(R u34 Z1906 34),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R (R Z750 u31 31) u143 143)⟩,⟨(R Z967 u91 91),Z2174,Z3919,(R Z967 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1064,Z2242,Z3946⟩,⟨(R u103 Z345 103),Z1344,Z2691,(R Z4036 u91 91)⟩,⟨Z599,(R u95 Z1638 95),(R (R Z3017 u114 114) u126 126),(R Z4151 u126 126)⟩,⟨Z792,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3496,Z792⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2370,Z3970⟩,⟨(R u1 Z411 1),Z1433,(R (R Z2752 u119 119) u125 125),Z4057⟩,⟨Z633,(R u103 Z1778 103),(R (R Z3119 u123 123) u128 128),Z633⟩,⟨Z818,Z2053,Z3706,Z818⟩⟩,⟨⟨(R u65 Z225 65),Z1215,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3988⟩,⟨Z489,(R u95 Z1484 95),Z2869,(R Z4083 u109 109)⟩,⟨Z718,(R u98 Z1837 98),(R Z3200 u190 190),Z718⟩,⟨(R u82 Z902 82),(R (R Z2116 u97 97) u109 109),Z3902,(R u82 Z902 82)⟩⟩,⟨⟨Z293,Z1267,(R Z2615 u179 179),(R (R Z4017 u23 23) u91 91)⟩,⟨Z543,Z1540,Z2947,(R Z4129 u109 109)⟩,⟨(R u95 Z767 95),(R u98 Z1932 98),(R u63 Z3268 63),(R u95 Z767 95)⟩,⟨(R u82 Z997 82),(R Z2195 u171 171),Z3924,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1074,(R Z2300 u173 173),Z3955⟩,⟨Z385,(R (R Z1366 u31 31) u155 155),Z2700,(R Z4042 u91 91)⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),(R u63 Z3025 63),Z4156⟩,⟨Z796,Z2031,Z3613,Z796⟩⟩,⟨⟨Z185,(R u95 Z1163 95),(R u63 Z2385 63),Z3975⟩,⟨(R u65 Z437 65),Z1439,Z2782,Z4062⟩,⟨Z650,(R u103 Z1789 103),(R u63 Z3125 63),Z650⟩,⟨Z822,Z2063,Z3816,Z822⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3998 u109 109)⟩,⟨(R Z510 u66 66),Z1501,(R (R Z2906 u119 119) u128 128),Z4115⟩,⟨Z722,Z1852,(R u63 Z3233 63),Z722⟩,⟨(R u82 Z910 82),(R u34 Z2135 34),Z3909,(R u82 Z910 82)⟩⟩,⟨⟨Z302,(R Z1282 u91 91),(R (R Z2641 u119 119) u123 123),(R Z4023 u23 23)⟩,⟨Z556,(R u127 (R u95 Z1589 95) 127),(R (R Z2960 u123 123) u125 125),Z4133⟩,⟨Z779,(R u98 Z1942 98),(R u63 Z3272 63),Z779⟩,⟨(R u82 Z1008 82),(R (R Z2218 u108 108) u111 111),Z3931,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),Z2331,Z3959⟩,⟨Z398,Z1399,(R Z2726 u181 181),(R Z4047 u91 91)⟩,⟨(R Z617 u108 108),(R u34 (R Z1729 u2 2) 34),(R u63 Z3035 63),Z4160⟩,⟨Z807,(R u103 Z2042 103),Z3641,Z807⟩⟩,⟨⟨Z194,(R Z1178 u119 119),(R u63 Z2398 63),Z3979⟩,⟨(R u65 Z446 65),Z1447,(R (R Z2804 u114 114) u126 126),(R Z4069 u109 109)⟩,⟨(R Z670 u109 109),(R Z1796 u97 97),(R u63 Z3135 63),(R Z670 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2086,Z3866,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1228,Z2525,Z4006⟩,⟨Z522,Z1509,(R (R Z2910 u119 119) u128 128),Z4120⟩,⟨Z737,Z1888,(R u63 Z3239 63),Z737⟩,⟨Z950,(R u98 Z2160 98),Z3915,Z950⟩⟩,⟨⟨Z331,(R u82 Z1319 82),Z2647,(R Z4028 u23 23)⟩,⟨(R Z564 u91 91),Z1606,Z2965,Z4138⟩,⟨Z783,(R u98 Z1950 98),Z3318,Z783⟩,⟨(R u82 Z1012 82),Z2224,Z3937,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,Z2233,(R Z3943 u23 23)⟩,⟨(R u103 Z341 103),(R u82 Z1329 82),Z2681,(R (R Z4033 u23 23) u126 126)⟩,⟨Z593,(R (R Z1631 u31 31) u160 160),Z3001,Z4145⟩,⟨Z789,(R (R u103 Z2006 103) u111 111),Z3491,Z789⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1115 82),Z2341,Z3965⟩,⟨Z404,Z1412,(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨Z630,Z1746,(R Z3093 u188 188),Z4165⟩,⟨Z815,(R u103 Z2047 103),Z3665,Z815⟩⟩,⟨⟨(R u1 Z211 1),Z1210,(R Z2459 u176 176),(R Z3984 u91 91)⟩,⟨Z455,(R (R Z1473 u31 31) u157 157),(R (R Z2829 u23 23) u39 39),Z4076⟩,⟨Z713,(R u98 Z1826 98),(R u63 Z3140 63),Z713⟩,⟨(R u82 (R u65 Z866 65) 82),Z2106,Z3899,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z282,Z1239,(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨Z531,Z1532,(R Z2935 u185 185),(R Z4125 u109 109)⟩,⟨(R u95 Z756 95),(R u34 Z1911 34),(R u63 Z3265 63),(R u95 Z756 95)⟩,⟨(R Z969 u91 91),Z2186,Z3921,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1065,Z2283,Z3950⟩,⟨(R u103 Z346 103),Z1349,(R Z2696 u114 114),(R Z4039 u91 91)⟩,⟨Z605,(R u95 Z1640 95),(R u63 Z3019 63),Z4153⟩,⟨Z793,Z2011,Z3521,Z793⟩⟩,⟨⟨Z172,Z1126,(R (R Z2376 u109 109) u126 126),(R Z3971 u109 109)⟩,⟨(R u1 Z420 1),Z1436,Z2753,Z4059⟩,⟨Z634,(R u103 Z1779 103),(R (R (R Z3120 u108 108) u123 123) u128 128),Z634⟩,⟨Z819,Z2054,Z3756,Z819⟩⟩,⟨⟨(R u65 Z226 65),Z1216,(R (R Z2483 u108 108) u111 111),Z3995⟩,⟨Z497,(R u95 Z1485 95),Z2875,Z4085⟩,⟨Z719,(R u98 Z1838 98),(R Z3201 u190 190),Z719⟩,⟨(R u82 Z903 82),Z2117,Z3903,(R u82 Z903 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1268,Z2623,(R Z4018 u23 23)⟩,⟨Z545,(R Z1548 u126 126),Z2948,(R Z4130 u109 109)⟩,⟨(R Z772 u111 111),(R u98 Z1936 98),(R u63 Z3269 63),(R Z772 u111 111)⟩,⟨(R u82 Z998 82),(R Z2196 u171 171),Z3925,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1077 18),(R Z2302 u173 173),Z3956⟩,⟨Z387,(R (R Z1367 u31 31) u155 155),Z2703,(R Z4044 u91 91)⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),(R u63 Z3029 63),(R Z4157 u126 126)⟩,⟨Z797,(R u103 Z2039 103),Z3632,Z797⟩⟩,⟨⟨(R Z188 u66 66),(R u95 Z1166 95),(R u63 Z2388 63),Z3976⟩,⟨(R u65 Z440 65),Z1440,Z2783,Z4063⟩,⟨Z652,(R u103 Z1790 103),(R u63 Z3126 63),Z652⟩,⟨Z824,Z2064,Z3820,Z824⟩⟩,⟨⟨(R u65 Z233 65),Z1224,Z2488,Z3999⟩,⟨Z512,Z1502,(R (R Z2907 u119 119) u128 128),Z4116⟩,⟨Z723,(R Z1875 u39 39),(R u63 Z3235 63),Z723⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2148 98),Z3912,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z305,(R Z1285 u91 91),(R (R Z2642 u119 119) u123 123),(R (R Z4024 u23 23) u109 109)⟩,⟨(R Z559 u91 91),(R u127 (R u95 Z1594 95) 127),(R (R Z2961 u123 123) u125 125),Z4135⟩,⟨Z780,(R u98 Z1943 98),(R u63 Z3273 63),Z780⟩,⟨(R u82 Z1009 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3934,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1107 82),Z2332,(R Z3960 u126 126)⟩,⟨Z400,Z1400,Z2732,(R Z4048 u91 91)⟩,⟨Z618,(R u98 Z1735 98),(R u63 Z3036 63),(R Z4161 u126 126)⟩,⟨Z810,(R u103 Z2043 103),Z3642,Z810⟩⟩,⟨⟨(R u1 Z200 1),Z1182,(R u63 Z2401 63),(R Z3980 u126 126)⟩,⟨(R u65 Z447 65),Z1464,(R (R Z2805 u114 114) u126 126),Z4070⟩,⟨Z674,Z1799,(R u63 Z3136 63),Z674⟩,⟨(R u18 (R u1 Z840 1) 18),Z2089,Z3868,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z244,Z1229,(R (R Z2537 u97 97) u114 114),Z4008⟩,⟨Z524,Z1510,Z2912,Z4121⟩,⟨(R (R Z747 u31 31) u143 143),(R u103 Z1894 103),(R u63 Z3241 63),(R (R Z747 u31 31) u143 143)⟩,⟨Z953,(R u98 Z2163 98),Z3916,Z953⟩⟩,⟨⟨Z332,(R u82 Z1322 82),Z2652,(R Z4029 u23 23)⟩,⟨Z565,Z1617,Z2966,Z4139⟩,⟨Z784,Z1955,Z3325,Z784⟩,⟨Z1023,Z2228,Z3938,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1058,Z2235,(R Z3944 u91 91)⟩,⟨(R u103 Z342 103),(R u82 Z1332 82),Z2682,(R Z4034 u91 91)⟩,⟨Z594,(R u95 Z1633 95),Z3007,Z4147⟩,⟨Z790,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3493,Z790⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1119 82),Z2343,Z3966⟩,⟨Z405,Z1413,(R Z2749 u119 119),(R Z4055 u109 109)⟩,⟨Z631,(R Z1769 u39 39),(R Z3094 u188 188),(R Z4166 u126 126)⟩,⟨Z816,Z2051,Z3670,Z816⟩⟩,⟨⟨(R u1 Z212 1),Z1211,(R Z2460 u176 176),Z3985⟩,⟨Z486,(R u95 Z1474 95),Z2859,Z4077⟩,⟨Z714,(R u98 Z1828 98),(R Z3198 u190 190),Z714⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2112 u97 97) u109 109),(R Z3900 u23 23),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z287,Z1248,(R u34 (R u18 Z2561 18) 34),Z4014⟩,⟨Z539,Z1534,(R Z2938 u185 185),(R Z4127 u109 109)⟩,⟨(R u95 Z758 95),(R u34 Z1916 34),(R u63 Z3266 63),(R u95 Z758 95)⟩,⟨(R u18 Z971 18),(R Z2191 u171 171),(R Z3922 u23 23),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1069,(R Z2297 u173 173),(R Z3951 u109 109)⟩,⟨Z347,(R (R Z1363 u31 31) u155 155),(R Z2697 u114 114),(R (R Z4040 u91 91) u109 109)⟩,⟨Z608,Z1649,(R u63 Z3023 63),Z4154⟩,⟨Z794,Z2025,Z3525,Z794⟩⟩,⟨⟨Z176,Z1156,(R (R Z2379 u109 109) u126 126),Z3972⟩,⟨(R u1 Z423 1),Z1437,Z2755,Z4060⟩,⟨Z645,Z1780,(R (R (R Z3122 u108 108) u123 123) u128 128),Z645⟩,⟨Z820,Z2055,Z3767,Z820⟩⟩,⟨⟨(R u65 Z227 65),Z1217,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3996⟩,⟨Z498,(R Z1498 u125 125),Z2897,Z4097⟩,⟨Z720,(R u98 Z1841 98),(R Z3202 u190 190),Z720⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3907,(R u82 Z906 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1271,Z2624,(R Z4019 u23 23)⟩,⟨Z547,(R u127 (R u95 Z1583 95) 127),Z2958,(R Z4131 u109 109)⟩,⟨Z777,(R u98 Z1937 98),(R u63 Z3270 63),Z777⟩,⟨(R u82 Z1000 82),Z2211,Z3929,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1082 18),Z2329,Z3957⟩,⟨Z391,Z1394,Z2710,(R Z4045 u91 91)⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1668 1) 34),(R u63 Z3030 63),Z4158⟩,⟨Z804,(R u103 Z2040 103),Z3635,Z804⟩⟩,⟨⟨(R Z190 u66 66),(R u95 Z1169 95),(R u63 Z2392 63),Z3977⟩,⟨(R u65 Z441 65),(R Z1441 u91 91),Z2789,(R Z4064 u126 126)⟩,⟨(R Z667 u109 109),(R u103 Z1791 103),(R u63 Z3127 63),(R Z667 u109 109)⟩,⟨Z828,Z2070,Z3823,Z828⟩⟩,⟨⟨(R u65 Z237 65),Z1225,Z2499,Z4000⟩,⟨Z518,Z1503,(R Z2908 u119 119),Z4118⟩,⟨Z724,(R u103 Z1881 103),(R u63 Z3237 63),Z724⟩,⟨Z917,(R u98 Z2151 98),Z3913,Z917⟩⟩,⟨⟨Z328,(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R Z4025 u23 23)⟩,⟨(R Z561 u91 91),(R u127 (R u95 Z1595 95) 127),(R Z2962 u123 123),Z4136⟩,⟨Z781,(R u98 Z1944 98),(R u63 Z3274 63),Z781⟩,⟨(R u82 Z1010 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3935,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1108 82),Z2333,Z3962⟩,⟨Z401,Z1401,Z2736,(R (R Z4049 u91 91) u126 126)⟩,⟨Z621,(R u98 Z1736 98),(R u63 Z3037 63),Z4162⟩,⟨Z812,(R u103 Z2044 103),Z3651,Z812⟩⟩,⟨⟨(R u1 Z205 1),Z1196,Z2435,(R Z3981 u23 23)⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u157 157),(R u63 Z2808 63),Z4073⟩,⟨(R Z695 u142 142),(R u34 Z1800 34),(R u63 Z3137 63),(R Z695 u142 142)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2093,Z3895,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z262,Z1234,(R (R Z2538 u97 97) u114 114),Z4009⟩,⟨Z525,Z1515,Z2922,Z4122⟩,⟨(R (R Z748 u31 31) u143 143),(R (R Z1903 u97 97) u109 109),(R u63 Z3242 63),(R (R Z748 u31 31) u143 143)⟩,⟨Z962,(R Z2166 u108 108),(R Z3917 u126 126),Z962⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1323 82),Z2678,(R Z4030 u23 23)⟩,⟨(R Z588 u140 140),(R (R Z1628 u31 31) u160 160),Z2971,(R Z4140 u126 126)⟩,⟨Z785,(R u103 Z1985 103),Z3327,Z785⟩,⟨Z1032,Z2229,(R Z3939 u126 126),Z1032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
