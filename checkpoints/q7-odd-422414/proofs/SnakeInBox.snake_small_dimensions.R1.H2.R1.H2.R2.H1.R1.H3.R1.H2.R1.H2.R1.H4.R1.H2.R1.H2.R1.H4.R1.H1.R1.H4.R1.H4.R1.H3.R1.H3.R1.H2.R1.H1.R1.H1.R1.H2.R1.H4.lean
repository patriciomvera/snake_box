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
private def s2360860 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 114362766901390) (lf 1015843) (lf 9518817198302440800262)) (node (lf 14429642887) (lf 14832803997) (lf 131956831289446) (lf 14429642887)) (node (lf 1482925) (lf 7449960551) (lf 1482925) (lf 1482925)) (node (lf 136901614280857) (lf 8658067521) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 84122371432583) (lf 132505178579089) (lf 548918) (lf 84122371432583)) (node (lf 10537361555) (lf 63229100089443) (lf 10537361555) (lf 10537361555)) (node (lf 32438747504683) (lf 134156727894194) (lf 32438747504683) (lf 32438747504683)) (node (lf 576496490458316832) (lf 9664151568) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 9731956875) (lf 1089988771796639890) (lf 16241279034) (lf 9731956875)) (node (lf 87971266216078) (lf 1908841) (lf 87971266216078) (lf 87971266216078)) (node (lf 35737416622125) (lf 7986896951) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430036103) (lf 117657945423896) (lf 14430036103) (lf 14430036103))) (node (node (lf 14161436819) (lf 118211594469526) (lf 123159664394326) (lf 14161436819)) (node (lf 15100813457) (lf 130307900334283) (lf 15100813457) (lf 15100813457)) (node (lf 12416622771) (lf 8255266875) (lf 12416622771) (lf 12416622771)) (node (lf 13758980235) (lf 128653330300956) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 1335435) (lf 1712209) (lf 524334) (lf 1335435)) (node (lf 101715094462613) (lf 1008927826794610844) (lf 131957099724906) (lf 101715094462613)) (node (lf 127004935774343) (lf 132507057856689) (lf 127004935774343) (lf 127004935774343)) (node (lf 32439015923739) (lf 8657838145) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 10403045515) (lf 132506252353681) (lf 15704342582) (lf 10403045515)) (node (lf 86322065875085) (lf 133056343859362) (lf 86322065875085) (lf 86322065875085)) (node (lf 11879686315) (lf 68727597867123) (lf 11879686315) (lf 11879686315)) (node (lf 614467) (lf 126453501706256) (lf 614467) (lf 614467))) (node (node (lf 1187983) (lf 16443482325) (lf 15033172032) (lf 1187983)) (node (lf 35736342732817) (lf 132506789404841) (lf 35736342732817) (lf 35736342732817)) (node (lf 62125695688721) (lf 2039929) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027399367) (lf 131951596797976) (lf 14027399367) (lf 14027399367))) (node (node (lf 99516339658901) (lf 66526963769369) (lf 133055269191766) (lf 99516339658901)) (node (lf 417827) (lf 129207784521898) (lf 417827) (lf 417827)) (node (lf 16443220149) (lf 4722929499901061201980) (lf 16443220149) (lf 16443220149)) (node (lf 15772246155) (lf 10469998620) (lf 15772246155) (lf 15772246155)))) (node (node (node (lf 13355786375) (lf 15101206729) (lf 15435874350) (lf 13355786375)) (node (lf 720660063086346376) (lf 4722803383716721393696) (lf 133057014022256) (lf 720660063086346376)) (node (lf 15637749927) (lf 132506722107568) (lf 15637749927) (lf 15637749927)) (node (lf 1548349) (lf 3326245) (lf 1548349) (lf 1548349))) (node (node (lf 13624369291) (lf 133605092925651) (lf 1015862) (lf 13624369291)) (node (lf 8117414157133615939724) (lf 4353927054535982596166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992653) (lf 134706416484532) (lf 12684992653) (lf 12684992653)) (node (lf 1745097) (lf 136349106503696) (lf 1745097) (lf 1745097))) (node (node (lf 7674566190327676371080) (lf 4353854988144777773126) (lf 16241279040) (lf 7674566190327676371080)) (node (lf 53328528744465) (lf 136905372803241) (lf 53328528744465) (lf 53328528744465)) (node (lf 97318323159184) (lf 16712106168) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027399305) (lf 10940022812) (lf 14027399305) (lf 14027399305))) (node (node (lf 47832447000599) (lf 14765670554) (lf 126458870415456) (lf 47832447000599)) (node (lf 1466531) (lf 132507057873069) (lf 1466531) (lf 1466531)) (node (lf 531455546046693398) (lf 1007711) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 14832771277) (lf 1335360) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 11208417415) (lf 15101206673) (lf 16643981358) (lf 11208417415)) (node (lf 1269787) (lf 15101296848) (lf 16241361010) (lf 1269787)) (node (lf 12416524425) (lf 4501537042520552914994) (lf 12416524425) (lf 12416524425)) (node (lf 68723570860061) (lf 85771570872336) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 95117487743115) (lf 16309215443) (lf 15033172026) (lf 95117487743115)) (node (lf 1319055) (lf 127558852821190) (lf 1319055) (lf 1319055)) (node (lf 495422350444281870) (lf 8121147479) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 14430052551) (lf 10200924184) (lf 14430052551) (lf 14430052551))) (node (node (lf 12013723795) (lf 14430126278) (lf 15435874371) (lf 12013723795)) (node (lf 10805813393) (lf 1925227) (lf 10805813393) (lf 10805813393)) (node (lf 32439284424723) (lf 8389615723) (lf 32439284424723) (lf 32439284424723)) (node (lf 1679563) (lf 10469507100) (lf 1679563) (lf 1679563))) (node (node (lf 10268893319) (lf 68725987057693) (lf 136354475212896) (lf 10268893319)) (node (lf 1417379) (lf 131957301805228) (lf 1417379) (lf 1417379)) (node (lf 35737953558553) (lf 576527830432464990) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027415695) (lf 15704809578) (lf 14027415695) (lf 14027415695))))) (node (node (node (node (lf 1138823) (lf 13960298638) (lf 1335420) (lf 1138823)) (node (lf 963853893275631750) (lf 14832738461) (lf 133056342933606) (lf 963853893275631750)) (node (lf 98967590600866) (lf 7449960495) (lf 98967590600866) (lf 98967590600866)) (node (lf 136901614182553) (lf 8658034785) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 110511187435657) (lf 132506252353737) (lf 14362001462) (lf 110511187435657)) (node (lf 10537361547) (lf 106994141370980030466244642) (lf 10537361547) (lf 10537361547)) (node (lf 32438747488267) (lf 134156727763122) (lf 32438747488267) (lf 32438747488267)) (node (lf 576496490458251296) (lf 9664200720) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 9731956875) (lf 14832804051) (lf 16643981370) (lf 9731956875)) (node (lf 1318945) (lf 66528037642343) (lf 1318945) (lf 1318945)) (node (lf 35737416622121) (lf 7986798679) (lf 35737416622121) (lf 35737416622121)) (node (lf 15503777927) (lf 123155503644696) (lf 15503777927) (lf 15503777927))) (node (node (lf 7748434236364146507923) (lf 66526963769431) (lf 126458199326806) (lf 7748434236364146507923)) (node (lf 88521223381137) (lf 129758144512202) (lf 88521223381137) (lf 88521223381137)) (node (lf 16443154611) (lf 68727732084797) (lf 16443154611) (lf 16443154611)) (node (lf 1925323) (lf 131951865233436) (lf 1925323) (lf 1925323)))) (node (node (node (lf 1335443) (lf 15101206733) (lf 548910) (lf 1335443)) (node (lf 101715094462601) (lf 6510338135) (lf 133056611369066) (lf 101715094462601)) (node (lf 92370185240710) (lf 132506990739664) (lf 92370185240710) (lf 92370185240710)) (node (lf 549472143847866410) (lf 3162371) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 11476787339) (lf 8855446076609772716176) (lf 16107044918) (lf 11476787339)) (node (lf 6936696433977169445004) (lf 133056612294818) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 136905641320661) (lf 15906218155) (lf 15906218155)) (node (lf 680003) (lf 128652524994576) (lf 680003) (lf 680003))) (node (node (lf 1171595) (lf 16443416725) (lf 15435874368) (lf 1171595)) (node (lf 53328528777233) (lf 136904835915977) (lf 53328528777233) (lf 53328528777233)) (node (lf 62126769446929) (lf 4722911483303528562776) (lf 62126769446929) (lf 62126769446929)) (node (lf 15638012103) (lf 133051108442136) (lf 15638012103) (lf 15638012103))) (node (node (lf 117108525703317) (lf 14832787659) (lf 136353804124246) (lf 117108525703317)) (node (lf 811043) (lf 1941613) (lf 811043) (lf 811043)) (node (lf 16443154581) (lf 1056891) (lf 16443154581) (lf 16443154581)) (node (lf 14027432139) (lf 1335342) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 10134610055) (lf 16174948553) (lf 15704342574) (lf 10134610055)) (node (lf 828750302635278484) (lf 4722803383716721328160) (lf 136355548954736) (lf 828750302635278484)) (node (lf 12416589993) (lf 1085497268139327664) (lf 12416589993) (lf 12416589993)) (node (lf 35738222026805) (lf 3342691) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 13624500363) (lf 16309199059) (lf 524346) (lf 13624500363)) (node (lf 1319067) (lf 4353927054535982596134) (lf 1319067) (lf 1319067)) (node (lf 26941189349415) (lf 136355885252788) (lf 26941189349415) (lf 26941189349415)) (node (lf 1745101) (lf 9664692240) (lf 1745101) (lf 1745101))) (node (node (lf 7674638256168252850316) (lf 4353854988144777773078) (lf 16643981376) (lf 7674638256168252850316)) (node (lf 53330676293657) (lf 1080992019110232232) (lf 53330676293657) (lf 53330676293657)) (node (lf 131953275011240) (lf 136905574121656) (lf 131953275011240) (lf 131953275011240)) (node (lf 15638012041) (lf 10469359644) (lf 15638012041) (lf 15638012041))) (node (node (lf 47832446984199) (lf 14765605018) (lf 128657893703776) (lf 47832446984199)) (node (lf 1859747) (lf 130307900154029) (lf 1859747) (lf 1859747)) (node (lf 531455546046595094) (lf 974959) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 15906513101) (lf 14362632278) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13355901063) (lf 16174948497) (lf 1015854) (lf 13355901063)) (node (lf 10537361555) (lf 15101296800) (lf 16644014200) (lf 10537361555)) (node (lf 15637881001) (lf 4501537041969656250418) (lf 15637881001) (lf 15637881001)) (node (lf 68723839311901) (lf 10939924496) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 95118293082253) (lf 14430134419) (lf 15435874362) (lf 95118293082253)) (node (lf 10403111055) (lf 127558852821158) (lf 10403111055) (lf 10403111055)) (node (lf 495422350444249102) (lf 8121147447) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 15503794375) (lf 10200989720) (lf 15503794375) (lf 15503794375))) (node (node (lf 14161207443) (lf 118211594469526) (lf 15704342595) (lf 14161207443)) (node (lf 15100813469) (lf 4501501009324950700106) (lf 15100813469) (lf 15100813469)) (node (lf 63225878470707) (lf 8389615675) (lf 63225878470707) (lf 63225878470707)) (node (lf 15772262603) (lf 117658213859356) (lf 15772262603) (lf 15772262603))) (node (node (lf 14429659287) (lf 15101305045) (lf 15033401440) (lf 14429659287)) (node (lf 1482915) (lf 7584211051) (lf 1482915) (lf 1482915)) (node (lf 66524816023607) (lf 8658067577) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027382927) (lf 16107462768) (lf 14027382927) (lf 14027382927))))) (node (node (node (node (lf 1335431) (lf 13960265870) (lf 442414) (lf 1335431)) (node (lf 1253401) (lf 123709890928797) (lf 136354877866086) (lf 1253401)) (node (lf 1368103) (lf 7449927727) (lf 1368103) (lf 1368103)) (node (lf 101716906541208) (lf 8658034753) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 900812294115631238) (lf 123709085524113) (lf 15033172022) (lf 900812294115631238)) (node (lf 1269907) (lf 133606435250403) (lf 1269907) (lf 1269907)) (node (lf 58827831894059) (lf 133605831098546) (lf 58827831894059) (lf 58827831894059)) (node (lf 576496490189815840) (lf 117657408552976) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 9731956871) (lf 16443416787) (lf 1015866) (lf 9731956871)) (node (lf 35736342732825) (lf 136905372803303) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737416622097) (lf 7986798647) (lf 35737416622097) (lf 35737416622097)) (node (lf 127008023044231) (lf 126454038577176) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 86321931657363) (lf 53332287348761) (lf 128657222615126) (lf 86321931657363)) (node (lf 123705863938201) (lf 129758144512170) (lf 123705863938201) (lf 123705863938201)) (node (lf 12685090997) (lf 68727329366109) (lf 12685090997) (lf 12685090997)) (node (lf 1663115) (lf 133051376877596) (lf 1663115) (lf 1663115)))) (node (node (node (lf 89070240874630) (lf 16174948557) (lf 14362001454) (lf 89070240874630)) (node (lf 101715631349897) (lf 1843297) (lf 136355146301546) (lf 101715631349897)) (node (lf 11879653543) (lf 132506990739632) (lf 11879653543) (lf 11879653543)) (node (lf 549472143847866394) (lf 3350935) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 13624270987) (lf 1728595) (lf 16241279030) (lf 13624270987)) (node (lf 8117288054694580748428) (lf 827491) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 136905641320629) (lf 12685025453) (lf 12685025453)) (node (lf 811075) (lf 131951059927056) (lf 811075) (lf 811075))) (node (node (lf 1171591) (lf 1761367) (lf 15704342592) (lf 1171591)) (node (lf 53330676293661) (lf 136904835915945) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030833297) (lf 4722911483303528431672) (lf 132503030833297) (lf 132503030833297)) (node (lf 13490512009) (lf 136349643374616) (lf 13490512009) (lf 13490512009))) (node (node (lf 954862087519248530) (lf 14161633435) (lf 14362312790) (lf 954862087519248530)) (node (lf 1368227) (lf 68727060930667) (lf 1368227) (lf 1368227)) (node (lf 65424633258023) (lf 1056887) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832738507) (lf 1335350) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 11208351879) (lf 14027399313) (lf 16107044910) (lf 11208351879)) (node (lf 828750302635278472) (lf 4722803383716452892704) (lf 16107143280) (lf 828750302635278472)) (node (lf 11879653513) (lf 1990771) (lf 11879653513) (lf 11879653513)) (node (lf 35738222026781) (lf 3187075) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7453250302387237781643) (lf 14295916691) (lf 548922) (lf 7453250302387237781643)) (node (lf 10805764239) (lf 4353927053985891008550) (lf 10805764239) (lf 10805764239)) (node (lf 61026184060967) (lf 8121147507) (lf 61026184060967) (lf 61026184060967)) (node (lf 14228750536) (lf 85772107743256) (lf 14228750536) (lf 14228750536))) (node (node (lf 7674638256168252850312) (lf 4353854987594686316566) (lf 1015872) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 1117020816129196200) (lf 53330676293649) (lf 53330676293649)) (node (lf 1466419) (lf 16712007864) (lf 1466419) (lf 1466419)) (node (lf 1044949476249747592) (lf 10469425180) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 10268893331) (lf 14094516378) (lf 131956428636256) (lf 10268893331)) (node (lf 10773348927599370633250) (lf 132507057627309) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 531454995955236886) (lf 974943) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15906611405) (lf 15033720928) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13356032135) (lf 132506252353741) (lf 475190) (lf 13356032135)) (node (lf 10537361547) (lf 15101198496) (lf 10537361547) (lf 10537361547)) (node (lf 15637749897) (lf 134706483716307) (lf 15637749897) (lf 15637749897)) (node (lf 12685050028) (lf 9664053264) (lf 12685050028) (lf 12685050028))) (node (node (lf 918828891648401546) (lf 133605092909203) (lf 15704342586) (lf 918828891648401546)) (node (lf 1269911) (lf 127558852591782) (lf 1269911) (lf 1269911)) (node (lf 495421800352890894) (lf 7986896999) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 13490512007) (lf 10201022488) (lf 13490512007) (lf 13490512007))) (node (node (lf 12013756563) (lf 14430126230) (lf 16107044931) (lf 12013756563)) (node (lf 10805780625) (lf 4501501009324950503466) (lf 10805780625) (lf 10805780625)) (node (lf 98968060313746) (lf 8255332459) (lf 98968060313746) (lf 98968060313746)) (node (lf 13758980235) (lf 123155772080156) (lf 13758980235) (lf 13758980235))) (node (node (lf 118207768879239) (lf 15101305037) (lf 1015909) (lf 118207768879239)) (node (lf 1417385) (lf 7584211047) (lf 1417385) (lf 1417385)) (node (lf 66524279136281) (lf 8658067569) (lf 66524279136281) (lf 66524279136281)) (node (lf 13624729743) (lf 16241680498) (lf 13624729743) (lf 13624729743))))) (node (node (node (node (lf 1204363) (lf 13557612686) (lf 475182) (lf 1204363)) (node (lf 84122774184073) (lf 123709890863261) (lf 15436054630) (lf 84122774184073)) (node (lf 56628540203047) (lf 132507057856721) (lf 56628540203047) (lf 56628540203047)) (node (lf 136351858458792) (lf 8657969217) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 900812294652502150) (lf 132505178546321) (lf 15435874358) (lf 900812294652502150)) (node (lf 1269899) (lf 128658297348258) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 2007157) (lf 94569476931722) (lf 94569476931722)) (node (lf 581699) (lf 123154966773776) (lf 581699) (lf 581699))) (node (node (lf 9731956871) (lf 14295916693) (lf 14362001472) (lf 9731956871)) (node (lf 53328528777241) (lf 132506789404873) (lf 53328528777241) (lf 53328528777241)) (node (lf 62126769446959) (lf 7986667575) (lf 62126769446959) (lf 62126769446959)) (node (lf 1035945575462789254) (lf 128653061865496) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 99516071190675) (lf 66526426882073) (lf 131955757547606) (lf 99516071190675)) (node (lf 123705863905425) (lf 129758144315562) (lf 123705863905425) (lf 123705863905425)) (node (lf 16443187381) (lf 4722929499901061333084) (lf 16443187381) (lf 16443187381)) (node (lf 15772246155) (lf 136349911810076) (lf 15772246155) (lf 15772246155)))) (node (node (node (lf 11208302727) (lf 14027432081) (lf 15033172014) (lf 11208302727)) (node (lf 6789122479188201341064) (lf 4722803383716721393744) (lf 15704490090) (lf 6789122479188201341064)) (node (lf 12416524455) (lf 132506990543024) (lf 12416524455) (lf 12416524455)) (node (lf 549472143847800858) (lf 3178789) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 11476885643) (lf 14430150867) (lf 16643981366) (lf 11476885643)) (node (lf 8117414157133615939732) (lf 1892455) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 134706483601589) (lf 15906250925) (lf 15906250925)) (node (lf 1679561) (lf 133050571571216) (lf 1679561) (lf 1679561))) (node (node (lf 6493974569610265067656) (lf 48934106587207) (lf 16107044928) (lf 6493974569610265067656)) (node (lf 35736342700049) (lf 136905372803273) (lf 35736342700049) (lf 35736342700049)) (node (lf 132503030800529) (lf 16712106216) (lf 132503030800529) (lf 132503030800529)) (node (lf 15638077641) (lf 10201563160) (lf 15638077641) (lf 15638077641))) (node (node (lf 1237015) (lf 14765670602) (lf 15033213024) (lf 1237015)) (node (lf 1400995) (lf 132507057873101) (lf 1400995) (lf 1400995)) (node (lf 531455546046693414) (lf 1056863) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 15906480331) (lf 1335354) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 13355835527) (lf 16175079633) (lf 16241279022) (lf 13355835527)) (node (lf 828750302635262088) (lf 123709890896033) (lf 136355683172466) (lf 828750302635262088)) (node (lf 15637815465) (lf 4501537042520553046098) (lf 15637815465) (lf 15637815465)) (node (lf 68723839311931) (lf 83572547584016) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 86321394720907) (lf 133604958691475) (lf 14362001466) (lf 86321394720907)) (node (lf 1319063) (lf 128108608643271) (lf 1319063) (lf 1319063)) (node (lf 495422350444281894) (lf 8121147495) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 1630279) (lf 10939990040) (lf 1630279) (lf 1630279))) (node (node (lf 10403111059) (lf 118211661586583) (lf 14362001475) (lf 10403111059)) (node (lf 10805813401) (lf 1117024664621220008) (lf 10805813401) (lf 10805813401)) (node (lf 32439284441139) (lf 8389615731) (lf 32439284441139) (lf 32439284441139)) (node (lf 1663051) (lf 10469457948) (lf 1663051) (lf 1663051))) (node (node (lf 118207768879251) (lf 1810525) (lf 133055940280416) (lf 118207768879251)) (node (lf 1384611) (lf 130307833036972) (lf 1384611) (lf 1384611)) (node (lf 1515577) (lf 909407) (lf 1515577) (lf 1515577)) (node (lf 14027415751) (lf 15436374118) (lf 14027415751) (lf 14027415751)))) (node (node (node (lf 7305658333200028598407) (lf 123709085556881) (lf 524342) (lf 7305658333200028598407)) (node (lf 1286299) (lf 1859683) (lf 1286299) (lf 1286299)) (node (lf 1400875) (lf 134156727894226) (lf 1400875) (lf 1400875)) (node (lf 576496490458316848) (lf 9664118800) (lf 576496490458316848) (lf 576496490458316848))) (node (node (lf 1171471) (lf 16309182611) (lf 16107044922) (lf 1171471)) (node (lf 1237135) (lf 127008761233574) (lf 1237135) (lf 1237135)) (node (lf 1450033) (lf 7986896983) (lf 1450033) (lf 1450033)) (node (lf 15503909063) (lf 10201071640) (lf 15503909063) (lf 15503909063))) (node (node (lf 14161240211) (lf 14430027926) (lf 1015875) (lf 14161240211)) (node (lf 15100813465) (lf 4501501008774590709802) (lf 15100813465) (lf 15100813465)) (node (lf 133052988022946) (lf 8255332411) (lf 133052988022946) (lf 133052988022946)) (node (lf 15772262603) (lf 126454307012636) (lf 15772262603) (lf 15772262603))) (node (node (lf 14429642899) (lf 15101304989) (lf 128658296356966) (lf 14429642899)) (node (lf 1482921) (lf 7584210991) (lf 1482921) (lf 1482921)) (node (lf 66524816023577) (lf 8658067553) (lf 66524816023577) (lf 66524816023577)) (node (lf 13960298694) (lf 16644333688) (lf 13960298694) (lf 13960298694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12760a4814b0811 0x12741ce81470745 0x81c0e48202893b 0xac619b82b0893f) (w 0x128624082ff0821 0x128417e83050829 0x128e0a281a48943 0x692252c1070569)) (q (w 0xa9415c44a78296 0x12ae0bd816e8953 0xb5a256c1e304dd 0x4c10244af8222) (w 0x6d40ee800c8963 0x6d2259c1b90382 0xa5225ac20f042a 0xc7417144b78412))) (q (q (w 0x12ee0a381a48973 0x97a25ec2c10695 0xc0424044bf80fa 0xce420644c185f6) (w 0xd1c21744c38832 0xcec21143398672 0x109a19cc33908d6 0x1212262c3370676)) (q (w 0x1316262842f068a 0x67a263c1250271 0x8340da44c9832e 0x5840ae44cb8392) (w 0x133e0cb81a0899b 0x32268c2170539 0x88c14e44d387e6 0x284051800c89ab)))) (q (q (q (w 0x13661c0847a89af 0x3226dc4030019 0xfd400644dd87e2 0xfbe1f7800c87eb) (w 0x7fa26fc2110369 0x9f426f44e1837e 0x138e02583f489bf 0xa2c1f9804b0019)) (q (w 0x5dc0b943f389c6 0x1124145844689cb 0x103c145840c89cf 0x13ae10581b489d3) (w 0x13b605280a70019 0x11aa1f6c3ed0019 0x13be223842302f6 0x1094224817b08f1))) (q (q (w 0x13ce1ab836889e3 0xe42201c4030205 0x81a1c6c0f5071a 0xa2c21b439184ae) (w 0x8ec12e44f58872 0x13e602584dc89ef 0x13ee212833b08f1 0xb9227ec05d0019)) (q (w 0x29400644ff854a 0xe041bd84528a03 0x119c16284628a07 0x141e0f2826e8a0b) (w 0x14260cb819507d1 0x142e1e9819b0835 0xc42286c3eb0019 0x44418844cb8996))))) (q (q (q (q (w 0xbf4244450f821a 0xc0c20a45118602 0xbec20945138912 0x1062289c51305fe) (w 0x11ca28ac40d04c6 0x146620785178606 0x146e10982c703a9 0x8aa28ec1f305f1)) (q (w 0x812115c1b10366 0x66c0d0451f8386 0x148e1b784a28a43 0xc4418681f305ed) (w 0x3f408081868a4b 0x149e0898150830f 0xb72294c0d50a45 0x1fc00642dd85da))) (q (q (w 0x56c0ba42ed8102 0xe3c1ca838a82eb 0x68a000c0f50002 0x7240e340f58336) (w 0xe3e00d82048717 0x5ca1cac0a507e9 0x5e40b9452b82fa 0x81c1c582028a5b)) (q (w 0x14be12182888717 0x133a298c13f0345 0xf32299c17906de 0x102229ac17902f6) (w 0x6d229bc40502f6 0x15c00645398426 0x41c09e453b8026 0x139c0bc83c0827b)))) (q (q (q (w 0xaa607982a88a7b 0x14fe017803105d1 0xba22a0c1e3040d 0x6922a1c02b005a) (w 0x6540d0454582f6 0x56c0b7454786de 0x152601f813882df 0x9022a5c15b0635)) (q (w 0x3741d2454d848a 0x137e13d84de8a9f 0xa622a8c29b053a 0x1342864553842e) (w 0x155e0f182748aab 0xeb2253c36f094d 0x51c2acc415028a 0x156624e85588ab7))) (q (q (w 0x114a2aec0b90539 0x66422a417d82fa 0x6e412f455f831e 0x158e11c82748ac3) (w 0x13aa2b2c1bf040d 0xa410144eb8422 0x15a613e81b48acf 0x7fa2b5c19907b1)) (q (w 0x13427c456d8372 0x15be02b825c89f3 0x85c22782dd08a9 0x4941bb8371040a) (w 0xb76219844d0812 0xb522afc3710abd 0x15c6185830f022e 0x157a2b9c0b30535)))))) (q (q (q (q (q (w 0x157e1ec84330132 0x11342af81250811 0x9822afc43303c6 0x27c2af45758382) (w 0x8ec259825e8abf 0x12ce12e83f1045e 0x14ae03883750a55 0x14ac22984e506a9)) (q (w 0x6ec0e5844b020e 0x9ec14b81b5040a 0xb7214bc07106ea 0x139c0f181d703ee) (w 0xefc14b82990966 0x30406f8409083e 0x764259844709ce 0x7e42ae42978abe))) (q (q (w 0x8ec27c42dd852e 0xb7427382610967 0x9c214bc29703fa 0xbac1b342dd83da) (w 0x96e135825a89cb 0x81c275823509f1 0x14ae14b826f03fe 0x98411d84f9040d)) (q (w 0x14ae14b852b09ce 0x6d22afc4eb03fd 0x9ec2af45778486 0xa5c295825f09ce) (w 0xd540b383308a57 0x9ec2b4455f869e 0xa5c2ae82028ad3 0xa5c2b982728af3)))) (q (q (q (w 0x15f6117825c8af7 0x7c42bfc27b0369 0x14ac2bc81c90af6 0x7c42bb825c8af3) (w 0x9d22bbc1b904e6 0x13b42bb82030966 0x14ac14b83f10382 0xe4214bc57909ce)) (q (w 0xfc417681e50096 0x7940538275052e 0xbb614b83f105da 0xa6a1c8c1070565) (w 0x46c16944b3816e 0x12ca295c34f06a2 0x2f414b45798486 0xa7405b82968af7))) (q (q (w 0x9c4273827b09d6 0x139a2bdc2ed0af6 0x15ec13584b38966 0x12ca2bdc29705da) (w 0x80a259c29705da 0x13ac14b805b09f2 0xbb427384b304f6 0x6c10045818af6)) (q (w 0x9d2100c4ed0176 0x9ec27582010b02 0x139c14b83f10966 0x81a100c57b05da) (w 0xedc00640bb8176 0x55c0ac8000852f 0xdd416183908003 0x3dc006415786ee))))) (q (q (q (q (w 0x56611181b481ef 0xbb614e81f10535 0xe461bf838908a9 0x12c0608031040d) (w 0xfc611c825c876f 0x8cc1388249063d 0x139e0ca81a28967 0x13ac276c1e303fd)) (q (w 0x46c1a8457b836e 0xb7413a411b869e 0x160619a837885bb 0x160e0e781c90579) (w 0x14822c2c2a5063d 0xe140d045218702 0x16260fa82f68b0f 0x162e00881cd004d))) (q (q (w 0x5622c6c2c50621 0x4bc2c44159843a 0x159a2c4c3110616 0x12410245678062) (w 0x40c17882d68b1f 0x40a16bc32f0656 0x46c295816105e2 0xdec20d411b86a2)) (q (w 0x164e16482ba8b23 0x164a2cac35b06f1 0x42608182f90212 0xb5c15c801d0575) (w 0xc7c197810901fa 0xac216bc1b3054a 0x104420a84a10586 0x165e10482928b27)))) (q (q (q (w 0x6322ccc307069d 0x554203835b0332 0xfac26b83d30132 0x9bc124841b0646) (w 0x12841bc44d784ea 0x7a427e82708b37 0xfac18f83250492 0x97226bc4d705c2)) (q (w 0x7fa2cec2590036 0xa3a2cfc203002e 0x168e2cf85a18412 0x15d40e08013040d) (w 0x169e2ca84068b4b 0x168a2d4c3430836 0x10422d1c40f0516 0x167a2d4c28b0b52))) (q (q (w 0x14542d484a10b32 0x103c2ce840d0b46 0x9bc13b827b0492 0x13f226bc1e309ae) (w 0x924259826f0062 0xa9416b831f064a 0x46a16bc3eb09ae 0xcac18f8323054a)) (q (w 0xfac16b85910832 0xb5e1be83788237 0x71a26bc0490739 0x49a0e3c1ff0b3e) (w 0xbc09344fd8056 0x7d40f7826e8b47 0x62a08dc11b036a 0x8e40e345a9832e))))))) (q (q (q (q (q (q (w 0x8cc0da81ef03e6 0x8cc0da45ab8236 0x16be28a82908b5b 0xb3415d810f06a9) (w 0xb361a38404821f 0xbcc17485a304e5 0x8cc0da81ef03ea 0x16ac08d83eb054a)) (q (w 0xae425782be8237 0x168e162834e895f 0x10222d5c0150409 0x14ec12e45b181aa) (w 0x7c41f582030ace 0x6d416e81df04de 0x14ee1be841a85bb 0x101a2d9c5b10739))) (q (q (w 0xa2c2d345b586b6 0x104420683430942 0x16de0ed81c68b4f 0x103c2dcc1b509d6) (w 0x105429d82dd0b4e 0x58c19942dd8836 0x13f22d3c31f064a 0xb9c101830f0252)) (q (w 0x102227ec1db041a 0xfac27e45bb81a6 0xb7616e81b50236 0xa4a26bc0d509ad) (w 0x82410d839d0b62 0xb7412484ac89fb 0x49c080815c85bb 0xb9c13a802f00ba)))) (q (q (q (w 0xc8c08d83eb03c6 0x7ac14c42dd85ba 0x6fc12c43eb83da 0xa940f182e28b7b) (w 0xc2a16ec2dd0236 0xdfc20d45bf858a 0x17060bc81a486ff 0x42a153c0f3054d)) (q (w 0x3cc155410b81da 0x49e07781268557 0x5720afc0f102bd 0x3c4266415d81e2) (w 0x15560258554899b 0x146a075c0eb0545 0xffc28042a38376 0x14061a3837887ff))) (q (q (w 0x32084c0050211 0x3ec00640ed81da 0x3ce079800c81f7 0x32077c0ef0019) (w 0x3e400640f181e2 0xfde1fb800c81f3 0x321fec3fd0019 0xf4400643fb87f6)) (q (w 0xfe61fc800c87a3 0x40a006c39b0019 0x240814005800a 0x2e00581028013) (w 0x3ae15681ad01d5 0x12aa081c3810991 0x16b416e42ad8676 0x80c015850c8737))))) (q (q (q (q (w 0xb7411c85b88957 0xd42264c39b0366 0x70c257851b899a 0x91407783210aa6) (w 0xcc0da8243046e 0xb8c16e84ff07d6 0xfae264811b054a 0xc42257c30106f1)) (q (w 0xbdc09780fd05aa 0x12cc13d857285ab 0x13261f582a7036a 0x13fe004800501e1) (w 0xa622b9c1f5061d 0x65c0d1420b8416 0x16e61a284048b5b 0x82a2c8c5910831))) (q (q (w 0x1c4129420b84fa 0x82e10584c88b87 0x874264c53b0829 0xc922e3c2990b8b) (w 0xde22e4c321048a 0x4bc17b45cb8a26 0x9c22e6c30b0622 0x9ec119829b0166)) (q (w 0x142c0d145cf836a 0x174e19585a28ba3 0x14322eac2310b79 0x1428645d78386) (w 0x3022ecc0090016 0xb142c445db80de 0xb1429883108bbb 0x177e1b083788a63)))) (q (q (q (w 0x33c0d1809f0a15 0x30c07285d08bc3 0x15642f083b905da 0x7ac10e839d04e6) (w 0x172a072c27d043e 0x39414c421d86b2 0x3962e7827d0812 0x174c2c845598992)) (q (w 0x82c07281b50ab2 0xdec2ee84188ab3 0xfac29d841b082a 0x3942ac85c50416) (w 0x3942e385588417 0xd041bc40e58416 0x66c1b4420b880a 0x14ee09582f887d7))) (q (q (w 0x1716171855985d2 0x154a2e3c0cf0349 0xb428645cf8afe 0x94611682508bc3) (w 0x3d620d80c301e9 0x9742ce80570a19 0x8bc13782710062 0x17961ae83788bc7)) (q (w 0x864204849d01e9 0xa6c14c80db07a6 0x143207ac4150afe 0x15fe13685670b3e) (w 0x143207ac5cf01e9 0x10122e7c0a7014a 0xcf41bc45e78682 0x17160f185c48bd3)))))) (q (q (q (q (q (w 0x17ae203815b0809 0xc6a2f6c07b04b9 0xca41b3431b853e 0x17be16382b886cf) (w 0x17c60e581c90615 0xb8a2f9c2a50b4d 0x27c13945f5854a 0xbbc0ef82e28bef)) (q (w 0x8ec051850c8bf3 0xd322fdc26f04e6 0x6408545378a6e 0x17fe05185628bfb) (w 0x46c09581af05f1 0x180615285f505d2 0x97a301c16302b9 0x1dc28641c5838a))) (q (q (w 0x194031407780fa 0x9cc02f824080fb 0x180413585f28c0b 0x6bc16385cc8c0f) (w 0x144c1ae85808c13 0xb3c2af45818826 0x682306c1b10c17 0xa040da460f82ee)) (q (w 0xb2c2af42838506 0xf4c14082830c23 0x14ea309c409019a 0x14ee17182e903ea) (w 0x97a298c5970a61 0x72c2af45978102 0x7ac17b830c8c2b 0x9cc07e810d0a1e)))) (q (q (q (w 0xaec00e85cf0216 0xb6a17bc2c50572 0x8b40eb831706ca 0xf4c04f827104e6) (w 0x7408542db84f2 0x157a00ec2bb0572 0xd9616285a3048a 0x6d2087c10f0039)) (q (w 0xbc09345cf859e 0xbce17182e905e6 0xb142d182490abd 0x1866177830a8c2f) (w 0x9ba30dc1130bb1 0x28413846058c0a 0x784286823b0143 0x73c2af461d8bf6))) (q (q (w 0x5a4198461f8362 0x6c40d980f482d3 0x18660ac86188663 0x43a2dcc5b90821) (w 0x65c2984621854a 0xbd617a85d88c47 0x572312c2cd0819 0x6d20b0c16100ba)) (q (w 0xec027462783e2 0xc44178861a8c53 0x6cc302461b8616 0xadc315c5c50a76) (w 0x78c0e381ff058a 0x144c16284108c5b 0xae2317c4130602 0x4ac0934631837e))))) (q (q (q (q (w 0x704258825e8c67 0xc0431884108963 0x18d620982ab0c5e 0x143231bc2450369) (w 0x81a31cc0470086 0x179231dc1e3017e 0x18ec2f2c4130c6a 0x179c20681bf04be)) (q (w 0x9142564635882e 0xd3c2af863d8492 0x78c0ff81bb0c5a 0x170e13285c28abf) (w 0xd3c31c82b7040d 0x91411a822b0b8a 0x12b430283650366 0x157c10482930c26))) (q (q (w 0x103c31a824d03c6 0x104c1ae820a8457 0x82c317810e8417 0x82e20b822b0556) (w 0x8ae101802b024d 0x16640da82490bc5 0x8ac0f9851d0c3e 0x78c17182e90256)) (q (w 0x105c2f3840d0bca 0x7fc0d886148457 0x16622afc1e3038e 0x187c28e81b50c7a) (w 0xba4095855f03e6 0x147615481e305c6 0x1474209835d095d 0x1044154822b049a)))) (q (q (q (w 0x82e20b85e70416 0x138425885e10409 0x78c315422b837e 0x157e14182728a3b) (w 0x6fc115805b04bd 0xac101422b8b7a 0x16660f382e90057 0x17960df863b04bd)) (q (w 0x80c14884d70811 0xd9a302c5a10bcf 0xb8c175841b06ae 0x82c20c85e50552) (w 0x1812175c1e3082e 0x103c175851503c6 0x1dc1dc42eb8416 0x15fa03bc26904be))) (q (q (w 0x78c256827300be 0x824147840e86cf 0xc085457f8456 0xafc088857f00ee) (w 0x106420781bf0c62 0x1de17582ab0416 0x12f22bfc3350b95 0xcd420d85cd0652)) (q (w 0x105c2f381d90b02 0x13ce19484f2897b 0x1dc28a85a10979 0xbac1058419081e) (w 0x12f6257841080ef 0xbac209835d00ee 0x105c1058419066a 0x82e0dc82dc80ef)))))))) (q (q (q (q (q (q (q (w 0x143416e82370369 0x6d2175c1c30376 0xe7410782150baa 0x180219ac5b10456) (w 0x874209435d83c6 0x160611f8638843b 0x106c1ac835d0825 0x82419a82928bcb)) (q (w 0xd742e586250456 0x79c10143358bca 0x180631c850d0bcf 0x1816118832b063d) (w 0x1802105c20b04b1 0x18e410a8205037a 0x184e03a80908c03 0x1804101820f0735))) (q (q (w 0x166a30ac1e30c72 0x106c19a85b50b72 0xc2a19ac40f00ee 0x83429c459b83de) (w 0x16f418e86308a73 0x17322dcc2c50b46 0x187e0da8213059e 0xb9c10684b10955)) (q (w 0x8f4118811b036a 0x84c2b6411b8416 0x15b611e825c8957 0x12be2098359095d) (w 0x16da310c2c50c41 0xcb430d45b7835e 0xbd230dc34f06aa 0xc442e6832d0226)))) (q (q (q (w 0xb142d183550616 0x104c1ac84bd05eb 0xb3c0f3811a8c57 0x8f4258861b0a1a) (w 0x82c11885390416 0xd642dc84bc8c5b 0x12f620c862d0826 0x12f2316c0590999)) (q (w 0x104420d8405068a 0xe6a25ec4190b72 0x18842db861b059e 0x1034166841b0c56) (w 0x103c27e8419097a 0xc421cdc33500ee 0x5415f44bd8226 0x8c416e40158a1a))) (q (q (w 0x8c429c44fd836a 0x13f22dcc5bd0456 0x7fa08dc11b03b6 0x6e425882050bc2) (w 0x8f408d84fd8426 0x104419b84af0416 0x7bc16a411b8b72 0x46e08d841a8417)) (q (w 0xbac11b80150409 0xa942fc8599036a 0x78c0e3401585ba 0x14542d08015046f) (w 0x166c2e640158692 0xc9c18f82b7047b 0x102426b82030a6e 0xe742c781b704a2))))) (q (q (q (q (w 0x130c20682910b62 0x94600a83490a2a 0x9440e3820b0ae1 0x14542d080150692) (w 0xd242d740158692 0x19c30941c78236 0x132c178814f0bb2 0x180427681cb0be2)) (q (w 0x8c06182130362 0x16c41ce85bb0772 0x169c2c0820480cf 0x19c2e682a70396) (w 0xe741dc80230546 0x6c40d785b10b76 0x46c00a81c70426 0xd2419a8077081e))) (q (q (w 0x83430f40158736 0x17a2033c5d305ea 0x171203bc51306ae 0x4c0e282a905e6) (w 0x9cc2fd81c1040e 0x18740da411b83c6 0x97c15f81cf0032 0x6fc31885e30456)) (q (w 0x46c15580770822 0x106c13c83d304ee 0x1de20b840f002a 0x103a08dc1c3040d) (w 0x9dc1b38209052a 0xd5c2e541c5802a 0x13f40da41c7867e 0x9c403b822f0476)))) (q (q (q (w 0xf4c04f827303b2 0x5420d827704f2 0x17ac18c4077881e 0xd5c17b84190652) (w 0x10340e3833f0556 0x78c138822d00ee 0x105c13b809f04e6 0x106c00a827907a6)) (q (w 0xc0416d41c7881e 0x78c20983570542 0x9e41e9809f04e6 0x82e207801504ee) (w 0xcfc10581c70821 0x106c20b8077081a 0x8e404f827080ef 0x1dc13c83d304ee))) (q (q (w 0x71e20780150836 0x8fc050420b8c4a 0xb1c2d582bc8143 0x14340da81c30426) (w 0x9c40f281d90466 0x1554102422b84e6 0x8ac051850d0386 0x28410581c5043a)) (q (w 0x106c13c83d300ee 0x12dc00a8277081e 0x71425740a3881e 0x103405184110686) (w 0x172a051c41b038e 0x188403341c586ba 0x106c203835b038a 0x9cc0f184ae80cf)))))) (q (q (q (q (q (w 0x19c208809f0836 0x10340518515059a 0x9e41e98077038e 0x5413b840f0836) (w 0x97c02d85bc80cf 0x43415e40a3837e 0x97c08885fc838b 0x71e0df82bf0572)) (q (w 0x6d2105c0a50aa9 0x7942eb421d83e6 0x1032115c203040a 0x7dc28684bf0a02) (w 0x6d4119826f0a0e 0x1014115820f042a 0xee42d8839d0c72 0xf4c05080670b76))) (q (q (w 0x144c2f2827704f2 0x1dc207801506ba 0x86c2d942518836 0x2842aa822b04a2) (w 0x106c13c83d300ee 0x103c033801504ee 0x6d403580908457 0x14340de80110036)) (q (w 0x80c10281e503b2 0x15542dd83b90186 0x9e41e980770142 0x19c00a82770836) (w 0x12fc2064011881e 0x7dc28683790686 0xd64119826f0a0e 0x83c10a8413036a)))) (q (q (q (w 0x16ec1dc839d0c2a 0xf4c03b80a100ce 0x9dc207841b04f2 0x104c1808011002a) (w 0x19c2d8839d0c2a 0x9dc13c83d30142 0x103c00a841b00ee 0x302008c22b0822)) (q (w 0x13ac14c40158136 0x4413f80110662 0x7fc0f1857e80cf 0x2d412d40778832) (w 0x13ac0dc820503fe 0x4413e80f50662 0xaa428e85ca8457 0x8ac206833f062a))) (q (q (w 0xcc4275829d0532 0x94620d83570022 0x94430881bb00ed 0x3d420d8357062a) (w 0xcc4275829904fa 0x174420440778022 0x96e18a860c84a3 0x78c0ff84e50be1)) (q (w 0xca41ab833109d6 0xc5c127834a8547 0xb0418082a10562 0x104c30485890822) (w 0x96c20c83290546 0x1dc115840d067e 0xa6413b827d01ea 0x4419884eb053a))))) (q (q (q (q (w 0xa7203bc41b06ae 0xcc427582990456 0x82c13a40f58022 0x80c0e5834f063a) (w 0x6bc0f185c503fe 0x44072833109d6 0x18942e58077082e 0x15ec2c9420b81ea)) (q (w 0x6bc30385c5053e 0xa6403b841701ca 0x1064008833109d6 0x3d431285cb0416) (w 0xb3c30d861e81eb 0x4fc128420b835e 0x13ac0ff81cb0622 0x169a115c0c30662))) (q (q (w 0x78c1358609054e 0x19c07a820b0456 0xa7403b841701ca 0x4419884eb0532) (w 0x962008c41b0b6a 0x6d2033c2390372 0x82c30540778492 0x106c0da837d082a)) (q (w 0x103c14c827b04fa 0x85c26440e586fe 0x16441bf840f01ca 0xa7c15940118022) (w 0x6402d80ec81cb 0x82e04d83ec81eb 0x8ec13081fd04e9 0x5fe0bf842e8457)))) (q (q (q (w 0x81a127c2a505d1 0x9462ba81c104da 0x68a105c09d0415 0xd6c20e425b8296) (w 0xa1c14281b484c3 0x9cc02f826e84d7 0x17d4152855880bf 0x2bc098803c850f)) (q (w 0xdbc0d0403d815a 0xa86082813a8263 0x7fa151c29f05bd 0x3d412f42b18426) (w 0xaac15f82b384b2 0xb3609282de8583 0xdbc16ac1790341 0x5c216ec19505b7))) (q (q (w 0x16407842eb82f2 0x9cc121862685eb 0x180c18f42f784ea 0x14b41004301864a) (w 0xb560ca82d4862f 0xc9218cc2390649 0x58e11c831f02c6 0x8e40b1815d0649)) (q (w 0xbae1ba82ea82c7 0x42a18ec14b0b59 0x44615c82bf0222 0x302198c1bf04bd) (w 0x4942394335813a 0x31416e4337831e 0xd2606484e6867f 0xe9a1a5c0650125))))))) (q (q (q (q (q (q (w 0x51c0a284750436 0xd9e1ba817286bb 0x12410381d705bd 0xe9a16fc37106ee) (w 0xafc14f82df0b8e 0xdfe207835d06de 0x7dc041805705ed 0xbda1cdc1c3037e)) (q (w 0xdfc23981e30176 0x2ee04285830736 0x2941fa804d0235 0x46e0f182f7014e) (w 0x3041cac0a70729 0x2ec1bf81c303f6 0x2ee2c1811b08e6 0x70c0fb839505ed))) (q (q (w 0x1e403a83f486ff 0xbdc0f281f90182 0x10e41a483dc83f3 0x2ea1cdc36f013e) (w 0xe6c0fc83c302f2 0xafc14f82df074e 0x160c08d847306fe 0xd74082810708e2)) (q (w 0x49421c40bb881e 0x2ec2c1811b08e6 0x10940838471020a 0x8d40da40bb881e) (w 0x9cc13a81bb03ea 0x11cc0f184ed05ce 0x10e409c811f024a 0x1341d384e3028a)))) (q (q (q (w 0x11c41bb803f0092 0x2ec2078425020e 0x142406282da820b 0xf0c138828307ba) (w 0x10e41fa807500b6 0x80c0e181bb03ca 0x11c408280c1040a 0x2ec2078425020e)) (q (w 0x4e6026851e820b 0x11c405d8105072a 0x2ee212840f020e 0xdc42cf81e3066d) (w 0xf740ca8099081e 0x4161ca8439013e 0x11e211ac36f0345 0xa7c238852b02ae))) (q (q (w 0x78c174811b0c7a 0x103c08f812508e6 0x8540da813708ea 0x3241d3821b041e) (w 0x654082835d046a 0xddc04f843907ba 0x41605d8425081e 0x7e408dc1cf06a9)) (q (w 0x5dc27881790786 0x176a0abc105084a 0x55c09d8173007e 0x103c1ba837706ba) (w 0x2ee08280bb084a 0xfd209dc10308f5 0x80c03c807503ca 0xd2c1ee41578182))))) (q (q (q (q (w 0x2fc1d384e30692 0xf0c0ab8049009a 0xdbc09d817702f2 0x4ee05d8105084a) (w 0x47410281570b15 0xe9c188804900aa 0x4fc0a3814508ea 0x41420780bb0276)) (q (w 0x18cc17140bb8872 0x2ec224410585d2 0xf0403f82968177 0x55e0df82be8277) (w 0x12c2aa85230019 0x920fcc04d0092 0x5dc12f80950372 0x3405d80d503f2))) (q (q (w 0x1341f980f70092 0xa5c05f82010096 0x16b2107c04d0096 0x804236814506de) (w 0x76417b81fe842b 0x35410a429f835e 0x8ac27483a509ea 0xa2c10780a50402)) (q (w 0x83e05f80490176 0x108c100853d0a51 0x29411584e9074a 0x2fc02480bb0516) (w 0x7e210ac20f010a 0x12c1f6820102f2 0x85400680d1009a 0x12c024804d041e)))) (q (q (q (w 0x8bc03641f98176 0x5e414b85ed0126 0x3342a3420f82ee 0xfbc1e880fb041e) (w 0x27c05d825107da 0x7e410080c1014e 0x92c0b5806c841f 0x13bc29e809306a2)) (q (w 0x108c060809f02ee 0x3342a380bb0516 0x80410784f507b6 0x2ec14580c1013e) (w 0xb7427a406d83f2 0x5ae10080bb018e 0x83e05d828b0a79 0x160c231810706cd))) (q (q (w 0x64416d4215881a 0x6d41388247015e 0x80406982150506 0xf6c04f8205053e) (w 0x6c1e0820f02d6 0x1bc0fc80790032 0xbda057c0bb0516 0x5ae10382030392)) (q (w 0x108a107c1e5014e 0xa2c10784d3015e 0x2be03681f90176 0xfb40838375062d) (w 0x3b407982bf07ee 0xa0c1e84215841e 0xfbc13880d305ba 0x6e412b80bd0402)))))) (q (q (q (q (q (w 0x1ec09d806f042a 0x20410783ed0516 0x2bc040820f0a1a 0x1b60fc80bb00da) (w 0xb6c057c19708d9 0x13d421183c101a6 0x30403f80750402 0xa2c0fc806d014a)) (q (w 0x6fc088406d8176 0x103c0a384488177 0x83e059806c83f3 0x81a05bc0b700d9) (w 0x170210ac2030aee 0x15840da422b828e 0x94612e822f048f 0x2dc12881d90429))) (q (q (w 0x4940c540b7841e 0x4941b8818a841f 0x9460fe8104842b 0x2de03680b9016d) (w 0x51c100429f89d2 0xb760f1816a85b7 0x80403680c30469 0xf041158422846b)) (q (w 0x8d40ca83db01ae 0xa2c16d84f50402 0x2dc03680c306de 0x8ac21242db853e) (w 0xa7c03680c306de 0xf7406b83c305b6 0x80416d806d032a 0xb6c0fc823485bf)))) (q (q (q (w 0x7e605b84f505be 0x2dc233828b08e9 0x153c29e41f983f2 0xdbc0d181a1028a) (w 0x80414f806d0186 0x80405780b70846 0x812057c0b709ea 0x8d610985cd0396)) (q (w 0x8d40da82a30965 0x7640eb837106ee 0x11cc09281f902d6 0x1b405980b905ba) (w 0x13d414f80af0516 0x85423941d7816e 0x1b405980b905ba 0x75c23b815b053e))) (q (q (w 0xa2c21280b709ea 0x1c417540b3815e 0x6541ee80d70786 0x75c23b815b0166) (w 0x13d4057828b084a 0x1b605b806d0402 0x13aa038c2c50575 0x2be14d829d050a)) (q (w 0x68a059c2190539 0x77410140b7828a 0x75e0bd8102832b 0xc2a0ecc1790a41) (w 0x7bc17441f9859e 0xdf42ca41ef85ca 0xa7e1a385c2842b 0x146a151c3870929))))) (q (q (q (q (w 0x186190831f00c2 0xfba16dc35b0b51 0xb7e0058009000a 0x14004800b09b9) (w 0xc5e15282ba85d7 0x6d20acc1590621 0xc3210fc21f044a 0xe241bc430d858a)) (q (w 0xd2611381b4866f 0xd2e17782c70369 0x11221aec1e30405 0xf0a1b3c39109b2) (w 0x11e2133c26304ce 0x99e13383cd04ca 0x9a623082690781 0xbb414d81cf00ed))) (q (q (w 0x9a423542ed853a 0x6bc11a426784ce 0x9a61688524846b 0x1b20e6c1cd0049) (w 0x1a404b43758aa2 0xdfe18184c686ef 0x2440b280bd0155 0xfb20b2c06906ee)) (q (w 0x5a21bbc07500f2 0xe042d641698492 0xe6e00584fe8723 0x13ca1cec21303f1) (w 0xe1c18e437b86f6 0x9a607e8268863b 0xb5a06bc0d702c9 0xe0c14a416585f6)))) (q (q (q (w 0xa2e145829e85af 0x592115c3870455 0xe1c25d416586b2 0xe1e1c48622853f) (w 0xc821f9c3890a61 0xdea190c5c90666 0x31c1ec43338332 0xb8c0198126818f)) (q (w 0x7bc17c440585ca 0x74c01341ef85ca 0x2400580f285f3 0x2c0764407800a) (w 0x102611c859c81db 0x103e01780330ac5 0xdfe0a4837f0779 0xdfc1e480b909a9))) (q (q (w 0xfc02483b9072e 0xdfe1e381b500da 0xe5c1df819b04b5 0x8d406180e10792) (w 0xdbc0f1837f053a 0x9ec0da827f076a 0x8d603683cf04fa 0x30c1df819b016d)) (q (w 0xee40248397053a 0xed41b782350406 0x137c03683cf04fe 0x20409d40b780da) (w 0x14077413b849a 0xc0c23f400b8016 0xb1400e4235860a 0x9f61a2848284b7))))))))) (q (q (q (q (q (q (q (q (w 0x5c60ad834102e1 0xdfe20e81250851 0xc42208c34102dd 0x56c16d44138436) (w 0xd041a3846885b7 0xd441768354882b 0x127422742ed81be 0x1c0ae44198ab6)) (q (w 0x11ae06f829c88d3 0x118a0c8c191033d 0x12761a28415054a 0x17a023c0470a3d) (w 0x78c2cf44af83c6 0x10c0f28202896f 0x65c1c081a08977 0x130e1c08594897f))) (q (q (w 0x131e17781db05cd 0x87a0e5c1cb09d9 0x87e14e829b050a 0x11aa142c0c30539) (w 0x5ec25f44c9842e 0x13562e981b48997 0x56226bc3850a89 0x51c1c84159859e)) (q (w 0x4dc0b6818a89b3 0x65c1c0860e826f 0x10dc25f846c82db 0x134c03a8014897f) (w 0x11c024820303ce 0xf6c1e083a50436 0x30c06680d301aa 0x119c2328463097e)))) (q (q (q (w 0x103417f8303060a 0x130c236401588c2 0x13bc00a806d097f 0x5621b84470672) (w 0x9e41ed81e30bed 0xb8408744d384ee 0x86c02485bf0406 0x134c1f980d5074a)) (q (w 0x119c23284630a0a 0x103417f8303060a 0xd1426144d3832e 0xd6c1b444c388c6) (w 0xd5226fc1970702 0x9cc0ef81b50596 0xf6c26f8277013e 0xe4408180cd02ee))) (q (q (w 0x141408743db8986 0xc9c19583db028e 0x130c157849d00c2 0x11b426984bf082a) (w 0x4da087c423081a 0x135209bc19706b6 0xc3418881f3044e 0x5142338505074a)) (q (w 0x49409b813f028e 0x12fc20a810f08ca 0x5426984c3055e 0x108c21b806d08c2) (w 0x56223846d081a 0xe9407082290539 0x43e0a3814508ce 0x111c00a840d0206))))) (q (q (q (q (w 0x89e277843708da 0x5dc0bc82ed0781 0x54113810f0206 0x11b42068423088e) (w 0xdcc0b74015886e 0xbc0b5410f826a 0x414017c2e90a86 0x65c1bd413583c6)) (q (w 0x4a409782e682df 0x88611083488253 0xa72113c03b00a5 0x144423f40e781ce) (w 0xb2420942af8982 0x960e9802485db 0x109a0e9c35908e5 0xeea1a4c3470686))) (q (q (w 0xefa0bfc53502fe 0x2a0bec53502fa 0x534113400b8012 0x12541ad843e829b) (w 0xa0403580ac844f 0xdee16483108503 0xe620a7c14f05d9 0xd42176c0cd01aa)) (q (w 0x108a1d2c181065a 0xd261a48463068a 0xcf61a0833d084d 0x9f619e827d0859) (w 0x10f21edc0190121 0xd64222440d86b6 0xd84214441386c2 0xd6c2014423883a)))) (q (q (q (w 0xd6c24c42df85be 0xd5c220444786be 0x113a1abc447088a 0x1032223c3c901a6) (w 0x78c082440d8826 0x104c206848e88c3 0x2400280ec881b 0x2607782e8800b)) (q (w 0x13c02981d1004d 0x3b608e82f8804f 0x83a09dc07b0275 0x38c05941d186c2) (w 0x5660d88158841f 0xd3209bc373026d 0x3a400042f98706 0x2e095800a8003))) (q (q (w 0x3a61e383610779 0x4ae21b82630871 0x110a1a6c35f087d 0x15c07744138256) (w 0x124c17e8484886f 0x7be07781ee88c7 0xef2068c0d10745 0x179a236c43301a6)) (q (w 0x3441df447f8086 0x127607180aa81a3 0x7fa015c0330055 0xa41c540338a72) (w 0x34c1cb40318062 0x86c23f41ff81aa 0xf4606683d08717 0xbb41ec80cb0745)))))) (q (q (q (q (q (w 0xbb610d84ba8197 0xe8e0f182f709d9 0x150408281c30551 0x9ca082c00303c6) (w 0x55a23fc1e50ace 0x6fc05182b301e6 0xace102802d02af 0x12b2098c0c30261)) (q (w 0x3c08544bb8472 0xb1c15e81d50a1e 0xfa419f8444858f 0x23408c8184867f) (w 0x7541aa834f02ce 0x23614e81bb0596 0x9741a8862d0645 0xe7c18e841c82cf))) (q (q (w 0x75603f856c830b 0x3ca07cc0f903dd 0x3e20f7c2a70272 0xa7403640f981e6) (w 0xc76291841a8597 0x37c100817f0261 0x148c1cc413180da 0x30c098819b0a16)) (q (w 0x8040bf80e101b6 0xeca098c06d01be 0x3840618131063a 0x1b406f820102fe) (w 0x2e605c835c8263 0x165a098c1310595 0x30c29041c18382 0x128c1e942cb8402)))) (q (q (q (w 0x106a18ec36f0732 0xc7416583b30946 0x38406d80c306de 0xfaa070c06d0402) (w 0xd4421883d5064e 0xdbc070817702f2 0x9dc10080db06e2 0x1b409880df016e)) (q (w 0x9a205bc06d0532 0x96c16282bb021a 0x1b405b829c81c3 0x4c606f829a816f) (w 0x68c0bc819b0769 0x52e0a5836f094e 0x10ac1f181d90791 0x14cc1d041a3892a))) (q (q (w 0x30c0d141d9872e 0x7620d1c06d01b6 0x1b406d80c30296 0xf3a0a5c0c3030a) (w 0x68c0a58431067e 0x1b410c821701b6 0x2de1008375016e 0x1b405b80df06e9)) (q (w 0x1340e1854080db 0x52e0f982e2816f 0x107a0c2c06d06f1 0x4c12f417d82fa) (w 0x3541d541a3802e 0x806036821483b3 0x85622680d3078d 0x11ca12fc06d0521))))) (q (q (q (q (w 0xcb42d141d983b2 0xf0c06783a684d3 0x7c42b941ff83fe 0x7b60f681290523) (w 0xb2e1be8381089d 0xc7624083450855 0x11ca149c06d0525 0x7c41854215842a)) (q (w 0xc0402c8324867f 0x1b419b430184ba 0x7fc0688448864b 0x126c1c2845481a3) (w 0x12e429543378a06 0xdc625183a686df 0xa8e16582a308a9 0xb2e1f180cd08e9))) (q (q (w 0xa3a14ac06d0529 0x1b412a428f80da 0x94e036825284ab 0xfca1bac06d070d) (w 0x1b4008437980da 0x59603681648023 0x177a16bc06d05ad 0x15a42a9406d80da)) (q (w 0xc3a1c2c60d06fb 0x100a187c2f10252 0x44c09782eb0702 0xcb4111815903f2) (w 0x15a4167834f06aa 0x10ea0acc553070a 0x55a0ccc3df0332 0xb02021c5650086)))) (q (q (q (w 0x105400181bf03c6 0x7940ab41f984fa 0x7e60fc841504fa 0xa820abc1a302ad) (w 0xe8c24885830292 0x2ec11782ab0066 0x10c01483af082e 0xfc2de81a302ae)) (q (w 0x6fc0fc84e10aca 0xa613e841506e6 0x18da021c0370159 0x5261aa8351059e) (w 0x16320abc2090525 0x10b20d1c5bf025e 0x12406040298052 0x3541d7809b03f3))) (q (q (w 0x88e06180cd07ca 0x9f6022804107f9 0x612149c22100a1 0x27c06042a185fe) (w 0x3541d7822304fa 0x88e06180cd07ca 0xe24160c0290309 0xbae20b849105fe)) (q (w 0xa4e043806b0525 0x22c1a881d7092d 0x86c0298051027e 0x2b405581690932) (w 0x11041ab82eb0526 0x9f41fe8037013a 0x10b4111807500f2 0x3541e583e5075e))))))) (q (q (q (q (q (q (w 0x14e06180d3019a 0x22e1c18263051d 0x105a029c05308a1 0x30c14d41698542) (w 0x12641c082c083af 0x844235422388a2 0x3241f2827d84d6 0xebc228805308ee)) (q (w 0xa41ab8168851f 0x5a622884990702 0x5a424882290509 0x75c147805308ee) (w 0x2b20b4c05308ee 0xf92056c037013a 0x33c06283af043e 0x11dc22881690796))) (q (q (w 0x952029c0c300a6 0x1fc26e4169836e 0x56419b41d78102 0x12f20acc3670546) (w 0x5f2142c35505a2 0xd7c0c2417d82fe 0x11941a3842882ff 0x3fc0808152851f)) (q (w 0x3be0e180ee82a7 0x161a073c21901cd 0xc0c0c2421982f6 0x110c0bd84328527) (w 0xb062ab840c8547 0x5aa175c3410309 0x98c12f433783ca 0x27c0f1855e84bf)))) (q (q (q (w 0x12621b3c27907ca 0x5642208053099e 0xdce228842d02f6 0xebc0a283910931) (w 0x110400880530452 0xb541f2438188a2 0xa7406f80db0796 0x564220842d00a6)) (q (w 0x88a06fc38108a2 0x18341b3422386ae 0xc0c241848b06f2 0x12640cb8223060a) (w 0x1144220801100a6 0x37c23b8373092e 0x124426c849881bf 0x44220805301be))) (q (q (w 0x17c07b405388a2 0xd740f1847f002e 0x78c01740df89da 0x3de0f1849e805f) (w 0x9d2111c5490405 0x61213ac2730a5e 0x9941cb42d58942 0xc01c802684cb)) (q (w 0x10ec1ad8486804f 0xc600180308073 0x7ae10381eb0409 0x2321b3c1b30c31) (w 0x364056408d8422 0x9e07e8026815b 0x154209ec3050279 0x74c23d42118186))))) (q (q (q (q (w 0xdce14f801083a7 0xd8622d83610869 0x87624f821d0405 0xde623d835b0871) (w 0x6121c0c46d0871 0x11a409343838676 0xa8e151841c870b 0x10ac227817b0925)) (q (w 0x10741a2843a870f 0xf5c0cd84448723 0xfc09e419b8a12 0xb8c00582e8807f) (w 0x23403b82988017 0xb1410b83670b46 0x113c17e844a80ef 0x4f61338252811b))) (q (q (w 0xe72130c2610861 0x44e08982df025e 0xd52097c35b08a9 0x6c429c83110226) (w 0xcb41a74113859e 0x44e1ab82cf0226 0xcac14481f5067d 0xd5c1a785690506)) (q (w 0x6d40f682de84cf 0x10341ab832b065a 0x542167c26705a2 0x7b4263812705da) (w 0x103413382d10522 0x1742ab41518226 0x6d41198323099a 0x1034167835102a2)))) (q (q (q (w 0xe9a089c11306ae 0x32c1ee84490192 0xf3c1ad83bc8197 0x10340e781ca82a3) (w 0xe04069812e8397 0x7a42ff41cf82a2 0x72e0e5835483db 0xb4c02e80ff02b9)) (q (w 0x8cc12483530646 0xa0c15281b504ea 0x972133c1e30a76 0xac11c8563086e) (w 0x7c42db82e70b3e 0x14ec152826703ea 0x44c1ab826783c6 0x14aa148c1cb081a))) (q (q (w 0xa2411982490b0a 0xa0c089840d06ae 0x15bc07c42498ad2 0xb9c11c840f0ac6) (w 0x7c42fa82370b3e 0xd5c12481df03ea 0x3e20efc113081a 0x19406080450082)) (q (w 0x2aa11bc09f0112 0x440a382370322 0xecc201809f0076 0x73c06a81830302) (w 0x10341b580c308aa 0x6461bc8177044e 0x13ac05cc0b90539 0x92620681df0362)))))) (q (q (q (q (q (w 0x5dc1ad837308a9 0x72c12482890322 0xd6c0ef81af0362 0x3e20c8c113044e) (w 0x12c160804d047e 0x29407c41af881a 0xd5c025804d035e 0x55c1ae41af881a)) (q (w 0xde4206827706d6 0x10ca0abc113035e 0x10431441af819a 0x1e403a812d07de) (w 0x8dc01d80910156 0x6041d082df0046 0x10cc0e780d50306 0x6bc1eb8283013e))) (q (q (w 0x103408981570186 0xee14883790322 0x1034275855d01ed 0xee01d856904f6) (w 0x2ae1d0835b0765 0xfa207bc1e30819 0xa1a089c3d706b6 0xa9425482c505e6)) (q (w 0xcc02680f882af 0xdba0c0c40d040e 0x3e40de8017043a 0x103425d80310302) (w 0x17c139826f0466 0x5e1ab80f70076 0x167c06f80fb05bd 0xc400b8539061e)))) (q (q (q (w 0x8cc02f82730976 0xd5c01d80f704de 0xbc0774017881a 0x5c152824f02ae) (w 0x17c139840d06ae 0xa9a00bc03b01ee 0x6340aa83190976 0xbe11c82710132)) (q (w 0x7a402c840901e1 0x63404c856307e2 0xc7c19182a702aa 0xbc13b8369064e) (w 0xbe1b6835b0472 0xc625882b309c1 0xee18681f30b19 0x8cc191816106a1))) (q (q (w 0x84c29c82f70656 0x65c24d40df83c6 0x4dc0c240ef88a6 0x3341df40f1824a) (w 0xf7207bc3b50786 0x4bc21940f9818a 0x41c18282b481f7 0xc34086825a824b)) (q (w 0x474012410d80e2 0x47601083da804b 0x4be02280790181 0x6d209bc26305ad) (w 0x55e08d83510496 0xb9a0b0c013071d 0x155a015c1e70056 0xca02bc05b00ae))))) (q (q (q (q (w 0x9640a4824503ba 0x7c40fa83128067 0x2ce06180b28303 0x114c1b680ef0341) (w 0x87c1d840ef8676 0x31406784fb07ce 0x60e061833b01a6 0x6461a383310029)) (q (w 0x6be04e80410181 0xf3403d81910989 0x5419d84530306 0x1ec1984183868e) (w 0x6462628347002a 0x60c0c8817d01dd 0x1c2077c33b0886 0xc2002c005080e))) (q (q (w 0x175429c4031837e 0xa41a380150062 0x2fc1ae40318682 0x8e41f88301054e) (w 0xa41a380150062 0x37c15340718682 0x5411c80710602 0x13141a08029068e)) (q (w 0xcac0b340318062 0xc3c09340718462 0x59e10684c703b6 0xfda0c1c2d10509) (w 0x155c02b81f10ace 0x19c15381b5095a 0x8e41f884090602 0xd040148347002a)))) (q (q (q (w 0x99c2564067868a 0xfc419182a70c5a 0x19c0d8832b0c0a 0x5411c84c50062) (w 0xc61a08029068e 0x12ec13f8199005d 0xc418082a7090e 0xa41a380150472)) (q (w 0x6ba014c3450682 0x6ec158402f81b2 0x19e08b81c48063 0x36618582e10575) (w 0x36415b830905c9 0x162c0858055024e 0x124101814d029e 0x86c2c7838b008e))) (q (q (w 0xf241e283c700ab 0xee417f83050606 0x1044099818a81b3 0xc941e1411782b6) (w 0x5441dd83c1068e 0x30c0ff80f701b2 0x8ec02282968267 0x53609d825d0182)) (q (w 0x14c08f82db079d 0xd60f681e9006a 0x13c1e480ed0a49 0x3c409f8147004e) (w 0x3a41e38003079e 0x5340208037006a 0x27c1dc81330702 0xe2407b80d90776)))))))) (q (q (q (q (q (q (q (w 0xe1e180c303fe 0x612013c31900a5 0x9a4002403582b2 0xc1df40058346) (w 0x3a606a800c81b3 0x3b62f9832f0b09 0x5fa078c15905d5 0x5641c140f782b2)) (q (w 0x4ce11c8052823f 0x14a0a3c32300a5 0xc54155414d854a 0x5fe0ac81a4829f) (w 0xa520c2c159033d 0x8c4029418b82b2 0x66611980528323 0x14a0cfc3150481))) (q (q (w 0xc540af41a3847e 0x696195805282bf 0x14a0d0c1590341 0xc542a641af8ac6) (w 0x6fe18a82a8837b 0x14a0e2c4b300a5 0x172402941cb8952 0x76e18a8616839f)) (q (w 0x14a0eec62100a5 0x58c02940a18142 0x186030805282c7 0x14a0efc1590b81) (w 0x56403641e78642 0x7a6204805280db 0x14a0f6c3f100a5 0x56425141f3849e)))) (q (q (q (w 0x7fe18a835683eb 0x14a082c3150209 0xc541b241d583aa 0x84e18b80528407) (w 0xa4a10ec15904bd 0x37c029421f82b2 0x8c60ac837081bf 0xb52119c1590541)) (q (w 0x1c4029415982b2 0x16002805280e3 0x14a11bc3a500a5 0xc0c008405381da) (w 0x8e6289803481db 0xcca11dc33d0069 0x36c057423f84f2 0x36e069841e815f))) (q (q (w 0x304028803706ed 0x324059839e8483 0xf5420f80cd084a 0x30c1bb808e8167) (w 0x9140548240848b 0x2cc0618051006e 0x19409783ec8483 0xdc06180a98152)) (q (w 0x91606180970166 0x67204bc0c3012d 0x22c217412d825a 0x7c403d8157002a) (w 0x30c05880c104ee 0x252058c2090166 0x4b4058809d06ee 0x83c212809700d2))))) (q (q (q (q (w 0x30c1208245009e 0x1141f640698166 0x25c03280458082 0x242034c0b300d2) (w 0xdc06183770152 0x4b424e40958166 0x10404e804f01ae 0x25405980c306ee)) (q (w 0x107204bc0690112 0x10c4027813f0206 0x30c04a806902ee 0x25c0488065008a) (w 0x11620f80b30186 0x21c1bb82830159 0x2cc061820b0182 0x12402280210046))) (q (q (w 0x3540988424808b 0x1a6022839f083e 0x107c06a827d0849 0x1a4022839f0166) (w 0xe7c067841e808b 0xa6c14e826b044a 0x1141dd80b30186 0x1a406d842480d3)) (q (w 0xd2022c0450776 0x17c42f740698692 0x25e06980f8812b 0x36404b80c70891) (w 0x9c02c81ec812f 0x29c1f6402782c6 0x16f4153855700ae 0x7b40f480270266)))) (q (q (q (w 0x15e1e884dc804f 0xd202cc265074d 0x29c1f740a985f6 0x15ac22a40ad814a) (w 0xd6401a40b18336 0x31e18280348167 0x6d2067c3430465 0x7ac0a785830332)) (q (w 0x4c15f854102c2 0x10e07180428027 0x10ca06bc40d0069 0xf2058c0b10336) (w 0xe4201ec1b30486 0x14e40b040db8052 0x3e62bc84ea81c7 0x4c602d846b0105))) (q (q (w 0x95c14e80b50409 0x58409840b581f2 0x11c205ac0f9016a 0x62a067c475019e) (w 0x82410d80d100b2 0x3e6118801080b3 0x38c0cc81710871 0x74c23980a908ea)) (q (w 0x2d4212806f03c6 0x38e10d80f88153 0x9341a380a90105 0x1094224817900b6) (w 0x42054c0b50786 0x38c10240f983ea 0x95c271837308ea 0x5e405480150102)))))) (q (q (q (q (q (w 0x16c21284490786 0x4f400a40a9816a 0x38e05a822d00de 0x4401681f50019) (w 0x14e2016c2050b1e 0x20412b802d045e 0x3e402c402d80b6 0xb400a808302c2)) (q (w 0xb605480b500b6 0x13400d81eb0291 0xa5a02cc05b0106 0xd4401983ed02f2) (w 0x5f402c808104ae 0xb602d802d02ee 0xce01681e503ad 0x107c019828b0029))) (q (q (w 0x2a4116802d077e 0xfb41158010805b 0x16c1fd81d70276 0xce01681e50102) (w 0x6c00c80130691 0x6c00c801280b3 0x66019805b0106 0x10c422a81df079d)) (q (w 0xf1c0ef844c8153 0x122207cc1650852 0x106405480f90166 0x2a61578199096a) (w 0x67c0de81b10a55 0x81407180110152 0x20c02c801b009a 0xcc016801900b6)))) (q (q (q (w 0x1b41f7401983c6 0xfb41a383f901da 0x78c03c81e500b6 0x6600c807b002a) (w 0xb605e80bf02d5 0x95400a40198032 0x8b403781b704ae 0x1bc0ba83ee8067)) (q (w 0x4400c8045020e 0x12d4074405980b6 0xbd400c81cf09ba 0x2d402d83f501e6) (w 0xcc102405980b2 0x442019c059017e 0xfdc05d801502d2 0x3cc116806f0066))) (q (q (w 0x71c1fb403380b6 0xcc1a38345002a 0x64022805b01e6 0x6c07a80128067) (w 0xa2c06740138066 0x34406c840d0436 0x4c13682dd0022 0x1e40b08207002a)) (q (w 0xcc026801b0102 0x6402280b5045a 0x4c0f2802c8027 0xd200cc2590027) (w 0x7fc01a401b81b6 0x4407682cc805b 0xb641b081ad0352 0x4c1984033886a))))) (q (q (q (q (w 0xd7c2a540138b7a 0x71202cc1ab035a 0x79c0da815d00ba 0x43420281010bf2) (w 0xcc22d814d012a 0x84c0fb850e80b7 0xe6c08881f30592 0x5340f38109070a)) (q (w 0xd2a02ec2f105de 0x3fc029801d0332 0x53402d81dd00ba 0x16200ec03308b6) (w 0x7621a801d0682 0x6b40d381250815 0x7600e8459068a 0x115c1a2801308b1))) (q (q (w 0x53409a4033868e 0xcc100845e80a7 0x7422e840b05fe 0x6ec1be401d886a) (w 0x1082019c21709da 0x52c25b401d803a 0x6d202cc5c503c6 0x1fc26d405b8afa)) (q (w 0x78c0d7405d8102 0x123c0ee848680db 0xeb203dc0ed060a 0x28c233408181ce) (w 0x20e18e842b068e 0x20c01a85570a25 0x2560d180a5002e 0x31406480810791)))) (q (q (q (w 0xeb2040c3e30596 0x111c06a807503f2 0x30c040827f08ea 0x113c05281a304e2) (w 0xe1c24a81970342 0x20604a843f089e 0x20c003831b08c1 0x1e1168081069a)) (q (w 0x2041a680830471 0x20c00385568107 0x20421f815b014a 0x3740fc40078856) (w 0x20e12881108103 0x1232000c01d0001 0x10a4226843d0996 0x12c19b401d891e))) (q (q (w 0x4d411a4095814e 0x12bc00440a38022 0x17c04a80f3012a 0x17e29f80c08013) (w 0x834177802b02cd 0x12dc0f180088057 0x85402a844a814b 0x2140618097089e)) (q (w 0xc1417f80ed01a6 0x214068828d0022 0xbfc0084055851a 0xeb204bc44f010b) (w 0x2a604b80d5010a 0x24408881190399 0xc42059c14d0126 0x7f415b830f0a4e))))))) (q (q (q (q (q (q (w 0x9404840b583f6 0x42c04980b5057a 0x6d40dd82c6804b 0x18c263803d0a72) (w 0x3fc07e815f024e 0x3040598083004a 0x3403a809b00ca 0x23c0c384048123)) (q (w 0xae400782c5060e 0x2dc048400f857e 0xc141d583a9012a 0x364061801101da) (w 0x2a414680cb00aa 0x13602681048123 0xdec031803d0a71 0x9407f806702be))) (q (q (w 0x3cc04d80650182 0x30c1db814d009a 0x4541bd403d8196 0x9405a81fb011e) (w 0x32c04d80650182 0xcd2012c1c30186 0x70c01284dd09f2 0x9606580c3007a)) (q (w 0x30201ec04b00bd 0xf426e809b0106 0x3a01ec0c30386 0x44409c853900d6) (w 0x32c0618025007a 0x961828010801f 0x3b4226403d8896 0x1d404a84dc80bf)))) (q (q (q (w 0xf402f800f00f2 0x364054809101aa 0x472007c055051a 0x8425a801f00d6) (w 0xfec02381c300f2 0x4417f8007012a 0xb2a00fc0c30092 0x36404b801f010a)) (q (w 0x7e007828d00aa 0x12400f821b06b9 0x101c005401f801e 0x48409180008017) (w 0x3da000c18d031e 0x1fc27b402185fe 0x36409d8080807b 0x137406a80d3001a))) (q (q (w 0x84401e81c107ea 0x15c1ca400d812a 0x84400680a7013e 0x51a006c1c1007a) (w 0x4ba01ec191034a 0x76406683e1013e 0xa340618215089a 0x8840a9812c808f)) (q (w 0xa0c0118051009e 0x98c08d848c809f 0x22412981b500a2 0x10c11681e1010e) (w 0x1bc020827104e6 0x27401b8281005e 0xf84147804707f2 0x85422681d9019a))))) (q (q (q (q (w 0x3414680c3002a 0x46c045848c8087 0x127402880890412 0x9dc141804f0046) (w 0x10401782810086 0x11c1fc809d006e 0x11340ec80cd07c2 0x30c0068015042a)) (q (w 0x26c0404023851a 0x3341f0802300ea 0xa34226821503b2 0xde19482f88047) (w 0x104a020c4cb08f5 0x4c19c40438026 0x13e0588218808f 0x5ba028c4630069))) (q (q (w 0x131401a405584ee 0x9dc10480a480af 0x86202fc21d026e 0x126a031c2f906c6) (w 0x1152032c44306b6 0x60c00240678402 0x1ae00b823a800b 0xd4203ac11f0885)) (q (w 0x80c2564079834a 0x8c28c407f83b6 0x30c268402381da 0x9e01380688103) (w 0x6d40dc8019048d 0x1a602482dc8033 0x562041c0170035 0xc1400d408581b6)))) (q (q (q (w 0x360068014810f 0x52044c0e50269 0x17c00a408b8026 0x113c046806680bf) (w 0x89a033c0db0866 0x5ec0088085053e 0x27c034408d80ce 0x33406a81130156)) (q (w 0x234033808506f2 0x19c032805080cf 0xd6c00d405181b6 0x112c012843308aa) (w 0xe4c07584a4804b 0x8141c68411036e 0x1240a081430326 0xecc26b81a10436))) (q (q (w 0x121c0fa8107060a 0x36c222840108fa 0x31c21d406782f6 0xb6400880670996) (w 0x19e012805101b6 0x4cc03685a50159 0x4ac031406983c6 0x7fc0bd844500d2)) (q (w 0xac255805a80c7 0x17c04a81e300ba 0x36c033806306b6 0x10e202dc02500a2) (w 0x106012805b0082 0x2640c4803f0181 0x5cc03780730002 0x6140a18107055a)))))) (q (q (q (q (w 0x1241ae400182f6 0x36c01a800f0436 0x1f2007c0510082 0xbc26d803f8346) (w 0xab40b9815500de 0xfba028c09f02f6 0x1bc1ad802f007e 0xab40b9805102aa)) (q (w 0x2ac083809f025e 0x3c0ff80390226 0x35406980030022 0x36c012817b019a) (w 0x42001c0410186 0xde423d81970002 0x10e4224846f08e2 0x104061800d0006))) (q (q (w 0x31c008400181b6 0x36c0008065090a 0x112c26584868003 0x6c00883050876) (w 0x3ec057804e8007 0x222001c0010006 0xe411381070586 0x4406d84a1010a)) (q (w 0x44043844a801b 0x6e0438010801f 0x51414e82290751 0x10ec2438197030a) (w 0x30c007817b0036 0x400680110006 0x5440628112801f 0x3c07d84c9015e)))) (q (q (q (w 0x60008003001a 0x194000801b0909 0xe04180018002 0x78c02c853b0011) (w 0x400b8084801b 0x660388018801f 0x6e0df80a30005 0x5b403c85cf06a9)) (q (w 0x1ec182843b0896 0xc00d802b0022 0x4d2001c001001e 0x8dc068401b837e) (w 0x60c187800b0092 0x6c06f81e306ba 0x6000800f0006 0x3c00082170171))) (q (w 0x5fc08780f08003 0xe008817b06be 0x3bc219809701ed 0x10fc17f80748017) (w 0x45c081400f8022 0xbfc24a801b832e 0x5ec0ff800f01ee 0x2e005801101de))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15772467255),(1,4464630015532946874400),(2,1121528813870252146),(3,16107331696),(4,129207381868678),(5,1117024657104330807),(6,16108052706),(8,46),(9,1892567),(10,1753174),(11,2039931),(12,136903627735154),(13,309521886301887218282937114671),(14,136355146186784),(15,1058472913474953249),(16,531487985532100655),(17,128657893744673),(19,1035894992155820086),(20,126451823632439),(21,16175161549),(22,7919788142),(24,132506654949577),(25,132506923622625),(26,8188248174),(27,37783396506510983879655480),(29,1121528813870227632),(30,1121514519010885746),(33,1117019716214005818),(34,442401),(35,16644890743),(38,15771689075),(41,15772475506),(42,8154023897061214658619),(43,136354877882478),(48,136905574072434),(53,136904633639022),(59,1121528814138876129),(63,1121528814138876019),(64,16175079457),(69,1892438),(74,139),(80,120956816351346),(99,67078128984111),(107,15704440942),(109,15436013623),(112,1121528814071767266),(119,16643973175),(123,64878904459323),(147,11544125578),(148,129206173704365),(154,1925346),(166,129208120270962),(167,15705333875),(192,1085495068377850032),(202,114362967769227),(204,14295916658),(210,136905641074802),(224,1761415),(229,1058473471284658290),(232,481918149437308975),(234,14429610098),(238,1121528814138876018),(247,1053967121334288522),(271,67078129016879),(273,7674755322264263450666),(281,67078129066031),(282,128658296397871),(285,126452025417838),(286,1085496168627699915),(287,4612231017210728374301),(304,1007670),(314,1008918480274292890),(337,16643473465),(414,15436013683),(420,15436791927),(442,5050916748228279694518374927654944),(447,128646484713515),(465,129206039658650),(502,80273610948662),(509,1080944184179867760),(511,1116977929001156728),(518,1917051),(529,15704481846),(611,132506923409578),(620,4612194960923368480800),(649,16108044399),(651,1053965465556877359),(668,16174973137),(687,111064097464474),(750,9187564044875917402320),(764,132506923581645),(783,1121528814071611596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2c22180210925 0x3da005c01101de 0xc42af400f81de 0x8fc1ec81e3013e) (w 0x10cc005844908aa 0x4019800108a6 0xdc22240218016 0x110c15184390086)) (q (w 0xbe04f855e804b 0x131c0c08129024d 0xffc1d18275056e 0xc4017804d0012) (w 0xc04a81e3026a 0x2c00080ef004a 0xcc00040038042 0xb2001c0030016))) (q (q (w 0x1122010c439003e 0x6c23d4025803e 0x941af817b003e 0x440778021001e) (w 0x11e200dc0010006 0x84007801b003e 0x3e001800101de 0x2c00780810005)) (q (w 0xfea001c00100a6 0xd417f8007009a 0xc00b8011012a 0x4001807f0682) (w 0x1c0a6800c800f 0x724002400b8002 0x72c2fc81a5036a 0x53400582c500c2)))) (q (q (q (w 0x60008003000e 0x22a001c0db0465 0xc1198007868e 0x10fc0088001081a) (w 0x2e00080d68007 0x3600a80130051 0x32007c51301ad 0x4007400d868e)) (q (w 0x2a001c003001a 0x8d4008400d81b6 0x2a006c00d0002 0xa62003c00d000e) (w 0xc0c00e400b8bba 0x3e00380010022 0x5600380010046 0xc00a8081001d))) (q (q (w 0x560cc8270801f 0x2840f7809f0a72 0x9dc13c809507c2 0x10f42478375029e) (w 0x145c01180e1089a 0x1c00080110606 0x1e0068003001e 0x3c00082170015)) (q (w 0x60038003001a 0xe21584d90861 0x4213830500ad 0x413040078022) (w 0x1542184007800e 0x107c02681e30012 0x14c000842f083a 0x87c0084009800e))))) (q (q (q (w 0x42118429008e 0x382003c009000e 0x8f41114009829e 0xb1401d820d027e) (w 0x3603580068017 0x420f80030839 0xd2406340038022 0x1fc0ee400f884e)) (q (w 0x109c182800c8037 0x62006c0110002 0x6c007800d0056 0x400380170022) (w 0x187c29c81948033 0xcf40e88155007a 0x10a4181804b006a 0x6e0098431032e))) (q (q (w 0x6c1f6823b03a9 0x10a418180130382 0xf5404f80148027 0x2c13b82790c3e) (w 0x4c007800906ea 0xdfc21483030862 0x107c20e84250032 0xc00b80110002)) (q (w 0xc14013400b800e 0x5c0088001084e 0x22006c00d000e 0x1c006800b00ee) (w 0xc10b80050006 0x114003800b001a 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h79 h91 h95 h97 h103 h108 h109 h114 h126 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R u103 Z2006 103) u111 111),(R Z4015 u126 126),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z556 79),(R u109 Z2362 109),Z4154,(R u79 Z556 79)⟩,⟨(R u82 Z910 82),(R u63 Z2817 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1436,(R u63 Z3268 63),Z1436,Z1436⟩⟩,⟨⟨Z172,Z2053,(R Z4036 u91 91),Z172⟩,⟨(R u109 Z651 109),Z2499,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1025,(R (R Z2960 u123 123) u125 125),Z1025,Z1025⟩,⟨(R (R Z1629 u31 31) u160 160),(R Z3902 u93 93),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨(R u79 Z328 79),(R Z2114 u97 97),(R Z4062 u93 93),(R u79 Z328 79)⟩,⟨(R (R u79 Z772 79) u111 111),Z2647,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1184,(R u63 Z3031 63),Z1184,Z1184⟩,⟨(R u103 Z1790 103),Z3929,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2222 u111 111) u123 123),Z4115,(R u65 Z452 65)⟩,⟨(R u79 Z812 79),Z2732,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u82 Z1316 82),(R u63 Z3139 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u109 Z1887 109),Z3956,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2011,(R (R Z4019 u87 87) u96 96),(R u65 Z29 65)⟩,⟨Z594,(R Z2381 u126 126),Z4158,Z594⟩,⟨Z953,Z2898,Z953,Z953⟩,⟨Z1464,(R u63 Z3274 63),Z1464,Z1464⟩⟩,⟨⟨(R u65 Z231 65),Z2057,(R Z4045 u91 91),(R u65 Z231 65)⟩,⟨Z702,(R (R Z2538 u97 97) u114 114),Z702,Z702⟩,⟨(R u82 Z1103 82),Z2966,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3912,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R u98 Z2160 98),(R Z4070 u96 96),(R u103 (R u79 Z335 79) 103)⟩,⟨Z791,Z2680,Z791,Z791⟩,⟨Z1192,Z3071,Z1192,Z1192⟩,⟨(R u98 Z1826 98),Z3936,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z497,Z2242,Z4121,Z497⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2752 u119 119) u125 125),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1332 82),(R Z3200 u190 190),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u109 Z1898 109),(R Z3960 u126 126),(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u103 Z2042 103),(R Z4028 u87 87),(R u65 Z118 65)⟩,⟨(R Z613 u108 108),(R Z2458 u176 176),Z4162,(R Z613 u108 108)⟩,⟨(R u82 Z1000 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1500,Z3496,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z238 65),Z2093,(R (R Z4049 u91 91) u126 126),(R u65 Z238 65)⟩,⟨Z721,(R Z2615 u179 179),Z721,Z721⟩,⟨(R u82 Z1119 82),(R (R Z3016 u114 114) u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u98 Z1736 98),Z3916,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z401,(R Z2191 u171 171),(R Z4076 u96 96),Z401⟩,⟨Z795,Z2691,Z795,Z795⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u98 Z1838 98),Z3942,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z522,(R (R (R u109 Z2325 109) u111 111) u125 125),Z4135,Z522⟩,⟨(R u82 (R u65 Z864 65) 82),Z2783,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3239 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u98 Z1942 98),(R Z3988 u96 96),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 Z2046 103),(R Z4032 u87 87),(R u65 Z128 65)⟩,⟨Z618,(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z4166 u126 126),Z618⟩,⟨(R u82 Z1010 82),(R Z2935 u185 185),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1510,Z3896,Z1510,Z1510⟩⟩,⟨⟨Z276,(R u109 Z2102 109),(R Z4056 u93 93),Z276⟩,⟨(R u95 (R u79 Z758 79) 95),(R (R Z2641 u119 119) u123 123),(R u95 (R u79 Z758 79) 95),(R u95 (R u79 Z758 79) 95)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z3024 63),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u103 Z1777 103),(R Z3922 u87 87),(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2217 u108 108) u111 111) u123 123),Z4091,(R u65 Z446 65)⟩,⟨(R u79 Z805 79),Z2700,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1247,(R u63 Z3126 63),Z1247,Z1247⟩,⟨(R u109 (R u103 Z1880 103) 109),(R Z3946 u96 96),(R u109 (R u103 Z1880 103) 109),(R u109 (R u103 Z1880 103) 109)⟩⟩,⟨⟨(R u79 Z543 79),Z2345,Z4139,(R u79 Z543 79)⟩,⟨(R u82 Z902 82),(R (R Z2805 u114 114) u126 126),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1400,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z1400,Z1400⟩,⟨(R u103 Z1988 103),Z4008,(R u103 Z1988 103),(R u103 Z1988 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z4016 u126 126),(R u65 Z24 65)⟩,⟨(R Z562 u91 91),(R u109 Z2364 109),Z4155,(R Z562 u91 91)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u63 Z2821 63),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1440,(R u63 Z3270 63),Z1440,Z1440⟩⟩,⟨⟨Z185,Z2054,(R Z4039 u91 91),Z185⟩,⟨(R u109 Z653 109),Z2513,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1037,(R (R Z2961 u123 123) u125 125),Z1037,Z1037⟩,⟨(R (R Z1630 u31 31) u160 160),(R Z3903 u96 96),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨(R u103 Z330 103),(R u98 Z2148 98),(R Z4063 u93 93),(R u103 Z330 103)⟩,⟨Z777,Z2652,Z777,Z777⟩,⟨Z1187,(R u63 Z3035 63),Z1187,Z1187⟩,⟨(R u103 Z1791 103),Z3931,(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩,⟨⟨Z455,Z2229,Z4118,Z455⟩,⟨Z814,(R (R Z2747 u119 119) u125 125),Z814,Z814⟩,⟨(R u82 Z1323 82),Z3184,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u109 (R u103 Z1892 103) 109),Z3957,(R u109 (R u103 Z1892 103) 109),(R u109 (R u103 Z1892 103) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u103 Z2039 103),(R Z4020 u87 87),(R u65 Z31 65)⟩,⟨Z599,(R u63 Z2388 63),Z4159,Z599⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2906 u119 119) u128 128),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z1469 u31 31) u157 157),Z3317,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z232 65),Z2063,(R Z4046 u91 91),(R u65 Z232 65)⟩,⟨Z718,(R (R Z2539 u97 97) u114 114),Z718,Z718⟩,⟨(R u82 Z1109 82),Z2994,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3913,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R u98 Z2163 98),(R Z4073 u96 96),(R u103 (R u79 Z341 79) 103)⟩,⟨Z792,Z2681,Z792,Z792⟩,⟨Z1202,(R Z3092 u188 188),Z1202,Z1202⟩,⟨(R u98 Z1828 98),Z3937,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z498,(R u109 Z2307 109),Z4122,Z498⟩,⟨(R u18 (R u1 Z840 1) 18),Z2753,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1334 82),(R u63 Z3232 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u98 Z1932 98),(R Z3982 u87 87),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u103 Z2043 103),(R Z4029 u87 87),(R u65 Z125 65)⟩,⟨(R Z614 u108 108),(R Z2459 u176 176),Z4163,(R Z614 u108 108)⟩,⟨(R u82 Z1007 82),(R Z2911 u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1501,Z3774,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2096 109),(R (R Z4050 u93 93) u96 96),(R u65 Z239 65)⟩,⟨(R u95 (R u79 Z753 79) 95),(R Z2616 u179 179),(R u95 (R u79 Z753 79) 95),(R u95 (R u79 Z753 79) 95)⟩,⟨Z1130,(R (R Z3017 u114 114) u126 126),Z1130,Z1130⟩,⟨(R u98 Z1739 98),(R Z3917 u126 126),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z403,(R Z2193 u171 171),(R Z4077 u96 96),Z403⟩,⟨Z796,(R Z2696 u114 114),Z796,Z796⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z3121 u108 108) u123 123),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u98 Z1841 98),(R Z3943 u87 87),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z532,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4136,Z532⟩,⟨(R u82 (R u65 Z866 65) 82),Z2789,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z3241 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u98 Z1943 98),Z3996,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u103 Z2047 103),(R (R Z4033 u87 87) u126 126),(R u65 Z129 65)⟩,⟨(R u79 Z645 79),(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z4167 u126 126),(R u79 Z645 79)⟩,⟨(R u82 Z1011 82),(R Z2938 u185 185),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1516,Z3899,Z1516,Z1516⟩⟩,⟨⟨Z287,(R u109 Z2103 109),(R Z4059 u93 93),Z287⟩,⟨(R u79 Z761 79),(R (R Z2642 u119 119) u123 123),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z3025 63),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u103 Z1778 103),(R Z3923 u91 91),(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2218 u108 108) u111 111),Z4093,(R u65 Z447 65)⟩,⟨(R u79 Z807 79),(R Z2721 u181 181),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1248,(R u63 Z3128 63),Z1248,Z1248⟩,⟨(R u103 Z1881 103),Z3950,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨(R u79 Z545 79),(R u109 Z2356 109),(R Z4140 u126 126),(R u79 Z545 79)⟩,⟨(R u82 Z903 82),(R u63 Z2808 63),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1401,(R u63 Z3265 63),Z1401,Z1401⟩,⟨(R u103 Z1991 103),Z4010,(R u103 Z1991 103),(R u103 Z1991 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z4017 u87 87) u91 91),(R u65 Z26 65)⟩,⟨Z565,Z2368,Z4156,Z565⟩,⟨Z917,(R u63 Z2824 63),Z917,Z917⟩,⟨(R (R Z1441 u91 91) u96 96),(R u63 Z3271 63),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z2055,(R Z4041 u91 91),(R Z190 u66 66)⟩,⟨(R u109 (R u79 Z657 79) 109),Z2525,(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1038,(R (R Z2964 u123 123) u125 125),Z1038,Z1038⟩,⟨(R (R Z1631 u31 31) u160 160),Z3907,(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2151 98),(R (R Z4064 u93 93) u126 126),(R u79 Z331 79)⟩,⟨Z789,Z2678,Z789,Z789⟩,⟨Z1190,(R u63 Z3036 63),Z1190,Z1190⟩,⟨Z1792,Z3934,Z1792,Z1792⟩⟩,⟨⟨Z486,Z2230,Z4119,Z486⟩,⟨Z816,(R (R Z2748 u119 119) u125 125),Z816,Z816⟩,⟨(R u82 Z1325 82),Z3194,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u109 (R u103 Z1893 103) 109),Z3958,(R u109 (R u103 Z1893 103) 109),(R u109 (R u103 Z1893 103) 109)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u103 Z2040 103),(R Z4023 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z608,Z2435,Z4160,Z608⟩,⟨(R u82 Z997 82),(R (R Z2907 u119 119) u128 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3328,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z233 65),Z2064,(R Z4047 u91 91),(R u65 Z233 65)⟩,⟨Z719,(R u34 (R u18 Z2551 18) 34),Z719,Z719⟩,⟨(R u82 Z1113 82),Z2995,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3914,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z2170,(R Z4074 u96 96),(R u103 (R u79 Z344 79) 103)⟩,⟨Z793,Z2682,Z793,Z793⟩,⟨Z1224,(R Z3094 u188 188),Z1224,Z1224⟩,⟨(R u98 Z1829 98),Z3938,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R Z510 u66 66),(R u109 Z2320 109),(R Z4123 u126 126),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2755,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1356,(R u63 Z3233 63),Z1356,Z1356⟩,⟨(R u98 Z1936 98),(R Z3984 u91 91),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u103 Z2044 103),(R Z4030 u87 87),(R u65 Z126 65)⟩,⟨(R Z616 u108 108),(R Z2460 u176 176),(R Z4164 u126 126),(R Z616 u108 108)⟩,⟨(R u82 Z1008 82),Z2912,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1503,Z3866,Z1503,Z1503⟩⟩,⟨⟨Z244,(R u109 Z2097 109),(R Z4051 u93 93),Z244⟩,⟨(R u79 Z755 79),(R Z2620 u179 179),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1136,(R u63 Z3019 63),Z1136,Z1136⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3918,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z404,(R Z2196 u171 171),(R (R Z4078 u96 96) u126 126),Z404⟩,⟨Z797,(R Z2697 u114 114),Z797,Z797⟩,⟨Z1235,(R (R (R Z3122 u108 108) u123 123) u128 128),Z1235,Z1235⟩,⟨(R Z1850 u108 108),(R Z3944 u91 91),(R Z1850 u108 108),(R Z1850 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4137,(R u79 Z539 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2795,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3242 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u98 Z1948 98),Z4000,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2051,(R (R Z4034 u91 91) u93 93),(R u65 Z130 65)⟩,⟨(R u79 Z646 79),(R (R (R Z2486 u108 108) u111 111) u128 128),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u82 Z1012 82),Z2946,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R Z1548 u93 93) u96 96) u126 126),(R Z3900 u87 87),(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z1548 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R Z296 u66 66),Z2106,(R Z4060 u93 93),(R Z296 u66 66)⟩,⟨(R u95 (R u79 Z762 79) 95),(R (R Z2645 u119 119) u123 123),(R u95 (R u79 Z762 79) 95),(R u95 (R u79 Z762 79) 95)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z3029 63),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R u103 Z1779 103),(R Z3924 u93 93),(R u103 Z1779 103),(R u103 Z1779 103)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2219 u108 108) u111 111) u123 123),Z4095,(R u65 Z449 65)⟩,⟨(R u79 Z808 79),(R Z2724 u181 181),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u63 Z3135 63),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u103 Z1882 103),Z3952,(R u103 Z1882 103),(R u103 Z1882 103)⟩⟩,⟨⟨Z547,(R u109 Z2357 109),(R Z4151 u126 126),Z547⟩,⟨(R u82 Z906 82),(R u63 Z2811 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1404,(R u63 Z3266 63),Z1404,Z1404⟩,⟨(R u103 Z1997 103),Z4012,(R u103 Z1997 103),(R u103 Z1997 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z4018 u87 87) u93 93),(R u65 Z28 65)⟩,⟨Z593,Z2370,(R Z4157 u126 126),Z593⟩,⟨Z935,Z2897,Z935,Z935⟩,⟨(R (R Z1442 u91 91) u96 96),(R u63 Z3273 63),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z2056,(R Z4044 u91 91),(R Z191 u66 66)⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z2537 u97 97) u114 114),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2965,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3909,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u103 Z333 103),(R u98 Z2152 98),(R Z4068 u96 96),(R u103 Z333 103)⟩,⟨Z790,Z2679,Z790,Z790⟩,⟨Z1191,(R u63 Z3037 63),Z1191,Z1191⟩,⟨(R Z1796 u97 97),Z3935,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z488,Z2233,Z4120,Z488⟩,⟨Z821,(R (R Z2750 u119 119) u125 125),Z821,Z821⟩,⟨(R u82 Z1329 82),(R Z3198 u190 190),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u103 Z1894 103),Z3959,(R u103 Z1894 103),(R u103 Z1894 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u103 Z2041 103),(R Z4025 u87 87),(R u65 Z117 65)⟩,⟨Z612,(R Z2456 u176 176),(R Z4161 u126 126),Z612⟩,⟨(R u82 Z998 82),(R (R Z2909 u119 119) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1471 u31 31) u157 157),Z3488,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z237 65),(R u109 Z2091 109),(R Z4048 u91 91),(R u65 Z237 65)⟩,⟨Z720,Z2594,Z720,Z720⟩,⟨(R u82 Z1115 82),Z3001,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1735 98),Z3915,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z400,Z2172,(R Z4075 u96 96),Z400⟩,⟨Z794,Z2690,Z794,Z794⟩,⟨Z1227,(R (R (R Z3118 u108 108) u123 123) u128 128),Z1227,Z1227⟩,⟨(R u98 Z1837 98),(R Z3939 u126 126),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z512,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4133,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2782,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3235 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u98 Z1937 98),(R Z3986 u93 93),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u103 Z2045 103),(R Z4031 u87 87),(R u65 Z127 65)⟩,⟨(R Z617 u108 108),Z2476,Z4165,(R Z617 u108 108)⟩,⟨(R u82 Z1009 82),(R Z2933 u185 185),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1504,Z3895,Z1504,Z1504⟩⟩,⟨⟨Z275,Z2100,(R Z4054 u93 93),Z275⟩,⟨(R u95 (R u79 Z756 79) 95),Z2623,(R u95 (R u79 Z756 79) 95),(R u95 (R u79 Z756 79) 95)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z3023 63),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1746,Z3921,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z443 65),Z2211,Z4081,(R u65 Z443 65)⟩,⟨(R u79 Z804 79),(R Z2699 u114 114),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1236,(R u63 Z3125 63),Z1236,Z1236⟩,⟨Z1852,(R Z3945 u93 93),Z1852,Z1852⟩⟩,⟨⟨Z542,Z2329,Z4138,Z542⟩,⟨(R u82 Z901 82),(R (R Z2804 u114 114) u126 126),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1394,(R u63 Z3244 63),Z1394,Z1394⟩,⟨(R u103 Z1985 103),Z4006,(R u103 Z1985 103),(R u103 Z1985 103)⟩⟩⟩,⟨⟨⟨Z139,Z2052,(R (R Z4035 u91 91) u96 96),Z139⟩,⟨(R u109 (R u79 Z648 79) 109),Z2488,(R u109 (R u79 Z648 79) 109),(R u109 (R u79 Z648 79) 109)⟩,⟨Z1023,(R (R Z2959 u123 123) u125 125),Z1023,Z1023⟩,⟨(R (R Z1628 u31 31) u160 160),(R Z3901 u91 91),(R (R Z1628 u31 31) u160 160),(R (R Z1628 u31 31) u160 160)⟩⟩,⟨⟨Z300,(R u109 Z2109 109),(R Z4061 u93 93),Z300⟩,⟨(R u95 (R u79 Z767 79) 95),(R (R Z2646 u119 119) u123 123),(R u95 (R u79 Z767 79) 95),(R u95 (R u79 Z767 79) 95)⟩,⟨Z1182,(R u63 Z3030 63),Z1182,Z1182⟩,⟨(R u103 Z1789 103),(R Z3925 u96 96),(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z4101 u126 126),(R u65 Z450 65)⟩,⟨(R u79 Z810 79),(R Z2726 u181 181),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R (R Z1283 u91 91) u93 93),(R u63 Z3137 63),(R (R Z1283 u91 91) u93 93),(R (R Z1283 u91 91) u93 93)⟩,⟨(R u109 Z1886 109),Z3955,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R u79 Z551 79),(R u109 Z2359 109),Z4153,(R u79 Z551 79)⟩,⟨(R u82 Z907 82),(R u63 Z2815 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1413,(R u63 Z3267 63),Z1413,Z1413⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z4014,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
