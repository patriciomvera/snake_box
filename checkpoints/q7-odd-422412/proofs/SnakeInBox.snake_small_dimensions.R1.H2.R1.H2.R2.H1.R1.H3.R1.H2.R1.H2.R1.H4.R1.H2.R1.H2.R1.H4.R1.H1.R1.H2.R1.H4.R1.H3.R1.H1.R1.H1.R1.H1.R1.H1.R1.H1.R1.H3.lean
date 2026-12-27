import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1238586 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1728595) (lf 3490145) (lf 9518817198302440800262)) (node (lf 122606218043535) (lf 15101321435) (lf 126454038577176) (lf 122606218043535)) (node (lf 15906250925) (lf 1630361895557480490) (lf 126455514972206) (lf 15906250925)) (node (lf 1581232) (lf 1693419988130136120) (lf 138553498501216) (lf 1581232))) (node (node (lf 42333143965709) (lf 1540279456911474710) (lf 3457393) (lf 42333143965709)) (node (lf 106113677910161) (lf 123709622460577) (lf 131951865233436) (lf 106113677910161)) (node (lf 106114751783081) (lf 139104396091597) (lf 131953878499386) (lf 106114751783081)) (node (lf 1745097) (lf 68727329366077) (lf 138555109113976) (lf 1745097))) (node (node (lf 47830433718279) (lf 1558296054712647754) (lf 3391869) (lf 47830433718279)) (node (lf 1859747) (lf 1941733) (lf 128653464518686) (lf 1859747)) (node (lf 1089973376486105250) (lf 132506722107568) (lf 14631329882) (lf 1089973376486105250)) (node (lf 15638012041) (lf 3383707) (lf 15638012041) (lf 15638012041))) (node (node (lf 119859250954395) (lf 68725987057749) (lf 15369109520) (lf 119859250954395)) (node (lf 15503515783) (lf 66528037642281) (lf 15436374118) (lf 15503515783)) (node (lf 3959840811) (lf 68727597867093) (lf 16643981398) (lf 3959840811)) (node (lf 15906611405) (lf 3244363) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 4764917767) (lf 133055135768770) (lf 3359079) (lf 4764917767)) (node (lf 1318945) (lf 14967070879) (lf 136349643374616) (lf 1318945)) (node (lf 97318524510351) (lf 138004481728683) (lf 136351119769646) (lf 97318524510351)) (node (lf 614467) (lf 16712106200) (lf 16242221170) (lf 614467))) (node (node (lf 10671480967) (lf 66526963769431) (lf 3391859) (lf 10671480967)) (node (lf 106113677893777) (lf 1859683) (lf 10940039198) (lf 106113677893777)) (node (lf 132504104607919) (lf 9298226494919463764140) (lf 1597632) (lf 132504104607919)) (node (lf 12027736542807803314182) (lf 1711436585126035516) (lf 12027736542807803314182) (lf 12027736542807803314182))) (node (node (lf 86871620378758) (lf 122610379350171) (lf 3539325) (lf 86871620378758)) (node (lf 1417385) (lf 1612345848116297766) (lf 138549069316126) (lf 1417385)) (node (lf 12148170901) (lf 1666395641519685682) (lf 15705071722) (lf 12148170901)) (node (lf 14698520779) (lf 3260709) (lf 14698520779) (lf 14698520779))) (node (node (lf 121506840682651) (lf 123709890977997) (lf 133050571571216) (lf 121506840682651)) (node (lf 11879653543) (lf 132506789404841) (lf 16241680498) (lf 11879653543)) (node (lf 102816283967642) (lf 136905641320629) (lf 15369715802) (lf 102816283967642)) (node (lf 122059750981774) (lf 3424599) (lf 122059750981774) (lf 122059750981774)))) (node (node (node (lf 13355835527) (lf 14832804051) (lf 3359083) (lf 13355835527)) (node (lf 53328528793617) (lf 1585320401323098144) (lf 95667980976156) (lf 53328528793617)) (node (lf 96768768688270) (lf 1126029664986939562) (lf 13087752250) (lf 96768768688270)) (node (lf 1728707) (lf 16980599003) (lf 131956831289446) (lf 1728707))) (node (node (lf 44533509398541) (lf 66526963769417) (lf 3252619) (lf 44533509398541)) (node (lf 123708011454609) (lf 8634112179769926238370) (lf 10603749406) (lf 123708011454609)) (node (lf 132504104607913) (lf 1657386792527921200) (lf 1876160) (lf 132504104607913)) (node (lf 1035937878814244998) (lf 139105000063196) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 1269787) (lf 8191345281055680184474) (lf 86871082516496) (lf 1269787)) (node (lf 1876149) (lf 127558852821158) (lf 12483584058) (lf 1876149)) (node (lf 11946737814) (lf 138005018599603) (lf 16644595832) (lf 11946737814)) (node (lf 1679437) (lf 3277117) (lf 1679437) (lf 1679437))) (node (node (lf 990878240020267148) (lf 139103053766813) (lf 86871619387416) (lf 990878240020267148)) (node (lf 129205167038635) (lf 136905372803241) (lf 12886327342) (lf 129205167038635)) (node (lf 68723570860061) (lf 9298276040563618513076) (lf 136354072559706) (lf 68723570860061)) (node (lf 62128917192781) (lf 3391835) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 5033385995) (lf 16443482325) (lf 3285391) (lf 5033385995)) (node (lf 106113677910173) (lf 123710025212065) (lf 10469687324) (lf 106113677910173)) (node (lf 62125695688721) (lf 68727060930637) (lf 12483076154) (lf 62125695688721)) (node (lf 1646787) (lf 16846315707) (lf 138554169589866) (lf 1646787))) (node (node (lf 116560313385109) (lf 136904298930329) (lf 3449251) (lf 116560313385109)) (node (lf 811043) (lf 860261) (lf 123155906297886) (lf 811043)) (node (lf 11289668610479358230546) (lf 132507057660081) (lf 16644571256) (lf 11289668610479358230546)) (node (lf 15638012103) (lf 3293443) (lf 15638012103) (lf 15638012103))) (node (node (lf 120409073885339) (lf 1810525) (lf 12886081552) (lf 120409073885339)) (node (lf 11342766215) (lf 1908841) (lf 14630469667) (lf 11342766215)) (node (lf 11946737814) (lf 1126033512673722546) (lf 15435874390) (lf 11946737814)) (node (lf 15906480331) (lf 3178821) (lf 15906480331) (lf 15906480331))) (node (node (lf 88521357615247) (lf 139103053717661) (lf 12886147096) (lf 88521357615247)) (node (lf 4094042157) (lf 1925227) (lf 119858445107246) (lf 4094042157)) (node (lf 483375) (lf 2039929) (lf 128657893703776) (lf 483375)) (node (lf 16174948557) (lf 3375457) (lf 16174948557) (lf 16174948557))))) (node (node (node (node (lf 1335431) (lf 63227623530515) (lf 3514795) (lf 1335431)) (node (lf 999887088878043286) (lf 1843423) (lf 128653061865496) (lf 999887088878043286)) (node (lf 1433647) (lf 138004616012003) (lf 128654538260526) (lf 1433647)) (node (lf 1581216) (lf 1693419987324829752) (lf 15436914790) (lf 1581216))) (node (node (lf 112161729937549) (lf 1540279456911376406) (lf 3482023) (lf 112161729937549)) (node (lf 123705863954577) (lf 1013431976714764496) (lf 136349911810076) (lf 123705863954577)) (node (lf 97318524493969) (lf 139104127393965) (lf 133053390143546) (lf 97318524493969)) (node (lf 1745101) (lf 1711436585663037532) (lf 1745101) (lf 1745101))) (node (node (lf 10671562903) (lf 1558296054712647706) (lf 3416479) (lf 10671562903)) (node (lf 10773348927599370633250) (lf 2007269) (lf 131951999451166) (lf 10773348927599370633250)) (node (lf 1482805) (lf 1990771) (lf 15033983072) (lf 1482805)) (node (lf 1663051) (lf 3522845) (lf 1663051) (lf 1663051))) (node (node (lf 1286173) (lf 53332555767837) (lf 126453501706256) (lf 1286173)) (node (lf 8486285992611741450374) (lf 108807456308923179341512744) (lf 15704809578) (lf 8486285992611741450374)) (node (lf 102816351084699) (lf 68727597867061) (lf 16912449622) (lf 102816351084699)) (node (lf 14966939847) (lf 3342667) (lf 14966939847) (lf 14966939847)))) (node (node (node (lf 11208302727) (lf 5704933397) (lf 3408231) (lf 11208302727)) (node (lf 53328528793629) (lf 1826975) (lf 138548666662936) (lf 53328528793629)) (node (lf 97318524477583) (lf 129207851638955) (lf 138550143057966) (lf 97318524477583)) (node (lf 811075) (lf 16712007896) (lf 16644874360) (lf 811075))) (node (node (lf 11745222791) (lf 53332287348761) (lf 3424627) (lf 11745222791)) (node (lf 123708011454621) (lf 63229100089443) (lf 95668115193886) (lf 123708011454621)) (node (lf 106114751766673) (lf 9298240007367613317292) (lf 1572950) (lf 106114751766673)) (node (lf 15503794375) (lf 139104664527069) (lf 15503794375) (lf 15503794375))) (node (node (lf 119307817394327) (lf 121510733373595) (lf 3383707) (lf 119307817394327)) (node (lf 1482921) (lf 1612345848116068390) (lf 11677319203) (lf 1482921)) (node (lf 16443154611) (lf 1666395090623021106) (lf 16107044931) (lf 16443154611)) (node (lf 15772262603) (lf 3326245) (lf 15772262603) (lf 15772262603))) (node (node (lf 121506572230805) (lf 139103322218715) (lf 136349106503696) (lf 121506572230805)) (node (lf 15637749927) (lf 136904835915977) (lf 16644333688) (lf 15637749927)) (node (lf 137451504287914) (lf 139104933028053) (lf 128657491050586) (lf 137451504287914)) (node (lf 122059750949006) (lf 3473751) (lf 122059750949006) (lf 122059750949006)))) (node (node (node (lf 11208417415) (lf 16443416787) (lf 3391851) (lf 11208417415)) (node (lf 53328528777241) (lf 1585320401323032608) (lf 102265050841116) (lf 53328528777241)) (node (lf 96768768655502) (lf 1126029114627145898) (lf 12482953274) (lf 96768768655502)) (node (lf 1859779) (lf 16980598971) (lf 138553901154406) (lf 1859779))) (node (node (lf 1812127763) (lf 66526963769369) (lf 3375481) (lf 1812127763)) (node (lf 8264866511433774596240) (lf 8929260084949279064226) (lf 13087522846) (lf 8264866511433774596240)) (node (lf 132504104607889) (lf 1657386792527724592) (lf 15436611686) (lf 132504104607889)) (node (lf 5973352521) (lf 139104597410012) (lf 5973352521) (lf 5973352521))) (node (node (lf 50029859676187) (lf 9224371956933029675162) (lf 10939924496) (lf 50029859676187)) (node (lf 1026919682631073954) (lf 1044962122311188646) (lf 1573027) (lf 1026919682631073954)) (node (lf 1458342) (lf 1126034063570518226) (lf 16913031292) (lf 1458342)) (node (lf 6241787981) (lf 3162431) (lf 6241787981) (lf 6241787981))) (node (node (lf 990879889489035404) (lf 139103322218709) (lf 10939990040) (lf 990879889489035404)) (node (lf 129205167055019) (lf 136904835670185) (lf 11677491246) (lf 129205167055019)) (node (lf 68723570810909) (lf 9150688575524852891828) (lf 138553095848026) (lf 68723570810909)) (node (lf 62128917192777) (lf 3440987) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 5033517067) (lf 14832803989) (lf 3375473) (lf 5033517067)) (node (lf 123705863954589) (lf 123710025179297) (lf 119857237147676) (lf 123705863954589)) (node (lf 62125695639569) (lf 68727060930605) (lf 15369453626) (lf 62125695639569)) (node (lf 1679555) (lf 16846250203) (lf 133057014022256) (lf 1679555))) (node (node (lf 116560313417877) (lf 136903761928345) (lf 3473785) (lf 116560313417877)) (node (lf 1368227) (lf 893029) (lf 10604027934) (lf 1368227)) (node (lf 12550840499) (lf 132506789224625) (lf 16913006716) (lf 12550840499)) (node (lf 14564335817) (lf 3326211) (lf 14564335817) (lf 14564335817))) (node (node (lf 120409073901723) (lf 68725987057755) (lf 13087408144) (lf 120409073901723)) (node (lf 15503532199) (lf 66528037642343) (lf 14631067738) (lf 15503532199)) (node (lf 66524279119897) (lf 2007157) (lf 15704342614) (lf 66524279119897)) (node (lf 13758980237) (lf 3342661) (lf 13758980237) (lf 13758980237))) (node (node (lf 122606352326811) (lf 139103053652125) (lf 13087473688) (lf 122606352326811)) (node (lf 11879686315) (lf 59930565173323) (lf 123156980039726) (lf 11879686315)) (node (lf 483359) (lf 66528306077785) (lf 131956428636256) (lf 483359)) (node (lf 15101206729) (lf 3408225) (lf 15101206729) (lf 15101206729))))) (node (node (node (node (lf 1597575) (lf 63228026216531) (lf 3539297) (lf 1597575)) (node (lf 999887088878010510) (lf 15101321375) (lf 131951596797976) (lf 999887088878010510)) (node (lf 3154468903) (lf 130307900334251) (lf 131953073193006) (lf 3154468903)) (node (lf 12953452704) (lf 136905641238745) (lf 15705350250) (lf 12953452704))) (node (node (lf 87420906365063) (lf 1540278906820018198) (lf 3506545) (lf 87420906365063)) (node (lf 123708011454623) (lf 1013431976714764448) (lf 138548935098396) (lf 123708011454623)) (node (lf 132503030849705) (lf 9298240007368016167084) (lf 136351925076026) (lf 132503030849705)) (node (lf 1026937276964864194) (lf 1711436585663037500) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 10268893319) (lf 1558296054712582170) (lf 3441021) (lf 10268893319)) (node (lf 1417379) (lf 1892455) (lf 133051511095326) (lf 1417379)) (node (lf 7852171315) (lf 1666395641519816786) (lf 1876163) (lf 7852171315)) (node (lf 12175256454401242972170) (lf 3178789) (lf 12175256454401242972170) (lf 12175256454401242972170))) (node (node (lf 85837127663781805736280084) (lf 68725987057693) (lf 128652524994576) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 136905372803303) (lf 16107044899) (lf 3825606697)) (node (lf 138001260109995) (lf 139104933028083) (lf 123159932829786) (lf 138001260109995)) (node (lf 122059750981830) (lf 3359063) (lf 122059750981830) (lf 122059750981830)))) (node (node (node (lf 10134610055) (lf 6241853525) (lf 3457383) (lf 10134610055)) (node (lf 18144022437905) (lf 1843297) (lf 86871887822876) (lf 18144022437905)) (node (lf 792729753094504590) (lf 1126029664987136202) (lf 12886425658) (lf 792729753094504590)) (node (lf 1630403) (lf 16980599027) (lf 16913309820) (lf 1630403))) (node (node (lf 11745353871) (lf 66526426882073) (lf 3473779) (lf 11745353871)) (node (lf 106113677861009) (lf 106993846205060452603936802) (lf 102265185058846) (lf 106113677861009)) (node (lf 132504104607917) (lf 1974385) (lf 14631305306) (lf 132504104607917)) (node (lf 13490512007) (lf 139105000128748) (lf 13490512007) (lf 13490512007))) (node (node (lf 972865490711134356) (lf 122610245001371) (lf 83572547584016) (lf 972865490711134356)) (node (lf 1482925) (lf 128108608413863) (lf 11678277678) (lf 1482925)) (node (lf 16443154581) (lf 138005152948403) (lf 16107724912) (lf 16443154581)) (node (lf 15772377291) (lf 3162419) (lf 15772377291) (lf 15772377291))) (node (node (lf 720662262378037388) (lf 139103053766869) (lf 138548129792016) (lf 720662262378037388)) (node (lf 15637815465) (lf 136904835915945) (lf 16912769148) (lf 15637815465)) (node (lf 137451504287898) (lf 139104933028021) (lf 131956025983066) (lf 137451504287898)) (node (lf 122059348295822) (lf 3490135) (lf 122059348295822) (lf 122059348295822)))) (node (node (node (lf 13355901063) (lf 14832836821) (lf 3457387) (lf 13355901063)) (node (lf 53328528777233) (lf 1585320401054597152) (lf 12886179868) (lf 53328528777233)) (node (lf 96218677297294) (lf 1941613) (lf 119859250413626) (lf 96218677297294)) (node (lf 630857) (lf 16846315755) (lf 131957099724906) (lf 630857))) (node (node (lf 29139004497941) (lf 136904298930389) (lf 3408249) (lf 29139004497941)) (node (lf 8265006124671624741008) (lf 8929278099347788546210) (lf 10603905054) (lf 8265006124671624741008)) (node (lf 8855234388183685070992) (lf 1657386792259289136) (lf 16107700336) (lf 8855234388183685070992)) (node (lf 14027399367) (lf 2056415) (lf 14027399367) (lf 14027399367))) (node (node (lf 50031738724379) (lf 9224362949183415074970) (lf 95667175669776) (lf 50031738724379)) (node (lf 1368103) (lf 127558852591782) (lf 1597603) (lf 1368103)) (node (lf 1458326) (lf 1126034063570387122) (lf 15033172054) (lf 1458326)) (node (lf 14027432139) (lf 3350935) (lf 14027432139) (lf 14027432139))) (node (node (lf 1302559) (lf 123709890928797) (lf 95667712540696) (lf 1302559)) (node (lf 1053937981860438178) (lf 8855486620552901755048) (lf 13087653934) (lf 1053937981860438178)) (node (lf 68723570745373) (lf 9298262528114529304756) (lf 15369764960) (lf 68723570745373)) (node (lf 62128917192721) (lf 3490139) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 15944059559947) (lf 16443416725) (lf 3408241) (lf 15944059559947)) (node (lf 106113677910169) (lf 123710025113761) (lf 123155772080156) (lf 106113677910169)) (node (lf 106114751783085) (lf 110016382146554406048989228) (lf 126456320278586) (lf 106114751783085)) (node (lf 1745091) (lf 16846250171) (lf 136355548954736) (lf 1745091))) (node (node (lf 1237015) (lf 1008925627771322520) (lf 3187075) (lf 1237015)) (node (lf 1400995) (lf 1876195) (lf 15369224222) (lf 1400995)) (node (lf 16308936883) (lf 132506990739664) (lf 1597526) (lf 16308936883)) (node (lf 15638077641) (lf 3350935) (lf 15638077641) (lf 15638077641))) (node (node (lf 102265185861787) (lf 53332555816989) (lf 9664380944) (lf 102265185861787)) (node (lf 11745419399) (lf 62129454243913) (lf 15033720928) (lf 11745419399)) (node (lf 66524279021593) (lf 68727597867123) (lf 16107044950) (lf 66524279021593)) (node (lf 14832771277) (lf 3342663) (lf 14832771277) (lf 14832771277))) (node (node (lf 88521357582479) (lf 8265136760400524181660) (lf 10201251864) (lf 88521357582479)) (node (lf 15906218155) (lf 1630362445917470794) (lf 11677769774) (lf 15906218155)) (node (lf 385055) (lf 1693419988130267224) (lf 133055940280416) (lf 385055)) (node (lf 16175079633) (lf 3440993) (lf 16175079633) (lf 16175079633))))) (node (node (node (node (lf 13020446854) (lf 119860996235458) (lf 3342691) (lf 13020446854)) (node (lf 999886538786652302) (lf 1827035) (lf 133051108442136) (lf 999886538786652302)) (node (lf 97318524510375) (lf 130307900137643) (lf 133052584837166) (lf 97318524510375)) (node (lf 581699) (lf 16712106216) (lf 16108003440) (lf 581699))) (node (node (lf 96217938911367) (lf 1777753) (lf 3359091) (lf 96217938911367)) (node (lf 106113677893785) (lf 1013431976446263456) (lf 10603487262) (lf 106113677893785)) (node (lf 106114751783057) (lf 8855504637150434525356) (lf 138550948364346) (lf 106114751783057)) (node (lf 1630279) (lf 1711436585662906428) (lf 1630279) (lf 1630279))) (node (node (lf 10671546503) (lf 1558295504352788506) (lf 3473789) (lf 10671546503)) (node (lf 1482915) (lf 57731273482311) (lf 136350046027806) (lf 1482915)) (node (lf 4094107701) (lf 1666395641519816754) (lf 15436636262) (lf 4094107701)) (node (lf 12175328511995280900106) (lf 3227941) (lf 12175328511995280900106) (lf 12175328511995280900106))) (node (node (lf 85837127663781805736280076) (lf 123709890978005) (lf 131951059927056) (lf 85837127663781805736280076)) (node (lf 7046897705) (lf 132506789404873) (lf 16107462768) (lf 7046897705)) (node (lf 138001260109979) (lf 136905641320661) (lf 14630559834) (lf 138001260109979)) (node (lf 114362766901390) (lf 3408215) (lf 114362766901390) (lf 114362766901390)))) (node (node (node (lf 11208351879) (lf 14564368595) (lf 3342697) (lf 11208351879)) (node (lf 53328528793625) (lf 1585320401323098192) (lf 10940022812) (lf 53328528793625)) (node (lf 96768768688294) (lf 1126029664987136170) (lf 12482797626) (lf 96768768688294)) (node (lf 1663171) (lf 16980599019) (lf 128658296356966) (lf 1663171))) (node (node (lf 783713206245908614) (lf 66526963769429) (lf 3506547) (lf 783713206245908614)) (node (lf 123708011454617) (lf 133606435250403) (lf 12886196254) (lf 123708011454617)) (node (lf 106114751733905) (lf 1657386792527921232) (lf 15033958496) (lf 106114751733905)) (node (lf 15503777927) (lf 139105000128732) (lf 15503777927) (lf 15503777927))) (node (node (lf 972861642219094152) (lf 9224371956933029675210) (lf 85771570872336) (lf 972861642219094152)) (node (lf 1876141) (lf 127558852821190) (lf 12482723875) (lf 1876141)) (node (lf 12013854871) (lf 134706483585203) (lf 16241942642) (lf 12013854871)) (node (lf 1053962173263995074) (lf 3309875) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 990879889489084556) (lf 139103053766861) (lf 85772107743256) (lf 990879889489084556)) (node (lf 102816082665643) (lf 136905372803273) (lf 102266258800686) (lf 102816082665643)) (node (lf 137451504222362) (lf 136905641074869) (lf 133055537627226) (lf 137451504222362)) (node (lf 1712209) (lf 3359067) (lf 1712209) (lf 1712209)))) (node (node (node (lf 13356032135) (lf 16443449557) (lf 3244397) (lf 13356032135)) (node (lf 53328528744465) (lf 12986944727638820388896) (lf 13087506460) (lf 53328528744465)) (node (lf 1450033) (lf 68727060930667) (lf 123157785346106) (lf 1450033)) (node (lf 11953940565911115726914) (lf 16846315739) (lf 136355146301546) (lf 11953940565911115726914))) (node (node (lf 99516339658901) (lf 136904298930377) (lf 3424633) (lf 99516339658901)) (node (lf 417827) (lf 827491) (lf 119857371365406) (lf 417827)) (node (lf 1466419) (lf 132507057856689) (lf 16241918066) (lf 1466419)) (node (lf 14564270279) (lf 2048222) (lf 14564270279) (lf 14564270279))) (node (node (lf 102815008792731) (lf 9224371956382669815962) (lf 102264245534736) (lf 102815008792731)) (node (lf 11745435815) (lf 127008761233574) (lf 1335382) (lf 11745435815)) (node (lf 1360022) (lf 1099011914909499570) (lf 1876054) (lf 1360022)) (node (lf 14832738507) (lf 3547567) (lf 14832738507) (lf 14832738507))) (node (node (lf 88521357615255) (lf 139103322218653) (lf 102264782405656) (lf 88521357615255)) (node (lf 1053944578930204834) (lf 9150666052578913616040) (lf 11677646894) (lf 1053944578930204834)) (node (lf 11658617006051033448476) (lf 9298276040562678857908) (lf 126458870415456) (lf 11658617006051033448476)) (node (lf 15101206733) (lf 3318163) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 24740957921293) (lf 1540279456911474758) (lf 3441009) (lf 24740957921293)) (node (lf 123705863954585) (lf 123709890896033) (lf 15369207836) (lf 123705863954585)) (node (lf 132503030849709) (lf 139104127639757) (lf 128655343566906) (lf 132503030849709)) (node (lf 1679561) (lf 16846119099) (lf 138554572243056) (lf 1679561))) (node (node (lf 47830836387863) (lf 1794139) (lf 3375485) (lf 47830836387863)) (node (lf 1466531) (lf 1908965) (lf 126454441230366) (lf 1466531)) (node (lf 16308986035) (lf 132506990739632) (lf 14630469699) (lf 16308986035)) (node (lf 15638143177) (lf 3482023) (lf 15638143177) (lf 15638143177))) (node (node (lf 119857371906203) (lf 68725718605853) (lf 123154966773776) (lf 119857371906203)) (node (lf 15503581351) (lf 66528037642313) (lf 1876131) (lf 15503581351)) (node (lf 1531963) (lf 68727329415221) (lf 16241279062) (lf 1531963)) (node (lf 15906513101) (lf 3162443) (lf 15906513101) (lf 15906513101))) (node (node (lf 122606352326807) (lf 9298167940976408625308) (lf 123155503644696) (lf 122606352326807)) (node (lf 11879686285) (lf 1630362445917470762) (lf 15369355310) (lf 11879686285)) (node (lf 174826241507358) (lf 1693419988130267192) (lf 136354475212896) (lf 174826241507358)) (node (lf 8855446076609772716176) (lf 3473761) (lf 8855446076609772716176) (lf 8855446076609772716176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e22f811909f5 0x16960f681b503d1 0x10da2d3c44b0811 0x10e420f45a98872) (w 0xabc16745ab886e 0x16be21c83fc8b5b 0xb6c1be4437886e 0x16440fa84628b63)) (q (w 0x10361df840c88c7 0x106a2d9c0eb05ed 0x3cc08a45b58896 0x16e609f81548b6f) (w 0x1142ddc0dd02ad 0x7d404b82948b7b 0x17060bc84f08b7f 0xf322e1c0bf000d))) (q (q (w 0x16d420443cd887a 0xa1405280848813 0x171606f82d08b6b 0x171e220844307f5) (w 0x14f629e84d7000d 0x154e2768553000d 0x10022e4c3c1087d 0x112c1f745cb8806)) (q (w 0x1a2e6c3f907df 0x1a268c51109a2 0x10fa26dc54109b6 0x134c003454187de) (w 0x150c00345cf8a52 0xef41ed44dd89ba 0x6921edc3cb032e 0x137c003454383ee)))) (q (q (q (w 0xf9622583e489bf 0x6922e8c17b095d 0xf941fc426f84de 0x110622184408ba7) (w 0x34a2eac0eb01a5 0x1634276850b023a 0x175c090850a8baf 0x155c26b80d28baf)) (q (w 0x17661ec819689af 0x13b62c684ed01a5 0xef606183bd0795 0xf2e0c080fb02d5) (w 0xe2c16183690ba9 0x21a2eac0bb0712 0x6022edc02d0516 0xe441db45dd8252))) (q (q (w 0x178614183b68bbf 0xf9c1f8c44307e1 0x12da2f2c2430bc7 0x60a2f3c4c5040a) (w 0xbc0f545e9815e 0x17b60c681b08bd7 0x17be255817b09dd 0x17bc0be81790959)) (q (w 0x17c606f82d48bdf 0x1a2f9c0df0229 0xe642f345f58966 0x5f427845e7873e) (w 0x64c16b45f7895e 0xb6c16545f9831a 0xcd2165c4bf0986 0x130c16d82cb0812))))) (q (q (q (q (w 0x13d400342cb897e 0x1ac01d4409899a 0xaac260406b8436 0xaac2bc45fb898a) (w 0xb2e16584c68bfb 0x17fe15e82c306a5 0x502071c0bb01c5 0x5aa300c14b069a)) (q (w 0xb0c1c346038276 0xefc2104605857e 0x13dc1148508877f 0x160412f85648843) (w 0x68c0ff4607893a 0x112c20841ff8342 0x10ae21c842a8823 0x106c21cc44b084d))) (q (q (w 0x17262e484268897 0x7e4194c2c10651 0x131a0fcc341067e 0x110c214433f86ba) (w 0xd1c21c84328853 0xf0421383468c13 0xcfe19f84c88783 0x602213c047000d)) (q (w 0x1072305c0f501f6 0x540f5460d8882 0x184606e81148c1f 0x3da309c35d0691) (w 0x4c40c040f781f6 0x185e0b883a68c2b 0xace06082bd0565 0xe8a30cc0290109)))) (q (q (q (w 0x86413e461b84ca 0x9b6136826e8c3b 0x1052137c1290985 0x3a408844158846) (w 0x104e22184128847 0xcf219cc339064d 0x8641d8444385ce 0x63c0c882568c3f)) (q (w 0xf7e21e83de8c43 0x65e0cb81c507b2 0xa8a0e2c0a50105 0xb420443d983fa) (w 0xa42e746238052 0x189e18b83328c4b 0x692314c2150349 0x1894043462b846e))) (q (q (w 0x134c29484268c5b 0x7ee0fd8542884f 0x1a269c02d03d9 0xa92239c47b08e6) (w 0x30a0eec2a703ba 0xaf415843db87b6 0x11ee0fa82948563 0x142a2a1c4030849)) (q (w 0x75c129462f875e 0x6d416a425784ae 0xd3c1b941b5837a 0x174c14a46318296) (w 0x29c0c146338446 0x18ae11a862a8c6b 0x45231bc399076d 0x3c2f544238846)))))) (q (q (q (q (q (w 0x173414845eb83d6 0xf541f145cd8486 0x18e600081c70776 0xcba200c5430801) (w 0xa4216ec2dd03e6 0xa421f4c3e90b5e 0x4bc0c245438466 0x18ee07480e28b5f)) (q (w 0x17ba317c25b0c5d 0x3640ab463d827e 0x19060c184f08c7f 0xfb2317c2590c5d) (w 0xe541db43ed8806 0x191604f85f68c87 0x191e0f4801103c9 0x6c2324c0db05a1))) (q (q (w 0x13c20d8c1e50c8e 0x38a325c5ef014a 0x19360a981550026 0xe8a176c2ed0c91) (w 0x193e19786498c1a 0x16ce16785b305ad 0xd52328c0eb05e9 0x1a1aac369027a)) (q (w 0x4fc0aa81530026 0x13d4266828b0bde 0x174c14744cd8c86 0xd941d642238446) (w 0x194e0fa8454851f 0xd4c1ac814b06ed 0x77605281dc86ef 0xfd232ac43706f9)))) (q (q (q (w 0x2bc32243f58806 0xf6614183d88807 0xb22322c0b10bed 0x4c0a9465781aa) (w 0xe542f0465982aa 0xace0c982b28cb7 0x502158c0c10561 0x6441034141817e)) (q (w 0xdce1618372840f 0xad21bac2c306e9 0x2f407a42b58182 0x8260c8820881eb) (w 0x73a1b8c2c306e1 0xb0419341cf831e 0xbd615f82f4864f 0xcaa15fc2bf05ed))) (q (q (w 0xb0419242f78582 0x2fe05f8600864b 0x134a07bc0bd01ed 0xb0c318432b8516) (w 0x77614281dc89a7 0x71a15cc2b905c5 0x2dc09c41c78312 0x4e615d831c816f)) (q (w 0xab20c3c1870351 0xb0419c40b98172 0xab6022863e8353 0x18e215dc0bd0c15) (w 0x12a42fa41898312 0x316062800685c7 0x218ec3b90001 0xf1406140018776))))) (q (q (q (q (w 0xee61e380c28673 0x5fa061c3c90185 0xf5c1e1417f87a6 0x5fe21e817e8777) (w 0x30a1dcc4310771 0xfdc18e40c38832 0x61ea8000863b 0x1a05dc0bb000d)) (q (w 0x30400340c7818e 0x2f605e80068183 0x1a1e1c4e1000d 0x139c00343c589d2) (w 0xf262478006878f 0x1a1e9c4eb000d 0x114c00343d589c6 0xe00180d2800f))) (q (q (w 0x2e2069c4d501a5 0x137a05cc2b70316 0xaf415a418b8a8a 0x84e10984d2856b) (w 0x34a060c1930181 0x77c0d440d38a8a 0xade2a383c28353 0xf1a1e1c54f0789)) (q (w 0x125c1e443c58a9a 0xf262a883d2878f 0x1a1e9c54907a9 0x69c0f2400788b6) (w 0x6bc07082d687ab 0x8b4201847487af 0x106609f864a87ef 0x214218c0470811)))) (q (q (q (w 0xd5c31e864b0c46 0x13d415883530732 0x18dc32543538cb6 0x85c10c843d854a) (w 0x13d427f81a506a6 0x114e1c683b686a7 0xd4c10782110879 0x84627a84ff034a)) (q (w 0x19021a9c0030b85 0x81c1ab84198832 0x68c32d84f50562 0x68c10343578422) (w 0x6cc1ed443d8422 0x123e325864088b7 0x13d4158841906b1 0x11c31d42b18cb6))) (q (q (w 0x13c40c2815502a6 0xe641a6864b0bde 0xac621e83570562 0x102218ec31d079d) (w 0x6c21a6c1550026 0xac427a81f70392 0x7920d8c2830422 0x28c32241c9839e)) (q (w 0xd0408083288147 0x45c0c24211867a 0x11c07081568563 0xe9219ec4090653) (w 0xc20443418c1a 0xcf619e85ee86af 0x6c60d885e10732 0xc5c1a285c90745))))))) (q (q (q (q (q (q (w 0x102a1acc35d0556 0x150412143cf8882 0x90c2f182208833 0x10f6102822d007e) (w 0x89224bc20509ed 0x16cc04181a7007a 0x14402982a90956 0x13fc1028243068a)) (q (w 0xcd415884f08107 0x5c41d38447077e 0xc5c281839d09de 0xd7428082db0c9e) (w 0x10641d342258a0a 0x20a158c17100aa 0x10fc1f283ef0872 0xe7428183170746))) (q (q (w 0xed410282b109de 0x13dc282850906ba 0x9640f7829f044a 0x20e0d885070a12) (w 0x896281839d09dd 0x125c1ae83590562 0x87a1acc5050a02 0x69c21f83e507ee)) (q (w 0xad418b85b30746 0xac4277839d0a06 0xd7427f84f5040a 0x14140d885070a12) (w 0x5c418b82248833 0x13da112c3a70746 0x20c15383590832 0x6c42838509076a)))) (q (q (q (w 0x9d4248821504b2 0x142c2f0826709f2 0x13d427f81a504e6 0xd1417d83a28107) (w 0x10e417dc4410482 0xd74219843507de 0xd641fb837c86b3 0x7f4153821105b2)) (q (w 0xac4277839d0a06 0x85412c84f7040a 0x99c27c82750922 0x14241ae85e1076a) (w 0x9cc28581b10a0e 0x20c27a84ff034a 0x69410a82190712 0x10f2041c4f509fe))) (q (q (w 0x3f417b41fd80a6 0x9ce186831304cf 0x2ea13ac1170301 0x97c0fe4359801e) (w 0x29424884ab03fb 0x100c23a84f10156 0x106614d83b687ef 0x142a012c0250109)) (q (w 0xfde32583f70726 0xf6a158c25f0561 0x13e221ac31b0632 0x190432583f7073e) (w 0x6c4283850909ee 0xdac1c443f78bc2 0x9ce0e68272887b 0x97c16c835b0c9d))))) (q (q (q (q (w 0x2ac248838b0712 0xac2254c31709e2 0x12441c4835b092e 0xac627882350156) (w 0x13bc1ce84a90a05 0x8d428281ef0562 0xac421e850a8563 0xa940d8850707b2)) (q (w 0x20c2f083b50546 0x13d427f81a5046a 0xd0419741b187ee 0xe240b882d906b6) (w 0x13c405584910716 0x142c1ec8505062e 0xe7c1c8850309de 0x7bc0d884f90736))) (q (q (w 0x17841da82a50546 0x6941fb82350106 0x90a041c4f509fe 0xd5a0d8c05304be) (w 0x39c15c42a589fe 0x9e413d81a481cf 0xcd4072837e84f3 0xc5c1d1427b85c2)) (q (w 0x4e620b81388563 0xa92157c2af0619 0x39c1c042b981d2 0xa42073c19506fa) (w 0xac21abc3a70b8e 0x6e416842b186ba 0x3c40b743d985ae 0x67c173821087ef)))) (q (q (q (w 0xb9e09f81528423 0xc3418981e104cd 0xa4c2e383a884cf 0xe2220bc26502e2) (w 0xbac167443d844e 0x12a6172838a892f 0x93a269c3750711 0xdb41c342098412)) (q (w 0x6840d18082849f 0x13561ce83b68107 0x84226fc3690711 0x100414942118376) (w 0x9040e183d489c3 0xf561f283ef043e 0x9cc13381a30411 0x9ce07682f484cf))) (q (q (w 0xeda271c39b076d 0x6540c344e7871e 0xcc000818907ba 0x90412180090032) (w 0x71a000c221043e 0xc32004c5d907be 0xb9407141878566 0x254149418985e2)) (q (w 0x734133419583ea 0x99e2008332839b 0x61a000c2050001 0xa420c3c1c3058a) (w 0x68413e430d886e 0xf5610283d484fb 0x81400081870481 0x61e1f783e505f2)))))) (q (q (q (q (q (w 0x60a0ebc1d70c51 0x4c415243dd8096 0x10de04c818287bf 0xfe2274c0890305) (w 0xb520c3c291030e 0xa52275c0e1035e 0x7cc16f85418caa 0xfb61f6842e8a8f)) (q (w 0x125a2a4c35b0691 0x77c0d241ab8356 0x153e0d18326892f 0x7d423d84010669) (w 0x16ce10282208aa3 0x73210fc205043d 0x9a410441cd8736 0xa0c27342098c56))) (q (q (w 0x171e1b6838884d3 0xb3a1efc12d07bd 0x7dc31545c985ca 0x141c1ea84f68bb3) (w 0xea418b8503072a 0xa441fc83fb0882 0x178e113850504b6 0x115424881f5082d)) (q (w 0x17bc18b80a10132 0xe6c1cf850309de 0x2a424844178112 0x7d41d08455044a) (w 0x60408b83350662 0xf8c00e81c68743 0x1541de824500ce 0x26422a84910236)))) (q (q (q (w 0x13bc2f7835f0142 0x140c1ca839d0a0e 0xc5c18d8319066a 0x178c1d483a703de) (w 0xfbc1df84410742 0xfe41ff83fb0776 0x13e412d8291080a 0x141426584fd082e)) (q (w 0xedc04482d9044e 0xc6627d850b0306 0x41afc4cd0a0d 0xbd418b82c50a06) (w 0x13cc08b80ed0662 0x616c85050996 0x6021cac63d0a0d 0xf941f783bf0002))) (q (q (w 0x18bc14883f907fe 0x22414384f709f2 0xe1418c83b50306 0x6fc11384fb0a16) (w 0xc6607681808003 0x600081bf057e 0xe1c1db835b0449 0x101610b837487c7)) (q (w 0x18f41e544cd870e 0x18f40a945e38bde 0x4d406684cc8beb 0x18060c181810152) (w 0x142a305c4d50bdd 0xfec220850507c6 0x180424882650522 0x60c04482270a16))))) (q (q (q (q (w 0x124413283e28c03 0xc5c281860b0132 0xfec1df84410666 0x11540fa847b07fe) (w 0x142c2828601025e 0x2240c08117044e 0x99c23d43e38306 0x4ac152426783ea)) (q (w 0xc5c1338455025e 0xe1c1b486430a06 0x89c285850507c6 0x60c0448181022e) (w 0x54a1f1c00109f6 0x9941ab46018282 0x99404a83568c1b 0x17d42f182b886af))) (q (q (w 0x55400980488573 0x4d405680a102a6 0x18a606580cd0296 0x18a41ba828b0571) (w 0x85c1da81810306 0xae600083e3070e 0xeda1f1c0990c15 0xa441fd8441044a)) (q (w 0x2241f1849104ca 0xd743218506844b 0xf6a112c227044a 0x7cc170836102ea) (w 0xcc41d183a903e2 0xfec1df84410666 0x9940a1829107fe 0x2a40958491054a)))) (q (q (q (w 0x13f41338455025e 0x22408b84cb09e6 0xc5c11285028287 0x13ec0c081830286) (w 0xe9a0f8c509044e 0x10d41e8826102ee 0xe0413d815b0186 0xff41df84410b52)) (q (w 0x11ec0bd83ff07f6 0x115423a84ab03ea 0x18c05480a70132 0xc6c26584f309fa) (w 0x30e044835d0a8e 0xd141a38203016d 0xce420383cd0172 0xb8405cc435077a))) (q (q (w 0xdf42d8817302e2 0x10e422085a9074e 0xa441fc83fb07fa 0x151c061849104ca) (w 0x132c27984fd06ba 0x30e18d83170112 0x178c2fa80e90269 0xaba0bbc0a90132)) (q (w 0x78e1da85ad03c6 0x11540ae80ad08e9 0xd840f981f5086a 0x16c41c1833506c6) (w 0x16a40f1850105b6 0xa441ff83fd077e 0x141c0bb849104ca 0xc5418b85030186)))))))) (q (q (q (q (q (q (q (w 0x60c08b80890286 0x132c27984fd0302 0x5de1da82270a0a 0x7c20f1c20f040d) (w 0x142427d850502ee 0x628580010572 0x2e20bbc1db0045 0x5cc0b882e105be)) (q (w 0xe8c1be85b102ea 0x10e41ae83a70562 0x16a41fd844107f2 0x30c1d140b987fa) (w 0x61c28341db86ba 0xa1c1b484f709f2 0x115409583b7054a 0xc5c0fa83a10a06))) (q (q (w 0xcc419a83a7062a 0xe2416c80ed06b6 0xefc26584f30716 0xa441fd844107fe) (w 0x17d20c3c1170112 0x76c283863d069a 0xfec22081870a12 0x7c60c080890522)) (q (w 0xd7a0c3c1870301 0x140c0c3850903b6 0x28422a8267062e 0x14140c0811703e2) (w 0x22414883fb0882 0x142c27d80010306 0x76e02a8242830f 0x11d40f8c22b09ed)))) (q (q (q (w 0x7ce0fa8455015a 0x80e1ff83bf066a 0xb6410181f30525 0x7ce08b80890716) (w 0xdec21a8173074d 0x110419a833305c2 0xa4c1ff83fb077e 0x2b4248845503ea)) (q (w 0x8c411984750c6a 0x45c0f98509045e 0x132c27984fd0302 0x60c28281870112) (w 0x61e28584fb0002 0x142411980c30285 0x141c09a80ed0716 0x5b40b7863d01f6))) (q (q (w 0x11d42f7818100b2 0x105c05480a70132 0x96c13284f90922 0x142c2828183030e) (w 0x2ea000c00109f6 0x1640b740c38026 0x61e12e85cc8287 0x7ce10f82050bc9)) (q (w 0x3de08980f70229 0x12320eac1d5039d 0xee41f04203812a 0x83e1cf83b6840f) (w 0x55a0eac1d503d5 0x11c29e422581be 0x2f405d8114845f 0x6340c7832a8463))))) (q (q (q (q (w 0x9ee0a0815484c3 0xabe0ab80e30196 0xa5e3138401052d 0xb641ad83410661) (w 0x162a15cc38b0712 0x4b40c042df8c0a 0xc060e1830085c3 0xc6e157800f02ad)) (q (w 0x46007801105ad 0x170a195c39f02dd 0x8bc0434341808e 0x55c1a08152869b) (w 0xd7e1b281408683 0x8f21b0c04709b9 0x3a40c04363842e 0x5540a9804701c6))) (q (q (w 0x6e60dc85ec86d3 0xdee18781d90625 0xe0e0be80750729 0xf0a1cac3930761) (w 0xa1d0c5890006 0xd4a1d4c121023a 0x13421e6c121023a 0x43a1e8c51b0006)) (q (w 0x34c00180bd0176 0xf862e5842e87b7 0x43a1f1c2290b99 0x17321acc11106b2) (w 0xa2c30c4407840a 0xf6c0778358882f 0xb8a1edc4b3097a 0xdfa21ac4bd0006)))) (q (q (q (w 0xc2e7437f8c12 0x562259c53101de 0xac2e744d1808a 0x9e01385ce89e7) (w 0x38a186c30d0701 0x14321c0c00f005a 0x3742e745478b82 0xaac2d382c88b5b)) (q (w 0xf8e10283e28b83 0xdc61b8861f06e5 0x129612d825d0949 0x178e142809f0109) (w 0x124a270c4e10669 0xcaa2f2c51704ba 0x9942b9432b80b6 0x11a2252c4a50936))) (q (q (w 0xd22234c46d06ba 0x16ca2fac3f30856 0x78419343e987d2 0x129625286068c13) (w 0xeb4303c609075d 0x8cc04b82668c13 0x3400981128c17 0x18660ab81530b86)) (q (w 0x47e092811f0869 0x40406480cd07b5 0x187e09f816a87b7 0xe1c1c481bf0ca1) (w 0x684328838a8c53 0x18be3148375042e 0x3940a381d308b5 0xe941d1832f01f2)))))) (q (q (q (q (q (w 0xb6c19840e58662 0x51e19b824e81f3 0x18620e9c181095d 0x374171432f81be) (w 0x116e07082e2874b 0x131a318c02b05c5 0x18e611382290716 0x170c31dc0bb02a5)) (q (w 0x108621084fa8c7f 0x1916292822d08ed 0x192e284822d09ed 0xafa32ac04708e5) (w 0x8b425a465b837a 0xb7a32fc4c70cbb 0x11fa330c5750452 0x15fa331c229045a))) (q (q (w 0x122633184890456 0x15842aa823308f9 0x4840c2447d8912 0x9c21380848cc7) (w 0x14ac115852f050a 0x2160c185d108f2 0xd3e0a5834f0281 0x442332c5ad02ad)) (q (w 0x4460de82f50676 0x199e2e884270cc9 0x14f2334c14b02a5 0x8ac25a80770b76) (w 0x1dc2dd84728a7b 0x16ec26e447388e2 0x11cc29e84b900ee 0x14f61d2815688e7)))) (q (q (q (w 0x11cc05280ab00b9 0x199c042817b02be 0x5ec32f847080bb 0x54c06e804888e7) (w 0x19ae1a785bb82aa 0x138c1db83970bf5 0xc04128466d8592 0xd1c12c816104a3)) (q (w 0x13042fd8171074e 0xe5c1cd84c9098a 0x11040bd83b70bbe 0x19b420584130852) (w 0x5ec06a80df097e 0x54c05f83b68603 0xa04246866b0602 0xd6c0bd815f0156))) (q (q (w 0xc061c582d90712 0x19ae25c822b0969 0x89c23884730602 0x174333808502f6) (w 0xe9c1e782c88603 0x157c13281710556 0x12642ad85590ac6 0x8ac24143cf8aaa)) (q (w 0x99430b44738af2 0x120e115846f0916 0xd140b0820104a1 0xe9c12c82ab068e) (w 0x12742c0857d02e2 0x104c21484410906 0x121c115857c82c3 0x12042e0843e8403))))) (q (q (q (q (w 0xb22128c22b0906 0x15dc0b082ab0816 0xf3c239820104a2 0xedc2ef83970736) (w 0xe2c16c838906b6 0x35406f822708fa 0x29402e82890132 0x58633380850602)) (q (w 0x95c1b2836704fd 0xd3c05f814104a6 0x2640b081530296 0x17423e83890512) (w 0x21418080a502be 0x21a0b0c2270cce 0x34c1e64201805a 0x52c0c08121023a))) (q (q (w 0x94e08e818084a3 0x177431742578baa 0x66405d427f8c0a 0xe2c2ee86510603) (w 0x9440a980df008e 0x11f41c482010c0a 0x199c04280a500ba 0x52c1af405d844e)) (q (w 0x80412b827e8403 0x55c0aa80df0296 0x11f41c4805d00fe 0x2140af8227014a) (w 0x7d4270405d8cce 0x130c08b812708a2 0x11c2100c5dd0302 0x81c0e342518cd6)))) (q (q (q (w 0x193c19a83170236 0x2418b82b88237 0x89c08d81b30062 0x261d38447077e) (w 0x82c00485dd0985 0x8400e801f006a 0x19c03281db048a 0x112421f83bb07de)) (q (w 0x129c12f8171074e 0x123402a84bb0962 0x2616c835b02f6 0x180406b82530869) (w 0x24264836506da 0x22411383890716 0x114405584b708e2 0x57c0b082510162))) (q (q (w 0x1740bd80850cce 0xa8c0d483b28013 0x11c4004865e803b 0x192a004c17b00ba) (w 0xa9c0d281bd0716 0x294041828503ba 0x7e27f84f5044e 0x11d400f81f109f5)) (q (w 0x57c00485470bde 0x2740c1400982f2 0x1992010c547003f 0x19841e640318086) (w 0x5540a480d309ae 0x4841138043009a 0xc404e8185023a 0x86004815f0042))))))) (q (q (q (q (q (q (w 0x60c02180270bc5 0x17a42a34031813e 0x240af80210062 0x10d41b684c88043) (w 0x604100811d04ca 0xd609081808063 0x131c16c83890062 0x123425a82290c72)) (q (w 0x12e40c18089014e 0x12bc00482270bd2 0x57c01085ef02f6 0x4c409684348013) (w 0x16cc1f6834a8043 0x3ac0894031840a 0x4440f5404d81da 0x73c2d2405d8372))) (q (q (w 0xe341474065833e 0x89c1c5847c80cf 0x27e13080ba810b 0xfda08dc1930569) (w 0x2b42d74149873a 0x6a60c781d682c3 0x138a0d9c393076d 0xe4c0a141b9850e)) (q (w 0x71e2ff83768287 0x8220ebc6050c51 0x34c1a941db846a 0x73614381cc83bb) (w 0x1720edc28103b5 0x3f4193405d8846 0x2dc00c831c83e3 0x9040198041028a)))) (q (q (q (w 0x16cc1a583450486 0x61a00cc2ab040a 0x1542034033840a 0x10202ac25d0083) (w 0x18404340418012 0x9c2d6811280c3 0x6040af85d10a8e 0x2de0068156804f)) (q (w 0x12e20a2c11305c6 0x37c0eb42018bc2 0x13e412e8040840f 0x124427d850709ee) (w 0x81c0ab404182f2 0xb441ec82be8413 0x8d600682e28417 0x16820e2c2850389))) (q (q (w 0x27a120c59305b6 0xd741ab409f81ba 0xcf2122c00902e2 0xe1a128c17902be) (w 0x2940c1425785ca 0x5e40af848e84ff 0xa3e0bc86408503 0x13ec04a83430081)) (q (w 0x13c409984550922 0x141a151c179004e 0xa042ef82a308a6 0x13c40af85ef086e) (w 0x3541a042a382f2 0xe6c28182ab0592 0xe1c16c83b70082 0x169c28382450a12))))) (q (q (q (q (w 0xda41ad83f9027a 0x5c4132860d0522 0x140400482a30a16 0x13ec04a84f504a2) (w 0xa9421b84910502 0x57c2f7812d0262 0x9c278813308aa 0x4f4020417182f2)) (q (w 0x5c403f828902aa 0xa0427d8095051e 0x115415284370922 0x9c099812d0262) (w 0x5e4278815f0bde 0x5c605081828083 0x3a4071804704f5 0x93c1c383650c02))) (q (q (w 0xcd416c82db0a12 0x25423d83ff077e 0x11540fa84370922 0x2427d800102e2) (w 0x57c2f78027022e 0x1414128850109e2 0x17bc13f81790082 0x1060bc84f102be)) (q (w 0x9841a080dd0175 0x5e6333804082bf 0x9c093815f08a1 0x7d40bc817b0082) (w 0x9160af804082f3 0x122127c02b0c1d 0x93c2e882518bd2 0x14f413dc0410506)))) (q (q (q (w 0x91425c804103de 0x1020bcc17b02f2 0x1ca140c17b0c62 0x9642468471006e) (w 0x88c0448095012e 0x69c0bb84b50c66 0x12e414081eb03d2 0x5e4004803d04f6)) (q (w 0x47421a812708a2 0x5ec01385d10242 0x52c0aa40378082 0x75c1654073870e) (w 0x55c0aa80d50296 0x8940bc832d022e 0x9c090811d086a 0x69c02085d102f6))) (q (q (w 0x104318803703d6 0x14f4020403782f6 0xe94020417782f6 0xfe423d41e982f6) (w 0x60c2d9808907ca 0x7a40a9813d098a 0x12dc25a8177007a 0xdc14182870972)) (q (w 0x10d409384510012 0x9c0208121023a 0xa5201bc5d102f6 0x5de2e8800909d2) (w 0x60c00a80af0091 0xcb432d82250be2 0x9c0208121006e 0xe3c1d741e98ba2)))))) (q (q (q (q (q (w 0xa8414f829d003a 0x374128401d8306 0x47421a813d02a6 0x1042e880270242) (w 0x131409e815502f6 0xdf41ad801d067e 0xb6c19a841f0b52 0x45c00481e9097e)) (q (w 0x48408e843502f2 0xdc2e880270082 0xb8a00ec17b098e 0x242df8471008a) (w 0x49c0bd84b908a2 0x2602080270ba2 0x17c40f4c01505c5 0xefc19a82db097e))) (q (q (w 0x5e408b800907fe 0x74090865b098e 0xdc19680270ba2 0x5da111c17b0082) (w 0xb6c19a84250b96 0x45c1118225097e 0x5ec25c84c702f2 0x760208027003a)) (q (w 0xa840dd804b0479 0x81c088836f0716 0x54c08580df020e 0x7401b818302aa) (w 0x48408e8435065a 0x17440bd80270082 0xcd420080088223 0xe1c1c482d90542)))) (q (q (q (w 0x60c088814b0412 0x5e41968117003a 0x104090811d086a 0xdc2e8817b004e) (w 0xc3c1bd82f68013 0x34c1d48230803b 0xada01bc11d0242 0xc1e441118752)) (q (w 0x91400441778b16 0x5e618b82668013 0x15f42b285b30aa9 0x157c1ae8562840f) (w 0x91413785d08447 0x5ec01380410012 0x9e00282e28013 0xb8a020c04b0091))) (q (q (w 0xf8a0bdc40902fa 0x4c0bd423180a6 0x17bc09d815502a6 0xf7c0c0417b8bba) (w 0x5f40108180848b 0x860bd85dd048a 0x12e20bdc39902d5 0x8b411484710806)) (q (w 0x8cc132830c848b 0x7be0f7862684a3 0x1632137c0150091 0x9ee2c5858906ba) (w 0xf242a9835d0741 0x772140c27b0006 0x41c0c0428f8276 0x112c198429d8c06))))) (q (q (q (q (w 0xa7e15582db068e 0x7aa150c05f02dd 0x13a425742a3802e 0xad601084ae854f) (w 0x4ae095812f051d 0x55a097c13f02f5 0xb64275417b802a 0xae62d8837d097e)) (q (w 0x4fc173801302a9 0x36414781548597 0x100431342f78026 0xc760fa8293061b) (w 0x8d611282350be5 0xf6c187861f0566 0x2425680f3073a 0xd0e3188114867b))) (q (q (w 0x12f41a7c28f02a5 0xd0e077834286a7 0x12da1afc3930759 0xaa425a824d0062) (w 0xf41db830f0622 0x106425c4365844e 0xd94260831704ce 0x2240808117044e)) (q (w 0x3ec00484ad02de 0x8408f85f686cb 0x46c13782d686cf 0x12b40258365073a) (w 0x12b2137c4c50012 0x11421b2c0090686 0x17dc095818304de 0xd9c26182f506ca)))) (q (q (q (w 0xd4c080835f0992 0x4dc17384bd01da 0x55c00484ad0276 0x6040a98389037e) (w 0x2425683430bee 0x4dc2fd834684df 0xdcc1768153097e 0x68c0f083af06b6)) (q (w 0x324065811b064e 0x2425682e7098a 0xbb631885b683c3 0x8021b2c009095a) (w 0x10b41df833303ea 0x35c08b836503c2 0xc542fb81250986 0x784176832483c3))) (q (q (w 0x35c0648009095a 0xd7a0f0c5f7024a 0x1974238420186e2 0xc9611685b285db) (w 0xcce1c9860706bd 0xe4c100854f06e5 0x92c15043338666 0x9e4136805e8497)) (q (w 0xe4c0b78027097a 0xf02136c009095a 0xa4418883f90bf6 0x5bc03182a70496) (w 0x5ac09b812f098a 0x18e12c8009095a 0x12340348183095d 0xe1c1ad83ab00c6))))))))) (q (q (q (q (q (q (q (q (w 0xe4c0b78227037e 0x92e1368009095a 0x60c2fb80dd0685 0x24256806905c6) (w 0x11c4022804e84f3 0x18c17184b50456 0xeac1478279091a 0xe2417981c106b6)) (q (w 0x12f425f824b0716 0x5bc0b5813b00d6 0x9b400484ad0726 0x1ae09580b280c7) (w 0x17dc0c1818100d2 0xe2c0db823b0be2 0xa34136806305d6 0xe4c0b7816b097a))) (q (q (w 0x17a031c009095a 0x18c25c826b04ee 0x24256839302de 0x7061ac85f680c7) (w 0xa3c076824b8302 0x2425684bd0646 0x404125426b804e 0x9ac0d282f3051e)) (q (w 0x9c0b584bd0716 0x18c1d883af06d6 0x92e00484ad0726 0x602135c313064d) (w 0x8ec257818300d6 0xa341c9816b097a 0x65a035c009095a 0xa4400d825d04c6)))) (q (q (q (w 0x172c16e82fd05fe 0x10b421783bf082a 0x130c26085fb068e 0x6940e88321063e) (w 0x12c425e82a700d6 0x5ac09b84c50976 0xebc1b5835b004e 0xe4c03183b1062a)) (q (w 0x24256812f097e 0x6e1258227091a 0x18ac0ec81db00bd 0x12f4125801b0972) (w 0xec4013812f02de 0x24256839300c6 0x3400a81e68037 0xc8c0ef82f702ae))) (q (q (w 0x2425684bd03b2 0x3e00780b680d7 0x2de0de81bb0715 0xd220cbc1ad03cd) (w 0x17d412341ad87da 0x65c25a81c3040a 0x1ac0d2800f016e 0x6c0a184b705c6)) (q (w 0x4dc09784c5097a 0x9c0b7805102d6 0xebc1b5835b0762 0x24256839300c6) (w 0x79c0da84968037 0xb8c070800f035e 0x10bc1fa82470386 0x12d425b82050692))))) (q (q (q (q (w 0x14425e83b7050e 0xd6c1b5801b004e 0x4dc03183af0762 0x4bc0b5816f098a) (w 0x6e00484ad0726 0xdd2031c2390091 0x54a035c13f0276 0x101403580cd05ee)) (q (w 0xb8c1658387042e 0x6c00484ad097a 0x75c01085f6834b 0x10d20d7c0dd01c2) (w 0x4ec2fb826f0632 0x12b41c281af02a6 0xd9c13941b58012 0x4ec0da85f3021a))) (q (q (w 0x12b400781af02a6 0x6940df83850012 0x43e08f810e821b 0x1842086c10d05c5) (w 0xe2a08fc2e3001e 0x47c2fb81a58632 0x81412341af821a 0x9341fa84b7096a)) (q (w 0xd1c188842f0386 0x7a416b82a90236 0xd6c1da816f00a2 0x4dc17384c502ae) (w 0xbd41a981810202 0xe240a9806b0342 0xe2c00484ad0036 0x47c2fb8021021a)))) (q (q (q (w 0x97c32441b5835e 0x1c418b848d0662 0xe7c0b384c1096e 0x3fc0da83b709aa) (w 0x60410c821d022e 0x12b40a9835300d6 0x130c00d84c90012 0xb641c4835b0042)) (q (w 0x43408f85f70716 0x179c1a44071835e 0x4dc20d84b50872 0x60408b81690662) (w 0x842618009095a 0xe2c16c838906b6 0x1314086811f0bee 0x55400982e281ff))) (q (q (w 0xc5c07f8167021b 0xedc26a86370982 0x6c2648009095a 0x47c2fb80210986) (w 0x116c31740ff80e2 0x3fc1da8603025e 0x2425684bd00e2 0x47c2fb80210036)) (q (w 0x1c608681528037 0x54207fc317053d 0x43c08a813b001a 0x17dc00484ad01ba) (w 0xb6c26182e30042 0xb8a086c01b098e 0x33409d815305ee 0x47e00484ad097a)))))) (q (q (q (q (q (w 0x169c08b841b0661 0x35418b82c90302 0x13042fd84c9095e 0x5ac1ce839302a6) (w 0x35600484ad025e 0xc5c14f811703a5 0xe741c984c10992 0x4bc262801b098e)) (q (w 0x35409b8009095a 0x6be08682b50986 0xc5c158820d01c9 0xccc080820081cb) (w 0x3942648181036b 0xefc219843f0b62 0xd1c1bf842d0872 0x129c25884c10bf6))) (q (q (w 0x131400d84c70976 0x47c00484ad025e 0xad426180d5026e 0x12d2072c1af021a) (w 0x107c2d485b1048a 0x8040c183150662 0x12f40c08117079a 0x4bc013801b098e)) (q (w 0x35408f8009095a 0x6bc08682b50986 0x40418740d5895e 0x3540c0801d803a) (w 0xb1415984af01ca 0xad400484ad025e 0x78422840d5835e 0xa3c18783590246)))) (q (q (q (w 0x12b401384bd067a 0x12fa072c5f70012 0x43617180d507ae 0x24256812f0236) (w 0x43c09d8152823f 0x12b401085f701be 0xbb415c410f8012 0x3840ab81af808a)) (q (w 0xd1c21c843305c6 0x5ac09b810d0552 0x43c261811f073a 0x6c26380d5097e) (w 0x24256812f098a 0x12e41f184b481ab 0xedc1248299096e 0x9640448051098e))) (q (q (w 0xe4c0b7835b075e 0x4bc26280d5067e 0x60c00484ad0036 0x3940da8358821b) (w 0x4342fb82350566 0x5ac09d8027065a 0x131406a833f0726 0x24256801b025e)) (q (w 0x841b381c081cb 0x5ac09d80e50986 0x131406a833f0726 0x12b400d8027025e) (w 0x37c0a9401b8012 0x3bc0a482ba81ab 0x58c25784bd051e 0x2425680710036))))) (q (q (q (q (w 0x12f41e6814481cb 0x364013813b095e 0x12b403882e301ca 0xf9419240278012) (w 0x7340d784b70866 0x32407a84c5067e 0xde409f82b308e2 0x9c25a82ad0036)) (q (w 0xb5425780210986 0xf40e980ed002a 0xb8c07280d902ae 0x43600484ad00e2) (w 0x80425c83150c15 0x130c1bc810d04d2 0x59409d813f0042 0x32400d802701ea))) (q (q (w 0x12bc0958451022e 0xb8c1568471097a 0x74c00484ad00e2 0xf942d9410d81ca) (w 0x11ec0dc83f9096e 0x89c044829b0972 0x131c1c5818309aa 0x55c01e84b5021a)) (q (w 0x4fc26280210986 0x9c07a82e301b2 0x39407680c90036 0x12bc0e9812b08a2) (w 0x2425684bd00e2 0x55c06d828e8037 0x13341c5402782aa 0xf4a072c2f100e3)))) (q (q (q (w 0x2f2086c5850006 0xcec0f2410f8006 0x51c1d683b5070e 0x47e0c6818f01a6) (w 0x13ba0a2c0c70c01 0x6240a241478012 0xcec1da80670c8e 0xb7c1c382ef0352)) (q (w 0x1854096811f06f2 0x6041d983ad0712 0xe1a033c5dd06be 0x19e0c08067066e) (w 0x18ea08fc39302d5 0x774001812d01a6 0x185403382c306da 0x18ea033c181025a))) (q (q (w 0xb7c096c1dd0006 0x13720a2c0d306f2 0x24c22641498006 0xfc2894165812a) (w 0x117a0c4c477095a 0x522046c08d011e 0x9fc01041498aea 0x6be00485168353)) (q (w 0x144a0d4c3930352 0x69e16781a7043e 0x69c28e80190a25 0xfe41f283ef0872) (w 0x27423b82330a86 0x179424980950306 0x133c287852508ae 0x19c004851f0a46))))))) (q (q (q (q (q (q (w 0x4cc1c6838f0236 0x6041c981a9051a 0x2428a4133886e 0x841c983910266) (w 0x54c06181548267 0x6a60be801a8187 0x64c0c8819d038d 0x6e612d82928323)) (q (w 0x4e20ddc3e1068d 0x7d40dc41398772 0x6f614583b68373 0x70607d81010621) (w 0x70e0eb814b0c5d 0x184a0e3c0d70c01 0x8141a441d1840a 0x1406e861883a7))) (q (q (w 0x76607d816e800b 0x5ba015c02b0229 0x10ac2a440fd81fa 0x90c11383f30712) (w 0x5be02982050b9a 0x7661da81d90301 0xa440fa82290b39 0x2e40ca41db8526)) (q (w 0x8ac23c41df84ca 0x8540df823c83c3 0x44a0f4c389070e 0x43a106c12301ae) (w 0xb041af410f81a6 0xa2c2fb42158586 0x3f61da80fc8433 0x3f412a830701e9)))) (q (q (q (w 0xebc0b683b10426 0xed40a1827100b2 0xee10e803a81eb 0x193207ec0db0c01) (w 0xc0034143851e 0x5ac32c80bc800f 0x52c1af4213876a 0xf1a10ec3b50402)) (q (w 0xc1e242358006 0x166412d856a8473 0x43e07d810e8477 0x22e0458091089d) (w 0x4b2122c0cd0c11 0x33409a40d381a6 0x80c22840cd8196 0x3a40ab408b8116))) (q (q (w 0x80e0108000825b 0xec41d681cb0c39 0x2b409a81010382 0xa1c1da81830302) (w 0x86414580208383 0x141c09b816e8397 0x13e4097811f036a 0x6a40a384ab0922)) (q (w 0x3ec06680890516 0x4041d882590382 0x2b40e58181026a 0x86414386350306) (w 0x6a427b40fb876a 0x3ee14580fb036b 0x10820e0c28b0351 0x4dc1c1803302de))))) (q (q (q (q (w 0x13e4109805304ba 0x51c27a84ab0922 0x58404582870382 0xa2c10c863501f6) (w 0x13ea029c28b036a 0x14e14580530352 0xa2c02981a90405 0x7a41d740538432)) (q (w 0x3ee04784788117 0x8e2001c00309b5 0x15a400141618b0e 0x5be11985248007) (w 0x60c0c0807f0259 0x1e2308006825b 0x5942378097089d 0x5be0b7847682cb))) (q (q (w 0x6d62d082650945 0x3a407682e700e1 0x25c23841cb8196 0x23c22640978122) (w 0x165a047c09708a2 0x15ba04bc59d052e 0x15cc26c856d0172 0x2e629f85710936)) (q (w 0x1b4037821b0071 0x1b60e083b68073 0x1492037c07300e1 0xa8c15740738012) (w 0x3f20f4c1570636 0xb840a140fd8196 0x6fc26941438c0a 0x4ec03882f50342)))) (q (q (q (w 0x16c42c141a18c9a 0x5840bb828f0502 0x11a42d841bf8276 0x84e235846308ce) (w 0x60210cc0cb01c9 0xcdc09941cb8396 0x6040a583af0766 0x5060a0864c8437)) (q (w 0xe241b6860101d6 0x179428a40eb8716 0x55c074828e8467 0x8e610a818102aa) (w 0x7e2123c1c10365 0x7e6064813105d2 0x4d2124c2190285 0xf74037424b8202))) (q (q (w 0x190a037c2e50716 0x3340c0424d8382 0x97608c855084ab 0xb420e5c1cb0341) (w 0xac206dc0db01da 0xf0c1e383d304ca 0x8d2131c553078a 0x3c400e4235893e)) (q (w 0x10dc0d4401d8302 0x554023863e81e3 0xb841e84269827a 0x7e4004851104d2) (w 0x7e60e086430352 0x182062c0470189 0xe5c06281570702 0x241e88511076e)))))) (q (q (q (q (q (w 0x10dc1b4813d0c2a 0x7e40d481030382 0x110c18185c880c3 0x85c11e80b7036e) (w 0x18fa05bc4a904ae 0x103c07340c5831e 0x5d41d183bd0272 0x11042d4815d02b6)) (q (w 0xfec1fe82510c1a 0x14940b7854306ba 0x146429384930a46 0x2dc0048477099e) (w 0xe6c21b8165094a 0xb14196828d05f2 0x70403083b70352 0x95c1088362816f))) (q (q (w 0x63431f40e78952 0xb42062c0c503ca 0x16a41be82d90176 0x9941ae854307fa) (w 0x124c291852502de 0x2423b85110a4e 0x46c21b816501ce 0x6a41468329016e)) (q (w 0xf5428940b780c2 0xfe400485230a2a 0x89c19d80bb8522 0x12940c08389070e) (w 0x193421b80bf02ca 0x6a414681030432 0xedc1cd80b700c2 0x10e40e841398382)))) (q (q (q (w 0x148c28a85250a26 0xa4400483f90a4e 0xda4252813708fa 0xe6c09c843702ca) (w 0x7041468103076e 0x4e605b80610352 0xcec0f480470189 0x6040a581c1070e)) (q (w 0x40c1b486150282 0x6ec2a140c58352 0x1494155826506ba 0x147c28e84930a46) (w 0x31400484770a4e 0x10dc0b28369026e 0x4e403081a90206 0x7d42504061816e))) (q (q (w 0x99418e40b7889e 0x147c24985210232 0x316004852708ae 0x4e623b822b0a25) (w 0x3c40b2824d0189 0x95403840c580c2 0x14940b781de82b7 0x242878519099e)) (q (w 0xefc19a82d902b6 0x7d408c819507fe 0x124c291852104ca 0x40c004852708ae) (w 0x11b412e859e8233 0x314078811882cb 0x9040b2406180c2 0x11c01240c58b3e))))) (q (q (q (q (w 0x6a40b88060804b 0x39a00fc1a9003e 0x136a030c24909aa 0xf41e1822f07d2) (w 0x18423e804701cf 0xe7c04c84a5013a 0x7c31b8089076e 0x6a4081828d0382)) (q (w 0x9ec09b81d281e3 0x5542c485690aae 0x10e417080f1004e 0x18423e829107f2) (w 0x2240818637013a 0x7041db839f094a 0x6a404c828d003e 0x5640b380868233))) (q (q (w 0xea008c0e10022 0x10c32a403b829a 0x5be004817e829b 0x862088c5830221) (w 0x24c128417180ce 0x5fe1c982008127 0x70a0cac6050c5d 0x159c05c41b78c0a)) (q (w 0x6600480188173 0x922008c3b50021 0x60a030c06100de 0xb040ee406f8232) (w 0x466301830f02d6 0x604007813101c5 0x55c0aa8167010e 0x1bc078806d01c7)))) (q (q (q (w 0x6a408181c1003e 0x8ac073406f8306 0x39e023814d069a 0xa0411a83170c35) (w 0x3c6086816109da 0x25a05ec0470179 0x84a04bc46b03ea 0xb6c2c7410d83ea)) (q (w 0x25c0868627066a 0x164400c8594812f 0x12142a584e50aba 0x60408b80970b36) (w 0xfbc21c83bf0b52 0xffc1fe80b907ca 0x11f414880c507f2 0x2240e5828d094a))) (q (q (w 0x18dc04e80a10132 0x40c0e081a900de 0x7c036839f073a 0x38413183c8812f) (w 0x11040c080db0416 0x22423e829107f6 0xe7431b811b013a 0xa3404c839f094a)) (q (w 0x7d418b84648173 0x39a062c3350662 0xe7c252808900fa 0x70400f86370132) (w 0x36e0d4806d051a 0xffc1df80c50789 0x722062c29102ca 0xe241ba81a303fe)))))))) (q (q (q (q (q (q (q (w 0x60408b80c5044e 0x55c008813b059a 0x56c16c80db02aa 0x46c05080890172) (w 0x7040378637073a 0x1b41cf84a50206 0xa340d48099003e 0x59c0aa4011812e)) (q (w 0x6a4036801100ee 0x91c008c183003e 0x8d402a83d0803f 0x15600184d70742) (w 0xf9429181a70a29 0x2ec1fc80090cb6 0x8ca037c11b0522 0x3a40a0806f0012))) (q (q (w 0xa3408180cd0c02 0xb3403e81ea80df 0x86c326815502a6 0x15419d80bb04b2) (w 0x1bc17081310266 0x704081806d0722 0x28404c8089003e 0xa340d4809d08fa)) (q (w 0x115a02ac0110302 0x152036c52104ce 0x15600881c109ce 0x62037c2db0aa1) (w 0xfe41f283ef0872 0x11dc28a82330a86 0x147429184cf0a4a 0x2428f85130a1e)))) (q (q (q (w 0x60a00cc28d08fa 0xc0411e405580aa 0x75c07580d906d6 0xa3406580fd0c02) (w 0x8f203ec067013a 0xe1c1c5836b0356 0x148422b825d05b2 0x2740508009051a)) (q (w 0x1f40a080670236 0x1540d48103003e 0x2409c407d8022 0x6a400f809d00fa) (w 0x40c050825509ce 0x15403381a90382 0x114c0c180890022 0xd8200fc0110382))) (q (q (w 0xefc0f74055814a 0xac421f844707aa 0xedc1cf8565094a 0x40c2d184d50af2) (w 0x145c050857f0b02 0x1554244857d0012 0x29400f8099013a 0x1f6052801f0af6)) (q (w 0x1f404bc637035d 0xeda03ec01f014a 0x7c081805501c6 0x15600f80a5035e) (w 0x2e61f8842905f5 0x81c01e82e1004d 0x129410280b907ce 0x13541cf85790aca))))) (q (q (q (q (w 0x15f41ae85550aea 0x1540d783b70b02 0x15600f80a50132 0x2e61be82c70689) (w 0x7cc1f985a90856 0x87a05dc2050486 0xf9421c85a90172 0x2e6102843f088a)) (q (w 0x27424480550afd 0x1f400f80a50aaa 0x15600f80a5012e 0x29403ec1b3035d) (w 0x1560d48055003e 0xaac17f81050591 0x8f40ff83d4818b 0xe8c1ad8389044e))) (q (q (w 0xedc1cf8565094a 0x1104062857705d6 0x106c20e85a70822 0xc5c2d182d90662) (w 0x1554030857b02b6 0x15e4081857d0b02 0x28404e81af003e 0x6a400f80550132)) (q (w 0x7c26a81ae80ab 0x25c00f807d00aa 0x2940d44055803e 0x3c26e405580aa) (w 0x15602a818280c3 0x3e203ec6450a25 0xb4c2804097877e 0x4dc024829f002a)))) (q (q (q (w 0x54c0ab8403014a 0x1424281835d062e 0x3b428385050002 0x45c09085d701d2) (w 0x122062c11b0196 0x3140c040d9801e 0x16ac2d840c580aa 0x13540a340db81f2)) (q (w 0x60406280550242 0x5440b185da818b 0x2f61308107017a 0xb405e809f0229) (w 0x6600c8516805b 0x2640448009005a 0x2400c402d813a 0x401681808033))) (q (q (w 0x8a405c402d80aa 0xa041d0800301e2 0x15d408e811109ae 0x27e08e828f0276) (w 0x5a205cc10702a5 0x17e04f80b900be 0x11ac0ed81f50619 0x15842d0859d0b2e)) (q (w 0x8c4291409f8afe 0x145c24985150a26 0x27c004801b00be 0x22408b8127094a) (w 0x16a40df85ba80bf 0x2e623e829107fa 0x16242c380ff0b05 0x4dc147827b0b1a)))))) (q (q (q (q (q (w 0x2e411d85bb017b 0xd7406d40b9822e 0x15e42bb80e1862e 0x38e2c0857d0af6) (w 0x2e608b847d0172 0x147c29383170a41 0x2e4004806d80da 0x2e623e811701c6)) (q (w 0x16742cb817908d5 0x11f405c857f0b42 0x474093805f014e 0xb40c08089022e) (w 0xb602a8001018a 0xcac31081070681 0x24036805b073e 0x45c07180890166))) (q (q (w 0xa3c05e858480bf 0xe7c02c816d0173 0x38c02f800900da 0x47408b808908fa) (w 0x1141314059824e 0x3c40df829d02a2 0xfec1fe84410b52 0xe7c31a8181023a)) (q (w 0x167c23d846c80bf 0xa4414a80b704ca 0x49c08b806d00be 0x193a02fc6350302) (w 0xc5c16d826503ea 0x156c2ac849908ba 0x8a411185630aba 0x18d40c0812700be)))) (q (q (q (w 0xa7426884dc80bf 0x52428b828f073e 0x60408e805f0aea 0x22402c80090002) (w 0x40c0802d018a 0x29c244402d80aa 0x27c18b81b504ce 0x16842ce859708d6)) (q (w 0x49c016857f0ac2 0x40448181022e 0x37c105402d80aa 0x31408d802d00b3) (w 0x462016c0550002 0x145a02fc39d01e6 0x148428e845700de 0x8a428b406d8012))) (q (q (w 0x24036806f8a26 0x2240c08117013f 0x49c02f80a780e6 0x3141598181023a) (w 0x2de01680550002 0xc242f9800f0181 0x2dc06f83b70416 0x31402a8001005a)) (q (w 0x10ec08b8096805b 0xc5c11685b10302 0x13dc280847506ba 0x141428485030a16) (w 0x2e42dd40978a0e 0x25c0c08253022e 0x2bc05280c500aa 0xa3c2dd40b7805a))))) (q (q (q (q (w 0x25c05b858b04a6 0x29405780c500aa 0x8b40704097805a 0x149c29185210a3a) (w 0x2428f84770a26 0x2bc04b807304ea 0x7409a4097805a 0x94c02f401d873a)) (q (w 0x145200ec181003a 0x10cc1f285b3039a 0x624116835d0b62 0x149c29185210a3a) (w 0xacc29284770a26 0xacc04b801d0012 0x2c405280af018a 0x83c27c401d805a))) (q (q (w 0x141c285849103fa 0x11d428481470956 0x17e08d805909ee 0xc242f980d90449) (w 0x13540a383b700b2 0x2bc052801d00be 0x31402a802d0156 0xce40ae8092803b)) (q (w 0x13f426584fb06ba 0x5bc0b981750a0e 0x11d4248835d06ae 0x141c28584fb08aa) (w 0xb603a80a10bba 0x27402fc5dd0405 0x177401685088127 0x11f402f80930132)))) (q (q (q (w 0xb602a801d0126 0x7401680a50041 0x49c036401d8306 0x18dc23e8147005b) (w 0x17e08b8055003a 0x17a036c13d0b75 0x7431b80730112 0x2403683d080bf)) (q (w 0x474090805f014a 0x15400e8637028e 0x45c044809e80bf 0x7431b8147024e) (w 0x1cc02f80af00aa 0x54a02fc01d0c6e 0xedc02c80df06a2 0x18dc0a3812100be))) (q (q (w 0x60c0c08055003a 0x18dc2ee814680bf 0x7600e805f00aa 0x71a02fc65702a5) (w 0x6cc00e406d8196 0x24c02a81468127 0x2404f852480ab 0x294050809784ea)) (q (w 0x2660c180930112 0x29c05485df0031 0x2b404b40198112 0x17a00cc0890032) (w 0xc41f58137081a 0xaac2ef8515064a 0x148416d851f0a46 0x2bc23b818900fa))))))) (q (q (q (q (w 0x1494289851d0032 0x264049801d0012 0x5dc11481488033 0x139c00c405f89ae) (w 0x1bc2924019803a 0x74229801880df 0x45c01640198306 0x1f62ee8054805b)) (q (w 0x1b402c40198032 0x15422981b30236 0x1f400e801909ce 0x76048847a8033) (w 0xa3c0a9810702d5 0x1f600c85ce80ab 0x73a048c0fb095d 0x5c0f681eb03ee))) (q (q (w 0x12e2049c16702b2 0x236047847f011a 0x452047c19f04f9 0x25e0a785c3001a) (w 0x125204cc00d0c21 0xbdc024409b8136 0x1814147815502a6 0xe2204ec2e102e2)) (q (w 0xc2c08d409f8cd2 0x62050c1e705ae 0x41c05040a78716 0xec1c440a18212) (w 0x14ac0198227009e 0x21c02885cf0016 0x10c24a81570c4a 0x25401284588017)))) (q (q (w 0x16b42fb40258112 0x8842e9801c8077 0x814115853508b2 0x12cc23c81250246) (w 0x25c2de86190a6e 0x14a42e1813f0276 0x17dc25780090a1a 0x14b40a9803d0a56)) (w 0xa1c297803b02ae 0x3b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298240000218438680622),(1,981883686357368922),(2,11812593799),(3,810742502202146832),(4,59),(5,41376724539154552857954083080766185504),(7,1171591),(8,138551417905199),(12,16644817089),(13,1294366),(14,123160269160606),(15,12952805423),(16,16174817438),(18,67102467254482787960627229),(19,1040456870798917782),(21,96218677297287),(22,39881505382411791204944517458079449120),(24,34760233285634986286137366),(25,284755528844466903997535723546),(26,12953444521),(27,8412584591307564245134),(28,6641548528797816651916),(32,977369640429871238),(38,128104850071694),(41,123160269013145),(42,75566276283482383817474216),(44,9150666051479267565736),(46,70428415494721391773728902),(47,9150593965844059193433),(48,15033557088),(49,9187491977931131117702),(50,1053964373226758286),(51,139104932995265),(53,1135041810500378803),(54,133053390643369),(55,1117015865373171770),(56,1135044011537268916),(57,16644522104),(62,16644817030),(65,123709353738286),(66,127558382452825),(69,9335178538109449797784),(70,1008893188151312417),(71,1008927827197239452),(72,864778000075071521),(73,41709275008739111108268560286800265351),(76,96218677174407),(77,1013415480080457756),(78,75264561580615967167463576),(79,136903694655654),(80,73148535419304704906485931),(81,123706736386193),(83,127558248759489),(93,2454458798891384087102366346305562),(95,138005152481459),(97,1589426),(99,13020602502),(102,1080963428250927248),(105,125356406571176),(106,15503605935),(109,36574286196933771584536624),(114,9298280542513910939817),(122,76473708680108981215412381),(123,1053944579131490446),(125,864774697848676383),(135,1026919682966642856),(141,16242262243),(143,139100771729578),(149,8412584595155989176465),(150,122608499892383),(151,16308986026),(161,75264524637588223847415976),(162,136901278662824),(163,12483674158),(164,1008905284121591904),(166,10671546392),(175,1433759),(184,1121529364297031849),(189,13356023943),(191,9335169527061367185588),(195,29319808829438021958082586),(197,1876102),(200,1135044561695826115),(202,76171514204273412018700455),(203,936859786657513607),(208,623997044361407791257663946920),(210,136903694753961),(212,1294383),(214,1544798451580682290),(215,15033909344),(216,12765709898993713274909),(217,16980361403),(219,76171514204273412018692263),(220,106390084321065885076029457),(222,2048159),(224,1826863),(226,1013416029702013078),(234,8634076145473738555534),(236,1004408832326475930),(238,1026919683100868776),(240,864774697849135191),(241,14631510227),(248,1080994218401956011),(253,1026944424327389378),(255,1080987070167130256),(257,9298167925580695322670),(260,1121530463741403286),(261,9150666051479267508390),(262,96218610016398),(263,14899962043),(266,16980418747),(270,76473708765686722400313523),(274,15503581334),(279,10671546454),(284,1139516821147582614),(290,9335178535360402374837),(293,8855504605810728960144),(295,999913478230827143),(297,12953444525),(309,619042563936641631817901113514),(317,1135043461781430389),(338,810743601982406702),(347,15436136550),(351,1117024664621220008),(367,1876088),(368,16174817453),(371,16308986022),(379,1026923530921762951),(404,15503450247),(407,127006613569711),(423,1026923530921771174),(426,1126036812349456565),(441,1117027414004367540),(458,139104060407995),(481,16241442930),(482,16107225200),(485,1126006022265520301),(486,68915929924028158407221423),(488,837768498281513018),(489,15704572010),(498,3383639),(500,284755528881373903497283764246),(503,3383643),(506,3514715),(516,11678040110),(523,87971601760391),(528,1117015864567865390),(531,12886204567),(536,95668183162926),(542,16712106073),(574,136354475475033),(618,15772401851),(621,14630830170),(622,15033483360),(623,136905506881717),(628,1581089),(633,12886335631),(672,36574286156395326617550880),(680,34155991763778151360233489),(729,12618090910408166268950),(730,1013416029701980302),(731,1058448728514674830),(732,16308986006),(734,11745304711),(737,13020586118),(738,127558852821167),(739,139104932790453),(743,1572998),(745,2892119),(748,9187505493132019638466),(749,96217939001494),(750,16174817455),(752,2048225),(753,1013397337601654926),(756,15101075609),(757,67103057725954977309114512),(758,126457260597382),(759,12483674270),(760,127558852591791),(763,12886327454),(764,15503745190),(766,8634085096041432768608),(769,137451504312490),(770,2040037),(778,16174817449),(780,106664440488102),(785,10671480878),(786,12886204559),(790,999904681064087702),(794,12953297049),(798,133602676687006),(799,1589382),(809,6420115518126182506542),(812,1458311),(813,1117024664621293736),(817,106114617516192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1238586,get4 s1238586 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1238586 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7201dc0990091 0x7540f6401d8506 0x35c01585ce8087 0x13cc2fb404f8bee) (w 0x17140bd85ec812b 0x25402680650086 0x8fc02780f30236 0x17dc06b82e7003a)) (q (w 0xeda026c0090a1a 0x24286839f003a 0xd3a00ec04d0a5a 0x14c406e802b01de) (w 0x2428685f7003a 0x97c04d401d8b9e 0x72015c25b0a5e 0xa24316404d884e))) (q (q (w 0x1434026801d00b6 0x61a027c52d0012 0x6f400e40658452 0xa2c026862c812b) (w 0x8b405d4097803a 0x178c015853308f2 0x173c31284170652 0x14ec1ae809700a2)) (q (w 0x2428680950726 0xae00e804f009a 0x14402b80650929 0xa420b80870112) (w 0x13c02680090a1a 0x14bc03e801d0516 0x741bc828b0056 0x72014c04f040a)))) (q (q (q (w 0x13c40e0804d0c5a 0xcc00581e08057 0x15c24a80250017 0x70401580510b9e) (w 0x74004850d09e2 0x2a012c52f009e 0x125414584170112 0x143402885cf00ae)) (q (w 0x13c026801d0012 0x7401285db0a5e 0x2e0148539009a 0x24a00bc0170085) (w 0x13c11f83b709aa 0x13414280870b9e 0x2c00e80090a1a 0x1432005c01d0c4a))) (q (q (w 0x2c29b80090b72 0x8f2005c52b009a 0xfc110401d80a6 0xdc0894025845a) (w 0xd402a81808053 0x344015c253076a 0xa542e985b28067 0x3741e240378456)) (q (w 0xf12026c157007f 0x14d2026c04d001a 0x44c0a9813b079a 0xfc026854d0b0e) (w 0x13607d852e807f 0x94c017c12b005d 0x694027c1dd0302 0x156302800d0276))))) (q (q (q (q (w 0x1814006813b009d 0x18140178180809f 0x104331402f801a 0x3402a804f005e) (w 0x10f4018400d8b9e 0x83c1c984db00d6 0xf0c01e8137076e 0xaac2e1819d027e)) (q (w 0x170c0a785f9056e 0x8bc040813f0786 0xbc26a83d2805f 0x2a006c00d0102) (w 0x122017c0490bd2 0x2a017c02f00a6 0x53c09d802f0052 0x7b2017c00d0316))) (q (q (w 0x342e1818f031a 0x5c40a1402f805e 0xd6c0d682208063 0x13741c482050456) (w 0xa24142801d09b6 0xf409b81ed0786 0x6740c68199027e 0x53400685c3031e)) (q (w 0xba006c02f045e 0x8f2006c00d02be 0xa1c047401d8506 0x7c405a8039072a) (w 0x740cf82370046 0xe2c1c38071042e 0x3bc10680ed024a 0xa404c810f02c6)))) (q (q (q (w 0x4ec09f85b7000a 0x1140078047029e 0xe52002c605001a 0x60c12580b300d2) (w 0x7603381d90302 0x12e2011c12b0309 0x2340118091009a 0x17f42bb40238112)) (q (w 0x3402381a88053 0x4ac3298036805f 0x2740c084f90a0a 0x141c27b85f7050e) (w 0x4fc01784fb08ea 0xa0c0118005007a 0x3402380450c0a 0x10a017c20f000b))) (q (q (w 0x1400a800f09aa 0x6da002c00d005e 0x7740728157004e 0x36002813b027e) (w 0x2013c07b03b1 0xbe12982e10352 0x404095801d02fd 0x32409d813f0302)) (q (w 0x761298053019e 0x7640c1807b005d 0x740138182805f 0x36c280401d805e) (w 0xb540d485090a0a 0x6742e18015010a 0x9e029835b06e6 0x13e427b842107d1)))))) (q (q (q (q (q (w 0x9640d484fb0a0e 0x3d418a8027075e 0xf400280b3043a 0x45c07480ed0256) (w 0x8c0c181810472 0xd4096861500a6 0x4fc1da821503ba 0x6a2011c01d0276)) (q (w 0x4ec0088149025a 0x1502008c023003a 0x7d42c182db00be 0x9ec2ba800700b2) (w 0x48401f82bd0b16 0x44000802b024e 0x8c00e813b027e 0x1e0c081830112))) (q (q (w 0x4a40a4801f0549 0x4ec0c080070c2a 0xb7c0064007803a 0x74011800706f2) (w 0xcc06b80d2800f 0x60c03f80488023 0x4402981550cb2 0x1c0a983b50796)) (q (w 0x442a280c28023 0x1bc0164007800e 0x2400380d50023 0x2242ee814b003b) (w 0x94c1e881830302 0xeb401a80070012 0x82c0164023876a 0x11404c847d060a)))) (q (q (q (w 0x55c0c08089006a 0x17740a582450306 0xed40a980070046 0x2428840278c7e) (w 0x9aa013c007004e 0xed40c9818f0336 0x9c06e81070c7e 0xb0406981810bba)) (q (w 0x8e1298023006a 0x8c013c00700e5 0x1b40c886188047 0xae1da812101ae) (w 0xbe015800907a1 0x814291813d0039 0x177423b8513004a 0xf9401786350302))) (q (q (w 0x149c12d829107f2 0x8c01384e90012 0xb200ec007028e 0x4f406a81810bba) (w 0x8142894025800e 0x124c0d880250a46 0xfe41f7802f003a 0x24293825b0522)) (q (w 0x51c011802709d2 0xa2c256401d800e 0x1bc0038009003a 0x51c12980070012) (w 0x1c0d7401d800e 0x460048010804b 0x52c1048181004e 0x1c0aa82250bba))))) (q (q (q (q (w 0x9c0948010805b 0x6c42494011800e 0xfe423b83ef0c6a 0x8140fa81b9006e) (w 0x145422b84ad0a26 0x2429085230a4e 0xd540f184de804f 0x9400383b5004e)) (q (w 0x49c094807f007a 0x441438089005a 0x12c04540278112 0x9c1da85c706da) (w 0x604044802d0022 0x17e42de80c68023 0x65a013c01101be 0x282017c2bf0cb6))) (q (q (w 0xe24175823d03fe 0x17c416b830b005e 0xec007801501ee 0x4a406580070092) (w 0x9c06a813d0296 0x49c044802d00fe 0x4406f85f9065e 0x94c0a2400f8306)) (q (w 0xa1c0014011801e 0x1c011801d0056 0x3c01282530206 0xc01a80108007) (w 0x51c00f80248007 0x21a007c0070006 0x4614586230862 0x56200ac1bd0035)))) (q (q (q (w 0x541ce8167002e 0x16c21884090c46 0x6c145800909de 0x60a008c01b0022) (w 0xfd4121401580f2 0xd2c1d8842f04b2 0xa42aa82050202 0x604018857d036e)) (q (w 0x59c19482f70aca 0x137426a805b027e 0x4dc00a85b50a2e 0xb7c004815502ae) (w 0x56028801906f2 0x5600a80770305 0x11c0c180a509b9 0x21c0e28060802f))) (q (q (w 0x7c1458015002e 0x4600d80110016 0x46008815f0035 0x42c020805d014d) (w 0x33200ac01301be 0x60400a80010146 0x8430183b50306 0x60a7800b023e)) (q (w 0x640ca80df0811 0x47c0b5812f076a 0x178400183b6802f 0x5f400080168037) (w 0x4403a800b0042 0x1022000c013029e 0x4c0008181020e 0x6008800b02fa))))))) (q (q (q (q (w 0x1400c8283001d 0x40a940058016 0x17641274001800a 0x2242a8851700c6) (w 0x115c0c1822705b2 0x45c093809f070e 0x54c30c83cd017e 0x84290851b0a22)) (q (w 0x42f78009076e 0x4403a800b0032 0x41c00a8182800b 0x3e2f7800b0302) (w 0x12009c25307a1 0x4403a8001001e 0x141418002800b 0x1d400580010bde))) (q (q (w 0x178400140018022 0x652001c3930366 0x8940ab81550296 0xed41cc80190412) (w 0x401080030036 0xe00880750016 0x64002c283000d 0x1400540078016)) (q (w 0x3e0d98202800b 0x17ac0d082cd00e1 0x5606483b70726 0x7ec00a82390019) (w 0x1400780830146 0x55c0aa863d0276 0x13fc27a80070306 0x4010817d0006)))) (q (w 0xe00880750016 0x5540a580d70025 0xed400c820902ae 0x400185ef0036) (w 0x4403a800b0042 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1238586 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2064,Z3762,(R (R u1 Z18 1) u2 2)⟩,⟨Z768,(R u127 Z2411 127),Z3934,Z768⟩,⟨(R u82 Z1115 82),(R (R Z2726 u55 55) u61 61),Z4028,(R u82 Z1115 82)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z4140,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z262,(R (R Z2193 u47 47) u59 59),Z3829,Z262⟩,⟨Z811,Z2479,Z3957,Z811⟩,⟨Z1213,Z2793,Z4061,Z1213⟩,⟨(R u98 Z1736 98),Z3195,Z4167,(R u98 Z1736 98)⟩⟩,⟨⟨Z521,(R (R Z2297 u47 47) u61 61),Z3874,Z521⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2586 82) 98),Z3976,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1286 u73 73),(R (R Z2910 u119 119) u128 128),Z4084,(R Z1286 u73 73)⟩,⟨(R u98 Z1841 98),Z3341,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2341,Z3911,(R (R Z669 u69 69) u73 73)⟩,⟨(R u91 Z963 91),Z2665,Z4006,(R u91 Z963 91)⟩,⟨(R u31 Z1458 31),Z2977,(R Z4122 u107 107),(R u31 Z1458 31)⟩,⟨(R u98 Z1948 98),Z3665,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2114 u73 73) u107 107),Z3784,(R u1 Z103 1)⟩,⟨Z777,(R u127 Z2424 127),Z3938,Z777⟩,⟨Z1158,Z2744,Z4032,Z1158⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4148,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u103 Z344 103),Z2229,Z3835,(R u103 Z344 103)⟩,⟨Z817,Z2488,Z3962,Z817⟩,⟨Z1217,Z2804,(R Z4066 u32 32),Z1217⟩,⟨(R Z1769 u39 39),(R (R Z3201 u61 61) u64 64),(R Z1769 u39 39),(R Z1769 u39 39)⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z2306,Z3879,(R (R Z560 u73 73) u107 107)⟩,⟨(R u82 Z906 82),(R (R Z2616 u55 55) u59 59),Z3980,(R u82 Z906 82)⟩,⟨(R u82 Z1322 82),(R (R Z2935 u59 59) u61 61),Z4094,(R u82 Z1322 82)⟩,⟨(R u103 Z1880 103),Z3493,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨Z701,Z2357,Z3915,Z701⟩,⟨(R u82 Z997 82),Z2680,Z4012,(R u82 Z997 82)⟩,⟨(R (R Z1494 u94 94) u95 95),Z2995,Z4126,(R (R Z1494 u94 94) u95 95)⟩,⟨(R (R u103 Z2008 103) u119 119),Z3719,(R (R u103 Z2008 103) u119 119),(R (R u103 Z2008 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2148 98),Z3801,(R u65 Z127 65)⟩,⟨Z786,(R (R Z2458 u47 47) u64 64),Z3943,Z786⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2750 u119 119),Z4052,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u127 Z3153 127),Z4154,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z369,Z2240,Z3854,Z369⟩,⟨Z823,Z2537,Z3967,Z823⟩,⟨Z1226,(R (R Z2881 u55 55) u64 64),(R Z4072 u32 32),Z1226⟩,⟨(R Z1796 u107 107),(R (R Z3227 u94 94) u128 128),(R Z1796 u107 107),(R Z1796 u107 107)⟩⟩,⟨⟨Z618,Z2324,Z3897,Z618⟩,⟨(R u82 Z914 82),(R (R Z2642 u119 119) u123 123),Z3986,(R u82 Z914 82)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),Z2956,Z4100,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨Z1905,Z3602,Z1905,Z1905⟩⟩,⟨⟨(R Z722 u94 94),Z2365,Z3919,(R Z722 u94 94)⟩,⟨Z1058,Z2691,(R Z4019 u32 32),Z1058⟩,⟨Z1510,Z3013,Z4131,Z1510⟩,⟨Z2025,Z3735,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u98 Z2160 98),Z3823,(R u1 Z212 1)⟩,⟨Z806,Z2465,(R Z3950 u107 107),Z806⟩,⟨Z1192,Z2767,Z4057,Z1192⟩,⟨(R u98 Z1730 98),(R u127 Z3163 127),Z4161,(R u98 Z1730 98)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2268,Z3861,(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2557 18) 34),Z3972,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1256 u27 27),Z2901,(R Z4077 u32 32),(R Z1256 u27 27)⟩,⟨(R u98 Z1828 98),Z3325,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z654,Z2329,(R Z3903 u32 32),Z654⟩,⟨(R u91 Z951 91),Z2647,Z3997,(R u91 Z951 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2964 u123 123),(R Z4118 u107 107),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z3632,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z752,Z2374,(R Z3925 u32 32),Z752⟩,⟨(R u18 Z1087 18),Z2700,Z4024,(R u18 Z1087 18)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3071,Z4136,(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u103 Z2040 103),Z3758,(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2074,Z3763,(R u65 Z26 65)⟩,⟨(R Z773 u95 95),(R u127 (R u103 Z2416 103) 127),Z3935,(R Z773 u95 95)⟩,⟨Z1129,Z2731,Z4029,Z1129⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z4142,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z2195 u47 47) u59 59),Z3830,(R (R Z296 u66 66) u69 69)⟩,⟨Z812,(R Z2482 u128 128),Z3959,Z812⟩,⟨Z1214,Z2799,Z4062,Z1214⟩,⟨(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2299 u47 47) u61 61),Z3875,(R u91 Z544 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2587 82) 98),Z3977,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1288,Z2912,Z4086,Z1288⟩,⟨Z1852,Z3458,Z1852,Z1852⟩⟩,⟨⟨Z671,Z2342,Z3912,Z671⟩,⟨Z966,Z2670,Z4008,Z966⟩,⟨Z1490,Z2978,(R Z4123 u107 107),Z1490⟩,⟨(R u103 Z1995 103),Z3670,(R u103 Z1995 103),(R u103 Z1995 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z2126 34),Z3786,(R u65 Z117 65)⟩,⟨Z781,(R u127 (R u103 Z2428 103) 127),Z3939,Z781⟩,⟨Z1161,Z2745,Z4033,Z1161⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4150,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u103 Z345 103),Z2230,Z3837,(R u103 Z345 103)⟩,⟨Z819,Z2499,Z3963,Z819⟩,⟨Z1222,Z2805,(R (R Z4068 u32 32) u107 107),Z1222⟩,⟨(R u103 Z1778 103),Z3220,(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩,⟨⟨Z598,Z2311,Z3881,Z598⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u59 59),Z3981,(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u61 61),Z4095,(R u82 Z1323 82)⟩,⟨(R u103 Z1881 103),Z3496,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨Z704,Z2358,Z3916,Z704⟩,⟨(R u82 Z1000 82),Z2681,Z4014,(R u82 Z1000 82)⟩,⟨(R (R Z1495 u94 94) u95 95),Z3003,Z4128,(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R u103 Z2009 103) u119 119),Z3721,(R (R u103 Z2009 103) u119 119),(R (R u103 Z2009 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2151 98),Z3803,(R u65 Z128 65)⟩,⟨Z790,(R (R Z2459 u47 47) u64 64),Z3945,Z790⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2752 u119 119),(R Z4054 u107 107),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u127 Z3154 127),Z4157,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u1 Z417 1),Z2242,Z3858,(R u1 Z417 1)⟩,⟨Z825,Z2538,Z3968,Z825⟩,⟨Z1228,(R (R Z2883 u55 55) u64 64),(R Z4073 u32 32),Z1228⟩,⟨(R u34 Z1810 34),(R (R Z3229 u94 94) u128 128),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨Z622,Z2325,Z3899,Z622⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2644 u123 123),(R Z3988 u32 32),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2959 u123 123),Z4102,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨(R u34 Z1916 34),Z3606,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R Z723 u94 94),Z2367,Z3921,(R Z723 u94 94)⟩,⟨Z1064,Z2693,Z4020,Z1064⟩,⟨Z1519,Z3015,Z4132,Z1519⟩,⟨Z2028,Z3737,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u98 Z2161 98),Z3826,(R u1 Z213 1)⟩,⟨Z807,Z2468,Z3951,Z807⟩,⟨Z1201,Z2768,Z4058,Z1201⟩,⟨(R u98 Z1731 98),(R u127 Z3164 127),Z4162,(R u98 Z1731 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2269,Z3862,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u18 Z2560 18) 34),Z3973,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1262 91),Z2904,(R Z4078 u32 32),(R u91 Z1262 91)⟩,⟨(R u98 Z1836 98),Z3327,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z660,Z2332,Z3905,Z660⟩,⟨(R u91 Z952 91),Z2652,Z3998,(R u91 Z952 91)⟩,⟨Z1410,Z2965,(R Z4119 u107 107),Z1410⟩,⟨(R u98 Z1938 98),Z3641,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨Z754,Z2375,Z3927,Z754⟩,⟨(R u82 Z1103 82),Z2706,Z4025,(R u82 Z1103 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3085,Z4137,(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u103 Z2042 103),Z3759,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2076,Z3764,(R u65 Z27 65)⟩,⟨(R Z775 u95 95),(R u127 Z2418 127),Z3936,(R Z775 u95 95)⟩,⟨(R u31 Z1140 31),Z2733,Z4030,(R u31 Z1140 31)⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z3111,Z4144,(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z331,(R (R Z2196 u47 47) u59 59),Z3831,Z331⟩,⟨Z813,(R Z2484 u128 128),Z3960,Z813⟩,⟨Z1215,Z2801,Z4063,Z1215⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z3199 u61 61) u64 64),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z2300 u47 47) u61 61),Z3876,(R u91 Z546 91)⟩,⟨(R u82 Z902 82),Z2594,Z3978,(R u82 Z902 82)⟩,⟨(R u18 Z1297 18),(R (R Z2933 u59 59) u61 61),Z4090,(R u18 Z1297 18)⟩,⟨(R Z1874 u39 39),Z3488,(R Z1874 u39 39),(R Z1874 u39 39)⟩⟩,⟨⟨Z694,Z2345,Z3913,Z694⟩,⟨(R u18 Z981 18),Z2678,Z4009,(R u18 Z981 18)⟩,⟨Z1491,Z2992,Z4124,Z1491⟩,⟨(R (R u103 Z2005 103) u119 119),Z3716,(R (R u103 Z2005 103) u119 119),(R (R u103 Z2005 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z2128 34),Z3789,(R u65 Z125 65)⟩,⟨Z782,Z2435,Z3940,Z782⟩,⟨(R Z1176 u95 95),(R Z2747 u119 119),(R Z4050 u32 32),(R Z1176 u95 95)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u127 Z3151 127),Z4152,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u103 Z346 103),Z2233,Z3839,(R u103 Z346 103)⟩,⟨Z820,Z2511,Z3965,Z820⟩,⟨Z1223,Z2859,(R Z4069 u32 32),Z1223⟩,⟨(R u103 Z1779 103),(R (R Z3225 u94 94) u128 128),(R u103 Z1779 103),(R u103 Z1779 103)⟩⟩,⟨⟨(R Z614 u92 92),Z2317,Z3895,(R Z614 u92 92)⟩,⟨(R u82 Z910 82),Z2630,Z3982,(R u82 Z910 82)⟩,⟨(R u82 Z1334 82),Z2945,Z4096,(R u82 Z1334 82)⟩,⟨(R u103 Z1892 103),Z3553,(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨(R Z718 u94 94),Z2361,Z3917,(R Z718 u94 94)⟩,⟨(R u82 Z1009 82),Z2682,Z4016,(R u82 Z1009 82)⟩,⟨(R (R Z1496 u94 94) u95 95),Z3004,Z4129,(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R u103 Z2010 103) u119 119),Z3722,(R (R u103 Z2010 103) u119 119),(R (R u103 Z2010 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2154 98),Z3806,(R u65 Z129 65)⟩,⟨Z792,(R (R Z2460 u47 47) u64 64),(R Z3946 u32 32),Z792⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,Z4055,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1719 34),(R u127 Z3161 127),Z4158,(R u34 Z1719 34)⟩⟩,⟨⟨Z471,Z2261,Z3859,Z471⟩,⟨Z828,Z2539,(R Z3970 u107 107),Z828⟩,⟨Z1231,(R (R Z2884 u55 55) u64 64),(R Z4075 u32 32),Z1231⟩,⟨(R u98 Z1826 98),(R u127 Z3255 127),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z628,Z2327,Z3900,Z628⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),Z3992,Z917⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2961 u123 123),(R Z4115 u107 107),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1932 98),Z3613,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z724,Z2368,Z3922,Z724⟩,⟨(R Z1072 u69 69),Z2696,Z4021,(R Z1072 u69 69)⟩,⟨Z1520,Z3016,Z4134,Z1520⟩,⟨Z2031,Z3739,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z249,(R u98 Z2163 98),Z3827,Z249⟩,⟨Z809,Z2470,Z3952,Z809⟩,⟨Z1210,Z2776,Z4059,Z1210⟩,⟨(R u98 Z1732 98),(R u127 Z3165 127),Z4163,(R u98 Z1732 98)⟩⟩,⟨⟨Z512,(R Z2271 u107 107),Z3866,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2577 82) 98),Z3974,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u91 Z1265 91),(R (R Z2906 u119 119) u128 128),(R Z4082 u107 107),(R u91 Z1265 91)⟩,⟨(R u98 Z1837 98),Z3328,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2333,(R Z3907 u107 107),(R (R Z665 u69 69) u73 73)⟩,⟨(R u91 Z960 91),Z2653,Z4000,(R u91 Z960 91)⟩,⟨Z1414,Z2966,(R Z4120 u107 107),Z1414⟩,⟨(R u98 Z1942 98),Z3651,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z755,Z2377,(R Z3929 u107 107),Z755⟩,⟨(R u82 Z1109 82),(R (R Z2721 u55 55) u61 61),Z4026,(R u82 Z1109 82)⟩,⟨(R u63 (R u31 Z1573 31) 63),(R (R Z3092 u59 59) u64 64),Z4138,(R u63 (R u31 Z1573 31) 63)⟩,⟨(R u103 Z2045 103),Z3760,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z2112 u73 73) u107 107),Z3774,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R Z776 u95 95),(R u127 (R u103 Z2422 103) 127),Z3937,(R Z776 u95 95)⟩,⟨Z1156,Z2736,Z4031,Z1156⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4146,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z343,Z2223,Z3833,Z343⟩,⟨Z815,(R Z2486 u128 128),Z3961,Z815⟩,⟨Z1216,Z2802,Z4064,Z1216⟩,⟨Z1746,(R (R Z3200 u61 61) u64 64),Z1746,Z1746⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z2302 u47 47) u61 61),Z3877,(R u91 Z555 91)⟩,⟨(R u82 Z903 82),Z2597,Z3979,(R u82 Z903 82)⟩,⟨(R u18 Z1299 18),(R (R Z2934 u59 59) u61 61),Z4092,(R u18 Z1299 18)⟩,⟨(R Z1875 u39 39),Z3491,(R Z1875 u39 39),(R Z1875 u39 39)⟩⟩,⟨⟨Z695,Z2356,Z3914,Z695⟩,⟨(R u18 Z985 18),Z2679,Z4010,(R u18 Z985 18)⟩,⟨Z1492,Z2994,Z4125,Z1492⟩,⟨(R (R u103 Z2007 103) u119 119),Z3718,(R (R u103 Z2007 103) u119 119),(R (R u103 Z2007 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2145 98),Z3800,(R u65 Z126 65)⟩,⟨Z784,(R (R Z2456 u47 47) u64 64),Z3942,Z784⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2748 u119 119),Z4051,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u127 Z3152 127),Z4153,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R Z347 u69 69),Z2235,Z3840,(R Z347 u69 69)⟩,⟨Z822,Z2525,(R Z3966 u32 32),Z822⟩,⟨Z1225,(R (R Z2880 u55 55) u64 64),(R Z4070 u32 32),Z1225⟩,⟨(R u103 Z1791 103),(R (R Z3226 u94 94) u128 128),(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩,⟨⟨(R Z615 u92 92),Z2323,Z3896,(R Z615 u92 92)⟩,⟨(R u82 Z912 82),(R (R Z2641 u119 119) u123 123),Z3985,(R u82 Z912 82)⟩,⟨(R u91 Z1381 91),Z2948,Z4098,(R u91 Z1381 91)⟩,⟨(R Z1903 u69 69),Z3560,(R Z1903 u69 69),(R Z1903 u69 69)⟩⟩,⟨⟨(R Z721 u94 94),Z2363,Z3918,(R Z721 u94 94)⟩,⟨Z1051,Z2690,Z4018,Z1051⟩,⟨(R (R Z1497 u94 94) u95 95),Z3007,Z4130,(R (R Z1497 u94 94) u95 95)⟩,⟨Z2011,Z3733,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2157 98),Z3813,(R u65 Z130 65)⟩,⟨Z795,(R Z2461 u64 64),Z3948,Z795⟩,⟨Z1182,Z2755,Z4056,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u127 Z3162 127),Z4160,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z497,Z2266,Z3860,Z497⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2551 18) 34),Z3971,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,Z2898,(R Z4076 u32 32),Z1235⟩,⟨(R u98 Z1827 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z647,Z2328,Z3902,Z647⟩,⟨(R u91 Z948 91),(R (R Z2646 u119 119) u123 123),(R Z3996 u107 107),(R u91 Z948 91)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2962 u123 123),(R Z4117 u107 107),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1936 98),Z3620,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z751,Z2371,Z3924,Z751⟩,⟨(R Z1074 u69 69),Z2699,(R Z4023 u107 107),(R Z1074 u69 69)⟩,⟨(R Z1521 u32 32),Z3017,Z4135,(R Z1521 u32 32)⟩,⟨(R u103 Z2039 103),Z3756,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2191 u47 47) u59 59),Z3828,Z261⟩,⟨Z810,Z2476,Z3954,Z810⟩,⟨Z1212,Z2787,Z4060,Z1212⟩,⟨(R u98 Z1735 98),(R u127 Z3166 127),Z4164,(R u98 Z1735 98)⟩⟩,⟨⟨Z519,Z2276,Z3873,Z519⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2583 82) 98),Z3975,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u91 Z1274 91),(R (R Z2907 u119 119) u128 128),Z4083,(R u91 Z1274 91)⟩,⟨(R u98 Z1839 98),Z3335,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2339,Z3909,(R (R Z666 u69 69) u73 73)⟩,⟨(R u91 Z961 91),Z2664,Z4004,(R u91 Z961 91)⟩,⟨Z1447,Z2972,(R Z4121 u107 107),Z1447⟩,⟨(R u98 Z1943 98),Z3661,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z757,Z2381,Z3931,Z757⟩,⟨(R u82 Z1114 82),(R (R Z2722 u55 55) u61 61),Z4027,(R u82 Z1114 82)⟩,⟨(R (R u31 (R Z1574 u27 27) 31) u32 32),(R (R Z3093 u59 59) u64 64),Z4139,(R (R u31 (R Z1574 u27 27) 31) u32 32)⟩,⟨Z2063,Z3761,Z2063,Z2063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
