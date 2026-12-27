import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2576148 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123156980039726) (lf 90119) (lf 90119)) (lf 8486322021408760414342) (lf 14564270279) (lf 16712114419)) (node (node (lf 43432789811215) (lf 136353267253326) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 132506252353681) (lf 3244315)) (node (lf 30238650327059) (lf 12416639155) (lf 123709622509769) (lf 3539297)) (node (lf 157232243359758) (lf 12953559221) (lf 15638257891) (lf 15369175064))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 1695947) (lf 1761463)) (node (node (lf 113810124972175) (lf 1966309) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 16309215443) (lf 3408175)) (node (lf 118208171532435) (lf 101717107974297) (lf 14832722075) (lf 3482023)) (node (lf 12953297049) (lf 614467) (lf 132506789159081) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 44535523139655) (lf 16443613405)) (node (lf 14026940559) (lf 102816619585683) (lf 14832836821) (lf 3350935)) (node (lf 17044376608779) (lf 9150449853405433495704) (lf 15101305045) (lf 3416479)) (node (lf 417827) (lf 1876173) (lf 16175177933) (lf 16107421726))) (node (node (node (lf 2885902347) (lf 15033983072) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 53331750412305) (lf 3449251)) (node (lf 10403111059) (lf 12148170901) (lf 14430134423) (lf 3440975)) (node (lf 12550627475) (lf 103366643761306) (lf 13060808269526108487714) (lf 126453501706256)) (node (lf 1026919682631073954) (lf 127008023109831) (lf 7852679219) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 16107552814) (lf 1204359) (lf 1204359)) (lf 2751782921) (lf 15638077641) (lf 16712114357)) (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 106114751783081) (lf 8855446076609906966672) (lf 3440927)) (node (lf 47830836371463) (lf 1515577) (lf 136903762043033) (lf 3309923)) (node (lf 87421577519247) (lf 12684992669) (lf 15638257831) (lf 136349643374616))) (node (node (node (lf 2617434119) (lf 105565599039546) (lf 2617434119) (lf 2617434119)) (lf 25841543503883) (lf 5436448843) (lf 1693419988130267224)) (node (node (lf 96217938911367) (lf 16644874360) (lf 96217938911367) (lf 96217938911367)) (lf 8855301943827363070096) (lf 5973385299) (lf 3522863)) (node (lf 118209782210711) (lf 101717107875993) (lf 14765605018) (lf 3252619)) (node (lf 15101075613) (lf 1663171) (lf 9150634525732254580904) (lf 10940039198))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 1504245711217672206) (lf 16376496348)) (node (lf 1204243) (lf 8929061900174174208146) (lf 16443416725) (lf 3506497)) (node (lf 10404224881745549475850) (lf 4094124075) (lf 14832803997) (lf 86871082516496)) (node (lf 1466531) (lf 47834058006599) (lf 16175177933) (lf 11678277678))) (node (node (node (lf 13624270987) (lf 1966147) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 123709085573321) (lf 3383707)) (node (lf 14161240211) (lf 12685058197) (lf 53332287348821) (lf 3293523)) (node (lf 33537051025429) (lf 35738222026805) (lf 860261) (lf 85772107743256)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 16443662547) (lf 1966243)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 15638012041) (lf 2040039)) (node (node (lf 43433863667727) (lf 15033213024) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607919) (lf 63227757764691) (lf 3178789)) (node (lf 100615582834835) (lf 66524816023607) (lf 136904298930377) (lf 3457383)) (node (lf 15100797085) (lf 175926223011888) (lf 1044962122311188646) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 117660227125306) (lf 10134560903) (lf 10134560903)) (lf 11745468587) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 6420178585566483398790) (lf 16242311282) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32439284424723) (lf 6241853525) (lf 3359031)) (node (lf 7896026205551489900678) (lf 136901614280857) (lf 53332555702301) (lf 3539321)) (node (lf 15101075601) (lf 11953940565911115726914) (lf 15906463915) (lf 105563719991326))) (node (node (node (lf 110511187370119) (lf 16107700288) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 114363102478478) (lf 134156258083004)) (node (lf 1812127763) (lf 3557187605) (lf 1540279456911474758) (lf 3195205)) (node (lf 10537361555) (lf 3959775259) (lf 193520556802136) (lf 102264245534736)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 132506789224625) (lf 12483584058))) (node (node (node (lf 15944059559947) (lf 16643981379) (lf 15944059559947) (lf 15944059559947)) (lf 96218677297294) (lf 123709085573265) (lf 3391763)) (node (lf 10182981059645553156114) (lf 1499191) (lf 53332287348761) (lf 3473751)) (node (lf 14832345243) (lf 35738221977629) (lf 1941733) (lf 100065759117336)) (node (lf 96218610196615) (lf 5973286983) (lf 16309313747) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 117659958689846) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 1486229663507824650) (lf 1990871)) (node (node (lf 87420906365063) (lf 133055940280416) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 12470512450370236071954) (lf 3326245)) (node (lf 118208171548823) (lf 66524816023593) (lf 9150593986187843240136) (lf 3211625)) (node (lf 12953313425) (lf 12953526449) (lf 132506789404873) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 12550791339) (lf 15906513101) (lf 16711884985)) (node (lf 7600842271574581174406) (lf 102816619602099) (lf 14564368595) (lf 3506487)) (node (lf 10330573028832560988168) (lf 136901614182553) (lf 15101304989) (lf 3244411)) (node (lf 1008911880251736208) (lf 1679561) (lf 15839346858) (lf 117658348077086))) (node (node (node (lf 110512261243017) (lf 13826023502) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349415) (lf 53331750412365) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 7852236853) (lf 14564384979) (lf 3293511)) (node (lf 10671579283) (lf 103916399583387) (lf 15101305049) (lf 113259361976336)) (node (lf 1876137) (lf 127007486189767) (lf 132506722107568) (lf 1597603))) (node (node (node (lf 17043571204107) (lf 15369617486) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622121) (lf 132505178579089) (lf 3293463)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 66526963769417) (lf 3375457)) (node (lf 1302559) (lf 12953559227) (lf 1612345848116297798) (lf 13087473688)) (node (lf 127005875364007) (lf 5436416009) (lf 1099011914909499570) (lf 11677491246))))) (node (node (node (node (node (lf 155659) (lf 11677769774) (lf 155659) (lf 155659)) (lf 8486322024707295297670) (lf 15638012103) (lf 16443662549)) (node (node (lf 43433863553039) (lf 123159664394326) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 8855446076609906966728) (lf 3391773)) (node (lf 47830836371475) (lf 100617327796375) (lf 136904298930391) (lf 3162467)) (node (lf 157232243326990) (lf 12953559213) (lf 128108608643271) (lf 126454038577176))) (node (node (node (lf 1543626759) (lf 16107618358) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 13893197963) (lf 1117025763931635894)) (node (node (lf 96217938911371) (lf 16241279077) (lf 96217938911371) (lf 96217938911371)) (lf 7084346957107568115856) (lf 14430134419) (lf 3440943)) (node (lf 118209782145171) (lf 106115288719529) (lf 14161633435) (lf 3277173)) (node (lf 15100780697) (lf 680003) (lf 136904835670185) (lf 16107405340))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 1504246261309063238) (lf 16443613373)) (node (lf 11879456905) (lf 133603213631667) (lf 16443449557) (lf 3375425)) (node (lf 32437673631771) (lf 1531963) (lf 123709890928797) (lf 3383707)) (node (lf 811043) (lf 1876181) (lf 16175177901) (lf 133051511095326))) (node (node (node (lf 80396297311661228071944203) (lf 1876163) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 97318524510351) (lf 123709085573325) (lf 3482023)) (node (lf 12013723795) (lf 16443154611) (lf 14430036119) (lf 3457359)) (node (lf 12550627467) (lf 846779546229620890) (lf 16309346531) (lf 16107307024)) (node (lf 1368103) (lf 118211393151111) (lf 64329148424243) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 14027399305) (lf 16443416757)) (node (node (lf 25840603750407) (lf 16107880534) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 8855446076609906933904) (lf 3473695)) (node (lf 47832447049751) (lf 35737953558581) (lf 136904298930389) (lf 3342691)) (node (lf 87421510402190) (lf 7084401006900703232156) (lf 15504007367) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 6241755211) (lf 1693419988130267192)) (node (node (lf 113810124955783) (lf 16108011622) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 6241820755) (lf 3162419)) (node (lf 118209782145159) (lf 136901614297257) (lf 14094516378) (lf 3375481)) (node (lf 12953264273) (lf 1728707) (lf 9150666052578913616040) (lf 95668115193886))) (node (node (node (lf 9740205152083657170950) (lf 12885729344) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 114912858300615) (lf 16376496316)) (node (lf 1812111379) (lf 1482805) (lf 9003002018649834406036) (lf 3522881)) (node (lf 87421711769747) (lf 4094124059) (lf 14832738461) (lf 10939924496)) (node (lf 1859747) (lf 56630687948871) (lf 16175177901) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 1966275) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 132505178595529) (lf 3326217)) (node (lf 14161436819) (lf 16443220149) (lf 66526426882133) (lf 3342675)) (node (lf 10478164998020038606868) (lf 35738222026797) (lf 958565) (lf 86871619387416)) (node (lf 88859811084653856798556166) (lf 8486466154191170060422) (lf 16443662515) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 12214362166) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 8560262142083443769480) (lf 2040023)) (node (node (lf 87420906365067) (lf 15369764960) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849681) (lf 47834460741651) (lf 3195173)) (node (lf 118207768879251) (lf 66524279136297) (lf 123709622395033) (lf 3506535)) (node (lf 10671562897) (lf 175926222979120) (lf 1908841) (lf 102265050841116))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 14832738507) (lf 16712114393)) (node (node (lf 7600770206283894702214) (lf 16644964472) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878470707) (lf 5973385237) (lf 3408183)) (node (lf 7896026205551422750854) (lf 106115288604825) (lf 15101305045) (lf 3162491)) (node (lf 864778000343957648) (lf 1646787) (lf 15235375275) (lf 10603749406))) (node (node (node (lf 92919001391241) (lf 133053792796736) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 114363102445710) (lf 3162371)) (node (lf 5570224147) (lf 7852171315) (lf 1540279456911474710) (lf 3293509)) (node (lf 10537361547) (lf 11584825526706189451290) (lf 193520556802128) (lf 105562780467216)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 132506990739664) (lf 12885426211))) (node (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 132505178595473) (lf 3178773)) (node (lf 954848893111279762) (lf 31339772796967) (lf 66526426882121) (lf 3490135)) (node (lf 12684861589) (lf 35738221912093) (lf 2007269) (lf 102264782405656)) (node (lf 127005338443943) (lf 7047028807) (lf 16309313715) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 13893214411) (lf 1990839)) (node (node (lf 96216999387271) (lf 136354475212896) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 14430150867) (lf 3162407)) (node (lf 118207768879239) (lf 66524816023577) (lf 9150562459341049888920) (lf 3309929)) (node (lf 15100797073) (lf 106115490054320) (lf 132506789404841) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 16107651130) (lf 13355835527) (lf 13355835527)) (lf 11745452171) (lf 15906611405) (lf 1121530463204868280)) (node (lf 7600842271574514024582) (lf 102816485367955) (lf 14832804051) (lf 3522871)) (node (lf 7969822186296669536392) (lf 9150449853405433594024) (lf 1810645) (lf 3277179)) (node (lf 1008911880117485712) (lf 1745097) (lf 129757540335786) (lf 123155906297886))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 44535523155985) (lf 3293443)) (node (lf 10403094675) (lf 7852171285) (lf 14564384967) (lf 3342663)) (node (lf 102815008776331) (lf 102816351084699) (lf 15101305041) (lf 117657408552976)) (node (lf 1482925) (lf 113812943986823) (lf 1990771) (lf 13825761358))) (node (node (node (lf 25839664226315) (lf 126457662455886) (lf 25839664226315) (lf 25839664226315)) (lf 26941189333009) (lf 132506252353737) (lf 3424537)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 66526963769369) (lf 3440993)) (node (lf 17044242358287) (lf 12685107381) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 127005338427527) (lf 7047159881) (lf 2007157) (lf 13087653934))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 13490512009) (lf 16443662517)) (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 8265082710607389065360) (lf 3359007)) (node (lf 47832446984211) (lf 12282388631) (lf 136903762043081) (lf 3228003)) (node (lf 1288046537603203086) (lf 12953559197) (lf 128108608643239) (lf 16107372568))) (node (node (node (lf 2617368583) (lf 133053121708086) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 13893197963) (lf 2039929)) (node (node (lf 113810124955787) (lf 16242221170) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827497320616) (lf 16309182611) (lf 3457327)) (node (lf 100615985488007) (lf 106115288719513) (lf 14765670602) (lf 3309941)) (node (lf 12953297041) (lf 811075) (lf 9150666052579048063176) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 113262583201856) (lf 13745036271623) (lf 13745036271623)) (lf 4094009387) (lf 1504246261309063182) (lf 16443482301)) (node (lf 14027202705) (lf 133603213598867) (lf 16443482325) (lf 3440961)) (node (lf 32437673615379) (lf 33539064487963) (lf 15101305037) (lf 83572547584016)) (node (lf 1368227) (lf 1026937276964864194) (lf 1941709) (lf 136350046027806))) (node (node (node (lf 10403045515) (lf 15435874371) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 132505178595533) (lf 3514795)) (node (lf 14161207443) (lf 12685090997) (lf 972895731106496662) (lf 3490127)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 8929260084949279064226) (lf 133050571571216)) (node (lf 30239724216359) (lf 127007486173319) (lf 7718199347) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 7046832169) (lf 15638143177) (lf 9150688575524852891828)) (node (node (lf 43432789794823) (lf 133055269191766) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 8855446076609772716176) (lf 3490079)) (node (lf 84023517438318590189256710) (lf 66524279136309) (lf 123709622493337) (lf 3359079)) (node (lf 10671595673) (lf 1581121) (lf 15504007335) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 13087752250) (lf 4765048839) (lf 4765048839)) (lf 10994520700901422022666) (lf 6241787981) (lf 1693419988130136120)) (node (node (lf 113811198697607) (lf 133056342933606) (lf 113811198697607) (lf 113811198697607)) (lf 32439284441139) (lf 7852433491) (lf 3309875)) (node (lf 7896026205551489900690) (lf 106115288703129) (lf 1810525) (lf 3424633)) (node (lf 15100747921) (lf 1859779) (lf 15906660555) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 15369502784) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 114912858300559) (lf 16376365244)) (node (lf 3422724115) (lf 3825639475) (lf 1761367) (lf 3547567)) (node (lf 102815008792731) (lf 3959840811) (lf 1843297) (lf 95667175669776)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 132507057856689) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 16241279043) (lf 13624369291) (lf 13624369291)) (lf 96768768688270) (lf 114912858284177) (lf 3391755)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 53332287348809) (lf 3359063)) (node (lf 10478164998020038606860) (lf 35738222026781) (lf 1876195) (lf 10939990040)) (node (lf 88859811120682653817520134) (lf 8486466157489704943750) (lf 134706483716307) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 1663051) (lf 2039991)) (node (node (lf 96216999387275) (lf 126458870415456) (lf 96216999387275) (lf 96216999387275)) (lf 106114751766673) (lf 63227757748243) (lf 3260709)) (node (lf 87421443301511) (lf 66524279136281) (lf 136904298930329) (lf 3539303)) (node (lf 12953313433) (lf 106115557171377) (lf 13282128667113555558440) (lf 105563585773596))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 12550774955) (lf 15906480331) (lf 16712114361)) (node (node (lf 7600842263877932630150) (lf 136355683172466) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225610002451) (lf 6241820693) (lf 3424567)) (node (lf 1253401) (lf 136902151184553) (lf 15101305037) (lf 3187075)) (node (lf 1008893188419813520) (lf 1679555) (lf 15839543498) (lf 13087522846))) (node (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 113813011087502) (lf 3187075)) (node (lf 3422773267) (lf 4094107701) (lf 1540279456911376406) (lf 3342661)) (node (lf 12550643867) (lf 103916399648939) (lf 193520556769360) (lf 9664225296)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 132506990739632) (lf 12886237248))) (node (node (node (lf 918828892453707914) (lf 117661569302606) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622125) (lf 132506252353741) (lf 3277077)) (node (lf 954862087519248530) (lf 31339772796951) (lf 66526426882073) (lf 3539287)) (node (lf 14832607389) (lf 106115557187765) (lf 1892455) (lf 105563317338136)) (node (lf 127004935774343) (lf 4899528713) (lf 16309182643) (lf 102266258800686)))) (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 13893214411) (lf 1892567)) (node (node (lf 113809185431687) (lf 15436914790) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607913) (lf 16309199059) (lf 3162411)) (node (lf 118209782161559) (lf 66524279021593) (lf 14832787659) (lf 3342697)) (node (lf 15101075615) (lf 1597507) (lf 136905372803273) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 12550758539) (lf 15906480269) (lf 942139)) (node (lf 10035389090457605750792) (lf 133603213615283) (lf 16443416787) (lf 3391803)) (node (lf 1269787) (lf 9150449853405433594008) (lf 1810637) (lf 3309947)) (node (lf 319523) (lf 1876169) (lf 15168258218) (lf 15369224222))) (node (node (node (lf 1812062219) (lf 14362894422) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 53331750412361) (lf 3326211)) (node (lf 12013707411) (lf 12416622771) (lf 14564384919) (lf 3342667)) (node (lf 10671579275) (lf 103366643826858) (lf 123709823844560) (lf 123154966773776)) (node (lf 1876141) (lf 118210990497927) (lf 7852679267) (lf 14362001443))) (node (node (node (lf 17043571204103) (lf 16107814990) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622097) (lf 123709085524113) (lf 3490073)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 123709622509781) (lf 3490145)) (node (lf 1288046537603203086) (lf 12685107373) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 8486322024707362447522) (lf 5973286921) (lf 66528306159701) (lf 113261375242286))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 14564335817) (lf 16712114389)) (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 8855378520966094717072) (lf 3408159)) (node (lf 30238650327047) (lf 828762948696850582) (lf 119311441666201) (lf 3260771)) (node (lf 10671579279) (lf 12685058205) (lf 15638257863) (lf 133051108442136))) (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 1663115) (lf 66527500640313)) (node (node (lf 113811198697611) (lf 16643981413) (lf 113811198697611) (lf 113811198697611)) (lf 8855234388183685070992) (lf 8929188018558074372242) (lf 3506479)) (node (lf 118208171532423) (lf 136902151184567) (lf 14765670554) (lf 3342709)) (node (lf 15100780689) (lf 1630403) (lf 9150666052579048063144) (lf 136349911810076))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 3288702989) (lf 1504246261309030414) (lf 15906611389)) (node (lf 7674638247921714299016) (lf 8929043885775664726162) (lf 14832803989) (lf 3473729)) (node (lf 32437673615371) (lf 4094124083) (lf 15101304989) (lf 85771570872336)) (node (lf 1400995) (lf 1630279) (lf 1941677) (lf 11677319203))) (node (node (node (lf 11476787339) (lf 15436636262) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 114912858316945) (lf 3547567)) (node (lf 12013756563) (lf 16443187381) (lf 1777753) (lf 3539279)) (node (lf 1286173) (lf 1548349) (lf 827491) (lf 136349106503696)) (node (lf 30239724199943) (lf 7896134315035445444742) (lf 16443662563) (lf 1966115)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 14564270217) (lf 2040051)) (node (node (lf 43433863536647) (lf 136353804124246) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783057) (lf 1728595) (lf 3522847)) (node (lf 87421443301523) (lf 35737953558553) (lf 136903762026649) (lf 3424615)) (node (lf 10671595665) (lf 175926223011896) (lf 15503777959) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 5436448781) (lf 13872496542763149099064)) (node (node (lf 113811198828687) (lf 136354877866086) (lf 113811198828687) (lf 113811198828687)) (lf 63225610018867) (lf 5704933397) (lf 3326259)) (node (lf 7896026202252887867526) (lf 136902151184565) (lf 53332555767837) (lf 3449251)) (node (lf 15101075609) (lf 696397) (lf 15906660523) (lf 102265185058846))) (node (node (node (lf 110510650499207) (lf 126456722931776) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 114363102478534) (lf 15839494332)) (node (lf 5570207763) (lf 4094074931) (lf 48934106587159) (lf 3178821)) (node (lf 10671595675) (lf 3959840795) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 1384611) (lf 56630151012359) (lf 132507057660081) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 16241942642) (lf 13624500363) (lf 13624500363)) (lf 96768768655502) (lf 132506252353743) (lf 3457297)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 66526963769431) (lf 3424599)) (node (lf 12684861595) (lf 33539064438813) (lf 1908965) (lf 95667712540696)) (node (lf 100617059377319) (lf 1646665) (lf 134706483585203) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 113261912113206) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 43435877294091) (lf 1990887)) (node (node (lf 113809185431691) (lf 16107962464) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607917) (lf 12470512451469814947906) (lf 3309861)) (node (lf 100615985504407) (lf 66524816023605) (lf 136903761928345) (lf 3178857)) (node (lf 15100797081) (lf 12953559217) (lf 13282196222757233557544) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 14832771277) (lf 16712016057)) (node (lf 7600842271574581174410) (lf 92487031319405306755432466) (lf 7852433429) (lf 3473719)) (node (lf 10330573028832560988180) (lf 136902151184537) (lf 1843421) (lf 3219847)) (node (lf 1008911880251736216) (lf 1745091) (lf 15839543466) (lf 113260301500446))) (node (node (node (lf 110512261177481) (lf 13825065027) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 1712209) (lf 3227907)) (node (lf 5570453523) (lf 3825639445) (lf 1540278906820018198) (lf 3162439)) (node (lf 102815008776339) (lf 103916399648923) (lf 1585320401323098192) (lf 13087408144)) (node (lf 1482921) (lf 118211393167559) (lf 132506990543024) (lf 1335363))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 26941189365777) (lf 123709085556881) (lf 3162391)) (node (lf 1237015) (lf 31339772698647) (lf 66526963769429) (lf 3318163)) (node (lf 121508719730837) (lf 106115557187757) (lf 57731273252903) (lf 10201096216)) (node (lf 100617059360903) (lf 5973352521) (lf 133605898215603) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 15369420854) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 1679563) (lf 1892535)) (node (node (lf 96217938927759) (lf 1966181) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 14295916691) (lf 3359023)) (node (lf 100615985488019) (lf 106115288719541) (lf 14832787611) (lf 3285391)) (node (lf 10537345169) (lf 581699) (lf 136905372803241) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 1695823) (lf 25368084538)) (node (lf 11879456911) (lf 133602810945683) (lf 14295916693) (lf 3522875)) (node (lf 17044376608787) (lf 9150418326558640242840) (lf 1810589) (lf 3342715)) (node (lf 352291) (lf 1745101) (lf 1974509) (lf 126454441230366))) (node (node (node (lf 5033287691) (lf 15033172035) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 44535523123217) (lf 3350935)) (node (lf 14161191059) (lf 12685058227) (lf 14430134471) (lf 3359055)) (node (lf 12550660251) (lf 103366643826842) (lf 1859683) (lf 15369109520)) (node (lf 1876149) (lf 127007083520135) (lf 7852679251) (lf 14362632278))) (node (node (node (lf 25840603766799) (lf 133054732320846) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605713) (lf 132505178546321) (lf 3522841)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 119311441764505) (lf 3514795)) (node (lf 157232243359766) (lf 12685107357) (lf 1612345298024710182) (lf 123155503644696)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 13724904574675183108148) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114245bc4070789 0x1c3245cc45507fe 0x1d0c342470d8e86 0x5fc45dc6c30d0b) (w 0x22fe39786a2917b 0xe42460c7430d85 0x1e12461c17f1176 0x2316459889709f6)) (q (w 0xd7a463c0670161 0x119c22848c981c2 0x233633386ca9197 0x233e387872f0d11) (w 0x1a341c986650d91 0x234e09e835e91a3 0x1b1446ac72f0e59 0xe4c46cc62b11af))) (q (q (w 0x18b4333873091b7 0x141c1e248dd8d1e 0x23863a1869e91bf 0x238e396872f0df5) (w 0x1be2472c62d0aaa 0x1cb431648e78d0a 0x1d0c37c472d8cc2 0x23ae473855491d3)) (q (w 0x73436986f70d2d 0x1c42477c3b111db 0x23ac0bf47118cc6 0x2306460869e91e3) (w 0x16d2479c4210a49 0x149247ac3a9075a 0x11b41e248f78942 0x199c347446788ce)))) (q (q (q (w 0x23e611c82708d1f 0x16d247dc1e904b5 0xb0c1ae48fd8bda 0x1a94390868a91ff) (w 0x72416280189203 0x241623884529207 0x62a355c7350d55 0xc4417c49078252)) (q (w 0x9b403485b89213 0x243648081809217 0xe3c0c0836711a5 0x19a433186c30d16) (w 0x60a34fc69f0d4a 0x93432548d381f6 0x14dc424490f8496 0x244e2df85d29223))) (q (q (w 0x245633186a504bd 0x16d248bc1830d16 0x22ec0c149198b7e 0xcb40f0491b8722) (w 0xe141bf8828923b 0x21743ef8018923f 0x1fcc05788169243 0x1f3405180189247)) (q (w 0x1bf2492c7f3102a 0x249e36486fd8dfe 0x24ae1c889298aa6 0x1b92496c7210dc5) (w 0x24be35386e58dfe 0x154a330c6610d69 0x1d0435e493191ce 0x210c3ea80188d7b))))) (q (q (q (q (w 0x1f8443080188fab 0x20b43e880188fc3 0x24ce23483c48fa3 0x24ca49ac3e1089d) (w 0x15041e249338a6a 0x24722a2c545126f 0x13fc46f491d8666 0x237e493839089ff)) (q (w 0x1b1a331c6630d49 0xc2417e46a5922a 0x24e623183c4922b 0x24ee009801702c9) (w 0x24f61d483ab0a49 0x18b249fc7430d61 0x24fc361494191ae 0x1ae24a2c2fd1287))) (q (q (w 0x1a3417e89478cca 0x15c42b986489293 0x1bbe39786ee9297 0x253e26a894d8d12) (w 0x1cac376c7430dd9 0x254e330868892a3 0x2556346894705fd 0x1bd24abc0e10265)) (q (w 0x1b2e36584d70cce 0x1f3640a87cd0031 0x97c354c6670d51 0x256e37786e092b3) (w 0x211c40c8311111d 0x257e29e83c492bb 0x206c40c84ef104d 0x258e37686f892c3)))) (q (q (q (w 0x1a324b2c55309aa 0xc4444d46658cca 0x9b2346c81b1092 0x253c0be4967815e) (w 0x221c3ef81e092d3 0x25ae36783b08fbf 0x25b60e381c906b9 0x25be2b885730c95)) (q (w 0x1a6248ec96d123a 0x23b232fc1cd0cbe 0x111a16bc3b105ae 0x39429346998dbe) (w 0xe6c124835c91db 0xde41af496d86ee 0x25ce47086f892e3 0x1f524bac15f0315))) (q (q (w 0x8e41344977814a 0x56c051818a92f3 0x25de4bb884492f7 0x16e234cc6690d31) (w 0x1a6437c497d8472 0x2bc0c546998aa6 0x1a96352839092ff 0x1b7a4c0c1590031)) (q (w 0x1d0e37c86df8e86 0x1f044c1c47b0a89 0x24b434549858f7a 0x1ad24c4c447130f) (w 0x5dc07a46b5917e 0x60a0bbc2e9098e 0x22fe3d587fd1312 0x60a4c4c3a707d5)))))) (q (q (q (q (q (w 0x1cbc370498b929e 0x263e4688182931b 0x1f263e487fb0031 0x1f6e42c87db0031) (w 0x9b24c8c2e101e9 0x7140ff4993846e 0x175420485a883ff 0xa2413749958bae)) (q (w 0x50c3d0499783de 0xd724ccc8390f7e 0x20324cdc3750572 0x12324cec7ff09de) (w 0xcf24cfc3bb077e 0xcfa19ec34103ae 0xe4a1a0c1d503b6 0x123c29549a184fa))) (q (q (w 0x86415149a3882a 0x269e10981fc934b 0xd724d4c49b0789 0x11524d5c2250556) (w 0x238c2ab49ad87c6 0x26be22b84528aaf 0x26c630e86191159 0x26c444486171119)) (q (w 0xb74172835e9363 0x26d6361838e9367 0x194a4dbc6b504c1 0x1434889b98e6a) (w 0x164c31549bb839a 0x17f62fe862c937b 0x1df24dfc4fb0c59 0x184c44649c1832a)))) (q (q (q (w 0x223a4e2c60f1387 0x271445a89c78c32 0x206430d888c9393 0x188430c88249397) (w 0x23041c849cb9396 0x194c00249cd84ba 0xffc4c446538caa 0x564476818a8cab)) (q (w 0x115432a845091db 0x1ac433489b48cab 0x7140e382708cd3 0xc3c1888788936b) (w 0x7f60e281fc939f 0x27463f983110fed 0xf124e9c15f0a4d 0x199c35f49d588d6))) (q (q (w 0x1afe18a862c8ccf 0x26fa4ebc4210b69 0x13ec2ab89bf862a 0x27660f4857e8aaf) (w 0x276e0e5856d0ac9 0x2776035806d0b79 0x12124efc42108a9 0x27862ea85d70812)) (q (w 0x278e03380690b79 0x27961c989431211 0x16da4f3c3110725 0x17ec32449e98b7e) (w 0x27b6020826e93d7 0x19324f7c23904d9 0x19224f8c5fb06ce 0xc443d849f38b7e))))) (q (q (q (q (w 0x1854309881893eb 0x27e632385b493ef 0x27ee308860f0ac9 0x27f630d861f0ac9) (w 0x14944afc53b12bd 0x2806251852a93ff 0x130c3064a0382c2 0xe3c4a182fa940b)) (q (w 0x13fc08984e4940f 0xb8c3264a09802e 0x28360b085269417 0x14941d383d712bd) (w 0xbac3244a0f88aa 0x9441364a118c9e 0x93c1364a13849a 0x284c3278a158496))) (q (q (w 0x285e108826c9427 0x9c4108803d0401 0x137c5074a1984da 0x2876270852a9437) (w 0x17ec3254a1f8316 0x257418a89c09443 0x127429249c185e2 0x28962f486489447)) (q (w 0xe6a513c4bd094d 0xa2c1374a298646 0x28b62cc85d29457 0x193a517c15f06c9) (w 0xeac2954a31898a 0x164c2bc4a338752 0x28de0d7876a946b 0x24ca4c0c8731301)))) (q (q (q (w 0x11bc2ae49338a66 0x28ee210852a9473 0x193251ec3790c99 0x1d8a51fc3790c0e) (w 0x290e4048a4184fa 0x14aa522c31510a9 0x1cbc3874a478942 0x292e1f084549493)) (q (w 0x1492526c5350a51 0xf5c2274a4f8a6a 0x2114055897694a3 0x10ce219852692ef) (w 0x16a2529c1db0551 0x16a62e985d7043a 0x2956261840f0789 0x295e27e85010789))) (q (q (w 0xf1252cc24f0715 0x13d43164a5b8a22 0x297e11d827094bb 0x24e2530c4270a55) (w 0x2bc22a446988d2 0x298e237844e9273 0x1db63bc876d0031 0x1b3a532c66105f5)) (q (w 0x1b3e1d880051372 0x26e615682b11375 0xf120e7c1cf0031 0xb0c1b24a6788f6) (w 0x29ae261864894d3 0x1dba536c4b90a49 0xf12537c7f3061e 0x1542538c1d900ae))))))) (q (q (q (q (q (q (w 0x107c29448df91be 0x10842274a738a7a 0x29de278855094eb 0x1d3a53cc5370c99) (w 0x134a53dc7f300fe 0x154253ec17f129a 0x10cc2954a7f91ce 0x2a0607e817e8867)) (q (w 0xc76023831d0271 0x159630c861d0ac9 0x2a0e17d89530305 0x17be17185ef0c19) (w 0x121a4a0c941071d 0xefc1dd855d034e 0x2a1e0af835e950b 0x14ac544c5b306c9))) (q (q (w 0xa742ea4a8b82be 0x258e4b18554951b 0x14341e24a8f89aa 0x164c2ec4a918a26) (w 0xc6c1c9863104e6 0x296e2858a5a9527 0xd72533c47514cd 0x60254ac2e305d6)) (q (w 0x2042308a9791d6 0x2a6e0a1817e9533 0x9c24d4c3a91351 0x1942284a17942e) (w 0x17142da4a9d80da 0x110a550c41d153f 0x1bca551c5550e86 0x254c17d4947928e)))) (q (q (q (w 0x60a553c17f154b 0x5fa554c4d3129a 0x2aae085894f929e 0x1552556c23d14d1) (w 0x8440ff4aaf88ba 0x1b5636a83b09563 0x1542559c13d02fd 0x4743b74ab58a5a)) (q (w 0x1ac647486b0823b 0x2a3a474c10b0305 0x1be42a94ab781fe 0x1bce37f86f29573) (w 0x1eac040810b117d 0x6b40cb84570e9a 0x1aea45fc7fd0aba 0xec22746bb8d9a))) (q (q (w 0x2af62378abb88a2 0x202255fc29d0735 0x2aec1f54ac18b7e 0x42c0bf43eb889e) (w 0x4f454087aa9587 0x12741e24ac582be 0x1bec37784d2958f 0xc540d7876e9593)) (q (w 0x1922565c7f313a2 0x10741f54acd8c02 0x293e20f8a4e959f 0x27fa369c6d30761) (w 0x1d0c2a94ad1883e 0x1a2c0c04ad3888a 0x111c371c6e30e42 0xe443fb4ad58102))))) (q (q (q (q (w 0x2b660b1852a95af 0x2a3a56dc52d0aa5 0x42c17d4add81fa 0x2b8629d864895bf) (w 0x1fdc4e8831b0239 0x1c3e4c6870e823b 0x263630185410c91 0x1752571c4150b69)) (q (w 0xe4c31882730b26 0x2b82572c7f713a2 0x15143244ae79582 0x1fec4028ad095d3) (w 0x1fec4028ae7078a 0x2b9e1e5844295a3 0x16a421886030789 0x2b442f385b51012))) (q (q (w 0x183c56087fb100a 0xd54125823e95a3 0x2b4630b8ad095d7 0x602576c31b1281) (w 0x2043a64aef8102 0x276e1d689da95e3 0xb224c8c0dd1321 0x71410142c98392)) (q (w 0x18362b9860c8407 0xf9a1f6c3a707d9 0x72416343e7874e 0x8fe0e3823e858f) (w 0x802253c3ab094d 0xe9c1f44201838a 0x169e2b785a687d3 0x16aa2d2c56f0b49)))) (q (q (q (w 0x7144d345ab8ade 0x29562b98a54934f 0x2812513c3ab144d 0x72c4fd4a058ae6) (w 0x27f60e589fc93f7 0x15922f7c5730bdd 0x72457545658396 0x16562b4859495d7)) (q (w 0xf522b5c56b0bfd 0xe8420c43d5873e 0x8b60df822c8833 0xada2cbc5690b2d) (w 0xe8c24c42b78382 0x125e1d184968933 0x7aa0f6c1bd03d9 0xe7c1e941eb837a))) (q (q (w 0xf461cf83d087a7 0x297a2b0c1c30ac1 0xde448e45ff8146 0x26163da8984923b) (w 0x28624e0c9c1111d 0x1fc44c049b5936a 0x150e2a18a849303 0x1250cc4f1156d)) (q (w 0x1974002465b8cb6 0x195e32b80048cbb 0x18a002c6590009 0x19c406c40638cda) (w 0x196634881cc81b3 0x732336c6930399 0x1a5c0e646718d2a 0xec636883b0839b)))))) (q (q (q (q (q (w 0x18fa348c7390c7d 0x1cf431f46938e76 0x1a5e39f863e8d2b 0x1a0a31fc7330c7d) (w 0x1d0403146838e82 0x3663a080d880c7 0x19ba33dc72f0cf5 0x1bfc33e466f8e42)) (q (w 0x19fe366867e8cfb 0x1b5a366c7350e05 0x1cd433b46d18e6a 0x1a6e39a869a8cef) (w 0x18fa34ec7350d39 0x1cdc336463f8e6a 0xec639b83b08cdb 0x195a36bc7290e09))) (q (q (w 0x1c7c38346578e52 0x1638f80048dff 0x19e2338c71f0ce1 0x1bdc36c46798dee) (w 0x1ba637b86e88db3 0x1b4a32dc6f70cb5 0x1b0433546d38dee 0x1abe36086ae8cd7)) (q (w 0x6232ec6c10cb9 0x74c00c41c5838a 0x72e0e5801883a7 0x620e3c1c70031) (w 0x74400c41c98392 0x1b063eb801883a3 0x6237bc7a90031 0x1fb400c47038fca)))) (q (q (q (w 0x1c1e3f480188e0b 0x6238fc7f10031 0x2c0f040198e96 0x4600881e08017) (w 0x78200ac01503c1 0xe942b041e18fb2 0xeb44fd45618ace 0x1c861d689fc8acf)) (q (w 0x15922f7c4bd0bdd 0xeb40e54565875a 0x1b061ce86c08397 0x1bda0f0c86303c1) (w 0x219c38146f78f6a 0x1c1643787048e07 0x1c7a383c86b0e0d 0x1d5c00c471f90e6))) (q (q (w 0x20143fd8ac68033 0x13ac369472995a2 0x107c2da44eb89e6 0x2b0439485f10e5f) (w 0x2c0e4473395a2 0xdb41c747358022 0x1ab632d86ac8e6f 0x1ce6316895109a5)) (q (w 0x112239dc5c90b51 0x5341af473d8dc6 0x120457884448e7f 0x1974385474188ae) (w 0xe4c46b86308e97 0x175c2e982730b26 0x5400587c88eaf 0x1b8c22247a98022))))) (q (q (q (q (w 0x1f5e1bc864e8dc7 0x193c2fd83671281 0x1f9607e8a7c8fb3 0x1fa63fd8805126d) (w 0xe3a39cc0ff0e71 0x12f432647ed9176 0x218e1598aa68fe3 0x71246bc0ff09a5)) (q (w 0xc5439c49378072 0x1c6e369871a8e73 0x254627a80fd1551 0x1cac1c789f10c59) (w 0x27ee37a86ed119a 0x19b438cc7190b29 0x27f621085288cdb 0x25a2542c15f0a51))) (q (q (w 0x1cb24b4c3cb0102 0x2a043f286890bbe 0x1f961e389de8e5b 0x148c54e8abb0f91) (w 0xbec2f1862c954f 0x187c3f98acb0bc7 0x1a24403866111aa 0x204540896912a2)) (q (w 0x1dbc3d584f501fa 0x1d024b4c1af033a 0x2040c0868b125a 0x1dbc27a8aec8e83) (w 0x12043a0874c9553 0x1eac0cb8aa88e83 0x19241b385fb0e82 0x25a43fb85bf0c9e)))) (q (q (q (w 0x14942938415027a 0x28e43fe87331016 0x1fa42ae84810e9a 0x2aa625e89f292d3) (w 0x1fec40283c512d2 0x18f43fa49698fd2 0x2b1e3d5815f156f 0x149c20a813d0e82)) (q (w 0x25a43ff849b0a4a 0x202451c855d0ffa 0x1fa43fd8805078a 0x1d06399880b101a) (w 0x25a653c8379156d 0x4f418d872d158d 0x1cb44b487f68e5b 0x1ffc3b784e70a4e))) (q (q (w 0x13f425c850d0986 0x1fec40283c50e82 0x1ccc405880d0fd2 0x282408d87c88e5b) (w 0x197436d83d28e83 0x25a630386488f93 0x282624784150a49 0x281c1c785e50d95)) (q (w 0x19343fb836714de 0x18f43fa8607147e 0xf2c45f876f01fe 0x1844403850b0ffa) (w 0x184c3ff86150fe6 0x27741ac823e8a17 0x94c21085290b7a 0x142c303864d0c92)))))))) (q (q (q (q (q (q (q (w 0x1fa4399880b0ace 0x1fec40283c50e5a 0x1b2e2e185d48a17 0x1832396c2eb0c9d) (w 0x1fa6324864f05d6 0x1b24537c6fd0aa9 0x1ea640287a8956f 0x9c1ea4ac7849e)) (q (w 0x2b2e04686ce87ab 0xf12568ca8d0f51 0x29aa2a4c5490a96 0x29ae3f4854b8982) (w 0x174a1d8c3b10e31 0x175238cc40307fe 0x4ea576c5d70812 0xf542214af185da))) (q (q (w 0x8c22443d5888a 0x1972579c3cd09aa 0x111c221805f0046 0x34c24c86eb15eb) (w 0x1cba069c4d109aa 0x17c20c472f8b82 0x2b4202fc4470886 0x93c46f87f70702)) (q (w 0x257a568c27306ce 0x2bde4f989130b32 0x2be61c789270aa1 0x193c1ac824b047d) (w 0x1d042724afb8a4e 0x1fec57d895f0e32 0x14743f44741900a 0x107c21387410936)))) (q (q (q (w 0x18744ed85b50b6e 0x58c53047418b7e 0x2bf6213852894c3 0x182c3f44aff82c6) (w 0x166c14c895f0f52 0x2bd436e4b018b32 0xb8c306405f80be 0x244c58085d695eb)) (q (w 0x20243a685bf15ee 0x20143fd845708c2 0x1fdc4e8894095ef 0x193c4f5836706f2) (w 0x57c56187aa93a3 0x1ea4171835f027a 0x2b4454682970c96 0x233434788d515ca))) (q (q (w 0x166457687010df6 0x2744296895f0a9e 0x1fcc40287fb0b7e 0x2b4620a844493a3) (w 0x20222efc5df09a5 0x203430f8af713a2 0x18f43fa899d0ffe 0x14841af4ae59016)) (q (w 0xae4580c37b15ef 0x16d41dd87a90fd2 0x16a42eb829f0532 0x1184404874d0b7e) (w 0x2c0e4ed880508ae 0x16dc3f484bd15f5 0x2024582c5bf13e6 0x1fd457289db15fe))))) (q (q (q (q (w 0x2b8a583c80b0c7a 0x2b8e40484430b7e 0x14b42a786f90dbe 0x188c1e58b03160e) (w 0x1fd4572880713b6 0x26743ff880b0c7a 0x258e4b184d295cb 0x2b0a581c37906c1)) (q (w 0x4f40af87ab14fe 0x2b265648550960f 0x16da584c61715c9 0x16fc4f98afb0bce) (w 0x2bee4048525084e 0x2bb430285a1158d 0x16fc4f989130c9e 0x2b92563c4571012))) (q (q (w 0xdb446f4afb95f6 0x2c360aa835e9617 0x1ea430283810c95 0x2c2c3fb8297053a) (w 0x2c2e2df8aed04e6 0x115c3868a351225 0x15842a88aa30df2 0x20241e586910dae)) (q (w 0x1fd4583852b082a 0x257c29f878f1616 0x20143fd861b0fe6 0x201c57d852d1012) (w 0x267457285db1612 0x2b1c22146918ffe 0x14a453984150e52 0x23f44f946d78796)))) (q (q (q (w 0x1b5c29188090b7e 0x123c26886f1125a 0x1b3a36bc8070796 0x16842e94729810e) (w 0x2b9247ec5a90f1f 0x2c244ce86910dae 0x1bbc37d8ab50ffe 0xf2c348848f09a2)) (q (w 0x26743ff8b09100e 0x1b5e22b87568d23 0x28d640285651609 0xd8455ac2df058d) (w 0x2022572c365158f 0x18f43fa8aff146a 0x1a4430c86911016 0x2bee498817e946b))) (q (q (w 0x13943fb811d0ead 0x244c3a6840d0542 0x1c64576845708c2 0x1034489411d8b7e) (w 0x178417d440d880e 0x139407b8557062a 0x1c0435d86210fe6 0x16fc38c811d0a9e)) (q (w 0x276a08ec80b081a 0x47428e85b50c3a 0x1dbc2df880d0a5a 0x28d44af840d0e82) (w 0x13ec34887fb100a 0x203420687410ede 0x201451a895f0d22 0x1a4430c88090ff6)))))) (q (q (q (q (q (w 0x153e46c838e823b 0x155e29480e9094d 0xefc29a841f149e 0x1d061e584d08d23) (w 0x1bb43a6c48f09a1 0x11ec23a850a91b3 0x17143f44a358aba 0x1fa2583c3bf160b)) (q (w 0x2c1c28545c98b92 0x1492583c11d1002 0x2b043f44b098b62 0x200429b8b070776) (w 0x27c41c74b07823a 0x1ccc2068a3493e3 0x202408e8801160e 0x47608e88010a6e))) (q (q (w 0x2bb4546827315ad 0x92c1e287a90b3a 0x181c3048367083e 0x27cc32785b50b6e) (w 0x28d640287fb0b7e 0x202456bc59d1225 0x2aa41e24b0788ae 0x20143fd8b071012)) (q (w 0x1b7c57387fe9617 0x201c51a86c30c26 0x1054404811d0c22 0x29cc2938b0b0a52) (w 0x18444ed815f023a 0x191c1b04ae7823a 0x1ffc1e58ae29617 0x276c40386df0c26)))) (q (q (q (w 0x20144af8b070c22 0x257c5838ab90ff6 0x18f43fa8ae70a5a 0x47440287fb0f56) (w 0x135a55cc8011016 0x1ca2571c4950206 0x1124248845d08b2 0x2bcc57184d10886)) (q (w 0x143c1e247298796 0x21c565450f8a2e 0x2b8c394844909d2 0x1ca622c845d0796) (w 0x22de2608437116d 0x1492565c5c10ba5 0x54429345578aae 0x1b94394844295c7))) (q (q (w 0x2a7a394c3cb0de6 0xdf43274a9f883e 0xdec3264ae78b8e 0x472587c60915e7) (w 0x10543944b118c22 0x16fc51a85b50d92 0x4743e387f91006 0x1dbc50c87f28e53)) (q (w 0x2022195c3390656 0x201c40589db0e52 0x2004394c7ff1622 0xd8407382c68f8f) (w 0x184c3e3480386ba 0x167440447c7823a 0x2acc4d987a8946b 0x171c085863b0656))))) (q (q (q (q (w 0x18542da87f30c82 0xf2c2218415146a 0x1c043478b11100e 0x2c1c2a986f90dbe) (w 0x4743fd880512be 0x184c3ff432b8a5a 0x2c444ed87c70656 0x18f43fa8ab91002)) (q (w 0x1ca2195c11d1016 0x201a394c11d0c26 0x1ffc56e83cb0c22 0x2c1c28b85050ede) (w 0xcac273872912be 0x20143fd88011572 0x10542ab432b823a 0xf2c28584430776))) (q (q (w 0x149a282c7ff0d22 0x3fc26b848f158a 0x1b843b7868f0dde 0x14141e588bf0dce) (w 0x184430a88070fe6 0x18f43fa843f0ffe 0x202c29b855d08ae 0x474309832b023a)) (q (w 0x296c28186908a0b 0x20143fd832b0a0a 0xe24327432b823a 0x142a28bc5c70a0b) (w 0x244a285c3bb077e 0x299c565472994ce 0x1ea607d817e8edf 0xd823e3c4370789)))) (q (q (q (w 0x172c325480782be 0x474307832a917f 0xcae1bb839a823b 0x23ca51ac6cd0cb1) (w 0x106c2ab4ab98972 0x2b2e126823e958b 0x23ca583c5c70c95 0x2452588c4c5097a)) (q (w 0x13c446b49158216 0x257c4b483c491af 0x108456085b492d3 0x159c560c11d0ffa) (w 0x2c141e24b13900a 0x10342a58518960b 0x130455c45198b7e 0x2ae61ec844e8983))) (q (q (w 0x2a9a328c5ef0ca1 0x1084479852901d2 0x238e4718550954f 0x2b024ebc5bf13ad) (w 0xd72560c8050aca 0x115c4894b1586f2 0x1c842c089d1162f 0x20242df85b513b6)) (q (w 0x267431e87f50842 0x2c4c4068ac10ffe 0x4743fe88051016 0x14fc32647f59002) (w 0x203621284509003 0x267625281610a55 0x2752465c41d1195 0x11ac528446588ca))))))) (q (q (q (q (q (q (w 0x27561dc8ace93a3 0x16fc206854b0789 0x2b062cd8a8c94a3 0x29d2567c2c506c9) (w 0x16fc399871908d6 0x2c4e1ab85268e67 0x4743fe87331011 0x13bc2aa47338fea)) (q (w 0x26be1e389ae8feb 0x2b8a58cc49f0a4d 0xefc2e44ae3894a 0x10e621c83c48b93) (w 0x2b1258dc2d90c55 0x15145824ac58a6a 0x11a429b8aa6960b 0x1ccc3fd88050a16))) (q (q (w 0x2a0a08ec11d0ffa 0x1814325450b81f6 0x201635d82fc8e67 0x28e2553c0eb094d) (w 0x15842bc4b1d8a6e 0x2c8611b8360963f 0x91c21784b305ad 0x5ae0b6816b0416)) (q (w 0x209a0b6c15f101d 0x8e41b242478636 0x10be1b6839085af 0xd92259c5630b79) (w 0xc6c57c4b23847a 0x230412e4b2589f6 0x5140a3865c964f 0x9d413c8658828b)))) (q (q (q (w 0x9d413c81cc9653 0x2cb60af852a9657 0xd84597c2df06c9 0x5400887cc9663) (w 0x11843a74b33903e 0x2cde0aa8360966b 0x193a599c00b1665 0x8e41b04b3986fe)) (q (w 0x2cf6143826c9677 0x2cfe0ac810f0315 0x2d0650b820104e1 0x14925a1c04104e1) (w 0x19325a2c52901d2 0x3f44c54b47870e 0x2d2605784529317 0x1f325a5c2bd06b9))) (q (q (w 0x11125a6c15b02ae 0x207c5994b4f8e86 0x184430e89609667 0x13c44fb882696a3) (w 0x85c10049f789f6 0x27404b87cc96a7 0x2d5e0f9826896ab 0x2d661b080e706b9)) (q (w 0x2cd25adc24f0bad 0x248e3f98923013e 0x2cd62f484bd0c19 0x1c9616987250ad5) (w 0x2d761f1809d08a5 0xd8a5afc95f0a4d 0x11ac22743638c8e 0x2d8e17182c696c3))))) (q (q (q (q (w 0x2d960ea82871329 0x12125b3c6a904b9 0x5640c54b698862 0x25164a2839296d7) (w 0x1f1a5b6c0e30391 0x1f1e29585290976 0x9144dd4b6f87fe 0x2dce11b8ae496e3)) (q (w 0x2dd60e381c504e1 0x24e61d383a91271 0x16d24a2c30f1289 0x1e6a565c5bd1596) (w 0x2dbc2284b778a7e 0x10842de4b6f88aa 0x10de21b848c96f3 0x96a5bdc2b305f1))) (q (q (w 0xa5c19548c19182 0x2df61b389cc8657 0x2dfe0ac80e50315 0x2e060a7853f0a51) (w 0x2b6425384bb0a51 0x1c007812e95b3 0x2e0e25d84a6825f 0x2d7a5c2c1e91129)) (q (w 0x2d7a5c3c3c5093a 0x28cc1dd853b0fe2 0x2e2620189888fe3 0x26ea164c2df0591) (w 0x174a039c07100e6 0x10d42de49bb8b3a 0x2443a44b8b8b6e 0x1fc3ac47498106)))) (q (q (q (w 0x111a5c6c7490f6e 0x2e1440d4b8f8796 0x2d3e5a78554970b 0x134a5c8c3cb1315) (w 0x107c5264b938216 0x1edc0a18798949b 0x50c3d14b95905e 0x16da5cbc83b0f82)) (q (w 0x42c5414b998b86 0x22ac1e584489737 0x2443d84b9d90fa 0xa3c4294b9f908a) (w 0x2c3824ba18eca 0x2a5d1c8a50022 0x1cd25d2c2890506 0x1f425d3c2890506))) (q (q (w 0x2ea641b80110016 0x2c0e381c504d1 0x24da5d5c1e10022 0x24de136826900ca) (w 0xd825d4c0151751 0x2d6449b4bad82b6 0x2eae00a8baa975f 0x1bda5d7cbaf06c1)) (q (w 0x543de800b0022 0x13143064bb18f7a 0x2ed63278bb38c96 0x2c00880150fa9) (w 0x128c2724bb7909a 0x238e471862c9773 0x14aa5ddc4ef108d 0x94c1ae4bbd81d6)))))) (q (q (q (q (q (w 0x8d439083010b6e 0x213c1e5884684a7 0x2f0630b8619177f 0x9a25e1c2e506b9) (w 0x2b9a5e2c2190426 0x2ece1be85c71766 0x200a3a1c7430aa9 0x28c43064bc786fa)) (q (w 0x2f2611882709463 0x16da5e5c5cb16c9 0x2f3e1188bcd8b8e 0x2f461178a1506c1) (w 0x21f25e1c2dd1785 0x299c2ec4bd388c2 0x2f5e36f844497ab 0x1d425ecc5bf0ba9))) (q (q (w 0x2a40c54bdb8332 0x1b7c2244bdd824e 0x2f8601d818a97bf 0x62a5f1c2c706bd) (w 0x49c5f04be5816a 0x2f8e4d98be297c3 0x205a5f3c6010c95 0xdec1ae4be98796)) (q (w 0x2fb611c85bc97d7 0x17e24b2c4f112c9 0x26c1334bef8a3e 0xf12133c28b03e2) (w 0x2ec223bc47708fa 0x2e625f8c28d050e 0x54c2944bf38462 0x7c0254153884e)))) (q (q (q (w 0xee4245401f87fa 0xefc24244898912 0x2fd610c85d48917 0x2fde14c829f1761) (w 0xe6a59bc37f166d 0x840254bf986f2 0x2f42aa844707fa 0x1cb44f9404b88c2)) (q (w 0x257c32743fd8b7e 0x2fee31e87c28e5b 0x192a5fec06d02c9 0x16fc5ffc60906f6) (w 0x190410c863a9803 0x300e2cf85d30bb2 0x1ed42a289850a22 0x22dc48945118f7a))) (q (q (w 0x26162cf87bd0f6a 0x11943808b8d12b1 0x18ec0f486070aa6 0x2fdc5f882190f56) (w 0x167c3de87b504e6 0x300c5ec84570f5a 0x185430887bf130a 0x167c29685110f76)) (q (w 0x1eae2cf8bd88a23 0x157219ac33517f1 0x2ce40dc495994ce 0x181c4ac89130b9e) (w 0x2fdc14e82190c76 0x167c3de87b50f56 0x18cc4f947bd8a22 0x30045d885110f7a))))) (q (q (q (q (w 0x1ebc3078bfa8a23 0x16fc32545118a22 0x261623f83c48f7b 0x97a59cc1550a4d) (w 0x13d439c4c01925e 0x17042cc83c48e73 0x300e296864e8b33 0x11e024804711dd)) (q (w 0xd82477c42108a1 0x13d43b84c0586ee 0x10242d54c07904e 0x1db427a871e9813) (w 0x13bc27a877e9817 0x1e24278889a981b 0x13ec3be4789981a 0xefc2434c0d9106))) (q (q (w 0x30344474c0f8776 0x13c444c4c0d8f12 0x19c1344c118f0e 0x18845dd88549827) (w 0x13bc3dc4bbb8c2a 0x305630a86210f8a 0x9ba485c23b1215 0x12045c64c139826)) (q (w 0x185c3e14c1788de 0x87410b826e9833 0xd8411b8b6c9837 0x14b42934c1d86be) (w 0x308611c8a94983f 0x24aa611c091102d 0x4543e64c2586da 0x15b42b3410f821e)))) (q (q (q (w 0x1c862b687208acf 0x2d422b2c56d0ac9 0x82400f4b518c3e 0x43e08b810e803f) (w 0x1cd208bc60315c1 0x17843924209802a 0x1cd623589ba8e4b 0x94a570c1dd1795)) (q (w 0x76c5d9425383ba 0x16662b885989767 0x1f1a56ec4f115b9 0xf0c3f847c79466) (w 0x2dc00380b88fe3 0x4b40048130816f 0x4b60f082088173 0x2dca098c1dd16c9))) (q (q (w 0x6ac05c4209801e 0x17cc4ed40b98332 0x17ac57a4b658b1a 0x2dce41b8ba895eb) (w 0x2ea6003800902c9 0xe6a5e5c42116dd 0x1c342be4c278682 0x30ae18f839a9853)) (q (w 0xf2c2be4c2d9756 0x30a62c98c28985f 0x30c62b785710ba9 0x30ce0eb861f03fd) (w 0xdc183861b0591 0x121c2ae42c98012 0x30d61dd83bf0976 0x16dc2da806f047d))))))))) (q (q (q (q (q (q (q (q (w 0xe561ca864a986f 0x1c7a61cc01516e9 0x22a40058011002a 0x1c21286549877) (w 0x30fe29085b4987b 0x11bc0da4c418b7e 0x10f403a4c4388e6 0xddc1ba8baa887b)) (q (w 0x175c22685b4988b 0x312629b87d6988f 0x28a2625c5bf0fad 0x28c445f4a29853a) (w 0x8bc5d74c4d8b96 0x4400a81ca989f 0x4b2628c56d0016 0x540e24c538572))) (q (q (w 0x2b44f6845498ab 0x315e603881893db 0x2ef60b08bbd06bd 0x197262cc239175d) (w 0x14a209fc141027e 0xa4c1364c5b82aa 0x317e04d827098bb 0x318614a829b18a5)) (q (w 0x2eca631c0e106c9 0x23fe1bb823511fe 0x9c2632c3cb09ad 0x10ac3694c6783ee) (w 0x31ae4f188f898d3 0x2d5a636c48f183d 0x58449b4c6f8512 0x31ce1e587b698e3)))) (q (q (q (w 0xfaa069c3cb01a5 0x31ba1f5ca75074e 0x156431d4c758472 0xacc17d4c778c8a) (w 0x31ee06080b298f3 0x31f65e18bc518a1 0x1db263fc37b06bd 0x2c3c08011002a)) (q (w 0x8bc5ac4c818f02 0x5400581c69907 0x4400587da990b 0x9a2643c879002a) (w 0x7a440b4c8983e2 0x71c4f44c8b90f6 0x78400a80110016 0x1ef42b9860918a2))) (q (q (w 0x2afe1cd8297157e 0xde4646c63d16e5 0xe5c6184c8f9746 0xe043078c8e9923) (w 0x52647cabf0706 0xe041c18c8f1922 0x1c6c2cb4abf957e 0x2afc14e87aa8e37)) (q (w 0x2afe23c83c48f57 0x18d42df83950ba9 0x192a1cac7ab0c6e 0x20c43f463586f2) (w 0x1eae31e88248c6f 0x323e08580fb0ef9 0x323c3b880fd1031 0x6600880189923))))) (q (q (q (q (w 0x1c0a4b9c97304b9 0x227400880150016 0x227600a8ba28e07 0x2e8e12e892f0889) (w 0x324e41381e9115d 0x203a64ac4730bb1 0x186430d88310216 0x237646e87a8992f)) (q (w 0xf2c64cc0910891 0x327608582fc9937 0x15ea64fc1430f51 0x8d45e645dd8bba) (w 0x32861e5873c979b 0xe3a651c22504b5 0xac417f4ca5861e 0x71a654c0d1194f))) (q (q (w 0x21da655c1130236 0x24448b4cad8122 0x32c60488182995f 0x263a659c63d1131) (w 0x1c9a65ac27d00fe 0x290442846af8d5e 0xa9610c82a48e4f 0x175a62ec09f18b9)) (q (w 0x218a65bc5bf0542 0x9ba431c8191922 0x1fc3dc4cb983e2 0x32f621385bc9977) (w 0x197a557c4f9155d 0x21d265fc313061a 0x5544fe4cc18842 0x330e11d826c93fb)))) (q (q (q (w 0x264a662c63d1119 0x29c1364993812a 0x33262108b44998f 0x332e3ad81990f71) (w 0x108455d4ccd8106 0x24860548920999f 0x12942fc85b30a55 0x2af62108abc99a3)) (q (w 0x1f7a669c13d16dd 0x16e266ac28d050e 0x335e2e0841d883a 0x33662e0841f0b71) (w 0x275266dc1e305fd 0xefc562446388c6 0x3376307895c958b 0x1f7a083c1070ca5))) (q (q (w 0xe3a66fc3870712 0x2f62670c84719ba 0xa344454ce38b36 0x18144004cdf99be) (w 0x222c143828d0fbe 0x17ec4de480199be 0x1754447895d19cb 0x222c2df8acd0c92)) (q (w 0x5d467086c511aa 0x16fc3274acd86ce 0x2004566853f19c3 0x181453c48019116) (w 0xff2566c1b90fbe 0xa4c0dc8ce78a6e 0x33a6127838b1116 0xa4c143828d1599)))))) (q (q (q (q (q (w 0x2b364008ce91116 0xe2c2eb80c11429 0x257a674c6050c86 0x33b63238ceb95da) (w 0x6e46748cef93e6 0x175a674c85d110e 0x27cc301864314ce 0x33ce443885d19e3)) (q (w 0x33cc323855b0bad 0x2004566888b19d2 0x33842df8cea9003 0x33a6445885d110e) (w 0x175a5a9c03916a5 0x20046744cf38b7e 0x26fc4474801959a 0x337c32685fb0c02))) (q (q (w 0x1a241a38a64959b 0x1b0c6524a6582fe 0x222a66fc7a90d0a 0x11a42ae4ce199c2) (w 0x33d6662883099d3 0x200641888011989 0x3312505c2df1415 0x6344004cf78c1e)) (q (w 0x644566888299f3 0xc3c1c786c511aa 0x27cc4454acd8efa 0x53c29385e919f7) (w 0x206441882b3111a 0x2b344004cfd9002 0x3314423881919f2 0x24841374acd9062)))) (q (q (q (w 0xbe40f185ff15c6 0x24fc5668cc51032 0x1df4187838f0d86 0x20644188cfd19f2) (w 0x27ca2ffc801108e 0xd9c67049218bf6 0xff41c545ff8bfe 0x222c3078ae1159b)) (q (w 0x20c466285ff0c2e 0x2b8e307888e8bff 0x19322ffc5ff19c1 0x161c2d44cf98c02) (w 0x174c43a8b490e32 0x220c612845708c2 0xc444e44b49910e 0x1c04466838f0c7a))) (q (q (w 0x115c2a288830aa6 0x217444385d715da 0x18f44e24cfd8a5a 0x340629f85fe99ff) (w 0x20c442385bf1691 0x33fc40085ff0a5a 0x34043cd82930eb6 0x14dc44582731062)) (q (w 0x16fc67e48018bfe 0xdb42ff88191116 0x211c4188d010f36 0x10dc22845ff9002) (w 0xa4444544379172 0xb9c32648018bfe 0x33f610f8bd89693 0x2d243ef8d019116))))) (q (q (q (q (w 0x684681c39b0682 0xe6a0d0c5ff070a 0x27825a4c3811692 0x306c218844d0182) (w 0x2cd454685d70a4a 0xe0c3ef89f30c86 0x17fc4008b491116 0x2a362e387de889b)) (q (w 0xccc3be8c0d11b9 0x193432785fb151a 0x50c5a4888f1032 0xc2441881a10f36) (w 0x200422685ff0736 0x237631e89b08343 0xe6c0ca8d01067d 0x6843dc8b49089a))) (q (q (w 0x222a0d0c8010bfe 0x221c431888d19e2 0x1e6c418814310ba 0x6bc3be8315070a) (w 0x223c2ff81a11002 0x340a226c7b91032 0x17fc400844d035e 0x17fc0d0819d0342)) (q (w 0x21744438cea8343 0x68440086471116 0x1a3c64f8b76889b 0x1df460685510e02) (w 0x218e441852d1032 0x221c2e58aed0e59 0xccc3ef888b10ba 0x11341cd8863065a)))) (q (q (q (w 0x68440085ff1062 0x164c5ec888a865b 0x154437d88d50c62 0x1ee40ca89c1181a) (w 0x17fc40c8883065a 0x6842968801111e 0x20c467f81a10a6e 0xcb61c187de8343)) (q (w 0x2b2c0ae89e316dd 0x15842bf43338842 0x1b3433b810d0056 0x2dec15682b11652) (w 0x11360f482f905fa 0x15ec2bf83f30b2d 0x165e46a89bc87e7 0x15ea2ffc2a11929))) (q (q (w 0x1c2c32c8561041a 0x214045865d0ca6 0x19de0f4825b04c2 0x15ea083c101020d) (w 0x7944dc48018ac2 0x218e113822b03ce 0x96a4dec07704bd 0xac41a6867704ea)) (q (w 0x24fc3868909055a 0xe3c31e86c311c2 0x14b44f5467783d2 0x222c59289bf0b7e) (w 0x1c3446a825b089a 0x1b0c36288e1127e 0x220c42d867703d2 0x2422226c8850fba))))))) (q (q (q (q (q (q (w 0x113449f8677869a 0x223c4ae838f0d86 0x33dc40c81e9108e 0x113641881a10ffe) (w 0x113622688dd1061 0x338246ec60708c9 0x1e6c1b389eb8a7e 0x211c418844d06da)) (q (w 0x2a360ca87b8889b 0x3dc0bd818b0f71 0xcb2594c077027a 0x45c55f432d8702) (w 0x1d6c2df85d715da 0x217444382771116 0x1ec6654abf84e6 0x16fc4ca407b810a))) (q (q (w 0x1ec4dc82051116 0x96c0118273157e 0x221c442885b04c2 0x2d260f485750fba) (w 0x164c445829d17b1 0x1584015874a96ef 0x1cca3a5c57b0afa 0x222c19687df0b7e)) (q (w 0x1c8c2b54b7796ee 0x18c42b084f70dfe 0x2f6237fc57b0c56 0x164c5bb888b052e) (w 0x235452486fe8e47 0x7a45a482fc96ef 0x1c4439586fe9693 0x1a8c5a486b7127e)))) (q (q (q (w 0x7a4446888f16ee 0x27043dc4b49855a 0x2afc4dc808b1383 0x216c130825b00f6) (w 0x223c18987dd110a 0x21d419987b896ef 0x221c01383cf030a 0x6144e0433390ba)) (q (w 0x1c24199865b00f6 0x15ec2be855f0ac2 0x1a8c3538a490cca 0x7a43ee885b16ee) (w 0x2d2417a834f0562 0x18f44468723069a 0x6843ff8883089a 0x333217ac8191062))) (q (q (w 0x98401383d1028a 0x9e3ee885b06a6 0x1d2c080c1011519 0x20640f487dd10b6) (w 0x196a1e7c1a10ffe 0xd441e7833301b2 0x1ba424b80270456 0xb6c384870b0db2)) (q (w 0x158427c8c0d09ee 0x18ac31886ff0abe 0x1af4395857b0afa 0x24fc33187110cca) (w 0xbe435b86b90d66 0x7a444187dd10b6 0x1c8c0d087ff1032 0x223c418863d111a))))) (q (q (q (q (w 0xd4a013c2f5089a 0x1aec33382ff1652 0x1c2c2b0857b0e2a 0x98412d8abf197e) (w 0x7a444687dd110a 0x51c33c810c81b3 0xac2b0874b0e12 0xbfc2bd857d1952)) (q (w 0x1af43308a4906a6 0x216c06c86a10d46 0xae18a81e90fba 0x1aec17f81071381) (w 0x1c2c2b0857b0e2a 0x8ac1138cbf0cb2 0x9c18683130056 0x216c0f4872305ea))) (q (q (w 0x1ffc40c87dd110a 0x2234447844d0342 0x18f44d888310c7a 0x21432d40279062) (w 0x33dc013402b8116 0x1c8c40040279062 0x27ac3cd40d98bb6 0x1bfa086c36706de)) (q (w 0x24fc388872b1636 0x196a0a3c2f90d6e 0xbfc03d81010046 0x1c5435486bb04c2) (w 0x1df40e6870b01b2 0xc541868313197e 0x7a4391810d028e 0x20643ee888510b6)))) (q (q (q (w 0x6843ff89b1111a 0xd241a3844d1106 0x2b8c418863d004e 0x8e418863d111a) (w 0x222c3ad848119e5 0x1ee2013c27304fa 0x2634533407b9922 0x1f7a06cc5bf19e6)) (q (w 0xa5c14e832d0e66 0x217444385bf01b2 0x40623785d881b3 0x238449f867704b5) (w 0xe4c44486c303d2 0x18f444688190c2e 0x8c4188847004e 0x257444781a10ffe))) (q (q (w 0x9e418863d138a 0x222a086c90104b9 0x9c31e888d01b2 0x2dba011c8310046) (w 0x9e2de89e300d6 0x36612482510b71 0x192a0a3c4791309 0x272a0d0c2e705ca)) (q (w 0xbc441882278c7a 0x1cbc4b4422b8046 0xbd623f8a2c85b7 0x149a196c5a10789) (w 0x1a406c433382de 0xd4e188838e81b3 0xada1b7c3110f21 0x23a440843cf8d5a)))))) (q (q (q (q (q (w 0x113613e89e687a3 0x327224bc0771235 0x1a040a444f792a6 0x240413041498cae) (w 0x31a2bec18309f3 0x1fc48b465788ae 0x19de45d81808ccf 0x135a002c0050ce9)) (q (w 0x47233cc39f0746 0x9bc08e46818472 0x70406a83ce8d43 0x1ab608688e8879f) (w 0xe4a359c9370239 0x2a9456146bd8502 0x29c50b46d98216 0x1c8e1e589d88dff))) (q (q (w 0x5223a5c0530275 0x317a3bec087011a 0x78c47c47dd8472 0x13b422e8a8e9003) (w 0x2b413844ed8792 0x254e3308cda9203 0xd9413482ab19b5 0x254e4a98688930b)) (q (w 0x29fa4e0cbd30ec5 0x1ac417d49e789de 0xc3c07f8a068d63 0x29fe61187ac93d7) (w 0x91e4e782470ee1 0x273e4e78a450ee9 0x133464880ff0ed5 0x2a3611a8b98948b)))) (q (q (q (w 0x321255fc0fd1961 0x1072571c1e10022 0xce409d441d8b8a 0x4b2029c0531637) (w 0x1d8a594c299053e 0x14b44714b498b7e 0x229444e4b6f8bf6 0x9f404189cc913b)) (q (w 0x2dee21385b896ef 0x1b525ccc29f19c5 0xe3a36ac5310a5e 0x1ad4484437186e2) (w 0x30045c746b584c2 0xc4457c4bd383d2 0x250c64e4af989de 0x31fa611c3931803))) (q (q (w 0x6262fc01118a6 0x4b200cc00b002a 0x18f443f4c8585c6 0x26de4db82fe992b) (w 0x34e36f86ed01a5 0x18c2617c1e9185d 0x15fa64fc31109de 0xdbc3d34ca98796)) (q (w 0x205c188888086df 0xe241c38b729997 0x2c00a87068713 0xea45654ccd8022) (w 0xbfa66dc3ad0026 0x1b3a670c35d0556 0x33cc4284ceb8922 0x33de31e882899e3))))) (q (q (q (q (w 0x313267fc24915c5 0x6543e14d018706 0x34160a181809a07 0x341e1c1838118a1) (w 0x34260eb81db054d 0x342e41780910f5d 0x12e36a866b0095 0x1552686c571186d)) (q (w 0x109c0e7497392e6 0xa745fc4d0f8752 0x344e14b839a9a23 0x6d268ac5bf1581) (w 0x333268bc39b0542 0x18f44584ccd9142 0x22aa68dc83b1a33 0x2444c58d1d8796))) (q (q (w 0x1dec27d88809a3f 0x348e5fd87ae9a43 0x2c52692c4fb107d 0x1d7c00c4d2795c6) (w 0x1d7e69287728033 0x34963b9863d0f0d 0x340268fc4f11a3d 0x16fc61b4d0183b6)) (q (w 0x187c68089db1a53 0x34b612b8d2b9a36 0x2e42697c61b0c2a 0xc7c68b4b918122) (w 0xd741af8ae302aa 0x25bc1ca8d0118a6 0x347c43e4d1786f2 0x34bc30d8d170c3e)))) (q (q (q (w 0x23ba68fc54d026a 0x30ac15380bf018a 0x1c845d985bd15c6 0xde44b784210c2a) (w 0x95c68b8d1f1a63 0x34bc30d81350a9a 0xd7c3f88aa69a3f 0x2a9e0aa853f1672)) (q (w 0x186c5fc829b036a 0x347c1918d2f06f2 0x347e09a854d099a 0x1d92559c68f1565) (w 0x2f5a699c87f08c2 0x16f25ebc6f908c2 0xe0c6894d35847a 0x7840058c549a27))) (q (q (w 0xc8c6884c558022 0x34046948d119a2e 0x153412b861b0e42 0x2c1a68bc395026a) (w 0xe0c2e38a310706 0x2c1e646889c8707 0x222a646c63d1169 0x345e68b8d1f0c42)) (q (w 0x345c3d7861b17f5 0x186c68887c097f7 0x345c2a6813517f6 0x344612882a697f7) (w 0x16f2646cc8d107d 0x243412e4d17838e 0x2b8c62083fc921b 0xcac6298b1506be)))))))) (q (q (q (q (q (q (q (w 0x2ed2620c37912de 0x31046848d110c2a 0x95c30d861f13b6 0x347e697837917f2) (w 0x4f42108b8d0301 0x222a69bcb030b7a 0x1be469cc55509de 0x34dc21086851382)) (q (w 0x1bf469c4d378b7a 0x27045c6825d0d4e 0x1a9c22b8a6e9a73 0x13bc383825d1576) (w 0x1d8c4458bbd00fe 0x8942d8823d1a72 0x18545da88b31a6e 0x186c30f89db0c42))) (q (q (w 0x9cc68f81d7053a 0x29be697837917f2 0x24340488d310ef5 0x2c541af8225027a) (w 0xa8414d8c610c36 0x2fe41398a6f0356 0xde44b78bfb04ae 0x23fc6404a6f9a5e)) (q (w 0xc7c19283270646 0x23fe6978bfb14de 0x187c14e89db1881 0x186c3e08a6f97f2) (w 0x34bc47f876b064a 0x13c444548ff97f6 0x114c4e04bfb8f0a 0x20c4404c4188ae)))) (q (q (q (w 0x18dc3b24c618ece 0x3206052818a8c6f 0x291212ac2550879 0xdfc1c4443d85e2) (w 0x29161ca8d008713 0x27521c1c1db0705 0xf043b749d5876a 0xb2601c82c88edf)) (q (w 0x118a464c0e31191 0x30c44ca4463876a 0x31360ed8c4c932b 0x218a25cc4b91869) (w 0x7044dc48638382 0x2a9e1bf8aa69373 0x1dba61ac52106c1 0x1184222476f876a))) (q (q (w 0x347e0348ad89a03 0x16dc1ae85710259 0xeec245499b9336 0x94c571835c8917) (w 0x71a697cc310602 0x25ca698c125023e 0x1dc38380ab1382 0x8f414e83050316)) (q (w 0x89412482c118a6 0xde44b78b0306be 0x65460682730332 0x23fc0af854d11fe) (w 0x2b8a182c61517f2 0x2ed44038973849a 0xc14191831f064e 0xc161bc896f11fe))))) (q (q (q (q (w 0x34b2193c12d1a4d 0x343c2de4305860a 0xe046848c2a91ff 0x186c30a83049a4f) (w 0x3c68f43058c42 0x34de31e88329a5b 0x2a1a69cc19d112d 0xde42df8bb50572)) (q (w 0x67444c8d391a6e 0x29d269cc61b060a 0x31cc3df4d3b878e 0x34f627a874498e7) (w 0xe646974d3f8ece 0xde45378323063e 0x1eba697c7c1063f 0x1f0c6978d418c7a))) (q (q (w 0x6d2697c61b1a72 0x29bc44b4d43954e 0x34e41828d43064a 0x29d406089de864b) (w 0x29be1e383cb10ee 0x1a3c2108cd31501 0x1dc04886f510ee 0x3f4537898b09aa)) (q (w 0xc940d58c0d0efe 0x224c697861f112a 0x34dc182888310c2 0x303a192c3051132) (w 0x2814306855d1622 0x349c502c53714f2 0x6c412b8379063e 0x18f43a8431f864a)))) (q (q (q (w 0x20ea537c765064b 0x18f43b94a818c7a 0x95c18f8d2a99a7 0xd7218fc6150c36) (w 0x30cc18343018602 0xdd461d4c3385be 0xdd444e4d2786ee 0x19e442d4d2b86ee)) (q (w 0x34e60f789789a5f 0x266a6a2c2c10391 0x13bc419499b8472 0x2d1438248319062) (w 0x352603f890c9a8f 0xc7e310831f0239 0xe0c4cd82891a71 0x266e18f89db06f2))) (q (q (w 0x28a41488ae11859 0x266e30d899a9453 0x193a616ccb31065 0xe046154cb38a8a) (w 0x325664a882e9857 0x352e30d899b1a35 0x22cc44584ef112d 0x353e31e883e9a9b)) (q (w 0x32342778cc51061 0x14dc6644cc5985a 0x20c6418883e9aa3 0x10c4242819d0165) (w 0x311c2da8aed0182 0x304c16485bf19e6 0x276c19181ef132e 0x30ac30d8bab1452)))))) (q (q (q (q (q (w 0xc7c1488ae11862 0x1492164c99b1a96 0x187c164431f8a6e 0x25604a8cc28593) (w 0xc8e3ea831b0ed9 0x317a0ffc21503fd 0x2b62218c36106fa 0x2c2c2dc4997884e)) (q (w 0x28a64fc8b449337 0x317a3a5c3290e95 0x2df2119c4310466 0xd941af8431844a) (w 0x188400789969617 0xb040e34bab8c36 0x1922609c36106be 0x17ec615c5290b62))) (q (q (w 0xc6c59289410a5a 0x1dc52086a49283 0xe42352c18b0326 0x195c55148c19182) (w 0x108443e80bb0796 0x23045208a29082a 0x7fc3528a7300ea 0xc1c39081e31562)) (q (w 0x25043c283290222 0xdfc1be822515c6 0x31fc4458d4d06ce 0xb043108c1306ca) (w 0x15345d58707002e 0x22841648851023a 0x58438340bb9156 0x2ec194c16303ff)))) (q (q (q (w 0x123c2968ac88177 0x203232bc52b0a52 0x18f44294097812e 0x18f430d88528d4b) (w 0x108456549419052 0x18f430d88b09453 0x2ee05d8ab19076 0x8ca564c1930f09)) (q (w 0x31ac2db81ef0ae2 0xd9416189db046e 0x8ec65e4233846e 0x2eae16083648587) (w 0x18f44174c5f8472 0x32f629f852698d7 0x1c1a119c2331561 0x2ec1198ab118be))) (q (q (w 0x2ec1948ab08177 0x8ce05189068177 0x22ca194c53f0f4d 0x56c38f40bb8176) (w 0x58c38f4cc382ae 0x30ce4d98c329a97 0xd942de83a90391 0x1af26a9cc5f0472)) (q (w 0x1cec1e246bd8632 0x27a41258c4c8e77 0x7bc1344d559a52 0x92c6944d57851a) (w 0x3c56c4d5993d2 0x2c846094d5b80de 0x317c4cb8d529643 0x304c6ad8360932f))))) (q (q (q (q (w 0x2fc6794d5b9466 0x25d405a8d5d8182 0x16d411e8d310842 0x33b26afc5bf13d2) (w 0x14b446f82731862 0xff459a4d6186ce 0x101409d4d6393e6 0x2efc4224d658802)) (q (w 0x21145cf8bdf1acf 0x14b42a88d610df2 0x33b41398b0a97bf 0x305444388750122) (w 0x2bac5ef84ef1776 0x357c53084211ab6 0x14ac20a89e90c42 0x276c51982c90a4e))) (q (q (w 0x2ea575c11d0176 0x24625ddcaeb1ac6 0x2ec5758bbb0a3a 0x276c05d8d5513b6) (w 0x2eee6b1852695d7 0xc6c07681111a49 0x28c446a862d05da 0x192c37d85fb15ea)) (q (w 0x14ec28e8d610aa2 0x71c4a08bbb0a5a 0x265c16185b5198a 0x2bac31085bf13d2) (w 0x2ec2a682c913b6 0x29c420940ed9466 0x119422741118b42 0x3b630d80ec932f)))) (q (q (q (w 0x71a518c93d1a2d 0x27a44ee85b50752 0x276c07681610b7e 0x5441c54a718176) (w 0x14840e383fd0c9e 0x27742da81310752 0x29c42df89e91aaa 0x3b405d82c913b6)) (q (w 0x3b60b7864c8177 0x25a05dc61b0175 0x1254675409788e6 0x125620a873c8263) (w 0x1f1e21087c714e9 0x29e2538c2e5060d 0x3432575cb1102de 0x32025ddc56d03ba))) (q (q (w 0x8dc1b24bdf82ba 0x3c0b18ad8982b 0xe9c1d4844e95b3 0x2c660ac8b189903) (w 0x10d61df84350aad 0x15be2b785710ba5 0x2a762118a9d0a51 0x2832406c0a51019)) (q (w 0x1aa41304ceb8946 0x3436213852499db 0x356e52b84d9149d 0x106e1d4841b14ad) (w 0x295a56cc42315b1 0x298c2d483a70b82 0x28e4280841b126a 0x1ee21e807a8b83))))))) (q (q (q (q (q (q (w 0x242221ec29715c5 0x12845274a6383d2 0x13f44a58b0514ae 0x208c53188aa949f) (w 0x31fc1be8ae294c7 0x35544f485a106be 0x2bf21dec3bd1226 0x298c40445a182ba)) (q (w 0x4e407780469013 0x56c3834047826e 0x8dc5a040ef82ae 0x2bf6307880294c7) (w 0x357e450886b0789 0x49c6b0c0ab0315 0x24e649c8aca9ac7 0x16d2565c3e513bd))) (q (q (w 0x16da6b4c56d0ae2 0x20426b5c64f06b2 0xa4c3a949cf939e 0x2f5e5eb85529adb) (w 0x2bba6b7c4610106 0x30c2498c4611262 0xa4c1374d7184e6 0x35d64a4817e9ae7)) (q (w 0x19626bbc5bf15d9 0x75c1c54d79862e 0x35f612383929af7 0x35fe3b081e90e9d) (w 0xd7c15e822f0259 0xa7c5b94d8186c2 0x3ec6584d838532 0x9cc1b38bae9b0b)))) (q (q (q (w 0xaac34f4d87871e 0x328a34fc2610d6a 0x7a44114ca384e6 0x3ec4a24d899156) (w 0x25264a48cb0928b 0x361c1c94d8b81f6 0x3ec18a89489b0f 0x10f614e843c9b1b)) (q (w 0x363e4b785bf0e59 0x9aa6c8c59f0ba5 0xbf4139807703c6 0x1a3c35d83930306) (w 0xdc138426b919a 0x364e16083030392 0x1f0a633c03718cd 0x1bcc26a4d9591d2))) (q (q (w 0x324403d87ac9b2f 0x36660f489b680f7 0x104a6cdc94d09ad 0x1bd26cec03b005e) (w 0x24ec5194805900a 0x368601c82009b3f 0x2d4e1348b5304d9 0x60a65dccbb0eb5)) (q (w 0x19dc2174da38102 0x2442234da58286 0x43608681829b4f 0x32c3674da980fe) (w 0x81c5b844b5896a 0x97406880610052 0x1aa40c1818104be 0x2d6a014c2d50d1e))))) (q (q (q (q (w 0x2adc4d040618b96 0xe4c014839081a3 0x32c0bf4029919a 0x22b2065c0f9026e) (w 0x218c12f40f98c22 0x1b3e0ad8b2285ab 0x130c431c9f31161 0x2c8e11c8a16956f)) (q (w 0x1dc0c54b5b823a 0x107c52888b096e3 0x29726d5c86f114a 0x1a1446a86c313e2) (w 0x155a4f8c31b0d12 0x2adc6d5852509b2 0x17542c1899494bb 0x92c0ea824f0b6e))) (q (q (w 0xff4303864f0716 0x257c45889f30b7e 0xe3443788a5078a 0x227430586488b07) (w 0x9bc138828b0b62 0x20404887651016 0x1c1439e803b0082 0x145c0a781510f86)) (q (w 0x2d7c09e8525078e 0x257c4798d0d10fe 0x21bc45283c50936 0x34cc27d8aa2956f) (w 0x65444c87870332 0x105455b8ba9033a 0x36ae21f83c70a4a 0x1f0c04084950a49)))) (q (q (q (w 0x125609e876512ea 0x31c0d88c4b0905 0x10fc03a84950536 0x200c4b9824d000e) (w 0xde4326860b0c42 0x1f5c43788a5078a 0xf1c4e48dab02aa 0xec01a803f099a)) (q (w 0x1cf224ac43f07d2 0x202c3e184150122 0x4f447c815f0a4a 0x105455b85829b57) (w 0x12544298dab0a4a 0xfa4020803b078e 0x1abc15b43e9887e 0x66c3e144958ad6))) (q (q (w 0x25aa2c1cabf0ad7 0x13ec2a8463f8c7e 0x101c2008a748d5f 0x214c13984968803) (w 0x125e0fb88f8880f 0x2ade48080a70391 0x9c2631c2c118c5 0xc0c629826901b2)) (q (w 0x2ec42a40d9846e 0x2f4450b80109b57 0x11845eb4dad846e 0x49c09087d497af) (w 0x36c66cd81849b5f 0x32ce2df8d771965 0x11e623f847912d1 0x11d43b7859b0e75)))))) (q (q (q (q (q (w 0x1ca223ac3b9077e 0x35b43fb473b865a 0x1fde28887c48edf 0x2b0a6b6cb7f094d) (w 0x105409e8443130e 0x30e26d9c5250a4e 0x2cf2008c0110016 0x2b8a59ec0110462)) (q (w 0x200a61cc3390662 0x24bc1304db59786 0x91e12389ce9b6f 0x273e222898715dd) (w 0x2d7c20a813d0dc5 0x28242244aef8a4a 0x1a2c377892d09ae 0x36e6474810b0d12))) (q (q (w 0x112216dc5bf05b5 0x172c2824dbb882a 0x157422b84448a0b 0x300c2a94dbd925a) (w 0x276c4f44c038dfa 0x37064af864c9b7f 0x2c661e2895f1631 0x132a39ac73512d1)) (q (w 0x132e17481d3093e 0x184c4ea85bf0e69 0x1cd6640856f0c22 0x23764f9857311b9) (w 0x14b41b382731255 0x252c449896f1862 0x2fd431d492b909a 0x7844af49d58b3e)))) (q (q (q (w 0x20b431e886e97eb 0x24ac235895f1903 0xdec307845708de 0x11bc495846b17ea) (w 0x191c32289d508ae 0x92c3078dbe93ab 0x23d439649d593aa 0x11ac4ea8bf58b7e)) (q (w 0x24ae22b846f1256 0x24ac2df88f511b9 0x313a39ac6110e6a 0x216416d48dd850e) (w 0xd9c601492b90f2 0x322c12d88c10d4e 0x20bc43b82390ffa 0x18f4394827308ae))) (q (q (w 0xeec2ce8d771376 0x27a4495887f044a 0x211443c88590c1e 0x1cd430a85670b7e) (w 0x8e46c347298c22 0x1ff666588448e6b 0x216627a80fd09a5 0x368a495c1b10ea1)) (q (w 0x6bc3a3876901fa 0x11cc2eb47698362 0x17442c282689377 0x300e2a9888293ab) (w 0x2d5c2c286cb0fbd 0x161611c8cd504d2 0x1762365c8d10301 0xa0c5d748d18b36))))) (q (q (q (q (w 0x9a21bbc22f06ee 0xb1a5d7c26d1b42 0x107c4be4c4f81d6 0x159c2db497d8b8a) (w 0x361e0fd89009997 0x36861bd8a950c95 0x2ed26dfc23913d1 0x8343364dc38342)) (q (w 0x19b6287863a841b 0x37164458dbf0045 0x161411c85bf1b41 0x222c0118dc513b6) (w 0x1b441ea8cc08b0b 0x18ac1fd85950e2e 0x220a1eac4150c5a 0x27cc29685530ab6))) (q (q (w 0x223c4ae83d50bf6 0x184436f88d50dfa 0xe4436186c50d92 0x244c139884708ae) (w 0x166c6718ac106ce 0x2f1c3ef8803040a 0x16e44ed85751b42 0xf5644585bf0046)) (q (w 0x1cb40a382a31aed 0x9cc2c988da8b2b 0x165438bc5d70ba6 0x1f7c304888f12ba) (w 0x17ec423888710ba 0x16fc325864f098a 0x18445da45959116 0x1cb64ed81d70b7e)))) (q (q (q (w 0x14b446dcb1113e5 0x11bc23288830aa6 0x2ddc36488750dfa 0x115c39683670722) (w 0x166c14f89130eb6 0x211c4ed888710ba 0xdec2ca472d84e6 0x338a2cac0230fbe)) (q (w 0x16143ff85950e5a 0x8d411289db1116 0x1ee21eac02307aa 0x220c43a8a8b1262) (w 0x221c42e855b08ca 0x16042e9455b8a5a 0x1d6c09e851f0ab6 0x2fe417182a118fe))) (q (q (w 0x18d46e18bb5098a 0xf541ca83790fae 0x276c44580230b7e 0x156e2cb86c487ab) (w 0x51c23f84bd16bd 0xd9c1ac8b770eb6 0x27cc625864f108e 0x1ffc443885d0046)) (q (w 0x165e112888b0b7e 0x51c4418d6f0eb5 0x165c296853b0a6e 0x16d420a842110ea) (w 0x221c42e89e90b7e 0xf542c287ff1116 0x148417183bc8b2f 0x28445ff863512be)))))))))) (q (q (q (q (q (w 0x16d410e87df0b2a 0x16fc6798913046a 0x222c443885d13d2 0x165c01183d50b0a) (w 0x10ec2e6866c877b 0xf56587860917fe 0x16166798ca313d1 0xe6a2cbc5bf0341)) (q (w 0xa74011837919fa 0x26522e9c7df1116 0x7542e582970c2e 0x19b64458395077a) (w 0x174c30285bf0c69 0x8c1de888b0cda 0x181466a8c588ba7 0x8c1de87bd10ba))) (q (q (w 0x2ba4601466d9116 0x191c2eb8aed08ae 0x1b2437e8cfb0a5a 0x2174307895d071e) (w 0x174c42383bd110e 0x8c1bd8cd506ce 0x156c1c7472d9116 0x190c447895d0baa)) (q (w 0x335439685fb0c02 0x8c336836706f6 0x174c42383bd1116 0x19ae33586d48ab7) (w 0x9f42a989bf0095 0x1d6c4418083155e 0x235433786fd10ea 0x11940a38a670dbe)))) (q (q (q (w 0x1b1436386c908ae 0xe3c3cd87170d86 0x22141b3837f0c86 0x17ec443885b10ba) (w 0x220c494844c8097 0x115c0a38a670eb6 0x217432787170a5a 0x12c2df844d910e)) (q (w 0x1804301888f12ba 0xef444588190bf6 0x1ffc2e988470046 0x1e3a025c2050ab6) (w 0x23f2102cae908f6 0x220c2a9861708ae 0x21742968647040a 0x1bf44f98625110e))) (q (q (w 0x1ef41b3838f0d92 0x174c423888b077a 0x33741de85db1392 0x174c1de87df0096) (w 0x12c0eb85948097 0x1132025c55b0ba6 0x180c3ff888f12ba 0x22fc46e8be70bf6)) (q (w 0x2174025837d0b96 0x8c1de888b1032 0x277a011c5d3108e 0x2044e7404b8082) (w 0x1b0c3958a92840b 0xb5c01e8b6c877b 0x185c3d5444d91f2 0x1bc50f812e8ab7))))) (q (q (q (q (w 0x48410487cc80df 0x26d2097c619024e 0x165611b82090c2e 0x277a2e9c8150899) (w 0x2bc4bf8603807e 0x127423489608cdb 0x134431e88250c1e 0x1b0c4ff86ed091e)) (q (w 0x205440f8811085e 0x17d417747178046 0x14946b680f30bd2 0x2e941cc8437133e) (w 0xa441cb819d032a 0xf1c1f180c50e2e 0x277c47788b90f22 0x9cc4078421029e))) (q (q (w 0x2440f826f11f2 0x2bc02580af0cda 0x2d042c782708097 0x12c05789df015e) (w 0x8ec0ac87cc8b1f 0x207c5e5804b0b1e 0x2e22025c0af102a 0x91c39b45878b0e)) (q (w 0x14dc476458f832e 0x65c03789b48cdb 0x19b43e6815d0316 0x25ea037c80f0ab6) (w 0x1f340378b4d0b2a 0x1c2e9406f8cda 0x149c2d88a248ba7 0x18f429b88250a52)))) (q (q (q (w 0xf413885d3101e 0x193a037c06f0316 0x16fc1fe85d38716 0x19b629b8a131046) (w 0x19b238bc28d1971 0x1814311466d833a 0x1bc0af866c8e5b 0x1342336c18700df)) (q (w 0x1b7c37684491346 0x183c2c78c570d86 0x20841e5863d104a 0x8c0ce8811032e) (w 0x156e03b88170ab6 0x89e2ad84cd044d 0xb5a2adc5370a4d 0x203c2ad858f81d6))) (q (q (w 0x2a43e6866d044e 0x12c3c8806f0146 0x12ec6b6406f8322 0x1dc0af852b0a52) (w 0x110c5c7880f082a 0x13342ed86df0c7a 0x163c49242278796 0x82408789750152)) (q (w 0x176c12b815f13a6 0x18f4407410f8ee2 0x154c296810f0b1f 0x1d3c23082270df2) (w 0x27dc41087710326 0x206c025881716a2 0x10f80de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10219793473103403761670),(5,1026919682631073927),(8,68915929865478614002499726),(10,1026919682631073939),(12,810742502202146832),(15,1188999232510689289),(17,14362787926),(19,8412733224940352323723),(20,8782530966338704686193726175043598),(21,122406174417886809864421391),(35,25577393810344079191474197003519500690074068238353),(37,932345190169174070),(41,75263602025642968384438417),(47,6774522901905032740218755923238930),(48,132505111339181),(49,126033247002113479417102347),(55,1013409983461842998),(57,16616688715103144019930474951534026758),(61,963870386419859479),(74,96768768483467),(75,132505043869835),(91,927837191354318991),(92,963876435344416913),(93,9150620989088540336225),(101,86448526675474818955157523),(104,29319698112935438443733009),(105,68623707732133345900019043124610875426),(108,564557181948514960797456326795),(118,134155183825051),(119,1080966725577695366),(124,136905438937190),(128,1085495068646301872),(131,117570471175457090184601610),(134,1771099123350428106766),(135,55012581869026994436104246),(136,40047374898444427758836872034806734993),(139,16309387477),(142,1425454),(150,1026919683100868776),(151,532370740890183562307117965366),(152,19109680895795185690677187267669344262),(159,123615100178952994481725446),(162,123615100291544634567647238),(163,8892357580805304238225),(164,163425615864559321056148537350),(169,14765236363),(181,25942769225122153660684405521167855167062856146970),(182,819742553758187574),(187,121508719665298),(208,15839207605),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(245,10847144907794660253702),(246,10847144912192706764806),(254,1035927981531660455),(255,1080966725309120646),(256,1035927981128999046),(257,1035927981531652230),(258,2951834876848101343249),(260,8929066404873044705419),(262,259998239548003133278443110434),(275,8377085824541484308247336698110006),(277,14362820694),(278,1342104577746755594),(281,7932924206644854997131),(287,837765199746654346),(291,1116998272919207993),(297,102816753836205),(298,130302598029450),(307,788223404620783751),(309,1072108970797933207916078424086),(338,8855301948225745174700),(347,11289920815357093109778),(353,15168037003),(355,1089971177462849682),(356,16644579511),(362,50180385245266858240042181398203031566),(363,102816284008602),(365,9187564041577046802626),(378,1085497268072161425),(384,846779546699489450),(386,106115153797167),(398,84629271881429188815798289),(399,15101214922),(401,58034047809302028981575737),(402,102264246001680),(403,8412584595156056244392),(404,136354273886236),(405,1085473625619234989),(406,72846377841457033391915177),(409,120960373465245),(410,1121502422638133417),(414,1116998273120780440),(416,1116994424628682904),(425,1441218405574606903),(433,8744752089272260313242),(439,9150404801458388541468),(440,1441187618644992029),(443,873804443132747949),(449,136355683770541),(452,103915124400186),(458,16712081601),(472,259998239548057189669654773800),(478,124528251687765581851271193),(487,282270278373146871828672757766),(488,86445280471873255691771918),(489,12027736546106405347334),(490,5050916747324131385864126748565657),(499,963883583378350214),(500,329431550947009739460285513412979047940175),(501,8486466158589753508040),(502,1035945575865442438),(505,108816532174561988472799270),(510,16175038645),(512,14564319433),(515,599221013984257034767646842902),(518,16175014089),(524,181424519471114),(525,8412728726839155613899),(526,13893214378),(535,1441187618846277661),(536,6973639411135840378894),(537,14094540954),(538,1090001416717254861),(539,72543814313632103021019278),(540,8744783628215627874498),(542,8892357570357997478059),(550,58639802121807689665331338),(561,1035951623716331725),(562,8892357580805304344770),(563,8412670175645416308881),(564,8412728724089973891266),(570,74962293173694960693166249),(571,8412728724089973784721),(572,75264524664629064541683857),(580,1080987069898670224),(581,1008923428546789520),(586,35365286459710967164330002),(587,842273747377438855),(588,1522279351851835410),(595,1089988771796639890),(601,133606166577322),(602,16617236399593237087901235419493253126),(604,8855450582408893153424),(608,14564368591),(613,4949452702198146596731704338104454),(629,122408203798455938494070850),(630,436896997912944662),(635,10588822942266880737311),(636,1292558934397468686),(639,8412692696941886718105),(642,132505916514461),(645,2066283061724846432270),(647,9187505488733100589209),(648,1121528809910419486),(651,14765367453),(652,1117025213773193430),(673,8855450584058294812829),(674,1026944424931295426),(676,1026942224498704541),(677,15839469781),(679,4464634540573453680696),(683,1089992070465749194),(685,15101214874),(688,23757471843),(690,1859799),(691,2040035),(693,1089994814613504030),(695,16175112400),(702,1734183115005848895502),(705,5801368377630819287864423469146137),(706,11142918912289538433062),(707,128107467563142),(711,102266796138550),(714,56523997470041351514079371),(715,16174751925),(716,8892398124748299206850),(720,14765252747),(722,1117024664621465800),(723,1117024664621465768),(724,74962293209726508034818248),(725,1117024664621220008),(736,614091105678909126246164725967),(740,1117025764669882573),(745,71334740789448948627898524),(750,13208395741161340067878),(751,12618099930801560543254),(753,7626953570371634206016490371997718),(759,136355885244595),(766,13872496542212319518776),(767,1085495067438227601),(769,113809588076679),(774,1117027414004367540),(794,134156257861819),(795,8929151952371149299727),(799,34458075586175828362805306),(808,9150648031032437604531),(809,14351864145614343323654),(810,8486466158039661658246),(811,7453178213453494149142),(812,14315123789751604543522),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,3449143),(817,3481903),(818,3514655),(819,1771099121151404851217),(820,170978420686904),(821,80095025335184220712615965),(823,3481873),(824,14794739135668052885538),(827,176473696845838),(828,188022327369750),(829,3449113),(830,3514649),(831,3547417),(832,12550758446),(833,3416349),(834,3383583),(838,9150593972441799458873),(839,3547423),(840,133056008208589),(841,26844479546),(842,27112915002),(843,27381350458),(844,3579082725451138383886),(845,3186983),(846,3186987),(847,31073158733983582479175368579622363150),(848,96768164479022),(850,133053792387131),(852,3547439),(853,3186995),(854,26296165934664916056399886),(855,1585333595798208537),(856,1589801458478759958),(857,7158129427602614665262),(858,299601136580997818180438376462),(861,3547447),(862,1441218405574451217),(863,13872496542762075086873),(864,80273610948675),(869,2398328957551734112270),(870,3187043),(871,102816283877515),(872,3187015),(873,14942313105852063088706),(874,123314123386407213708361757),(875,72846488039968137544212536),(876,3209985700644520189978),(879,3383631),(881,2951834876848101343246),(882,3514703),(884,3318099),(886,3383639),(887,3449175),(889,3514711),(891,711649014735487006),(894,3514721),(895,932341341543014539),(897,1035926881885814886),(898,1089951383434608754),(899,131951194357894),(902,3383655),(903,2941263),(904,3481959),(907,1085463728806281351),(908,132506990485703),(909,297137347420983308888509530152),(911,1116972981198831736),(912,1859767),(913,108202661326189092844003375),(914,222109201236019),(915,1080969473349263407),(916,1121528812863488078),(918,9150688568926843355317),(919,16175087821),(921,133606502006965),(922,11806790008317904691256),(923,1441187618846343197),(924,4464634531228745654297),(925,72846193360505497414287529),(926,2914918868503522131982),(927,846779546229530781),(928,12618036865563303231567),(929,184174707933264),(932,711647911263723535),(933,65288746528713412862705809),(934,1540347076943732806),(939,72846488431799447537066040),(943,9150422813660022513722),(948,708169711669736661961190662172),(950,684627416971264024),(951,8892195431967533416464),(958,1602473784304346536324238242103311),(964,1117015863091470423),(980,1288059732078313497),(990,16376537276),(995,1026934527917342874),(996,2068998919981883390543564107759622),(998,819735405792378934),(1000,837749804301860922),(1002,864771402066083904),(1003,129757137608891),(1004,74055414305457272240218168),(1005,927821796849270862),(1006,842269348726972551),(1007,963869287847886934),(1008,1008886590141939808),(1010,13892698183),(1012,1117025764334338260),(1014,157784281153592),(1016,14295728282),(1018,1585333595798167632),(1019,1085462078800461854),(1022,9150512907648506642489),(1024,102816082411559),(1025,8929070911221921120426),(1026,1544765462204956694),(1027,103366643761311),(1028,767595368392434672892146884658),(1030,114363102126219),(1048,9150593984536695742522),(1068,12618117929806504124441),(1073,134156660736114),(1102,1089970077414260850),(1115,1026942225639678146),(1116,113813011112078),(1117,2629919),(1118,176473696845846),(1119,134156593365165),(1120,2398346971951317467174),(1121,2398346971950243594262),(1122,1117024664016846937),(1123,6420237140058287759494),(1124,103366643605651),(1125,113813211979918),(1126,3547457),(1127,2941215),(1128,1085494517749383337),(1129,1288059732078305294),(1130,3449209),(1131,12618009843415447429145),(1132,1860102650487038022),(1133,132505916842191),(1135,3579082729848245289008),(1136,3383599),(1137,4464634536726975152184),(1138,4464634536726706651192),(1139,2892063),(1140,1288077325875011598),(1141,157786428866640),(1142,120956950569102),(1143,13960339598),(1144,3579064711049407315990),(1145,14765670607),(1146,1933507),(1147,133605428486346),(1148,102816082608270),(1149,11142297321521979711530),(1151,1017906985616687238),(1152,932341341542989959),(1153,8965991420966902775942),(1154,1013423728900579470),(1155,968374535870169230),(1156,11437526296992653131814),(1157,129754184671371),(1158,1771099123350428139534),(1159,16375980203),(1160,121508920557632),(1161,16175136976),(1162,11437814539463432650783),(1163,1771099121151404851214),(1164,16175087818),(1165,2398346971950243561486),(1166,869297544836251801),(1167,103914385440826),(1168,16175038581),(1169,55011991501149145550733358),(1171,2892097),(1173,1013416031513165840),(1174,3481935),(1175,2744623),(1176,3579082724898160984081),(1177,8412728729037776216258),(1178,1040449725382910154),(1179,7158129430352400441490),(1180,68311946670107403721367690),(1181,878304192523108507),(1182,1802435),(1183,3383607),(1184,105565600014400),(1185,2629943),(1186,2398324453952576544793),(1187,2810167),(1188,23878351220449002249248790),(1189,1876188),(1190,2810143),(1191,3247018808625449877526),(1192,4464503924087350042638),(1193,1292624905967648790),(1194,1292563332980850710),(1195,7896026205551691227270),(1196,72846193360509896266252482),(1197,2810191),(1199,125359158264002),(1200,9150593984536427307062),(1201,3579064714901121007638),(1202,29319845718421472788291606),(1203,932341891634380959),(1204,9187541523577433555138),(1205,14315123807345938333762),(1206,869297544769192109),(1207,1876156),(1208,106115422896282),(1209,1067478468093370536),(1210,102815008735374),(1211,7084265876919165763648),(1212,102816149790886),(1213,842269348257251467),(1214,13758849199),(1215,932341340804694166),(1216,9150301218122102784120),(1217,8892357587952935248066),(1218,767579348133044891700750114838),(1219,2744607),(1220,1035945575462789254),(1221,3247018808625449869326),(1222,133606502310101),(1223,2398328957551734079502),(1224,116560246309013),(1225,842269899086766219),(1226,9150670557827942449320),(1227,72846193301955953345216706),(1228,8486340030308973068315),(1229,995406580874035354),(1230,133604220297363),(1232,1441187618644942865),(1234,7084382987553988771984),(1235,1035929631336022183),(1236,8412683687543608795336),(1237,103366642786347),(1238,968387732895285383),(1239,113808983597127),(1240,7651246166),(1241,102816753819802),(1243,16624574905800796888285198),(1244,2028404386284037923462673126735878),(1245,1085497266461343889),(1246,1360165705768886310),(1247,13872496542762679066649),(1248,1080977169931051089),(1249,136905438937174),(1250,16711041110),(1251,136355750281302),(1252,8053997654),(1253,7651115062),(1254,2398346971951317467150),(1256,1085485721589465289),(1257,120960373448863),(1258,72846377854976078946623658),(1259,16175087823),(1260,13208332681418425950255),(1261,16242229475),(1262,15167873163),(1263,13893157006),(1264,72846488503903778604712080),(1265,15167774859),(1266,36572404372303933834919974),(1267,1292599620019126359),(1268,16175087786),(1269,3210026235790281293849),(1270,932356185352691847),(1271,102816149790862),(1272,10589421956753596620825),(1273,16376537308),(1274,7084261359569871495198),(1276,124259646652605),(1277,12655457293009133510712),(1278,120960172122269),(1279,1026936177319018690),(1280,118211057238163),(1281,118211057508499),(1282,74962330121226302499750032),(1283,2398346976349900914710),(1284,14764630091),(1285,14765433011),(1286,120960373448851),(1287,8412683686994054299790),(1288,15839494325),(1290,103915594293390),(1291,96218677321870),(1292,3579060207452397428761),(1293,8412683685344451289230),(1294,118211057238167),(1296,15839232117),(1297,133605428469962),(1299,1103514963975757970),(1300,1017927327722881162),(1301,788222854663643278),(1302,1085497268072218825),(1303,102816283967647),(1304,8338919224295212269702),(1305,1597594),(1306,13097638680886774136866),(1307,1013416029633888280),(1308,1085491220020134095),(1309,14094557338),(1310,134155184119995),(1311,1121517267790078139),(1312,1080943079768596527),(1313,1080959577744744497),(1314,133057081778349),(1315,133605092835482),(1316,3449191),(1317,1040449725315760270),(1318,15101173914),(1319,74961702841851407593177282),(1320,1085492869086150850),(1321,8855301946026721869968),(1322,1103501219409182857),(1323,8412728726839155589314),(1324,7084401006900703273116),(1325,9187505493132019597506),(1326,133055672688754),(1327,96218408665227),(1328,14094393483),(1329,69520134529876093897367686),(1330,18438295717155610424459286),(1331,8892357587952331268290),(1332,1094477526070542490),(1333,1117025764334338265),(1334,120960843423946),(1335,133053390389264),(1336,6973693518111768363158),(1337,1679514),(1338,13960339654),(1339,1585320401323089945),(1340,16376406204),(1341,6715398548333900587023),(1342,3247018815222519644182),(1343,7600878300365559554063),(1344,16107651187),(1345,2066283061724846407694),(1346,120959836577951),(1347,103366643826847),(1348,1022428728394137754),(1350,132506319282349),(1351,3579064714900986707990),(1352,8412728726838417309849),(1354,134702725243050),(1355,3579064711049407315982),(1356,3579064710499651502097),(1357,1288061931101593622),(1358,120960239394955),(1359,1851597),(1360,15168299213),(1361,3579064711052628934726),(1362,1292563883072307222),(1363,133055269789853),(1364,132505916842195),(1365,3247018808627060531226),(1366,1094477526070411403),(1367,1585333595798102089),(1368,16107651255),(1369,238054669541398),(1370,1089975025887764626),(1371,512565815771121345115649622159),(1372,1040445877025063113),(1373,114363102478471),(1374,132506252337287),(1375,10551929466763308425241),(1376,1085497268072095913),(1377,1288077325875011610),(1378,1089994819244777677),(1379,73146911988722182323912850),(1380,131952066830360),(1381,127007485706375),(1382,72845898063968884766376092),(1383,1094477525197996179),(1384,1504313881341321230),(1385,3579082725451138416654),(1386,2951834874649078087697),(1387,136905372598473),(1388,1089988771460898955),(1389,193528878342224),(1390,3579060207452397232153),(1391,11437373169657520209951),(1392,1117025214175502509),(1393,1026919682631098536),(1394,8929066404872709161106),(1395,14765482157),(1397,1013427028039540891),(1398,132506990485680),(1399,4624934146725851525120757877432334),(1400,74054676273597726984421512),(1401,134155184070837),(1402,136355885252787),(1403,995407130697097394),(1404,36573585126071831024336951),(1405,3579082725447916797974),(1406,9187325328253854843050),(1407,14765482123),(1408,995407130629939378),(1409,106115422830746),(1410,74962330067183108582080706),(1411,1089973376486047912),(1412,130306893562027),(1413,56523849801464234482458638),(1414,103366643826845),(1415,136903963140277),(1416,16443416783),(1417,990907379427532979),(1418,106115422896298),(1419,16175136849),(1420,8412634141899722317971),(1421,75263602025642968384438408),(1422,132506252411087),(1423,13209463093723271061574),(1424,58639839069354977142194310),(1425,102816082632846),(1426,4464548965583463874585),(1427,1445681871819456526),(1428,8892357563211104788625),(1429,122105197422654854925770786),(1430,115462278439071),(1431,851283146058317978),(1432,102816485294234),(1433,819754099772031030),(1434,136355885244596),(1435,12550750365),(1436,120960373448861),(1437,103366643802266),(1438,72846193220876314833387662),(1439,87421443268750),(1440,8486322025257252274310),(1441,896312544523829383),(1442,14765605011),(1443,134155184021661),(1444,15905980432),(1445,1094478076094881962),(1446,6899902026121131114550),(1447,3579064711052628934670),(1449,8597218666330316988586),(1450,7637771781922016583734),(1451,1040428282691272873),(1452,103366643761299),(1453,102815679758382),(1454,968388282986668167),(1455,1026936177184751770),(1456,1085481323207401670),(1457,1103514961828012178),(1458,15235178663),(1459,1950085030084952078),(1460,8265082710607321956496),(1461,87421241942158),(1462,873796744135131270),(1463,9039899958162292932664),(1464,87421510402063),(1465,837768498281513018),(1466,7158124910807975280774),(1467,2914878330610391531537),(1468,15168299178),(1469,15839084683),(1470,6973162020229423120398),(1471,116009148244110),(1472,13557293213),(1473,1089992620221554834),(1474,8486511180284925698087),(1475,8966144552701491953818),(1477,15168282794),(1478,927828394320977935),(1479,12322888959833724805134),(1480,31133086873890275574669337),(1481,12617969311018801094687),(1482,7600896314770914394139),(1483,1080966175754780699),(1484,132506654679185),(1485,3209985700644520189966),(1486,100954161410918086504693774),(1487,7600923336362504347663),(1488,8929021365024385925136),(1489,24181431311148993462222862),(1490,8412584591307564245127),(1491,564559297937638673671957897362),(1492,837756402579759239),(1493,842273747041992851),(1494,846779545692659851),(1495,8486322025807343861928),(1496,810742502202261534),(1497,136355683721389),(1498,1117025764334076084),(1499,864790096045736000),(1500,972895730300797075),(1501,15369453742),(1502,111063292403859),(1503,8486466149785069477952),(1504,1094480267869478976),(1505,102816753819818),(1506,101716571013289),(1507,8929066404873380405418),(1508,96218878623886),(1509,1026934527514329230),(1510,15168135341),(1511,15168037037),(1512,842269349196808334),(1513,255041945181199821217651351566),(1514,72846340947976033335263408),(1515,3579082724901046591502),(1516,16175136944),(1517,869296993334673424),(1518,968370137823658119),(1519,113810125013131),(1520,968383331963191431),(1521,73146948904731627220058258),(1522,510083890325488161882828259462),(1524,7600878270131204579382),(1525,102816485359786),(1526,124258371461295),(1527,9003105606939358675099),(1528,8892141388779454971934),(1529,132506319184045),(1530,132506453606588),(1531,8892141388778314014750),(1532,106115422945456),(1533,1080981568514433113),(1534,7490215850328657715346),(1535,136905036882101),(1536,11843201539279130247199),(1538,869297544030929050),(1539,9150404799260976144438),(1540,1117024664621293736),(1541,74959009283906837427200087),(1542,1117015867252736089),(1543,1080981022584717456),(1544,8929233021562488823895),(1545,58639839069354975732777094),(1546,842270998598467723),(1547,8892344068353730928655),(1548,127004197142558),(1549,128104850071694),(1550,58639839069350577686372486),(1551,14094123101),(1552,134702725243055),(1553,26296534905579585715617823),(1554,29319845686888028321480733),(1555,74960522106096258035064984),(1556,1860114746121437222),(1557,134155183939738),(1558,133055940870240),(1559,108202698242195238399959087),(1560,16175112368),(1561,467997858884264306003884032134),(1562,995407130697097386),(1563,1062973769357050028),(1564,9187505471138766872729),(1565,1116991675178483832),(1566,1035945575932084363),(1567,129757540491419),(1568,8855328947281171587153),(1569,8892272009660182266008),(1570,68915893012529460567990440),(1571,8892393617298770231439),(1572,129757473153211),(1573,132505916678331),(1574,1117025764669620397),(1575,1089987120515678387),(1576,124806650757288),(1577,8412557571359201657000),(1578,1026919682631073959),(1580,873801694353686703),(1581,120959836577949),(1582,1085463728873529489),(1583,842273747377537171),(1584,9150512881256066572303),(1585,842273747041968275),(1586,12618036865013211848726),(1587,824254950485975175),(1588,122407429003676895716900930),(1589,113262180851790),(1590,10335526995),(1591,1040437628540108969),(1592,7158178970498392998043),(1593,8486430102296889712670),(1594,1040437629345456297),(1595,9187523507530797392056),(1596,11437499272096421175318),(1597,7711666851204847190150),(1598,8375664084311025746090),(1599,102816485359770),(1600,16241942714),(1601,846779546028318867),(1602,1103507265045233832),(1603,927840490828922958),(1604,792729753094529159),(1605,8486430115490425069607),(1606,136355683713144),(1607,963853886832238615),(1608,963870386016215063),(1609,9150620988537844391975),(1610,133054732910670),(1611,1094476967924981783),(1612,12322780866295170981919),(1613,100949106358957323512569887),(1614,11437373169657520111647),(1615,113643491624268673533354039),(1616,31133049944370581283749902),(1618,1441187618913443865),(1619,11437247068317056942099),(1620,13208332681419566997542),(1621,7932973744041330139274),(1622,8265069139324829949967),(1623,2914801762269296582678),(1624,1288072927291629590),(1625,8892357587951123136688),(1626,2398328957001978265617),(1627,132505111371921),(1629,7895918111459421577231),(1630,14094147738),(1631,123617129618052973334986786),(1633,9150427321111833264248),(1634,9150675054829426393177),(1635,932341891634380939),(1636,14765645971),(1637,16712040618),(1638,131953476337832),(1639,13960339591),(1640,9003105580547723968659),(1641,102264782872600),(1643,132505044361386),(1644,16174915754),(1645,13087752366),(1647,2398346975798534291481),(1648,93698687838172068329078806),(1649,132506654736553),(1650,1693488165703065656),(1651,16175079605),(1652,68917073743777711762563266),(1653,120960708993171),(1654,1950084479993561102),(1655,9003096600837803712688),(1656,114362095632448),(1657,16174940336),(1658,133055269781590),(1659,105565599457344),(1660,136905506914492),(1663,1026919682966642856),(1664,12322861933837510909966),(1665,1089977222964330526),(1666,1288061931101593614),(1667,124807523311784),(1668,1080963428250927248),(1669,7600896314764337471503),(1670,14765670539),(1671,111611772813446),(1672,8855504605810728960144),(1673,132504104665261),(1674,132506654875817),(1675,8338838155103873089670),(1676,16242311227),(1677,16242311354),(1678,1080990360245231687),(1679,73147908135406415270502539),(1680,9150512885652569923662),(1681,133053390503966),(1682,133053390454808),(1683,9150454359204419666040),(1684,1085491767493902508),(1685,8929093430319905046642),(1686,8929188004810353401995),(1687,188030850195478),(1688,7158160953350030549130),(1689,8929151952371149709393),(1690,124258371461259),(1691,123157785501792),(1692,842273747444818089),(1693,13960339527),(1694,5608458783280471924752),(1695,9150269686874108518416),(1696,102265185525790),(1697,73148277191903222147776656),(1698,7158178974346951868550),(1699,8929215034653381017714),(1700,1771099123350428139537),(1701,9150427318912206028920),(1702,1117024664017354841),(1703,136351925076083),(1704,15101190291),(1705,68311208714765065155330182),(1706,9150675064176080535726),(1707,1085468127255675049),(1708,1085491767695327406),(1709,1026944424662982850),(1710,16174424207),(1711,131955624083656),(1712,932332544376094855),(1713,968387730009702535),(1714,7416487435122425118868),(1715,8486466157489234174016),(1716,1876170),(1717,1062973771638857883),(1718,8929188018558074085518),(1719,3579082724901046837265),(1720,16175112241),(1721,1085463728604979342),(1722,2066283055127776673814),(1723,16174882992),(1724,960678044181140015910979174434),(1725,7084401006900166336668),(1726,11807033199947460124720),(1727,8486322008206566809616),(1728,73450656103665879947215002),(1729,8892168412026620747834),(1730,10551893424772149927961),(1731,1040445325121503367),(1732,1080990366620311591),(1733,23878351220449002249248793),(1734,36572920876629999223037977),(1735,132504574509244),(1736,1121528814205796521),(1737,480377259277109102104450097290),(1738,86447125038209080540717070),(1739,1932092624492609558),(1740,31131869222130632009891854),(1741,1292580927314640918),(1742,8560262142083443318919),(1743,107214867251356),(1744,129754922918058),(1745,1288072926217814033),(1746,2398342468350616248334),(1747,12322785372643577421855),(1748,1771099123350428106769),(1749,74961887183172657987985472),(1750,68915671611061580860604555),(1751,7932964730244871307328),(1752,26297162157915291007500302),(1753,544757089101190889218345721887),(1754,8929070911222122463402),(1755,1508731716511252494),(1756,66494130168096287231303694),(1757,1504313881274138638),(1758,128456670359798189690273806),(1759,132506319282351),(1760,1099003666827329724),(1761,1117025764334076089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576148,get4 s2576148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20441c8827316ad 0x2c0c1b3837b1666 0x176c11c8b3b1766 0x57c31e880f0c22) (w 0x1c04466863d101e 0x155437c82271042 0x1bc40d8461021e 0x1fa2087c04b102e)) (q (w 0x82422642278b7e 0x27c2c7815f12ea 0x176c40a810f0e9e 0x62c31e816c821f) (w 0x2a40878023024e 0x14b425189d282db 0x340420a8a00889b 0x11342a986f90dbe))) (q (q (w 0x1dc491809f0e9e 0x82409787cd0316 0x5b431e880f169a 0x95c2ed810f0046) (w 0x1bc40d804b102e 0x2584547881a821f 0xf2c03786190c1e 0x205c41286171042)) (q (w 0x4be08789cb0096 0x1d3c411829319e5 0x205c097845708c2 0x4be037881b0096) (w 0x17641de81e31851 0xa4c3b8881104de 0x1d3c41181930332 0x95c22b892308c2)))) (q (q (q (w 0x183c4b088271036 0x20841e5806f0c32 0x12c40b88250c2e 0x17a0b6c10f1396) (w 0x34c26883af0926 0x155437c86df0dda 0x4bc0b6805f8796 0x185c307882112c2)) (q (w 0x43c41289cb0c32 0x12c40b806f1036 0x35e2025c7cb1026 0xe441c7827f0502) (w 0x34e3848b1e80df 0xd7a087c501149d 0xde451e85270bde 0x2ff4293412f8a6e))) (q (q (w 0x58c383416d8a4a 0x7dc4358b2116b2 0x9fc11b81fe84ff 0x7fe0fb886b1642) (w 0x7fc1bd837d1999 0x19468f41ff83de 0x7fc30d862104e2 0x333213fc237001e)) (q (w 0xb941348bc5049e 0xc0618083068503 0x21f2164c6150591 0x4f420a87c11942) (w 0x16f403b80a9015a 0x22ac47c82391676 0x10542de43af93b6 0xe4436186df173a))))) (q (q (q (q (w 0xd54480827100ee 0x25e413983af06ce 0x187c310888b13b6 0xb0438381ff0c36) (w 0x9fe164885104fe 0x9fc18382810601 0x30520ffc23903fe 0x47c092870701de)) (q (w 0x22f41c740ef83fe 0x319c032870684ff 0x2142140c1ff04e2 0x4413983751186) (w 0x22844358a15126e 0x19409e87c106ce 0xa040f781f70e0e 0x318c07b80ef06ca))) (q (q (w 0x246c3e040ef83fe 0x9cc5d380a310a2 0x9c41348d9300ee 0xd9c07782b90606) (w 0x318c07b88a110d6 0x1946c940ef83fe 0xd741b0830304e2 0x8e40ff886b01de)) (q (w 0x20fc188882881df 0x7fe6ca882483df 0xa06367823d158d 0xd7c180c6450a4d) (w 0x192a181c5eb0bd2 0x172c4ca43af8bd6 0xf7c2c8444d83aa 0x1d1418a876687bf)))) (q (q (q (w 0x17be1468b568927 0x17cc31a85af1629 0x2944394466d8bce 0x135c25484988e13) (w 0x14fc113472989aa 0xe441a488fa8eb7 0x7323c7c8cd0d52 0x8ec2de436986d2)) (q (w 0x257c46d4425884a 0x2732235c46b08ca 0xe423cdc90d0696 0xd241a886778cee) (w 0x73a1a4c0910f36 0x108454e803b168a 0x341a3cdca7511de 0x108401347ab9582))) (q (q (w 0x2040d28764804f 0xa5c14e889c8fff 0x21bc53983c49033 0x3f44b1485d914a) (w 0x1a2a435c7871822 0x1e1c07e8da31b7a 0x29743b280810346 0x220e25e886290eb)) (q (w 0x21bc45285490a4d 0x2a40f88270910b 0x2214441885c910f 0x217643788a50a92) (w 0x3b2441c53f18b5 0x14a45a28525144e 0x14409d48858a7e 0x22f62df88b080a3)))))) (q (q (q (q (q (w 0x221430e89db0b6a 0x22646808764910b 0x214c0d487ff034a 0x24b417d834719be) (w 0x5fc344868b0cc2 0xfa21a3c0fb062a 0x1e1c08d84e507ba 0x18744e489cb068e)) (q (w 0x4f40a785230f86 0x133420a853f14ba 0x184c3ad88b0868f 0x20f41a38cbd0936) (w 0x2214210887f083e 0x5442518cbc868f 0x34021a3c3470e0a 0x1d946998c110e86))) (q (q (w 0x1dc44c818f031a 0x223443f8d6d0322 0xfa665e885d0776 0x7fc2aa86151989) (w 0x1b9c36f868f0df2 0x1d0e44c888d088a 0x69c44c819f10d5 0x21d40408742833f)) (q (w 0x21fc29f819f0eca 0x1f0c65e848f111a 0x1054210834707d2 0x2b5c3ad419f910a) (w 0x67c1f4c4571162 0xfa20cfc85d0776 0xf2c6d943e98776 0x184430a88ad104a)))) (q (q (q (w 0x22b40fc88248e87 0x16c41e5810b04e2 0x33143f48aa311e2 0x202c0d388990e86) (w 0x81403b80910eca 0x105429f83e90dc6 0xeec446842110fe 0x2c1c0f88a2a87d3)) (q (w 0x24430587651016 0x2bbc431820500ee 0x145c210887f082a 0x14fc49e88a5078a) (w 0xa7c5834743883e 0x22641fe8cf31a66 0x1d0c22b855d1162 0x1f0c38283e90a2e))) (q (q (w 0x4f40a781510a46 0x22142108347033e 0x155a0cfc53f14ba 0xefc20f8a9f0aca) (w 0x2c440768528868f 0x20dc1a383c50842 0x303a076c53f127a 0xf144f98483034e)) (q (w 0x14fc49e8837068e 0x12f419943e981da 0x20dc1a383c507d2 0x120a199c53f127a) (w 0xccc5fa44838a86 0xf141f484c30906 0x14fc49e8837068e 0x87448940ed81da))))) (q (q (q (q (w 0xe2441d833399e6 0x3b60cf863d01da 0x20ea1f4c2710239 0x3b432784838b7e) (w 0x3b60cf863d0a7e 0x24261c613094d 0x185440745438776 0x2c6a3adccdf0e87)) (q (w 0x1d6c69280590a1e 0x1fa42a181cf01ca 0xee441b893d02e6 0x247c1b380ed0776) (w 0x14fc0b78cbd0712 0x4ea0b9c19f0c7a 0x184c25380e501be 0xee402c850f0672))) (q (q (w 0x1df40c140598776 0x1b0c5038685056a 0x18f465280fb061e 0x1fa402c8d250e86) (w 0x18f43e7882b106e 0x24f40b381730776 0xe2448f836701da 0x14a4210882f197a)) (q (w 0x67c31e853f02de 0x59e1dd84c281bf 0xf2c6bb89c11431 0x16dc131818f185a) (w 0x64441c880f186e 0x184430a856711da 0x1fa40b384a319ea 0x108441783bb0a2e)))) (q (q (q (w 0x348c0c68d250a52 0x3b40b78cbd01be 0x193c29f819f0c7a 0x108445c40df8a7e) (w 0x18f424180de81db 0xc145b140df833e 0x185445a41678c6a 0x5ce187831b104a)) (q (w 0xd820cfc31113c9 0x270a0a6c37f029a 0x35dc5fa43399822 0x16fc68482c68713) (w 0x7a0b3c167060a 0x154c2aa83f50cd6 0x1bf412f8447017a 0x1b2447086df0cde))) (q (q (w 0x7e23086c30d8e 0x2f628685131609 0x2eb2182c37f0e7d 0x2dbc3de43b9847a) (w 0x179439c43f59896 0xc3c17e44c38bc2 0x42c6cd88e88a1b 0x145e143812c8a27)) (q (w 0x150e15c8d5704d2 0x3262335cbfb112d 0x1efa337ccb1130e 0x270444b46c78122) (w 0x1cfe11c85b68e73 0x2b8a3a1c2911861 0x13523adc2131366 0x1ffe278877d81fe))))))) (q (q (q (q (q (q (w 0xde458a8c351415 0xe9c1d48454906f 0x1fc69f8cba874f 0x218e0a18d4890bb) (w 0x2f1a435c35918e1 0xcb45ea487583b6 0x221629e85c8865b 0x1c12461ca5712b1)) (q (w 0x14dc46148db82c6 0x2ed4578864a9187 0x188456c48dd9b86 0x236e0b088da91db) (w 0x3702478c37d1139 0x154247ec3bb0c0e 0xa4c2ec491f89de 0x249604880289247))) (q (q (w 0x2d7a2efc6ed0bbd 0x36e2494c3bb0936 0x1474272495d8796 0x261e0fb811c92c7) (w 0x5224b9c57112e5 0x740b487cf1056 0x4e409b834b00ba 0x19fc1c781830196)) (q (w 0x134c37a88cd0d1e 0x2c3200ec0fd14fa 0xf0c47e416986fe 0x10d621d843491fb) (w 0x24a221dc61515f9 0x15bc2d443c38786 0x16a623785c08adf 0x11d22e0c1d90e75)))) (q (q (q (w 0x78400843c18782 0x7862b4820c8023 0x162106c3950e11 0x145405e405983b2) (w 0x11d60bc885c817b 0x132a088c3bb0221 0x56c6d644cb85d6 0x4c61d181308a2b)) (q (w 0x7a140c00f0501 0x257c577401f8106 0x1cee1db88fc8e13 0xf0205dc6250175) (w 0x4c01343b5876a 0x1661d98058804f 0x4421e0c1631a59 0x140c087411188fe))) (q (q (w 0xede1db84ca821f 0xf52265c0a30a29 0x17447443318662 0x24408e41498292) (w 0x145618185f887ab 0x125242ec617109d 0xbec16984b7019a 0x3fc18a86bf026e)) (q (w 0x1bd435d867f09ea 0x324a066c6ed0e56 0x19b45f742d38c2e 0x12561bc835f147a) (w 0x7225bc4ef11c5 0xdec628401d89ea 0x27d43d648fd86fa 0x267e13a81e09253))))) (q (q (q (q (w 0x26824d1c10b18c9 0x35224dac27d003e 0x119c5ae49c184fa 0x273e18a88e29387) (w 0x10e645c843908a1 0x24418787ed11a5 0x279624d88c28fdb 0x27d600c80811761)) (q (w 0xc9e1bc896f064d 0x19ba4fbc0830ec5 0x1abc3e2466f8796 0x282c09646af8f76) (w 0x2400780b29403 0x24a649487c49427 0x22ca0f7c1ef101d 0x286641188510622))) (q (q (w 0x21f250fccad0f75 0x28ae3e08a258122 0x145a527c605168d 0x33441b24517851a) (w 0x281a52ec161058a 0x2adc1384a8b8622 0x14a45c1852a9527 0x11a44998a229547)) (q (w 0x16f2234ca750842 0x1f524b9c5b512e6 0x365a511c15d02b2 0x21f255bc6b9078e) (w 0x42c3df4ac79a3a 0x294468d4ad79042 0x2ba61d48567153e 0x77c0ec81dd160d)))) (q (q (q (w 0x2ba424185b495df 0x16fc68c856715de 0x2bbc2b38ae90b6a 0x14fc0a980de8907) (w 0xd1e29e834681bf 0x2ba630487bd1a35 0x18ec68d859d05b5 0x32045778ae905ca)) (q (w 0xb6e2b384830c12 0x20a2241c0ff12c9 0x7c408e46a58d4a 0x9241468d2883e3) (w 0x2bb42b38ccb19fe 0xb6c68d85bf12d2 0xb6e57783471902 0x134c41080ff0f05))) (q (q (w 0x5d41c549658e82 0xb6e30782da82eb 0x2ba643e8bd31155 0x13445c98be915ad) (w 0x2bc62688c7309a6 0x8aa0b5c3f702d5 0x28da57ec4ef0c32 0x1f143d68929062a)) (q (w 0x27d64fa8c86946f 0xef2583cb3b0239 0x6bc03d43bd89ea 0x234614e88d0961b) (w 0x17062df898d0b81 0x1e1258dc28d19c5 0x13d43b54b21835a 0x9dc12e4b478f8a)))))) (q (q (q (q (q (w 0x194c33881eb0452 0x3c433986750d36 0xc7417e84af05a2 0xf2c1e680d7026e) (w 0x254433d86610cc6 0x1a24345898b0a16 0x1e7c3cb87690102 0x3ec0d887470f1a)) (q (w 0xc5427a819d0f16 0x19ca0f5c2c90f22 0x12407883d30da2 0x4dc09c84af05a2) (w 0x254434480d70cf6 0x47206bc4f50306 0x1dc03f867391f2 0x1d1c0f1802d01ae))) (q (q (w 0x6743c580fb0362 0x7ac1648791062a 0x1e400280f0805b 0x134c25782d1008a) (w 0x1bcc09b813911d2 0x1ae406a867d0cca 0x1e5c01682fd1aea 0x3ec0d887470f1a)) (q (w 0xc5427a819d0f16 0x1f22002c2c90f22 0x199409c80cb0092 0x1ae403e80790cfa) (w 0x1e5c00282fb1506 0x3ec0d887470f1a 0xc5427a819d0f16 0x160f582c90f22)))) (q (q (q (w 0x1dc229846f0f45 0x18c2016c1eb0f32 0x235433082fd0aee 0x3ec01681830d12) (w 0xc5427a819d0f16 0xb61e382c90f22 0x1a24010867b0271 0x3ec285818301ae)) (q (w 0x1e92022c31509ea 0xb243c882b30c2e 0x1241e940d58f26 0x51433e86db0272) (w 0x35417d86d90d72 0x143c9804500fa 0x1e343cb802d0f42 0x1e2c07d81b10e8e))) (q (q (w 0x1e4418a84f5033a 0x1e8a002c1eb0592 0xbf40f1826f0522 0x1dc03f86bb023a) (w 0x1426a898b0dea 0x6c43a384f5062a 0x1e440ce878b01f6 0x5ac2a840058592)) (q (w 0x1be41c8838f0aa6 0x1a1c34286830d86 0xea42de402d86da 0x1cd4022c239075a) (w 0x1f60828ca68093 0x35629b8d5b0ab9 0x35e40d86d90f75 0x210c488810f0ab9))))) (q (q (q (q (w 0x221452840f19092 0x130420083c4820b 0x1dc4008828828b 0x7ae489885082d7) (w 0xace27d8b170aa9 0x234c17e8c7902d5 0x5ae07d868f0d76 0x18c42c982b310a1)) (q (w 0x13ec0b587010e62 0x1dd4123881110aa 0x7ae2c981ea82d7 0x115c27d87310c62) (w 0x2141fc84b48567 0x4e409b82fd004a 0x19fc35d88d302fe 0x154421682b30d1e))) (q (q (w 0x1f4c420884b0aaa 0x1c92012c0fb09f6 0xbec4df85fd0056 0x1aec46a88d30196) (w 0x1c0437d868f0cfe 0x3ec0b5811d004a 0x1dd427d87d31082 0x96123881110aa)) (q (w 0xa8a015c5650b79 0x2152042ccf30666 0xace48f816b8c1e 0x56451d42d18df2) (w 0xf4e4228977094a 0x21446b385bf05e9 0xb421fcc43f0892 0x2f5c3a983f90dbe)))) (q (q (q (w 0x2f0434c42d1899a 0x1d4c230852d00ee 0x89467644019092 0x213c2db86e703d2) (w 0x186430b864107f2 0x2134421895f0bf2 0x21445948d76885b 0x1c8a15fc84d057e)) (q (w 0x186442383f90e1e 0x10b42af8563109e 0x257c15f861b1022 0x474252852b082a) (w 0x24c04f87d51446 0x210c42684010132 0x2442049c3d300ee 0x2042049c0930a9a))) (q (q (w 0x13bc0b542bf8c36 0x1d0427389591092 0x214422486e10dde 0x127430b884f177e) (w 0x14a42938415091e 0x1dc421884d0126 0x33ca049c3d3108e 0x24a0b5c27308ae)) (q (w 0x2142049c1870c32 0x213421087c716c2 0x14b462d81b887a7 0x1be442a855305b6) (w 0x60454b868509de 0x186442383d3027a 0x27453a884908ae 0x213403b842108d2)))))))) (q (q (q (q (q (q (q (w 0xec04987b11086 0x100630c884687f3 0x604345892d171e 0x149429682b2885b) (w 0x11a628982be8567 0x326c20a82b3091e 0x11843a9809b023a 0x1a1449686f9085a)) (q (w 0x1ec403b81810d16 0x211442788470126 0xfe430b86191ace 0x60c26785508567) (w 0x1b9c36f868f0df2 0x149c20a852d0892 0x11a4216c48f0a56 0x1ec403b82b3027a))) (q (q (w 0x359c42288470126 0xace1fc86170c32 0x1b9c347861b07a1 0x1dc29584150892) (w 0xafa1e8c619108e 0x123c1e8813d1556 0x211c3d8807708d2 0x1b3458f42bf8c32)) (q (w 0x1514209896b0b26 0x149422b842907ee 0x29244968415171e 0x4f4344868b0e7a) (w 0x133c25483d10306 0x21342ed8077091e 0xbc420884b1086 0x212442788470f62)))) (q (q (q (w 0x359c15982bf09ce 0x24c1fc88450c32 0x359c234803b0c2e 0x24c3d8807707f2) (w 0xace30b8619108e 0x1f5215fc321176d 0xb5a0a8c06502a2 0x54465e43d19206)) (q (w 0x1dc28943f78566 0x36ac55682da87f3 0xacc6b383f91022 0x21242ba84cd0f62) (w 0xf4c1e384688953 0x54c29c84a907a7 0xfdc24784a50faa 0x1ec4159807702a2))) (q (q (w 0x1dc1e941518126 0x14ac24780930f62 0x10a45c7415380d2 0x1cf43458419125a) (w 0x197436e81431a0a 0x50c6d881030212 0x1e543d887d31082 0x29a4289881087a7)) (q (w 0x21146b383d31052 0x1a4295848f02a6 0x1ec403b805b00ce 0x5442ba84cd0126) (w 0x2444168895e80cf 0x14ac422852d082a 0x1f542528a3b0a4e 0x210c426807700ce))))) (q (q (q (q (w 0x247c42a40678566 0x1a616d852d1222 0x1a1420a86f9168a 0x359c4148d050e7a) (w 0x13343d88077108a 0x54e3ea87950aea 0x341434286f900d1 0x584414815311e6)) (q (w 0x4f403287d5094a 0x1dc0a8879500ce 0x217404987b10566 0x11bc39340678802) (w 0x2884314406988e2 0x1a8c57188d506f6 0x16144f485bf0666 0x17743144093979a))) (q (q (w 0x21420a8c8d51492 0x213435281eb0126 0x186430988550aca 0x204430e884f03d2) (w 0x36bc4ba40938c42 0x9840a9c077173e 0x21444f48225047a 0x21542b281510d46)) (q (w 0x187442781e90c26 0x214c35286211022 0x54c5d141518c32 0x8f42da8273082a) (w 0x27a42df8bd9044a 0x1a940a8859310a2 0x115c42286190aca 0x16fc42840938126)))) (q (q (q (w 0x159421081518b6a 0x30405f8cf082a7 0x2de12b8153016e 0x21342108a1b13bd) (w 0x27a442840b7816e 0x147450841538aca 0x32ac19984e515c6 0x115c078802510a2)) (q (w 0x1b942248445078e 0x8942d882610d4e 0x213420a842702a6 0x139c42281e91086) (w 0x1a944298bb30126 0x213c5cf86130f62 0x2dc31088110c3a 0x962b281510c32))) (q (q (w 0xf14113871912c5 0x16d411e83c31b5e 0x29444f485bf02be 0x184c421884d1aaa) (w 0x1cbc01282570c32 0x2d2a012c8510aca 0x2744ef409386ea 0x23ba05bc2c90faa)) (q (w 0x1d2c15f40f1813a 0x16d425f85c70276 0x21341e2814513fe 0x2b743ba82c91086) (w 0x115c238844b1092 0x276c42388cb01e2 0xd401f82c9013a 0x2dc1e383e507b6)))))) (q (q (q (q (q (w 0x1a9201ac2c90faa 0x1ec40928d6102be 0xd616487d5006a 0xd205bc54911e5) (w 0x2dc5d440358c36 0x2de1dd8bcb093a 0x2502078c1251ac1 0x2b424b41518592)) (q (w 0x9742df872682a7 0x276c2da85bd044a 0x60434586630c3e 0x4f40af87b100fe) (w 0x474210861b1546 0x5443a987d502a6 0xa201ac2c9006a 0x3c20a8c27d00fe))) (q (q (w 0x27045a440f182be 0x276c2da85bd044a 0x1084551813d023a 0x7ac23587c083d7) (w 0x187c4ed85b50ae2 0xd40a984211576 0x3c6078800d0c36 0xd644af8b110c99)) (q (w 0x16d42de85710872 0x187c0768aa313b6 0x274006861b0842 0x7ae4a58a0082a7) (w 0x1c078800902a5 0x13bc26840f18012 0x1d8c03f87c082a7 0x22bc3fa8894844f)))) (q (q (q (w 0xc8418342bf9112 0x11aa168ccff18a6 0x342108abb1ad2 0x75c07a43219562) (w 0x188407843d38276 0x5845d540f18642 0x27e2190c5bd0396 0x14a460983db8e42)) (q (w 0x3c421088ed1466 0x2fd438343e58c36 0x5841ac81c70766 0x35a4476832107ca) (w 0xc86078861b0842 0x30b41f2c61f0175 0x10840e38b450a6e 0xb6c0788c8d1902))) (q (q (w 0x2de2078c61b0642 0x1c842de43f78396 0x2a8a078c0f10842 0x3c07680650c3a) (w 0x11ac68d44018846 0x276c200895f153a 0x4c1908aef004e 0x28ea078c61b01e2)) (q (w 0x298a190c0e501c2 0x9a2200c007014e 0x10660fb822f050e 0xfe2214c1d714a5) (w 0x8842d543f9878e 0x8dc59742218822 0x1c7a21ccc1d0996 0x1ba424c444b814e))))) (q (q (q (q (w 0xb8c58044698e4a 0xde431a8c4b176a 0x30460d44718b7e 0x27846798bd9132a) (w 0x1084238823f0522 0x16fc4f485b5084e 0x1cbc30e86130706 0x204384423f8aca)) (q (w 0x35443f83bb08ae 0x1d9458e89e51186 0x6740d88d5b0f86 0x22942b2872f047e) (w 0x8fe45880d590de 0x11e02384af026d 0x2cb40cc84210169 0x38c0c5800f0012))) (q (q (w 0xb2462782c702ae 0xe0c1ba88068707 0x62c51d80b48707 0x11c6004800f01c6) (w 0xb2416e8be3189e 0xe0c1aa819906b6 0x206415d8166892f 0x22640cc84970736)) (q (w 0x202c1c18355033a 0x307c2a943839162 0x21fc65886850df2 0x35444644979a66) (w 0x125c254c10b0933 0x125e3e182c9104a 0x22742cf8c770a4d 0xc2445a832b0736)))) (q (q (q (w 0x6bc3c3850b062a 0xb2441284971132 0x1fc07580e70556 0xaec40c87c30eca) (w 0x12be48f89b0892f 0x39c4588a3b092d 0x125e405838301d6 0x21fa25ac1e901f1)) (q (w 0x12fe07d8a3b1962 0x3ec17d86b90cca 0x198425a82fe8983 0xc5445a84bf0d12) (w 0x6ac3c380fb0982 0x202c07380eb092e 0x1f0c15582c9104a 0x2f2c43f44978706))) (q (q (w 0x89408680770122 0xb2443788a515ca 0xe6c44682730216 0xb2441288b101aa) (w 0x2ad41c1880b0f86 0xb2424b82c705ba 0x7a407c88b4897f 0x198417d82ff062a)) (q (w 0x209407d87a90d12 0x59c44c44c18592 0x13043c381af0356 0xe0c3e182ab1016) (w 0x59e25f813d092e 0x3ec3d483151549 0xb740b3839a8707 0xb2424b8ab5058e))))))) (q (q (q (q (q (q (w 0x226447d84ae82cf 0x312c0d782730a5a 0x291448e82250736 0x20944058b1506f2) (w 0x1a2c33181670592 0x22d445886850df2 0x7fc11f888c892f 0x1d9403f81790592)) (q (w 0x340c40581ab092e 0x7a42548916847f 0x1fc07c82c9104a 0xde41cd82730f86) (w 0x202c0d58765032a 0x8fe458823f066e 0x126224bc15f12e1 0x16c456044a99822))) (q (q (w 0x22b459683651a56 0xf2c247815f150e 0x2afc3ff88d70f86 0x1be4446868f0dda) (w 0x20942a880d50e02 0x14b462544af8592 0x226425484af097f 0x59c11f88b10f0e)) (q (w 0x12be0d884a99016 0x22b2196c29d0659 0x7a42eb85d90b32 0x3ec6d4857d04e6) (w 0x2a1c1ae87c3044a 0x2094405832d1a56 0x8fc3c381670592 0x21bc29a88b11306)))) (q (q (q (w 0x22c46258533114a 0x21fc25786370eca 0x59c4b8432d9016 0x22c455e832c82cf) (w 0x1552196c16711b6 0x333c24c84571822 0xcb444c84a910fe 0x3ec0bf86850df2)) (q (w 0x4f40af88db0f86 0x1e1c164882502ce 0x188a0b3c8b1047e 0x16fc6aa87bd0f56) (w 0x23942fd88b101aa 0x34cc3c384fb062a 0xb244128199032a 0x59c16d88b5087e))) (q (q (w 0x115c65b8d32847f 0x22d427d85551162 0x234c34282db0df2 0x24421f82c9104a) (w 0x33146998554865b 0xb6c2a680d50356 0x341434286f91162 0x10fc41e80df0f4a)) (q (w 0x1f0c048832d0f0e 0x8fe4058167047e 0x1a2c33182d510c5 0x11c42c42d59a0a) (w 0x18c45a841709ea 0x26c44dc80730c22 0x79c12c82f3115a 0x3ec0a187eb03d2))))) (q (q (q (q (w 0x1a24377867b0d0e 0x9ec15682b11a0a 0x21b445182d504ee 0x22d41f980f8808f) (w 0x1c742b080471b1a 0x9ec13b865f0e16 0x1fac26082ad05aa 0xb2441288a310da)) (q (w 0x34143448a490286 0x1d9431b87c30f4a 0x1e1c0d8819d0352 0x10fc11f8899035e) (w 0x11e0b3883d1016 0x22c2039c0271451 0x162c53a81e788d6 0x21bc452807313b6))) (q (q (w 0x11e023887f02ce 0x59e2108ccf1a8d 0x14b42df87d913e5 0x17ec1b387bc847f) (w 0x8fc4718b2504b3 0x1e1c18d84fb1162 0x33ca11fc04710a6 0xe4c13985bf08f2)) (q (w 0x11c429886f114a 0x9ee30a882484ef 0x11c4298277061e 0x154438088cd1162) (w 0x22d43c3854d0672 0x172c3274277847e 0x11cc0b342ad86fa 0x3fc40242b190fe)))) (q (q (q (w 0x274c24789c911ae 0x202c25a8d8b0f86 0x11c429830f0a5a 0x2bfc15882d5916a) (w 0x185441282db0a5a 0x1e1c11f88b504ee 0x1f0c09e87a8847f 0x22c213bca850a52)) (q (w 0x13ec068423f847e 0x9dc16d40d18636 0x3442a988b50a5a 0x1b2437e86c30d0a) (w 0x11c429830f1342 0xf8445642779016 0x1ffc12f888d03d2 0x29d447783c700ee))) (q (q (w 0x2384376827708ae 0x209418789a10d86 0x1e1c43f80f10842 0x214c11f876504fa) (w 0x154a13bc80b008e 0x268436486fd05aa 0x34445a82db061e 0x202c023885308c2)) (q (w 0x118406888b504f6 0x202c02388530eca 0x3463c3823f04ee 0x209447781e91379) (w 0x9f430888ad0c2a 0x214c4d086c311c2 0x8fe3b2880b008e 0x9de21089d10a89)))))) (q (q (q (q (q (w 0x139c2ae84f5111a 0x11bc3c3886f114a 0x223213dc0d11132 0x9dc41283c70efa) (w 0xa8c078879b14ea 0x1d5c2c985c30202 0x8fc45a827b0c62 0x1b0c36286ed11aa)) (q (w 0x202c43788a51342 0x11c42987870eca 0x8fe068889908de 0x8fc18780f11049) (w 0x22c402388530f0e 0x105445e85b8847f 0x1b7c12e8445044a 0x9f44d086c311c2))) (q (q (w 0x5cc405804710a6 0x202c11f887f0c6e 0x11c42987870eca 0x214c0b9878684ef) (w 0x12b41d8427b808e 0x1afc07f84d30c62 0x187445a888d09ea 0x7940f488ad0c22)) (q (w 0x1b0c37688a310da 0x214c4d086c511aa 0xac63b2880b008e 0x22b41e58dbb0b79) (w 0x209430f89cb0e42 0x97412f82250562 0x21fc31b845b08be 0x1b0c47086df047e)))) (q (q (q (w 0x9f413b827b1342 0x11c429880b0eca 0x160c4e5423f8f0e 0x8fc3c3880b05e2) (w 0x15aa13bc0d11132 0x1a1413b88251b0a 0x11c42983930d86 0x8fc06888990f0e)) (q (w 0x100c08042779016 0x23bc53a8545017e 0x2264452848110de 0x25c0b3823f01a2) (w 0x8fc240827710fe 0x33ca080c0d11132 0x2264240810104e6 0x5cc458823f01a2))) (q (q (w 0x34602388530f0e 0x149424d8a2713e5 0x115c2228415168a 0x28e42ae895910fe) (w 0x544373807f017a 0x21b445181970f86 0x1d9402388530fd6 0x344452886f035a)) (q (w 0x2f645885371016 0x2092080c5131119 0xf644af41738c3e 0x59c53a886f114a) (w 0x24620b3c8b1012e 0x22c4210816713b6 0x326c4ad874082cf 0x2441e584ef085a))))) (q (q (q (q (w 0x10441bd88dc847f 0x35544f48cff0ade 0xccc52885bf1226 0x34443788a519e6) (w 0x22c44ed872f0c4a 0x9cc112810c84ef 0x135213dccf313d2 0x9ea158c3cb09de)) (q (w 0x22c44ed827701ee 0x202c0b3887f0122 0x9d40f0862a84ef 0xe3c1c98259059e) (w 0x22c43f583111506 0x235413b85750122 0x1be455786c30d12 0x22644058cb10d0a))) (q (q (w 0x214c05e816710fe 0x59e13b8173008e 0x187c412810b1361 0x59e13b857502ce) (w 0x5ce384853b1551 0x149c20a852d15a5 0x2440b942598a56 0x11cc0a3847f10fe)) (q (w 0x21bc452816708ae 0x14920b3c8b11016 0x1a1420a86f915b6 0x96409e81810dc6) (w 0x21b4297863e82e7 0xcc444e42779146 0x229467983330532 0x2440b9845710de)))) (q (q (q (w 0x2f416d88991016 0x22c40b388b501a2 0x333c46d8a3a859f 0x22c4167887f08e6) (w 0xb3e0b388b505b6 0x1c141e384a30201 0x23bc6678a7500ee 0x18544128473012e)) (q (w 0x123c4588167116a 0xf2c07c4097859e 0x185441289c90a26 0xb3c2478167116a) (w 0x202c04b887f0122 0xfc42588c68812f 0x111c2aa85530d2a 0x54437387011a02))) (q (q (w 0x21b43f5846b10fe 0x226443788a51146 0x1fc0238853017a 0x115c40580970eca) (w 0x37c3d240f98686 0x9f407c883d1b4a 0x1d9403f804710a6 0x3e6458880b012e)) (q (w 0x33cc042824f0c9d 0x154c29681018b7e 0x54438088b101f2 0x226404b87650fd6) (w 0x202c0238853017a 0x16e20a8c86d1146 0x108466788c70b7e 0x22c40a88d3311de))))))))) (q (q (q (q (q (q (q (q (w 0x25c0bc80bd1132 0x184626409781f2 0x64c0684061810a 0x10ba042c0970f86) (w 0x32fa07cc27d003e 0x1a5c4e489cb06e6 0x1fac4da801f0722 0x226409a88a310da)) (q (w 0x1d9413e80d1017a 0x202c0238853010a 0x96407584a7099a 0x3e441e815f1616) (w 0x21b443f86370916 0x2f444c81351146 0x2143b2827d08ae 0x1e94405804710a6))) (q (q (w 0x34404b87c3031a 0x7e43788a503ce 0x244c4af859d00c1 0x229404288b10202) (w 0x7e00f804710de 0x83c1fd86270e35 0x2162108656808f 0x8e45f688371005)) (q (w 0x16c432740978592 0x2c8c2038d38817b 0x2b941b380d90592 0x3dc4528b3b05ae) (w 0x34600f8237001e 0x23e206cc2931161 0xb5a07cc03d006e 0x21bc3828b6d01c2)))) (q (q (q (w 0x1f0a080c01f01f2 0x21bc452843901a2 0x236c080801f01f2 0xbf2068c01f01f2) (w 0x16345f94101862a 0x54609e8bca826b 0x31c20b3c4f50ef9 0x1a14361839104e6)) (q (w 0x1dc0c387c30302 0x7541c582391646 0x4f400f886f03ae 0x79e429816f06ce) (w 0x79c107c37b11e1 0x8de2908a1083cf 0x22c42df8c3f13e5 0x2f62167c9db05d6))) (q (q (w 0xe2c4588c1b072e 0x276c5e782cf113a 0x31ea167c16f003e 0x98c5d48cf3188e) (w 0x27742df89e9030e 0xbae290864e85ab 0x16fc2da82d5059e 0x193a167c9db003e)) (q (w 0x16fc167816f02e2 0x22742cd852702df 0x257c1fe8bd9148a 0xf141c48cef097a) (w 0xb3e43788a51aee 0x75416ac0df0715 0x2f3c12589d485e7 0xb3c1798995113a))))) (q (q (q (q (w 0x35dc1c4895f07fa 0x21bc4528bd919e6 0xb6c44285bf003e 0x115c53a8d3285e7) (w 0x22643d28719184a 0x14b429b853f12be 0xa34429889d07fa 0x9cc1488293050e)) (q (w 0x21bc45285bf05e6 0xc6e4588343003e 0x9a415589530305 0x27bc11c82d700ee) (w 0x2272198c10b065b 0xa1600f82850516 0x7e60fb81f90175 0x11ac53a85870bb1))) (q (q (w 0x21bc45280d513da 0x316206ac421003e 0x354458433986f2 0xb3e1a382ce81ab) (w 0x313c2ec845704b1 0xdd403b8365042e 0x8e4622897918e2 0x22941678c5913de)) (q (w 0x21fc164801f10de 0x28ea06ac8b101aa 0x19a210bc0f1189e 0xaac41289090622) (w 0x9a416b81e303f2 0x316411c8c7106ce 0x22d4179801f10de 0x214c26688b1138a)))) (q (q (q (w 0xbcc45840d581aa 0x27c19887c2859f 0x3ac12c88251a66 0x85c382887f18be) (w 0x9a41b2803905be 0x8e41e08c7100ee 0x22341678c5913de 0x35600f886f01aa)) (q (w 0x10fc00f80d91a65 0x75c1ba82a881b3 0xa3410742cf849e 0x83e06a801f1162) (w 0x35445285171161 0x7c11c820f06ba 0x13b4215827685e7 0x21fc69984451262))) (q (q (w 0x1f7454980770eca 0x24b417f81e311f2 0x2b0c344868b0cc2 0xbcc15c88250216) (w 0x4f45ac834310de 0x1f0c1ae82ab11b6 0x5543d28239100e 0xbce00f820f1676)) (q (w 0x2a6429883f104ed 0x4f41a1893115aa 0x1e9411c88070f86 0x7c1078b3b02aa) (w 0x4ea06cc0d501b2 0x67c3c388b50a12 0x1f740f18033128a 0x9cc00f87651742)))))) (q (q (q (q (q (w 0x2b422a40d181a2 0x209213bc42107c6 0xae45e182e101a2 0x21fc06c8765050a) (w 0x1f0c179888d04ee 0xd7440388db0556 0x7c11c820f1676 0xc6c41e40d181aa)) (q (w 0x1552068c0d101ab 0x1bbc37c84d5135e 0x1f7206cc6890d0a 0x15d44d8420f83f6) (w 0xbec07f8786850b 0x1b0c3e1893f032e 0x214c18883930db2 0x9cc148813d0556))) (q (q (w 0x21bc62c8b3b06ba 0x7c11c80d11132 0x145c09a82688573 0x79c16b8b31113a) (w 0x22d441282b91a56 0x8e4308861f0bde 0x22c4142801f114a 0x1bac39440d581aa)) (q (w 0x25e1bc8096826b 0x10340f3c53712b1 0x229445882858776 0xae6068889910de) (w 0x8143e1815f02dd 0x120409e84150eca 0x149c292887f08ae 0x13f424d85a90aba)))) (q (q (q (w 0x22c439783c50c46 0x21bc45286250a8a 0x3544ed80d11132 0x7fa0b7c2b905e2) (w 0x65c3b287c30102 0x1cd41878787035a 0x110c37388cd0d1e 0x21fc2ae83cb08ae)) (q (w 0x2e2c5bc841514b6 0x151411c8bed1392 0x22b443788a505b6 0x7c17880d513b6) (w 0x22640b788b50572 0xf120ffc85301a2 0x184c2a28691147e 0xae443788a505b6))) (q (q (w 0x34444c816f116a 0x17345a9416f83fe 0xa1430a856e83ff 0xff416a42058b7e) (w 0x2b842a28dbf1b1e 0x7c43788a508f6 0x3544ed80d11132 0x5bc41286150592)) (q (w 0x814458401f9162 0x226443788a5003e 0x5bc41280d501a2 0x3460a4817e803f) (w 0x18643bc87811609 0x35628184fd0a02 0x5263bc878103ce 0x1dac040849b0e11))))) (q (q (q (q (w 0x115c1dd87790f02 0x12043a28a390ef6 0x3540a485410aba 0xff438b8b3c81ab) (w 0x184c0c3876d1aaa 0xf0c6868b1913a6 0x276c3bc87810936 0x15041df83bb0c32)) (q (w 0x1e1430e80d50292 0x10342a5851a81ab 0x185c00f41498b7e 0x79e307801e82df) (w 0x1252102c619003d 0x84c1ad83270c0a 0xa161bc896f0eb6 0xae63a78081102d))) (q (q (w 0xb563b380811101 0x1a242bb88d50c5d 0x1ed40be8aab1aea 0x1dc0c388670bf6) (w 0xd6c1378617092a 0x302c4398309050a 0x5c307800d0026 0xe6c48e877901fe)) (q (w 0xce440a802306f2 0x4b2179c13d0592 0xc6e1ae8bc50126 0xaac2858b2d0f69) (w 0xbcc137897100ee 0x24743bc831b050a 0xde41cd830912de 0xeac16488150752)))) (q (q (q (w 0x1b643da426f8672 0xd740ca813d0556 0x75411783411b02 0x9bc16488150612) (w 0x8c1cd83390c1e 0x9be1bc896f0592 0xa0c19382390125 0x2a4a049c26f0512)) (q (w 0x9be022823916ca 0x2cec0328b6514bd 0xa0e1bc823906ba 0x1f0444b84e7152d) (w 0x14dc0da87390276 0x23e403b8187005e 0xa0c0e480f903f6 0x11404b89db04de))) (q (q (w 0x5c41ae8b5905c2 0x28f459d8239027a 0xe64147809306f2 0x30841488289064e) (w 0x36d204bc289064e 0x25c1cd82c90472 0x21d204bc3790126 0xb240498097045e)) (q (w 0x25e36f8da68127 0x9be164823510e9 0x243c1248601184d 0x309a124c3790592) (w 0xb243eb8cf91a22 0x14dc141c1d506f2 0xa1613780930362 0xa141ca83410655))))))) (q (q (q (q (q (q (w 0x1f12142c2c9035e 0x35c25b88270db2 0xa3e53d81808513 0x1f0439886d90d1e) (w 0x13bc296862d055a 0xd72144c0d70512 0x8c14482ab046a 0x654142809306f2)) (q (w 0xb2419b83090356 0x1eec03f8b9a8513 0x14b425b881b0eba 0x25c412682ab0fae) (w 0x8c144813d1606 0x654049811d050a 0x93616483090356 0x1a3c3e086d9051d))) (q (q (w 0x4f406b891f0e02 0x243c29682ab180a 0x17ec51e88bf092a 0x9bc1bc8023049a) (w 0x65404982c9050a 0x327206bc3090356 0x60c344866105a6 0x1f143b3810b00fe)) (q (w 0xc2419b80d7104e 0xb2408e826f0046 0x35e0d581950126 0x25b45fc8251075d) (w 0x35e137837901ae 0xa0c0b888070369 0x24c5fc8d13052a 0x35c1248c05050a)))) (q (q (q (w 0xcfa124c37904de 0x9bc06b82490c1e 0x35e16481db03aa 0xa6c29b853f0369) (w 0x182406b8327066a 0xb1c2d88bbc8493 0x18d4164860f1006 0x2a8a126c3790492)) (q (w 0x16f2137c5b106b6 0x93415d826f106e 0x92431a85670c1e 0x131c06d80f2849b) (w 0x9be19782ee81e7 0xa6c31d85590369 0xc9c19a8219043a 0xd7c0b880f304de))) (q (q (w 0x35c1bc8249049a 0x313c2d88b2c81e7 0xde431a82c91006 0x2fe40cc8d1082e3) (w 0x125c0b881d705ba 0x11c20b8c3950c6a 0x2a1c5b18c4f06b6 0x5c430488030332)) (q (w 0x24c1bc82c901e6 0x36a43dd40f38c1e 0x16c42ab41718eba 0x28f430387d70493) (w 0xde430782c91006 0x2fe2079c0f3161e 0xb244018db51a12 0x26ac541424d86f2))))) (q (q (q (q (w 0xc543c1426f821a 0x245c1378c9303d2 0x198448a426f844e 0x22ac344839b03d2) (w 0x89c137818304e6 0x1ec41182c90f82 0xde4011819d023a 0x9be16480f30126)) (q (w 0x310c311866d04f5 0x20844c583cb102e 0x8c6038a7b0ee2 0x4740d4826f01e6) (w 0xb240ce807b0126 0x8943308ce084f7 0x7a40c1857d0d12 0x114c55b82fc8507))) (q (q (w 0x305c5c6807f0926 0x7a4141807708ea 0x1ef4396843c850b 0x142c155835d1966) (w 0x219c3c1807f062a 0x9ec14288af0ec2 0x3cc1bc896f0046 0x1ec049811d04de)) (q (w 0x161213dc2c9033a 0x31cc62186230cda 0x1ae433186f309aa 0x13d40f482fd0d6e) (w 0x1eb43fb87bf146e 0x47403d827b0ed6 0x24c01181a9033a 0x9bc16480f301ae)))) (q (q (q (w 0xaf424a426f8362 0x362448b427b8c0a 0x24c08e87c100f6 0x5440bf42858592) (w 0xde44b783a701b2 0x1dc03d8897181a 0x1f04142809110fa 0x3cc1378093023a)) (q (w 0x188a0a8c2c90046 0xb240798a3d0bd6 0x1aec56f8822850b 0xa1429685510e02) (w 0x544139839b0612 0x9bc44b8c0d06f2 0xb2401180f30f82 0x23cc56341518556))) (q (q (w 0x123c37c85510a5a 0x5fc4a78a7d0d0a 0x1f040a8835f027a 0x225c606837900f6) (w 0xb2401180f304de 0x2160af808482a3 0x3cc1378897181a 0xa160a882c90046)) (q (w 0x35840e480eb1475 0x57c5438a3317be 0x1e1407f88228513 0xa1407b8288851f) (w 0x2a3a142c15106f2 0xa1439c828f158e 0x8c44b81510332 0x9bc0798c0d0592)))))) (q (q (q (q (q (w 0xc9c14e838882a3 0xde44b7862304f6 0x3cc0a882c901ae 0x8c603808482a3) (w 0x208a042c0f30592 0x1a1437c8551097e 0x2143d68a7b0306 0x205c0118c070126)) (q (w 0x5fa137c0f30592 0x2ef409e8b5501b2 0x2143d684210cae 0x3cc0118c0706f2) (w 0x216164881704de 0x262a06cc2c91045 0x6743d68a7b1a76 0x301c04980d908de))) (q (q (w 0x21440d87710046 0x6c407982c9102e 0x21616480851036 0x21407b828900f5) (w 0x2161648379102e 0x3660af8bbd1545 0x1b7c6808617082a 0x206c23085550df2)) (q (w 0x301c0a88379033a 0x1fcc04180f30046 0x9be04280930592 0x11042aa831f1035) (w 0x732142c48f082a 0x50403880630452 0x124409882cb0da6 0x185c468801f064e)))) (q (q (q (w 0x116c0d480051046 0x3404222881b08ae 0x24b437c831d050a 0x1a141e483cd0cf6) (w 0x254434386890d16 0x1ec3d68da31316 0x1f2c0a880d704de 0x8c603881d1026)) (q (w 0x20c3b880f3104e 0x21404982c90fe6 0xc9a002c2c90e9e 0xe6c22b859711a2) (w 0x208c37c82a10aaa 0x1ec3d68cb10d0a 0x140d881991036 0x8c60387f3010a))) (q (q (w 0x35c04983790592 0x1f12002c15101e6 0x4f4561876b0986 0x1aec17d82ab06be) (w 0xf1c26a86f50d1e 0x36d46e185af0b22 0x84c10f8617003e 0xde414d839b0612)) (q (w 0x1be435740638592 0x135455586ed0ed6 0x1dac37e86ae80e3 0x21617e8d750d72) (w 0x1f0454185e514f9 0x302411080c700ee 0xf1c04281e30b22 0x171403a852d00e2))))) (q (q (q (q (w 0x4f40358a3d0b5e 0x26cc1738bc30342 0x6640d283090732 0x71a038c1b1064e) (w 0x2162de8d35177a 0x214098c5b1106d 0xde42c485810086 0x2fe406180bf0172)) (q (w 0xc9c13d801f00e2 0x18c2d584030766 0x6c40cc8c0d00f6 0x35c0798151000a) (w 0x16d2042c2c90046 0xb8c1af85210b02 0xc9c04287d70c96 0x664606807b00c6))) (q (q (w 0xb2401180050362 0x5441bc80d701e6 0x25c415d8aa2810b 0x69606b832704f6) (w 0x78c02181cb0b21 0x29f433085e505fe 0x5fc4a78689078e 0x69409e816302c2)) (q (w 0x303400282c90046 0x3cc193827b003e 0x2bda0d2c15101ae 0x4c43eb864b05c6) (w 0x2140d2413186f2 0x2fe406180bf0172 0x9ec098801f00e2 0x303403d8063064e)))) (q (q (q (w 0x8c0798151000a 0x6c40cc80d70592 0xe6a038c1990f82 0xc9c03882a10b2e) (w 0x664606807b00c6 0x35c1bc80230362 0x140a882c901e6 0x18d2031cd43000b)) (q (w 0x36417180718b62 0x9ec0318a87100e 0x3454193406386f2 0x18e0a880d700c6) (w 0x18e03185371895 0x185c126835b025d 0x18c002815101e6 0x182c12440858126))) (q (q (w 0x14dc53c8c49140a 0x2141ae861706f2 0x140a880f306f2 0x2bd4325408580c6) (w 0x2a1c06c87f10b62 0x93455381b502be 0x14079809306f2 0x54430b808500c6)) (q (w 0x16fc09885b4800b 0x7f4153858d00c7 0x2fe41648211064e 0x24c06b891d0356) (w 0x18c1934085800a 0x35c48e8bf9053a 0x12342284063800a 0x17142d888c707ce)))))))) (q (q (q (q (q (w 0x2e631188030b22 0x30e112890d0f81 0x2e340618b5911fd 0x1714058848d08a6) (w 0x262409e811d13ba 0x30a05cc0b90c2e 0x359422a80c3971a 0x73c5ac80db0b62)) (q (w 0x2e41d989dd0162 0x2e64ab813d023a 0x231c2d886550185 0x47405c86110876) (w 0x874684813d04e6 0x190431d40b9854e 0x129c28785b10a4a 0x183c21d873b086a))) (q (q (w 0xa9c10e8d0912de 0x2fe404983790356 0x30e06b8005123a 0x257c4ff8a271479) (w 0x25bc164862307be 0x366006800906f2 0x125459a86410a49 0x34241ad85b101b2)) (q (w 0x3406182a7043a 0x65404280b90012 0xb245fc81af0356 0xde406b891d00c6) (w 0x28f2042c0050126 0x200c2de85eb186a 0x3424164808506ba 0x6ac5fc809300c6)))) (q (q (q (w 0x141bc80d7123a 0x39c2f58b6280c7 0x18c61f87d6810b 0x3dc2a9817080c7) (w 0x102c22b87010276 0x2fd44898b8d16ce 0x4c44cb82250a32 0x131454a82ed1a12)) (q (w 0x1f5c3258bb50a5a 0x2fe4139811d12de 0x24740ca81ab035e 0x14049837901ae) (w 0x16fc2d7824c8173 0x276c2c0858b0172 0x18c1d6866d0ace 0x18e00280930356))) (q (q (w 0xb2441182270d59 0x1f045818225023a 0xb8c3de40b984e6 0x2c0c4b880b9087a) (w 0x2fe40d5819500c6 0x24c06b8005123a 0xb24011837912de 0x3274105825e800b)) (q (w 0x198c344866103ca 0x20c57440638d16 0x24e21f88230ec6 0x35205cc5731909) (w 0x6c43a340c381f6 0x35e2ed8bb481ab 0x1eb206cc5371279 0x24c43e40db833a))))) (q (q (q (w 0x30e0618c8e8127 0x277a079c5e7003d 0x361c6a5412f815a 0x186c4ed8bec8263) (w 0x4ba036c06d0802 0x1b438f89010082 0x57c3e2406d8262 0x1f12097c13d02fe)) (q (w 0x54603b80af0306 0x1b0c342812f06c9 0x9cc61d839105be 0x21541b3826d142a) (w 0x9cc4c2412f9a4e 0x1a240b0891b0cc2 0x2b40a8871f0f8a 0x4bc03b80a7015e))) (q (w 0x349c42a8367104e 0x277a097c36101e2 0x21cc0b0893704ca 0x4c45a0812f0082) (w 0x58449b80f104ca 0x98c873025e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14362878139),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,810742502202146832),(14,460550267830307604527801688089),(15,1982578),(17,14362787926),(18,118210385412143),(19,125359493865611),(20,8782530966338704686193726175043598),(21,14430060714),(22,47688082829932397457944366957449158682),(26,7896138809285666750528),(34,13087760559),(35,31737992514565309171515449),(36,1441254696840339512),(37,100067303481398),(40,65289410679054060817121415),(41,75263602025642968384438417),(44,9187568535829147361433),(47,18943588268311194510422012578941386775),(48,74962330125720556546670736),(49,86743637538542289527496718),(51,133603548848192),(52,8301976199303757439023),(54,614080828296584180380810231928),(55,960738189015586725194300145681),(56,1098989922462163115),(57,1026944973747470510),(61,963870386419859479),(62,11437373171306787553299),(66,134702389682331),(73,4868347819560867150236207146205231),(74,96768768483467),(75,15237370936289686577183),(91,4929190098728207766750648266244231),(92,134702188298408),(93,1035928528602734689),(94,120959903695019),(97,1013393482733314071),(101,86448526675474818955157523),(102,103669853657478479611355161),(104,389297484450790414671770269821276755476486),(105,14906581562903059292230),(106,1013416029499654160),(107,1117022462577901683),(108,1843395),(109,1013416031244697630),(111,16241868957),(118,13893181582),(119,131953946189999),(120,1695927),(121,16443531378),(124,102816082485383),(128,11437526291493953937430),(130,9150675064176215007426),(131,117570471175457090184601610),(134,1771099123350428106766),(135,1013430877001801922),(136,596752388456989396940082192529),(139,16309387477),(142,1425454),(150,1026919683100868776),(151,5030550145405617605686744782405654),(152,5030550145405617605686745654820886),(154,123323051687096784127180818),(159,123615100178952994481725446),(162,1026940025945292994),(163,8892357580805304238225),(164,1117025213303406744),(166,102815747006621),(169,12618117935304398225478),(179,12618117929805699014681),(180,12550815901),(181,16173899825),(182,8117513250619136376978),(183,1892466),(185,7748069404107633582094),(186,8154325675624409497772),(187,121508719665298),(207,4464404830053416173606),(208,15839207605),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,31738066224962816346259490),(243,2039922),(245,120958292951208),(246,10847144912192706764806),(247,9150449853955188408377),(248,92919940833326),(252,824254950284402785),(254,1035927981531660455),(255,72846525437937515333279914),(256,1035927981128999046),(257,1035927981531652230),(258,1761394),(260,8929066404873044705419),(262,9187564041575570358350),(263,1040434330005020807),(267,1089984921358196890),(277,14362820694),(278,1342104577746755594),(281,7932924206644854997131),(283,129755996659867),(287,3123790691585283222598006444777503),(291,1116998272919207993),(297,102816753836205),(298,130302598029450),(300,7748326118632310038542),(307,788223404620783751),(309,1072108970797933207916078424086),(315,118211392954503),(319,2398346976348290105366),(320,8929066404871970963595),(321,465521975853646970280265039886),(324,932348489509363862),(327,1080963976328306711),(338,8855301948225745174700),(344,103367622153040725921095702),(345,1094480272164970560),(347,11289920815357093109778),(348,7600878292668978028559),(351,106394622747099001271402576),(353,15168037003),(355,1089971177462849682),(356,1581239),(359,8855288438526643150992),(360,37886791143605540932545076570524688534),(362,9150512881256066441231),(363,102816284008602),(365,2039994),(373,129755996717211),(378,1085497268072161425),(384,134704268812442),(385,134706483388570),(386,102816283877533),(400,13892771987),(401,58034047809302028981575737),(402,102264246001680),(403,869297544500707496),(404,136354273886236),(406,56523776109112460556099606),(409,16174940329),(414,1116998273120780440),(419,1982669),(420,2914878330060702867487),(425,1441218405574606903),(433,8744752089272260313242),(436,1000285777286429109445917474850),(439,9150404801458388541468),(440,1441187618644992029),(443,873804443132747949),(449,4464359791307088150553),(452,132506453508272),(458,16712081601),(467,13893132430),(474,1117025213840203945),(475,66498890031615083761713286),(476,103366643671179),(478,124528251687765581784162329),(481,118211795763354),(487,282270278373146871828672757766),(488,73449401720558669591036038),(489,4381525416582241217224683948228744),(490,95662813470735),(493,121509592408247),(495,8560329705973458714759),(498,100614307520609),(500,93469629595694),(501,8486466158589753508040),(502,1035945575865442438),(506,596745436543167709731130900536),(507,932338591153078406),(508,7342448203917374709791),(510,16175038645),(512,8486434621845811880075),(518,16175014089),(524,8892172917275381571719),(525,8412728726839155613899),(526,13893214378),(530,124258706907275),(532,1080969475833340048),(536,6973639411135840378894),(537,14094540954),(539,72543814313632103021019278),(542,8892357570357997478059),(549,74961038556363733322481784),(550,1117025214175510701),(561,1035951623716331725),(562,8892357580805304344770),(563,8412670175645416308881),(564,4317051569790614134802),(565,1085492868549304514),(571,8412728724089973784721),(572,75264524664629064541683857),(577,29319845718421472788537369),(580,1080987069898670224),(581,1008923428546789520),(585,9150269686871960772624),(595,1089988771796639890),(601,133606166577322),(603,4464634536726975143992),(604,8855450582408893153424),(609,4464630027627306311705),(613,8412557569709665673355),(629,122408203798455938494070850),(630,436896997912944662),(635,10588822942266880737311),(636,1292558934397468686),(639,8412692696941886718105),(642,132505916514461),(646,11437274089914821189654),(647,9187505488733100589209),(648,1121528809910419486),(649,3210102802481504575502),(650,8966135548799899549850),(651,8892357563211104788655),(652,1117025213773193430),(673,596756014607177867081553363110),(674,1026944424931295426),(676,1026942224498704541),(679,4464634540573453680696),(683,1089992070465749194),(685,15101214874),(688,23757471843),(690,1859799),(691,2040035),(695,9150670557827942711496),(702,1734183115005848895502),(711,102266796138550),(714,56523997470041351514079371),(720,14765252747),(722,1117024664621465800),(723,1117024664621465768),(736,8966203111041788297385),(740,1117025764669882573),(745,71334740789448948627898524),(751,15237537589268316872726),(753,7626953570371634206016490371997718),(759,1085494515534741673),(767,1085495067438227601),(769,113809588076679),(774,1117027414004367540),(794,134156257861819),(808,9150648031032437604531),(809,14351864145614343323654),(810,8486466158039661658246),(811,7453178213453494149142),(812,14315123789751604543522),(813,14942159955973048975366),(814,15089733908562725388294),(816,3449143),(817,3481903),(818,3514655),(819,1771099121151404851217),(821,1080987070233772121),(823,31133049944370582357532694),(824,14794739135668052885538),(825,102815478431790),(827,2398346971950243594254),(828,188022327369750),(830,3514649),(831,3547417),(832,12550758446),(834,3383583),(838,9150593972441799458873),(839,3547423),(841,26844479546),(845,3186983),(846,3186987),(847,31073158733983582479175368579622363150),(848,96768164479022),(852,3547439),(853,3186995),(856,1589801458478759958),(857,7158129427602614665262),(858,299601136580997818180438376462),(861,3547447),(862,1441218405574451217),(864,80273610948675),(867,8486213898727913283599),(869,2398328957551734112270),(871,102816283877515),(873,14942313105852063088706),(874,123314123386407213708361757),(875,72846488039968137544212536),(879,3383631),(882,3514703),(886,3383639),(887,3449175),(889,3514711),(891,711649014735487006),(894,3514721),(895,932341341543014539),(897,1035926881885814886),(899,131951194357894),(900,564564133899234545182970208270),(902,3383655),(904,3481959),(907,1085463728806281351),(908,132506990485703),(911,1116972981198831736),(912,1859767),(913,108202661326189092844003375),(915,1080969473349263407),(919,16175087821),(921,133606502006965),(923,1441187618846343197),(924,1080987069696835665),(925,16711852220),(927,129757540212911),(928,12618036865563303231567),(929,132506520658095),(932,711647911263723535),(934,1540347076943732806),(939,72846488431799447537066040),(943,9150422813660022513722),(951,8892195431967533416464),(964,1117015863091470423),(967,130870020295329207393058863),(990,16376537276),(998,819735405792378934),(1000,837749804301860922),(1002,864771402066083904),(1005,927821796849270862),(1007,963869287847886934),(1008,1008886590141939808),(1010,13892698183),(1012,1117025764334338260),(1014,23878683284364725808521241),(1018,1585333595798167632),(1019,1085462078800461854),(1022,9150512907648506642489),(1023,12618009843414642122777),(1025,8929070911221921120426),(1028,767595368392434672892146884658),(1030,114363102126219),(1048,9150593984536695742522),(1077,7158187983745028841627),(1082,1089973926376087722),(1089,13557522589),(1090,136355684163789),(1091,788223404620898439),(1115,1026942225639678146),(1116,113813011112078),(1117,2629919),(1120,2398346971951317467174),(1122,1117024664016846937),(1124,103366643605651),(1126,3547457),(1127,2941215),(1130,3449209),(1132,1860102650487038022),(1135,3579082729848245289008),(1136,3383599),(1137,4464634536726975152184),(1139,2892063),(1140,1288077325875011598),(1141,157786428866640),(1143,13960339598),(1145,14765670607),(1146,1933507),(1147,133605428486346),(1148,102816082608270),(1149,11142297321521979711530),(1150,124807254859944),(1152,932341341542989959),(1153,8965991420966902775942),(1154,1013423728900579470),(1155,968374535870169230),(1157,129754184671371),(1158,1771099123350428139534),(1161,16175136976),(1163,1771099121151404851214),(1164,16175087818),(1165,2398346971950243561486),(1167,1585333595798208599),(1168,16175038581),(1169,1085495067505189009),(1170,8782530970267750569991162705494047),(1171,2892097),(1172,9150449851754554531870),(1173,1013416031513165840),(1174,3481935),(1175,2744623),(1177,8412728729037776216258),(1178,1040449725382910154),(1179,7158129430352400441490),(1180,68311946670107403721367690),(1181,878304192523108507),(1182,1802435),(1183,3383607),(1185,2629943),(1187,2810167),(1188,23878351220449002249248790),(1189,1876188),(1190,2810143),(1191,3247018808625449877526),(1194,1292563332980850710),(1196,72846193360509896266252482),(1198,66494720499940390758244366),(1199,125359158264002),(1200,9150593984536427307062),(1202,846820506821127387566534443087),(1203,932341891634380959),(1204,9187541523577433555138),(1205,14315123807345938333762),(1208,106115422896282),(1209,124258371403944),(1210,102815008735374),(1212,102816149790886),(1213,842269348257251467),(1214,13758849199),(1215,932341340804694166),(1216,9150301218122102784120),(1219,100616522227758),(1222,133606502310101),(1223,2398328957551734079502),(1224,116560246309013),(1225,842269899086766219),(1226,9150670557827942449320),(1227,72846193301955953345216706),(1228,8486340030308973068315),(1229,995406580874035354),(1230,133604220297363),(1231,259998238514953939953316651042),(1233,103366957998188231465033759),(1234,7084382987553988771984),(1235,1035929631336022183),(1236,8412683687543608795336),(1238,968387732895285383),(1241,102816753819802),(1243,16624574905800796888285198),(1245,1085497266461343889),(1247,13872496542762679066649),(1249,68916704772862491541774471),(1251,136355750281302),(1254,2398346971951317467150),(1255,36574286124867380446683161),(1257,120960373448863),(1259,16175087823),(1260,13208332681418425950255),(1261,16242229475),(1262,15167873163),(1263,13893157006),(1264,72846488503903778604712080),(1265,15167774859),(1267,1292599620019126359),(1268,16175087786),(1269,3210026235790281293849),(1271,102816149790862),(1272,10589421956753596620825),(1273,16376537308),(1274,62266321312731443424788495),(1275,1080943080708104207),(1276,124259646652605),(1277,12655457293009133510712),(1278,120960172122269),(1279,1026936177319018690),(1281,118211057508499),(1282,74962330121226302499750032),(1283,2398346976349900914710),(1284,14764630091),(1285,14765433011),(1286,120960373448851),(1287,8412683686994054299790),(1288,15839494325),(1289,927828394523099279),(1290,103915594293390),(1291,96218677321870),(1292,1117024661869609017),(1294,118211057238167),(1295,8265069173412978876431),(1298,1080977163420950543),(1299,1103514963975757970),(1301,1080977170870165519),(1302,1085497268072218825),(1303,102816283967647),(1304,8338919224295212269702),(1305,1597594),(1306,13097638680886774136866),(1309,14094557338),(1310,134155184119995),(1312,1080943079768596527),(1313,1080959577744744497),(1315,133605092835482),(1316,3449191),(1317,1040449725315760270),(1318,15101173914),(1319,133605428207773),(1320,1085492869086150850),(1322,1103501219409182857),(1323,8412728726839155589314),(1324,7084401006900703273116),(1325,9187505493132019597506),(1326,134156727574675),(1328,14094393483),(1330,18438295717155610424459286),(1331,8892357587952331268290),(1332,1094477526070542490),(1333,1117025764334338265),(1334,120960843423946),(1335,133053390389264),(1336,6973693518111768363158),(1337,1679514),(1338,13960339654),(1339,1585320401323089945),(1340,16376406204),(1343,7600878300365559554063),(1344,16107651187),(1345,2066283061724846407694),(1346,120959836577951),(1347,103366643826847),(1348,1022428728394137754),(1349,4464404832802530803734),(1350,132506319282349),(1351,3579064714900986707990),(1352,8412728726838417309849),(1357,1288061931101593622),(1359,1851597),(1360,15168299213),(1361,1089988771125084306),(1364,132505916842195),(1368,16107651255),(1369,238054669541398),(1370,1089975025887764626),(1372,1040445877025063113),(1375,10551929466763308425241),(1377,1288077325875011610),(1378,1089994819244777677),(1379,1080990368231252039),(1380,131952066830360),(1381,127007485706375),(1382,72845898063968884766376092),(1383,1094477525197996179),(1384,1504313881341321230),(1387,8486322015906839584791),(1388,1089988771460898955),(1389,193528878342224),(1391,11437373169657520209951),(1392,1117025214175502509),(1393,1026919682631098536),(1394,8929066404872709161106),(1395,14765482157),(1397,1013427028039540891),(1398,132506990485680),(1400,846820507706706249576388157522),(1401,134155184070837),(1402,136355885252787),(1404,36573585126071831024336951),(1405,3579082725447916797974),(1406,1094476972153380953),(1407,14765482123),(1409,106115422830746),(1411,103366643630126),(1412,130306893562027),(1414,8301998709604642701335),(1417,990907379427532979),(1418,106115422896298),(1420,8412634141899722317971),(1421,132506654728361),(1424,131956496015384),(1425,102816082632846),(1426,4464548965583463874585),(1427,1445681871819456526),(1429,122105197422654854925770786),(1430,115462278439071),(1432,102816485294234),(1433,819754099772031030),(1434,136355885244596),(1435,12550750365),(1436,120960373448861),(1437,103366643802266),(1438,72846193220876314833387662),(1439,87421443268750),(1440,8486322025257252274310),(1441,896312544523829383),(1442,14765605011),(1443,9150296712869919252510),(1447,3579064711052628934670),(1449,8597218666330316988586),(1451,1040428282691272873),(1452,103366643761299),(1453,102815679758382),(1455,1026936177184751770),(1456,1085481323207401670),(1457,1103514961828012178),(1460,8265082710607321956496),(1461,87421241942158),(1462,873796744135131270),(1464,87421510402063),(1465,837768498281513018),(1466,7158124910807975280774),(1467,2914878330610391531537),(1468,15168299178),(1469,15839084683),(1470,6973162020229423120398),(1471,116009148244110),(1472,13557293213),(1474,8486511180284925698087),(1475,8966144552701491953818),(1477,15168282794),(1478,927828394320977935),(1479,12322888959833724805134),(1480,31133086873890275574669337),(1482,7600896314770914394139),(1483,1080966175754780699),(1484,132506654679185),(1485,3209985700644520189966),(1486,100954161410918086504693774),(1487,7600923336362504347663),(1489,24181431311148993462222862),(1490,8412584591307564245127),(1492,837756402579759239),(1495,8486322025807343861928),(1496,810742502202261534),(1497,136355683721389),(1499,864790096045736000),(1500,972895730300797075),(1501,15369453742),(1502,111063292403859),(1506,101716571013289),(1508,96218878623886),(1509,1026934527514329230),(1510,15168135341),(1511,15168037037),(1512,842269349196808334),(1516,16175136944),(1517,869296993334673424),(1518,968370137823658119),(1520,968383331963191431),(1521,73146948904731627220058258),(1522,510083890325488161882828259462),(1525,102816485359786),(1526,124258371461295),(1528,8892141388779454971934),(1530,132506453606588),(1531,8892141388778314014750),(1532,106115422945456),(1533,1080981568514433113),(1535,136905036882101),(1536,11843201539279130247199),(1542,1117015867252736089),(1545,58639839069354975732777094),(1548,127004197142558),(1549,128104850071694),(1552,134702725243055),(1553,26296534905579585715617823),(1557,134155183939738),(1559,108202698242195238399959087),(1561,467997858884264306003884032134),(1564,9187505471138766872729),(1565,1116991675178483832),(1566,1035945575932084363),(1568,8855328947281171587153),(1570,68915893012529460567990440),(1573,132505916678331),(1574,1117025764669620397),(1575,1089987120515678387),(1576,124806650757288),(1577,8412557571359201657000),(1578,1026919682631073959),(1580,873801694353686703),(1581,120959836577949),(1582,1085463728873529489),(1583,842273747377537171),(1584,9150512881256066572303),(1589,113262180851790),(1590,10335526995),(1591,1040437628540108969),(1592,7158178970498392998043),(1593,8486430102296889712670),(1594,1040437629345456297),(1598,8375664084311025746090),(1599,102816485359770),(1600,16241942714),(1601,846779546028318867),(1603,927840490828922958),(1604,792729753094529159),(1605,8486430115490425069607),(1608,963870386016215063),(1609,9150620988537844391975),(1610,133054732910670),(1611,1094476967924981783),(1612,12322780866295170981919),(1613,100949106358957323512569887),(1615,113643491624268673533354039),(1620,13208332681419566997542),(1623,2914801762269296582678),(1624,1288072927291629590),(1626,2398328957001978265617),(1627,132505111371921),(1630,14094147738),(1633,9150427321111833264248),(1634,9150675054829426393177),(1635,932341891634380939),(1636,14765645971),(1638,131953476337832),(1639,13960339591),(1641,102264782872600),(1643,132505044361386),(1644,16174915754),(1645,13087752366),(1649,132506654736553),(1650,1693488165703065656),(1651,16175079605),(1652,68917073743777711762563266),(1653,120960708993171),(1655,9003096600837803712688),(1657,16174940336),(1659,105565599457344),(1663,1026919682966642856),(1664,12322861933837510909966),(1667,124807523311784),(1668,1080963428250927248),(1669,7600896314764337471503),(1671,111611772813446),(1674,132506654875817),(1675,8338838155103873089670),(1680,9150512885652569923662),(1683,9150454359204419666040),(1684,1085491767493902508),(1687,188030850195478),(1688,7158160953350030549130),(1690,124258371461259),(1691,123157785501792),(1694,5608458783280471924752),(1696,102265185525790),(1698,7158178974346951868550),(1702,1117024664017354841),(1703,136351925076083),(1704,15101190291),(1705,68311208714765065155330182),(1706,9150675064176080535726),(1707,1085468127255675049),(1708,1085491767695327406),(1709,1026944424662982850),(1710,16174424207),(1711,131955624083656),(1712,932332544376094855),(1713,968387730009702535),(1715,8486466157489234174016),(1717,1062973771638857883),(1719,3579082724901046837265),(1720,16175112241),(1721,1085463728604979342),(1722,2066283055127776673814),(1723,16174882992),(1725,7084401006900166336668),(1726,11807033199947460124720),(1727,8486322008206566809616),(1729,8892168412026620747834),(1731,1040445325121503367),(1732,1080990366620311591),(1733,23878351220449002249248793),(1735,132504574509244),(1736,1121528814205796521),(1740,31131869222130632009891854),(1741,1292580927314640918),(1742,8560262142083443318919),(1743,107214867251356),(1744,129754922918058),(1745,1288072926217814033),(1746,2398342468350616248334),(1755,1508731716511252494),(1759,132506319282351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4480844b04e1 0xd92097c12f02c2 0x58456781d7042e 0x285c37f80ad0e3e) (w 0x223c085812e8263 0x93c3e28baf0c3a 0x2db461d882712fe 0x2d641b28b310582)) (q (w 0x21cc004800f02c2 0x2b40e8412f8262 0x30ec1278a15198e 0x4c44398b3106c2) (w 0x1b6097806d025e 0xd9413485171165 0x368a097c8a91662 0x42c4e3413192aa))) (q (q (w 0xd9415588810262 0x22a459884cb0f8a 0x264c3b381e3104e 0x29a400382010422) (w 0x349a097c06d025e 0x27ba098cba51912 0x271a0a8c2690072 0x99c34282d511d2)) (q (w 0x93c1c88c3b0d86 0xd9c036815104e6 0x2cc41b088270f8a 0x22a4098885514d2) (w 0x2852098c3611662 0x221c61d41518152 0x4bc481813102a2 0x21cc1b28b3106c2)))) (q (q (q (w 0x7dc2a188b2825f 0x2409788a9156a 0x2d6438f413186c2 0xa2c19641518262) (w 0x1f14059888f0216 0x30ec4e98ceb1646 0x1b42db88750c8e 0xaec075812f13b6)) (q (w 0x4c438f82c1104e 0x4bc4ed82c302a2 0xdf461d412f86ca 0x4c611c8b3106c2) (w 0x4c409785ef1165 0x30843de412f8472 0xd5c62c88a90a2e 0x4c64598873025e))) (q (q (w 0x2e940a8c67710a9 0x284c49b8273059e 0x22a403b87c50166 0x19409e806d10e6) (w 0x4c41ae8367025e 0x2a466141718472 0x26c0b0871e834b 0x4bc0d2806502e2)) (q (w 0x21cc1498c7082e3 0x6d60b8812f0472 0x24dc139829102a1 0x1dc0b881b51426) (w 0xd9c09e806d10e6 0x1f1411c813106ba 0x1b52036c12f034a 0x2340bd813f09da))))) (q (q (q (q (w 0x4c616b811c825f 0x6fc0e081bd136d 0x342c0418bda82a3 0x27dc43e4171905e) (w 0x696309800482f7 0xb6a0b8c63d02e2 0x5c400f41a5834a 0x13ec1fa8a6e82e3)) (q (w 0x1d3c3ae84930e8a 0x32520dac2c90106 0x34843bd831507ea 0x6740da881710ee) (w 0x34246308397032a 0x5c41648257171a 0x6d630e800482e3 0x5c415081991455))) (q (q (w 0x706250801e82e3 0x7a0e6c61b003d 0x181400f41e5857a 0x84e2b1801e8417) (w 0x7a10fc5db0c19 0x17dc00f42219206 0x8a62f8801e844f 0x7a124c5f3003d)) (q (w 0x176c163424d8bda 0x9b624e801e84cb 0x7a137c5db094d 0x17d400f427b894a) (w 0xa562ed8622850b 0x7a153c5e9003d 0x291c00f42ad858a 0xb162ed8a26857b)))) (q (q (q (w 0x7a163c5db13b5 0x176c3f442cf931a 0x45e08b801e85a7 0x7a16fc5db0aad) (w 0x176c53542e1933a 0xbbe2ed85c885db 0x822179cb87003d 0x176c5f142098bb6)) (q (w 0xc762ed8bb28637 0x7a18fc5db1899 0x176c562432b992e 0xcbe259801e865b) (w 0x3552198c5db1409 0x176c44243358bb6 0xce62ed8cc4866f 0x7a19fc5db15b1))) (q (q (w 0x176c55a434191ee 0xd6e534801e86af 0x2d8a1b9c5db1005 0xc0c00f43758bb6) (w 0xa062ed82808607 0x2b9202cc5db00b1 0x145400f43998bb6 0xec62ed8874875f)) (q (w 0xd1a1d9c5db1545 0x170400f43478bb6 0xf26527801e8783 0x7a06fc5db01bd) (w 0x297400f43cd95fa 0xf9e2ed8c8087c3 0x182033c067003d 0xf4400f40618bb6)))))) (q (q (q (q (q (w 0xfc62ed8c4e87a3 0x41205bc0b7003d 0xacc00f41058bb6 0x85e2ed82168567) (w 0x5c200fc733003d 0x35dc45941718bb6 0x57c5ee43f384e6 0xfee057848487eb)) (q (w 0x8e4022839907a1 0x102e31087cc880f 0xfd42058c5f0095 0x191c39f440b82be) (w 0x2cec675861d058e 0x57c1fa801707a2 0xfd420582f1080e 0x28c2ca43f582be))) (q (q (w 0x57c1fa823312f6 0x28c11d8b408467 0x25540c24007800e 0x61628f84e48147) (w 0x14f41faca511045 0xfd2203c815103e 0x208a205c815103e 0x101c309840b05de)) (q (w 0x101e53682de85df 0xefc20f853d05bd 0x205417783f505bf 0xb9419d42ef903e) (w 0x123c00e87ac85cb 0x91c21088f31702 0x1dc441381a91022 0x14e44fe85390046)))) (q (q (q (w 0x126c20d8ce8803b 0xcee29c8b3918b6 0x207c19d858f0409 0x1eb200ec01d102a) (w 0x2ce219dc7f30096 0x163c29c89591552 0x208c1778815103e 0x760d1801c877f)) (q (w 0x27c46d143f585b6 0x13340d1877100f6 0x69c3a78817104e 0x20440c887ad07ea) (w 0xfd616d85470352 0xfd401183bf0409 0x1fcc361804887eb 0x1ec6d18cb50d0a))) (q (q (w 0x741238817040a 0xefc1fa81910f5a 0x6a440881a70e9e 0x761df81e70346) (w 0x2bb412780f30c95 0x68e0ee895f0b96 0x7540ed8cff13d1 0x257c2e58aed03ba)) (q (w 0x172c47a81a303ba 0x93c0b7844c8347 0x79c2e581a30c9e 0xb1c54682da8347) (w 0xcd20d3c6110346 0xc7c1be82c715c2 0x16da0edc1a3034e 0x92c0ed85d50b02))))) (q (q (q (q (w 0x68c0d3831f049e 0x8bc5d741a38b96 0xc442a741a783aa 0x76e148838883ab) (w 0x1fca117c6471419 0xa8414988110692 0x1184679874f04e6 0x79c4b0805f08ae)) (q (w 0x1534411816f1042 0x8c40788130f96 0x113456642a1840a 0x14dc327816f03ce) (w 0x20446d282730b7e 0x10fc0d681af0572 0x1e44102817900f6 0x206c411880f003a))) (q (q (w 0x306c00842a18542 0x56e0ad82088573 0x82605481fb04e1 0x15c40ab8b3118a9) (w 0x8e4022873f038a 0x56c0f981fb0b1a 0x23f44f441f38c3e 0x8bc39f42718552)) (q (w 0x15442228876863f 0x1b0c36486df0dfa 0xd241c888508693 0x6ec39c813b09ce) (w 0x1054506855b0a5a 0x864146821b165a 0x2db406e80eb04e2 0x55c5ac82d706ce)))) (q (q (q (w 0x534139804502b6 0x27c05780770472 0x5340e48a2e829b 0x8e402288f90412) (w 0x7cc30f815b12f2 0x31620a6c005023a 0x5743e84157808a 0x1d0c450415b82b2)) (q (w 0x82629b894a83e7 0x2eea10ccd711141 0x7740ef817503e6 0x252c2b885730c96) (w 0x1f7c57c881e82eb 0x64c11f8bb083e7 0x148420a86210fbe 0x16dc1128b770032))) (q (q (w 0x108443c873f023a 0x2c943c0856d12e6 0x15c42b9864b06ce 0xc9c5db82091126) (w 0x1c0c4a5852d02ea 0x660ef81d903ba 0x207c0f482191181 0xd9c38180190433)) (q (w 0x8940ee8327176e 0x77c39f811d0b6e 0x192c0ba856d03b2 0x6645485710ae6) (w 0x6430f861d03e5 0x252c29683671152 0x224c2b885730c96 0x5d41938bb70412))))))) (q (q (q (q (q (q (w 0x660ee81df03b2 0x184430a82190e05 0x1cfc112811d0032 0x5d41938bb70b6e) (w 0x15b40ef864b06ce 0x15c40ee857303b2 0x24ec29c893c8033 0x7660e383f682eb)) (q (w 0x3941d58037014a 0x4cc01b860283bb 0x16f2099c0f101ca 0x4ca0efc1c70396) (w 0xeac5e5413389c2 0x77609981dd0032 0x774099818913bd 0x62401f81d88313))) (q (q (w 0x3941d581dd02ba 0x641e241338266 0x77600c84fe8313 0x283a0f9c01912bd) (w 0x6452b42098032 0x8fe00c89a88433 0x296a138c01914cd 0x6454843498032)) (q (w 0x5600c80148757 0x25a2005c0190015 0x6452843bf8032 0xfd600c88b6878b) (w 0x15221fbc0190a1d 0x64096440b8032 0xbce00c82f2825b 0x2d7a208c01913fd)))) (q (q (q (w 0x6423b44178032 0x10ae00c89588837 0x1192216c0191265 0x64629442f8032) (w 0x10e600c8c44886b 0x356a21dc01915c5 0x644cb44418032 0x112e00c8544888f)) (q (w 0x11e221ec0190879 0x6459e44538032 0x119600c8c3888bf 0x420a3c019028d) (w 0x645fa40118032 0x11d600c870888e3 0x33fa23bc0191631 0x6423344798032))) (q (q (w 0x11ae00c846a88cf 0x832013c019004d 0x644e1420d8032 0x123600c854288f7) (w 0x2f2a248c0190a2d 0x641c444938032 0x125600c8ce88713 0x1ca168c01905a1)) (q (w 0x6467740738032 0x2de00c80b6892f 0x4120a2c0190289 0x640ed41058032) (w 0x6600c82b883b7 0x362a080c0ff0201 0x2fc467942b9861e 0x115c3e0852d07fa))))) (q (q (q (q (w 0x126627785550aa2 0xd4a24ec51310b5 0xd141c744a186ce 0xd164208adf1586) (w 0x1296289861d10b5 0x129e13983670711 0x12a6188839306a6 0xd9c205892103a9)) (q (w 0x17541c48d770b26 0x37c0b741d58b7e 0xc4430888708817 0x233434786bb068a) (w 0x216c08586790dea 0x12921a2c8410c3a 0xe8c1cf89ef00ee 0xd161a2882a894b))) (q (q (w 0x18f40b744a5894a 0x31d421c8156895f 0x55e25284af1056 0xc44697826b0de9) (w 0x184442d88710216 0xa4442082390c3a 0x55c148834502ae 0x9ae0d18d2882af)) (q (w 0x18f41a181570426 0x10bc49a849c868b 0x28ec29480770976 0xe741cf84210926) (w 0x333c36044398746 0x10e419f816108d6 0x215c1a2882b073a 0x34bc378892d1932)))) (q (q (q (w 0x1fe430e885b0216 0x5bc1d0839f02ae 0x1bd446684a882af 0x21c41d1839f09a2) (w 0x14420885b0c22 0xcfe257882b0c3a 0x13bc3bb819710bd 0x1844438833f09ea)) (q (w 0x55c3d9861d10b6 0xa441c9884082af 0x115c2c985d904e6 0x1be439585550c62) (w 0x134437a86ed119a 0xcfe1d1839f09de 0x21040b386ed0779 0x65c237819d0eee))) (q (q (w 0x79c438833f10be 0x4f4249433f873e 0xe7c289817f00ee 0x1a3c08583a3073a) (w 0x1ecc0858d2f0dea 0x1d5219fc85b067e 0x20422b85931246 0x1c4422484430af2)) (q (w 0x42c69786f1125a 0x216c1d283a1073e 0x244a1a2c15710ca 0x110c2bc84570b26) (w 0xef6378892d0e22 0xe941d0839f1a5e 0xef221cc15710ca 0xef61d283a1073e)))))) (q (q (q (q (q (w 0x217c27781e710e1 0xe8c1de84d1032e 0x10e407f8777073e 0xcfc42b83450f66) (w 0xcfe0ab886510b6 0xcfa21cc2db10e1 0x127631e833f840a 0xb1c24e8dbf1055)) (q (w 0x36fa19fc157067e 0x339424b449d858e 0x16fc13985d50712 0xb6c1a6887104b6) (w 0x1eca12dc39d1056 0x124c3aa815f00fe 0x115c221885708e6 0x1dc1ce83a1073e))) (q (q (w 0x32644ba87b288e7 0x1dc23988ef10ae 0x1eca252c3a1073e 0x81442d810b145e) (w 0x89421085bd058e 0x1294224826110ae 0xaac38986e50742 0xbe412d82fd01ee)) (q (w 0x1aa4386872b0d76 0xe7c1d2857f0e2a 0x219419f87f903d2 0x9f43aa425b82ae) (w 0x16fc5fc89bb1082 0x11cc47742f984e6 0x1aa4372826100ee 0x7a42bf87150e26)))) (q (q (q (w 0x55c43283a5073e 0x1274102885a867f 0x259c03b87b30a26 0x55c1d1839f13de) (w 0x83443844738472 0x11cc14888410622 0x1fe411c847399ae 0x96c1ce843f067e)) (q (w 0xc442b38870867f 0x7fc148873f1082 0x8e40ab82f116a6 0x34bc24e820483ff) (w 0x1b84524857f05ee 0x7fc48984570886 0xe941d0839f077a 0x7fe0ab886504b6))) (q (q (w 0x1b9447d816b0885 0x15fc38a87130d52 0x215c0ff87f903d2 0xe941d0839f067e) (w 0x1dda0b5c15710ca 0xc4418a88410356 0xc3c0cc884085ef 0x1ecc3aa81930eee)) (q (w 0xe842248c990106 0x7a42bf87130dca 0x21941cf83a50ff2 0xe74106433f82ae) (w 0x21040ca8776877b 0xef44388311062a 0x1fc17c825e893b 0xef443882f70eaa))))) (q (q (q (q (w 0x1ecc38a86a90612 0x89442b8cd7093a 0x7a42bf833f02d6 0x21943fc839f074a) (w 0x215a17bc25b02ae 0x89417b81ff08e6 0x5ae12d839d02d6 0xa4467941ff85b6)) (q (w 0x7fc43883111082 0xe7423541ff84b6 0x10e20ffc85703fe 0x6543d942f78622) (w 0xc541028777068a 0x210416d863d10e2 0x20ac12d81ff05ee 0x32dc3aa41ff82d6))) (q (q (w 0x110c22484570106 0x15ba17cc3a1073e 0x1084223833f8e32 0x45c17c885708d6) (w 0x18f416d88410b7e 0x15fc38986e505ee 0x20ac0ff87f903d2 0xe741cf825b02d6)) (q (w 0x55e0ab8865074a 0x5ae29b82850a4d 0x8120abc15710d1 0x84c03941ff8c7a) (w 0xe8c1cf81528427 0x96e2108bec82a7 0xa160ab81cd1025 0xeec29b840d0855)))) (q (q (q (w 0xff430a8b3485ef 0x57c293886913e6 0x154431e852d1056 0xe7c26886ed0df2) (w 0xa140ab88130746 0x13bc30a887085f3 0xbe60ab881305f2 0x204c17c862110b5)) (q (w 0x21c217cc85f02ae 0x188430a885b02a6 0x21a20a9c1571026 0x18f441583459b7e) (w 0x1bbc0a943a3850a 0xe8c3fc8c990dc2 0xe841cf80f110ae 0x55c40982f90f66))) (q (q (w 0x187c14282c710be 0x204a0a9c1571026 0x1d5217cc1570c3e 0x894240836716ee) (w 0xbdc4f4856f1b1e 0xe7407888570b7e 0x185416381531082 0xb243fc82f9050a)) (q (w 0x54e43481571026 0x18f441587210689 0x55c409828502a6 0x354c0b081c482a7) (w 0x55e0fb82c3008a 0x175a09ac65d0269 0x3bc41d4285828e 0xd16538835c85f3)))))))) (q (q (q (q (q (q (q (w 0xe6217cc63d05f1 0x1874163439d8472 0x15442f086b0873f 0xc5407d83a191c6) (w 0x26604c818a8747 0xe7c19a43a5824e 0x1dc4ba8a8105b6 0x246411b845e873f)) (q (w 0x20ec2df85650e2e 0xf9c5b8815b073e 0x56e03b863d12ea 0xa4c5ec8c1b1329) (w 0x108463580810ea2 0x16fc30e85651232 0xe7e16d80770c7a 0x108422a84df0411))) (q (q (w 0x1ebc1cf8a808413 0x5921cfc63d02b6 0xb1a0b2c529168a 0x342c21080731496) (w 0xef603b863d023a 0xf521cfc15b073e 0x1dc3ed86f716ea 0x16c42918398881b)) (q (w 0xeec1ee82d309ca 0x16fc51543bb99d6 0x10447c811d1ad6 0xeec11f841709ca) (w 0x184c310841f00ee 0x33ac206861d058e 0x56c1d48421073e 0x8445fc81b68777)))) (q (q (q (w 0x10e602189a703fa 0x13452a8af30015 0x1dc08e8b8d0872 0x7ae0f58bea809b) (w 0x16c40268b230022 0x136c26c82ed1672 0x10341dd844103ba 0xea40ad807719d6)) (q (w 0x184c3108421083e 0xe7c30e82c7179a 0x241ce843885db 0x5c4193439d80ee) (w 0x2e3406381b70536 0x8020b8c07500ee 0x474100c8f91646 0xfd4207839d02e2))) (q (q (w 0x56c03b84e503ba 0x14dc29086210842 0x14fc28e83a903e6 0x18741638bcd05da) (w 0x322a14dc41f073e 0xd9c46081e90d8e 0x26441b2835f044a 0x9cc15280250276)) (q (w 0x29fc0b880c70356 0x244c100811d171a 0xf7420283ff0806 0x14ec03a829b09b6) (w 0x148429b853f03e6 0xb1c3108bcd05da 0xe7c0ad80770c3a 0x1d6210841f0752))))) (q (q (q (q (w 0x2dd45f681fb058d 0x132100c04511f2 0x3422081dd07ea 0x4ec21c404d8c42) (w 0x139424d80f50836 0x5a412a80c7009a 0x7f40eb821104ca 0x16d45e68621134e)) (q (w 0x2e3400682c7153e 0x80408e815b135a 0x1dc1cf80751406 0x13630e80330082) (w 0x3426f83dd0821 0x62424d8410818f 0x2a7c0638043009e 0x34026861d058e))) (q (q (w 0x4740ad89ad171a 0xe7c03a8a030402 0xe9c68b404d80ee 0x72c37b80910fb6) (w 0x280c100811d009a 0x1dc0ad839f00ea 0x1d650181de809b 0x7143ed88f907a9)) (q (w 0x16da063c0770dee 0x44451541c586c6 0xdec21d84dd09c6 0x2324088cb8d03e6) (w 0x33ac0b08bcd038a 0x58416b811d0aca 0x1d420f8421018e 0x1f6a03ac04d16da)))) (q (q (q (w 0x1141d387fb0122 0x1dc03a80170f6a 0x28cc0e38398808b 0x114094812102be) (w 0x13ec1d14045809a 0x334c2968d3700eb 0x149c2ad858f0f5e 0x38409181210226)) (q (w 0xb6c6a787d10946 0x13402280e18c7a 0x88c0f5800a808b 0x184c19e861d0b4a) (w 0x3140d8848108fa 0x34087855d15ce 0x48e50582648227 0x240918b15036d))) (q (q (w 0x3e408e8b8d0226 0x46c03b803f13be 0x4ac0938031007a 0xf60aa8045009a) (w 0xf601e85210055 0x115c23f8afb0f81 0x14f40f98a1f02e2 0x3407b852d0a6e)) (q (w 0x4745c6811b0062 0xfc4ef812701f2 0x4f403b804d008a 0xc601e823502aa) (w 0xc432784e11611 0xc6026803d06b2 0x149a01ec41b0ab9 0x44e026803109c2)))))) (q (q (q (q (q (w 0x241cc85b11439 0x114018804d0256 0x192c57a835e8253 0xe6430982350222) (w 0xfc4ef812b0012 0xf0c07c811d00ee 0x44c0188a73001a 0x4a40268045024e)) (q (w 0x197415a83828063 0x1d2088c153027e 0xf2089c1530daa 0x44c4198537021e) (w 0x6243a883ef0222 0xf0c5398081010e 0x1ebc6698c6b0f26 0x20d406f8ba90b1e))) (q (q (w 0xc416d8d4f0f9e 0x49c01f811b13be 0x114006801b0256 0xc603b863d009a) (w 0x109c1de823b0055 0x1d7c1d0403d8062 0x14dc2c783151a6e 0x241c07b8cd30a5a)) (q (w 0x5740ad81190b42 0x18f416d8d4f007a 0x2bfa01ec03100ee 0xf411e81631336) (w 0x18d2018c031084e 0x2cc4008403d95ea 0xfe11c8b2317a2 0xe4a01ec03d12e1)))) (q (q (q (w 0x362434f4045964e 0x1141f987c11046 0x1874309803d004a 0x108415e403d8c42) (w 0x1363588a76808b 0x3c004818f17c9 0x194a087c11f0296 0x2260a9808f0112)) (q (w 0xb4a047c415169d 0x32a43f141118b62 0xfa089c1bd0386 0x23a45618077027a) (w 0xa3c33586568233 0x13208dc897099a 0x1364118785051e 0x14b429b891f112d))) (q (q (w 0x198430e88088253 0x9d416c81e08257 0x362401886b4827f 0x2a020a5c11d1046) (w 0x584558415b82c2 0x21c046813482e3 0x4a4479887d158e 0xb6c37786f91166)) (q (w 0x42c56186890d0a 0x1f9c06482051116 0x1f040b080e9027a 0x56c0b8882302b2) (w 0x257443e408782a6 0x222a046c12911e6 0xb6c459808d040a 0x21c0c086850df2))))) (q (q (q (q (w 0x1f040b080e9027a 0x5c441188ab02b2 0x584540816f02b6 0x23613989cc810f) (w 0x32613d80871979 0x3243d189e71535 0x21c293852d112e 0x42c459883b04f6)) (q (w 0x156c102888b0f82 0x1e12064c27b010e 0x2e743ff8077167e 0x105451d816f158e) (w 0x222c043827b0a56 0x1be437686df040a 0x21c293852d123e 0x324459888b04f6))) (q (q (w 0xb6c4118205112e 0x9ec04385270a6e 0x2a241d740c9839a 0x32400b80090442) (w 0x3c043827b0a56 0x322074ca810193 0x21c07482bb042e 0x56618f8b3a826b)) (q (w 0x89436284a106e5 0x208c0ac814b0256 0x22cc064861d058e 0x2c0a095c0870c26) (w 0x4ac428807180e2 0xb0429582bb0556 0x4ae074808701d6 0x2be42db85671165)))) (q (q (q (w 0x2cec11c83670c8e 0xfdc029414b8a5a 0x27ac57c87851166 0xdcc1d88367199a) (w 0x16c432541599046 0x10cc155815906aa 0x156c44b852d0a56 0x4746b7876310a2)) (q (w 0x1444b88510296 0x21f4095888b0ab6 0x14b44118415026a 0x283416082bb0a56) (w 0x3745b680eb01d2 0x21c00780170012 0x115c241412b8192 0x18e423284130f0a))) (q (q (w 0x362446082730446 0x208c1f68ac70406 0x47430a86110b46 0x208a09ac2251116) (w 0x22cc0a5caf907ca 0xd9c6668057026a 0xd941af8c7f046a 0x214420b80091116)) (q (w 0x156c44b8d6f0ec6 0xb5c08e8a0d0a5a 0x21f42958415002e 0xf202bc0871476) (w 0x16c41b38b251592 0xd941af88b3044a 0x188401886131432 0x21446b7876300ae))))))) (q (q (q (q (q (q (w 0x225c296853b082a 0x14ac20b887d00e2 0x32451d855b141a 0x4ac00b82d7023a) (w 0x185408d403d810e 0x14740a588b300b2 0x24615854d06ce 0x624251888b0192)) (q (w 0x21c5398017093e 0x1c629b8c2a80af 0x225c02b852d1855 0x31fc11a8ccd00e2) (w 0x2144095836506be 0x21c01e84a3000a 0x3a404382d6807b 0x2c4249405781d6))) (q (q (w 0x21c00780170012 0x191401e405780ae 0x3ac02b8a871992 0x124c1fc8a7480af) (w 0x25d2038c48f002e 0xf6c66440a18142 0x5c0048c130842 0x1f02074c087001e)) (q (w 0x5c23380a100e2 0x222c24f80e5010e 0x15c07488230946 0x21c51d80c91502) (w 0x1e14187804c80af 0x35bc319876300a6 0x142ad8851112e 0x14b426280b9043e)))) (q (q (q (w 0x3240438a0d046a 0xaac411805710fa 0x3c00b8b6d01ba 0xaec09580eb0012) (w 0x14ac20a888b023a 0x2400b800f1826 0x136043836101d6 0x33ac262861315e9)) (q (w 0x14c59d804c80a7 0x21c1af80870256 0x134180803c809b 0x187c4554053810e) (w 0x3f43f6866f1046 0x62420a80590f0a 0x47444582df0a52 0x36dc5ce405985ae))) (q (q (w 0x1dc11284151b12 0x28bc54286110c2a 0x128c445805716fe 0x127c01e821f0c8a) (w 0x21c16b811d00a6 0x1c602680c906f6 0x333403880590f81 0xdec322821f10a2)) (q (w 0x5c01e837906fa 0x15c43e80c9010e 0x127c251804d06ce 0xc04095403d80a6) (w 0x21c026803d01d6 0x1360648a81007b 0x23a2029c1e90201 0x13aa02cc3531176))))) (q (q (q (q (w 0x54c32d407182a6 0x2860a986d2810f 0x194a05cc15312d5 0x54c08340c982a6) (w 0x3a60a983ce81cb 0x17a014c1530051 0x54c492405f82a6 0xb60a9802c81fb)) (q (w 0x342023c153008d 0x54c09740d182a6 0x29e0538706820f 0xbda023c569008d) (w 0x13c45c8411b81b2 0x4be119814c8257 0x4d60858d9b1585 0x9a0a5c229004d))) (q (q (w 0x108c15e861d058e 0x14ac1d9814a82a7 0x52e211800f02a6 0x1ac211802b1879) (w 0x3502015c14b00ca 0xcbc0a5816302ba 0x108c0a5802b00d6 0xac035832e82a7)) (q (w 0x1042035c14b0846 0x4f40acc135091e 0x54c22a83c71172 0x108c0788a4b0046) (w 0x4c015814b00ca 0x52c0b1806b0b1e 0x3324518402b81e2 0x2d1401581cb0056)))) (q (q (q (w 0x1ae0e0852680cb 0xfaa0a5c3110bc5 0x26c6b9415396c2 0x5c625c826e82b7) (w 0x5b20dbc2f90399 0x37c4f983fd166a 0x73430a81b70a6e 0x2a0b6c0a90012)) (q (w 0x10646ab848d068a 0x94c00541b783ee 0xdc0db8429178a 0x8e4134809b0592) (w 0xcc20e0c1f702da 0x18840b885371626 0x10a40e083070c2a 0x8e40e68269036e))) (q (q (w 0xdc04d80ad02da 0x26e0fb80090592 0x5b632785bf05f1 0x5b41c583fd05f1) (w 0x23e45e480df0592 0x73429b81f70136 0x134c63685508137 0x1b0c36486ed0dfa)) (q (w 0x135401080d082db 0x199437981390196 0x3ec56f86b90cfa 0x333c21080648043) (w 0xea40e589188197 0x367a068c1c70e0e 0x23aa09cc93d0a7e 0x5d451941b789de)))))) (q (q (q (q (q (w 0x70648c870682eb 0x70e3c28ac702cd 0x2cca0e2c23b16f5 0x273c3b941df87fa) (w 0x11420f0c83f0ebe 0x317408e41eb88ce 0x806149811c83ef 0x472101c4c90275)) (q (w 0xddc08e4211850e 0x12dc2ef86f8842f 0x41c541421f94ee 0x1d418a80210706) (w 0x35043e788350986 0x18f469b8c6b0b1e 0x17e02f8a8e8043 0x47203ac53f0f39))) (q (q (w 0xfc08e41078232 0x1bbc0a584d2807f 0x4720a5c8d50cc2 0x22ec024422197da) (w 0x13438340498232 0x5c1d481c08233 0x69e14381a6802f 0x6f60df81bd04c1)) (q (w 0x6fe10583870f79 0x205a0e0c2930509 0x368a105c10b0542 0x23a20dbc461036e) (w 0xd9c046422389ee 0x8e62968a10811b 0x1b0c3a886851b45 0x94e102822a8477)))) (q (q (q (w 0x12a440b42558216 0xda2137c8451102 0x21c03786bd06d6 0xf24628406f8192) (w 0x14145db40c98a0a 0x29e05680a6850f 0x105a14dc1670ee9 0x35dc0c48497097a)) (q (w 0xb4a150c3370712 0x118424585530a5a 0x31ac69b832500c2 0x7cc1fe42a58b7e) (w 0x1bf456d83fc856b 0x2c6c0d186c916e6 0x1bf415242bd8952 0x118425482bd0d92))) (q (q (w 0x20fc40788330ea2 0xa9631e861f105e 0xff46c18ce316e5 0x16fc0d182f503e6) (w 0x18f415282bd905a 0xa960b7863d1076 0x7cc06542c181e2 0x42c0a542d788d6)) (q (w 0x13bc48f86fb0b1e 0x52e296861d0456 0x5e40a580df02c9 0x353c69b802b0842) (w 0x33dc0b782a50582 0xaf411d414b82de 0x20bc407810b0952 0x187c30e8d4f0456))))) (q (q (q (q (w 0x8ee0b78a810c7a 0x12542948aeb02c9 0xac21081750a6e 0x112c2168ab8854b) (w 0xaf42058164857b 0x5d411d84210056 0x5bc67b81790296 0xf64236844e8297)) (q (w 0xaf65908a428477 0x20c40408461169d 0x7e40ad86210ea2 0x20fc419880f0176) (w 0x16d420a863d105e 0x52c16385bf066a 0x2ea41db838a82b7 0xe244f081470a42))) (q (q (w 0x4142df8cf30542 0x20468041f98272 0x37c0fc82930ea2 0x20cc25486c30dbe) (w 0x2a7c0bc882f107e 0xcd40e2815b0346 0xb1c2df85b5082a 0x275a0adc63d0296)) (q (w 0x56e0ad814b058e 0x4f40a183290a51 0x56e0ad883a83f3 0xf1c1158d4d0e99) (w 0x3b44ef89ad0822 0xac02b80a70e0e 0x18f40ad40578842 0x56e1d5813a814f)))) (q (q (q (w 0xe2a152c1450549 0x339c6c78a59089a 0xf9c54082c18236 0x29e053814b01be) (w 0x33da16cc28d176d 0xed41e040a7814e 0x1d629b807485bf 0x12a2176c0a70399)) (q (w 0xbde08584ef02da 0x9b453983c50855 0xbdc419855b0a6e 0x203c115883f1466) (w 0x29c10282ed1076 0x35dc17942f7827a 0x9346ac42f994e6 0x9362df89f30c9e))) (q (q (w 0xdbc3c88255140d 0xa4c4fa891a8603 0x9341058273051a 0x1414115842105f2) (w 0x32f41e4852900d6 0xc1e51981790a7e 0x1bd446683531045 0xc7e21084ef15e2)) (q (w 0x82c545801d1035 0x8ac459831f0842 0xc1c294806b091e 0xbb4180853f197a) (w 0xbdc0a1834f0696 0x29c0a58179027a 0x1be03c806e80d7 0x35ea03cc5bf067d))))))))) (q (q (q (q (q (q (q (q (w 0xa4c1c4899503aa 0x9fa149c1a30b7e 0x93429242f794ca 0xa140f9827116d2) (w 0x16fc08b8d7719e6 0x1a3401687a684e3 0xbdc29685370a7e 0x814115810b12ba)) (q (w 0x229c053806b0302 0x20fc0a588af0fde 0x472016c2ed104e 0x24416a83018382) (w 0x4e42df8117005a 0xb621f8179014e 0xac440d801d0581 0x4e4254820b1042))) (q (q (w 0x1a24377843f02f2 0x1a1436182050456 0x94a183c14b014e 0x5fc21f80a70416) (w 0xbb4035802d060e 0x11ac03c8a74805b 0x52c0bc813904de 0x82c23588ee80f3)) (q (w 0x5e409c82050456 0x5fc0c0807704df 0xb403c86c30d0a 0xb6176806b014e) (w 0xac445540799166 0xc4417b883a860f 0x82c03c831f9046 0x1ac21f82050456)))) (q (q (q (w 0x1e601680a705da 0xbda193c0770fc9 0x205c41787fd0416 0x115c065420b814e) (w 0x32e48f87f50a5a 0x119a17bc4630549 0x23bc32a874f016e 0x1a3c0c0807700de)) (q (w 0x206c0658701119a 0x203c40e87cb05ee 0xc7c084810b0206 0x814115820b0842) (w 0x1ac0a580791166 0x5e4053813905da 0xb3c215402d805a 0x11ac38c815280d7))) (q (q (w 0x108410285bf05ae 0x5fc09e865680df 0x93428282d880f3 0x6fc17c8cbd0a7e) (w 0x4f40a187951086 0xac412941099052 0x9bc0bf86890dde 0x213c42a810905da)) (q (w 0x212405380670296 0xb4428802d108a 0x2dc10286548213 0x2de03388430842) (w 0xd424781351021 0xd0466488f30456 0x2dc2178467086e 0x277c477813d078e))))) (q (q (q (q (w 0x5e401584210926 0x29c08480671086 0xb0201ac14b005a 0xb7c29b8ce7050e) (w 0x29c016814b1086 0xb60168851006a 0x16fc1998117028d 0x1aa40de8028806b)) (q (w 0x29e16d802c80cf 0x2de2df845319e5 0x4262df8a9f13c1 0xc545cd80811255) (w 0x20bc0d787730986 0x1874115863d107e 0xb6c0b782c90b1e 0x8aa0a9cd37026b))) (q (q (w 0xc920dec10b0c3a 0x6dc0108cd30356 0xb2430e822b1062 0x6f431e883f02f2) (w 0x5bc635813502a6 0x5bc164858f05b6 0x34dc19682a48043 0x239c03c413587ce)) (q (w 0xce421080cb00f3 0x5e409a41539a9e 0x54a09ac61d0042 0x187411581350a9a) (w 0x163c16d8021037a 0x1e2010c16f0592 0x1e621080cb09de 0x4d616a80811a79)))) (q (q (q (w 0x28c0be834d09f1 0x11545a18b4082a7 0xe14153864c82fb 0x5e45cb853f197a) (w 0x21f20dbc63d027a 0x22ac45980570562 0x2b0c34486ef0272 0x5e4102822b0216)) (q (w 0x208c44b82db0042 0x15e164863d036e 0x22bc43d86ef060d 0x28ac4748d990d12) (w 0x1e40fc41b782f2 0x81411581b70842 0xd4412a834f05b6 0x124c50f41b78c7a))) (q (q (w 0x6dc44a8d9900ee 0xd3c1a882551466 0x6de31e8179027a 0x54a0dec63d04a9) (w 0xc1c64541f99456 0x1bbc0bc81f91926 0x54a0fcc17f0d12 0x22bc649857f064e)) (q (w 0x7e403980790abe 0xb6c08e81ff0456 0x225c0bf86891492 0x47416481b7037a) (w 0xb24411802100ae 0x54e1c281da80af 0x6de16483950529 0x70417c8ba90165)))))) (q (q (q (q (q (w 0x45c09c890b0032 0x76c0a98bd90702 0x2b8414881790b7e 0x1ba0a9c2db0042) (w 0x840a981790272 0x314209cc0570c7a 0xa7414b8d07003e 0x6f62df826b04e2)) (q (w 0x15c09c8cdb0c7a 0x8409c8cdb00de 0x42202bc0570c7a 0x76c0e0849701e6) (w 0x4e62df81170522 0xbfc17e82cd01d1 0x17602e81e90116 0x1f440a283d71771))) (q (q (w 0x59413b8aa103e6 0xb1c06f84250842 0x8ac102808b905a 0x840bc80f70216) (w 0x37e02b82c9101e 0x8ac045827701c1 0x5e4163842500f2 0x94a045c2db107e)) (q (w 0x20cc06f808b00f2 0x8402b82db107e 0x37e02b883a8117 0x1c52070c2c700e5) (w 0x8ac2bd80451566 0x11603980790abe 0x1aec0bf805d0305 0x384022405d8d1e)))) (q (q (q (w 0x7a416d883f1066 0x203a022c839023a 0x38402b82c904aa 0x1552074c0210116) (w 0x198422b82fd0c4e 0x60c13986890bb2 0x17fc3a8807f0cce 0x11402e85930e02)) (q (w 0x47407081e901d2 0x203c01088390116 0xb6c41f88330592 0x422022c0df00ae) (w 0xb1c19a82910356 0x1dcc195805d85b6 0xb24407802101f6 0x1fe02b804501be))) (q (q (w 0x10546798457169d 0x24643af82910062 0xb1c02e8335036e 0x17641782db1066) (w 0x15c06f804502a6 0xc15b408b8042 0x1a7435582ff045a 0xc4c34486590cc2)) (q (w 0x32c42be8243061a 0x7a46858caf1292 0x1fc02e808b023a 0x20d40bc8045105e) (w 0x203c01088390f9e 0x15c16d883f0592 0x81417b400381be 0x15e0d78002808b))))) (q (q (q (q (w 0xc16482051619 0x84022405d82f2 0xc0ba883b0c7a 0x7fc41d404582f2) (w 0x22e0d4800280ff 0x1d44ae808101a9 0x840a18b951332 0x22c0bc80030a9a)) (q (w 0x257409a894e80eb 0x14dc0d888ab0796 0x8ac03a805710fa 0x17416d802100fe) (w 0x114001883b0c7a 0x5a022c2c91046 0x11d200bc00d0026 0x8fc22b8c6b0062))) (q (q (w 0x24642ae82a5036e 0xd1c1f3811b020a 0x840bc82c70a6e 0x8616d80450006) (w 0x14dc2df814900d5 0xc0d7820500af 0xe01082db008a 0xc1d683a91231)) (q (w 0x118c0a24003808a 0x16fc38c8a748043 0xeca022c46b05ae 0x176007815d084e) (w 0x4dc17d80cf08d1 0x1aec029406b895a 0x4e40de40758dea 0x20600187c080ff)))) (q (q (q (w 0xa5403980af0411 0x6543e04073858e 0x61c4ef408b8006 0x3fc3ff8657078e) (w 0x1be437687850842 0x814606822b0aaa 0x22e0458a810102 0x20340268ccf0e0d)) (q (w 0xb6c040808b08ae 0x33e1e5805e8117 0xc5407f806b137d 0x33c4b28783115e) (w 0x1c3446a887d0226 0x1bec33f86bb0dda 0x30342aa87010df2 0x65416482050456))) (q (q (w 0x22c04081990e72 0x2a040b782db1502 0x1bc03f406b912e 0xc3d787b50c7a) (w 0x350460c408b80d6 0xfea045c0030116 0x35dc5ec80190e5e 0x76c148838119e6)) (q (w 0xe5c24b401984d6 0x6416380f30f7a 0x68c2df88f501ab 0x37e045819900d6) (w 0x14b42fd863d03c1 0x314468383fd0f7a 0x68c1ca8d150032 0x37c0b78199032a))))))) (q (q (q (q (q (q (w 0x35200cc08b00d6 0x1eec0cc88610346 0x12bc419408b8006 0x6603580190116) (w 0x24e2010c2050041 0x4e1d680130752 0x1ae00c819d0101 0x1ed2029c0530f09)) (q (w 0x18f416f4081833a 0x1ebc0d18ce71762 0x64035819d0006 0xb6c00c80030102) (w 0x20612b81fc80d7 0x472045c2310239 0x7ec08e40ad815a 0x2a6054811c81ab))) (q (q (w 0x2c205ac2570169 0x9a408e40b184ae 0x386146811c81bf 0xa8a074c2910239) (w 0x27c08e40fb84ae 0x2be057811c813f 0x47207fc2630239 0x95c4d241138516)) (q (w 0x4de5ba811c826b 0x47209ccb570239 0x2fc408e414395c2 0x54e5e2811c8293) (w 0x4720aecc830239 0x31c408e416598fa 0x5e612b8d0882eb 0x4720c3c2570669)))) (q (q (q (w 0x95c13541959aae 0x6a612b8c32833b 0x4720d5c2c30239 0x4408e4095812a) (w 0x6be5e7811c8023 0x4720d8c2670239 0x3bc08e404b8096 0x6de39f811c81df)) (q (w 0x4720decdbf0239 0x17bc08e41c18e2e 0x7866c3811c83b7 0x4720fcc97d0239) (w 0x123408e41fb90d6 0x7fe248811c83fb 0x472030c25700c1 0x100408e420987a2))) (q (q (w 0x3e607c811c8417 0x472107c20f0239 0x69c08e406d80da 0x1e003811c834f) (w 0x472118c2330239 0x126408e412f825e 0x8fe12d811c8467 0x43a0abc1570239)) (q (w 0x31bc08e410f84ae 0x7160e2811c84a7 0x47204dc09b0239 0x95c13840498092) (w 0x84e12b821284ab 0x472126c2570499 0x95c15e425b8526 0x4760be811c84af))))) (q (q (q (q (w 0x5a052c0a51879 0x1144114017875a 0x64164881502fb 0x208c31e807e84c7) (w 0x6440a8263101e 0x9b424a40198592 0x6403580da80ff 0x1f02001c2c90006)) (q (w 0x350200cc003005a 0x752035c003005a 0x36e3da81bf0292 0x8a0a4c7b50089) (w 0x1bf43dd82050466 0x6403584a90d92 0xb43e287b105e2 0x1c8c01141bf8006))) (q (q (w 0x6fc0ce82050abe 0xbc425486c30e1a 0x1ac0a487b70f62 0xb43e287bf0032) (w 0x23142aa40198006 0x1040c6818f1882 0x1be41c982730d42 0xbc403940418d86)) (q (w 0xc67b40738032 0x1b7c0188d008293 0x12a412d86c30ea2 0xc419883f105e) (w 0xa5448c8415002e 0x52417882c7030e 0x1ce31e8a8100e6 0x23620a4c00310a1)))) (q (q (q (w 0x277c37c8411078e 0x13bc21080cb01da 0xac01187070156 0x1cc178804d040a) (w 0x22cc44b80190026 0x10439b87a28027 0x70c37a86ed119a 0x8c06787390326)) (q (w 0x1c1c05483cd040a 0x1f9c02688ab10fa 0x524188883b112e 0xbc4003801300e6) (w 0x1dc12c40418032 0x260438f827b167e 0x10602088b28197 0x22ac02989470385))) (q (q (w 0x8c06787390326 0x22ac3f383cd040a 0x1cc00c887d05e2 0x22cc44b80410026) (w 0x10600b806e8027 0x33ca029c0730026 0x17c22b84610ede 0x21244228d6709de)) (q (w 0x61e00187d3109e 0x63e27786d70fe9 0x1ef4172817700a1 0x70408a85250822) (w 0x24643f0822901e6 0x110c03b8415167e 0xf2c28c8017171e 0x34a079c2050046)))))) (q (q (q (q (q (w 0x244c3ab80710b26 0x1dfc079845708b6 0x21dc3ae83cb02ce 0x1bf40c78891112a) (w 0x1b2436f86ed0e1a 0xc44254825b0d86 0x16fc0018053030e 0x8140118007002e)) (q (w 0xbc403980190026 0xba402881f280e3 0x441fe801f0342 0x32c05481c1022a) (w 0x1d9c23080cf0f12 0x10444081170602 0x1c444d87ef115e 0x1c10280230a32))) (q (q (w 0x68c039801905e2 0x6600980170b7e 0x247c04484ab0171 0x117412f807d0e82) (w 0x1aec37986fd08b2 0x1c5438980cf0d52 0x94011872309de 0x104422825504e6)) (q (w 0x213c42a884903d2 0xc41487d31096 0x157c00b807305e2 0x7e0098019033a) (w 0x21da038c0730409 0x8c0c788950e46 0x1c3437e805300e2 0x12a418886c30d92)))) (q (q (q (w 0x6742af85bf05e2 0x14e00f80130032 0x8c3c787150e45 0x220412a820504e6) (w 0x14c41f88af0082 0x5c03982f1003e 0x4c00c819d0abe 0x1f0406d82c08027)) (q (w 0x1ec43da80131a82 0xb0200cc003005a 0x1f040ce82df0192 0x1ed40098d410a6e) (w 0x66001802d0032 0x357a00fcd670535 0x118c07688f304da 0x18f4102863d0a6e))) (q (q (w 0x4c00c80af1076 0x70c27a89fa8083 0x8c18885370f0a 0x65c41d863d040a) (w 0x6417881490082 0xd3441d40418026 0x23840f488fb033e 0x14e18883930d86)) (q (w 0x2902038c07f11e5 0x22ac0a480530336 0x10600980190082 0x5c029c1910581) (w 0x6400980030082 0x21cc02988b30033 0xb400980190f8a 0x11a009c2db0006))))) (q (q (q (q (w 0x249c0c7401989d2 0x12a2023c0230083 0x187402340418082 0x7bc17885bf0952) (w 0xbc4419883f1052 0x18f454080030026 0x14e21083b2808f 0x68c19983fd176d)) (q (w 0x14dc67385d280e7 0x2a040d185bf0322 0x4c0a587af008e 0x4a023c63d0006) (w 0x4e16d804702de 0x4c19d8003014d 0x1eb203ec0f1008f 0x4c2c7407f814e))) (q (q (w 0x3c400988228113 0x20542c7806e814f 0x29e07880a70026 0x29c03e80890425) (w 0x8ec058407d81e2 0x108403281f301da 0x1fa032c0170056 0xc035807f8c2a)) (q (w 0x7343d6406b8026 0x1ac0098003005a 0xb6009800300fe 0x208a025c0130095) (w 0x2d1a035c0131562 0x2dac068407f835a 0x261c0fb80951a62 0xb404f86a10112)))) (q (q (q (w 0x62a04ac06b0402 0x34c40708011046e 0x27a40e2810901fe 0x1f40a185bf1232) (w 0x1f8204fc06b005a 0xb1c04f40a78176 0x12e01680950096 0x12c163819d00d5)) (q (w 0x2560508b2a8097 0x12e044861f0095 0xb0204fc1910059 0x224001809f0c3e) (w 0x12e16d804b00d6 0x53c29f824d0a4d 0x11c025802d00d6 0x314411c88de805b))) (q (q (w 0x67401a82730532 0x11843a782550b7e 0x8ac4b083cb00be 0x205c3e5806b040a) (w 0xdb440d804700fa 0xc408802d0f22 0xb60258013101e 0xb400e82c100d5)) (q (w 0xe00980031042 0xe001804b0399 0xb6c001804b02dd 0x2ec16d88728007) (w 0xc0098815001a 0x205430f800310c2 0xc06c80030026 0x360cd80b48007)))))))) (q (q (q (q (q (q (w 0x48a009c3430005 0x2c54073801d8a42 0x2144016c0031606 0xc34082c70b7a) (w 0xc1028004806b 0x3bc01a8851008f 0xc436540358006 0x4f40ba802304e6)) (q (w 0x1f0450c83990092 0xe343408823007a 0x72a01ec0350006 0x4741708221015a) (w 0xc340820b0842 0x2864024888a8097 0xe3441182050f82 0xd601e80350006))) (q (q (w 0x12a01ec00301de 0x108411082c7039a 0x41c3db40498006 0xe62025c003102e) (w 0x8ba00ec003003a 0xc00e8b5901d6 0x31c0d88010803b 0x110c224873900ee)) (q (w 0x5fa008c0030d02 0x441e58c7315ae 0x1b0c34286df0096 0x4f40b082730722) (w 0xd941b3837b03f6 0x8c428801d06ba 0x6bc20a802d0c26 0xb1c0db81ab0b7a)))) (q (q (q (w 0xc024803d0d02 0x440f3803c8023 0x1942008c03d0c2a 0x5a429f8cbd0b62) (w 0xc0aa837f1106 0x12e15d8002807b 0xa02fc1e50005 0x8d4001406b86f6)) (q (w 0x22611e800280fb 0xa04fc6810005 0x58400140a182c6 0x2be0aa8002815b) (w 0xa058c15f0005 0xd8400140b986ba 0x31e1af80028177 0xa064c37f0005))) (q (q (w 0x4c11640cb86ca 0x34e1bc8002819f 0xa06cc2ad0005 0xd6400140db86fa) (w 0x3ae57f800281cf 0xa079c0130d25 0x2b9c00140ff85c2 0x4265818002820f)) (q (w 0xa08ecbf90005 0xc7400141238636 0x52633980028287 0xa0a5cbff0005) (w 0x26cc001414f966e 0x57e21a800282ab 0xa0b0ca610005 0x2ef400141639896))))) (q (q (q (q (w 0x5de31a800282d3 0xa0c3cc7f0005 0x594001415d82ba 0x64658a800282cb) (w 0xa0bac1750005 0x304c001419d8352 0x68669a8002833f 0xa0d4c35b0005)) (q (w 0x2c1c00141ab86e6 0x6c63678002835f 0xa098c1310005 0x368400141bf947a) (w 0x3be07780028383 0xa0e1c3030005 0x6f400141b7836e 0x7165ad8002837b))) (q (q (w 0xa0eac2170005 0x7e400141e58502 0x7de1dc800283df 0xa0fcc8fd0005) (w 0x7f400141fb83f6 0x82e1cc800283fb 0xa109c3050005 0x2a3400142178442)) (q (w 0x4e00980cc8443 0xa066c3b10005 0x25c4001422b87c2 0x8261048002845b) (w 0xa117c2d10005 0x1400140f981f2 0x83e1078002800b 0xa119cb310005)))) (q (q (q (w 0x28bc001406d80da 0x8de1448002846b 0xa11cc2830005 0x8c400141a7834e) (w 0x4be09780028463 0xa0a6c14d0005 0x8fc00141b5836a 0x55e0ab80028477)) (q (w 0xa11ecd450005 0xfc001423f9106 0x8fc29f80bc8007 0x268c440403f8192) (w 0x258427787c5115e 0x6f205ec02315e2 0x27a211fc011058e 0x2b0c3d841f983f2))) (q (q (w 0x233434783911022 0x7ec07081f8849b 0x6820fdc0b90196 0x82468781610452) (w 0x4b406f86b303e2 0x7ec02f80d903fe 0x27c00881a7047e 0x4b60358bb681b3)) (q (w 0x6a40fe82c702ad 0x2e20abc09f0262 0x5d4108815f03f2 0x55e04f819502ae) (w 0x1c7a008c0d90022 0x1dc00140a7814e 0x3660bf8183027a 0x36e00a80db02b9)))))) (q (q (q (q (q (w 0x57600882310529 0x1c10480a90005 0x440ae80b1000f 0x57600981668153) (w 0x2a6054815701dd 0xfc40db86470a4d 0x4c40d78233058e 0x1e058809f000e)) (q (w 0xfc0a740118022 0x2a430a8010807f 0x2a6163823a8023 0x27c10584a30ab5) (w 0x14a2077c011052a 0x4c2088c5370222 0x3be077801102d6 0xd5c13282dd0735))) (q (q (w 0x17e02f818682af 0x714687803709c9 0x31424382a907fe 0xb414a84410aba) (w 0x16f40248011037a 0xb1c0db82511716 0x16f40ba85210a46 0x27c07780ad058e)) (q (w 0x86c10a80de805b 0x2e40428a7881bf 0x5246be82b2810b 0x35d434281e30d86) (w 0x30e12380c301b2 0x173c2ae83ab0365 0x2bc2de81b70a42 0x5d410080e919b2)))) (q (q (q (w 0xcc0a440d9813e 0x9fc4084033805e 0x1daa061c2470186 0x1eb43e28c7302ce) (w 0x56c37a807b0186 0xba41b38033049a 0x72c62880b901f2 0x38406c81650492)) (q (w 0x5d466c827301d2 0x3bc09e80a1015a 0x8c0d3809f0092 0xb40088035040a) (w 0x6da01ac1a5005b 0x27c09885bd003a 0x54c31d401d858e 0x31424384090552))) (q (q (w 0x944042855d0c86 0x6dc35985210692 0x2b404f85bd1716 0xd401680110152) (w 0x7406c801d058e 0xb40f382c70022 0x7e00f8854803b 0x278a003c0070039)) (q (w 0x4c40d4823d058e 0x1c008809b0006 0xc8c365401d813e 0x9cc30a8c3b035a) (w 0x73c3ea81370166 0x1bdc20681d103a6 0xb2405680a102ea 0x27c00380110136))))) (q (q (q (q (w 0x1e00e813d0092 0x14dc2ad849f05a5 0x1c058801c8023 0x21441a988b2800f) (w 0x75400a401d9046 0x1c12982330416 0x56c0d94015813e 0x44c509841d0372)) (q (w 0x36c09c815301be 0xc00a80070192 0x38c06e8233035e 0x5bc098809f0416) (w 0x30041c74003800e 0xb61888222802b 0x2b405081cb042d 0xc00381e10842))) (q (q (w 0x1643ea4035813e 0x18740da83670046 0x1f3437b81c90172 0x27c003871f081a) (w 0x12600180a1015a 0x206c3dd80591091 0x56a042c7390fea 0x6cc32482d30992)) (q (w 0x14dc0b885250b5a 0x8c1268701010a 0x6ac2c8861d06ce 0xaa42148153043a) (w 0x4f40da80cd03de 0x5d413980ad015e 0xcc07c820f0006 0xfa401d806d00ee)))) (q (q (w 0x124003809f01aa 0x7046284033806a 0x5d410889e90b7e 0x27c01981db0006) (w 0x187c003816f000e 0xe0038611000e 0x1c045812f02dd 0x3340a640338006)) (w 0x1c00180330462 0x1c30f800702de 0x7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1589294),(2,1753281),(5,98967590600839),(6,68009678128032224507904047),(8,9150648033777391132787),(9,12655011432797665943577),(10,26296534923594534450675743),(11,195),(12,3874253153576967307321),(14,11807033231835982643260),(15,56829527426903962384450532925260693559),(16,8486515703133456842866),(17,14362787926),(18,118210385412143),(19,15168299147),(20,1072086299564922611997169934350),(21,1695883),(22,36573216069575572896079886),(24,14429347855),(30,16644399261),(31,157),(32,596758430023459518457370312759),(34,16174932162),(35,1581170),(37,12148170899),(38,1966227),(40,65289410679054060817121415),(41,963884130046722163),(43,74962293160178113758560370),(44,36573216069578322816000014),(46,117658415620211),(47,12147966066),(48,74962293083604822109610031),(49,86743637538542289527496718),(50,1040445323980357679),(51,130869909614858717284786190),(52,8301976199303757439023),(53,1548469),(55,1085493967926607986),(56,8302025743848468660338),(57,1085488470435561536),(58,103669853607938883508887577),(60,7637497035402818871318),(61,963870386419859479),(62,1417387),(63,74961702562588639820963870),(64,1035927981128998959),(67,1823976541990764550),(68,1400971),(70,6973666432733537452046),(71,7489814991473813872654),(73,4868347819560867150236207146205231),(74,2028448957264014182868043046445090),(75,15237370936289686577183),(76,716157013214765191),(80,1269899),(81,16624574865262352122691598),(82,1035945575932223627),(83,74961887327287846869483654),(86,1269907),(88,1302683),(90,7600707155339020124207),(91,1121528811386962065),(93,12617859226),(94,56829527426906984994210541569772888146),(99,12617924762),(101,11946770586),(103,163830185680906),(104,94018043199622),(105,1581245),(107,1117022462577901683),(114,14351814606019314769930),(115,12684976283),(117,1802379),(118,13893181582),(120,1695927),(121,3276914),(125,7084346956007787855919),(126,1072086300081508007805330931743),(127,13557194866),(128,11437526309087280939033),(130,1117025213303242867),(131,1802413),(132,12953403546),(134,1771099123350428106766),(135,7600882804521855770671),(136,9150598487035805384819),(139,15839436914),(140,16107257990),(141,16175079625),(142,12953518256),(145,6936809037711749038195),(148,1585399025061797975),(149,31133418915283602346598425),(150,864795043848060992),(153,14161666199),(154,7084382987553854324783),(159,2373301921865760393546729519439906),(161,16644415603),(162,119310904819906),(163,1085484072456175761),(165,16712040629),(167,1392797),(168,247723820377620494),(170,12416622746),(171,7121262966002171396211),(172,500188229320002914771466969114),(174,4464625524028685606937),(175,100617327837352),(176,1720459),(177,16175038657),(180,13557530771),(182,11843503302996367433750),(183,1892466),(184,594279228830492691171216851059),(185,7748069404107633582094),(187,16376496321),(188,1080963428250681391),(189,1080977169930641423),(190,113812474085430),(194,8154433776309922652310),(195,12148162714),(196,116561924391106),(199,871582634144947686614732644408),(200,12953469098),(206,57128497300358411217584175),(207,7158183477944901517446),(209,1974445),(213,846776797584769139),(216,11946680459),(218,1892545),(223,16376365249),(224,15839174826),(225,16442933362),(227,873792345753075846),(230,1499250),(231,873791246241448070),(236,932351785292611718),(238,977399330331181209),(239,8892321535513127616566),(242,819742553691742323),(243,2039922),(245,7822351843439410290830),(246,10847144912192706764806),(249,14832697538),(251,12617769099),(257,74054676404203765445607560),(258,1761394),(261,819748601005752435),(262,1121528812058198094),(265,11946680477),(268,1013429227600052418),(271,2454456317570733481689763971014678),(272,16175087789),(273,3209985700643714883598),(275,124808731189362),(277,16375767154),(278,12953469082),(279,453139555692417297216544383126),(282,11946770591),(283,113812071243926),(284,56823313798890575488008206),(286,873798945037435014),(291,1116998272919207993),(299,8855450501034159759384),(306,819754100241612915),(322,8892393609601316421777),(327,1080963976328306711),(330,1117019165787865203),(336,9150670534734574207091),(344,103367622153040725921095702),(346,132504574509237),(348,23878683261842329021177881),(351,106394622747099001271402576),(354,1103499570611110003),(355,15436898419),(356,1581239),(367,9150670551778212520050),(373,129755996717211),(375,119309226369078),(377,918844288166740082),(378,1085497268072161425),(380,1085474174636605554),(400,13892771987),(409,16174940329),(427,851280397144834163),(440,1441187618644992029),(442,1103481976277581939),(452,16174776496),(466,968361341395017863),(473,963881381267652723),(479,1121526063279177922),(481,118211795763354),(489,4381525416582241217224683948228744),(495,8560329705973458714759),(507,1121515617918664857),(510,16175038645),(515,990911229396074611),(520,115462278545602),(533,8892344074404938547394),(536,6973639411135840378894),(541,98967590625448),(542,1085473625149415595),(553,9187564045973952413841),(568,16174874812),(571,918844288166781075),(572,98967926169768),(573,7933054828628583522439),(580,1080987069898670224),(581,1008923428546789520),(585,113812473856142),(595,16173735985),(596,1441284380030410807),(630,436896997912944662),(646,11437274089914821189654),(648,1121528809910419486),(652,1117025213773193430),(685,15101214874),(688,23757471843),(691,2040035),(702,1734183115005848895502),(720,14765252747),(723,1117024664621465768),(812,14315123789751604543522),(817,3481903),(824,14794739135668052885538),(834,3383583),(838,9150593972441799458873),(839,3547423),(845,3186983),(846,3186987),(869,2398328957551734112270),(879,3383631),(887,3449175),(894,3514721),(899,131951194357894),(912,1859767),(915,1080969473349263407),(919,16175087821),(924,1080987069696835665),(925,16711852220),(928,12618036865563303231567),(932,711647911263723535),(939,72846488431799447537066040),(990,16376537276),(1018,1585333595798167632),(1019,1085462078800461854),(1022,9150512907648506642489),(1023,12618009843414642122777),(1126,3547457),(1127,2941215),(1130,3449209),(1135,3579082729848245289008),(1136,3383599),(1140,1288077325875011598),(1154,1013423728900579470),(1158,1771099123350428139534),(1163,1771099121151404851214),(1164,16175087818),(1165,2398346971950243561486),(1167,1585333595798208599),(1172,9150449851754554531870),(1174,3481935),(1175,2744623),(1183,3383607),(1185,2629943),(1188,23878351220449002249248790),(1190,2810143),(1200,9150593984536427307062),(1223,2398328957551734079502),(1224,116560246309013),(1226,9150670557827942449320),(1231,259998238514953939953316651042),(1238,968387732895285383),(1254,2398346971951317467150),(1260,13208332681418425950255),(1262,15167873163),(1263,13893157006),(1264,72846488503903778604712080),(1268,16175087786),(1273,16376537308),(1276,124259646652605),(1284,14764630091),(1292,1117024661869609017),(1298,1080977163420950543),(1301,1080977170870165519),(1302,1085497268072218825),(1306,13097638680886774136866),(1309,14094557338),(1316,3449191),(1318,15101173914),(1337,1679514),(1343,7600878300365559554063),(1359,1851597),(1360,15168299213),(1375,10551929466763308425241),(1377,1288077325875011610),(1379,1080990368231252039),(1381,127007485706375),(1384,1504313881341321230),(1429,122105197422654854925770786),(1433,819754099772031030),(1434,136355885244596),(1439,87421443268750),(1462,873796744135131270),(1468,15168299178),(1470,6973162020229423120398),(1471,116009148244110),(1474,8486511180284925698087),(1478,927828394320977935),(1479,12322888959833724805134),(1484,132506654679185),(1485,3209985700644520189966),(1487,7600923336362504347663),(1489,24181431311148993462222862),(1496,810742502202261534),(1516,16175136944),(1520,968383331963191431),(1531,8892141388778314014750),(1533,1080981568514433113),(1542,1117015867252736089),(1553,26296534905579585715617823),(1559,108202698242195238399959087),(1565,1116991675178483832),(1593,8486430102296889712670),(1603,927840490828922958),(1605,8486430115490425069607),(1608,963870386016215063),(1612,12322780866295170981919),(1613,100949106358957323512569887),(1615,113643491624268673533354039),(1623,2914801762269296582678),(1624,1288072927291629590),(1626,2398328957001978265617),(1636,14765645971),(1639,13960339591),(1649,132506654736553),(1651,16175079605),(1688,7158160953350030549130),(1702,1117024664017354841),(1704,15101190291),(1710,16174424207),(1712,932332544376094855),(1713,968387730009702535),(1722,2066283055127776673814),(1723,16174882992),(1726,11807033199947460124720),(1727,8486322008206566809616),(1732,1080990366620311591),(1736,1121528814205796521),(1742,8560262142083443318919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e06b85b102d1 0x14132861301a6 0x982019c109045a 0x5447080230062) (w 0x744288a190d86 0xd9c3e088231b12 0x99200ec2250006 0xcc00e80c7000e)) (q (w 0x1c026820a800f 0x763098022800f 0xeca019c57d0216 0xca01ac4210c26) (w 0x1c11280351456 0x1346c488230f82 0x1e026820b0006 0x424069843d0711))) (q (q (w 0xa5404680248067 0x16fc150822501ae 0xd6163800313d2 0xee01a80310529) (w 0x35dc22b82731745 0x89421d8d91082a 0x16fc1068919077e 0x126110800313d2)) (q (w 0x244106406d8e5e 0xc019803b00da 0xea036c2c70e5e 0x88403680330a22) (w 0x61a003c2c7000e 0xce03587bd05c6 0x13c07b80bf0085 0x344086817907ba)))) (q (q (q (w 0x894044839b0312 0x4240aa83c30096 0x1ac0018005045a 0xcc455403b94e6) (w 0x13e0aa811c8097 0x22ca012c0250005 0x941c983110c26 0x238408586c30046)) (q (w 0x7a412f89170076 0x124c43e40258006 0x9401dc0770122 0x1f0400181d70102) (w 0x96003804b0066 0x2142036c06b0711 0x8e2042c273009e 0xc30980230216))) (q (q (w 0x11ec068408b80d6 0x104a013cb79004e 0x1c1c1ee80430182 0x394283805500b6) (w 0xae44a4878501ee 0xf0c0c4802710fa 0x22cc50c802d0046 0x13432c808b0b4e)) (q (w 0x9e413a87e7113e 0x75c04082cb010a 0x1c9c539804b03d2 0xec0018273009e) (w 0xc163800700da 0x1f02013c02504e6 0x9cc013806b0712 0x208a012c007004a))))) (q (q (q (q (w 0x1e00380250066 0x10845bc89ad01a1 0x2cd2012c9dd015a 0x9cc0df811d05ce) (w 0x243401b818509ca 0x184c018802507c6 0x344112813d000a 0x9e05080ad16f2)) (q (w 0x9439d81e9057d 0x1be404e81eb04c2 0x1a1439380690cc6 0x4f40c0890d0d16) (w 0x39c11284211232 0x2de40688ccf08ae 0x9600180a1015a 0x3b401183c702b1))) (q (q (w 0x9403b803113be 0x2a842108145004e 0x9609e82c70006 0x9e48c852102c5) (w 0x9cc11281570321 0x22aa019c25f04c2 0x198c013803303d2 0x1401881810d16)) (q (w 0x2b409e82c70006 0x246407382ea804f 0x135a019c9e90b7e 0x7a405185e5158e) (w 0xcc01280031156 0x1a24377810b058e 0x1c09e80231586 0xcc01280031456)))) (q (q (q (w 0x139201bc2c7000e 0x35d43c280f703ba 0xc4288a190572 0x184c43e8c99078e) (w 0x8942de84150a46 0x24b445581e904c2 0xc40c0868b0cc6 0x4f40018a9f006e)) (q (w 0x1c0198027004a 0xcc3e04025858e 0x960128007058e 0x9441182c70065) (w 0x2b442084007800e 0x27cc2ae84bd08ae 0x1eec29b842b0236 0x41430e87b9031e))) (q (q (w 0x1b7c28885bf0f6e 0x12a436486fd0d86 0x6d43d881a30fee 0x18403f8756804b) (w 0x1ee40c787bb08de 0x6d43d880030c3a 0x2fdc67140278b7e 0xbd40f983fd1762)) (q (w 0x9c3db80250e92 0x24a425486c90dfa 0x68c2df85110fee 0x1c0da87b10006) (w 0x2b2c03240258f82 0xe240358c3a804f 0x129c1c7403799c6 0x7040d5403b931e)))))) (q (q (q (q (q (w 0x97448d822506ce 0x1b0c254803704e6 0x23a434586850cc6 0xc30e80230216) (w 0x16e201bc5bf0346 0xe22021c4270112 0x12e0da8ce3025a 0x115c0398a2d03e5)) (q (w 0x8942dc8415088a 0x24b4025827304ba 0x8c474868b0cc6 0xc01b88450c3a) (w 0x68c0128007036a 0x2e6464340378b7e 0x2e3417a847100d6 0x1c00180370122))) (q (q (w 0x18442df81a3004a 0x18740034037800e 0x18ac279899e8097 0x178415788b30c5a) (w 0x23540858b9b131e 0x13e50c88e90d12 0x12c011810b02a2 0x9400381b50aea)) (q (w 0x6d44288003006e 0x945128037000e 0x1c3088003006e 0x1563088006806f) (w 0x2142013c077004d 0xdc0038045036a 0x1542ba804e80b7 0x8c01287e700b6)))) (q (q (q (w 0xc00381b50096 0xdc0038003004e 0x33a012c037008a 0x1a6c34e81ed0002) (w 0x81c18b82450cb2 0x32bc4c7891b021a 0x2f642c080328003 0xc00082730542)) (q (w 0x1ac59940018aea 0x27ca013cce30712 0x156c0088537058a 0x1b2c0c7813d1036) (w 0x4601185bf104e 0x115c296833303bd 0x80a01bc7f5123e 0x10ac59989f30436))) (q (q (w 0x441848ce70a6e 0xdc40d827305de 0x1c0441381430046 0x324401382730052) (w 0x50c30e800101ee 0xc40b8a7f1046 0x204440e87cb0f5a 0x1544138007036a)) (q (w 0x6012817d004a 0x2003c03d029d 0x188400040118c3e 0x10c32380ba804b) (w 0x9e04480eb0142 0x2822014c6150001 0x1c0464d87410252 0xdc201ec6e70dea))))) (q (q (q (q (w 0x2cac07e4043862e 0x40c0a080870086 0x23343478cb10302 0x1e8c08c801b007a) (w 0x22cc4458d4d1156 0x227c3f38a2b10fa 0xc003802710a2 0x9400880010592)) (q (w 0x101c2ae401b8052 0x326c5c7841508ae 0x19c55f8256807b 0x22ac01e86e70d1e) (w 0x28ac43e88511116 0x41648537113e 0x6c01280110006 0x24bc12e401b8f82))) (q (q (w 0xa8442382731936 0xcc3108415044a 0x2114001891913d2 0xb2442782c70592) (w 0x6c00082c9173e 0x9601480110006 0xd9c199815f018d 0x9cc5d189cd08ae)) (q (w 0xcc1508415044a 0x884001891913d2 0x32c44a682b0807b 0xb1c048803c8097) (w 0x57c0c3404f8006 0x2df202dcc8700ab 0x75c14f80d7171a 0xa84112827300b6)))) (q (q (q (w 0x13c4f480330b7e 0xa400d80010442 0x940018011058e 0xa7c02a8bf6804b) (w 0xcc01e82a1171a 0x1edc00082c90f62 0x8840148003004a 0x3c400d8011058e)) (q (w 0x71c10540018002 0x6e30a801c8023 0xc05a8b6d0315 0x8d421880c6803b) (w 0xa60268010804b 0xe3a019c00103ca 0x208c5fd830f02da 0x31c1b388970f0a))) (q (q (w 0x21442d8814b04ca 0x64c10583b301ee 0x401980090132 0x4058801b099a) (w 0x84c59f81ba807b 0x400e80b50022 0x168c21d401d8006 0x52c1df818b1b3a)) (q (w 0x6ec2d8811507ee 0x1f401f8a730766 0x79400e80090416 0x122400d84cd0002) (w 0x185400080b1007a 0x44090818a8037 0x40f28003016a 0x40f28010807b))))))) (q (q (q (q (q (q (w 0x33244fc82368023 0x44027c3210842 0x1844163801b0002 0x35840998a3a80ab) (w 0x6c000805500b7 0x6c07880010162 0x64c05a8b3e8037 0x48c09d4055801e)) (q (w 0x6ec0ee83571322 0x29cc1e18025005e 0xe94018818b000e 0x240008003024e) (w 0x214400183a50e4e 0xc6000801b0066 0x14bc6be80430129 0x13b410f816d0a62))) (q (q (w 0x1f9c44f828f0f0a 0x5ec5d140439166 0x10c0c987270e72 0x353420a80070f46) (w 0x286401880230766 0x82c112887d112e 0xcc42880090006 0xa2003c0010036)) (q (w 0x1c02d80070056 0x1e00080b10002 0x9e02680270e0d 0x18846a6808f0765) (w 0x21f439c80770012 0x35840c58099112e 0x6c0008027024a 0x187c0534007800e)))) (q (q (q (w 0x405880068037 0x322c286877a800f 0x61c14f8478804f 0x45b68235016e) (w 0x2fc05b4029801e 0x7400080290316 0x11e2014c007001e 0x27a4229814b0666)) (q (w 0x42015c0b70b7e 0x357405a40298052 0xc600781210316 0x16fc53982f508ed) (w 0x3c0038001003a 0x1c01882950022 0xc00080110052 0xfc01581ba801f))) (q (q (w 0x12200ec0070ace 0x62c07d807703ae 0x740c9811513c2 0xc1d9872f0b62) (w 0x3c004820b00fa 0x400385670c26 0xd40eb80fa803b 0x1dc001861d0542)) (q (w 0x49c1d280010316 0x4004820b00fa 0xbd415a800a8053 0x7d41ef400b853e) (w 0x18407d85d1090a 0xc15082950016 0x16cc20f807d000e 0x2410583b30b62))))) (q (q (q (q (w 0x74003800f0052 0xcca007c6210017 0x62c0dd843b0182 0x15411a819d0496) (w 0x8f40cf811f021e 0x6e30a80030036 0x8bc09a848b07a5 0x1840dd87210b6e)) (q (w 0x16fc08281430542 0x1c30a8003007e 0x2640c5802f0072 0x17400d8009024a) (w 0x2c0038001001e 0x2c02280068017 0xf2003c0010162 0x1416480010332))) (q (q (w 0x5e4132400b800e 0x34c11681230736 0xc00483a50592 0x3e00380010016) (w 0x16fc116837502ed 0x24003800f0592 0x2c400380050016 0xb1c027400b8002)) (q (w 0x1c1648011036a 0x2c4000800b1ac6 0x1600380050002 0x14000819b0079) (w 0x345bf40078c42 0x1400180110ab6 0x2e000800700ba 0x32c698800d0315)))) (q (q (q (w 0x1c02e800b047a 0x1e00280010006 0x1c0088d510009 0x442003c00701e2) (w 0x293410c84e50936 0x184c004820b17c2 0x1c0028001024e 0x360b8855a8017)) (q (w 0x14dc32482c50ab5 0x2c006c00d0b7e 0x14003819b0012 0x1c00480530002) (w 0x1884006400b8016 0x4946b0819b0012 0x400280070016 0x79c000c0010162))) (q (q (w 0x1e00081cc800b 0x88a004c0010409 0x1f0451588231b12 0x8c0b7800b848e) (w 0x1400080030012 0x1dd4095884e801b 0x3e3d88849108a 0x24434286c30075)) (q (w 0x40b740119962 0x1f1400987fe8037 0x1dac3dd87ad18e6 0x45c0a387568027) (w 0x32d400887591102 0x303400d800f0026 0x16fc004802300f6 0x91c0008003001a)))))) (q (q (q (q (q (w 0x15c005400d800a 0x3400d80090046 0x73400280010006 0x1d400f400b8002) (w 0x21540b78775109e 0x40048023000a 0x3600388110006 0x1e14563815d1165)) (q (w 0x8c0b780011046 0x3e00080050012 0x206c44d8b850201 0x1b0c46f893f0efe) (w 0x27cc6be83670a5a 0xbe40e182730f7a 0x8c00680010006 0x14004801b181a))) (q (q (w 0x3e00580b1001e 0xaac6bf80830049 0xc17d802705fa 0xa3c6be89430162) (w 0x2c123800d0e4e 0x814011819b0006 0x3c002801b0002 0x410280570016)) (q (w 0x208a005c005001e 0x2c000820500ae 0x1e003800f000a 0x1f04005c0791165) (w 0x1403d8023112e 0x240038001039a 0xf1c03b8904801b 0x32d40ae802d0ec6)))) (q (q (q (w 0x208c3c288b31b12 0x1412388510f82 0x24011807b001a 0x6c00081cd0006) (w 0x1043e2400d800e 0x3e2df87ad0f76 0x1c00d806f0019 0x2ac0ec400d8002)) (q (w 0x2c4210849301fe 0x4600480a50002 0x11c003801b001a 0x402340078002) (w 0x263c0488c8a801b 0x233c4ec40139846 0x28ac56388ab11d2 0xc2c51a401d8f82))) (q (q (w 0x32bc4a485610486 0x42c47480630afa 0x21f46c4889f003a 0x1f044288a2b0fce) (w 0x8c00ec0030002 0x7e411801b0012 0x8c44b810b0015 0x7c3e088230012)) (q (w 0x12c427400b800a 0x18b200fc84510aa 0x16464f8013027e 0x13b4457831109de) (w 0x1a2446a809102a2 0x1352012c10b1962 0xf2c61789490032 0x5cc22c802503d2))))) (q (q (q (q (w 0x1bbc52480bd091e 0xc0488cb10d12 0x5200cc0230216 0x1ff46458013094e) (w 0x42c001801f0032 0x1400580090046 0x252443b40138036 0x42c009868d170a)) (q (w 0x1400480230006 0x24a400740138036 0x2401180130f62 0x25a007c0050016) (w 0x63c3ab86f908ae 0x9f4142874e8027 0xda00ac00304e6 0x3cc38086710482))) (q (q (w 0xc6418b801501fa 0xc2df81170026 0xf2c40e87cb0002 0x209c4b088171042) (w 0x3c3d688111036 0x1400d80090046 0x73400580450016 0x3ec4ca400b8002)) (q (w 0x400185bf05be 0x3e00d8007035a 0x14dc000802100e1 0x7441140138036) (w 0x41c00d800f0026 0x410285370046 0x40e680050016 0x140c98006800b)))) (q (q (q (w 0x89c32385ba8017 0x58421385a10112 0x1a007c1b103ee 0x24c0114013831a) (w 0x2c39387390012 0x6c008801b0006 0x4540284011800a 0x93c07d8135039e)) (q (w 0xbcc325822b01ea 0x70c08b82f900be 0xc0588a73001e 0x1400980070002) (w 0x79c00485190b7e 0x65c008800b0002 0x40e68005000e 0x17001a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h56 h59 h61 h80 h109 h117 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576148 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4025,(R u1 Z8 1),(R u1 Z8 1)⟩,Z967,(R u98 Z1827 98),(R u126 Z2992 126)⟩,⟨⟨Z309,Z4112,Z309,Z309⟩,Z1199,Z2057,Z3445⟩,⟨Z524,(R u123 Z1371 123),Z2254,Z3764⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u126 Z1539 126),(R u123 Z2622 123),Z3933⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R u117 (R u109 Z1892 109) 117),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z335,(R Z4146 u56 56),Z335,Z335⟩,Z1228,(R u109 Z2102 109),Z3538⟩,⟨Z551,Z1423,(R u109 Z2311 109),Z3830⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1666 1) 34),Z2692,Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z1959,(R u126 Z3220 126)⟩,⟨(R u80 Z388 80),Z1273,(R u98 Z2154 98),Z3613⟩,⟨Z620,Z1445,(R u126 Z2367 126),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R u117 Z2782 117),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4086,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2020,Z3333⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u123 Z2212 123),Z3683⟩,⟨(R u109 Z663 109),(R (R Z1497 u95 95) u125 125),(R Z2513 u53 53),Z3912⟩,⟨(R u82 (R Z916 u66 66) 82),Z1789,(R u61 Z2919 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z973 18),(R u98 Z1837 98),(R u126 Z3004 126)⟩,⟨⟨Z316,Z4118,Z316,Z316⟩,Z1213,Z2061,Z3463⟩,⟨Z530,Z1394,Z2259,Z3773⟩,⟨Z761,(R u126 Z1546 126),(R u123 Z2629 123),Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z343,Z4150,Z343,Z343⟩,Z1234,(R u34 Z2119 34),Z3543⟩,⟨Z557,Z1428,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3854⟩,⟨(R u80 Z819 80),(R u98 (R u65 Z1692 65) 98),Z2697,Z3962⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,(R u82 Z1103 82),(R (R Z1984 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z406,Z1286,(R u98 Z2163 98),Z3618⟩,⟨(R Z643 u45 45),(R u61 Z1456 61),(R u126 Z2374 126),Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,(R u126 Z2793 126),Z3982⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4095 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),Z2042,Z3341⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2224,Z3704⟩,⟨Z677,Z1501,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z935,Z1795,(R u123 Z2941 123),(R Z4010 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z320,Z4133,Z320,Z320⟩,Z1217,Z2067,Z3488⟩,⟨Z541,Z1401,Z2266,Z3789⟩,⟨(R u80 Z807 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2643 u119 119),Z3944⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u117 Z1053 117),(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z347,(R Z4162 u56 56),Z347,Z347⟩,Z1247,(R u34 Z2128 34),Z3572⟩,⟨Z563,Z1436,Z2344,Z3864⟩,⟨(R u80 Z823 80),(R u34 (R Z1729 u2 2) 34),(R u117 Z2736 117),Z3966⟩⟩,⟨⟨⟨Z176,(R Z4075 u56 56),Z176,Z176⟩,(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u1 Z417 1),(R u18 Z1296 18),(R (R Z2191 u47 47) u59 59),Z3633⟩,⟨(R u109 Z651 109),(R u61 Z1467 61),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3902⟩,⟨(R u82 Z902 82),Z1768,Z2904,Z3986⟩⟩,⟨⟨⟨Z249,Z4099,Z249,Z249⟩,(R (R Z1181 u95 95) u119 119),Z2046,Z3403⟩,⟨(R Z484 u2 2),Z1341,Z2230,Z3721⟩,⟨(R u80 Z701 80),Z1512,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨Z949,(R u34 Z1801 34),(R u123 Z2952 123),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4039,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,Z1224,(R Z2089 u45 45),Z3496⟩,⟨Z545,Z1412,Z2270,Z3794⟩,⟨(R u80 Z811 80),(R u80 Z1649 80),Z2679,Z3949⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1064 117),(R u98 Z1943 98),(R u123 Z3107 123)⟩,⟨Z351,Z1262,(R u98 Z2145 98),Z3578⟩,⟨(R Z590 u16 16),Z1440,(R u109 Z2359 109),Z3869⟩,⟨(R u80 Z827 80),(R u98 Z1735 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3970⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,Z1130,Z2013,Z3323⟩,⟨Z429,(R u18 Z1306 18),(R u123 Z2199 123),Z3649⟩,⟨(R u109 Z657 109),Z1481,(R u80 Z2474 80),Z3906⟩,⟨(R u82 Z909 82),Z1778,(R (R Z2910 u119 119) u128 128),Z3992⟩⟩,⟨⟨⟨Z302,Z4107,Z302,Z302⟩,Z1187,Z2053,Z3428⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),Z2240,Z3758⟩,⟨Z724,(R u126 Z1530 126),(R (R Z2615 u55 55) u59 59),Z3927⟩,⟨Z961,(R u34 Z1812 34),(R Z2963 u125 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R u1 Z12 1),(R u1 Z12 1)⟩,Z969,(R u98 Z1828 98),(R u126 Z2997 126)⟩,⟨⟨Z310,Z4115,Z310,Z310⟩,Z1210,Z2058,Z3452⟩,⟨Z525,Z1381,Z2255,Z3765⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u126 Z1541 126),Z2623,Z3934⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4046 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u109 Z1893 109),(R u123 Z3068 123)⟩,⟨⟨Z340,Z4147,Z340,Z340⟩,Z1229,(R u109 Z2103 109),Z3539⟩,⟨Z554,Z1425,(R u109 Z2320 109),Z3847⟩,⟨(R u80 Z816 80),(R u34 (R u1 Z1668 1) 34),Z2693,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u18 Z1077 18),(R (R Z1979 u47 47) u55 55),(R u126 Z3221 126)⟩,⟨(R u80 Z396 80),Z1274,(R u98 Z2157 98),Z3614⟩,⟨Z621,Z1447,Z2368,Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u117 Z2783 117),Z3978⟩⟩,⟨⟨⟨Z218,Z4090,Z218,Z218⟩,Z1158,Z2039,Z3335⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u123 Z2216 123),Z3684⟩,⟨(R u109 Z664 109),(R Z1498 u125 125),(R u117 Z2525 117),(R Z3914 u56 56)⟩,⟨Z917,Z1790,Z2922,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R u98 Z1838 98),(R u126 Z3010 126)⟩,⟨⟨Z317,(R Z4120 u56 56),Z317,Z317⟩,Z1214,Z2062,Z3464⟩,⟨Z531,Z1395,Z2261,Z3774⟩,⟨(R (R Z776 u95 95) u111 111),Z1547,(R u123 Z2634 123),Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z344,(R Z4154 u56 56),Z344,Z344⟩,Z1235,(R u34 Z2122 34),Z3553⟩,⟨Z558,Z1429,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3858⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1694 65) 98),Z2699,Z3963⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4071,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),Z1985,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u1 Z411 1),Z1288,Z2166,Z3619⟩,⟨Z645,(R u61 Z1457 61),(R u126 Z2375 126),Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,(R u126 Z2794 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4096 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1178 u119 119),Z2043,Z3359⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2226,Z3706⟩,⟨(R Z694 u16 16),Z1502,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨Z940,Z1796,(R u123 Z2942 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4036,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),Z1850,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z328,Z4134,Z328,Z328⟩,Z1218,Z2068,Z3489⟩,⟨Z542,Z1403,Z2267,Z3791⟩,⟨(R u80 Z808 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2647,Z3945⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R u98 Z1936 98),(R u123 Z3100 123)⟩,⟨⟨Z348,(R Z4163 u56 56),Z348,Z348⟩,Z1248,(R u34 Z2132 34),Z3574⟩,⟨Z564,Z1437,(R u109 Z2356 109),Z3865⟩,⟨(R u80 Z824 80),(R u98 Z1730 98),(R u117 Z2745 117),Z3967⟩⟩,⟨⟨⟨Z184,Z4076,Z184,Z184⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),Z3317⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨(R u109 Z653 109),(R Z1468 u31 31),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3903⟩,⟨(R u82 Z903 82),Z1769,(R (R Z2906 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,Z1182,Z2047,Z3412⟩,⟨(R Z507 u66 66),Z1343,Z2231,Z3722⟩,⟨(R u80 Z709 80),Z1514,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨Z950,(R u34 Z1802 34),(R u123 Z2953 123),Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u82 Z1008 82),(R u109 Z1880 109),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,Z1225,(R u109 Z2091 109),Z3498⟩,⟨Z547,Z1413,Z2273,Z3799⟩,⟨(R u80 Z812 80),(R (R Z1654 u95 95) u128 128),Z2680,Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4061 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1065 117),(R u98 Z1948 98),(R Z3123 u128 128)⟩,⟨Z352,Z1267,(R u98 Z2148 98),Z3579⟩,⟨Z615,Z1442,(R u126 (R u109 Z2361 109) 126),Z3870⟩,⟨(R u80 Z829 80),(R u98 Z1736 98),(R (R u117 Z2751 117) u125 125),Z3972⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),Z2015,Z3325⟩,⟨(R u65 Z437 65),(R u18 Z1308 18),(R u123 Z2204 123),Z3651⟩,⟨Z658,Z1490,(R u80 Z2476 80),Z3907⟩,⟨(R u82 Z910 82),Z1779,Z2912,Z3994⟩⟩,⟨⟨⟨Z303,Z4108,Z303,Z303⟩,Z1188,Z2054,Z3434⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),Z2242,Z3760⟩,⟨Z735,(R u126 Z1533 126),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z962,(R u34 Z1813 34),Z2965,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u98 Z1829 98),(R u126 Z2998 126)⟩,⟨⟨Z314,Z4116,Z314,Z314⟩,Z1211,Z2059,Z3460⟩,⟨Z528,(R u123 Z1383 123),Z2257,Z3769⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1542 126),Z2624,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4047,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u117 Z1894 117),Z3071⟩,⟨⟨Z341,Z4148,Z341,Z341⟩,Z1230,(R u109 Z2109 109),Z3540⟩,⟨Z555,Z1426,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1669 1) 34),Z2694,Z3958⟩⟩,⟨⟨⟨Z146,Z4067,Z146,Z146⟩,(R u18 Z1081 18),(R (R Z1982 u47 47) u55 55),(R u126 Z3222 126)⟩,⟨(R u80 Z399 80),Z1280,(R u98 Z2160 98),Z3616⟩,⟨Z630,Z1453,(R u126 Z2369 126),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R u126 (R u117 Z2787 117) 126),Z3979⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4091,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,Z2040,Z3337⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R Z2218 u111 111),Z3686⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),Z2538,Z3915⟩,⟨Z922,Z1791,(R u61 Z2931 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z983 18),(R u98 Z1839 98),Z3015⟩,⟨⟨Z318,Z4121,Z318,Z318⟩,Z1215,Z2063,Z3465⟩,⟨Z534,Z1398,Z2262,Z3784⟩,⟨(R u80 Z804 80),Z1606,(R u123 Z2635 123),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1048 u53 53),(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z345,Z4155,Z345,Z345⟩,Z1236,(R u34 Z2125 34),Z3560⟩,⟨Z561,Z1432,Z2329,Z3860⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1695 65) 98),(R u117 Z2732 117),Z3964⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u82 Z1109 82),Z1988,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u1 Z414 1),(R u18 Z1290 18),Z2170,Z3620⟩,⟨Z647,(R u61 Z1465 61),Z2435,Z3900⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,Z2898,Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4097,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3363⟩,⟨Z455,(R u82 Z1334 82),Z2228,Z3716⟩,⟨(R Z695 u16 16),Z1503,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨Z941,Z1798,Z2946,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1852,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z329,Z4135,Z329,Z329⟩,Z1222,Z2080,Z3493⟩,⟨Z543,Z1404,Z2268,Z3792⟩,⟨(R u80 Z809 80),Z1643,(R Z2670 u56 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1058 117),(R u98 Z1937 98),(R u123 Z3101 123)⟩,⟨⟨Z349,Z4165,Z349,Z349⟩,Z1251,(R u34 Z2135 34),Z3575⟩,⟨Z565,Z1438,(R u109 Z2357 109),Z3866⟩,⟨(R u80 Z825 80),(R u98 Z1731 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3968⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z3318⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨(R u109 Z654 109),Z1478,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3904⟩,⟨(R u82 Z906 82),Z1770,(R (R Z2907 u119 119) u128 128),Z3988⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4103,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1184,Z2051,Z3417⟩,⟨(R Z510 u66 66),Z1344,Z2233,Z3724⟩,⟨(R u80 Z713 80),Z1527,Z2594,Z3925⟩,⟨Z953,(R u34 Z1803 34),(R u123 Z2954 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u117 Z1881 117),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z333,Z4142,Z333,Z333⟩,Z1226,(R u109 Z2096 109),Z3517⟩,⟨Z548,Z1414,(R u109 Z2307 109),Z3800⟩,⟨(R u80 Z813 80),Z1659,Z2690,Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1069 117),(R u98 Z1950 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R Z378 u16 16),Z1268,(R u98 Z2151 98),Z3591⟩,⟨Z618,Z1443,(R u126 (R u109 Z2363 109) 126),Z3871⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3974⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4082,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2016,Z3327⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R u123 Z2206 123),Z3670⟩,⟨(R u109 Z659 109),(R (R Z1495 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨(R u82 Z912 82),Z1781,(R u61 Z2917 61),Z3995⟩⟩,⟨⟨⟨Z305,(R Z4110 u56 56),Z305,Z305⟩,Z1190,Z2055,Z3437⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),Z2250,Z3762⟩,⟨(R (R Z746 u16 16) u47 47),(R u126 Z1535 126),(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z965,(R u34 Z1814 34),Z2968,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1836 98),(R u126 Z3003 126)⟩,⟨⟨Z315,Z4117,Z315,Z315⟩,Z1212,Z2060,Z3462⟩,⟨Z529,(R Z1388 u95 95),Z2258,Z3771⟩,⟨(R u80 Z752 80),(R u126 Z1545 126),(R u123 Z2628 123),Z3937⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u117 (R u109 Z1898 109) 117),Z3091⟩,⟨⟨Z342,Z4149,Z342,Z342⟩,Z1231,Z2114,Z3542⟩,⟨Z556,Z1427,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3849⟩,⟨(R u80 Z818 80),(R u98 (R u65 Z1689 65) 98),Z2695,Z3959⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R u18 Z1088 18),(R (R Z1983 u47 47) u55 55),(R u126 Z3223 126)⟩,⟨Z402,Z1285,(R u98 Z2161 98),Z3617⟩,⟨Z632,(R u61 Z1454 61),(R u126 Z2371 126),Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u126 (R u117 Z2788 117) 126),Z3981⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4092,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),Z2041,Z3339⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2223,Z3688⟩,⟨Z671,Z1500,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨Z934,Z1794,(R u123 Z2940 123),(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1840 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z319,Z4122,Z319,Z319⟩,Z1216,Z2064,Z3467⟩,⟨Z539,Z1400,Z2265,Z3787⟩,⟨(R u80 Z805 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u123 Z2640 123),Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,(R u34 Z1918 34),(R Z3095 u59 59)⟩,⟨⟨Z346,Z4156,Z346,Z346⟩,Z1239,(R u34 Z2126 34),Z3561⟩,⟨Z562,Z1433,Z2342,Z3861⟩,⟨(R u80 Z822 80),(R u34 Z1723 34),(R u117 Z2733 117),Z3965⟩⟩,⟨⟨⟨Z174,Z4073,Z174,Z174⟩,(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u1 Z415 1),(R u18 Z1293 18),Z2174,Z3632⟩,⟨(R u109 Z648 109),(R u61 Z1466 61),(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨(R u82 Z901 82),Z1765,Z2901,Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1180 u95 95) u119 119),Z2045,Z3395⟩,⟨Z471,Z1337,Z2229,Z3719⟩,⟨(R u80 Z700 80),Z1508,(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨Z948,Z1799,Z2948,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),Z1856,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z330,(R Z4137 u56 56),Z330,Z330⟩,Z1223,(R Z2085 u45 45),Z3495⟩,⟨Z544,Z1407,Z2269,Z3793⟩,⟨(R u80 Z810 80),(R u80 Z1646 80),(R Z2673 u56 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,(R u98 Z1942 98),(R u123 Z3106 123)⟩,⟨Z350,Z1260,(R u34 Z2137 34),Z3577⟩,⟨(R Z588 u16 16),Z1439,(R u126 (R u109 Z2358 109) 126),Z3868⟩,⟨(R u80 Z826 80),(R u98 Z1732 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3969⟩⟩,⟨⟨⟨Z186,Z4079,Z186,Z186⟩,Z1129,Z2011,Z3321⟩,⟨(R u1 Z426 1),(R u18 Z1302 18),(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z656,Z1479,(R (R Z2461 u16 16) u64 64),Z3905⟩,⟨(R u82 Z907 82),Z1777,(R (R Z2909 u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,Z1185,Z2052,Z3422⟩,⟨Z512,Z1349,Z2235,Z3756⟩,⟨Z716,Z1528,Z2604,Z3926⟩,⟨Z960,(R u34 Z1810 34),Z2958,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z334,(R Z4145 u56 56),Z334,Z334⟩,Z1227,(R u109 Z2097 109),Z3536⟩,⟨Z550,Z1421,(R u109 Z2309 109),Z3823⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1663 1) 34),Z2691,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,Z1958,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨(R u80 Z387 80),Z1271,(R u98 Z2152 98),Z3596⟩,⟨Z619,Z1444,(R u126 (R u109 Z2365 109) 126),Z3872⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u126 (R u117 Z2781 117) 126),Z3975⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4085,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2018,Z3328⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R u123 Z2210 123),Z3680⟩,⟨(R u109 Z660 109),(R (R Z1496 u95 95) u125 125),Z2488,Z3911⟩,⟨(R u82 Z914 82),Z1782,(R u61 Z2918 61),Z3996⟩⟩,⟨⟨⟨Z308,Z4111,Z308,Z308⟩,Z1196,Z2056,Z3439⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),Z2253,Z3763⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u126 Z1536 126),(R (R Z2620 u55 55) u59 59),Z3931⟩,⟨Z966,(R u98 Z1826 98),(R Z2990 u62 62),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
