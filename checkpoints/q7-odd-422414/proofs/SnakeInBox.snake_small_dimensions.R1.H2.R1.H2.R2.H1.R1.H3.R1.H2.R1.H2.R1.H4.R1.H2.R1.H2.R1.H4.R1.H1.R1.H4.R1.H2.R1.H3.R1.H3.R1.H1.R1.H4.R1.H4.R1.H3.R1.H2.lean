import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 90119) (lf 129205167022219) (lf 1777753) (lf 3539303)) (node (lf 5301854223) (lf 1482805) (lf 108807751456828358694338600) (lf 548892)) (node (lf 100615582834823) (lf 4094124061) (lf 134156727763122) (lf 12483076154)) (node (lf 88521357598865) (lf 58829174300683) (lf 3162407) (lf 88521357598865))) (node (node (lf 4764852231) (lf 12685025453) (lf 136903762043033) (lf 3252619)) (node (lf 6493974569610265067656) (lf 1499191) (lf 7315742763) (lf 117658348077086)) (node (lf 84628054252200188107210760) (lf 581699) (lf 136905574121688) (lf 117661569302606)) (node (lf 1417385) (lf 113813078204559) (lf 3522871) (lf 1417385))) (node (node (lf 92919001325703) (lf 7583703081) (lf 106994141370980030466244642) (lf 9663905808)) (node (lf 10403094675) (lf 3825655833) (lf 16175177963) (lf 13825761358)) (node (lf 12550627475) (lf 113812943986823) (lf 3195139) (lf 136353804124246)) (node (lf 127005875298439) (lf 62128917192721) (lf 3293511) (lf 127005875298439))) (node (node (lf 13624270987) (lf 32439284441139) (lf 1612345848116297766) (lf 10939990040)) (node (lf 47830836387863) (lf 1531963) (lf 132506722107568) (lf 102266795671606)) (node (lf 2214846493) (lf 7047094345) (lf 3490073) (lf 16643981413)) (node (lf 12416589993) (lf 7852466261) (lf 3318163) (lf 12416589993)))) (node (node (node (lf 1138823) (lf 1053944578863022218) (lf 66526963769431) (lf 3359083)) (node (lf 113810124972175) (lf 4094107701) (lf 132506789404841) (lf 1875996)) (node (lf 118208171532435) (lf 12685107381) (lf 16712114419) (lf 131953878499386)) (node (lf 352291) (lf 129206509461643) (lf 3440943) (lf 352291))) (node (node (lf 10134560903) (lf 15906349229) (lf 136354006220952) (lf 3473785)) (node (lf 7674638256168252850312) (lf 1396146674501730326) (lf 13355929156955920744490) (lf 126454441230366)) (node (lf 7969822190145161576596) (lf 696397) (lf 1121530463204868280) (lf 126457662455886)) (node (lf 1876141) (lf 114363102445710) (lf 3277117) (lf 1876141))) (node (node (lf 110512261243017) (lf 3288702993) (lf 1089999767986790562) (lf 9664225296)) (node (lf 12013723795) (lf 8120639529) (lf 1080994218402152620) (lf 1335392)) (node (lf 10478020867438799962132) (lf 127008023109831) (lf 3293443) (lf 15704342624)) (node (lf 1384489) (lf 132505178546321) (lf 3359055) (lf 1384489))) (node (node (lf 9664831626) (lf 63225610002451) (lf 128108608643239) (lf 113259898847256)) (node (lf 47832446984211) (lf 3959840811) (lf 7852679251) (lf 12214599734)) (node (lf 53328528793625) (lf 14564270279) (lf 3359007) (lf 133056342933606)) (node (lf 15637881001) (lf 48934106488855) (lf 3490145) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 7315234859) (lf 66526963769429) (lf 3441009)) (node (lf 927828394321764490) (lf 12416622771) (lf 136905372803241) (lf 16241279004)) (node (lf 118209782210711) (lf 1532063) (lf 1117027414004498612) (lf 14362001475)) (node (lf 1400995) (lf 7315497035) (lf 3162419) (lf 1400995))) (node (node (lf 13355835527) (lf 166029477363750) (lf 1663131) (lf 3187075)) (node (lf 3422724115) (lf 12416639143) (lf 129207851638955) (lf 136350046027806)) (node (lf 1269787) (lf 1630279) (lf 207815348928570) (lf 136353267253326)) (node (lf 3691323431) (lf 62127843434573) (lf 3473729) (lf 3691323431))) (node (node (lf 5033287691) (lf 7583703057) (lf 958565) (lf 15369109520)) (node (lf 14161436819) (lf 136901614297269) (lf 1657386792527921200) (lf 15704342563)) (node (lf 1288047087694594070) (lf 963883583378350214) (lf 3482023) (lf 15435874405)) (node (lf 3825606697) (lf 47834460741651) (lf 3539279) (lf 3825606697))) (node (node (lf 2080514063) (lf 102816485367955) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 47832446984199) (lf 12685107379) (lf 7718199347) (lf 128655075131446)) (node (lf 2214830105) (lf 15638077641) (lf 3490079) (lf 136355146301546)) (node (lf 3959791659) (lf 1540278906820018198) (lf 3228003) (lf 3959791659)))) (node (node (node (lf 1006706695) (lf 11879686315) (lf 53332287234073) (lf 3539313)) (node (lf 88520417992841) (lf 12416622741) (lf 8855486620552901755048) (lf 100066161770526)) (node (lf 7896026205551489900690) (lf 175925887434800) (lf 1693419988130267192) (lf 15704342595)) (node (lf 10773348927599370633250) (lf 1504246261309063238) (lf 3359031) (lf 10773348927599370633250))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 193520556769312) (lf 3342715)) (node (lf 3422773267) (lf 828762948696850582) (lf 1062978719843958954) (lf 12483584058)) (node (lf 10404224881745549475850) (lf 98531217785703672605851654) (lf 1941693) (lf 126458199326806)) (node (lf 88859811120682653817520134) (lf 62127843434513) (lf 3178821) (lf 88859811120682653817520134))) (node (node (lf 11476770955) (lf 131953275011240) (lf 2007269) (lf 133050571571216)) (node (lf 1237015) (lf 136901614280857) (lf 132507057856689) (lf 16241279011)) (node (lf 10671546511) (lf 1646665) (lf 3178761) (lf 16107044965)) (node (lf 11879653543) (lf 133605092909203) (lf 3424599) (lf 11879653543))) (node (node (lf 5301723147) (lf 133602945163411) (lf 66528037642343) (lf 136349643374616)) (node (lf 118207768879251) (lf 846779546229620890) (lf 134706483585203) (lf 12482797626)) (node (lf 2214797329) (lf 15638012041) (lf 3227941) (lf 2214797329)) (node (lf 90068884532266470469812234) (lf 118761685926038) (lf 3359079) (lf 90068884532266470469812234))))) (node (node (node (node (lf 155655) (lf 837764100167843978) (lf 53332287348821) (lf 3211625)) (node (lf 113809185431691) (lf 3825639475) (lf 108807751488355205353373736) (lf 13825064988)) (node (lf 118207768879239) (lf 4094074909) (lf 133605831098546) (lf 15369453626)) (node (lf 10805821592) (lf 12175328511995280900106) (lf 3162411) (lf 10805821592))) (node (node (lf 2617434119) (lf 11879686285) (lf 136903761928345) (lf 3375481)) (node (lf 7674566190327676371080) (lf 31339772698647) (lf 7181459531) (lf 10603986974)) (node (lf 119307817394325) (lf 614467) (lf 136905574121656) (lf 13825212494)) (node (lf 1482921) (lf 114363102478534) (lf 3211577) (lf 1482921))) (node (node (lf 110511187370119) (lf 401425) (lf 133606435250403) (lf 86871082516496)) (node (lf 12013707411) (lf 8120639543) (lf 132507057873069) (lf 14362001443)) (node (lf 12550627467) (lf 127008023060679) (lf 3227907) (lf 827488)) (node (lf 819747502366670982) (lf 132505178595529) (lf 3342663) (lf 819747502366670982))) (node (node (lf 11476885643) (lf 63225610018867) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 47832447000599) (lf 4094124083) (lf 1085497268139327664) (lf 12214362166)) (node (lf 53328528793629) (lf 7047159881) (lf 3522841) (lf 16644874360)) (node (lf 11879653513) (lf 5973385237) (lf 3375457) (lf 11879653513)))) (node (node (node (lf 1204359) (lf 1417261) (lf 53332287348761) (lf 3244397)) (node (lf 113810124955787) (lf 3825639445) (lf 136904835915977) (lf 15435874332)) (node (lf 118209782145171) (lf 12685107373) (lf 136905641320629) (lf 133053390143546)) (node (lf 417827) (lf 15772246155) (lf 3457327) (lf 417827))) (node (node (lf 11208302727) (lf 8707709976289488486540) (lf 136354006106264) (lf 3506553)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 130307900334283) (lf 128653464518686)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 942187) (lf 128656685744206)) (node (lf 1876149) (lf 113813011087502) (lf 3350935) (lf 1876149))) (node (node (lf 1138699) (lf 7583703085) (lf 827491) (lf 113259361976336)) (node (lf 14161207443) (lf 8120639513) (lf 1974385) (lf 1876131)) (node (lf 10478020867438799962124) (lf 118211393151111) (lf 3326211) (lf 16107044960)) (node (lf 3288670247) (lf 131955422773448) (lf 3440975) (lf 3288670247))) (node (node (lf 11543879818) (lf 92487031301390908245950482) (lf 127008828350631) (lf 117657945423896)) (node (lf 30238650327047) (lf 3959840795) (lf 7852679219) (lf 12214640694)) (node (lf 2214846481) (lf 15638012103) (lf 3408159) (lf 136354877866086)) (node (lf 15637749897) (lf 1540279456911474758) (lf 3514795) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 53332287332377) (lf 3457393)) (node (lf 927828394321764486) (lf 12148170901) (lf 132506789159081) (lf 16643981340)) (node (lf 118209782145159) (lf 1499295) (lf 2039929) (lf 786499)) (node (lf 1466531) (lf 7315529805) (lf 3277107) (lf 1466531))) (node (node (lf 11208417415) (lf 166029477363726) (lf 14161633435) (lf 3219847)) (node (lf 1812127763) (lf 12282388647) (lf 129758144512202) (lf 12214255651)) (node (lf 17044376608787) (lf 47834058006599) (lf 2007277) (lf 14362083414)) (node (lf 6912548903) (lf 53331750412361) (lf 3506497) (lf 6912548903))) (node (node (lf 2885902347) (lf 132503030833297) (lf 1876195) (lf 126453501706256)) (node (lf 7748434236364146507923) (lf 101717107875993) (lf 1657386792527724592) (lf 15704809578)) (node (lf 1288047087694594062) (lf 1035941177416278150) (lf 3514795) (lf 15436914790)) (node (lf 3288670217) (lf 12470512450370236071954) (lf 3277139) (lf 3288670217))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 127558852591782) (lf 128653061865496)) (node (lf 84023517438318590189256710) (lf 12685107371) (lf 63228563054643) (lf 131953610063926)) (node (lf 2214830097) (lf 14027399305) (lf 3522847) (lf 133057014022256)) (node (lf 7181017131) (lf 118211661586583) (lf 3260771) (lf 7181017131)))) (node (node (node (lf 2617319431) (lf 12684992683) (lf 66526963769369) (lf 3277173)) (node (lf 97317584773263) (lf 16443187381) (lf 9150634525732254580904) (lf 102265185058846)) (node (lf 7896026205551489900678) (lf 175925887434784) (lf 1693419988130136120) (lf 16107044931)) (node (lf 1384611) (lf 1504246261309063182) (lf 3424567) (lf 1384611))) (node (node (lf 9740205152083657170950) (lf 401453) (lf 193520556703776) (lf 3416479)) (node (lf 5570256915) (lf 1515577) (lf 129207784521898) (lf 548899)) (node (lf 10671579283) (lf 98531217821732469624815622) (lf 16376496316) (lf 128657222615126)) (node (lf 100616656707719) (lf 62128917192781) (lf 3293509) (lf 100616656707719))) (node (node (lf 13624254603) (lf 131953275011216) (lf 1892455) (lf 136349106503696)) (node (lf 17044108140563) (lf 136901614182553) (lf 132506990739664) (lf 16241680498)) (node (lf 720663361889681550) (lf 5436416071) (lf 3457297) (lf 16108003440)) (node (lf 12416524455) (lf 16309182611) (lf 3473751) (lf 12416524455))) (node (node (lf 2080497671) (lf 133603213598867) (lf 62129454243913) (lf 10603446300)) (node (lf 87421443301511) (lf 1548349) (lf 133605898215603) (lf 113262180548666)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 3260709) (lf 53328528744465)) (node (lf 102815948431499) (lf 972895731106496662) (lf 3424615) (lf 102815948431499))))) (node (node (node (node (lf 548875) (lf 1053944578930204834) (lf 66526426882133) (lf 3309929)) (node (lf 87420906365063) (lf 4094074931) (lf 136905372803303) (lf 14362001436)) (node (lf 118209782161559) (lf 4094009373) (lf 2007157) (lf 126456320278586)) (node (lf 10805821584) (lf 15772278987) (lf 3309867) (lf 10805821584))) (node (node (lf 4764917767) (lf 15906250925) (lf 136354006221000) (lf 3424633)) (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 7181459499) (lf 10604027934)) (node (lf 6789122479188201341064) (lf 680003) (lf 136905573990584) (lf 13825253454)) (node (lf 1876137) (lf 936862535504150670) (lf 3359035) (lf 1876137))) (node (node (lf 92919001391241) (lf 925745) (lf 1053968771944571042) (lf 100065222246416)) (node (lf 14161191059) (lf 66524279136281) (lf 15906726061) (lf 14362632278)) (node (lf 837756402512576650) (lf 118210990497927) (lf 3260675) (lf 1876064)) (node (lf 1035927981128999074) (lf 114912858284177) (lf 3244363) (lf 1035927981128999074))) (node (node (lf 13624369291) (lf 32439284424723) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 30238650327059) (lf 4094124075) (lf 1990771) (lf 113261912113206)) (node (lf 18144022437905) (lf 5973286921) (lf 3244315) (lf 128658296356966)) (node (lf 15637815465) (lf 7852433429) (lf 3440993) (lf 15637815465)))) (node (node (node (lf 1335431) (lf 3288703019) (lf 66526426882121) (lf 3285391)) (node (lf 113810124955783) (lf 4094074901) (lf 136904835915945) (lf 15704342556)) (node (lf 100615985488007) (lf 103916332548268) (lf 16443662517) (lf 136351925076026)) (node (lf 811043) (lf 128656686538890) (lf 3506479) (lf 811043))) (node (node (lf 10134610055) (lf 3288653839) (lf 1728715) (lf 3539321)) (node (lf 1204243) (lf 12416639155) (lf 130307900334251) (lf 131951999451166)) (node (lf 7969822190145161576584) (lf 1876169) (lf 942139) (lf 131955220676686)) (node (lf 1026919682631073954) (lf 1712209) (lf 3375425) (lf 1026919682631073954))) (node (node (lf 1812062219) (lf 3288670225) (lf 860261) (lf 117657408552976)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 62129454063665) (lf 15435874339)) (node (lf 1302559) (lf 127007486173319) (lf 3350935) (lf 16241279072)) (node (lf 3825541159) (lf 114912791167120) (lf 3457359) (lf 3825541159))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 127558852821190) (lf 10201333784)) (node (lf 47830836371463) (lf 3959775259) (lf 64329148424243) (lf 15369420854)) (node (lf 53328528793617) (lf 13490512009) (lf 3440927) (lf 131957099724906)) (node (lf 8560118009301034123400) (lf 1540279456911474710) (lf 3539297) (lf 8560118009301034123400)))) (node (node (node (lf 89070240874630) (lf 3288702989) (lf 66526426865689) (lf 3482023)) (node (lf 927828394254614662) (lf 16443154611) (lf 136904835670185) (lf 10603487262)) (node (lf 6715326495144419672198) (lf 12483739806) (lf 66527500640313) (lf 827459)) (node (lf 1859747) (lf 5436448781) (lf 3309875) (lf 1859747))) (node (node (lf 13355901063) (lf 166029477330958) (lf 14094516378) (lf 3244411)) (node (lf 3422740499) (lf 12282388631) (lf 129758144512170) (lf 12215148598)) (node (lf 17044376608779) (lf 56630687948871) (lf 16443613373) (lf 14362124374)) (node (lf 6912663591) (lf 62128917192783) (lf 3522881) (lf 6912663591))) (node (node (lf 5033385995) (lf 132503030800529) (lf 1908965) (lf 128652524994576)) (node (lf 99516071190675) (lf 136901614297257) (lf 1657386792259289136) (lf 16107044899)) (node (lf 1288047087694561294) (lf 1035945575462789254) (lf 3547567) (lf 15704342629)) (node (lf 7046832169) (lf 16309215443) (lf 3342675) (lf 7046832169))) (node (node (lf 5301739535) (lf 102816619585683) (lf 127008761233574) (lf 131951596797976)) (node (lf 87421443301523) (lf 12550824107) (lf 134706483716307) (lf 133053121708086)) (node (lf 53328528777233) (lf 15638143177) (lf 3178789) (lf 136355548954736)) (node (lf 7181131819) (lf 118761685926086) (lf 3309923) (lf 7181131819)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 136903762043081) (lf 3309941)) (node (lf 114909770817679) (lf 12685058197) (lf 9150666052578913616040) (lf 10603749406)) (node (lf 7896026205551422750854) (lf 175925887369248) (lf 1693419987324829752) (lf 16241279043)) (node (lf 1417379) (lf 1504246261309030414) (lf 3473719) (lf 1417379))) (node (node (lf 84122371432583) (lf 7583703085) (lf 1585320401054597152) (lf 3383707)) (node (lf 5570453523) (lf 3825655861) (lf 1941613) (lf 1335363)) (node (lf 10671579275) (lf 118211393167559) (lf 3162371) (lf 131955757547606)) (node (lf 127005875314855) (lf 53331750395921) (lf 3342661) (lf 127005875314855))) (node (node (lf 10403045515) (lf 131953274978448) (lf 57731273252903) (lf 10200776728)) (node (lf 17044108140551) (lf 833265998702641304) (lf 132506990739632) (lf 16643981347)) (node (lf 1318945) (lf 7047028807) (lf 3162391) (lf 16241279077)) (node (lf 11342766217) (lf 133055269986450) (lf 3490135) (lf 11342766217))) (node (node (lf 43432789794823) (lf 6863008549520194945170) (lf 66528037642281) (lf 12214255644)) (node (lf 100615985504407) (lf 4094124085) (lf 134156727894226) (lf 117660227125306)) (node (lf 6509830169) (lf 1663051) (lf 3309861) (lf 6509830169)) (node (lf 129205167038635) (lf 118761685827734) (lf 3457383) (lf 129205167038635))))) (node (node (node (node (lf 9518817198302440800262) (lf 1053936882281627786) (lf 53332287348809) (lf 3342697)) (node (lf 113809185431687) (lf 7852171315) (lf 132506789404873) (lf 786460)) (node (lf 100615985488019) (lf 11658617006051033448476) (lf 13724904574675183108148) (lf 128655343566906)) (node (lf 319523) (lf 13893197963) (lf 3359023) (lf 319523))) (node (node (lf 9597689991) (lf 12684992653) (lf 119311374549144) (lf 3449251)) (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 7181262891) (lf 15369224222)) (node (lf 7969714099905612644488) (lf 811075) (lf 136904768684216) (lf 15369617486)) (node (lf 1482925) (lf 114363102478478) (lf 3244349) (lf 1482925))) (node (node (lf 110511187435657) (lf 7583703057) (lf 1089997568963535010) (lf 102264245534736)) (node (lf 10403111059) (lf 8120639541) (lf 16175177901) (lf 786467)) (node (lf 33537051025429) (lf 127007083520135) (lf 3285391) (lf 15435874400)) (node (lf 1035920284480454790) (lf 132505178595473) (lf 3342667) (lf 1035920284480454790))) (node (node (lf 13624500363) (lf 63225878470707) (lf 128108608643271) (lf 10201096216)) (node (lf 47830836371475) (lf 4094124059) (lf 7852679267) (lf 117659958689846)) (node (lf 2214846489) (lf 14027399367) (lf 3391773) (lf 131956831289446)) (node (lf 12416524425) (lf 1761367) (lf 3473761) (lf 12416524425)))) (node (node (node (lf 1204363) (lf 4094009387) (lf 66526426882073) (lf 3375473)) (node (lf 711647915559436422) (lf 7852236853) (lf 136905372803273) (lf 16107044892)) (node (lf 118208171532423) (lf 1532087) (lf 16712114357) (lf 13825065027)) (node (lf 1368227) (lf 5436448843) (lf 3522863) (lf 1368227))) (node (node (lf 11208351879) (lf 2886000655) (lf 1728667) (lf 3162491)) (node (lf 1812111379) (lf 101717107957911) (lf 130307900137643) (lf 133051511095326)) (node (lf 7969822190145161560200) (lf 1867976) (lf 876603) (lf 133054732320846)) (node (lf 1368103) (lf 53331750412365) (lf 3440961) (lf 1368103))) (node (node (lf 2885804043) (lf 7583703081) (lf 893029) (lf 9664462864)) (node (lf 14161240211) (lf 101717107974297) (lf 1657386792527921232) (lf 15436374118)) (node (lf 17044242358287) (lf 127008023044231) (lf 3449251) (lf 16643981408)) (node (lf 2751782921) (lf 1728595) (lf 3490127) (lf 2751782921))) (node (node (lf 17043571204107) (lf 133602945179827) (lf 127558852821158) (lf 15369175064)) (node (lf 47832447049751) (lf 11584825526706189451290) (lf 7718330419) (lf 126456051843126)) (node (lf 6509830175) (lf 14564335817) (lf 3473695) (lf 133056611369066)) (node (lf 1400875) (lf 1540279456911376406) (lf 3162467) (lf 1400875)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 66526963769417) (lf 3506545)) (node (lf 82209907429036952849072136) (lf 12685090997) (lf 9150666052579048063144) (lf 10940039198)) (node (lf 7895918115861830975622) (lf 4094107697) (lf 1693419988130267224) (lf 15435874371)) (node (lf 434221) (lf 1695823) (lf 3326259) (lf 434221))) (node (node (lf 13356032135) (lf 166029074677774) (lf 193520556769360) (lf 3277179)) (node (lf 5570224147) (lf 12282290327) (lf 129758144315562) (lf 12482723875)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 2007229) (lf 15369683030)) (node (lf 6912532487) (lf 53331750412305) (lf 3547567) (lf 6912532487))) (node (node (lf 9597722763) (lf 97318323159184) (lf 1941733) (lf 131951059927056)) (node (lf 12080816274) (lf 136901614297241) (lf 132507057856721) (lf 16107462768)) (node (lf 1288046537603203086) (lf 1035945575865442438) (lf 3383707) (lf 15705350250)) (node (lf 7046897705) (lf 14430134419) (lf 3359063) (lf 7046897705))) (node (node (lf 2080497675) (lf 133603213631667) (lf 1908841) (lf 133051108442136)) (node (lf 100615582834835) (lf 12550824091) (lf 134706483716275) (lf 136351656640566)) (node (lf 6509830173) (lf 14564270217) (lf 3195173) (lf 136355683172466)) (node (lf 7181000715) (lf 972895731106496662) (lf 3342691) (lf 7181000715)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 119311441666201) (lf 3342709)) (node (lf 97317584773257) (lf 16443154581) (lf 1925227) (lf 113260301500446)) (node (lf 84628054252200188107210772) (lf 175925618933792) (lf 136905641238713) (lf 16643981379)) (node (lf 1482915) (lf 1504245711217672206) (lf 3506487) (lf 1482915))) (node (node (lf 110510650499207) (lf 401449) (lf 1859683) (lf 83572547584016)) (node (lf 10134659219) (lf 3825655849) (lf 13429720636300764741676) (lf 13825064995)) (node (lf 12550660251) (lf 127007486189767) (lf 3187075) (lf 133055269191766)) (node (lf 127004935774343) (lf 62128917192777) (lf 3211591) (lf 127004935774343))) (node (node (lf 11476787339) (lf 1466419) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 30238650343447) (lf 1116994424628740264) (lf 132506990543024) (lf 16644333688)) (node (lf 18144022470681) (lf 5973352521) (lf 3424537) (lf 16242221170)) (node (lf 15637749927) (lf 7852433491) (lf 3539287) (lf 15637749927))) (node (node (lf 5301723143) (lf 8929043885775664726162) (lf 108807456308923179341512744) (lf 12482723868)) (node (lf 118208171548823) (lf 4094124077) (lf 134156727894194) (lf 12483035194)) (node (lf 6509830161) (lf 58829174317131) (lf 3326245) (lf 6509830161)) (node (lf 129204227498123) (lf 118211594469526) (lf 3506535) (lf 129204227498123))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a3bcc3d507e9 0x113c25f477b848e 0x1df61da8398889f 0xe9a3bfc36f065d) (w 0x13523c0c3ab06ce 0x1c41194783848a 0x17e631e85f88f0b 0x16b42b4c63d0ad1)) (q (w 0x16223c4c1510f0f 0x1e362fd878b8c4e 0x1e3e3a384790e9d 0x19d23c8c63d0b59) (w 0x1e4e3ba874b0836 0x16d23cac05f011d 0x1e5e18f85b58aaa 0x1e662fd86270ad9))) (q (q (w 0x15c418f85530b65 0x1e7631386248f37 0x1e8628c879f8b5e 0xdbc21547a3863e) (w 0x1e9e221846c8f4b 0x161a3d4c41f065d 0x189c2f247ab8c7a 0x5bc21e46258c4a)) (q (w 0x1ebe23c85168f5b 0x5543d8c5690bc5 0x1ed631e86228f67 0x178a3dbc79d0f5d) (w 0x17e431147b98c7a 0x11e43d7845f0f77 0x169631e85a48f7b 0x1efe35683c10c85)))) (q (q (q (w 0x6642dd85e10af9 0x146c3cf831e8f83 0x1f162a885fc8f87 0x16622c3c7910b0d) (w 0x77c24e47918f6a 0x1f1e3bf83a88f6b 0xcba3e4c63d0c1d 0x15542b947cb878a)) (q (w 0x15e4310860a8ae7 0x8c225fc199097e 0x1eac30747cd836a 0x1f46122831e8f9f) (w 0x1f4e2c586150add 0xe8a3eac3010d1d 0x40c1fe47d78f96 0x1e0e23c87828fb3))) (q (q (w 0x1f6e34d81f50465 0x1f760b7816b0c9d 0xc7c21e851509a9 0x1f7e2d685e30c1e) (w 0x1f860c9827b0029 0xa922c8c6310b21 0x11f426847e38586 0xdbc1fe42418482)) (q (w 0x1f4c0a9447d86ce 0xb9417382370fcb 0x5a406f81548fcf 0x1fae148827c8fd3) (w 0x1fb610d821f0a75 0x136a2d2c5a50b59 0x130425b47ef8982 0x1fce21085268fe3))))) (q (q (q (q (w 0x12ca3fac5090a01 0x1e1c0aa47f78982 0x123c29047f9863a 0x1ff636280148ff7) (w 0x16cc3ffc5eb0bd1 0x1732401c43b1003 0x17ac2e748058c2a 0x166a403c58d0b9f)) (q (w 0x1ec421d48098a9e 0x2036401831c9017 0x52364c6c90029 0xd241d146b98d72) (w 0x162e2a8858a901f 0x14ea408c5b1046a 0x6ac22b8459061a 0x1b2c00a48138352))) (q (q (w 0x166240ac32f0d97 0x1e4415448178c7a 0x206e3cf851a9033 0xaa440ec8170b59) (w 0x20862a9859e903f 0x1762411c5710552 0x20962b685d98c4e 0x18f42eb482787de)) (q (w 0x20a6404856c8baf 0x20ae2b888210555 0x163a35ac6b50029 0x163e11a85558aaa) (w 0x1d02416c5d90b95 0x1bda417c6e70586 0x20c637486e70812 0x15c2419c5d70bc5)))) (q (q (q (w 0xb0c3a745538aa6 0x18cc2bb45718dd2 0x164a2d1c1990b46 0x151e2bd826d0a8e) (w 0x164e39b86c50359 0x14ea362c5b90655 0x15fa41ac45708b2 0x1f022a6c1990a9a)) (q (w 0x1492145c32b0516 0x116427f457f8a12 0x1eac2f147c188a6 0x20e6400831c906f) (w 0x13fa41dc3d707f1 0x110c25a483d8a12 0x2106408831c907f 0x1722421c13b0029))) (q (q (w 0x211e2f188458c7a 0x17ec2314849873a 0x213628485209097 0x212a427c8050add) (w 0x1e2c2cd454f8a9e 0xe8c030808e8b37 0x209c0aa478b8752 0x1c14180868a9097)) (q (w 0x1a44180870a90a3 0x21563cd815490a7 0x52166c5a30599 0xa4c06b45a38d82) (w 0x114c22c84fc8d83 0x8d43e9815490af 0x71e0c781c690b3 0x216e0ec81df09c1)))))) (q (q (q (q (q (w 0x137c26e83710935 0x1aa409b868a90bb 0x1164291485f8e0a 0xdd4270486188aa) (w 0x1544309486386de 0x86c11484b690cb 0x182631e86088453 0xc7a31ec34d0751)) (q (w 0x1f3c26848678486 0x21ae0f4885c90d3 0x21b60d081a705bd 0x7121c6c38d0869) (w 0xd2c01c486f83b6 0x21ce3d483f690e3 0x8da43ac34b0755 0x18c429e459b8b36))) (q (q (w 0x21de0cc80070aea 0x14620fbc1f303ee 0x224323487988ee 0x146a43dc6fb0d36) (w 0xb0c3b8487d8836 0x8cc2c3831c90ff 0x14fc29e80069103 0x14fe1b383548a7b)) (q (w 0x155e2ab8599054d 0x1472441c0350751 0xe9a442c2a90f22 0x19e229fc3ab0a7e) (w 0x712443c2c10586 0xf0c19741c5831e 0x222e162851a9113 0x21f2446c43f0965)))) (q (q (q (w 0x6d4232487d858a 0x6542298446911f 0x22462a8859c888f 0x224e03180650975) (w 0x12ea44ac3850755 0x1f8a44bc05f00c2 0xc7a44cc31f103a 0x11e428e489b8586)) (q (w 0x227e26084b4913b 0x172626a87c90b91 0x21c22a8c5510b61 0x184a3e4c1d903c6) (w 0x184e18f85518aa2 0x8ca438c7a90259 0xf5c21a486990d2 0x207415348a18282))) (q (q (w 0xcba452c31b1147 0x22442fe48a7867a 0x22461e183a88bfb 0x8ca454c48709b5) (w 0xe1421a48ab8f9e 0xdb41b581ec915b 0x9141218656915f 0x22ce19f83a89163)) (q (w 0xffc1fc836906a5 0x22de19e83fc916b 0x17ea45cc3d50869 0xd241d545fb8c4e) (w 0x206640c85189177 0x22f6019803707fd 0x126a45fc47d065d 0x126e26d84df03ca))))) (q (q (q (q (w 0xcba460c34b07fd 0x68412d48c386d2 0x17f4154425b84ba 0xa4416e425d88c6) (w 0x14940f484988bfb 0x22ac26948c58a42 0x198633080149157 0x52463c809054d)) (q (w 0x10fc27f419b8336 0x232e23b85229193 0x10e2222c4530889 0xf0421e48399072) (w 0x185e2f58616919b 0x1f62467c3d507f1 0xe141d147d98f52 0x234e205843891a3))) (q (q (w 0x235629081e90a49 0x235e1ff836907f1 0x2366153881d063d 0x13ac2a3c5470331) (w 0xf543b948db850e 0x20941f648dd8a5a 0x1ec421c48df82a2 0x238e13b850291c3)) (q (w 0x23961b8836708e5 0x239e153882902a9 0x138240dc81b0635 0x20cc21e48e9890a) (w 0x1382476c3ef11d7 0x1474477c23908ee 0x10f2478c2cb063e 0x542479c1530f62)))) (q (q (q (w 0xd241ff48f5826e 0xea4017878a91ef 0x19402e83a691f3 0x17a630b85e891f7) (w 0x133a30bc27709fd 0x12ea23dc47b077e 0x20842ee48fd8716 0x23fe12f82a69043)) (q (w 0x552480c829054d 0x133a481c3ed104a 0x7640e34905876a 0x16f62de832a920f) (w 0x10e42ccc7b90b31 0x1b40aa47b9854e 0x17762f585dc9213 0xfe22d0c5b70b41))) (q (q (w 0xe8a485c3f5006a 0xc41d1490d875a 0xb41d5490f874e 0xfd2488c8c10696) (w 0xd521a9c90b06a6 0x134a489c3a3121e 0x3bc0a84915876a 0x17bc31885b8922f)) (q (w 0x11e422f45b98656 0x17942ec83ec9233 0x11bc0ed85269237 0x6f4237491d891a) (w 0x11d2490c48d123f 0x1ed423a4923869a 0x121429047b588da 0x7bc1be84b6924b))))))) (q (q (q (q (q (q (w 0xcae2dd832a924f 0x10ea2ddc6250a2d 0x24ae1cd8929908e 0x24b61db816d00e6) (w 0x15bc0a9492f86fa 0x10f22e6c5cd0c2a 0x50c21a48499092 0x3840b488ec9263)) (q (w 0x24d607782a69267 0x1df249bc3ad09a9 0xd241fa4939866a 0x24f624284da9277) (w 0xe72039c07302a5 0xb0418f493f8662 0x1b0606186c09283 0x70a222c1950889))) (q (q (w 0x116428841c3831e 0x11260ca84488a23 0x80a13fc19304fd 0x64410242038322) (w 0x81e0c88206840b 0x82213ec19304f9 0x115c26442098322 0x125e22a84968993)) (q (w 0x127224cc4550931 0x64c3f5449d88aa 0x21be0c7886e8fd7 0x141a23fc44d08fd) (w 0xc8419d450788a2 0xe0e19183828677 0x12020fcc18903f1 0x11342414481889a)))) (q (q (q (w 0x9b60c5826c8907 0xf4a135c18b04d5 0x61c0dc43d3864a 0xce619083388373) (w 0x110219bc321066d 0x1b7c421418d831a 0x210e22888da8883 0x1a0fbc18903ed)) (q (w 0x152c00345498a92 0x15062a080068a97 0x1a2a1c543000d 0x15d40cc40078a8a) (w 0x15d62bb81988a8b 0x6622bbc5790331 0x15f40cc45798af6 0x15ee31a85308333))) (q (q (w 0x14c22bec6370a61 0x18bc29846358c72 0x159e31d85668a63 0x156a2afc6270abd) (w 0x17ac2b0455b8c2a 0x158e2db85628ac3 0x15722dbc6310bdd 0x18c42c0455d8c62)) (q (w 0x160e31885828b03 0x1502298c6310a61 0x18cc2ba45418c66 0x17ae31085f08aeb) (w 0x15da2a1c6210a85 0x18342f945778c42 0x1e30680068bdf 0x17022bcc60d0af1))))) (q (q (q (q (w 0x17842a445c18bc2 0xcae2f0832a8a93 0x152a2cbc5ab0b2d 0x63c00a454b8b56) (w 0x67e0cf8014831f 0x520cac1950029 0x64c00a41918322 0x6760ce80148327)) (q (w 0x522d5c6bd0029 0x1b3c00a45e18d2e 0x17ce36d80148be3 0x52306c6d70029) (w 0x1b4c00a46158dbe 0x3600681ac802b 0x6b2008c0110359 0xc9c0c640138026))) (q (q (w 0x114c224418d8896 0x11260c58842835b 0x1faa225c1c104f9 0x340c942af855e) (w 0xc0418d46218022 0x18be2a884d28c4f 0xe7a318c5490b29 0x219426945cd8b9a)) (q (w 0x18de02f82068c67 0x18e618f879f0a39 0x137c26d823908ee 0x1a5e12f88c88c77) (w 0x63a35ec0e307d9 0xcac30246cf805e 0x15d4301847e8657 0xa9c275851888ff)))) (q (q (q (w 0x22522bac8090f3a 0x154426a46038662 0xcd422f4605863e 0x1b5e01883fe8da7) (w 0xfaa36dc1771071 0x8419d46df9066 0x23260be831a9087 0xd0c46dc48708d9)) (q (w 0x136a4a2c4431287 0x13724a3c36b06ce 0x4aa4a4c4df06e2 0x210c1cc494b853e) (w 0x110c25948438736 0x253e28684fe929b 0xe64028801d0a95 0x2dc1e94951873a))) (q (q (w 0x17524a9c3eb07de 0xfbc05b83d312a2 0x1441c140b787d6 0x181a4aac39d0732) (w 0x200421c46078a9a 0x11ca4acc31b12af 0xd0c24388d7056e 0x2576025853c92b7)) (q (w 0x171a4afc343065d 0x11ba4aac95512a2 0x5424b0c47506d6 0x10e24b1c0d90ae6) (w 0xc0436d491b9236 0xcc406c83fe92cb 0x25a61a783fc92cf 0x5424b5c94707e9)))))) (q (q (q (q (q (w 0xdd43f7496d9016 0x13044b5896f86de 0x143413984fe92d7 0x25ce19a83ea92e3) (w 0x4b409780bf01ad 0x4be2a6861e817f 0x70a4bac10f12d1 0xde237846d006e)) (q (w 0x11bc48e85270562 0x25e6247832e92ef 0x11b24bdc41d065d 0x108c197497d8916) (w 0x2606242897692ff 0x260e28782d10a45 0x149a4c2c2f30969 0x2626246898785aa))) (q (q (w 0x124426e81e10a4d 0xf6c281498b8982 0x263e12984e2931b 0x10ea4c8c8010879) (w 0x121422249938bd2 0x265e1ba832e932b 0x266628582730a01 0x149a2dcc5b90319)) (q (w 0x131c29d499b8576 0x267e2db8544933b 0x12624d0c0090229 0xd2423649a383ca) (w 0x269e10f8202934b 0x70a35ec40b0d79 0x17a426949a98562 0xfac01283389357)))) (q (q (q (w 0x25bc21249ad87da 0x18963128438935f 0x92e125824f0a99 0x552276c4ed054d) (w 0xbc0e149b181de 0x26d61ea84fc9367 0xe9a4dbc47708e5 0x42c1fc49b98712)) (q (w 0x50421a49bb87b2 0x122c19749bd87b6 0x27064538778937f 0x17b24e1c96f065d) (w 0x78427047978f2e 0x271e1ba8424938b 0x133c4e4c5e90879 0x2736204843c9397))) (q (q (w 0x11ca491c1c11245 0x24ea4e7c1c1069a 0x27461a483fd0196 0x1ed24e9c3890405) (w 0x10f23dac46d06ea 0xb6c29345bb8b76 0x25f24ebc48d13ab 0x17a426a497d867e)) (q (w 0x276e1e088cd13b3 0xfd24eec3410751 0x14924efc3d5067a 0x1dfc29049e18a1e) (w 0x279606f88e693c7 0x279e01980cb031d 0x7e24f4c34b07f9 0x10f24f5c5450b06))))) (q (q (q (q (w 0xa2a4f6c2cb0f2e 0x74410a839507c6 0x10d20a4c14b0292 0x10d20a5c38507b6) (w 0x8561eb83ff0742 0x10ea145c2cb0ded 0x110c25d43958bda 0xf8e3e383fc8743)) (q (w 0xe1c1d349ef8696 0x27ce1c283a693e3 0x27d620d82cb12b1 0x15124fbc5870465) (w 0x6624fcc23b047e 0x1ad24fdc23b047e 0x27f637680130022 0x27f24ffc2c90a99))) (q (q (w 0x53c47649fd801a 0x280622384ba829f 0x141a425c0e11095 0x1bb44fe412f825e) (w 0x91423c863893fb 0x14743dd84628c73 0x21c04186b48f77 0x1ad43f0898c9407)) (q (w 0x9cc28584fe940b 0x28262f18438940f 0x282e06388fb0d69 0x141a506c33f065d) (w 0x133a30ec2870c3a 0x173c1d883990722 0xe462fc860f0bfe 0xd2e1a580870751)))) (q (q (q (w 0x9fa267c3c30745 0x279c1fe4a0f852a 0x6bc4424a1187ea 0x284e236847508ee) (w 0x64a40fc81f063d 0xa5413e4a158192 0x140a50bc50309fa 0xa542814a1987aa)) (q (w 0x21da14ac3d509fa 0x9f42814a1b841e 0x207a50ec3d5052a 0x77c0e1481f8582) (w 0x12ca50fc46d08ea 0x11ca4d3c4bb134e 0x235c1974a2186ea 0x288e1a4847491af))) (q (q (w 0xeac1d38367065d 0x289e1a48a1e944b 0x21da514c3850975 0x191a0dbc1b70366) (w 0x12f425b4a2b848e 0x28be2c18544945b 0x1d4a133c2670549 0x28c62298455134a)) (q (w 0xf8a4a0c2451281 0x161c11843e38692 0x28ce1a484728b0f 0x28d61ba836b07f9) (w 0x28de2d688170549 0x28e6017803108e9 0x28e41ff83d50359 0x257c1ff4a3b8062)))))))) (q (q (q (q (q (q (q (w 0x28fe23b84d0947b 0x24c2516c1ef1459 0x6d43a34a4187ba 0x22461a088909487) (w 0x18f2522c48508dd 0xcfc5104a47811a 0x292e1b583549493 0x206a1aac36906a9)) (q (w 0x123c26d4a4d8a0a 0x12d42628620949f 0x1fac148845505ea 0x294629288d50a42) (w 0x13fc17a842d0975 0x148a17ac50909fa 0x9f43f581ab132e 0x13f40688a5105ea))) (q (q (w 0x21a217ac50909fe 0x2043214869848a 0x1c43254a5180ea 0xe72529ca510d3e) (w 0xed44e54a55866a 0x290e52186e89397 0x1a0a52bc0ef07d9 0x296637d869f026e)) (q (w 0x1c2435681370d1d 0x297606f885494b7 0x239a261c4c30969 0x10b427e4a5f81de) (w 0x298e1da839a94c3 0x172a532c24509a1 0x342f9454f8a9e 0x1ae2533c75f0022)))) (q (q (q (w 0x4c3818011001a 0x3400885e094d3 0x29ae35380130d4e 0x10ea536c5110a75) (w 0x189428d4a6f876e 0x29ce1a6803894e3 0x11d253ac96106a1 0x110c2374a778886)) (q (w 0xc2c2628a6c94f3 0x29f62fc846094f7 0x1cb253fc4c50969 0xe6a540c3b70782) (w 0x130426e4a83908a 0x2a1e1ec88b4950b 0x14ea544c3b70879 0xcd43724a8b8a12))) (q (q (w 0x2a3e03580a0951b 0x104548c0d70249 0x132429d4a9381f6 0xfe44858114952b) (w 0x2a6651b8318952f 0xea54dc4b70d55 0x10ea00dc3650036 0x11e4268403b876a)) (q (w 0x216a54ec24506cb 0x124c237846d06ce 0x94c12a8a6a953f 0xfac41683989543) (w 0x2a8e24284dc905b 0xe6c1be84a71535 0x178c2aa88450466 0x864529843b0bda))))) (q (q (q (q (w 0x19ec0ba89490472 0x1a7c35183ad098e 0x2a6e1e486430786 0xcba552c52d0d5d) (w 0x1aaa54dc6a71536 0xc2429d4aa78a5e 0x25e42704aa98a1e 0x1aba556c6a71557)) (q (w 0x135c4f14aaf8a56 0x1e5c21c49e38d4e 0x25fc15d865f02fa 0x1a9c29085230802) (w 0x8e426c86a30a1e 0x143c55489e3155a 0x278e2848aae8f2f 0x2ab64c588d50d56))) (q (q (w 0x1dfc557c4911389 0x278c2914ab18d4e 0x1dfc3f786ab1562 0x278e24886a7155a) (w 0x2ab6357852b0d55 0x1e5e3cb89e314d5 0x1e5c34d85091549 0x143c29049e391aa)) (q (w 0x2ace353832e9563 0x130429d4ab5891e 0x29ac55a8ab0956f 0x1fbc55349e393c6) (w 0x1e5c34d86a70efe 0xcba3cbcab513c6 0xdd424e49e38792 0xdd41b487a6954f)))) (q (q (q (w 0x2ad619f8ab29563 0x80a1a8ca3d06a1 0xdac1a84ab980ce 0x32455c81a1006e) (w 0x1a9c00580d104f2 0xcba1a8cab50886 0x1a9c1a885e1068e 0xd1c559435180ce)) (q (w 0xd4603383510fc2 0xcbc1a383db0bc1 0x1a9c03383510a06 0xe2c2f043518886) (w 0x201c11a4abb87b6 0x2afe29984fc957b 0xd4425a83471576 0xd46353832f0886))) (q (q (w 0x8c452982390149 0x13843564abb846e 0x190c528839d0772 0x9bc4a74ac1814a) (w 0x76453580371587 0x2aec2c685cf1582 0x1a7c198889700b2 0x12ec0f7894d043e)) (q (w 0xdb41b5836706a2 0x2acc4b081af156a 0xf6c55f40598886 0x2acc1a380590bc2) (w 0x1662218351129a 0x29ac26287ed107d 0xbd427f826f1242 0xcba1a8c4430a12)))))) (q (q (q (q (q (w 0x2b0c5354921890e 0x77c00481ff143e 0x1643d3844308ea 0x2ad650382029567) (w 0x2aee27f82730405 0x77c10f8a6b0a1a 0x1643d3844308ea 0xc3c1014abf9566)) (q (w 0x16444fc82309583 0xaa415280b504da 0x146431685550b42 0xb8435286950586) (w 0x1e9c23b84e50406 0x141414081ef035e 0x2aec56086990d62 0x11d455981a7156a))) (q (q (w 0x146205ac44300b2 0x2aee3ce8ab58586 0x287a225c44b0bc1 0x11d4225800b04f2) (w 0x7f4559898d0897 0x11d40ef80b514d6 0x2b0602c87a70886 0x162254dca9b09bd)) (q (w 0x190c12382311576 0x28e40e080a50d32 0x2b041b883790bc2 0x1ac454d86ad093a) (w 0x112c27f85050a12 0x29ac10c821d03fa 0x7bc5598abf016a 0x11d40ef81af08ee)))) (q (q (q (w 0x2d602c87a70886 0x153420a861f0a0d 0x90428e8519047a 0x205c432862309a2) (w 0x197c16282a50b3a 0x1a5450f80330256 0x1a6423a81af0d4a 0x97c13782910526)) (q (w 0xde4140850d09fe 0x1ab424e87b514d6 0xd4426084c50d62 0x77c23b84e50d4e) (w 0x12f402c87a708ea 0x16622180b5096a 0x199205ac2b707f9 0x198a11ec70d081e))) (q (q (w 0x1272120c6f7081e 0x103c336429386e2 0x102c3a743518812 0x19aa1a8c3510cf2) (w 0x197a20ac7330836 0x10543a0444b8836 0x102c390441586a2 0xdac1a9459d8cd2)) (q (w 0x102c3394a9b87ea 0x11142814ab38e92 0xe6c49386aa9577 0x294c1db87db0466) (w 0x1aba3edc6430d3e 0xdac293492780b2 0xc4c34d4abf87ea 0x5fc3514ac1861e))))) (q (q (q (q (w 0x1b923eec7dd0c86 0x1b92562c6f3076a 0xed421e4ac78102 0xc040bb880c9593) (w 0x6e0e7801a9597 0x18720e7c0130c41 0xf0c527461d89d6 0x29ee0d38a7a8c43)) (q (w 0x24ca55fc41d157d 0x68c54949338816 0x6de0c381b69527 0x24a51dc02d1475) (w 0x46a048c0910012 0x2a4a049c1190016 0x5f44fa41198016 0x132610f84c88237))) (q (q (w 0xcd41db80750739 0x1c0e3818a6893eb 0x51236bc02d0dad 0x2892534c0090016) (w 0xcd42314a93870a 0x115422b84dc959b 0x11bc4b0849c959f 0x2ae655c84b295a3)) (q (w 0x8641014ad3896a 0x2b5641f894d00ce 0x2242240c6070901 0xee43914607811a) (w 0x11e435843b98c9e 0x4c30a4ad78d52 0x2b663b1800d0022 0x14fa53aca7508e9)))) (q (q (q (w 0x10d21c4c0090712 0x45256dc1ad09f6 0x14444ce4add818e 0x1a6034822a8a23) (w 0x3400880130329 0x4c0c74adf88a6 0x16a62bc85a895c3 0x1462120c2410dcd)) (q (w 0xf544854ae388f2 0x4d4099854a95cb 0x24c61c5893095cf 0x2ba6222834f08e5) (w 0x190a575c33507e1 0xcd434f4aed848e 0x2de19a80b695df 0xb1420780e31109))) (q (q (w 0xb4416a8ade910b 0x41c086866095e3 0x440068014820f 0x642086c7570026) (w 0x168a579c013001a 0x1c9c0098011001a 0x1ca40da86e495eb 0x1e363c6823495ef)) (q (w 0x2be629584390e99 0x148a57dc485006d 0xcac2414afd8a12 0x1a610480688657) (w 0x1c1a104c0750e5d 0x19aa241c52d0a56 0x97257fc0ef01be 0x38437e425d836a))))))) (q (q (q (q (q (q (w 0x1b9a580c6650d36 0x2bfe57f866301c2 0x5960b281690c9d 0x2162533c01314cd) (w 0x201c1cd4b03836a 0x6d43b548078466 0xf1c2704b058dee 0x2c261ea88d6960f)) (q (w 0x2c2e1b583750ef1 0x2c361b3836f0ef1 0x1eca587cb0b065d 0xe7a3d9c03b0102) (w 0x2c4e19a8b118102 0x286a58ac0ef0551 0x2c5e11a8231009e 0x184e12286131539))) (q (q (w 0x139e28c84e708c1 0x1f8c23085050d2d 0x1e7440485fb0a32 0x2c660fe8a7e8d2f) (w 0xc7258dc1ef0461 0x59c18d4b1d848a 0x9941554b1f8582 0x3e408181909643)) (q (w 0x2c9604087229647 0x1d32593c08110b1 0x1c442a4b298a5a 0x165c30f4b2b8486) (w 0x116422a85208b2f 0x2cbe0f08258965b 0x29c05181e304b1 0xb6416d8af49663)))) (q (q (q (w 0xb0445189409667 0x1d0420a89ec9147 0x1a824f6c66b0e66 0xe143904b3580e2) (w 0x2ce64948398966f 0x7e2464c2cb1191 0x13e1188235009e 0x27fa59dc1af12c1)) (q (w 0xc743e882ff05fa 0xec59b49ff848a 0x2cf603689f2966f 0x269a59fc961065d) (w 0x23443904b41870a 0x10ea5a1c3ad076a 0x20c0ca4b458ffe 0x1c8432689f3010e))) (q (q (w 0x2d1e1d683b50782 0x18f25a4c06d0751 0x14b439f4b4b810e 0x2d3e1c389e6969b) (w 0x27c25a8c385121d 0x121429149f18106 0x2d560b7873296a7 0x2a125abc0eb0a79)) (q (w 0xf0421d4b598912 0x21e25aec7ff16b7 0x14bc39d48798a0a 0x2d8620885bc96bf) (w 0x14e45b1c949065d 0x15b417188c696cb 0x16b458f48c782a2 0x2d3437e4b1f8ad2))))) (q (q (q (q (w 0x2da60d782a496cf 0x2dae284897f0a49 0x25245b6c5330a41 0x2a2a5b7c48f10c6) (w 0x14b439d873f098a 0x7d40c64b718a5e 0x74012823708ca 0x27e42db855d01e6)) (q (w 0xaa4133826104ca 0xcba133c1b5054a 0x75423045b790c6 0x14f42fb8545031a) (w 0x8dc03b807b0a96 0x2d5a2fbc1b50462 0x8ec118486381ca 0x98413282e90bee))) (q (q (w 0x1eac40b85f90fc6 0xc6c297852d0b5a 0x99a2fbc1b502de 0x205c2fc82310236) (w 0x17dc0da85ad0f56 0x1cd436187330e22 0x17de2608b6284cf 0xc6411c82450e7a)) (q (w 0xba43f14b578e6e 0x2d5c2d68267102e 0x1d04417852f0e76 0x2a12133c6e7036a) (w 0x91439e832f091e 0x2bf25b9c7370472 0x11845ab84770576 0x16243d585fb0b5a)))) (q (q (q (w 0x6d41748b730462 0x1cec17a843f0dce 0x99c296873f0a5e 0x25fc3354b758dfa) (w 0xaec5bbc2c10afe 0x1cfc5ba8b731532 0x99c297852d0e76 0x1b9c37e8737036a)) (q (w 0x742ae80f284cf 0x8dc154887d13f2 0x1eac40b879d0462 0x5345ab85ad0b5e) (w 0xba427f83150a0a 0x1cd412f826104ca 0x110c39986e70d86 0x1cfc39c852f0e76))) (q (q (w 0x99c3a0882f0a5a 0x205c37387e30dfa 0x14bc39d8b570b5a 0x7637e882f0e82) (w 0x74079c1af167d 0x14b439d873f0886 0x1ce437e87370a5e 0x110c17a401d84ce)) (q (w 0x14b439d873f04c3 0x99c39c801d0a5e 0xc04342401d8dfa 0x7637e801d04cb) (w 0x1522133c8e51151 0x8c22aec07b00ee 0x130426f487d83e2 0x2cfe2218b3e9533)))))) (q (q (q (q (q (w 0x9f25abcaff0d41 0x8ca5b9c4fd07b6 0x110c53a4b758fa6 0x2de644b8a2494eb) (w 0x2dee16882d50b25 0x2df610c8225096d 0x164a555c9e31555 0x1c825bfc25504a6)) (q (w 0xa5c29d4b8194de 0x2e0a5c2c50d1707 0x2d7c37e4b838536 0x1ff607b87fc970f) (w 0x15fc57e83751345 0x19341c28b809347 0x2e142c9825316fa 0x16cc29687ff0e7e))) (q (q (w 0xaec11c81e1063e 0x21ac5424b818982 0x21ae26087371702 0x2b542c982210a21) (w 0x2d8c2608b8303c2 0x1bf439b84c110d6 0x1c841c2822890d7 0xb4c1da853b0b26)) (q (w 0x135425e8505059e 0x11e43098519082a 0x1d0400e87390c72 0x21942d7879d048a) (w 0x21ac39e87d10b62 0x10e2309c2bb0e66 0x247a5c0c2cf082a 0x2c6c41f491f83d2)))) (q (q (q (w 0x164c56884c5035e 0x2d3400e8443123e 0x1eac3ff86131702 0x9143e885ad0b66) (w 0x1bf415d886b0e7a 0x4aa309c733003a 0x23d419780d9008e 0x1a1433585ad0ad2)) (q (w 0xa74350811b063a 0x143429d831305f6 0xa7600e86fd0e6e 0xa742238ab9113d) (w 0x69c42e82570472 0x1d0439987370346 0xa764d784c10c26 0x1fbc1d68acb0d09))) (q (q (w 0x1ccc37e859303ca 0xedc565486b8472 0x19341c286850e42 0x8e44358b7d04a6) (w 0x1cdc5b187330dfa 0x2b0a14ec29d0982 0xf24454486b8886 0x1cdc56a8b62923f)) (q (w 0x1bf414e8b4d0982 0x2d1c4c984d4853b 0x1434280894f07b6 0x2ae6122801d04de) (w 0x1c8405f809b13e5 0xeb41da8401082a 0x1ccc3428acb12ca 0x184c12c81e30137))))) (q (q (q (q (w 0x914296873f1572 0x1d0439c84790dfa 0xa7412d87330e7a 0x11c1da89ec817f) (w 0x26c1c2832f0e42 0x1cdc12d80bf16fa 0x14b439f8ab90c26 0x1ce423c86fd048a)) (q (w 0x1ccc14e873d0e82 0x17e40d784628137 0x2d0c2d68331115e 0x1a141808acb063a) (w 0x2ae42c98737065e 0x1bf4122852d0e7e 0x246205fc73308f2 0xcc42fc8385111a))) (q (q (w 0xed45a185ad0e42 0x1a141808acb063a 0x1ce404d80bf098a 0x184c3a087330dfa) (w 0x26e14e873d048a 0x1c8441f89d31299 0x200c26883b5097a 0xc7205fc5b110ca)) (q (w 0x11bc23b80bf04ca 0x91437e8593037a 0x2fe00e886b0886 0x27fc1dd83bf16c1) (w 0x1ffc2d687df0872 0x7bc118858d0f56 0x1314568883f035e 0x1c4422180bf0342)))) (q (q (q (w 0x1d0437e86c30e6a 0x26c5a6873d048a 0x26e39986fd053a 0x146428e83e10a0d) (w 0x121c1e484e0817f 0x1bf404d8b5e84b3 0xeb41108a988137 0x1ffc2bf843b16f6)) (q (w 0xc7441c85b30802 0x130400e8a8b05f6 0x2d8a14ec6fd169a 0x1cdc260829d0472) (w 0xa7639986fd16be 0xefe2bf84011071 0xefc5bd8b370451 0x1cf400e852d0e7e))) (q (q (w 0xbec18e85b30ffe 0x1cf412287330dfa 0x1cfa114c09b053a 0x2dec132852d077e) (w 0x2dc400e87330dfa 0xa7439e82450dfa 0x1bf45af809b0452 0x1a84189801c8137)) (q (w 0x26e04d873302de 0xc6a114c2791319 0xb0c33e42658586 0xefe318826c853b) (w 0x2c521f0c2431135 0x159409c46139052 0x1f4c11b41398a86 0x18c60f7856582aa))))))))) (q (q (q (q (q (q (q (q (w 0x21623e9c3ad0149 0x1e1c0a9488d80e2 0xc8419283f0915f 0x62c05c83be931b) (w 0x15a42008a088173 0x274e126831e877f 0x24060778901122d 0xc1a2abc0ef0aad)) (q (w 0x1c43fc45a98b52 0x27fe02380a493db 0x295a55cc335111d 0x12542934ad58bae) (w 0x23b259bc32f1637 0xcce19984070766 0x10e2203c24313d9 0xed432b49ed8812))) (q (q (w 0xa9a540ca810c96 0xdd42134b438b32 0x13825a3c5250a46 0xf1c2488b5f84aa) (w 0x2b1e563869896c3 0x198a5b1c08114bd 0x197a145c8870516 0x2dc61f38aff01c6)) (q (w 0x552261c1fd0985 0x2e060708b7b8102 0x2232579c01115e5 0xb642924b859162) (w 0xb6c0954b898a1e 0x131c26f4b8b808a 0xb1c1828198971b 0x9143e8831d0592)))) (q (q (q (w 0x94c12a81ce971f 0x2e4e14380b89723 0x1cba5cac2450e95 0x299a5cbc72b0a56) (w 0xb0c3224a678ebe 0xc6c1218b998cb6 0x18cc2b74b9b863a 0x245612289148c67)) (q (w 0x2e762f9852b0029 0x1d5a5cfc25516b1 0x14ac3b247578a56 0x17a401d4ba18ed2) (w 0x17a44824ba3922a 0x30406b45e98076 0xed44ec803a8183 0xec40087d0920b))) (q (q (w 0x2e96181831a93b3 0x1cea5d3c4110d89 0x1e342314ba98a56 0x6d455e8a5488c7) (w 0x102416189588f1b 0xc140e682cc957b 0xc7418f82350606 0x145a166c58d0b66)) (q (w 0x149a5d5c451089a 0x207458a4bad890a 0x2ebe245837a903b 0xc7a5d8c3050a89) (w 0x1f425d9c16f103a 0x704539479f8f3e 0x70601e8101010e 0x1ae2115c2fb0455))))) (q (q (q (q (w 0x1cba539c5f30a5a 0xd6c19d4bb58a5a 0x2ede43189f886b7 0x2c1a5dcc7ff0871) (w 0x2e2583c2550926 0x166c1554bbb850a 0x2ef601d86f28b37 0x19025dfc4a70735)) (q (w 0x14925e0c17702fe 0x2da285c2d90a16 0x2b3205bc8450bae 0x102428e4acd836a) (w 0x200401d4bc38586 0x2f1e0bb831d178b 0x1cc214ec29d0d25 0x2b625e4c6e50586))) (q (q (w 0x183256cc9fd0586 0x2f2e008800d0026 0x2bca5e6c1770d05 0x14bc0864bcf8432) (w 0x14bc3b74bd18e06 0x1cfa5e9c4830e16 0x27d432a4ba99752 0x27d43234bd58eca)) (q (w 0x27d65ea852f0e0a 0x2f5637d852f0e55 0x1c143848ae30e19 0x1c34297877095c7) (w 0x1aac297869a97af 0x21145df823297b3 0x2efe2f685e30aaa 0x1bc2576caed0d59)))) (q (q (q (w 0x1db25edc6e10a5e 0x1a6a5eec70903ea 0x1c225efc6fb0102 0x58c47a4a2b9456) (w 0x7bc25e88aa97c3 0x2f8e1c5819a9157 0x2f2a5f2c17d0ce9 0xcd43b34bcb8eb6)) (q (w 0x19a420d873097cf 0x2fae20d870c97d3 0x11ca5f6c2d113c1 0x2fac3324bef8662) (w 0x2fa41da879297d7 0x197a5f8c4390876 0x18fa0bdc16d02f6 0x5ee0bd864302d2))) (q (q (w 0x1c225f9c1cf1079 0x2b4a5fac76d0a5e 0x14bc3b24ad38982 0x1ec45f84bf78e0a) (w 0x2fe621a813102a2 0x5540a8808114b1 0x2ff623583fe97f7 0x13ec5ffc7b507f9)) (q (w 0x116c47b83491462 0x42c08981949803 0x30161d6880e9807 0x301e39783b70cb1) (w 0x2ffe1a48a3117fd 0xa4c49d8b4f101d 0xd2451889a50f6a 0x2ffa518cad108b6)))))) (q (q (q (q (q (w 0x11542364b4f88b6 0x2a0e1db8a8288db 0xd241fe4bff8bc6 0x302e10084ba9813) (w 0x2b86008800d15c1 0x10aa606c8dd0e11 0x10ae1fc83ff06d2 0x11e41e0824709a9)) (q (w 0x304612389da981f 0x1cf23f2c7e50465 0x1cea609c6750816 0x102c37e4ab39566) (w 0x215c5844c158cca 0x1d43984c1787aa 0x82432c4c198cb6 0x30614f80c08413))) (q (q (w 0x2c3a07ec0fd020d 0xa845b8410788aa 0x2176567885c853f 0x1442240c44d0901) (w 0x116459f4511834e 0x101e0b58406961f 0x2aaa595c16b1655 0x110c27e4aab8352)) (q (w 0x2dc656785b6967f 0xe32555c2531555 0x87c5794c1b87ba 0x276e23c89da983b) (w 0x81a60fc1ab065d 0x10bc46b4c218432 0x309619888d09847 0x2672577caef0d51)))) (q (q (q (w 0x14b43234c278a0a 0x1992615c6591853 0x30be33b8c2d8a5a 0x30c6339852f0cc9) (w 0x1952619c0e111e9 0x7d60fa8bdd048e 0x1c4211ec23d0df9 0x103c339498d931a)) (q (w 0x102437f4c358e76 0x103c33846fd8dfa 0x10243db4c378e72 0x106c1e0863e8f6f) (w 0x2d3c0ef8a309873 0x1bea518c9a51446 0x2a9434d4b4f976a 0x1c0c2968a66954b))) (q (q (w 0x1da429687048e07 0x2ca659486fe976b 0x190a61dc06d1129 0x276e35886a313b6) (w 0x1dcc61ec52d0e11 0x1cf4204874a987f 0x14b43864c418eea 0x1bf2622c7771887)) (q (w 0x2ca46228409169a 0xcd41da88ec969b 0x312637f86fb188f 0x14bc3958c470e91) (w 0x1bf43864c479892 0x2f5c2978c349893 0x14bc3a4423d847a 0x2332625c6ff186b))))) (q (q (q (q (w 0xe2c5fc416d82da 0xe2c45c4bf987aa 0xf64085842a989b 0x3146085883a989f) (w 0x18e2629c3b514a9 0xb2c3304c558596 0x31660be866498af 0xe9262dc0830711)) (q (w 0x10d41f9832f078a 0x18fa62ec083070e 0x11e431c8c110596 0x1aa41658b2a98bf) (w 0x317e62f86710ca6 0x1f7c630c56902a9 0x318e12283b50102 0x197c6318c5d0cd1))) (q (q (w 0x36431c82cb0cde 0x318c62e872898cb 0x317c63287530d52 0x1f7c0388c608ea7) (w 0x106c1228c390c7e 0x2fa43378c5c9873 0x30e632f8c3918c6 0x1ff23abc7570ebd)) (q (w 0x161c18e47fd820a 0x50c0a0860c8b0f 0x3186296876898bf 0x1d4c06c841b1871) (w 0x3640078313022e 0x191c4b28640822f 0x10d41e7891a8c83 0x2fdc2048c468ea7)))) (q (q (q (w 0x10243a9838b070e 0x36408b81050136 0x272426a4117861e 0x30e604189b89393) (w 0x22e421c86df0135 0xe945e983cf0662 0xe1c0418c39086a 0x1bec4b28682988f)) (q (w 0xed43208c4718c7 0x91460889c9075a 0x28945a7464188f2 0x225c2598457120a) (w 0xf542238bd30716 0x1004204809b07f2 0x190612284790c82 0x914428c8511071))) (q (q (w 0xfe41ea8c60920b 0x241420084090136 0xc3c08b86410e0a 0x5bc189867a822f) (w 0x45e08b864182ee 0x19a4617814b1861 0xe14086414b98ae 0x6740cf87530a5e)) (q (w 0x1ff435c85a30336 0xae2482c0d901ee 0x2f4a623c193031e 0x111262bc4471682) (w 0x9e41ed8503115a 0x48c0544c6198ae 0x71c0ef890706f6 0xae41ab80d3008e))))))) (q (q (q (q (q (q (w 0x2c2413c83db065e 0x1c9c325852d0e5e 0x311c63080950df6 0xeb41da814b120a) (w 0x30444e482bb0596 0xc4c23c82450c72 0x1ff4584870281a7 0x1b2c0cd819d033e)) (q (w 0x106c04d8c510cc2 0x34e06984010812 0x100420489bb0135 0x17c4296876910a2) (w 0x45c18780d30e0a 0x26a069c641048a 0x45e200840907f2 0x48e5ec89f30d3d))) (q (q (w 0xeb41da83a718c5 0x19412284791392 0x2144069830f00ba 0x2fe20a5c30f048a) (w 0x197c6178c311382 0x71e06c81050cde 0xf5422384bb17a5 0x106c04d81c707f2)) (q (w 0x4f40a584010812 0xc3c069806500c6 0x31c07e81448297 0xd5e09d8c4681fb) (w 0x11142828c250f79 0x315c2818501087e 0x51406680cf18c6 0xeb41da80fd06ae)))) (q (q (q (w 0x18e44e482bb0596 0x914428824508f2 0x31c3fe866081fb 0x33c1ea8a72828b) (w 0x106c04d8145022e 0x34c0a580fd0812 0x1cb2069c641061e 0x22c41f58c5b066a)) (q (w 0x1a3c2f189650bae 0x26c62083cf0872 0x1dcc1c588b9086a 0x1c24297852d0eda) (w 0x3f60698767061e 0x27cc1c48b0d065d 0x1dcc297876d0eb6 0x54a0a2c7090a5a))) (q (q (w 0x22d20a5c08111c2 0x100462081c7181a 0x15a42d688c90296 0x514396808102a6) (w 0x4f4356868f0602 0x1c2407e813100ba 0x26a07ec30f01a6 0x3dc19a81459612)) (q (w 0x46c04086750b9a 0xc4c18086ad14b6 0xdf41c2872d0d1e 0x1db43b983db086a) (w 0x1c243ad852f0a5a 0x15740a941c78c1a 0x25942f689fb0ae6 0xc0440d82c70872))))) (q (q (q (q (w 0x1404356868f0a0a 0x45c29687730276 0x4c406680c7019e 0x3f430680ad038e) (w 0x1c243ac871b0daa 0x3f60698767061e 0x5bc0e3c3130d59 0x19da069c0d301fa)) (q (w 0x2f4a07ec6730a56 0x1bea1abc4450452 0x5bc33d466f8a5a 0x5bc34f46cb82ee) (w 0x9141e08aca8f7b 0x2b2a3fecc5b0cb6 0x1ff439883b5048a 0xc3c3868bd70d26))) (q (q (w 0x21461c2853e8ffb 0x1cc401d88471271 0xf6c21a837d070a 0x18541878bd7188a) (w 0x1dac3ba87410ffa 0x313462247fd81a6 0x3112423c30f17ae 0x1854085830f1612)) (q (w 0x34c3b187fd108e 0x5040a186148ffb 0xb32423c7fd01a6 0x9140408a550b9e) (w 0x1cc41da83351266 0x1b7415087410712 0x2fe2166c76b0ec2 0x235c4f980d9020a)))) (q (q (q (w 0xb341ea832f161a 0x17409e86b10d26 0x1cc2166c7750ec6 0x54c036808110a2) (w 0x91418e85ad0ad2 0x26ec3d48c4e8713 0x1ac434983010712 0x311416686150882)) (q (w 0x4c4423870d17ae 0x34c3ba87630ffa 0x5bc18986b0859b 0x274a069c0d3059a) (w 0x86c28842cd8592 0x227a10dcad3113e 0x2a121c4c1950322 0xaec23b82b9120e))) (q (q (w 0x17943ce851b0a2e 0x130429d85050872 0x77c0f482b88883 0x1ff62608a8510ba) (w 0x2d92423c2b9120e 0xbec41c8239159e 0x4141c5866090a3 0x314420d8117086a)) (q (w 0x45e20084090136 0x19861b4836d0255 0x34c187821b17a5 0xf2426d48c9888e) (w 0x1e7428b847713ea 0x10e42f185e5108a 0x106c47049058812 0x4145ec8c3117f6)))))) (q (q (q (q (q (w 0x26c584831301b2 0x14cc1c38bd5120a 0x13f419781930a0a 0x111442b84350a06) (w 0x2b3a470c30f06ae 0xf1c0d281a904ae 0x241626783a3065e 0xfac198833517aa)) (q (w 0x241e21c85e30bae 0x2014589831317b1 0x2f5419a83eb0bb6 0x26c483837d070e) (w 0xc3c5fb83cf07aa 0x66c5e8490781a6 0x26c2048907033a 0xc3c1ab88e107aa))) (q (q (w 0x11144648ac301a6 0x238644483a286af 0x3645fd8aa10fb5 0x211429d84410a1a) (w 0x8e413c85550ae6 0xe242f685e310a2 0xcbc1c584391292 0x215c21a8117115a)) (q (w 0x2324189830f0982 0xc3208bc0d306ae 0x211c29d84419706 0x36427a84fb03fe) (w 0x10243a984b3096e 0xf541c4809b0716 0x1304187811707b6 0x45e06988c906ae)))) (q (q (q (w 0x2e7444f88930321 0x111c08b81410286 0x17429f435781a6 0xd5c5e9453f80ca) (w 0x130421884b286af 0x34c22383570fb7 0x33c2814357822e 0x52c5ec4851819a)) (q (w 0x1ae20a5c131027a 0x2f52449c0150a5e 0x1024449853f0296 0x52e08b830f0136) (w 0x17b42b9815117b1 0x106c618453f8872 0x235c06c81050a7e 0xf5418988e310ae))) (q (q (w 0x111442881310296 0x1fc20a5c11706ae 0x45c1c4806500c6 0x2df2031c14b01a6) (w 0x1ff40f08adf0862 0x2144280850d108e 0x18c06680c7019e 0xd5c0a5811701a6)) (q (w 0x5fc0be863e80c7 0x45e1e38c3880cb 0x27c2031c64100c5 0x42c584414b878e) (w 0x1ab462a865e86af 0x18fe0078a408a7f 0x190622a845709b5 0x1ff63e882451021))))) (q (q (q (q (w 0x26e2236c46d0f69 0x65451147b58116 0x211e1a489d11422 0x2d5a42bc3870c7d) (w 0xac0e1429f853e 0x121c239837b10b6 0x111452381949127 0x63c0cd8ad09193)) (q (w 0x291c0ca8a4711c7 0x2a4111806a920f 0x257c3bc40a38146 0x23542fe84fe9267) (w 0xd9c1fa45fd8a4a 0x26e61a6889492cb 0x270622984570965 0x49c096829901ad))) (q (q (w 0xc401683fc93a3 0x19b40b286a293a7 0x1ef4391416582f6 0x1ef60b7874882f7) (w 0x27c6391817f0c95 0x28524fac1670cb9 0xb145094a11821e 0x1d45ff843a9427)) (q (w 0x5e43274a41876e 0x1ca032c0650cda 0x261a039c3b71016 0x32415741798922) (w 0x231659688c4855f 0x29ce0b480df0f65 0x1f624fac16113e9 0x115401b4aa1868a)))) (q (q (q (w 0x1a8a5abc453034a 0x1b2e365868702c2 0x25225cec82302a1 0xed43564bf98982) (w 0xb1c2a24bff8d3e 0x311e1228318984b 0x31363e8855114c9 0x2f92627c28b063d)) (q (w 0x5c433d4be5876a 0x1f924fac9f50cbe 0x6d43224c5183de 0x40c4b446538ca6) (w 0xbec0f782f892d3 0x5f44ab894098af 0x1c8c39686e50cd2 0x318606f8b7a98b7))) (q (q (w 0x1a5a631c43f134d 0x6d437946978586 0x20dc01d4c658ece 0x319e23b85e8906f) (w 0x37c411c82316f5 0x31ae0da869698d3 0x1d2a5e6cbcd0e45 0x182a636c68f02ee)) (q (w 0x113e0c6844f0bd6 0x182e374816f0d31 0x1d9433981b518d1 0x20d41974c698d56) (w 0x268e0f089a298df 0x136a5f9cadf17e5 0x215434f4c718922 0x31d63c38b1c98e7)))))))) (q (q (q (q (q (q (q (w 0x1a6263bc1e114cd 0x1faa14fcaff053e 0x20442547eb855a 0x31e641283f09097) (w 0x31ee018802706f5 0x1ce43548a5f0ddd 0x31fe5298a5e98fb 0x1a843738b030e71)) (q (w 0x2cd659a864c9903 0x2162641c07102a9 0xa6c16e4c85835e 0x322604183a8990f) (w 0x149a4f4c11313d1 0x2041ce4c8b92f2 0x25e1e08096991b 0x1262647c84f14c5))) (q (q (w 0x200c18f4499946a 0x324e09b81529923 0x55263bc21918ed 0x32560388b7596ea) (w 0x14c01181cd1435 0x54c11a82330166 0xa242b9855502aa 0x8c029854a9437)) (q (w 0x54c11a82330166 0x2042b487ab16f6 0x24f411288e88047 0x12060eb8480844b) (w 0x16d418f8a1b0639 0x47c05781508a97 0x5dc34840af81b6 0x325e23b8bc281b7)))) (q (q (q (w 0x264206dc0db0e99 0xc3c37a4991876a 0x326e09d85f29933 0xb2c64ec9570fa1) (w 0xc445498bd2993f 0x1bd2650c75f0112 0x16d43e882c30626 0x1cbc1da843d0bda)) (q (w 0x32863bb80db1942 0xc4c37a82c313b1 0x27bc64d4ca381b6 0x1cbc044815b027a) (w 0x3fc0c0875f1946 0x102420d873f0cee 0x212264dc7771942 0x165c1364849876a))) (q (q (w 0x150c2bd45078a0e 0x2cc09a8137004a 0x15cc4228153191a 0x1ecc012c5ed0bc6) (w 0x1d34348803b076a 0x1c74468872f0102 0x127c35780db0db2 0xec1da80248b2f)) (q (w 0x2b9c31a40258102 0x1abc36c871d026e 0x14c43624ca1893e 0x2d0420182e10a63) (w 0xcfc61c873f088e 0xeec2cb8659067a 0x10e421d83ad0782 0x1c743ae85690bc6))))) (q (q (q (q (w 0x165e24f835901b6 0x19dc39f87a9116d 0x54c65080dd01da 0xe143c0806d0b2e) (w 0x1c7406c80250e5e 0xcbc35780db0db2 0x1e02012c49f0ebe 0x1cbc1c285971212)) (q (w 0x1abc06d80250f66 0xf4a012c75f065e 0x3761f783f10806 0xaac58a828304d9) (w 0x6d406e85df0b42 0x23d4385830f0dea 0x2f4a06ec0ad0d5e 0x3bc37a8597861e))) (q (q (w 0x1c2ca85d301ba 0x1da42f980ad0aba 0xd0419f83870e7e 0xea43c08331067a) (w 0x9406d86d90e3a 0x1ec03b806d0d22 0x1abc0388659078a 0x2342003c75f065e)) (q (w 0x1e12012c36f06d2 0x32c1c640dd848e 0x10c41d245d38282 0x88411380aa8f0b) (w 0x24263cb86b0916f 0x328616d82d915e5 0xcbc310848f16d9 0xb642944621965a)))) (q (q (q (w 0x31ee63d889096db 0x18fe10380670c7d 0x49a5c0c1671701 0x2a6c2904ca381ae) (w 0xdea653c925194b 0x6b44c0451f8a3e 0x18fc1024ca98982 0x24744c581ac840b)) (q (w 0x219a31fc491109a 0x192c39189f11006 0x2bd41128aab075a 0xaec492850f0c7e) (w 0x25f440a491d975a 0x2b7c0098011001a 0x143c48e8889044a 0x4e492863f08b2))) (q (q (w 0x205637f86270d0d 0xbec0bf82391019 0x1d1441a8651159e 0x19461d683c71112) (w 0x1c9c406c9790a41 0x1bec2618b96923b 0x1424223872f0a5a 0x5e45f68af5123a)) (q (w 0x2476393832e82f3 0x5e6009862102f1 0x3444ce830b04f9 0x13f427f8b891666) (w 0x5e42bf85090bfa 0x2d142c645fd8c42 0x1c8c4f88af70462 0x293c11c83ad13c6)))))) (q (q (q (q (q (w 0x227c48e81ef17f2 0x203248ec4c10e4e 0x1c9c48e84470a12 0x5e6009862102f2) (w 0x5e422285fd172d 0x3132009c0130c42 0xc4429d817b097a 0x11dc0f48af50616)) (q (w 0x21342848a070576 0x11145cb8bd50afe 0x12e22fec0130e5a 0x2bd426287ed085a) (w 0x13f417a82d103d2 0x12e62bf884d0a12 0xaa406f83110d3d 0x91411885891012))) (q (q (w 0x14b437d81ef15ee 0x2ccc25a86690dca 0x261c293872f0576 0x4c3968af5092a) (w 0x1bec393832f1552 0x17f425c872f0a5a 0x20340fe84b4901b 0x12e4397852d0df6)) (q (w 0x59c40f480d8bfa 0x2c6c57a481f81be 0x207c3348b891666 0x1b941978af7048a) (w 0x1c9c188869f061e 0x1cbc29686fb0e5a 0x203400984c50972 0x2bdc53e480d8bfa)))) (q (q (q (w 0x13142688af10c1e 0x247621f8729097a 0x10e457b82d70b39 0x1ffc585872308c2) (w 0x16b42d98bcd0bf2 0x247454582fb0632 0x111c21f8729048a 0x142446284770576)) (q (w 0x2034223857f109a 0x17f6009872d0bfa 0x213225cc4430971 0x1c9c5cb880d937e) (w 0x143c4df8520918b 0x16b42ab8720923b 0xaec06487d1147a 0x149c372825f141e))) (q (q (w 0x122c0bd830f05f2 0xcbc218842d0d3e 0x7f425b853b0622 0x1cb439384c50616) (w 0x1cbc29686fb0026 0x5ee2fe88c50972 0x19a462d840b0e45 0x76c239895f0e42)) (q (w 0x12344c489d70a4e 0x17f448e817b15ea 0x18120bdc7270026 0x914396448d848a) (w 0x155e29c84b68973 0x137a2fec25109a5 0x2cd40a948c5878e 0xc44350491d8d42))))) (q (q (q (q (w 0x54a4bccb550136 0x17b421c479b8f36 0x122427049878a96 0xc7c266843c9313) (w 0x1e742d685e30a3a 0x261a4f8c56d0ad2 0xdbc65149878472 0x23a44f1864c94fb)) (q (w 0x23a639b82390486 0x2aae2908c870a4d 0x2b3e26984a101b9 0x91c2b788650b16) (w 0x1f4404089f695e3 0xd6c1cd4b1b848a 0x129c2e180eb073e 0x20458d802316f6))) (q (q (w 0xd6e4228569048a 0x721cdc245103d 0x65c1364b338622 0x1eac40b804f054a) (w 0x65e12287d10b5a 0xcde232847b066d 0x280223dc4a50942 0x1cec0cb838509ca)) (q (w 0x16142ca85bf08f6 0x7bc072855d0a82 0x17e443282310552 0x16b42d887ab102e) (w 0x25e438886c30fa2 0x1ec03b81b508b6 0x65e12280810e42 0x2ea4252c7371525)))) (q (q (q (w 0x63419b458589ca 0x7cc10885f910ca 0x2c742c385ad0b62 0x17d40cc85bf060a) (w 0x1dc040855d0a82 0x111219bc24500f6 0xaac12f883d094a 0x3940a8856d1012)) (q (w 0x161439f83370266 0x65c41782bf057a 0x1c4436187350d0a 0x6d422d82e112f2) (w 0x204390806d0dce 0x1ccc00e8b330d42 0x129609a8862866f 0x1b0c3508c8102a6))) (q (q (w 0xc4437389790e22 0x154c34283050a8a 0x210415f82bd0b1a 0x7412287fd046a) (w 0x116c4bc86c30e6a 0xcdc2c2c6e7036a 0x8d45ae858c866f 0x2cec3fe45f5848e)) (q (w 0x110c130882f065e 0xcdc39c873712f2 0x20bc5b5829e8d0b 0x1cdc4bc87fd10b2) (w 0x28061228b330d42 0x1cdc3738b77105d 0x134419f89b69677 0x8cc39084a1065e))))))) (q (q (q (q (q (q (w 0x1f442d687ab06b6 0x1b9c50081af1676 0x186419b87390e6e 0x2ccc35087350a96) (w 0x25e412286c30e22 0xea21adc6850e76 0x1c84342c7cb141a 0xd6c4dbc06d0102)) (q (w 0x1a8419b87390e6e 0x1cdc4db435b9666 0x1a8419b8739136f 0xcfc4684a019666) (w 0x1cca59dc7cb065e 0x21525a2c9790076 0x25e4335829f0582 0x1c82335c6a10dce))) (q (q (w 0x17b45d48b3b168a 0x1cd41ad8a010a96 0x1cdc4bc87110d86 0x2ccc35083370e72) (w 0x34413f4337848a 0x19345ad873286b7 0xcdc59a854b0bda 0x1c4459986a10e6a)) (q (w 0xcde4bc82450d86 0x1ccc0b6801b012d 0x14c06f88630ab2 0x247459580dd0ffa) (w 0x1c4436186a1166a 0x1eac2b482450dce 0x1ffc2d8855b0b5a 0xcdc15d87d10b66)))) (q (q (q (w 0x74188864d12f2 0x8cc25084d08037 0xdec39d806d08ee 0x100419f8b3b0d0a) (w 0x10ec21c8721075a 0x1ccc39b89790076 0x3761e288b2812f 0x16b43d58245012d)) (q (w 0x16cc3ff85b110ca 0xcdc15d89790fa2 0x161204bc01b008e 0x7417086e7032e) (w 0xcba0b6c3370576 0x5b439c8737012e 0x25e59986a10e66 0x1ce404b89b70cd5))) (q (q (w 0x2ccc350873302da 0x2a5200dc2450036 0x29b204bc1a70a1e 0x75423f416d9706) (w 0xcde4bf8528832f 0x1fbc23fc8e5065d 0x7662448b5903b2 0x14ec184830b0b26)) (q (w 0x7622acc4c10e6e 0x76600d873d0e6e 0x247c399892d0c99 0x1cdc53d832f02f2) (w 0x156e0d684c1088e 0xcbc4f1825717f1 0x1cdc4e1855b0b0b 0x1e8a2adc37d035a))))) (q (q (q (q (w 0x20bc3d1c23908ee 0x24f426f84db0e82 0x156428281d90ab6 0x25e425b83110d42) (w 0x6b4260801d088e 0x136a0ecc01b0e7a 0x16142acc4df0f46 0x164c2878741105e)) (q (w 0x14ec282873712f2 0x156e00d873d0982 0x1304536877f0c7d 0x111c24487ef0346) (w 0x10ec3994585835a 0xc742d987a38ffe 0x1fbc1d6858505f6 0x6b439b89790912))) (q (q (w 0x156a459c239088e 0x156e00e85930612 0x1cf42ad88b316b1 0x7640fe84470036) (w 0x19320ecc1ad003a 0x1c844f187331482 0x1304259837d070a 0x1cf439b89791752)) (q (w 0x156a459c1d90036 0x2a643f781fd03ca 0x76400d873d113e 0xcda0ecc8b3003a) (w 0x156e2878aa909b2 0x29f20ecc1d91751 0x2b9a459c373030a 0x24760a9815501d6)))) (q (q (q (w 0x15642d983ad0f45 0x25e417d85350636 0x200c1f047a38a0a 0xeb44f1864d0e66) (w 0x26de39b89790ab2 0x193411c89e309c1 0x1cdc4bc83e1063e 0x20bc2488afc9403)) (q (w 0x76400d873d0576 0x1d0441789b694fb 0x131c4ce8a8b0a0a 0x6c39e86e70616) (w 0x26da599c01d03b2 0x14243a0882f0a66 0x6c39e86e70a0a 0xdfc5d349b783b2))) (q (q (w 0x2dec254843910c6 0x16cc2b486090ffe 0x1b0c39a8a010b5a 0x19aa1bfc9790e22) (w 0x1cdc57e8ca111d2 0xc440ec801b0e7a 0xdfa254cb33003a 0x2042548741105e)) (q (w 0x19c51287210e66 0x7bc31b82070096 0xd64243842f05f2 0x140421f8445065e) (w 0x1a8439b86e709fe 0x12f40ec8b330622 0x26dc29d84c10e76 0x19e00d873d003a)))))) (q (q (q (q (q (w 0x1b044c481e10cc1 0xa7c39c88e508e6 0xa9c0d781b501b2 0x28042d68817054a) (w 0x6c39e83110dce 0x9cc2c98a7d04be 0x2ccc0ec801d00ce 0x12a639b832e86ff)) (q (w 0x1cf4254849306fd 0x19c13985930036 0xdfe59981d9003a 0x2bf442681e116e1) (w 0xdfc3a084a98922 0x1cf403382730b26 0x2ccc00e81d90036 0x21340f085b680cf))) (q (q (w 0x11121bfc49115fa 0x78454284e108fe 0x13722dbc73703b6 0x61409246098a72) (w 0x19ac06c83db01ae 0x78c3268b351656 0x16dc304823916fe 0x6c39e84ff0a02)) (q (w 0xbc418886a103b2 0x74184859314fa 0x1ce20f1c0671666 0x78c23b848918d6) (w 0x16bc1bf87410f46 0xc242c98a7d0636 0x25e4599806705f6 0x6c39e87370dce)))) (q (q (q (w 0x191200dc01d03b2 0x1bb4374817f0f96 0x19e0aa8698803b 0x23920ecc52d0de9) (w 0x17b42aa8235035e 0x1bcc37482470876 0x191419783c3003a 0xe8c1d686ed0106)) (q (w 0x1b3a00ec3ab00da 0xcbc21a88e507b6 0xdfe3e5808e83c7 0x78c50f81950276) (w 0x78e1d183ab16ae 0xeac0f1802f08fd 0x21020f1cb570746 0xbe417d87dd1162))) (q (q (w 0x154c4d88bd888ff 0x7d451545b78b1a 0x5920fac235046e 0x7d42db815d025a) (w 0x6bc0e181db08fe 0x4741e1837311ca 0x22e41978adb0036 0x7450f877f0742)) (q (w 0x17c045808300ba 0x2d5c0f18009001e 0x761d5806d0746 0x59637b889d0ddd) (w 0x78e2d6862311e1 0xfac1ef84e912a5 0xf5413f41f58baa 0xa2c0b2437387ae))))) (q (q (q (q (w 0x13a629686e088ff 0xfac19483d112a9 0x14bc42285d7016e 0xf4619a843d0bc6) (w 0x64109828d10ed 0xc7c057811f03a6 0x30920e9c1550242 0xc7418d8249049a)) (q (w 0x93646183a88493 0xa36184830b1795 0xc6a0e9c1d30635 0xb0c38645b78f12) (w 0x1abc06d89b08c13 0xb0c3e8464d8dea 0x1a8a335c6f50eee 0x14bc37f46c3926a))) (q (q (w 0x684263885c8d9f 0x1c8612282308dcf 0x2f4a0bcc9c302f1 0x2d6c32c473393e6) (w 0x16cc3ff874d1936 0xc4c06d87730cd6 0x251c19747358a26 0x19dc429811a8e6f)) (q (w 0xc4439b83fd01fe 0x1cde3af87350982 0x278c2da88670cb1 0x102421c863b0bda) (w 0x1d7c26087370e7e 0xc4c37a82c301b6 0x1d341888bd30e6a 0x1cee1888bd28e6f)))) (q (q (q (w 0x18ea3a0c75f0efd 0xb0c06d87410982 0x100439a83130dea 0x1cea39ac73b0e6e) (w 0x17da39bc75f1386 0x2f4c44f8ad30432 0x1cee188875f088e 0x8242d6837d1505)) (q (w 0x278c18f84b70cb2 0xa6c0d6823918ee 0x32a426e84db0576 0x12145d68981124a) (w 0x1cdc00983970e76 0x1ddc06d875f0e9a 0x154448a42098e6a 0x1ffc01d874c8537))) (q (q (w 0x15464298b1d0b66 0xc4406d82090ee6 0x23441d68aca8e6b 0xcbc3a6833f0d22) (w 0x1cbc39bc70b0ebe 0x8243b982450e6a 0x1cd61888bd30622 0x155418e82e50f99)) (q (w 0x1b4399473b8b6a 0x10ec420872f075a 0x1d342f688530076 0x8243b982450e76) (w 0x6d4188870b01b6 0xc4c37a87350ed2 0xf8e1f1873e8413 0x1fba17ec2fd0331)))))))))) (q (q (q (q (w 0x2d04468844708ce 0xf8a39ac14b078e 0xf8e3af80d901de 0xaec1618c8b0eed) (w 0x243c3ca47418ebe 0x12dc39a88890e66 0x1304104875f070a 0xb9c440473397a6)) (q (w 0x22bc18e47358fca 0x1cd417282ed0f13 0x15c03547a38102 0x15e02280a90156) (w 0x1c41e0863302a5 0x18ce11c87a28153 0x824552870b01b6 0x1d7c2fb87330e5e))) (q (q (w 0x36c3d1473397a6 0x1cbc3858209154a 0x2940238182905f 0x29e197806b014e) (w 0x1ccc3b98245105d 0x214e1508314905f 0x1cbc3d1c2450f45 0x22761c28b7890bb)) (q (w 0x20bc457c385134e 0x31d2417cbd30ebe 0x91439a815305ca 0x2f4c122873691d3) (w 0x20bc22387330ee6 0x2a94399877310ba 0x1cce385820901b6 0xfb239bc8d10e5d)))) (w 0x824357482f91d6 0xa6e14d8b1c90bb 0x1fba475c0430255 0x478ca9903ca)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,708174850120987880243994566671),(6,1026919682631073927),(8,1026919682631073931),(9,136905372663886),(10,1053922586415644778),(13,14362787926),(14,8966158065149775757494),(17,1022662088029662530511866953759),(18,129207180583113),(27,1044962122311057576),(29,1585329197751590944),(39,91284894117785883143143462),(43,62870636648586718225834129),(44,1094503917570736158),(49,9150620989088540336225),(50,10201727009),(51,86444911428887246354432014),(52,584378427639960483573223522442),(57,3579024152264481914897),(72,113260302041231),(73,963870386419859607),(75,1121528264315601077),(77,14362820694),(81,7674566190327676354696),(83,564563528550781986023905804426),(84,279807093454510077790952570897),(87,708186330525489717430808944659),(90,972895730301067431),(91,68623707732133345900019043124610875426),(92,282270278373146871828672757766),(95,113652751966364216383176756),(96,16442941589),(105,9150666050926625734753),(109,16241279009),(110,1040445326866129038),(121,127008895680551),(126,133056611680280),(131,16309362903),(134,1053941280395296874),(139,1085496716705276043),(140,6789163015433742393479),(141,66526963531801),(145,7674683291064813076510),(151,289712427268365146958739079202),(156,163425615864559321056148537350),(162,1094500066260074582),(164,25942769221037435847080815516898551768567796441114),(165,132505043869835),(167,1967611635298214628990811881299983),(178,931005871429744064899861381174),(182,1117025764334076089),(188,1121528814138851406),(189,136903694860366),(198,194621209395299),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,2271889873848535090615370587144226),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,16242262243),(219,255045873673483131460744527882),(220,10847144912192706764806),(224,8523328107792261324935),(225,100066833784966),(226,126456052383911),(227,131953677172766),(231,1026919683100868776),(233,29233222134314316329596796922178171858345584148490),(236,133053121257526),(241,124528251687765581851000857),(250,15054083459546891345990),(251,264949393987766173110248816646),(252,10994736881380184383498),(257,102266125508746),(258,1089999767046815915),(259,128654404575370),(260,16241647730),(266,7933032281490435760271),(269,9150675064176684843194),(274,1121528813870252205),(276,133605830877331),(277,8707655931444491026493),(286,9150639020532969963609),(288,9150548930945954291766),(292,960738189015586722443776229393),(293,15089945614031377539106),(294,1026940026012426382),(300,1085494517279621265),(301,16107577488),(302,3837386676579871416342),(304,1121529913650503862),(306,1441218405239021600),(307,1085497268072161446),(309,11289920813158069854226),(310,11289920815357093109778),(318,837769598330101906),(319,1089971177462849682),(325,136351656902713),(326,1080967826968477808),(329,1117024664621293736),(330,133605831139509),(333,4169450602749730717728),(334,136351656124444),(335,963870386419859479),(343,102266997989527),(358,1441218403963764753),(378,1121529913650462902),(382,122105197404644304371384354),(405,2434166482744992868098160277864488),(409,3579060206902842753046),(411,9187577554575086256281),(412,12027736546106405347334),(413,12027736550504451858438),(421,968388282986668167),(424,136349643120727),(425,8486475169637500305608),(426,1035947225669755014),(427,1094500068206502035),(429,1089987120515678387),(434,13577348635934797389872),(441,968389930576674995),(447,68916483389388667432812678),(449,1486246156249423882),(452,1085496712611577990),(454,1053957775351300234),(456,13245271208861257801798),(458,237501021814816),(461,508936997013020697),(464,1094503917571096746),(476,927820695659610193),(479,157794482004000),(488,1271282688770091462077457424766480533688680471),(489,1522279351851835410),(496,1441218404903288849),(497,599232802117798418224710410263),(515,32987429388305),(522,136353804386393),(533,1117010919181975702),(544,1062953428392026284),(546,15705358563),(547,16242229475),(548,4316799350066922192914),(549,5829855740962542395422),(551,4206348599445921824812),(561,3837386676579334406158),(566,9150666051479267909830),(573,4103824455047398447393088000175342836106182662),(574,118211527385238),(575,931005871429744086342016106550),(576,297137347494716231541116469282),(577,15704998003),(582,508963937866678304),(587,1117024664621465768),(588,8855486620552029077654),(589,74962293209726508034818248),(590,1117024664621220008),(594,963137299869344482792659181591),(596,136905507086505),(604,131955220398129),(607,269902968788123804504984715298),(609,1085496717980688557),(612,131957302050987),(615,1085481323207401670),(627,931039112868091513011654033446),(628,102266796138550),(630,93696068076206599713513494),(643,35365286459710967164330002),(645,1121529912375025817),(648,1117025764669620397),(655,616568194240501072015941640328),(664,282282369181013649247013716026),(670,14351864145614343323654),(671,594258977035212500397350715422),(672,14499438098204019736582),(673,14647012050793696149510),(674,14315123789751604543522),(675,2312442300355490579888528234397714),(676,14942159955973048975366),(677,1072086299601816092997629239310),(678,15089887040847405711394),(679,1508763056686546982),(680,8929061863885860626464),(681,3514655),(682,3547439),(683,129206173802666),(684,72846488431799449416040480),(685,616566985757308730216631640217),(686,14942159955973921456143),(687,3449113),(688,3514649),(689,3547417),(690,1549697656571709014030),(691,3416349),(692,3383583),(696,136351656443961),(697,3547423),(698,127243907144476693860114454),(699,14647165183078376472610),(700,14794739135668052885538),(701,217710953578554),(702,219909976834106),(703,136905506881720),(704,3186983),(705,3186987),(706,8929309624545180090537),(707,270242368740180000),(709,3481903),(711,238047488950286),(712,3186995),(713,963869287847886934),(715,16242262199),(716,2892087),(717,2029367051181713702926),(718,7896134288640320413774),(720,3547447),(721,927821796849270862),(722,2629947),(724,247606446115881701997610811420),(725,80273610948675),(730,3547457),(731,2213861508018545573910),(732,282282369181081207639739269186),(733,36574286156395326617550880),(734,15052993570294320398402),(736,3318087),(740,1508768004556062768),(742,23879015370781403396653070),(743,3514703),(745,8634004070833780318346),(747,3383639),(748,3449175),(750,3514711),(752,711649014735487006),(756,4169450606599229530144),(757,3252579),(759,3285347),(760,1035908187906162790),(761,1089951383434608754),(762,4169401030715082153998),(763,132506923598000),(764,3383655),(765,3449191),(766,1657386792527724561),(769,129206508961863),(770,4169432579003828797472),(771,1085481323139948679),(772,1116994966062047287),(773,100066161770529),(774,1080944184179867760),(777,10588822942266880737311),(778,1116972981198831736),(779,1099011914909311159),(782,222109201236019),(784,136905372664015),(786,207264452116512),(787,1441184320109936669),(791,1445717610041311280),(792,6308957627588773330958),(793,797180568713560095),(794,224308023345210),(795,128654404575375),(796,4464621029226359226400),(797,72846488431799447536992288),(798,1040445877024571527),(799,1121528813870317737),(800,16175112400),(806,86447125146319662665621518),(808,16174948559),(809,1035927979517337616),(816,7416487435122425118868),(821,96723216244202066947219488),(823,113262180851790),(834,1040456872140873870),(843,127248408177052279909048358),(858,819735405792378934),(860,837749804301860922),(862,12618009843415447429145),(864,1466517),(865,93697580623654449999962162),(866,14315123807345938333762),(868,80273610948704),(869,1294369),(871,12483125344),(873,13208337187768711700559),(875,118211594018951),(877,436897546393485341),(879,1589819052812550214),(883,1117025214175510701),(894,963872582959571002),(897,1089973376486047912),(912,166033839439910),(921,16241868914),(922,2176931996571732795406),(923,8929282591950352826446),(925,15975344271033375260704),(928,8929309617940525948983),(937,61056435924611024069853206),(939,16242262245),(956,133605160050886),(957,79172421287985),(958,12322934001327489499206),(959,15302598865),(960,113813011112078),(961,1657391190909968464),(962,936862535235362958),(963,2629919),(964,2213825479221526609934),(965,7674777888648294695046),(966,31133049948876931300982798),(967,1117019159009239136),(968,3088695),(969,1117024659184681049),(970,770202407363797126),(971,1121528809910419486),(972,2941215),(973,2066251526631850197006),(974,3449209),(975,207265525596192),(976,1445722008624889912),(977,508950192561848351),(978,136354006179992),(979,1094503917638443206),(980,125358889951385),(981,3383599),(982,1585320401054597151),(983,13872496542763753201752),(984,2892063),(985,4169401053255070638102),(986,1058460275534192779),(987,127243907148985244444270679),(988,29319698004843549425926166),(989,36573843430029008950460454),(990,128649974259743),(991,8855148803293056737310),(992,16309330098),(993,4464634531776756580384),(994,3481959),(995,1026940025945243790),(996,64987400553562886739443847),(997,125358353014929),(998,1360143716006101034),(999,3023151),(1000,175929444204576),(1001,6493907013966452818001),(1002,131948912025659),(1003,1026934528051560593),(1004,1026938925829267591),(1005,132506923581595),(1006,10604380193),(1007,124523824041332732282142752),(1008,1094477525801844870),(1009,1396182408629731366),(1010,1771076599854733148174),(1011,2250768510263448821774),(1012,10551974489564368805902),(1013,102266997989522),(1014,16375980203),(1015,132506923630800),(1016,132506923385002),(1017,1121523864993988761),(1018,136905506832562),(1019,132506923581642),(1020,2213825479221526577166),(1021,1121530463808848073),(1022,508937546768842766),(1023,3514721),(1024,2892097),(1025,176478126473248),(1026,3481935),(1027,2951834876849242325006),(1028,3449143),(1029,157786428801056),(1030,1121529913382043864),(1031,1040449725382910154),(1032,176474837794830),(1033,1876154),(1034,1441254141782851616),(1035,3383607),(1036,36574286156372784414244886),(1037,4464634531777025081376),(1038,11843201539279130247199),(1039,247724370334834713),(1040,2810167),(1041,23878351220444054044270614),(1042,2810143),(1043,1292581477405999126),(1044,2547999),(1045,1292563332980850710),(1046,26599578134329822517215302),(1047,29319698144469983294652438),(1048,1117010367546597430),(1049,2892119),(1050,1876156),(1051,1364652816010436640),(1052,436897546393485344),(1053,118761685434515),(1054,136905506963634),(1055,1094504467595583658),(1056,270242368471695374),(1057,827042477460455760500823244872),(1058,3383631),(1059,8523368657784717525126),(1060,34155733468823776454246414),(1061,26599578120813522922496025),(1062,136905507012824),(1063,2744607),(1064,133605830647955),(1065,12483543095),(1066,2066251526631850164238),(1067,1089988771460898955),(1068,1771058585456223633422),(1069,132505111175335),(1070,16241279006),(1071,1035930179480633371),(1072,16711983288),(1073,117570471175457090184601610),(1074,3481969),(1075,175925618802705),(1076,508966138500431886),(1077,1094503917570941109),(1078,136351858475181),(1079,126456253825191),(1080,68916704646735860700725384),(1081,8412683686993449918614),(1082,968387732895285383),(1083,2028404384168011861222355525255174),(1084,1693488165703065656),(1085,6862832853051513225232),(1086,1360119526280503334),(1087,1117021357562339383),(1088,270242368740130830),(1089,936862532081139847),(1090,4464580488031405129753),(1091,136349642858551),(1092,132506453680335),(1093,13872496542762075086873),(1094,1771058585456223633425),(1095,1612345298024710199),(1096,1085481323139809415),(1097,72846304000435343800713398),(1098,129206509420686),(1099,129207784038539),(1100,36572072326404258522251296),(1101,1441218404903419936),(1102,1058471271925932171),(1103,132506923581610),(1104,118211057508499),(1105,4169211886127802425366),(1106,2213861520664204410902),(1107,125358755668167),(1108,1085497268072218825),(1109,8744526868602383892494),(1110,129206710821018),(1111,1058471271925932218),(1112,16107307057),(1113,517519691585264109423133081744),(1114,8486470663288824971398),(1115,7674696810111240904840),(1116,133605092835482),(1117,1040449725315760270),(1118,118211594215559),(1119,125358755684502),(1120,968389382498336903),(1121,15302598855),(1122,1085497266461343889),(1123,151046518514938761147261861910),(1124,70730536206127803474788490),(1125,136905573728361),(1126,12987016787981636993041),(1127,133605160050838),(1128,129206576603334),(1129,1585320400987095065),(1130,136905573990569),(1131,125358755692694),(1132,2066283061725987340310),(1133,1085494518957547718),(1134,1080982122229792827),(1135,26599578134303431016529942),(1136,1085492868415045830),(1137,74962256293718157952106630),(1138,127007620407462),(1139,16926990841650492131688462),(1140,4169229890630640156686),(1141,65289410679054060817121415),(1142,29319698144468883111936022),(1143,132505110650929),(1144,132506923434153),(1145,29319698112917294823981070),(1146,10551803340134145040406),(1147,1040449725517127830),(1148,7674777888648898789520),(1149,114363102093451),(1150,129207784259723),(1151,1396214294534086678),(1152,26296202859679909463449626),(1153,26599578134303431016497166),(1154,132505044336838),(1155,614090803558058118686878875786),(1156,1085462078800461854),(1157,118761685926023),(1158,113813011087441),(1159,114363102478471),(1160,968389382498762887),(1161,8486466158589753508040),(1162,1657386792527863887),(1163,10551929453568162258970),(1164,13208413754460270772294),(1165,3579064714901120614422),(1166,8296213649545309759541139105619982),(1167,1085497268072161425),(1168,132506789404900),(1169,1040455772629557383),(1170,1121530463808970968),(1171,1058472916629209118),(1172,184174707867680),(1173,3579028681705518268430),(1174,436892599530545169),(1175,914284055972012049),(1176,129206710657163),(1177,1094501718346629335),(1178,11437373169657520209951),(1179,1657439569421598768),(1180,100949475365906288218857546),(1181,1040450275608510671),(1182,1121528814205984976),(1183,1504311682318065678),(1184,1441214006856777753),(1185,1085494518957662409),(1186,8966203116541158547657),(1187,132506990485703),(1188,132506990485680),(1189,74054676273597726984421512),(1190,1094504467595583690),(1191,133605830860978),(1192,8296332496021207130562548075782162),(1195,176478126538784),(1196,436897546393550880),(1197,8892371093253520957623),(1198,14352192925980401221638),(1199,127008895590599),(1200,127008761258150),(1201,1950141653927059482),(1202,972895731106586825),(1203,118211593429015),(1204,1040450275608043655),(1205,1085496717242679497),(1206,3579028655864109285398),(1207,132506923507913),(1208,133605830910133),(1209,12618036865563303231567),(1210,1040450275608092807),(1211,1121523866068074712),(1212,14362001441),(1213,136904500256983),(1214,1121523315976560841),(1215,136904500256921),(1216,1121528813870399704),(1217,136904768413877),(1218,1062978719843852475),(1219,3590234117173900790961642922041358),(1220,1085494517749383337),(1221,1121528814138753193),(1222,188030850195478),(1223,8892393620597372199057),(1224,11843318655411645177888),(1225,202866405539872),(1226,1121528814071783651),(1227,15638233305),(1228,1121529911972421813),(1229,136904768684089),(1230,134156593365165),(1231,13097638680886774136866),(1232,6715326495144419672203),(1233,9187573055373639557289),(1234,1044962122311327951),(1236,101716101226630),(1237,1589832798117167152),(1238,846849518089030855946956030024),(1239,1117025214511390934),(1240,10551929453568162258958),(1241,100066833784975),(1242,134156727894231),(1244,1058472919917772935),(1245,1094493471136735379),(1246,133604220297363),(1247,136904835916004),(1248,15772459210),(1249,132506923598041),(1250,1085495067505270953),(1251,136355079987414),(1252,34155991763778153507848224),(1253,34156139369260888915304480),(1254,12987052816778589241376),(1255,1044962121035997319),(1256,7969714099905612628104),(1257,118761685377159),(1258,1121523865060974745),(1259,1121523315305160857),(1260,508960089508872224),(1261,5030428814283527379512238442545182),(1262,936862535436583047),(1263,1094493471136932041),(1264,136903694680245),(1265,132506453680273),(1266,16926990841650492131713038),(1267,116009685147786),(1268,972895730905047175),(1269,2150183023526277184971203076702218),(1270,1585333595798167584),(1271,8412683685340961161351),(1272,86744892178375571109511200),(1273,129206576603278),(1274,10604445729),(1275,176474837827598),(1276,1747451634491203618),(1277,1819509228529131554),(1278,819754099772031030),(1279,62871559003796005113151628),(1281,7637771781922016583734),(1282,73450582312183234219262006),(1283,1121529913046163637),(1284,226505905602592),(1285,62871780391747587306209334),(1286,127008895525063),(1287,1103514961828012178),(1288,968372336846889098),(1289,571996609764109550677863374870),(1290,98416425255046),(1291,8966135548799832473746),(1292,133605831139506),(1293,71946493676245460195525287123248996366),(1294,8966135551548611543186),(1295,1040455772025569414),(1296,1040450824424702118),(1297,1040455773166624934),(1298,125358218756238),(1299,8523413693780991590534),(1300,129207784562858),(1302,129206173147179),(1303,11031603344631304355874),(1304,9150666051479267893455),(1305,1044962121573064870),(1306,128107534688406),(1307,1445686270402904102),(1308,127008760782983),(1309,1053969320827281543),(1310,1040456872678277270),(1311,1657452763561164848),(1312,436892599530553361),(1313,126456051793959),(1314,1121528813870399654),(1315,1040445877024710791),(1316,1040450824827379878),(1317,1049465171377447046),(1318,9039449580055130734624),(1319,1121528814205796553),(1320,86871082917903),(1321,113260302041103),(1322,12322888959833724805134),(1323,12617969311018801094687),(1324,927843788423544859),(1325,1080966175754420251),(1326,16926990832643292876972046),(1327,26296202859679909463449614),(1328,134156727894219),(1329,12322934001327489499150),(1330,202317723697256),(1331,1089970077414260850),(1332,102265185853575),(1333,810742502202261534),(1334,1117025764334076084),(1335,1585320400450224145),(1336,4464634536726706454560),(1337,4169401053256614141977),(1338,73450914551752541345202310),(1339,1094503917571063974),(1340,1094503917638443174),(1341,1117025764266959021),(1343,129207784284330),(1344,1080977169931051089),(1347,73450730012249808406995078),(1348,12986944725439192760337),(1349,136905507045564),(1350,7600878270131204579382),(1351,53199082463660704275710088),(1352,55617229250799540561395848),(1353,129207918780558),(1354,1099010266178748588),(1355,65289927304997658451706002),(1356,132506923434160),(1357,8597218685024632193230),(1358,1657391190910009447),(1359,1085494518957547689),(1360,1026938926030594183),(1361,1121528814205984944),(1362,133053390503966),(1363,1117024664621359272),(1364,136905036882101),(1365,9187523502580377649304),(1366,133056611729438),(1367,1121528812326559913),(1368,1094503917571219657),(1369,1053959970750283865),(1370,1693419988130267191),(1371,134156593750204),(1372,13208332681419566997559),(1373,1094503367748239538),(1374,4464548962834349219872),(1375,1121514518809747640),(1376,12281397278),(1377,133605830877365),(1378,8855364996965891448886),(1379,927841589400092687),(1380,12987016787981637378080),(1382,13208337187767973437495),(1383,911215146982866876630619643921),(1384,9150666051479267508390),(1385,1085496717980680364),(1386,15237406969485557424159),(1387,9150620975343235571742),(1388,9150404814659709632569),(1389,1053967120931905690),(1390,6715326496793754263686),(1391,124806650757288),(1392,1026919682631073959),(1393,931005871798895159290219675704),(1394,133605160050823),(1395,123615100178952994481725446),(1396,8634121186418619629703),(1397,12618036865013211848726),(1398,1080950781651591198),(1399,8486430102296889712670),(1400,10588940063896416542737),(1401,1026919682631098536),(1402,927840490828922958),(1403,1035941176207327271),(1404,1585400116922744864),(1405,9187564043226314096808),(1406,136905507012792),(1407,963870386016215063),(1408,7896044219949998620695),(1409,31131869213115185679745038),(1410,1117019163639873575),(1411,1085481323140030609),(1412,133605965357206),(1413,133606300901577),(1414,133605092892873),(1415,1103515515141021862),(1416,1504245711217672223),(1417,12322888959833657655327),(1418,11437373169657520111647),(1419,411077715929231053555777610326019267510278),(1420,129207784399021),(1421,4169319975818065346591),(1422,175929444237344),(1423,1292566082095407129),(1424,11437247068317056942099),(1425,968367938397724810),(1426,113256140365839),(1427,2914801757321091604502),(1428,16241868896),(1429,30788406132753),(1430,16711983320),(1431,131953811923116),(1432,72543223797119520225738892),(1435,1121521666037842089),(1436,3579028681705518579744),(1438,129206576603151),(1439,1099011915513651410),(1440,1058470171139063946),(1441,1589801458478759958),(1443,1121530461996646552),(1444,114363102445583),(1445,1040445877024596103),(1446,1117025762857664601),(1447,133054732910670),(1448,129206576603271),(1449,1121530463808970936),(1452,1085496718316142761),(1453,1585329197751205905),(1455,1085495067505139857),(1456,1121528812259319953),(1457,26297051414413649717231647),(1458,132506453516464),(1459,133055269781590),(1460,1396207697464320050),(1461,1121529913180356761),(1462,9187577554574280925337),(1463,136905372541104),(1464,16175014064),(1465,73753441132027985081565363),(1466,1771076599854733115406),(1469,1288072926284996630),(1470,129206173704365),(1472,1288077327485624345),(1473,15839207605),(1474,72540862010325358939914257),(1475,128657223270486),(1476,136903694655641),(1477,75263602025642968384438417),(1478,132505111232685),(1479,1000352270272777460025936576541),(1480,8892357563211104788625),(1481,289712426013869455805281026054),(1482,16106913841),(1483,133056612122702),(1484,1116992772810154000),(1485,11807033199946923212832),(1486,16926990787607296603275286),(1487,1085496718316085393),(1488,133056612319334),(1489,508966138030972960),(1490,1441182670641168413),(1492,133056612188246),(1493,206716307021912),(1495,75264155639664602150125704),(1496,117269494126181939113377821),(1497,29319661111355401872654367),(1498,133056343523430),(1499,2028404385075001414370904277966858),(1500,235851754438688),(1501,282270278483854357868694290438),(1502,106394327382951211756339232),(1503,13023883245184839188494),(1504,9664471073),(1505,13872496536165609562167),(1506,1445717609303105568),(1507,4169401053256949825565),(1508,1117005969499996217),(1509,1080962878159519856),(1510,13825064993),(1511,1026919682966642856),(1512,1053944579467083944),(1513,16242262202),(1514,128656686399566),(1515,136355146842232),(1516,128655343992862),(1517,128655344189494),(1518,1080992565912535083),(1519,927843788423381007),(1520,10551974491763392094230),(1521,1058457524204880006),(1522,8855121755855695503393),(1523,8855473044873370263623),(1524,9150512885652569923662),(1525,9150422813660022513722),(1527,127558852329543),(1528,106394622792125097779666976),(1529,9187573048773214306472),(1530,131957100331120),(1531,128658297012326),(1532,132506923376816),(1533,86445796998760748584001558),(1534,8523418197380820164758),(1535,8855364983771751915550),(1536,614091710584567810178229362838),(1537,1022435325195247754),(1538,1040449725315760209),(1539,8929151952371149709393),(1540,1040450275608486038),(1541,1058470170803527819),(1542,1080982122230399088),(1543,13577348635934461796369),(1544,4169432588351824986129),(1545,8855401009271242760281),(1546,7896044216647773003834),(1547,16309215382),(1548,1117005966950203407),(1549,73148646126795141430788234),(1550,1067478468093370536),(1551,1638581),(1552,128654740119690),(1553,125358755242134),(1555,132503769030773),(1556,102264246001680),(1557,133053390389264),(1558,102264782872600),(1559,133053390454808),(1560,128655343943704),(1561,86441406101644783734988825),(1562,15704260667),(1563,8486466127797655748697),(1564,1058460275534078091),(1565,129206509420559),(1566,131953878524016),(1567,133057014612080),(1568,1117024663345430617),(1569,136351925076083),(1570,136355683713144),(1571,175929444237368),(1572,1117010367815032890),(1573,15704997984),(1574,508966138500546592),(1575,11807033199947459985440),(1576,6309002663585047068686),(1577,100949475365906288218857486),(1578,4464621029226359029785),(1579,842270997188419627),(1580,837753100084658209),(1581,8855364996969582493774),(1582,68916704750315353461104779),(1583,1080966725309087856),(1584,10551893424771143295001),(1585,1058456975589851235),(1586,1080990366620844071),(1587,8596691704486682026016),(1588,4746653347430740316531365471772704),(1590,16107044897),(1591,1638588),(1592,1121528814205796521),(1593,510079051633395754579089604622),(1596,1292580927314640918),(1597,72846340893923491622494343),(1598,4665484102188652763256395961466894),(1599,4178567610929197779327296697794591),(1601,1288047087694561297),(1602,6161428710995370622990),(1604,936862535235281035),(1605,1121528813668991160),(1606,1504246261309030431),(1607,10588940058398791647246),(1608,436893148078538784),(1609,10551803340134145040398),(1610,1771076599854733115409),(1611,13873000948669723893815),(1612,133053457252406),(1614,508960090112852000),(1615,4464621025927824146457),(1616,9187505471138766872729),(1618,75264635318065312367788238),(1619,75264635367604908268863694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7406580c50255 0x1244bf82db0fe6 0xe143c04953892a 0xec2a585ec92ab) (w 0x29724d3c081048a 0xb0c44c49b78582 0x27960b389e49133 0x28063fc82a31081)) (q (w 0xcba4f2c2c113c9 0x28ae092812906ee 0x26609580990251 0x24252ec3b10705) (w 0x200a048c9e31112 0x175c35e4a7d876e 0x250445185ad09e2 0x2a1646185269507))) (q (q (w 0xcda52eca5d1621 0xaa219bc2d90a1e 0x2cce06f8acb8582 0x219a59ac16b1905) (w 0x204612180711022 0x24d420484eb0a35 0x2d161eb819a9677 0x139e300862d09cd)) (q (w 0x2d560778c791361 0xecc1d785b908bd 0xece40287c5073a 0x16e619a81691095) (w 0x1d2a425c2450d59 0x213c5884b579826 0x204354484f96f6 0x2a041dc874a96bb)))) (q (q (q (w 0xd861b084808773 0x102c540c0e307dd 0x1dec42c86a296ef 0x42c1ff477b8e96) (w 0x1f425bcc34907b2 0x6d419d47a18f42 0xe7411b80eb0b86 0x129c5bd864d123a)) (q (w 0x29042aa8573108a 0x10ec32c85ed0bc6 0x1c7436c83ad13c6 0x2040a680db0dea) (w 0x3bc51a801a8677 0x2e840da882301b2 0xcec27084870586 0x36c2cb86f50ede))) (q (q (w 0xcbc1ac874d0eee 0x64a326c7570d22 0xbe432c8271010e 0x10c41c386371022) (w 0x299c47083a9036a 0x124c1b582c31742 0x2e5c1e184e1090e 0x165c37a8bd30c9a)) (q (w 0x1444197877701b6 0x1aba326c75716ca 0x2f4c3268b7f8622 0x4c19d84e08c9b) (w 0xd64247874d0d22 0xc44556832f16e2 0x1dbc5e987570c9a 0x26dc37a433b8b2e))))) (q (q (q (q (w 0x193606d8bd3061e 0x2e9e19d82390102 0x193619d82390c99 0x6d45d0833f183d) (w 0x299c18786f5103e 0xf1c12982550752 0x193403680710cb2 0x8e45e98ba7172e)) (q (w 0x6d45d9464d8676 0xcfc19e8ba11752 0x2e9e3bb8c1f0586 0x1bd45d3897f0025) (w 0x1d341d48a67061e 0x19641e3825304aa 0x1b40408071172e 0xcec11c8bd30eae))) (q (q (w 0x2e82009c64d0cee 0x1d0418f4ba788de 0x6d411a87ab0b5a 0x6b44bf89811742) (w 0xcec11c80db0eae 0x1bd4009864d0cee 0x2e844a1832e8c9b 0x1eac00d8235036a)) (q (w 0xc7c42a85ad01de 0x36c3ab81ad0586 0x1bd4009833b0472 0x1d32009c64d0eee) (w 0x4a19dcaf90812 0x2f4c5bf8bd3061e 0x19360a185f28027 0x2162055c1830155)))) (q (q (q (w 0x2a8400d4741848a 0xa8406f80ef0cee 0x11c4245866a9303 0x36c0098773035a) (w 0x16b45d083470542 0x1d042b481af036a 0x260406d877302aa 0x1eba1a3c7570026)) (q (w 0x1f2c1d449818812 0x1c45cb86590682 0x1d5c1a3806d0102 0x29b44a5853a868f) (w 0xd1c64c416d82da 0xcbc5e98b7f17a6 0x50432643478eae 0x252e51b87d08c9b))) (q (q (w 0x1d041558829000d 0x1d345d080ef036a 0xe3446b897d1752 0x97c0688a15065e) (w 0x4c3b98757035a 0xd1c2f9864d01b6 0x1e5e98311155a 0x22045ba84a5060d)) (q (w 0x15742d381ef0fca 0x6642a2857705f2 0xafc170820b0616 0x1ec0fb4307857a) (w 0xbe417d8a010b0e 0xafc15e8307040e 0x1dbc3ae871d0db2 0x9145e9864d01b6)))))) (q (q (q (q (q (w 0x165c37a80130ee6 0xc1e1a385f3015a 0x2c542df847b0e99 0x17e443285410f9a) (w 0x1dc03d87ab102e 0x1ff42d685b10102 0x1b640da83070fa2 0x91406d876f0e3a)) (q (w 0x165c37a80130ee6 0x11ee1a385f3015a 0x205c5cb83e30551 0x1ff42d6806d0102) (w 0x4c3b983070fa2 0x3cc2cb86f501b6 0x2ab4003847b1742 0x1bd43ab81ad0622))) (q (q (w 0x25da003cbd30b2e 0x3ce50f848b06d2 0x7ee18581fb05f1 0x2e24008849513a9) (w 0x2ab41cd86770846 0x2e840da87730622 0x4c003832f01e6 0x6b41a38bd30eae)) (q (w 0x7ea008c5970dea 0x3c00881a704fe 0x2f4c1a3864d000e 0x12843e640078b2e) (w 0x2ea2008c245153a 0x1dbc3ab895f0676 0xd1c0d68a1f01b6 0x445d085b30ffe)))) (q (q (q (w 0x16b43d585b110ca 0x1c3bb80db0cd6 0x4c3b985970dea 0x17b401d40078ede) (w 0x1db401d87488023 0x4e2f680070a56 0xeb41db8b5f0ca9 0x10044ea8ab2860f)) (q (w 0xc1c21e433b8922 0xf9c003852b0676 0x4c3a484910bda 0x4e003852b021a) (w 0xc1e4ce803b0ed9 0x123c27182530ca9 0x10ec3b683ad076e 0xc1c19785330076))) (q (q (w 0x2f4c3ab830b0e92 0xc1e2f680070a56 0x10e4339840116d9 0xcbc247874911a6) (w 0x4c184850f012e 0x14ac5e98757060e 0x1d22009c5ed000e 0xc1e003852b13da)) (q (w 0xc1a19dc5ed13d9 0x14ac00987710bda 0x2042a54013800e 0xe41a0832e860f) (w 0x1a1439543478082 0x2dec32a806d1742 0x37c5958155036a 0x1d5c1888aad1666))))) (q (q (q (q (w 0xc6c2d68569102e 0xbec2cb86f10582 0x14ac5e9868d02e2 0x11dc5d3447b800e) (w 0x1f8c28e81af036a 0x16b42d788170f3a 0x58440d831b09d6 0xb0c34682fb035a)) (q (w 0x1c29585970de2 0x15061888aac894b 0x14ac3b88bd3094a 0x14dc29144a5800e) (w 0xc2c08682db0922 0x11ec3398bd30612 0x129625280070a56 0x12943b682451071))) (q (q (w 0x14ac34682fb02ee 0x1c2958749000e 0x16f41de843a894b 0x16cc2b487ff123a) (w 0x105c208831b0b5a 0x5dc3a443bd8586 0x1c41de45238d1a 0x1c6436887550a82)) (q (w 0x165c37887490d1a 0x1c29584a50a46 0x10ea1decbd305f6 0x1cac3e4806b0fa6) (w 0x54036808101b2 0x5040a1815302a2 0x43402285230262 0x19cc5e983090616)))) (q (q (q (w 0x116003852b08f6 0x32341d7891d0b79 0xcc44538b970102 0x1a3438c86d10eaa) (w 0x14ac29185970de2 0x2d122a0c757000e 0x40c5bd872b18ba 0x15041fa83fd01b2)) (q (w 0x19541888aad008a 0x15a442287ff077a 0xc6c00d85ad0b66 0xb0c20484170822) (w 0x1d242cb86f105f6 0x19cc25284010a46 0xc24185810d08f6 0x1d5c003852b17a6))) (q (q (w 0xef63ab832e808b 0xef424a85370a51 0x1004022877105b6 0x43423d8673094a) (w 0x14ac5e983090616 0x21c3c04045800e 0x1b443aa89a70e56 0x5040a180150e32)) (q (w 0x4fc556868d02c2 0x10c43ab832f17a6 0xef6003852b0e92 0xdea208c0871121) (w 0x10e400d8401068a 0x136418385ed0026 0x1c6436887550472 0x105e01f80070a56))))))) (q (q (q (q (q (q (w 0xfdc23b8acd1751 0x178c21c840106f6 0x54c2b685690bf6 0x1b4018802d1742) (w 0x2e5c20b80a704b2 0x1db44ce89e30822 0x1bc4022803f077a 0x50c00a81310b2e)) (q (w 0x2ab434681610282 0x1d5c1978bd3027e 0x1c2958749085e 0x94405440318a66) (w 0x1cac1a088e10eda 0x12f4018865500e6 0x5040a180150262 0x4fc556868d02c2))) (q (q (w 0x10c43ab832f17a6 0xc6003852b0e92 0x19cc00d834510e5 0x1bc406c80df01de) (w 0x5b428f812a80e7 0x14ec1fb8ab30086 0x2ad43b840a98802 0x2e5c1da876d091e)) (q (w 0xb41bd878508ee 0x141437880a90052 0x114018853b0182 0x15b43ce896d075a) (w 0x15a42f184390802 0xcbc217807302a2 0x165c0a08143002a 0x1a340b081310eae)))) (q (q (q (w 0x1d245e9813f155a 0x2e5a018c0070a56 0xd141a08ba90026 0x1cc0a885730062) (w 0x540b0832f085e 0x4fc0a18aad0d1a 0x2f4c3ab81310282 0x4e2cb80070a56)) (q (w 0x241a283411835 0xcbc1fe80318016 0xa2c1888c6880e7 0x250c039897b0f52) (w 0x2f4c0d683b50eda 0x1d5c19785970de2 0x14ac346874902ee 0x2c60d8b97000e))) (q (q (w 0x1ca054c0090026 0x2dec06f86730f52 0x2a421d85ed0ae6 0x1d240bb86f10eae) (w 0x2e5c003852b0d1a 0x2c60d8311155a 0x2f4c2cb80130012 0x6b44a18c6880e7)) (q (w 0x1c29585970de2 0x2a43d9876c8153 0x36408180fd0582 0x306c1888aad00e6) (w 0x165c3788bd3172e 0x5dc3ab832f0026 0x1c295868d0e92 0x242a039c00b0012))))) (q (q (q (q (w 0xc43c087c7085a 0x21c43394031865e 0x90c40889b70576 0x19540c28ba1036a) (w 0x9c01680871476 0xc44556803100da 0x165c3788bd30eae 0x1a343a481770026)) (q (w 0x9e03980070a56 0x19cc17c86c11455 0x2cac4db81ef0576 0x614077824316ea) (w 0x2340438aad0caa 0x2f4c3ab806d005a 0x1a343a48177008a 0x286a018c0070a56))) (q (q (w 0x324418e85ed00e2 0x22c421d88030caa 0x277455683ad0f96 0x2ea401888910622) (w 0x1d545e98073004e 0x165c37887190da2 0x5dc3ab832f0026 0x1c295868d0e92)) (q (w 0x1254542837a804f 0x11c3e5820b021a 0x1c42ae86550332 0x3bc12281b510b2) (w 0x2ab43b680971742 0xc444bf862112fa 0xaf416186730ee2 0x6b415d82c1057e)))) (q (q (q (w 0x1bc438c86d10eaa 0x1d5c19780450b2e 0x2ea4346874902ee 0x2f4c42b8015015a) (w 0xc6003852b004e 0x2e8459d80f30ee1 0x16bc0da88170f3a 0x6b418f8bb30b5a)) (q (w 0x1d5c19785970de2 0x14ac346874902ee 0x2312039c027000e 0x914053876d098e) (w 0x19543e580730472 0x1d5c55680ef1656 0x215c5d485970de2 0xc4003852b17a6))) (q (q (w 0xfd2018cbd30622 0xcf43c087c7085a 0xc63ab832f0062 0x42417c86311559) (w 0x3640228bd30192 0x22c442c8aac80e7 0xe1c041808b11c2 0x2e840da8073002a)) (q (w 0x1bc40d680d9144e 0x1d240bb80130b2e 0xc403680270d1a 0x14ac3ab832f067a) (w 0x17d43b64073800e 0xe1c04188e10caa 0x1a343a481770eae 0x1bc40da803100da)))))) (q (q (q (q (q (w 0x29e003852b0b2e 0x2e8405382150029 0x4c2cb81ad144e 0xcbc19e8031004e) (w 0x1cc003852b0eae 0x2e841228b0280e7 0x1dc4310897d0eda 0x178c21c84010812)) (q (w 0x2ab407789b10ad2 0x1b40398ba90622 0x1bc45e981ad0062 0x5dc3ab832f0b2e) (w 0x1c295868d0e92 0x81c10f89488063 0x269c17c876d1842 0xc441c68aad01a2))) (q (q (w 0x1c643688755001e 0x1d240bb8757065e 0x4c0188b970d1a 0x2f4c003852b008a) (w 0xc7c290887e80e7 0x136c3d482390a66 0x28d433985ad09c2 0x36406f87ab08fa)) (q (w 0x2e840da8565046e 0x269c040876d1286 0xc440f78205155a 0x1d540d682f903f6) (w 0xcbc37887190da2 0x1a343a481770eae 0x165c0098031172e 0x1cc00a8bd3008a)))) (q (q (q (w 0x4e003852b004e 0x8e42ad88990ee1 0xa44346874902ee 0x6d40d38a0f152a) (w 0xcbc0d689611742 0x9fc0d181c30eae 0x1bc44f2867300e6 0x2ab4040801304be)) (q (w 0x9c0188b970622 0x14ac5e980450b2e 0x2edc47340a7800e 0x2dbc3b882c31132) (w 0x2e8404081b5014e 0x6b41888961155a 0x1bc438c86d10eaa 0x1d240bb8757065e))) (q (q (w 0x540258b970d1a 0x283c54a828104be 0x9fc0d181c3034e 0x9c01880730026) (w 0x1c29580450b2e 0x115c60e400797a6 0x102461a8c488027 0x1112013c5130136)) (q (w 0xc650c83d517fa 0x51c35b86f90271 0xb9c02680458032 0x5540578121023e) (w 0x16d42b985630636 0x59c46f83ed0bbe 0x1adc09c407381c2 0xb9c0268019028e))))) (q (q (q (q (w 0x5540578121023e 0x18b42b9856302a2 0x14245eb851b1036 0xf3c19285010a0a) (w 0x59c00380e100e6 0x66187831317b2 0x47c02582e70089 0x300c0a881550242)) (q (w 0x158c057842b01b2 0x146c40d862d0ae6 0x1404282850917ae 0x6404d8a1907aa) (w 0xc4c5ec800702ce 0x11615d830f1862 0x114c039c95f0889 0x1c053ca190ef2))) (q (q (w 0x2cb44df84448153 0x2a411e883d109a 0xc3c00380450802 0x2bf44308996808b) (w 0x30602280070afe 0x8f400cc2cb0031 0x3045eb8c31170e 0x1f445fa40f3861e)) (q (w 0x141428d862d0b6a 0xf5405485010802 0x2f5c0b382cb01e6 0xc4c5ec80070182) (w 0xcba060c30f1862 0xf54229844512b6 0x1c00c809b1432 0x661878c310182)))) (q (q (q (w 0xc3c20080a90479 0x661878bd70032 0x6457e89951079 0x6600380450182) (w 0xb5c2bf886112fd 0xcba022c019000e 0x1b2c5fd40c188a6 0x177c21685730746)) (q (w 0x3ce5ec83cf07da 0x2dea07ecc890f15 0x15cc07e8bd50d96 0x140428285170c5a) (w 0x2f64060837101e6 0xc3c0228bd70626 0x11142338477000e 0x3dc04d8195004e))) (q (q (w 0xae406c8101020a 0x1145eb801908d2 0x2f72079c445061e 0x3de11b8235048a) (w 0x3f63de816f0d9d 0x43607b8bb90b19 0x486323852f0ca9 0x1c40408bd50d0a)) (q (w 0x4e6222845300da 0x8e412182590ca9 0x7ee29787e71082 0xeb41db88f917a9) (w 0x90c2a585ed087a 0x1be435b8bd90c8e 0x261c12c42058e02 0x1adc37c8701040a)))))))) (q (q (q (q (q (q (q (w 0x11ac013810d03f6 0x2f5c0d782b70062 0x312c02280fd0182 0x2f6400384450272) (w 0x209a018c30f0626 0xcc40aa8b87004e 0xae423980d9020a 0x2f6407e81390062)) (q (w 0x640798bd70626 0xc62228045061e 0x131c1588267065d 0x2a401340f388a6) (w 0xc3c0228bd70802 0xa3c36a81968153 0xc7c18d851d0fa2 0x17b42f285b50f3a))) (q (q (w 0x82c22d84510872 0xd6422280f30152 0x2f6407e8c4b0182 0x6416982cf17a2) (w 0x1145eb80310576 0x3f4538830f0626 0x1145eb82bb1896 0xc4054831317b2)) (q (w 0x175c5044031861e 0xcd4625802707d6 0x140c1e78bd717ee 0x1c0188a19170e) (w 0x3da054c30f008a 0x15540d78185123e 0xaec2f682b91456 0x14cc06b8a710872)))) (q (q (q (w 0x646258027065e 0x1414561822917ae 0xc450c84ff08b2 0x2f640408045000e) (w 0x2a6054830f0626 0x131c5fa40c181b2 0x19843eb818481e7 0x35c53882bb1456)) (q (w 0x312c013832f085a 0xc4c06c80c117aa 0x2b0c1148bd70032 0x1164282830f1432) (w 0x1c018850309fe 0x2e1409040c1808a 0x2f5207bc7cb1112 0x6bc07b810d8152))) (q (q (w 0x11641898bd90572 0xc3c003803109fe 0x1f2c08640f78182 0x3dc15d8b2b0242) (w 0x13fc22c831317b2 0x30418780070062 0xae44ee818e81ef 0xcbc1c3806d0576)) (q (w 0x188c3a981550a36 0x177c2eb81310ae6 0x312c01383ed11be 0x2f6407b80a917aa) (w 0x14141148bd70626 0x140c1e784ff08b2 0x1c0188a19170e 0x2a60608045061e))))) (q (q (q (q (w 0x15cc5068b4902a9 0x9c03183ed0bbe 0x4045c38bd71896 0x177c2b98b7a81ef) (w 0x3dc5ea802707da 0x20ba07bcb8717ae 0xeb45c38c4b004e 0x2f6406080a901ee)) (q (w 0x1145eb80190626 0x13fc22c830f1432 0x1c0188503079e 0xc3c1898bd901fa) (w 0xc61e78ad48033 0x1a32022c0fd17b1 0x5dc054c67f0a5e 0xc4436540c19896))) (q (q (w 0x13f207ec0c101ef 0x57c619410d8a12 0x57e1e18c7a8273 0x26da0c7c00f0ba5) (w 0x5ac40841fb82ce 0x856320849a840b 0x254a0cbc44d032d 0x6ac19b421f834a)) (q (w 0xade22985848563 0x327a15cc16f134d 0x144c03142cf8836 0xcde1968aa080c7) (w 0x29f21dec2d90ab5 0x90c3c4417582ea 0x7c5c943f780e2 0x13458a89350a36)))) (q (q (q (w 0x119e1218c94882f 0x11a63fc8c5716e9 0xa1c1f280b10a0d 0xb14445811f054e) (w 0x16842b1840f01c6 0xf962eb86230bbe 0x1004235c4391895 0x2c06b812b08f7)) (q (w 0xc7c2d987ff01f6 0x2a2224dc23903c2 0x2342d98bd50ffe 0xda4090803907c2) (w 0x3ec625842500ae 0x4640ed81a117ae 0xdbc21240578802 0x2f6c07e812700ae))) (q (q (w 0x11aa02bc0fb0032 0x4841f085b30ffe 0x35c02b8181004e 0xb0c00580fd0936) (w 0x15e00c8bdb17ae 0x1ffc03488cd01e5 0x9c09083e10b66 0x2f5c00481811896)) (q (w 0x1a607d800b1522 0x16cc09587ff08f5 0x3ce17d831b01ae 0x100412d8c270a35) (w 0x35c092812b0302 0x8e418f85af0f3a 0xb7c5e880f300d2 0x2c1f380fd00ae)))))) (q (q (q (q (q (w 0x2f6c5eb82c301f6 0xcba02bc0190622 0x10c0208bd10352 0x65a02bc31100ae) (w 0x147418286b7066a 0xc6c18f862707d6 0x17942da85d70f3a 0x2a423585ed0bc6)) (q (w 0xa04265860717aa 0x3274625406986b2 0xf3c60f806917ea 0x9c02b850d0a02) (w 0x3f40038bd70586 0xc4400c8bdb07ce 0x2f541d688c880af 0x16cc3ff8ac9087a))) (q (q (w 0x1a600580090fa2 0x142419784231249 0x1a415d8b6a81e7 0x11140798bf501fa) (w 0x1a600387c1107a 0x1a4079c4011019 0x20f43e084451896 0x15e188800700ae)) (q (w 0x1a62eb85e308d5 0x2f6c618840b0d7a 0x14242808c4b079e 0xc4402b80fd000e) (w 0xb0453841198032 0xc6c17182a6824b 0x177c1f285b50b42 0x141428083cf07da)))) (q (q (q (w 0x2f5c11e8c4b024a 0x30c407182c10232 0x3f400384e500ae 0x641888bdb07ce) (w 0x466204891a80af 0x1ae4092c95d0a89 0x49400a446b8d6e 0x496235852f0da2)) (q (w 0x1c02235c3030151 0x1be223dc7550a5e 0x129638c849b8a5e 0x49226cc40912ad) (w 0xc6c18f8213047e 0x496252847b09b2 0x3c4092846b12b1 0xf3c1ed811901d2))) (q (q (w 0x49620482c3000e 0x494280850514e1 0x15c07e80070812 0xc445ed8bd70586) (w 0x4961888c4b0032 0x30c4071842d0ea5 0x2134200897f1896 0x65409e832f0916)) (q (w 0x1f04280844507b6 0x15c092883d0a12 0x645ed80fd000e 0x102453840578622) (w 0xf3c08c8c4a824b 0x15c5ec80ef01fa 0x9a08cc01917b6 0xa1443b446b87ce))))) (q (q (q (q (w 0x2ec0268021030e 0x295c1f782130396 0x245c4d882a9054e 0x15cc2d085d7063e) (w 0x146c31686230b6a 0x1404282846b1036 0x3f400382c30232 0x2f6407784a508f6)) (q (w 0x2ee00c8bdb00ae 0x3cc077806907d9 0x1f042808445079e 0x2ec5eb883d0a12) (w 0x640038bdb17b2 0x2b7a034c05701fa 0xbe205dc30b0612 0x2ec545842f0992))) (q (q (w 0x213446a8445090a 0x1a4003883d0a12 0x20411c846881e7 0x1e0432d873104b2) (w 0x1fb4264863708ce 0x10b419782f903de 0x1d8c07e853b085e 0x1cc40368a248233)) (q (w 0x1d8c3d9824508d2 0x11ac48f8c4088d7 0xcbc3a784070cb6 0xbec29c842f085a) (w 0x1c27f84450232 0x1d8c03483e701fa 0x1bdc02b86b101de 0x46600c840101e6)))) (q (q (q (w 0x289429b805f05f1 0x2cd2203c143070e 0x1f2c3ba865b15e2 0x11ae3b183ad1112) (w 0x1854235842d121d 0x3bc3b88763080e 0x6437b811907b6 0x100407980570d62)) (q (w 0x4aa203c00700d2 0x208c16f888701ae 0x6bc0df89e70056 0x1dac23a8a1f0012) (w 0x2045aa8331066a 0xae37b80ef079e 0x13d401584070e61 0x1ac41ed81190a1a))) (q (q (w 0x64003840101e6 0x1852015c05701fa 0xea419783870682 0x2dec398846b144a) (w 0x15cc4d8806d0ec6 0x3bc52b83db0bbe 0x1c35886f70ee2 0xf3c02b80fd0032)) (q (w 0x240e1402b8056 0xda410384a908e6 0xbe419787ed0992 0x142400c8a8b085e) (w 0x1f0422280f3137e 0x4660038069107a 0x2ec0ed88c308e5 0x11144df8afd0232))))))) (q (q (q (q (q (q (w 0xac41e80f30f82 0x932015c069000e 0xae42a5873100da 0x1dd421c85ed048a) (w 0xdbc29988a90e9e 0x1b7438f876301fa 0x140c22287f50ec2 0x3ce1978401000e)) (q (w 0xcba08cc04103d9 0x1c01587f50ec6 0xb7e6478154840f 0x1ac43ba82b90e9d) (w 0x1d8436e871f00ae 0x101e003802b0fea 0x99c04082391909 0x3f420385331292))) (q (q (w 0x1ac400c86f701de 0x11143fa850100ae 0x81c003802b0a06 0x1b41228468880f) (w 0x10c445483a90eea 0xcfc299801d08d6 0x111410384070e62 0x1dc403480fd0a06)) (q (w 0x1ac400c86f701de 0xac3fa850100ae 0x494351402b800e 0x101e1618698840f) (w 0xc6c1b18285032d 0x1e742d685190a36 0x15a40c3823b048a 0x208c42a8a5f0ada)))) (q (q (q (w 0x11a6077808116f6 0xb1c235c23b032d 0x1b8c35983070572 0x1e744d88bab0a2e) (w 0x2042f685e50ae6 0x15c4203840913da 0x11a437444758a26 0x11d41038469824a)) (q (w 0x111422d832f06b2 0x140428284590a06 0x15c07e8019000e 0x96432244758056) (w 0x16d418388670472 0xae44f686f30bda 0x114437186b30dd2 0x2fa254c45b08d2))) (q (q (w 0x1e742bc81970c36 0xa1c0d8823b048a 0x208c42a856d0316 0x12a407789b114be) (w 0x116c1ac846908a2 0xc140cb42878102 0xc6c18f851d0606 0x17b42f285b50f3a)) (q (w 0x19ec20489ed13b2 0xd6414386950d46 0x2baa143c4e508b6 0xcd45aa445181de) (w 0x49404086e90e8e 0x111427f8505040e 0x3f400c8007050e 0x11d41e7802b00ae))))) (q (q (q (q (w 0xa1e18b8306840f 0xae45cd82590de5 0x8e437586b30dc6 0xcd43778287063a) (w 0x1b8c35986eb07d6 0x178c07785b50bae 0x10244f687530bda 0x641038571080e)) (q (w 0xac289805701fa 0x11d4216842f079e 0x81c3e0832e840f 0x105c4d84207800e) (w 0x105e56486a2850f 0xfc219cc45d0671 0x1bca05ec339017a 0x11cc26e81af0e42))) (q (q (w 0xcfc23b81ef1842 0x14cc222851705f2 0x140428185050a6e 0x1c21683870862) (w 0x1554376832f00d2 0x27b42f2879d0bda 0x144c41880fd0dd2 0x6410386e507ce)) (q (w 0xc0c5d843398056 0x4d4166853d0492 0x54c32280ed01ce 0x26f40368a0302aa) (w 0x1bac35986e30f02 0x17b42da85730672 0x1ba433e832f13da 0x6400386ed0dca)))) (q (q (q (w 0x81c015806901fa 0x15cc2d082868673 0x237c3a985df0e26 0xf3c217842d14ae) (w 0x139428d85050a02 0x1a417080fd000e 0xac19c82c301de 0x1340108bba850f)) (q (w 0x245c49a898d07de 0x16842eb831b1362 0x18b431185b50ae6 0x3f400384e5050e) (w 0x3bc03482e107ce 0x8601583390586 0xc0c026801f0171 0x26c448b8b15126a))) (q (q (w 0x16d42b985a10636 0x7bc233864e803f 0x14dc22282f901ba 0x1e0421685010a06) (w 0x26c448b806d0262 0x3bc03480fd000e 0x10243a2832f0672 0x2f2143c02b0042)) (q (w 0x164405f826d0006 0x15342a285c10c3e 0x72c14283050332 0x2c5449a831b063e) (w 0x15b42b488090b5a 0x18b414382c301de 0x1b1c343801f0bbe 0x102420687430e26)))))) (q (q (q (q (q (w 0x3f400384e50042 0xb0c103806905c2 0x17b2001c02b0672 0x1c8c34189ed003e) (w 0xce416180030e1e 0xb8407e800709ca 0xe103802b00d2 0x7e01580fd0675)) (q (w 0x3a422e84490fc5 0xf3c1ae83ed135a 0x153428085c303ea 0x147428d81d50a0a) (w 0x178c2f285d70f3a 0xb84003830313da 0x1a9434a869900d2 0x84c2d08409040e))) (q (q (w 0x7c2da831b063e 0x15c0158003080e 0x19ec35180fd0032 0x1402001c0570006) (w 0x146c00fc50507aa 0x64001801b0c46 0x111450c4021800e 0x64001801b000e)) (q (w 0xac1ea8a3c8057 0x842b4815101b2 0xc00d87c101fa 0x2c22010c0070032) (w 0x15e0a8802b81b2 0x3f4180801f1035 0x1c00c80030036 0xc053801a803f)))) (q (q (q (w 0x1004034c0070032 0x1ea403440218042 0xc00d87c10516 0x29e28980070032) (w 0x2c408f87a90cbd 0xaa415381cb0a8e 0x1a542d085630802 0xc4434c802b0d4a)) (q (w 0x2c42a3402b89ca 0xa9c61881cb023e 0x2c2406c80ff0552 0x2f6c23d8bd90d6e) (w 0x158c2d0831f0056 0x18b418183050b6a 0x141400f851b1036 0xf5403485010802))) (q (q (w 0x6c3e080fd09ca 0x8400380190006 0xd3c236401f814e 0xc44054402192ea) (w 0x15cc02b867a8057 0x1004282851b0c5a 0x3f41ea80690a02 0x64001801b0f82)) (q (w 0x7c01580a7000e 0xae3e5834a803f 0x1ac202bc28b14e1 0x1a43e0831101e6) (w 0xf543fa8bd70a02 0x1c00c80030036 0x11ca00fc01f014f 0x51c18d40b190b6))))) (q (q (q (q (w 0x19b42da8563023e 0x146c538862d0d0e 0x36420080a701fa 0x7c3e087a91612) (w 0xf54280850500d2 0x1c00c80030036 0x1a43fa87a90516 0xc00d87c107aa)) (q (w 0x295200cc0070032 0x1bfa00fc3350a9e 0x42c0ce406998b2 0x9ec28140a78226) (w 0xa0c05c40bd87b2 0x3ce20386b0817f 0x1dd207ec6090dc1 0x1d2a08fc6f30586))) (q (q (w 0x51e35187231636 0x72e354853f0d61 0x136a0eac1fb0cd9 0x1ba20fac4df03ca) (w 0x2c9435141d583aa 0x1cc45f48c54840f 0x84e394872d0cd2 0x9b635680810e59)) (q (w 0xa161ed827b0a01 0x12ea143c3dd0869 0x1cb2009c4b30026 0x3bc354430397ce) (w 0x76437043398dde 0x6940d4870283b3 0x2e04560434b8356 0x17b42b987330a5a)))) (q (q (q (w 0xd740348ac886bb 0x30bc4bd8b670802 0xd2c399852d12fe 0x1c59489c30e12) (w 0xd76399852d0696 0x30bc03480e31505 0x25fc5b38b290e12 0xd2c003897b1386)) (q (w 0xd740ec87330a5a 0xd76012832e80d3 0xd2c0038069169e 0x36c2968c5880d3) (w 0x23445a78c3f0bd2 0x12f4594837106d6 0x2e0c23b832f156e 0x2e244f08521052e))) (q (q (w 0x143c034834b000e 0xf761a5832e852f 0x111c0038a7f0e05 0x29cc0878aa48893) (w 0x29c617819d03b2 0x2a6c24c8b2307ae 0x1c0ff8b4f187e 0x1d40528c2a814f)) (q (w 0xc4c365419d80da 0x178c0ec843b08bb 0x295400f8845036a 0x8740538b67033a) (w 0x2d3c1da8449179e 0x12545da88d10e06 0x122c1b8836b06f2 0x1c23b8b2907ba))))))))) (q (q (q (q (q (q (q (q (w 0x30fc14b80690696 0x19fc0bb89d8803f 0x15420cec52d014f 0xaec594819d01b6) (w 0x7c61f80690a4e 0xbc4d4419d969e 0x111c19f852708e6 0x6741c287811682)) (q (w 0xcbc00f806903fe 0xd2c00382970e06 0x12dc1c2819c83b3 0xa5c38184c503b2) (w 0xcf460a419d800e 0x1ffc1bd8b4f0872 0x32442d983ad076a 0x30bc594817d063e))) (q (q (w 0x7fe0c18a8e83b3 0x1ccc296824503b1 0xaec00f8c3f00d2 0x67419781e705b6) (w 0x1a400f85270696 0x16d44cd831e803f 0x2ca45e0843b0bda 0x25241d689e30472)) (q (w 0x1304197848f149e 0x1c1a58069003e 0xc7c11c8b70803f 0x5f446985ed0b6a) (w 0x10746258c31170e 0x213415d89c30846 0x123c196801f15fa 0x676409832e80d3)))) (q (q (q (w 0xa4456f406980d2 0x2d5a0ecc10d0fea 0x177430783eb14ca 0xcd422f85ff0bf2) (w 0x1a2c0bb85e8843b 0x10fc10e87670e8e 0xb4416c817b05ea 0x26c46883cf17e6)) (q (w 0x122c1b8836b03b2 0x15fc46a84771616 0xcb400f8509109a 0x19a40718752843b) (w 0xa5e5e687230dca 0xb4621c8be5086d 0x1a1c33681711029 0x175c2da85e305a2))) (q (q (w 0x38c33842d98bbe 0xb644b983ed0dde 0x10b414bc42f052e 0x68c4c181d9079e) (w 0x76615d8069003e 0x1fd421a80cd0fd5 0xb641e7829685b3 0x2fcc16a82f50956)) (q (w 0x26c5a382bb03b2 0x108c20e8375004a 0x131410e84011562 0xcb400f850900d2) (w 0x2f6a0ecc4bd033a 0x178c2eb86bd055a 0xabc0a2801911a6 0x5dc0ce8019065a))))) (q (q (q (q (w 0x2a2c0ec8c4b0152 0x2c2c5a34145803e 0x2f6a10ec50915fa 0x1684156847316d2) (w 0x234c42685ed06d2 0x235c222809b0916 0xabc0a283cf021a 0xcb4618821d0576)) (q (w 0x5dc00c825f033a 0x2a2c0ec8c4b0152 0x11140864145803e 0x213413e848b07b6) (w 0x5142118b6b05ae 0x1a40ec8019012e 0x7c545819d065a 0x76629c8440828b))) (q (q (w 0x1a1c09c83130d45 0x15a43ff84390dfe 0x26c20085ad0b66 0x4e615d831b083a) (w 0x1960ae88b700c9 0x19409c89590cd9 0xddc0ec81a105ba 0x674200842306de)) (q (w 0x14e45c182bb05f6 0x27640bd4139828a 0x19d43368c3111a2 0x13441d8844e83b3) (w 0xcd4122848d08be 0x1d1c29788d102f6 0x234c37f8c4b0e96 0x16cc2fc88650ffe)))) (q (q (q (w 0x139418d85ad0b62 0x76400f884d08ee 0xaec17d806900ca 0xde41b583710916) (w 0x142446a8bf30416 0x51419685391706 0x21340ce8b0b0136 0xeca032c01f0272)) (q (w 0x1c6c3b3830300da 0xee41da80a50eb2 0x76624f88d102f6 0x7c00c844516e5) (w 0x10ec20181d88417 0x1b4c3a341d98872 0x16cc2fc87ff03b2 0x139418d85ad0b62))) (q (q (w 0x10fc04d884d08ee 0x23440bd801f05ea 0x1a1c0b9864e83b3 0x57445b81739782) (w 0x19416b820b03b2 0xaec17d80691616 0xde41b583710916 0x2fcc1138221109a)) (q (w 0x2e0c284813911aa 0x7c0ce832d0a72 0x3bc04d4065828a 0x2bf41ba857e80d3) (w 0x7e00f819d00ca 0x19606780cd0fe9 0xfac52b8a8d0671 0x33e1f58aef07da)))))) (q (q (q (q (q (w 0x52209cc245147d 0x24401c414586be 0x4045ec87ef06ce 0x3cc35380630376) (w 0x1ac4165865f0092 0x2b5a024c6a30926 0x2f64552801f00b2 0x1024572809a8123)) (q (w 0x21c09141498802 0x276c2dd83b517fe 0x1ac412280630292 0x2a9402c86a9003e) (w 0x1a8c356809117b2 0xf645bc8aba80b3 0x172452a409184f2 0x9040b2412388f2))) (q (q (w 0x1bc444d877082cb 0x4b414c8126833b 0x82e28488d483b3 0x1a0a10ec25f0031) (w 0x103c0f142278602 0xa5e1058bf28483 0x58635681610d1d 0x10e214cc24509a5)) (q (w 0xc7418d843b028a 0x15a42b385ad0bc6 0x1d3a0a2c3010ad6 0x2c54342af82ee) (w 0x27e443e854485ab 0x2c8216bc2bd057e 0x9cc00c42d981d2 0x110c42842db800e)))) (q (q (q (w 0x22f44ad81c2865b 0x121c239885b07aa 0x20d43bf832f0686 0x19740bb866c86bf) (w 0x5c60b8868686cf 0x7a1d8c7a91811 0xc4400f43b3861e 0x4c4405815287b3)) (q (w 0x11061ea86d687bb 0x17c04187f11161 0x2dac5a3444980c2 0x22ac25d444f8a12) (w 0xc4c32944678966 0x8d44c9817f0fba 0x11a603686190aaa 0xf32236cab1065d))) (q (q (w 0x1c42a543cd961a 0x10241f544758486 0x1dac4e687468933 0x1dc0e944a98e72) (w 0x137618989f48993 0x8aa27ec02d1105 0x8ae18f831b0472 0x152a283c3d5000d)) (q (w 0xb9c0c487010df2 0x54c2aa88390466 0x143621c85ed0ae6 0x17b42da831f0092) (w 0x1d22024c4010872 0x147e37f852f004a 0xfde17682e507ed 0x12428f453f8e6a))))) (q (q (q (q (w 0x8e4036808704b6 0x273c0f6836f13ba 0xecc18789c7084a 0x12616981bb08ba) (w 0x23a212dc08704b5 0x1bfc39a82ed85da 0x310228fc74b0d46 0xbb62868c4905da)) (q (w 0x1efc35684690f05 0x147c17686b10d52 0x1ac2176c06d1162 0x1ffc4f6870d0e6a) (w 0x1ac2234c2330b1a 0xfde32d870d07ee 0x20e428682e50d35 0xfde23483f70812))) (q (q (w 0x1a8c327853f0dfd 0x14fe22089ee8a1b 0x2cac0908411065d 0x1c29f809b01c2) (w 0x2f42070cbd90596 0x3842a0c1a50352 0x2f5c6188313056a 0x1c00c830f04de)) (q (w 0xc4c53440e18766 0x243c4e088888a8f 0xfdc625454d870a 0x2e44090816b00e2) (w 0x26c44484df0472 0x1c0d484c70a7e 0x7d226fcbd90032 0x57a0fac1a51112)))) (q (q (q (w 0x1040d2832f0092 0x69429f831303ca 0x124c19740498202 0x7b20afc1a509c2) (w 0x7d4024815f09ae 0xab426f8bd10082 0x9dc08083130566 0x1c00c80e104de)) (q (w 0x23aa020c3b30a9a 0xcbc1ba804981ae 0x7a40d2800b0202 0x64137827717a2) (w 0x27a411e40e1800e 0x1e7428e815f8802 0xb2c0b387d10b5e 0xc4c5ec80e11862))) (q (q (w 0x2fd41d98bd708ee 0x1c00c82770082 0x9dc1d9815e81c3 0x18e20afc0070032) (w 0x30c4165815f09ba 0x9dc5fa83b317ae 0x7b602080070032 0x2fdc0f682d30231)) (q (w 0x2f440dd80e1139e 0x1c00c826f04ee 0x694080834681c3 0x2fdc0f6825b0376) (w 0x2f4407081e5139e 0x6413b826f0082 0x59c3cf40e1800e 0xc4c23b8bd90a3a))))))) (q (q (q (q (q (q (w 0xb2c0f68bf7139e 0xecc5eb8c3102be 0x6413b804117ea 0x2c0244119800e) (w 0xf0462540498202 0x5ac02482bb0c0a 0xa4c464812117b2 0x70423b849d154e)) (q (w 0x2c00489cf1246 0x3840d083b304de 0x6413b8bf5048a 0x12608c8041000e) (w 0x57e1a0804306f5 0xeb462580271391 0xcba0b5cbf5048a 0x125c4f4816b02be))) (q (q (w 0x1245fb84790342 0x1045fa83b317ae 0x3840d4811908ba 0x57e003801904ee) (w 0x298428286251301 0x243c3d48c4b0136 0x2fd41d98bd717ee 0x6a408c845d0082)) (q (w 0x100400c827701c2 0x124222800702be 0xeb44e48c4a81c3 0x11740af840101c2) (w 0x9140248bf708f2 0x6413b8bd717ea 0x12602083b3000e 0x1092070c2451391)))) (q (q (q (w 0x44c46041198a7e 0x5ae1d987a482bf 0xdbc0b581010231 0x22c428641018766) (w 0x25541e2806d011a 0x22c41fb4119865e 0x25541e2806d011a 0xecc22e8119065e)) (q (w 0x27a404d80490082 0x151c14340418202 0x40602483850016 0x1040808113117d) (w 0x106187804916a2 0x104080c3851381 0x9442c740418092 0x10dc61581af0bda))) (q (q (w 0x30fc1d687cb11ca 0xcfc5a688e111a2 0x94031806d108e 0xe141978b2912aa) (w 0x104003834b188a 0x1f92024c30f003e 0x1b9c02c80d3172a 0x1e540368b7d0f96)) (q (w 0xcbc4aa86cb0406 0x7bc187801f0082 0xe1411484430f82 0x64456813b0262) (w 0x9e41ed85010a0a 0x12602081910092 0x1ae42978a290029 0x14cc25b4015832a))))) (q (q (q (q (w 0x641ed83850a02 0xc3c024801504f2 0x1ffc4f640598082 0xc4c1bf88d08233) (w 0x111c197833f144a 0x1c1a583850976 0xc3c020804900b2 0x17460482868093)) (q (w 0xe1c0078955004a 0x5ae2eb83ea80b3 0x22742238059065d 0x12418780070696) (w 0x22c41fb809a80b3 0x1b4041808b1802 0x18c19f878111c2 0xcbc0548c4b02ee))) (q (q (w 0x7c020801917ae 0x12402c8387061e 0x147c17684688377 0x7c22484c10fba) (w 0x12dc045808300da 0x70604d838700be 0x2a4c44e84431612 0x164024830f0376)) (q (w 0x115c2598bd080b3 0x6ac22981a50352 0x124187838700b2 0x32c06388ac8093) (w 0x1040c8801480b3 0x1060248059061e 0x255401289df0381 0x270444e8443065e)))) (q (q (q (w 0x6ee020830f070a 0xcbc1b780b511c9 0x2d61c28349101e 0x2d4143805d1525) (w 0x10444e81bb088e 0x1241c289c100b2 0x6415a80488083 0x1b45aa40418082)) (q (w 0x7a456840498662 0x7ac24e40b588de 0x26443e841bb86f2 0x287c1f98a168383) (w 0x2b8456f8a4483cb 0x26cc01989ee83d3 0x149a0f5ca23144e 0xd4a0f6c491138a))) (q (q (w 0x22143a741f592ca 0x1a101c6e90cda 0x20c2f9423d915a 0x3e408181ad112a) (w 0x1cfc51883491812 0x9463bb84010812 0x106c165817d1939 0x141417d8ab684b7)) (q (w 0x1c538811b0527 0xb2c20d825b0ee6 0x1fa208dc67702fa 0xc4435780df0992) (w 0x1c7436c83b30dea 0x96e00f817d0eba 0x7c12d82c11931 0x17b42da85730ac6)))))) (q (q (q (q (q (w 0xc7a12dc17d0872 0xb043f48b33045a 0xc3c10486f50d5e 0x5f42da85730b42) (w 0xcc439b422d803e 0x1da40da825d1046 0xb0423b848501be 0x82437a8aab0d5e)) (q (w 0x7b633b830f03da 0x7b43b983bb0a61 0x8b42f6843b075a 0x96c20084130832) (w 0x1c00f849f05c2 0x19dc0be875d0e3a 0x46e3a6811b0eee 0x1d7438e86d90571))) (q (q (w 0x1d7c3e541ed8e9a 0xf3c5aa873e8413 0x17cc198823d07ae 0x234461c806d0c9a) (w 0x36c10489f316a2 0x1cbc02086f5000e 0xf8c5f0420983da 0xb0c128806d13e2)) (q (w 0x4dc3bb844711d2 0x1d7c385801f115e 0x132c06d874d0236 0x1cbc02086f5000e) (w 0x7b6348820903da 0x4a2104c0f90761 0xaec06a812b013e 0x1304129863b14ce)))) (q (q (q (w 0x36c54c88f1135e 0x1cfc3a687770812 0xf1c5a585f30412 0x144c3af811b022e) (w 0x45c5a885f300b2 0x35600381ed0ee6 0xe1406a84470fed 0x3560f68773000e)) (q (w 0x8541bc830902d9 0x1fbc10d889f179e 0x2a6447889c30982 0x111c289811b0ebe) (w 0x45e0f68773000e 0x227c11c81ef16e9 0x10241f741299532 0x364094416d866a))) (q (q (w 0x1c06d8447022e 0x1cbc04081ed0ee6 0x22a460f40d581aa 0x23c4260825314ce) (w 0x1dcc00380d51532 0x1d7c4f140d583da 0x3560f6877301aa 0x45e21a837d1255)) (q (w 0xef4533412987ba 0x1d7c54c88f104a6 0x3543bb801f13c6 0x1d7c0f68773000e) (w 0x11d41ca40d58236 0x1d7438e86d90237 0x35432c80db0e9a 0x1fc2104c3ad03db))))) (q (q (q (q (w 0x27cc1c28b510f2a 0x2d6c3b981ed180e 0x1c7436c84750bda 0x53406d874d0eba) (w 0x82400380d50cb2 0x145419540d590ba 0x12fa06dc1d706c6 0xb1415441d78726)) (q (w 0x8262078a8083db 0x1c020835b1159 0x94653b80d4845b 0x35212dc2f501a9) (w 0x11e410142d39432 0x1d3c52187470e96 0x19d407186f28407 0x3bc038877a85db))) (q (q (w 0xbd63748a430c9e 0x6c458a81d10469 0x15bc2c5856d1012 0x30643c6876a8363) (w 0x294a0e8c6f70e62 0x352195c06d0752 0x252463743478a06 0x10fc27983468697)) (q (w 0x1fd406a4353879e 0x21844bd8b3686eb 0xdfe4bd89e086f3 0x2c00c87e1000d) (w 0xb5406a4393801e 0x62c0c3859a85ab 0x2464382418b8312 0x20fc06a43958e12)))) (q (q (q (w 0xeee22586b08763 0x3521dec3d501a9 0x9cc06a426f84de 0xf1e27f80d484e7) (w 0x3521eac50101a9 0x1f8406a43dd8886 0x6b627281ac87c7 0x3521fbc4f701a9)) (q (w 0x13d406a441389f6 0x9fe272827e8833 0x352212c50901a9 0x13e406a43db87b6) (w 0x9de13b80d48887 0x35213dc27b01a9 0x22e406a427984f2 0x111e27284468893))) (q (q (w 0x352225c94501a9 0x253406a445d8f4e 0x12463bc80d488d3 0x35224ec9bb01a9) (w 0x277c06a44bf937a 0x135e50e80d48993 0x35214ac29501a9 0x281406a44dd940e)) (q (w 0x13ce2728a7a89bf 0x35227ac83d01a9 0x26d406a44f795ca 0x13ee272851089f3) (w 0x35227fc61701a9 0x253c06a45019516 0x14262728a6c8a07 0x352286cafd01a9)))))))) (q (q (q (q (q (w 0x285c06a45119332 0x41e08380d48a2b 0x35228fcb0d01a9 0x25c406a45319612) (w 0x151e58580d48a7f 0x3522a6c57f01a9 0x98406a454f90d6 0xe861d080d484c3)) (q (w 0x3522a8cb0f01a9 0x2cfc06a455b9802 0x15ae60b80d48acf 0x3522bbc4e51651) (w 0x139438142298452 0x86e272821a8af3 0x3522bfc4e51549 0x24cc06a435786ae))) (q (q (w 0x163e34b80d48b0b 0x3522c8c9a301a9 0x213406a410d821a 0x166e2728a0e8b2f) (w 0x3522d3cb6b01a9 0x7406a45bd94f2 0xade27282b6803b 0x1a10fc4e5043d)) (q (w 0x1f0406a400789ca 0xa1e27282868b7f 0x352032c06501a9 0x82c06a4297852e) (w 0x5260a480d48417 0x352048c09101a9 0xa1406a40bd817a 0xd7e1af80d4850b)))) (q (q (q (w 0x352227c44f01a9 0x11b406a432d865a 0x7960f280d488db 0x3522e1c8cf01a9) (w 0x13941ad43cd879a 0x8f6272823c86b7 0x8b2220c44101a9 0x29d406a422d89ca)) (q (w 0x35628580d489cb 0xe32285c7d50e11 0xed437445c9877a 0x1a8c3df84d28ba7) (w 0x20ac0ab45e98d5a 0x134c1b084d082af 0x17ce1ae800686c3 0xc4434c8245060d))) (q (q (w 0x270c1ae86f30dca 0x1bb437186b30dd6 0x10e42f684e9000e 0x1ba4200867d02ee) (w 0x1acc37584748c0f 0x10ec32285ed0dc6 0x1ba41d6816f0f96 0x1912304c6990dda)) (q (w 0xae408d86f313c6 0x1b8c35986eb0c16 0x1b943768699075a 0x1ba208dc6e90c12) (w 0x2d92304c67d02ee 0x136a305c5010442 0x2e6230ac5470a3e 0x4942dd8bc9076e))))) (q (q (q (w 0x15c42ac46178812 0x136e26d84770c2e 0x196c39883b703a1 0x111446884db0e9e) (w 0x252411c89471152 0x15661ee800289b7 0xb0c09241d183a2 0x12a230dc1730c2f)) (q (w 0x16cc3c687ff0ab2 0x193c391822b00ea 0x22240e8861b0ae2 0x185400d84db075a) (w 0x5cc29d850507ee 0x94c5e782210446 0x69c15089490472 0x6a419784c70342))) (w 0xeb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15704932439),(3,1917043),(6,1026919682631073927),(8,1945617167941230624),(9,1058470170803470504),(10,7637789809514732667014),(12,1917106),(13,14362787926),(14,8523328118240641990770),(15,2039994),(16,74962256293718162582790279),(17,1022662088029662530511866953759),(18,129207180583113),(19,1053959973032108121),(21,1026938926433181831),(24,15237960912789815353375),(27,1044962122311057576),(29,1585329197751590944),(32,1695927),(34,128655343992865),(36,60149335686491133622616095),(39,91284894117785883143143462),(43,614073271218696279718214959136),(44,129206509035667),(49,1035928528602734689),(50,136899600736370),(51,86444911428887246354432014),(52,963872578529910807),(57,1053967672365736135),(58,9150670552876314411063),(72,8634044614227690414194),(73,963870386419859607),(75,1121528264315601077),(76,65288783350142316842197135),(77,14362820694),(81,7674566190327676354696),(83,6862697755509462089784),(84,15704997916),(85,62870636585526976587071624),(87,708186330525489717430808944659),(88,8892375605649107108009),(90,9150666051479267647654),(91,68623707732133345900019043124610875426),(92,282270278373146871828672757766),(93,124807254859944),(94,1017931725836279922),(95,282270278373169389826809610246),(96,15704997921),(103,846820507706706249576388157522),(105,9150666050926625734753),(106,1121515066619011186),(109,277330306792439746886575341625),(110,1040445326866129038),(112,4169432588351825379360),(121,1116992773749678110),(123,1531937),(126,1116994974383554617),(128,15772459215),(131,15638126706),(134,136904365981810),(139,63474287563835883835883534),(140,1932110767105695776),(141,114911180210230),(143,1117024661197946937),(144,128655343878160),(145,299615645461887276137289482254),(146,4464634536726639345696),(148,63472184558449734371762190),(151,289712427268365146958739079202),(156,202325776801900),(162,5821299173574772849331399951622170),(163,72543149947057640258748448),(164,6862796847897752903769),(165,132505043869835),(167,1967611635298214628990811881299983),(171,16624574865262352122691598),(175,968389382498607239),(176,131951999451169),(178,7626800098753644282063944331755574),(181,1860035030454779974),(182,103367622153040725921095702),(184,6442721305),(185,1179681),(186,1445708812001714193),(188,1121528814138851406),(189,136903694860366),(197,30238918754318),(198,194621209395299),(199,1053955575052951699),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,277330306866150144393750085666),(204,14905419600110310195234),(205,92918531571846),(206,96723216208173269390852128),(207,99515601338502),(214,15705333875),(216,10588822941716185341966),(219,255045873673483131460744527882),(220,10847144912192706764806),(221,136355549880457),(224,4169401058206027284512),(225,100066833784966),(226,126456052383911),(227,131953677172766),(229,614090803520939420316755820574),(231,1026919683100868776),(233,29233222134314316329596796922178171858345584148490),(234,6715299442753416716302),(235,269902968788146322503121567778),(236,7969808679346279465096),(241,124528251687765581851000857),(242,4685796232327918672635962653196402),(244,75264524642111064458494120),(245,69823878815974173573562536),(246,11437526291493953937430),(250,8486475169637500330190),(251,264949393987766173110248816646),(252,10994736881380184383498),(253,247724369865023502),(255,435806883468553039978706321544),(257,74962256289190369471234135),(258,30788875968529),(259,113260301647887),(260,12618117929805699014681),(261,136903694557298),(265,614090803521155593099473960992),(266,9150670557827942711496),(269,9150670557277918281843),(270,1916979),(271,9187428918740993122419),(274,1121528813870252205),(275,113254932652091),(276,124257096065138),(277,96722773211589328304013344),(278,932344090925940851),(286,115462613713011),(288,124528251687765581783891993),(292,960738189015586722443776229393),(293,15089945614031377539106),(294,1026940026012426382),(296,1058472919313989746),(300,1085494517279621265),(301,1121525514999611506),(302,3837386676579871416342),(304,1121525515335155826),(306,1441218405239021600),(307,1085497268072161446),(309,11289920813158069854226),(310,1080977170870697999),(311,100617462112370),(313,102816485367922),(315,102816619585650),(316,100617327632498),(317,102816350888050),(318,837769598330101906),(319,819754100241612915),(322,134152969150578),(323,963881381267652723),(325,136351656902713),(326,1080967826968477808),(329,132506922688573),(330,124259243827314),(331,9187505488181733982322),(332,202317723697232),(333,4169450602749730717728),(334,136351656124444),(335,963870386419859479),(343,136347495178269),(344,136904768397465),(347,1085492317383893107),(348,34155844189820615089471519),(358,1441218403963764753),(359,544997683828621337),(360,12987588775371487248463),(361,124259243802738),(362,8486470661086043594866),(363,960732748074450556284108587042),(364,11437373171306787553299),(365,15705006261),(367,279803768244540444497489870862),(374,8855256894083166822423),(378,4868347812306426788837842311446559),(382,122105197404644304371384354),(385,8855473096552094556231),(387,1072086300081512511404085870623),(405,936857584748593167),(406,1058472916428152946),(409,3579060206902842753046),(411,118210990121095),(412,8486322015906839584791),(413,1945621565987807264),(419,124258908258418),(421,132506990379184),(424,136349643120727),(425,97863179329587),(426,1035947225669755014),(427,1026938924822585458),(429,950359589014364275),(430,129207918862543),(431,8892371094353368023154),(432,61146921975065661993044060364001869858),(434,13577348635934797389872),(435,10200817688),(441,968389930576674995),(442,136903291977842),(444,136903627571369),(447,1121521665970733237),(449,1486246156249423882),(452,1085496712611577990),(454,1053957775351300234),(456,13245271208861257801798),(457,15705006227),(458,886437612163849164542370693178),(461,508936997013020697),(464,1058472919582457970),(472,1062978720179241074),(473,2039991),(476,131955220938833),(477,9150296712870456139806),(478,14430134386),(479,157794482004000),(483,134155586650226),(486,968388832675364978),(488,1271282688770091462077457424766480533688680471),(489,1522279351851835410),(490,134154512908402),(492,2039967),(493,14161174642),(494,129208120270962),(496,1441218404903288849),(497,842271545871089778),(498,849263441162063704976221536281),(515,819742001720664094),(520,1085481323139833991),(521,124808731189362),(522,136353804386393),(523,106391301806169801298804766),(524,134705409843314),(530,16712114290),(533,1117010919181975702),(544,118207097659506),(545,134704335839346),(546,15705358563),(547,15436898419),(548,118211057238130),(549,8892389116448459006066),(551,1121521665903624306),(552,103366957998188231465033759),(558,1058473471284658290),(561,3837386676579334406158),(563,71032730740470033236230158),(564,1062978720179503218),(565,33853797224871843798065186),(566,1058472921327673458),(570,130869909619354619324129297),(573,15704997989),(574,118211527385238),(575,931005871429744086342016106550),(576,297137347494716231541116469282),(577,15704998003),(582,508963937866678304),(584,118761685827698),(587,1117024664621465768),(588,12618117935304398225478),(589,12483125315),(590,972895729294139506),(594,15704997955),(604,131955220398129),(607,111063224967282),(609,1085496717980688557),(612,972895730905194610),(615,1085481323207401670),(619,8338896697503398379634),(620,1445722007349682208),(622,1121520564580032626),(623,68311208710241123220471862),(626,71032915262005098922950770),(627,130568453148416927244681254),(628,102266796138550),(630,93696068076206599713513494),(633,1117021912754921587),(634,136904365719666),(635,118761685311602),(636,134155586953330),(637,1117025211356913779),(638,114363102060679),(639,1099002566443196530),(640,136905036890226),(641,124256962101362),(643,15705235667),(644,1117022462577901683),(645,131953878499389),(646,136904768422002),(648,1121511768487010418),(650,8338874179505261527154),(655,118211527385202),(657,15704342561),(664,125358755201138),(670,14351864145614343323654),(671,124257364779122),(672,128658229903540),(673,14647012050793696149510),(674,14315123789751604543522),(675,128107534688370),(676,14942159955973048975366),(677,1072086299601816092997629239310),(678,136903694680178),(679,1058472918307479666),(680,1103511116825542770),(681,3514655),(682,3547439),(683,129206173802666),(685,614090803558089643885612679282),(686,14942159955973921456143),(687,3449113),(688,3514649),(689,3547417),(690,1549697656571709014030),(691,1099007517198532722),(692,3383583),(693,14429634674),(696,136351656443961),(697,3547423),(698,127243907144476693860114454),(699,12483190880),(700,837768498281513075),(701,217710953578554),(702,219909976834106),(703,102265185525790),(704,3186983),(705,3186987),(706,1040456872745427058),(707,270242368740180000),(709,3481903),(711,127243907139973097386860582),(712,9187559539073642471538),(713,963869287847886934),(715,136904768684146),(716,2892087),(717,1103481976277581939),(718,7896134288640320413774),(720,3547447),(721,927821796849270862),(722,2629947),(723,1121521663890104434),(724,247606446115881701997610811420),(725,80273610948675),(730,3547457),(731,2213861508018545573910),(732,31133418919791602167963673),(733,36574286156395326617550880),(734,1058473471284396146),(735,15369388146),(736,3318087),(737,118761685434482),(740,8634044613675988369522),(742,23879015370781403396653070),(743,3514703),(745,819717260024864822),(747,3383639),(748,3449175),(750,3514711),(752,711649014735487006),(756,111230030553349177867632670),(757,3252579),(759,3285347),(760,1035908187906162790),(761,125358889885811),(762,4169401030715082153998),(763,132506923598000),(764,3383655),(765,3449191),(766,1657386792527724561),(769,129206508961863),(770,4169432579003828797472),(771,119309226369078),(772,12214255649),(773,9187564045975227310194),(774,1080944184179867760),(777,10588822942266880737311),(778,1085497266998419570),(779,4464634536726639337504),(782,222109201236019),(784,136905372664015),(791,1445717610041311280),(793,797180568713560095),(794,224308023345210),(796,4464621029226359226400),(797,72846488431799447536992288),(798,1040445877024571527),(799,1121528813870317737),(808,16174948559),(809,1035927979517337616),(823,113262180851790),(858,819735405792378934),(860,837749804301860922),(864,1466517),(865,93697580623654449999962162),(866,14315123807345938333762),(868,80273610948704),(869,1294369),(875,118211594018951),(877,436897546393485341),(879,1589819052812550214),(894,963872582959571002),(912,166033839439910),(922,2176931996571732795406),(925,15975344271033375260704),(928,4169135315038465343502),(937,61056435924611024069853206),(957,594258976739951969489427546126),(958,12322934001327489499206),(959,15302598865),(963,2629919),(967,1117019159009239136),(968,3088695),(969,1117024659184681049),(971,1121528809910419486),(972,2941215),(973,2066251526631850197006),(974,3449209),(976,4464634545523873218592),(977,508950192561848351),(978,136354006179992),(980,125358889951385),(981,3383599),(982,1585320401054597151),(983,13872496542763753201752),(984,2892063),(985,4169401053255070638102),(986,1058460275534192779),(987,127243907148985244444270679),(988,29319698004843549425926166),(989,36573843430029008950460454),(993,4464634531776756580384),(994,3481959),(995,1026940025945243790),(997,125358353014929),(998,1360143716006101034),(999,3023151),(1000,175929444204576),(1002,131948912025659),(1004,1026938925829267591),(1005,132506923581595),(1006,10604380193),(1007,124523824041332732282142752),(1009,1396182408629731366),(1010,1771076599854733148174),(1012,10551974489564368805902),(1015,132506923630800),(1017,1121523864993988761),(1019,132506923581642),(1020,2213825479221526577166),(1021,1121530463808848073),(1022,508937546768842766),(1023,3514721),(1024,2892097),(1026,3481935),(1027,2951834876849242325006),(1028,3449143),(1029,157786428801056),(1031,1040449725382910154),(1035,3383607),(1036,36574286156372784414244886),(1038,11843201539279130247199),(1039,247724370334834713),(1040,2810167),(1041,23878351220444054044270614),(1042,2810143),(1044,2547999),(1045,1292563332980850710),(1046,26599578134329822517215302),(1048,1117010367546597430),(1049,2892119),(1050,1876156),(1051,1364652816010436640),(1052,436897546393485344),(1053,118761685434515),(1056,270242368471695374),(1057,827042477460455760500823244872),(1058,3383631),(1060,34155733468823776454246414),(1061,131951998935070),(1063,2914918868503589281814),(1065,12483543095),(1066,2066251526631850164238),(1068,1771058585456223633422),(1071,1035930179480633371),(1073,117570471175457090184601610),(1074,3481969),(1075,175925618802705),(1076,508966138500431886),(1078,136351858475181),(1079,126456253825191),(1082,968387732895285383),(1084,1693488165703065656),(1085,6862832853051513225232),(1087,1117021357562339383),(1088,270242368740130830),(1091,136349642858551),(1094,1771058585456223633425),(1095,1612345298024710199),(1096,1085481323139809415),(1097,72846304000435343800713398),(1098,129206509420686),(1099,129207784038539),(1100,4464359791308229099552),(1102,1058471271925932171),(1103,132506923581610),(1104,118211057508499),(1105,4169211886127802425366),(1106,2213861520664204410902),(1107,125358755668167),(1110,129206710821018),(1111,1058471271925932218),(1112,16107307057),(1113,517519691585264109423133081744),(1114,8486470663288824971398),(1117,1040449725315760270),(1118,118211594215559),(1119,125358755684502),(1120,968389382498336903),(1123,151046518514938761147261861910),(1125,136905573728361),(1126,12987016787981636993041),(1128,129206576603334),(1130,136905573990569),(1131,125358755692694),(1132,2066283061725987340310),(1133,1085494518957547718),(1134,1080982122229792827),(1136,1085492868415045830),(1137,74962256293718157952106630),(1138,127007620407462),(1139,16926990841650492131688462),(1140,4169229890630640156686),(1141,65289410679054060817121415),(1142,29319698144468883111936022),(1143,132505110650929),(1145,29319698112917294823981070),(1146,10551803340134145040406),(1147,1040449725517127830),(1148,7674777888648898789520),(1149,114363102093451),(1150,129207784259723),(1151,1396214294534086678),(1152,26296202859679909463449626),(1153,26599578134303431016497166),(1154,132505044336838),(1155,614090803558058118686878875786),(1156,1085462078800461854),(1158,113813011087441),(1159,114363102478471),(1160,968389382498762887),(1161,8486466158589753508040),(1162,1657386792527863887),(1163,10551929453568162258970),(1164,13208413754460270772294),(1167,1085497268072161425),(1168,132506789404900),(1171,1058472916629209118),(1172,184174707867680),(1174,436892599530545169),(1175,914284055972012049),(1176,129206710657163),(1178,11437373169657520209951),(1179,1657439569421598768),(1180,100949475365906288218857546),(1181,1040450275608510671),(1182,1121528814205984976),(1183,1504311682318065678),(1184,1441214006856777753),(1185,1085494518957662409),(1187,132506990485703),(1188,132506990485680),(1189,4169216392477416931360),(1192,8296332496021207130562548075782162),(1194,129206509445262),(1195,176478126538784),(1197,8892371093253520957623),(1199,127008895590599),(1200,127008761258150),(1201,1950141653927059482),(1202,972895731106586825),(1203,118211593429015),(1204,1040450275608043655),(1205,1085496717242679497),(1206,3579028655864109285398),(1207,132506923507913),(1209,12618036865563303231567),(1212,14362001441),(1213,136904500256983),(1215,136904500256921),(1217,136904768413877),(1218,1062978719843852475),(1220,1085494517749383337),(1221,1121528814138753193),(1222,188030850195478),(1223,8892393620597372199057),(1231,13097638680886774136866),(1232,6715326495144419672203),(1234,1044962122311327951),(1237,1589832798117167152),(1240,10551929453568162258958),(1244,1058472919917772935),(1249,132506923598041),(1252,34155991763778153507848224),(1253,34156139369260888915304480),(1254,12987052816778589241376),(1256,7969714099905612628104),(1257,118761685377159),(1259,1121523315305160857),(1260,508960089508872224),(1262,936862535436583047),(1265,132506453680273),(1266,247725469376651278),(1269,2150183023526277184971203076702218),(1270,1585333595798167584),(1272,86744892178375571109511200),(1273,129206576603278),(1274,10604445729),(1275,176474837827598),(1277,1819509228529131554),(1278,819754099772031030),(1279,62871559003796005113151628),(1281,7637771781922016583734),(1285,62871780391747587306209334),(1286,127008895525063),(1288,968372336846889098),(1289,571996609764109550677863374870),(1290,98416425255046),(1295,1040455772025569414),(1296,1040450824424702118),(1297,1040455773166624934),(1298,125358218756238),(1299,8523413693780991590534),(1300,129207784562858),(1301,8412544047914190815380),(1302,129206173147179),(1303,11031603344631304355874),(1305,1044962121573064870),(1306,128107534688406),(1308,127008760782983),(1311,1657452763561164848),(1312,436892599530553361),(1313,126456051793959),(1315,1040445877024710791),(1316,1040450824827379878),(1317,1049465171377447046),(1318,9039449580055130734624),(1320,86871082917903),(1321,113260302041103),(1322,12322888959833724805134),(1323,12617969311018801094687),(1324,927843788423544859),(1325,1080966175754420251),(1326,6775141882201651751271721186091018),(1327,26296202859679909463449614),(1329,12322934001327489499150),(1330,202317723697256),(1333,810742502202261534),(1335,1585320400450224145),(1336,4464634536726706454560),(1353,129207918780558),(1354,1099010266178748588),(1355,65289927304997658451706002),(1356,132506923434160),(1357,8597218685024632193230),(1359,1085494518957547689),(1361,1121528814205984944),(1364,136905036882101),(1365,9187523502580377649304),(1367,1121528812326559913),(1371,134156593750204),(1372,13208332681419566997559),(1374,4464548962834349219872),(1375,1121514518809747640),(1378,8855364996965891448886),(1379,927841589400092687),(1380,12987016787981637378080),(1381,1396146123604959254),(1382,13208337187767973437495),(1383,911215146982866876630619643921),(1384,9150666051479267508390),(1385,1085496717980680364),(1386,15237406969485557424159),(1388,9150404814659709632569),(1389,1053967120931905690),(1390,6715326496793754263686),(1391,124806650757288),(1392,1026919682631073959),(1393,931005871798895159290219675704),(1395,123615100178952994481725446),(1396,8634121186418619629703),(1398,1080950781651591198),(1399,8486430102296889712670),(1401,1026919682631098536),(1402,927840490828922958),(1403,1035941176207327271),(1405,9187564043226314096808),(1407,963870386016215063),(1408,7896044219949998620695),(1410,1117019163639873575),(1411,1085481323140030609),(1416,1504245711217672223),(1417,12322888959833657655327),(1418,11437373169657520111647),(1419,411077715929231053555777610326019267510278),(1420,129207784399021),(1421,4169319975818065346591),(1422,175929444237344),(1423,1292566082095407129),(1425,968367938397724810),(1427,2914801757321091604502),(1429,30788406132753),(1431,131953811923116),(1432,72543223797119520225738892),(1436,3579028681705518579744),(1438,129206576603151),(1441,1589801458478759958),(1443,1121530461996646552),(1445,1040445877024596103),(1448,129206576603271),(1449,1121530463808970936),(1450,26297162157928485549760526),(1451,1080981568514555993),(1452,1085496718316142761),(1453,1585329197751205905),(1454,1035914782559559695),(1456,1121528812259319953),(1457,26297051414413649717231647),(1458,132506453516464),(1464,16175014064),(1466,1771076599854733115406),(1467,12618009843414642122777),(1469,1288072926284996630),(1476,136903694655641),(1477,75263602025642968384438417),(1478,132505111232685),(1479,1000352270272777460025936576541),(1480,8892357563211104788625),(1486,16926990787607296603275286),(1487,1085496718316085393),(1489,508966138030972960),(1490,1441182670641168413),(1495,75264155639664602150125704),(1497,29319661111355401872654367),(1502,106394327382951211756339232),(1503,13023883245184839188494),(1504,9664471073),(1505,13872496536165609562167),(1506,1445717609303105568),(1507,4169401053256949825565),(1508,1117005969499996217),(1509,1080962878159519856),(1510,13825064993),(1511,1026919682966642856),(1514,128656686399566),(1515,136355146842232),(1516,128655343992862),(1517,128655344189494),(1519,927843788423381007),(1521,1058457524204880006),(1525,9150422813660022513722),(1527,127558852329543),(1528,106394622792125097779666976),(1530,131957100331120),(1531,128658297012326),(1532,132506923376816),(1535,8855364983771751915550),(1538,1040449725315760209),(1540,1040450275608486038),(1541,1058470170803527819),(1542,1080982122230399088),(1543,13577348635934461796369),(1544,4169432588351824986129),(1553,125358755242134),(1556,102264246001680),(1558,102264782872600),(1560,128655343943704),(1563,8486466127797655748697),(1565,129206509420559),(1566,131953878524016),(1568,1117024663345430617),(1569,136351925076083),(1571,175929444237368),(1572,1117010367815032890),(1573,15704997984),(1574,508966138500546592),(1575,11807033199947459985440),(1576,6309002663585047068686),(1577,100949475365906288218857486),(1581,8855364996969582493774),(1583,1080966725309087856),(1584,10551893424771143295001),(1585,1058456975589851235),(1586,1080990366620844071),(1587,8596691704486682026016),(1590,16107044897),(1591,1638588),(1592,1121528814205796521),(1593,510079051633395754579089604622),(1597,72846340893923491622494343),(1598,4665484102188652763256395961466894),(1599,4178567610929197779327296697794591),(1605,1121528813668991160),(1606,1504246261309030431),(1609,10551803340134145040398),(1611,13873000948669723893815),(1616,9187505471138766872729),(1618,75264635318065312367788238),(1619,75264635367604908268863694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c12f83110d85 0x8ac2d680031896 0x74630b82a10ae2 0x22340d782671609) (w 0x1c3418886b101de 0x74432d87710a5e 0x5cc44f853b0a0a 0x94c5e782210446)) (q (w 0x6840d382a10472 0x6c4a484c70352 0x6a419784c70542 0x6a4197861500ea) (w 0x131c0d4860b098e 0x7461e4898e80eb 0x111c00384c3003d 0xf64459422380ea))) (q (q (w 0x2aac0e1800b0066 0x88c49e82670efe 0x7440d081a70542 0x131c0d4832f091e) (w 0x8840d48b6483a3 0x1d603a81d109f6 0x14220e8c2af0d25 0x1bfa110c1a70616)) (q (w 0x236a111c67f02ee 0x40c364422b928e 0x244af8a1e84a7 0xda61b48a20855f) (w 0x5c61b3817d02e1 0x5f63a381770d15 0x1ebc21f850509f1 0x161419886ef1232)))) (q (q (q (w 0x11fa1b3c6ed0922 0x1bcc1b3846d0f52 0x1bb419783bd12d6 0x17943ce85e30bf2) (w 0xd9e37b86090872 0xed405b83df12e5 0x32429840b78bae 0x1ba21e4c4d705a6)) (q (w 0x1ea44bd86f700ae 0x13e428286090802 0x29202bc4450dda 0xedc37986451722) (w 0x182459c86ed076a 0x1b94030805b0dd2 0x132435a833106da 0x147c02b84f70922))) (q (q (w 0xa54224832f06fa 0x11141e482d304f6 0x1ad449880578dda 0xef44bd84f70b0a) (w 0x1bb41e482d304f6 0x17b44b188d6814b 0x13dc20086e90872 0x50c09f84df0d32)) (q (w 0x1bb41e483bd0c12 0x11c41b38056827f 0x13dc45e80350802 0x1ba43768531020e) (w 0x15a052c3bd014a 0x29435a8931055e 0xf24169827b077a 0x4c409f40578dda))))) (q (q (q (q (w 0x1bb4197405780ae 0x65445e8ae8814b 0x17045c7413f8286 0x4fc224837d1086) (w 0xd9c222818f08b6 0x15c1f386b30dd6 0x21142f685b5076a 0x1b943748ac90bc6)) (q (w 0x151c1ac86090802 0x29446b841d0dee 0x4fe33e86ed077a 0x1004374836717b5) (w 0x1bcc09f80a5083a 0x2dc411c8c4e814b 0x17b42da897b0f52 0x182437686e90872))) (q (q (w 0x19a052c0a50802 0x14c40ca80d90212 0x17b42b98057070e 0x182437686e90872) (w 0x110403680a50802 0x65409d869880cf 0x112409888fb02a6 0x934036844100ce)) (q (w 0x17b42b9877f00ae 0x182437686e90872 0x1a62033c0a50802 0x282c09e83ad12da) (w 0x22b402c81310d6a 0x182449d84450dd2 0x36427b8057077a 0x1ba202cc0670b86)))) (q (q (q (w 0x15a42f187ef177a 0x1b8434c867d11ea 0x31c35a8931027a 0x170c06c84f70c12) (w 0xf740fa8a9b0dca 0xef4033805900ae 0x4244278698814b 0x11241be838b032a)) (q (w 0x13dc02b8609014a 0x170c06c84910662 0x16602c86e500ce 0x19c248807300ad) (w 0x20c202bc0590dda 0x1acc1e88059803e 0x15c00d86090dc6 0x5aa033c3b50dc2))) (q (q (w 0xec12d85e31062 0x17541c1832907a6 0xe744a880510b8e 0x182437186b30efa) (w 0xed424f80570036 0x164564405187ba 0x1bbc02888450bc6 0x14602b860900ce)) (q (w 0xf74260822b065d 0x1fea033c6ed00b3 0x1ce197842512de 0xf441d686331531) (w 0x19c37780731062 0x1b8c35980510de6 0x39c37086ed0c12 0x14637480570036)))))) (q (q (q (q (q (w 0x1414234842d0acd 0xed44e585bb097a 0x1bcc13086f70dd2 0x117423b83e90c12) (w 0x15c00d83350dde 0x117449080510662 0x14419883350dde 0x14602b801b0dda)) (q (w 0x1ae2033c59d0e45 0x7e2039c13b027a 0x2f1c34440a58422 0x4fe3a2883505f6) (w 0x11e43e6855509cd 0x40409f872682d7 0x1b6a080c75b048a 0xbec2008689048a))) (q (q (w 0x115c22a85010b2e 0x404003875b0e8a 0x1a240bb8abc827f 0x1bb42c9874505f6) (w 0x4fc2a084ff0ec6 0x116400384f90356 0x6940d484530202 0x261455b4101906a)) (q (w 0x114c0d58579000e 0x115c0d48459034a 0x20d417885be827f 0x20d41868101027e) (w 0x17f2080c1a90356 0x10b41d5413f8782 0x47401681a5806a 0x22320d4c0410196)))) (q (q (q (w 0x19543b281b5048e 0x17a20d5c76d0de2 0x15cc432815515da 0x1dec21d85ed0bce) (w 0x239425e81af0fba 0x17c1978447096e 0x22540368385113a 0x7d608088d1075a)) (q (w 0x8ae0c881950975 0xb447087cb03ea 0xef444a838511a2 0x6a41f980cb01b2) (w 0x141c0d441f58202 0x56451241a983ea 0x6a0acc1010352 0x36419883f307e2))) (q (q (w 0x520fac5dd079e 0x6a406581910622 0x5404681a4802b 0xe1c0ac40158352) (w 0x25ec54b4015802a 0x40419741598202 0x6a6080877e834b 0x22fa126c1010f51)) (q (w 0x4043ec42958202 0xc3608087c6855f 0x25ea006c1010019 0x4044e143298202) (w 0xd66080897e865f 0x28921b3c10111ad 0x4040e743ab8202 0xf4e0808a0c839f))))) (q (q (q (q (w 0xd5a1ecc10115e5 0x40445343578202 0xfde0808b9087d3 0x328220ec1010b09) (w 0x4044f144418202 0x11560808c8a88a7 0x2f3a22bc1010b4d 0x40451544598202)) (q (w 0x11c608087ca88d3 0x5e223fc1011139 0x40401541798202 0x12460808ae08057) (w 0xa5a254c1011845 0x40454942978202 0x113e080844e89af 0x7aa236c10108d9))) (q (q (w 0x4042fb41eb8202 0x7a608081e889b7 0xd7227dc101115d 0x4041bf435d8202) (w 0xf2608083c886ff 0x17ca02cc10100b1 0x38c0f641018202 0x13fe2b8893483db)) (q (w 0x179c2aa8865159d 0x141e123843b0bda 0x14c638880ef1319 0x150649d80151811) (w 0x1b2c42782a3063d 0x15542da8081046a 0xc8434e8b110ba2 0x114c32445478646)))) (q (q (q (w 0x151c11c824309c2 0x1d40e784890622 0x1c3c252801905b6 0xf4c0584547893e) (w 0x73c2acc4890ca2 0x129400c82db00ea 0x1c422a3c547093e 0xca42a045798932)) (q (w 0x164e29b83d48b0b 0x136a2cec0d912d9 0xb0c18f85a78472 0xf7403a8ad28b77) (w 0x14b417085470e32 0x1a040b187128b7f 0x203c3888b5502c7 0xe1426b806d0ca2))) (q (q (w 0x151c38c83250642 0x112e22581a48b83 0x17561c283491209 0x95a2f3c9430349) (w 0xc240d2834b123e 0xb0c18c42578346 0x2d6438f82fb0472 0x95c56f863f056e)) (q (w 0x1d4260832f0bce 0x2c442e885b50896 0xc8c19085d50e1e 0x151c38c85bf0df2) (w 0x2c442e0870e84af 0x3bc4c685db100a 0xc8c19082570e22 0xade4b081a484af))))))) (q (q (q (q (q (q (w 0xc4434e434b835e 0x16fc37c82570897 0x151e2ce829484af 0x1be22cec01f0e3d) (w 0x169c11845bf8a5a 0x1c3a118c6f905d2 0xc841d6839909ae 0x112a1ccc06d0646)) (q (w 0x27cc38785c19622 0xc8c190806d0732 0x1c44077844a8733 0x12ec1ae84470b86) (w 0x8dc38781ef070a 0x173c1918399073e 0x8c415480d90bfe 0x18042aa85a1054a))) (q (q (w 0x6d4190832708ca 0x1702118c2570e2e 0x11942ff85cf0646 0x1c5c1908327036a) (w 0xb0c38f439984ae 0xb0c0bc871e8b83 0x170400f82310732 0x14342e042318462)) (q (w 0x73c15d81a50926 0xb6c12f8075054a 0x119430085a10032 0x1c6424d81b50a56) (w 0xc8412b87170462 0x3dc3e84231864e 0x156c2bc42578e36 0xc8c190877d0e1e)))) (q (q (q (w 0x1c4c38f871b064a 0x21142eb82a701b2 0xe6612f8231102e 0xb0c1cc85ad04ad) (w 0xb7212bc2310a26 0x122c286859706b2 0x109454a81a50342 0xb6c15082570e3e)) (q (w 0x8c400c800705e2 0x134421288ca8343 0xa94250871f0576 0x168430787cd0fc6) (w 0x119430085f90aaa 0xc840d08717036a 0x8c438d8245064e 0x127c00c825f000e))) (q (q (w 0xc9c190888e8343 0xc9e2a0870e84af 0x1c3c38b81010a81 0x20143e28b1104ae) (w 0x14c42d883230642 0x58c18f85ad0bae 0xe66118871b048a 0x112e38f82c30896)) (q (w 0xc8458883270a61 0x1c5c2eb88450646 0x14c2193c5f904ae 0xc9e2eb83270652) (w 0x1c4c46883b50e1d 0x11dc1b5837109aa 0x1c3a268c7f3034a 0x694427806d12aa))))) (q (q (q (q (w 0x134438880ef16aa 0xe644a082bb0cce 0xc94191832102c6 0x16b4118871b048a) (w 0xc4434e83270c1e 0x58e0d087190896 0x2d5406c856b0e21 0x135c3878081109e)) (q (w 0xc9e19283230642 0x287c04a83490e21 0x1b444b8a3916aa 0xc9419086cb064e) (w 0x1c641ee869d0542 0x58e18881630342 0xaf415f820f13d5 0x1f34365831f063a))) (q (q (w 0x95c30085b50aaa 0x1c5418881630e2e 0x91417080050d76 0x160d082310e36) (w 0x1c4a0b1c1bf04a1 0x17fc2e781a18efa 0xf241ee871704ae 0x1c6c15083230642)) (q (w 0x1424d87190462 0xc9e00286f90a5a 0x1c4a1a4c0050b7d 0xc9419083eb0812) (w 0x20140d043998e22 0x7c38f83990bb6 0x1c6c1918321064e 0x13ea0d0c0050462)))) (q (q (q (w 0x1c6438b832787ba 0x1424d834904ae 0x176c3e281a10e1e 0xfae002801e8733) (w 0x112e19283210931 0x861ee8021144d 0x303c324808909ad 0x1c5c12b85f90c1e)) (q (w 0x1c7c22587110042 0xd241cc871907d6 0x8c438d82a10936 0x1c4c0d0870f000a) (w 0x69401284c88043 0xe6438c8531004b 0x8434e849b0692 0x1600281a10e1e))) (q (q (w 0x1df41da81771251 0xc8c19087130d02 0x6860a184a48043 0x8c6002830f0dc5) (w 0xed441684090b39 0x95e19283230642 0x8c412b80410e1d 0x1c4438980050dc6)) (q (w 0x8438d42318e36 0x95e1d685468043 0x16ac0a983bf0939 0x95c4f988fb00da) (w 0x4c4189869d02de 0x1b8c1c288ad1222 0x8c41de8713000a 0x1122192c0210e1e)))))) (q (q (q (q (q (w 0x57c2d583870342 0x8438783250122 0x143718231077a 0x23ec12b869c8043) (w 0x11245e081310626 0x14371814b070e 0x213a010c0210e26 0x1a740b7856b01b2)) (q (w 0x1c3c38983230642 0x4442b540218042 0x8600286e30042 0x24600283570dc5) (w 0x1b8c2d581130ad5 0x860488021000a 0x112c048c83313d9 0x1418986e28297))) (q (q (w 0x840a5871082bf 0x1c4c0af869d02de 0x141d986e28043 0x1be2010c0210e3e) (w 0x14371852d061e 0x6a440740058042 0x99c63740218a82 0x8d418e81af05f6)) (q (w 0xb04411414b8b4e 0x2c7c630415f82ce 0xcdc0d241a182ce 0x10e42758b428463) (w 0x37c0b4826794e2 0x2f142bb4169858a 0x28d43f78c3d0fa2 0x19bc0ae80fd08fa)))) (q (q (q (w 0x135c0ad8313034a 0xc44296801f000e 0xd9a190c4a900da 0x22ec2234323885a) (w 0x1c5ef838509f6 0xc84192c06d0a5a 0xd5e0c180a28693 0x2bda1ccc06d14a6)) (q (w 0x2040e543b396ba 0x1e941ab41cb8426 0xfc1cc42af855e 0x294c0d2847d066e) (w 0x1b4191832110ea 0xd2419188a10456 0x22841154349800e 0x178404085a28457))) (q (q (w 0x72c04083ba877f 0x6a44b241cb8426 0x1ac4b581831662 0x3e41eb806d1632) (w 0x28a1ddca53034a 0x60c1fa81a906ee 0x294c1dd84470686 0xefc1eb80f9034a)) (q (w 0x1b4003822b070a 0x5a21bbc3110692 0x30b42bb81698836 0x3e41ddc4e90d36) (w 0x310c35c810b0212 0xd241bb852d003e 0x2cbc29381ca8217 0xf2c050837106de))))) (q (q (q (q (w 0x1b410383990306 0x23944fa806b14a6 0x5641578a968143 0xa4089800b085e) (w 0x22540878a530206 0x1c1a4810b006a 0x114c05041cb80da 0x40c019802906ae)) (q (w 0xd444a810f14a6 0x1c0d2806d0692 0xe62157c30b0216 0x131426080a18142) (w 0x40c0198029021e 0xd240368035112a 0xdde0858007034a 0x166c05081fd05f1))) (q (q (w 0xabc1ab853b08a6 0xcc01481130016 0x22540878a530206 0x6940368349006a) (w 0xddc08580070396 0x7c1dd8c428053 0x44c08781030052 0xa629683490216)) (q (w 0xb142bb8beb04cd 0x364616817109d2 0xc9419080ff0626 0xd6296801f1886) (w 0x9b45d18bc91899 0x111c1a1847308ee 0x68c1bf8c0b0386 0x1b2c13f8291040e)))) (q (q (q (w 0x14e4188830f05f2 0x135c0d284bd0982 0xd41008143096e 0xa4004800f0716) (w 0x2f22014c00700da 0x10040bd8035861e 0x9142a585ed0872 0x1435f87250052)) (q (w 0xd60bc80348143 0x1a7c01a80a10e59 0xed408f4035800e 0x28615d8117157e) (w 0xe2c5f1819f15b1 0x67e605822a8217 0x149425a853505f1 0x42c0c881930652))) (q (q (w 0xaec58c819f0716 0x47c6338472833f 0x9fc0d1837f0386 0x12dc25e853905f2) (w 0x6541a1838b0402 0xf5c15d819f088e 0xa400381a50142 0x342238b188143)) (q (w 0x149c1bf84950916 0xaec19b828b0652 0x65410084b68387 0x11540cf82210216) (w 0x1304197896b07ae 0xd418781c30142 0xaec00384d7034a 0xc3c085822a806b)))))))) (q (q (q (q (q (q (q (w 0x1c279828b0462 0x10cc11540a1861e 0x2840d281c3157e 0x50c0a082bb000e) (w 0x7fa01ac035061e 0x2cc2050c337007e 0x45c59183ad0306 0x64411583d70646)) (q (w 0x804014806b0142 0x1cb400381a503fa 0x1122050c00709ae 0x13405f410b870a) (w 0x245c4d882ab162a 0x2fe00285730b42 0xf742de8879078d 0xaa412f81af0032))) (q (q (w 0x45e404879d054e 0xffa0c1c46d0b85 0x14f20cfc34f077a 0x70e002807f00f2) (w 0x20ea0e5c3110d59 0x1d4a0ffc0f90842 0x1d2c1f382ed16ae 0x8ae4f6874a8443)) (q (w 0xb2c2858a5b0b6d 0x1ab40b3801f0eea 0x19d408880d9061e 0x30341b34105820a) (w 0xbe2082c105061e 0x195c11c82fb0142 0x24b401a88550342 0x1ab436580950cea)))) (q (q (q (w 0x1cb406c810901f2 0x8f41be83230e96 0x24c430681411142 0xd601481050de6) (w 0x50c1c5855705f1 0xd41eb860d0402 0x2561de8930806b 0x25430681410215)) (q (w 0x31940af40a1806a 0x42407c86ad0cea 0x28439682d501b2 0xd1c1ee80950c1a) (w 0x4143798035077a 0x2561a78250806b 0x252050c0df02bd 0x65a04ac19f0066))) (q (q (w 0x30f2088c23b051e 0xcb400c415f8282 0x50438480cd0a5a 0x7c069874a82cf) (w 0x11120cbc1410016 0xb4c2e182d506ba 0x1dd2063c0cd018e 0x15a400f85e30456)) (q (w 0x4c4063873d122e 0x1bcc09d86ad0282 0x4ec365815f032e 0x1e4c53840c782ce) (w 0x1dd416287750e96 0x14140b0801f0cea 0x42407c80c907aa 0x2af2064c3db0ad6))))) (q (q (q (q (w 0x1cf43ba86f30a16 0x7c37980c90e96 0xf7400c40c998da 0x2c1ba874b01a6) (w 0xf6c06482790452 0x12c429b82f88193 0x2c1f18347050a 0x31c1ed84350192)) (q (w 0x3260648393001e 0xb42066c7910a35 0x3220afc74b16ae 0x8b40644167987a) (w 0x65e063816704e2 0x3c0058a1506cd 0xd645c5419f81a2 0x297c5e58675023e))) (q (q (w 0x1ab413684c513ca 0x195c18882f10a76 0x1a3c3a581771482 0x1cb41c6819f0e7a) (w 0x10d4379837d032e 0x3440b3827504e2 0x2c12f80c3142a 0x2eba061c0c7001e)) (q (w 0x57c3ba8359008e 0xcc418185e30456 0x4a44278569075a 0x9b437980ef1362) (w 0x195c188830f0d5a 0x1cf4396874b1482 0x10d41be815f834a 0x59e06480c7047a)))) (q (q (q (w 0x30c1c9800b006a 0x122c22380128187 0x31045c48521043e 0x1cf411087530802) (w 0x1bcc077842d0e96 0x694188830f0d5a 0x31c06183d70e7a 0x582009c0c90726)) (q (w 0x1d2a009c0130622 0x62061c3ad0876 0x3c005808f09ae 0x23420b0c31101a2) (w 0x64024c4d70092 0x1ab436580d1079e 0xf5c39e84710622 0x30f40b0830f0de6))) (q (q (w 0x324063823d0192 0xdf4365815e82c3 0x31c1888367086a 0x344005800f142a) (w 0x1b2c0b3415f82c2 0x122c62041678622 0x31941988473034a 0x15944818b55035e)) (q (w 0x3bc0b383cf01ee 0x7bc18786f30e7a 0xc44356808105f2 0x58439680c702be) (w 0xf5c01a838c82cf 0x3c005815f02ce 0x4a01ac161018e 0x32461e80350a6e)))))) (q (q (q (q (q (w 0x604044815a8027 0x31e0848182806b 0x26c2064c1b503d9 0xfe2084c2650f0e) (w 0x140fb415b81f2 0x586002854282bf 0x1b120b3c0050a91 0x1429e4177800a)) (q (w 0x67e00281b6832f 0x2c5a0d0c00515cd 0x142ae41b7800a 0x886002886283ef) (w 0x152a05cc0050171 0x140114229800a 0x74e00281d28047 0xf42116c0050571))) (q (q (w 0x141834267800a 0x516002814484e3 0x11d206dc00501b5 0x1405b4275800a) (w 0x1fa40268150800b 0x16d42b9856303a6 0x19d421c88870bda 0x44c08181590de6)) (q (w 0x1b543ac856b01b2 0x13dc2008013077a 0x72c3a5816f029a 0xfd4198884e816f) (w 0x1ab43658115049a 0xe1c187872d0622 0x183421a80d906fa 0xef405b8c5f0ad6)))) (q (q (q (w 0x113406d40b78026 0x56620585b881b7 0x1bcc3748b5b0c89 0xa461c383aa8397) (w 0x1f72157c2f50d45 0xae6148808b0106 0x84223847f000d 0x141a165c3870892)) (q (w 0x191437986f10782 0x1d4c48186a285a3 0x165c4e8829f06a2 0xf4c525835506da) (w 0x47400d82b900da 0xa4404580410012 0xf3c165800f050e 0x4761c381a5086a))) (q (q (w 0x190c35481b50be9 0x4fa176c6990d5a 0x12843298c6510ca 0x6ac5ba88590ade) (w 0x22c403680ef1362 0x7415782ed05a2 0x1b40c2811d120a 0xae4148808b0106)) (q (w 0x3c14380410036 0xbb200ec3870596 0x27b208ec6a30982 0x148437b88310dbe) (w 0x241402483311496 0xd7408e801b0ca2 0x12dc1d0847f0832 0x10d41e7801d00be))))) (q (q (q (q (w 0xae4165800f050e 0xa4403680830116 0x4fe00483870082 0x1244d883ad1015) (w 0xf0412389aa8357 0x6ac32286f30396 0x47425e801b027e 0x7402f84b70742)) (q (w 0x3c1438435079e 0x20c04582b90596 0xe1c020829100da 0xabc3288048827f) (w 0xe8408e813f0dd2 0xa1c1e7801d096e 0xae4165801b086a 0x1b4041805f0116))) (q (q (w 0x1041c3800f0522 0x3c02e8290801f 0x7613482aa801f 0x146a024c19702ed) (w 0x244a02ec2c309da 0x65c2a2405f899e 0x22e1ee85148107 0x4a208ec16f0d35)) (q (w 0xc0c104413f876a 0xd8c240416f8cea 0xc7418f8ac90512 0x26220bbc5ad0bc6) (w 0x3e412941cb84aa 0x91e1ee80368413 0x2e22129c3430349 0x47437f42558842)))) (q (q (q (w 0x9a623883a6823b 0x15aa07cc0f905a9 0x88a148c17101fe 0xa4614882b98a5a) (w 0x1b2a08ec52d0239 0x9fc17c42918522 0x3de07b82908597 0xa460b085c50705)) (q (w 0x15aa168c1031181 0x23fc1ea42d581b2 0x4942f685050b42 0x97c3dc41258872) (w 0xbb620d82c50032 0x165c17ac48b0349 0xaac12f8352860f 0x18ea190c1b51572))) (q (q (w 0xbfc18e4323875a 0x99e13388ec864b 0xfb20f1c3ad03c5 0x1e7440485d900ba) (w 0x154c2d681d280bb 0x16b42dd41d38ac2 0xd260b389fa865b 0xd460c48187046d)) (q (w 0x178a1a9c5e513d9 0x1b92018c1250062 0x1cc2028c0ef00a2 0x26c2092c03b13da) (w 0x60c04d43558c26 0x1b921abc0d901de 0xbf21b6c7310b76 0x59c12482cd05fe))))))) (q (q (q (q (q (q (w 0xb0c4804197832e 0x10042a08c488493 0xed40bb84d4859b 0x16bc173826482ef) (w 0xbf64f8811702a2 0x12440f784c50761 0x153c0d781bd0e42 0x15dc5378c28837b)) (q (w 0x247c0d243778cde 0x9c42f683770707 0x1adc26084db0472 0xe1e296866f0e02) (w 0x1c221ccc4c10705 0x1bfc38086b7045a 0x5da1c3c3870df6 0x14b41c343a18c1e))) (q (q (w 0x298a1d3c059070f 0x119c114837d0ba2 0x5345ef83ab848a 0xeee1da86b70e02) (w 0xf7437f83a70e12 0x178c4f643bf870e 0x245a1e0c1530ad2 0x16bc2b6826505ce)) (q (w 0xeaa1e5c2c3022e 0x1d8436e8775076a 0x53452d43ab8102 0x107404d80810782) (w 0xf741d587a308da 0xeae1d383bf070e 0xc962d683250741 0xeac1d387a30e95)))) (q (q (q (w 0x6f415b43a7877e 0x89c58e85ad0f56 0xf7437d80590e5a 0xbf20dec387074e) (w 0xf241ab809b0812 0x1cb40de86e51792 0x1bec398872300b2 0x6f61c383dd074e)) (q (w 0x6f215bc3ad1679 0x3bc02e42fd8082 0x10244f685e509d2 0x15dc1c280210136) (w 0xc9c0de82fd1886 0x45c2d74021837a 0xcfc1e283a2837b 0xd5e0a686ca85fb))) (q (q (w 0x27b437f40218042 0x4943ba43878e1a 0x84003412593da 0xef44ad81a4874f) (w 0xefe0108bd68757 0x5542b485e3070d 0x61404f84e08783 0x121c47283690256)) (q (w 0x2c040d280d708d2 0xacc15a82ad0782 0x20400c826f04f2 0xe9c0a683ab0136) (w 0x4a204fc0210df6 0x1bec0a683bd17be 0x20412282288257 0x4ac04d89cd0bda))))) (q (q (q (q (w 0x1bfc04f8709076a 0xe9c38086b70df6 0x1b440a2409f877e 0x2a42978c93026e) (w 0x2f54010808108f6 0x84625809f0042 0x27e010814d008a 0xd0c28f835f1125)) (q (w 0x9640d2412b834a 0x3ae075815484b3 0x26a137c0ef0795 0x53418a42798ad6) (w 0x1c8436a409f813e 0x10404f42ad830e 0xad644881a48567 0x3c2b58a15005a))) (q (q (w 0xf0c1868892805b 0x297c03681a5067e 0x6412f802d0136 0xacc01086e101fa) (w 0x26a18ac3a7013e 0x2f6c00c826f005a 0x27c1df8021062a 0x224a18ac3a70566)) (q (w 0x27b21a1c33f0786 0xc607784090062 0x6bc21c85990551 0x23dc06c81071466) (w 0x15c1de84010586 0x845ed41078a82 0x188c5e143ab8566 0xc7c4e68817099a)))) (q (q (q (w 0x97c2d785e5126a 0x9bc3848019022e 0x26c1d580ef0586 0xacc04f8021020e) (w 0x312c18a83a7077e 0x53401080450042 0x27e223821a808b 0xeea083c007008a)) (q (w 0x41c38486fb088e 0x11422384fb008a 0x41e00385770a5a 0xd9426a821703ad) (w 0x11e416382c9062e 0xf242dd844483af 0x44c031421780ae 0x58403e82de8227))) (q (q (w 0x25ac2bd86fb0e12 0xf24222849f0216 0x19fc09a81330226 0x69406c837d0dfe) (w 0x4c41de856b0892 0x2444b9410b8d6e 0x18d424f838d079e 0x1adc098867f0342)) (q (w 0x102402086fb0e0a 0x5c004810b0136 0x41c38686ff00c6 0x53c4244091808a) (w 0x1bfa0a7c409076a 0x1b8404d870d0062 0x1c34085809101fa 0x15aa018c107008a)))))) (q (q (q (q (q (w 0x136c34640918226 0x18c0a488390472 0x1a1c17381370a5e 0x1dd2085c1370d26) (w 0x58602087310f46 0x29643478335029d 0x24404d814d10be 0x4dc0b08687026e)) (q (w 0x41c022810b0082 0x3bc13c40918062 0xa7433e88a501b2 0x58656289cc8217) (w 0xbac17380910215 0xc60838031026e 0x2462d681d70639 0x65a085c36b0429))) (q (q (w 0x42c3f7406f80de 0x231c2db410b8982 0x13044b58214826f 0x6864b581a4832f) (w 0x64e1a382b50325 0x1c341b381130dfd 0x8e46284113877a 0x8562608a99096e)) (q (w 0x128c3f288ef08bd 0xeb410a8707094e 0xdf42fd8805191a 0x54c2e6856d0ade) (w 0x44c04d83350102 0x85638280410df6 0x128c0c685ef0af9 0x17342b685fb072a)))) (q (q (q (w 0xcd410a8bdf02a6 0x1c1437d81130136 0x44e020814d0e1a 0x68210ac1a117ad) (w 0x52421c41a1877a 0x8540d08c4b00c6 0xef40a985690bc6 0x65c12b8206842b)) (q (w 0xef410a808117aa 0xc7210ac14d0082 0x312a10dc73505ca 0x8e426d8bd713da) (w 0x15a42d685e30436 0x18a10dc09b02a6 0x81c11388390292 0x1cc45ea84db0472))) (q (q (w 0x10410a821b0102 0x41c0188113029a 0x8c40694215808a 0x1e8c47482070426) (w 0x416020814d020a 0x8aa10dc8e90ee9 0x41404d821b0f46 0x86e0a985690bc6)) (q (w 0x10410d88e90e59 0x15a443280908437 0x169417740918ade 0x9ac17f81f1163a) (w 0x39c0fb85950332 0xb1c164809102a2 0x81c06981490c72 0x1ca439286bf048a))))) (q (q (q (q (w 0x86c04087310e5a 0x10415081050136 0x854089852f029a 0x2460838031008a) (w 0x15c4082c1450d25 0x68404d80ef026e 0x1d84083803102a6 0x1bdc5eb870d0dba)) (q (w 0x1ba2089c0810122 0x16ec02886ef02da 0x26c2b685d9072e 0x41c2b485ad042e) (w 0x3bc0b64145808a 0x5145fb8bdb1896 0x17642d682170136 0x41c022856d0ad2))) (q (q (w 0x5361e68196828b 0x11145ed83c900d1 0x514040815280d3 0x44e04880310226) (w 0x42e328810b11a1 0xdb20a2cbd70e62 0x97c124410b8216 0x26c085801917b6)) (q (w 0x1140838145042e 0x14432889f28217 0x1a406c856b0136 0x15a40a8815300da) (w 0x114089810b0b5a 0x1a60488031020e 0x42e3ba813f0e9d 0x544089c0d906cd)))) (q (q (q (w 0xec2f68573028b 0x6861de87750e9e 0x4dc37f803b0e11 0xb0c2f1856b01b2) (w 0x15a40a241f180ae 0x5161de81a103e2 0xe5c03481250e9d 0xc40a885690bc6)) (q (w 0x5b456487668343 0x15c409b41f18812 0x6840f886ff0dd2 0x15b42b485d90bc6) (w 0x51404d805102a2 0x2440188045072e 0x4120a2c069020e 0x245c3a786dd0ec2))) (q (q (w 0x1bdc39880250136 0x44c09b41058e1a 0x15c01282c30df6 0x14409b41a1877a) (w 0x41c37286fb1792 0xc7c147824a80a3 0x1c2431a8ae304ca 0x1c0435b86e101fa)) (q (w 0x15a42d6856d0f3a 0x8564f686e883e3 0x85e0a885690bc6 0x7c410b82c3026d) (w 0x127c083804502a2 0x27cc2388644826f 0x15cc0a9806d00de 0x1ba44f685ed0b6a))))))))) (q (q (q (q (q (q (q (q (w 0x39c37086eb0d66 0x14409b80ed01de 0x51408281a10136 0x1a408380910062) (w 0xb0c480809a80a3 0x645ed83c904be 0x244028844517ae 0xc608380450062)) (q (w 0xe7c1c780550521 0x532022c0ed14aa 0x251c02f4051877a 0x9426081a50ca2) (w 0x4c43a9405f870a 0x318c48c406982a2 0xc2037c3a30662 0x143db403186ae))) (q (q (w 0x16204860f0c22 0x2bea048c4530fdd 0x8940e581e91306 0x8a2082c453090a) (w 0xc7a083c55506a2 0x3aa09bc2bf049e 0xd64334407d80fa 0x51600f803081d7)) (q (w 0x227c569821909b5 0x10941948ca6829b 0xdf458841a1877a 0x10941948ca483d3) (w 0x6b408241f1877a 0x27f2048c4850122 0x94c1fe4105898e 0x85e0df8490835b)))) (q (q (q (w 0x27b420487b100d1 0x2a7c1234069870a 0x9340d64219890e 0x8661ee82188437) (w 0x178c2fc847100dd 0x1be007838513da 0x2e20d5c3cf0355 0x1ec15582a90506)) (q (w 0x554026c04d036a 0x5462b985a102a2 0x694260894711a1 0xf5c0ad42278ca2) (w 0x15ac07f8bf082b7 0x92619a8266848f 0x19d2125c27d078d 0x238a127c0c908f2))) (q (q (w 0x3dc4bc4257832a 0x18ac3ff843684cf 0x6a135c4790a3a 0x111c27d426f93da) (w 0x1c2405386fa84f3 0x9e429682c30dfe 0x6a04fc09f1886 0x16ba037c02500de)) (q (w 0xa8407e87d10b1e 0x29e0da870d08f2 0xcc443289370751 0x2f0c43d87bb0c52) (w 0x3dc133817f0dfa 0x11e40da8245014e 0x1c14384870d01fa 0x27c01882a10dfe))))) (q (q (q (q (w 0x94137417f872e 0xa843e885b30ffe 0x23426b42798586 0x9e4009800f0c1a) (w 0x1812046c853013e 0x1e3c12287fd056e 0xa84046874b1486 0x180c3dd408d8586)) (q (w 0x5cc23c81b50112 0x102463682c302fa 0x16d418c408984ce 0x1a1c23083010c02) (w 0x1e3c12284fb087e 0x2243a3874b1486 0x214c15082c3011a 0x30ec420408982fe))) (q (q (w 0x1a4c23283010662 0x1cec27d8601087e 0x2c140e88775048a 0xa840bf80890ed6) (w 0x1f34174894a8113 0x1eac12281b5014e 0x1ca2046c7d10b5a 0x16cc3ff808d0076)) (q (w 0x5ce044809f0fa2 0x1c2446e810f06cd 0x5ba087c0130c1a 0x5be3b3824f1042) (w 0x5bc01e81810145 0x1eec1d683b9010a 0x43c00d83350492 0x1c24161860d0292)))) (q (q (q (w 0x31943b380130daa 0x6a01ec72d0542 0xe2c22487d5157a 0x5cc384803d027a) (w 0x22404f82c310a6 0x2343a5403d8542 0x27c161803d0e8e 0x21617187e2807b)) (q (w 0x16d42d086fb188e 0x2f0c3dd862d066a 0x10241618479036a 0xf4133817d18da) (w 0x103402440a38112 0x3c403c8391080a 0x118c56687bb01d2 0x1e3c122833504ba))) (q (q (w 0x1d1c3a58a430e46 0xb0c05186c70e86 0x224150803d04ce 0x1c3439d8010807b) (w 0x1dd4122876b0e62 0x22401e874f03a2 0xf604f805f0023 0x12620483231399)) (q (w 0x1441de8453032d 0x226008809f00a3 0x1243a38ab90e45 0x1ffc01e80890036) (w 0xb0c2d685b30bf2 0x10fc26082a10b76 0x2ae2044c011029a 0x8e400d873b0c02)))))) (q (q (q (q (q (w 0x17c39884db00a2 0xa84044870d0ed6 0x440a6843f013e 0xc64149851a8113) (w 0x18042fc85b50c46 0x99c11c8bcd1572 0x10240be84db0586 0x27e0a6843f04ce)) (q (w 0x16d42d080850631 0x2ae426d86010472 0x1bfc3a38a430e46 0xa84161803d013e) (w 0x99c008814d087e 0x4604481d10112 0x17e41548967111d 0x139a01ec1b5102e))) (q (q (w 0x21623c87d10b6a 0x135c456806d0355 0x27e48b81310113 0x42051c40301b5) (w 0x20040244011803e 0x16ea074c01b01b7 0x301400d40db81b6 0xb344f68385087a)) (q (w 0x1c3437f8bc50df6 0x1c243e885b30ffe 0x14b400882a101fa 0xdda078c52d0446) (w 0x17542d987ff0732 0x3a438680110b76 0x3f437f84c10b76 0x3c429682a10e1a)))) (q (q (q (w 0xfcc50940e98572 0x3fc0458beb0cca 0xa840c180c701b2 0x3a41ee8021124e) (w 0x66a078c70d0022 0xf1c52387b501a2 0x14141d680370ace 0x146c21e86fb08ee)) (q (w 0x1e743ff81c11786 0x16bc2d9801b1892 0x1c2437f87d101e2 0xa84010892701fa) (w 0x4407483dd029a 0x60c06381e481a3 0x161a063c3dd012a 0x9144a582e305d2))) (q (q (w 0x43e08c859e81e3 0x97c1718a4d078d 0x1d2c620810f0fc6 0x6944b081af01e2) (w 0x31c00d83dd029a 0x440748021124e 0x34616180d10542 0x1dd4386834b01e1)) (q (w 0x4407483dd029a 0xb640e1823481e3 0x1eac40b81af05ae 0x2f240d2832512c2) (w 0x1d3c12280f1064e 0x1c3436e87610eea 0x31c00d845b01a2 0xf740a68021124e))))) (q (q (q (q (w 0x31e150801101d2 0x34638481c10df5 0x6ec2de81dd006d 0x76c248403787ba) (w 0x3c609681d910da 0x22c50f81f50b3d 0x36407a80fb0552 0x8449381af01e2)) (q (w 0x53401b80c702ba 0xa8400880e907ba 0x3d42a8824a8117 0x2b4405a81a3025a) (w 0x57401089270116 0xf740a68037018e 0x5c4150801101d2 0x44063846d0586))) (q (q (w 0x4606381d101d2 0x149a010c3591711 0x22e1ac803785ea 0x1a6a008c01f0021) (w 0x2c14340b5828a 0x31e25e83608017 0x672074c1af17dd 0x120a078c76d048a)) (q (w 0x179412340f58022 0x3645088117001e 0x2f5c00c80f50ad6 0xd207dc01f0022) (w 0x30c43238a4700e6 0x38c06888cd075a 0x6c62480d9139a 0x16cc07d81170ffe)))) (q (q (q (w 0x1a6c3e887050b5e 0xc438680fd014e 0x1bfc38480110542 0x2f1458e407381ea) (w 0x140425e8ba2814f 0x1ca053c0a705f6 0x232039c223003e 0x14bc5fb82c30a46)) (q (w 0x1cc0088bd717ea 0x4ec483408d81ea 0x30c41d68121006a 0x36407189cd119a) (w 0x2f5408b87ff001e 0x3c40e085af0b66 0x148c07d801b004e 0x2fd42978bd90586))) (q (q (w 0xc40468bd71896 0x3d403980110542 0x1ab4053869e804f 0x7c01340358d46) (w 0x440188bd8804f 0x6c08787e280e7 0x11145fb83c9036a 0x97c2418c4b0542)) (q (w 0x692046c0110032 0x44090887b01ba 0x13641f040d1872e 0x9c016801b01a2) (w 0x23400c8c4b0062 0xb615080110906 0x36407f82ed1861 0x4424180730ad6))))))) (q (q (q (q (q (q (w 0x9e12c802680e7 0xc7c2d987ff070d 0xf82013c0270472 0x1bec013812102ea) (w 0x6c05482c3005a 0x312c04680730542 0x6c55e83010022 0xa8462580a900e6)) (q (w 0x9e0088bd70022 0x4601380110181 0x9e0f9823b0f99 0x692016c5850341) (w 0x165c58a81af06d2 0x6c242850d0576 0x42016c2a1005a 0x1ce5ed8011803e))) (q (q (w 0x1a62046c01109d1 0x304432240a9828a 0x1824374806f1062 0x4402b86f708f2) (w 0x4437986ef011a 0x1be02080730082 0x445ed84e900bd 0xc9a037c04100de)) (q (w 0x1cc020806f011a 0x23a020c01f0082 0xe140d2895505fa 0x44054406f801e) (w 0x2a629680b480e7 0x2d611a80e90739 0x34c23c81491391 0x10434f83b50d62)))) (q (q (q (w 0x91401a86a90d5a 0x51435686a3124e 0x1ce02080a900e6 0x1ce039814517b1) (w 0x30604680a98626 0x304189801100ad 0x29c41840d180e6 0x1b9456286ef0492)) (q (w 0x10400886e10d66 0xc4c068809b0182 0xb94390409b80e6 0x16d42de8b1d035e) (w 0x17b423b8bdb0f56 0x1bdc56480e10fbe 0x1b843728ac51062 0x26c02080c10022))) (q (q (w 0x7c054824501a2 0x26c18986f28137 0x1ba2039c0730022 0x1ce00880730152) (w 0x26e2bf892717b1 0x91426a811d0009 0x1cc13386a317fe 0x11e4020869f0d2a)) (q (w 0x1601886b10d52 0x2f64039811d124d 0x182418980050062 0x71a002c01100e6) (w 0x4403986090062 0x24e43514005800a 0x7c00240419626 0x18c0a486da800b))))) (q (q (q (q (w 0x2f6426d82390d46 0x1a6435880050afe 0x1a6c33d83010022 0xc6018809b0062) (w 0x1e5c2cb81a90449 0x7c0184063890a 0xc4189808c8063 0x136c11c86da80e7)) (q (w 0x1402b883117b6 0x1b8433e83010dd2 0xc418980730022 0x461708005803e) (w 0x1200fc2730009 0x7f400240318612 0x236100800480e7 0x1204dc3e30009))) (q (q (w 0x50400240a98286 0x34617c80048183 0x12069c01103f1 0xc4400240dd861e) (w 0x3a617b800481c7 0x12078c2f10009 0x9dc00240f585e6 0x3f613d800481f7)) (q (w 0x15ea07fc30b0009 0x4431a410f8022 0x47625f80048233 0x12090c4dd0009) (w 0x2aa4002412d89be 0x4f649880048277 0x12027c011009d 0x14fc00241418a22)))) (q (q (q (w 0x51600885a88287 0x1205cc0110171 0x2ec0024149831e 0x53658c80048177) (w 0xf920aec4c30009 0xb6c002416f8022 0x2f605e800482e3 0x120b9c2850009)) (q (w 0x4405241758726 0x5f64508004814b 0x1205fc011017d 0x2dc002417f851a) (w 0x161658004816f 0x542026c0110099 0x102413540118022 0x1aa43588bff01e6))) (q (q (w 0x3ec00c41518d5a 0x114439840fb800e 0x20c420486b10ed6 0x2f22067c01b019e) (w 0x168458a80bf00fa 0x10bc08640bf81de 0x5960b286f28303 0x1dd203ec07d0105)) (q (w 0x1ba2041c6f304ca 0x207418d418f89fe 0x66e06c88e6832f 0x164a0cec2c306a9) (w 0x1d4c10141ab87b6 0x5f400d8415053e 0xa1c19b81908377 0x1764067818e8387)))))) (q (q (q (q (q (w 0x84a0e3c01b1012 0xac14581471746 0x7bc0be81910386 0x27dc3e84147811a) (w 0x1b404c82bb048a 0x33a04cc4d706ba 0x8cc3c785890bb2 0x33a0bec24510d2)) (q (w 0x5f410381251066 0x31406581bb0132 0xf3c0a3801b050e 0x12f425784350d96) (w 0x3d40f78509034a 0x1d2c0b486748133 0x14240d284af0386 0x1ab437980130eea))) (q (q (w 0x1c04680f50132 0x23c4e9800a8133 0x119a005c4d70202 0x12bc00583b914a6) (w 0x26445884470a12 0x812005c0f5011a 0x1ab46328657023e 0x2e00380990016)) (q (w 0x1c8411987cd0765 0xd6c085408f848a 0x2f2416180d10102 0x16b458e87d105f6) (w 0x111c514808f0f56 0x220430c81d68133 0x1b9456382711636 0x1acc37586ef0dee)))) (q (q (q (w 0x111c514849f0132 0x6d40b54099848a 0x1aa434c86b1080e 0x26600582450132) (w 0x1eac17d85ad0105 0x4c1368237000a 0x2c514809918ca 0x2f143a34083888e)) (q (w 0x1f443fe8af7036a 0xd6c1b340998586 0x3bc17d801b01a2 0x2c9c062c84101b2) (w 0x28a404c8b050e62 0x1c8a065c245088e 0x20400d8bc91766 0x28a40658029045e))) (q (q (w 0x91404184470016 0x135456286e88197 0x8a423c86190203 0x1bac37786f7158e) (w 0x111c0058a290196 0x20e12280830312 0x1ac420381b50109 0x20e04186a90d32)) (q (w 0x6c25d823117c5 0x140ce867502fe 0x1dd4396826d0142 0x1ab43798c650026) (w 0x2c2238a290106 0x6da005c6cb000e 0x13a041c005015a 0xde2027c20f145e))))) (q (q (q (q (w 0x19a2042c01b0882 0x20426b817b0846 0xde400d89b100da 0x16b43e881a50576) (w 0xe6c2c687ab0aa6 0x2b612281b50f9a 0x7ec0d2821f0ce1 0x1c11e84d700da)) (q (w 0x4cc09a807c8197 0x22043f282bd060a 0x20458d868b0aa6 0x32c04787290b1a) (w 0x72405686cd0ea2 0x2c0f7807307b2 0x216203ec245000e 0x3ac0bd40ad818a))) (q (q (w 0x9141cd80ad0102 0x2c6c1518b74815b 0x17c2062c081048a 0x7fc0d2833711fa) (w 0x32e00384470036 0x1fe410781771485 0x32c4d880ef0ad2 0x41c3388619018a)) (q (w 0x6d4040875103f6 0x28a4056818715ee 0x2c289844700fa 0x235203ec245000e) (w 0x1c1c284b30a66 0x6c0768166815b 0x2cc18283790332 0x19f415d8289026a)))) (q (q (q (w 0x2c6c44087e516ea 0x72405686e5158e 0x111c0f7807313fa 0x1acc12280070016) (w 0x2b603e86070dd6 0x1254062c14d13f9 0x2c6c15d81a50a4e 0xe72065ca290dca)) (q (w 0xff42e3833114ba 0x16b406c80530046 0x9143e888550f36 0x1acc00d83790576) (w 0x14c62986e880a7 0x9c42e880cb018a 0x2b451486e5158e 0x1acc37586ef0c0e))) (q (q (w 0x14ac005844700fa 0x10203ec245000e 0x22b421a869f06fa 0x197c1bc821f0036) (w 0x1f444a081a50576 0x16343d585cf0b5a 0x7bc03987cd14d6 0x1aa412280070016)) (q (w 0x1492020c07d0d32 0x197c1ac84b50a66 0x1a643fe82bb0582 0x1ffc01d86a2815b) (w 0xee12287cd0b1a 0x16b427785f9111d 0x3160da87d11296 0x2961088a2f0149)))))))) (q (q (q (q (q (q (w 0x186417d85550105 0x2ffc05282990536 0x31415e82bf0d46 0x1fc00d8aef0076) (w 0x1a7c056802900f2 0x1a640da80411452 0x1f434a86a50d52 0x111c003852b048a)) (q (w 0xa54143403b8016 0x8f41c28b51002a 0x19d407780848083 0x1cb413680a10aca) (w 0x1cc0c88bcb0082 0x1ab400581ef011a 0xec0098c650de6 0x14d41ac88d48083))) (q (q (w 0x5fc05084b50cea 0x10451480d10e5a 0x2c223801304fe 0xec63286f30d5a) (w 0xaf4152400b800e 0x1b2c005403b84c6 0x130407a85088017 0x1c2238041913e)) (q (w 0xeb411c880680fb 0xf64638837d17f2 0x5e43fb81a503de 0x1c0ae889f0982) (w 0x1fc040817880ff 0x1f6223800700fa 0x57403e87970081 0x2e223800b000e)))) (q (q (q (w 0x299433884770561 0x12f451f85288083 0x75c37b813b0a1e 0x1f615d86eb0d66) (w 0x6a00ec0e50039 0x2041fa8b750672 0x6942168729128e 0xcbc3fb822703de)) (q (w 0x1fe354889f0982 0x41c0fd86190081 0x1d9c3a8813b097a 0x7bc51480988083) (w 0x1f442d687ab0466 0x1d9c020876b0586 0x20426b87288083 0x1fc020408380da))) (q (q (w 0x1d9a020c6a90106 0x10411c84db048a 0xdb4589801a8083 0x1eac2e785ad12d6) (w 0xdf421687cd0b1a 0x89c0f7813b034a 0x1c44f84c10fee 0x1f343d5832c80ff)) (q (w 0x1fc484889f03de 0x119a03fc007034e 0x20e1c2833d121a 0x20c5e4822d0ae1) (w 0xdfc3b086dd0eea 0x69418f82bb0586 0x1eac07785ad0036 0x1c0da823510b2))))) (q (q (q (q (w 0x2f241ac817a8107 0xe6c33487231766 0x20426b801b0e5a 0x111c041806d0052) (w 0x4e2041c1b5000e 0x197c09d82b1097a 0x183c3fe894101e6 0x6d411a87ab0b5a)) (q (w 0x2e8c35140858d5a 0x314079813b097a 0x135c00d869f15de 0x1ab4042806d0052) (w 0x1c020807f0106 0x1a03fc4470016 0xfa400d408389b6 0x216044847111a2))) (q (q (w 0x1cb405080210ce9 0x2160da874b010a 0x28a423f802b0321 0xe404e837a8057) (w 0x764025860d068a 0x364110841f008e 0x1cb405088230cea 0x67400d81a50056)) (q (w 0x21424b8775023e 0x1b543ac80130a8a 0xa04122823f0476 0x1040da81a3038a) (w 0x135c25c402b9162 0x20c015806d0102 0x8e4223800b000e 0x136c425402b80fe)))) (q (q (q (w 0x1c03f82390056 0x1e7441885168057 0x1fbc2c484771536 0x10b456382330dee) (w 0x4ec11c85050236 0x2adc3fb822703de 0xc444f84c109b6 0x4d4182819e8083)) (q (w 0x22045ba867d0166 0x1bac51481ef0fca 0x12f448a86e8808f 0x11e4080407f8276) (w 0x1bcc372807f0dee 0x210403e87fc80ff 0x41c30c807f008e 0x11e37986eb0502))) (q (q (w 0x1f603684d7158d 0x181c2958047000d 0x104379807d048a 0xac37786990c0e) (w 0x1b2c0058447000e 0xae19083f08017 0x1f94458808704d1 0x7bc1c287f70262)) (q (w 0x2a40608a290322 0x10403684d68083 0x31c25a4041888e 0x7bc04c82bd060a) (w 0x23c3e88b1d048a 0x162c43287670d16 0x1fe2b485ad0ade 0x13c41f882450605)))))) (q (q (q (w 0x1fc0da8157046a 0x111c3ed80410316 0x162c2b685d901de 0x4c400d89170ade) (w 0x740db40838016 0x2c7412281370076 0x9b457b87250d7e 0x16b4041808100f6)) (q (w 0x15bc2b488090b16 0x4c400d89170ada 0x111c00587db0082 0xfd41988b10803b) (w 0xfea01dc32902f6 0x2e7433a80d9049a 0xcc4122811f0142 0x10cc01d84b91622))) (q (w 0x8dc0f784bb06fa 0xd4403f81b5046a 0x54c2b7858b100a 0x104098801d0052) (w 0x76223800b0fb6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,56826228947471803238989939),(3,1917043),(5,1035927980457803891),(6,98967590600839),(7,1695883),(8,130870426294833414276374550),(9,16107331696),(10,14161666199),(12,1917106),(13,14362787926),(14,581901338414083045177145163807),(15,12148170866),(16,16711590041),(17,124836680667673517824933919),(18,129207046365298),(19,1360145918250639405),(20,14429347855),(21,7261949482789720653150695157325846),(22,93700938584176979836592159),(24,1548469),(26,75264487635994439017824286),(27,136904701575352),(30,124829523920974710569369655),(34,3724368744993763753526966644780789643459313678),(35,21925145205175523665535680836260146491802792484878),(36,871582634144947686614732570656),(38,767557282543071781576851505167),(39,50180507023905007173686413099050254370),(40,74962293205222907535016050),(41,249951219024642243499499608916457786241993138986278926),(43,118209714733110),(44,132506923622514),(46,127243907144467899847467030),(47,1085496718249287794),(49,9187564043221750136862),(50,136899600736370),(51,963883580156223566),(52,581894384839842749094849404950),(55,1058472919917904006),(57,15772000427),(58,16174653495),(62,1058445978593837071),(68,581894386057327857961223323679),(69,136904701313177),(70,15771984011),(72,1121528813869736051),(73,963870386419859607),(74,1058472920454586482),(75,1121528264315601077),(77,98415552807026),(79,708172734500528820218369409055),(81,33853797202363193859080249),(82,269902968788015713165857013770),(83,9186992021193794117664),(84,1269899),(85,62870636585526976587071624),(87,708186330525489717430808944659),(88,8892375605649107108009),(90,827035228702344553836226936846),(91,131955824672880),(92,4206091864025759563782),(93,15235260584),(94,124259243548786),(95,589416584438462397473152014944244250968095),(96,1269907),(97,1585399024256417824),(98,34760786741990495416148000),(99,61149295034321960945753504327458455586),(100,11437526317885521584153),(102,1400686012351053880),(103,6937198172229487595752624539574354),(104,103366039781530),(105,1342130966025822218),(106,1121515066619011186),(109,4888645093207451722983338041335840),(110,183),(112,4169432588351825379360),(113,159),(116,1466523),(120,1548467),(121,1116992773749678110),(123,1761313),(124,8486470661086244921458),(125,1917111),(126,12013690994),(127,1548461),(130,8892398096707329785910),(131,15975330754185635553294),(132,36573216047057574356574222),(134,136904365981810),(135,26576044138),(136,289711822990003856170797113378),(137,14430126103),(139,127247965455200005283831830),(140,27381350506),(141,114911180210230),(142,13557194866),(143,1117024661197946937),(144,136904365744242),(145,299615645461887276137289482254),(148,63472184558449734371762190),(149,8892371093252044406898),(150,8338748052324194598966),(151,289712427268365146958739079202),(155,1441214006856851488),(157,16712040629),(158,15772303499),(159,63472774930821286742712334),(160,136903292002418),(161,15168086130),(162,30225396227354094496661532),(164,128656686112915),(165,792372907934417902686311809038),(166,15772434605),(167,2454451365810391832186183173267483),(168,5030631862445306753812415889727518),(172,3800466176182080233497),(173,118761685459091),(175,32342455257716895141478406),(176,7140002453970639841746503871152160),(177,8671010155020405497970),(178,7626800101776549271042559341690934),(182,103367622153040725921095702),(183,103669853657478479409840153),(184,1917109),(185,16375767154),(186,1917075),(187,560846487607681651636061299322229667151904),(189,136903694860366),(191,131954080284784),(192,136904365531250),(193,1058472920454709362),(197,30238918754318),(198,194621209395299),(199,93700901424902235555774495),(201,596755410992926355404505563250),(202,124804368777350),(203,26296350438138847948963871),(205,45639015973513976258748430),(207,31133529438102815655477258),(208,1121528812796493938),(210,200),(212,1777873),(213,103915795406962),(214,127008090284182),(216,10588822941716185341966),(220,10847144912192706764806),(222,97024819964834275916177430),(224,4169401058206027284512),(227,69955653885280006629330594947454615583),(229,1085494517749325969),(231,98968060395688),(233,583992998906572181208902639073678942453770),(234,6715299442753416716302),(235,7464226349789387355821755966365730),(241,124528251295934271858147353),(244,1504313881274138655),(245,8523413693780991590568),(246,11437526309087280939033),(248,1121522765482541170),(251,1823976542863245327),(253,247724369865023502),(257,74962256289190369471234135),(258,30788875968529),(259,113260301647887),(260,968358042658750560),(261,136903694557298),(265,614090803521155593099473960992),(266,12987327549549998161952),(267,1040430481513177223),(268,8892389116447519326322),(269,127008022667414),(270,1916979),(275,16175161551),(276,130869909538289826031460366),(277,12987588758330063642656),(288,124528251687765581783891993),(294,14564384921),(296,1058472919313989746),(297,15503909063),(298,136903627546777),(299,9150666051473898553478),(300,132506654736529),(301,1121525514999611506),(304,1121525515335155826),(310,1080977170870697999),(311,12987471698275460718624),(314,15975330746489054158865),(325,136351656902713),(331,1121515066552057970),(332,202317723697232),(335,963870386419859479),(342,166042362265635),(343,594280738806936863871806922784),(359,544997683828621337),(360,968389382498361479),(361,124259243802738),(362,14429339671),(374,70726624996401047004192790),(378,16712016103),(385,8855473096552094556231),(387,136904701575282),(390,119310904770702),(404,16711885015),(405,936857584748593167),(407,16175161561),(409,3579060206902842753046),(411,118210990121095),(413,1945621565987807264),(417,8892371093803075444918),(420,30225064172444469807890438),(425,1891578370459361312),(426,26296202859673312393682958),(428,16711884953),(430,15772360911),(431,8892371094353368023154),(432,61146921975065661993044060364001869858),(435,14430126230),(441,968389930576674995),(442,136903291977842),(449,132506990731409),(452,1085496712611577990),(454,1053957775351300234),(464,68457675951880885720917213507196567584),(472,1062978720179241074),(478,14430134386),(489,15503843527),(490,134154512908402),(494,129208120270962),(507,1085466478256726161),(520,1085481323139833991),(521,124808731189362),(522,136353804386393),(523,106391301806169801298804766),(526,127008090284146),(530,16712114290),(533,1117010919181975702),(545,134704335839346),(546,15705358563),(547,15436898419),(548,118211057238130),(551,136903560462450),(553,16174948497),(555,136901546942578),(556,98967926169768),(558,1058473471284658290),(565,33853797224871843798065186),(568,14027448465),(575,129207784562827),(582,508963937866678304),(584,98967590600871),(604,131955220398129),(621,16175161520),(626,71032915262005098922950770),(634,136904365719666),(635,118761685311602),(636,134155586953330),(638,114363102060679),(640,136905036890226),(641,124256962101362),(672,127008090284239),(674,14315123789751604543522),(678,136903694680178),(681,3514655),(683,129206173802666),(684,132506654990505),(687,3449113),(690,1549697656571709014030),(692,3383583),(693,14429634674),(696,136351656443961),(697,3547423),(698,127243907144476693860114454),(704,3186983),(705,3186987),(706,136904701567183),(709,3481903),(712,9187559539073642471538),(715,136904768684146),(721,927821796849270862),(723,16175161393),(733,11807001703885046210592),(734,1058473471284396146),(737,118761685434482),(740,8634044613675988369522),(742,23879015370781403396653070),(743,3514703),(745,819717260024864822),(746,1085496718316462287),(747,3383639),(748,3449175),(750,3514711),(752,711649014735487006),(757,3252579),(765,3449191),(771,119309226369078),(774,1080944184179867760),(782,222109201236019),(784,136905372664015),(791,1445717610041311280),(796,4464621029226359226400),(797,72846488431799447536992288),(798,1040445877024571527),(799,1121528813870317737),(808,16174948559),(858,819735405792378934),(864,1466517),(868,80273610948704),(869,1294369),(875,118211594018951),(912,166033839439910),(928,4169135315038465343502),(937,61056435924611024069853206),(967,1117019159009239136),(971,1121528809910419486),(972,2941215),(973,2066251526631850197006),(974,3449209),(976,4464634545523873218592),(981,3383599),(982,1585320401054597151),(985,4169401053255070638102),(989,36573843430029008950460454),(993,4464634531776756580384),(998,1360143716006101034),(999,3023151),(1000,175929444204576),(1005,132506923581595),(1009,1396182408629731366),(1010,1771076599854733148174),(1015,132506923630800),(1020,2213825479221526577166),(1022,508937546768842766),(1023,3514721),(1026,3481935),(1028,3449143),(1035,3383607),(1036,36574286156372784414244886),(1039,247724370334834713),(1041,23878351220444054044270614),(1042,2810143),(1044,2547999),(1045,1292563332980850710),(1048,1117010367546597430),(1051,1364652816010436640),(1058,3383631),(1066,2066251526631850164238),(1068,1771058585456223633422),(1074,3481969),(1075,175925618802705),(1079,126456253825191),(1087,1117021357562339383),(1091,136349642858551),(1095,1612345298024710199),(1098,129206509420686),(1100,4464359791308229099552),(1105,4169211886127802425366),(1112,16107307057),(1114,8486470663288824971398),(1126,12987016787981636993041),(1132,2066283061725987340310),(1138,127007620407462),(1139,16926990841650492131688462),(1141,65289410679054060817121415),(1145,29319698112917294823981070),(1148,7674777888648898789520),(1156,1085462078800461854),(1159,114363102478471),(1163,10551929453568162258970),(1167,1085497268072161425),(1171,1058472916629209118),(1175,914284055972012049),(1178,11437373169657520209951),(1183,1504311682318065678),(1184,1441214006856777753),(1189,4169216392477416931360),(1195,176478126538784),(1200,127008761258150),(1204,1040450275608043655),(1220,1085494517749383337),(1221,1121528814138753193),(1231,13097638680886774136866),(1232,6715326495144419672203),(1234,1044962122311327951),(1240,10551929453568162258958),(1244,1058472919917772935),(1254,12987052816778589241376),(1259,1121523315305160857),(1260,508960089508872224),(1262,936862535436583047),(1266,247725469376651278),(1270,1585333595798167584),(1274,10604445729),(1278,819754099772031030),(1279,62871559003796005113151628),(1281,7637771781922016583734),(1290,98416425255046),(1295,1040455772025569414),(1297,1040455773166624934),(1300,129207784562858),(1302,129206173147179),(1313,126456051793959),(1316,1040450824827379878),(1320,86871082917903),(1321,113260302041103),(1323,12617969311018801094687),(1327,26296202859679909463449614),(1333,810742502202261534),(1355,65289927304997658451706002),(1361,1121528814205984944),(1367,1121528812326559913),(1378,8855364996965891448886),(1379,927841589400092687),(1381,1396146123604959254),(1382,13208337187767973437495),(1386,15237406969485557424159),(1389,1053967120931905690),(1390,6715326496793754263686),(1399,8486430102296889712670),(1402,927840490828922958),(1403,1035941176207327271),(1407,963870386016215063),(1410,1117019163639873575),(1411,1085481323140030609),(1417,12322888959833657655327),(1422,175929444237344),(1427,2914801757321091604502),(1429,30788406132753),(1443,1121530461996646552),(1445,1040445877024596103),(1448,129206576603271),(1449,1121530463808970936),(1451,1080981568514555993),(1456,1121528812259319953),(1457,26297051414413649717231647),(1466,1771076599854733115406),(1467,12618009843414642122777),(1469,1288072926284996630),(1478,132505111232685),(1486,16926990787607296603275286),(1487,1085496718316085393),(1490,1441182670641168413),(1497,29319661111355401872654367),(1503,13023883245184839188494),(1505,13872496536165609562167),(1508,1117005969499996217),(1509,1080962878159519856),(1535,8855364983771751915550),(1544,4169432588351824986129),(1563,8486466127797655748697),(1577,100949475365906288218857486),(1581,8855364996969582493774),(1586,1080990366620844071),(1591,1638588),(1593,510079051633395754579089604622),(1597,72846340893923491622494343),(1598,4665484102188652763256395961466894),(1599,4178567610929197779327296697794591),(1611,13873000948669723893815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4dc390804f1639 0x1f3c269403b848a 0x7bc1d684bd0f9a 0xe145148b510966) (w 0x13e62986a28083 0x69402783370035 0x163416085cf0cbe 0x1a7c0da82350ffa)) (q (w 0x18ba027c2450082 0x914390803b014a 0xaf43518bff106e 0x6c57780c5057e) (w 0x1a7c027802900f2 0x178435682450082 0x6d406080a90fb6 0x7434a86a50d52))) (q (q (w 0x7624f800b088e 0x14a020c4470fb5 0x1bdc4fe837d1626 0x1b940eb814d0976) (w 0x7bc2d68a29163a 0x1e6c2b485d10c32 0x54c11487e5008e 0x1bac359849f088e)) (q (w 0x1bcc12286ef0c0e 0x7434c804100fa 0xab2005c00b0262 0x2c003401d8312) (w 0x11cc1d6893e8017 0xaa423b81af0fde 0x1060d680d90aea 0x11e35080490d45)))) (q (q (q (w 0x130434f832f0082 0x16b442288170b5e 0x24242dd85b30ffe 0x1754023404180ea) (w 0xe0c52840478982 0x1ffc023869f0082 0x242407985bb0b66 0x1c03a84c10f2e)) (q (w 0x100420b40418016 0x11dc1298472808f 0x11c0d680d90aea 0x1f442d987ff0b5e) (w 0x1a8c5ff89cc8093 0x1ffc02486a1009f 0x1f443fe85b3035e 0x10435680f30d62))) (q (q (w 0x2d2024c69f0016 0x16b423b87ab108a 0x14e12287d1091a 0xaec160808b0cbd) (w 0x1a8c5ff805300f3 0x104356869f0092 0x28b414c40498016 0x16c43d588650466)) (q (w 0x3ca03dc2450b5a 0x219c32f82bb0116 0x21c321807b1282 0xd345a88895075a) (w 0x1c024838500de 0x12602086ad0016 0x1f442d987ff009d 0xa435080f30d62))))) (q (q (q (q (w 0x13e02480410d5a 0x13c103807913b1 0x104356800b0d3e 0x26e403740418092) (w 0x1240368041009f 0x6b2020c00b000e 0x16b40a54049865e 0x1e62b785690b16)) (q (w 0x130402480d902aa 0x1f62d3885480f7 0x1ec00d80791361 0x23425b40798982) (w 0x1e4005407b8716 0x2bd203cc0070082 0x247c6378031173e 0x2c03c808114a6))) (q (q (w 0x1c26080750082 0x1fe10d867480f3 0x14c1da821b0cd9 0x1fe06c80df00fe) (w 0x15d428d836308d5 0x91427582630f3a 0x62c42a88e70ada 0x1fe22d807f02aa)) (q (w 0x19e4041c0d90435 0x1dd412281fb10aa 0x2941b0407f80fe 0x2dd43fc804b041e) (w 0x25a40ad80d904ae 0x8a430c824d0436 0x221c12286dd0ec2 0x47c16182bf057a)))) (q (q (q (w 0x1fe24f845b00fe 0x7ec63980830cd1 0x1e403f84b91792 0x1fe00580070082) (w 0x146c28c840d08d5 0x1f4427582630eea 0x1e740778a5f10aa 0x26c42b485ad0ada)) (q (w 0x83c1d0874e8107 0xb0c1228b1d16ea 0x16b40418bc9023e 0x3bc4d8818b0ad2) (w 0x2c22d807f0036 0x1c8a03fc0790082 0x16bc077805d0812 0x2f24014831f0036))) (q (q (w 0x1fc04084b90e62 0x1ea02ec0790082 0x25a45e5860d098a 0x1ee009825513ae) (w 0xd3c01982f508e5 0x6b4009807b022a 0xe8433640338652 0x2dd415d820f0116)) (q (w 0x9143e88b1d1282 0x62c2b485ad0066 0x5ec0d680d902aa 0x104003845b0652) (w 0x174005851300f2 0x1421884b68067 0x5fc5e58073098a 0x4c1ac802113ae)))))) (q (q (q (q (q (w 0x13c45ab8a56800b 0x914002867513ca 0x5dc33640058036 0x83c04586690cea) (w 0xc7c18e8b750576 0x21942d6800503f6 0x15b42b785690bb2 0x6c07789b10316)) (q (w 0x104003845b0066 0x2c02e851300f2 0x16b42788ad4800b 0x3bc33489411146) (w 0x5ec00d840106b2 0x14040826d0052 0x16020807900ba 0x2d4401788e50349))) (q (q (w 0x1c009c06f009e 0xda002c0050016 0x364010c8550576 0xa61228607035a) (w 0x22c15d85d300a5 0x914014802115fe 0x12da010c6e50c0e 0x116432286e9125e)) (q (w 0x2a8c048898b0276 0x2b1c01086f30982 0x1a6430380070dca 0x1c009800b000a) (w 0x12c06940138016 0x56c2a282570b06 0xa2c163820f12d2 0x21543fc8b75039a)))) (q (q (q (w 0x127c0d680d9164e 0x40694021848a 0x15142c085830372 0x2dd40e682c7041e) (w 0x659388550ff2 0x8400d81610dd1 0x1bcc12282290bda 0x1bdc37586b30c0e)) (q (w 0x169c00040218dca 0x3640244001893e 0x6a000c45b0002 0x8a42f686f7042a) (w 0x8400084db0472 0x1acc34c86e5158e 0x1bdc00580070dd6 0x2d42000c0050026))) (q (q (w 0x4003806f0236 0x332000c0050016 0x160f6840f058a 0x288c4d281df03d5) (w 0x606e8000800f 0x17b2005c2c71749 0xc404b4013820e 0x2dec412816c8043)) (q (w 0x2cc19a80448053 0x63658000805f 0x19a2019c4b101a1 0xaa01bcaf71596) (w 0x38c000402b866a 0x104c2ab80d08003 0x654046813d0716 0x4212825b02e6))))) (q (q (q (q (w 0x215415d8b468083 0xd42128a531162 0x652022c00113ea 0x96c02080650152) (w 0x104c06840418002 0x14ec25584ad086a 0xdbc0554049884a 0x2ec14b806b0b22)) (q (w 0xfc024803101fe 0x260048001034a 0x31f437481590cc5 0x316c040803191ce) (w 0xaec16e820b0802 0xa7c01a8425168e 0x97c0a089f50036 0x9840f8800106ea))) (q (q (w 0x10bc004403f8002 0xa7c0228041007e 0x4130825b03e2 0x12b421780d08013) (w 0xb7429d801f0282 0x10942a6820b0176 0xcbc004401f84b6 0x2600080dd003e)) (q (w 0x285405e81ab0065 0x11242b5813d022a 0x452019c001077a 0xfe1ee8183017a) (w 0x36401b8023008d 0x15ac02b84f70232 0x7440b82450002 0x16b42d987ab0ffe)))) (q (q (q (w 0x127c01980950fa2 0x2dc4fa80090516 0xef445a40338002 0xcc000803f15ba) (w 0x1aa401187288067 0x4642f5818d007a 0x41de8057021e 0x1f442d687ab003a)) (q (w 0x2dc0198095048a 0x24145849f0002 0x2b1c0aa402393ea 0xfbc2ef8573017e) (w 0x139450f81af0662 0x6c00083dd124e 0x1bcc63283548067 0x84c0e086ad04da))) (q (q (w 0xf64fa828b0406 0x188c5bd851d0e61 0xfbc2ef85d70ae6 0x16f412884770662) (w 0x50c0a6800d037e 0xf41ee89270066 0x8c00d829f082a 0x27d4004828b0002)) (q (w 0x8e0008050801b 0x40118095007d 0xf6040807c8047 0x2dda01fc00100b1) (w 0x1a6457786b102de 0x18ea020c65f0d46 0xf4325873108a6 0x105401f80411656))))))) (q (q (q (q (q (q (w 0x1304011801b053e 0xa2c00089f5001a 0xec2004c0dd0012 0x83c1448865018e) (w 0x1fe42b7818703de 0x2045bd8b2716ea 0x36122845b0002 0x8e33482c10dc9)) (q (w 0x9143ba81170de5 0x2045bd88550ada 0x6f43e8403d8002 0xf439686e50e62) (w 0x19c201fc001124e 0x176440482c10056 0x564377402b8bf6 0x15b401586e90cc6))) (q (q (w 0xca4145402b96f6 0x97c1b982a7152e 0x10600c817102ea 0x2dc12280a703a9) (w 0x11604080010342 0x15ac12f819b00ad 0x204022828b0032 0x87445140478002)) (q (w 0x68417687308093 0x1b9406f80490e5a 0x402387230cd2 0x24d43e886f2808f) (w 0x13e2128b468097 0x18fc0f081a91311 0x13c15d82dd0096 0x1bda025c01b0002)))) (q (q (q (w 0x24d43d6866303c6 0xa2c20a818f007a 0x20242d685e30096 0x5c42b6856904be) (w 0x12e00d8b7b0006 0x192c39683f704b1 0x2cac024800302e2 0x12c33486e50046)) (q (w 0x24023801b053e 0x5244d0404793ea 0x102025c56b0b92 0x10aa020cb7b1052) (w 0x2402080d9077a 0x15c4fa80450002 0x4c402540418002 0x2bdc01180df173a))) (q (q (w 0x402086690dca 0x10602389f50012 0xac001825f0061 0xae14f801b0102) (w 0x167c40b807703a5 0x8c033803706aa 0x1afc33486e515ee 0x6c14f802b0e4a)) (q (w 0x27d400480470082 0x64074804a8047 0x2422015c0090002 0x124356807505da) (w 0x1a8c34c802b053e 0x244fa80230cbe 0x26071800901f6 0x19b437482d50091))))) (q (q (q (q (w 0x92011c0f70002 0x6a427e40258002 0x104c2158a97022a 0xae00080fd01ba) (w 0x7a018c0250011 0x2400080dd06ba 0x258410b8a1e803f 0x140c0a681a5067e)) (q (w 0xde00080dd07ba 0x1f4435680690ee9 0xa7c00d820312ae 0xd340b14041882a) (w 0x11fc0a6809b039e 0x41ee80370286 0x7c1458040806f 0xc4004803701ba))) (q (q (w 0x2bc0fb861c803f 0x19c41f683df10aa 0x6d461b87c30d52 0x59415382a9160a) (w 0x175c3ce855f003a 0x16bc2b487ab102e 0xa7c12287d10b5a 0x1ac200ec01b0516)) (q (w 0x130434c86a301b6 0xdc02f801e8063 0x8a00fc0010012 0x100405b87d112ae) (w 0x2406e828b0a82 0x7c00485850002 0x111421284f88047 0x8e000801f0046)))) (q (q (q (w 0x205c21580d9054d 0x16b412f8057077a 0x37414587d10032 0x7c05b80230002) (w 0xac00c40238002 0x7c06e8585000e 0x1b5c04d40078012 0x3c1de82d30326)) (q (w 0x8c0038445017a 0x1e00f80090002 0x76c1058a49084d 0x2406e804f05ba) (w 0x7c00380010042 0xea43e880c28047 0x205c03687ff0b5a 0xa9c473834d0b3e))) (q (q (w 0x4001825f0136 0xb3c37b402b801e 0x10633186f30dd2 0xac32f80490d59) (w 0x7c14f801b0082 0x37400380230516 0x1d4c15740238012 0x82c01c8401010e)) (q (w 0x10b443782dd03ce 0x26c0d28341089e 0x13d4086800f0302 0x24c14f801b0042) (w 0x374011801f088a 0x8600380010012 0x295c1ef828f025d 0x5bc002823b047e)))))) (q (q (q (q (q (w 0x319440f8197081e 0x19d43ac86d50eea 0xa2c00e86ad0de6 0x1c00d80230042) (w 0xc32002c00101ba 0x5541f7806d0662 0x10042cf85530bba 0x2d840b882dc803b)) (q (w 0x37400e802d0c8a 0x6c595842516a6 0x2d4c15d800901ba 0x18840318001084a) (w 0x374003829f003e 0x7600480050002 0x1421483430349 0x2406e8007003a))) (q (q (w 0xb743288aae803b 0x2406e8121009e 0x111400280070002 0x31ea010c01f003a) (w 0x5c40e7809b0926 0xe00080750006 0x18ec58381710209 0x2cac00186f70c8a)) (q (w 0x322001c00f01ba 0x1aa43588241102e 0x694001865f0d32 0x1414f801b0ca2) (w 0x374145801d003e 0x1c21484150012 0x1912001c9f50042 0xa002c3ad1696)))) (q (q (q (w 0x20409f400381c6 0xaec03688e6800f 0x110c2168525074a 0x1a4521400984be) (w 0x374130401d960a 0x4f404d401f8002 0xf741de82d3012a 0x102400640218002)) (q (w 0xcc08f85711792 0x6c0008927007e 0x2b140a788f2801b 0x20c43798ac70dca) (w 0x3407786e90dee 0x77c0df845d0662 0x50c0d289610922 0xf744938037029a))) (q (q (w 0x36010801b0002 0x3400082190349 0x1402006c0dd003e 0x82c14b80bb098a) (w 0xd64001800101aa 0x7e001800104b6 0x8242f087b30b45 0x1d043a5402181b2)) (q (w 0x8e3518a43040e 0x2ecc42a808115ed 0x26c43cc888e805b 0x1ab413683030ece) (w 0x83415e899e8067 0x15945938823031a 0xcc07789b10362 0x1b543968c650eb2))))) (q (q (q (q (w 0xce00086ad04da 0x8200fc0dd003d 0x4f400185c309ee 0x3e41268001077a) (w 0x340018001016e 0xb0c5828b268043 0x8c122802d1792 0x1a8a011c01b01de)) (q (w 0x6c019802302a2 0x7c006849f0042 0x2b14091801a8043 0x1b943778ac7048a) (w 0x1ba402b86f70de6 0x7c00680010042 0x16b415e803a8043 0x15bc2b48b9d0b16))) (q (q (w 0x1d8436e87750262 0x127c0348089013e 0x1dc05c402381de 0x2e7440c8017051e) (w 0x1b240cb83551296 0x15c43a7874b0f1e 0x3c077801d0046 0x6c0008385023a)) (q (w 0x102431c401d804a 0x1a8c35486ad0d62 0xeb4487402381e6 0x1bbc35a847901c2) (w 0x1ba437b88310de6 0x9400d8023003a 0x841c2800f023a 0x7600f800d0002)))) (q (q (q (w 0x4f41c481030ad5 0xc00083bd01f2 0xb4088851a8043 0xb0c20481091786) (w 0x2040c583330ed6 0x3bc5bd856d0f3a 0x208c05183ee8047 0x8c0da8335159a)) (q (w 0x33c1e78129075e 0x2dec2b685d90bf6 0x8e00d80ef0102 0x8c5e485a70059) (w 0x8400d80ef0996 0x8e006801f003a 0x15c452188230e45 0x8400d80ef0046))) (q (q (w 0x8e006801f003a 0x6c01180f30061 0x3400f801d0042 0x211401781528047) (w 0x27b42f685e30ae6 0x1b943778ac70052 0x1a6435986e90dee 0x127c010801b0046)) (q (w 0x89c00e801f001a 0x245a006c0dd003a 0x2b14091401d809a 0x1b943778ac7048a) (w 0x7e37486f70de6 0x163440485530039 0x7607780010b12 0x2164010c2c31609)))))))) (q (q (q (q (q (q (w 0x1b2c006402390aa 0x41ac8306801b 0xdc400440258006 0x15ac00d40098b2e) (w 0xd82016c0d901de 0xaf410784a10c32 0x297c3fc8b75020e 0x2d8a017c24501de)) (q (w 0xd6422b817b0576 0x427a825f0006 0xd040044031888a 0x3c0d2809b0846) (w 0x6c01880010006 0x13d408684f9005a 0x942228001084a 0x280c0c24009801a))) (q (q (w 0x10c43781270072 0x4b421188eb0682 0x1b9400781a5002a 0x43405380fd0d82) (w 0x1114374800309ea 0xc63798001001a 0x694211848f0b2d 0x9401880030002)) (q (w 0xaec4a540098012 0x35c0d2842311d6 0x97c07e80150bc2 0xd427a810d001e) (w 0x3422281210006 0x1ab435481b50002 0x5403a8796802b 0x260048699004a)))) (q (q (q (w 0x236404d800f1791 0x91406c8103000e 0x405b856b077a 0xba00ac25f0006) (w 0x2f243b086dd0102 0x91446c887f0586 0x96077801904be 0x94396811f0079)) (q (w 0x196a012c0ef08b6 0x1b4038863d08e2 0x47c3b086dd005e 0xac12b887f0586) (w 0x6c0778025001e 0x97c0ba845b002a 0xb446c40158032 0x543a58571048a))) (q (q (w 0x24000801904be 0x4c0b04015801a 0x1bcc12286eb158e 0x273446680048027) (w 0x1b408d863c800b 0x95c00285ed020e 0x1bcc12286eb02ea 0x15c00d8013001e)) (q (w 0x15c41886f70002 0x24374800d0002 0x91446c4005802a 0x4078812a8027) (w 0x9647c8472802b 0x11bc19881e915b5 0x201415581af08e6 0x2dec2b6856f1012))))) (q (q (q (q (w 0x114c0e5402b84be 0x15645e48c7e805f 0x122400d802b005e 0x3a40e78015005a) (w 0x3400c817104be 0x1072015c0750002 0x541ea853706be 0xaa00ac001077a)) (q (w 0x27f2015c0050012 0xbc22983f7171a 0xedc5df89cc805b 0xce56386e50063) (w 0x19441e984870049 0x19141218033034a 0x1bc400c8171005a 0x1400080570036))) (q (q (w 0xac00486f70dd2 0x20ac5bd4005801a 0x2f2457b894a804b 0x844734007800e) (w 0x138a010c081004a 0x11dc22980258a66 0x236440c8a530472 0x2f2457b873111ce)) (q (w 0x97c27c85050042 0x34222800105a6 0xae00083bd0226 0x1e3c3a785710f41) (w 0xef401580b7000e 0xb4c12f84f90a0a 0x3400484450002 0xb4404d4007800a)))) (q (q (q (w 0xef41698007001e 0x1422280030002 0x4419d4007801a 0x8439487310e46) (w 0x3bc000801904be 0x514099815e8023 0x9c3908917163a 0x205c00e85530b5a)) (q (w 0x8c15f82bd0b3e 0x2c14122894b0556 0x1dac36e87710eea 0x6412f80ef0ec2) (w 0x9143ff822a803b 0xb0c49a88d90b3e 0x6412f80ef003a 0xcac11c8022803b))) (q (q (w 0x124c1a0841109c2 0x1d40e78651034a 0x5c404d8017003a 0x3c07780010032) (w 0x34003801b0022 0xd4a003c009000a 0x67a008c01b038e 0x8ec1c085ad0016)) (q (w 0x1e6c2e6867d0ad2 0x2e375813102a6 0x10d4030805b13fd 0xfdc00bc38d034a) (w 0xeb41db86450016 0xc00883cf0252 0x7c19a8ac70de2 0x1ba4372802901ce)))))) (q (q (q (q (q (w 0x1437780090dee 0x400380570036 0x3400c825f02e2 0x8ec02a819e8017) (w 0x172c0838153073e 0x33c0e385df0ada 0xd22008c01b066a 0x762e687e50702)) (q (w 0xfdc00e8131002d 0x4a41d683b70c8a 0xb1c0af8011079e 0x1acc00181b30016) (w 0x7c56386f10dd6 0xa407380ed066a 0x2437b86e90dca 0x15c00d80050dde))) (q (q (w 0x97c0b88001000e 0x1382001c00d0032 0x191423b83f708a6 0x20c437b82050f76) (w 0x7c37786e5066a 0x1c02b801b0012 0x640b88001000a 0xe7a005c003001a)) (q (w 0x17ec2e784650946 0x57c11b85890b1a 0xc00582c9058e 0x2b1c00686f10dd6) (w 0xa407380ed066a 0x2437b86e90dca 0x15c00d80050dde 0x692001c001000e)))) (q (q (q (w 0x11e407083ad13ba 0x11e460886451406 0x20c437786f70dd2 0x6404d817500ae) (w 0xcea005c00f0002 0x694208864504ea 0x6404d800b0de6 0x1bac359800d000a)) (q (w 0x6c00486f70dd2 0x3c000800700ae 0x36400940038006 0x400a856b0d5a) (w 0x90c01840058d32 0x29ac017864314a6 0x1a7c0e086ad00ea 0x325c23940078812))) (q (q (w 0x252c2d781af0f3a 0xf0c058400b8fa2 0x1d40d28a6b090e 0x17841a6800b0d5a) (w 0x1400d8007001e 0x92002c25f0d32 0x141406c881908ee 0x41de84f906ce)) (q (w 0x1ffc321845304de 0x167c11c82430d5a 0x6d43f188991296 0x97c00284450d52) (w 0x1a6400c817102ea 0x1ac4079800d0d56 0x600480030d46 0x1b2c000800d01f5))))) (w 0x1c6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h59 h61 h95 h96 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1069,Z2223,Z3792⟩,⟨(R u23 Z320 23),Z1288,Z2671,(R Z3947 u78 78)⟩,⟨Z546,(R u32 Z1503 32),(R (R Z2961 u123 123) u125 125),Z4057⟩,⟨Z808,Z1868,Z3498,Z808⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1113 82),Z2259,Z3854⟩,⟨Z400,Z1341,(R u61 Z2709 61),Z3970⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4103⟩,⟨(R u82 Z906 82),Z1997,Z3579,(R u82 Z906 82)⟩⟩,⟨⟨Z175,(R u23 Z1189 23),Z2513,(R Z3896 u78 78)⟩,⟨(R u65 Z437 65),(R u32 Z1400 32),(R u126 Z2781 126),Z3994⟩,⟨(R u109 Z663 109),Z1779,Z3319,Z4122⟩,⟨Z963,Z2031,Z3649,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z519,Z1447,(R (R Z2910 u119 119) u128 128),Z4034⟩,⟨(R u32 Z780 32),(R u34 Z1811 34),Z3437,Z4149⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3756,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1075 u87 87),Z2229,Z3801⟩,⟨Z335,(R u18 Z1299 18),Z2680,(R Z3954 u78 78)⟩,⟨Z551,(R u126 Z1533 126),(R u126 Z2992 126),Z4061⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z3539,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1120 82),(R (R Z2272 u106 106) u112 112),Z3862⟩,⟨Z404,(R (R Z1366 u31 31) u59 59),(R Z2723 u55 55),Z3975⟩,⟨Z614,(R u34 Z1723 34),(R Z3123 u128 128),Z4108⟩,⟨(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),Z3602,(R u82 Z912 82)⟩⟩,⟨⟨Z187,(R u32 Z1196 32),(R Z2539 u97 97),Z3904⟩,⟨(R u65 Z446 65),(R u32 Z1412 32),(R Z2802 u102 102),(R Z4000 u112 112)⟩,⟨(R Z694 u46 46),Z1789,Z3325,(R Z4136 u112 112)⟩,⟨Z970,Z2056,Z3680,Z970⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1251,Z2624,Z3928⟩,⟨Z528,(R u61 Z1465 61),(R u61 Z2918 61),(R Z4041 u112 112)⟩,⟨Z784,(R u98 Z1827 98),Z3460,Z4155⟩,⟨(R u82 Z1011 82),Z2179,Z3762,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1083 18),Z2235,Z3828⟩,⟨(R Z350 u87 87),(R u82 Z1316 82),Z2691,(R Z3958 u78 78)⟩,⟨Z557,(R u127 (R u95 Z1595 95) 127),(R Z3015 u106 106),Z4081⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z3553,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u110 (R u109 Z2311 109) 110),Z3866⟩,⟨(R u1 Z414 1),(R u95 Z1372 95),Z2745,Z3979⟩,⟨Z618,Z1746,(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4112⟩,⟨(R u23 Z922 23),Z2014,Z3617,(R u23 Z922 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1202 32),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨(R u65 Z452 65),Z1424,(R (R Z2881 u55 55) u64 64),Z4007⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1794 u97 97),Z3335,Z4141⟩,⟨(R u18 Z981 18),Z2068,Z3688,(R u18 Z981 18)⟩⟩,⟨⟨(R u23 Z308 23),Z1267,(R Z2644 u123 123),Z3934⟩,⟨Z532,(R u95 Z1474 95),(R u61 Z2931 61),Z4045⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),Z3465,Z4160⟩,⟨(R u23 Z1025 23),(R (R Z2196 u47 47) u59 59),Z3769,(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1103 82),Z2241,Z3832⟩,⟨Z384,(R u82 Z1328 82),Z2696,Z3964⟩,⟨Z561,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z3093 u59 59) u64 64),Z4093⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1979 u47 47) u55 55),Z3572,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z139,Z1182,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3872⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R Z2751 u125 125),Z3986⟩,⟨(R Z643 u45 45),Z1769,(R u126 (R u110 Z3223 110) 126),Z4118⟩,⟨Z941,Z2021,Z3632,Z941⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1230 u87 87) u96 96),(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨Z512,Z1436,Z2898,Z4011⟩,⟨(R u95 Z767 95),Z1799,Z3351,Z4145⟩,⟨(R u82 Z997 82),Z2106,Z3719,(R u82 Z997 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1277,Z2652,Z3938⟩,⟨Z542,(R Z1498 u125 125),Z2948,Z4051⟩,⟨(R u32 Z794 32),(R u98 Z1841 98),Z3491,(R u32 Z794 32)⟩,⟨Z1048,(R (R Z2219 u111 111) u123 123),Z3784,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1070 u87 87),Z2224,Z3794⟩,⟨Z330,(R u18 Z1290 18),Z2673,(R Z3949 u78 78)⟩,⟨Z547,(R u32 Z1512 32),(R (R Z2964 u123 123) u125 125),Z4058⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z1877 u45 45),Z3517,(R (R (R Z826 u78 78) u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1114 82),Z2269,Z3858⟩,⟨Z401,Z1349,(R u61 Z2717 61),(R Z3972 u112 112)⟩,⟨Z604,(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3582,(R u82 Z907 82)⟩⟩,⟨⟨Z176,(R u32 (R u23 Z1190 23) 32),Z2525,Z3897⟩,⟨(R u65 Z440 65),(R u32 Z1401 32),Z2783,Z3995⟩,⟨(R u109 Z664 109),Z1780,Z3321,(R Z4133 u112 112)⟩,⟨(R Z964 u87 87),Z2043,Z3651,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z522,(R u61 Z1454 61),(R Z2911 u128 128),Z4036⟩,⟨Z781,(R u34 Z1813 34),Z3439,Z4150⟩,⟨(R u82 Z1008 82),(R u34 Z2132 34),Z3758,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2230,Z3813⟩,⟨Z341,(R u18 Z1302 18),Z2681,(R Z3955 u78 78)⟩,⟨Z554,(R u126 Z1535 126),Z2995,Z4062⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1898 109),Z3540,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1126,(R (R Z2275 u106 106) u112 112),Z3863⟩,⟨Z405,(R (R Z1367 u31 31) u59 59),Z2732,Z3976⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3135 61) 63),Z4109⟩,⟨(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),Z3613,(R u82 Z914 82)⟩⟩,⟨⟨Z194,(R u32 Z1197 32),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u65 Z447 65),(R u32 Z1413 32),Z2859,Z4004⟩,⟨(R Z695 u46 46),Z1790,Z3327,(R Z4137 u112 112)⟩,⟨(R u18 Z971 18),(R (R Z2058 u102 102) u112 112),Z3683,(R u18 Z971 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1259,Z2636,Z3929⟩,⟨Z529,(R u61 Z1466 61),(R u61 Z2919 61),Z4042⟩,⟨(R u32 Z785 32),(R u98 Z1828 98),Z3462,Z4156⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),Z3763,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1087 18),Z2236,Z3829⟩,⟨(R Z351 u87 87),(R u82 Z1322 82),Z2692,(R Z3959 u78 78)⟩,⟨Z558,(R u127 (R u95 Z1598 95) 127),Z3071,(R Z4085 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3559,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u109 Z2320 109),Z3868⟩,⟨(R u1 Z417 1),(R u95 Z1378 95),(R (R Z2747 u119 119) u125 125),Z3983⟩,⟨Z619,Z1751,(R u126 (R u110 Z3220 110) 126),(R Z4115 u112 112)⟩,⟨(R u23 Z924 23),Z2016,Z3618,(R u23 Z924 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨Z455,Z1428,(R (R Z2883 u55 55) u64 64),Z4008⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1795 u97 97),Z3337,Z4142⟩,⟨(R u18 Z982 18),(R Z2089 u45 45),Z3703,(R u18 Z982 18)⟩⟩,⟨⟨Z309,Z1268,(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨Z534,(R u95 Z1475 95),Z2932,Z4046⟩,⟨(R u32 Z791 32),(R u98 Z1838 98),Z3467,Z4162⟩,⟨(R u23 Z1027 23),Z2211,Z3771,(R u23 Z1027 23)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1107 82),Z2242,Z3847⟩,⟨Z387,(R u82 Z1329 82),Z2697,Z3965⟩,⟨Z563,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z3094 u59 59) u64 64),Z4095⟩,⟨(R u82 Z901 82),(R (R Z1982 u47 47) u55 55),Z3575,(R u82 Z901 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u32 (R u23 Z1184 23) 32),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3875⟩,⟨(R u1 Z424 1),Z1394,(R (R Z2752 u119 119) u125 125),Z3989⟩,⟨(R u109 Z657 109),Z1770,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4119⟩,⟨Z951,Z2025,Z3639,Z951⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1232 u87 87) u96 96),Z2594,Z3916⟩,⟨Z513,Z1440,(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨(R Z772 u111 111),(R u34 Z1800 34),Z3395,Z4146⟩,⟨(R u82 Z998 82),(R u109 Z2109 109),Z3721,(R u82 Z998 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1280,Z2653,(R Z3940 u78 78)⟩,⟨Z543,Z1500,Z2958,Z4053⟩,⟨Z795,Z1850,Z3493,Z795⟩,⟨Z1057,(R Z2220 u123 123),Z3787,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1071 u87 87),Z2226,Z3799⟩,⟨Z331,(R u18 Z1293 18),Z2678,(R Z3950 u78 78)⟩,⟨Z548,(R u32 Z1514 32),Z2965,Z4059⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u109 Z1892 109),Z3524,(R (R (R Z827 u78 78) u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1115 82),(R (R Z2270 u106 106) u112 112),Z3860⟩,⟨Z402,(R (R Z1363 u31 31) u59 59),(R u61 Z2718 61),Z3973⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),Z4106⟩,⟨(R u82 Z909 82),(R Z2006 u111 111),Z3589,(R u82 Z909 82)⟩⟩,⟨⟨Z184,(R u32 (R u23 Z1191 23) 32),(R Z2537 u97 97),Z3901⟩,⟨(R u65 Z441 65),Z1404,(R u126 Z2788 126),Z3996⟩,⟨(R Z665 u78 78),Z1781,Z3323,(R Z4134 u112 112)⟩,⟨(R Z965 u87 87),Z2044,Z3665,(R Z965 u87 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨Z524,(R u61 Z1456 61),Z2912,Z4038⟩,⟨Z782,(R u34 Z1814 34),Z3445,Z4153⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3760,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1077 18),Z2231,Z3823⟩,⟨Z344,(R u18 Z1305 18),Z2682,(R Z3956 u78 78)⟩,⟨Z555,(R (R Z1547 u78 78) u96 96),(R u126 Z2998 126),Z4063⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u97 97) u102 102),Z3542,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u23 Z1135 23),(R u110 (R u109 Z2307 109) 110),Z3864⟩,⟨Z406,(R u95 Z1368 95),Z2733,Z3977⟩,⟨Z616,(R u98 Z1737 98),(R u63 (R u61 Z3137 61) 63),Z4110⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,Z3614,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1199 32),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u65 Z449 65),Z1418,Z2878,Z4005⟩,⟨Z724,Z1791,Z3328,(R Z4138 u112 112)⟩,⟨(R u18 Z972 18),(R (R Z2059 u102 102) u112 112),Z3684,(R u18 Z972 18)⟩⟩,⟨⟨Z300,Z1260,(R (R Z2641 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z530,(R u61 Z1467 61),Z2922,Z4043⟩,⟨Z786,(R u98 Z1829 98),Z3463,Z4158⟩,⟨Z1021,(R (R Z2193 u47 47) u59 59),Z3764,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1088 18),Z2239,Z3830⟩,⟨(R Z352 u87 87),(R u82 Z1323 82),Z2693,Z3961⟩,⟨Z559,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z3091,Z4087⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z3560,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3869⟩,⟨(R u1 Z420 1),(R u95 Z1379 95),(R (R Z2748 u119 119) u125 125),Z3984⟩,⟨Z620,Z1763,(R u126 Z3221 126),Z4116⟩,⟨(R u23 Z935 23),Z2019,Z3619,(R u23 Z935 23)⟩⟩,⟨⟨(R u1 Z212 1),Z1227,(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z488,Z1429,(R (R Z2884 u55 55) u64 64),Z4009⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1796 u97 97),Z3339,Z4143⟩,⟨(R u18 Z983 18),(R u109 Z2102 109),Z3706,(R u18 Z983 18)⟩⟩,⟨⟨(R u23 Z310 23),Z1273,(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z539,(R u95 Z1484 95),Z2946,Z4047⟩,⟨Z792,(R u98 Z1839 98),Z3488,Z4163⟩,⟨(R u23 Z1038 23),(R (R Z2217 u111 111) u123 123),Z3773,(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),Z2257,Z3848⟩,⟨Z388,(R u82 Z1331 82),Z2699,Z3967⟩,⟨Z564,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z3096 u59 59) u64 64),Z4097⟩,⟨(R u82 Z902 82),(R (R Z1983 u47 47) u55 55),Z3577,(R u82 Z902 82)⟩⟩,⟨⟨Z172,(R u23 Z1186 23),(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨(R u1 Z426 1),(R u32 Z1395 32),Z2753,Z3991⟩,⟨(R u109 Z659 109),Z1777,Z3317,Z4120⟩,⟨Z952,Z2026,Z3641,Z952⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1233 u87 87) u96 96),Z2604,(R Z3918 u78 78)⟩,⟨Z517,(R Z1441 u96 96),(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨Z777,(R u34 Z1802 34),Z3422,Z4147⟩,⟨(R u82 Z999 82),(R (R Z2114 u97 97) u106 106),Z3722,(R u82 Z999 82)⟩⟩,⟨⟨Z318,Z1282,Z2665,(R Z3944 u78 78)⟩,⟨Z544,(R u32 Z1501 32),(R (R Z2959 u123 123) u125 125),Z4054⟩,⟨(R u32 Z796 32),Z1852,Z3495,(R u32 Z796 32)⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3789,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1072 u87 87),Z2228,Z3800⟩,⟨Z333,(R u18 Z1297 18),Z2679,(R (R Z3952 u78 78) u112 112)⟩,⟨Z550,(R Z1525 u62 62),(R Z2990 u62 62),Z4060⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1893 109),Z3536,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1119 82),(R (R Z2271 u106 106) u112 112),Z3861⟩,⟨Z403,(R (R Z1364 u31 31) u59 59),(R u61 Z2720 61),Z3974⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R (R Z3122 u123 123) u128 128),Z4107⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z3601,(R u82 Z910 82)⟩⟩,⟨⟨Z185,(R u23 Z1192 23),(R Z2538 u97 97),Z3902⟩,⟨(R u65 Z443 65),(R u32 Z1407 32),(R u126 Z2794 126),(R Z3999 u112 112)⟩,⟨Z677,Z1782,Z3324,(R Z4135 u112 112)⟩,⟨(R Z966 u87 87),Z2047,Z3670,(R Z966 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,Z2623,Z3926⟩,⟨Z525,(R u61 Z1457 61),(R u61 Z2917 61),Z4039⟩,⟨(R u32 Z783 32),(R u98 Z1826 98),Z3452,Z4154⟩,⟨(R u82 Z1010 82),Z2170,Z3761,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),Z2233,Z3826⟩,⟨(R Z347 u87 87),(R u18 Z1306 18),Z2690,(R Z3957 u78 78)⟩,⟨Z556,(R u127 (R u95 Z1592 95) 127),(R u126 Z3004 126),Z4079⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z3543,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u23 Z1141 23),(R u110 (R u109 Z2309 109) 110),Z3865⟩,⟨(R u1 Z411 1),Z1370,Z2736,Z3978⟩,⟨Z617,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),(R u63 (R u61 Z3139 61) 63),Z4111⟩,⟨Z917,Z2013,Z3616,Z917⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1200 32),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨(R u65 Z450 65),Z1423,(R (R Z2880 u55 55) u64 64),Z4006⟩,⟨Z735,Z1792,Z3333,(R Z4139 u112 112)⟩,⟨(R u18 Z973 18),Z2064,Z3686,(R u18 Z973 18)⟩⟩,⟨⟨Z302,Z1265,(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨Z531,(R Z1468 u31 31),(R u61 Z2930 61),Z4044⟩,⟨(R u32 Z787 32),(R u98 Z1836 98),Z3464,Z4159⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3765,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),Z2240,Z3831⟩,⟨Z378,(R u82 Z1325 82),Z2695,Z3962⟩,⟨Z560,(R u32 Z1617 32),(R (R Z3092 u59 59) u64 64),Z4091⟩,⟨(R u18 Z894 18),Z1958,Z3561,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3870⟩,⟨(R u1 Z421 1),(R u95 Z1384 95),(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨Z621,Z1768,(R u126 (R u110 Z3222 110) 126),Z4117⟩,⟨(R u23 Z936 23),Z2020,Z3620,(R u23 Z936 23)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1229 u87 87) u96 96),(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1430,Z2897,Z4010⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1798 u97 97),Z3341,Z4144⟩,⟨(R u18 Z985 18),(R u109 Z2103 109),Z3716,(R u18 Z985 18)⟩⟩,⟨⟨(R u23 Z314 23),Z1274,Z2647,Z3937⟩,⟨Z541,(R u95 Z1485 95),Z2947,Z4048⟩,⟨(R u32 Z793 32),(R u98 Z1840 98),Z3489,Z4165⟩,⟨(R u23 Z1039 23),(R Z2218 u111 111),Z3774,(R u23 Z1039 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),Z2258,Z3849⟩,⟨Z396,(R u82 Z1334 82),Z2700,Z3969⟩,⟨Z588,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3112,Z4099⟩,⟨(R u82 Z903 82),(R (R Z1984 u47 47) u55 55),Z3578,(R u82 Z903 82)⟩⟩,⟨⟨Z174,(R u32 (R u23 Z1187 23) 32),Z2488,Z3895⟩,⟨(R u65 Z434 65),(R u32 Z1399 32),(R Z2778 u62 62),Z3993⟩,⟨(R u109 Z660 109),Z1778,Z3318,Z4121⟩,⟨Z953,Z2028,Z3644,Z953⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨Z518,(R Z1442 u96 96),(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨Z778,(R u34 Z1810 34),Z3434,Z4148⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3724,(R u82 Z1000 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1285,Z2670,(R Z3945 u78 78)⟩,⟨Z545,(R u32 Z1502 32),(R (R Z2960 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u32 Z797 32),Z1855,Z3496,(R u32 Z797 32)⟩,⟨Z1059,(R (R Z2222 u111 111) u123 123),Z3791,Z1059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
