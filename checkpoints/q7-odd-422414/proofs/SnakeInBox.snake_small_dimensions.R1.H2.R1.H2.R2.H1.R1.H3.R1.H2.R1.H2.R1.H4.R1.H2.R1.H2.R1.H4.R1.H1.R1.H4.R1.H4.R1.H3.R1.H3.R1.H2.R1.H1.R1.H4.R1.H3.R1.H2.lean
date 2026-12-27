import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685025453) (lf 16711950551) (lf 138548935098396)) (node (lf 97316511015053) (lf 1482805) (lf 132506789404873) (lf 126456320278586)) (node (lf 32437673631771) (lf 35738222026781) (lf 7986896999) (lf 32437673631771)) (node (lf 8265006124671624773784) (lf 15638012103) (lf 3162407) (lf 8265006124671624773784))) (node (node (lf 13355835527) (lf 11879702671) (lf 1663131) (lf 12214255651)) (node (lf 12013756563) (lf 65424767508519) (lf 62129722712141) (lf 15033172035)) (node (lf 103914386186381) (lf 106115557073053) (lf 8389615723) (lf 103914386186381)) (node (lf 1482925) (lf 13758980237) (lf 3219847) (lf 1482925))) (node (node (lf 10403045515) (lf 97318524493969) (lf 1843297) (lf 16241680498)) (node (lf 47832447049751) (lf 66524279136281) (lf 132506990739664) (lf 126458870415456)) (node (lf 720663361889681550) (lf 1433759) (lf 1056879) (lf 720663361889681550)) (node (lf 8486285992611741450374) (lf 15101206729) (lf 138548129792016) (lf 8486285992611741450374))) (node (node (lf 25840603750411) (lf 32439284441139) (lf 958565) (lf 105565330604086)) (node (lf 118209782145159) (lf 7084382990303170461848) (lf 2007157) (lf 16107044970)) (node (lf 53328528777233) (lf 680003) (lf 8657969249) (lf 53328528777233)) (node (lf 1400875) (lf 16309215443) (lf 138548666662936) (lf 1400875)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 16711868569) (lf 102265185058846)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 136905372803273) (lf 136351925076026)) (node (lf 87421711769747) (lf 68723570860061) (lf 7986798647) (lf 87421711769747)) (node (lf 417827) (lf 14027399305) (lf 3162419) (lf 417827))) (node (node (lf 7305658333200028598407) (lf 35737416622125) (lf 2072801) (lf 12886237248)) (node (lf 86321931657363) (lf 531455546046693414) (lf 139104127393965) (lf 16241279043)) (node (lf 1302559) (lf 139100905906333) (lf 8255266875) (lf 1302559)) (node (lf 56628003282983) (lf 1679501) (lf 10939924496) (lf 56628003282983))) (node (node (lf 13624500363) (lf 132503030849681) (lf 576514084926259232) (lf 100067235512366)) (node (lf 118207768879251) (lf 101717107974297) (lf 1085497268139327664) (lf 136354475212896)) (node (lf 35736342749213) (lf 292766964886405152) (lf 1007711) (lf 35736342749213)) (node (lf 3288670247) (lf 15101206673) (lf 95667712540696) (lf 3288670247))) (node (node (lf 87420906365063) (lf 92487031319405306755432466) (lf 4353927054535982366758) (lf 12214640694)) (node (lf 7896026205551422750854) (lf 67624059232299) (lf 139104933028083) (lf 133057014022256)) (node (lf 53330676293657) (lf 1630279) (lf 3187075) (lf 53330676293657)) (node (lf 58827831861259) (lf 133055269986450) (lf 95667980976156) (lf 58827831861259)))) (node (node (node (lf 1543626759) (lf 61026184060967) (lf 16711753881) (lf 123155906297886)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 1080992019110232232) (lf 123158187999296)) (node (lf 12550643867) (lf 106115557187741) (lf 576527280676700264) (lf 12550643867)) (node (lf 1466531) (lf 1663051) (lf 3277139) (lf 1466531))) (node (node (lf 110512261177481) (lf 35737416622097) (lf 2072733) (lf 15033720928)) (node (lf 1237015) (lf 12282388631) (lf 7584211047) (lf 14362124374)) (node (lf 423355959239458838) (lf 1581239) (lf 576529479968391228) (lf 423355959239458838)) (node (lf 88859811120682653817520134) (lf 13960298638) (lf 105562780467216) (lf 88859811120682653817520134))) (node (node (lf 112709673787531) (lf 106114751733905) (lf 1843361) (lf 123156980039726)) (node (lf 100615582834823) (lf 136901614297257) (lf 4501537042520553046066) (lf 16107044965)) (node (lf 53328528793625) (lf 576496490189815840) (lf 576527830432464990) (lf 53328528793625)) (node (lf 12416524455) (lf 132505178579089) (lf 10201096216) (lf 12416524455))) (node (node (lf 10671480971) (lf 133603213615283) (lf 127558852821190) (lf 133053121708086)) (node (lf 101715094462613) (lf 549472143847800858) (lf 138555110105330) (lf 138554706460786)) (node (lf 106113677910161) (lf 127008023060679) (lf 3350935) (lf 106113677910161)) (node (lf 783720904639398026) (lf 531476438915366934) (lf 117658213859356) (lf 783720904639398026)))) (node (node (node (lf 10134560903) (lf 495422350444249102) (lf 136353804779672) (lf 133051511095326)) (node (lf 3422773267) (lf 1499191) (lf 4501501009324950700074) (lf 133053792796736)) (node (lf 12550627475) (lf 103916399599773) (lf 136905641238713) (lf 12550627475)) (node (lf 1417379) (lf 1663115) (lf 3285391) (lf 1417379))) (node (node (lf 2885804043) (lf 35737416572945) (lf 16980222109) (lf 1335402)) (node (lf 30238650327059) (lf 35737953558581) (lf 7449927727) (lf 133055269191766)) (node (lf 10805829783) (lf 1532079) (lf 16980484285) (lf 10805829783)) (node (lf 127005338427527) (lf 62128917192721) (lf 9664544784) (lf 127005338427527))) (node (node (lf 918828892453707914) (lf 7084346957107568115856) (lf 106994141352965631956762658) (lf 133052584837166)) (node (lf 118209782145171) (lf 106115288604825) (lf 134156727894226) (lf 131956831289446)) (node (lf 18143888220177) (lf 12953460897) (lf 8658067521) (lf 18143888220177)) (node (lf 11879653513) (lf 132506252353681) (lf 10201415704) (lf 11879653513))) (node (node (lf 11745353871) (lf 6863008549520194945170) (lf 127008761233574) (lf 12482797626)) (node (lf 12416393353) (lf 846779546229620890) (lf 8121147507) (lf 12416393353)) (node (lf 106113677893777) (lf 127008023044231) (lf 3227941) (lf 106113677893777)) (node (lf 4094009387) (lf 14430036119) (lf 10469851164) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 11879686285) (lf 15101255833) (lf 10940039198)) (node (lf 97316511015049) (lf 3825639475) (lf 132506789404841) (lf 12483117114)) (node (lf 32437539397651) (lf 68723839311931) (lf 7986896983) (lf 32437539397651)) (node (lf 8265006124671624773776) (lf 13490512009) (lf 3211559) (lf 8265006124671624773776))) (node (node (lf 11208417415) (lf 11745419407) (lf 14161633435) (lf 12215148598)) (node (lf 14161240211) (lf 65424767508503) (lf 139104396091597) (lf 15435874371)) (node (lf 103914386137229) (lf 139101174472877) (lf 8389615675) (lf 103914386137229)) (node (lf 98967590600866) (lf 1712333) (lf 83572547584016) (lf 98967590600866))) (node (node (lf 11476787339) (lf 132503030849705) (lf 70375254507600) (lf 16643981347)) (node (lf 84023517438318590189256710) (lf 66524816023605) (lf 132506990739632) (lf 15033253984)) (node (lf 1318945) (lf 864793395251757214) (lf 1056863) (lf 1318945)) (node (lf 8486322021408760414342) (lf 16174948553) (lf 85772107743256) (lf 8486322021408760414342))) (node (node (lf 25840603750407) (lf 32439284424723) (lf 1892455) (lf 12214362166)) (node (lf 6715326495144419672198) (lf 9150418326558640242840) (lf 68727597867123) (lf 16241279082)) (node (lf 53330676293661) (lf 811075) (lf 8657969217) (lf 53330676293661)) (node (lf 32438747504683) (lf 14430134419) (lf 86871887822876) (lf 32438747504683)))) (node (node (node (lf 1335435) (lf 8707709976289488486540) (lf 16711950537) (lf 105563719991326)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 136905372803241) (lf 138550948364346)) (node (lf 10671595675) (lf 35738221912093) (lf 7986667575) (lf 10671595675)) (node (lf 811043) (lf 1908937) (lf 3309875) (lf 811043))) (node (node (lf 84122371432583) (lf 62125695688749) (lf 1843357) (lf 14362001443)) (node (lf 99516339626131) (lf 531455546046693398) (lf 131957301805228) (lf 16643981379)) (node (lf 18144022454295) (lf 9298023808194401697964) (lf 2072701) (lf 18144022454295)) (node (lf 30239724199943) (lf 13624729743) (lf 95667175669776) (lf 30239724199943))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 576514084926259232) (lf 105564793733166)) (node (lf 87421443301511) (lf 136901614297269) (lf 1990771) (lf 138553498501216)) (node (lf 53328528793629) (lf 576496490458316848) (lf 974959) (lf 53328528793629)) (node (lf 3825541159) (lf 16174948497) (lf 100065759117336) (lf 3825541159))) (node (node (lf 9731956871) (lf 100617462112403) (lf 4353927053985891008550) (lf 126456051843126)) (node (lf 1253401) (lf 67624059232283) (lf 136905641320629) (lf 136355548954736)) (node (lf 53330676293649) (lf 14430052551) (lf 3195139) (lf 53330676293649)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 100066027552796) (lf 90068884478223274941366282)))) (node (node (node (lf 2617368583) (lf 61026184060943) (lf 136354475983048) (lf 126454441230366)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 1117020816129196200) (lf 126456722931776)) (node (lf 10671579283) (lf 139101174472891) (lf 576527280676700216) (lf 10671579283)) (node (lf 1859747) (lf 1486229663507824650) (lf 3318163) (lf 1859747))) (node (node (lf 900812294652502150) (lf 62126769446959) (lf 16980385997) (lf 15435874339)) (node (lf 30238650343447) (lf 12282290327) (lf 7584210991) (lf 126458199326806)) (node (lf 423355959239458830) (lf 1581231) (lf 576529479968325692) (lf 423355959239458830)) (node (lf 100616656707719) (lf 13960265870) (lf 117657408552976) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 1859683) (lf 126455514972206)) (node (lf 118207768879239) (lf 106115288703129) (lf 4501537041969656250418) (lf 16241279077)) (node (lf 35736342749201) (lf 12953559217) (lf 8658067577) (lf 35736342749201)) (node (lf 11342766217) (lf 132506252353737) (lf 117657945423896) (lf 11342766217))) (node (node (lf 11745222795) (lf 133602810945683) (lf 127558852821158) (lf 136351656640566)) (node (lf 10268893321) (lf 549471593488007194) (lf 136355885498548) (lf 138555109113976)) (node (lf 123705863954577) (lf 15503909063) (lf 3293463) (lf 123705863954577)) (node (lf 837764100167843978) (lf 531476438915268630) (lf 123155772080156) (lf 837764100167843978)))) (node (node (node (lf 13355786375) (lf 495421800352890894) (lf 136354475868312) (lf 136350046027806)) (node (lf 12013707411) (lf 31339772796967) (lf 4501501008774590709802) (lf 136352327729216)) (node (lf 12550627467) (lf 139100906021037) (lf 16712016057) (lf 12550627467)) (node (lf 1482915) (lf 14027432139) (lf 3342709) (lf 1482915))) (node (node (lf 2885902347) (lf 62126769446929) (lf 6510338135) (lf 16107044899)) (node (lf 47830836371475) (lf 35737953558569) (lf 1974385) (lf 136353804124246)) (node (lf 10805829775) (lf 1532063) (lf 139104597409980) (lf 10805829775)) (node (lf 127005875298439) (lf 15101206733) (lf 131951059927056) (lf 127005875298439))) (node (node (lf 1171471) (lf 8855301943827497320592) (lf 15436898466) (lf 136351119769646)) (node (lf 100615985488007) (lf 136902151184553) (lf 134156727894194) (lf 133056342933606)) (node (lf 35736342732825) (lf 869298094524989600) (lf 8658034801) (lf 35736342732825)) (node (lf 15637815465) (lf 8855446076609772716176) (lf 131951596797976) (lf 15637815465))) (node (node (lf 6420178585566483398790) (lf 8929061901273753084066) (lf 1908841) (lf 117660227125306)) (node (lf 6789122479188201341064) (lf 1548349) (lf 8121147495) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 1035945575462789254) (lf 3260709) (lf 106113677861009)) (node (lf 11879686315) (lf 118211661586583) (lf 131951865233436) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 16711868617) (lf 95668115193886)) (node (lf 97316510998665) (lf 4094107701) (lf 136904835915977) (lf 131953878499386)) (node (lf 32437673615379) (lf 68723570860085) (lf 7986896951) (lf 32437673615379)) (node (lf 319523) (lf 1712329) (lf 3244331) (lf 319523))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 14094516378) (lf 12482723875)) (node (lf 14161436819) (lf 65424633258023) (lf 139104396091565) (lf 868419)) (node (lf 12684861581) (lf 139101174472861) (lf 8255332459) (lf 12684861581)) (node (lf 1368103) (lf 15906513101) (lf 85771570872336) (lf 1368103))) (node (node (lf 13624270987) (lf 106114751783057) (lf 53332622835744) (lf 16644333688)) (node (lf 87421443301523) (lf 66524816023593) (lf 132506990543024) (lf 131956428636256)) (node (lf 18144022470681) (lf 1581121) (lf 1007735) (lf 18144022470681)) (node (lf 8486322024707295297670) (lf 14027399313) (lf 86871619387416) (lf 8486322024707295297670))) (node (node (lf 87420906365067) (lf 63225878470707) (lf 4353927054535982596166) (lf 117659958689846)) (node (lf 7896026205551489900690) (lf 1531963) (lf 68727329415253) (lf 16643981418)) (node (lf 35736342700049) (lf 1679561) (lf 8657838145) (lf 35736342700049)) (node (lf 58827831877675) (lf 133605092909203) (lf 10469269532) (lf 58827831877675)))) (node (node (node (lf 1335443) (lf 1433647) (lf 15101141145) (lf 10603749406)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 132506789159081) (lf 12885450816)) (node (lf 10537361555) (lf 68723839311901) (lf 2039929) (lf 10537361555)) (node (lf 1368227) (lf 1646729) (lf 3350935) (lf 1368227))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 2072781) (lf 14362632278)) (node (lf 99516339658901) (lf 531455546046595094) (lf 138554371571884) (lf 16912449603)) (node (lf 17044242358287) (lf 9298010295745849426076) (lf 576529479968391276) (lf 17044242358287)) (node (lf 56628540203047) (lf 13960298694) (lf 100065222246416) (lf 56628540203047))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 70375254392864) (lf 11677491246)) (node (lf 100615985504407) (lf 106115288719513) (lf 64329148424243) (lf 15435874405)) (node (lf 18144022437905) (lf 576496490458316832) (lf 974943) (lf 18144022437905)) (node (lf 3825606697) (lf 132506252353741) (lf 102264782405656) (lf 3825606697))) (node (node (lf 10671497359) (lf 133602945179827) (lf 128108608643271) (lf 12214681654)) (node (lf 31338296188951) (lf 549472143847866410) (lf 139104664576181) (lf 138554572243056)) (node (lf 88521357631641) (lf 15503794375) (lf 3293443) (lf 88521357631641)) (node (lf 102815948431499) (lf 1761367) (lf 102265050841116) (lf 102815948431499)))) (node (node (node (lf 2617434119) (lf 495422350444281894) (lf 123159665246360) (lf 10604068894)) (node (lf 1812127763) (lf 16443154581) (lf 1117024664621220008) (lf 12885770304)) (node (lf 10671579275) (lf 103916399665309) (lf 576527280676601912) (lf 10671579275)) (node (lf 10773348927599370633250) (lf 1679563) (lf 3162467) (lf 10773348927599370633250))) (node (node (lf 1138699) (lf 62125695688721) (lf 15101173917) (lf 15436374118)) (node (lf 47830836387863) (lf 828762948696850582) (lf 7449960551) (lf 14362165334)) (node (lf 423355959239426062) (lf 1581215) (lf 16980549869) (lf 423355959239426062)) (node (lf 127005875314855) (lf 13557612686) (lf 123154966773776) (lf 127005875314855))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 63229100089443) (lf 11677810734)) (node (lf 118209782161559) (lf 136902151184565) (lf 134706483716275) (lf 16643981413)) (node (lf 53328528793617) (lf 12953559201) (lf 8658067569) (lf 53328528793617)) (node (lf 15637749927) (lf 123709085524113) (lf 123155503644696) (lf 15637749927))) (node (node (lf 10671480967) (lf 133602945163411) (lf 1044962122311188646) (lf 138550679928886)) (node (lf 101715094446217) (lf 12685107379) (lf 138554908754100) (lf 101715094446217)) (node (lf 88521223381137) (lf 14430036103) (lf 3178789) (lf 88521223381137)) (node (lf 1417261) (lf 4353854987594686316566) (lf 10469810204) (lf 1417261)))) (node (node (node (lf 10134610055) (lf 11879702695) (lf 1728715) (lf 138549069316126)) (node (lf 10403111059) (lf 31339772796951) (lf 1941613) (lf 138551351017536)) (node (lf 86322065875085) (lf 106115557138589) (lf 136905574121656) (lf 86322065875085)) (node (lf 1417385) (lf 1679563) (lf 3252619) (lf 1417385))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 6510338079) (lf 16107462768)) (node (lf 30238650327047) (lf 35737953558553) (lf 62129856716849) (lf 138552827412566)) (node (lf 10671579287) (lf 1499311) (lf 1056891) (lf 10671579287)) (node (lf 6715398561535624495238) (lf 16174948557) (lf 133050571571216) (lf 6715398561535624495238))) (node (node (lf 17043571204103) (lf 8855301943827497287824) (lf 16242204834) (lf 138550143057966)) (node (lf 118208171532423) (lf 136902151184537) (lf 134156727763122) (lf 136354877866086)) (node (lf 53328528777241) (lf 581699) (lf 8658034785) (lf 53328528777241)) (node (lf 12416524425) (lf 1728595) (lf 133051108442136) (lf 12416524425))) (node (node (lf 1187857) (lf 8929061900174174208146) (lf 66528037642343) (lf 123157785346106)) (node (lf 1269787) (lf 35738222026805) (lf 8121147479) (lf 1269787)) (node (lf 123708011454617) (lf 14027399367) (lf 3309861) (lf 123708011454617)) (node (lf 12684992683) (lf 118211594469526) (lf 133051376877596) (lf 12684992683))))) (node (node (node (node (lf 1335431) (lf 12684992653) (lf 14430052505) (lf 100066161770526)) (node (lf 114910844559501) (lf 12416622771) (lf 136904835915945) (lf 133053390143546)) (node (lf 32437673615371) (lf 68723570860077) (lf 7986798679) (lf 32437673615371)) (node (lf 352291) (lf 15638077641) (lf 3211569) (lf 352291))) (node (node (lf 13356032135) (lf 1450033) (lf 1843405) (lf 12483584058)) (node (lf 7748434236364146507923) (lf 252231819058266134) (lf 132507057627309) (lf 16107044931)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 8255332411) (lf 6936696433977169445004)) (node (lf 30239724216359) (lf 1941709) (lf 86871082516496) (lf 30239724216359))) (node (node (lf 13624369291) (lf 132504104607919) (lf 70375254507552) (lf 16912769148)) (node (lf 100615582834835) (lf 66524816023577) (lf 132506722107568) (lf 133055940280416)) (node (lf 18144022470673) (lf 35738222010417) (lf 1007727) (lf 18144022470673)) (node (lf 1384489) (lf 16175079633) (lf 10939990040) (lf 1384489))) (node (node (lf 9731956875) (lf 92487031301390908245950482) (lf 4353927054535982596134) (lf 123157516910646)) (node (lf 7896026205551489900678) (lf 33539064422427) (lf 112434676557187076642734132) (lf 16912449642)) (node (lf 53328528744465) (lf 1671368) (lf 3162371) (lf 53328528744465)) (node (lf 58827831894059) (lf 16309182611) (lf 10940022812) (lf 58827831894059)))) (node (node (node (lf 89070240874630) (lf 26941189349415) (lf 16711950489) (lf 117658348077086)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 136904835670185) (lf 117660629778496)) (node (lf 10537361547) (lf 106115557187757) (lf 66528440393785) (lf 10537361547)) (node (lf 1400995) (lf 15638012041) (lf 3342667) (lf 1400995))) (node (node (lf 110511187435657) (lf 62125695688745) (lf 1679517) (lf 15033172003)) (node (lf 98966516703378) (lf 531454995955236886) (lf 7584211051) (lf 123159664394326)) (node (lf 52228882915351) (lf 1581243) (lf 4722929499901061333052) (lf 52228882915351)) (node (lf 56628003266567) (lf 114362766901390) (lf 102264245534736) (lf 56628003266567))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 1843409) (lf 117659421818926)) (node (lf 118208171548823) (lf 136902151184567) (lf 4501537042520553046098) (lf 868453)) (node (lf 35736342749209) (lf 576496490458251296) (lf 909407) (lf 35736342749209)) (node (lf 11879653543) (lf 123709085556881) (lf 105563317338136) (lf 11879653543))) (node (node (lf 11745239183) (lf 102816485367955) (lf 128108608413863) (lf 131953610063926)) (node (lf 84122774184073) (lf 549472143847866394) (lf 139104933028021) (lf 136355683172466)) (node (lf 88521357598865) (lf 13490512007) (lf 3326211) (lf 88521357598865)) (node (lf 837765199746654370) (lf 531476438915366982) (lf 105563585773596) (lf 837765199746654370)))) (node (node (node (lf 9597689991) (lf 495422350444281870) (lf 136354475983000) (lf 131951999451166)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 4501501009324950700106) (lf 131954281152576)) (node (lf 12550660251) (lf 139100906021045) (lf 16712114409) (lf 12550660251)) (node (lf 1384611) (lf 13758980235) (lf 3342691) (lf 1384611))) (node (node (lf 1812062219) (lf 35737416605713) (lf 16980385949) (lf 868387)) (node (lf 47832447000599) (lf 1515577) (lf 7449960495) (lf 131955757547606)) (node (lf 10805829787) (lf 1532087) (lf 139104664527037) (lf 10805829787)) (node (lf 127005875364007) (lf 1712209) (lf 126453501706256) (lf 127005875364007))) (node (node (lf 112711552868493) (lf 132504104607889) (lf 106993846205060452603936802) (lf 131953073193006)) (node (lf 118208171532435) (lf 136901614280857) (lf 133605898215603) (lf 15435907174)) (node (lf 53330676293663) (lf 12953526449) (lf 8658067553) (lf 53330676293663)) (node (lf 12416589993) (lf 132505178546321) (lf 126454038577176) (lf 12416589993))) (node (node (lf 11745222791) (lf 133603213598867) (lf 127558852591782) (lf 105565599039546)) (node (lf 12416393365) (lf 12550824091) (lf 138555110105268) (lf 12416393365)) (node (lf 106113677893785) (lf 15503777927) (lf 3195173) (lf 106113677893785)) (node (lf 3288703019) (lf 14430134471) (lf 126454307012636) (lf 3288703019)))) (node (node (node (lf 11208351879) (lf 97318524477583) (lf 1728667) (lf 11678277678)) (node (lf 12013723795) (lf 31339772698647) (lf 68727060930667) (lf 14362001475)) (node (lf 103914386186389) (lf 139101174472885) (lf 8389615731) (lf 103914386186389)) (node (lf 1482921) (lf 15906480331) (lf 3187075) (lf 1482921))) (node (node (lf 9597722763) (lf 132503030849709) (lf 6376054815) (lf 16241279011)) (node (lf 47830836371463) (lf 66524816023607) (lf 132507057856689) (lf 15033213024)) (node (lf 10671546511) (lf 1499295) (lf 1056887) (lf 10671546511)) (node (lf 8486322024707362447522) (lf 14027432081) (lf 136349106503696) (lf 8486322024707362447522))) (node (node (lf 25840603766799) (lf 1466419) (lf 827491) (lf 102266795671606)) (node (lf 118209782210711) (lf 136901614182553) (lf 133605831098546) (lf 138553901154406)) (node (lf 35736342732817) (lf 614467) (lf 8658034753) (lf 35736342732817)) (node (lf 15637749897) (lf 12470386349580669698066) (lf 136349643374616) (lf 15637749897))) (node (node (lf 79724190736521) (lf 8929061901273685835922) (lf 136905372803303) (lf 12483076154)) (node (lf 17044376608787) (lf 35738222026797) (lf 8121147447) (lf 17044376608787)) (node (lf 123708011454609) (lf 1646791) (lf 3326245) (lf 123708011454609)) (node (lf 15906218155) (lf 15101255881) (lf 136349911810076) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd62da82350ca1 0x1bde11a823b0c95 0x1bdc2d582330b61 0x1be61c283668def) (w 0x1bee1da837d0761 0x194a37ec4fb08c9 0x195a37fc6d90966 0x1bfe37f84b10972)) (q (w 0xd42380c05f042d 0x6b423547038462 0x1c16203836688d7 0x1c1e23e84fb0a21) (w 0x1c260ab843d0895 0x1c2e36c83b90b6d 0x1252386c2bf0551 0xe6c37c470f83aa))) (q (q (w 0xf141b347118766 0xd9a38ac3bf0e27 0xda41f74717872e 0x1c6e0d682148e33) (w 0xd4238ec3b70895 0xc042fd471f8466 0x1c8e1b483b28e43 0x1c961dc81670895)) (q (w 0x1aca393c7150759 0x1b62394c4fb09fa 0x1aea395c4af096a 0x1ca639486dd0a0e) (w 0x1cb632d84fd0c9d 0x1cbe27e850b0ce5 0x1cbc35d84ff0cc9 0x1cce38883b48e63)))) (q (q (q (w 0x1cd627d84ff0cd5 0x1cd433985090db9 0x1cde0f382168e6b 0x16d239cc6050c12) (w 0x3a39dc15702a6 0xeca39ec19104ee 0x167c2c4473f8792 0x99e0ca82670aea)) (q (w 0x8522c4c3030695 0x11f423447418466 0x1d0e23e851488d3 0xdf43a2c3bd06cd) (w 0xba6174821a8e8f 0x14ea3a4c0b30269 0x1a720fec1fd03fe 0x13723a5c6910852))) (q (q (w 0xccc302474d89d2 0x18b4007474f866a 0x19dc2b2867c8ea3 0x1d562ac86ca8ea7) (w 0x3a3abc647001d 0x18c400747598c52 0x189e313800e8eb7 0xeb23aec3c106cd)) (q (w 0x109c3ae475f86e6 0x1d8621983668ebb 0x1c43ad4763881a 0x18b4038800e8ecb) (w 0x19423b2c7650876 0x10ec347476780f2 0x1e432747698d22 0x19423b3c7670876))))) (q (q (q (q (w 0x1af23b5c64f0876 0x1a3a3b6c61d087e 0x3a3b7c60b087e 0x1bca3b8c113022a) (w 0x3a23b9c6bd09fa 0x142c3304775813a 0x142c30747778d1e 0x188c00747798c0e)) (q (w 0x199415f86ba8c47 0x142c33a477b8d1e 0x1dfe21683668efb 0x1b223c0c4b30431) (w 0x1e0e3338691057e 0x68a316c62d0345 0x13f434446478c8e 0x13f430d47858cf6))) (q (q (w 0x13fc30d47878c1e 0x15c42bf47898c0e 0x10ec3084571832a 0xfec1da457f887e) (w 0x19f421d867a87f7 0x1e3603887588f17 0x1e3e34d84f90d31 0x1e4633084ff0d35)) (q (w 0x1e4e33384ff0d91 0x1e5634785030d31 0x18723cbc4e909b5 0x154c34d47998aa6) (w 0x158c34d479b8ab2 0x11fc359479d8ab6 0x154c364479f8d6e 0x157430d47a18aae)))) (q (q (q (w 0x158436447a38c22 0x128c26247a58ab6 0x1a442ae869a8f4f 0x15942af86c88f53) (w 0x157433947a98f52 0x10fc32747ab8cce 0x11403d47ad8c0a 0xd9a3d7c3b3075a)) (q (w 0x12bc30a47b1873a 0x6dc23b47b38c2e 0xc0c1808600836f 0x1ede28f85508f6b) (w 0x1ee634083010bed 0x1eee30d843f0d75 0x183a30fc61f001d 0x15fe2bf86af087a))) (q (q (w 0x1ef6360843d0c25 0x1efe30c84550c29 0x10f436384550d85 0x10f430147c18f7e) (w 0x157436e46318c62 0x6340e047c38d82 0x73c0ea84c68383 0x130c1c384928f8b)) (q (w 0x12c437047c7898a 0x140435c47c9896a 0x4042fb47cb8a0e 0x1baa3e6c6810c26) (w 0x1e963d286c50aba 0xe143e7c38b098d 0xe141cd83da8fa3 0x195a3e9c3b3076a)))))) (q (q (q (q (q (w 0x19523eac6e1096e 0x1f563ea84b3095e 0x19443ebc4b70d85 0x1f6e27185128fb3) (w 0xbc23eec3770765 0x1f8618487df83ce 0xb8e0ce81a105c5 0xbba3f1c5430e05)) (q (w 0xe9425647e584ca 0x9621d2c4c70986 0x7440df47e783ae 0x1fa61ba8028837f) (w 0x3a3f5c16b0fc5 0xeca3f6c0dd01ae 0x150c3a147ef876e 0x1fc60f3821a8e87))) (q (q (w 0x167c2b347f38a9e 0x1fd60ca80010aea 0x3ea3fbc4e30c35 0xafc34a47f98106) (w 0x1fdc30e47fb8dca 0x153c11882168fef 0x15a42b380008ffb 0x15a61be837a8acf)) (q (w 0x144a3ffc4550931 0x127c29948018582 0x201601283b29007 0xbb2403c4e10a5d) (w 0x44c3ad480984ca 0x203616082ac9017 0xec2407c2bd0559 0xd3a2b4c3b50ad2)))) (q (q (q (w 0x97c1554811844e 0x20560d282ac9027 0x177a40bc22706a1 0x196a40cc2bd057e) (w 0xd9a40dc68903ce 0xaf42e9481d8786 0x6b410c481f8ed2 0x208e15f83509043)) (q (w 0x150c412c3010699 0x20a613282a8904f 0x20ae2e2843d0ba9 0x85a416c2bf0c15) (w 0x10f4303482f80b6 0x18c400748318cce 0x20ce05982aa8c63 0x99415548358582))) (q (q (w 0x1fce0d687f2906f 0x20e6328843d0c09 0x20ee361843d0c29 0xeca41ec2510111) (w 0x5bc2d9483f8786 0x210e1dc844c9083 0x21162a785490935 0x187a423c2fb069d)) (q (w 0x1452424c07500f2 0xe34049484b88f6 0x1dbc03c864a909b 0x195c11885ba909f) (w 0x214e106823310a3 0x1d0a428c6f710a1 0xf041d647438a9a 0x21563b4842706ce))))) (q (q (q (q (w 0xd9a42bc1e70429 0x215442cc42706fe 0x1bdc42b48558ed2 0x216e160869a90af) (w 0xf241e388570d2d 0xd041d986770c96 0x6942a780270676 0x215e34a876f0ed2)) (q (w 0xf0442ec36d0765 0xcfc1a081c506ce 0x1da43148857072a 0x21121e0c8550ede) (w 0x7540f3847108a6 0xcec0e281bd0cee 0x1d442783ab067e 0x1dbc31483c100f2))) (q (q (w 0x71642a83910d2a 0xff41e0c36b06cd 0x215e1ff8366908b 0xed242fc3e10849) (w 0x109c1b3486186e6 0x21961d6836b10c7 0x2192433c0410761 0x109c42248698eba)) (q (w 0x21b618485ee90d7 0x21be011802707f9 0x109237cc3a30df1 0x10f4305886f0ee2) (w 0x18a43ae88718d22 0x18a44384873838a 0x7144398865038a 0x21c61b583ac90cb)))) (q (q (q (w 0x7123c6c0750f19 0xe8c1e0486990d2 0xf8c3c683b1076a 0x21a4348843d0c16) (w 0x1ec2432c1c510ca 0x21940e2886986d6 0x21d63d8886490e7 0xffc305843d0d21)) (q (w 0x21d41f183fd01ae 0x1140078873038a 0xeca0e2c62910ca 0x21964398875070a) (w 0x7c43241c5838a 0x76c24941c5838a 0xff2432c4c1098a 0xe343f4487386ea))) (q (q (w 0xe641f183670eb2 0xe540e28845072a 0x2dc2a6880c8fd3 0x21d61e384c4908b) (w 0x50243bc40b06cd 0x1fa43b4876f08a2 0x6b442244518842 0xcfc23b86610d26)) (q (w 0x103420585cf0d36 0x1a3c3b7884f0716 0xeac0e2836710ae 0x1e320e2c39508a2) (w 0x1e3621e860b07c6 0x7143b4869107fa 0xeb20e2c4510756 0x1fa60e284518df2))))))) (q (q (q (q (q (q (w 0x1fa2422c42710ad 0x67412d484f90b2 0x1e34212425b84ba 0xdd43b886f90762) (w 0x714314843d0c16 0x213c3b487e90d22 0xe6403883fa838b 0x10f430586290fda)) (q (w 0x45421281c50d22 0x10f430587ed0732 0x9760e286290d22 0x9721fdc1ad08cd) (w 0xa1c170425d908a 0xdfc09f83b28c53 0xd9c3ae876f038a 0x71612e8769072a))) (q (q (w 0x7160e2825d10a9 0x3a12ec54f0e6d 0x138428945c78b8e 0x98c3fa476989ba) (w 0x65c007476f84c2 0x1dc61e98366832f 0x14c23c6c2350431 0x6b415747e989c2)) (q (w 0x1fa63f484dc8fdb 0x1a72018c03106cd 0x112a427c5570aca 0xc041a748558772) (w 0x152429e844690b3 0x21ee1bf83fc90f3 0x192443ec05f0b59 0x217c07e813090ff)))) (q (q (q (w 0x220e1ce84249103 0x1542442c30305dd 0xdf423b488789f2 0x157c1a64889870e) (w 0x22361d384ac9117 0x125a447c2530985 0x224629084af093e 0x224e00d83830065)) (q (w 0xd9a44ac47f098d 0xf343b84897881a 0x1304102888c8ee3 0x129c1b34899898e) (w 0x4c244dc7d10986 0x51c2e1489d8202 0x5c019489f8b46 0xff200bc093011e))) (q (q (w 0x7c3d748a186e6 0x11c43348a38766 0x229627d855090cf 0xfca453c06d0765) (w 0x30409848a98182 0x119623d84649157 0x1542456c14b0bd1 0x1c1c32b48af8a46)) (q (w 0x1bfc23e86fc8e0f 0x192a37ec6530cae 0x55422548b18e9e 0x1c1e38386529167) (w 0x22d61d880210759 0x154245bc3b70885 0x1b430248b98aaa 0x22d41bd48bb8b56))))) (q (q (q (q (w 0xcc432548bd875a 0x230618182ec917f 0x136a461c1570c09 0x11e2462c4eb04da) (w 0x1c3c23c48c786ee 0x5ac458470f88e2 0x2cc09848c982aa 0x233646485aa9197)) (q (w 0x233e270845309b1 0x136426f828d09ed 0x13ec2ad851091a3 0x5a4458447d88fa) (w 0x172422388b182a2 0x22ea46ac40911a7 0xaaa45dc15702d6 0x46c21248d78182))) (q (q (w 0x236e45d83b091b3 0x4c246ec0c10c91 0x11fc26048df8296 0x238e15e835091c3) (w 0x9f222dc19308b5 0x6340de427d8322 0x11760c9845c837b 0x7ca0f7c18f03dd)) (q (w 0x63c0f841f3831e 0x70e0c681c283e3 0x9ea13fc19104fd 0x64413c427b8322) (w 0x21461a2885084f3 0x6fa424c0711091 0x61c0f541bf831a 0x23962b2870883d7)))) (q (q (q (w 0x139a1c9c35f0725 0x624134446188c2 0xf7e1b083de84d3 0x11620d8c1850361) (w 0x62c22b44598316 0x139e3b3857e88af 0x1c923b2c7650afd 0x158442a47258ac2)) (q (w 0x99e0c482668ecf 0x111a3f0c5230fc1 0x148c44248e78aca 0x22a628588a8910b) (w 0x1542474c5590f6d 0x158442148eb8a16 0x15b62b6800091db 0x22b7c56f0001))) (q (q (w 0x15d40ca40018ad6 0x15d62bb81948ad7 0x6522bbc5790329 0x15f40ca45798af6) (w 0x15ee2cf8594832b 0x22bec59f0b01 0x16842ba40018b42 0x15de2ce85768aeb)) (q (w 0x15ca2bcc5990af1 0x164c2b645738b26 0x15be2c6856e8adb 0x3a0c6c18d001d) (w 0x64c007419b8336 0x63e0c7800e8327 0x3a0c8c191001d 0x180c00741998332)))))) (q (q (q (q (q (w 0x163631a800e8b03 0x3a2c9c641001d 0x179c00745958c7a 0x1676322800e8b33) (w 0x3a2cfc639001d 0x1c0d1400f8b52 0x2e00581a2800f 0x1162006c00d0345)) (q (w 0xd8c22b41a386c6 0x68e22f81a288af 0x162222bc45f08ad 0x13fc38644598ab2) (w 0x168621f88aa8b13 0x22a22d4c4b30e81 0x151c17445e7887e 0x180e1ee83ee85d3))) (q (q (w 0x131a31ac4b50aa1 0x12b4102819d0926 0x2c00381908c73 0x1906181834e8c7b) (w 0x22f22c5c56d0b15 0x14842a84645872a 0x1d063ea85508e1b 0x130426382050959)) (q (w 0x22ae163834c9153 0x11da477c4531121 0x10c0f848f19146 0x205e40b84c491e7) (w 0x2c00680070c3d 0x23de058814091eb 0x226247cc4ff0aa1 0x204426348fb88fe)))) (q (q (q (w 0x30409a48fd88fe 0x2406294855091ff 0x23763a7833111b9 0x240e06c80e10c3d) (w 0xec2482c2fb1115 0x242602d8907872a 0x23d2485c5210e81 0x632486c2d505b6)) (q (w 0x13e43ed490f803e 0x2446271847c8fb7 0x125a489c05b0e45 0x14942a8449788aa) (w 0x2d40a28130922b 0x24662938550922f 0x154248dc3031115 0xff248ec64f0a06))) (q (q (w 0x58c473491f8042 0x23d418f864b1243 0x13142f484830402 0x14ec1d184390982) (w 0x10e41b349238946 0x249612788f48873 0x1302296c4e30a59 0x130a1bec38106fa)) (q (w 0x131a1c3c4c5070e 0x13b426d492784ae 0x22a136c26d1253 0x120c492492b8742) (w 0x24b60ab834c924b 0x120443d82b308ed 0xdc43bf42b386e2 0x42c0348140925f))))) (q (q (q (q (w 0xe0423949318196 0x1240f8493388f2 0x14d426c493583fe 0x237e08088de926f) (w 0x22a249cc0a9014d 0xe2c44c493b8716 0xd9424088a8927b 0x25062088366927f)) (q (w 0x10bc1b34943885e 0x1c7638e88fc928b 0x7ae2bb858503d5 0x15de45884090b91) (w 0x11cc23880270379 0x23f624483668b0b 0x11c24a3c40506cd 0xb2c28e4949890a))) (q (q (w 0x5a4473494b89de 0x253e473864a929b 0x1c724a8c3e709bd 0xe1449f49538606) (w 0x255e1d1836692ab 0x1372386c70d0ca9 0x251a4acc4eb04e2 0x129429d495b885a)) (q (w 0x247646a891c92bb 0x257e32e86590a3e 0x12d43ea847f0ca5 0x10bc45649618caa) (w 0x19444b0891c915b 0x247632c865d0a3e 0x192c3a788ad06cd 0xdfc456c4471176)))) (q (q (q (w 0x11c24b0c3ad0762 0xe7c4b0496386e6 0x257c3ea84c11152 0x1f5432989550e8a) (w 0x247432a895f096a 0xdfc45e47458ca2 0x10443bf48bd875a 0x1d1432888d3123b)) (q (w 0x8f42ba85868e8b 0x1ac033861e847b 0x161e29286348aeb 0x234a055c0ab052d) (w 0x10c1d8495f8e0a 0xec41b688ac8087 0x147c29648ad875a 0x22ec45f81bc8a5b))) (q (q (w 0x11c41d981d5003e 0xd9a45fc44708f2 0xe5445f896186da 0x194445b845d115a) (w 0x22fe1ca8704915b 0x149445686350ca5 0x1d1432d84f90caa 0xc7c47a46358cb2)) (q (w 0x10c42f447458646 0xcfc461864a8bd3 0x7c0de48ad8662 0x192428587409187) (w 0x193c32a8521115a 0x194432e84470aee 0x235432d45778cb6 0x52c2f447418ca2)))))))) (q (q (q (q (q (q (q (w 0x22b61b6877e8bd3 0x17a4302806d0766 0xee42d583b7088e 0x259e32b89658886) (w 0x15d420e8719075d 0x136426d83dd014a 0x259c329845b0a0e 0x110c1db83b90b56)) (q (w 0x15dc27487410c9e 0x195c31a86510cb6 0x181445888808aef 0x240c06f85c90732) (w 0x192206ac0b101aa 0x1f5429080d511f2 0x19441f088a10caa 0x35632e85770c6a))) (q (q (w 0x1956396890b0ca9 0x15dc32e850d01aa 0x1bfc27d870c81ab 0x15dc32e80d50ca6) (w 0x1c361c5870e81ab 0x17a603685e90c09 0x35432b89650ca1 0x17a445f83b08c0b)) (q (w 0xedc1dc85c90b56 0x195c22384431162 0x1c1c46786fc8e1f 0x17a41d983690c06) (w 0x110c1db83b90b56 0x194c27d8657088e 0x354302870f0c9e 0x35631a86510aee)))) (q (q (q (w 0x1d7c2bbc39f0981 0x19422f4c3bd08fe 0xe7c46d4603888e 0x249c1b384c10c96) (w 0x180c46485ab0796 0x35423f865112aa 0xf2c32283668c0b 0x23242e485ab0822)) (q (w 0x194e46a84471162 0x194a37ec3bd1039 0x181606a86510c0a 0xd9c1e184891151) (w 0x1c1e1e188708ca7 0x253a302c6050cb5 0x22c4262853b06a6 0x251c2e483bd0946))) (q (q (w 0x248c322470f8812 0x1044469471986ca 0x1d060eb84c68e5b 0x13a4387871906cd) (w 0x196c302872d116e 0x181606a86350ca2 0x2342387c3950ebd 0x18d4387845b07c2)) (q (w 0x19444af86050a1a 0x2332396c651116e 0xecc45d864b124e 0x104c40ec37f0716) (w 0x143406a86510c06 0x194445b872d0c0a 0x18e61cf86388c07 0x22a2396c28904f1))))) (q (q (q (q (w 0x18e443245778aee 0x2206241888e8c73 0xff245bc4a306cd 0xecc2ba83e50192) (w 0x22ee45b88648aeb 0x15d61e5857506e6 0x131443284ed1249 0xf2c25187190982)) (q (w 0x17242d5857506ce 0x143422388b11192 0xf0c40e84468aeb 0x35430286030aea) (w 0x258a06ac6350ca2 0xddc1da457588fe 0x180e0dd88c68b57 0x18160dd837708ed))) (q (q (w 0x18d6051809d1141 0x2522386c70d08e1 0x73c0de471986da 0x121c168851c903b) (w 0x22c61b783b290cb 0x49a464c7290aa1 0x24ec1b348cd863a 0x102c1ff86550eba)) (q (w 0x35443183650cba 0x14ea06ac0d50852 0x145c1b38745074e 0x147232ac38b0916) (w 0x94c48688f509de 0x102c3b04745849a 0xd9c1d384c0919f 0x2356213887691a7)))) (q (q (q (w 0x1f4246dc5570ca2 0x195c3bf86550e8a 0x19742b285610c96 0x195421486508cab) (w 0x195606a88db0cba 0x154c32884290cb9 0x35432a865b0aba 0x1956102853a81ab)) (q (w 0x76e1c581db0929 0xf8c1fe83ab0849 0x196e16386728caf 0x21cc1ba84230769) (w 0x19761ba87328847 0x197a3a2c43b0895 0x148440148db8a46 0x240e119834e9007))) (q (q (w 0x242e08281070add 0x2436114822d0ad5 0x1e9a491c43506cd 0x140448c47a787a2) (w 0x3400586229233 0x19ac10e8476924b 0x1f4425b84b50c92 0x249e1bf838b0cda)) (q (w 0x87e00f821f1039 0x19b425789270cdd 0x3241f288a0903b 0x1312493c41b0826) (w 0xd9c1cf89498442 0x192440e83ad0766 0x19b4257866f096e 0x24960038924929f)))))) (q (q (q (q (q (w 0x19024afc3410c0d 0x150445949658462 0xf1c33383b70a9e 0x12bc33783cb0b5a) (w 0x19244af866d129e 0xec2459c66d096e 0x259e039894f8df2 0x25a633784af0cd9)) (q (w 0xd9a4b3c39912cd 0x104a4b5c427103a 0x25ac37c877f11f6 0xdcc257866f103a) (w 0x22cc33684b50cd6 0x22ce1db88e4903b 0x225a4b5c0790765 0x764449496d886a))) (q (q (w 0x24920ecc08b011e 0x5a4b7c321063a 0x25c604981df071e 0x188a0e1c1d50385) (w 0x25424b9c06b00ce 0x136a4bac6230e7a 0x188a4bbc27109d6 0x24924bcc09d10ce)) (q (w 0xbba4bdc2d305b2 0x1fa4363497d8a92 0x1b2c184897d04ca 0x3f42a485430efe) (w 0x2741fe836b0142 0x4342f9857f07c6 0x1fa641881190cfa 0x12624bec1610bc5)))) (q (q (q (w 0x19c1d8497f83ce 0x1ac1d749818e2a 0x1f8441d498386ea 0x46408686090bc6) (w 0x20e430e842501fa 0xec41b5806f0efe 0x15fc38a83e3075a 0x26144c08630930b)) (q (w 0x260638a857f1306 0x26161ba806b0765 0x1c541ca83c10765 0x13da4c3c9810afe) (w 0x11740de84dd033e 0x1ec24c4c47108ee 0x260438a83951276 0x7c429c82f89317))) (q (q (w 0x95c12784c10686 0x262c3bf87d10716 0xff404e809f01b2 0xf8c4c383ab00de) (w 0x1c542bf89850c62 0x126a4c3c9810732 0x1ef24c5c70d08a6 0x18240f3898b0fe6)) (q (w 0x20e438f81c5065e 0x150c1d9805b00de 0xe4438a85490a9e 0x251c4c386171076) (w 0x5744c083950afe 0x184416084310bc6 0xe542bf89470c36 0x38431847f39302))))) (q (q (q (q (w 0x20c24c5c57f01b2 0x101c415898b0fe6 0xdac4c0839907fa 0x261431847f38afe) (w 0x15fc3f983e3131b 0xd9c4c083990e2a 0x15fa3f9c981072a 0xf064c083950782)) (q (w 0x186c48884df0c31 0xf8c1fe8947013e 0x15fc231845b131a 0x26041cc83950e2a) (w 0x1fcc30e89870c2e 0xe2c4c449118782 0x27c386845d124e 0xf8c1fe89471316))) (q (q (w 0x26141d9863100de 0x24443de49278afe 0x261c3f983c1124e 0x1c544c083950732) (w 0x251c49d86388783 0x185c37c83ad0afe 0x262c41882c10e86 0x251c30d83fd08c6)) (q (w 0x1fce2bf87051056 0x1fcc488c39908a1 0x1fcc1ca84508fe7 0x200c4a486168fe7) (w 0x150c08c86090612 0x178c37c883b0c3a 0x15fc3f9836b128a 0xd9c03d83a7084a)))) (q (q (q (w 0xdac1e086f90762 0x15fc3f983750c62 0x109437c88669007 0x15fc3f988691006) (w 0x133e3fb84ce8fe7 0xeb2401c5490a9a 0x119444c48698786 0x15342a783690e8e)) (q (w 0x15fc3f983e10f82 0xe5432984ce88cb 0x1bf42a4854d075a 0x1f0430c83dd08ca) (w 0x11962bf87f307c2 0x133e2bf83a3128d 0x133c44883910759 0x185c41d861d1006))) (q (q (w 0xf8430c87c108ca 0xfdc3f983dd0afe 0x1dfa232c57f0fe6 0x1194267c45106d6) (w 0x1eba3a3c41d0afe 0xf0c43d83b3003a 0xf042bf877f06d6 0x1d1e106874708ca)) (q (w 0x10c42f181610899 0x150c3a386170772 0x11941e085a70c22 0x23b43e88616889b) (w 0x1dfc1b587330442 0x20e419981c502d6 0x18442bf8465089a 0x228a226c3c10b4e))))))) (q (q (q (q (q (q (w 0xe2c39984770446 0xdcc1e0877f0df2 0x88e2bf844d0c26 0x14421e0c6f90ebd) (w 0x11ec4a3861b0fee 0x150c30c845d08e2 0x113430983730a9a 0x88e1ca82230afe)) (q (w 0xb041c5881508ed 0x186c415883106ce 0x251c38280b11316 0xe6411183e11142) (w 0x184c1b9854d072a 0x15fa111c57f089a 0x113430982230782 0x113640a84788447))) (q (q (w 0x13844a388010d91 0x150c42f84dd072a 0x18d44c588310a9a 0x18c4064882b013e) (w 0xdcc4888733003a 0x15fc4508223087a 0x14461ca83c088cb 0x1174238838b06ce)) (q (w 0x11962bf837308ca 0x99441c83390cf9 0x153415682ab035a 0xb0405884650f7a) (w 0x262c41889470d92 0x1c1441583fd1222 0x88c21e8451072a 0x88c21e86c70afe)))) (q (q (q (w 0x27c00e81908e8f 0x24443a384df0e66 0x11942bf83fd08b6 0x1d1e0f3849a88cb) (w 0x8fe0ce823f0f8d 0x1b2c3f0833d1071 0x17cc07e877f1076 0x46433e87e9128a)) (q (w 0xdd41d188670c62 0xdac1b38395084a 0x15fc111843d08ca 0x1f1e033863088cb) (w 0xda4039846b1071 0x22d41d683b10c62 0x1ef41f1854d0a9e 0x15fc232841d0ebe))) (q (q (w 0xf8c03587c68c63 0x1ff23e3c57f08ca 0xcc433e81c503ce 0x1f1c2da843d066e) (w 0x18c4418883b00b6 0x1d7c3de83e10f82 0x10f42bf8465083a 0x10741d888390446)) (q (w 0x18c4418833d08ca 0x1d7c3de83e10f82 0x1be42bf8465083a 0x150c15e834c8447) (w 0xaaa2bfc30108cb 0x27c0c84631857a 0x136414682788f7b 0x203c0e247c189be))))) (q (q (q (q (w 0x1fa61f084de8f8f 0xf8426c828d09bd 0x7e60fc87f48fe7 0xf843f9827909bd) (w 0x18c62a686308fe7 0xd9a3fbc23b0c81 0xd0411147fd9106 0x11e40ea81bc9003)) (q (w 0x79c36141d588e2 0x88a407c2f11007 0x57c42c482b866a 0x1b141e585b49063) (w 0xab241cc2330462 0xe4424d483b8a9a 0x2446444895690b3 0x1b02405c1151015))) (q (q (w 0x19440d281ad1222 0xcfc11149119002 0x249c4888666924f 0x2526401867c9223) (w 0xcec33e8803042d 0x16c03685b50462 0x200432882230a9e 0x1ed40ad84649007)) (q (w 0x17543bf89450be6 0xe6433e875b018a 0xec419d837706da 0x88c40181410766) (w 0x249c33381ad0d82 0x200e48888010ca2 0x200c40580750fb9 0x88c0d686c11222)))) (q (q (q (w 0x249c33388010ca2 0x19442a4880e9007 0x17cc18080fd1002 0x88c08b867d0216) (w 0x24462a1834e901f 0xaf42ea841112ad 0x249c33383450f06 0xab402d88f69303)) (q (w 0x153c41c89810432 0x200432882230a9a 0x203c40189270cce 0x20e621885f29007) (w 0xd2c22c83010d96 0xe643ad48f78a86 0x5041d880cb018a 0x250c2f949818446))) (q (q (w 0x260403685b51062 0x23dc3c182bd0baa 0x199c1a282230a86 0x23de401880f124e) (w 0x77c1d989811125 0x16d4263806d0122 0x89c11982310d8a 0x1944111880311ee)) (q (w 0xcec33e880f1002 0x21ec3fe48038446 0x251247bc3e3101f 0xcd43484927880e) (w 0x11da401c2231006 0x35c2e349818716 0xdcc23c49878ba6 0x21243f1800e9313)))))) (q (q (q (q (q (w 0x88c03a806d00e2 0x4fe09f82228fc7 0xafc424c4090b39 0x3c401816b0fc6) (w 0x1c403a876500da 0xcd40e247658446 0x1c431187651317 0x171c19f822300ea)) (q (w 0x1d96111807500e2 0x150c4c6c77b06a1 0x19024c7c1c50462 0x1af24c8c2310a86) (w 0x7144c78991123a 0x16cc3c5816b0ba6 0xcec0e2865709ce 0x1d94089833f066a))) (q (q (w 0x88c03688030876 0x207c3f54765827e 0x139c2d98665038a 0x44c19f8657066a) (w 0x88c03688030876 0x4fe3b280eb027e 0x188c0e282bd0fc5 0x1d4038833f066a)) (q (w 0x4fc00781670446 0x1c403680750eca 0x171a09fc8030446 0x139e15e82bf1092) (w 0x16642738163104d 0x200c21186230c4e 0x454085833b067e 0x4fc19a81c50282)))) (q (q (q (w 0x124428e44238446 0x19140cf8295077a 0xdbc07d8941015e 0x250200dc3770036) (w 0x6c1d983b50736 0xcd415b877b103e 0x50408a87510216 0xcfc401843b0cca)) (q (w 0x17c40b188270446 0x42c0e284230f16 0x88c0a083350676 0x6e09f88030876) (w 0x88c19d857f0f15 0x88c4c5880302ba 0x88c19a881e833f 0x20ea14ac8030876))) (q (q (w 0x193c44486b3035a 0x67c2f883b3128a 0x8c01285d3052a 0x2c409f82230196) (w 0x67e401843b1002 0x199214ac399129d 0xa543a880db033e 0x4fc401843b0446)) (q (w 0xcd43e340db8036 0x163431181ad0a9a 0xa540c6819308f2 0x15fc4a28598833f) (w 0xcec0e2862702d2 0x2c40cf836b066a 0x188c21d80cf130e 0x187c06e829501be))))) (q (q (q (q (w 0x6c06d80dd052a 0x4fc40188010446 0xc0c21886bc8037 0x5a42bf84650be2) (w 0x7143c586650ba6 0xcd419d80d7018a 0x6c089833f0282 0x200c21d8223027e)) (q (w 0x36e1b981d48037 0x1a4206fc1710389 0x88c37a823302e2 0x4fe40086510036) (w 0x1fd20b8c34f0389 0x14720cfc1af0352 0x16ba0d4c27d051a 0x4dc11141af846a))) (q (q (w 0x4e411141378036 0x8cc47141398036 0xdcc388886084fb 0x11961fb87328847) (w 0x117e1b1845f0fe9 0x203a273c37308ed 0x4de09b813908ca 0xbb209cc11311ed)) (q (w 0x1524176446583ce 0x8423c457f83ce 0xdc43fe4021803e 0x8cc10b461f87fa) (w 0x1c463e883668ca3 0x6c111813b026d 0x4dc400876a826f 0x1dae1f488d88ecb)))) (q (q (q (w 0x88a1edc88907b5 0x37c2d947c78676 0x244206fc2350466 0x1f8e0e2801b0286) (w 0x174c19f827d0cc9 0x1f8c18085f102da 0x1f1c3c5882b038a 0x88c2a1843b01be)) (q (w 0x1d9409b801b0286 0x9f419f866681bf 0x6c0a182230a86 0x5b42ea80df0eca) (w 0x6c11183010be6 0x1f1e111898b01be 0x5c212ec05b04b9 0x50c1118543066a))) (q (q (w 0x1f1c06f813f0036 0x37c19d878a81bf 0x1b1206fc1370446 0x37c09b86b70876) (w 0x4fe0d686c081bf 0x1af40b8c4310be1 0x5c23e3c3030602 0x210440f41718602)) (q (w 0x150c1a7834d0462 0x7143b2801b0286 0x88c19f8665066a 0xdbc41f47e3826e) (w 0x7143e387e28fd7 0x88c19d878b066a 0x116c49b47c7826e 0x1d6c456837d07ce))))))))) (q (q (q (q (q (q (q (q (w 0xd9c1e187eb0766 0x10ec4a78399072a 0x6c09d80df0f8e 0xe041d9437d8446) (w 0xd9c3f1c3c31152 0x37c4a7839506fa 0x37e111801b0276 0x9943b2857f0d85)) (q (w 0xcec3c580df0d8e 0x1f1c21d8667026e 0x18c209dc223067e 0x17cc0b685d5016e) (w 0x1b1c132813b0602 0x1f1c21d866701be 0xcd419d81c50f16 0x4dc00d8223067e))) (q (q (w 0x37e23f84728037 0x260209bc0b71019 0x8c41a7413b86da 0x88e1c0837a82db) (w 0x13421bdc37f06f5 0x1224260437d88aa 0x15fe2aa88ae8703 0x240a09fc13f0ccd)) (q (w 0x142c1f84631861a 0x5542d847658182 0x17ea3c5c6910c16 0x1f1e34286170202) (w 0x164a3fec5231181 0x189a400c00b000e 0x200e006800b000e 0x34003800b0b01)))) (q (q (q (w 0x2c0068758901b 0x129411f481f800e 0x15e02b8092847f 0x131a249c38b0925) (w 0x165c0d148278ee2 0x20ee274853a9057 0x12aa41fc4550cd5 0x114c24c4841874e)) (q (w 0x2106420853a9093 0xf3e1e783d506cd 0xf56033806b0b01 0xd42460c771127d) (w 0x11fc26148d98aca 0x5ac2b2844891ef 0x6c1db824d0c16 0xf5c2d383d30c22))) (q (q (w 0xf4e3bf84a5070e 0x244627783170a75 0x253249bc4890efd 0x182a4c0c4410036) (w 0xb6c16f85c5129a 0x253646786110036 0x253428e85350981 0x2536406848b0df2)) (q (w 0x18424c7c1e710b1 0x182c25188771302 0x147416b85c505aa 0x253437c84c109de) (w 0xb6c28e494d926e 0x26461eb83669303 0xec24c9c3d30989 0x18724cac3c900de))))) (q (q (q (q (w 0x1bca4cbc6090a46 0x1e863d086cb0aba 0x1d5642787550d21 0x2032427c365112d) (w 0x1f8a4ccc2db05aa 0x122c1d247e386ca 0x232e0a288ca9337 0x267619b833f0c11)) (q (w 0x1cec2d3816b0c21 0x267e02a87048e77 0x19d24d0c4b3115d 0xcbc32f89a10862) (w 0x2504397801b0f56 0x19bc3248665112e 0x15412b8245133e 0x22c00e87748e5f))) (q (q (w 0x1dd6209838d01f6 0xe744bc87f90761 0x1fe637c8705130a 0x1be43fc896d0ee9) (w 0xcd41ad872f024e 0x934492472f9286 0xe841d8477584a6 0xe8602d887f0116)) (q (w 0x24240a581010265 0x6c33389430bd6 0xcd4303840f1282 0xeca3fcc32f0cbe) (w 0x21fc1d082511126 0x181c199835900b6 0x51409943a1866a 0x197c19a86070202)))) (q (q (q (w 0x1fe41d085cb065e 0xe844a285ea8743 0x16c39943a186ca 0x181c1b3837f026a) (w 0x199c05a8151066a 0xe844a388770cca 0x1fe42e583350c0e 0x10fc20086648743)) (q (w 0x1be41d047f98036 0xe8619a86070ff2 0x249412588550b59 0x16b23fcc7750cde) (w 0x19bc3fc82510ece 0x94449247678eea 0x156c3b347f98496 0x17aa3b3c7750cde))) (q (q (w 0x199c09981010856 0x19cc197865f0ece 0xcd4303887f0742 0x17aa3b3c7f90666) (w 0x51c33385cb12da 0x181c3b38155029a 0x1d9e3fc85ad066a 0x6c21f88450cc9)) (q (w 0x199448b85ca8eeb 0x17ac42b88970202 0xcbc32f842b084e 0x215619a86070eea) (w 0x111a484c10105dd 0x199c19a86070eea 0xe861d088550f56 0x172c2f580ad0e5d)))))) (q (q (q (q (q (w 0x5540a8814b0b5a 0xd5c42a86670742 0x181c3ba876706a6 0x1cda1abc359066a) (w 0x58c1a743a1896e 0x32c311472f8602 0xd9420a4737818a 0xd5e19883568ecf)) (q (w 0x25ea3bac33311b9 0x1cec3c54855859a 0xf5603683d48f17 0x1902066c0cd0e6d) (w 0x3431e46418ab2 0x1cde1e183808c7b 0x23fa3b2c43f0ec9 0x62c22f48dd887e))) (q (q (w 0x23fe294897e88bf 0x1fda3edc5530fb5 0x6744cd47f78ac6 0x25e62a98886922f) (w 0x22aa322c3650c89 0x6140cf48ab8aba 0x25ee25788b8833f 0x11324bfc5530aa1)) (q (w 0x14073444d89fe 0x12dc47f40e581ca 0x23fe2ac896481cf 0x194213ec56304f9) (w 0x147c4bc46518966 0x25e62ab844892cb 0x25ea455c1691155 0x14042c3497b8a42)))) (q (q (q (w 0x266e2b1871e8b0f 0x1c724a9c56512a5 0x140c48a471d8aca 0x267e0ff84aa922b) (w 0x2686365814b0c01 0x70a48fc01d123d 0x15a24d1c02708de 0x5742f749a58092)) (q (w 0x11cc4998494934f 0x24ce149851c892b 0x1c005800d0b39 0x264e25289929353) (w 0xca4d5c09d01c5 0x13cc4ae438f871e 0x26b621a885689e7 0x1c005800d0325))) (q (q (w 0x26c6006818c935f 0x16aa4d9c39510ed 0xf8426c45ab80ee 0x21d61298874936b) (w 0x14744c082d5135d 0x8d441085ca9303 0x17242ed85a3067e 0x25ac44c805b00da)) (q (w 0x153c29585d70766 0x26de2e9843f0b8a 0x14cc184833b0b99 0x14ce24f85490aa6) (w 0x6c21f88450ba5 0x152429985c48a93 0x14cc21585c28a67 0x177a299c01b0bb2))))) (q (q (q (q (w 0x23042ed85330816 0x109c21483670bc2 0xe2c4db45338036 0x109c1b3853306fe) (w 0x215c00d84290bc2 0x1d82299c01b084e 0x1d74299454987fe 0x3744c345338036)) (q (w 0x1c2cf498787da 0x63a4dbc00d0016 0x130a0c7c00d000e 0x131a4dcc51d0a6e) (w 0x94c24589bb8df2 0x115428483fa937b 0x22dc29d43fb896e 0x26ee49b89ba916f))) (q (q (w 0x26fe29d84bf0a39 0x270625c84b70dad 0x39a4dfc9bf1375 0x11fc2c249c388aa) (w 0x27141be858c938b 0xd5c14c850504ca 0x189c1268525135e 0x1c40089b7065e)) (q (w 0x13a4277800d0016 0x26f419989bf09c2 0x11921bec9bb049a 0x23d2313c2650a4e) (w 0x26dc31388f58666 0x2004189880305f6 0x344d7863d0f2e 0x189e1be831f0646)))) (q (q (q (w 0xc8c31383311249 0x1472313c37d063e 0x14a417849bb89d2 0x1f9629387e4937b) (w 0x26e24dfc3d106cd 0xdf431382530916 0xb5425288f486fb 0x200a313c37d05b6)) (q (w 0x16142c689c3065e 0x164c49b8627041a 0x3400389b70f2e 0x12944d7800b0c7a) (w 0xb6c16782d5093a 0x6b4414462786fa 0x200419788030a12 0xadc0c8858d0f2e))) (q (q (w 0xb6c4d782cf124a 0xb54003837d05aa 0xb6c005837d05b6 0xb54006837d05aa) (w 0x8344e2837d05b6 0xb5416d89af059e 0xb6c16a88f506fa 0x14644ae42cf86fa)) (q (w 0xc8c126837d0986 0x1a0a167c627059e 0x1b6a1bec5270a4a 0x2cc2e945198a12) (w 0x141415546278182 0x79c336480384ca 0x1c3ad48f58cbe 0x20a249bc00b001a))))))) (q (q (q (q (q (q (w 0x2d433248298a0a 0x16d2313c6270b96 0x16324dcc14d02a2 0x270e005800d000e) (w 0x20024e3c55d0aa1 0x17c1d04801801a 0x272e1e584c69393 0xab24e6c3e1101d)) (q (w 0x40446549cf8182 0xaf40a7834c9197 0x25413182ae93a3 0x1d5427787a893a7) (w 0x275e02f813493ab 0x2766282850b0d71 0x1a5a4edc01b0aa1 0x1baa429c8530dee))) (q (q (w 0x39a4eec5630abe 0x12bc35b49df893e 0xb0c1a549e18d6a 0x211a4f1c53f05fa) (w 0x17c30749e58aca 0x1ae43e587b693cf 0x231e0dc88c68f6f 0x85410b80130361)) (q (w 0xeca2bec56b0afa 0x1ac3ee49e980b6 0x27b6257857e93d7 0xd322c2c1cf0b09) (w 0x1514298450f8a1e 0xe641d8450f8a1e 0x159a4f8c06713df 0x89c3204567820e)))) (q (q (q (w 0x27d623f851c93e7 0x27de18185590699 0x27e633289d10ba5 0xeca4fdc1010be1) (w 0x27f61e384c708da 0x194a4ffc559115d 0x1dc3a84a018c8a 0x156429189da9407)) (q (w 0x281e20786ae940b 0x4be41b812f05dd 0xc0c2ac85230f6e 0x1ede35c826513b2) (w 0x16cc46087b11329 0x20de0ab81530d5e 0x1adc25a86b313ee 0x2826295868f095e))) (q (q (w 0x131c25382430c59 0x13ac32986fd11c2 0xadc3bd89f50f3e 0x12d435b86b31412) (w 0x280a504c52b095e 0xdfc45e87330732 0x16ca501c64506ce 0x1d745014a0b8476)) (q (w 0x1abc22d84df07ce 0x183c1818559125a 0x1acc2848a049407 0x1dec15e85d3081e) (w 0x282434786651406 0x24b43574a038c1e 0x25b42f84a098ab2 0x53c0a485d3141b))))) (q (q (q (q (w 0x183c1818a0913ee 0x283e0ab871c9413 0x1ccc0378a0b069d 0x55c26d851d08da) (w 0x283c35b849f100e 0x1564291801b0d5e 0x174c20782b70606 0x280c504877b057a)) (q (w 0x1ad4307868f0cca 0x13942c883de88db 0x41426884d30af2 0x148c3fe82ef03ca) (w 0xaec15c83df8606 0x1acc25a84550f6e 0x183c347862b0d62 0x199435c826513b2))) (q (q (w 0x68410e83a489cb 0x1e7c4fa847309ea 0x20dc4fb82b70ef6 0x1a3c29584af0d6e) (w 0x4ba27ac46308ba 0x1564291855104ca 0x2764307868f0606 0x4d2097c6650d72)) (q (w 0x117c05e82af0026 0x55c0f481e5020a 0x1abc3fe82ef07be 0x148c31586b10036) (w 0x174c20782650606 0x1dec15d82b9057a 0x276427284f5025e 0x199435a846d0d72)))) (q (q (q (w 0x4be307867b0d1e 0x55c0a48a0d0d5d 0x27da0f4c14f0ba6 0xd0409743df857e) (w 0x117e21585f0825f 0xeec322446d8202 0x139648485f08777 0x2512097c333025d)) (q (w 0x1ad425a86b312aa 0x148c27289e10a56 0x97c307868f0606 0x27e227ac67b025e) (w 0x1a3a2bcc3030ab2 0x1cc22c8c441140a 0x13d433d85911286 0x4bc12f852309ca))) (q (q (w 0x19ec307868f0606 0x1abc21584e489eb 0x4bc12f852309ea 0x19ec307868f0606) (w 0x183c347867b0af2 0x1cc42a8412f8682 0x4be199812e89cb 0x13d635785651021)) (q (w 0x15e625283870871 0x208a2c8c02501d1 0x15941a747b78abe 0x20461c3877e900f) (w 0x20de1b383c51161 0x1cba484c5290d69 0xfac230472f8aca 0x11864ec855087d7)))))) (q (q (q (q (q (w 0x1dea4a1c8cb0be1 0xd3c1a48565140e 0x1aba1a4c68f044e 0x2786207801b088e) (w 0x1dea4fcc4290035 0x2786347834d13c2 0x1adc3b08489104d 0x157c2b186af0d76)) (q (w 0x1a3c1a489e10aca 0x250a1a4c68f02e2 0x27e41a485d30862 0x4bc35e86650cf6) (w 0x1a3c30781e90c1e 0xc8c316412f8682 0x4be199812e8693 0x209e28484b90aa1))) (q (q (w 0xbb24a1c2330c81 0x280e10a89e1854a 0x1adc3cf889b0749 0x281622980e69137) (w 0x1ad2503c12f0685 0x282e3278a09896e 0x6c506c9ff0d79 0x4bc34787311416)) (q (w 0x274c1774a0f8cf6 0x14244ff426384c6 0x127407349d38d66 0x280e2918a0293ff) (w 0x25041704a118606 0x89c119889a9427 0x283435a81e71422 0x283c50589d308c6)))) (q (q (q (w 0x193c332867b0036 0x274e34786bd025e 0x1f44506c3a706cd 0x28561ec8a0f898a) (w 0x116411382310b66 0x1af40d685a90d6e 0x13122d4c6b503ce 0x23041ec8a0d941a)) (q (w 0x8cc11886b70b66 0x16a43598459044e 0x274c32786650ef6 0x19ec09786bd0d1e) (w 0xaf420785d28b53 0x25c4264445988b2 0x21dc20783a70752 0x1adc2d9817307b2))) (q (q (w 0x116411382330462 0x1a3c50389d30b52 0x1af4097864f0cca 0x4bc50541738cf6) (w 0x132612b89ca88b3 0x1abc2ab852309c9 0x139633d801b0d7a 0x4b610d812d055d)) (q (w 0x19ea272c45909c9 0x16a635e8557115e 0x1af429189e10435 0x1adc3cf89ca93a7) (w 0x8bc3b782ec93c3 0x1a7c11389e10456 0x280c291862b0d62 0x184031805f0b66))))) (q (q (q (q (w 0x1af4097864f13a6 0x19942d485090cf6 0x159e08285668457 0xa940d3856b05e6) (w 0x1a7c10d81ab054b 0x148c327862b0d62 0x274e18283070cca 0x8bc313876f054d)) (q (w 0xd6c4f082b705ba 0x1ac434f8215044e 0xa92117c6650c56 0x148c31586b10d3e) (w 0x16cc0bc822f00c6 0x274c030806300be 0xc2418383050be2 0x16a4284822b05f6))) (q (q (w 0x1af4097864f0cca 0x1ad2115c1730cf6 0x19ec115822f83ce 0x1abc00d812f0c9e) (w 0x8ae307845909ca 0xbc2152c1010fc9 0x8ac23682a78a46 0xc1635e867b0c1e)) (q (w 0x19ec182830908bd 0x193c117822b0d7a 0x21da115c67b025e 0xcd41154305886a) (w 0x1594496417382e6 0x1ad412f84648457 0x114c184c797060f 0x13a428e847b08ce)))) (q (q (q (w 0x199428484b9035a 0x159400d882688bf 0x19ec48486650d5e 0x119e347812f0c9e) (w 0x30c008822f0435 0x8a413081950ae6 0xd2c2c482ad045a 0x116449682631156)) (q (w 0x199433d862b0d62 0x1abc2b2812f0c9e 0x68c24d86b48187 0x1dbc486803d0af6) (w 0x83c17682f104c2 0x132c22c834b0452 0x19ec31586b10d3e 0x69c0d586af0aca))) (q (q (w 0xf6097864f0cca 0xbb40d3c20f0695 0x30c01e86b904ca 0x4bc32786650cf6) (w 0x1cc448486af0aca 0x1a3c3bd84670d76 0x23dc35b40c38cf6 0x85424e82270466)) (q (w 0x114c35a81e70932 0x1ad20d5c6b30612 0xf414d822f88ca 0x5cc22c81ab0cca) (w 0xf633d812f0c9e 0x115c26883eb09a5 0x15ac2b8857b0b36 0xaa20d5c2bb0572)))))))) (q (q (q (q (q (q (q (w 0xbb40f181ab034e 0x1ae44ec826508ca 0x19ec31586b1007a 0x14ac097864f0cca) (w 0x1434357856502e6 0x19ec23380c31212 0x11642a8403d8d1e 0x6b42c440c38036)) (q (w 0x1a3c0b8803c834f 0xd2201ec1730cf6 0x1cc406141ab863e 0x30e35786bb0aba) (w 0x1e5a0f1c67b1212 0xadc154825f08b6 0x14240d6846308be 0x99411742618cca))) (q (q (w 0x8be33282610d72 0x6ac130c4871301 0x27fc41d41ab8646 0x1e5c0d5c4530356) (w 0x98e35a84e90d66 0x19ea0d5c4e90355 0x98c097864f060e 0x193c0b9803d045e)) (q (w 0x11840f1867b025e 0x193c259801b0cca 0xb3c35b8561025e 0x1abc01e817303c6) (w 0x18c030856c83c7 0x19ec48481e280c3 0x8be4e386ba83c7 0x684131c0a504f1)))) (q (q (q (w 0xa6e255879709b2 0x1adc154c5610aa1 0x142425c822f059e 0x5cc097864f0cca) (w 0x8be01e86af0036 0x1ad41d381ab0535 0x193c33d84e91076 0xb3c0f182fb025e)) (q (w 0x1acc061803d02e6 0x6c15441ab845e 0x1adc097864f1412 0xf40b980c3059e) (w 0x6ac4ec403d8d5e 0x19ec4848665007a 0x30e313860e807b 0xf601e842902e5))) (q (q (w 0x4be181822b0d5d 0x1ada0b9c33d0079 0x15944ed41ab9286 0xcfc30741e38d5e) (w 0x282c28785508457 0x55c00d852302e6 0x159418186bb0c1e 0xcfc35e86af0cf6)) (q (w 0x5cc505422f807a 0xb2c168862c8537 0x1abc0ab89f28553 0xb4633d86bd0c1e) (w 0x99c0cf822d0429 0x26f41418107020a 0x79c181852305da 0x116c462862d03ea))))) (q (q (q (q (w 0x245c097889b08c6 0x1a7c25d82d10d6a 0x1af414c867b0d62 0xa6c265803d045e) (w 0x6ac0b9864f0c1e 0x183c0ab867b0d7a 0x4be0b9864f0d5e 0x131426384a711f9)) (q (w 0x67e1e8899082e7 0x93c31641ab82e6 0xcfc09741f584aa 0xc0c27a412f807a) (w 0x193a14dc67b0d7a 0x1a3a168c03d067a 0x12e448c429b8536 0x159400d829b1136))) (q (q (w 0x1ae4117867b0d5e 0x240c34782d1025e 0x1af418186af0aca 0x4be34782d10cf6) (w 0x4bc117c1570455 0x4be357868f007a 0xa6e148828f0a75 0x78a183c8870d71)) (q (w 0x1542184c6b909f2 0x1f443bf43498f96 0x115e27c86b887d7 0x11664dd838b0871) (w 0x2322115c05f0455 0x14a435785650036 0x117e35a84b70cf6 0x12dc33d852903c5)))) (q (q (q (w 0x27944ff853a83c7 0x19ec276826d08a6 0xbfc2be4461807a 0x118431681c7100e) (w 0x18ac35881e313c6 0x12dc35d86af0532 0xf4231867b03ce 0x16cc1158216838f)) (q (w 0xc042f88579049e 0x159401e81c7069e 0x19ec0f384b70d5e 0x1abc2b2801b060e) (w 0x19ec25b85290d76 0xbc40818266838f 0xa0419385f105da 0x14a401e82990d62))) (q (q (w 0x40e265867b03ce 0x130c239849d1409 0x131a0dac483036a 0x22da0f1c48107ae) (w 0x6d431684ed0206 0x40e0f1803d0cf6 0x8ae18084390be1 0x40c25289bf0989)) (q (w 0xc240f1867b0456 0x8c411682290b66 0x14a435d81c7044e 0x117c33d86b5096e) (w 0x79c25b857c8207 0x71c1628350838f 0x240c17e82ff0466 0x1aec35b856508c6)))))) (q (q (q (q (q (w 0x18ac33d803d0532 0x1ad422f81030d62 0xb4409786af0d1e 0x11644ae82a88207) (w 0xc042f8834909d2 0x12e401e834f05f6 0xfaa0e3c67b0a52 0x1acc35a81c7044e)) (q (w 0x6d431641c78aca 0xd3c11388f7094a 0xf423f894b0cf6 0x19ec0e381710d6a) (w 0x6d635785650036 0x1adc1198171069d 0x71e277884082e3 0xb4408181b502e1))) (q (q (w 0x1a3c35785650cf6 0x1abc01e822f025e 0xc0c15341038d1e 0x11b4307412f83ce) (w 0x1a3c01e812f067e 0x1af435a867b0206 0x27842d9412f85a2 0x9d44a841718466)) (q (w 0x4bc2148102836b 0x4be42584c68207 0x22a114c3bb10ed 0x1f2436b40f381e6) (w 0xafc2f5422b8e56 0x13f428186ee845b 0x99e2c58268845f 0x272a134c2311045)))) (q (q (q (w 0x12dc48a42818906 0xaa61ee8764854f 0xb161ae836107e9 0x2660c4809904cd) (w 0x62615d823906a1 0x99e290851f0dc5 0x97c168c50b11ad 0x82410088f6860f)) (q (w 0xc9e02d88dc8613 0x19d21a4c5210d85 0x155436243d78a42 0x117e46e866687d7) (w 0x118628585070cd5 0x1474233c38b0829 0x122c12a84c688db 0x9f430b44a78796))) (q (q (w 0x196c2e544ab8c0e 0x216c2e744d19032 0x2dc2e244d39032 0x63a272c3ed0c4e) (w 0x1294262418f8016 0x13d625c882089df 0x143e12782550c79 0x1c7a2b6c4b70d29)) (q (w 0x4042d04571857e 0x17ac27f85fe8ae7 0x15ee0e582148af3 0x2222c4c15711b1) (w 0xbec105458b805a 0x1bb429186848417 0x16a605680fa8b37 0x1b9232dc2311391))))) (q (q (q (q (w 0x120c263471f9036 0x15c62af85708e57 0x22a140c2550501 0x158c481476f809a) (w 0x201e01680fa8f93 0x186240cc1a70c25 0x5ac2d2481b8a4a 0x115c35d482182c6)) (q (w 0x1484370422f845e 0xafc28a44578dda 0xc5618a862c904f 0x1af2116c22d0bfd) (w 0x1424332477d8efa 0x1662230c4610d66 0x212e0058007001a 0x1f2c35985030db5))) (q (q (w 0x186c27d86128f97 0x1c006859490b7 0xbc3b748878016 0x226e275851c8edf) (w 0x19da455c14b0bdd 0x7ec0c748b78a4e 0x1414280866a831f 0x232428c86709193)) (q (w 0x235e0a585ec8a33 0xdf434385290dc5 0x1ae429286b491b3 0x24b619184f291fb) (w 0x1b924a5c5250dcd 0x254637386e1059e 0x1b924aec24d135d 0x18224c0c6890a52)))) (q (q (q (w 0x16924c8c6150a52 0x21024dfc14b02aa 0x1a0a4e3c1a1063e 0x148434549d38a46) (w 0x155c37649db8a52 0x268430e49e38ac2 0x197c294866c9343 0x1a140f386e093cb)) (q (w 0x19d427f86f293ff 0x1854290861c9407 0x26fc4be85a6940b 0x6be0d7868492fb) (w 0x1bc24dfc5010dad 0x1a1a503c5270a46 0x281e503868b0a3e 0x282e32f84ff0d11))) (q (q (w 0x19ea50bc1470be5 0x27242df49fb93f6 0x176c0b486969433 0x55c0a885ce9437) (w 0x55c0b485c4943b 0x19bc27f86ea943f 0x172c28485d69443 0x5440a585c29447)) (q (w 0x17140ae85e2944b 0x206c30a4a25944a 0x92c12b88869037 0x5540b385c4944f) (w 0x169c0a885a282cf 0x13f42f8416782ce 0x13f43754a298bfe 0x7240d84a2b8d6e))))))) (q (q (q (q (q (q (w 0x5e4125835a8363 0x28b618e88008393 0x1e5a4e9c9db13a5 0x123c20a4a2f8c7a) (w 0x684496448f9376 0x99c4a586f0925b 0x276c4e986e684cf 0x1a0429486d69297)) (q (w 0x72619081c89463 0x22841b984d70e19 0x1a0427d86889467 0x28de1c68032946b) (w 0x28e606c80e10325 0x28ee27c84fb0db5 0x16fa51ec5010ddd 0x29062de8a3f89f2))) (q (q (w 0x1c32237c46f098d 0x79c373470d86e6 0x28f436e4a438d16 0x140436c4a3b9476) (w 0xc440bc835a947b 0x2426484867a8623 0x2e00580071361 0x106a32ac6551081)) (q (w 0xe9220dc3fd06fe 0x26c60ce82530906 0x183a013c0270381 0x141c35b41c18a06) (w 0x4544e64a458db2 0x23c1c48032948f 0x77c1c740338112 0xe2629589d283bf)))) (q (q (q (w 0x261a1c7c20d10a5 0xa6427240cf819e 0x214e1288a2689cb 0x24b221ec43d11bd) (w 0x142c4e748df859e 0x13ce0d084f2925b 0x119209bc4ff026d 0x152c50844658a52)) (q (w 0x5b60a9816c930f 0x144a4e7c15313ad 0x10ec22349d38aba 0x275e25b87f08877) (w 0x9a245cc51f1171 0x93c0d542698abe 0x16cc27e85be8357 0x127e24f86c29423))) (q (q (w 0x289e2ec85290b99 0x79c4ff82350b71 0x29260a685a4846b 0x17ea44fc89f0b89) (w 0xd6a525c617028a 0x5145244a4d863a 0x213400b4a49913e 0x1b8c25a86da802f)) (q (w 0x1b9c25a86de909b 0x16d450b8610949f 0x12d4340497d92fa 0x17c2dc4a178d06) (w 0x294e52585da94a3 0x17f252ac1450be5 0x185252bc5dd028a 0x5642d347398e72))))) (q (q (q (q (w 0x566524889f0bc6 0x1b0a44fc5270d09 0xd6a524c67d0a52 0xb1c4cd4a5984a2) (w 0x287450f860a94b7 0x19dc0b485cc94bb 0x104023856894bf 0x298622d84de808f)) (q (w 0x182a531c5290d29 0x5d409348ab9156 0x112c25e835094cb 0x1a5429286988897) (w 0x112e2258550897b 0x22ac0b181570bc5 0x1a4c0ab86129157 0x1d640ab858094cf))) (q (q (w 0x29ae06c89cc94d3 0x29b634984b50d29 0x2042021c0490085 0x149436b48118a72) (w 0xcdc46c4a6f8db6 0x29ce37e83ac94e3 0x29d630984b50c29 0x29de05080a309bd)) (q (w 0x29e60b581690b45 0x16c22ccc1630b31 0x58641085ef02c2 0x27c2410c3cb0765) (w 0x10fc35a49f18796 0x1f842f84a7b8c2a 0x19ee21f89fb0cf6 0xd9a381c2c70e05)))) (q (q (q (w 0x6c1dd875d1162 0xeec3ae87dc8777 0x8c439c43bb8036 0xeec02d806b0b4e) (w 0xcf43d681c50a9e 0xcc4081843f067e 0xf8443943bb866e 0xe5445a454f81c2)) (q (w 0xffc3ae83670e73 0x6a1ddc01b0776 0x9742b449fb90ae 0x185c2c082330732) (w 0x40c3d6843f133a 0xcc419b833d038a 0x116c0da83bb14f6 0xac426f425d867e))) (q (q (w 0xf8400d886b07c2 0xeca12ec25d08b6 0xf9426f42b1808a 0x10fc30943bb84ea) (w 0x10fc30b486b8d66 0x27e43b64a7d8d6e 0x26743df87ad13be 0xcdc19e8103087e)) (q (w 0x29f4435825d0662 0x243b5425d94f6 0x6c21389fa8ed7 0x97619f825d0f7f) (w 0xf1c322893b10c5 0x1efc12e89f90036 0x18e41c5857684bb 0xe844ce493b917a)))))) (q (q (q (q (q (w 0x1eb40e282330cf6 0x29f419b833d0662 0xdb41d98a7b00b6 0x109c215876d06ce) (w 0x71612e801b0852 0x19ee21388c106cd 0x6c0e2876d8852 0x215a0e2c33f04ba)) (q (w 0x6c3af87ad872a 0x6c3ae81c504ba 0x976227801a838b 0x1992227c0b31005) (w 0x10fe0e28607087e 0x4ea3b5c3990ed5 0x30a2a6c54d102a 0x225c29940c389ca))) (q (q (w 0x10fc00d84270582 0x255449d44e58f7e 0x15343a1886a902b 0x225c061881514fa) (w 0x1d74214843f038a 0x139400d842706ce 0x109c43b87bf0f76 0x1fdc32f44278036)) (q (w 0xe8221fc6750b5a 0x5942d244e580b6 0xcec01e454d82b6 0x1eee431801a8e87) (w 0x65e0c681970929 0x1256428854d06a1 0x1eec00d84291029 0x1b424a454d8f7e)))) (q (q (q (w 0x150c1bf873312d6 0x10ac2a687bb084e 0x71426885330036 0x262c3dd801b081a) (w 0x1f8432f41c5884e 0x245a213c66d0bd6 0x271423f8473039e 0x71446a801a892b)) (q (w 0xf3444b401b84ba 0x97600d8550838b 0x1bb21e6c4d30cc1 0x1a22299c55b0aa6) (w 0x155437545438f6e 0x5242d2454d8aa6 0x23e4364455182a6 0x26e430847b78cce))) (q (q (w 0x1a520b3c1670baa 0x16e23ddc6c302ae 0x1eec30a47bf82d6 0x173c0a2860a8fef) (w 0x53c2e148158bde 0x15fe00d857e90d7 0x23e634a81690bb1 0x1b0a223c01b088d)) (q (w 0x5942da47bf8f7e 0x1a4a49dca790baa 0x167a4aac69b09f6 0x1424337496b80ca) (w 0x14cc379498b8db2 0x112600d84488a67 0x1b12435c14910d5 0xcc43c9449f893e))))) (q (q (q (q (w 0x1e744ee8696933b 0x23e647c86c28f3b 0x1a442f981490c21 0x6c09848ab9156) (w 0x15842b286968263 0x277628486669373 0x27e649b855d1351 0x27ee30d855b0c2d)) (q (w 0x79c38f855d0d85 0x29e600d82e501aa 0x1a5a53dc0b30261 0x98422d47218e42) (w 0x1bcc2af869c94fb 0x56c2f1479b8f36 0x205640a886b0b8a 0x1eda299c54d0a65))) (q (q (w 0x6c099454d8036 0x1ede4ee86c08267 0x21ae1bc81b908f1 0x11da4eec49f0d95) (w 0x6b43374a7f83a2 0xfac3654a818db2 0x3c409343eb93c6 0x1d2600d874893c7)) (q (w 0x2a0e2f1815f0b4d 0x2a162fd81630d89 0x186a543c4470ccd 0x181a544c6c902ae) (w 0x28ba545c66702ae 0x15445414a2f935e 0x13fc28286ee8aa3 0x19c427c86729507)))) (q (q (q (w 0x6941124a8d9506 0x4d4156822700b6 0x4d2547c01b06a2 0x6c1f741358036) (w 0x1c9600d872487df 0x110a222c01b0889 0x6c1f944438036 0xfd600d83f487e7)) (q (w 0x23a21f8c01b07e1 0x6c47348e98036 0x259600d896491cf 0x23aa44ec01b1139) (w 0x6c4bf48eb8036 0x254e00d895292ff 0x1c724bcc01b12f1 0x6c48c471d8036))) (q (q (w 0x35600d80d49233 0x25ea490c01b1241 0x6c2c3497b8036 0x245600d89148b0f) (w 0x232a480c01b1201 0x6c4f648cb8036 0x22e600d88b893db 0xa9a457c01b115d)) (q (w 0x6c16242a78036 0x273e00d89ce858b 0x112a452c01b1149 0xb3c378401b8036) (w 0x112e2b085570dd2 0x4ca548c3350c31 0x2a560a38a938202 0x30e31380c30c0d)))))))))) (q (q (q (q (w 0x10041e389b31179 0x2a5e06183f08c4f 0x5ca54cc3dd07e1 0x2c409a4173849a) (w 0x2a76198803c9537 0x4d254fc33301a9 0x279c2d94aa180be 0x2a8e1df894693cf)) (q (w 0x2a0c552c395128d 0x1c942de4aa793b2 0x29cc2ee83bf0dd2 0x100420489470d8e) (w 0x2a9c3af83731506 0x14664ec82990a32 0x352392c34101a9 0xbec4814a838672))) (q (q (w 0x2aa629f8350954f 0x1862555c3350d31 0xcf406a4aad867e 0x1a62558c903155f) (w 0xcfc3384ab38662 0x1c0c2ee4ab58a32 0x1bbc19e86590806 0xcc434c8a4102a6)) (q (w 0x19c429f88d5045e 0x1c0e55a86190a32 0xd42520c0670765 0xb1c55a8619029e) (w 0xcc434c84030bba 0x1464338853f045e 0x1ba255ac8d50dde 0x2ad41138233142a)))) (q (w 0x1a64381833d0cb2 0x1c0e28c86710662 0x19c21cfc39f06cd 0xedc2244a15866e) (w 0x14645598670956b 0x1567 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600871),(6,98967590600851),(7,657604719695413264),(11,62870636630567371377090700),(13,316949526648496158048027869216),(16,127008760782983),(19,1035937327380496551),(24,112161528619145),(25,435805674616520401644369838214),(30,117660227911766),(33,13960044683),(35,1035945572442398854),(43,62871706577759590912499848),(48,122406174417886809864421391),(76,282270278373146871828672757766),(85,73751411801025943633633427),(97,963870386419859479),(102,716156463526002742),(103,968361341193633816),(106,1425454),(109,8523413693779313803398),(111,1121528813870399654),(114,963870386419859607),(115,486447590205251631),(121,62870046267198069988769932),(129,117660630597718),(150,2393596696664114799487050347438107),(151,72845455270019982232043576),(152,17594266632214),(153,17594266632206),(154,17594266599438),(155,544983387358937113),(156,118208171524243),(157,15503794342),(159,8486511180284925698087),(172,711654513233231905),(176,864776900026572833),(179,1008893188151312417),(182,4722659249833927499793),(184,5050849882842579664500548201472016),(185,1121528812326625453),(196,4722659247084745785361),(198,91819019944070),(199,98967926169768),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,74962256293718157952106630),(204,95117554827398),(205,99515601338502),(207,16174948497),(209,194621209362531),(211,4464575972337149952047),(212,75264561540079722029277330),(213,136905372311697),(215,8855274904080005603375),(216,10847144912193310744582),(218,133605830877331),(219,1044962120432017583),(222,819750800968704134),(223,1035929631336022183),(224,963857189662777374),(225,1049465169229701254),(226,132506252353689),(227,9335174029558261653676),(228,869295894763380881),(234,8523413684433464967302),(236,62871485144761566481203340),(237,136355549880497),(239,128103306305670),(241,1085494517279621265),(244,963817603619627039),(245,2150183021712667094620374800023562),(247,102266259734699),(248,95669055742090),(249,102266125508746),(250,8892294512816187121750),(252,16616688737389691836617105506075492358),(254,139104596893867),(261,8707655931444491026493),(271,100067437764751),(273,1049465171377447046),(276,136904634540246),(277,16108011631),(278,9150404801458388541468),(279,136355683942519),(282,72542412014223955658661931),(286,2271877479334687806636249575604240),(287,9335169526511208620205),(301,1080969475564880016),(302,70376932425838),(304,75264635322574957832405161),(305,950361788171845811),(307,16913416315),(308,4464404830053214715921),(310,1139544311555612853),(316,837769598330101906),(317,1089973376620331187),(318,4169256924873861890073),(319,1089973376620322962),(320,132506654679185),(330,1163403),(333,139104060121269),(338,4243021385370123362333),(339,576523981403381807),(340,116004315652127),(344,114362834010251),(345,8892371093253520957623),(354,64877025058838),(359,139104932995265),(360,391843957598208031),(369,1116994424628682904),(372,4538173794148566745102),(386,16711950493),(387,806192165813674015),(388,1121528813870096557),(392,7121285486749087408273),(394,64684505060910222651138134),(403,644062579161038879),(420,123153691926624),(427,12953460790),(445,126458200121478),(446,12483256435),(448,1121528814205796553),(451,132506990485680),(452,12483272827),(455,1080969473349263407),(457,181424519471114),(463,15906463944),(464,481917598943272974),(466,1135039612819210412),(477,1094498968694874259),(480,15503909066),(486,9150449851754151936057),(487,15101206673),(489,9335137983717805637662),(490,80274080784414),(491,1135007169910759478),(493,72544072581561033482879120),(495,4612230989720387510304),(501,138554573062273),(503,64877025181766),(504,64877025181718),(505,64877025083414),(506,531472590289027094),(509,4243233079294842822703),(525,9150593985088062685334),(529,15503909006),(531,56221765929553351871422490),(540,16980181149),(541,70375254450208),(542,436881601528569878),(543,623978001565707162109170073632),(545,8590729296),(546,6510215200),(547,8590729248),(548,70375254392864),(549,9187568525928710422625),(550,69823804902845401987997718),(551,4243016880121228550169),(552,1654982),(555,138554572234864),(556,1139547611231355037),(557,1884387),(558,1982691),(559,67706560945655459191447566),(560,126458199982199),(562,481918149437308975),(563,128108138774680),(564,36574359983911165934223398),(565,35667370426252419142180911),(566,9187577550176100221080),(567,8892371089404491858087),(574,66528239034471),(583,626472924476799973564548980888),(585,136355080093864),(586,76171514199764864320585902),(587,36876480744838482845556810),(591,1080987064260730976),(595,136905372278929),(597,594266230811238884687697133593),(606,133053792870464),(612,132506721984657),(615,16980304074),(616,1116992773347090489),(617,1116998270905163831),(626,644073574545883183),(627,127558852731046),(631,1139543210835968173),(633,9335169527061702738093),(634,463901001410535438),(647,1085466478256726161),(648,15503909069),(652,133048893849655),(662,576529479901274220),(665,138555110064257),(673,74960263297668294092652576),(676,16980386007),(678,74961665777177539824697440),(679,133605092679815),(680,711654512695713825),(691,117570471193471488694116358),(692,1035945575596540038),(693,14315123789751604543522),(694,105560565874735),(695,15089733908562725388294),(696,4464621008333423632416),(697,3209999211442194341917),(698,1121528813870399703),(699,1135039612819472587),(700,1116992773615968284),(701,4058540427786295001129),(702,149741191130533855208480968389040770711586),(703,563014832191553595),(704,711649014735487006),(706,70126220951324129169359015),(707,70376462573671),(708,436884901741330463),(709,53198971783200660266270860),(710,1035908187906162790),(712,7896102779939697385618),(713,1089951383434608754),(714,1080944184179867760),(716,47153494035810483368894497),(717,1135039059975954544),(718,1116972981198831736),(719,80273610948714),(720,391843406298734618),(724,55617266144289887205113992),(725,127007150432391),(739,684627416971264024),(755,47833453879327),(756,1121528813870309581),(769,127008761110663),(770,127558852468871),(783,1040449725516693654),(785,819735405792378934),(787,136905372778721),(788,7084382990303103352984),(790,963869287847886934),(792,38690238422629056153649181),(794,127008022683795),(796,76171477306276165937881288),(798,98968060395688),(800,562985691509030944),(802,126458200195277),(803,1135006073687965820),(808,508942495175229454),(809,138555177181388),(810,1139544862250991793),(811,968358592347529359),(813,3947895998188370518033),(814,14429569159),(829,138554640228577),(890,8264925050529462878257),(891,864786795631353905),(892,209),(893,13557637262),(894,1974481),(895,131956831797359),(896,4058499894839557218321),(897,133056007430258),(898,14430077081),(899,132505581207753),(900,576514083986612255),(901,8855473062466563088465),(902,1117024664487215319),(903,127008023118029),(904,16174907568),(905,14027423889),(906,1712273),(907,13624737931),(908,136904701657289),(909,4058747597217511890986),(910,75264524642039038728437792),(911,1116994973847191595),(912,8855301932278463569979),(913,13959807047),(914,1302574),(915,13557612689),(916,136354878636151),(917,1085494517749383337),(918,851282596369686674),(919,436884901942657053),(920,136353804632183),(921,1622158),(922,136354878374007),(923,136905372827849),(924,13960323207),(925,1008893187613794337),(926,1094477525801844870),(927,123708346867854),(928,1085495067505270953),(929,117659959287894),(930,576514084456497184),(931,36876296263881447094837295),(932,247715573772001294),(933,105561438552128),(934,1139547611231568050),(935,12952387614),(936,963850593868234838),(937,1008911882130563130),(938,138553499058305),(939,1134987379708313724),(940,864771402066083904),(941,1008886590141939808),(942,1843409),(943,127008023118026),(944,16980385992),(945,16980385945),(946,47834259185695),(947,123159665287320),(948,73449991975810790912344120),(949,133055269789835),(950,16175128801),(951,515043810768819082324989821067),(952,16175079633),(953,1135043459901522039),(954,106108710928407),(955,963875885588340800),(956,963870386419589150),(957,9150548936445525671993),(958,1135024766056366199),(959,2072776),(960,508933149326360590),(961,9150593972441799458873),(962,1117010367815278650),(963,1117010365936230430),(964,1116992773750186014),(965,1008911880251637793),(966,4169459582458442948622),(967,1117025761380720704),(968,1116998272918937664),(969,1117015865104982112),(970,1089988770453708864),(971,1139547611231699122),(972,1134993976173994014),(973,138555109671041),(974,136355549544577),(975,9187528005075795230806),(976,138555109933185),(977,1117015863494451230),(978,136355549806721),(979,1139543210634641553),(980,136354475802753),(981,1117015865105063990),(982,15101255883),(983,7674737343057508827270),(984,1663176),(985,131951999442974),(986,1134992872366907451),(987,1035951071812313184),(988,8486340029205837258813),(989,1008911876761067551),(990,98416425255046),(991,1008885488482263073),(992,8966135548799832473746),(993,1117019166458519654),(994,132505111175335),(995,8855274911783164182555),(996,508942496047685664),(997,133056343752823),(998,8486340030308973068315),(999,132505111437488),(1000,16174882992),(1001,1080987069159964814),(1002,16107552879),(1003,123152752181295),(1004,123156980162656),(1005,68727597850680),(1006,127007552815239),(1007,4501487472134567878682),(1008,4612167936026263920666),(1009,138554639982734),(1010,517946946456313882),(1011,7084382987553988771984),(1012,133605831139506),(1013,132504641192071),(1014,4353895502396998934550),(1015,13288718417),(1016,4058765613814977445902),(1017,8966135551548611543186),(1018,2028404384168011861222355525255174),(1019,1008911880251326497),(1020,7121262966551994310710),(1021,1116998267818156087),(1022,562985691509047338),(1023,36876480744838482845556778),(1024,1089970077414260850),(1025,517946396499173398),(1026,114359343890567),(1027,55616823422429918951276689),(1028,4501523500931586908202),(1029,1008893738108371040),(1030,810742502202261534),(1031,118211594109078),(1032,139104395698352),(1033,806209208243904534),(1034,864778000343957537),(1035,72846488431803294284185632),(1036,569500175105554534359414202398),(1037,133051511169054),(1038,12214722614),(1039,864790096045736000),(1040,132504439890062),(1041,4722911454162376327200),(1042,4722659249284775673885),(1043,4722911483302722936887),(1044,517946396499173414),(1045,224308023312483),(1046,7084261359569871495198),(1047,644075223075119146),(1048,4722659249284238778385),(1049,4353683833214512390169),(1050,4464643520833666670617),(1051,112159917981831),(1052,139103254085660),(1053,1139547611231781052),(1054,58336906516558436010918024),(1055,8486321992267675230262),(1056,1139544862250991788),(1057,576522881220214801),(1058,1843415),(1059,851250702679670816),(1060,8375371309099063795754),(1061,810742502202245148),(1062,133056342933615),(1063,15101141145),(1064,1080959577744744497),(1065,869293696008462448),(1066,869296444452053046),(1067,15101255884),(1068,7489927593560938135594),(1069,1117019162029252638),(1070,127007553298574),(1071,133605092835482),(1072,127008023068814),(1073,1843400),(1074,1121530463137489065),(1075,13959913611),(1076,132504708784326),(1077,1040455773166362759),(1078,7084252354570109820987),(1079,118211594215559),(1080,118211460284617),(1081,118211594076295),(1082,1085497267669442729),(1083,16711950540),(1084,8255184928),(1085,118211594494102),(1086,6715263390866586460175),(1087,6715398548333900587023),(1088,1085497268072095913),(1089,14094540954),(1090,562985691509047322),(1091,1080962878159519856),(1092,127007620407462),(1093,544971293066723360),(1094,16913375404),(1095,1085497268139204777),(1096,563012083009732682),(1097,109412682498185),(1098,1121528813870252208),(1099,15101165721),(1100,138554640236752),(1101,1121529913448792245),(1102,265729972281516054),(1103,1080966173405634672),(1104,127008023134358),(1105,7674737343058112921744),(1106,576527830633791591),(1107,114362498146449),(1108,1135039612819472588),(1109,1008911880251736097),(1110,16980435143),(1111,576529479699906619),(1112,114362699333767),(1113,114905475194911),(1114,13960298631),(1115,864793391291850816),(1116,563014832325795950),(1117,9335169526511208890568),(1118,126458200195274),(1119,14430068889),(1120,1135039612752502985),(1121,819750800968704143),(1122,1121529913046130869),(1123,127008761045127),(1124,126456051982451),(1125,265742616665235481),(1126,58337349238422802915295372),(1127,16980582625),(1128,1135043461848514770),(1129,132506722107592),(1130,2040033),(1131,6862891410292029530143),(1132,16241868923),(1133,837769594638655542),(1134,391843406298734606),(1135,1139543762806513837),(1136,1121528814205984976),(1137,4722659247085215547417),(1138,53331683188767),(1139,6510092320),(1140,563014832325771329),(1141,576527829895405623),(1142,62128916791313),(1143,1022385842474016842),(1144,70126220870268131768254608),(1145,95669055742095),(1146,837769589873303595),(1147,1121528814205984944),(1148,1008911879848673313),(1149,1135044011470151888),(1150,133055269265494),(1151,4611978784841914384401),(1152,576525630872313915),(1153,4722875425365692899360),(1154,851246854389039136),(1155,13960323214),(1156,117660227428438),(1157,123615100291544634567647238),(1158,117269494144196338226946082),(1159,91819019985034),(1160,1139547610761617589),(1161,13959225359),(1162,576523981604872279),(1163,1135044011469701289),(1164,576523981604839483),(1165,4612230989720387518496),(1166,16980582553),(1167,118211594018951),(1168,6510092317),(1169,15101132957),(1170,819754099772031030),(1171,14429692057),(1172,1139544311555596466),(1173,62871706699349633019265160),(1174,391843957598109727),(1175,139103724822727),(1176,5903674262249740050567),(1177,1121523863249158325),(1178,130305752416427),(1179,1008905284121591904),(1180,63475173277808086433841299),(1181,1008889889078911009),(1182,138554640040137),(1183,1135039612752363721),(1184,16711778457),(1185,4612194960923368480800),(1186,1638557),(1187,16711868620),(1188,1008908577555210283),(1189,16912957563),(1190,9335174030106943537182),(1191,1654926),(1192,869262905857409130),(1193,616566985867709923645450575904),(1194,1117019164310954048),(1195,1712328),(1196,1121529911972421813),(1197,16980582615),(1198,8892353066758370107560),(1199,100067302621214),(1200,15503818951),(1201,127558852821207),(1202,68727597850734),(1203,1433739),(1204,131953610055734),(1205,5866722220709424185450),(1206,15100780697),(1207,7121294492848293650486),(1208,70427603630808318149271692),(1209,819735406262214710),(1210,73450582312183234219262006),(1211,1121529913046163637),(1212,68725986951200),(1213,68727396507755),(1214,1008893188419747873),(1215,563017031751745646),(1216,136351925100664),(1217,968388282651123847),(1218,118211459817607),(1219,309520977762821076142776508458),(1220,127008761372838),(1221,1080990366620901488),(1222,5030567478077582940749641472671776),(1223,61357486846451205206925359),(1224,102265185591326),(1225,9335137965575863779358),(1226,123708615549073),(1227,1135009371282956318),(1228,9187347845151808798750),(1229,508942495779250208),(1230,1117015865843179616),(1231,131957301805227),(1232,9298167906338033598497),(1233,128106460790951),(1234,8486466138244425801862),(1235,7084252339176946802713),(1236,1116991675178483832),(1237,6715326496793754263686),(1238,15101255837),(1239,124806650757288),(1240,1135039612752240809),(1241,16711950539),(1242,134156727894231),(1243,98967590600810),(1244,131954281291873),(1245,1139547611231748280),(1246,481918149437243418),(1247,126451824091242),(1248,15435948079),(1249,1035926881885814886),(1250,75264524642109965081100456),(1251,1139544862251032757),(1252,3947868970543292342289),(1253,132506721845393),(1254,133605092442262),(1255,292759816382890001),(1256,4722659249834464370713),(1257,545000433883291704),(1258,1103505066894467201),(1259,481917598876090382),(1260,133055269232695),(1261,138550948356203),(1262,1135039062525976672),(1263,4612194984015730008111),(1264,75263528270187470340800598),(1265,465521373494125413362618785932),(1266,102266796204086),(1267,7895918111459421577231),(1268,13960265743),(1269,127007552839815),(1270,563014832191529019),(1271,13959807115),(1272,16174424203),(1273,797205857883873312),(1274,1121530463808970936),(1275,562985691509096480),(1276,9150593965844059193473),(1277,1117024659587473438),(1278,8892371099851597152398),(1279,1080966172666880043),(1280,9298280541963417206992),(1281,1135043457754038391),(1282,138549069307934),(1283,138554706968699),(1284,117655193960495),(1285,1116994974384054330),(1286,132505111429296),(1287,16174940336),(1288,1117010364996706320),(1289,75263159407385585118511272),(1290,133053457252406),(1291,126456320352314),(1292,614061785242755238289490698271),(1293,8855301930079440609313),(1294,864774697848676383),(1295,711652310518341665),(1296,1117024661198004336),(1297,1035927980054863896),(1298,711654513232846881),(1299,102264782938136),(1300,1117010365802012700),(1301,1117024663345487984),(1302,73147133381172415805235314),(1303,9335174031206992150696),(1304,126456320450662),(1305,74962367014717750265667734),(1306,1117019163908300858),(1307,92369178402950),(1308,1022435325195247754),(1309,136355684073591),(1310,1080990362393010288),(1311,1116971880411979792),(1312,114362498031755),(1313,1135009369000632363),(1314,1080990368768385136),(1315,1094492917622554763),(1316,123157785567328),(1317,8855148809891132743705),(1318,7121271974300937879709),(1319,138553901154415),(1320,648576623611994127),(1321,8855148809893817745441),(1322,8264843959342521901081),(1323,8928926776787827171359),(1324,7121289990348245041297),(1325,4464621008332886638617),(1326,864778000075071521),(1327,7084387477404552478753),(1328,133606099534002),(1329,105561371181115),(1330,56825306493165181198278796),(1331,8486367051903113371681),(1332,58034269170230913495998497),(1333,1094492919233200275),(1334,126456723005504),(1335,133056343007334),(1336,16241844347),(1337,16174891206),(1338,126454441304094),(1339,133605830647955),(1340,9150593962542637735979),(1341,247715573772009497),(1342,9187577551823958278313),(1343,1044962120432033961),(1344,8855473083357954695207),(1345,1531950),(1346,8855446047466539458593),(1347,1008906380679495712),(1348,9150593953745940783137),(1349,8264961087019841667105),(1350,136355683680375),(1351,29080310734375971270807793811272753174),(1352,133053859905566),(1353,265729972281516046),(1354,265729422391386126),(1355,64684246675877803051376722),(1356,116006396289046),(1357,83015275634702),(1358,117660697706582),(1359,1581102),(1360,211686776753012753),(1361,136903627776145),(1362,16711868619),(1363,6973445782741283364896),(1364,535964093543481376),(1365,133051578204224),(1366,133053188816926),(1367,1499182),(1368,6752084853856768852000),(1369,133048893849664),(1370,114907555831840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12662a2854b0931 0x7e255bc53f088d 0x25401d80150396 0x4d40998219042e) (w 0xf8c4504015850a 0xd4400a834e812b 0x1c0c55b86c6802b 0x7e624484c68397)) (q (w 0xa1647082051129 0x1c322bdc57b0af9 0x55c556457d88ba 0x1c0c3638ab30396) (w 0x5020e5c5190ce2 0x16f4084851980da 0x50c0b185fd02d6 0x164a381c1570c32))) (q (q (w 0x972556c06900ca 0x2ade3748ab38966 0x1c0c556810b0281 0x58c2fe816b0b7a) (w 0x1c0e0a181570c32 0x159455cc1cb04b9 0x2aee32c86e90966 0x22c017890706cd)) (q (w 0xd0446c8abb033e 0x2ab42c9804d0676 0x16f438180c50196 0x5ac30c85dd0bfa) (w 0x50c0ab816902c6 0x110e2ae84428e07 0xc74090883d1001 0x1c0c55541218642)))) (q (q (q (w 0x7241288800907b 0x3bc07880ad0112 0x3c6169880081df 0x1b6a483c6f90115) (w 0xa5c270847708fa 0x1bbc0ed811104fe 0x1ba440082d31282 0x14c090825704a2)) (q (w 0x76e2fe811d00aa 0xd6c078c2d901e1 0x484483805303b6 0x3440118019004a) (w 0x2740878593003a 0x17f42de85dd0d32 0x8e092835a8033 0x9fa012c05301e2))) (q (q (w 0x13c414b809f065e 0xc744a083310862 0x941288801015a 0x17f4029805501e2) (w 0x2004128858a804b 0x3bc0938321063a 0x24a012c5fd004a 0xb409280ef8df2)) (q (w 0x3c41ad831d1002 0x200405688cc8243 0x486090808104a2 0x14c19089e30391) (w 0x17f400c80250242 0x5540a585dd0b7a 0x50c41e861902a2 0x110a00cc7030d32))))) (q (q (q (q (w 0x3d43778093076e 0xc840e4812705ba 0x3ba012c24b00a6 0x200407ac251005a) (w 0x28b2090c025015a 0x48407d8127005a 0x2002090c02501e2 0x3c4056812314b2)) (q (w 0x214526880083b7 0x4840ed80fb005a 0x16f42fe802501e2 0xcd430c81550296) (w 0x6438186990286 0x72407c80ee804b 0x2002090c24b00a6 0x3c418e811f100e))) (q (q (w 0x3ec0178944823f 0xd6c1288801015a 0x17f409080f1023e 0x50c0aa814b0b7a) (w 0x9400c87030d32 0x6638186991522 0x642ee81511521 0x196200cc7030d32)) (q (w 0x10ac36340259566 0x295c54840f18032 0x51c54840f181e2 0x17f450782570b7a) (w 0x64363884f1246 0x6436381c501e2 0x15fc378411f81e2 0x12cc19786870396)))) (q (q (q (w 0x47c37483330cb2 0x3c400c86c70ec6 0x643b186c681e3 0x57c4b685fc823f) (w 0x3c434c80190d8e 0x281c01241218b7a 0x52430c833b0682 0x1b1c0e5896d0bfa)) (q (w 0x47c37885590032 0x209a012c0f10d32 0xcfc260867108f6 0x1bbc44b83a70396) (w 0x1bc42ac83d9081e 0x17f40a48619023e 0x1b1c01286e912da 0x48407886990032))) (q (q (w 0xf3c1bf88a6804b 0x186400c86c71246 0x17f40b285bd029e 0x1a6401285dd02b6) (w 0x158c559401981e2 0x3c619d8618804b 0x1a6208fc9e90269 0x8cc00a4121865e)) (q (w 0x157422586ee82cb 0x5360a685ce838b 0x76e10082070125 0x1e6a13fc94d0c35) (w 0x24da14bc75511aa 0x1a421ecc81f0aca 0x110e4dc86c50ac6 0x7c447980031349)))))) (q (q (q (q (q (w 0x1b042b286928897 0x1b0c2b2869488fb 0x15fe245874089e3 0x1a622c5c26505a1) (w 0x12a2c9c6c70aca 0xe64433804300e6 0x1e7420584428e07 0x1d5621482968e83)) (q (w 0x164c38c849708f9 0x1f9c28e447d88ba 0x14f423e4497867a 0x13c41c8849d0a82) (w 0xe1426087550f52 0x18a223ec38b0e82 0x11f44dd84dd0afe 0x1f4420e8535092e))) (q (q (w 0xe141c584c1094a 0x1ea420882970e82 0xdfc3a08a730eaa 0x110a23ec2970efe) (w 0x125e23e83cb0792 0xe843a9826f05f1 0x16c03588f30336 0x29cc3998a410842)) (q (w 0x14e41b384f106fe 0xf6411382970946 0x3543d484a70356 0x11f424b8a0f0492) (w 0xad41a1426f8886 0xec41fc802700da 0x1ec414488bd075a 0x238414d89110a76)))) (q (q (q (w 0xf644ea826f0e6e 0x129c50781ab0492 0x11f414b87a90886 0x9e14b8429092e) (w 0xf32036ca9b0569 0xcf4337426f89a2 0xa6e19f866e852f 0x9721e6c26f1005)) (q (w 0x17c09943d9804e 0x110e03889ee87f3 0x97223ec4b50d85 0x53c47144978a4e) (w 0x61c0c5849a89a3 0x13c619d860e8317 0x972293c3cb0989 0x1c2430745938e62))) (q (q (w 0x18a62b283b70676 0x1c2630789e70265 0xd140f484f10205 0x1a3c1978a9c83d3) (w 0xcfc3a141e983d2 0x1d0654e810289e3 0x16c09947538222 0xc5618c83148eab)) (q (w 0xc6602a83d10125 0x1cc43bd86f9025d 0x5d418c89410d76 0xf41978027005a) (w 0xce40b2864e825f 0x151c34f862b0d62 0x1cc43bd81e90036 0x25b435780551282))))) (q (q (q (q (w 0xf4197868f004e 0x4bc35b860f00b6 0x4bc4598092825f 0xb44b686af02ea) (w 0x183c01e832f0d1e 0x1adc2598014825f 0x89c12082550c9e 0x18ac358805b025e)) (q (w 0x1a3c01381e90d3e 0x4be307803d065e 0x22c02a89411319 0x5d40f48449076e) (w 0x9c016896d0d5e 0x4bc01e832f0d1e 0x22cc0484165844e 0x25b4357817502ca))) (q (q (w 0xf4197868f005a 0x4be278812f0c1e 0x241a0b2c3390079 0xe741b38241805e) (w 0x2a43a881ed0096 0x4bc18a8053024e 0x9560ba8753007a 0xd4411386290121)) (q (w 0x1abc0f489410ef6 0xcbc34780270752 0x1d4c31680ad024e 0x4bc18a817512da) (w 0xd9a18cc255007a 0x49c1d48319005e 0xc5412a862d015a 0x5d43a9803d025e)))) (q (q (q (w 0xc66029890684ab 0xe760ba80ad0c5a 0x250435d855d088d 0xac1ce81270752) (w 0xc5435781e904aa 0x25b43a9803d025e 0x7a454d425582ea 0x95402d84f10c1e)) (q (w 0xb4c0138446873b 0x14c03f862d01f6 0x1abc0ba81e9024e 0xf4097831512da) (w 0x1d4203fc39d04aa 0x1fc054806b00ce 0x19b203fc2550ea6 0x11ca093c6b50a16))) (q (q (w 0x75c0e7851d09aa 0x4bc37c872a825f 0x1bf4142412f8c5a 0x118417c8271025e) (w 0x1994284879f0d6e 0x24ca097c03d0e62 0x5b42d94175851e 0xc240ba862d0502)) (q (w 0x1e7c35b853f05f6 0x1c220bac60f0a12 0x28c0cd425583d2 0x27ac0fa80a392b2) (w 0x9544f083cb10ce 0xcec35b850901fa 0x10a0cdc33901aa 0xa8410a41f58e2a))))))) (q (q (q (q (q (q (w 0x8562a5853f06a2 0x7fc47b86b70466 0x1cc423081e903f6 0x354197868f0cca) (w 0x78601e81e10672 0x8c455082a31551 0x7840f881f50b66 0xcec307866503d2)) (q (w 0xce406a832f0d1e 0x8c40b841e1807a 0x5d40974171844e 0x19944ec873108c2) (w 0x354197868f0676 0x4be0f0803d0672 0x279c2e9807f0be1 0x1ac400a827d0c62))) (q (q (w 0x19940f4869f0c56 0xcec307854b0a7e 0xce406a832f0d1e 0x1dfc3be8175807a) (w 0x5c409784610e32 0xcbc347833901aa 0x1cc43328509007a 0x5c60b8817483eb)) (q (w 0xcbc347833901aa 0x1cc43328509007a 0x2504170846c82eb 0x2104254819d10ee) (w 0x13540ba86bd1076 0x276417c827103ea 0x1cc4332803d065e 0x2a9c09784bb03c2)))) (q (q (q (w 0x35429f81e9025e 0xf4197868f0672 0x3542848170825f 0x66c197868f0672) (w 0x27642308731025e 0x13720b8c03d0cca 0x5c435e84e9083e 0x2764398812f05ee)) (q (w 0x226a097c03d0cca 0x4bc12e417185aa 0x66e11984d082eb 0x266a0f0c32f0079) (w 0x7a44cd41f58ef6 0x654185890284ab 0x4c2030c56100c2 0xae403080ff0172))) (q (q (w 0x1fc2f882550576 0x1ac4347819b0ba6 0x19940f4869f0c56 0x1d0c30789e70ac2) (w 0x18601e832f0c9e 0x66c2e9840f03e9 0x9c347833b0c1e 0xf403086af065e)) (q (w 0x186327866503d2 0x1994347823309e9 0x18401e832f0c9e 0x1fe259878c80c3) (w 0xec41d9839512c1 0x3fe02d80b98e2a 0x1ac400a80610d66 0x12cc0f4869f0c56))))) (q (q (q (q (w 0x8cc01387430c1e 0x18632781e10d1e 0x8cc03089e70029 0x183c0f080270d1e) (w 0x1a7c31586b10e86 0x18632784b303d2 0x1820cac4af04b9 0x71a030c03d0672)) (q (w 0xb044e941c78342 0x95615f888a83eb 0x5d2150c2690b65 0x23f40b2864f1412) (w 0x11d410f83b282cb 0xa8e25b825c82eb 0x59417bc32f004d 0x67c1504165807a))) (q (q (w 0x272a150c1e9102e 0x9a41a885b3044e 0xd9c246830b83d2 0x1dec24589ba862b) (w 0x59403086b7056e 0x1dec150439d83c2 0xc6c252883b0d76 0x59403086b70cca)) (q (w 0x193c0f0868f004e 0xc521d4c03d0672 0x1aec3bd82a10946 0x199427684e90c5a) (w 0x9c0b280610d6e 0xce432781e10d1e 0x253a150c3a9007a 0xbe447981f10092)))) (q (q (q (w 0xea419c84dd083e 0xa8601e82a102ca 0x1a3c013830b0cc9 0x193c03086b703c2) (w 0x9c4316839d0672 0xea40b2803d0542 0x18435b877f091a 0xf415082710c5a)) (q (w 0x283a185c3a902ca 0x26ec0eb83158df2 0xc2c35d81d78916 0x1adc15082710c5a) (w 0xea401e816500c2 0x18b41ce834c80c3 0xea403082fb062e 0x7a40f080270d1e))) (q (q (w 0x14841514061807a 0x9720f0c6b502cb 0x4bc0f042a18972 0xf403086bd05ee) (w 0x1c6a01ec03d1506 0x1e6430d40618972 0x22241f3890e825f 0x1ea0f0c957084a)) (q (w 0x7540c981130e2a 0x7861d683b503c2 0x78400f888906cd 0x7861d683a3076a) (w 0xc2e197838f0431 0x86410d8235035d 0x22243ea81a50616 0x19c4ab80d50786)))))) (q (q (q (q (q (w 0xed402d83ad03c2 0x440f287f4835f 0x4c409989bd0072 0x78638389448073) (w 0xf6211ac0270891 0xdfc3d8430b868a 0x9a1cec3b10766 0x52441243a3866a)) (q (w 0x36407085948753 0x1a2415f867687a3 0x9c3d9825c88eb 0x13c620687b08953) (w 0xf6227ac40d10c5 0x15c437745b3896e 0x1a422f8c6710d32 0x14e44464629943a))) (q (q (w 0x141412e45398412 0x18b628081ca8c57 0xce40e588d904b9 0x18c62588333004e) (w 0x12ec318857d0db5 0x2a8c55283b08afb 0x7ca2bec06f0afa 0x7fe112804303fe)) (q (w 0x131c26283730386 0xf2c12489850766 0xcf419c857d0dd2 0x72c1ec41c380de) (w 0x95c1cf8526844b 0x23641b583b1044a 0x1b6c0e180d50972 0x8921cfc3b306e6)))) (q (q (q (w 0x2a94377457d8972 0x12e41b481cb08d2 0x15f41988671035a 0xec446c839f0dd2) (w 0xdcc36d81c301aa 0x236415141c38766 0x35419d81cb0dc6 0xe7e19a80270682)) (q (w 0x1ae2234c4b70dc5 0x654371457d8846 0x6561a280270396 0x149c1d989a303fd) (w 0xcf4124806f1396 0xd142d941ff8796 0x7fc06a86e30b67 0x18c60ca86e90396))) (q (q (w 0x1bba2d9c5b301a9 0xaf415f85dd1282 0x15f6060857c8c9f 0x193c37783bd1129) (w 0xfcc35c4665857e 0x69423c898906d2 0x253c1ca864f055a 0xe7c30c857d0396)) (q (w 0x11740e5830b109a 0x2f42b381328afb 0x8dc17e856b026a 0x1b4c3548351069a) (w 0x6241cf86190c7e 0x6261a280270032 0x72c332884d0615 0x88419e86710312))))) (q (q (q (q (w 0xcf4338857d00b6 0x1a1c0e586e30b66 0x18c42de81950dd2 0x154c46a86ee8313) (w 0xe7410f813a832b 0xf1c1988a0f1246 0x643aa839c843f 0xe7c30c8101078e)) (q (w 0x15f646585dc8443 0x1b6c10f82210bf9 0x2ae425984b90dd2 0x62434c833301aa) (w 0x1d8c2be421f8d0e 0xcc4338839f0c32 0x65437884370bfa 0x1a1c0c48699043e))) (q (q (w 0xccc55b80d4832b 0x1a640ca86c7038a 0x179a0cac1cb0312 0x70c1d986b906d2) (w 0x16c02f85bd0796 0xcc4338839f0c32 0x62434c833301aa 0x22fc0f041c3832a)) (q (w 0x2cc06085dd0d72 0x6408085fd026a 0x70c099839f0c32 0x1a641988671032a) (w 0xe7c30c80190312 0x1620c4c8d90d0e 0xfe0488093007e 0x23c046802f0301)))) (q (q (q (w 0x10a4218877f00b2 0x23e1cd892a80b3 0x28520c0c32f0311 0x17c00a419589a2) (w 0x71615e88328387 0x87e07d838d06cd 0xd42110c71510b9 0x5ec049438d8a7a)) (q (w 0x185c2b08610873f 0x16ce37f825c8afb 0x816102838104b5 0x184c36081510bad) (w 0x18440a7862884b7 0x72a1c0ca5d0baa 0x2a842db45fd8a06 0x4d440d46198c26))) (q (q (w 0xc02780328c53 0x29e42ae867c8067 0x155c30e404f8e3e 0x18fe11380148c63) (w 0xb2e16584eb13e9 0x22543e887710829 0x11e00180468c9f 0xe6e1da839b0765)) (q (w 0x199636286f50f01 0x191a343c4e90ca9 0x16fa34cc9a90aa6 0xff2354c5b50aba) (w 0x1ac61b983e501b2 0x1c42359c33911b1 0x2ad235ac2670866 0x1b1c3e780190a7a)))))))) (q (q (q (q (q (q (q (w 0x1ad6133877f0d6a 0x236419b87490ce1 0x65425e46b98032 0x1ae402f85bd04ae) (w 0x89c06a88d90a7a 0x99a0cac6b30d6a 0x6542ee8941085a 0x6429e8822832b)) (q (w 0x1bbc33886b5044e 0xcdc46c8121032a 0x3c646c80f111b2 0xe6a0cac7050079) (w 0x177225ec07706ea 0xcec40d819b0822 0x3c43bf86e90a7a 0x29c4338826711b2))) (q (q (w 0x1ba41a28a710be2 0x2364090801901e2 0xd9a00cc8d91506 0x10a436140f186de) (w 0x66e41186e48243 0x1faa245c48b098d 0x6542ec45bd80d6 0x4c433680b30182)) (q (w 0x206c2fc8149085a 0x99c07e81170222 0x29c400c852511b2 0x1dfc1b787328223) (w 0x177638285d8832b 0x206c0ca805b0e92 0x29c433688d90676 0x10a43618163085a)))) (q (q (q (w 0x149413384310bf2 0x237440d41958032 0x58c02d80750be3 0x10c42fc84290d86) (w 0x19c600c852504ce 0x23f43388ab51161 0x29c4336853d032a 0x10a436181630efe)) (q (w 0x149413384310bf2 0x250437241958032 0x19b415e82bf0bb2 0x1494133842d14e2) (w 0x58c1c646718032 0x10c42fc84290d86 0xe3600c852504ce 0x16437084a50a4d))) (q (q (w 0x1c541c682270466 0x206c06089cf0b72 0x10b41a28a710cda 0x23643b588fd04ce) (w 0x19c406a80190a4a 0x16646c833b0672 0x1641c6c36b0e65 0x18a202cc2670efe)) (q (w 0x862314c0b101ae 0xe640338a7310a2 0x29bc0d686290b3e 0x151c19c80d501b6) (w 0x29c433688d908ba 0x17e421486c302c6 0x16402d81950862 0x1494133877f06d6))))) (q (q (q (q (w 0x1fc37046298032 0xe640338a730b72 0x19b40d6805900b6 0x1fe00c852514e2) (w 0x29bc03f86570b3d 0x29c422e80d501b6 0xdac02c81950222 0x6429282670efe)) (q (w 0x1fe46c83390c52 0x1fc47e833b0be1 0x19b446c805900b6 0x10a4361816314e2) (w 0x149413384310bf2 0xce449a40598032 0xcbc34a407f85f2 0x236400c852500b2))) (q (q (w 0x16653186768033 0x44605a854507e1 0x138427485131301 0x4441ee819589ba) (w 0x252c00c85450a7a 0x44619b833f1322 0x44408183e10329 0x252c00c85450a7a)) (q (w 0xcc415b8337144e 0x26ec1c5877e8207 0x40c19b894b0032 0x242416381108207) (w 0xcc402c8981144e 0x1da2088c3370206 0xb1c088819587c2 0x40c4c0833100b2)))) (q (q (q (w 0x289c00c85450a7a 0x24744a54103866e 0x2a62088c103066e 0x29043d742678a8a) (w 0x14963bf894a8717 0x8cc4ff45f1866e 0x151c10cc21b0432 0x195e21888aa8c53)) (q (w 0x1eec0ab85290cf9 0x14a42dc467180b2 0x17c05c86b38b5e 0x16e235ac45b00b6) (w 0xd3c113823103c6 0xba629e852905d2 0x14f42d782310029 0x189406a89910a8e))) (q (q (w 0x78a35cc67f0cf2 0x19e433f86b90c7e 0x69431482e90c4a 0x19c42f880590a8e) (w 0x35435a853d0662 0xcfc4c8845b067a 0x19c435a806d066e 0xcdc198833f1322)) (q (w 0x17c4206833d01aa 0x21e4524406d8206 0xb344c884290ce2 0x252c19f806d0206) (w 0x14f4289406d866e 0x1c9c0c142cd8a8a 0x144c15b821f06fe 0x1dfc218841d015e)))))) (q (q (q (q (q (w 0x15140588763085a 0x6d44c08103067e 0x138419b894b04da 0x6403684df09b6) (w 0x2be29e81110662 0x1fa4484826709bd 0x2bc19b801900da 0x2be214894a80db)) (q (w 0x17e2081c3351321 0x40a088c5ed0a52 0x40e0b180590296 0x252c08184310221) (w 0xd6a081c0af1492 0x22aa0c1c25105b2 0x10a4218833b065e 0x51c2d8426d8206))) (q (q (w 0xba62a885ef0c16 0x1d5a2a8c32f0205 0x1b2a2f8c59f0a42 0x1eec290869d02ae) (w 0x18fe27484d88c53 0x1d220c1c17b0305 0x6740194671829e 0x1ae62b084488067)) (q (w 0x1fb20f5c18703d5 0xc1c546bb8a12 0x158e2b18ab08717 0x97200dc5650035) (w 0x9c1a7455f8abe 0x154c296434f868a 0x218c20688148a5b 0x18a4363c42b0d7b)))) (q (q (q (w 0x1544081833b140a 0x168401e410384da 0xff41bc845a84db 0xf405883e10fd2) (w 0x1b400c85a10262 0x1b433685518206 0x46c08c85f101fa 0x154433a46d39296)) (q (w 0x3f403686d30a42 0x252c08d81190be2 0xf5e1eb866c8aa3 0x7c2369c9050de5) (w 0x109402484f70342 0xafc36982f90672 0x6426e832f0d3a 0x1b41eb894b0206))) (q (q (w 0xf5c2a882a90de6 0x8842e042a980da 0x11dc55081bd003e 0x1240f8819d06da) (w 0xce406a80c10206 0xd9c24284251296 0x1b41eb85511106 0x6415484df08b6)) (q (w 0x4d402d8220803f 0xbe417d816d0b82 0x220c22d8367003e 0x1544081853d09be) (w 0x6403683d70182 0xcbc34e833901aa 0x19c2f8401f9296 0x12638a80b913d6))))) (q (q (q (q (w 0x191432987c908ad 0x5b42e087150092 0xce406a83ed0a7a 0x1b4e4a5832f0d3a) (w 0x253c2e08395106d 0x66409a805b00be 0x12419c844b03da 0xbec17c8aa10b82)) (q (w 0x35400f83e70da6 0x40c00c82a90672 0x3042a883ed1296 0x17c200fc06d07ae) (w 0x10c1d9864501e2 0x4d402d87150092 0xbe2024c01907ce 0x40c29e8049108e))) (q (q (w 0x3042a883ed1296 0x116a024c06d07ae 0x6402484df01fe 0x1b41eb80c1026a) (w 0x40c09a40498206 0x3c603683d70182 0xe5403f82090959 0x16c1e585270762)) (q (w 0x89c119845701e2 0x15444a586950092 0x252c197801f0a42 0x12455085b88093) (w 0xf5c060801f0a42 0x252c541810300da 0x126197894a803f 0x1b9426989d30d85)))) (q (q (q (w 0x220c382894710ae 0xf5c2a280490aa2 0xf41f084dd09c2 0x1fe00c806d003e) (w 0x1bcc26989d30d95 0x220c382894710ae 0x13841eb85450aa2 0x7c01e83e109ba)) (q (w 0x1fc290801900da 0xd24365401f8092 0x1b9429086f28093 0x7c19d8a0480ff) (w 0x9a4359401f9296 0x3fe3bf801e81e3 0x14f421484471491 0x7b600f81998206))) (q (q (w 0x14a433c42698676 0x6b409b42a98d4a 0x7b619781ec8693 0x2644133c0c104cd) (w 0x1da403689e504d2 0x642a2853d057e 0x1b44f281ed00b2 0x13a413384dc8897)) (q (w 0x27944c8844b1302 0x9a400f806d0032 0xc6c18b89ae84cf 0x1c544e785be8897) (w 0x186c3b28672895b 0x134e1ee826900da 0xd9c2a8c3a71075 0x17c624384850896))))))) (q (q (q (q (q (q (w 0x75c23b80030379 0x7f44cf837f03e2 0xe9c17c83670672 0x13a4036883b083e) (w 0x99c3cb845b0be2 0x2a5a0fec019003e 0x26ec0fe844b05be 0x134c3cb845b0be2)) (q (w 0x1b400c854507ba 0x99c13483ed003e 0x10a422386c883fb 0x7c3a681030a7a) (w 0x12b408f42df8032 0x3fc1b6833901aa 0x99c08184df08b6 0x19cc06081ed0d36))) (q (q (w 0x1d34134861b00da 0x3fe00c801f03fa 0x2a1a08fc82d0c0d 0x111c3a541fd8a7a) (w 0x7c29581030a7a 0xf743b441ed83da 0x642a2853d0eca 0x7f2133c2bf01fe)) (q (w 0x7c214810300da 0x3fe07f81ed04ce 0x18420f6c10310f1 0x7c07f81ed0852) (w 0xde40c940ff84d2 0x151429e819483db 0x6403680ff007a 0x7f6203877e832b)))) (q (q (q (w 0x3fc01e801f04de 0x99e1a2850d00da 0x27341fe811303d9 0x6520f6c3e1148e) (w 0x1c544c2419584ce 0x1c1413789d284cf 0x1514197842d0e96 0x654286801f0a56)) (q (w 0xf41f084dd09c2 0x9a600c806d01fe 0xcd44c886b50265 0x9a402c833301aa) (w 0xf408181950fd2 0x40e00c806d01fe 0x3fc01e83e105bd 0x40c0cac01900da))) (q (q (w 0x36c01084228207 0x9a63e284768043 0x137427082cd0329 0x1b407f803d07c2) (w 0xb0451342cd8032 0xb34137832f13ca 0x654441874d0e0a 0xf408180fd07c2)) (q (w 0x64036801f01fe 0x17fc0808688803f 0x1b609487c70ab6 0x40e2e085530b7d) (w 0x65634485530d15 0xb06342855b0d11 0xb3630085550bf5 0xb7e36585230cf9))))) (q (q (q (q (w 0x107e30985070c1d 0x19f2256c3310469 0x29542ea44d394be 0x18c4308455b944a) (w 0x183e544869a8be3 0x197a08fc11f0c35 0xafc375447588ea 0x1a02318c66f0d2e)) (q (w 0x1b2a359c65f0a12 0xc3434546b58c82 0x1092369c7b50bda 0x12bc1ec43e987d2) (w 0xcfc3c543d98d2e 0x1a5c25886928db7 0x19ac06086128dc7 0x1bbe46d86748dd3))) (q (q (w 0x16d2378c6f911a5 0x5842f9869102be 0x5860cc894a82bf 0x17020ccc2430915) (w 0x1802121c5af0a46 0x7aa245c5ed0a46 0xbbc176803b03ee 0x1714163861a8077)) (q (w 0x1bf4158870683d7 0xccc1c041f786d6 0xb1e4bd86148563 0x2982278c4f11329) (w 0x1ac613a83e50d62 0x2aba37ac47f0de1 0x12bc3414707896e 0x66c33647098d0a)))) (q (q (q (w 0xc401f419b8d2a 0x54c00a403184a2 0x1a9c013838f0b76 0xfe34b863b0da2) (w 0x52630b81490bf5 0x7a388c883128d 0x7e238dc01904e2 0x2a4a0fcc3670dfa)) (q (w 0x17cc308872780be 0x185a3a1c07d12fa 0x17ea3a5c72711da 0x25f43a1874b11da) (w 0x54c1fc407d80fa 0x21bc15981bc87f3 0x11dc3e2821d07c2 0xd9c1b884810fa2))) (q (q (w 0x25720dec6f9085a 0x261c12e42b39362 0x58c2e7437183ce 0x17ca2e1c5c30baa) (w 0x20fc336474382b6 0x1d4e1f0891e8e97 0x27123aaca930bdd 0x73e06f88f7039e)) (q (w 0x13a44a0887708d9 0x16c44b6814c8eaf 0x54c4b685a2829b 0x25e20a6c14d029e) (w 0x32c0a045a382be 0x1bdc4e440cb80d2 0xcdc19e867701aa 0x11fc34b86950b62)))))) (q (q (q (q (q (w 0x1a6c28386930c0a 0x35237bc33109fa 0xcf41da8677131e 0x6ec23c8453066e) (w 0x1bdc198806b06ee 0x1a4c34a833f0c16 0x1a3c2a585450a0e 0x9720ddc3310eb2)) (q (w 0x164151468f80b2 0x1d9601386f78d2a 0x352347c0270d1d 0x9c19b833d0dee) (w 0x70a0ddc3310376 0x17c30b41c38462 0x9c2d946f78b76 0x1be439c47698662))) (q (q (w 0x1ad635a867c8e73 0x25020edc1db0655 0x250c36f432b8e72 0x1d0452285070d02) (w 0x58419e87688ee3 0xedc3ee4769866e 0x119c4dd477b8d72 0x6ec25d877b0ee2)) (q (w 0xcac2fe8003000a 0x1d04220833d01aa 0xe6c1b34467866e 0x1dee4a185c08bfb) (w 0x1814242873906cd 0xcc419f83808c0b 0x100430282288e73 0xad424781a88453)))) (q (q (q (w 0x228c00e82590fce 0x12243f585bd040a 0x194c1b381f906de 0xcf419b8331000a) (w 0x181432282290656 0x7e600e88048353 0x22d20d4c33f0351 0x251a0d4c1a9154a)) (q (w 0xa82102c1a9077a 0x11240b086c10a0e 0xcf419580d50e72 0xedc10283370e82) (w 0x181419880270352 0x1c2c25641a98452 0x1d02102c6050352 0x141c31683370a9e))) (q (q (w 0x18140d48769040a 0x1da44cd8a44840b 0xa8615b86050352 0xd441a682270415) (w 0x1ac32e82a08417 0x119c52242a1840a 0x6a430282670ed2 0x81610282a100d6)) (q (w 0x8a41ba81a90fa5 0x70c30842a184ce 0x99c2da82a100ea 0x1a8437f8331004e) (w 0x81431786050d7e 0xcf406a81a90452 0x1abc28387688543 0x8a410286c10542))))) (q (q (q (q (w 0x18140d4833d01aa 0x99c42185b0840b 0x8140dd86970d22 0xcc401380050006) (w 0x1ce20d4c1a90452 0x6a611481a90656 0x1c1438a808f1305 0x23e0a1802b00d6)) (q (w 0x16a2102c3310db5 0xdbc20942298592 0xc6400381b30052 0x23c19f88ab0452) (w 0x50c102806b0056 0x1e06881a90662 0x1ce2047c0e110e5 0x24845244007800e))) (q (q (w 0x252c21884290222 0x34619b833100b2 0x9c2ae855712a1 0x205420688aa81c3) (w 0xcc445588630662 0x144021804a8223 0x10e0338867072e 0x14640a84f51155)) (q (w 0x17e20d9c4f91171 0x17fc0d98205895e 0x19a433180388367 0xa0c0c38097053a) (w 0xbc417781310472 0xc0c2948641069a 0x35c2ce40398ab2 0x45c3f9409781ba)))) (q (q (q (w 0x45e4e681ed0226 0x7b61f0833b0f81 0xcec1a0871f0935 0xe4437281ed08a6) (w 0x35c04b8115084a 0x15142a583e1022e 0x14140e5850b007a 0x25e27f82990e6a)) (q (w 0x1a520f6c4ff0c36 0x1c42114c5b90476 0x25c1f08117027a 0x142c01e85050396) (w 0x17a44a340978532 0x2c4d780de827b 0x142c09e803c8017 0x11ca11dc2990473))) (q (q (w 0x54c32042678b0a 0x54c0de8a0282a7 0x92412385bf0d36 0x72c14c850b007a) (w 0x13fc11d861b0a0a 0x28620a9c227012e 0x280c1b8879104ae 0x15142a5853f037a)) (q (w 0x186c14c850b007a 0x3543728227012e 0x13fc28281cb0476 0x24bc23b409782a6) (w 0x230c32e4153897e 0xc5211dc98901b6 0x10245114097812e 0x1cd4285803d02ba))))))))) (q (q (q (q (q (q (q (q (w 0x10144a242478532 0x91c20086c08543 0x1cd4285803d0a12 0x111c36042478532) (w 0xa842fb82470802 0x1cd4123c5090a7e 0xa64285803d012e 0xad6204803c812f)) (q (w 0x1cd428582470079 0x35c45042478532 0x1c40c983e50593 0x64a18cc42300ea) (w 0x220c06e80d7022a 0x7b44a383e1022e 0x14140e582470252 0x37614c850b007a))) (q (q (w 0x91c1f082c90fe5 0x14140e582e501ba 0x37614c850b007a 0x186a08bc3730bf9) (w 0x159a0e5c71f0682 0x17609a813100ba 0x8920c4c3390311 0x11a432c41818302)) (q (w 0x89400c8180844b 0x11bc1d941818312 0x8961b688688313 0xb261a2802713a1) (w 0x192a06fc0df0831 0x12cc195c331067a 0x1784290897e8827 0x13ec2ec84b50a92)))) (q (q (q (w 0x1c3c20085df0bae 0x972211c75d10ae 0x13e44bd4449944e 0x11a6257890088cf) (w 0x272a237c3030ac5 0x12dc2ec42498492 0x12b61a085c9091f 0x251c2a7c5510301)) (q (w 0xe6c02a81d88aa3 0xcec22441d9877e 0x174c28584ad0aca 0x175450f833f0b96) (w 0x20a410782ec8893 0x1a42e3420f84ca 0x33c407814107c6 0x176c0ef83a48ab3))) (q (q (w 0x89c11980330112 0x176400185e106e2 0x1940268a270862 0x112419d84d30ab2) (w 0x172c08583410b92 0x287c2e184ad067e 0x50c1a2893b0aca 0x12dc45740338baa)) (q (w 0x17842ab85d90113 0x13fc15085de83bf 0x77c2e443718b96 0xdc419785cd0666) (w 0x1fa40c041df8662 0x177c16785da874b 0xa8a224c55d0ac2 0x77c22485d90a52))))) (q (q (q (q (w 0x17342e2855b06e2 0xccc19783350b92 0xcc2e783310baa 0x155c22485e083bf) (w 0x19bc2b0866686e3 0xdc61b885d48893 0x186c2df81550d91 0x16d45508610895b)) (q (w 0x186c1a4861289a7 0x19922acc5c50c0e 0x4fe09f85b500be 0xb3c4ff85611291) (w 0x382027c0d5009e 0x235436140e18ac2 0x384090456381c2 0x158c38f85531486))) (q (q (w 0x486013832f041a 0x13c33e85571485 0x4840f3820d004e 0x13c46a8194809f) (w 0x9c197812103ce 0x9c197804f0852 0x17042aa85ba809f 0x19d42aa866e8243)) (q (w 0x191a2b1c0270662 0x185a2b2c9370aae 0x108a2c2c61d0aaa 0x1b7a211c0c30166) (w 0x16d22d4c6c10aae 0x9a2e1c5c10aae 0x11ec1fd437186e2 0x38607086c287f7)))) (q (q (q (w 0xcc433385570ce9 0x16a403085c7804e 0x159416a828d13ea 0x93412982270f42) (w 0x87c1b845c9804e 0x14ec3d184a30166 0xb3c3d5833506b2 0xa3405880270662)) (q (w 0xa1c02785c90516 0x13c2e482cf13f2 0x174e0138253049a 0x2a822efc53f055d) (w 0x16fc19a87a3095a 0x1642256c027059e 0x59c22e821f04e6 0x128c269847308ee))) (q (q (w 0xcd41ac853b097e 0x694145828d050e 0x97c2ef81ad0f86 0x12b42ae83310f56) (w 0x93416789f90ba6 0x95c02785c904a6 0x54c29d428b804e 0x6940d687c30516)) (q (w 0x27e414685d30bbe 0xcc42e482cf0f56 0x934129825f009e 0x11dc30c4153804e) (w 0x1d8444b837f02b2 0xcd42ef81a5035a 0xa2e21b8433004e 0xcc42a488970185)))))) (q (q (q (q (q (w 0x14ec25f828b004e 0xd5c31e8433051a 0x95c129825f066a 0xa2e0a98027049a) (w 0x150409787010205 0xa2c19a88d5009e 0x89c013825702a6 0x150438081208207)) (q (w 0x9c19a8585044e 0x294c2aa85e0825f 0x54e1668585028a 0x54c09a805b0739) (w 0xf3c200840f0186 0xcd42c2812f060a 0x14cc1f580270662 0xbca097c103009e))) (q (q (w 0xb044fd843700da 0xa3413d86870f4a 0x4bc19783350caa 0x9c198853d0206) (w 0x1362036c25f009e 0x20ec052849d1092 0x71c13d827909d2 0xcc42a0853d0f4a)) (q (w 0x40e0708027065e 0xc52097c49d1091 0x10a4027810300da 0x54e1fd87c28207) (w 0xdc42e3853f1065 0x1e8412f82b705ba 0x40c01383350be2 0x27d426a845c8517)))) (q (q (q (w 0xad41b842c1892a 0x16a435d80b30182 0x834198828b0582 0x171c3d083eb04be) (w 0x9c19a81030be2 0x1f8c31c83b08517 0xb0602d83c711aa 0xecc0ee82dd1125)) (q (w 0x5fc1e4809106b6 0x14cc2c2805f0242 0x37a0bfc05b004e 0x27f40c484f50476) (w 0xf1c160893f1362 0x9c198805b02fe 0x230450640df841a 0x62605288d082ff))) (q (q (w 0x22340d0827b04f2 0xcc4262817f08b6 0x23541e38027065e 0x5f4211813482ff) (w 0x158c01383310286 0xb4401e417d8b0a 0x5f41ad82b70802 0x5fc29985630b0a)) (q (w 0x40c19a828b01be 0x97c013833100da 0x4840a3813480db 0xf3c207801681bf) (w 0x48402f80de802f 0xcb40ce8207002e 0xf40608305059a 0x14cc2b185850802))))) (q (q (q (q (w 0xd5419a832f0662 0x1d741ce4017804e 0xf3c219803081bf 0x1ec06f4031804e) (w 0xc94191863d0062 0x1cb40028009002e 0xcc4197833506aa 0x1b4144820d004e)) (q (w 0x5e036802706a6 0x1a6418782ed0329 0x97c02780270a7a 0x2354036828905f6) (w 0xcc40c4872c8063 0xcbc01389b108b6 0x5c013803100da 0xbdc13d403191aa))) (q (q (w 0xa2401383310062 0x94c006403180da 0x14dc43a407b804e 0x1cac22d84d9004e) (w 0x29403d863d078e 0xc4c191872d04f6 0x9c19880170062 0x22ea00bc06d0512)) (q (w 0x1ec39584c7091a 0xc8c167872d13f2 0xa2401383310626 0x1592018c01700da) (w 0x95c25385270412 0x1e842f8805f0b86 0xf2c354407b804e 0xb3c01887a300be)))) (q (q (q (w 0x1b4144802700f6 0x15743444031802e 0x13c176407b8cfa 0x14f412f806d05f6) (w 0x9c18982cf00f6 0x16a206fc01700da 0x275c19681ad0612 0x40e2e387a105ca)) (q (w 0x48633e85570d15 0xc842d489b10ac9 0x4844eb8103035a 0xc406f85c705ee) (w 0x3840368289004e 0x9844d74031802e 0x294274863f08b6 0xc4c191872d04f6))) (q (q (w 0x9c19887a507d6 0xcd401840df8512 0x9c036801701be 0xc64048180802f) (w 0x11fc24a817108b9 0x4b4179406d8662 0x37e2a0853f0a7a 0x604197812104ca)) (q (w 0xe8c2f8804f004e 0x5ca081c5c7035a 0x245c27585650dfa 0x1e8400b802709b6) (w 0x40e081846308b6 0x13c081822700c1 0x4bc26140618b8e 0x11fc24a806d0566))))))) (q (q (q (q (q (q (w 0x9c19885410a7a 0x1b403085a880db 0x13c10680e10f42 0x283a036c8d500c3) (w 0x2a52081c061078e 0x2cc2e6412180be 0x51e1e383b0825b 0x5ce37385530dc9)) (q (w 0xe720bec4df0301 0xbdc0ca83c709ca 0x40c113806d02e6 0x1b6214806180c2) (w 0x9c191831f13f1 0xdb40ba84c68207 0xcc43bf86fd0902 0x6b406f4173804e))) (q (q (w 0x1eac13281730f86 0x37e0138331059e 0x117406f832f00f5 0xe8c3d1804f0996) (w 0x1b40138061059e 0x27e412684c480f7 0x24a437e853501bf 0x5ce01382cf09b6)) (q (w 0x12041b684c911e1 0x14ec25183670dfa 0x1bf406f4175804e 0x116c0ba853509da) (w 0xe8c03d818102e6 0x1b400b820d0206 0x1ee0138061059e 0x220429c853502e9)))) (q (q (q (w 0x131206fc027066a 0x116c26d86fd0a6a 0x37e013825301be 0x1eac447888102a5) (w 0x40e01382cf0662 0x94c39583c30efd 0x1ffc3e14153804e 0x150429e849d02a6)) (q (w 0x60401382cf01c2 0x184036807b01be 0x40c106804f002e 0x38403d80df0302) (w 0x18400b820d00da 0x1a142b0867c80c3 0x17ec2b085f280db 0x1b9c2aa86e080f7))) (q (q (w 0x221c2b0893681bf 0x54e21487a48207 0x1bda0b9c31f038d 0x15f402f85b50ac2) (w 0x92c128810282eb 0x5d409a4103804e 0x9c19a857d02f2 0x1ea0bfc14300c2)) (q (w 0x15f4059817f1196 0x9c197806d066a 0x5d4549417f80c2 0xdc40bb817b00f6) (w 0xcd42be814302fe 0x184013832f00da 0x40c0ba821680f7 0x5cc0278541044e))))) (q (q (q (q (w 0x40e0308027066a 0xadc16e844f06e1 0x60403d810306b6 0xcd42be832f00da) (w 0x20ea03dc061004e 0x14f403d8797025e 0x233c00b804f0a82 0x1ec46780e080f7)) (q (w 0x184467844880f7 0x1ec070c0270662 0x40e19a860680f7 0x1e5c2748a7d145d) (w 0x13c29e806d0062 0xc8c17d8061002e 0x9c03d8313063e 0x1840a988cf01c2))) (q (q (w 0x1f1c3f08684802f 0x1a2a018c1290dda 0xc42aa85e11196 0x161419780df0ac6) (w 0xc141668027066a 0x5c03083eb0a66 0x5c1f58533081e 0x1d340c0401780c2)) (q (w 0x9c00b8a9e8063 0x972013c593002f 0x1cf400c404f802e 0x1860048005003e) (w 0x1b630e82c70c2d 0x1ee2ec85210bc1 0x35206fc5210dad 0xcc2e740e18332)))) (q (q (q (w 0x99415c803a8067 0x5c315403b839a 0x54e00b8496825f 0x6020b9c3e10301) (w 0x9cc0c0417584e2 0x5fe275818082f7 0x6020c4c4db0301 0x1cf40c0419589ba)) (q (w 0x736265845c8333 0xd42103c4d70301 0x5c1a5425d802e 0x9c600b844684c3) (w 0x144a139c4e90301 0x5c28a4279802e 0xace1f381808517 0x14ba160c3e50301))) (q (q (w 0x5c29842c7802e 0x9ee265827a859b 0x60213bc2770301 0x5c1a6427584ea) (w 0xbde265879485e7 0x602184c4cb0f1d 0x23440c0430f90be 0xc5600b88ea8627)) (q (w 0x6021a5c0171231 0x25dc0c0434d8fe6 0xd4e00b883086a3 0x161a1aac9750301) (w 0x1e5c0c04359802e 0xe8e00b891486e3 0x6021e7c0171201 0x132c27943e1936a)))))) (q (q (q (q (q (w 0xf9e41d818087cb 0x6021f5c9bb0301 0x27340c043fb92b2 0x111e22c81808847) (w 0xa9a224c8c50301 0x5c21d42a7802e 0x5b600b816c8877 0x1f2a117c4cb045d)) (q (w 0x5c45244598996 0x11ce2658a3a88bb 0x281a246ca330301 0x132c46f44978996) (w 0xeee1dd8180895b 0x6020dac1b50301 0x132c3b544bf94d6 0x132653b81808987))) (q (q (w 0x2a3a269c4cb1519 0x5c00a44d5802e 0x134600b84d0802b 0x60226bc63f0301) (w 0x5c1d440a38146 0x75e0eb81808753 0x1d1226cc0171049 0x5c40c044db802e)) (q (w 0x6be0d7818082e3 0x6020b2c01702c9 0x132c00c42cb8596 0xfa626583e88033) (w 0xa8a265ca2f0301 0x5c2a642a3802e 0x137e358818089bb 0x6020cdc0170335)))) (q (q (q (w 0x5c0e141bd837a 0x13963ab81808387 0x2aca18cc3190301 0x5c2d944e9802e) (w 0x82e00b820a89d7 0x11a20c0c7530301 0x5c0444469802e 0x2263908684802f)) (q (w 0x13a276c4f9009d 0x6402744f38a02 0x145627082cc8a27 0x13a297c3b70889) (w 0x12dc06a453189a6 0xb2c22d84488a67 0x14d602d87ee8893 0x13a29bc22b009d))) (q (q (w 0x52c30a45398a06 0x1f54027453b8bf2 0x5760ae82708a7b 0x199a29fc9650ce9) (w 0x102420085cb02ba 0x9c4333415d8bd6 0x181a2a6c5490a83 0x199c2a6814b0676)) (q (w 0x574339853f0a92 0x25920aec5eb103a 0x1536339853f903a 0x199a2a9c9210bd5) (w 0x10ce33a85530866 0x199c137816305e5 0xd1442b89470e0a 0x57432f85eb0602))))) (q (q (q (q (w 0x199c200854c8aab 0x10ce2aa84330aa6 0x57432f881d02a5 0x2324199802082a7) (w 0x54c2198661039a 0x20741d1866c82a7 0x19820a9c153007a 0x40a0aec607066a)) (q (w 0xd5c1ad44338296 0x14fc18286728a9b 0x10dc33a453f82a6 0x150429fc1530a7e) (w 0x198416e854c8aa7 0xb760a881570b96 0x25bc3fc802d073d 0x19842d68125063a))) (q (q (w 0x55c0aa82dd0b96 0x199c0a9855302a2 0x14c437c86070a7e 0x17aa016c019103a) (w 0x5a40ae42dd8e5e 0x10a4333415d82a2 0x199a298c5cb02ba 0x15360b1853f8ec6)) (q (w 0x1984081814b0a7d 0x332298c5310a9a 0x5060a0808b009a 0x14c429fc4310bd5) (w 0x153621586668a63 0x10ce2f584330ccd 0x5142a9c4f50b95 0x10cc2f583350c0e)))) (q (q (q (w 0x199c0ad8552828b 0x17ac0a2866102c6 0x2a2c1ab8660828b 0xd5e0a180fb019a) (w 0x1fe40a08a8b0cc1 0x225c1ab80ad023a 0x22c0488055009a 0x2a2a048c1450286)) (q (w 0xd6c31186610196 0x50c091811d0152 0x1fe2065c145009a 0x1be4048411d863a) (w 0x19403486228123 0x24c08e8a6480d3 0x8a08ec1450286 0x2a2c330811d0102))) (q (q (w 0x334311809d12da 0x3ec00e86f9028a 0xc3a011c0910286 0x11402080e9005a) (w 0x74011800900ca 0x8e048814301f6 0x1984016c96d1515 0x32a022c1450ff2)) (q (w 0x50c0498055112e 0x27601186f9028a 0x2740a280ad0089 0x24401180a900d2) (w 0x1fe40774023828a 0x512022c14305a6 0xa3c0ed4091924e 0xcec0848a650df2)))))))) (q (q (q (q (q (q (q (w 0x14c40a1802d01ee 0xb63308023028a 0x241a04ec4350289 0xb404e8a8b00d2) (w 0x13a016c6610286 0x2a2c398833b0dde 0xb4034c8971282 0x1984048881d0a62)) (q (w 0xb402a8068805b 0x20740a285310cc2 0x14c022402d8122 0x8c0a2802d10aa) (w 0xbc4a281448047 0x25b433340238046 0x16b40a2866102d6 0x554081402d8046))) (q (q (w 0x514016896d0cce 0x512011c0230b5a 0x574333402d8856 0x8e01185cb005a) (w 0x1922016c461009d 0x1004230404592be 0x25c50540698e6a 0xf9c10088108123)) (q (w 0x82a04ec4a5012f 0x9c414c86910f06 0x9340c7820302be 0x12940ce81a1049e) (w 0x12941c384290862 0x25e25280970efe 0x1dfa065c161009d 0x19f2066c4a50e6e)))) (q (q (q (w 0xbcc0b180f78852 0x47633b85ed08ea 0x1c7c15f820f04c1 0x6413282ed01aa) (w 0x4ac1a089928247 0x1f9410082f31006 0x25c06683e505f6 0x8b408081ca8257)) (q (w 0xbb4091812b057e 0xc6c17d82990fca 0x6406683e50652 0x264a091c09704ca) (w 0x119406a8341054a 0x99409185ef0d2a 0x80419482fb095a 0x47404b80cd07ca))) (q (q (w 0xc6c17d84ad0532 0x25c06683e50652 0x3364e0804e812f 0x19dc2f681630cf9) (w 0x48e23d828a823b 0x972095c533009d 0xd045334141844e 0x5161a284290d82)) (q (w 0x57625183bd0989 0x1b020afc3b709b5 0x1a4c0a2842911ce 0x1b5c299822b059e) (w 0x63e2748616828b 0x176a0d0c4b3025d 0xcfc01141cb89d2 0x8060b4874283b7))))) (q (q (q (q (w 0xcc10089a70d21 0x1842100c4310852 0x640974203944a 0x83e21486568417) (w 0xe94264809f0845 0x1502126c34d045b 0x54a127c023108a 0x251c01e4153885e)) (q (w 0x2074027850309a6 0x1c3a0a9c1530032 0x138c13c4261876e 0xa3e2cc87588517) (w 0x1762167c4af009d 0x1a72194c5db095e 0x13a1a2c6d310da 0x107c027434d896a))) (q (q (w 0xe1e534875a86af 0x18521f2c78b00ce 0x12e402743e78a66 0x7dc38b8a72885f) (w 0x19c38a83ae83ef 0x10ce23e86c0875f 0x1a14340850109d1 0x25b41f283b488f7)) (q (w 0xc19883990222 0x16c403e8676876b 0x3542998a5088fb 0x12b60ab8696894b) (w 0x13a264c851069d 0x252c02744e3940a 0x8d611a86908a63 0xd161a286d30ced)))) (q (q (q (w 0x154e30481510b99 0x7a2aac2a30b71 0xb3c36245579026 0x158618a803c8abb) (w 0x1ab22b1c3410a65 0x14cc3a345659122 0xaa41b1835f01aa 0x304162457d8cf2)) (q (w 0xccc2be42c58c1a 0x22b41344585865e 0x25c31e84830dfa 0x148400f871b0d5a) (w 0xfbc34f44838552 0x1aac09e869e87df 0x13c2c3c4ff0a16 0x120e19c85330906))) (q (q (w 0xb1424183410af9 0xef438742c58b0e 0x16c33845878e0a 0x1a7c2c385d10b23) (w 0x1ccc2c2868d058a 0xb16162869f06e6 0x15f416283410c19 0x1932162c6a50906)) (q (w 0xce4154448388d6 0x1a8c284834d0553 0x12d424186a5058a 0xb1435185090d4a) (w 0xfba162c36306ba 0x2c41b0835d091a 0xafc12f82c50556 0xfaa1a6c68d0a1a)))))) (q (q (q (q (q (w 0x10b40ce84851426 0x1aac13988410efe 0x1c6c2a28299069a 0xb1400f801905ea) (w 0x67423586a2833b 0x1a9c259836306ba 0x14843568545058a 0x1a9c259804f033b)) (q (w 0xd7c448434d858a 0xd7616286a706c6 0x1aac1ae85510d59 0xd34285869f09fe) (w 0xfdc53f83ea86bb 0xbd42658031090e 0x159417ac31b062e 0x1a8c355869f06ba))) (q (q (w 0xd3428484ff0a16 0xb14353836306be 0x1a9c259819d025e 0xcbc32686a5058a) (w 0x6742be86a4833b 0x1a92154c2a9033b 0xb1435382a9059e 0xb164d588828553)) (q (w 0x22844a38409097a 0x1a8c0ce82990682 0x5cc27f86ab0a12 0xaa4282850b0d3e) (w 0x67419e8662833b 0xc6e180834e8553 0x67433183370af9 0x1a5a0cec6a50552)))) (q (q (q (w 0xf2c4c242a9865e 0xdcc2f3803c869b 0x36404a435d86d2 0xd7e27f855681b3) (w 0xde40c8811b0a49 0x108c43d83fd0142 0x9721b0c01f02e6 0x1f5418543638426)) (q (w 0xcec30b4379841a 0xfde2ed814f07df 0x1d421fec7cd0265 0x6641aa83a5036a) (w 0xe941dd819088d7 0x14242358741049e 0x1b121ddc5070a02 0x1024386446b84e2))) (q (q (w 0x123604a822a8907 0x12f634b808905e5 0x141e30b8a4b14f5 0x1f7a292c5a10d6d) (w 0x28407e86e1003e 0x43408c80890d0a 0x344027455181aa 0x159622d81b48aaf)) (q (w 0x1404115889f009d 0x159636c81190aca 0x227c2bec22b025d 0x16162b2866f0232) (w 0x1494050845b0749 0x19bc089861701fa 0x1b122b2c5850aca 0x185c529814b09ea))))) (q (q (q (q (w 0x4342b285858bf6 0x18d435b45658226 0x185c07e81310182 0x19bc089810d0b0a) (w 0xbba2b2c5650662 0x1a1409884bd053a 0xcf4337801f0112 0x28407e85650aa2)) (q (w 0x4342c286170232 0x27fc06a40a18226 0x121418182f1036e 0x9cc1b386ed06da) (w 0x12fc44181951456 0x151405082b304ea 0x44e19886970d0a 0x1adc1f183d10c3d))) (q (q (w 0x19bc08985030233 0x1c42089c0a10012 0x141451086b70566 0x28408982990a16) (w 0x262c51e84be8227 0xb320dbc0a1148a 0x1bb418184e10a8a 0xacc13a819504e6)) (q (w 0x1a5c05084bf1456 0x1ada14ec6850662 0x19bc510850b0542 0x464337429d853a) (w 0xa7408cc5050a06 0x28400481130f8e 0x462089c129036e 0x4660db80a10012)))) (q (q (q (w 0x288428587110d6d 0x46415983370cde 0x37414d41198142 0x46408986170d0a) (w 0x1bac0fa86c48227 0x1b1208cc405108a 0x16140a881b78856 0x4641b341f58c2e)) (q (w 0x27c2ed819509c2 0x220c08984230192 0x11aa08cc2b30142 0xacc050888310ee) (w 0x28444188768537 0xcd450d429d8566 0x220c14e86c51282 0xa7614d82b30142))) (q (q (w 0xa740fa89410bb5 0xacc05088830536 0x221c02980ee8537 0x5e416982d910a6) (w 0xa7627b819481df 0xc741ad82450a79 0x3bc10f809f053a 0xbe0bc80a9005e)) (q (w 0x10ea04fc1f504e1 0x176c01785bb02aa 0x10c44a2859b013e 0xacc05088830226) (w 0x46436286b70c2e 0x17ec2c2889c805f 0x304342802f01df 0xbe08c86b70c2e))))))) (q (w 0x10ac2fd85850ae5 0x1bb20bcc6170d0a 0x22418181f58862 0xbc34b815704aa) (w 0x1a1430b81790d8a 0xbe37581190d6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,123157584338977),(5,9187564043223227007144),(6,98967590600851),(7,657604719695413264),(10,18278913346430690420807794767205490702),(11,563014831788482607),(12,1007731),(13,36876591438807673852067872),(15,1458299),(16,1040455773166420142),(17,12214255649),(18,549504033309073455),(19,1117010367546867822),(22,1035945574254198894),(23,614090801897625939083281694775),(24,1139547609016713330),(25,1008911879848075288),(28,3691708065215589379378009461702673),(29,166076904860040403977992385416869901115438),(30,14362787926),(31,594269252609490791014875783182),(33,114362967793803),(34,100059182383134),(35,126458199761035),(36,138553498493024),(39,8188248174),(40,105563720744993),(43,62871706577759590912499848),(44,105565599522880),(46,963137300016918435932225585169),(48,12550561915),(52,126458938179703),(54,1135039058096865310),(61,138548666654744),(62,72543814029877279352807441),(63,138555109105784),(68,8855301948774091194429),(71,118211594346631),(72,9150670530336930062391),(74,127008022642835),(75,139104395567159),(76,282270278373146871828672757766),(78,1139547611097047154),(79,1080950779504500761),(80,131951798411376),(81,75262532168530987465097330),(85,73751411801025943633633427),(87,15101018235),(92,15503335566),(97,963870386419859479),(101,12483215470),(102,126452025442351),(103,968361341193633816),(104,1499259),(106,1425454),(108,127008022913171),(109,8523413693779313803398),(110,87419160846391),(111,126452226809958),(112,1121528812326428718),(114,963870386419859607),(115,486447590205251631),(119,72541379050628161181310998),(120,460557220482111602338044436512),(121,62870046267198069988769932),(122,7121204408760111603852),(123,139100703948858),(127,11946385495),(129,106115086336030),(136,100615918420001),(137,131951261311088),(139,127008023052430),(142,8265006138415385100321),(143,9150449851754554531870),(144,265738218618724369),(145,128101225775160),(147,117659958960234),(149,95665699864683),(150,6862873374452841963543),(151,67077927714871),(152,17594266632214),(153,17594266632206),(154,17594266599438),(155,544983387358937113),(156,118208171524243),(157,15503794342),(158,136905372786903),(159,4868347825001033473641364408623135),(160,97311141593120),(162,1139547610358341734),(163,132506252296334),(164,8855148809891133005857),(166,8301899610619080089631),(169,12214755382),(172,711654513233231905),(174,139104395829424),(175,114905475375136),(176,1523835),(178,68727396458543),(179,1008893188151312417),(182,292766964282286097),(184,1121523863517569138),(185,14430134386),(186,102816485367922),(189,99517816004722),(190,124258908258418),(191,136905640812658),(192,118207097659506),(193,869298093518168209),(196,134155586650226),(197,549499634859982883),(198,91819019944070),(199,8855148791199837839390),(200,98416089710726),(201,124804368777350),(202,134154512908402),(203,74962256293718157952106630),(204,842271545871089778),(205,9150449851751064797216),(206,67),(207,16174948497),(208,549502384041549871),(209,194621209362531),(211,4464575972337149952047),(212,16711606407),(213,136905372311697),(215,8523305598042408075378),(216,10847144912193310744582),(217,9150287690829002579996),(218,124257096065138),(219,131951932342368),(221,963870935370252352),(222,1139543212379791474),(223,1035929631336022183),(224,963857189662777374),(225,2231312664359215134748017422491665),(226,4353724365611158724633),(227,1139547611030061237),(228,869295894763380881),(229,8855121769602073616408),(230,1859699),(231,75264524664630714949877934),(234,8523413684433464967302),(235,1139547611097014386),(236,7563885732483159957646),(237,10670751777),(239,1008924524231794712),(240,132505581207709),(241,1085494517279621265),(244,14362001441),(245,9150296712868308394014),(246,136347428249630),(247,102266259734699),(248,95669055742090),(249,102266125508746),(250,131951932440688),(251,132505581174923),(252,13959880839),(254,16980304025),(255,132503634829457),(256,139101107060769),(257,8264852999535111446558),(258,85769491177500),(259,124808731189362),(261,7718420535),(263,139101107109921),(266,35967941457989171128123424),(268,72542411861104866728656910),(271,7527100332376132337812),(272,127007083077774),(273,1049465171377447046),(274,132506654949577),(276,864770300876505137),(277,16108011631),(278,124259243548786),(279,136353804116083),(282,1008911875016491040),(284,9187564043223360790583),(285,8523413693779313803432),(286,2271877479334687806636249575604240),(287,9335169526511208620205),(288,7416311777693990502540),(289,1135009370343432208),(291,15436013623),(292,132506721837201),(294,1017931725769457778),(295,14429896758),(298,544971293066715168),(301,8486511167094544711713),(302,35737886392352),(304,127008023093329),(305,950361788171845811),(307,8560329705972183736494),(308,8892375605649107108009),(310,7896026148918587023386),(311,1116998272919207993),(312,794656),(313,139104933027954),(314,100617327632498),(315,102816350888050),(316,66528373276728),(317,837769598330101875),(318,4169256924873861890073),(319,9335137963375833579550),(320,132506654679185),(322,1121528813870252205),(325,563016481794580536),(327,58034195383254618657792033),(330,1163403),(331,131953140301878),(333,1121528258476523632),(336,16711868573),(337,67078129016879),(338,4243021385370123362333),(339,63229099958319),(340,131953945608256),(344,1008902534402867233),(345,14161174642),(346,136901412724822),(352,118211661160562),(354,63476169514580256390045830),(355,563017031416119356),(356,292766964819157017),(357,9187564043223428407410),(359,67078129066091),(360,391843957598208031),(366,55011880613501526771941424),(367,1135030263882932320),(369,1116994424628682904),(372,864778000343892001),(377,35738154893344),(378,76473745609623726764548210),(379,963875881360449600),(386,16711950493),(387,806192165813674015),(388,1116998268691046464),(389,67078129041473),(391,118211057238130),(392,7121285486749087408273),(393,1135043460707532914),(394,67077591982135),(396,1040456322922045554),(397,292766414593589277),(403,644062579161038879),(404,131951596789784),(405,12281446446),(418,1135012671697158205),(420,4464575984431777832985),(421,63229301415995),(422,132505580740743),(423,35738154827808),(424,1121520564580032626),(425,292766414593564689),(426,68311208710241123220471862),(427,8486466131096257806366),(428,7718396007),(430,1040440927543812127),(431,554009278378598422),(432,1040449721489907826),(433,4095469949128779497487),(440,1139547610090455154),(444,1080930988697591855),(445,126458200121478),(446,12483256435),(448,1008911880251703329),(451,67706930159792552986853409),(452,12483272827),(453,936857585822449803),(454,14430052494),(455,1080969473349263407),(457,181424519471114),(461,13758939278),(462,1704078),(463,62871263855890825760309384),(464,481917598943272974),(465,63229301448791),(466,124259243802738),(468,292766415130451997),(471,111063963148427),(474,59848580290907985406943265),(477,1017889391081611367),(480,15503909066),(486,614076294640189571749867085846),(487,64878568890427),(489,9335137983717805637662),(490,80274080784414),(491,138550679920694),(492,8855301913587168927808),(493,72544072581561033482879120),(495,4612230989720387510304),(496,134155586953330),(498,67706930159792553322397729),(499,95668115726366),(500,963881381267652723),(501,1139547610493157490),(503,131953945608222),(504,64877025181718),(505,64877025083414),(506,531472590289027094),(507,8855279412081303494689),(508,292759816382922769),(509,1121511768487010418),(510,569508638951760751621549842446),(521,100612898152512),(525,9150593985088062685334),(527,1035945572643561502),(531,56221765929553351871422490),(535,67078128984111),(537,126458870489184),(540,16980181149),(542,436881601528569878),(543,623978001565707162109170073632),(545,13959946379),(546,6510215200),(547,1139547607271710834),(548,1121528810648805490),(549,1139535512979595432),(550,69823804902845401987997718),(551,4243016880121228550169),(552,1654982),(555,138554572234864),(556,126458199466099),(557,1884387),(558,67078330368103),(559,67706560945655459191447566),(560,126458199982199),(562,481918149437308975),(563,563016481593237611),(564,64878770217019),(565,131956428636192),(566,9187577550176100221080),(567,6752071343057886732320),(569,136354877857907),(570,9150449853955188408377),(573,72544035516888265494315055),(574,4868332960049302994062628151099439),(577,1080990919330291865),(581,1135009371148738588),(582,1080982118136438895),(583,83570333179928),(585,136355080093864),(586,76171514199764864320585902),(587,138550948356211),(588,535987736466440234),(591,1080987064260730976),(594,783705507449004047),(595,136905372278929),(596,8855301933378646753310),(597,594266230811238884687697133593),(598,8855301908088200896543),(609,117660294668403),(612,8855220860884947009568),(613,9335173996571838972018),(615,16980304074),(616,292764215570325529),(617,136351656632435),(618,3549842615918109361077195423080470),(619,1139547610090717298),(620,292766415130460189),(621,53332153073696),(622,9150593966940214902880),(623,118209782112370),(625,1134993975435706398),(626,9335174015265684258930),(627,127558852731046),(628,67078129066031),(629,1080990366084055158),(630,67078330409070),(631,1139543210835968173),(632,123706803429521),(633,67077927714919),(634,1843353),(643,72541379050628160912834585),(647,1085466478256726161),(648,15503909069),(649,7919788142),(650,134698564010044),(652,720663361889681553),(658,72543444887774695153459226),(659,132506990280849),(662,68727597850732),(663,14026547232),(664,138550948315246),(665,11677851755),(666,13288218639),(667,131956831371382),(668,67077927714903),(669,711654510145839137),(670,131953073274998),(671,139100435169308),(672,123157516566560),(673,74960263297668294092652576),(676,16980386007),(678,100066095005750),(679,1139547608681250930),(681,6862900447730471485473),(682,648585424469876752),(683,12281888878),(684,614087779435502952667635114014),(685,8264852999535111446559),(686,8855446028775244783712),(687,549505682912428097),(688,963870384003596343),(689,10671218795),(691,117570471193471488694116358),(692,1035945575596540038),(693,14315123789751604543522),(694,105560565874735),(695,15089733908562725388294),(696,4464621008333423632416),(698,1121528813870399703),(699,1135039612819472587),(700,1116992773615968284),(701,149741191130541283453327168935843458269218),(702,1080990362594336823),(703,1121528812326559913),(704,711649014735487006),(706,1080950782457413665),(708,436884901741330463),(709,4243142982560129671199),(710,1035908187906162790),(712,644050484533125145),(714,1080944184179867760),(717,1135039059975954544),(718,1116972981198831736),(719,80273610948714),(720,391843406298734618),(721,67706930150784253347766352),(725,127007150432391),(734,132504641216647),(750,118211191062552),(769,127008761110663),(775,9150593972440189042721),(787,136905372778721),(788,9298167925027515932703),(792,9150666030035837517881),(798,98968060395688),(800,562985691509030944),(807,9187564043225508741272),(808,508942495175229454),(809,138555177181388),(813,3947895998188370518033),(814,14429569159),(829,138554640228577),(839,864793390956265536),(857,1035930181091385402),(858,76170591614788971497127968),(860,62128917184544),(862,1013415479879106593),(867,123707944321057),(881,1080990367291924544),(884,8486322015906839584791),(888,16175136968),(890,136905372786888),(891,8855148803294063091727),(892,209),(893,13557637262),(894,1974481),(897,114360954486923),(898,14430077081),(899,12281831531),(900,131953878491194),(902,1117024664487215319),(905,14027423889),(906,1712273),(908,136904701657289),(909,12550840443),(910,75264524642039038728437792),(913,13959807047),(914,1302574),(915,2176927487474480160785),(916,136354878636151),(920,136353804632183),(921,1622158),(922,136354878374007),(925,1008893187613794337),(927,123708346867854),(928,14362820694),(931,36876296263881447094837295),(932,247715573772001294),(933,1035927977571672118),(935,12952387614),(938,58034195013916011658469390),(940,864771402066083904),(941,1008886590141939808),(942,1843409),(943,127008023118026),(946,864793390955888687),(947,123159665287320),(950,16175128801),(951,515043810768819082324989821067),(952,5111761500860208601406340132626464),(953,1135043459901522039),(954,106108710928407),(955,963875885588340800),(956,963870386419589150),(957,623965305298594712272333176848),(959,2072776),(961,9150593972441799458873),(962,1117010367815278650),(963,1117010365936230430),(964,1116992773750186014),(965,1008911880251637793),(968,1116998272918937664),(969,1117015865104982112),(979,1139543210634641553),(982,15101255883),(984,1663176),(985,131951999442974),(987,1035951071812313184),(988,8486340029205837258813),(989,1008911876761067551),(990,98416425255046),(991,1008885488482263073),(994,132505111175335),(995,8855274911783164182555),(998,8486340030308973068315),(1002,16107552879),(1003,123152752181295),(1004,123156980162656),(1005,68727597850680),(1006,127007552815239),(1007,4501487472134567878682),(1010,517946946456313882),(1013,132504641192071),(1016,4058765613814977445902),(1019,1008911880251326497),(1021,1116998267818156087),(1022,562985691509047338),(1025,517946396499173398),(1029,1008893738108371040),(1030,810742502202261534),(1033,806209208243904534),(1034,864778000343957537),(1036,569500175105554534359414202398),(1038,12214722614),(1040,132504439890062),(1044,517946396499173414),(1045,224308023312483),(1047,644075223075119146),(1050,4464643520833666670617),(1052,139103254085660),(1058,1843415),(1061,810742502202245148),(1064,1080959577744744497),(1068,7489927593560938135594),(1069,1117019162029252638),(1072,127008023068814),(1073,1843400),(1074,1121530463137489065),(1077,1040455773166362759),(1080,118211460284617),(1081,118211594076295),(1083,16711950540),(1086,6715263390866586460175),(1087,6715398548333900587023),(1089,14094540954),(1090,562985691509047322),(1098,1121528813870252208),(1099,15101165721),(1100,138554640236752),(1102,265729972281516054),(1103,1080966173405634672),(1104,127008023134358),(1105,7674737343058112921744),(1108,1135039612819472588),(1109,1008911880251736097),(1110,16980435143),(1112,114362699333767),(1113,114905475194911),(1115,864793391291850816),(1117,9335169526511208890568),(1120,1135039612752502985),(1123,127008761045127),(1124,126456051982451),(1127,16980582625),(1130,2040033),(1131,6862891410292029530143),(1134,391843406298734606),(1136,1121528814205984976),(1138,53331683188767),(1140,563014832325771329),(1142,62128916791313),(1143,1022385842474016842),(1146,837769589873303595),(1148,1008911879848673313),(1149,1135044011470151888),(1151,4611978784841914384401),(1157,123615100291544634567647238),(1158,117269494144196338226946082),(1161,13959225359),(1163,1135044011469701289),(1165,4612230989720387518496),(1166,16980582553),(1167,118211594018951),(1168,6510092317),(1170,819754099772031030),(1171,14429692057),(1174,391843957598109727),(1176,5903674262249740050567),(1179,1008905284121591904),(1180,63475173277808086433841299),(1182,138554640040137),(1183,1135039612752363721),(1184,16711778457),(1185,4612194960923368480800),(1186,1638557),(1187,16711868620),(1189,16912957563),(1190,9335174030106943537182),(1191,1654926),(1193,616566985867709923645450575904),(1194,1117019164310954048),(1197,16980582615),(1201,127558852821207),(1203,1433739),(1204,131953610055734),(1205,5866722220709424185450),(1206,15100780697),(1208,70427603630808318149271692),(1209,819735406262214710),(1213,68727396507755),(1214,1008893188419747873),(1216,136351925100664),(1218,118211459817607),(1220,127008761372838),(1224,102265185591326),(1226,123708615549073),(1227,1135009371282956318),(1228,9187347845151808798750),(1229,508942495779250208),(1230,1117015865843179616),(1232,9298167906338033598497),(1238,15101255837),(1241,16711950539),(1243,98967590600810),(1247,126451824091242),(1248,15435948079),(1249,1035926881885814886),(1251,1139544862251032757),(1255,292759816382890001),(1261,138550948356203),(1262,1135039062525976672),(1263,4612194984015730008111),(1266,102266796204086),(1268,13960265743),(1269,127007552839815),(1270,563014832191529019),(1272,16174424203),(1273,797205857883873312),(1274,1121530463808970936),(1275,562985691509096480),(1279,1080966172666880043),(1280,9298280541963417206992),(1282,138549069307934),(1285,1116994974384054330),(1287,16174940336),(1288,1117010364996706320),(1291,126456320352314),(1293,8855301930079440609313),(1294,864774697848676383),(1298,711654513232846881),(1300,1117010365802012700),(1301,1117024663345487984),(1304,126456320450662),(1306,1117019163908300858),(1307,92369178402950),(1308,1022435325195247754),(1310,1080990362393010288),(1311,1116971880411979792),(1313,1135009369000632363),(1316,123157785567328),(1319,138553901154415),(1325,4464621008332886638617),(1330,56825306493165181198278796),(1331,8486367051903113371681),(1334,126456723005504),(1337,16174891206),(1338,126454441304094),(1344,8855473083357954695207),(1345,1531950),(1346,8855446047466539458593),(1353,265729972281516046),(1359,1581102),(1361,136903627776145),(1367,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c42148a8508d5 0x56c27a85da8233 0x16ea0adc5fb150a 0x286c0b580c50a32) (w 0x50c0ad842b0d8a 0xc0c17986970142 0x1a5c31881190dda 0xcd401782990d0a)) (q (w 0xc0c28a402f805e 0xcc413a8697032a 0xba08cc6ed0566 0x462017c66f0536) (w 0x11aa08cc6850b36 0x46601781190852 0x1440adc157036d 0x1a5c08c833f0c2e))) (q (q (w 0x2a0a017c02f0662 0xbc030811306f2 0xbe017832f0d2e 0x1ef4089848d009d) (w 0xbc44f80050012 0x1ff40fa80888233 0xcf406a89ff08ca 0x1b8434283310d2e)) (q (w 0x10c44e3808882f3 0x22400b86ec8113 0x226370868508ca 0x27c2ed8177043d) (w 0x185a04fc42b0d8a 0x55c13840ef81de 0x27c36281778d2e 0x220c34280ef0856)))) (q (q (q (w 0x5e433786170182 0x22406a83410d6e 0x44c0bc827b050e 0x243de809b04be) (w 0xbc05280a1000a 0x55c15440898232 0xc9c1d9409b8c2e 0x185c215875d0b0a)) (q (w 0x111429a88dc813f 0x185c04f86c50136 0x30408983f2813f 0x29635b866f0c2e) (w 0x1adc0528369013d 0x14f204fc33b0cde 0xbc00c80a58226 0xbc44f80a481df))) (q (q (w 0x16ec0aa846a814b 0x10ac4a786c500de 0x4661a08617083a 0x1adc08c858511b9) (w 0x4661a0861707c6 0x46402d841d129d 0x5e61ac86d88233 0x46619e81190cdd)) (q (w 0x1bdc3ea832f007d 0xcec08c80d50c2e 0x4d448983f4836f 0x1b120fac3dd0182) (w 0x26c2c283f712da 0x1a5c19d861703ea 0x1adc0898715065e 0x6dc19b866f07c6))))) (q (q (q (q (w 0x26c08c80a48137 0x2961a080ee8137 0x4d40ab83050d89 0x15ac2b382af0026) (w 0x18ec31882bb0572 0x1a5c30b82990da2 0x994401819d0d0a 0xbb434286e103ca)) (q (w 0x6408980b105de 0xc0c052802f04ca 0x1a1421886ed0d2e 0x224146827a8027) (w 0xaf42274089805e 0x4c05380a90bb6 0x185c342802f0d2e 0x26c14c8089014a))) (q (q (w 0x4e07783330142 0x1492044c7c70a0d 0x73400c85370906 0x16143e380890bb6) (w 0x44c05286170026 0x4e0778297005e 0xcdc04f40898672 0x36c0bc409b8026)) (q (w 0x73400283370112 0x26c00986e1005e 0x4e0b78518800b 0xbe34283030591) (w 0x2044c19d0add 0x6744854001833a 0x27e0ce85668137 0x5204cc19d0131)))) (q (q (q (w 0x6740e14015833a 0x1760ce805c8143 0x5da052c0d310e5 0x21141f786c5065e) (w 0x3be0398594814f 0x156a089c33903fd 0xa6404841198252 0x46608c82028123)) (q (w 0x13ca088c1290221 0x12c4279416f896a 0x5e63c484a882ef 0x1e120cec6fd0761) (w 0x28a43c38a110e4e 0x16e41188352836f 0x13c29986830bf2 0x17ba0dbc0d5036e))) (q (q (w 0x16c430586770242 0xdb44a28051036e 0x34419888ad11f6 0x27c4187833f066e) (w 0x1cc06a8a730dfa 0x19da090c399129e 0x70e30581b78eaa 0x17dc0f2c4b90141)) (q (w 0x7d62d285f50bca 0x19fc340862503c9 0x7960fa8a930b5e 0x70c0f283e706ad) (w 0x85a0e1c0d500a2 0x796099834f05ce 0x88c0e184311131 0x253c02d80730242)))))) (q (q (q (q (q (w 0xc4f886fd14e6 0xcfc19b80d10662 0x1a42090c399061e 0x7fe19881f584e2) (w 0x13c27e840b0d35 0xc3c3a080d110c6 0x1a5c20983370732 0x22a101c1210662)) (q (w 0x1c544a2804d0706 0x287402883b507ca 0x1a440ff81430f16 0x24001860b0406) (w 0x1dba0ffc33f0662 0x1cec1c083e50e2a 0x50c02889450856 0x7ba101c0090006))) (q (q (w 0x12c381808d03f6 0x1c541d7804d0706 0x16ba025c39900ce 0x111401f81e50772) (w 0x14bc1d6403f89c6 0xcc401f877106da 0xcdc3ea86b5066e 0x16c039885101aa)) (q (w 0xcdc218804b052a 0x7fc1018121061e 0xfe198833f0732 0x70c025c36d08a1) (w 0x344198805b00e6 0xfc14a8067066e 0xfe19f8399061e 0xd144a780670991)))) (q (q (q (w 0xfc3bf8945067a 0x7fc1018121066e 0xfe198833f0732 0x70c046c36d0715) (w 0xa5402d806700e6 0xfc215875d10c6 0x3441988399061e 0x253a01fc33f066e)) (q (w 0xfe1cc803f0082 0x13e43a085750d11 0x14cc47441218a06 0x4841988677007e) (w 0x73419e868b0d06 0xcf40954121807e 0x1efc47f41c381a2 0x51e1988695028e))) (q (q (w 0x51c038816d0c29 0x70c37386950606 0xcf406a89f10662 0x16e2090c1210732) (w 0x27c409085c102ca 0x7da090c33d01aa 0x140c3a0414786e6 0xfc0a384c30242)) (q (w 0xfb402383e88243 0x51e01f83990012 0x5363c5814d05d1 0x13c0b6c9c1155d) (w 0x79609080d10387 0x3520f0c39903c1 0x184c3e6807307f2 0x7be1cc84430762))))) (q (q (q (q (w 0xedc1e385a30d81 0x16dc36f81e103de 0x1d040f285010d26 0x27c401f8331028e) (w 0x186a090c3370242 0x187430a840f08ce 0xcfc2c288ab102a 0x48401f81110662)) (q (w 0x1f4200861a828f 0x182401284f90382 0x1f62d3860b0c2e 0x9428184010e81) (w 0xcc40db803f01a2 0x1a241a985fe83c3 0x6dc01284f9147e 0xfc068833103c2))) (q (q (w 0x17ec1a985ba836f 0x11f20f0c6970d0a 0x1f40f081b7069e 0x1c403980d5071e) (w 0xfc068805b00ce 0xcc41a281470242 0xe141d64073852a 0xfa41cc894506d6)) (q (w 0x43c01f83990012 0xfa2039c33700e6 0xfc1cc8009099e 0xe343bf403f80e6) (w 0x10437d877e80fb 0xfe0398399007e 0x2052039c473009d 0x48645582e909e2)))) (q (q (q (w 0x51e337843f0cc1 0x6de3d980c112d1 0x1a5434183df0dc9 0x18420f0c6e70cda) (w 0xdea09fc0d5027e 0x55416f41e58006 0xcbc2758243132e 0xfc011803d0a16)) (q (w 0x2400183e50862 0x1c4033897d14e6 0x259c0f28399052a 0x5620f7c42b03cb) (w 0x7940f781f789ea 0x79614a807100ce 0x259c431875d0119 0x7be14a8071011b))) (q (q (w 0x7bc4be804b1289 0x1c4033839903ca 0x73406d404b852a 0x3344b3803f0006) (w 0x14144b380d50032 0x8c1cc804b061e 0x4d42ac404b807e 0xf4206840b0186)) (q (w 0x12c02d896701aa 0x1c401f808d10c6 0x218c3ae8871052a 0x2704289408d8732) (w 0xc3c464896701aa 0xe641e0803f0732 0x16b4476866e81b7 0xc456837a83cb))))))) (q (q (q (q (q (q (w 0x23b42d3400381b6 0xc9c0f241ef8c2e 0x29cc0d7813f03de 0x1c403389670006) (w 0xf4046804b052a 0x36c00483e9007e 0x12c13840038732 0x12c14a805b08be)) (q (w 0xfc06d803d011a 0x12e0b286148013 0x24033c61d0ef2 0x1c44b380d50006) (w 0xe06d803f052a 0xc02083990339 0x30443f81328013 0x2324126846080e3))) (q (q (w 0x19bc234865e811b 0xf409880c10cda 0x23400480fd049a 0xfc001811b08b6) (w 0x163c250839281b7 0x197c04480e70936 0x1d2c336866f11ea 0xdf406080bb0c42)) (q (w 0x1f433a419d9382 0x10408780fd084e 0x35401f80030236 0x67401e812f12ce) (w 0xdf409881330022 0x270407e803501b6 0x46c004896701aa 0x13a008c03f0006)))) (q (q (q (w 0x2344e080359322 0x934023407d88b6 0xfc001811b08b6 0x11c1be81a0808f) (w 0x1f400880230b0a 0x259c06a803f0012 0xc08a811b021e 0x461be812e8013)) (q (w 0x10408780b912f9 0x11e0048003022a 0x43c02383c903ed 0xc02083b1022a) (w 0x264415140478732 0x35401f87790c2a 0x218408a811b12ce 0xe6400180410012))) (q (q (w 0x2e4038813080fb 0x218401e80fd12ce 0xc02083990012 0xe03e8047007e) (w 0xaaa004c9c101a9 0xfe15f8279099a 0x13a020ca4f009d 0x56c0a440478e52)) (q (w 0xac2038c6970c2e 0x1f607584410682 0x1f406dc33507cd 0x14cc07588f902a2) (w 0x36a03ec44100fa 0x5542dc40db8666 0x36e199853301b6 0x16e2075c3410f15))))) (q (q (q (q (w 0x110406d80eb0a66 0x5ac2b1869481d7 0x110406d878b01d6 0x3ae256861681b7) (w 0x3f633b81570c11 0x43e30e81570d39 0x182208dc2651069 0x1f4027412f91ae)) (q (w 0x52419789908293 0xcc4011815103da 0x28dc0494149866a 0x14c1258aa3130a) (w 0x50c0b382db1332 0xdcc0e6847882b7 0x6760d281ad04b6 0x141441480ed055d))) (q (q (w 0x13a076c19d04ca 0x5fc0ca419d848e 0x139c0ce417b82f6 0x944049897103a6) (w 0xf54160817b101a 0x251c1df805503b2 0x56c0e4874f01da 0x289419781610aa6)) (q (w 0xcc4011814302ce 0x5240a8807d0882 0x13841634093866a 0x722076c4870a3a) (w 0x6520a4c33105c6 0x77a0a8c291050e 0x13a049c0930882 0x1d7c249415b83da)))) (q (q (q (w 0x100437887b104a6 0x5ee1e38a0f07fe 0x1f64105817302a1 0x52449b831d06b6) (w 0x24c19981430542 0x13720a4c3310046 0x1f64198832f1492 0xcc426e415185b6)) (q (w 0xa8c07687b68343 0xbec198891713ba 0x1b2c361814306b6 0xd6c524832509ba) (w 0x50c3ec81510622 0xccc06a80930662 0xa8a076c9ad0292 0x5264ce86c31492))) (q (q (w 0xa8c24c84530475 0x124436189dd03ce 0xb540b88447080a 0x19f406a833102c2) (w 0x12cc197820b0292 0x92c4d686c5126e 0x8c076825704a2 0xccc06a80930662)) (q (w 0x24c42281188127 0x26b40b34093866a 0x24e19a809302b2 0x3b630081b30bf5) (w 0x24a08cc4030125 0x52c49b4149924e 0x15a0a8c84b101a 0xd6c38280f90df2)))))) (q (q (q (q (q (w 0x54404981430496 0x24c08c81490306 0x54619983e680af 0x54420481ed0069) (w 0x24c19783310046 0x54629d86c2806b 0x14140978017153d 0x19f20acc3310046)) (q (w 0x5440ac85f3054a 0x5420acc3310046 0x40417d8a490fbe 0x35401a85f30cfa) (w 0x15c08c81490666 0xcc4204857882cf 0xc8c4d0815112f6 0x52c2fd81190126))) (q (q (w 0x5c40fe832c82e3 0x15c0a4809302ce 0x149a01ac32f006a 0xd412b80570412) (w 0xcb43d3870482cf 0xd412b832f02ce 0xd60a4809300ae 0x186a02bc1730329)) (q (w 0x131424e81590a5a 0x26842048057033e 0x52417d82930512 0x95c1ad831f0232) (w 0xd40a1809305a6 0x52c076805682b3 0x4043f2805681db 0x56c07685f30cfa)))) (q (q (q (w 0x46417d83310046 0x185c0a585fa80af 0x15c25987d901db 0xa24199840901aa) (w 0x50c1ad831f0526 0xd416981490232 0x1b1201ac1590126 0x15e4027405781da)) (q (w 0x24c198814b0812 0x5240ac80570966 0xd412280d50232 0x24c20481a081db) (w 0x15c07680d50966 0x91408c814902b2 0x12cc0ad40ed806a 0x24c19880230812))) (q (q (w 0xd412280d501da 0x4640a4815900ae 0xb7c0a58996806b 0x52401a81fd0916) (w 0xd619780930232 0x46401a814912f9 0x1d432e4035866a 0x1d622d831280af)) (q (w 0x24e01a89ad00a1 0x101c1c040ed80ae 0x1ac0454119928a 0x22ac0a1870500aa) (w 0x3b41c0878b0056 0x1b0202ac03500ae 0x3f433e408b94ce 0x3b438a878a81fb))))) (q (q (q (q (w 0x15601a805700aa 0x15e01a81191155 0x15a076c10f0d95 0x35c09c40578126) (w 0xcc06780128127 0x1d640b58169001e 0x24c02a80350eb6 0x3e0018057108a)) (q (w 0x454085828f1015 0x15c0498845001e 0x1652007c055006a 0x1bc06a4033800a) (w 0x15608980d4806b 0x54402bc4311295 0x24e2208335065e 0x58c2fc833b00ad))) (q (q (w 0x110404986950fee 0x58c49885f88127 0x50c47c86950f7e 0x2512067c4410fee) (w 0x167c02680650482 0x1efc0b185f9019e 0x1fdc0a188f90d2a 0x424009404d8882)) (q (w 0x58c2fc804d018a 0x1a543fb88f90f7e 0x25ac07440138882 0x3d44db401d803a) (w 0x50c0098321063a 0x1c8c1f9404d824a 0x20404280fb0162 0xb4c056835b010e)))) (q (q (q (w 0x7a40a18053136e 0x60c0078331024e 0x3ca029c013009a 0xd741d9401d803a) (w 0xac04186150ad2 0x19b400e80fb066a 0x299437c84210662 0x7241ad89b7015a)) (q (w 0x1340c1800f0286 0xe7a00ec0530026 0x92c02986f901f2 0x60c00e82d3136e) (w 0x299200ec013009a 0x14c00e80a9021a 0x49c027401d809a 0x3c049807d0662))) (q (q (w 0x7600e85d90026 0x24c00e80db009d 0x3c0098331024e 0x14ec19a8012803b) (w 0x761388013803a 0x13a015c22f009d 0x2604027404d8ef2 0x196183801e80a7)) (q (w 0xfc203ec1eb0fb5 0xd8c09a403f807e 0x743614081857a 0xee1a3803a8107) (w 0x922042c6411006 0x30401f408788fe 0x1b7425a86e4807f 0x2a625a866c8127)))))))) (q (q (q (q (q (q (q (w 0x2b653a86e90182 0x3160c381850435 0x33e33784b10cd5 0x1b9a06bc2050bf5) (w 0x27da06dc6ed095e 0x25ec33740e9823e 0x43449c40f38cda 0x31e1598275018e)) (q (w 0x131a07aca49009d 0xc540f440f993e6 0x4261ef86ca81f7 0x42e02d88210949) (w 0x258a087c7070d05 0x73438641158246 0x1c240274119845e 0x1de03b80ee8247))) (q (q (w 0x4d2077c9df0d39 0x2434099809f017e 0xfc3a041258426 0xdb41e283ac824f) (w 0xae007802a8273 0x50e007822f0a25 0x3640a4c3a30e81 0xc0e686030b3a)) (q (w 0x134c185414b8dca 0x6320a5c0190296 0x180c001898901b2 0x64276814a81b3) (w 0x54c15f811482a3 0x1c1c372415989f2 0xc0421885f882c7 0x19020b3c125069e)))) (q (q (q (w 0x14cc0b386e7024a 0x1d04161833d01aa 0x4920b3c1cd01b2 0x354179825d05fa) (w 0x1d040878167067a 0x43e0b181cd01b2 0x18da092c7070d9d 0x43e092810f0e0e)) (q (w 0xf32092c33d0fa9 0x63404a80b10192 0x19cc001898910d6 0x8dc08985be812b) (w 0x15ac02e823c8193 0x190c36a84bb0192 0x19cc15c82bb0182 0x200c3798303069e))) (q (q (w 0x30421e85ff0862 0x12dc29980950e82 0x1a2436486e50ce6 0x2560a8810f039a) (w 0xdcc382812d0899 0x3260e6842d024e 0x11d4064828b0d15 0x544087854b0cbe)) (q (w 0xc0429f40c9812a 0x43c15f8152824f 0x19b2096c09502a2 0x49c17941638b16) (w 0x7340ac8741007e 0x43c064854b025a 0x19d2093c09502a2 0x49c096891b007e))))) (q (q (q (q (w 0x25406481590e82 0x544087854b039a 0x1b9425786ea807f 0x58c2578032812b) (w 0x1d044638095057e 0x25a438687090faa 0x7340a8810f007e 0x44c299403f8006)) (q (w 0x4a43fb878b0286 0x12bc0a140c9807e 0x1fdc0ab80c90d8a 0x52201fc129007e) (w 0x73419580d9096e 0x98438240c98d2a 0x43e08a826f088a 0x23741db835d13d1))) (q (q (w 0x7340878741046a 0x198418486910d36 0x32601f80c9007e 0x1a74089801701a9) (w 0x324455878b0862 0xc2434a86770252 0x1a5418483d9007e 0x228200bc019007e)) (q (w 0xc0b980d91472 0x32642c8224807f 0x10f2087c05b0ca1 0x9c436441158182) (w 0x4b6094860f024f 0x3f20a1c4d90bf1 0x157a0a4c129079e 0xfc3a084fd01a2)))) (q (q (q (w 0x1f620a8c017025a 0x5461388151067a 0x1c063c0c7070d 0x4a40a883811156) (w 0x93a003c003002e 0x20e20a8c73109fe 0x9c43c1867d0752 0x19f43338109000e)) (q (w 0x426096800704e2 0x1e2c08987d90291 0x15740ab81290fee 0x3f43fb81570a52) (w 0x4b400381510212 0x22ac13840078252 0x126c1c88425021a 0x6ec15981b508a6))) (q (q (w 0x12dc0f38003007e 0x19dc09480170656 0x1c348869500b2 0x3f600381f4802f) (w 0x1d6437e805b0fb9 0x42600182b3026a 0x1c00b87910d1d 0x12bc08980ea802f)) (q (w 0x3f43c580170a66 0x4a400386950d22 0x28ac2378772800f 0x157c0a540178f0a) (w 0x73406c822f01a2 0x43621585f881fb 0x123c34180b5113a 0x3543a080fd096e)))))) (q (q (q (q (q (w 0x3642168897067a 0x13a05ac007039a 0x34405a80fd8ada 0x3540e680d9045e) (w 0x2d6003867b067a 0x2d408c833d0a79 0x34401540b581a2 0x10a433d833d0faa)) (q (w 0x1a015c007016a 0x1c33d80b58852 0x155c01f80168227 0x49405a802b0226) (w 0x13f44f640178226 0x1a6c34a86970d3a 0x44c05a80170cee 0x5e015803f0e82))) (q (q (w 0x1c00b842b0221 0xae03780b8802f 0x252c1278969004d 0x1c00b80b50cf6) (w 0x2541ef80da80df 0x1cc4091830b0227 0x252c33d806f108a 0x1be00b8007016a)) (q (w 0x19ec05ac9ed0d2d 0x1a543c884290d3a 0x5c003806f0cee 0x5c09486c6802f) (w 0x2d434e4007800e 0x13a00bc6770d2a 0x11cc00c806f942e 0xf3c37240b5800e)))) (q (q (q (w 0x1c08cc4730126 0x640038072824b 0x2a6054866a80e7 0x58c3a0811b0bb9) (w 0x1ee208dc0a9057e 0x4b625a87e50862 0x4b40a4c4310f99 0xcf4054811b096a)) (q (w 0x11cc09480730012 0x2d4092842d000e 0x2d62d0874080e7 0x1be24b847300dd) (w 0x1cc24b84730081 0x4640374041800e 0x2a208cc00700e6 0x70c027811b87be))) (q (q (w 0x125c23980410232 0x106003807300de 0x1a5434988b702dd 0x1a4a020c041000e) (w 0x13a037c69502de 0xeca039c007146a 0x10c42ff41198dfa 0x1b7a092c1010de6)) (q (w 0x49402784fb0292 0x496003812900e6 0x9c407b412d81a2 0x95433640f78d16) (w 0x14a4175812d1302 0x13a07bc12501ee 0x6441d241258e6a 0x6d40018173011e))))) (q (q (q (q (w 0x6443f588ba811f 0x116c047412d82fa 0x104003804f0e52 0x3440a4c007024a) (w 0x279412680b48297 0x3dc0a4814b08b6 0x1ca05ac041000e 0x5cc03a407381a2)) (q (w 0x14ac003804700eb 0x2d403985230082 0x2d41c4804e80e7 0x1ce03980070e6a) (w 0x2d60398007142d 0xafc3a080ad09a9 0x4a40b680a9049a 0x8fc0f9845b0a96))) (q (q (w 0x1cc04980030012 0x1cc1158041000e 0x1cc0038a4f000e 0x24c0b6811a8013) (w 0x2d40048073000e 0x2554536868e8013 0x11a004c0070012 0x1060038009001e)) (q (w 0x2402081571491 0x2409480510856 0x11c3638432808f 0x24003812902ae) (w 0x11c02c8040808f 0x12e402a814c8083 0x11c34980410dc6 0x2609480070012)))) (q (q (q (w 0x22543e2821d04b1 0x4ec3784041850a 0x10623f8041008f 0x1ce0bf82d70a39) (w 0x2a00ac0c50029 0xb2c139809d10ca 0x2a609483fc8127 0x2b64a2848901f1)) (q (w 0x39a05ac01d1491 0x31633e86cb093e 0x1112068c33102a5 0xd74073c1350a6a) (w 0xd7439f855481ef 0xe840d887f081f3 0x34600880d08237 0x42c1811b0039))) (q (q (w 0x197c2318133020e 0x21fa000c3310c42 0x17aa083c05b0172 0x197c54980010a9a) (w 0x1dd41988333020e 0x93c3a080bb017e 0x41c09a40018662 0x619880010666)) (q (w 0x292436181a30e8d 0x253c04d83910b2e 0x23742d0805b00c6 0x118c19980d50c5e) (w 0x9c43a080d10002 0x17c05780f88137 0x1d0400088dd00b6 0xccc06a83310e62))))))) (q (q (q (q (q (q (w 0x2ec04d867c8177 0x9c407a409b84e2 0x9c44ce809b108a 0x20aa04dc09b108a) (w 0x79c0c5849b0112 0x20c18285f88113 0xe4408281010112 0x2ee05c85ae8113)) (q (w 0x18c02f894f0112 0x4d4098805b006e 0x58400084630182 0x34404d833301aa) (w 0x228448f82c48003 0x251c0b98409022e 0xcc40008741080a 0x604d80d10252))) (q (q (w 0x74044c3330a65 0xcc440e401d8002 0x2fe19987d88137 0x227419985330219) (w 0x405f809b0182 0x1a0a00ec01d0e82 0x76000801d0112 0x744228271017d)) (q (w 0x3c07d40018002 0x14cc00987d8803b 0x95c0f189448113 0x4e00986c28137) (w 0xa8a05ac5290169 0xeac0ea40bf8a16 0x2fc00940d180d6 0x2d406a800f03d2)))) (q (q (q (w 0xccc19880010046 0xe4447780d0817f 0x251405c868b0272 0x4bc34183310862) (w 0x19f40aa85af0252 0x2fc3428001017e 0x16bc094812f0136 0x2fc000867d02aa)) (q (w 0x2bc29e409b8666 0x3c0f4850b0136 0xccc19880010046 0x672000c09b0eda) (w 0x234151409b8456 0x116c041833301aa 0x4aa05fc0010662 0x2fa041c0830666))) (q (q (w 0xa0c04c40b5816a 0x6b403182af055a 0xde0988135006e 0x6412687410182) (w 0x1a0419980d508b6 0x2d432f80010d66 0x4ba031c0bf0662 0x19f4094806300ae)) (q (w 0x14da02bc0bf016a 0x116c0468057015e 0x1062000c0010662 0x5ec46a8429127a) (w 0x4031c3c709ea 0xcd44c8800180ae 0x266288894680af 0x91c0f6850b0e82))))) (q (q (q (q (w 0x40c02b80830002 0x45a02bc0010662 0x1ecc0274083880a 0x2fe4638594816b) (w 0x3461b8826309ad 0x3d62a7894709c9 0x67207cc1610339 0x2bc05a40fb9296)) (q (w 0x65a05ac00103da 0x6e406a41058326 0x43610681f0820f 0x35208dc20d0685) (w 0x8343ea407980f2 0x4ae10681be8253 0x352097c20d1145 0x83424a4131932a))) (q (q (w 0x8610680208267 0x99a0a4c20d039d 0x231c06a414b841a 0x55e10683e682ab) (w 0x4fa090c12101a9 0x21c06a413f841a 0x2261068088810f 0x42a03bc07701a9)) (q (w 0x2fc06a410b841a 0x5662d580d4817f 0x7a2015c02b01a9 0x58e15380d5801e) (w 0x25ea0b3c42900ad 0x2d430b84010ef2 0x430a80570662 0x15c000861d00c6)))) (q (q (q (w 0x197a02bc167066a 0x18e067866b0696 0xcc400080570205 0xf1c03c839c8003) (w 0x21dc21a881480af 0x482067c40f016b 0xec3204103860a 0x48639286088077)) (q (w 0x178a0b3c7250c15 0x584185416989b2 0x5b61be857c82d7 0x5c634b82cf0d29) (w 0x5ee282837d0002 0x400387250f65 0xca2003c01102da 0x45c03c87b3038a))) (q (q (w 0x73438c85050906 0xaf44a085d880f3 0x12bc2c5817d885a 0x9940038079007a) (w 0xa640b6817b0e12 0xca003c0110f66 0x55400380338006 0x1e392816d039a)) (q (w 0x55634b84af0d29 0x21625786cf0109 0x2140018005017d 0x2403c803d036e) (w 0x7341be82990f66 0x99400380db02da 0x400881550e12 0x1c9407540078e4a)))))) (q (q (q (q (q (w 0x1e600984af0d8a 0x1e43d981030011 0x4439280858002 0x8cc0cd4007800e) (w 0x4a402740118dc2 0x14141be8007017f 0x34414481c6800f 0x40e003829906e2)) (q (w 0x48a0b6c0090241 0x40b6412382c2 0x1ccc2c885cc82db 0x433b83730812) (w 0x1acc285803d1416 0x48609082990246 0x1a1409082330a85 0x13a2091c0010cee))) (q (q (w 0x408d417b82c2 0x142c01e831902ff 0x48c081845b02f6 0x48434280070532) (w 0x5ee12384e88247 0x13a428580990079 0x15c4344829902f6 0x1a1409081231296)) (q (w 0x82090c0010cee 0x100401e41238632 0x10c44ed417b8a16 0x1a0c000811d009e) (w 0x48406a850b0e12 0x35428585310852 0x56a090c7090242 0x5c20adc0010012)))) (q (q (q (w 0x60e000800903da 0x12bc15f801b0d85 0x7b40c1804f012a 0x185a00dc0010012) (w 0x2fc00080090e4a 0x400481ed0036 0xd411084388037 0x240f682ce812b)) (q (w 0x6e00d80130002 0x6c30b80bf0e49 0x6e000800903da 0x264400980110e49) (w 0x2400d80590a52 0x4609082990002 0x40b8895b0eed 0x6e008829902c2))) (q (q (w 0x8a412e82b7088d 0x404a80cb095e 0x256003810308b6 0xb242ec840904d9) (w 0x12bc06b81010602 0x48414c809502d6 0xf200dc01b0022 0x6c04ac50b12b6)) (q (w 0x12a200dc0110532 0x256c3bc416b8e4a 0x584000801b02d6 0x6e00887250532) (w 0x48421881150bf5 0x185c362895b007a 0xa64008801b0e4a 0x1e603c801c8037))))) (q (q (q (q (w 0x6e0b080010036 0x408d81230ac1 0x116c003829902c2 0x6c09480110206) (w 0x400481668037 0x6c0aa80fa8207 0x6c00b41158002 0x2643bb40178002)) (q (w 0x4414c8115002e 0x252c04d40178002 0x36c027409b8036 0x14c208ac01b1296) (w 0x8a4320411b8036 0x46c25780010056 0x48400b809b022a 0xac1ca83da822b))) (q (q (w 0x16540ac81070fba 0x26c002800300ee 0xbc2ed4005822a 0xf404c809a80ef) (w 0x1400882990a16 0x4a400d80fa800b 0x4a408d409b800a 0x290c10a40fb800a)) (q (w 0x1400b82330036 0x484119864101f6 0x185a07dc005002e 0x102409185db005e) (w 0x5c00880070532 0x142c01e801b0dda 0xa6404d80fb009e 0x14094801b1296)))) (q (q (q (w 0x405f8078800b 0x354285801b1296 0x1640b84005800a 0x10043c840078002) (w 0x1414c80070eee 0x1c940bc40078002 0xa6405780010012 0x4600288cf000a)) (q (w 0x4400bc94b02b5 0x4400381210226 0xbe00885308037 0x1e64b6889d01ad) (w 0xc0c25782c90bb1 0x1e406d807701b6 0xa64200803d036e 0x4400d806d005e))) (q (q (w 0x1c940908005000e 0x1414c801b02f6 0x7b44c8818e800f 0x6e00380010012) (w 0x1c017c1290195 0xa6400d817b000f 0x10a4002401b800a 0x37400340058a62)) (q (w 0x74003c1210036 0x4400380851296 0x142c00240118e4a 0x44094800701aa) (w 0x1a541518102800b 0x402c80050122 0x47c2188168800f 0x5b40008009000e))))))))) (q (q (q (q (q (q (q (q (w 0x402a878b0532 0x462148725000a 0x28c200dc0550f15 0x97c0088007034e) (w 0x78c3bf4059803e 0x3c40038141000a 0x16400382bf0022 0x14048805302b6)) (q (w 0x1fec218814280a7 0x402984b70d06 0x472003c011000e 0x4c00084310a52) (w 0x2440038089009e 0x1e2148011000a 0x344143828901e9 0x251c327401186e2))) (q (q (w 0x5240a584a31282 0x254027405388fe 0x16600381610532 0x2cc01e84090bb1) (w 0x99414c880305a2 0x51425a8011142e 0x1b614c800708b6 0x25c03687251299)) (q (w 0x5f400280071382 0x45368145096a 0x1bc2036c059000e 0x11fc0e6847106fe) (w 0x1e6002800700ef 0xadc49681a5008d 0x256c01e847f07d6 0x1c9413f80478532)))) (q (q (q (w 0x1b403c850d012e 0x972042c007000a 0x11fc1f582b70422 0x75c16b84ca8123) (w 0x25c15680b70bb2 0x12dc34a8091056e 0xfac4ad803d010a 0x152c036847f00f2)) (q (w 0x1414c800100b2 0xd943784059800e 0x224392838080f3 0x1e44a08877003a) (w 0x58402c806d08fe 0x1e0028001000e 0x27dc527401d8a62 0x285c0008a6d000e))) (q (q (w 0x2704367803a80b3 0x17602e856a8077 0x172036c2370c81 0x27c442405d853e) (w 0x15ac02e82af017a 0x18cc36685b700da 0xae4132803b096a 0x1c9453a403b8576)) (q (w 0x15402c803b00bb 0x45368a17000a 0x1c4a58247149e 0x299a01dc0f91382) (w 0x22421984b50e4a 0x401d801301f2 0x15c0a68a748027 0x3e44e080550076))))) (q (q (q (q (w 0x4e00280010026 0x17201dc6fd1401 0x3e44e080010012 0xa64126803a80ab) (w 0x4c22d8007000a 0x1c00b401380aa 0xa6411c801c802f 0x5e00280170026)) (q (w 0x6a00ec7250c39 0x6e04487250112 0x400480070039 0x2414c80e8803b) (w 0x40c0b6801d0002 0x12dc0f0401d8e4a 0x5c0038299003a 0x1400d801d8002))) (q (q (w 0x106200dc001002e 0x230400e800f09ea 0x1400980070036 0x1400980770037) (w 0x2c0398766803b 0x11fc14280e11152 0x1c09e801d0dfa 0x2e00980050036)) (q (w 0x1a5434189530dcd 0x2c25b87d70112 0x6c00b80070002 0x23ea005c013000a) (w 0x4c00d8007078e 0x181a002c00b000a 0x40048005155e 0x1403140078e4a)))) (q (q (q (w 0x8ac065400b955e 0x2c22d80108027 0x23b42d64007800e 0x234079400b806a) (w 0x14003867508b6 0x22b43994007955e 0x1c333866f0016 0x40a3400b800a)) (q (w 0x1c005802b000a 0x2abc0114007955e 0x1e00280070017 0x13a00bc16109e5) (w 0x25ec30e401b80d2 0x16b44d98130803b 0x40446786750072 0x10ac2f586070012))) (q (q (w 0x197c0008661000e 0x2abc39280050cda 0x19b2003c0050016 0xae002866b06b2) (w 0xac008824f0075 0x116c00080070012 0xae0028045000a 0x1d04043815f0081)) (q (w 0x143038009027a 0xd601580070002 0xd433383c70081 0x43038009010e) (w 0x1c940158005000e 0x1e002800b155e 0x155a005c5570c0d 0x216c00386130972)))))) (q (q (q (q (q (w 0x400480050c0e 0x19ac25c81248057 0x279201ac007000a 0xac19f8035000a) (w 0x185425b800a8057 0x40048005000e 0x13e401f87868017 0xac30d86070016)) (q (w 0x2600280010012 0x1a005c2a30c29 0x279433681510546 0x2419f80050ce6) (w 0xae0bf80068013 0xd6003816108f5 0xe60b0800100dd 0x266a017c02f000d))) (q (q (w 0xd3c17e82ff0af6 0x8cc0f386330d9a 0xbc51e89bf0a02 0xd40038129000a) (w 0xeec2c640358072 0xac0d48003036a 0xd601a845b0012 0x4a01cc6410dcd)) (q (w 0x43b24013806a 0x36417b4035800e 0x3ba01fc001039a 0x6d415984530062) (w 0x6a4001875904ea 0x1a5c34a8035007e 0xac00480010cee 0x86201ac013000e)))) (q (q (q (w 0x262408b81a500b6 0x73428187190e82 0xbc00381290012 0x2ea017c013006a) (w 0x8cc00a80a100b6 0x4a433f8625000e 0xfe00380350026 0x10613a82b30061)) (q (w 0x1040c981910311 0x10613981a90006 0xbe004802b005e 0x16c02f80b90ef5) (w 0x4a401c81e7042e 0xfc01780070466 0xaa017c0350026 0xca01ac0090082))) (q (q (w 0x2401581a9005e 0x7040878082805f 0x79c30e80250082 0x182c30b86151286) (w 0x4009802f0c12 0x1c015800902c2 0x22c0b0816e8027 0x9600080130fee)) (q (w 0x2401287190efd 0x3ac0624025839a 0x5843fb845502ee 0xbe0098001000e) (w 0xbc04587191289 0x44400481cd004a 0x9600080130056 0xbe1c08003018d))))) (q (q (q (q (w 0x240d48001004a 0xc1401580130222 0x4c004802b0222 0x18540b18012804b) (w 0x22ac0178025000e 0x4c004802b0352 0x400980cf0002 0x9c433e40138012)) (q (w 0x1c4e080ca804b 0x1ee413580aa805f 0x145c2c689c305f6 0x10c0d5834f0a36) (w 0x16dc11384c1094e 0x196c0ae83bd0946 0x26fc22c8693128e 0x4012802f0a02))) (q (q (w 0x4c003802b0352 0x2b405440258012 0xef41ca83b100b6 0x1a0436f8693128e) (w 0x4017850108b2 0x1dc01280130012 0xea012c0090026 0xac01a845b011e)) (q (w 0xbe01280130012 0x194c37e83a711c1 0x15dc1d840338126 0x94019802e806b) (w 0x9600480130056 0x9430984b9002d 0x8c44174017800e 0x10c1cb85a70762)))) (q (q (q (w 0x137c4a386fd0b02 0x79c00b804f083e 0x58430984b90c2a 0x4c003802b0352) (w 0x430586090012 0x7040054017804a 0x9400b8033027a 0x1c015800902c2)) (q (w 0x189c00440178026 0x1bc2012c013002e 0x24012847f0816 0xe1a00bc013002e) (w 0x112402181ab001a 0x22c3fb816f1282 0x129c1e583810352 0x1044378400d8f16))) (q (q (w 0xe04006847f004b 0x4c01581610002 0x5c06780170012 0xb72006c0090002) (w 0x8cc4a186750862 0x198432f86670cde 0xcfc00380050002 0x11842174013801a)) (q (w 0x32437a40178cd6 0x54c008845308b6 0x12dc47a800902c2 0x4600380050cda) (w 0x19d41278953002d 0x198432f86670022 0x58400380050002 0x3419f80090026))))))) (q (q (q (q (q (q (w 0x19ac25c801a8023 0x440b08007000a 0xc6a009c00d067e 0x19bc21585eb0466) (w 0x1400086610cbe 0x3419f8011000e 0x44009840b0dea 0x1400681db0012)) (q (w 0x1629c80d48003 0x1e4a683d30509 0x2004c2e50001 0x5d4000400d865e) (w 0x4e18b80008023 0x200bc1990001 0xcdc000401b85f2 0xbe54180008057))) (q (q (w 0x2019c33b0001 0xd44000403984ee 0x1061aa8000807f 0x2021c3fb0001) (w 0x112c00040458146 0x15e38d800080ab 0x202cc0610001 0x29c000405d85ea)) (q (w 0x2600480368003 0xde29082bf0d39 0x1fea030c1730625 0x3340174037806e) (w 0x1b0a031c0191192 0x17643fd84f50b12 0x4a434a84d100a6 0xbc10584b70426)))) (q (q (q (w 0x1a600681cd00c6 0x4d406080210079 0x734031802f00d2 0x6401785050016) (w 0x2fc017406982a6 0x162200cc0190a0a 0x84c3eb86950ff6 0x30409a820b096e)) (q (w 0x7340998021007a 0x1a400c867b005e 0x187200cc00d00c6 0x141400c804b8096) (w 0x16b200cc069005e 0x640a940698142 0x4c0e340198056 0x1b610780188027))) (q (q (w 0x22aa037c1391289 0x119c3074073928a 0x1eec039871900e2 0x6403680ed039a) (w 0x1c4015806280e3 0x10ac00c86bd00e3 0x1ca038c00d00e2 0x5341e5806d127e)) (q (w 0xac031801900e2 0x18e00680190d8e 0x18c28f806d0c39 0x1b4044800480db) (w 0x186a002c019005e 0x25b4100861d00fa 0x182c00286bd060a 0xcc00680630032))))) (q (q (q (q (w 0x6621b8050800b 0x22031c27308d9 0x59430e406d8166 0x1ce26d869080e3) (w 0x1de33380490629 0x2203cc3d7009d 0x198434980b30a12 0x7e203ec60b0b9e)) (q (w 0x81c20d80e30df2 0xe600280390056 0x1b6330806d0d25 0x176c3758a81026d) (w 0xd2434d40838cde 0x266c2e786610d26 0x153a042c03d04de 0x176002894700ba))) (q (q (w 0x198434880b301cd 0xdcc015860b0b9e 0xbc000899b010f 0x1524045c02b04de) (w 0x1f4017405d80ba 0xf8203ec0050056 0x1402e845b04e6 0x182c03685ce811b)) (q (w 0x140158735005e 0xac137802f1336 0x6000805d011a 0xd340278017003d) (w 0xbc4e782710b6a 0x5cc45080b10006 0xe400f405d800a 0x8402e861b0abe)))) (q (q (q (w 0x86015813d005e 0x840ab810b0269 0xbc0b988a10162 0x1e4a010c373000a) (w 0x4f4043802104e2 0x1d7c3d680010056 0x5a010c0010dfa 0x5cc1d2812d123e)) (q (w 0x8b437e895b0006 0x14000802108b6 0x74409d84148003 0x4c015806305c2) (w 0x8600088cf000a 0x182c33080f70d21 0x204c07f40398056 0x1b601781290616))) (q (q (w 0x172c3378a5b0ce5 0xf401c806d005e 0x84398826f0186 0x86214802b0002) (w 0xa40358271027d 0x139409582e103ba 0x10b43bf836f0852 0x4c1b88003002e)) (q (w 0x8422d80e5005e 0x4e00080050056 0x8400980850105 0xac000803d005e) (w 0x18f41db857e8027 0x424018804300e6 0x27d4467802b007a 0x86002809d04e6)))))) (q (q (q (q (q (w 0x13c253805705c1 0xac02385ad103a 0x6a014c27313ea 0x1544f58011008a) (w 0x16b425383cb05c2 0x844e780290a16 0xf4001809d021a 0x27d4015802f00a6)) (q (w 0x30c003800504e6 0x105c009802b0002 0x15fa008c4290002 0xfc03182e10dfa) (w 0x4002802b119e 0x46008845b0026 0x10a40088001082d 0x400c83808003))) (q (q (w 0x9f422b830a8003 0x46285802f0252 0xf400882710ba9 0x23bc02040138056) (w 0xe4447283b713d6 0x23b42f585ad00de 0x199c33686751242 0xc01580130cde)) (q (w 0x12ac2e24013800a 0xac04c81f50026 0x72a009c02f0002 0xbc285801100f6) (w 0x4e46a80128023 0xf1c00cc05b0069 0x430581f5026a 0x12200dc02b0186)))) (q (q (q (w 0xa6185802184e2 0x17ac1e5857700dd 0x199c4e789210b5a 0x62018c03d0a16) (w 0x12dc2dc81350796 0x4f44e780310052 0x19c015802f08fe 0x30c23f801b0cf6)) (q (w 0xbc0098001027a 0x6041cd40138056 0xe9400b894706ea 0x19d200cc003000a) (w 0x4400dc66d02ca 0x6401e846100fa 0x4015802f08b6 0x6401d40118026))) (q (q (w 0x4c000801108b6 0xac1af86608023 0x1a6c137802f01fa 0x198405980110f22) (w 0x4e30585cf0056 0x44422805d0115 0xd7c03f40198026 0x6406180790616)) (q (w 0xac008826f0002 0x211409340198026 0xa6015873102a2 0x42c3a440318022) (w 0xac1b985d90cda 0x19b201ac02f096e 0x30c25b85d90102 0x642a38379006a))))) (q (q (q (q (w 0x4c015802f0062 0x18543c480708033 0x44000802f0032 0x403a40198056) (w 0xc600280110032 0xac39a80650615 0x4018803d00f2 0x6439a801304de)) (q (w 0x202018c02b0022 0x12e433585d70166 0x64009802f0062 0x2c01740138056) (w 0x1cd4009800b940a 0x401580110032 0xbc0b286948023 0x1a74015800f0e62))) (q (q (w 0x441c080b50002 0x176425b80268027 0x3c000802f00f6 0x53c0158381016a) (w 0x1cc402580110026 0x440078381016a 0xcc015802f0002 0x37c36f4001801a)) (q (w 0x14004802e801f 0x4e20480008023 0x22008c0110d81 0x2004c03d0182) (w 0x940004019923a 0x22cc3ee402588fe 0xc00b88dd00b6 0x142c0278005003e)))) (q (q (q (w 0xbc0948013007a 0x9c03b82b4804f 0x401781290032 0x4c0044027804a) (w 0xbc0028545001e 0xb2004c0270032 0xbc4e080090026 0x21f2004c1f5004e)) (q (w 0x54017805b0172 0x12dc334866f0466 0x1c72007c02f0cda 0x940074013861a) (w 0x6403c400f8cc2 0x93c25b800f08c2 0x2601780090cda 0x18744bd84090ef1))) (q (q (w 0x185400086170032 0xa84026400f8012 0x1c502802f02ae 0x1c30e80130bc6) (w 0x24308860b001e 0x185c00c801c800f 0x3e30985090c2a 0x3c27180971299)) (q (w 0x181c00386130a12 0x1e017800902ae 0xd840698003002d 0x16fa004c001000a) (w 0x17c3ee839b0e26 0xafc1bb88dd00b6 0x304001806d020a 0x15140178009007a)))))))) (q (q (q (q (w 0x260fa801f00b2 0x7d400480290615 0x1504003802f0252 0x3e00281bc8013) (w 0x462009c12f08ed 0x4d402d877f06da 0x24007803d0182 0x143c2778924801f)) (q (w 0x4a00ac281033e 0x1dfc37e88ad0902 0xbc00f8057002a 0x198400481510abe) (w 0x19b425b80070ce6 0x1fa004c02f001e 0x1444382400f806e 0x1f5c18540138002))) (q (q (w 0x4c39881f504e2 0x24003802f0042 0xc05280168013 0x40028173074a) (w 0x42009c00908b6 0x4c01e80c104e2 0x4600380090e6a 0x1ae41db88b10efd)) (q (w 0x199c47685ad12e6 0x1400f801700b2 0x16f403440138006 0x4c33786fd1176) (w 0x244e0801f002e 0x19843348621005e 0xc0028011000e 0x44339866b08ba)))) (q (q (q (w 0x1c004802f1382 0x7c00788128023 0x27040fa830b0182 0x18401e801b005e) (w 0xbc22d80050022 0x1600380090e6a 0x203424083c304d1 0x266c30b80970efe)) (q (w 0xbc001858106ee 0x16412f88190c0e 0x181c017801f00ae 0x182c01781570abe) (w 0x186c08f860703da 0x181c0f6800a8007 0xac00380050006 0x14421886288007))) (q (q (w 0x83c00140058006 0x224002804e800f 0x354011850b005e 0x1c27140058006) (w 0x354011850b000a 0xac01780030112 0xc27a80008007 0xd0066)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h95 h97 h103 h108 h109 h110 h114 h117 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1113 82),(R u108 Z2255 108),Z3960⟩,⟨Z382,Z1288,Z2679,Z4059⟩,⟨Z621,Z1503,(R u63 Z3029 63),Z621⟩,⟨Z826,(R u98 Z1828 98),Z3498,Z826⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1163 95),(R u110 (R u109 Z2311 109) 110),Z3983⟩,⟨(R u65 Z449 65),Z1350,Z2756,Z4085⟩,⟨Z705,Z1540,(R u63 Z3126 63),Z705⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3868,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1214,Z2435,Z4012⟩,⟨Z531,Z1404,(R (R Z2906 u119 119) u128 128),Z4135⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1599 95) 127),(R u63 Z3234 63),(R Z772 u111 111)⟩,⟨Z966,(R u103 Z2042 103),Z3917,Z966⟩⟩,⟨⟨Z314,Z1236,(R u34 (R u18 Z2561 18) 34),Z4035⟩,⟨Z558,Z1441,Z2965,(R Z4158 u117 117)⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u63 Z3272 63),Z792⟩,⟨Z1023,(R u109 Z2102 109),Z3939,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u108 Z2259 108),Z3965⟩,⟨Z400,(R u82 Z1319 82),Z2690,Z4063⟩,⟨Z645,Z1510,(R u63 Z3036 63),Z645⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z3553,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z139,Z1184,(R u110 (R u109 Z2358 109) 110),Z3988⟩,⟨Z486,(R (R Z1363 u31 31) u155 155),Z2799,Z4097⟩,⟨Z724,Z1546,(R u63 Z3139 63),Z724⟩,⟨Z924,(R u110 (R u98 Z1949 98) 110),Z3899,Z924⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R (R Z2459 u46 46) u176 176),Z4017⟩,⟨Z542,Z1423,(R Z2911 u128 128),Z4139⟩,⟨Z780,(R (R Z1627 u31 31) u160 160),(R u63 Z3239 63),Z780⟩,⟨(R u18 Z971 18),(R u103 Z2046 103),Z3922,(R u18 Z971 18)⟩⟩,⟨⟨Z331,Z1260,(R Z2619 u179 179),Z4042⟩,⟨Z564,Z1456,Z2992,Z4162⟩,⟨Z796,Z1746,Z3318,Z796⟩,⟨Z1043,(R (R Z2114 u97 97) u106 106),Z3943,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1136,(R u108 Z2269 108),Z3972⟩,⟨Z404,(R u82 Z1329 82),(R Z2696 u114 114),Z4070⟩,⟨(R u109 Z654 109),Z1529,(R (R Z3092 u44 44) u188 188),(R u109 Z654 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z3703,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z186,Z1190,(R u110 (R u109 Z2365 109) 110),Z4000⟩,⟨Z512,(R u95 Z1379 95),(R u63 Z2811 63),Z4116⟩,⟨(R (R Z747 u31 31) u143 143),(R u127 (R u95 Z1586 95) 127),(R (R Z3200 u46 46) u190 190),(R (R Z747 u31 31) u143 143)⟩,⟨Z941,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3903,Z941⟩⟩,⟨⟨Z277,Z1225,(R u110 (R u108 Z2474 108) 110),Z4025⟩,⟨Z546,Z1429,(R Z2934 u185 185),Z4145⟩,⟨Z784,(R (R Z1631 u31 31) u160 160),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z784⟩,⟨(R u82 Z998 82),Z2053,Z3926,(R u82 Z998 82)⟩⟩,⟨⟨(R u103 Z341 103),Z1268,(R (R Z2641 u119 119) u123 123),Z4047⟩,⟨Z594,(R (R Z1471 u31 31) u157 157),(R (R Z3012 u106 106) u114 114),Z4166⟩,⟨Z811,Z1780,Z3328,Z811⟩,⟨(R Z1072 u117 117),(R (R Z2193 u44 44) u171 171),Z3950,(R Z1072 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1154 u31 31) u151 151),(R u108 (R Z2273 u106 106) 108),Z3978⟩,⟨(R u1 Z423 1),Z1341,(R Z2722 u181 181),Z4076⟩,⟨(R u109 Z663 109),Z1534,Z3112,(R u109 Z663 109)⟩,⟨(R u82 Z902 82),(R u109 (R u103 Z1893 103) 109),Z3823,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1199,(R u110 Z2375 110),(R Z4008 u117 117)⟩,⟨Z524,Z1395,(R u63 Z2824 63),Z4121⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1594 95) 127),(R u110 Z3223 110),(R u95 Z756 95)⟩,⟨Z962,Z2031,(R Z3913 u117 117),Z962⟩⟩,⟨⟨(R Z298 u66 66),Z1229,Z2512,Z4031⟩,⟨Z554,Z1437,(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨Z788,(R u95 Z1640 95),(R u63 Z3268 63),Z788⟩,⟨(R u82 Z1008 82),Z2057,(R Z3935 u117 117),(R u82 Z1008 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1282,(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨(R u108 Z611 108),(R Z1498 u125 125),(R u63 Z3019 63),(R u108 Z611 108)⟩,⟨Z817,Z1792,Z3491,Z817⟩,⟨(R u18 Z1081 18),(R u108 Z2205 108),(R Z3956 u117 117),(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1114 82),(R u108 Z2256 108),Z3962⟩,⟨Z385,(R u18 Z1290 18),Z2680,(R Z4060 u117 117)⟩,⟨Z624,Z1504,(R u63 Z3030 63),Z624⟩,⟨Z827,(R u98 Z1829 98),Z3500,Z827⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1172 95),(R u109 Z2320 109),Z3984⟩,⟨(R u65 Z450 65),Z1351,Z2793,Z4091⟩,⟨Z714,Z1541,(R u63 Z3128 63),Z714⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u110 (R u98 Z1942 98) 110),Z3895,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z232 65),Z1215,(R (R (R Z2456 u44 44) u46 46) u176 176),Z4013⟩,⟨Z534,Z1407,(R (R Z2907 u119 119) u128 128),(R Z4136 u117 117)⟩,⟨Z777,(R u95 Z1600 95),(R u63 Z3235 63),Z777⟩,⟨Z967,(R u103 Z2043 103),Z3918,Z967⟩⟩,⟨⟨Z317,Z1247,Z2594,Z4036⟩,⟨Z559,Z1444,Z2966,(R Z4159 u117 117)⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),(R u63 Z3273 63),Z793⟩,⟨Z1025,(R u109 Z2103 109),Z3940,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1126,(R u108 Z2266 108),Z3966⟩,⟨Z401,(R u82 Z1322 82),Z2691,Z4064⟩,⟨(R u109 Z648 109),Z1514,(R u63 Z3037 63),(R u109 Z648 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1839 98) 108),Z3560,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z172,Z1186,(R u110 (R u109 Z2359 109) 110),Z3995⟩,⟨Z491,(R (R Z1364 u31 31) u155 155),(R (R Z2802 u114 114) u117 117),Z4099⟩,⟨Z725,Z1548,Z3177,Z725⟩,⟨Z934,(R u103 Z1997 103),Z3900,Z934⟩⟩,⟨⟨Z244,Z1222,(R (R Z2460 u44 44) u176 176),Z4019⟩,⟨Z543,Z1424,Z2912,Z4140⟩,⟨Z781,(R (R Z1628 u31 31) u160 160),(R u63 Z3241 63),Z781⟩,⟨(R u18 Z972 18),(R u103 Z2047 103),Z3923,(R u18 Z972 18)⟩⟩,⟨⟨(R u103 Z333 103),Z1264,(R Z2620 u179 179),Z4044⟩,⟨Z565,Z1457,Z2995,Z4163⟩,⟨Z797,(R u103 Z1777 103),Z3319,Z797⟩,⟨Z1046,(R u34 Z2125 34),Z3944,Z1046⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1139,(R u108 (R Z2270 u106 106) 108),Z3975⟩,⟨Z405,(R u82 Z1332 82),(R Z2697 u114 114),Z4073⟩,⟨(R u109 Z657 109),Z1530,(R (R Z3094 u44 44) u188 188),(R u109 Z657 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1874 u39 39) u45 45),Z3756,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1191,(R u110 Z2369 110),Z4005⟩,⟨Z518,(R u95 Z1384 95),(R u63 Z2815 63),Z4118⟩,⟨(R (R Z748 u31 31) u143 143),(R u127 (R u95 Z1588 95) 127),(R (R Z3201 u46 46) u190 190),(R (R Z748 u31 31) u143 143)⟩,⟨Z951,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3907,Z951⟩⟩,⟨⟨Z287,Z1226,Z2488,Z4028⟩,⟨Z547,Z1432,(R Z2938 u185 185),Z4147⟩,⟨Z785,(R u95 Z1634 95),(R u63 Z3265 63),Z785⟩,⟨(R u82 Z999 82),Z2054,Z3929,(R u82 Z999 82)⟩⟩,⟨⟨(R u103 Z342 103),Z1271,(R (R Z2642 u119 119) u123 123),Z4048⟩,⟨(R u108 Z600 108),(R (R Z1473 u31 31) u157 157),(R (R Z3015 u106 106) u114 114),Z4167⟩,⟨Z812,(R u103 Z1789 103),Z3428,Z812⟩,⟨(R Z1074 u117 117),(R (R Z2195 u44 44) u171 171),Z3952,(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u151 151),(R u108 (R Z2275 u106 106) 108),Z3979⟩,⟨(R u65 Z440 65),Z1343,(R Z2726 u181 181),Z4077⟩,⟨(R u109 Z664 109),Z1535,(R u108 Z3117 108),(R u109 Z664 109)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3849,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u63 Z2388 63),Z4009⟩,⟨Z525,Z1399,Z2859,Z4122⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1595 95) 127),(R (R Z3225 u125 125) u128 128),(R u95 Z758 95)⟩,⟨Z963,(R u103 Z2039 103),Z3914,Z963⟩⟩,⟨⟨Z300,Z1232,(R (R (R Z2537 u97 97) u114 114) u117 117),Z4032⟩,⟨Z555,Z1438,(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨Z789,(R Z1658 u128 128),(R u63 Z3269 63),Z789⟩,⟨(R u82 Z1009 82),Z2063,Z3936,(R u82 Z1009 82)⟩⟩,⟨⟨Z347,Z1283,Z2647,Z4054⟩,⟨Z612,Z1500,(R u63 Z3023 63),Z612⟩,⟨Z820,(R Z1796 u97 97),Z3493,Z820⟩,⟨(R u82 Z1103 82),Z2211,Z3957,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),(R u108 Z2257 108),Z3963⟩,⟨Z391,(R u18 Z1299 18),Z2681,Z4061⟩,⟨Z630,Z1507,(R u63 Z3031 63),Z630⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 (R u98 Z1836 98) 108),Z3521,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1178 u119 119),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3985⟩,⟨(R u65 Z452 65),Z1356,Z2794,(R Z4093 u117 117)⟩,⟨(R u110 Z717 110),Z1542,(R u63 Z3135 63),(R u110 Z717 110)⟩,⟨Z917,(R u98 Z1943 98),Z3896,Z917⟩⟩,⟨⟨(R u65 Z233 65),Z1216,(R (R (R Z2457 u44 44) u46 46) u176 176),Z4014⟩,⟨Z539,Z1412,(R (R Z2909 u119 119) u128 128),Z4137⟩,⟨Z778,Z1606,(R u63 Z3237 63),Z778⟩,⟨Z969,(R u103 Z2044 103),Z3919,Z969⟩⟩,⟨⟨Z328,Z1248,(R Z2615 u179 179),Z4039⟩,⟨Z561,Z1447,Z2971,(R Z4160 u117 117)⟩,⟨Z794,(R u98 Z1735 98),(R u63 Z3274 63),Z794⟩,⟨Z1032,Z2106,Z3941,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R u108 Z2267 108),Z3967⟩,⟨Z402,(R u82 Z1323 82),Z2692,Z4065⟩,⟨(R u109 Z651 109),Z1516,Z3071,(R u109 Z651 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u98 Z1840 98) 108),Z3613,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z184,Z1187,(R u110 (R u109 Z2363 109) 110),Z3996⟩,⟨Z497,(R (R Z1366 u31 31) u155 155),(R (R Z2804 u114 114) u117 117),Z4101⟩,⟨Z735,Z1551,(R (R Z3198 u46 46) u190 190),Z735⟩,⟨Z935,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3901,Z935⟩⟩,⟨⟨Z275,Z1223,(R (R (R Z2461 u44 44) u46 46) u176 176),Z4020⟩,⟨Z544,Z1426,Z2922,Z4141⟩,⟨Z782,(R (R Z1629 u31 31) u160 160),(R u63 Z3242 63),Z782⟩,⟨(R u18 Z981 18),Z2051,Z3924,(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z335 103),Z1265,Z2623,(R Z4045 u117 117)⟩,⟨Z571,(R (R Z1469 u31 31) u157 157),Z2998,Z4164⟩,⟨Z804,(R u103 Z1778 103),Z3325,Z804⟩,⟨Z1057,Z2170,Z3945,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1151 u31 31) u151 151),(R u108 (R Z2271 u106 106) 108),(R Z3976 u117 117)⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R Z2699 u114 114),(R Z4074 u117 117)⟩,⟨(R u109 Z659 109),Z1532,(R (R Z3096 u44 44) u188 188),(R u109 Z659 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 (R u103 Z1880 103) 109),Z3765,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z194,Z1192,(R u110 Z2370 110),Z4006⟩,⟨Z519,(R Z1391 u123 123),(R u63 Z2817 63),(R Z4119 u117 117)⟩,⟨(R (R Z749 u31 31) u143 143),(R u127 (R u95 Z1589 95) 127),(R u110 Z3220 110),(R (R Z749 u31 31) u143 143)⟩,⟨Z952,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3909,Z952⟩⟩,⟨⟨Z288,Z1227,Z2499,(R Z4029 u117 117)⟩,⟨Z548,Z1433,Z2947,Z4149⟩,⟨Z786,(R u95 Z1635 95),(R u63 Z3266 63),Z786⟩,⟨(R u82 Z1000 82),Z2055,Z3931,(R u82 Z1000 82)⟩⟩,⟨⟨(R u103 Z344 103),Z1277,(R Z2643 u119 119),Z4049⟩,⟨Z605,(R u95 Z1474 95),(R (R Z3016 u106 106) u114 114),Z605⟩,⟨Z814,(R u103 Z1790 103),Z3488,Z814⟩,⟨Z1076,(R Z2196 u171 171),Z3953,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1160 95),(R u110 (R u109 Z2307 109) 110),Z3980⟩,⟨(R u65 Z443 65),Z1344,Z2753,Z4078⟩,⟨Z702,Z1538,(R (R Z3119 u123 123) u128 128),Z702⟩,⟨(R u82 Z906 82),(R u110 (R u98 Z1936 98) 110),Z3854,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1205,(R u63 Z2392 63),Z4010⟩,⟨Z529,Z1400,Z2869,Z4123⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1597 95) 127),(R u63 Z3232 63),(R u95 Z762 95)⟩,⟨Z964,(R u103 Z2040 103),Z3915,Z964⟩⟩,⟨⟨Z305,Z1233,(R (R (R Z2539 u97 97) u114 114) u117 117),Z4033⟩,⟨Z556,Z1439,(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R u63 Z3270 63),Z790⟩,⟨(R u82 Z1010 82),Z2064,Z3937,(R u82 Z1010 82)⟩⟩,⟨⟨Z353,Z1286,Z2652,Z4056⟩,⟨Z618,Z1501,(R u63 Z3024 63),Z618⟩,⟨Z822,(R u98 Z1826 98),Z3495,Z822⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3958,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1119 82),(R u108 Z2258 108),Z3964⟩,⟨Z395,(R u82 Z1316 82),Z2682,Z4062⟩,⟨Z632,Z1509,(R u63 Z3035 63),Z632⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3546,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R u110 (R u109 Z2357 109) 110),Z3986⟩,⟨Z455,(R (R Z1362 u31 31) u155 155),Z2795,Z4095⟩,⟨Z718,Z1545,(R u63 Z3137 63),Z718⟩,⟨Z922,(R u110 (R u98 Z1948 98) 110),Z3897,Z922⟩⟩,⟨⟨(R u65 Z238 65),Z1217,(R (R (R Z2458 u44 44) u46 46) u176 176),Z4016⟩,⟨Z541,Z1413,(R (R Z2910 u119 119) u128 128),Z4138⟩,⟨Z779,Z1617,(R u63 Z3238 63),Z779⟩,⟨Z970,(R u103 Z2045 103),Z3921,Z970⟩⟩,⟨⟨(R u103 Z330 103),Z1259,(R Z2616 u179 179),Z4041⟩,⟨Z563,Z1455,Z2991,(R Z4161 u117 117)⟩,⟨Z795,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z3317,Z795⟩,⟨Z1038,(R u109 Z2109 109),Z3942,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1130,(R u108 Z2268 108),Z3970⟩,⟨Z403,(R u82 Z1325 82),Z2693,Z4068⟩,⟨(R u109 Z653 109),Z1528,Z3075,(R u109 Z653 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z3670,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z185,Z1189,(R u110 (R u109 Z2364 109) 110),Z3999⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1367 u31 31) u155 155),(R u63 Z2808 63),Z4115⟩,⟨Z737,(R u127 (R u95 Z1583 95) 127),(R Z3199 u190 190),Z737⟩,⟨Z936,(R (R u103 Z2006 103) u111 111),Z3902,Z936⟩⟩,⟨⟨Z276,Z1224,(R u110 (R u108 Z2472 108) 110),Z4023⟩,⟨Z545,Z1427,(R Z2933 u185 185),(R Z4143 u117 117)⟩,⟨Z783,(R (R Z1630 u31 31) u160 160),(R u63 Z3244 63),Z783⟩,⟨(R u82 Z997 82),Z2052,Z3925,(R u82 Z997 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1267,Z2630,Z4046⟩,⟨Z593,(R (R Z1470 u31 31) u157 157),Z3004,Z4165⟩,⟨Z808,(R u103 Z1779 103),Z3327,Z808⟩,⟨(R Z1071 u117 117),(R (R Z2191 u44 44) u171 171),Z3946,(R Z1071 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u31 31) u151 151),(R u108 (R Z2272 u106 106) 108),Z3977⟩,⟨(R u1 Z420 1),Z1337,(R Z2721 u181 181),Z4075⟩,⟨(R u109 Z660 109),Z1533,(R u108 Z3111 108),(R u109 Z660 109)⟩,⟨(R u82 Z901 82),(R u103 Z1882 103),Z3774,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1196,(R u110 Z2371 110),(R Z4007 u117 117)⟩,⟨Z522,Z1394,(R u63 Z2821 63),Z4120⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1592 95) 127),Z3221,(R u95 Z753 95)⟩,⟨Z961,Z2011,Z3912,Z961⟩⟩,⟨⟨Z289,Z1228,Z2511,Z4030⟩,⟨Z551,Z1436,Z2958,(R Z4153 u117 117)⟩,⟨Z787,(R u95 Z1637 95),(R u63 Z3267 63),Z787⟩,⟨(R u82 Z1007 82),Z2056,Z3934,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z345 103),Z1280,(R (R Z2645 u119 119) u123 123),Z4050⟩,⟨(R u108 Z607 108),(R u95 Z1485 95),(R (R Z3017 u106 106) u114 114),(R u108 Z607 108)⟩,⟨Z815,(R u103 Z1791 103),Z3489,Z815⟩,⟨(R u18 Z1077 18),(R u108 Z2198 108),Z3955,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1161,(R u110 (R u109 Z2309 109) 110),Z3982⟩,⟨(R u65 Z446 65),Z1349,Z2755,Z4081⟩,⟨Z703,Z1539,(R u63 Z3125 63),Z703⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3866,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u63 Z2401 63),Z4011⟩,⟨Z530,Z1401,Z2898,Z4133⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1598 95) 127),(R u63 Z3233 63),(R u95 Z767 95)⟩,⟨Z965,(R u103 Z2041 103),Z3916,Z965⟩⟩,⟨⟨Z308,Z1235,(R u34 (R u18 Z2551 18) 34),Z4034⟩,⟨Z557,Z1440,(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R u63 Z3271 63),Z791⟩,⟨(R u82 Z1012 82),(R Z2086 u45 45),Z3938,(R u82 Z1012 82)⟩⟩,⟨⟨Z380,Z1287,Z2678,Z4057⟩,⟨Z619,Z1502,(R u63 Z3025 63),Z619⟩,⟨Z823,(R u108 (R u98 Z1827 98) 108),Z3496,Z823⟩,⟨(R u82 Z1109 82),(R u108 Z2254 108),Z3959,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
