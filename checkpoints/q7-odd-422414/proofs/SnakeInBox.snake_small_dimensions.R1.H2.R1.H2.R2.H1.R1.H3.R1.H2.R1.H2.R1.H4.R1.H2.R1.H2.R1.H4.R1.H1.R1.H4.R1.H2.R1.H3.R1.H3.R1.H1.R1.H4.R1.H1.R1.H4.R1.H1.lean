import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369617486) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 62128917192783) (lf 3309875)) (node (lf 113810124955787) (lf 1466419) (lf 66526963769369) (lf 3211625)) (node (lf 32437673631771) (lf 1531963) (lf 66528037642281) (lf 133051108442136)) (node (lf 88521223381137) (lf 1646665) (lf 876603) (lf 1335416))) (node (node (node (lf 9740205152083657170950) (lf 15435874400) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417261) (lf 47834460741651) (lf 3522881)) (node (lf 3422724115) (lf 4094074931) (lf 1567303803253391388) (lf 3252619)) (node (lf 51129237069837) (lf 35738222026805) (lf 129758144315562) (lf 128653330300956)) (node (lf 1384611) (lf 15638143177) (lf 3285391) (lf 12214337590))) (node (node (node (lf 10403045515) (lf 15435956326) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 14564368595) (lf 3359055)) (node (lf 47830836387863) (lf 16443220149) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 1990771) (lf 126454441230366)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 3490065) (lf 12483035194))) (node (node (lf 43433863553039) (lf 1450033) (lf 118211661586583) (lf 3375457)) (node (lf 117659959279767) (lf 1515577) (lf 57731273252903) (lf 86871619387416)) (node (lf 53328528793625) (lf 1630279) (lf 133605831098546) (lf 13825761358)) (node (lf 7046832169) (lf 1695823) (lf 3227941) (lf 917568)))) (node (node (node (node (lf 548883) (lf 133054732320846) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 62128917192777) (lf 3473719)) (node (lf 927828394321764490) (lf 63225878470707) (lf 119311240331416) (lf 3342701)) (node (lf 10671595675) (lf 3959840811) (lf 128108407095464) (lf 10940022812)) (node (lf 319523) (lf 5973352521) (lf 2007229) (lf 11677491246))) (node (node (node (lf 1138699) (lf 983136) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 133605092925651) (lf 3227973)) (node (lf 3422773267) (lf 7852204085) (lf 1810589) (lf 3473785)) (node (lf 85835946946058649289785356) (lf 35738221912093) (lf 62129722712141) (lf 10603487262)) (node (lf 1482921) (lf 43435877294091) (lf 3449251) (lf 12214599734))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 14832836821) (lf 3539279)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 1089997568963535010) (lf 9664200720)) (node (lf 720663361889681550) (lf 614467) (lf 64329148424243) (lf 10604183582)) (node (lf 127005338443943) (lf 7315529805) (lf 3490073) (lf 128655343566906))) (node (node (lf 25840603750407) (lf 62125695688745) (lf 118761685827734) (lf 3514795)) (node (lf 48932092846089) (lf 66524816023607) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 35736342732825) (lf 56630687948871) (lf 66528305913909) (lf 1335392)) (node (lf 12416524455) (lf 1504245711217672206) (lf 3162407) (lf 14362001475)))) (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 114912858316945) (lf 3359035)) (node (lf 82209907429036952849072140) (lf 133602945179827) (lf 14161633435) (lf 3457393)) (node (lf 102815008776331) (lf 103916399583387) (lf 7315742763) (lf 10469507100)) (node (lf 1368227) (lf 7047028745) (lf 16443613373) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 5973385299) (lf 3162439)) (node (lf 46731190542357) (lf 12416622771) (lf 53332287299617) (lf 3219847)) (node (lf 121508719730837) (lf 103916399599773) (lf 15906726061) (lf 102265185058846)) (node (lf 1876149) (lf 15772262603) (lf 3383707) (lf 128655075131446))) (node (node (node (lf 9887797121271134789642) (lf 16241328242) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3342675)) (node (lf 47832446984199) (lf 101717107957911) (lf 860261) (lf 9664462864)) (node (lf 87971601760398) (lf 630851) (lf 13651113095330339110962) (lf 12215148598)) (node (lf 1035923583082487970) (lf 14027432139) (lf 3359007) (lf 548928))) (node (node (lf 81605370651179753903570950) (lf 35737416605713) (lf 66526426882133) (lf 3260771)) (node (lf 119309428072601) (lf 66524816023593) (lf 127558852821190) (lf 113259898847256)) (node (lf 53330676293661) (lf 98531217821732469624815622) (lf 1103514964915290292) (lf 15436374118)) (node (lf 15637815465) (lf 114363102478478) (lf 3326251) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 133055269191766) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 114912791167120) (lf 3408193)) (node (lf 7674638247921714299016) (lf 1089971177462849698) (lf 14094516378) (lf 3359091)) (node (lf 837756402579759242) (lf 103366643761306) (lf 130307900334283) (lf 10469769244)) (node (lf 434211) (lf 13490512009) (lf 3162371) (lf 11677859886))) (node (node (node (lf 9597722763) (lf 16242221170) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 7852466261) (lf 3162443)) (node (lf 116560313417877) (lf 12685090997) (lf 1585320401054597152) (lf 3383707)) (node (lf 8117414155484147122316) (lf 12684992669) (lf 1657386792527921232) (lf 117658348077086)) (node (lf 56628003282983) (lf 129206509461643) (lf 3244301) (lf 12482773050))) (node (node (lf 918828892453707914) (lf 792729753094504590) (lf 1540279456911474710) (lf 3490135)) (node (lf 118209782210711) (lf 101167352135830) (lf 1908965) (lf 9664593936)) (node (lf 35736342749213) (lf 1745097) (lf 133605898215603) (lf 1335360)) (node (lf 3825541159) (lf 14832771277) (lf 3490079) (lf 827456))) (node (node (lf 96217938927759) (lf 62126769446929) (lf 66526426882121) (lf 3424615)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 127008761233574) (lf 15369175064)) (node (lf 53330676293649) (lf 127008023109831) (lf 1693419988130136120) (lf 1335408)) (node (lf 1400875) (lf 53331750412365) (lf 3506479) (lf 983107))))) (node (node (node (node (node (lf 155655) (lf 126457662455886) (lf 155655) (lf 155655)) (lf 90068884532266470469812234) (lf 53331750412305) (lf 3326259)) (node (lf 113811198697611) (lf 32439284441139) (lf 119311441764505) (lf 3342697)) (node (lf 10404224881745549475850) (lf 4094124083) (lf 108807456308923179341512744) (lf 10201530392)) (node (lf 88521290514576) (lf 5436416071) (lf 207815348928570) (lf 100067235512366))) (node (node (node (lf 92919001391241) (lf 15704342624) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 63227757748243) (lf 3547567)) (node (lf 1812127763) (lf 7852171315) (lf 1810645) (lf 3375481)) (node (lf 51131384569883) (lf 35738222026797) (lf 1062978719843958954) (lf 10469900316)) (node (lf 1417379) (lf 15638012041) (lf 3293443) (lf 12214362166))) (node (node (node (lf 11476787339) (lf 133056342933606) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 14832804051) (lf 3440975)) (node (lf 47832447000599) (lf 1499191) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 7852679267) (lf 128653464518686)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 3522833) (lf 12483076154))) (node (node (lf 25840603750411) (lf 35737416622125) (lf 118761685926086) (lf 3440993)) (node (lf 1253401) (lf 35737953558581) (lf 1612345848116297798) (lf 10200834072)) (node (lf 35736342749201) (lf 47834058006599) (lf 2007157) (lf 14362001443)) (node (lf 7046897705) (lf 1504246261309063238) (lf 3260709) (lf 16241279040)))) (node (node (node (node (lf 9518817198302440800262) (lf 13825409102) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 62128917192721) (lf 3506487)) (node (lf 927837190414786698) (lf 63225610002451) (lf 14832787659) (lf 3285391)) (node (lf 102814874558603) (lf 3959840795) (lf 1925227) (lf 95667980976156)) (node (lf 352291) (lf 7047094345) (lf 1941725) (lf 113261375242286))) (node (node (node (lf 1812045835) (lf 15435874405) (lf 1812045835) (lf 1812045835)) (lf 3288702989) (lf 16309199059) (lf 3260741)) (node (lf 5570256915) (lf 4094074901) (lf 14832803997) (lf 3506553)) (node (lf 85837127663781805736280084) (lf 11658617006051033448476) (lf 62129722712109) (lf 10940039198)) (node (lf 1876137) (lf 12175328511995280900106) (lf 3482023) (lf 12214640694))) (node (node (node (lf 13624500363) (lf 15704457322) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 16443449557) (lf 3211601)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 1089999767986790562) (lf 9664225296)) (node (lf 720663361889681550) (lf 680003) (lf 7718330451) (lf 11677319203)) (node (lf 127005875314855) (lf 5436448781) (lf 3522841) (lf 12483166266))) (node (node (lf 43432789794823) (lf 35737416622097) (lf 118211594469526) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 128108608643271) (lf 102264782405656)) (node (lf 53328528777241) (lf 56630687883271) (lf 13724904574675183108148) (lf 1876003)) (node (lf 11342766217) (lf 114912858300615) (lf 3211559) (lf 786499)))) (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 114912858284177) (lf 3277117)) (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 14765670602) (lf 3482023)) (node (lf 10671579275) (lf 102816351084699) (lf 7181459531) (lf 10469531676)) (node (lf 1400995) (lf 14027399367) (lf 16443482301) (lf 15369355310))) (node (node (node (lf 5033287691) (lf 917605) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 6241820755) (lf 3211591)) (node (lf 10182981059645284720658) (lf 12685058227) (lf 1585320401323098192) (lf 3244411)) (node (lf 6936696433977169445004) (lf 12685107373) (lf 15906480301) (lf 10603724830)) (node (lf 1026919682631073954) (lf 13758980235) (lf 3211529) (lf 12214730806))) (node (node (lf 86321394720907) (lf 96218744414351) (lf 1761367) (lf 3359063)) (node (lf 100615985504407) (lf 101717107859607) (lf 893029) (lf 9664503824)) (node (lf 87421510402190) (lf 696397) (lf 134706483716307) (lf 12482723875)) (node (lf 1035927981128999074) (lf 14832738507) (lf 3408159) (lf 13825065024))) (node (node (lf 87420906365067) (lf 62126769446957) (lf 53332287348809) (lf 3309923)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 127558852821158) (lf 117657945423896)) (node (lf 35736342700049) (lf 118211393167559) (lf 66527500640313) (lf 15704342563)) (node (lf 12416524425) (lf 114363102445710) (lf 3359023) (lf 15704342595)))) (node (node (node (node (lf 2617434119) (lf 14362280022) (lf 2617434119) (lf 2617434119)) (lf 8633859947400709554314) (lf 114912656949392) (lf 3440961)) (node (lf 7674638256168252850312) (lf 1089973376486105250) (lf 1810525) (lf 3277173)) (node (lf 1286173) (lf 846779546229620890) (lf 130307900137643) (lf 10469810204)) (node (lf 434217) (lf 14564335817) (lf 3187075) (lf 133052584837166))) (node (node (node (lf 10403029131) (lf 983141) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 5973385237) (lf 3244363)) (node (lf 1237015) (lf 12416622741) (lf 1859683) (lf 83572547584016)) (node (lf 1302559) (lf 851282596235411612) (lf 1657386792527921200) (lf 10603986974)) (node (lf 30239724199943) (lf 15772246155) (lf 3326221) (lf 12482797626))) (node (node (lf 1171471) (lf 96768768688270) (lf 1540279456911376406) (lf 3539287)) (node (lf 100066162573463) (lf 828762948696850582) (lf 1941733) (lf 133050571571216)) (node (lf 53328528793629) (lf 1876169) (lf 134156727894226) (lf 548899)) (node (lf 2751782921) (lf 15906513101) (lf 3522847) (lf 1876032))) (node (node (lf 113810124972175) (lf 97318524526737) (lf 66526426882073) (lf 3457383)) (node (lf 1269787) (lf 101717107875993) (lf 1908841) (lf 126454038577176)) (node (lf 88521357631641) (lf 117661570236615) (lf 1693419987324829752) (lf 16241279011)) (node (lf 32438747504683) (lf 62127843434573) (lf 3522863) (lf 117661569302606))))) (node (node (node (node (node (lf 548871) (lf 128656685744206) (lf 548871) (lf 548871)) (lf 102816082665643) (lf 62127843434513) (lf 3359031)) (node (lf 113811198828687) (lf 63225610018867) (lf 119311441666201) (lf 3244397)) (node (lf 87421711769739) (lf 4094124075) (lf 108807751456828358694338600) (lf 86871887822876)) (node (lf 88521156264080) (lf 7047028807) (lf 2007277) (lf 102266258800686))) (node (node (node (lf 110511187435657) (lf 917600) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 12470512450370236071954) (lf 3178821)) (node (lf 3422740499) (lf 4094107701) (lf 14832803997) (lf 3424633)) (node (lf 51131384569877) (lf 35738222026781) (lf 129207784521898) (lf 133051376877596)) (node (lf 1482915) (lf 8560262142083443769480) (lf 3326211) (lf 113261912113206))) (node (node (node (lf 13624270987) (lf 15436021862) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 16443416787) (lf 3457359)) (node (lf 30238650327059) (lf 31339772698647) (lf 133606435250403) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 7852679251) (lf 10604118046)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 3326229) (lf 15369453626))) (node (node (lf 43432789794827) (lf 62125695688749) (lf 118761685926038) (lf 3473761)) (node (lf 48930482233367) (lf 35737953558569) (lf 1612345848116297766) (lf 10939990040)) (node (lf 53328528793617) (lf 56630151028807) (lf 66528306159701) (lf 14362632278)) (node (lf 7046766601) (lf 1504246261309063182) (lf 3309861) (lf 983104)))) (node (node (node (node (lf 1335435) (lf 14362083414) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 3522871)) (node (lf 1187857) (lf 92487031319405306755432466) (lf 14832787611) (lf 3375473)) (node (lf 10537361547) (lf 3959775259) (lf 7315742819) (lf 100066027552796)) (node (lf 417827) (lf 7047159881) (lf 1941693) (lf 117659421818926))) (node (node (node (lf 2885787659) (lf 15436914790) (lf 2885787659) (lf 2885787659)) (lf 7315267629) (lf 16309215443) (lf 3293509)) (node (lf 5570453523) (lf 7852236853) (lf 14832738461) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 13429720636300764741676) (lf 95668115193886)) (node (lf 1482925) (lf 13893214411) (lf 3514795) (lf 15369420854))) (node (node (node (lf 24740957888523) (lf 16241279088) (lf 24740957888523) (lf 24740957888523)) (lf 1360112928808026126) (lf 16443482325) (lf 3244369)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 1876069) (lf 113259361976336)) (node (lf 87971601793174) (lf 811075) (lf 7718199347) (lf 11678277678)) (node (lf 127005875364007) (lf 7315628109) (lf 3244315) (lf 133053390143546))) (node (node (lf 43433863536647) (lf 62126769446959) (lf 1777753) (lf 3162467)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 128108608643239) (lf 10201071640)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 16443662549) (lf 1335397)) (node (lf 15637749927) (lf 114363102478534) (lf 3326247) (lf 827459)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 941365585509941392) (lf 3350935)) (node (lf 6493974569610265067656) (lf 133603213631667) (lf 14765670554) (lf 3506545)) (node (lf 12550660251) (lf 103366643826858) (lf 7181459499) (lf 113260167282716)) (node (lf 1466531) (lf 14564270279) (lf 15906611389) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 1876080) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 7852433491) (lf 3293511)) (node (lf 99516339658901) (lf 12148170901) (lf 1585320401323098144) (lf 3342715)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 1067481769849749676) (lf 10603749406)) (node (lf 1368103) (lf 15772278987) (lf 3227913) (lf 133053121708086))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 48934106488855) (lf 3424599)) (node (lf 118208171548823) (lf 100617327796375) (lf 958565) (lf 126453501706256)) (node (lf 1318945) (lf 11953940565911115726914) (lf 134706483716275) (lf 12483584058)) (node (lf 1384489) (lf 15906480331) (lf 3440927) (lf 14362001472))) (node (node (lf 96216999387275) (lf 35737416572945) (lf 66526963769431) (lf 3342691)) (node (lf 7969822186296669536392) (lf 94298575369917379513745432) (lf 1044962122311188646) (lf 10201333784)) (node (lf 53328528744465) (lf 127007486189767) (lf 1693419988130267224) (lf 15704809578)) (node (lf 15637881001) (lf 113813011087502) (lf 3440943) (lf 917571)))) (node (node (node (node (lf 4764917767) (lf 827488) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 1728595) (lf 3473729)) (node (lf 7674638256168252833928) (lf 1482805) (lf 53332555767837) (lf 3309941)) (node (lf 33537051025429) (lf 102816283967642) (lf 129758144512202) (lf 15369207836)) (node (lf 434221) (lf 15638077641) (lf 3195139) (lf 11677925422))) (node (node (node (lf 11476770955) (lf 1876088) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 7852499029) (lf 3293515)) (node (lf 17044108140563) (lf 16443187381) (lf 63229100089443) (lf 85771570872336)) (node (lf 17044242358287) (lf 35738222010417) (lf 1657386792527724592) (lf 10604027934)) (node (lf 56628540203047) (lf 1053955576194228362) (lf 3211535) (lf 113262180548666))) (node (node (lf 25840603766799) (lf 96768768655502) (lf 1540278906820018198) (lf 3244381)) (node (lf 117658348617879) (lf 101167352037526) (lf 2007269) (lf 9664659472)) (node (lf 18144022437905) (lf 1745101) (lf 134156727894194) (lf 1335363)) (node (lf 3825606697) (lf 15906611405) (lf 3178789) (lf 15435874368))) (node (node (lf 113811198713999) (lf 97318524493969) (lf 66526963769429) (lf 3506535)) (node (lf 17044376608787) (lf 101717040857256) (lf 66528037642343) (lf 128653061865496)) (node (lf 88521357631633) (lf 126457663258823) (lf 942187) (lf 16241680498)) (node (lf 58827026571307) (lf 53331750412361) (lf 3162419) (lf 13825212494))))) (node (node (node (node (node (lf 548875) (lf 13825343566) (lf 548875) (lf 548875)) (lf 96218878664843) (lf 62128917192781) (lf 3424567)) (node (lf 783713206245908618) (lf 32439284424723) (lf 119311374647496) (lf 3309933)) (node (lf 102815008792731) (lf 4094124059) (lf 128108608430249) (lf 10469269532)) (node (lf 1335331) (lf 4899528713) (lf 2007261) (lf 11677466670))) (node (node (node (lf 110512261243017) (lf 16241279072) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 14430150867) (lf 3195205)) (node (lf 5570224147) (lf 3825639445) (lf 1810637) (lf 3449251)) (node (lf 51131384569869) (lf 35738221977629) (lf 1941613) (lf 10469965852)) (node (lf 1417385) (lf 1663051) (lf 3350935) (lf 117659958689846))) (node (node (node (lf 11476885643) (lf 15704391786) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 14295916693) (lf 3490127)) (node (lf 47830836371475) (lf 1396146674501828646) (lf 1053968771944571042) (lf 102264245534736)) (node (lf 88521357615255) (lf 581699) (lf 7852679219) (lf 133051511095326)) (node (lf 100617059377319) (lf 6241787981) (lf 3424537) (lf 126456320278586))) (node (node (lf 43433863536651) (lf 35737416622121) (lf 972895731106496662) (lf 3490145)) (node (lf 48929945346057) (lf 35737953558553) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 53330676293663) (lf 56630687899719) (lf 66528306159669) (lf 786467)) (node (lf 11879653543) (lf 1504246261309030414) (lf 3326245) (lf 13825065027)))) (node (node (node (node (lf 1327242) (lf 14362124374) (lf 1327242) (lf 1327242)) (lf 129204227498123) (lf 101553901283135817486237712) (lf 3211577)) (node (lf 44532435656719) (lf 102816619602099) (lf 14832722075) (lf 3441009)) (node (lf 12550643867) (lf 11584825526706189451290) (lf 7315742795) (lf 102265050841116)) (node (lf 811043) (lf 5973286921) (lf 1810621) (lf 11677728814))) (node (node (node (lf 1812062219) (lf 15704342629) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 133055269994707) (lf 3342661)) (node (lf 29139004497941) (lf 7852171285) (lf 53332555800657) (lf 3187075)) (node (lf 103914386186389) (lf 12685107381) (lf 15906726093) (lf 100066161770526)) (node (lf 1876141) (lf 129206509478091) (lf 3547567) (lf 126456051843126))) (node (node (node (lf 42333143965709) (lf 983152) (lf 42333143965709) (lf 42333143965709)) (lf 97318524510351) (lf 14832803989) (lf 3162451)) (node (lf 47832447049751) (lf 101717107957927) (lf 827491) (lf 117657408552976)) (node (lf 87971601793166) (lf 598083) (lf 63228563054643) (lf 12214255651)) (node (lf 819750800968704162) (lf 6241755149) (lf 3391773) (lf 12483231802))) (node (node (lf 43433863667727) (lf 62125695688721) (lf 53332287348821) (lf 3228003)) (node (lf 101715631349897) (lf 66524816023605) (lf 127008828350631) (lf 10201096216)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 16443662517) (lf 1876131)) (node (lf 12416589993) (lf 936862535504150670) (lf 3162411) (lf 1876035)))) (node (node (node (node (lf 2617368583) (lf 14362214486) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 114912791199888) (lf 3375425)) (node (lf 7674566190327676371080) (lf 837769598330101922) (lf 14765605018) (lf 3539313)) (node (lf 12550627467) (lf 103366643826842) (lf 7181262891) (lf 117658213859356)) (node (lf 1859747) (lf 15638012103) (lf 134156258083004) (lf 128654538260526))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 6241853525) (lf 3342663)) (node (lf 117108525703317) (lf 16443154611) (lf 1585320401323032608) (lf 3416479)) (node (lf 8117414157133615939724) (lf 12685058205) (lf 62129454063665) (lf 113260301500446)) (node (lf 30239724216359) (lf 13893197963) (lf 3326217) (lf 12214796342))) (node (node (lf 918828891648401546) (lf 96768768688294) (lf 1540279456911474758) (lf 3473751)) (node (lf 118209782161559) (lf 101167352135846) (lf 1876195) (lf 128652524994576)) (node (lf 18144022470673) (lf 1679561) (lf 134706483585203) (lf 524323)) (node (lf 3288670247) (lf 13758980237) (lf 3473695) (lf 786496))) (node (node (lf 113809185431691) (lf 62126769446953) (lf 53332287348761) (lf 3359079)) (node (lf 7969822190145161576584) (lf 94300641405253634983526424) (lf 127558852591782) (lf 10201374744)) (node (lf 53330676293657) (lf 127008023060679) (lf 1693419988130267192) (lf 917539)) (node (lf 15637749897) (lf 1712209) (lf 3457327) (lf 16241279043)))) (node (node (node (node (lf 4765048839) (lf 1876064) (lf 4765048839) (lf 4765048839)) (lf 8633913991695749628042) (lf 63227757764691) (lf 3506497)) (node (lf 1812111379) (lf 3825639475) (lf 53332555702301) (lf 3342709)) (node (lf 33537051025421) (lf 1548349) (lf 129758144512170) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 3227907) (lf 102266795671606))) (node (node (node (lf 13624254603) (lf 128658296356966) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 7852433429) (lf 3342667)) (node (lf 30238650343447) (lf 12685058197) (lf 106993846205060452603936802) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1657386792259289136) (lf 15369224222)) (node (lf 56628003266567) (lf 1679437) (lf 3457297) (lf 117660227125306))) (node (node (lf 43432789811215) (lf 96218677297294) (lf 119311441748119) (lf 3318163)) (node (lf 117659959230615) (lf 100617260679318) (lf 1892455) (lf 85772107743256)) (node (lf 35736342749209) (lf 125358554317000) (lf 134156727763122) (lf 13825064995)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 3195173) (lf 15704342592))) (node (node (lf 96217938911371) (lf 97318323159184) (lf 66526963769417) (lf 3539303)) (node (lf 17044376608779) (lf 101716906541208) (lf 66528037642313) (lf 10201464856)) (node (lf 88521357598865) (lf 126458200129735) (lf 942139) (lf 983075)) (node (lf 58827831894059) (lf 62127843434569) (lf 3277107) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a429c42d08c5 0x14b242ac6d104de 0x9e43c3485789a6 0x9b4364485984de) (w 0xf8a42dc8590d86 0xd34271485d8802 0x63c272485f868e 0xe6c1af48618312)) (q (w 0xfd41c983f090c7 0x219e42d853e90cb 0x19da434c05d0491 0x21b630b886b8d72) (w 0x1ae42e8486f89d2 0x4fc438c6170ba3 0x21d635385f490e7 0x13f441448778cf2))) (q (q (w 0x120437d48799042 0x185a43ec4fd10f7 0x120437f487f8d72 0x21a440c84f104a) (w 0x10441f840878086 0x18862d786209107 0x1a9c2ea4885868a 0x21ec41048878cf2)) (q (w 0x16b430f487b908a 0x124a444c5d9068a 0x1a92445c51d0aa6 0x223e30d888d8d4e) (w 0x1a9c34748918aee 0x131427848938d4a 0x225e242835e912b 0x1a8a44cc6b90be5)))) (q (q (q (w 0x1a9c331489b8ba2 0x227e25c889d8d4a 0x59c25c48a18af2 0x229627e85749147) (w 0x50c453c5d10cc1 0x22ae35c86a29153 0x1a8a456c6b90cc1 0x1ae430848af90d6)) (q (w 0x210420586d48c23 0x1d1420586be9163 0x18b432f85e49167 0x22de1aa88b5833e) (w 0x124a45cc5ab0cf5 0x21fc2f948bb8b0e 0x22f6455860490ff 0x22fe2c283b50a39))) (q (q (w 0x154c460c3b50925 0x142245fc587117e 0x10b424948c383da 0x22fc40a8587118b) (w 0x23261db800e918f 0x23221e8c3d110c5 0x231c45f88c98eea 0x232e35c868c918f)) (q (w 0x6d40e6824b0f2d 0xba427d87b109ee 0x22942bc8575107e 0x16c42d485f30d4a) (w 0x9e425c86610cc6 0x104c1af45f382f2 0x17cc36b84118822 0xfd41f6805b07ee))))) (q (q (q (q (w 0x22ea2f9c56309ba 0x198425c46a59192 0x194c0b383f70b62 0x10422b874307e2) (w 0x17cc24b83610226 0x1a9420e800f076e 0x211c425882308ea 0x231c2b685870eea)) (q (w 0x176e2d785da8b63 0x17842f9c6a10d09 0x18a22f0c19f0a5a 0x14b61aa852d0be6) (w 0x1a542e0c6690b81 0x1a16109825e8be7 0x1a32352c1bd048d 0x9b41a248bb9132))) (q (q (w 0x17dc34985d6918f 0x23361b083f49193 0xb62467c3250e45 0x22fc2d848d18176) (w 0x16c445f87de8b63 0x22fe02084968b63 0xb5a469c3b707ea 0x23560e584f703ea)) (q (w 0x1b42433c4fd10cd 0x14fa46bc16702c6 0xd1425c85738ae6 0x236630b86610d1a) (w 0x17f246dc195001d 0x3640a945fd8d5e 0x237e17482c691bb 0x238613485010a75)))) (q (q (q (w 0x238e1c9839b08d1 0x14e433bc8cb0ced 0x224e449853a91cb 0xf42473c8c90281) (w 0x1a8431443d18882 0x23ae0e684f291d3 0x23b61a188710285 0x1cb43c680d50299)) (q (w 0x34c06a87a691df 0x1d9400748f1829a 0x1d4403f800e91e7 0x19a433348f58f06) (w 0x12dc47cc61f11ef 0x23f6349864491f7 0x17e4323c6690c8d 0x24062d4860691ff))) (q (q (w 0x3a481c8a7096d 0x24160878755021a 0x3a47dc8fb0685 0x1da400747598eb2) (w 0x1d563aa800e8ed3 0x169c3174907820a 0x242e1bc83ec9213 0x243625383ad092d)) (q (w 0x17da44bc483112d 0x187412585f78b56 0x1dbe3b7800e921f 0x23ca488c6b90c09) (w 0x223c2bc491381aa 0x245e4888616922b 0xb2c48cc5ad0c15 0x1a9c32a491b8bb2)))))) (q (q (q (q (q (w 0x116c48ec5d50cab 0x194e35c8652923f 0x24042ea49218d46 0x14fc2d786969247) (w 0x176448c82cc924b 0x1d463a8800e924f 0x190a2d7c5af0bf5 0xba440d49298caa)) (q (w 0xb7a495c7d50f4e 0x129c1af492d839a 0x1e9c23a87b6925f 0x194c33049318f52) (w 0x16b62d685d89267 0x1ea43eb82e91051 0x183c35885de8bb3 0x2040a74935833e))) (q (q (w 0xa342d085fe926f 0x1d940d945a18bc6 0x18941aa45ff9022 0x67c2d385e68ecb) (w 0xd5415388b48b4f 0x3c020825e854f 0x81418c8315059e 0x179e1db8496859f)) (q (w 0xc6245ac07f029d 0x13742ae4939822e 0xc5249ec4d71277 0x198249fc317008e) (w 0xd0a4a0c24b1132 0x4540a9494391f2 0x1e3c1088768928b 0x25260408758928f)))) (q (q (q (w 0x252e0c8819505bd 0x4444a6c07f02a5 0x25264a487d2929f 0x54a4a8c2130a41) (w 0x131428f4953810a 0x255e487834292ab 0x19844acc6b90c81 0x139a4aec3e712b7)) (q (w 0x23f42eb495f8cf2 0x16a62d4895e92c3 0x181a4afc8b90cad 0x4c405c460790ea) (w 0x50a098c2bf089e 0x1a9c32142bf923e 0x21d61db8492889f 0x97a4b1c1cd09ed))) (q (q (w 0xc9438f4965839a 0xc943e649678f8e 0x84412f49698e4a 0x25b627e84e692d7) (w 0xbda4b7c8890285 0x1d3400742f7926a 0x252e4a5800e926b 0x2e23b0c761001d)) (q (w 0x13742ad4971856a 0x84412d497389ae 0x50a4bbc08312eb 0x7424bcc24b1192) (w 0x16ac34841d18322 0x12429084ca92f7 0x1e3423a879c92fb 0xd641ae841a92ff))))) (q (q (q (q (w 0xf402180948837 0x1a6635c8698812b 0x1ae606a817b0299 0xbf60d381ad05f9) (w 0x125424c83d30779 0x260e213835e9303 0xc5a4c2c2810629 0x9324c3c2b10572)) (q (w 0x1abc2cc49898c0e 0x67c00585dd1317 0x263e27d8576931b 0x1f7a4c8c4810af1) (w 0xd0a4c9c84b05d2 0x2a4cac24910fe 0xdfa2ccc59b0b32 0x22f42bd459b8726))) (q (q (w 0x166c1f848bd8596 0x8cc10e459b87ea 0x265e18f8340843b 0x266617382e90e05) (w 0x266e3c182e90f0d 0xc724cec1150929 0xbac2bc499f8096 0x264617589909343)) (q (w 0x13224d1c1bd09d1 0x1822264c19709ae 0x12429249a58b56 0xed41fa49a7808e) (w 0x10c02285249353 0x26b648b88de9357 0xba41a249af868a 0x26ce19287d29363)))) (q (q (q (w 0x14fc465c8cb0c81 0x1a442d5861c936b 0x1a4617487328b57 0x124c497c4a3125d) (w 0x26e62258570936f 0xd044ddc9170591 0x8d411c825a937b 0x27060f3825a937f)) (q (w 0x1e3a33dc9a50cf5 0x22ec12449a584b6 0x270e08a831c9177 0x18e2327c6af0c9d) (w 0x21449a46398d5e 0x271e1da8498938b 0xc5a4e4c4fb0af5 0x9ac36c4997932e))) (q (q (w 0x90c13689cb8f32 0x272e42d89ca939b 0x1f924e7c6530d19 0xe541be49d185d6) (w 0x11a24e9c46b08ca 0x10b424c49d586e6 0x2766353867893af 0xd7a4edc37907e9)) (q (w 0x238c23289dd8892 0x22ac32049df87b2 0x22ae0d6827e8c83 0x91a1e8c3d108d1) (w 0x69c17f46078c0e 0x278e23d857893c3 0x19ee273867b0595 0x12624f2c21504bd))))))) (q (q (q (q (q (q (w 0x22ec29e49e78776 0x17ee49285fa9177 0xb64492c1e903a1 0x3a4f5c2df13d3) (w 0x240416446e58dca 0x2c4c5862493db 0x684007498b86aa 0x27be039814e8343)) (q (w 0xb7a4f8c4bb0ab9 0xa5418e49f3852a 0x131e26b84c693eb 0x12e24a1c9430969) (w 0x19a434a49f78816 0x27ee216846493f3 0x27f625383b1092d 0x1e5a4ffc44d0ab5))) (q (q (w 0xfb24f3c57d13ce 0xe542324a01876a 0x245c1a24a0388d6 0x16840cf4a058592) (w 0x281e15185470b43 0x28262bf842d1099 0x282e09f891d08b1 0x4fc506c8a70969)) (q (w 0x275c24980fb0936 0xf4c24a4a0f885a 0xa542b04a118932 0xe741c984f69427) (w 0x285e262855a942b 0x125424980490779 0xb2449181429433 0xadc2ab85709437)))) (q (q (q (w 0x245648a8340943b 0x12ca50fc115062d 0x288620083e512b6 0x116c511c9330971) (w 0xd54474864c944b 0x12c1de440d881a 0x6ca326c4990632 0x23a60e4800f040e)) (q (w 0x504513c8a70971 0x28ae080813e9453 0x13f4240889f0af5 0x28b61bc846a913f) (w 0xfc24e0c9c104bd 0x1472517c0490082 0x28ce1d78a318a5e 0x199a51ac17f02a1))) (q (q (w 0xeb4441466793f2 0x27e614a855c9107 0x53a51bc107029d 0xeec2924a398212) (w 0x28f6140855e9477 0x52251fc1670f0d 0xf8a0a4c07302fe 0x1962520c4b912b6)) (q (w 0x246622d82c91232 0x290e36181790f0d 0x15e416485631479 0x291649182c8947b) (w 0x5c43c34a47827e 0x116448e81429493 0x2936513813e9497 0x4fa527c4010a71))))) (q (q (q (q (w 0x1c2a48fc0cf123e 0x85c4fa4a519492 0x29562b6855a94a7 0x74252bc3fd0971) (w 0x56c3854a5983ce 0x297628c8a5494b7 0xb7252fc1770f0d 0x28fc3964a6185f6)) (q (w 0x298e3338538947f 0x26404d818100b1 0x18be317835480b3 0x3ec0878a5b027d) (w 0x1816456860494b7 0x15ea456c8e509c5 0x100445648e585d6 0x19a432c48ad89fa))) (q (q (w 0x299625184928cb3 0xfb2306c6230c19 0x29745324a6787ee 0x14e433384b294bb) (w 0x14e2534c4fd14cb 0x29ae200885d1196 0x1cb21bec37d08c5 0x14f2536c6c300f6)) (q (w 0x14bc1af4a6f8802 0x29763c98a5d14e3 0x14e4539c9cf08ad 0x4fa53ac40106d2) (w 0x10ac5384a77819e 0x189252ec79314ba 0x18961aa866d0d5e 0x1a7253cc42b06bd)))) (q (q (q (w 0xd542b5862d0cbe 0x29f627e84e294f7 0x116253fc1ef05b9 0x13ca540c6630caa) (w 0x18a41aa4a838396 0x2a161bd84f08c53 0x230e27888c309f1 0x2a1e22d89330965)) (q (w 0x156a316c62d06a9 0x17b2544c5630976 0x26da484c3551212 0x2a2e3c9835f0762) (w 0x15d2546c22d0a59 0x266c1a04a8f913a 0x59c0bc8a6c9523 0x1c2c082800e94db))) (q (q (w 0x59c0b888ef0e5a 0x23be229874d02aa 0xf94549c95b096d 0x100c0b2805f152b) (w 0x1a4c2eb8140952f 0x257425c46458c8a 0x2a6608b849892bb 0x2a6e06081611449)) (q (w 0x229254ec0cf0591 0x1e1a320c85d0c82 0x29f43cc4a919522 0x223c1a04a9f8f2a) (w 0x5c45204aa18af6 0x4bc1b484010e16 0x165c3c383a70f16 0x114424984951182)))))) (q (q (q (q (q (w 0x1e5452e87990946 0x2a2c3c6878f12fe 0x19e2097ca8b0ada 0x1e6454f885d089e) (w 0xe9c3c58369089f 0x124c46084bb0f1e 0x4bc22584490ab6 0x1e7454587950f1a)) (q (w 0x124c1dd800e825f 0x4bc3a6837d0892 0x128c460412f9516 0x2172097ca8b025e) (w 0xec41af445186d2 0x131428e879314aa 0x118a097ca5d025e 0xd841f3467986f2))) (q (q (w 0x2a2e17383448e9b 0xa6a263c197098d 0x6440e7429b832a 0x15c626e8570839f) (w 0xa62265c1970995 0x64c10c4299832a 0x86e0c9821a8433 0xa5a0e9c19103a5)) (q (w 0x64c10f4195832a 0xa5e26d8534843f 0x2712284c4d90a11 0x13744dc45358102) (w 0x8760c9821c9373 0x140a4e2c4dd1439 0x13542b5450389a2 0xdc61a383708ad7)))) (q (q (q (w 0x80a1d5c3490755 0x134428242038316 0xa360c6828c8a0b 0x10920e0c1890381) (w 0x6240e244258696 0x70e0c481c2838b 0xdb21b7c34706dd 0x63c260436d868e)) (q (w 0x12fe0c784be8983 0x27920c7c18f0985 0x1e0400744c380fe 0x279626a8a068f03) (w 0x25f2474c19311d1 0x68c167497d832e 0x168e2d1800a859f 0x2a2d2c5a50015))) (q (q (w 0x167c005459d8b3a 0x167e2ee819e8017 0x67a2eec5df033d 0x17940cf45df8bc6) (w 0x178e3138354833f 0x160a1aac62b06a9 0x1ad42c145e58d66 0x173e35b85ce8b07)) (q (w 0x16fa2e3c6a70b8d 0x19a42e445bf8d26 0x170e31185c28b93 0x19b22e5c6230b95) (w 0x1abc31846238d5e 0x17a635785e88c4f 0x16722f7c6af0bdd 0x1ac42ee459d8d62))))) (q (q (q (q (w 0x178e35885e28bbb 0x16d2315c6a10cdd 0x1a8400545b58d42 0x18a635086288017) (w 0x177a318c68b0ce1 0x1a2c1aa45df8d16 0x18d632f863486ab 0x168a31ec65f0c79)) (q (w 0x197c31645a38cbe 0x16de30a85b68c5b 0x17122ddc6150b75 0x18542f645c58c2a) (w 0x17c630a85f08bdb 0x1692301c6150c05 0x64400745a58c2a 0x6960d2800e8323))) (q (q (w 0x3a0cbc197001d 0x64c0074187830e 0x68e0d1800e8327 0x3a30ac75d001d) (w 0x1cac007465f8eda 0x19b63b8800e8cd3 0x3a337c77d001d 0x1c2400746718ef2)) (q (w 0x1a4e3ba800e8d17 0x6ca007c6c1001d 0xd34260400d801a 0x12fe1a684be8367) (w 0x6ca0c7c34d031d 0x133c25f41b3899e 0x63e267818e897f 0x2712260c4d70995)))) (q (q (q (w 0x6344f244cb888a 0x1a9e023897c8d43 0x4be097879314f1 0x2952357c1051269) (w 0x3446d46b18856 0x1ad619283408d67 0xc7418b82350435 0x1b0631083428d6f)) (q (w 0xd0c384c5ab0a79 0x18062d186008e57 0x27fa3aec3b3092d 0x11142b0476d8886) (w 0x19141f447718aba 0x1de60a0872c8eeb 0x15ea3bec5a50ce9 0x13da4bec345111e))) (q (q (w 0xd844e2c4fb036a 0x191632283e493cb 0x27c24ffc05b0281 0x143c29e49f18502) (w 0x14e446583e2940f 0x2956293851c943b 0x11a2551c13f0e59 0x1a042814aa58176)) (q (w 0x45424b4aa78bba 0x2aae2be87969553 0x223416485470aed 0x12449a4aad9202) (w 0x109c557c493092a 0x2ace51789349563 0x125255ac1131269 0x3ec24b4ab781f6)))))))) (q (q (q (q (q (q (q (w 0x10741d384929573 0xd142d5853e9577 0x2afe0b88942957b 0xdc2560c93308ad) (w 0xf9442e8ac38032 0x6d42794ac58802 0x140a564c4fb158f 0x12b41af450383c6)) (q (w 0x188432444ad8956 0x2b360bb83409597 0x23be0bb88ef0dcd 0x2b0e1f28ac307c5) (w 0x1472477c8ef0f0d 0xaa42b54acf898a 0x10a42ad4ad18af6 0x2b442ba4ad38ada))) (q (q (w 0x2b562b7855c95a3 0x2b5e1e383c307c5 0xf8c01980150b49 0x29c2124ad987ce) (w 0x194256dc45708b6 0x116c053842515b2 0xf541de40a788ae 0x15d4281857895bb)) (q (w 0x125c02289348a07 0x19742504adf829e 0xeec49a44a18c52 0xeaa32ec4930c53) (w 0x2b861f383e30066 0x2a8e05d80d51545 0x14e429f83cd1519 0x142c3cc8a8d89fa)))) (q (q (q (w 0x2b8e3ce87890f22 0x2942557c42d155d 0x169c3414a518952 0x10c04b86c28d07) (w 0x24d42018155007a 0xe641c984b3096a 0x149432a8a5d0cc6 0x10742458457159e)) (q (w 0x12d252ec361098a 0x1662572c34111f2 0xddc4974ae78052 0x2bae08689d695d3) (w 0x279a576c0d713f5 0x24d42bf8785022e 0x1cb408a814c93cf 0x12e445180bb02aa))) (q (q (w 0x1aac32988f708b2 0xeec24b4aef8d46 0x1482579c11715e3 0x2bde5798af58b16) (w 0x2bee10b8af98776 0x1e142be8797126a 0x18fa57ec79b0afe 0x3d257fcae115b2)) (q (w 0xe9c1f24b0192e2 0x4540a9849700b6 0x2c0e05d80cf0e5a 0x125408a8a5b0e59) (w 0x194c5818459083a 0x19ac33085db12b2 0xd8427d889494b7 0x194c4bd84570a72))))) (q (q (q (q (w 0x2bc2581c6610cca 0x2b3a582c935156a 0x228c58185270c52 0x25fc3c68b050e5a) (w 0x125a314c41d0f32 0x1972581c3bb0226 0x24d2314c7870c52 0x1004314465d95e6)) (q (w 0x13ca314cafd0f32 0x156a582c4f9072e 0x2992583c4c50b0e 0x149c27d87990802) (w 0x122c52e8acf112a 0x1e34314849b160e 0x24d2314cafd12fe 0x1e1424a8a5d822e))) (q (q (w 0x2c2631487970b02 0x24d408b899f092d 0xefc1de499f852a 0x1b0c250849700e6) (w 0x5e421e8115029e 0x13fc396815502e2 0x15e445184b90966 0x1e0c4cd8a5b0af6)) (q (w 0x1e1c2008aef133e 0xf843c487910f32 0x1e144bf878d0f3a 0x107431487970b02) (w 0x29da1decafd1612 0x454396815b141a 0xa543c1864d01f6 0xf842c3858f0abe)))) (q (q (q (w 0x1e1457e897f0f1a 0x1c2c253849b0b02 0x18a43cb83bd0952 0x157c2c98316877f) (w 0x28362c783168c9b 0x2a0425a4a5b852a 0x266c4e583449503 0x5340aa817f0f0e)) (q (w 0x30c06786e70e5a 0x188432984590176 0x1004259866b0cc2 0x123452d87830f32) (w 0xef424d83bf083a 0x18a43cb85810f0a 0x2bf44bf878d0f3a 0x113c5448640877b))) (q (q (w 0x1e5424983a70f32 0x2bf41de879506d2 0xefe3ce878d12fe 0x29c22b84351149) (w 0x198c4ac8653111a 0xda420084b30cc2 0x190608783168c53 0x1e6252dc325157d)) (q (w 0x1e241df849b0c52 0x15044bf879d0e96 0x1e341de879515fa 0xe9c2288798877f) (w 0x18f45704a89892e 0x18a40c78ad70ce6 0x1e243cc8a9f0802 0x22e447e85410e96)))))) (q (q (q (q (q (w 0xda420e84570cae 0x23f454446298f2a 0x16043c28a5d0cae 0xda420e84570c52) (w 0xefc57e879d0f2a 0x18a63c683bd12fe 0x18a424d8a510969 0x107422b86550cc6)) (q (w 0xef43ca8369077e 0x7021dec97f0f1a 0x19743c243bf8bd2 0x1e6c2be87970afe) (w 0xc6415982988c53 0x2abc314463d863a 0xd4c5684629877a 0x169c344869f10ae))) (q (q (w 0x15ec11681dd0552 0x25ec446853f114a 0x12cc53286650cc6 0x240c09f422d89fa) (w 0x1cb4080815b0cbb 0x119437380bb01aa 0x1004116846d0902 0x12a43ca870b0f32)) (q (w 0x1e6c3cb842d160e 0x1d2c3c8857f0b02 0x85c49a46898936 0x15f43cb858b0a42) (w 0x1e6c4f3848b0f36 0xef431486890f0a 0xbac16449e78f3a 0x294614082950f06)))) (q (q (q (w 0x294452ec5870abd 0x12cc373866b0c1a 0x11ac23684850176 0x2946200849b08c6) (w 0x113c50e850d0f2d 0x45c4eb83a70776 0xddc3ca84fd126a 0x10044978a5106c2)) (q (w 0x1e144f3842d0f32 0x1e743c986290d12 0xa4c2ae43bd877a 0x42c18c444f8ade) (w 0x13c2344c2170c53 0x115a4f3c4fb06c2 0x10bc50c4a1d86d2 0x299614a82d694a3))) (q (q (w 0x1e3a544c99b0689 0x18e43b243bd877a 0x232c29e4abf95c2 0x4240be8ade9197) (w 0x2b5e0e784f295a3 0xb7c16e82b10535 0x11a402d874c95bf 0x165418c4aef82a6)) (q (w 0x2ade55b8a7695fb 0x218e22483d910c5 0x50a583c42f0925 0x28c2584c09301ce) (w 0xa6418a4a318762 0x2c362d2863e9617 0x3da52ac3a714a9 0x23e425c4b0f8046))))) (q (q (q (q (w 0x2c4e33384b69623 0xf761ee83d50925 0x2ae21ecc3d906bd 0xa5418b4b158936) (w 0x2c6608a8318962f 0xeaa312c625031d 0x541a98421161a 0xf9c05384570066)) (q (w 0x19844ac865310ba 0x2a1e20084b3150e 0x59c3858a370e59 0x167a51bc15502e2) (w 0x2c360c786238c46 0x230258dc37909e1 0x14d43bc4b1d8882 0xeb45834b1f80b6))) (q (q (w 0x2c8e1d7835e9643 0x126407d8ab50ef1 0xd8402d8457083a 0x8623bcc3ed07e2) (w 0x1dc49a4ab5846e 0x21e29a8086964b 0x2c9e22684451181 0x53a590c35d1641)) (q (w 0x59c385872d0d5e 0x1abe0aa8a6d02e2 0xc5a51bca6d146d 0x3ec58f42c18582) (w 0x2ca6333853c94db 0xdba595c4ad092d 0x2cb622c8457003a 0x1494597c04307e1)))) (q (q (q (w 0x112458e4b318772 0x2c7626585968893 0x2cce1da8a6d092d 0x162c20980870a41) (w 0x19ac2ed8b33125e 0x276c3c988ef096e 0x1e2c1da890b07ee 0x24d2043c78f077a)) (q (w 0x23bc5894b339662 0x1e543cc84fd0a72 0x147459983f70a4e 0x1e3c1da80870992) (w 0x21e1de878b0f3a 0x23be1da8ab3092d 0xed41f68375125e 0x2c4e1de878b0f26))) (q (q (w 0x3ec22b8b1f1199 0xed44608497083a 0x14840218934919b 0x2334497858b10ca) (w 0x176c3c987870d5e 0x198432983b50cd6 0xef43c583f70966 0x1e62357c78d1626)) (q (w 0x149c59983f714d2 0x1e5426483b50a3a 0x1e2c043897f0d5e 0x21e3ce878f077a) (w 0x242c357c3b71269 0x227644e84b494d3 0x18ca589c6af07d9 0x21c5554b338bc6))))))) (q (q (q (q (q (q (w 0x9dc2d340878f36 0x15241644b3584e6 0x2cde06781428a93 0x277259cc42d0ab5) (w 0x297c50743d387a6 0x36437383b70e5a 0xef43c580d7126a 0xfdc2594a0f8176)) (q (w 0x266c51e4a5f9626 0x19ac331860d111a 0x2ec5078a5f0f06 0x1e3c1bc842d145a) (w 0xef43c580870f3a 0x22541ce83ec941f 0xed4518812f06ea 0x1abc3bc412f898a))) (q (q (w 0x28dc329866b0bb6 0x19842c087850f0e 0xef43c5812f0f2e 0x237c4e2857a8ef3) (w 0xa0414a87831336 0x47c38549c58f0e 0x216c25480911286 0x2c9458f84970d86)) (q (w 0x28dc1fa805b14da 0x216c544411f8f0e 0xfdc357811e946f 0x19ac2e185db0ef2) (w 0x4bc3cb85810f0a 0x24d208fc3bd0f16 0x24bc20e8a3d90ea 0x47c1b0837508ae)))) (q (q (q (w 0x1e2c3c986610ca6 0x1abc1f8411f877a 0xfdc20586c3164a 0x1e3408f8a5f8966) (w 0x1e3c1de878b141e 0x8b208fc0870f32 0x142c1da836114ce 0x156c25d84c7153e)) (q (w 0x21ac44688a50ac6 0x1d2c3c886610cc6 0x283e3ca87990a82 0x299e1b9892f155d) (w 0x283c25983f71626 0xef43c5842d0f26 0x167c16283be94db 0x143429581dd09ca))) (q (q (w 0x1e4411685390a7e 0x1b0a116c4fd0e96 0x102c1f982c5964a 0xd841b5822d07ee) (w 0x15ec22c84570552 0x25ec446841d114a 0x198c507865310d6 0xef43c586610cca)) (q (w 0x1e643ca84fd0a82 0x1e641de878b14be 0x1e7408f8a6d0f1a 0x294a08fc0870f1e) (w 0xee41f8422d822e 0x1e4c533885286d7 0x1e2c08f846d12fe 0x21e043878f077a))))) (q (q (q (q (w 0x121a08fc8850cd5 0x6521dfc35706ba 0xc7c54844878566 0x1e4633384b88e97) (w 0x11d425c48858a72 0x176c32988cc941f 0x1e3c25c866b0cc2 0x21c24d88ef07ee)) (q (w 0x230a466c3bd0f16 0x12e2461c4f10742 0x10449a4a5f951e 0xed424b893587ea) (w 0x1e2c1bc80870936 0x24d44864a67877a 0xe74558835f075a 0x299c2608b1b14d2))) (q (q (w 0x21c24d879306f2 0x233249ac3bd0f16 0x24d43c6878f12fe 0x298a466c79b1556) (w 0xfdc28e84b90a4e 0x13f455588ef076a 0xef43c5879d0f32 0x1324043849b0f1e)) (q (w 0x24d63cd88cd0f2a 0x2a8a531c3db06bd 0x1a5c07d88e30bb6 0x28c4571849706be) (w 0x126c3c988ef076a 0x1b9c55583bd0f16 0x25fc23f84811562 0x1e543cd849b0f3a)))) (q (q (q (w 0x1e3c25788cd0992 0x12be0438935086e 0x12bc043849b155d 0x2336559890c8dcf) (w 0xfcc3bc89f70589 0x1e4c466835f06ea 0x12bc373878d0f1e 0x28f2162c3bd0f16)) (q (w 0x21c24d82c50856 0xef43c584af0f32 0x165c4cf874a8ef3 0x1e5c2c0878507b6) (w 0xfac4e243db825e 0x28da1f5c4930abe 0x10ac1af899f0826 0x16043c283db07d6))) (q (q (w 0x198c310860d111a 0x1de41fb84b90cd6 0x21c24d878f0f26 0x1e643c3879d0f2e) (w 0xef43c584af025e 0x1e144cf899a87b7 0x198c44685810af2 0x15b416283f70972)) (q (w 0x1e743cc83db0ac6 0x1e5c043849b0f1e 0xef43c584af025e 0x4be373878f12fe) (w 0x102c4fb86670a7d 0xf6e361885b058b 0x220c1af86af10c9 0x28f43c9842b164a)))))) (q (q (q (q (q (w 0x1e743cc84fd07b6 0x12bc043849b0f1e 0x4bc3ca83bd0f16 0x4be3c786e712fe) (w 0x28fa1dec4fd0a7d 0x4bc043849b15a2 0x4bc524870b0f1e 0x4bc3c78a430f1e)) (q (w 0x4be46d8316810f 0xf6e216837308c5 0x5421f5c60d0595 0xf5c02b44af81a6) (w 0x150c286818e80af 0x53c08287508d5f 0x1b9e20087b28d87 0x15f43d3842d0f69))) (q (q (w 0x12e4330865308b2 0x1ec43d280bb0dce 0x1141dd83b702a6 0x126c24a8497083a) (w 0x163c18c474b8226 0x12543c2c04b0ef3 0x12623c5c42d13ae 0x116420e84950f0a)) (q (w 0x1ed43cf878b0f4e 0xc623c2c57d0b02 0x15fc3cf858f042e 0x11643d3842d0f6a) (w 0xeec24c8497083a 0x54c05d87850f62 0x12d433086530226 0xc643cf47858e96)))) (q (q (q (w 0x9241a18305063e 0x23d402186c504d6 0x16bc3c2805b00e6 0x1d2c25a866b0c42) (w 0x14823a5c7510226 0x47c25c4785842a 0x44c3a8478b85e6 0xf2c21d82a68f27)) (q (w 0x4b409581dd0456 0x1b0c03987508257 0x59c362870d0e5e 0x4b60aa817902e2) (w 0x4b422989310e95 0xa9e13587a08457 0x8ae3d0822b0f51 0x1ba21e5c2f30f6d))) (q (q (w 0x1204577843b81aa 0x23643a5895908da 0x1e9c09687b70f66 0x100c15380410456) (w 0x1b143d480810f4a 0x4b63d0875100e6 0x23d2115c2130639 0x120421d412d825a)) (q (w 0x1492153c7b71262 0x85c18e443b898a 0x1e561da83f08d87 0x5540a982a70e95) (w 0x1e4c3d4812d029e 0xbcc572412d8f42 0x21fc12442a78902 0x98c133859e8e97))))) (q (q (q (q (w 0x1e5e03e825a8f27 0xbb619082ed0681 0x1e661318267033d 0xc72466c1150931) (w 0x23be18c88e38566 0x23d63d6800d0ea1 0xc6249ac2f10b4d 0x11042ad497f821e)) (q (w 0xcd418c44418896 0x267e0ad870c9337 0xc6209ec13d1449 0x131422049c58426) (w 0x28de04183f48883 0x28f64e081d304bd 0x228a51fc1790f41 0x87412f4a439266))) (q (q (w 0x30415f421d84ba 0x29260e484f2857f 0xf92533c49b0969 0x1f412e495b92b6) (w 0x9b427e897c94d3 0x15ec45784e692fb 0x1d42536c4fd115f 0x72412b4a8980ee)) (q (w 0x2a465178750951f 0x2a7e486837506bd 0xfec1f183c50a71 0x21ac346867d0c8e) (w 0x2a8e0b78704878b 0x1392555c92f0929 0x6d445e4aaf8cee 0x2ac627884f909f6)))) (q (q (q (w 0xf622fdc5fb0495 0xf6624c84970886 0x15842ad82b70329 0x2b46023821c9567) (w 0x15821e8c3d107e5 0xadc2b04ae3885a 0x263215bc42d0ab6 0x6542b04b13844a)) (q (w 0x18f215bc42d056e 0x73416e4b1f8422 0x64c0c8825e964b 0x13e40f681ce9677) (w 0x5b41a14b3d89e2 0x44c3b44b3f864a 0x149455a851c9683 0x2d0e1d084f6956b))) (q (q (w 0xf625a2c37909f1 0x2d1e1fa83f10726 0x2cf25a4c37706bd 0xed42924b4b86f2) (w 0x7a414d82d8969b 0x2d3e56f81d10352 0x2d460df81b91319 0x167a5a9c26f0d8d)) (q (w 0x2ccc1b64b558bde 0xa241634b33868e 0x136458d882c8513 0x9b45454b5789ae) (w 0x276c1e88a2c9517 0x21fc12343d186f2 0x2d661bc84f690ff 0x2d6e30b8911058d))))))))) (q (q (q (q (q (q (q (q (w 0x125a5aec31f1329 0x125a5afc1090952 0x2d8654c842f0886 0x236c16b4b63876e) (w 0x2d9e221842e96cb 0x2aaa5b4c1bd1041 0x54a5b5c35f0856 0xe541bf4b6d80b6)) (q (w 0x2dc62b1891496df 0x2dce030806f0d7d 0x2dcc39b805d0d99 0x2dde1b483e696eb) (w 0x22125bcc4050a7d 0x2da43d448858802 0x10044ad84b896d3 0x2dee067845892b7))) (q (q (w 0x1f5c39981650d91 0x1d14080872296fb 0x2fc4b74b7f8f96 0x27446b8b7c9703) (w 0x33c50d4b8382aa 0x2e1e20083e4970b 0x190a5c4c26d0fa5 0xda422885a98b52)) (q (w 0x1f4c03787329717 0x149c465885c971b 0x1004292851f074e 0x115c2a584e29197) (w 0x152e1b4865310d6 0x2e3e41c800d0cdd 0x1f163e2800d0ea9 0x96c12b80410321)))) (q (q (q (w 0x2e4e08883189723 0x19a25cacb910631 0xb3a5cbc73f001a 0x8443ac4b998666) (w 0x1f6c00687589737 0x2e7e03f81a4973b 0x15e25d0c07f0eb1 0x4443ac489d913a)) (q (w 0x2e96582837a9747 0x1f525d3c4c509f1 0x13ca5d4c7dd06d2 0xae418a4bab898a) (w 0x7bc0f48256975b 0x2ec643584e4975f 0x2c2a568cad104bd 0x14c428f4bb38666))) (q (q (w 0xc62104c209176b 0x2eb25dbc205137e 0x7a412a4bad8562 0x102c4034bb983de) (w 0x4443b44bbb8806 0x120436f4bbd8f82 0x25641f24bbf8e4e 0x1e403f800e9783)) (q (w 0x1b5c13d86b29787 0x8440c94bc59062 0x2f26039894a978f 0x10c18c4bcb81b2) (w 0x2f3e088814f179b 0x1e925e8c2990639 0x2f3c0974bd386d2 0x2f5602289d6979f))))) (q (q (q (q (w 0x14925ebc4fb09e5 0x13645424bd98426 0x2d6c19f4a8586b6 0xeec086849697b7) (w 0x147c025851c97bb 0xe3c009802097bf 0x105c1ab84188027 0x10561ae8414882f)) (q (w 0x14ea20cc401096d 0x2f8e1368be189fa 0x24a622b892907c5 0x1d1a4bfc33512fd) (w 0x12408c4be58afe 0x1d1c2be874297cf 0xe841ca889497d3 0xebc2978ace97d7))) (q (q (w 0x1db421588c097db 0x1cfc1ba8bed06be 0xeec3344bed898a 0x2fc647f824a97df) (w 0x2b3c39f86b114e1 0x262358c4c517de 0x9341238b7504c2 0xf9c202874496eb)) (q (w 0x2dce04c86bf16e6 0x2b5c5f9c29115a9 0x191c5b981e7172e 0xf43968b750bf2) (w 0x1cdc1b089ab042a 0x14940fc8acf046e 0xe641cb839317de 0x1ac458281b517da)))) (q (q (q (w 0x2e5a01ec669098a 0x8541078b3d17e6 0x225426284f903da 0x2cf201ec669007a) (w 0x2fbc292420f8486 0x1baa01ec4c5007a 0x1422358c7cf08f6 0x11ec3c0439d873a)) (q (w 0x11ec37a472d8dca 0x11dc4144b7388ea 0x1bca5b9cb730e06 0x1b825bac80d0902) (w 0x44c0c84bed8902 0x2dcc5ba881a97df 0x1bc423b87fa96eb 0x118c1cb837c97eb))) (q (q (w 0x2fde021825686fb 0x1f9214dc29b05ad 0x2fdc12e4bf988ea 0x2fee01e874697ef) (w 0x2ff60f881ed04b9 0x36446e81111295 0xc6410888da97ff 0x126c24a4c01862e)) (q (w 0x53403989129807 0x5e439d4913829e 0x1e9246bc8d70d7e 0x1e92602c7b30802) (w 0x100425c4c0780de 0xc940b888fa9813 0xfe01f805691f7 0x2df202bc0d911e5)))))) (q (q (q (q (q (w 0x76c00948d791ae 0x76e26b86a68027 0x2e0a353c4771535 0x6245a84a9b8276) (w 0xa9e0bb82a696a3 0x22525bec237052d 0xed45a34b8386f6 0x303600f81c09817)) (q (w 0x68a607c36909cd 0x81e1488b9d040e 0x2e42608c16b0e21 0x2c142844c13808e) (w 0x24bc3ae4c1589e6 0x1564264475d96d6 0x3066069814c982f 0x147c28e804b0431))) (q (q (w 0x30762f581c09837 0x2d92282c6830a09 0x10143fe46838322 0x13f44284c1f8da2) (w 0x13f44254c219086 0x105c1d24c23907e 0x20f40068780984b 0x2e965d284f8984f)) (q (w 0x1262614c3b90b35 0x1192615c4c10ab2 0x1040444c2d888a 0x30c606b82d8985f) (w 0x65a2f9c5f30125 0x1aca619c4d7001a 0x340c84c35851e 0x177e2ef8612986f)))) (q (q (q (w 0x2e52309c4fd0aed 0x3f42d24c398426 0x43c24b4c3b81fe 0x30fe1dd8a98987b) (w 0xc7418c83311869 0x310e13e8c349883 0xbfa622c2950629 0x2cd43174c4781c6)) (q (w 0x11ac1ca89dc9893 0x1044b249dd88ca 0xc7402089be9897 0x26ac3424c4d862a) (w 0x314613786be989f 0x305260ec5dd1839 0x73416b4c5383e2 0x300e20e8c0298ab))) (q (q (w 0xb6416e81cb1869 0x31660e58ba498af 0x29a62dc3690e6d 0x30c45e40a786d2) (w 0x2c9262ec2eb08f6 0x2ebc6194c5f81b2 0x7d45b24c61975a 0xc5a631c1cb09e6)) (q (w 0xb044fc4c65865e 0x11c02589d68583 0x20c4006869298cf 0x2004006876098d3) (w 0x200c0de87a498d7 0x21de43b824a98db 0x31be2be84b5104d 0x1f22638c0611011))))) (q (q (q (q (w 0x1bca639c57f0afa 0x19ea63ac0cf017e 0x343b4467b837a 0x1ba406087a698ef) (w 0x5843684c7598ea 0x207c63b4c7982ba 0x20b4006866c98ef 0x92447f83e498f7)) (q (w 0x1edc0de884491ff 0x28444ee849498fb 0xf1c4c54c7f885a 0x7c1c180ab0866) (w 0x116c22c84b50972 0x1f0c3a987bf08ea 0xe844294c818f76 0xe6c4294397872e))) (q (q (w 0xedc1be43938726 0x214c2af84eb11b6 0xd7c1e9844d0eda 0x125450889d7072e) (w 0x1bc454437d885a 0x1bc1f443978832 0x113606782ca87a7 0x92c12380311625)) (q (w 0x208c1dd876889d7 0x16142c3888b0b02 0x15fc41385811046 0x10b446d855e8edb) (w 0x1db63b6857f104e 0xeec290858b0925 0x1db4445c42d18ce 0x1604411857f104e)))) (q (q (q (w 0x162c02385208edb 0x320e1dd84930932 0x32162c088230ed2 0x104290858b092d) (w 0x1cea643c3bb0086 0x5540ac80bb029a 0x188432c834308ba 0x138c136867f0cfa)) (q (w 0x85425d8325010e 0x12a4290851d0e32 0x21e43eb858b091a 0xeec642841d104a) (w 0x321c61487fd06d2 0x1da426f85811046 0x2692642c76d101a 0x1a341a18be304c2))) (q (q (w 0x138c33f886b0c42 0x12ec2938159064a 0x1494290873b0e32 0x125c0238113021a) (w 0x30a43fe8369190a 0x20343b483bb190e 0x1f5c41288790eda 0x137c2c088291046)) (q (w 0x149460b831c8edb 0x269654c8117042e 0x6f41368607058d 0x176414081f9128e) (w 0x20942ae83190f52 0x161c2c789f90fae 0x208c263857d104e 0x137c08b8497134a))))))) (q (q (q (q (q (q (w 0x31da303c76d0f82 0x96c12f8bb703ce 0x251e18e83190566 0x1ea42ec81bd17b5) (w 0x2f7c4114bdb8fae 0x305e41384c90afa 0xa54412826d17b5 0x1e3c2c687d7182e)) (q (w 0xc7418f8281128e 0x124022804b0632 0x1db43e084df0c0e 0x15dc2a184e48c0f) (w 0x251e44689d90edb 0x237c272856313e1 0x223448089d90aee 0x2ed61068bb493e3))) (q (q (w 0xd0a303c6070ed1 0xa1c1664bdb84da 0x305e03787fc850f 0x209a642c06f12f1) (w 0x1744b74c898afe 0x180c34f4c8b84d6 0x273442d87e08c07 0x323e14a855e991b)) (q (w 0x26ee17389bb1515 0x1fea4f0c1ad13c1 0x2dd43c54a8b958a 0x1e2e379880d1036) (w 0x324640b8be30fa9 0x1474649c3b50ff5 0x34c5e48150992b 0x2b361798acc9793)))) (q (q (q (w 0x223e2bd888f067d 0x14fc2a184070c49 0x1874446897b0aee 0x11fc23e833f0c36) (w 0x63c2bf87be8c4b 0x18b428f86730426 0x14fc29d84070a4e 0x203c3f4861d12f6)) (q (w 0x23ca64bc8150976 0x1c5c4788c99820a 0x59c0b888f18e72 0x325c64dc34302aa) (w 0x11fc5ba862505d2 0x203440787e908fa 0x327640b881b09fa 0x14ec20085271929))) (q (q (w 0x12ec30e897b0a7e 0x206c40b84fd102a 0x1bcc64d8c95901a 0x223c64dc2e905e6) (w 0x206c40b84fd193a 0x32640a74c9d901a 0x1ce4367871700f2 0x5540b3817902e2)) (q (w 0x327e109897e9933 0x2c362bf83231619 0x328618c804911e5 0x2c343df82130a4a) (w 0x32641a282f105de 0x203c23e847f192e 0x203440a84bb0ec6 0x206c27e8c9d063e))))) (q (q (q (q (w 0x14c46214c97902e 0x84c28f8b95062a 0x24ac1778b0d0f7e 0xb141a286cf05e2) (w 0xc7c64b8c951932 0x2044407880d193a 0x13f440a84bb0ec6 0x1b3a621c81b102e)) (q (w 0x59c0bc87391792 0x325e0838bce9793 0x2f22312c625111d 0x326c312488f82aa) (w 0x13f440787e9101a 0x15da5e4c81b102e 0x543be48939126 0xb2c0c78031014a))) (q (q (w 0x251c123824b11be 0x1a5c34785af0c1a 0x2f7c4794015837a 0x2f8c4a3c5270efb) (w 0x1bcc44787a7002a 0x203464a834502ee 0x205425d87630fd2 0x1e3440d881709fa)) (q (w 0x2bcc47940159886 0x310e3df877d0b16 0x5417882ef161a 0x12ec3b1880f1792) (w 0x12da00ac8151036 0x18bc586c407151a 0x18b25e4c47d08fe 0x150c0c78673161a)))) (q (q (q (w 0x15ec2bb847d08fe 0x187c446897b11ee 0x13f41a0861b0c3a 0x147c2c68b94961b) (w 0xc845864c958426 0x63c33a85a705de 0x326464a87bf0afe 0x9cc13b878d101a)) (q (w 0x1fa400a826104da 0x206c25d8763101e 0x563ea8817102a 0x15ea4bbc97711e5) (w 0x1a7a586c3450962 0xab42b58c9b966a 0xd042bd857708fa 0x1ce464b8716993b))) (q (q (w 0xc7c0aa816702e2 0x642651c33f068a 0x27e414a8589127e 0x3296170892b14ca) (w 0x329e29d85ab1945 0x32a652789770ff5 0x1a3c310888d1939 0x3264654cca90d2e)) (q (w 0x329c130826d0f1a 0x160428687bf194a 0x203c27e880d0faa 0x206440d84bb0ec6) (w 0x244a00ac015097a 0x1ce425ec717020e 0x1bcc0aa816702e2 0x205a489cacd0682)))))) (q (q (q (q (q (w 0xc41014015802a 0x9ec13e85fe9957 0x5dc44786f2995b 0x91c655824a911f) (w 0x295e23f8a569957 0x1b3a657c52717bd 0x5c43798739097a 0x5540bb816702f2)) (q (w 0x30545fb8c62897b 0x2fdc4794c63839a 0x7346294cb1839a 0x712629cc6311d6) (w 0x7161238249002e 0x73460a81f11961 0x5440984bb11d6 0x169c11085fe91d7))) (q (q (w 0x237c140828315aa 0x140427981b50392 0x15fc312881909f6 0x12ec3b1880f0fd2) (w 0x1e9c40d88171026 0x244400a84bf0cea 0x23ac49583450c2e 0x15aa110c80d1932)) (q (w 0x15dc0da847d0512 0x7542808c150af6 0x88419183210b4e 0x185c30d8911111a) (w 0x12ec3b1880f068a 0x326440d88171026 0x23ac49587a7101a 0x12fc318869b0cea)))) (q (q (q (w 0x6c0e14221802a 0x244446f82c90513 0xc8414183410c2e 0x17b41108277166a) (w 0x1d8c40784bf0cea 0x90c40d8817002a 0x24ac3d3880d1932 0x8863df858111d6)) (q (w 0x7e429288cb1925 0x13c40da8361048e 0x5440984bb09e6 0x215a141c817101a) (w 0x7ec2d34631844e 0xbbc17482f1038a 0x226414184fb0c4a 0x20343b1880f0fd2))) (q (q (w 0x1e3413687bf1036 0x17b440a88170442 0x215e00a84bf0cea 0xba4465c8f10de5) (w 0x2b340aa816702e2 0x215c30b8343067e 0x1e34136881b101a 0x14fa42bc8170442)) (q (w 0x223430b868d161a 0xc1412385f51132 0xbc42808c15036a 0xc8c19085a703aa) (w 0x203c25f867510ae 0x5440984bb0ec6 0x9b43df881b101a 0x160440b82210f1a))))) (q (q (q (q (w 0x163465042218f7e 0x12ec10985250a3e 0x189427d828290af 0x206c406880f0fd2) (w 0x205442b878d1132 0x3052141c8170442 0x32ac2d381b503aa 0x263c27946258be2)) (q (w 0x32ac31281b5055a 0x2b2412345f18be2 0x17c41178225194e 0xd1430d888d0506) (w 0x204c25d8763101e 0x203425e83011036 0x1e3400a84bf0cea 0x205c110881510ae))) (q (q (w 0xeec46d42839132 0x7e42c68525062a 0xba417881c50efa 0x206c25d88990506) (w 0x5425f86750bda 0x88440a88570f1a 0x1fec59888f28507 0x236425fc3f70802)) (q (w 0x205c25d82830be3 0x203411084bd1036 0x32543c64283902a 0x2054141826104da) (w 0xa0e11088170976 0x17fc47982811899 0x72447488df0c4b 0x113c27d84f3036a)))) (q (q (q (w 0x185c40c8ca71222 0x24ac1a2857d0a1a 0x12ec4088c530f4e 0x12f440d80151026) (w 0x205c141880d0442 0x6d45eb8ca68efb 0x145440c8247194a 0x12ec44c857d0a1a)) (q (w 0x88440680151026 0x1df43c688170506 0x32942be88188a2b 0x145430b8ca30efb) (w 0xa0c40682210976 0x23a43cb87fa8a2b 0x13ec27f84f3158a 0x5440984bb1022))) (q (q (w 0x32a440d8817101a 0x6cc22786730c6a 0x15f428685131032 0x206c3b1880f12b2) (w 0x984141880d097a 0x314c49582790d9e 0x205c28a826d0f1a 0x12ec00a88130442)) (q (w 0x13ec47484f28367 0x15f440c8c9d089e 0x1a8c489831f172a 0x314c49581b30c2e) (w 0x9b413c878d0d9e 0x12f4141851504c2 0x1d8c408880f0442 0x203400a88130976)))))))) (q (q (q (q (q (q (q (w 0x232a00ac81b102e 0x5540b3817102ee 0xc8c19089348367 0x8861368343118e) (w 0xa0e2798bfd1829 0x13ec46d8caf0a75 0x1ce2286c4f305ae 0x7d4286451380de)) (q (w 0x1f52286c4f3182a 0x8446264015802a 0x19ce5fb8b648a2b 0x1e5e1e6847d0941) (w 0xd0c20c84b9064a 0x217431088f706ca 0x14fc4ac86970d2a 0xed43fd840111b2))) (q (q (w 0x147410983a70f7e 0x203c3f485270a3e 0x215e4068c9909fa 0xa462783231901) (w 0x1ce447985dd027e 0x70405d80d30bd6 0x7c0da82dd0de6 0xa9417082f305e2)) (q (w 0xd0c1a28a7d09ca 0x176c329886b11ee 0x1a5c34686950c42 0x1d8c40788570a76) (w 0x13f41618243002a 0x204c4068c991036 0x158c44848cb98a6 0x206465289f91946)))) (q (q (q (w 0x20542c0857d0f7e 0x204c27e880d1196 0x232e3ea881b18a6 0x100442e89e70a7d) (w 0x215c40983b50ff6 0x2564293851d074e 0xd1430e897b0c2e 0x215e40a880d1932)) (q (w 0x1fec367807d0f29 0x23ae1fb84010816 0x25ec40a88570a7a 0x203464c83450c3a) (w 0x1b3c656897690af 0x23c6200840b0ff6 0x7244748625058d 0x13f440984f3036a))) (q (q (w 0x113c478853f09f6 0x16042be87bf1032 0x1874488897b10ae 0x203464c83450c2e) (w 0x232c3d3881b1256 0x204a312c7d51022 0x2174286853f09c2 0x91c3fd81b50802)) (q (w 0x14740fc83a7076a 0x215e4ac88990a3e 0xa4428681cb0bfd 0x1614648855d1026) (w 0x206442b85270a62 0x232e40d880d0afe 0x215e3c688571019 0x6d4125805b0f29))))) (q (q (q (q (w 0xfdc200850d0ff6 0x149c648853d1026 0xd0c30e897b10ae 0x20343c682c30366) (w 0x204a286c8991036 0x69c0da81bd182a 0x2f7c0fc8219048e 0x65210cc78d0a3e)) (q (w 0x204c27d8ad70352 0x1614648853b0aba 0x15fc40c82190a4e 0x1e9c40d878d0f7e) (w 0x28cc02c86ce90af 0x1fec5ba83f70816 0x13ec42e857b0a7e 0x13cc0f881f706c2))) (q (q (w 0x16c4098c1509f2 0x91c12481b5037a 0x14740fc820d074e 0x206c406851f17be) (w 0x14f202cc9591132 0x16602c8527097e 0x1874446897b10ae 0x1e9c495833f0c36)) (q (w 0x226440687d50a1a 0x1ce2106c6250f1a 0x2ec06984bf827e 0xb8417982dd0de6) (w 0x1a5c0da8621118e 0xc1c18288cb048e 0x6cc44c85d11036 0x1e34621880d0586)))) (q (q (q (w 0x215e582835e8a1b 0x6d40de842b1026 0x161440c88df0ab6 0x8642bf83030a5e) (w 0x206c3c688110f7e 0x22344bd80588433 0x864651861b0c3a 0x83428687a71256)) (q (w 0x1e343ea88991222 0x2ad202cc80d0c4a 0x6cc2f8420d876a 0x86640d880d0586) (w 0x79c0f5807b0135 0x10042798ad70ff6 0x14f440984fb07ee 0x20343c68c910a76))) (q (q (w 0x1b3c39c89471036 0x231c0aa817902ce 0x185c34682191256 0x18943c687d500b2) (w 0x27ca02cc815101a 0x4fc0da82198176 0x3ec0fc8739048e 0x162418b8315143e)) (q (w 0x1efc40c89f9052a 0x22642e885810afa 0x167c2f481c48a1b 0xb0c0d9850c8be3) (w 0x29e2286c80d0f1a 0x1fec2ad86cf1106 0x14fc42e85630816 0x13e427d83610aee)))))) (q (q (q (q (q (w 0x6d402d84f3160a 0x143c28882470492 0x156e2be88191022 0xdd44798a2f0eb9) (w 0xfdc20084f10ff6 0x156c653853d09f6 0x206440d878d1022 0x25ec30d888d0afa)) (q (w 0x16043df8ca30c3a 0x6f427244f1901a 0x13c42adc81309fa 0x21ac28687a71256) (w 0x1f5400a889912b2 0x16440d86250f1a 0x16043be87be89e3 0x185c40681b3118e))) (q (q (w 0x1df62c087be8a1b 0x185c28682e91946 0x203440d805909e2 0x1663ea86250f1a) (w 0x1a14278c083032d 0x100450087fa8a1b 0xc8c60e462587ee 0xd141a182ef05e2)) (q (w 0x189429f86970c42 0x29f42728361003e 0x2064262881309fa 0x543b1880f0afe) (w 0xc52441c78d1932 0x163429881f1186a 0xe9c1b0895112c6 0x1fec2008b8707ce)))) (q (q (q (w 0x2594286825700b6 0x84c4068811039a 0x6d46308a648a1b 0x13f462284e50666) (w 0x84c28688130992 0x203440d88830f7e 0x21ac4ac80150586 0x1b3a286c78d102a)) (q (w 0xfdc20583f300fa 0x14fc27e88129107 0x15fc40c88eb098a 0xe9c1da8a8a9197) (w 0x149c3b289510c4e 0x12dc24f849d09fe 0x23ac38b853f0a7a 0x1fa426484df193e))) (q (q (w 0x206c46587bf101e 0x100459948cb901a 0x10e423f840711d3 0x15dc2bd853f003e) (w 0x204c27e8a7d09ca 0x25ec47b88cb098a 0x186c30e861f111a 0x206c4958c99068a)) (q (w 0x203c3c6850d101a 0x256402c87d5002a 0x65a286c81510d6 0x1fec367879500ee) (w 0x232e1fb84010816 0x7122adc4c50ab5 0x18b42f686870c62 0x13fc23e83cd0c5e))))) (q (q (q (q (w 0x14f425c84b70a02 0x187c4bd88f70a7e 0x85c49c46318c3a 0xd0c18f81970d0f) (w 0x137c3df88cb0c62 0x1fa440c84c90afe 0x6cc40d8815101e 0x144a318c80d0586)) (q (w 0x92416e836d01a6 0xc14170863708fe 0xd0c1a282210972 0x1a5c34a862111ee) (w 0x203c312878b0a7e 0xb0c0d9881b0ec6 0x24fa110c361101a 0xbec0cb800d0666))) (q (q (w 0xb844be8b7505f2 0x8843df829514ca 0x29f4272801f036a 0x18c4262881309fa) (w 0x5440882c30366 0x203440a886b1132 0x2bcc0cb41b39036 0x12f440a84b70936)) (q (w 0x328c30f88f71196 0x205440c857f0f7e 0x1e9c495855b101a 0x54286881b0366) (w 0x205443580590faa 0xc7c49f81968367 0x143614a82218686 0xbe417d8b990bfd)))) (q (q (q (w 0x318410881968a27 0x734532851313c2 0x144e02c84c70982 0x13fc23e89090389) (w 0x12e429485110a02 0x25ec47b853d0a7e 0x1fa4110861d0c3e 0x206c26384df101e)) (q (w 0xa54161880d097a 0x142c26085810f7e 0x88602d83f2838b 0x156e0da84ef0496) (w 0x12fe07d8115097d 0x2dac1db807710c9 0x2ec25f86b7121a 0x1fec367855b13e6))) (q (q (w 0x7141fb84010816 0x204414a85130f1a 0x131c26088990ba2 0x1efc25e80590a16) (w 0x20343ea81b30b02 0x13c44b58196838b 0x13bc4698196897f 0x189c56187fb097e)) (q (w 0x13fc23e849b0eca 0x12e425b85290a1e 0x203c3f4853d0a7e 0x1efc28584c709be) (w 0x13bc25f44f18b02 0x13c420087fb1106 0x206c406850b098e 0x1d7225fc5810f7e))))))) (q (q (q (q (q (q (w 0x1fec1ba8197022e 0x6d431384f71586 0x13fc23e82470eca 0x14a4287851109f6) (w 0x1fa429e853f0972 0x137c2608811101e 0x206c406850b098e 0x12fc3c685810f7e)) (q (w 0xedc03b8b46897f 0x1fec3678197022e 0x23dc25f84010816 0xd1430e861f12f6) (w 0x1efc25e81c51256 0x1f54408880d0b02 0x1640d989591132 0x716286892a8367))) (q (q (w 0x223c1a183230bc1 0x2c3449582ef05e2 0x13f429f853b080e 0x15fc40c84c51026) (w 0x1643ea8763101e 0x6cc351868d0c2e 0x12fe40a881b101a 0x2362278c07706d5)) (q (w 0x12fc3df84bd1196 0x1643ea880d1036 0x1df425fc8150366 0x12f40e28ca28a1b) (w 0x185c3ea880d0a1a 0x12fc28584c10366 0x1e40a7405980b2 0x29f460684e48367)))) (q (q (q (w 0x29a43fd41c589fa 0x29f42728365036a 0x14b21b2c4fd002a 0x85412d44bd879a) (w 0x205447989ab097f 0x9843ea826d0f1a 0x11f425e450d80b2 0x15ec2f68bc88a27)) (q (w 0x22344bd88f7038a 0x186c30e861f10d6 0x712296c4fd0c2e 0x1a8c2cf886b0bd2) (w 0x14b41a08c9d0642 0x13f413b826d04e6 0x1a345e484b88a5b 0x71433e886b11ee))) (q (q (w 0xbbc59a859f0bd2 0x9dc13682730a5a 0x14e428984b6838b 0x25ec47b83650af6) (w 0x187430f886b111a 0x203c3f486170c36 0x15fc40c451389fa 0x144a2adc4c50a5b)) (q (w 0x1b3c139826111d6 0x1e3464c881b04f2 0x204c3ea805904da 0x2054406850d0ab6) (w 0x7c200836c8bdb 0x29f427283650972 0x25ec47b86371792 0x1aa43558b3510d6))))) (q (q (q (q (w 0xd0464e83210d46 0x1d8c40787e90bda 0x9e43678261002a 0x164136878d1932) (w 0x15fc40d84fd0faa 0x2034286855b1026 0x23ac0e2401f902a 0x204c2bf801f05d2)) (q (w 0x203c3f4850d0ab6 0x206c40a80150ec6 0x9b43c6880d1932 0x244a00ac7d500b2) (w 0x1004409892b0a26 0x17fc3fd81c9038e 0xc7c199832f00fa 0x84c5ca825704b6))) (q (q (w 0x203464c80150f7e 0x1e3413982611036 0x16413c86cf04da 0x562c088150faa) (w 0x23cc00fc07512e9 0x1e3413080150f7e 0x16413c86cf04da 0x20c12d40158faa)) (q (w 0xdc20e2c21500b3 0xe9c5c343658c6e 0x14361dd89a486db 0x642289c10513dd) (w 0x5440b455b876e 0xebe1d78520802b 0xb322f6c3b10a41 0x32c2cc4625836a)))) (q (q (q (w 0x1aa62b1898e8c63 0x3122367c5811029 0xc0c4f64763880e 0x167a3bec13f0baa) (w 0x6d416345e98bd2 0x1e36200889e8f17 0x15aa318c0c50c61 0x18c2d1469b8d36)) (q (w 0x7ec12345a380d2 0x13142b6885683f7 0x203e63a87388f4f 0x2e92408c8c90491) (w 0x11c5a34857898a 0x1482441c5251356 0x19ca447c2330476 0x1b3c3df4673839a))) (q (q (w 0x227e0fa8a828d9f 0x1e9a465c4c517e5 0x10e42b547a78a5e 0xb5a21cc5770af6) (w 0xa6a475c2b30572 0x11444748f1838e 0x244e17483409213 0xa32495c2e90e19)) (q (w 0x9ac4d846018c02 0x19ac18f86c0926b 0x12e2360c4b90632 0x84431448a99152) (w 0x251e0858c408c53 0x40a4b1c9230899 0xc72081c00b0b9a 0x232412645cd822e)))))) (q (q (q (q (q (w 0x15f442548c98286 0x25d602e897892d7 0x11724bbc8710281 0x21a4c7c3470696) (w 0x97404349a58426 0x16c0da82451363 0x2a430049e784c2 0x2e4404340a9831a)) (q (w 0x27b613a83448c03 0x291453b4a6985ca 0x177c1954a45819e 0x177e04189c08657) (w 0x3d253cc3691345 0x2edc0434a838046 0x11cc1fe8a249517 0x11d425a4ab586c6))) (q (q (w 0x1b3420086d8958b 0x18141644ac99776 0xb9c06189bc8c0b 0x2cce603872e961b) (w 0xf2e4cc83cb0dd1 0x27464cc89d10dd9 0x114c63a80c30dc1 0x2e66037814296cb)) (q (w 0xeba5ddc00d0325 0x2c8c28e43af8a5e 0x2ec43304a7194e2 0xbbc194819e9647) (w 0x9b4463834305e2 0x2f2615180a89763 0x22725ebc9731071 0x247459b4c078936)))) (q (q (q (w 0x15f44044c0d96f6 0x24fc10d4c1d900a 0x15f44264c41862a 0x31262be8b8e9887) (w 0x313613580611329 0x318e36e82e90d89 0x2b7249ac8f91269 0x29ba28dc04b0a36)) (q (w 0xeec2904a6f84da 0x32062be884695bb 0x1f7a648c57d0fc5 0x325610b8c938afa) (w 0x32663e980610d91 0x20fa64ec57d1061 0x2142650c8430afa 0x199c527496b92d6))) (q (q (w 0x9b45c646678832 0x106447c88c69947 0x1e66316879891f3 0x329624f849d0c5d) (w 0x12da653c5d111b1 0x15f440a4ca98936 0x21de43b84e69957 0x2fc60de8bf116ed)) (q (w 0x32b623a82e915c9 0xc9c19481d905ed 0x187c1a183450496 0x72c14d42f78bf2) (w 0x32be1fb88a28537 0x135626a84d10ae9 0xb722bac5b50b71 0x92c1a281b505c2))))) (q (q (q (w 0x16e648b844c8b6b 0xd1248bc3290b3d 0x31922dcc1670b72 0x1d82632c00d186a) (w 0x15fc3aa4cb1822e 0x4d265ac66f1967 0xb7265bc0b5066e 0xbec5874cb983d6)) (q (w 0x32ee47b8a66961f 0xb3265ec2a10151 0x14c04b49899312 0x32fe05d88ec812f) (w 0x1eca660c1b51749 0x145c1f24cc38832 0x5c40bc86bc998b 0x256432980a6998f))) (q (w 0x303e0de8c0e9993 0x332e17484750af5 0x202a495c92b0e4d 0x309a666c7a505d2) (w 0x1a2a667c8f505d2 0xcd1801a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14647012050793696149510),(6,1026919682631073931),(7,9664806928),(9,1188999232510689289),(10,1753174),(15,842269899086766219),(30,1094503917570736158),(31,111611974123661),(43,824246153117778006),(44,932341891634380939),(67,1425454),(74,6494024117452704669832),(75,62870046285209169762017416),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(129,163425615864559321056148537350),(143,1589806406348177440),(149,212523165492200682788326650029407069528578917757329434),(150,12215115830),(151,103366643630218),(152,14832607381),(158,1967611635298214628990811881299983),(164,5866758253904959512715),(195,1130531),(199,194621209395299),(200,1368202),(201,1400970),(202,102266796671155),(203,1859722),(207,14905419600110310195234),(208,1384586),(209,1417354),(210,1482890),(217,788217906391629969),(224,10846928735012546469894),(225,10847144907794660253702),(226,1058459723698135179),(231,100067236446375),(232,126455515512999),(233,126456052383911),(237,1090000867430719627),(253,11142099159290017587238),(257,10994736881380184383498),(259,73448995856160252103032896),(260,129207784300717),(262,8670987641971212140682),(263,1040455772025569327),(268,1094477526070509591),(269,1053937981860438154),(270,8633913992245169733770),(271,1053944579064422538),(272,114363102445583),(277,1058448728716075162),(278,1094503914618151051),(321,1040455770481934478),(323,11437247068317056942099),(324,10847144907794660253719),(326,11289920815357093109778),(331,130307833036972),(332,133053122248883),(333,73148535320217816925634729),(339,4464548965583463874585),(347,1094498968694898870),(351,26599578080260235488075790),(352,73450582312183786861117594),(354,34155991763778151360233489),(359,6936818046562217615533),(374,11806208973589042167833),(379,4772522824638343840398824986836989585221943310),(382,12416630957),(405,247606446115881701997610811420),(426,14794739153262386675778),(434,15053002578592818323462),(437,1058460275534053515),(438,12323339334091253866510),(439,12027736546106405347334),(440,12027736550504451858438),(446,1094502817858248858),(457,133605092892873),(459,279803768724178316658479456278),(462,15638077608),(469,1486246156249423882),(471,129206509478058),(478,13577348635934461657136),(479,14564376781),(482,13245271208861257801798),(485,100065759207481),(488,8523422700980246069390),(489,12322780866295170981919),(492,1026935627563204762),(493,1094493471136932041),(494,15906521293),(501,1950089428668301334),(518,2028478670243140771177216585777168),(520,1026937277300465809),(522,959381633421082768),(523,14027440272),(524,12987016787981905813536),(525,14295900304),(530,1522279351851835410),(540,113652751966364216383176756),(541,1094503917571096746),(544,1094503917571219669),(548,129207180632271),(550,11437373169657520111647),(551,133605830910133),(552,100949475365906288218857546),(579,103916332564659),(592,30226576963107594317611036),(598,125359158263965),(599,824246703410585742),(606,269902968788200383292715319340),(607,1058442681200525451),(608,16242262243),(609,1058442130840871051),(611,15705358563),(612,16242229475),(613,16443400371),(618,206716307021912),(629,3367548648892260790728930442054176270729756678),(632,1058460275534078091),(641,931039717331005828323848421448),(642,2434149150677748454006948261855266),(644,15638003880),(646,129208052834443),(649,720663362090967179),(650,842270998598623371),(653,130305953980587),(662,133055268962363),(666,113810124955694),(676,93696068076206599713513494),(677,124825834094778407486939215),(685,13893197991),(693,1675403390463148084),(696,134706416484532),(697,111225640025567413313937456),(698,2203913),(705,224308023345210),(716,14351864145614343323654),(717,1035945575932575886),(718,14499438098204019736582),(719,14315123789751604543522),(720,2312442300355490579888528234397714),(721,122406174417886809864421391),(722,15089733908562725388294),(723,15089887040847405711394),(724,1508763056686546982),(725,3023169),(726,3514655),(727,3547439),(728,134706483552362),(730,6491118844266153468700924303376398),(731,3350793),(732,240186664156269352916145717279),(733,3350797),(735,3481873),(736,3514641),(737,3547409),(738,3350805),(739,3449113),(740,3514649),(741,3547417),(742,102816283967627),(743,3416349),(744,3383583),(748,12214599737),(749,3547423),(750,14499591230488700059682),(751,932341341543014539),(752,269902968788123804504984715298),(753,14499591248083033849922),(754,217710953578554),(755,120960171851915),(756,10884029392041627942946),(758,129758144340138),(759,3186987),(760,411078048925814595148352666896638757109794),(761,111526358554691710335696904),(763,3481903),(765,34155991687194967395319822),(766,3186995),(767,963869287847886934),(768,96768433020974),(769,3055923),(770,1589801458478759958),(771,843872),(774,3547447),(776,3383611),(777,13872496542763753201720),(778,1130563),(784,3547457),(785,13097638680886774136866),(786,1396207697397170198),(787,3187015),(788,846779546028187787),(789,3252579),(790,14942313105852063088706),(791,15052993570294320398402),(792,117570471175457090184601610),(794,3318087),(796,3187019),(798,1089973926376063130),(800,103366643826845),(802,24181431311140196295327758),(803,3514703),(806,8966113030801762697370),(807,3187027),(809,3383639),(810,3449175),(812,3514711),(814,29319845686869884500394006),(815,1130597),(819,34156139369260889183739936),(820,10604331038),(822,15436169318),(823,16241475698),(824,1130608),(825,1040432681274704047),(827,3023207),(828,1040450275608510671),(829,31435871654542306642878486),(833,12349530250),(834,1058448728514674830),(835,129205234262155),(836,1058449279075721355),(837,10470113308),(840,711635265403674654),(841,15704604778),(844,3383667),(845,1801504180029521972),(848,4316799350066922192914),(850,11142297321521979711530),(851,3579060207452397232153),(852,1693488165703065656),(855,194621410746467),(856,837753099548024890),(857,1026919683100868776),(858,11806208973589243494429),(859,8633918497494601515146),(860,968361341596418201),(864,3793231542043442518445876608106528),(865,1058448728715903115),(871,128657223270486),(882,10201677848),(883,819708463931842614),(900,1445717610041311280),(917,34156139261156903793066016),(918,83572145463383),(933,1445681871819456526),(934,1504311682318065678),(936,12214943798),(938,12483379258),(940,1130560),(942,1094500067199631499),(944,13825556558),(945,153824247165813226898073070772647151149090),(946,14315123807345938333762),(948,1130592),(950,931039112868091513011654033446),(951,1876106),(952,133605831123122),(954,23879015370781403396653070),(956,121508585619610),(958,151046518514938761147261861910),(960,1130616),(962,1062978718233125003),(965,1396207697464320050),(966,299615645461932311582263738393),(968,1661881594719895584),(969,117269494144196338226946082),(970,129206576603278),(971,2454441463197140911797272880627740),(972,16617053857906804223007045228454862882),(979,74055672636498179599925414),(994,837768498281513018),(1031,7896026205551489368087),(1032,1292559484488859662),(1065,133605160050886),(1066,783705507583754289),(1067,8966176092743230144678),(1068,95665095319569),(1069,95667176218673),(1070,12322934001327489499206),(1071,196819561537603),(1072,196819561537571),(1073,125359158403281),(1074,113813011112078),(1075,111227595520068409375907920),(1076,11142049619144025038865),(1077,3383655),(1078,2941249),(1079,1445712111812001830),(1080,2629919),(1081,1445673074652561430),(1082,120960373612683),(1083,31435871654537908059422734),(1084,126451421356128),(1085,126454038577241),(1086,69518842983037269615321177),(1087,1445681871819456550),(1088,10201464921),(1089,8670996659617236861067),(1090,34156139369260888915304480),(1091,2941215),(1092,1292568830941724704),(1093,133606435119243),(1094,3449209),(1095,129206173704365),(1096,1445722008624889912),(1097,36574286196933771651383344),(1098,1094503917638443206),(1099,1026940026482163865),(1100,3383599),(1101,3088671),(1102,36574286124867380446691360),(1103,1040455771153162409),(1104,36574286124865180886564896),(1105,12986944725439260139551),(1106,13872496542763753201752),(1107,2892063),(1108,29319698112917294823948302),(1109,99517681959056),(1110,299615645646426784365235789894),(1111,36573843430029008950460454),(1112,1035907085978312785),(1113,711647912471961630),(1114,788217906391629963),(1115,2028448957264014187371642338213922),(1116,3481959),(1117,34156139261147557071765518),(1118,36573843362457421347078166),(1119,120959836217483),(1120,129207381934287),(1121,1040456873416532166),(1122,133605428486346),(1123,11806425149669892284448),(1124,14206428078128464511811598),(1125,1094503917570941109),(1126,115462278439071),(1127,702623118883528763),(1128,101167352135703),(1129,120960172212363),(1130,1040440377856114857),(1131,10604380193),(1132,1020099166546597742856454406176),(1133,1466506),(1134,968374535870169230),(1135,11437526296992653131814),(1136,13577348635934796931113),(1137,851283146058317978),(1138,13872496536165005320217),(1139,1364608281359892494),(1140,18777373921608664497711995048570707974),(1141,103916131229862),(1142,19647258394216945615552526),(1143,102816485294234),(1144,73146875104243433854066857),(1145,14362427478),(1146,819754099772031030),(1147,3514721),(1148,279803768724178326555694850080),(1149,29319845686888028321480733),(1150,3481935),(1151,24181431311148993462222862),(1152,3449143),(1153,1292586425543950368),(1154,10537361466),(1155,837756952402681914),(1156,1058443230822129803),(1157,1040449725382910154),(1158,13893214362),(1159,1445681871819423758),(1160,3383607),(1161,11806461178467179749408),(1162,36574286084320138514333728),(1163,960671696029296936800586317853),(1164,26599578080273431238426646),(1165,1292563883072208918),(1166,2810143),(1167,26599578080272879938953242),(1168,3088727),(1169,2547999),(1170,126456253759655),(1171,1292563332980850710),(1172,26599578134329822517215302),(1173,819740898450939932),(1174,1040432131183337622),(1175,15302631624),(1176,117659958714422),(1177,2892119),(1178,106692167985821077882535953),(1179,932333094467485835),(1180,103366643761291),(1181,133606032556210),(1182,16309330098),(1183,103366643826827),(1184,1589797059895279630),(1185,29319845722916825407553568),(1186,102815008735374),(1187,68915671624569631903293579),(1188,87420771614784),(1189,12282151050),(1190,788217356300238987),(1191,842269348257251467),(1192,1062978718233223343),(1193,932341340804694166),(1194,1094504467595583658),(1195,19647258394225192422604814),(1196,3383631),(1197,34155733468823776722681870),(1198,29319698112943135964528654),(1199,2941271),(1200,2744607),(1201,10588822942266880737311),(1202,1040432130981970062),(1203,8486340029205837258813),(1204,8929061886975671803965),(1205,16242262136),(1206,13208413754460270542886),(1207,19647110820264355939139598),(1208,116560246309013),(1209,16309330130),(1210,14508844000472858901004305),(1211,1445673074652561422),(1212,14508844000472858901004302),(1213,3481969),(1214,299615645461891771489036132384),(1215,12550750365),(1216,1053957775351300234),(1217,1026938926702100680),(1218,103366643761203),(1219,102816753819802),(1220,16624574905800796888285198),(1221,2028448957264014187361744988487686),(1222,2028404384168011861222355525255174),(1223,188022327369750),(1224,13872496542762679066649),(1225,128649974456375),(1226,19647258394225192691040270),(1227,96720965453179301778620448),(1228,83567246254135),(1229,102815746990234),(1230,120960373448863),(1231,6715317457702084681759),(1232,13872496542762075086873),(1233,13208332681418425950255),(1234,129205167022126),(1235,129207784136843),(1236,129206509420686),(1237,129207784038539),(1238,11843354666614263267366),(1239,299601136617913825975664427040),(1240,96768164479022),(1241,927784408285929501),(1242,1508768004556062768),(1243,125358420082888),(1244,134706416525492),(1245,279794095952431733781381193750),(1246,19647258430258388293386262),(1247,103915594293390),(1248,96218677321870),(1249,102816283967647),(1250,1058449279075868826),(1251,129206710821018),(1252,1693481561116835896),(1253,95667175825457),(1254,79169199677487),(1255,3023191),(1256,10201014327),(1257,1035946125889749142),(1258,972895730905194646),(1259,133605092835482),(1260,3449191),(1261,1040449725315760270),(1262,8412710711340798935190),(1263,8412710711340798976150),(1264,12416557208),(1265,13872496542762007986201),(1266,127000640020519),(1267,3288653839),(1268,8486326530506415726742),(1269,1035928531555958934),(1270,11806208971938969419793),(1271,720663361889640587),(1272,8539496118570289373311757392994342),(1273,1094477526070509718),(1274,1094477526070542490),(1275,12987016787981636993041),(1276,1099011914909311159),(1277,133605160050838),(1278,15772262554),(1279,1288108110657085466),(1280,129206576603334),(1281,118211594494102),(1282,19647110851799450076315670),(1283,13577312603837364265008),(1284,118211660873787),(1285,26599578134303431016529942),(1286,121508585685146),(1287,12987052816778589241376),(1288,14094540954),(1289,1094498968359362743),(1290,127007620407462),(1291,1099011915513651410),(1292,1053963273178300620),(1293,16926990841650492131688462),(1294,12618036865563303231567),(1295,103366643826847),(1296,34155733486843123370377230),(1297,1544788004408262688),(1298,29319698144468883111936022),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,10551803340134145040406),(1302,1040449725517127830),(1303,114363102093451),(1304,15772434637),(1305,129207784562893),(1306,716156463458951310),(1307,932356186829086859),(1308,87971601817742),(1309,129207784259723),(1310,1035927981598785678),(1311,819708462119526417),(1312,29319698112943136233275424),(1313,12654903332112488210463),(1314,26296202859679909463449626),(1315,16926990841650492131721238),(1316,1044962122311000233),(1317,26599578134303431016497166),(1318,29319698112917294823981078),(1319,13577312604388730871887),(1320,73148646153821141134328012),(1321,8966176068551893532811),(1322,129207783759947),(1323,12987052816778052313120),(1324,126455716888743),(1325,29319845722916825340444701),(1326,133605495554226),(1327,36574286156395326617550880),(1328,824251651682672790),(1329,1067478470241165512),(1330,1094477526137757862),(1331,1585388571379564576),(1332,11806208971389213605905),(1333,34156139369260888311283782),(1334,36574175471422335722389542),(1335,111225344855148633803726895),(1336,8670996659617572446408),(1337,1661876646850478150),(1338,2292179711696996176202508521848911),(1339,10551929453568162258970),(1340,108202661326189092844003375),(1341,289712427268365160154757873716),(1342,13208413754460270772294),(1343,824256049930616982),(1344,29319845722928921511723030),(1345,65288783422201560281809041),(1346,1040457423172321486),(1347,155187536811564007439242885925398718726178),(1348,932345188155777078),(1349,842268248410013742),(1350,500915750973232424705161973518060919259202),(1351,1040428282691272873),(1352,936862534161621046),(1353,1508759207657734176),(1354,29319845686895725909377038),(1355,3579082724901046706193),(1356,115462278439051),(1357,7674638245172531699743),(1358,11437373169657520209951),(1359,8523422699330979029146),(1360,36573843362462369485094944),(1361,5829873742162616893457),(1362,118761685827607),(1363,2271889873848535090615370251567138),(1364,120959836577951),(1365,125358420066458),(1366,127243907144476693860114454),(1367,1661885444017373222),(1368,571996609764109550677930729494),(1369,1094498968359354550),(1370,3579060206902842753046),(1371,86446313615642172389064735),(1372,14765604891),(1373,14764630091),(1374,34155991687204313848217632),(1375,55497419007051623021921723318199173186),(1376,1589819052812550214),(1377,827042477460455760500823244872),(1378,12987052816778924843040),(1379,127558852821031),(1380,113259362132049),(1381,2744641),(1382,11806461196059701379097),(1383,1094504467595583690),(1384,8633913992245169840270),(1385,133605831139541),(1386,133605830860978),(1387,8560329705972183711912),(1388,8296332496021207130562548075782162),(1389,103375628089503363965288518),(1390,129758144053387),(1391,1089973376687325334),(1392,100957481266335730660638790),(1393,133605831139506),(1394,29319845722916825407619104),(1395,14352192925980401221638),(1396,1040456873080971463),(1397,1094492920508293259),(1398,1094493471136735385),(1399,827009236169709322316370542671),(1400,129207381475467),(1401,129207381745803),(1402,129207448977578),(1403,1058456975657222283),(1404,129205167014027),(1405,15772115083),(1406,1067474620272427162),(1407,55497418957532510145617503549334413330),(1408,534854176828931903333271257224),(1409,129207381516427),(1410,127008761258150),(1411,1089992070465749194),(1412,47525417885100442990887960881211252750),(1413,8929070911221921120426),(1414,26296534923593984359268377),(1415,65288746528717261354746001),(1416,1445708812606111776),(1417,16616688737389691836617105506075492358),(1418,13556752411),(1419,1094478076094898330),(1420,103366643761311),(1421,1044962122311327951),(1422,1062970472500002995),(1423,8929066404873044705419),(1424,1089992070465708237),(1425,1589827849979445286),(1426,1040432681274695830),(1427,134705946730703),(1428,1589832798117167152),(1429,1026931779137937562),(1430,846849518089030855946956030024),(1431,936862535503929483),(1432,1058470171206344843),(1433,7600878300365559554063),(1434,123616834470152191827386402),(1435,10551929453568162258958),(1436,134156727894231),(1437,11745214602),(1438,1040455772025569454),(1439,11806208973588706598929),(1440,10671579232),(1441,1040450824424702118),(1442,1040455773166624934),(1443,1026934528051200142),(1444,8523422700980582056135),(1445,8523413693780991590574),(1446,129207784562858),(1447,8929260061856581927062),(1448,2089335797133173826439968242941962),(1449,6862837375892594237487),(1450,11031603344631304355874),(1451,125908511481958),(1452,1044962121573064870),(1453,1445686270402904102),(1454,57124143269719434202447886),(1455,13557293213),(1456,8929188013058905292939),(1457,8929188015807684362379),(1458,6715326495140123959319),(1459,133055739773139),(1460,1035927976296177703),(1461,1094500067468443802),(1462,87421510402063),(1463,126458401571015),(1464,74051170959814380025741344),(1465,10201276503),(1466,14362542169),(1467,12322888959833724805134),(1468,13577312602188029493265),(1469,12617969311018801094687),(1470,130307833036971),(1471,837756402579406875),(1472,160949132097932079029763121166),(1473,73450914556265487358607560),(1474,26296202859679909463449614),(1475,12322934001327489499150),(1476,927803650880184367),(1477,279805884750272098667825020966),(1478,927828388952268815),(1479,1089970077414260850),(1480,96768768688283),(1481,846779545692659851),(1482,846779546095444138),(1483,810742502202261534),(1484,10551893420373096783894),(1485,102816082649152),(1486,98967590600768),(1487,99517547667599),(1488,96217938911296),(1489,102815008776256),(1490,1040455773099507878),(1491,1094503917571063974),(1492,1035945567341568064),(1493,1094503917638443174),(1494,102816753819818),(1495,101716571013289),(1496,67132504457827065467285634022837059613),(1497,8929066404873380405418),(1498,129207784399021),(1499,842269349196808334),(1500,833262149740863630),(1501,1026919682631098536),(1502,87421577068602),(1503,702645111263797276),(1504,1860030631871332366),(1505,96217938911248),(1506,579410346652172238706258558992),(1507,12550791339),(1508,289712426013869455805281026054),(1509,968374535870095503),(1510,846779544618786955),(1511,846779545021571226),(1512,8929066404873380380826),(1513,7600878270131204579382),(1514,1094492917286953099),(1515,15369650290),(1516,1058470170803527855),(1517,11806425149670160719904),(1518,129207381500043),(1519,129758144512139),(1520,13577348635934797389872),(1521,111225640025577860217970735),(1522,133051510644766),(1523,914332989542072475),(1524,133056611729438),(1525,1094503917571219657),(1526,5829855740962542395422),(1527,11208482971),(1528,255041945181199821217651351566),(1529,133605830877365),(1530,7896134288640320413774),(1531,96768768655499),(1532,53332287348800),(1533,1058472916629209118),(1534,128104850071694),(1535,968376736504078478),(1536,103366643802266),(1537,10335526995),(1538,927841585306673206),(1539,66797616168244988608970784),(1540,12987016787981637378080),(1541,1058471270650429582),(1542,26599578134316075467399182),(1543,108202698242195238399959087),(1544,702614872478982169),(1545,96768768565387),(1546,127008760987814),(1547,927794302950825999),(1548,824246703410593945),(1549,8707921672960638042284),(1550,133056612122702),(1551,927820695659610193),(1552,1089997561312190569),(1553,1053968764226060393),(1554,70125667458940372104904840),(1555,98967590600824),(1556,8671005660219421343883),(1557,1053967120931905690),(1558,1103500670391722134),(1559,927828395059970191),(1560,968375087236792473),(1561,124806650757288),(1562,8412557571359201657000),(1563,1026919682631073959),(1564,1058449279075877039),(1565,123615100178952994481725446),(1566,120959836577949),(1567,129206710657163),(1568,8633923006042299809964),(1569,16241262699),(1570,1094478076094898346),(1571,101716906541081),(1572,1089970077414260843),(1573,8523220017004298854539),(1574,23878683284360327426474001),(1575,8670987630975357599883),(1576,5829819707764255350814),(1577,127008761110703),(1578,1040432681274720431),(1579,69823878640316744065187990),(1580,8523413693231168676009),(1581,7600770183740147687454),(1582,4464580488031405129753),(1583,8523364137141049614495),(1584,8375664084311025746090),(1585,819734301381173264),(1586,68915671624570731414896779),(1587,133605092581515),(1588,1053941280395296874),(1589,927840490828922958),(1590,8486430115490425069607),(1591,12987597757831394820128),(1592,8929151935873978343439),(1593,15704998003),(1594,963870386016215063),(1595,98967590600800),(1596,79167052046361),(1597,1035926881885814886),(1598,1035927977906790439),(1599,1094500068206264470),(1600,15704416368),(1601,15772303499),(1602,23878056036510077672480790),(1603,15771754635),(1604,16241131579),(1605,19647110815760756311769105),(1606,95667175694383),(1607,1099011913835569335),(1608,16241221696),(1609,15704416320),(1610,842267147891531840),(1611,846779545021571229),(1612,927820692370874383),(1613,112736502093620529255030818),(1614,15705350259),(1615,129205167055005),(1616,133056612319334),(1617,7600770189235155492879),(1618,123314123386407213708361757),(1619,710614156725252674131673350176),(1620,1585388571379499040),(1621,128657222688854),(1622,299610809352780439751368302624),(1623,12987449133545864831007),(1624,113262248288334),(1625,12483379315),(1626,16241868938),(1627,8117382631936224346265),(1628,828762948092739721),(1629,1932165742687092768),(1630,282270278483854357868694290438),(1631,45639348037424201655902222),(1632,1040455773099507751),(1633,106392187177829944342790176),(1634,12322906970383876186126),(1635,702640713217089569),(1636,68623707732133345900019043124610875426),(1637,113643491624268673533354039),(1638,927841584031473721),(1639,6715425585332478287929),(1640,8412526040113757782044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f12572c17115c9 0x19c219bc339066e 0x1fd445b4339801a 0x115a45bc7771066) (w 0x1a343298cc90866 0x100427e8a870a7e 0x742543c36908ea 0x32e407b4cd383d6)) (q (w 0x33560f580f69973 0x1c4220fc41f1315 0x32443ef498b82b6 0x335e2bf87b89923) (w 0x2eea66cc10b0eb1 0x2ddc3a04cdb8466 0x16046344cdd8e6e 0x16044244cdf8f8a))) (q (q (w 0x2062670cc730f9a 0x16044024cab9956 0x184c4254ce38f7a 0x212a672c83f108e) (w 0x1cc2673c7cf0b02 0x1af2674c7430b02 0x922675c15b02ca 0x19842d78959198a)) (q (w 0x337439c4cc58cd6 0x19842ed89590282 0x31443a24ced8cd6 0x1e7c2c087b098a3) (w 0x1f2c0ff884699df 0x35c5808c3099e3 0x33ac55186be9603 0x1ef403787309547)))) (q (q (q (w 0x2d4e5a987ca99d7 0x22ea679c15b1455 0x1c6245dc1f90a4e 0x2a1c3a4415782ae) (w 0x1cd43a287390e82 0x1f82543c7370e52 0x1bb267ac6ff02ee 0x1b8267bc16702c2)) (q (w 0x299a67cc16702ee 0x20d419c4a678cc2 0x289e2008a268673 0x202a67dc3691081) (w 0x139a67ec6f10902 0x2a1c1b484fd048a 0x1d1c01e874119ba 0x16042bf895910d6))) (q (q (w 0x100425c866119d2 0x1d2439887370e8a 0x12043e7403d8e72 0x176c2e18b0889cf) (w 0x2c262c087de950f 0x2b2425c4cdd8f72 0x340627e87dc99ff 0x2202273c4e70dd5)) (q (w 0x12d425b8cfd0802 0x5940ba86e09a07 0x1afc0b086ba9a0b 0x16043e54d059a0a) (w 0x160441f4d07908e 0x229c6814d098f8e 0x124c07d849b027e 0x13bc23548a78932))))) (q (q (q (q (w 0x156446184689a17 0x137c516837916ae 0x256e037895a9187 0x2c6c1ce855b1215) (w 0x6a414d439d982a 0x156e20088a88537 0x22a633084031781 0x1f2a516c37908d1)) (q (w 0xe542444b579412 0x15c25e0c46508d6 0x19824dcc9b9185a 0x152e20084b90a96) (w 0x13f4205826f0a7d 0x343613782c4985b 0x922687c1930a49 0x1c7466848e791ce))) (q (q (w 0x34461db868299a3 0x344e0398113029d 0x10b4089897318fd 0x31c663886da92e7) (w 0x323268ac08102a5 0x34c3724c8d8486 0xdf626c837c9a2f 0xcda5b2c2c316c9)) (q (w 0x5f42894337866a 0xb0614782c08a27 0x12f2282c4d10a09 0x13743d344bd89a6) (w 0x322e0b18c8a8f4f 0x2a1a247c48f0631 0x100c1f2415d82ba 0x34660228b60950f)))) (q (q (q (w 0xc7220ac3590829 0x8dc5dd4d1b91b6 0xb1627e82c49a3b 0x1f3c3638d1f84de) (w 0x125a690c7cb0f8e 0x316c3a04d239a22 0x34962bf86c698b7 0x1baa693c8c11011)) (q (w 0x34ae3808d298afe 0x34b637e85810dd5 0x7fc678826f0dad 0x34be289876883ff) (w 0x30da698c6b10f7d 0x263c3f44d3383ce 0x205423d86fc931f 0x34d60e68c14902b))) (q (q (w 0x1efe3df84750f81 0x2a8c36881570e75 0x2a8e1b08aa482af 0x1aea552cbbf0e31) (w 0x23c269bc4810816 0x7b41ce48f18352 0x31da0f6cb1b168a 0xe762ff8c2708ea)) (q (w 0x2e3a58dcbe50e61 0x1f023e2c7c50afe 0xb1435f4be59912 0x1f2a162c7490e76) (w 0x32264268c778afe 0x213c40b84751049 0x34ee2bf87ce9a73 0x14b43df4d3d90a2)))))) (q (q (q (q (q (w 0x14b65f28d3d08ea 0x34fe1b484011449 0x208a6a0c7c10f7a 0x35042c088051a7e) (w 0x1efe3df87ce9a7f 0x34c467385811029 0x34c62c08822902b 0x5944fb4d418f82)) (q (w 0x350e1028bba82cb 0x229e21683bb114d 0x2f526a2c3bb13ad 0x351e633825b1722) (w 0x25f26a4c075097d 0x19c43728d4b85e6 0x1b926a6c66d0eb2 0x1cca6a7c75905e6))) (q (q (w 0x1b226a8ccf719f2 0x328c126417582ea 0x34042bd4ca3848e 0x198c310888d118e) (w 0x2f0a6a9c4b90cd6 0x1b926aacba102f2 0x4445d18d5782ee 0x35440aa8d55029e)) (q (w 0x1ee40bb86ea9ab3 0xa544f489f29ab7 0x34c6aa815093d3 0x41c60c4d5d82aa) (w 0x5c40b387230e8a 0x358606b894a9abf 0x30a251ac0791469 0x144c3384d6380ee)))) (q (q (q (w 0x359e2c984969acb 0xc74263804b13f2 0x31926b4ca53062e 0xc726b5c3190666) (w 0x18a43ac4b9b9736 0x35746ac4d6d866a 0x35c610885cc9adf 0x1f8c5b083bb1925)) (q (w 0x35a614a8d689ae7 0x3643ac8d739ae6 0x104c1f74d759746 0x126424b8461125e) (w 0x126c5794413876e 0x1f4c2be83970fbe 0x104a6bbc733010e 0x1f6c6bb841380ee))) (q (q (w 0x13f468686c90176 0x319c18e4d77810e 0x45c6bb87e3052a 0x1bb4240875901ba) (w 0x14826bac7dd1aea 0x325457983bb15fa 0x27a43f1857d0fbe 0x1d6408b8d750eb2)) (q (w 0x2e8c19a8bce95fb 0x5540b58d510e22 0x252257ec6ed15fa 0x11d44ac87d515de) (w 0x30b4686868d08da 0x54c0bf86c90816 0x13f45d180d31832 0x1a246494d758fba))))) (q (q (q (q (w 0x1d6408b8d728d13 0x30a46494d7381ae 0x1f542a587d300ee 0x1f7427e8d0d0d92) (w 0x4c407a4d778fc6 0xedc4868497112e 0x149c29087de9af3 0x256c442857d074e)) (q (w 0xbec0118d790fa6 0x35dc64a83191ad6 0x1b246b987db0eb2 0x1f8c3ee84fd1a1a) (w 0x35d43998d7313d2 0x45c3ac4c95810e 0x128264acc951ae7 0x24425b83cf0242))) (q (q (w 0x176c2e188f70282 0x102c61686970d2a 0x21c42d86c900ba 0x2a0a6bbc7d90fa2) (w 0x82c6324a8385f6 0x6045804c659ad6 0x319417d8023161e 0x1d6408b8d77084e)) (q (w 0x11fc3ea80d708ca 0x3254236847508fa 0x1f6c0438d750e66 0x1a243f14c958fba) (w 0xcd418b829511b6 0x3064399815b0e22 0x3364388468982aa 0x33665d1873302b6)))) (q (q (q (w 0x1a2657e8c950d12 0x25f468682f30d75 0xbcc6a94afd89fa 0x22c657e86fb1162) (w 0x1c042a58b630de1 0x13f44be82f30de6 0x2d841db88028a97 0xbcc6a984010de7)) (q (w 0x3646b4854b0df6 0x54c03988b08a97 0x152e34480870a96 0x1b543a082f31915) (w 0x50a57ecafd0df6 0x1bc46c8b638ba2 0x1bc264ac26d0802 0x1be43708c950826))) (q (q (w 0x35ae05d897d05e6 0x1d0464a84131005 0x2bf657e8d6b105a 0x165a6b5c0bb01ba) (w 0x15f437e4d758a4e 0x126c57986fc9aef 0x35ee13689430afa 0xc7c18c82171aed)) (q (w 0x25f417987011af6 0x15f4598883e9aef 0x354c1fb84011006 0x35dc37d884305e6) (w 0x152c6b589e90992 0x21c6a68689010e 0x152c08b8d4c8a97 0x1745b1454b810e))))))) (q (q (q (q (q (q (w 0x9b469b86bb11b2 0x1be42094b318902 0x1b845988c9519fa 0x12045ba80d91663) (w 0x6125b1c1170176 0x53403980431336 0x24341af499b82a6 0x256446c4d3786e6)) (q (w 0x33f4200806f07ce 0x266c37084271a6e 0x119424086f904da 0x11b45ba846906c2) (w 0x12043728b63022e 0x152e34480870a96 0x1b7c4cdc335192d 0x5540b881771aa2))) (q (q (w 0x1b022a5c6890a96 0x1b0604080431592 0xc5c5aec1f916b9 0x347c0074b63863a) (w 0x54c0bf86c10cda 0x21c13680d31832 0x325e1b48a408d83 0xedc6558c1d0802)) (q (w 0x347e5b083a70776 0x34de2a580d71ad2 0x34dc3a08c950de5 0x21c05d80d71ad2) (w 0x1b06344854b0d82 0x91c24b8cbb0bf1 0x225a379c1f90096 0x109c24b8b010766)))) (q (q (q (w 0x35e44a189d30936 0x1bcc18c897f063e 0x6d40e88cd30356 0x25f41708d1f05ba) (w 0x1b044f4808704da 0xb720e8c6890a96 0x20fa379c6f3036a 0x250c2be849b15e6)) (q (w 0xbec3798319063e 0x744416884318ca 0x1a2413686c113d2 0x1a0a0e8c54b010e) (w 0x744336897d05c2 0x45c0e8c0870d12 0x12d421e862c8d83 0x185c33088a51762))) (q (q (w 0x17442038409111a 0x1bce09f8a4d0baa 0x1a2c37980bb1295 0x197c0c386150cd2) (w 0x1b0408a810f0cda 0x21c34481d101f6 0x32541db87fa830f 0x34c6b4873916c2)) (q (w 0x125a0e8c0bb01ae 0x54c02280430ef2 0x1b0664e88388cbf 0x24bc17d80271601) (w 0x109c25486c118ca 0x85c5b08a99092e 0xeec65540278096 0x2a0c0c1477996c2))))) (q (q (q (q (w 0x1b02416c2fb1972 0x20b463284db15ba 0x1de4232842712e2 0x197c013831d12fe) (w 0x1a2404381d113d2 0x61c23a846d0a96 0x74606b88f2804f 0x152c013865f9296)) (q (w 0x197a013c18708ea 0x61c23a8027022e 0xa545f440278a96 0xc6418b812f042e) (w 0x152c60c8705066a 0x9c0b3817102aa 0x42c38241878d12 0x34c334454b8222))) (q (q (w 0x1de6083868a8cbf 0x59c0c3854b0cd2 0x9e344802702e2 0x21345b083bb1901) (w 0xcaa2a5cd69030f 0x2b3425a82af024a 0x185c330857901d6 0x1744131888d0b8e)) (q (w 0x1bc0a1896f0baa 0x322c36c8413100e 0x2ec2a580d90e8a 0x20cc3bb8301010e) (w 0xbcc41a8c6503aa 0x1a2610b8c80824b 0x15f424d8af3108d 0x1a2418c831f054e)))) (q (q (q (w 0x1bfc09289e9109a 0x49601387e11102 0x32022a5c0d70a95 0x109c580889713fa) (w 0xc644bf8d7913a6 0xb74669884d0d12 0x319417d89e9030e 0x9c092854b106a)) (q (w 0x61e43f8342824b 0x49601381250ce1 0x4942a5c1170ce1 0x357c67a4125804e) (w 0x9c3f0812502aa 0x10045d48a24804f 0x16043ef8c290fa6 0x13f468686c900e6))) (q (q (w 0x2ec04387dd0f72 0x210a092c0d9002a 0x126c57846898afe 0x1bac36f8a5b1a5a) (w 0x20b6136897d05e6 0x296c24d8af11a11 0x144c41687c70e3e 0x2dd4092826d1162)) (q (w 0x496013808701b2 0x104c3e98b8d0ab5 0x13f42408d0d0d92 0x1f6c3ee86ed0e66) (w 0x120459844138176 0x3742098afd0176 0x49605d8087024a 0xb1401e8d6319d1)))))) (q (q (q (q (q (w 0x12a452d86bc807b 0x1b341db84970936 0x126c54042c58d8e 0x104e24c8497083a) (w 0xedc68484751a7d 0x5423a84130776 0x9c05d812501ae 0x1f744b38342824b)) (q (w 0x1994310897b10ce 0x125c24d84b70cd6 0x11442d8ac916be 0x156e0a980730102) (w 0x33b23c8c7910a7d 0x12d438884010202 0x126c2548b8d0fa6 0xeec63f84971ac6))) (q (q (w 0x16042bf87df0fc6 0x1ccc3ed8d0d0d92 0x21fe2bf87e2905b 0x20b423a801518fe) (w 0x1f6c3ee87b909fa 0x12d45608014905b 0x107424d836113ae 0x126424b83ef19c2)) (q (w 0xfbe1db807709e2 0x126c2548a5b0e29 0x160440283bb092e 0x100416283ef0f7a) (w 0x9b4686879107ee 0x10b45a742c589fa 0x11d400a83ef88ca 0xb1604382c508da)))) (q (q (q (w 0x126c25489671285 0xedc4ad88029103 0x9b44408497074e 0x119421686889163) (w 0x22c42368475002a 0x20b416287c70e82 0x9c04381250ab6 0x30644f786ba824b)) (q (w 0x5d60ba86ec858b 0x156e0aa8c1913de 0x12a424b83bb1611 0x156c399815b0e22) (w 0xeec674455b8f72 0xb1438284a9092e 0x5c40bc816702ee 0x9c09281550ab6))) (q (q (w 0x252a162c759024b 0xed4634405780ae 0x68c0d284130b02 0x7443aa87610342) (w 0x64416d455b8176 0x353c2ad82db91b6 0x25f43c882e10802 0x156e04384fd04da)) (q (w 0x6940e88c7f0f89 0x1b943b781a10346 0x156c23a8481002a 0xb1409280270cda) (w 0x19a432f814c8ab7 0x59c0bb865f8dca 0x494162855b02aa 0x100427887d2824b))))) (q (q (q (q (w 0x2f417a42c587ee 0x17740a085a30c1e 0x9a413285db033e 0x1e44526866b0552) (w 0xb1425c8a5f1aa6 0x1f643e88d0d0d92 0x9963ee84fd0eae 0x120400a8aed0dd9)) (q (w 0x1ccc132846d08ea 0x15fc3ef87e30226 0x3ec04382c30b02 0x119400a42658f72) (w 0x1d62134c46d08ea 0x5ac376426584ca 0x4140a8871101a6 0x1c420b5c04102aa))) (q (q (w 0x5ac399815b021a 0x262c399415b84ca 0x56e0ad875884cb 0x1bbc37086f30dbd) (w 0x25f417986f70dc6 0x174453384928553 0xf4505813f083a 0x2ec15480d7002a)) (q (w 0x1e5436b403d84da 0xaa669086cd0b02 0xb7452c8cd30131 0xfdc200803d0552) (w 0x25f4686879105c2 0x12413680fb09fa 0x10408681130076 0x494043802702b6)))) (q (q (q (w 0x50403788028077 0x185c21685d11852 0x15fc1a184931086 0x34243a089671102) (w 0x9b407d803b0f8e 0x10408681130092 0x494043802702b6 0x10b41ed89b68077)) (q (w 0x1b846958d2d114e 0xf605d80d70df2 0x11d4240801507de 0x124089803b08da) (w 0x230201dc027024a 0x12a43498a0b083a 0x464334858103a2 0x345c3aa86e50ec2))) (q (q (w 0x100416d80fb0176 0x25f43c882e105e6 0x21c336826d09fa 0x7460e886e48133) (w 0x744134842d1969 0x26423a8481002a 0x9c092815b0076 0x41406986de8077)) (q (w 0x74608687048133 0x744020809902a1 0x19a4084868a8133 0x5c40b381770132) (w 0x4940ad803b02aa 0xda4403403b804e 0x194c4e684571ac6 0x12d4391866114b6)))))))) (q (q (q (q (q (q (q (w 0x34e420e849b0952 0x275c24c8497002a 0x15fc423884d0776 0x1f2c3f080870b02) (w 0x26601d8841004e 0x28240378c29100d 0x126c2e884930282 0x211c1a189430c2e)) (q (w 0x2d5c4db41258b02 0x20d43ca8c290726 0x15fc4268581108e 0x12743cc415b8f96) (w 0x49445184b507f2 0xc9441987f50eee 0x1bc0a085d10cc2 0x7465ab89d2824b))) (q (q (w 0x4942368d39007a 0xd045668a5705de 0x5042e886170cc2 0xc940ad880700de) (w 0x44c08687450e46 0x26407d80490082 0xec3e587e1010e 0x161c24a4027804e)) (q (w 0xb6204cc55f007b 0x9c338412585c2 0x35943a240278076 0x5e40b387230db2) (w 0xec3f0802702e2 0x9f46248bc4804f 0x6146278255011a 0xcd4197833305aa)))) (q (q (q (w 0x35a4600831d0992 0x34fc684403b8422 0x5420983bb076e 0x2ec0698b750076) (w 0x1fc0a988dd029e 0x313c649403b804e 0x13245ce87e3038e 0xaa6108831d052a)) (q (w 0x147c0e384db18c9 0x1aea162c211189e 0x1d468c82dd01ae 0xb84130827904aa) (w 0xc7c56683410686 0x84418e82950632 0x125c022825e85b7 0x23dc20c849b05eb))) (q (q (w 0x177c60e82db0c3e 0xb143608c65038e 0xccc14a84c90552 0x84418c831d065e) (w 0xab464d84388553 0xb842bb8341068a 0x133c56f82dd0a82 0x21844b68a7d036a)) (q (w 0x85457a42db89fa 0x1f7c1f7c3bb092e 0x34fa267c7b90b02 0x13c620983bb076e) (w 0x2f822adc3ef19d1 0x70413984e50d5e 0xbbc2cf85eb0cea 0x16642ce85a505e2))))) (q (q (q (q (w 0x218426a88a50af6 0x21ac4bd888d10be 0x13f433086650cc6 0xeec1db8ce28383) (w 0x12d4200849b092e 0x31c0e045a38972 0x168c01484f1019a 0x34ac4458d2c89e3)) (q (w 0x20e44fe88968c1f 0x1394216854319c2 0xd840da846908d6 0x183c06b82db05ba) (w 0xb8417984f1002a 0xb0c27e88a50af6 0x21ac33586210486 0x168c331888d0cc2))) (q (q (w 0xb6c1f78d0885b7 0x28ea16dc4cf0ab6 0x132467084e5842a 0x183c06b8269085a) (w 0xb6c23a8481002a 0xee013803b0552 0xfdc2008a2f1005 0x11d453a87d284d3)) (q (w 0x320c3ea859b083a 0x1f8c29085271116 0x1ee42c0857f0fbe 0x11c0208049022e) (w 0x100467142a989fa 0x9ec67f42db8972 0x3340638cdf0382 0x33a46708d3f17e6)))) (q (q (q (w 0x70612182c3098e 0x149c25d8aaf0a75 0x71c0e085210a4a 0x97c2cd8261036a) (w 0x70627e80151722 0xfdc4b6886b11b1 0x1241fa8a2f06c2 0xb544e944f18082)) (q (w 0x131c670842d15c6 0x149444584c88b47 0x9840da84f10b46 0x1040248b9104be) (w 0x9c08b82a9008e 0x11d40e044f18076 0xaa408984f1002a 0x11c02080490052))) (q (q (w 0x706013803b022e 0x149c4b382610e55 0x9a4290810d1722 0x45c0e087dd1a12) (w 0x9c01d8049008e 0x7066b086e48077 0x9a646d81930639 0x64c2ae85850a3d)) (q (w 0x15fc349866f11b6 0xaa60cb87550b02 0x1a0c0d081a5188d 0x9a415441c18382) (w 0x1bf42be870084d3 0x221452a8a4089e3 0x1ef22c2c40106d2 0xec13445a38afe)))))) (q (q (q (q (q (w 0x64410c8a0a8c1f 0x8660cb8a13083a 0x161429283b51961 0x19bc2be86930426) (w 0x11d408a86690432 0x13f40cb80fb11e6 0x16c446d855c8433 0x1a4c33785850ec2)) (q (w 0x11d43aa85810afe 0x13f40e088f30432 0xec30781970cda 0x59c382403b804e) (w 0x197a0e0c26502e2 0xcd46b6862902ce 0x35646ae80e30382 0x12a424a421982aa))) (q (q (w 0x1f740b3874084cb 0x5c40bb86de8b0b 0x5ae6ae816b020a 0x3364307c1670cd1) (w 0x183e30787588cbf 0x355a154c8b50551 0xaa40b587591aba 0x156a0b5c1551ade)) (q (w 0x9a410c84cf02ce 0x864086860e8433 0x9c01d816b0382 0x21341628c8082d7) (w 0x84418e82950992 0x16041f788468433 0x9c33882190f96 0xda4437421982d6)))) (q (q (q (w 0x6d425d83250686 0x1c8c40b8261100e 0x2e440ad825f0a4a 0x104023810d1116) (w 0x15fc42688410092 0x19c43e58581108e 0x1f8401382190a96 0x35743a2415b82d6)) (q (w 0x1f840ad8cf502ce 0x4e2013c02702d6 0x1fc46e4139856a 0x15f41dd884a82b7) (w 0x5ae6b4885116c2 0x1b7442d840b11f5 0x1f946148d630106 0x1b746a4879c8433))) (q (q (w 0x23ec130827904da 0x1c9c10c880b0802 0xeec24b849b0952 0x1f940b587cf19ce) (w 0x5ae013884f0f02 0x21442be850d1095 0x25aa10cc3b713ae 0xc5c18c8295042e)) (q (w 0x10b42be885084d3 0xaa657984951096 0x84412a81c718c9 0x9b436e879d00ea) (w 0x18841a1826104f2 0xaa424d84190cd6 0x8644058269063e 0x351469e4219907a))))) (q (q (q (q (w 0x5ac3c0821919ce 0x5ae01387e5109e 0x9c10cc1170f01 0x191c17b425582d6) (w 0x9a6136806f16ee 0x984274886d0685 0x97c12d84bb036a 0x1a9c134879d0a4a)) (q (w 0x30a4405840106d2 0x20ec3bf82c31036 0x35c4534269908a 0xe4c4ee87950176) (w 0x10b44db849306ae 0x1d24393832504d2 0x1040238113021a 0x1f94427883d0092))) (q (q (w 0x1f3c6738d3d0f02 0x5ae013816b04aa 0x1b743a485130f01 0x5c40bc81670e4e) (w 0x9e01387e502d6 0x2cba0b5c17b1831 0x84c68d42558096 0xaa617889ec84d3)) (q (w 0x2c64097804b16c1 0xb161dd8b60856b 0x1f4a17bc8db0d6d 0xed468743ef9752) (w 0x156e1308b90899f 0x19d602480410b35 0x15e229811300ad 0x1a2634985810ea9)))) (q (q (q (w 0x1a9e0bc81770d75 0x336408881710ef1 0x704085865e8d5f 0x1aee0b8868a8cbf) (w 0x1b22371c87f0f71 0x1bce663871102de 0x1bde39f81670fb5 0xad458c804311b9)) (q (w 0x107e211841e856b 0x97412f81ef1a85 0x1be60898d148847 0x2d823ccc0851675) (w 0xecc249479d822e 0x179e08985e6905b 0x1a0c16f80d305fd 0x6940d0819111b6))) (q (q (w 0xecc08b849690bf 0xedc517849690c3 0x231c136890e90db 0xdae040836a90df) (w 0x21fe0c881971689 0x14ea416c82d1431 0xeec249488184da 0xa6a453ca19114b)) (q (w 0xedc3ce429b913e 0x22c613c8abc913f 0x2f3a407cb65101d 0x2f1c18e48b5822a) (w 0x243e06f815291e7 0x6444b3c1a11829 0x2d24429496b832e 0x262e088867092e3))))))) (q (q (q (q (q (q (w 0xcfa4f6c2111479 0x26ac0a745ab8b56 0x135c26d851c9413 0x3dc15d80b89477) (w 0x27443d040b981e6 0x58c0ac86bc93a3 0x1bd463c873a94ab 0x59c3ef4a5b9a0a)) (q (w 0x5e43664a679046 0x1b5a53ac7fd0fa6 0x299c3a14a8182f2 0x1f7c0bb86fc9507) (w 0x2abe1758ab09533 0x12da540ca811045 0x100c03088a99152 0x1bd40b986d09563))) (q (q (w 0x5dc3b446a78d4e 0x2b36030800e9583 0x1f4c39b81630d99 0x6ac26c8ad695db) (w 0x2a644114af189ae 0x1c640ac873a9533 0x4fa0e0c1c10fae 0x10043a24af59236)) (q (w 0xbbc2cf4afd8e6e 0x2c26136833e9603 0x5d635381750fad 0x239a467c8cf0fc1) (w 0x6f43624b2f83f2 0x15410d4b318daa 0x41c35c405580a6 0x1b9628986e48d73)))) (q (q (q (w 0x18a446d81930629 0x2d2608587608c53 0x2e525a7c0bf1731 0x2d5e1a08261063e) (w 0x1eca4f8c2e913e1 0x65a5b0c841037a 0x246c5cc4ba9842a 0x171e2e3861a9237)) (q (w 0x323420280610bf5 0x1afa2fdc7e10d92 0xd125d8c70502da 0x5c44124b5796ae) (w 0x59c3a44bc58e46 0x59c3974bcf9052 0x12ec5914c478f52 0x1f4c4b787369647))) (q (q (w 0x2c5c0238c449893 0x31e618f8cbe989f 0x2ec2640c87117b5 0x96c0434a5594aa) (w 0x31d4407872e9763 0x31d603782be901f 0x1eba645c91d08b9 0x324e4098741170a)) (q (w 0x50a1f5c3eb0cb5 0x1740a14c9580be 0x32e655183e6993b 0x23b265dca35010d) (w 0x21a65fc05f04f2 0xd0417082610ce6 0xf9a66cc34317b6 0x102c0494ced80de))))) (q (q (q (q (w 0x34164b08b8699ff 0x50a686c1010281 0x289c5cc48119022 0x345e0ec8246944f) (w 0x171e46385c701d5 0xd400d81d91625 0x50412582490146 0xa942ed85af0286)) (q (w 0x6c01a85a49627 0x50412582490146 0x1bc2e888991732 0x14160f185049a37) (w 0xd0a68bcd170be1 0x2c4e31083451626 0x2f4075809f027d 0x18842d785b4813f))) (q (q (w 0x16d61dd8b5e817b 0x1c9436d85130cdd 0x59c0b881790e8e 0x4443614d1f8fc6) (w 0x348617487b48d87 0x270268fcd1f104d 0x10045884d2b8426 0x34de2ed81429623)) (q (w 0x10f4157840714f5 0x15e425c84b509fe 0x187c44688f70af6 0xbcc46385c70c36) (w 0x171e2008826855f 0x14840fc8ab911cd 0xe9c68f850f1092 0xc342c14ab98a4e)))) (q (q (q (w 0x346c12481410a2e 0x1a5c34685af0bb6 0x1dec3fb8ab90a7a 0x257228bc3e51a3e) (w 0xc7c6ba495d8802 0x18844bd834314de 0x9b425c866b0cca 0x180c1464ab98802)) (q (w 0xe5450046038ad6 0x9bc434439b8736 0x1074329845890d3 0x20c46d4d3d8d46) (w 0x95c484825e9a7f 0x242610882d5186a 0x8445db89c10019 0x22a620188a89a87))) (q (q (w 0x21a6a2cc8b0289 0x3459d4d4f8496 0x355e0d4827e9aa7 0x356637680c30f41) (w 0x21a1e5c3cb13a1 0x12c5e849d18d0a 0xe9c07d864497a3 0x2af26aec4931556)) (q (w 0x2e244034d5f84da 0x358666687d29713 0x2cb26b1c2790a79 0xd8427b4d658c6e) (w 0x76402785e09ad3 0x24429e82a50652 0x1a3446383430496 0x256431085af0b86)))))) (q (q (q (q (q (w 0xc62027c16d0c92 0x22240a04d6b863e 0xd1429b84b89113 0x223430b86610af6) (w 0x21a26b6c5d50ba2 0x35d629e8d6f8a22 0x9bc2eb897b0bee 0x231c037874a9aef)) (q (w 0x1d3427b474b84da 0x97c0f8805b0e9b 0x12da6bcc1c9151e 0xa842d04d7b8816) (w 0x35fe1098b569afb 0x30ea553c1e1154d 0x36060a081430196 0x1cba2dbc5b71949))) (q (q (w 0x104403d84a5133e 0x1eb43d48a3f0d8a 0x92c0da8a14894b 0x9bc25b866b0b5e) (w 0x126c25287b30f52 0x1e0c36283d9092e 0x1eb404180770082 0xfd402d83ed07ee)) (q (w 0x267e0cb8b3c894b 0x2d944ab89790e65 0x4c407a88d7191a 0x33a207ac31b063e) (w 0x4c62fc85ad166e 0x92c12681ff16a5 0x55407b8a5a83ff 0x7a407a81ff0262)))) (q (q (q (w 0xe7c50a81b5039e 0x30ac043801501c2 0x218c21d89d707b2 0x1dc02084a5167a) (w 0x2bc44cf80430102 0x3d61fa805b07da 0x2b6a098ca7d0fb9 0x194422b84350a8a)) (q (w 0xffc1fd862e873f 0x10d6216829887ff 0x2bfa252c57f0f3d 0x332422b83530842) (w 0x19842c089590ca6 0x2632210c3690972 0x77c00882290556 0x3b41a2809f01d6))) (q (q (w 0x9d458041df8286 0x9c61a1834104e2 0xaae2498be70929 0x267e41281670fc1) (w 0x300251fcb25004d 0xccc19c4a5b8a96 0x296e0e38a5b065e 0x8e419c4aff85ba)) (q (w 0x296c15c8257175e 0x300257fcaff0422 0x84457f825f0082 0xd0252dc67114b6) (w 0x10418e41df83be 0x2eba57fc2111772 0x296c1688aff0326 0x1d413f4b018672))))) (q (q (q (q (w 0x2eb25a9cbf704be 0x64c5d64b658422 0xd02580cb0116ca 0xccc18a487390e6) (w 0x296c1688b01040a 0x2d962a5831c9603 0x1f843a2816311d9 0x1d4130807f0db2)) (q (w 0x97c12b88db00b6 0x2ec18f8b6505aa 0x10446d4b6594b6 0xc645d6c2d504be) (w 0x296e52d8b65062a 0x2d96108819114c9 0x84c4238b011886 0xba43dc4a5b94b6))) (q (q (w 0xba44634b018f9e 0x2ee63da87e310a2 0x1f025f3ccf70fad 0x9b41234c438b02) (w 0x1e563ca8ce09993 0x16bc1a183050d49 0xf4440c4cf78c42 0x360e41c80bb019e)) (q (w 0x361647383071329 0xc344bbc9770685 0x361e0378d85060a 0xed44414d8984da) (w 0x5041828c809107 0x11626c5c26d1b0a 0x12a461e4a239446 0x363612f8086987b)))) (q (q (q (w 0x23fa6c7c3b510c9 0x2c4c33548ff83f2 0x3646037826d0832 0x145a5c0c2e71701) (w 0x1dec0378b130c92 0x145e68f88370fee 0x6ca4d7c2e9135d 0x3ec5974d93822a)) (q (w 0x502597cb63062a 0x2cbc07d831f1902 0x4a597c26d16c6 0x12dc25c83870b6e) (w 0x23dc12583e70126 0x187c44c89590b7e 0xe1e20186170c3a 0xeaa2dbc2171725))) (q (q (w 0xfec3a5863f006e 0xb2a01bcd1b07a6 0x58c64e43fb85ce 0x11d42a385788b7f) (w 0xdc6764b93953a 0x9b41a2861712b2 0x2c4c34b853e806f 0x3206136806f0802)) (q (w 0x10640a083a71629 0x192433585d1170e 0x1bc20080bd11b2 0x2bcc4a54b1584da) (w 0x11a41bb803a993b 0x35c253892f112e 0x15fc64e87bc8077 0x35c58a8809183a))))))))) (q (q (q (q (q (q (q (q (w 0x338268dc0150076 0x14c411d8d1d172a 0x26e46a989bf0b2e 0x35c51f82fb05f2) (w 0x1ee457987589373 0x26fe64887e30afe 0x346c5f48c9d1635 0xec4dc8087137e)) (q (w 0x269201dc01501ae 0x1cfc28f87c5162a 0x136c36087db1002 0x6c426b81ab035e) (w 0x35c643894a9373 0x314c01349bf802a 0x307458a8087147f 0x35c4df84c11922))) (q (q (w 0x26fc5f44c9d802a 0x35c4dc803b193a 0x9b44d8403b802a 0x1a8c5c949b184c2) (w 0x26e632d86530c1a 0x10742a28c070929 0x29dc07d89b916f6 0x1db22a2c4751ada)) (q (w 0x2cda3b6c67f0d5a 0x32fa4dcc0cf1916 0x58463a49bf82c6 0x57c5f3416186d2) (w 0x2e4e6a886f50e76 0xf4a5f3c5931339 0x1d02603cb9912c2 0x1bdc40f4c7580de)))) (q (q (q (w 0x2b2460f88248def 0x327607d8d6a9593 0x147a65fc1171a45 0x4fc3a24d1b8426) (w 0x347631085db118e 0xf9a691c27b010d 0xe2c2824d51880a 0x7a44c38bba9b2b)) (q (w 0x365e061845a930f 0x366602389650ce9 0x209442a89790e75 0x366e303882090ab) (w 0x95612a8a2f0639 0x16244f084231881 0x108e14a855d0ade 0x313c15c8333186d))) (q (q (w 0x15be0f488010ec2 0x313c199832f18d5 0x21a4f0c1cb0322 0x185c5ed83430ab6) (w 0x1cdc0ac813f0ba2 0x3ec5a481110e2a 0x1f4c14a831d0ec2 0x53c576455b8176)) (q (w 0x2560aa8043012a 0x296413681870ec2 0xc445b2808719a6 0x201c18f855b03f2) (w 0x15bc16c81b50fa6 0x1d822b7c9e1052a 0xa542b789e1927e 0x37663380dc8adf))))) (q (q (q (q (w 0x3643fd847b08b5 0x2354329836101ba 0x108c5ed84c70c2e 0x85c0218095010e) (w 0x1bc4405876115fe 0x31ac17d81ef03e6 0xae42ad8311046a 0x299405d89e1063e)) (q (w 0x201c3e9856f13e6 0xdfa04ac2951002 0x35c619850909e6 0x6ac5a341f385f6) (w 0xfd443281f305fe 0xc4411a80430096 0x173462788eb14ca 0x118450941f3852a))) (q (q (w 0xdfe1fa859b098e 0x157416084dd186d 0xfd41bf81cb09de 0x294c11a80430096) (w 0xa540f9811713ea 0x30cc49d41f3989e 0x27d411a898706ff 0x108e15c81e9052a)) (q (w 0x156e14a85890ab9 0x13bc61985151249 0x12402083f50ab6 0xb640f482b90846) (w 0xa5462781f305be 0x14560c98c4483e7 0x7cc28a81970ab5 0x2c5a04ac09503e7)))) (q (q (q (w 0xa5416c82df0846 0x347409f87328847 0x306437e455b8bb6 0x5540ac81690e86) (w 0x173644888c68adf 0x2eca3a1c11511e5 0x11d441347fb835a 0x19ba448c49b18de)) (q (w 0x164418a48d5822e 0x23ae0378b2e8b23 0x6d429e8511048d 0x13ec33284f312f6) (w 0x2bba479c7910972 0x252c60e803b0222 0x1c0400a80d7145a 0x23cc236848108ea))) (q (q (w 0x130446c889912b2 0x21341368d1f1092 0x9c303403b99c2 0x130444f81ed1942) (w 0x100401d460799c2 0x3074428884d004e 0xee413866f0c0e 0x3282303cb5b118d)) (q (w 0x6a40da81bd182a 0x13041408299135e 0x24963528ca091e7 0x9b45f185110d49) (w 0x261e0f6889e9277 0x24bc55588611305 0xd64528498386ee 0x32ac1bd889106ae)))))) (q (q (q (q (q (w 0x347c42486c11306 0x261c59e8ce111aa 0x23dc1218ce10982 0x25ec49d8ca10c3e) (w 0x2ee430b88990c3a 0xec3da88511a3e 0x1f8c3378849109a 0x23542c78c008077)) (q (w 0x84463281c705ea 0x21c46a86c1163e 0xee3378ce10076 0x33621acc06f1625) (w 0x11d401388471622 0x212c18f8cab1046 0xcd4390856f183a 0x324408b803b0afa))) (q (q (w 0x32045f4437b99c2 0x211c27b80d909f6 0x9c4c18c570396 0x1fcc3b9882f0d82) (w 0x15bc197833318d2 0xec2be83350e42 0x208c6708c91022e 0xec2be8c1d06f6)) (q (w 0x163c65f456f810e 0x31a40d08ce10ade 0xec2be832f0666 0x227c1bd456f99c2) (w 0xa9c411437b99c2 0x9c41142a78936 0x2fa41e9836109ea 0x1141db8bff183a)))) (q (q (q (w 0x13041bd8497074e 0x25640f481f5010e 0x1c840b483410c2e 0x13c415382e1066a) (w 0xccc634856f05f6 0xc7c648884b065e 0x338408b803b0afa 0xcbc1998c690342)) (q (w 0x13c601d857d19c2 0x1a4c108811705e9 0x212c648831f054e 0xcbc1998c69038e) (w 0xec2be84f119c2 0x1bf406b8a60854f 0x31a427881c7054e 0xcbc01d857d0666))) (q (q (w 0xdec0d041c799c2 0x15f41998c69038e 0x71e670832f0076 0x26f42a389911045) (w 0xa643a18be9017e 0x186c446832f1096 0x71c3d882e70682 0x15f419a872102d2)) (q (w 0x3384648831f0076 0x15f42408822854f 0xec2be884b0076 0x6f42798ca085eb) (w 0x151c27d88df036a 0xbd442589150af6 0x244444682a7010e 0x5a41a086170c36))))) (q (q (q (q (w 0x324418f84c105ce 0x1ec467083350e42 0xa9e01d857d038e 0x4545548bd105ed) (w 0x211c1b0803685eb 0x32845a284f7183a 0x540da81bd09f6 0x223406788df0af6)) (q (w 0x185c30d89bd1222 0x56448a83410a8e 0xc7c3f987730982 0x1ec417483350e42) (w 0x324401d857d038e 0x2b94411403799c2 0x1c84648831f0936 0xec2be8ce1066a))) (q (q (w 0xdc17a8be886f7 0xba41bd832f010e 0xec2be81c70f62 0x208a01bcce11922) (w 0x16c36b8c1d150e 0x2ec0a98a3512a6 0x151c30b89bd12b2 0x1bf418f89150682)) (q (w 0xe9c08a8037054e 0x1ec4174837b1552 0x324401d857d038e 0x5c4411403799c2) (w 0x2cc026812886f7 0x17142d38c3b0b4a 0x228c25a838b194a 0x32c062857b1046)))) (q (q (q (w 0x26f42e7888d11ee 0x186430d861f17d2 0xdc2a385670aca 0xba41bd89150682) (w 0x1fcc3b9882f1096 0xcd43908c91063e 0xcbc1998c6903aa 0xa9c0e387b119c2)) (q (w 0x211a01bc03b0afa 0x329431784b7080e 0x187c2e888f71b02 0x11fc23e83410c2e) (w 0x20bc411884b05d2 0x324418f87f30ee6 0x71c3d883350e42 0x338401d857d006e))) (q (q (w 0x138c55189bc809b 0x339427e85430a8e 0x21ac4468a491942 0xd0400a86170c36) (w 0x211c42582e908ea 0x324418f84c117fa 0x1ec4197833318d2 0x11b401d857d038e)) (q (w 0x13402d8ce1006e 0xde01d857d1046 0x2fa408a8b1f0341 0xcbc1998c69006e) (w 0x338401d857d038e 0x1361bd8720806f 0x33840eac1170d25 0x1ada153c03b0afa))))))) (q (q (q (q (q (q (w 0xa9c14c849717a2 0x71c02680370b1e 0x338419783351922 0x249201bc03b0afa) (w 0x185c402889903da 0x1514463874b002a 0xba40fc8be914ce 0x13043d88b0b05ea)) (q (w 0x208c425803719c2 0x211c648808704da 0x9a026c03b0afa 0x15f441184c103da) (w 0x2ec5cc41c78076 0x9b42008ca7162a 0x71c44f8692854f 0x338453382a7100a))) (q (q (w 0x211c64888231096 0x165a0e3c03b0afa 0x12c265821b046e 0x2c644ce8aa9062e) (w 0x1340e38be9022a 0x13601b8ce1010e 0x132c2cb83d5052d 0xc5c24a8497040a)) (q (w 0x338402681d50632 0x13601d857d006e 0x84410281a118d1 0xec2be8ce11616) (w 0x208c2608a3f006e 0x4ba0eac03b0afa 0x71c5f48115056a 0x754043803719c2)))) (q (q (q (w 0x6d45828ca0838f 0x185c44c82470d4a 0x2c2c17481f9118e 0x21c13681c70f62) (w 0x12a4390817103aa 0x1b04260804d125e 0x211c648803719c2 0xec2be88231096)) (q (w 0x59c45a8be8809b 0x324401b8ce102aa 0x71e01d857d1046 0x90c13688f31881) (w 0x212c423803719c2 0xec2be87b1035a 0x138c1c488e883ab 0x2af4665857b0792))) (q (q (w 0x13f45f085430aca 0x6c60a8ca119ca 0x13044d782c9036a 0x21ac4888847105e) (w 0x25ec30d888d0c2e 0x212c17483450c3a 0x692102c03b0afa 0x814140821b927e)) (q (w 0x6a4411803719c2 0x324401d857d0f62 0x2e5410881a48077 0x338401b803b04c2) (w 0x1340e381d5010e 0xa3c10d403b9922 0xdc670804d0076 0xee6b3855c806f))))) (q (q (q (q (w 0x313c28a404d898e 0xc4426b8c64838f 0x72c0c88037038e 0xb0426e8bba83ab) (w 0x29940e581d50aba 0xdc0e382350622 0x71c188804b009a 0x13601b8a650322)) (q (w 0x644026811713e9 0x21ca026c03714ca 0x19a4345875902b2 0xc0408a8905022e) (w 0x31144fa80fb063e 0x2ec02682e1006e 0x1ada102cbc703ab 0x754188820501ba))) (q (q (w 0x2eea06ec037038e 0x154c5f3420586fe 0x116400a421b806e 0x1f5a11bc6170ca6) (w 0x8dc1a087d50826 0x10740a7815516ea 0x12c01d821b191e 0x37406c81930086)) (q (w 0xc4418f80bb05c2 0xae411a820505f6 0x13401b81d5038e 0x108c08b81908077) (w 0xee01b803b13e6 0x158c2b08d3d13c5 0x1f040bb82ae809b 0x3763dd87c30f96)))) (q (q (q (w 0x211c4118a99055d 0x3742c0882f0fe6 0x2ec2a081cd010e 0x34b466e80d9102a) (w 0xb5c67382d901a6 0x15720eac03b006e 0x754263804d809a 0x34b4673881505e6)) (q (w 0x2ec06c80d3002a 0xec01b8cdd05b2 0x554437884683ab 0x54c0a6858100b6) (w 0x7340438bef01ba 0x7a417f8ad5098e 0x33742a081b505a6 0x754170803b006e))) (q (q (w 0x326c55340dd81c6 0xc8c102c43f0ad6 0xd041a280eb05da 0x15043e487731532) (w 0xe040718cdd006e 0x8a415682048437 0x8161a0834501d6 0x5540b989ef0d8d)) (q (w 0x86c2c08753040a 0x1a8c2bc84d50af6 0x196c32986210b96 0x44c66e80370a82) (w 0x107404c41738702 0x44c3ae817308b2 0x75417084d7032e 0x37416f80d9002a)))))) (q (q (q (q (q (w 0x131c26f803b006e 0xb7c06c8015009a 0x754170803701ba 0x1cc5af8184809b) (w 0x2fbc0a9814d008a 0x7a417f8ad5032e 0x2660ea803705be 0x2ec06c88150099)) (q (w 0x13601d80e30132 0x5423a8d310f7d 0x2644b9894a8133 0x131a06ec0d3006e) (w 0x5ce571842d1a16 0xdc2af8bef0079 0x21c5b681fe807b 0x65c0e681130292))) (q (q (w 0x15e42b1855d098e 0x196c32985af0d46 0x3740da81d505c2 0x13469680d305be) (w 0x30920c2c0370076 0x161c2ae41ff89da 0x3bc078849703fe 0x34540a4875d008a)) (q (w 0x2fbc42f8153029a 0x642077c0d305be 0x34241b48ce30df2 0x61422b836101de) (w 0x5cc00a803d083a 0xb7c66f81af01ba 0x34b417d80d305f2 0x75401d8037009a)))) (q (q (q (w 0x40a01ec03b19ce 0x4408e87530f76 0x3ac183802f009b 0xd040a1809f01da) (w 0x196c31085db0b96 0x3040af8a0b08b2 0x4743a9810281bb 0x3ac183802f0022)) (q (w 0x4fc0a1809f01da 0x245435685db0b96 0x157c2b18ce70af2 0x30406e841d0696) (w 0xf4674815f006e 0xc1c02640118076 0x50c07680eb0052 0xb7c05d8197027e))) (q (q (w 0x1ab42ed85cb013e 0x339c0f48579122a 0x157c2b182bd05fe 0x4400a8ae3085a) (w 0x33a401b8cdd02be 0xb8401d8d2d007a 0xddc497882c809b 0x135c263819706f2)) (q (w 0x27e571842d10a6 0x11b440a80c1806e 0x42026c03b009a 0x34b4367881505e6) (w 0x4601d8cdd19ce 0x19cc04388c71a0d 0x1ab4310834504c2 0x157c23685630af2))))) (q (q (q (q (w 0x2b8c21680c1098e 0x33740af82f30022 0xf4674803719ce 0x46026803b1a5a) (w 0x1362b6842b0abd 0x33c206ec4a90381 0x3be126824b04da 0x1bc6718d1107e9)) (q (w 0x9940e0414980b6 0x5140a1841d01f6 0x17e432a85ad08b2 0x2640a480ef0bea) (w 0x6d427780bb0d9e 0x33a416b82d91862 0x4466e8ce7007a 0x131c62a80870076))) (q (q (w 0x299c0b38c4281df 0x160436b414999ba 0x30404c41858d8e 0x30601d8ce708da) (w 0x3ec1ba89ff07e5 0xe920eac4951432 0x13b4012809d01e2 0xd8449682df1396)) (q (w 0x116422b823f0176 0x10b42a986cf0b2e 0x135c1af81d5083a 0xc7c44e849b098e) (w 0x350445083f7122a 0x98435186530bb6 0x15e43568621068a 0xbe466f81490182)))) (q (q (q (w 0x1341708cdd05f6 0x440778ce7006e 0x3c601d803d19d2 0x90405d892d043d) (w 0x3ec1d983d7027e 0x165c2a98aab136e 0x98407883570a66 0xc7c31085db068a)) (q (w 0x15e448a849b0d5a 0x52426384d7113a 0xbec17c8cdf1a82 0xdc07782e119ba) (w 0xf4674801119ce 0x65a078c0c10076 0x12e41fb83df0766 0x8f41a0861f11ee))) (q (q (w 0x5242998597063e 0xbec17c8cdf1a82 0x4407782e119ba 0x158c060803d19d2) (w 0x338a0ffc03b01e2 0x13bc0cb82a711a6 0x52449682df010e 0x33a46738cdd1a82)) (q (w 0xec2638d07007a 0x21b433082da840b 0x116450a81a30ca6 0xd7c10280bb05a6) (w 0x35040a484d703fe 0x1074060803d19d2 0x158c2af842d0d9e 0xbe466f8d0701e2)))))))) (q (q (q (q (q (q (w 0x131c077801105f6 0x4601d8037009a 0x188449688c7010d 0x12d4209866b0176) (w 0x4424d848d0916 0x157c21686cf1a0e 0x52426380f10ac6 0x3bc1708cdd1a82)) (q (w 0xec01e8ce9006e 0x9c6a040118182 0x341a060c03b125a 0x341a077c6611812) (w 0x3ec24b83a712b6 0x1bc07785d10282 0x339c6a080990b0e 0xdc0088ae30aba))) (q (q (w 0x21c01d803d19d2 0x642060c0bb0182 0x22841fb82df10da 0x35042b188d105c2) (w 0x2ec0608ce30132 0x445718ce70aba 0x2272060c03b006e 0x264060849b024a)) (q (w 0x2b8c67380bb1a82 0x442ae85630076 0x8840a140c1806e 0x196c07d85db153e) (w 0x26401384591416 0x3c63678ce71a82 0x26422c865301dd 0x339c0788ce31a82)))) (q (q (q (w 0x26451140ef8d9e 0xfdc078c6cf1a82 0xf467480c101de 0xec571804d19ce) (w 0x158420e855d09ba 0x33a40a480370022 0x33a2008c03b007a 0x344c344403b8292)) (q (w 0x5240bc8ce9030a 0xf60aa8d4119ba 0x30638785810e41 0x64a077c3350c81) (w 0x45418e814f0086 0xf40aa80ef0382 0x4966898692807b 0x20b20a4c1110ef1))) (q (q (w 0x21d445341ff90ea 0x86e08a82c4840b 0x2e0210fc17f1b25 0x1344553422182be) (w 0x8de1898bac846b 0xad211ec0411b31 0x4446a1423f8222 0xa5e1a5841e8483)) (q (w 0xe1a153c1671b21 0x24bc6ae42af80c2 0xae6109825a856b 0x90215ec1171a31) (w 0x5bc157424180fe 0x1741358976855f 0x15e400b8bc88583 0xb16017844d153a))))) (q (q (q (q (w 0x180a169c06f010d 0xb24151843f0142 0x30c17589a101d6 0x196c30685cb08f6) (w 0x125a16cc6530d46 0x287c35b804b0b1e 0xc745e38115063a 0x28d436342db822a)) (q (w 0x1eec31642ed810e 0xf1c21e838b033e 0x6240eb83030542 0x12d426a85790af6) (w 0x198435182cb0592 0x116432d86530c1a 0x8a423a845301e2 0xbd6573859e81e3))) (q (q (w 0x1a4a17cc7530eaa 0xbe42c0877305ea 0xbe665d818485eb 0x52a13ac27504ce) (w 0x4340bd8b5f008a 0xc8419387550182 0x20bc2c087c285f7 0xd04078834485ff)) (q (w 0xba422c865b0c42 0x16043dd40f188ea 0x29ea1bdc7f30623 0x12e41c183c7087a) (w 0x23dc22b8579096a 0x186c30f8653111a 0xbd21bfc4750c2e 0xd041a2822904ea)))) (q (q (q (w 0xbfc01b854106fe 0xa40cb427586f6 0x342431784f50b4a 0xd841c184fb078e) (w 0x12d425c81b509c2 0x23dc16384570af6 0xa8c4888653111a 0x185c30d861f0ad2)) (q (w 0x66417d8341122a 0x3240688d2d04ea 0x107407880bb0186 0x11d4174837b05fe) (w 0x30419287548333 0x126c0ff84950212 0x157c2b18915113a 0xf401b84750332))) (q (q (w 0xb6c6778ce705d2 0x337416d8d410022 0x3c46a0419985b6 0x33a4067803d083a) (w 0x33740088cef0332 0x9d6229809881e3 0x640c482a11319 0x8a40eb80ab005e)) (q (w 0xb2c1648b7b08b6 0x194c1a28a77166e 0x1a8c31085db0c1a 0x9d448a85790d5a) (w 0xba4078855f0ac6 0xdec17f803d006e 0x66467480cf19ba 0x2ae673801119de)))))) (q (q (q (q (w 0x1b742088255032d 0x2cbc037805d1016 0x35c43c040f1907a 0x213c078808705b7) (w 0x1d24055803d0aba 0xdc21587e50332 0x164c021831a81e3 0x45c1db8497168e)) (q (w 0x1b746bb85be85eb 0x20f41fb8411109e 0xda459e884485f7 0x107403789b906c2) (w 0x1e021c3c0870f6e 0xe1c40582fb04aa 0x3c42a982db010e 0x1f9442580cf0856))) (q (q (w 0x4401b87490f6e 0x3c60558199007a 0x282c31080fb132d 0x9565bd80cf0cb6) (w 0x9543d988eb0f49 0x1e845c68c0c85b7 0x7fc0c842db85b6 0xdc2b084c709ee)) (q (w 0xbee2c383950742 0x15841c3c1ff032d 0xe9668281428743 0x157c2c383a1006d) (w 0x1cea078c03701e2 0x11d469c87d711d6 0x1b9c15a43a188a6 0x1d4215ac08700de)))) (q (q (q (w 0xad40558d710022 0x13742ec803d05d2 0x3c400880370abe 0x293407d8b9a856b) (w 0xece23a87e10802 0xecc0438a270fc1 0xf415a87a1019e 0x4405585d908ea)) (q (w 0x1a4439742b581e2 0xf5e6b8819687ab 0x66400882b507a9 0x176c5cc42b581e2) (w 0xecc2bc80870d5a 0x1e843eb80cf08ea 0xe3415082348767 0x185c2bb85790682))) (q (q (w 0x624131826d111a 0x25bc5c285d50ba2 0x33c0378b991236 0xf5e1eb808687bf) (w 0x22821efc4df07be 0xf7c49887a90dce 0x22821d9c4530766 0xecc39d847515fa)) (q (w 0x158c01e8011056a 0xf842af8561098e 0xdc0cc80ab01e2 0xad41ab8a18856b) (w 0x2b587c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14647012050793696149510),(6,1026919682631073931),(7,9664806928),(8,15704973490),(9,1188999232510689289),(10,1753174),(15,842269899086766219),(19,15436537953),(27,1982698),(29,128655343992865),(30,15704932385),(31,111611974123661),(38,16309199026),(39,3735528645998027023593271840337698645522653198),(42,8633859946850014077069),(43,118209782210715),(44,932341891634380939),(67,1425454),(74,133603213631566),(75,62870046285209169762017416),(76,1053959973032108121),(79,1094503366808756402),(83,465561775529117575319551556915063255744546),(84,282270278373146871828672757766),(85,128655344156759),(92,65289816399338940839149704),(94,1072111387911702669827462397966),(96,128655343976476),(110,14832353313),(119,12550815901),(120,128654806810711),(122,601708682713170795202264613038),(129,163425615864559321056148537350),(143,1589806406348177440),(146,1053930284406415466),(149,212523165492200682788326650029407069528578917757329434),(150,12215115830),(151,103366643630218),(152,108207346902780901425987648),(156,66497856869826268782346380),(158,1967611635298214628990811881299983),(164,102815008776220),(171,86871888756769),(173,7932924206644854997131),(174,1072082975572320985181528924174),(176,255044967790932804961032200217),(178,12987016787981636984849),(181,824246153520562329),(185,8966171580345093513366),(186,10201727009),(194,128655343878160),(195,19647258394225192691089440),(199,194621209395299),(200,1368202),(201,1400970),(202,102266796671155),(203,1859722),(204,128654807130199),(207,14905419600110310195234),(208,1384586),(209,1417354),(210,1482890),(217,788217906391629969),(224,10604478497),(225,10847144907794660253702),(226,1058459723698135179),(227,133603280773303),(231,100067236446375),(232,8486470661088459538544),(233,126456052383911),(234,47524647505152793765684169514007396383),(237,1090000867430719627),(239,239478555724302879372056982676053456799775627191435274),(246,127008761372879),(249,133604555841719),(253,11142099159290017587238),(255,128657626120331),(257,10994736881380184383498),(258,120960373588107),(259,73448995856160252103032896),(260,129207784300717),(262,8670987641971212140682),(263,1040455772025569327),(268,12550627448),(269,8929282595248149880971),(270,8633913992245169733770),(271,842269348257276049),(272,2398324453952106733582),(277,1058448728716075162),(278,1094503914618151051),(282,277330306866150144393750085666),(283,6899906540717217112215),(286,7896138809287613046923),(287,8929070911221988057227),(288,8412557569709665673355),(298,31074314888285602602824292065740062751),(306,14094147738),(308,1058448728514576522),(312,7870367244415686452791706793541649),(314,1053944575506980951),(321,1040455770481934478),(323,11437247068317056942099),(324,10847144907794660253719),(326,11289920815357093109778),(331,2332724718724998253256490438705158),(332,133053122248883),(333,8929264587446643253417),(339,18777373921610477701906416211834716191),(340,11806461178465904492561),(341,990907379225968796),(343,53337301812014360908795231627752177681),(346,8634067133874758672463),(347,1094498968694898870),(348,1058448728581857422),(350,1089988770118361227),(351,26599578080260235488075790),(352,19647258389713345988214801),(354,34348745257497599698115149610225852366472685510671),(359,6936818046562217615533),(361,95662813470735),(364,849263441162063704976221536281),(365,2297231316902658609780787684500696924198010911),(374,56220917365828906513711120),(378,9039931530644725055627),(379,1053945128820097162),(380,70729023352407690131652624),(381,9039958557741591109810),(382,12416630957),(383,15704997989),(392,12483125315),(405,247606446115881701997610811420),(411,103915124400186),(412,98967590600816),(426,14794739153262386675778),(428,71946493708433412669367604883407241247),(434,15053002578592818323462),(437,1058460275534192779),(438,12323339334091253866510),(439,12027736546106405347334),(440,12027736550504451858438),(445,15704997955),(446,133606300901530),(447,436942666012363546083359398864183630397472),(451,128658095964370),(457,133605092892873),(459,279803768724178316658479456278),(461,129207180583113),(462,963869287847886937),(463,15054083459546891345990),(464,3793251350293882352367891084861472),(466,279803768244540444497489870862),(469,1486246156249423882),(471,129206509478058),(478,13577348635934461657136),(479,14564376781),(482,13245271208861257801798),(485,12215058489),(488,8523422700980246069390),(489,12322780866295170981919),(490,819742001720664094),(491,124807120568366),(492,1026935627563204762),(493,1094493471136932041),(494,15906521293),(501,1544765462204956694),(503,1035945575864393792),(509,11437274089914821189654),(511,123314603015258981840576578),(518,2028478670243140771177216585777168),(520,1026937277300465809),(521,61056435924611024069853206),(522,117112015798416),(523,14027440272),(524,12987016787981905813536),(525,14295900304),(528,1271282688770091462077457424766480533688680471),(529,1094477526070411414),(530,1522279351851835410),(538,968389930576674995),(540,113652751966364216383176756),(541,1094503917571096746),(544,1094503917571219669),(548,129207180632271),(550,11437373169657520111647),(551,133605830910133),(552,100949475365906288218857546),(579,103916332564659),(583,995407130697097386),(592,30226576963107594317611036),(594,102266796138550),(598,125359158263965),(599,824246703410585742),(606,32947139713123221101887532),(607,1058442681200525451),(608,16242262243),(609,1058442130840871051),(611,15705358563),(612,16242229475),(615,129207784562826),(618,206716307021912),(626,129207784300683),(627,837753100084912186),(629,3367548648892260790728930442054176270729756678),(641,931039717331005828323848421448),(642,297137347494716231541116469282),(644,15638003880),(646,129208052834443),(649,87421711687819),(651,40213609284890992586139119821389160479),(653,130305953980587),(662,133055269781593),(666,113810124955694),(676,93696068076206599713513494),(677,12550627440),(685,130872049396638320183951382),(693,1675403390463148084),(696,134706416484532),(697,111225640025567413313937456),(698,2203913),(705,224308023345210),(706,1035914782559707169),(712,1103512213384478890),(716,14351864145614343323654),(717,1035945575932575886),(718,14499438098204019736582),(719,14315123789751604543522),(720,2312442300355490579888528234397714),(721,113262180851790),(722,15089733908562725388294),(723,15089887040847405711394),(724,1508763056686546982),(725,1661864000654606384),(726,3514655),(727,3547439),(728,134706483552362),(730,129203287859339),(731,1058449279075737739),(732,240186664156269352916145717279),(733,3350797),(736,3514641),(737,3547409),(738,3350805),(739,1089933789570408527),(740,3514649),(741,3547417),(742,299616552525263421529146122272),(743,3416349),(744,3383583),(748,12214599737),(749,3547423),(750,14499591230488700059682),(751,932341341543014539),(752,269902968788123804504984715298),(753,14499591248083033849922),(754,217710953578554),(755,120960171892875),(756,10884029392041627942946),(758,129758144340138),(759,3186987),(760,411078048925814595148352666896638757109794),(761,111526358554691710335696904),(763,3481903),(765,5313130711024602046502),(766,3186995),(767,963869287847886934),(768,96768433020974),(770,1589801458478759958),(771,279794095989347741577211330592),(774,3547447),(775,86870680412193),(776,3383611),(777,13872496542763753201720),(778,1130563),(784,3547457),(785,13097638680886774136866),(786,1396207697397170198),(787,3187015),(788,103366643802269),(789,3252579),(790,14942313105852063088706),(791,15052993570294320398402),(792,117570471175457090184601610),(794,3318087),(796,3187019),(798,1089973926376063130),(802,24181431311140196295327758),(803,3514703),(806,8966113030801762697370),(807,3187027),(809,3383639),(810,3449175),(812,3514711),(814,29319845686869884500394006),(815,842260002139545633),(819,34156139369260889183739936),(820,10604331038),(822,15436169318),(823,16241475698),(824,1130608),(825,1040432681274704047),(826,1035945575932190859),(827,3023207),(828,1040450275608510671),(829,31435871654542306642878486),(833,12349530250),(834,1058448728514674830),(835,129205234262155),(836,15704998026),(837,10470113308),(841,15704604778),(844,3383667),(845,1801504180029521972),(848,4316799350066922192914),(850,11142297321521979711530),(851,83572547919905),(852,1693488165703065656),(855,842260551895359521),(856,837753099548024890),(857,1026919683100868776),(858,11806208973589243494429),(860,968376734893449369),(861,702637414682206241),(865,1058448728715944075),(881,16241868864),(882,716158662616424472),(889,85771571437601),(891,15369224225),(900,1445717610041311280),(917,34156139261156903793066016),(918,83572145463383),(933,279798327561762288056119066655),(934,100953866267494516076961806),(936,12214943798),(938,12483379258),(940,1130560),(942,1094500067199631499),(944,13825556558),(945,153824247165813226898073070772647151149090),(946,14315123807345938333762),(948,1130592),(950,130568453148416927244681254),(951,1876106),(952,133605831123122),(954,23879015370781403396653070),(958,151046518514938761147261861910),(960,1130616),(962,1062978718233125003),(965,1396207697464320050),(966,299615645461932311582263738393),(968,34155991763778153507848224),(969,117269494144196338226946082),(970,1089985472926007438),(971,2454441463197140911797272880627740),(972,113811198828682),(974,1089988771125354635),(979,9039999101135031689382),(991,117660227149882),(994,1089973376486047912),(1021,1089973926376087722),(1031,963870386419859479),(1032,14508844018487257410486286),(1065,133605160050886),(1066,3529530503612676326612567725359118),(1067,8966176092743230144678),(1068,95665095319569),(1069,95667176218673),(1070,12322934001327489499206),(1071,12282224778),(1072,120960037904523),(1073,125359158403281),(1074,113813011112078),(1075,111227595520068409375907920),(1076,11142342353119804121105),(1077,3383655),(1078,120960239394955),(1079,34154552733070276633559054),(1080,2629919),(1081,19647258430245742634549270),(1083,31435871654537908059422734),(1084,126451421356128),(1085,126454038577241),(1086,69518842983037269615321177),(1087,127008023109770),(1088,13577312604388730609711),(1089,1058471271925932171),(1090,34156139369260888915304480),(1091,2941215),(1092,19647110820264355939172366),(1093,133606435119243),(1094,3449209),(1095,129206173704365),(1097,36574286196933771651383344),(1098,1094503917638443206),(1099,1026940026482163865),(1100,3383599),(1101,3088671),(1102,36574286124867380446691360),(1104,36574286124865180886564896),(1105,12986944725439260139551),(1106,129207381934219),(1108,29319845682389374684241934),(1109,99517681959056),(1110,299615645646426784365235789894),(1111,36573843430029008950460454),(1112,34155991687204313848086545),(1113,711647912471961630),(1114,103366643679391),(1115,33853022344527157685223464),(1116,3481959),(1117,71635164107590728847581198),(1118,36573843362457421347078166),(1119,120959836217483),(1120,129207381934287),(1121,8966158069548157657238),(1122,133605428486346),(1123,11806425149669892284448),(1124,14206428078128464511811598),(1125,1094503917570941109),(1126,115462278439071),(1127,85769423659067),(1130,133053457588338),(1131,10604380193),(1132,1020099166546597742856454406176),(1133,1466506),(1134,968374535870169230),(1135,11437526296992653131814),(1136,13577348635934796931113),(1137,851283146058317978),(1138,13872496536165005320217),(1139,14508844018487257410519054),(1141,463043376061025054576750100511),(1142,19647258394216945615552526),(1143,102816485294234),(1144,8929061902373466005673),(1146,819754099772031030),(1147,3514721),(1148,279803768724178326555694850080),(1149,29319845686888028321480733),(1150,3481935),(1151,51684530623402246461054990),(1152,3449143),(1153,1292586425543950368),(1155,837756952402681914),(1156,4766930814040091064588401508540555),(1157,1040449725382910154),(1158,13893214362),(1159,7896026206101379940494),(1160,3383607),(1161,11806461178467179749408),(1162,36574286084320138514333728),(1163,960671696029296936800586317853),(1164,26599578080273431238426646),(1165,195611453197918226425913270294),(1166,2810143),(1167,26599578080272879938953242),(1168,3088727),(1169,2547999),(1171,1292563332980850710),(1172,26599578134329822517215302),(1173,819740898450939932),(1174,1040432131183337622),(1175,15302631624),(1176,117659958714422),(1177,2892119),(1178,106692167985821077882535953),(1179,932333094467485835),(1180,103366643761291),(1182,16309330098),(1183,103366643826827),(1184,1589797059895279630),(1185,29319845722916825407553568),(1186,102815008735374),(1187,68915671624569631903293579),(1188,87420771614784),(1190,788217356300238987),(1191,842269348257251467),(1192,1062978718233223343),(1193,932341340804694166),(1194,1094504467595583658),(1195,19647258394225192422604814),(1196,3383631),(1197,279803768576604378913216659487),(1198,34155733468823776454246414),(1199,2941271),(1200,2744607),(1201,10588822942266880737311),(1202,1040432130981970062),(1203,127008760971402),(1204,8929061886975671803965),(1205,1892490),(1206,13208413754460270542886),(1207,19647110820264355939139598),(1208,73450766964290252902662348),(1209,1094492917622554763),(1210,14508844000472858901004305),(1212,14508844000472858901004302),(1213,3481969),(1214,299615645461891771489036132384),(1215,12550750365),(1216,1053957775351300234),(1218,103366643761203),(1220,16624574905800796888285198),(1221,102815008776304),(1223,188030850195478),(1225,128649974456375),(1226,19647258394225192691040270),(1228,83567246254135),(1229,102815075917981),(1230,120960373448863),(1231,7516463135),(1232,13872496542762075086873),(1233,13208332681418425950255),(1234,129205167022126),(1235,129207784136843),(1236,129206509420686),(1237,129207784038539),(1238,11843354666614263267366),(1239,36572404367797585294180384),(1240,747675611052908593),(1241,927784408285929501),(1242,1508768004556062768),(1243,125358420082888),(1244,26297162157928485549760526),(1245,279794095952431733781381193750),(1246,19647258430258388293386262),(1247,34155069282443883503075345),(1248,96218677321870),(1249,102816283967647),(1250,1058449279075868826),(1251,129206710821018),(1252,1693481561116835896),(1253,95667175825457),(1254,79169199677487),(1255,3023191),(1256,1058448727910498350),(1257,1035946125889749142),(1258,972895730905194646),(1259,133605092835482),(1260,3449191),(1261,1040449725315760270),(1262,8412710711340798935190),(1263,8412710711340798976150),(1266,127000640020519),(1267,3288653839),(1268,8966153550553756844182),(1269,1035928531555958934),(1270,8486344547104015368331),(1271,720663361889640587),(1272,1042418959786412277015595376678),(1274,1094477526070542490),(1275,12987016787981636993041),(1276,1099011914909311159),(1277,133605160050838),(1278,15772262554),(1280,129206576603334),(1281,118211594494102),(1282,19647110851799450076315670),(1283,13577312603837364265008),(1284,8670987616130876784779),(1285,26599578134303431016529942),(1286,121508585685146),(1287,12987052816778589241376),(1288,14094540954),(1290,127007620407462),(1291,1099011915513651410),(1292,1053963273178300620),(1293,16926990841650492131688462),(1294,12618036865563303231567),(1295,103366643826847),(1296,34155733486843123370377230),(1298,29319698144468883111936022),(1299,279803768576604364068803043350),(1300,29319698112917294823981070),(1301,10551803340134145040406),(1302,1040450275608486038),(1303,114363102093451),(1304,15772434637),(1305,129207784562893),(1307,932356186829086859),(1308,87971601817742),(1309,15772459210),(1310,1035927981598785678),(1312,29319698112943136233275424),(1313,12654903332112488210463),(1314,26296202859679909463449626),(1315,16926990841650492131721238),(1316,1044962122311000233),(1317,26599578134303431016497166),(1318,29319698112917294823981078),(1319,13577312604388730871887),(1321,8966176068551893532811),(1322,711654512695713825),(1323,12987052816778052313120),(1325,102816619552880),(1326,133605495554226),(1327,36574286156395326617550880),(1329,1067478470241165512),(1330,1094477526137757862),(1332,11806208971389213605905),(1333,34156139369260888311283782),(1334,36574175471422335722389542),(1335,111225344855148633803726895),(1336,8670996659617572446408),(1337,1661876646850478150),(1338,113259361976353),(1339,10551929453568162258970),(1340,108202661326189092844003375),(1342,13208413754460270772294),(1343,824256049930616982),(1344,1053921484755968033),(1345,128653464518689),(1346,1040457423172321486),(1348,932345188155777078),(1349,842268248410013742),(1350,500915750973232424705161973518060919259202),(1351,1040428282691272873),(1352,936862534161621046),(1353,1508759207657734176),(1354,29319845686895725909377038),(1355,3579082724901046706193),(1357,7674638245172531699743),(1358,11437373169657520209951),(1359,8523422699330979029146),(1360,36573843362462369485094944),(1362,85772108242972),(1364,120959836577951),(1366,127243907144476693860114454),(1367,571996609764109550677863374870),(1368,29319845682389375690997777),(1369,1094498968359354550),(1370,3579060206902842753046),(1371,86446313615642172389064735),(1372,4949452671064026619587861047271456),(1373,14764630091),(1374,34155991687204313848217632),(1375,55497419007051623021921723318199173186),(1376,75870664663065),(1377,827042477460455760500823244872),(1378,12987052816778924843040),(1379,127558852821031),(1380,13825605713),(1381,2744641),(1382,648594217945653263),(1383,1094504467595583690),(1384,8633913992245169840270),(1385,133605831139541),(1386,133605830860978),(1387,8560329705972183711912),(1388,8296332496021207130562548075782162),(1389,103375628089503363965288518),(1390,129758144053387),(1391,1089973376687325334),(1392,100957481266335730660638790),(1393,133605831139506),(1396,1040456873080971463),(1397,1094492920508293259),(1399,827009236169709322316370542671),(1400,127008962429102),(1401,129207381745803),(1402,16926990787607296603275286),(1403,1058456975657222283),(1404,129205167014027),(1405,15772115083),(1406,927828391167139870),(1408,102258474164279),(1409,129207381516427),(1410,127008761258150),(1411,1089992070465749194),(1412,11806425149670160793647),(1414,26296534923593984359268377),(1415,65288746528717261354746001),(1416,11843318655411645177888),(1417,71946493676246668789299004826024402958),(1420,103366643761311),(1421,133053390503966),(1422,1062970472500002995),(1423,8929066404873044705419),(1424,1089992070465708237),(1425,1589895470011703334),(1426,1040432681274695830),(1427,134705946730703),(1428,1589832798117167152),(1429,1026931779137937562),(1430,846849518089030855946956030024),(1431,463043376060961994285355622414),(1432,8486322008206566809616),(1433,7600878300365559554063),(1434,123616834470152191827386402),(1435,10551929453568162258958),(1436,134156727894231),(1437,11745214602),(1438,1040455772025569454),(1439,11806208973588706598929),(1440,10671579232),(1441,1040450824424702118),(1443,1026934528051200142),(1445,8523413693780991590574),(1446,129207784562858),(1447,86441110935733452277014553),(1448,2089335797133173826439968242941962),(1449,6457135138404014801035),(1450,11031603344631304355874),(1451,96720965439677298989531168),(1452,1044962121573064870),(1454,57128054056024804384047118),(1455,13557293213),(1456,1035927977369919527),(1457,463043377573595008880301309966),(1459,133055739773139),(1460,1035927976296177703),(1461,1094500067468443802),(1462,87421510402063),(1463,126458401571015),(1464,74051170959814380025741344),(1465,10201276503),(1466,14362542169),(1467,12322888959833724805134),(1468,13577312602188029493265),(1469,12617969311018801094687),(1470,130307833036971),(1471,837756402579406875),(1473,73450914556265487358607560),(1474,26296202859679909463449614),(1475,12322934001327489499150),(1476,113254932553775),(1477,279805884750272098667825020966),(1478,927828388952268815),(1479,1089970077414260850),(1480,96768768688283),(1481,10604445729),(1483,810742502202261534),(1484,10551893420373096783894),(1486,98967590600768),(1487,99517547667599),(1488,96217938911296),(1489,102815008776256),(1490,1040455773099507878),(1491,1094503917571063974),(1492,129207851409579),(1493,1094503917638443174),(1495,101716571013289),(1496,96768432914478),(1498,129207784399021),(1499,842269349196808334),(1500,96722994613019821327376416),(1502,87421577068602),(1503,702645111263797276),(1504,968390482211307670),(1505,96217938911248),(1506,85769423691809),(1507,12550791339),(1509,968374535870095503),(1510,846779544618786955),(1511,86869472190497),(1513,7600878270131204579382),(1514,1094492917286953099),(1515,15369650290),(1516,1058470170803527855),(1517,11806425149670160719904),(1518,129207381500043),(1519,129758144512139),(1520,13577348635934797389872),(1521,111225640025577860217970735),(1522,16241868896),(1525,1094503917571219657),(1526,5829855740962542395422),(1528,255041945181199821217651351566),(1529,133605830877365),(1530,7896134288640320413774),(1531,96768768655499),(1532,53332287348800),(1533,1058472916629209118),(1535,968376736504078478),(1536,103366643802266),(1537,10335526995),(1538,927841585306673206),(1539,23879015370789649801011222),(1540,12987016787981637378080),(1541,1058471270650429582),(1543,108202698242195238399959087),(1544,702614872478982169),(1545,96768768565387),(1546,127008760987814),(1547,927794302950825999),(1548,824246703410593945),(1549,8707921672960638042284),(1551,927820695659610193),(1552,1089997561312190569),(1553,1053968764226060393),(1555,98967590600824),(1556,8671005660219421343883),(1557,1053967120931905690),(1558,111225640025575111036100625),(1559,927828395059970191),(1562,8412557571359201657000),(1563,1026919682631073959),(1564,1058449279075877039),(1565,123615100178952994481725446),(1566,13557522589),(1567,129206710657163),(1570,1094478076094898346),(1571,819741997962543137),(1572,510079051633395754579089604622),(1573,8523220017004298854539),(1574,23878683284360327426474001),(1576,711647909250457630),(1577,127008761110703),(1578,1040432681274720431),(1580,8523413693231168676009),(1581,8486430102296889712670),(1582,4464580488031405129753),(1583,8523364137141049614495),(1584,8375664084311025746090),(1585,819734301381173264),(1587,133605092581515),(1589,927840490828922958),(1590,8486430115490425069607),(1592,8929151952371149299727),(1593,15704998003),(1594,8486213898727913283599),(1595,12483190896),(1596,57127316186261854995341326),(1597,1035926881885814886),(1598,1035927977906790439),(1599,1094500068206264470),(1601,15772303499),(1602,23878056036510077672480790),(1603,15771754635),(1604,16241868912),(1605,1292580927314640918),(1606,9664077871),(1609,4665484102188652763256395961466894),(1610,10551893412126692392977),(1611,255044967790932805512935850016),(1612,927820692370874383),(1614,102815746203675),(1615,129205167055005),(1617,91281500151093737711550502),(1618,123314123386407213708361757),(1620,1585388571379499040),(1622,299610809352780439751368302624),(1623,12987449133545864831007),(1624,113262248288334),(1625,12483379315),(1626,16241868938),(1627,8117382631936224346265),(1628,100953275899579284265820174),(1630,282270278483854357868694290438),(1632,1040455773099507751),(1633,106392187177829944342790176),(1634,106691651544554202632413198),(1635,702640713217089569),(1636,11142342363015744405542),(1637,113643491624268673533354039),(1638,927841584031473721),(1639,6715425585332478287929),(1640,810742502202245148),(1642,65288783422209257534333078),(1643,12483190848),(1644,96722588789153246367678496),(1645,1026919682966642856),(1646,15704997952),(1647,1053944579467083944),(1649,128656686399566),(1651,15704998008),(1652,128655343992862),(1653,7600896314764337471503),(1654,12322785372643577421855),(1655,128655344189494),(1657,10551974491763392094230),(1658,83570400698401),(1659,1072087206259336866963938205728),(1660,711652310518341665),(1661,1035889492785487943),(1662,927825092632322126),(1663,673473537104535523494402834440),(1664,1035894442332856384),(1665,12987435652984156684320),(1667,15704998000),(1668,128658297012326),(1670,10551803340134145040398),(1671,129207784521866),(1672,113813078081719),(1673,87971601719435),(1675,411078048925822023393198867443441444667426),(1677,1062978719843836079),(1679,16241279009),(1680,8929043853335708835897),(1681,97318390079534),(1682,102264246001680),(1683,8929282598548227899470),(1684,102264782872600),(1685,1058448728514699406),(1686,128655343943704),(1687,87421711687776),(1689,1026919682966651047),(1690,1040455771018879144),(1691,1950076232918024206),(1692,14362214489),(1693,12483231859),(1695,113811467395215),(1696,15704997984),(1698,26297162157915291007500302),(1699,1094492918763610251),(1700,1058442681200550027),(1701,299615645461891771488432029721),(1702,69518843059602860185870368),(1703,1360182748199043086),(1704,12322933991431280402446),(1705,8412526041763293757582),(1706,788217355561607201),(1707,99517681991824),(1708,819738700904136727),(1709,837753100084658209),(1711,34155991687204313848209440),(1712,113261912113209),(1713,13577312604387119996945),(1714,1010262438977979510750339252296),(1716,127558852329543),(1717,102815746965565),(1718,710614156725252678529719926816),(1719,91278068836016347458822161),(1720,102816284008587),(1721,12550627392),(1722,7464674484083645453358037196857361),(1724,100953829121806994521063503),(1725,12987016787981905428497),(1726,2312442301262406305528384630046738),(1727,96722736381154319414001696),(1728,8296213649545309759541139105619982),(1729,599232802117798418224710410263),(1730,160950038534037874867708354574),(1731,23878683279857277890461727),(1732,34155069282443334821085215),(1733,279794096099992167325771186190),(1734,93469629595694),(1735,129206509445262),(1738,297137347494756763937762803746),(1739,12617969311017995788313),(1741,1884256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad21d9c2630469 0xad601b855f0b0e 0xad42468a0d0155 0x101e23a87d687bf) (w 0x1d4220fc2c5166d 0xb6c21fc0871ae2 0x2ac0cc803d0022 0x24c415a841d07c2)) (q (w 0x1da216dc4530022 0x11d41d080871ae2 0x3c40558199007a 0xb1412a87d08743) (w 0x176c30686a3166e 0x2dec505865b0ca6 0x150416d80cf0742 0x2ac180803d006e))) (q (q (w 0xb1615a841d01e2 0xf5a16dcc090e75 0x22842b1855d1572 0x1ccc3a2873b0802) (w 0xe8423a873a8743 0x2ac0cc803d058a 0xb161ef803701e2 0xf543d988eb087d)) (q (w 0xba401e80ab0332 0xe8600880f1058a 0x194c3308c090fc1 0x1e843eb847516f6) (w 0x107416283d50742 0x66401e8011056a 0x7fc3ac42b581e2 0x5943f042c5883a)))) (q (q (q (w 0xb145bd86530cc2 0x11d436480110f42 0x29720b2c0f10fae 0x19843298b7b083a) (w 0x11d40b2849b158a 0x3c401e80370fae 0xfca0b2c0110f42 0x2cdc22d805b06c2)) (q (w 0x19ac33085db0ca6 0x1f5c562841108ea 0x3c401e849b0946 0x443d080cf0fb6) (w 0x5960b282b50fa6 0xedc3ac42c5858a 0xf450580fb092e 0x59400887a1019e))) (q (q (w 0x101c16282b50fa6 0xedc3b4416581e2 0xb160788475092e 0x11721b7c4e106dd) (w 0x1da2056c36f015a 0x3c423a82c5022e 0x3c423a87fd0156 0x35b455b42c5856a)) (q (w 0x1ff412a8807083a 0xf400887a5199a 0x59415a80f10156 0x226c53b436f858a) (w 0x12542b180fb0af2 0xdc12a841d0abe 0x59407880ab007a 0xfdc0ea4255858a))))) (q (q (q (q (w 0xeb426388a106be 0x157c24985610ac6 0xdc026893d06de 0x4412a87b31ada) (w 0xf40b280f1058a 0x75617a8750809b 0xbd61fb886d0ea1 0xc9c59a84ff1ac9)) (q (w 0x22341a083450af6 0x198433186210ca6 0x137c17a88a30cd6 0x10740ea855d098e) (w 0x1eac3d9870d009a 0xf400882550e9e 0xb140b282b501e2 0x3bc01b893d06de))) (q (q (w 0x24fc3a8404d8156 0x2f6c21f41d5863e 0x19ac31087b303aa 0x3c417480ab007a) (w 0xbd425c41d58022 0x4402682e903aa 0xb140b280f1007a 0xba412a404d86de)) (q (w 0x1343d4816501e2 0xc9c48b404d8022 0x3fc154859904e2 0x50436280cd018e) (w 0x219402d8a890286 0x7563d5874f0f46 0x176c0ea848b14b9 0x24bc562866b0c42)))) (q (q (q (w 0x1eb43d287a90e1a 0x3c401e8011006e 0x12a424d8165056a 0x183420f41d5809a) (w 0x104c32d87eb0bb6 0x12342458b7b1416 0x15e42b1855f083a 0xc0401e80370a82)) (q (w 0xba4067804d0156 0x956078816503aa 0x116c01780191979 0x2cdc53b8a9d131e) (w 0x176c30686530682 0x95435686a30c42 0x114c01e80370a82 0xba406780ab0602))) (q (q (w 0x66078816503aa 0xc9c01780170151 0x2cdc53b844d153a 0x18842ed860d0682) (w 0x2194245864c802f 0x2cdc53b805b01f6 0x754055803d006e 0x6423a881f125e)) (q (w 0x2b212ac04d01e2 0x17f421c828d0006 0x169c2cf86350d3e 0x75c1508329033e) (w 0x113454e8341068a 0x17542e889010c2e 0x1ab412a82e9019e 0x1d9c38c80170cb6)))))) (q (q (q (q (q (w 0x11d423c881d0fd6 0xf401b85410032 0x12a415a80ab0602 0x5940ea82e9009a) (w 0x5c335401981e2 0x1f9c3fe8715158a 0x12a40ea82e90032 0x15040b2804d0936)) (q (w 0x2ac180803d006e 0xd0200cc2b501e2 0xc9c15184e1135a 0x107456d856b165a) (w 0x157c313864f0d3a 0x158c3b2862d0942 0x15e41e3843d0716 0x1ab456284b90af6))) (q (q (w 0xdc2a0865b0cd6 0x1ccc39782b5007a 0x641ea873d0e6a 0x3c423a80110332) (w 0x192c534840e809b 0x32942f18b350b4e 0x1d12056c49d078e 0x2b1425c80ad0812)) (q (w 0x11d439e87350e52 0x138435088de815b 0xe1422c8b2d0192 0x157c31b839f083a) (w 0x15e40f085630b4e 0x198c329888d0af6 0xdc19380ad0cc2 0x1ca439780ab0602)))) (q (q (q (w 0x183423a82b50e7a 0x18841a083450452 0x641ea8733009a 0xf4008819901e2) (w 0x6407787050e76 0x113200cc0ab0332 0x10b42af404d93ce 0x2b62bc80ab8ac6)) (q (w 0xdc00c80150d46 0x137c2638ae281e3 0x17ac16382450386 0x542a085dd0b42) (w 0x9720b2c0370032 0x594133808702e6 0x2ec06280cb00b6 0x1744488813f0282))) (q (q (w 0xc9c194826101e2 0x5401e8341068a 0x2b2078c0370032 0x54078861b111a) (w 0x65a056c0370032 0x2ec63f80f1822e 0x176c5718165827e 0x2b43e184d50d5a)) (q (w 0x6400a893d007a 0x2ac48a40ad806e 0x6400a803d064a 0x176c0b240ab806e) (w 0x157c2b185790d5a 0x2b43cf842d15c6 0x5449e803d0156 0x2b601b80110032))))) (q (q (q (q (w 0xdc00c809f0029 0x2b6056846d013f 0x1d4c63f80f115c5 0x1dcc57a85810176) (w 0xf405681890e9e 0x4400c8015127a 0x21840cb40ad806e 0x27c2428897125e)) (q (w 0xf2c1748cef15c6 0x4400c8015127a 0x45c33440f1806e 0x156c0e1417398fe) (w 0x16842ee80030bd6 0x183416582c903ae 0x5ca001c73d0e52 0x287c39780030176))) (q (q (w 0x65a001c4df0a82 0x2842d0417392e6 0xb2469681d701d6 0x5cc05d80d50596) (w 0x33bc17f8ce90ea6 0x172c30683450006 0xc7c19383290c42 0x2ac2bc89150d5a)) (q (w 0x157c263846d0ac6 0x15042168ae3013e 0x6400a893d007a 0x3c405680370022) (w 0x2ae13280c08007 0xc7c0cb8a1f0226 0x157c2368563122a 0xf42168ae3013e)))) (q (q (q (w 0x3c401b8019002a 0x3042548386815b 0x6400a8ae3085a 0x5943824199806e) (w 0x1ab42ed819901de 0x157c23685630af2 0xf42168ae3013e 0xdc00c8015127a)) (q (w 0xe00180ad01e2 0x16240018d73062d 0x6400a842d0abe 0xe0018cdd006e) (w 0xbec49781ff0f01 0x10b42af809f127a 0x2b601b8019002a 0x298c1f840038006))) (q (q (w 0x4741a040f190ca 0x18842e580eb0fae 0x227435687190dea 0x994056803d0af2) (w 0x126c63f80bb08da 0x284449e8897092a 0x158c04f800301f6 0x6400a842d0abe)) (q (w 0x284444b83cb006e 0xc07d842d013e 0x4400c8015127a 0x16a45bb4003806e) (w 0x1141ec401186d2 0x356c3e0403d8082 0x2b62c28820813f 0x47637582f30f9d))))))) (q (q (q (q (q (q (w 0x2a3a0b2c3350c51 0x29fa0ccca4903e2 0xa7c054419f83ce 0x7564cf87448387) (w 0x75e0aa81370381 0x1d220f0cbcf0fc9 0x2c043cf424587aa 0x1f84174884e84ab)) (q (w 0x1e343f042718f66 0x1f4c3ee87e50dda 0x2e1c60f428d8fae 0x305c39d42a187ca) (w 0x202c67e8d4a856b 0xb1640188070de2 0xbd63a2806f100d 0x26f217dc2eb0f19))) (q (q (w 0x34fc12f42ff85d2 0xd14293870886df 0x125c5b38498870b 0xe2e0898758870f) (w 0x2d1a1cfc42b006d 0xe2c0a743a1876e 0xf5667d8806875b 0xf5e3d780cf0e81)) (q (w 0x6c40d581af0f89 0x12a45ee8cb487b3 0x5b436843df806e 0x5b637987190fae) (w 0xfce3f084010fa5 0x1f2a203c3bb15d5 0x65c2b0440f8802 0x231421683bb11b6)))) (q (q (q (w 0xf0c1a48abe883f 0xb9c4de43e387c6 0xdfe1bf83408873 0x10fe4038bf11081) (w 0x115c5bd8bd307ad 0xf5e22b8c5b08b2 0x10044018be11015 0x24cc50e44cb8a7a)) (q (w 0x8545a944d59812 0x2f8433b8a7c89c3 0x1b84179874889c7 0x4ae1c4812a89db) (w 0xe2627e89b516ed 0x13c61b480cf0cf5 0x1456030826f17e1 0x1f843ee83bd0fc9))) (q (q (w 0x3dc15d80f2877b 0xaee4e2808681e7 0x1c52299c2810005 0x16ac29e45439366) (w 0x154e136853c8a8b 0xd0425b812b0969 0x173c30b86610686 0x4ae19285d30ba2)) (q (w 0x167a2adc1711051 0xb8c172879303f6 0xa1e064828683f7 0x157e01b82930005) (w 0x14fa2b4c38d0979 0xe3e1c6838f0be6 0x23dc6bd81210121 0x11922b5c40b0b82))))) (q (q (q (q (w 0x1bb2214c4290906 0x120e36f86f502e2 0x1cea0b4c1690e31 0xd7a2b6c7a9148a) (w 0x8fa224c4490736 0x3642118aa90b1e 0x8fe3ac88dd008a 0x5bc42c8cc5096d)) (q (w 0x1cc3ac456f8486 0x1f842b786c90b0b 0x2d7c1f9849b0e22 0xf8402d87d71552) (w 0x15be2858cdd074e 0x17443308ac50fc9 0x11445f4587966e 0x7042c345898eb2))) (q (q (w 0x15bc55845878e66 0x21c364816d1292 0x12a42c38ba100e6 0x1f542c4849b0fae) (w 0x337414a89d70f42 0x11402d87df0006 0xe2c4eb456f8082 0x13e4129808a8b0f)) (q (w 0xfbc21d84c50086 0x22e1f083610b0e 0x1f5422e80bb0299 0x42424c89d7083a) (w 0x198425b815502da 0xf9c32189590caa 0x100c24d805b0116 0x5b2045c7d70d92)))) (q (q (q (w 0x22c1d388a90952 0x1f5c24d805b0d92 0x2f543ac408b8b0a 0x114045849684a7) (w 0x22e1c587591292 0xef227cc2611535 0x12dc646866512f6 0xfdc1da84970936)) (q (w 0x1d621dec7d71402 0x161e13285858082 0x6f41fb84f90495 0x16bc47e808716ee) (w 0x196c32b8075004a 0x26e422e88d71726 0xe601c805b019e 0xe427cc0270f41))) (q (q (w 0x114c39987d307de 0x13e201cc7d709be 0x21c1de83611372 0xe403b808311ae) (w 0x1d640228b2b0fae 0x16c2c28587083a 0x137c04587330fb6 0x115c5fc87d68073)) (q (w 0x1ee468685d50caa 0xd844dc87a1012a 0x20c0ab8087077a 0x1ccc02d83e100ee) (w 0xe438884df0116 0xef60228499083a 0xeac47e83c116ed 0x40468687750bae)))))) (q (q (q (q (q (w 0x3342d2863f0382 0x1f440808d45018e 0x33638887330eae 0xfbc066850d0f71) (w 0x126420e83bd0fa6 0x142c02d8029008a 0xe426f84530116 0x1d6201cc5850eb2)) (q (w 0xe43ee84c51356 0x1f542c282528073 0x1dc64640398072 0x147445d85248117) (w 0x842ba8050819b 0x3a41e7802d024e 0x89467f8091071e 0xc1458c86c6805b))) (q (q (w 0x1b4c3658b130d7e 0x12e425b831f005a 0x18840c583450686 0x6fc34a88f70b86) (w 0x1a5c2d7824b0372 0x4240b5402d80b6 0x331c46b8b3101d3 0x92c01681790d4e)) (q (w 0xb602d86970b5e 0xde4093c3b9146d 0x2fac1af416b90fe 0x17458941b98882) (w 0x11d422b41bf84d6 0x2114507882084a7 0x10b401b43bd9026 0x1f0c3dd8b128783)))) (q (q (q (w 0x250c12483070316 0x19ac2ed81410b5e 0xc1416043cf896a 0xc346c542c1861a) (w 0x1cec3e08d850883 0x110469c44f9904a 0x219a220c3cf0f7e 0x1d044598745005a)) (q (w 0x13e40fc84410e92 0xb6043805b1396 0x2b143e78d850e91 0x110612485f911ee) (w 0x1b743e782c10e91 0xf3c18287308583 0x110416084751286 0x6ac0d78cde8583))) (q (q (w 0x16164e08086879f 0x28ea2c3c26d0f21 0x163c5794589876a 0x64c0cb85248b53) (w 0xdc1da85a90b57 0xed42d545a983e6 0x1a1c0f980370b7f 0x7ce0f980370b52)) (q (w 0x1d542c08b4d0d25 0x172e0c985a9832e 0x28b41c345d383e6 0xedc6c7839b0082) (w 0x17ce32984568bd7 0x21c2a9852d14e5 0x149c644801506c2 0xfdc1e889a912ca))))) (q (q (q (q (w 0x21b4023804103b6 0x26dc497841d092e 0x1b8c44184c90bd6 0xedc0f9803707b2) (w 0x10ec61445eb8ba6 0x28a402e81848bfb 0x350404c83f70822 0x33a4060815910da)) (q (w 0x21c2fe8cdd19ce 0x3ec08680470082 0x124c24b823d0856 0xedc0f985e7118a) (w 0x272c1608014830b 0x1dc04088c3010e 0xdd44328a3700b6 0x3046a08171004e))) (q (q (w 0xc66e892f0952 0x61424d83b703e6 0x1102160c5d30bd6 0x22c52a84f9005a) (w 0x1dc02d849b0952 0x5404180870102 0x10401c8c7f005b 0x277a045c883098a)) (q (w 0x302c1f88c29091a 0xb0444184c50116 0x174c1db81f3030a 0x147466f408b8bd6) (w 0x135c0d581af09b6 0x7cc1db808b0362 0xee43c2408b8ba6 0xee64e7845c8583)))) (q (q (q (w 0xe6c01c83db0059 0x220c262892f1b1e 0x7cc0c283b51476 0xb62e983b51476) (w 0x11061da8c8713b5 0x322420e83b90aa5 0x149c0438361136e 0x8f44d48d8f07ee)) (q (w 0xe1c0208a2f03b6 0x1b8c2648441002a 0x28ec2e98883005a 0x22c05d81f3076a) (w 0xdd450a83ec805b 0x6144978d41004e 0xb4468882d503e6 0xb401b80030116))) (q (q (w 0xc14883cf0d12 0xb60f9802d006e 0x120a045c08313d9 0x5540e081771832) (w 0x76e03f8086830b 0x2ec20f9c1b51361 0x22aa11ec26104da 0x23bc12042d18352)) (q (w 0x24e20a4c2110292 0x11469543b9865e 0x26ba1f6c2110a42 0x8f4220c25f036a) (w 0x125c14a80450e1a 0xc741408727006e 0x163c66883ed0422 0x45c18c83330b1a)))))))) (q (q (q (q (q (q (q (w 0x8440a481c10772 0x14c469943b98e3a 0x321c290825f04b6 0xee438e80c10776) (w 0x13e610a80c087db 0x13e21f6c3b907da 0x9c0e944f98772 0x1c9427083bb0876)) (q (w 0x6b427c857f0182 0xee438783ed0352 0xda427143b98e32 0x10ec29384bb0e3e) (w 0xeec38b85210a4a 0x3042bf87251116 0xc621f6c7270e1e 0x255421d858d0092))) (q (q (w 0x3324660871e89c3 0x226421685590d4a 0x163c30b851103fe 0x24ac18c833f0a8a) (w 0xdc14a81170e1a 0xfb457c87210006 0x9b438c840107c2 0x12ba271c3b9010e)) (q (w 0x5dc0b686df00e6 0x2efa27cc1550382 0x1c1425c89ef02fe 0x187c03786bd11ee) (w 0x6145ed8995189a 0x138c02381f904da 0x1c6420083b9010e 0x5fc55284b8830b)))) (q (q (q (w 0x1c1435e814f02aa 0x23dc124806f00c2 0xcfc30b861f1132 0x10c02381851256) (w 0x21c13684e303f2 0x61638c84010772 0x23dc53787970971 0x13fc30e861f12f6)) (q (w 0x9b447c8d5f068a 0x704689816c8773 0x1c4c38d83b902aa 0xee638c892b0e4e) (w 0x1af2271c4f90e31 0x18438284af02fe 0xd841f38ced00b6 0x2efc00a80d708d2))) (q (q (w 0x13e6393846d08ea 0x8bc19583050be1 0x25ec1a28a6f05de 0x140433586650c42) (w 0x256427c85871812 0x137c27188d91132 0xee41618719004e 0x61439387070e36)) (q (w 0x100438c43b984da 0x10422043b98772 0x24fc18c81c10502 0x1c9c38e82110292) (w 0x30410a83ec8293 0x1c3418f814907db 0x5260c283b90e16 0x1af400f8d490181))))) (q (q (q (q (w 0x1c2c0a4826104f2 0x312c60041498772 0x2fdc13083ed0422 0xc7c38c8027039a) (w 0x5241dc870b030a 0x7041c241498e22 0x44c1fb8521047a 0x321c5a383f1008e)) (q (w 0xb4388892b0e3a 0x6160a48715076e 0x125c5a3858f1799 0xedc0c280c1022e) (w 0x1c8c0a487150e3a 0xd8402d89b88293 0x13cc0fa8c14830b 0x5260a4868a847b))) (q (q (w 0x7de1d181f70a11 0x18341a2804d166d 0x237a026c6210bb6 0x2dea0f9c34503e6) (w 0x231a026c04d0cb6 0x45415b43859622 0x52a1d1cc7f02e6 0x2aca082c10500e6)) (q (w 0x238a1dccb3d08c2 0xfb660082410422 0x10b45088113032d 0x65424381388883) (w 0x4160be81048273 0x138e11584c311b5 0x94602d82510e99 0x1ea437a8c5d1051)))) (q (q (q (w 0x13e64e3803689e7 0x21a4473856b0bf1 0x35ea280c05d04de 0x16ca2a2c26f1282) (w 0x220c106458f8b3a 0x16ce0898936841b 0x1dc33745d38cde 0xde426089a90bcf)) (q (w 0x214423a881903da 0x2024436866e83db 0x302424d83f706f3 0x23dc25a85eb8972) (w 0x5dc3cd88c70c3e 0x213424087e305e6 0x17c641388510e02 0x1004153849b0a2d))) (q (q (w 0x209c41b87f70ef6 0x145e3cd87e304da 0x17f601b8af30cdd 0x16c6b68d8319e5) (w 0x13246c582e903da 0x1f34106810110a2 0x347c413879b1072 0xb43da80370fc6)) (q (w 0x302a0f6c5171012 0x202401b883911aa 0x20242f381ed0a2e 0x12a42fe41ed8a2e) (w 0x7b60f6872507be 0x145e1b4847508b5 0x2a520f6c1ed1099 0x126424a83a70936)))))) (q (q (q (q (q (w 0x198465484928bcf 0x50432285d1074e 0x1402249c5e701f6 0xf3425e84a1044e) (w 0x35ec2a9838f086e 0x174135840b13ee 0x6fc3358697109a 0x1e6c41b87f70ef6)) (q (w 0x1b6c3f18d1f104e 0x6fe01b850b03da 0x17c40bf8d130cdd 0x10ba0f6c1bf0e8e) (w 0x14060a685e701aa 0x1f3439282af167d 0x105428081150212 0x1fdc2e9880918e2))) (q (q (w 0x347c41380e3106e 0xfdc0df87470be2 0x1f8c0f686db04d6 0x7b420b44158f36) (w 0x25a42db866e882f 0x6fc3a387e3063e 0x16c0a383d08a03 0x126c4ca8497160e)) (q (w 0x148425b84c903f2 0x187c29388f70a3a 0x106c2808bdb0e56 0x105c01b83b5109a) (w 0xfdc68f88271072 0x1f8c0f686db04d6 0x1d1c20a817b0f36 0xde20a3c5f1037e)))) (q (q (q (w 0x10dc1c684a1055e 0x14fc4fb83cd0936 0x2134205872b1af6 0x187430f897b11ee) (w 0x7b436d826b0686 0x38c3cd88370fee 0x1f8c68f88270be2 0x8bc2b44147828e)) (q (w 0x27dc2a9853f086e 0x9ac33586971af6 0xf7c4b4417b8816 0xb463880bc86f3) (w 0x347c2f88bb901a6 0x1b6c13581bf0e8e 0x5ec310879b0fc6 0x209c3fb850b109a))) (q (q (w 0x7b436d81471a3e 0x51e01b879b0fc6 0x1f320bdc8d910a1 0x23544e241bf938a) (w 0x1f8c18f837903db 0xf242f043d1828e 0x105e1a187e2882b 0x365a20dc2eb0595)) (q (w 0x5043a3447b88f6 0x14060a3805b010a 0x154e2808d83027d 0x100440485010f29) (w 0x1c9409588fb07ee 0x1dec24d84a9104e 0x213418088370fee 0x1f43ca412b8fc6))))) (q (q (q (q (w 0x4a405080b28a03 0x329424082310b8a 0x23dc52b8c09097a 0x127430c861f0b9e) (w 0x23ec1a1872b061e 0x18441ef872512d2 0x213441b87f711b2 0x2144285829d0fc6)) (q (w 0x171c050c8270602 0x21340a385011012 0xdfc40c40b38602 0x209c20e842705d2) (w 0x104446087b507a2 0xfdc0508809005a 0x1fdc428812b0166 0xa743f18839106e))) (q (q (w 0x98413f8b8f006e 0x14841dd866e8143 0x284119823b006e 0x8140c98d788143) (w 0x2c9c2228c211012 0xba42b88abd06ba 0xcec3da85270b2e 0xf441ef88f10e56)) (q (w 0x25640d381a9028e 0x21443f1882711b2 0x2134413840b109a 0x9f436d81ef04c2) (w 0x9840958301028e 0x6fa050c0370142 0x3ec0a38037060e 0x9f45c740b3863e)))) (q (q (q (w 0x24b2094c14704f6 0x1204428412b8562 0x19cc01341bf8e02 0x2b0c00083aa840b) (w 0x2afc313863906e2 0x11f424f8a8d0eca 0x23dc25c84b714ae 0x187430f895912f6)) (q (w 0x1ed2000c4010c2e 0x1ad417082e9040a 0x19ba102cd1f028e 0x20240a38037038a) (w 0x1c9442882050002 0x20dc3fb87cd07be 0x1f8c01b850b1a3e 0xb414c41c588a6))) (q (q (w 0x19bc0e6850c840b 0x95c11582b30532 0x71461c82131722 0x7164268147006e) (w 0x19cc40484d51085 0xdfc17487b5005a 0x347c0a388370fee 0x1ad40e68d208563)) (q (w 0x16c310884304ba 0x2904510866b06d2 0x126c1d384011812 0x13e424a84991012) (w 0x349a158c2b1083a 0x347c5628c090936 0x304c337430f806e 0x347c158433b828e))))))) (q (q (q (q (q (q (w 0xde43e6833b028e 0xac642883df0e4a 0x187c20e88f7061d 0xac4170834106fe) (w 0xde468f88370fee 0x17ac56242b190a2 0xbbc1a0861f11ee 0x2144296884d0562)) (q (w 0x20643f18d1f06f2 0xaf433742b1838a 0xdc0e282b10572 0x100442641c5828e) (w 0x71419781288563 0xae611c8d568253 0x149c4ac836d12a1 0x1f8c02d872b02f6))) (q (q (w 0x51c15c8b8f1a56 0xc7c13080371a3e 0x71415881290472 0xacc1024129909a) (w 0x4a440488d50456 0x51c0f68147006e 0x347c20b4129806e 0x2bba0bdc1c504c2)) (q (w 0x11b429681bf01aa 0x187c4ac88f70972 0x3ec059817b0c2e 0x2ce15881291a3e) (w 0x12e423a80011099 0x20dc3fb861f11ee 0x1c9401b850b1a3e 0xac4094885107be)))) (q (q (q (w 0x5ec18280a0837f 0x1f340e28d1f0166 0x105a059c1bf0252 0x1d1c08080a1060a) (w 0x98468f81bf0166 0xf7c39287cd038a 0x185c20b40b38252 0x149426485530ba2)) (q (w 0x40405081f9060a 0x1f340e282611a3e 0xed409483df0e4a 0x202401687b5006e) (w 0x44c33740a18166 0x2843a380851816 0x20e401b80b31012 0x3182050c827028e))) (q (q (w 0x2e8c11f40b38472 0x315405983148253 0xb3a059c1cd04ae 0x7bc61a81478472) (w 0x84c0e682570fb6 0x32544b08d7882f7 0xcd43648157080a 0x1a0c4e280751212)) (q (w 0x5ec59280bb046e 0xdbc5d087d30e66 0x1f840e686850fb6 0x269c3ac417b8426) (w 0x84c0bd822b0166 0x95c447827e82f7 0x1d462a8baf039a 0x9420dfc965008a))))) (q (q (q (q (w 0x1d620e2cb7909f6 0x8543ac41bf837e 0x7d410341bf837e 0x7b60e6867304ae) (w 0x336c5ce823b12a9 0x2eac14881ed03e2 0x1b8c0df81cd0fb6 0xdc0bdc78702f6)) (q (w 0x7b65fb8758837f 0x3372103c787039a 0x7bc13f8239188a 0x1e1c0df817b049e) (w 0x299466e4207840e 0x1e1c0e682070477 0x8ea103c1bf02f6 0x6fc0bd827f03de))) (q (q (w 0x81c12e89650466 0xa103c787039a 0x9ec13e8b9d0522 0x81c0df817b0f0e) (w 0x5ee3c381cd03da 0x2bbc0aa80bd0c91 0x2820dfc0d9029a 0x37c08241ed974e)) (q (w 0x33e437286a6820b 0x282103c4830dea 0x81c376423395c6 0x209428a87fc840f) (w 0x1e3c41087a90da2 0x13f4279423b9592 0x20a45b48821104a 0x1bfc06187b2847f)))) (q (q (q (w 0x33c02e8854849f 0x1763d48b690da2 0x6dc22681dd0495 0x175c2fb85d51202) (w 0x1b64030843e83bb 0x282128c3e10f66 0x12ec2a782918ac2 0xe9c47f42b1883a)) (q (w 0x201a159c51d0a3e 0x177c3c0425184a2 0x8e402c81a28573 0xae44778319184e) (w 0x51c61340598432 0x7120a3c19f164a 0x50c2eb897b11fa 0x213c20281470176))) (q (q (w 0x58c130805b051e 0x1fc3a480750dba 0x206a0a3c24302f6 0x26fc0d1c0cf13ae) (w 0x11436e87e5109e 0x164405825f00ea 0x9043a48319063e 0x27d43db883d11de)) (q (w 0x68c4938c94838b 0xc74140880b02c6 0x20f447782410e92 0x96c02281b50f6e) (w 0x74c0f3801f0dba 0x1f9402c81c513ea 0x58e1998c26803f 0x7e18e801f11b5)))))) (q (q (q (q (q (w 0x13243c084e5006d 0x58c18c401f803e 0x2edc613416391de 0x68e10988ef1a56) (w 0x2220b1c21302c5 0x9f40e481a309c6 0x1640b1801f151e 0x51c58f40898426)) (q (w 0x7240f88bab0112 0xc740d18163151e 0x84c02c880b003e 0x164020878080b3) (w 0x14240fa80f880b3 0x221c274408983ee 0x51e115808681f3 0x62c0c681891311))) (q (q (w 0x636611884682c7 0x1d82098c1310fc1 0x255405041a3959a 0x7d65f68748838b) (w 0x28210cc42d0141 0x1574050422b8526 0xa3e26280a08473 0x282149c5410981)) (q (w 0x156405042b98aaa 0xa662a08298857b 0x282167c5b10141 0x1504217430f8856) (w 0xdb62ab80a08677 0x28214ac2950141 0x1504264437193ae 0xf4652980a086f3)))) (q (q (q (w 0x282202cad30141 0x1dc40504417912a 0x10b656780a08857 0x2c1a217c8530141) (w 0xf6c050443f8a82 0xade15b80a087b7 0x282222c54115bd 0x150458f448396d6)) (q (w 0x13165c180a08983 0x282264cb390141 0x27e405044e38eba 0x13e656a80a089e7) (w 0x282280cab30141 0xdf4050450998ce 0xe4e1c980a086fb 0x282286cc7f0141))) (q (q (w 0x232c050444f889e 0x153e5f980a08a2b 0x28221dc43b0141 0x230c05045538f4e) (w 0x155e50b80a08aab 0x2f922acc9730141 0x150458d455d8a82 0x15a66a380a08ac3)) (q (w 0x14b214dc5410535 0x15043ce452d8a82 0x16c646280a08ae3 0x2822e2c9710141) (w 0x150410d45c793e2 0x173e4fa80a08437 0x2822e9cbab0141 0x150459040f581ea))))) (q (q (q (q (w 0x25604a80a08bbf 0x282211c4230141 0x150431e41c7838e 0xde2a080368bc3) (w 0x2820b9c1730141 0x15043fd45e7927a 0xe1e2a083868bd7 0xf7a20fc41f0141)) (q (w 0x101c05043df8a82 0x17c64f480a0880f 0x2821ecc54107b1 0xe8c05044e189c2) (w 0x6e60dc80a08747 0x28201cc0390141 0xee4050456f8ade 0x8b611680a08773))) (q (q (w 0x2822fec9fb0141 0x110405044298852 0x8162a082048883 0x353a050c8570141) (w 0x318c364454190b6 0x184611386a48c07 0x178230cc8cf0f95 0x8644c046278326)) (q (w 0x1e6413480370c53 0x2f5c1f6462d822a 0x18b40ad84c10432 0x9ec00643ed822a) (w 0x85451e427b84fa 0x22cc29e462d80fe 0x51231ac7450e76 0x365429d4145924e)))) (q (q (q (w 0x10243b146378a7a 0x18f62008a408c73 0x21a320c1710f41 0xf2c47c864b9afe) (w 0xe6c3d987a50f42 0xdc310892f090a 0x11b424d84b50cd6 0x1ea432087ad0f52)) (q (w 0x14bc2f6464d8e1a 0xdc57987508a5f 0xda2f6c4a50c9a 0x1e942ef864d8892) (w 0x11b43d687b31812 0x12f22efc49b0bda 0x14fc29e832909fe 0xd8c65244ff8686))) (q (q (w 0xbbc02d85a712ba 0x21c6bf821304b6 0x984136827704e6 0x1ecc3d2840109fe) (w 0x1eac3db83bf0892 0x11b43d687a30e9e 0xd8e3d0849d002a 0x2a3c02d8b770f5d)) (q (w 0x9b4043821304b6 0xd8c01b425b84c2 0x15fc2be897b0f3e 0x177c33586650c42) (w 0x1c34320870d0bda 0x271408b88da86c7 0x11b44a1831f062a 0xcbc47a43158426))))))))) (q (q (q (q (q (q (q (q (w 0xc54130825b1872 0xa9c04382130bd6 0x1d3c3d587b30802 0x12d433089590f46) (w 0x540b88037094a 0xd8c3d0846d0bda 0x129c21f425b8e1a 0x1e9218ac35d0762)) (q (w 0xdc18a844904b6 0x1cba12dc7ad0bda 0x96e3d4825b025a 0xc560968c470f41) (w 0xd763f2855b0e4d 0x1ee438781710f81 0x29415185a086c7 0xb1a052c2c70596))) (q (q (w 0x2d0a144c2c90512 0x144c3ac42a3872a 0x5a60bb8168872b 0x81c0b48c110fad) (w 0x12fa21fc4a902d3 0x6940d481cf173e 0x1f740b8871e834b 0x15c42e741cf9042)) (q (w 0x15ba25fcba30252 0x10c02285e10876 0x11402184bf1746 0x13f43f2455b8eb2) (w 0x156c3ee81bd0bf6 0x11402184bf0f42 0x25243c3875900e6 0x45c3a844bf9742)))) (q (q (q (w 0x86415b84950ab7 0x156e2ad82b68b43 0x164c3a88509091d 0x156c15b84c906e2) (w 0x1243a8448f8b42 0x156e10c85b1092a 0x36a2d0c7ad125e 0xd5c4ee8485025a)) (q (w 0x1eb410c855b0b42 0xfdc32e872e8b43 0x3ec3a88a910226 0x19e426387a9138e) (w 0x126c2478219062a 0x16842fe80bb0ab6 0x198466187a88b4f 0x1cbc3868a2b0ba2))) (q (q (w 0x30fc08984070f3e 0x156c24d83150ea2 0x169c3d285fd0176 0x123a2d3c2190b42) (w 0x169c1b883bb032e 0x123c57484c68b4f 0x156c3d685a1085e 0x24c42f9448f8b4e)) (q (w 0xf0c21284190cc2 0x18fc32883ab06a6 0x21741f38ad90066 0x5418a87a30e9e) (w 0xd4e200850b091e 0x256433089311811 0xd4e247831506a6 0x1eca1d5c4331439))))) (q (q (q (q (w 0x123c00a80c706a6 0x121c2cb43538f52 0x10b42ab82390916 0x221452f85270ac6) (w 0x1ecc3db87a90802 0x13ec1478455062a 0x541b487af082e 0xd4e1a98361091e)) (q (w 0x8bc0f182a50655 0x29bc4638bdb0b0e 0x25ec33586210802 0x1e0c3d08c090cca) (w 0x19343d28c9f0f66 0x11b4252857f006e 0x1eb418a874f0f56 0x46e3d4825b0236))) (q (q (w 0xdc08783b11655 0xd5c12d87ad094a 0x35543b4411b8236 0x444260407f80fe) (w 0x78e35d87588223 0x3c3b481790eb1 0x96e0cb8ba4801f 0xd12195cbf50ff9)) (q (w 0x1a0a1abcb2505c2 0xa4c10984c318c2 0x96a1e1c1cd18a6 0x259a12dc6850a6a) (w 0x2e9212dc25b0526 0x96a042c283010a 0x64404383c30222 0x44604383c30222)))) (q (q (q (w 0x21a12dc1130ea9 0x89c101428387da 0x6f41b48a6c8787 0x31ec41e839d199e) (w 0x13cc2ff84c50f5a 0x136426e835b0992 0x6bc0d881ab173a 0x136c26b8d1b010e)) (q (w 0x1dba20bc5891002 0x1924676421b8436 0x133437b8b9706b2 0x6ac5ce87ef0ed6) (w 0xda410d81af0362 0x135c68d808718f6 0x17fc2c4880109b6 0x2a140d581b1035e))) (q (q (w 0x135c68d808704da 0x6c40d58b9d09b6 0x16244008401035e 0x86e41a8417103e) (w 0x16c0378bff0e7d 0x346c043826d0566 0x6ac5ce84db09ae 0x200420081af0362)) (q (w 0x1db2159c81f0b12 0x7e427e86a50b5e 0x6f428f883d199e 0xacc3d68af118f6) (w 0x21c13684170436 0x2e7426d84d71a36 0x20d40d781b10356 0xe9c5af871c8437)))))) (q (q (q (q (q (w 0x135449481710dee 0x13142008c7b06d2 0x10740ca802d1002 0x179c5eb85ff073a) (w 0x135c10d83d90992 0x2e7426c84dd06b6 0x207c0d781b10356 0x4544a9421b906a)) (q (w 0x6f439f8801010e 0xb1c54e8a1d0176 0x1a8c30686530592 0xe7427e857b0d5a) (w 0x17fc5ce883d199e 0x1eb40d581b1035e 0xc140883518f6 0x10740d581af0992))) (q (q (w 0x137401b84f317ae 0x6c410d83cf09ae 0x244456380a48567 0xdfc30b819d0336) (w 0x1c740b88913122a 0x1364266831f066e 0x160440f87ef0ed6 0x2f5c20e85ff1062)) (q (w 0x333c41e82b30f5a 0xe741e784f3173a 0x137401b84c90362 0x6ac0d784d70436) (w 0x12346008ad6814b 0x13cc15980a50b2e 0x86c01b83cf17ae 0x13740d584d70362)))) (q (q (q (w 0x358a052c4db09b2 0xc742d4419b8816 0x67604088db0326 0x1dc0d5c60f0ed1) (w 0x24842bd41af91ae 0x38210dc4590363 0x9bc4ba42b3805a 0x1ec436b883f037a)) (q (w 0x290c22c4337908e 0x50c628863486b3 0x19ac33285db12f6 0x12a40ab8855096e) (w 0x285424d8527036a 0xde404384970a42 0x49c0208043007a 0x26a402d83b51106))) (q (q (w 0x16ac0528a0107ee 0x109c1da8a010822 0xacc23080bb0432 0xf04159403d814a) (w 0x236c001403d807a 0x55e05283a0824f 0x2d1c1da83b7024d 0x67601e819d014a)) (q (w 0xd84230845d0029 0x172a159c41d0176 0xf40ce81150226 0x67632c82b2807b) (w 0x225a1adc0a506bd 0x2944ef435f814a 0xe76052892e86ff 0x218a006c0a50019))))) (q (q (q (q (w 0x29425643a1814a 0xf3e0528b468783 0x120a1ecc0a50d65 0x2944db4417814a) (w 0x10b60528a9e884b 0x138a219c0a51869 0x2942864455814a 0x121e05285c48907)) (q (w 0x902245c0a51aa5 0x29466d4241814a 0x10460528410891b 0x251a256c0a51105) (w 0x29453844c1814a 0x13160528c368987 0x302a078c0a501e1 0x2941d144cd814a))) (q (q (w 0x6e605281b88747 0x1122106c0a50419 0x29413d4449814a 0x9ee061841a814b) (w 0x2440a0812100a1 0x35ba028c5c10b5a 0x18bc2dd80510bf2 0x14f4269852b0a52)) (q (w 0x486137838f086e 0x6c051858f0025 0x50c0a080930312 0x176c2e1815d0496) (w 0x12dc09086970b5e 0x14f200dc26f13ee 0x25ec6ba41218a22 0x6c33586650b5e)))) (q (q (q (w 0x1704048401b84de 0x239c434802b0bf2 0x82015c26f0402 0x79407380510aea) (w 0x12dc29e853f0462 0x244049814313ee 0x17042d688f70d1a 0x8613785f91132)) (q (w 0x39c009857500a1 0x23dc0a189f7096e 0x1a5409040138b5a 0x1704009809280a3) (w 0x92c43481fd00a2 0xd44002834f0042 0x16c015826f0036 0x1fa4067898e800b))) (q (q (w 0x19e401e8a2c8027 0x8612987e88037 0x1972015cb0506b5 0x1eea028c37f0176) (w 0x59c3f540918afe 0xc7c45a87350127 0x9b4463833f02aa 0x82073c7f50fa2)) (q (w 0xd1c42e87e70aaa 0x1fe43fa834b0692 0x194c16480bb0fd6 0x86140891112b2) (w 0xba4010861701cd 0xc01b87f90fa2 0x183446f87f881cf 0x1fc40de84e90cfe))))))) (q (q (q (q (q (q (w 0x1f441a6834701ce 0x39e28580030502 0x4861a683471345 0x1f9a0aec98511bd) (w 0x13343f341e58036 0x2564124885d00b6 0x5541a286171132 0x2c6445a811503f2)) (q (w 0x7f61368349068e 0x6c485846d195d 0x4843f387f1076a 0x21ac47b83d30026) (w 0x185c30f89590ca6 0x7f439a8093068a 0x9b41a483470fd6 0x7f63fc82e90fea))) (q (q (w 0xd1c1e981e50025 0x1fc432989590692 0x64a0f2c86b0242 0x79439a89c30d86) (w 0x15442bc828108da 0x1a64174834b069a 0x2d8c10287e68403 0x53402d815507d2)) (q (w 0xd241a3811502a6 0x11b44e48b58840b 0xf4c00981e50fce 0x6d405d82050e6a) (w 0x8042a388df0592 0x21ac44681210fe2 0x186c48889590ca6 0xc7c197833f0c2e)))) (q (q (q (w 0xd1c3fc82e903fa 0x1f443fa826d0692 0x7963c480e70fe6 0x1a9418f81f902b9) (w 0x18842d7860d1612 0xd1c0de8a7d0cfe 0xba43fa826d069a 0x13ec156889283fb)) (q (w 0x6d40db85d30b3e 0x6de3fa875b0fda 0x2b5c0f381eb0135 0x23c27d86cb0ba6) (w 0x25ec29e853b07ee 0x574125860900b6 0xa3c3fa826d0586 0x1fc40e2852702aa))) (q (q (w 0x35f20aec78903fa 0x240434682c711c2 0x6dc0ae85f51132 0x71410185270bde) (w 0x1d6c3f681f9044a 0x9b41808009000e 0x7f43f882e90fea 0x1e18f87890fe6)) (q (w 0x2b5c37781e919a9 0x13ec23680e50ba6 0x8e42b185770af2 0xb2c16380bb0502) (w 0x22340aa828f0586 0x12c43f540099202 0x174c27d853f0af6 0x22343468009036a))))) (q (q (q (q (w 0x5763fa85f51132 0x3dc16480e50ddd 0x155c11c82b30502 0x15dc2bd856308da) (w 0xa3c44689010caa 0x26c36540e582aa 0x1a3c29f83f7011e 0x13ec0fb81f101ca)) (q (w 0x7b42e98c15047a 0x91c12481b500b6 0x1fd4136800702ba 0x7f43f8828f05d2) (w 0x5543f987890ff2 0x13ec0fb80e4800f 0x6d40f685d3047a 0x1c19f861b0012))) (q (q (w 0xa3c17487f504da 0x1e243fc81fd0fe2 0x8411c40078fe6 0xa3c3fc85770ac6) (w 0x7142c882388013 0x332416381f90502 0x2427d85d3036a 0x186c44c8911111a)) (q (w 0xa3c00383450c2e 0x1fe417481fd0fe2 0x1fcc3fa87d104da 0x1e0f2878901ce) (w 0x191c004c85d0fd5 0x1fc409080218cfa 0xd241a382b7051e 0x1fcc3fa87890586)))) (q (q (q (w 0x1eec2bf80070622 0x1c048408f800e 0x115c23a87ea8137 0x3963f4834b068e) (w 0x2632b88fd0011 0xd1c04787f901ca 0x832047c7f50692 0x1fcc3f880e7851e)) (q (w 0x1e24188809b0242 0x22e404787e7000e 0xd1c129415d8cae 0xa3c5a541b78696) (w 0xed46c7842483cb 0x30b4365807b0432 0x1fc4090886b0d1a 0x1fe40db87e903ca))) (q (q (w 0xc4404d815d0fe6 0x1c3fa87890586 0x4863f5808f0fce 0xed4212839b07b5) (w 0x1fcc00981b78432 0x1cd4188809b02ba 0x1c04787e70242 0xed41ed8424800f)) (q (w 0x22c30a408f8432 0x26e1bd80070586 0xb0430a408f811e 0x26c224821907ba) (w 0x392047c007011e 0xd1c3fc8a7d12be 0x23c3f887f5069a 0xdc1da8bd8811f)))))) (q (q (q (q (q (w 0x23c1bc8091000e 0x1fe40108a7c811f 0x1fc41a68349068e 0x8604787e70fea) (w 0x217420081711525 0x126c25487eb0e26 0x4a047c349068e 0xd1c08887350012)) (q (w 0x8412187f50692 0x2600382c30bd6 0xba442e8acb1afd 0x1f4404987f90fd6) (w 0xd1c00483ed0e6a 0xdc10987f50692 0x26003857f0f76 0xed40b585710c29))) (q (q (w 0xdc3dd80090fce 0x2601080070afe 0x2ed40cc84c51829 0x4e1478213089e) (w 0xa3c048c4e50c29 0x45c0ab4093800e 0x217204dc8db0106 0x1fac1748b571596)) (q (w 0x2f1c12087d10382 0xd241a388db02ca 0x1f9c3fc80070fea 0xc2af80070136) (w 0x84004809306f6 0xa3c00982b6800f 0x8608b837a8013 0x24a4049c4750ff1)))) (q (q (q (w 0xd2c1a483470802 0x39601687e68137 0x1fac00387a30136 0x185204dc7f50fd2) (w 0x1fd43e8808f03fe 0x10ea047c09b0432 0x23c30a85090776 0x27643fc8a7d0fe2)) (q (w 0xd241a3885d0c86 0x26c3fa87eb069a 0x126c1fb8050811f 0x144517861480a3) (w 0x3ec02b873502ce 0x1e8c3e888c1138e 0x26c10c87eb000e 0xdc2028c08f0fce))) (q (q (w 0x14430a83b70042 0x8604d808f0fce 0x6fa028c0e90ddd 0x18540ad878904d6) (w 0x1b2c2018a4108da 0x53402d815502fa 0x1f441a4834711ba 0x42400387a301b2)) (q (w 0x15e00387a301ca 0x23e003802d0f45 0xfa404dc05b1471 0x195c36588fd02fa) (w 0xd1c49484570806 0x15c3f4834b0692 0x142047c08f0fce 0x1c3d1808f08ee))))) (q (q (q (q (w 0x1463f580570fd2 0xb43f3863d0fe9 0x1f440b88349068e 0x15e04980070f46) (w 0x2174200804f0d95 0x1fd402d8bcb139a 0x4541f688dd0f12 0x15fc2be87e70f76)) (q (w 0x1fb41a48347005a 0x1e8c01087d10eb6 0x1c4c02b87e9000e 0x1e22027c7eb00a2) (w 0xdc3f38c070122 0xd241a380bb005a 0x1f44027873502ce 0xde43f580070f46))) (q (q (w 0x22b43fc40518042 0xd1c68d85270fea 0xb43f38037069a 0x15fc3dd80070f46) (w 0x9b43fa40578042 0xf4c324808f817a 0x1f9c02b878900de 0x59c1a48347005a)) (q (w 0x1e8c3e8804f0e6a 0x1fc41bc87eb000e 0x242a028c0510042 0x1fd200dc01b0742) (w 0x15e1a4834710ba 0x18843ba8c9d0685 0x95c324805b04c2 0x73410980570d0a)))) (q (q (q (w 0x1cd40b38349068e 0x1f9c3f587d1009e 0x1eec0288037005a 0x1c3d180210afe) (w 0x192405d808e8043 0x1e241e98c0700de 0x59c01687e70042 0xd1c3f5804f0e6a)) (q (w 0x1c3d187d10692 0x862728190800f 0x13e2728cb104d1 0x14622584ab0b2d) (w 0x35aa02bca5b0f95 0xb5c16e8343046e 0x22242e882e10c2e 0x95c02d82610282))) (q (q (w 0x90c0bd82130d0a 0x2e1c3b4408f839a 0x175c47e804f00ae 0x2f6402d83a70282) (w 0xb42bf80210d0a 0x1572010c03709ca 0x861bc8021004e 0x2ec31089b106ad)) (q (w 0x28a4526866b00b6 0x734121817b1812 0x35c222404f8802 0x1574027852d09ce) (w 0x73404785a300ae 0xb42bf80370042 0x9b424e84fe8043 0x31dc38782a70802)))))))) (q (q (q (q (q (q (w 0x34ec2be83df0aba 0x1c2bf87c30ea6 0x175c2e8897b0c2e 0x335c2d18ceb0282) (w 0x21c016857f0276 0xb9c48d40218042 0x151c302405782be 0x2db2047c89d096a)) (q (w 0x16c2bf894504b6 0x24e08c84968123 0xed410689db06f1 0x15fc01b808719d6) (w 0x2cec16940e580b6 0x46602d87610cd2 0x21c3428d2b03a5 0x56e63a8c6c8243))) (q (q (w 0x24401b83b50231 0xb4a08cc0370b56 0x19a40c887610d0a 0xdc2d583b500b6) (w 0x36408a862682bb 0x466659811902ba 0x2bd20aec52f006d 0x18c42cc81b501fa)) (q (w 0x98413b859f04b2 0x244c1a28229064e 0x564035855d0002 0x335c12a84a50b46) (w 0xde44b289db18ee 0x1cc4072821509ca 0xa402d84530afa 0x34ec01b81190776)))) (q (q (q (w 0xf7c38787c30ea6 0x23a072c0070afe 0x1294175855d09ce 0x2ec694849b087e) (w 0x24406a8b0311ba 0xdc69d80e50226 0x23e08c805b0afe 0xeec047821715ed)) (q (w 0x122a047c0370232 0x84c6958bb711de 0x3961da83708123 0xb34226802f0385) (w 0x176c3068a77166e 0x9f40434119800e 0x5e408f8d7a82cb 0x174c3548238823f))) (q (q (w 0xa040da8003051e 0x240444682c90596 0x236c024842482d7 0xc10c84831406) (w 0x17f451881b88093 0x1260248171851e 0x1c03680670b31 0x70e1998318837f)) (q (w 0x29dc02d80fb0121 0x59c0264091966e 0x18645bf8872809b 0x57c427840705e6) (w 0x31da0afc7e10e8a 0x8b40af41d395f6 0x19c406c80bb03a6 0x341a0afc0d70dfe))))) (q (q (q (q (w 0x79601b8003052a 0x5c414a8a5b13d5 0x5c40e881e502be 0x7460f2815f005a) (w 0x7440f281d311b5 0x79c0c882de83cf 0x7940af81d103a6 0x15e05f805682bf)) (q (w 0x20920e8c2ad0469 0x28020e9c74502ce 0x52a0c2c4cd030a 0x6ca0a5c17f00f6) (w 0x6f413d417d82fa 0x2e003800a83cf 0x2a320f8c0070b49 0x1c25041fd800e))) (q (q (w 0x81600383548403 0x18ba109c0070ec9 0x1c2f14229800e 0x8de00385988463) (w 0x2d42123c0070b39 0x1c61d4253800e 0x9ae00384ea84b3 0x18c2053c007014d)) (q (w 0x1c25e427d800e 0xb4e0038ca48583 0x2a2081c0070205 0x1c58940a9800e) (w 0xb760038d8085af 0xa9a0efc00703bd 0x1c20642a7800e 0xc4600383fe85bf)))) (q (q (q (w 0x5a197c0070841 0x1c1574017800e 0xcfe0038638855f 0x173a000c0070001) (w 0x152c2414007821e 0xa0418f8438868f 0x270c58c86ff19ea 0x2ec41287e101aa)) (q (w 0x14242e787b3068e 0x15a21a4c54b0ce2 0x301c04388ef014a 0xd7c36c846306c2) (w 0x1d140e980db152e 0x126c2e788070692 0x2ec28483a7076e 0x19c424c84951422))) (q (q (w 0x1f84412854b068e 0x1abc32f40a58432 0xd1e10b84e083a7 0x15aa150c3e10541) (w 0x11dc0b0416f82de 0x4461f6811082c3 0x276c01680471479 0xedc1e78083076e)) (q (w 0x65400c43498106 0x541f8841105a2 0x12b4609802d022e 0x28dc023825f09de) (w 0xedc04183490b36 0xb441cf842485a3 0x97c27784ad10ca 0xd242cd8a37008e)))))) (q (q (q (w 0x29da168c3b70106 0xf3a1a4c0cf1916 0x20e1db808305a2 0x1ecc3d48d7b0d89) (w 0x21c02e873a85a3 0x55c04081ae80bb 0xde42568036835f 0xedc1b884970036)) (q (w 0x1ec420580048697 0x1cea002c6c50f66 0x203c5b984131496 0x10b45b783990172) (w 0x38400a81af00b6 0xd2c0ab8081005a 0xe7424c8443083a 0x2e61db84970952))) (q (q (w 0x1afc3a081bd0a89 0x66a1a6c72f0e8a 0x15bc5988b6112f6 0x20444bc85d70a22) (w 0x16c0678b37066e 0x1741a68005191a 0x12a40c180b901ea 0x1dc02d8083010e)) (w 0x540d781570102 0x126c1a58387005a 0x2c3b7092e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337727782238280354887996901553340445),(1,1917106),(2,128656753246347),(3,842273747042017394),(4,8671010164367127076978),(5,1787947744971800582),(6,98967590600843),(7,9664806945),(8,31435871731116696058249230),(9,1058472918575865970),(10,1753174),(11,71946777681974601931646337049015083037),(12,15704932439),(13,1040453024387555530),(15,8486344543255389225080),(16,6863013017375828336666),(19,15436537953),(21,1040455772965273766),(22,1695927),(27,1917043),(28,129202213765184),(29,128655343992865),(30,14161666199),(31,111611974123661),(36,127008022642802),(38,240186967199498094905066446879),(39,38385170492560083569136931201177870362),(40,1062968823366779037),(42,8633859946850014077069),(43,23878683261842329021177881),(44,1058448728514486392),(46,569507430616245977644375138336),(63,96217938911265),(65,13892968587),(66,8523413693229088161951),(67,1425454),(68,8597155625830064529556),(69,8486434621845811880075),(71,14429347855),(72,708172733763010338040922243103),(73,8117477221822117413002),(74,102816619053134),(75,62870046285209169762017416),(76,1053959973032108121),(77,87971601817615),(79,102264782405665),(80,8671010163818981802098),(82,118210050277488),(83,56831271426894235268499945912483307554),(84,34456525915544701768908806),(85,1053957774009122844),(86,126454441230369),(89,69823841746828046554751146),(94,1072111387911702669827462397966),(96,128655343976476),(102,581900130225930512271197724686),(110,14832353313),(114,1058464123824849010),(115,8671010159969348993138),(116,100615985537177),(119,12550815901),(120,1067469673812541582),(121,7969808679346279465096),(124,1292589724481404966),(129,17530678889124769464139782),(130,64684246680384153739993227),(136,69822365953252905672663086),(140,71946777681972486200700469567958466566),(141,119309226369078),(142,837753097937174585),(143,34155733486830477442940945),(144,8671005645374336647214),(146,1053930284406415466),(147,1917066),(148,968376736504078400),(149,8523229028602338467990),(150,12215115830),(151,103366643630218),(152,13208904651217364893760),(156,66497783087353573571510412),(158,1967611635298214628990811881299983),(162,16624574865262352122691598),(163,1058448728715903022),(164,1277980),(165,7637668203529170501777),(171,113809789403275),(173,569514684466311547505743290383),(174,13758709875),(175,14429905008),(176,31133418915283602346598425),(177,247723820377620494),(178,97318121644078),(180,10470228001),(181,127247965455200005283831830),(182,10470162465),(183,1062186709440144928164131512334),(184,1058472920454709362),(185,1022435323584626802),(186,10201727009),(189,127005874454574),(190,788217356501598353),(194,4766881302482078421911975670054943),(195,19647258394225192691089440),(198,128658296356969),(199,194621209395299),(200,1368202),(201,1400970),(202,102266796671155),(203,1859722),(204,1040455770481967273),(206,235859405758615),(207,100617193595030),(208,1384586),(209,927820697336930319),(210,8670789469293285531807),(213,10604331041),(215,113809789378593),(216,1544801199621603384),(217,788217906391629969),(219,129207046365298),(220,1058472920589369458),(223,14351922699557398528015),(224,10604478497),(225,102815948423322),(226,1062978720179241074),(227,103366643867762),(231,126454307012641),(232,2373319253934111589751169952874530),(233,102814739865633),(234,10604118049),(235,8117414156033902870561),(237,87420772114478),(238,86743637538542289527496718),(239,29233222134314316329594321042099601097795785900042),(240,10604183585),(241,85771168784417),(242,15704973424),(243,93696215596118192817561625),(246,1058472919313989746),(248,1841990940500246534),(249,53175407729985312266331972087153311776),(250,711652310518538270),(251,1908873),(253,64473683330876377718920003313610309666),(254,61146942257474661218891842470466420808),(255,128657626120331),(256,3689767695691845009436),(257,10994736881380184383498),(258,1805998431794724936),(259,10200817688),(260,129207784300717),(262,1058470171139063982),(263,1040455772025569327),(265,1747451636638908488),(268,14430134386),(269,36573843362474465589395478),(270,8633913992245169733770),(271,842269348257276049),(272,2398324453952106733582),(276,1837523629186318408),(277,102816485367922),(278,1058448729051324530),(280,1769969634775760968),(281,124259243802738),(282,277330306866150144393750085666),(283,1751918947952836614),(284,134155586650226),(285,69520835506150345238380631),(286,127008761127078),(287,8486322012607902048303),(288,842272098110136459),(290,100066161795102),(291,1769933346462318598),(295,819738702582046743),(296,4665464295147507733390974425366575),(297,255045873156951779398740230154),(298,102266795671609),(300,15089589791726120427526),(301,102265252962362),(306,14094147738),(308,1058448728514576522),(309,411077715827796721407849408258558233034758),(312,12214730809),(314,1053944575506980951),(317,11437526309087280939033),(318,14351814606019314769930),(321,118210050646062),(323,11437373171306787553299),(324,767611684168065468537604784168),(326,8486430098996811202592),(327,129208120270962),(328,124258908258418),(329,15705333875),(330,102816619585650),(331,2332724718724998253256490438705158),(332,100067639189619),(333,8523413677836462268531),(336,12323073621712031006734),(337,127008157278374),(339,2292159902540341516345447108853791),(340,11806461178465904492561),(341,990907379225968796),(343,6510901100099409209559073666826257),(344,97863179329587),(345,188030649950359),(346,927828391099752463),(347,1017931725769457778),(348,134705409581170),(349,1058449279075696686),(350,124808731189362),(351,26599578080260235488075790),(352,4021867640762111950892),(354,569514683359232170312969084960),(359,134704066871402),(360,12987327562194717425696),(361,15052993577442286829597),(363,8782530966035846037480816169443342),(364,849263441162063704976221536281),(365,106391301806169801298804766),(366,1012721392360838498943123038222),(367,247617025176164644919093821456),(374,56220917365828906513711120),(378,927828392173494287),(379,1053945128820097162),(380,70729023352407690131652624),(381,299615645461932311582196629529),(382,12416630957),(383,36572404390318332344270870),(391,14295916658),(392,15053052125886106181711),(394,12214255649),(405,963883580156223566),(407,155185875094005305429377127042839549837335),(412,98967590600816),(413,117661972979827),(415,2292159902540046377447467346436130),(419,1058472918575571058),(420,26297162157928485549760538),(421,118211392782475),(422,38218996668596773272770612207248719886),(425,581888040229869106081342677015),(428,240186967199498103152007438358),(429,14228750536),(430,10469965857),(431,119311441690777),(433,102265050841121),(434,15053002578592818323462),(437,1058460275534192779),(438,134704335839346),(439,932343540901822630),(440,118211057238130),(444,15436898419),(446,128107534303346),(450,279803768576604373966018437152),(451,117661301424243),(452,299615645461887276137289482254),(453,10671579200),(457,118211527385202),(458,87421711687744),(459,279803768724178316658479456278),(462,1810632),(464,14832836817),(465,968373986114322546),(466,279803768244540444497489870862),(469,103366958025213128301256783),(470,87971601694784),(471,129206509478058),(473,2271889873847502041422045460684834),(476,571996610391591634844800704626),(478,12987543773460409483296),(479,14564376781),(480,14832697501),(481,10994750418568285085706),(482,13245271208861257801798),(485,12215058489),(488,8670811988389457387634),(489,12322780866295170981919),(490,1035941171509780551),(491,846820507706706249576388157522),(492,98968060395688),(495,12483534963),(497,6774587281134563385326454354542662),(501,1544765462204956694),(503,1035945575864393792),(505,113256207884352),(509,11437274089914821189654),(514,124259244089458),(515,1058464120469282930),(519,837722862441324602),(521,61056435924611024069853206),(522,269902968788146322503121567778),(523,112163609067634),(524,12987016787981905813536),(527,129207381975154),(529,842273745968218226),(530,14094516424),(532,968391028141899890),(533,124259109585010),(535,118761685827698),(537,842273747646120104),(538,968389930576674995),(541,1058472919582457970),(544,1022435326671708274),(550,11437373169657520111647),(552,100949475365906288218857546),(554,109961498681458),(573,12618117929805699014681),(577,118207835979890),(579,8523368657785053610098),(581,810744151738220686),(582,98967926169768),(583,118209714733110),(585,63472184558449734371762190),(594,102266796138550),(598,129207784562827),(599,824246703410585742),(607,842260551090184256),(608,6899906535768945041547),(609,1058470171474780360),(610,98967590600871),(611,15705358563),(612,134155586953330),(613,111229661834623443360555056),(614,129206509060238),(615,129207784562826),(626,129207784300683),(627,837753100084912186),(630,711652308370792478),(632,257522661221303457866307723295),(636,124256962101362),(640,1017928976990388338),(641,931039717331005828323848421448),(642,297137347494716231541116469282),(644,118208976740466),(649,87421711687819),(650,1058472918307479666),(651,103367622153040725921095702),(653,130305953980587),(665,1916979),(666,113810124955694),(672,11142617126028152455182),(673,927827290380279867),(676,93696068076206599713513494),(679,124257096343666),(681,9039972078437486870642),(684,968361341126533234),(686,12483190880),(687,15705006261),(688,102265185525790),(694,450657930411919904025178538010),(697,111225640025567413313937456),(705,224308023345210),(706,93469830922286),(707,279805884528870633537433624608),(719,14315123789751604543522),(721,113262180851790),(726,3514655),(727,3547439),(728,120960709116018),(729,113810192195723),(730,129203287859339),(731,1058449279075737739),(732,240186664156269352916145717279),(735,15772278922),(739,1042382087290659613793833115686),(740,3514649),(742,299616552525263421529146122272),(743,842273747041992818),(744,3383583),(745,1058473471284396146),(748,12214599737),(749,3547423),(750,14499591230488700059682),(752,842273197286178931),(754,217710953578554),(756,10884029392041627942946),(757,842273197487636595),(759,3186987),(760,8486344547653704138866),(763,3481903),(765,5313130711024602046502),(766,118761685434482),(768,96768433020974),(769,100065222270992),(771,279794095989347741577211330592),(774,3547447),(775,86870680412193),(776,91277921235013572783104045),(777,13872496542763753201720),(784,3547457),(785,13097638680886774136866),(786,1396207697397170198),(788,8634044613675988369522),(789,3252579),(790,8671005642625087955083),(795,61146921975065661993044060364001869858),(798,34155733468823776722993184),(802,24181431311140196295327758),(803,3514703),(805,96722736381093845670412320),(809,3383639),(810,3449175),(814,29319845686869884500394006),(819,34156139369260889183739936),(820,10604331038),(822,15436169318),(824,1130608),(826,1035945575932190859),(829,31435871654542306642878486),(833,12349530250),(845,1801504180029521972),(850,11142297321521979711530),(856,837753099548024890),(858,11806208973589243494429),(860,968376734893449369),(865,1058448728715944075),(918,83572145463383),(933,279798327561762288056119066655),(936,12214943798),(938,12483379258),(940,1130560),(944,13825556558),(948,1130592),(958,151046518514938761147261861910),(960,1130616),(965,1396207697464320050),(991,117660227149882),(1031,963870386419859479),(1032,14508844018487257410486286),(1071,12282224778),(1072,120960037904523),(1074,113813011112078),(1077,3383655),(1079,34154552733070276633559054),(1080,2629919),(1081,19647258430245742634549270),(1083,31435871654537908059422734),(1084,126451421356128),(1085,126454038577241),(1086,69518842983037269615321177),(1088,13577312604388730609711),(1090,34156139369260888915304480),(1091,2941215),(1092,19647110820264355939172366),(1094,3449209),(1100,3383599),(1104,36574286124865180886564896),(1106,129207381934219),(1110,299615645646426784365235789894),(1111,36573843430029008950460454),(1112,34155991687204313848086545),(1114,103366643679391),(1115,33853022344527157685223464),(1118,36573843362457421347078166),(1123,11806425149669892284448),(1124,14206428078128464511811598),(1126,115462278439071),(1127,85769423659067),(1131,10604380193),(1132,1020099166546597742856454406176),(1133,1466506),(1135,11437526296992653131814),(1138,13872496536165005320217),(1139,14508844018487257410519054),(1141,463043376061025054576750100511),(1142,19647258394216945615552526),(1143,102816485294234),(1147,3514721),(1148,279803768724178326555694850080),(1150,3481935),(1152,3449143),(1153,1292586425543950368),(1155,837756952402681914),(1158,13893214362),(1159,7896026206101379940494),(1160,3383607),(1161,11806461178467179749408),(1164,26599578080273431238426646),(1165,195611453197918226425913270294),(1166,2810143),(1167,26599578080272879938953242),(1168,3088727),(1169,2547999),(1171,1292563332980850710),(1173,819740898450939932),(1176,117659958714422),(1178,106692167985821077882535953),(1186,102815008735374),(1190,788217356300238987),(1191,842269348257251467),(1192,1062978718233223343),(1193,932341340804694166),(1195,19647258394225192422604814),(1196,3383631),(1197,279803768576604378913216659487),(1198,34155733468823776454246414),(1201,10588822942266880737311),(1202,1040432130981970062),(1205,1892490),(1206,13208413754460270542886),(1207,19647110820264355939139598),(1212,14508844000472858901004302),(1213,3481969),(1214,299615645461891771489036132384),(1215,12550750365),(1221,102815008776304),(1225,128649974456375),(1226,19647258394225192691040270),(1228,83567246254135),(1229,102815075917981),(1230,120960373448863),(1232,13872496542762075086873),(1233,13208332681418425950255),(1234,129205167022126),(1235,129207784136843),(1239,36572404367797585294180384),(1244,26297162157928485549760526),(1245,279794095952431733781381193750),(1246,19647258430258388293386262),(1249,102816283967647),(1253,95667175825457),(1256,1058448727910498350),(1257,1035946125889749142),(1258,972895730905194646),(1260,3449191),(1261,1040449725315760270),(1266,127000640020519),(1271,720663361889640587),(1275,12987016787981636993041),(1278,15772262554),(1281,118211594494102),(1282,19647110851799450076315670),(1283,13577312603837364265008),(1284,8670987616130876784779),(1285,26599578134303431016529942),(1287,12987052816778589241376),(1292,1053963273178300620),(1293,16926990841650492131688462),(1298,29319698144468883111936022),(1299,279803768576604364068803043350),(1300,29319698112917294823981070),(1304,15772434637),(1305,129207784562893),(1312,29319698112943136233275424),(1314,26296202859679909463449626),(1315,16926990841650492131721238),(1318,29319698112917294823981078),(1319,13577312604388730871887),(1333,34156139369260888311283782),(1335,111225344855148633803726895),(1338,113259361976353),(1339,10551929453568162258970),(1340,108202661326189092844003375),(1344,1053921484755968033),(1345,128653464518689),(1349,842268248410013742),(1358,11437373169657520209951),(1360,36573843362462369485094944),(1364,120959836577951),(1366,127243907144476693860114454),(1367,571996609764109550677863374870),(1370,3579060206902842753046),(1373,14764630091),(1374,34155991687204313848217632),(1376,75870664663065),(1377,827042477460455760500823244872),(1378,12987052816778924843040),(1380,13825605713),(1384,8633913992245169840270),(1387,8560329705972183711912),(1390,129758144053387),(1392,100957481266335730660638790),(1401,129207381745803),(1402,16926990787607296603275286),(1406,927828391167139870),(1409,129207381516427),(1410,127008761258150),(1412,11806425149670160793647),(1414,26296534923593984359268377),(1415,65288746528717261354746001),(1420,103366643761311),(1422,1062970472500002995),(1425,1589895470011703334),(1426,1040432681274695830),(1428,1589832798117167152),(1431,463043376060961994285355622414),(1433,7600878300365559554063),(1434,123616834470152191827386402),(1435,10551929453568162258958),(1437,11745214602),(1440,10671579232),(1445,8523413693780991590574),(1446,129207784562858),(1447,86441110935733452277014553),(1450,11031603344631304355874),(1454,57128054056024804384047118),(1455,13557293213),(1456,1035927977369919527),(1460,1035927976296177703),(1464,74051170959814380025741344),(1465,10201276503),(1466,14362542169),(1470,130307833036971),(1471,837756402579406875),(1474,26296202859679909463449614),(1475,12322934001327489499150),(1476,113254932553775),(1477,279805884750272098667825020966),(1478,927828388952268815),(1481,10604445729),(1484,10551893420373096783894),(1490,1040455773099507878),(1492,129207851409579),(1502,87421577068602),(1504,968390482211307670),(1505,96217938911248),(1506,85769423691809),(1507,12550791339),(1516,1058470170803527855),(1517,11806425149670160719904),(1518,129207381500043),(1519,129758144512139),(1520,13577348635934797389872),(1521,111225640025577860217970735),(1528,255041945181199821217651351566),(1533,1058472916629209118),(1536,103366643802266),(1537,10335526995),(1538,927841585306673206),(1540,12987016787981637378080),(1543,108202698242195238399959087),(1546,127008760987814),(1548,824246703410593945),(1549,8707921672960638042284),(1556,8671005660219421343883),(1557,1053967120931905690),(1559,927828395059970191),(1566,13557522589),(1572,510079051633395754579089604622),(1577,127008761110703),(1580,8523413693231168676009),(1583,8523364137141049614495),(1589,927840490828922958),(1590,8486430115490425069607),(1593,15704998003),(1595,12483190896),(1596,57127316186261854995341326),(1598,1035927977906790439),(1601,15772303499),(1602,23878056036510077672480790),(1606,9664077871),(1609,4665484102188652763256395961466894),(1610,10551893412126692392977),(1611,255044967790932805512935850016),(1612,927820692370874383),(1617,91281500151093737711550502),(1622,299610809352780439751368302624),(1624,113262248288334),(1627,8117382631936224346265),(1628,100953275899579284265820174),(1634,106691651544554202632413198),(1636,11142342363015744405542),(1637,113643491624268673533354039),(1638,927841584031473721),(1643,12483190848),(1644,96722588789153246367678496),(1646,15704997952),(1649,128656686399566),(1651,15704998008),(1652,128655343992862),(1653,7600896314764337471503),(1655,128655344189494),(1659,1072087206259336866963938205728),(1664,1035894442332856384),(1665,12987435652984156684320),(1667,15704998000),(1668,128658297012326),(1671,129207784521866),(1675,411078048925822023393198867443441444667426),(1677,1062978719843836079),(1681,97318390079534),(1682,102264246001680),(1684,102264782872600),(1686,128655343943704),(1687,87421711687776),(1690,1040455771018879144),(1691,1950076232918024206),(1692,14362214489),(1693,12483231859),(1696,15704997984),(1700,1058442681200550027),(1702,69518843059602860185870368),(1704,12322933991431280402446),(1708,819738700904136727),(1711,34155991687204313848209440),(1712,113261912113209),(1716,127558852329543),(1718,710614156725252678529719926816),(1727,96722736381154319414001696),(1731,23878683279857277890461727),(1732,34155069282443334821085215),(1734,93469629595694),(1741,1884256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6043834d0e75 0x61459b83f71205 0x102c1378b2881eb 0x3d436287b305a2) (w 0x2e42938015010e 0x1402185210876 0x126420e84970936 0x2040d7834b070e)) (q (w 0x20c0ab805b00ee 0x10ec02e83b7005a 0xd2c00a8387000a 0x1dc0218081035e) (w 0x20c01683b702ae 0x3c425185b0800b 0x12b42908c2906f2 0x140208047076e))) (q (q (w 0x31cc15b86748087 0x131c0028117005a 0x4340e040438086 0x1de14582cc80bb) (w 0x176002811300b9 0x1408b81130ac1 0x20c21d8ce88107 0x10c0898117008e)) (q (w 0x247a041c3b7000a 0x10ec6778ce704ea 0x5408b804701f6 0xfd41b0802d13b6) (w 0x1402083b70086 0x1092023c08300ba 0x219407d8349083a 0x20c02e83f506c2)))) (q (q (q (w 0x1041db89db002a 0x11c2528043000a 0x160168005022e 0x10e00281971a1e) (w 0x84a023c2190929 0x15242bc405d846e 0x300c25a408385d2 0x187c32988f708b2)) (q (w 0x8dc2cf40b98c2e 0x10e1da804281eb 0x1cc2086c28f0a01 0x124a0abc7b902ce) (w 0x2ec16641838802 0xda423b82be830b 0x162c10a8adc8337 0xe3428241af9606))) (q (q (w 0xd0c1a28c09054a 0x2c92109c6170cc2 0x2dc1ad412b8256 0x2ef44f78768816f) (w 0xe7415542158602 0x9be10c842f06ee 0x208213ac37706b5 0xa2e3ee86d502f2)) (q (w 0x12320abc1570f81 0x7be12e825f03de 0x78e08481e31681 0x1cc212eca0306b5) (w 0x118a0acc70f02b2 0x12a4023425f807a 0x5a408483df057f 0x15640f142d19726))))) (q (q (q (q (w 0x78e16880d50906 0x78c1ef857f06c5 0x15fc0ac8cd683c7 0x101c0d5415987be) (w 0x7040ab85811506 0x25a0acc1e302b2 0x6ac0128393008a 0x43c02383710782)) (q (w 0x235c0e08b9302aa 0xcb4099402582b2 0xa6418d4097816a 0x42c10584c1016b) (w 0x6b40d383310356 0x4ce01281c102b2 0x2c3c0cf83a10139 0x25c09b80b501ae))) (q (q (w 0xcd4011815502b2 0x25c006802511ae 0x5645c981c10216 0xda006c13302aa) (w 0x940ac800d042e 0x14c0d5400d8356 0x360e088d7001a 0x35410a81d30299)) (q (w 0x340aa816902da 0x5dc1ca402382b2 0x1ae410381751a5e 0x360ac800d0046) (w 0x1f7c54181251501 0x7f420c402382aa 0x14e05d8048804b 0xe441e382050d35)))) (q (q (q (w 0x26842bd80b1015e 0x3ac07684b9096a 0x24442e488f70d46 0xdc14082c90c16) (w 0x25e24082eb0006 0x29e416682810561 0xc8c1a1409d837a 0x2c61978a24815f)) (q (w 0x21a05ac16b0cc5 0x21c404840d78122 0x1162048c0871afe 0x223448086550106) (w 0x4e00980868107 0x17242d6861703bd 0x3b65ec808681d7 0x7a085c29b1a69))) (q (q (w 0x4963c08211022e 0x4ce0c581890499 0x1e9209bc1ef1649 0x202a0acc0cf06a6) (w 0x2cda0cfc419158a 0x4ac09b41ab92c6 0x11f4114412b839a 0x33c0b88014826f)) (q (w 0x2ea44b241df8176 0x78c03a819683c7 0x102c46c407598a6 0x84c29f41e384f2) (w 0x4ac04341ef8802 0x8161478c5283fb 0x84e6c4820b810e 0x4fc30d83071225)))))) (q (q (q (q (q (w 0x22210acd6d02d6 0xa3c2e98b05016e 0x14c40e240898372 0x72c66484c503f2) (w 0x1bb205bc515036a 0xc9c07a41cb88f6 0x3364154801d0652 0x256430f8c951aa2)) (q (w 0x9e40f1816f0ba2 0x17e07e80ff00be 0x48c1538075010d 0xf7c387805f0d8e) (w 0x1d4c3e787cb0042 0x23dc50740218f86 0x3364000c61f0002 0x142c1ef870f0042))) (q (q (w 0x1f0420087cf0f86 0x2010c7cb0f7a 0x1ac69b40018802 0x106413e82370cd6) (w 0x17e09180ff01fa 0x1974526847f05a5 0xea423f813680eb 0x9f403286451452)) (q (w 0x2cd42cf805f00ea 0xd14194832704ee 0x1c3c000805f9226 0x843cf825507be) (w 0x1f3c3a987c30a16 0x1f2c3de87c10802 0x19634681ee8043 0x8203ac10b010d)))) (q (q (q (w 0x19245c340218afe 0x9b406682d7074e 0x1f0c09d8ceb019b 0x283a07ac4010ea6) (w 0x540ef810b816a 0x814004879f04aa 0x1f2c20080f5010e 0x8414787cf0f82)) (q (w 0x140c21e8ac481eb 0x244c1838a768247 0x5ac09bc61b0baa 0x1004066416f85d2) (w 0x1bc41d877f109e 0x78e2028486819b 0x2240f7cbdd0321 0x4ec5bf84a90302))) (q (q (w 0x22da044c28f1462 0xfe444686610246 0x28a42ea85d107fa 0x177434080890282) (w 0x137c17982ef0dfe 0x78c00a847500de 0x1ddc1478a310372 0x22613182671066)) (q (w 0x105c25481ef1609 0xa3c51880fb16fe 0xd0419082348247 0xff444686170af6) (w 0x50451485d50ba2 0x272c13180890246 0x11d46c48d870eee 0x28c40dc81e3002a))))) (q (q (q (q (w 0x1bc14784df0276 0x21c0668205010e 0x3d4010828f040a 0x185c05780648113) (w 0x21c2728780815f 0x132066c28f019a 0x1ecc138810d083a 0xa3c15b801508ea)) (q (w 0x994489870c809b 0x3ec08083070c42 0xd64526866b083a 0x11d402684011812) (w 0xa3c15b8015019a 0x22415b801502b2 0x13607a8021051e 0x52044c2131049))) (q (q (w 0xadc0ef816b026e 0x20a404487a90bb2 0x8414780f5009a 0x174c4d3837c809b) (w 0x5c411982d511b6 0x2f743b04089851e 0x282066c5430952 0x336430b8899016e)) (q (w 0x8140438807019a 0x8402687bd0112 0x5423a8214816f 0x1e946b082b703be) (w 0x202c3fe8807016e 0x84147804d0f7a 0x20a026c02d0043 0x2b1433184a5019e)))) (q (q (q (w 0x126c00d801508ea 0xf7c049401b876a 0x141da813b0036 0x840268d3b0aba) (w 0x6c0c9843a8037 0x6e01083b5000a 0x6d4651402199ae 0xd8418685af03da)) (q (w 0x283c4ae8a290cd6 0x2245c6801508ea 0x1f943dc813b02f6 0x1f4c3f087d707e6) (w 0x7b2026c0210036 0xd84185860d0c4a 0x283c5128a4d0cd6 0xadc0ef801508ea))) (q (q (w 0x84147804d0f42 0x1f5c3f287b907e6 0x143ac40218036 0x6e00d8021009b) (w 0x186a010c30f0219 0x1da2044c91302d6 0x4ec0e080dd17ba 0x183a05bc01b02ce)) (q (w 0x3360e084a917ba 0x2dc00d87d70276 0x2b140cf884e8037 0x2594025821c816f) (w 0x13442698a4e8097 0x3d600d803681bb 0x872091c01b19cd 0x21c0e689650a12))))))) (q (q (q (q (q (q (w 0x864249805b19d6 0x126209bc7bd0276 0x3ec20e81cd0096 0x29341ac808700b6) (w 0x5ee2008a270286 0x16c5d282bd0925 0xb5a095c1cd0256 0x4ac043806f04da)) (q (w 0x19ac2ed817b0176 0x543df8a0f0006 0x1f043e58401026e 0x6c3e187530f7a) (w 0x121a095c12301ea 0x129c1ce84a30546 0x4de10c819703fe 0x13c07d81010155))) (q (q (w 0x338c00181e5057a 0x314c09b801508ea 0x65c119404f839a 0x86425481ff11b6) (w 0x338c6c481e48157 0x3d400d804f010e 0x6c6a0812b0246 0x13e00d813b0076)) (q (w 0x5ba065c0cb0285 0x54677812b819e 0x5be2418014826f 0x2ae23680ab04dd) (w 0x12433180bb02d5 0x1e7c055817b9812 0x33c08540ab84aa 0x1f2c20080ab002a)))) (q (q (q (w 0x4ec3de879f04aa 0x13c09180f50036 0x291c18380888157 0xc02482810176) (w 0x2ac09b848f05d2 0x6c027812301ea 0x4ec01d801b1a82 0x33243bb404f8036)) (q (w 0xb402740ab8312 0x140cb82b68217 0x42c00d8cee826f 0x14dc3518cca8303) (w 0x2a741a28a0f1222 0x5ac140861b0cc6 0xba409587cb0006 0x4dc00a8181019e))) (q (q (w 0x48c085804f0036 0xec00d8d4101ea 0x337201dc13b0036 0x17a01dc03b0036) (w 0x4013879f04aa 0x1ef420083df0e1e 0x1d4c3e18d3b0a16 0x47a027c03b0f96)) (q (w 0x3c403e86c704f2 0x24c12a849b0946 0xed428e83df005a 0x1f2c027820d000a) (w 0x15fc01d813b06f2 0x1052027c0370aba 0xcf45f0853f045e 0x17e27e82ef05e2))))) (q (q (q (q (w 0xe92027c04f19ad 0x1ef43e5800b00d6 0x131c28580e50bca 0x3fc07e8027056e) (w 0x2ec1d387c10e1e 0x864241837104ca 0x257203ec75301f6 0x24e23a8401027a)) (q (w 0x1ef41b487cb0f82 0x1f400a87c7005a 0x39601d804f0f9e 0x107400b82650e1d) (w 0x11d4665821b0d5a 0x1f2c27e87c1019e 0x54072879f04aa 0xec3e787c700fa))) (q (q (w 0x366a00bc0fb009e 0x39601d807d804e 0x26f405d80cf02dd 0x1142078c92b0e1a) (w 0x117432b882911fa 0xed4067880b06d2 0x2114673884f0f6e 0x301450740f5874e)) (q (w 0x1884330891301fb 0x11d41eb865b0ca6 0x6341748aa08217 0x11d408583b50f62) (w 0x107400a80f51b36 0x12a41328497008e 0xc2c18380e501e2 0x3ec00b85810202)))) (q (q (q (w 0x5e027803b0276 0x11fc4bd88f70049 0x2a8430e861f08fa 0x9620084fd1226) (w 0x21ca023c40b1161 0x14412e40f18efa 0xc7c15583b10a32 0x244c263839d084a)) (q (w 0x123c15b85fd1406 0x143c31e40518432 0xec421240f5910a 0x106424d841e8217) (w 0x48e085835e823f 0x2fc2fe8a030e06 0x19ac2ed813f0176 0x8644278829023e))) (q (q (w 0x1f0408f87ca8257 0x198402880bb01e2 0x123c174813b0c2e 0x4fc05d89d280a3) (w 0x123c09580510ba2 0xf8a028c3e10432 0x20a405b8ab50802 0xda41a4891f0862)) (q (w 0x20ec422884f0f6e 0x23f41f080e50076 0x4fc2e886610bae 0x30244204137802e) (w 0x366c09ec4750a2e 0x174432a8661026e 0x540ac813f0baa 0x5c01d83e100a2)))))) (q (q (q (q (q (w 0x146285804f01ca 0x1bc209bc0431015 0x2fc2fe8a030246 0xba43de80f10176) (w 0x48e10c848f036e 0x1ef46b0815901e1 0x54021804f0f4a 0x5c02881370246)) (q (w 0x52028c04f01ca 0xadc14082e9148a 0x131c673800319de 0xec00b80e500a2) (w 0x27541ad4017809e 0xfbc049405186be 0x1c4415f87d3002a 0x24e3dc80fb0202))) (q (q (w 0x11ac25d83610261 0x4fc03e80bb056e 0x19ac33085db10d6 0x13c0498219023e) (w 0x1f9401d87d30fc2 0xcbc52640e5802e 0x39400a40f188ea 0x1f841f9809301e2)) (q (w 0x1ee43ab804f0fa6 0x1f5c01d87dd0fca 0x337400b804d002e 0x59c6cd4017802e) (w 0x1d6201dc03b002e 0x70466e84a917ba 0x5e00b803b0276 0xee2d7813305ad)))) (q (q (q (w 0x1ef2027c2770689 0xb940274093881e 0x1ae03580ca809f 0x19ac2ed8cb90285) (w 0x9d2065c66112b2 0x3962328469084e 0x392078c005032d 0xefc0dc410186be)) (q (w 0xb2c14f80a88247 0xbc0de8069059a 0xd7c12f8050805f 0x1014028c35b06e6) (w 0xbc0a140a99466 0xbe2ed860d027e 0x16f2098c1b108f5 0xf8a038c071048e))) (q (q (w 0x100420c836901ba 0x282206ec47308de 0xeec1c34137934e 0x2c8c15b413b8226) (w 0x18340f3413f823e 0x126c68141598cb6 0x5cc22080d51432 0x2c20b7c2b70432)) (q (w 0x23943e740b186d2 0x65411c41738dd6 0x62612b80868303 0x21a0d8c211010d) (w 0x1e404341b9839a 0x7260e4808680f3 0x21a0e6c24315ad 0x2cec04341df92a2))))) (q (q (q (q (w 0x7965e1808683c7 0x21a0f3cc01010d 0x317c04341ed92a6 0x816629808683df) (w 0x21a106c2431835 0x90c17b4211929a 0x8566a480868427 0x15210dc94f010d)) (q (w 0x6cc04340558486 0x87624580868367 0x21a104c209010d 0x87c043422f8482) (w 0x8d668d8086843f 0x17c211bc36f010d 0x66404342418486 0x91e1218b4a8333))) (q (q (w 0x21a12bc2430771 0x22c043425d84d2 0x8ee121823a8117 0x21a059c0b3010d) (w 0x164043401f803e 0x97e121854080b3 0x21a042c085010d 0x18b40434267978e)) (q (w 0x446088808684d3 0x21a03fc07f010d 0x24043426f95a2 0x5f60be80868013) (w 0x21a0d7c1af010d 0x90c0734125824a 0x12e025808681cf 0x30a2043c00d0029)))) (q (q (q (w 0x37c0a640818102 0x9ea121c00d02aa 0x1ac40b9847b13ca 0x29a0b9c7cf0dd6) (w 0x302425980870756 0x1aac4ac865311ee 0x29e27e857b0d46 0x107c19284a90e09)) (q (w 0x11d40438739004a 0x10c39b8afd014e 0x1cc428587450ac2 0x1d2439d873d0e52) (w 0x5c12287330e82 0x5c2b040258586 0x5fc12d81b284eb 0x231c0238d291a4a))) (q (q (w 0x1c3c1b1800105f6 0x1f2c3de84fd07be 0xba43e187c10f8e 0x94285857f19ae) (w 0x186a0d9cd3b0086 0x9543dc88c70b8e 0x6f43e784fd0586 0x11c0f281e284ef)) (q (w 0x1d6433682e909fa 0x79601282c304d2 0x9ee56488b10da1 0x203437a8b750261) (w 0x19c40f28d9a8263 0x79601282c304d2 0x9a40f2807f03c5 0x1e020f2c0250586)))))))) (q (q (q (q (q (q (q (w 0x794161802504d2 0x47c06e801483cb 0x1f5423a80b081bb 0x1f4c27e81bd027e) (w 0x1f743eb87e107e6 0x4fe16187b90eae 0x9dc35283090c0d 0x185c44c826d037a)) (q (w 0x47c1de427d918e 0x23dc13e88030802 0x10c0d988c70c3e 0x32b400a411f83ca) (w 0x126c2548371119e 0x19c40898b030776 0xba4012811f0f96 0x79402181b3027e))) (q (q (w 0x208413e8824823f 0x6cc09f82e9023e 0x18ea08fc1e50086 0x191c57082870016) (w 0x19fc33e83c50c1a 0x444b6803300da 0xfbc27e81bd1716 0x1f5c3f083f30fa6)) (q (w 0x2e3dc87570fba 0x1ef4584830311bd 0x1ab41b486210c1a 0x13f40de8ccb115e) (w 0x19b2008c47505d2 0xce0e784a91606 0x2f142548b030ce1 0x2c01280330022)))) (q (q (q (w 0x79408f800d010e 0x172008c50b0086 0x19c1e2847108f2 0x303c45780c901a2) (w 0x9b41b4867b10ee 0x20945b487fd10f2 0x443b3881d1042 0x34043800b05d2)) (q (w 0x10c28582c3023e 0x374604400b83ca 0x33dc324866b0d2e 0x211440587cf0a16) (w 0x463f2884f04da 0xd742548b030f01 0x79400588290022 0x2e0d980250086))) (q (q (w 0x72a008c42900a1 0x241c0be402587de 0x1ee41b181790d8e 0x96c26640338f82) (w 0x15fc00d87310a6a 0x8540f140518016 0x98413c8d2500f2 0xf7c3878001068a)) (q (w 0x9543e587bd0e62 0x1f0c3e087cf0f72 0x25aa02ec01b0a16 0x15fc02e4067835e) (w 0x146161800b00a2 0x176005801b0ac1 0x14402e857f0065 0x402187bc8067))))) (q (q (q (q (w 0x1f3c3e1850b0f82 0x1f2c46383df0e1e 0xcc16187b904aa 0xf7c1b140338afe) (w 0x2aba019c57f0066 0x43427386eb08c2 0xb0c0b880bb01aa 0xcc147801b17f6)) (q (w 0x37a028c7cf0016 0x9fc108805d82fe 0x236c0d289a7026e 0x2140e484c509f2) (w 0x2fec004828f0412 0xcc161800b0036 0x7341b581a08013 0x12e43de84fb07ee))) (q (q (w 0x223447b83851996 0x186c30f80150f7e 0x1f2c3e088c700a2 0x6c5fd87b904aa) (w 0xcc14780090586 0x95c0b840518016 0xa043c5406d851e 0x18341ad8239160a)) (q (w 0x19ac0108a310ac6 0x1f4c1f98c091142 0x11d414787e101ce 0x2403680150fae) (w 0x216161800b0066 0x2c01980e70011 0x116c1b0820e81bb 0x326412f411f8176)))) (q (q (q (w 0x6d408f815102fe 0x16bc329835b160a 0x19840108a310072 0x3743e98c090cd6) (w 0x1f5c23a80850796 0x1b400a828f0fc2 0x2c00d8bfb0012 0x61a042c0330586)) (q (w 0x9b430383030612 0xf1c21e820081bb 0x12e456286b50af2 0x244447b86170d46) (w 0x2dc411c41378c16 0x4dc46f82810606 0x37441988251a72 0xd6c1c08b05036a))) (q (q (w 0x5414780211462 0x2c019800900da 0x21417480510586 0x28c40da802a80a3) (w 0x1f3c16180dd0042 0x2c019828f109e 0x92a015c7e50012 0x6d40fd8287037e)) (q (w 0x2bc58288991222 0x845188d6106b6 0x20a4136802b01ce 0x1f943bf883b109e) (w 0x5426f80510f9e 0xcc004828f00da 0x1ef2015c2c30016 0x642028c7cb070a)))))) (q (q (q (q (q (w 0x47c0a8406d9606 0x126c25986610ca6 0xfcc1ad8b0500da 0x39c0108a310072) (w 0x240aa801b17f6 0xcc161800b051e 0xac04387d708ea 0x174c0f581cc8043)) (q (w 0x1f92036c28f03ee 0x7a426240218042 0x21607b80f305fa 0x21405d83eb023d) (w 0x47a057c2c3036a 0x13ec07b8ccb1242 0x81c05785d3047a 0x554147817708ea))) (q (q (w 0xba4161806d010e 0x83c0ce860a815f 0x21405d82cb021a 0x1b40158155036a) (w 0x2c0198009051e 0x154c0c040dd8586 0x30540d481a7041a 0xcc004828f01ba)) (q (w 0x1da206ec2c30016 0x3740ba8169020a 0x6c5fd82e9015e 0xac00681230012) (w 0x8401982c30016 0xd742da896a8013 0xac00d8bfb0012 0x18da004c00b0066)))) (q (q (q (w 0x6d46b4400b8a4e 0x860c580aa8037 0x99409a84470675 0x24639402b8952) (w 0x188430681f28067 0x1b1c66580790d5a 0x13f415b8047002a 0x1ee40198d09098e)) (q (w 0xc1408ce70f96 0x1cc416182550012 0x27dc1764079802e 0x23dc00a87bf02e6) (w 0x1244888653111a 0x2ec30b861b0c3e 0x1f043dc80890682 0xb0c12a800919ce))) (q (q (w 0x5ba057c0170e62 0x236c0b580050cc6 0xcc16180490176 0x3760048ce70006) (w 0x17a2073c00511b5 0x13c1a2828904e6 0x19ac15686210c1a 0x1ef40498c091142)) (q (w 0x2bc06e87bf01ce 0x954398807909be 0xc6738281002e 0x1f0c3a982c30f82) (w 0xcc3e587b90012 0x1b1c12d814a80f3 0x30c02889f71a5a 0x23dc00a87bf0176))))) (q (q (q (q (w 0x186c30f80dd02d6 0x9dc39888c70f8e 0xb0c00b87cf04aa 0x1ee43e580790012) (w 0x652028c0330f82 0xc2548109196e 0xd8c0aa80090586 0x1460288157013e)) (q (w 0xc94060810902f9 0x11c04c86d71542 0x63401182b704fa 0x16046848ce905d2) (w 0x33746738d411a0e 0x14400482c3098e 0xfa023c0170066 0x5f409c8195035a))) (q (q (w 0xfe254810916be 0x2ec69689f705f1 0x187c0448b0d11ee 0xfc39086b5064a) (w 0xa0402885811a0e 0xba406e80150006 0xb0c019800919ba 0xfe002896a8067)) (q (w 0x264019838519c6 0x33a4174802301ba 0x339c6a08d070b02 0x2400b804719ba) (w 0xb4096400980a2 0x24016872e8047 0x8e0048023002e 0x1d2019c0090949)))) (q (q (q (w 0x236c11c40478526 0x2fec0134051832e 0x2400b872f0e76 0x6c1f3407584ea) (w 0x5c674401b8496 0x19c023401780ea 0x157400b8033004e 0x231c2b98c08808f)) (q (w 0x2f4000866b0d2e 0x23c3e180930e1e 0x15fc1ef857d0b46 0x11c66b826d1a76) (w 0xcc00b80d90046 0x15fc09d87548067 0x31dc019801718e6 0x2424780338aba))) (q (q (w 0x8f40ed8196808f 0x9c0dc81ef03fa 0x11e00b804701b2 0x19e00b80090259) (w 0x104c00a4075804e 0x9bc05d80d316e6 0x65c0ed81fd0096 0x6e40238015040a)) (q (w 0x1d4033820b002e 0x2424740478066 0x19e01980270097 0x30143d789310161) (w 0x243cf874f0f4a 0x19c00a80330046 0x3640244067804e 0xcc00b804b00eb))))))) (q (q (q (q (q (q (w 0xe2c0a9404b80ce 0xe2c1dd841280f3 0xe403c80bb10be 0xcc3f2847519ba) (w 0x243d0804b002a 0xc146644079802e 0x18842e98bdb036a 0x19ac27d8cef1132)) (q (w 0x1edc604858711b2 0x1e7c3d28c051262 0x19c01180330012 0x11c03c826d0096) (w 0x24e581896a8113 0x64a04fc02319c5 0x31ac29881c517be 0x1454147802318b2))) (q (q (w 0x2f7a04fc033013e 0xa3c42f80930b16 0x16c08981528127 0x19ac17080bd0d06) (w 0x339c04c8a0f070a 0x9b400a80330126 0x22404f8401002e 0x11c033804b00f2)) (q (w 0xc8c1828d168133 0x16bc5ed8021054a 0x47433584d10c42 0x2dcc1c28c090b0e) (w 0x27c200809901a6 0x137c00b80090112 0x9b4025801500ce 0x1eca010c04700f2)))) (q (q (q (w 0x2f7a023c00900ea 0x153c33883390a62 0x1ecc011828f18b2 0x19c0238d070012) (w 0x8601080170066 0x846a040239b36 0x2404987a8808f 0xcc0108023008e)) (q (w 0x144c42f4021802e 0x12bc020885e8047 0x55401181691832 0x240108315002e) (w 0x5b407481748047 0x5c0048021062a 0x9c3b440098046 0x81c2898ac0802f))) (q (q (w 0xc04004402182ea 0x176c04782dc8047 0x11fc34b83ef05a6 0x22145278a6b0cce) (w 0x34043e987d90eae 0x1f5c3d081c10e22 0xed43f087330fca 0x1494293897f074e)) (q (w 0x244d28379046a 0x2401c81208067 0x9c3eb40338066 0xcfa019c033004f) (w 0x132c29c85670aca 0x1874446897b0c26 0x1ff432584fd0c36 0x201c405875f0ffe))))) (q (q (q (q (w 0xde411a8527199a 0x23c5c340398012 0x1a341b48959002a 0x10627e8a4f14d6) (w 0x54130808f1111 0x178404880fb0c02 0x26943d9874504e2 0x159418840478012)) (q (w 0x223416e83e50c26 0x186c04785d112b2 0x24432580150c2e 0x20743b387190bb2) (w 0x70402087a90e76 0x176c06b40418012 0x14f404786971036 0x124420082610306))) (q (q (w 0x7c3a488290c02 0x11c01c80410f6e 0x149c29283a7076a 0xde44bf81c1046a) (w 0xe60048033134a 0xba4020c0010c95 0x200c410804b8e3e 0xe43d788451056)) (q (w 0x25fc1da81c1008e 0x269428583790a4a 0x3b201cc0090066 0x2404583b5032e) (w 0xb7402d8120808f 0x1c5432586170ba2 0x35843d287370ebe 0x52023c009008e)))) (q (q (q (w 0xd841b4846d085e 0x19e27e88ad110a 0x1d141388091102d 0x1d600487b3014a) (w 0x123c17480410291 0x325a020c0090a16 0xe9c020801508ea 0x100429384d303be)) (q (w 0x35a020c00900ce 0x6d400a836901f2 0x16407d8d8d0256 0x1043db801f0e92) (w 0x2403a89a512fe 0x2114415804a8083 0x1d46cd80410f5e 0x704315818f008e))) (q (q (w 0x142c4bf85e50b06 0x2401c8033134a 0x2c72019c07d0046 0x3bc25482650a36) (w 0x240878335187a 0x10611580088073 0x22023c2170011 0x45c004404b934a)) (q (w 0x19e087800880b3 0x2203ac1150011 0x41c00440798626 0x22e18c80088113) (w 0x22048c3170011 0xc740044093866a 0x27e01182028133 0x22057c2950011)))))) (q (q (q (q (q (w 0xccc00440b18362 0x3061e88008817b 0x2206bcaf30011 0x2c6400440d983be) (w 0x3a64e8800881bb 0x22076ca8b0011 0x79c00440f392fe 0x3e6219800881ef)) (q (w 0x22081c0230205 0x84c00441059962 0x4264308008820f 0x22086c21b0011) (w 0x262c004410f825e 0x4562e780088227 0x2208bc2bb0011 0x51c004411d8d86))) (q (q (w 0x4864ce8008823f 0x22095c22f0011 0x22d4004412f9552 0x4de10f8008826b) (w 0x2209cc2350011 0x2334004413f8b6e 0x25604a8008828f 0x22077c0ef0011)) (q (w 0x1784004414b8846 0x55e597800882a3 0x220b7c02305b1 0x17ac004417391d6) (w 0x5e62af800882eb 0x220bec2410011 0x9740044181868e 0x6361168008830f)))) (q (q (q (w 0x22094c1290011 0x7c00440b38166 0x6464778008803f 0x220cac99b0011) (w 0x74c004419d9386 0x69613380088343 0x220d3c0230785 0x44400441af8506)) (q (w 0x6c625f80088223 0x22009c0130011 0x25140044007800e 0x6fe61e80088367) (w 0x2208cc0230231 0x29400441c38386 0x7160e38008814b 0xba004c1250011))) (q (q (w 0x161410e40238046 0x4960198036805f 0x9945be836d0b2d 0x24c07784a9121a) (w 0xcc09340ef80ce 0x164c07b4127800a 0x132446d805903fe 0xc09284c70432)) (q (w 0x2aec1a441c78066 0x126c422836908a2 0x23f4330819f027a 0x17441388d610caa) (w 0x29dc52285d50bae 0xda407a413d819e 0x1e943d8893109fa 0x543d987b70f5e))))) (q (q (q (q (w 0x91423a80a681eb 0x1cdc3a0874915fa 0x2902053c7450e52 0xe9c3e983f307de) (w 0x11d418f841305fe 0x33c07d801f0116 0xa0407a80a7027a 0x22a00fc0150006)) (q (w 0xbfc2b6831f01f6 0x20a43eb85d9019e 0xa0400f87a90e76 0xcc0e380150006) (w 0x7e09381a5024a 0xcc0e080ef01e5 0x702053c01f024a 0x29e053801f0072))) (q (q (w 0x7c05380f30381 0xdc0578002803f 0x7e019801f014f 0x1d409c858d022d) (w 0xce00f8379006e 0xa42077c269030d 0x140f6803d11b6 0xcc03a80ef098e)) (q (w 0x11d40044033803e 0x244c1f78a24807b 0x4dc18f80b91592 0x37c00480f70176) (w 0xcc07a88db021a 0x1d4077803d0006 0x2600f81af002a 0x21e413d81370261)))) (q (q (q (w 0x17643fe8369104a 0x1ea441088290fae 0x6bc00a80330012 0x1fc0a74009803e) (w 0x7c03a800902aa 0x7e0b7847a8013 0x22019c1a11681 0x840b4400980fa)) (q (w 0x644076802e8043 0x4640358d60805f 0xf6067860d089a 0xa012c0250fc9) (w 0x348c07c406b823e 0x2c446d407d82ca 0x2c60a8807f80d6 0x2e60ba819107b1))) (q (q (w 0x30aa06fc07f0385 0x66415c8051008a 0x10400980df07b2 0x1fc058802f00d6) (w 0x2e404c402f8012 0x1ae05d8a1a8083 0xbc02c896b0011 0x1142c680d8805f)) (q (w 0x12c059808b11b6 0x6e4102829301d2 0x8dc6178009005e 0x3a40c480b300fa) (w 0x8140dc82930096 0x29a025c009005e 0xbc102804b051e 0x4ac4b5402f8012))))))))) (q (q (q (q (q (q (q (q (w 0x5e2025c02f0012 0x12c0d681110026 0x64a004c02f0012 0x26e43d04013808e) (w 0x545c683ef0e66 0x12e0098036805f 0x332412486a502b5 0xa6404c407d84da)) (q (w 0x4410404b8096 0x31401a81031056 0x222463681bd0376 0xba4463886f12de) (w 0x6004826d0316 0xd629f8c050f51 0x1fe1138b55034d 0x22e14282e3058d))) (q (q (w 0x1eda015c0930055 0x17e3d5874f00be 0x10203bc0c500ed 0x12c01b80130352) (w 0x3fc19482528083 0x2654408870d0146 0xed40fc81bf11ce 0xd2025c7ab169a)) (q (w 0xd63d987b709fa 0x12c4ab805f10dd 0xa7401d8697006a 0x117201ac7b30f56) (w 0x164267404b813a 0x2c28f405f86f2 0x7e400082e30652 0x1f44638bdb04da)))) (q (q (q (w 0x2442087dd0e3e 0x175c2fb897b0a16 0xf52000c5d10c2e 0x1534017845d04da) (w 0x40de81450496 0x17c033800902c6 0x175432a80cf06f2 0x5453b85d70bee)) (q (w 0x9aa005c04101f6 0x9b4027808b00ee 0x31b43ff875f17b6 0x1bc03482f5171a) (w 0x24042fb86170016 0x29dc2ea85d70ba2 0x17c07d8009002a 0xd7c233400b8082))) (q (q (w 0x15c57a86ff0176 0x13e00487e104e2 0xd84027826d0eb1 0xe9c2488b8907a6) (w 0x92c12681f90a4a 0x23f40998001037a 0x23c0a085d70bee 0x3ec0048a310016)) (q (w 0x10402f805900ce 0x164334400186f2 0x55a000c0410002 0x142c1bc80350532) (w 0x243d9826d0f5e 0x2c0218b328017 0x24000872f0f42 0x62c05587568003))))) (q (q (q (q (w 0x600080368017 0x19a201ac46d05b5 0xddc230839d114a 0x2ec55684fb09ee) (w 0x23dc30d803501ca 0x2439988c70c3e 0x1cec57e8a0e806b 0x57401a8739009f)) (q (w 0x226447b824903f2 0x21bc30b861f036a 0x9b41228749118e 0x401b87330e8a) (w 0x6a01ac7370012 0x185c27d889912b2 0x6e13688c71abe 0xd601b80430069))) (q (q (w 0x231c30f88f7009d 0x1ce439982450e92 0xd40048745011e 0x148201ac0370086) (w 0x402027c3bb008e 0x424338405793fa 0x17e37f8101094e 0x1bd403bc15d0201)) (q (w 0x6c3a5840103f2 0x2405d80bf00be 0x15e41c683b28037 0x151c142888d155a) (w 0x25bc50d85d504da 0x137c00d814302c6 0x2ec03b401b8012 0x8844b781f90e06)))) (q (q (q (w 0x6c427826d0e96 0x1e40b9401b8012 0x18da02fc9fd02ba 0x23b4014822500fe) (w 0x40405d896b1022 0x20ec16b869700be 0xb8c4cc826d0efe 0x6c13882e905ca)) (q (w 0x6e004850b09be 0x1bc407d80bb00ad 0x358411088891892 0xd4004801b1712) (w 0xeca00dc001006e 0x213c2bc857708f2 0x25bc4638547050a 0x175444680cf170a))) (q (q (w 0x1de59b85d10c2e 0x204411280651051 0x9c4174826d17b6 0x174430b8077199a) (w 0x540678b3702c6 0xd400084df0036 0x1644b5401b8012 0x2ec05f86ed00ae)) (q (w 0x126c20c87d680b3 0x1744330875901ae 0x1f4c01a80590286 0x401b801b0fc2) (w 0x1961f98a0e80b3 0x2cdc2e886610fae 0x6c3f28059002a 0x11d43fe401b806a)))))) (q (q (q (q (q (w 0x5430d80cf0106 0x202c6b0808f068a 0x6c0378b8d1712 0xda00dc009006a) (w 0x6e00d80358086 0x25ac2f78029013d 0x76417782250b3e 0x32144b788ed1022)) (q (w 0x142c02f80e50176 0x1ea2014c00904da 0x19ac014801501fa 0x46c3d9826d05ae) (w 0x1edc3d087ab0e9e 0x2459980090f4a 0x6c00080370e5e 0x126c06b4001806a))) (q (q (w 0x1004065896b0832 0x9641c083648037 0x15c00581490912 0xe9c07d85af037e) (w 0x256c514866b003a 0x117c5138c0912ba 0x60c213801b08da 0x5426f80090802)) (q (w 0x35c2c5804e8017 0x1f4c00587d68037 0x57c04788db02ae 0x2e00d8009002a) (w 0x28a41d380fb070d 0x76200806f12b6 0x11d43f288db02e5 0x762298009003a)))) (q (q (q (w 0x1f4c014c8db02ad 0xe407940358012 0x7c40638a0a8073 0x1024114829704b2) (w 0x2dc507849f093a 0x414087404f88ea 0x19ac3108bdb063e 0xd40318069009e)) (q (w 0x1ffc3af87d31016 0xe40a48009003a 0xad401487d6803b 0x2c00d8009003a) (w 0x2e00d86710002 0x2e005801b0cd1 0x4005801b002d 0x7601d866a8017))) (q (q (w 0x145a005c00b006d 0x20ca014cb99123a 0xd626884d31102 0x6000802d0015) (w 0x5540e080670055 0x41a000c001001a 0x2e004814f00e6 0x41c0bf8073121d)) (q (w 0x242015c0090016 0x53a016c19d16ba 0x13e039815300ba 0x3a02bc1b10fc1) (w 0x1d4020400f80f6 0x4ec42f40418002 0x1040008129006e 0xb646d802c80b3))))) (q (q (q (q (w 0x4004808f0036 0x64c0ce405d806e 0x17409d805f91b6 0x19c202ec0370002) (w 0xdc02e826d0036 0x37200dc0590012 0x2f6c124831f03f2 0x6a01bc6210b5e)) (q (w 0x15a00dc00100ea 0x5540a78c190042 0x6c00080750082 0x31b41fd86f08003) (w 0x8600281068037 0xda402540418012 0x16cc007814e8097 0x584374400f82aa))) (q (q (w 0x16650d8c930f52 0x274a02ec0db02e1 0x402e80db0432 0xf4599814280bb) (w 0xd8422d865b0bb6 0x2fec050820f036a 0x540008009051e 0x1ecc5b081aa807b)) (q (w 0xb141c2874505ea 0x2e4c1e5828d047e 0x544078b75007a 0xf65c9800900ba) (w 0x1763968d4d0f01 0x1a6000818112d5 0x1ce39d81f50709 0x22240fc80fb0229)))) (q (q (q (w 0x254039806f0e96 0x1de004826d0002 0x5f40e2806f18f1 0x24136807709da) (w 0x210203bc001012a 0x209437f88170336 0x1dc052874505ea 0x2540048b93004e)) (q (w 0x9e01e80690002 0xf637882e70f49 0x9b4427816b0f65 0x1bc5cc896f0baa) (w 0x1bea03bc0010012 0x240400482e70096 0x1eba025c9d90caa 0x12c3d486e902c2))) (q (q (w 0x12e0048b990baa 0x1bb43ee81590049 0xa041e582c8804b 0x2fc01380798006) (w 0x1ccc5a785d51202 0x2437687d30f42 0x1ac247407b9726 0xf2c00180490502)) (q (w 0x1ae000800900de 0x201c03ec5331375 0x1bc43d280bf00ff 0x1da035c00900d6) (w 0x1fc3d240838796 0x1ac40780830de2 0x1ec5c98009004e 0x1fe06d848280d7))))))) (q (q (q (q (q (q (w 0x245cc892300f1 0x2ec10c8bc080f3 0x1ac263840500f2 0x123c5c98001004e) (w 0x3ec03f40798002 0x31b401e80bf15ea 0x403c86f10f4a 0x1ac03d8b930012)) (q (w 0x64140805880f3 0x54004806f0096 0x18c075404b901e 0x6c0d5860b1222) (w 0x1e94636803d0656 0x12c3ff875f0de2 0x1ac03c8015101e 0x1ec5c980270012))) (q (q (w 0x2403980a48037 0xb9c39b8b930002 0x6c370807b0e5e 0x203c03e8744807b) (w 0x6c370872f007a 0x240138b9300f6 0x61200dc027014e 0x1d411984830502)) (q (w 0x2940bd828c804f 0x1f94240800d0fa6 0x41e586ed0fae 0x224121403d8f42) (w 0x2d4032404b82d2 0x9402587e50fae 0x546ac83cb0fca 0x2400d8001007a)))) (q (q (q (w 0x15c1d640258f42 0x16603a814a807b 0x2bc00d811d10bd 0x4ba031c001004a) (w 0x18c053406b8936 0x320c02f4025804a 0x400d805f8432 0x1ce0bb820680c7)) (q (w 0x21f416086110f6d 0x2af443d8437071a 0x340c20083850996 0x25ec30b889904da) (w 0x231c30f88f70c3a 0x20a443c85c680f3 0x243d48b691042 0x402f407b8002))) (q (q (w 0xf5400f884e80bf 0xb1403c87b30dfe 0x1cc004823f0002 0x940048069047e) (w 0x18c00a83cb0a16 0x18e061807c803f 0x4ba039c6f50f52 0x8c43198ac3074e)) (q (w 0x126c1e68437071a 0x23e45378c09157a 0x256413684530802 0xd430f88f70c2e) (w 0x34463861d12f6 0x14e029807c806b 0x3400086f50f52 0x14c3d240798012))))) (q (q (q (q (w 0x137c03c80350de2 0x7c00480250036 0x4052800d0796 0x9c0de803480a7) (w 0x131c03d82c5025a 0x185c30d891100a6 0x400680a5118e 0x7c00480250036)) (q (w 0x18c3d240278796 0xd603983850de2 0x20cc01c80970e45 0x209437f824f109e) (w 0x12c5ba80350f66 0x7c1e58027002a 0x7e012801b0012 0x1d406e85090c51))) (q (q (w 0x942c98120804b 0xc0bc84350992 0x217c06080a6804b 0x400f801b00ea) (w 0x6c00081b68037 0x130c1ba820e803f 0x254004828f0856 0x236a013c00107c2)) (q (w 0x41478027095a 0xd6021801a804f 0x25400480f1048d 0x10e000801b07c2) (w 0x13f424086ad0af5 0x1f743f280bf0046 0x1ccc37687a10fae 0xf8404a83cb0012)))) (q (q (q (w 0xb22011c0010036 0x8644888bc10176 0xc30b8281091e 0xf2c0048023118e) (w 0x400d83e1012a 0x29402184c7080a 0x62011c001006a 0x5400cc00511b6)) (q (w 0x2e4c00d8023006a 0x2403a80208047 0x6c01180270043 0x10e0738002806b) (w 0x17400440538036 0xd40118081006a 0x14c00d801f002a 0xd604085be803f))) (q (q (w 0x6c1f080950095 0x6e00f80230002 0x1d8200fc06f0305 0x1da424d8669072e) (w 0x9b44bc40238176 0x1f5c5b482b5104a 0x1bc636404b8e76 0x268a029c5b912de)) (q (w 0xf544208b37110e 0x60a02ec74505ea 0x2e343e9802f083a 0xb8c311402f8012) (w 0x321448d818f0446 0x33c59b81dd1192 0x201c5b0883300ba 0x1d143f082f50eee)))))) (q (q (q (q (q (w 0x107a02ec0090002 0x320c00485fd0046 0x42a011c0010432 0x294011835f090a) (w 0x8e00d80010432 0x35841748c7d1909 0x12c017826d00a6 0xbe00a8009019e)) (q (w 0x1d143a4847512f9 0x1ccc122873b0e82 0x1f9401487dc8097 0xbc02e40298fa6) (w 0x30141c4402f802a 0x1e943d78b3304da 0x1e843d487b70f66 0x14c017804a80a7))) (q (q (w 0x240348023002a 0xb3c02840238a16 0x142c0008023000a 0x63403480168047) (w 0x202a00bc0010046 0xb2a011cc7d190a 0x185c037891118da 0x8c17488c712de)) (q (w 0x13f42fd402384da 0xba463e402f8fc2 0x1f5c06680168097 0x17600080a080a3) (w 0x1b402e80e10109 0x6c00480270246 0x400b800d02aa 0x14fc1e482de804f)))) (q (q (q (w 0x1824238897b17c6 0xb2c45e84f106ce 0x2b45b488790cf6 0xba4136881d004e) (w 0x234067805102ce 0x784043831511ae 0x9e004801703aa 0x92c352803100e1)) (q (w 0x34406483690b5e 0x332c45e88af0d5a 0x9b423a81bd09fa 0x2fec39d8741048a) (w 0x75401387290e66 0x234000800903c2 0x5c043831511ae 0x40098006804f))) (q (q (w 0x1e00b81c1004e 0x18da009c01f0011 0xb8c11285110d2e 0x2e1447688110076) (w 0x1f4a00bc26d019e 0x8643ac8013000a 0x1343e9401f8002 0x33c23a8a27004f)) (q (w 0x1f94004801f002a 0x358200fc7d70fc2 0x4c50288db000a 0x12410c826d0176) (w 0xa040008009014a 0x1dfc03780168063 0x264c1748d611076 0xc140826d140a))))) (q (q (q (q (w 0x9c403b4017819e 0x2426f8017100e 0xc400a8019019e 0x12400a40178006) (w 0x9b450280bb019e 0xa0400b88250bb2 0x7c00080090006 0x7407e4017800e)) (q (w 0x1ecc13687ab1666 0x42478015007e 0x1ea43d080090f6e 0x9b45024017802e) (w 0x764938b988033 0x410c80130fc1 0x181a00fc7d7004e 0x240098d6118da))) (q (q (w 0x740258a1a8027 0x17642e6401d80de 0x29400988791052 0xa0426485630432) (w 0x131c0008233003e 0x39c00b80070012 0x5c26380010466 0x1340144013800e)) (q (w 0x7e06780090fae 0xc140801d100d 0x10c06780090046 0x1c0098015003e) (w 0x5c0294013802e 0x4c24780150012 0x1c02140138002 0x2ec00c40138026)))) (q (q (q (w 0x400480490e8a 0xe0c0e840178e5e 0x1a8c5078ccb0af2 0x244413682630cc6) (w 0x28144de816b1232 0x137c00080090592 0xe143a2401988ea 0x7623a80090e6e)) (q (w 0x5400e80050cd1 0x1d12002c281002e 0x143a081bd0c0e 0x1cbc00480030502) (w 0x1d241228733000e 0x29a002c0130e76 0x3ca002c005000e 0x19c25481d700aa))) (q (q (w 0x1c0e080090126 0x1aa002c00511ae 0x19ac15084b7074e 0x1e13680370c92) (w 0x1943e98c991989 0x1b2400a80410816 0x6cc0bf80d5191a 0x1f8402b8075029e)) (q (w 0x243eb87df0fca 0x13d2009c0050036 0x51c61585070566 0x6d402284550cb6) (w 0x255c1ec88db006e 0x53c18f80bd00b6 0x1d40008135029a 0xe8a00bc00904da)))))))) (q (q (q (q (w 0x7600d800101aa 0x1a5c4118a070541 0x9b401b80070c92 0x180c05d8a04800f) (w 0x16c03081b30d8a 0x9b40018281000e 0x1e9449a8a0e800f 0x1c3fe86cd1016)) (q (w 0x2400b817f1592 0x4c0bc80030036 0x1400e801500d2 0x1b641578344802f) (w 0x2ec0a6817f191a 0x201c3bb884f0032 0x9c441288330e46 0x2401c80170f66))) (q (q (w 0xc140801b01c6 0x5403a80690026 0x140108005003a 0x13c338401380d2) (w 0xcc00740178226 0x5b4019802a801f 0x4c0aa800d032a 0x12009c069000a)) (q (w 0x10045f8401980be 0x19b43b0875100b6 0x5fc004804f029e 0x13c3b480150036) (w 0xf41368075003b 0x240bf8019002e 0x6600980050036 0x1f943e981bd005d)))) (q (q (q (w 0xb200fc7a10fba 0x8e00480750346 0x11c15e85950a45 0x4fc64183bb1606) (w 0x140008023023a 0x64004801f191a 0x11c0cb40198026 0x3540548011075e)) (q (w 0x6401a801b0002 0x2a008c0050026 0x1400d817f00ea 0x202c63689ae8017) (w 0x8ec12880f5000e 0xc0128281002a 0x140008ac9003e 0x2c6468013098e))) (q (q (w 0x4401080090022 0x29400b4003800a 0xcc00e40078002 0x24003803d04da) (w 0x554007800d0026 0x2fc2003c0050006 0x5b453a8ac90136 0x3c003828b191a)) (q (w 0xc0aa8087062a 0xe00980050012 0x1400180d300b1 0x1b0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h59 h61 h67 h73 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4107,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,Z2019,Z3560⟩,⟨Z341,Z1235,Z2242,Z3794⟩,⟨Z621,Z1447,Z2665,Z3937⟩,⟨Z814,Z1799,(R u63 (R u61 Z3139 61) 63),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4135 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1076,Z2068,Z3619⟩,⟨(R u1 Z414 1),(R u18 Z1293 18),(R (R Z2354 u45 45) u62 62),Z3854⟩,⟨Z680,Z1501,(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z3324,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4154 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,(R u98 Z2145 98),Z3680⟩,⟨Z519,(R u82 Z1332 82),Z2512,Z3899⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2912,Z3975⟩,⟨Z938,(R u34 Z1906 34),Z3397,(R Z4056 u112 112)⟩⟩,⟨⟨Z310,Z1182,Z2211,Z3758⟩,⟨(R (R Z564 u67 67) u73 73),Z1394,Z2604,Z3919⟩,⟨Z784,Z1746,(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨(R u18 Z983 18),Z1958,Z3491,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4111,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1053,Z2028,Z3577⟩,⟨(R Z348 u67 67),Z1248,(R (R Z2275 u112 112) u124 124),Z3817⟩,⟨(R u109 Z648 109),(R u61 Z1465 61),(R (R Z2699 u120 120) u124 124),Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R u128 (R u126 Z3216 126) 128),Z4020⟩⟩,⟨⟨⟨Z194,(R (R Z4139 u112 112) u124 124),Z194,Z194⟩,(R u18 Z1087 18),Z2093,Z3635⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R u126 (R u109 Z2365 109) 126),Z3862⟩,⟨Z692,Z1514,Z2756,Z3961⟩,⟨(R u82 Z907 82),Z1856,Z3333,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3688⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),(R Z2538 u97 97),(R Z3903 u96 96)⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1666 1) 34),Z2922,(R Z3979 u124 124)⟩,⟨Z950,(R u34 Z1917 34),Z3437,Z4060⟩⟩,⟨⟨Z317,Z1189,(R (R Z2221 u111 111) u123 123),Z3763⟩,⟨Z585,Z1401,(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z789,Z1763,Z2981,(R Z4000 u112 112)⟩,⟨(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),Z3498,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z2041,Z3589⟩,⟨Z377,Z1265,(R u109 Z2320 109),Z3829⟩,⟨Z658,Z1481,(R u61 Z2709 61),(R Z3946 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),(R u126 Z3221 126),Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R u34 Z2119 34),Z3642⟩,⟨Z472,(R u82 Z1316 82),Z2453,Z3868⟩,⟨Z716,Z1534,(R u126 Z2788 126),Z3965⟩,⟨(R u82 Z914 82),(R u109 Z1886 109),Z3341,Z4045⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4165 u124 124),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1161,Z2166,Z3706⟩,⟨Z532,Z1370,(R u34 (R u18 Z2557 18) 34),(R Z3909 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1715 34),(R Z2936 u59 59),Z3984⟩,⟨(R Z966 u67 67),(R u98 Z1932 98),Z3460,(R Z4065 u96 96)⟩⟩,⟨⟨Z322,Z1196,Z2226,Z3771⟩,⟨Z610,Z1412,(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z793,Z1770,(R Z3015 u124 124),Z4006⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3525,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4121,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,(R (R Z2062 u112 112) u120 120),Z3615⟩,⟨Z402,(R Z1285 u73 73),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3833⟩,⟨(R Z665 u73 73),(R (R Z1497 u95 95) u125 125),Z2732,(R Z3952 u112 112)⟩,⟨(R u18 Z887 18),(R u98 Z1829 98),Z3317,(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R u34 Z2131 34),Z3661⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨Z722,(R u126 Z1546 126),(R (R Z2880 u55 55) u64 64),Z3970⟩,⟨Z924,Z1894,Z3375,(R Z4050 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1178 u119 119),(R (R Z2193 u47 47) u59 59),Z3722⟩,⟨Z557,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3914 u120 120)⟩,⟨Z780,(R u98 Z1736 98),Z2958,(R Z3988 u96 96)⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3465,(R Z4071 u96 96)⟩⟩,⟨⟨Z334,Z1202,Z2231,Z3787⟩,⟨Z617,Z1423,(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z797,Z1789,(R (R Z3094 u59 59) u64 64),(R Z4010 u120 120)⟩,⟨Z1023,Z2013,Z3542,(R Z4099 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4108,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1048,Z2020,Z3561⟩,⟨Z342,Z1236,Z2253,Z3800⟩,⟨(R Z643 u45 45),(R u61 Z1454 61),Z2670,(R Z3938 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1800 34),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4017⟩⟩,⟨⟨⟨Z184,(R Z4136 u112 112),Z184,Z184⟩,(R u18 Z1077 18),Z2080,Z3620⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),(R u126 (R u109 Z2361 109) 126),Z3858⟩,⟨Z681,Z1502,(R Z2751 u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z3325,Z4036⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,(R u98 Z2148 98),Z3683⟩,⟨Z522,Z1341,Z2513,Z3900⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u61 Z2917 61),Z3976⟩,⟨Z940,(R u34 Z1910 34),Z3399,Z4057⟩⟩,⟨⟨Z314,Z1184,(R (R Z2217 u111 111) u123 123),Z3760⟩,⟨Z565,Z1395,(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨Z785,Z1751,Z2965,Z3995⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),Z3493,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4112 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,Z2031,Z3578⟩,⟨(R Z349 u67 67),Z1251,(R u109 Z2307 109),Z3823⟩,⟨Z652,(R u61 Z1466 61),Z2700,Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u128 (R u126 Z3217 126) 128),Z4022⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4141,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1088 18),(R u109 Z2096 109),Z3637⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),(R u126 Z2374 126),Z3863⟩,⟨Z694,(R Z1525 u62 62),Z2757,Z3962⟩,⟨(R u82 Z909 82),(R Z1877 u45 45),Z3335,Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4160 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3690⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),(R Z2539 u97 97),Z3904⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),(R u61 Z2929 61),Z3981⟩,⟨Z952,(R u34 Z1918 34),Z3439,(R Z4061 u120 120)⟩⟩,⟨⟨Z318,Z1190,(R (R Z2222 u111 111) u123 123),Z3764⟩,⟨Z588,Z1404,Z2623,Z3924⟩,⟨Z790,Z1766,(R Z2990 u62 62),Z4002⟩,⟨(R u82 Z999 82),Z1985,Z3500,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2044,Z3602⟩,⟨Z378,Z1268,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3830⟩,⟨(R u109 Z659 109),Z1490,(R u61 Z2717 61),Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R u126 Z3222 126),Z4027⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4145 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),(R u34 Z2122 34),Z3644⟩,⟨(R Z483 u2 2),(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3869⟩,⟨Z718,(R u126 Z1535 126),(R u126 Z2799 126),(R Z3966 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),Z3352,(R Z4046 u120 120)⟩⟩,⟨⟨Z275,Z1167,Z2170,Z3716⟩,⟨Z544,Z1375,(R u34 (R u18 Z2560 18) 34),Z3910⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1723 34),Z2946,Z3985⟩,⟨(R Z967 u67 67),(R u98 Z1936 98),Z3462,(R Z4067 u96 96)⟩⟩,⟨⟨Z328,Z1197,Z2228,Z3773⟩,⟨Z613,Z1413,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z794,Z1777,Z3091,Z4007⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3536,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4122 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1072,(R (R Z2063 u112 112) u120 120),Z3616⟩,⟨Z404,(R Z1286 u73 73),Z2329,Z3847⟩,⟨Z671,(R Z1498 u125 125),Z2736,Z3953⟩,⟨(R u18 Z891 18),(R u98 Z1836 98),Z3318,Z4031⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4149 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R u34 Z2132 34),Z3665⟩,⟨Z512,(R u82 Z1328 82),Z2488,Z3895⟩,⟨Z724,(R Z1547 u96 96),(R (R Z2881 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨Z934,(R u109 Z1898 109),Z3380,Z4051⟩⟩,⟨⟨Z300,(R (R Z1179 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3724⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1391 u123 123),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨Z781,(R u98 Z1737 98),(R (R Z2959 u123 123) u125 125),Z3989⟩,⟨(R u18 Z973 18),(R u98 Z1943 98),Z3467,(R Z4072 u96 96)⟩⟩,⟨⟨Z335,Z1211,Z2233,Z3789⟩,⟨Z618,Z1428,Z2647,Z3934⟩,⟨Z804,(R (R Z1794 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),Z4011⟩,⟨Z1025,Z2014,Z3543,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4109,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1051,Z2021,Z3572⟩,⟨Z346,Z1239,Z2258,Z3813⟩,⟨Z646,(R u61 Z1456 61),Z2671,Z3940⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1802 34),(R u128 (R u126 Z3214 126) 128),Z4018⟩⟩,⟨⟨⟨Z185,(R (R Z4137 u112 112) u120 120),Z185,Z185⟩,(R u18 Z1081 18),(R Z2089 u45 45),Z3632⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),(R u109 Z2362 109),Z3860⟩,⟨Z690,Z1503,(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u82 Z903 82),Z1850,Z3327,Z4038⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4156 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,(R u98 Z2151 98),Z3684⟩,⟨Z524,Z1349,Z2525,Z3901⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u61 Z2918 61),(R Z3977 u120 120)⟩,⟨Z941,(R u34 Z1911 34),Z3420,Z4058⟩⟩,⟨⟨Z315,Z1186,(R (R Z2219 u111 111) u123 123),Z3761⟩,⟨Z572,Z1399,(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z786,Z1752,Z2968,Z3996⟩,⟨(R u18 Z986 18),(R (R Z1982 u47 47) u55 55),Z3495,(R (R Z4077 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4115 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z2033,Z3579⟩,⟨Z353,Z1260,(R u109 Z2309 109),Z3826⟩,⟨(R u109 Z653 109),(R u61 Z1467 61),(R u61 Z2705 61),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R u128 (R u126 Z3218 126) 128),Z4023⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4142,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1089 18),(R u109 Z2102 109),Z3639⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u126 Z2375 126),Z3864⟩,⟨Z695,Z1532,(R Z2778 u62 62),Z3963⟩,⟨(R u82 Z910 82),(R u109 Z1880 109),Z3337,Z4043⟩⟩,⟨⟨⟨Z255,(R Z4162 u120 120),Z255,Z255⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3691⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2541,Z3906⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u61 Z2931 61),Z3982⟩,⟨Z961,(R u34 Z1922 34),Z3445,Z4062⟩⟩,⟨⟨Z319,Z1191,Z2223,Z3765⟩,⟨Z590,Z1406,Z2624,(R Z3925 u96 96)⟩,⟨Z791,Z1768,(R u126 Z2997 126),Z4003⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3506,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R Z2059 u112 112),Z3613⟩,⟨Z400,Z1274,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3831⟩,⟨(R u109 Z660 109),(R (R Z1495 u95 95) u125 125),(R u61 Z2718 61),Z3949⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R u126 Z3223 126),Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4146 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3649⟩,⟨Z497,(R u82 Z1322 82),(R (R Z2458 u47 47) u64 64),Z3872⟩,⟨Z720,(R u126 Z1536 126),(R Z2802 u120 120),Z3967⟩,⟨Z917,(R u109 Z1892 109),Z3353,Z4047⟩⟩,⟨⟨Z287,(R Z1176 u95 95),Z2179,Z3719⟩,⟨Z545,Z1381,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2947,Z3986⟩,⟨Z970,(R u98 Z1937 98),Z3463,(R Z4068 u96 96)⟩⟩,⟨⟨Z329,Z1199,Z2229,Z3774⟩,⟨Z615,Z1415,(R Z2644 u123 123),(R Z3931 u112 112)⟩,⟨Z795,Z1778,(R (R Z3092 u59 59) u64 64),Z4008⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3539,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4133 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,Z2064,Z3617⟩,⟨Z405,Z1288,Z2342,Z3848⟩,⟨Z677,(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z3319,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4150 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),(R u34 Z2134 34),Z3668⟩,⟨Z513,(R u82 Z1329 82),Z2499,Z3896⟩,⟨Z735,Z1617,(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨Z935,(R Z1901 u97 97),Z3384,Z4053⟩⟩,⟨⟨Z308,(R (R Z1180 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3745⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z3916 u124 124)⟩,⟨Z782,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3488,(R Z4073 u96 96)⟩⟩,⟨⟨Z336,Z1214,Z2235,Z3791⟩,⟨Z619,(R (R Z1442 u96 96) u124 124),Z2652,Z3935⟩,⟨Z805,(R (R Z1795 u67 67) u97 97),(R u63 (R u61 Z3135 61) 63),Z4012⟩,⟨Z1027,Z2016,Z3553,(R Z4105 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4110 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1052,Z2025,Z3575⟩,⟨(R Z347 u67 67),Z1247,(R (R Z2270 u112 112) u124 124),Z3816⟩,⟨Z647,(R u61 Z1457 61),Z2683,Z3941⟩,⟨Z830,(R u34 Z1803 34),(R u128 (R u126 Z3215 126) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z187,(R Z4138 u112 112),Z187,Z187⟩,(R u18 Z1083 18),(R u109 Z2091 109),Z3633⟩,⟨(R u1 Z421 1),(R u18 Z1302 18),(R u126 (R u109 Z2363 109) 126),Z3861⟩,⟨Z691,Z1512,Z2753,(R Z3959 u124 124)⟩,⟨(R u82 Z906 82),Z1852,Z3328,Z4039⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4158 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3686⟩,⟨Z525,(R (R Z1363 u31 31) u59 59),(R Z2537 u97 97),Z3902⟩,⟨Z751,(R u34 (R u1 Z1663 1) 34),(R u61 Z2919 61),Z3978⟩,⟨Z948,(R u34 Z1916 34),Z3434,Z4059⟩⟩,⟨⟨Z316,Z1187,(R Z2220 u123 123),Z3762⟩,⟨Z574,Z1400,(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z787,Z1754,Z2969,(R Z3999 u112 112)⟩,⟨(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z3496,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4116,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,Z1059,Z2034,Z3582⟩,⟨Z362,Z1262,(R u109 Z2311 109),Z3828⟩,⟨(R u109 Z654 109),(R Z1468 u31 31),(R u61 Z2708 61),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),(R u128 (R u126 Z3219 126) 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4143,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R (R Z2114 u73 73) u97 97),Z3641⟩,⟨Z471,(R u18 Z1308 18),Z2446,Z3866⟩,⟨Z703,(R u126 Z1533 126),(R u126 Z2787 126),Z3964⟩,⟨(R u82 Z912 82),Z1881,Z3339,Z4044⟩⟩,⟨⟨⟨Z262,(R (R Z4163 u120 120) u124 124),Z262,Z262⟩,Z1158,(R u98 Z2161 98),Z3697⟩,⟨Z531,Z1369,(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1714 34),Z2932,Z3983⟩,⟨(R Z964 u67 67),(R u34 Z1923 34),Z3452,(R Z4063 u124 124)⟩⟩,⟨⟨Z320,Z1192,Z2224,Z3769⟩,⟨Z608,Z1407,Z2636,Z3926⟩,⟨Z792,Z1769,(R u126 Z2998 126),Z4004⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),Z3517,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4120 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,(R (R Z2061 u112 112) u120 120),Z3614⟩,⟨Z401,(R Z1282 u73 73),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3832⟩,⟨(R u109 Z664 109),(R (R Z1496 u95 95) u125 125),(R u61 Z2720 61),Z3950⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R u126 (R Z3228 u125 125) 126),Z4029⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u34 Z2128 34),Z3651⟩,⟨Z498,(R u82 Z1323 82),(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z721,(R u126 Z1545 126),Z2878,Z3969⟩,⟨Z922,(R u109 Z1893 109),Z3359,(R Z4048 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3721⟩,⟨Z548,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z779,(R u98 Z1735 98),Z2948,(R Z3987 u96 96)⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3464,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z330,Z1200,Z2230,Z3784⟩,⟨Z616,Z1418,(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨Z796,Z1780,(R (R Z3093 u59 59) u64 64),(R Z4009 u120 120)⟩,⟨(R u82 Z1012 82),Z2011,Z3540,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4134 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1075,Z2067,Z3618⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2344,Z3849⟩,⟨Z679,Z1500,(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z3321,Z4034⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4153,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3670⟩,⟨Z518,(R u82 Z1331 82),Z2511,Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨Z936,Z1905,Z3395,Z4054⟩⟩,⟨⟨Z309,(R (R Z1181 u95 95) u119 119),Z2200,Z3756⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1393 u95 95) u123 123),Z2594,Z3918⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨(R u18 Z982 18),Z1955,Z3489,(R Z4074 u96 96)⟩⟩,⟨⟨Z340,(R (R Z1234 u96 96) u120 120),Z2240,Z3792⟩,⟨Z620,(R (R Z1446 u96 96) u124 124),Z2664,(R Z3936 u120 120)⟩,⟨Z808,(R (R Z1796 u67 67) u97 97),(R u63 (R u61 Z3137 61) 63),(R Z4013 u124 124)⟩,⟨Z1038,Z2017,Z3559,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
