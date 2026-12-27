import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136352327729216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 133604958691475) (lf 3326217)) (node (lf 11745222795) (lf 7852171315) (lf 121510733439179) (lf 3342667)) (node (lf 14563877013) (lf 846779546229620890) (lf 136905372803241) (lf 85771570872336)) (node (lf 1384611) (lf 14430052551) (lf 2007157) (lf 12482723875))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 11879702699) (lf 16443416787) (lf 3522847)) (node (lf 3422773267) (lf 1396146674501730326) (lf 6241820701) (lf 3375457)) (node (lf 120407060603027) (lf 103916399599773) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 11342766215) (lf 15638143177) (lf 139104933028053) (lf 16643981347))) (node (node (node (lf 1006739467) (lf 16912449637) (lf 1006739467) (lf 1006739467)) (lf 62126769446929) (lf 119311441649815) (lf 3162419)) (node (lf 117108525703317) (lf 31339772715033) (lf 2883672) (lf 3309933)) (node (lf 103914386186389) (lf 1532063) (lf 139104396091597) (lf 95667980976156)) (node (lf 12416524455) (lf 7315628109) (lf 136905574121688) (lf 138550143057966))) (node (node (lf 13624369291) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3375425)) (node (lf 100615985504407) (lf 136901614182553) (lf 15637995687) (lf 3375481)) (node (lf 12953313433) (lf 614467) (lf 16175145137) (lf 102265185058846)) (node (lf 129205167055019) (lf 1646737) (lf 139104060407996) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 15704342595) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 133605361344659) (lf 3178773)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 990912328639266970) (lf 3359063)) (node (lf 50029859676187) (lf 35738222026781) (lf 7315742819) (lf 100065222246416)) (node (lf 1482921) (lf 14430036103) (lf 68727329415221) (lf 1335363))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 16443482325) (lf 3260709)) (node (lf 10403111059) (lf 12416639143) (lf 139103053766869) (lf 3514795)) (node (lf 120407194820755) (lf 139101174472877) (lf 1941613) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 12175328511995280900106) (lf 9298276040563618513076) (lf 100067235512366))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 118761685827734) (lf 3359031)) (node (lf 30238650343447) (lf 66524816023605) (lf 16309379299) (lf 3244399)) (node (lf 157232243359758) (lf 864793395251757214) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 15637815465) (lf 13758980237) (lf 2072701) (lf 117659958689846))) (node (node (lf 1171471) (lf 133603213615283) (lf 136903762043033) (lf 3506497)) (node (lf 118209782161559) (lf 33539064487963) (lf 127558517047462) (lf 3506553)) (node (lf 105563720745104) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 119857371365406)) (node (lf 8633913990596238000266) (lf 131955087179920) (lf 3187075) (lf 131953878499386)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 1089990970954113170) (lf 3522841)) (node (lf 1187983) (lf 12685090997) (lf 120410617757850) (lf 3539287)) (node (lf 32437673615371) (lf 68723570860061) (lf 7181459499) (lf 117657408552976)) (node (lf 1876149) (lf 7047159881) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 48934106587159) (lf 3211559)) (node (lf 14161240211) (lf 100617327796375) (lf 139103053766813) (lf 3228003)) (node (lf 6862900449933387776138) (lf 7084401006900703232156) (lf 68726792233005) (lf 119856968712216)) (node (lf 7046766631) (lf 15772377291) (lf 2039929) (lf 117659421818926))) (node (node (node (lf 5033517067) (lf 138554572243056) (lf 5033517067) (lf 5033517067)) (lf 132504104607913) (lf 5973401673) (lf 3522871)) (node (lf 47830836371475) (lf 136901614297269) (lf 893029) (lf 3391859)) (node (lf 1302679) (lf 1441187618913452080) (lf 876591) (lf 131951865233436)) (node (lf 32438747504683) (lf 15906480269) (lf 1711436585662906428) (lf 128655075131446))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 977398781112287384) (lf 3195205)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 66528037642313) (lf 3375485)) (node (lf 417827) (lf 1745101) (lf 134706483716307) (lf 131951999451166)) (node (lf 3020251149) (lf 63227757748243) (lf 3285391) (lf 12885450816)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 3154468903) (lf 7852466261) (lf 3359007)) (node (lf 1812111379) (lf 9002857885867424759956) (lf 8389369947) (lf 3440987)) (node (lf 50031738707979) (lf 68723570810909) (lf 130307900137643) (lf 133050571571216)) (node (lf 30239724199943) (lf 15638012103) (lf 136905641320629) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605713) (lf 1540279456911376406) (lf 3309867)) (node (lf 10182981059645553156114) (lf 66524279136309) (lf 1135028616360984732) (lf 3309929)) (node (lf 51131384569877) (lf 1581231) (lf 132507057873069) (lf 133051108442136)) (node (lf 3825541129) (lf 1053962173263995018) (lf 1693419987324829752) (lf 128654538260526))) (node (node (lf 10403045515) (lf 1466419) (lf 8120901717) (lf 3440955)) (node (lf 47832447049751) (lf 136902151184565) (lf 1941733) (lf 3277173)) (node (lf 10671595673) (lf 12953559225) (lf 7584194609) (lf 10603487262)) (node (lf 90068884478223274941366282) (lf 13557612686) (lf 139104127525053) (lf 138550679928886))) (node (node (lf 9731956871) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3162439)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 16175145129) (lf 3506557)) (node (lf 1466531) (lf 1630279) (lf 134156727894226) (lf 11677319203)) (node (lf 7315365933) (lf 133605092925651) (lf 3449251) (lf 15369502784))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 133605361377491) (lf 3244303)) (node (lf 10671480967) (lf 4094107701) (lf 121510733439131) (lf 3162451)) (node (lf 7969822186296669536392) (lf 1548349) (lf 132506789159081) (lf 86871082516496)) (node (lf 1417379) (lf 1761479) (lf 68727597867123) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 14630559834) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 14295916693) (lf 3178789)) (node (lf 5570453523) (lf 1396146124410372118) (lf 8389369933) (lf 3408225)) (node (lf 102814874558603) (lf 139100906021037) (lf 129758144315562) (lf 10200834072)) (node (lf 12282355879) (lf 15638012041) (lf 139104933028021) (lf 16644333688))) (node (node (node (lf 1812045835) (lf 16913309820) (lf 1812045835) (lf 1812045835)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3277107)) (node (lf 117110136348821) (lf 66524279136297) (lf 23623073880) (lf 3342701)) (node (lf 8117414155484147122316) (lf 1499311) (lf 139104396091565) (lf 100066027552796)) (node (lf 15637749927) (lf 1679563) (lf 136905574121656) (lf 102266795671606))) (node (node (lf 13624500363) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3408193)) (node (lf 118208171548823) (lf 7084382990303170461848) (lf 15235342503) (lf 3408249)) (node (lf 10537345169) (lf 680003) (lf 132506990739632) (lf 105563719991326)) (node (lf 129204361715851) (lf 1974417) (lf 1139544861982818492) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 16107044931) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 981902380739747986) (lf 3277077)) (node (lf 1225005488064806924) (lf 12685058227) (lf 120960977617050) (lf 3408215)) (node (lf 50031738724379) (lf 68723839311931) (lf 7315742795) (lf 102264245534736)) (node (lf 1876137) (lf 1646665) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 16443416725) (lf 3309861)) (node (lf 12013723795) (lf 101717107859607) (lf 121510733455517) (lf 3539297)) (node (lf 120407194820747) (lf 139101174472861) (lf 68727060930667) (lf 105563317338136)) (node (lf 1384489) (lf 14698520779) (lf 9150688575524852891828) (lf 102266258800686))) (node (node (node (lf 5033287691) (lf 138554169589866) (lf 5033287691) (lf 5033287691)) (lf 132504104607919) (lf 118211594469526) (lf 3408183)) (node (lf 47830836387863) (lf 66524816023593) (lf 1089999767986790562) (lf 3285391)) (node (lf 157232243326990) (lf 1581121) (lf 9298240007367613317292) (lf 117658213859356)) (node (lf 15637881001) (lf 1810637) (lf 68727329366109) (lf 119858981978166))) (node (node (lf 17043571204107) (lf 133602810945683) (lf 136903762026649) (lf 3522881)) (node (lf 118208171532435) (lf 1414163272303001642) (lf 15570878630) (lf 3539321)) (node (lf 105563720712336) (lf 1679561) (lf 1666395641519816754) (lf 10604027934)) (node (lf 1417261) (lf 1728595) (lf 3195139) (lf 133053390143546)))) (node (node (node (node (lf 1006706695) (lf 119861129461846) (lf 1006706695) (lf 1006706695)) (lf 3288719403) (lf 5973385299) (lf 3244315)) (node (lf 11879456909) (lf 16443187381) (lf 1810525) (lf 3293529)) (node (lf 50029859659787) (lf 68723839311925) (lf 7181262891) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 7047028745) (lf 112434676557187076642734132) (lf 1876131))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 47834326425623) (lf 3309863)) (node (lf 14161436819) (lf 828762948696850582) (lf 139103053717661) (lf 3309923)) (node (lf 8043618172539877081226) (lf 9298023808193998979228) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 3825606697) (lf 14698504331) (lf 1693419988130267224) (lf 119858445107246))) (node (node (node (lf 9597722763) (lf 136355683172466) (lf 9597722763) (lf 9597722763)) (lf 132503030800529) (lf 8120901719) (lf 3211577)) (node (lf 47832446984211) (lf 136902151184567) (lf 958565) (lf 3424627)) (node (lf 87421577519247) (lf 175926223011896) (lf 201218144944174) (lf 133051376877596)) (node (lf 58827831877675) (lf 1663175) (lf 1711436585126035516) (lf 131953610063926))) (node (node (lf 25840603750407) (lf 6863008549520194945170) (lf 1117012018828214424) (lf 3260741)) (node (lf 118209782145159) (lf 12685107379) (lf 13282160193960214593576) (lf 3391869)) (node (lf 811043) (lf 1876173) (lf 134706483716275) (lf 133051511095326)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3293443) (lf 117660629778496)))) (node (node (node (node (lf 2617368583) (lf 131955757547606) (lf 2617368583) (lf 2617368583)) (lf 3154468879) (lf 7852433429) (lf 3408159)) (node (lf 3422724115) (lf 1499191) (lf 6241869853) (lf 3490139)) (node (lf 85232590957988797898440714) (lf 68723570745373) (lf 129207851638955) (lf 136349106503696)) (node (lf 10846892702916925472774) (lf 1777865) (lf 139104664576213) (lf 16107462768))) (node (node (node (lf 110511187435657) (lf 16242221170) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 1540278906820018198) (lf 3326251)) (node (lf 86321931657363) (lf 35737953558569) (lf 23623073880) (lf 3342697)) (node (lf 10478164998020038606868) (lf 1581215) (lf 139104127639757) (lf 136349643374616)) (node (lf 7046897705) (lf 1679437) (lf 136905641238745) (lf 131953073193006))) (node (node (lf 11476787339) (lf 32439284441139) (lf 8120901705) (lf 3506491)) (node (lf 47832446984199) (lf 136901614280857) (lf 2007269) (lf 3309941)) (node (lf 10671595665) (lf 1581245) (lf 7584161841) (lf 10940039198)) (node (lf 129204361732267) (lf 1974477) (lf 139104597410012) (lf 105565599039546))) (node (node (lf 10671497359) (lf 8929061901273685835922) (lf 1558296054712647706) (lf 3211591)) (node (lf 1253401) (lf 12550824107) (lf 16712016073) (lf 3539325)) (node (lf 1859747) (lf 1468213065706651654) (lf 134156727894194) (lf 11678277678)) (node (lf 11879686315) (lf 118211795902611) (lf 3514795) (lf 128655746220096))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 120410953375891) (lf 3457297)) (node (lf 11745222791) (lf 7852204085) (lf 121510733373595) (lf 3293523)) (node (lf 1269787) (lf 35738222026805) (lf 9150666052578913616040) (lf 10939924496)) (node (lf 1482915) (lf 14430036103) (lf 66528306159669) (lf 12885426211))) (node (node (node (lf 9597689991) (lf 15369715802) (lf 9597689991) (lf 9597689991)) (lf 11745452199) (lf 14832836821) (lf 3195173)) (node (lf 12013707411) (lf 12416639155) (lf 6241755165) (lf 3440993)) (node (lf 120407060603019) (lf 139100906021021) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 11745419399) (lf 1663051) (lf 136905641074869) (lf 16912449571))) (node (node (node (lf 2885787659) (lf 131957099724906) (lf 2885787659) (lf 2885787659)) (lf 97318524526737) (lf 118761685926086) (lf 3309875)) (node (lf 1237015) (lf 66524279136281) (lf 1859683) (lf 3162479)) (node (lf 1302559) (lf 1499295) (lf 132507057627309) (lf 102265050841116)) (node (lf 12416589993) (lf 14832738507) (lf 136905573990584) (lf 105565330604086))) (node (node (lf 42333143965709) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3440961)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 15571108038) (lf 3424633)) (node (lf 12953297049) (lf 811075) (lf 1990771) (lf 10603749406)) (node (lf 129205167022219) (lf 16174915729) (lf 1139544861982818492) (lf 15369453626)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3424537)) (node (lf 1225005488064806920) (lf 12148170901) (lf 120960977551514) (lf 3424599)) (node (lf 32437673615379) (lf 68723570860085) (lf 7315742763) (lf 105562780467216)) (node (lf 1482925) (lf 7047028807) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 9003002018649834406036) (lf 3326245)) (node (lf 14161207443) (lf 12282388647) (lf 139103053766861) (lf 3162467)) (node (lf 120409073868947) (lf 139100905971869) (lf 68727060930637) (lf 10201096216)) (node (lf 3288670247) (lf 15772262603) (lf 9298262528114529304756) (lf 105564793733166))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 132504104607917) (lf 1777753) (lf 3424567)) (node (lf 47832447000599) (lf 66524816023577) (lf 827491) (lf 3482023)) (node (lf 1288046537603203086) (lf 35738222010417) (lf 925803) (lf 119857237147676)) (node (lf 15637749897) (lf 1941709) (lf 1711436585663037532) (lf 12214640694))) (node (node (lf 17043571204103) (lf 133603213631667) (lf 136903761928345) (lf 3547567)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 15168225446) (lf 3187075)) (node (lf 319523) (lf 1745097) (lf 1666395641519685682) (lf 15369224222)) (node (lf 3288703019) (lf 63228026200147) (lf 3227907) (lf 136351925076026)))) (node (node (node (node (lf 1543577607) (lf 14362124374) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 7852433491) (lf 3391773)) (node (lf 1450129) (lf 12685058197) (lf 6241869909) (lf 3359067)) (node (lf 50031738740763) (lf 68723839311917) (lf 130307900334283) (lf 128652524994576)) (node (lf 1368103) (lf 1646791) (lf 139104933028083) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 16107044965) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446959) (lf 1540279456911474758) (lf 3408169)) (node (lf 7748434236364146507923) (lf 1515577) (lf 139103053652125) (lf 3342691)) (node (lf 1286173) (lf 1581243) (lf 139104396091627) (lf 128653061865496)) (node (lf 3288670217) (lf 15772246155) (lf 1693419988130267192) (lf 11677769774))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 7084346957107568115856) (lf 5973401625) (lf 3359035)) (node (lf 30238650327047) (lf 136901614297257) (lf 1876195) (lf 3506547)) (node (lf 10671579279) (lf 175926223011888) (lf 1974385) (lf 136349911810076)) (node (lf 58827831894059) (lf 1663119) (lf 139104664527069) (lf 133053121708086))) (node (node (lf 9961448974183116652550) (lf 8929061901273753084066) (lf 1794139) (lf 3293509)) (node (lf 6715326495144419672198) (lf 12685107371) (lf 16712081641) (lf 3416479)) (node (lf 1368227) (lf 1876181) (lf 134706483585203) (lf 136350046027806)) (node (lf 3288702989) (lf 102158438020455122562727954) (lf 3326211) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 133055269191766) (lf 4764852231) (lf 4764852231)) (lf 3154436111) (lf 14564368595) (lf 3440927)) (node (lf 1812127763) (lf 1396146674501828646) (lf 68725718605853) (lf 3539291)) (node (lf 120407194837147) (lf 103916399665309) (lf 129758144512202) (lf 138548129792016)) (node (lf 11745435815) (lf 1908937) (lf 139104664576181) (lf 16241279011))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416572945) (lf 119311441748167) (lf 3211569)) (node (lf 117108525670547) (lf 35737953558553) (lf 23623073880) (lf 3178861)) (node (lf 10478164998020038606860) (lf 1532087) (lf 139104127639725) (lf 138548666662936)) (node (lf 89464347826477860678582280) (lf 6241755211) (lf 136905641238713) (lf 133052584837166))) (node (node (lf 13624270987) (lf 32439284424723) (lf 8120901657) (lf 3522875)) (node (lf 100615582834835) (lf 136902151184553) (lf 15638225095) (lf 3342709)) (node (lf 12953313437) (lf 1581233) (lf 16175177961) (lf 95668115193886)) (node (lf 129205167038635) (lf 1679505) (lf 139104597409980) (lf 12482797626))) (node (node (lf 11745239183) (lf 1482805) (lf 1558296054712582170) (lf 3342663)) (node (lf 10330573028832560988180) (lf 12550824091) (lf 16712016041) (lf 3383707)) (node (lf 368681) (lf 14430052551) (lf 134156727763122) (lf 12214255651)) (node (lf 12684992683) (lf 133605361361107) (lf 3547567) (lf 131954281152576))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 133605092909203) (lf 3522833)) (node (lf 11745353871) (lf 4094074901) (lf 120960977617098) (lf 3342675)) (node (lf 32437673631771) (lf 35738222026797) (lf 1925227) (lf 95667175669776)) (node (lf 1417385) (lf 1630343) (lf 68727329415253) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 11745452175) (lf 16443449557) (lf 3227941)) (node (lf 14161191059) (lf 101717107957911) (lf 8389369885) (lf 3490145)) (node (lf 120409073885339) (lf 139101174472885) (lf 129207784521898) (lf 100065759117336)) (node (lf 12282290311) (lf 58829979607051) (lf 139104664330421) (lf 16912769148))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 132503030849709) (lf 118761685926038) (lf 3326259)) (node (lf 17044108140563) (lf 35737953542169) (lf 13060772240729089523746) (lf 3211631)) (node (lf 157232243359766) (lf 1433759) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 11879653513) (lf 15906480331) (lf 136904768684216) (lf 12214362166))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 119311441666201) (lf 3473729)) (node (lf 118207768879239) (lf 1531963) (lf 15571108006) (lf 3449251)) (node (lf 12953297041) (lf 630857) (lf 64329148424243) (lf 117658348077086)) (node (lf 6862972516324592599178) (lf 16174882961) (lf 3162371) (lf 128655343566906)))) (node (node (node (node (lf 89070240874630) (lf 16643981379) (lf 89070240874630) (lf 89070240874630)) (lf 1433647) (lf 1089990970819895442) (lf 3490073)) (node (lf 9731956873) (lf 16443154611) (lf 990912328639266970) (lf 3490135)) (node (lf 50029859659795) (lf 68723570860077) (lf 7181459531) (lf 9664225296)) (node (lf 1876141) (lf 4899528713) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 1761367) (lf 3162407)) (node (lf 12013756563) (lf 12282388631) (lf 121510733389981) (lf 3195235)) (node (lf 120409073868939) (lf 139100905906333) (lf 68727060930605) (lf 117657945423896)) (node (lf 3825541159) (lf 129207314784459) (lf 9298276040562678857908) (lf 11677491246))) (node (node (node (lf 5033385995) (lf 136355548954736) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 5973401685) (lf 3506487)) (node (lf 30238650327059) (lf 94298575369917379513745432) (lf 860261) (lf 3359091)) (node (lf 1302683) (lf 1441187618913452080) (lf 925743) (lf 128653330300956)) (node (lf 1400875) (lf 15906611405) (lf 1711436585663037500) (lf 15369420854))) (node (node (lf 25840603766799) (lf 133602945163411) (lf 1117012018962530504) (lf 3178821)) (node (lf 118208171532423) (lf 1414163272302936090) (lf 1908841) (lf 3219847)) (node (lf 352291) (lf 1876169) (lf 1666395090623021106) (lf 128653464518686)) (node (lf 4094009387) (lf 63228026216531) (lf 3260675) (lf 138550948364346)))) (node (node (node (node (lf 2617319431) (lf 15369683030) (lf 2617319431) (lf 2617319431)) (lf 3288719375) (lf 6241853525) (lf 3490077)) (node (lf 1204243) (lf 16443220149) (lf 6241869901) (lf 3391835)) (node (lf 50031738707987) (lf 68723839311901) (lf 130307900334251) (lf 131951059927056)) (node (lf 30239724216359) (lf 14564270279) (lf 136905641320661) (lf 15704809578))) (node (node (node (lf 9740205152083657170950) (lf 16108003440) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62125695688721) (lf 1540279456911474710) (lf 3244331)) (node (lf 10182981059645284720658) (lf 35737953558581) (lf 995415378645057692) (lf 3178857)) (node (lf 51129237069845) (lf 1581239) (lf 132507057873101) (lf 131951596797976)) (node (lf 7046832169) (lf 129207314768011) (lf 1693419988130136120) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (lf 8855301943827363070096) (lf 66526426882073) (lf 3391803)) (node (lf 47830836371463) (lf 136901614297241) (lf 1908965) (lf 3539315)) (node (lf 10671546511) (lf 175926222979120) (lf 7584194665) (lf 138548935098396)) (node (lf 58827831861259) (lf 1630351) (lf 139104664527037) (lf 136351656640566))) (node (node (lf 9731956875) (lf 8929043885775664726162) (lf 51133398278171) (lf 3342661)) (node (lf 7895918115861830975622) (lf 12685107355) (lf 16175145161) (lf 3441021)) (node (lf 1400995) (lf 125358554317000) (lf 133605898215603) (lf 138549069316126)) (node (lf 7315267629) (lf 120410953392339) (lf 3350935) (lf 12885729344)))) (node (node (node (node (lf 2617434119) (lf 136353804124246) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 14832804051) (lf 3490079)) (node (lf 5570224147) (lf 1396146674501828630) (lf 8389369941) (lf 3318163)) (node (lf 102814874558611) (lf 139100906021045) (lf 129758144512170) (lf 85772107743256)) (node (lf 12282306727) (lf 1646729) (lf 134706483601589) (lf 16241680498))) (node (node (node (lf 1138699) (lf 16644874360) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 119311441748119) (lf 3244337)) (node (lf 99516339658901) (lf 66524816023607) (lf 2883676) (lf 3244397)) (node (lf 14832345243) (lf 1532079) (lf 130307900154029) (lf 86871887822876)) (node (lf 11879653543) (lf 7315497035) (lf 136904835801273) (lf 136351119769646))) (node (node (lf 11476885643) (lf 63225878470707) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 118207768879251) (lf 136902151184537) (lf 15638225063) (lf 3252619)) (node (lf 10671562897) (lf 581699) (lf 16175177905) (lf 100066161770526)) (node (lf 129204227498123) (lf 1974473) (lf 139104597278908) (lf 117660227125306))) (node (node (lf 10671480971) (lf 3825639475) (lf 1558295504352788506) (lf 3162443)) (node (lf 10330573028832560988168) (lf 102816351084699) (lf 136905372803273) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 1646791) (lf 133605831098546) (lf 12215148598)) (node (lf 11611234445) (lf 120410819158163) (lf 3383707) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de11b82410f59 0x8dc38382350e19 0x216e1cd837690b3 0x186242ec39507b1) (w 0x217e33086198dfa 0x1bf43304861828e 0x219642f835490c7 0x219e427845d0e6d)) (q (w 0x222434c115028d 0x17f4335486b80b6 0x19a2436c3570cd7 0x21be30f83570bf6) (w 0x1994438c6e70dc9 0x11ca43ac5b510e7 0x132427248778736 0x21ee233837690f3))) (q (q (w 0x1b9443ec6e70d49 0x16dc43fc4c10dcb 0x220e30c86a09103 0x1bf437048858296) (w 0x222637e86a0910f 0x1952445c8830981 0x223e350888d8dfa 0x1a7c315489185de)) (q (w 0x224e1b4817f0cea 0x1ec244ac88b028d 0x221c32448978a9e 0x22661d88486910f) (w 0x121a44dc1c30a09 0xf0c42d489d8806 0xf741f08376913f 0x228e35084c09143)))) (q (q (q (w 0x1882452c6890bfe 0x4540a486218bfa 0x20a424d8750914f 0x22ae1bc83d89153) (w 0x1d42456c0d910d1 0x39c22448af8612 0x22ce08a81489163 0x3a45ac89f07b1)) (q (w 0x190245bc17904e2 0x98c31186418dda 0xafc14e48b982fe 0x22f618583509177) (w 0x22fe1ca839b0891 0x9ca460c0c90295 0x8042ee48c38512 0x223433048c583fa))) (q (q (w 0xd4c464c2eb118f 0x18740a548cb8616 0x233e0d184e6919b 0x15f2468c4690b8d) (w 0x217c0a548d38b2a 0x1bd435148d586aa 0x236625f88d78de6 0x236e19d83390eb9)) (q (w 0x1bc246ec78d001d 0x1aa435348df8bfe 0x12fc471c66911c3 0x17e62fc864c91cb) (w 0x220c25f48e78542 0x1bcc37a866291d3 0x3a476c35511d7 0x1a52477c121024a))))) (q (q (q (q (w 0x23ce35088f18dfa 0x195a47ac5fb0cb5 0x23de30d86578dea 0x1f8247ac8f50d35) (w 0x3a477c78311de 0x47c09187918f22 0x1bc208fc8ef024e 0x23941aa412391e2)) (q (w 0x23e63d3800e91df 0x3a3c3c787001d 0xeac24647838f06 0x118c43d48fb895a) (w 0x23f6201844490f7 0x3a47fc8e306a9 0x19223c9c3770f26 0x221c15049018dfa))) (q (q (w 0x241643985b69207 0xa84483c9010cc1 0x242e12c82ec9213 0xa84486c5fb0c9d) (w 0x136c2ed490f8c3e 0x1b9c346491189b2 0x10e448ac61d1227 0x246637e8688922f)) (q (w 0x17e430e491b8dc2 0x247e05480f8923b 0x207a3bfc77f001d 0x24863f987c9057e) (w 0x1f5a491c4ad06ed 0x1a82492c7c908a6 0x12fc21c89279232 0x24ae37a86f29253)))) (q (q (q (w 0x171230fc5fb0c3d 0x218c344492d88d2 0x17ec35384be90c7 0x9942f886428bf7) (w 0x1e340c945f18c52 0x19bc1b4478d902e 0x136426d85dc925f 0x210c3d381929263)) (q (w 0x210e2a784f28f4f 0x17de0bf85f70c59 0x15ea316c5950b89 0x148a499c4d509b6) (w 0x2bc007493583c2 0x24e632b864a926f 0x3a49dc5950af5 0x132428f493d80be))) (q (q (w 0x2506094800e927f 0x1a2c4a1c6f50d2d 0x17024a3c47b128b 0x13d440d49498b2a) (w 0x253627c84ea9297 0x1b9c466494f833a 0xecc243464d8c9a 0x25462a6876e919b)) (q (w 0x68c27549538ee2 0xc2c184875692ab 0x1d4c18487ea92af 0x1d0418b87c092b3) (w 0x2576437814a92b7 0x15e24afc77b001d 0x14824b0c4d509b6 0x258e1d681db0a7e)))))) (q (q (q (q (q (w 0x259623183fb088d 0x259e26b84db0b85 0xf641cd83c307d1 0x21142a887ba92d3) (w 0x153c2a687b892d7 0x148c265496b92d6 0x114c3df496d80c2 0x824291496f8f62)) (q (w 0xf342a5497183fa 0xdc41f4497389b2 0x8cc1ab497586da 0x1b4e37386d292ef) (w 0x1bf436749798cb2 0x158a4bec66112f7 0x71412a497f8a52 0x260e47583529303))) (q (q (w 0x261636886f50c95 0x130a46fc8df0d9d 0x13642a444c38dca 0x1b9633083528a93) (w 0x179a4c3c8c705d9 0x5fc00086230dda 0x262e27785b49313 0x1dd24c6c45d0b6d)) (q (w 0x1bd4368498f8b06 0x17fc367856a8da3 0x212415f87fa9323 0x263e4c787769327) (w 0x179e2f485e70001 0x17a62ff8649053d 0x16e24cac5830ad9 0x12e24cbc2a1110e)))) (q (q (q (w 0xafc39d44b9883e 0x231c1774999857a 0x1fb40ea87be9337 0x1ea415f87ac933b) (w 0x26861ef8376933f 0x26322fec5fd0cb9 0x2636261865d858a 0x149a4d1c88d0de1)) (q (w 0xf624d2c05f00c2 0x17429349a78762 0xafc1ab49a980b6 0x26b629a851e9357) (w 0x176a4d7c5810ad5 0xc0c2ef49b18b02 0x14d42ed49b38b02 0x26de15f8762936b))) (q (q (w 0x248a4dcc25f0add 0x26ee24389238952 0x26f61a98907053d 0x177a4dfc28f0bbd) (w 0xbaa4e0c4930b02 0xa5c2ed49399272 0x97c17649c38bc2 0x271e210840c938b)) (q (w 0x17824e4c55f0a8d 0x1bb434149cb8852 0x16da4e6c66f0d07 0x1bb433f49cf8b02) (w 0x25064a0882c8cff 0x2746041808712bd 0x13a24e9c3b10921 0x16842ef49d589de))))) (q (q (q (q (w 0x1eec119871693af 0x276e107823513b3 0xa824ecc85913b1 0x14ac2e949dd832a) (w 0x2786162880093bf 0xf624f1c4030921 0xc443a349e58706 0x240e48185b493cf)) (q (w 0x27a601780330895 0x111c4f5c42506ed 0xf1424549ed917e 0x95e0c6825693df) (w 0x112a4f8c42706ed 0x109424549f3870a 0xe5c1bb49f586ee 0x17fc367856893ef))) (q (q (w 0x171c14985ac8d9f 0x115c2db49f98b82 0x27f62c085b493f7 0x17fe2ff86f10ba5) (w 0x27fe12d825d1311 0x27e20c0c181001d 0x1782500c5c109b6 0x109c2ed4a038606)) (q (w 0x281e20e8486940b 0x2826409810b0e95 0x282e3d482bd0e49 0x1232506c8ff0979) (w 0x22c2507c4ad075e 0x10a42bc4a1190f6 0x28561fe848b1427 0x285e2e081cb0b89)))) (q (q (q (w 0x28662258397088d 0x286e3d4806f0e11 0x5fa50ec5df0f81 0x245421b45f18be2) (w 0x288644184bc943f 0x4142498a23828e 0x289620189e3090e 0x51a4f7c9ef0921)) (q (w 0x1bd430d4a278196 0xe741ca84ea9453 0x28b626485789457 0xa7a517c8f705dd) (w 0x8240c94a318c9a 0x171450b85db0522 0x28d618b83529467 0x1a52482c90506a5))) (q (q (w 0x1f222ffc4790bfe 0x9442b1469587de 0x28e64528438946f 0x21a434bca290d2d) (w 0xdda514c11508fa 0x15161cd85630a8a 0x227c1bb83cd0a41 0x222c0a445218736)) (q (w 0x28f608381469477 0x289c0658455122d 0x29061c1844a947f 0x12f2521c49908f9) (w 0x291e23d8a4591e6 0x1a6c2b486a90da9 0x17d432f86809493 0x1472525c0010752))))))) (q (q (q (q (q (q (w 0x293e1d68a4d8a76 0x165c0c985390a09 0x267c1a94a518b3e 0x295612c857c94a7) (w 0x2952486c90d0d1d 0x96414f4a578b02 0x296e48e829e94b3 0x21f425e4a5d828e)) (q (w 0x24540a5468d8d1a 0x51a52fc43710fb 0x139a48bc0d9122e 0x298e0cf8a6189f2) (w 0x1d02532c0cb1129 0x173c24e83030286 0x1a8c25e4a678b9a 0x1734534c6f30dea))) (q (q (w 0xc943a04a6b8932 0x126424d87c114db 0x287624c8a1d14df 0x16042cd8a6b0f81) (w 0x28762498a1c94e3 0x29c233bc67706d1 0x6845304a7192de 0x139a530c1930a96)) (q (w 0x61c52884e50066 0x15e42cf859b14c2 0x1922539c3710992 0x23ac2e946499112) (w 0x23ae35084be9113 0x1eaa048c09107d1 0xd0453ac7ad0616 0x1a3a53bc75d11b6)))) (q (q (q (w 0x79445b468f8d52 0x9cc00481e694f3 0x29f61da800e94f7 0x29fe355866b1469) (w 0x111a328c66d0ca1 0xf62540c4450062 0x2a0e4f983850052 0x29d619e833714e9)) (q (w 0xbb253fca7f0979 0xbfc0f34a858622 0x1aa437c85d285ff 0x298c1394a878d4e) (w 0x80453c854b0326 0xa8c3d44a898992 0x139c15881a89517 0x2a2a158c4c914a2))) (q (q (w 0x13e427382af032a 0x192c15881870a96 0x18453386f30dea 0x3c544852700ae) (w 0x14a422380c50156 0x1dec3db8a7306e2 0x10ac213859f0b02 0x1f042bf82590852)) (q (w 0x29c426485790b36 0x15e42cb85290f66 0x18449b42b18992 0x10a41588a15090e) (w 0x132453985790afe 0xbfa158c7b70ef6 0x29e453d42ff80be 0x13942738033033e))))) (q (q (q (q (w 0xa3c0c985af09fa 0x13242bc857f0a4e 0xddc1e3853b0a7e 0xac63db877b0562) (w 0x11ec379c8f3097d 0x1eac3ae8115126f 0x174a528c33d068a 0x36453b4a6791b2)) (q (w 0x1a242e9843714e3 0x1ea435486fd0df2 0x12ec52886a70d42 0x1a264b784990a52) (w 0xdda353c0d9028d 0x29ee1fc8a73879a 0xda435686ed0cdd 0x12741d285fe8cdf))) (q (q (w 0x2a263a0895b0a4e 0x164433a869f0db5 0x244c21b46db86d2 0x171a546c6a51517) (w 0x2a3e27e84e70382 0x16641bb853f0325 0x2a3c2e28a918842 0x67c2734a938992)) (q (w 0x15ea54bc4fd152b 0x177a54cc59904ce 0xddc20e841f1466 0x1232519c53b0b2a) (w 0x29ac3d98409127a 0xf3c27385270342 0xddc3e084fd078e 0x160421085951522)))) (q (q (q (w 0xac429487b70ef6 0x1edc539493d8992 0x1bf435084ba9537 0x2a7e5228478953b) (w 0x152c1008527074a 0x1edc24c8a9b06e2 0x172426482b107d6 0x149c17f848c9543)) (q (w 0xddc1e383cf0a7e 0x1ecc17fc4c907fa 0x132449e8aa10af6 0x1edc1588a330f82) (w 0x1bcc23c493d8ef6 0x50c5444aa1874a 0xbec179820b0f5a 0x108c20f833505fa))) (q (q (w 0xa2420582730326 0x2a442bd80b3054a 0x11d453d8a8f1526 0x1f0426483eb0a52) (w 0x1dec3db82b11466 0x3a49ec93d089a 0x13f402f84e70342 0xf3c5488527091a)) (q (w 0xbfc1bb857b078e 0x24f43d983fd0812 0x132415887b70ef6 0x67c53c827285ff) (w 0x139c0198a7c927b 0x804282852709ca 0xe1c0d44a33830e 0x64c27284e704ce)))))) (q (q (q (q (q (w 0xe1c49e4a7b8a0a 0x62426484e509ce 0x29f61c384ec927b 0x2a261da800f0342) (w 0x2a461bc88a50869 0x149c49e81c309da 0x132453d8a890992 0x1ec44b7857b1466)) (q (w 0x2a6c20083f90842 0xac41f587b70ef6 0x13b217fc2ff0992 0x170244dc4e51136) (w 0x1a243e0493d89ea 0x1ecc49e87b10a6a 0xff41fc841d0842 0x1edc17f853706ee))) (q (q (w 0x29da158c2b107d6 0xbac17882ff822a 0x28ce2ca85da8d13 0x29ee0e783a50a45) (w 0x1742544c3410f55 0x99c2be4a938b02 0xb5c2384a9b8b32 0x2a96062814a9547)) (q (w 0xda2553c11508f9 0xa3c2d746758cea 0xdda554c5790afe 0x29b43d54aab87b6) (w 0xda2536c1150212 0xcf43d449cd939a 0xd543d64aad8f56 0xbec34487aa955f)))) (q (q (q (w 0x1712344c259039e 0x1aa434d4ab188d6 0x2ad609784909567 0x2ade3d583410eb9) (w 0x2ada55cc0d9053d 0x10b255bc1090216 0x2a7432a4abb8182 0x12a42ed4a9d85da)) (q (w 0x223e44782ec957b 0xd4a54ec1151539 0x176c3e0487390e6 0x2b062498499157f) (w 0x158a561c0d90f51 0x16e41168ac589de 0x2b1e3d6899f06ae 0x2b2617c81fd03cd))) (q (q (w 0x290a565c3ad06ed 0x1bc434d85d105fe 0x195432d86fd0d52 0x126417d86890f56) (w 0x19561c1844485ff 0x1f041d882ff0f65 0x15fc2c0893f0b36 0x132428e83a50af2)) (q (w 0xbfc3e046898562 0xebc1e287b30bc2 0x16043db868906ee 0x18c56483a50af2) (w 0x24fc264857f0a3a 0x1d0217fc77b0562 0x5e413c4689956e 0x6a60ba81a884f3))))) (q (q (q (q (w 0x16b22d5c4db0b55 0x5ec26545ad89b6 0x9de0bc82768997 0x7a20f3c17703cd) (w 0x5e413d41e982ee 0x16a626d85a884f7 0x9ca13ac17904e9 0x136c2d7427382f2)) (q (w 0x151e26c85468b5f 0x152a282c4d70a09 0x5e4461454b89b2 0x1bf61a589d88d37) (w 0x2b223bdc07f13a1 0x5bc0ec48c382f2 0x13ce26784f283b3 0xea22c8c4d30b21))) (q (q (w 0x134c2c943a986c2 0x163e269858e8b27 0x98a132c17104c9 0x5c4130426382e2) (w 0x14ce268853284c3 0xfca1fac36307e9 0x5b40cd43f386c6 0xdee1af837a8337)) (q (w 0x210a263c173098d 0x37c4b244cf899e 0x259626c89c89087 0x22e24a0c7a31281) (w 0xd8452548b982e2 0x25b60bd896c9393 0x24e8c00714c1 0x17d400045f38be6)))) (q (q (q (w 0x17ae2f580008beb 0x22f6c5ed0001 0x188c0bf40018bde 0x188e312817e8bdf) (w 0x5fa312c62702fd 0x18ac0bf46278c52 0x6f631a81bc82ff 0xda2314c67106d1)) (q (w 0x1b242a943698ce6 0x18d636385528c57 0x18522a9c6c50aa5 0x1b9c30646158dea) (w 0x181636686048c1b 0x185a307c6a90c1d 0x19b430346178d52 0x184633686108c0f))) (q (q (w 0x19e2336c6ed0d59 0x1bb431746718dda 0x154e37685528c5f 0x17aa339c6ef0d5d) (w 0x1bbc31145eb8dde 0x18a637786288c47 0x17b233cc6df0d61 0x1b7c31245ed8dbe)) (q (w 0x636580008c4b 0xda2313c6cb0c4d 0x1a7c34243698d96 0x1a4e34f86928d0b) (w 0x19d22f9c69f0be5 0x197c30046758d3e 0x18ee32f863a8c03 0x17d2323c65f0c8d)))))))) (q (q (q (q (q (q (q (w 0x5d400745f58cbe 0x6160c2800e82eb 0x3a0bdc17b001d 0x5e4007417782ee) (w 0x60e0c1800e82f3 0x3a32fc789001d 0x1e7c007469f8eb6 0x1ab63cd800e8d53)) (q (w 0x3a357c7a3001d 0x1c1400746b18f2e 0x1e0038192801f 0x64a005c00b0325) (w 0xd94263400d801a 0x13542654193899a 0x132e1e68964898f 0x2742362c05f12d9))) (q (q (w 0x69c13946c789b2 0x1b2e32b82ec8d93 0x1a6a366c10b1509 0x1c0bc42a7854e) (w 0xc241a946df8016 0x102c059857a8dcf 0x1bbe33583548ddb 0x52237ac3450eb9)) (q (w 0x17cc32247058d2e 0x1b2e365861a8eb7 0x284a3c4c1090d4d 0x10842bf4797883e) (w 0x5243ae479b8af6 0x1e8e34b847e8f3f 0x25962ef82090a8d 0x42c2e9812308f9)))) (q (q (q (w 0x226a091c311093a 0x165c49e496d86f2 0x27662fa86b493a3 0x257a509c22d06a9) (w 0x292e005800d000e 0x298612c83eb0af9 0x2a16277819509d5 0x2a2a564c0690291)) (q (w 0x2b0a545c61d08ae 0x257a561c8db066e 0x1eaa566c0ed01e6 0xd4c3a0830b024e) (w 0x289c3924acf946a 0xfac2454ad18eba 0x19ac1a94ad3820a 0x2b5e34b847a95ab))) (q (q (w 0x297256cc85f06a5 0x23b42e84adb84be 0x2b760a3875c91db 0x152a56fc3250bbd) (w 0x1474570c5270402 0x2a2e0658a8a95c7 0x5d2572c0cd086d 0x16042b44ae78056)) (q (w 0x1f02575c4c515d3 0x19d43604aed936a 0x27640c946c18a66 0x2bbe1d8848c93b3) (w 0x257a578c89912d5 0x1842238a810152 0xfdc579c4870916 0xa7c2b385b695eb))))) (q (q (q (q (w 0x14bc296889295ef 0x4ac094895e8a5b 0x14f41488a4a8a5f 0x285c2e285db0bbe) (w 0xdea449c7b70b42 0x25942ed4af98cfa 0x122a57dc5a112cb 0x16842ed4afd820a)) (q (w 0x2b8e1d88ae295ff 0x111a580c1050d4d 0x16042e24b0387d6 0x160c55f4b05856a) (w 0xa5c2f04abf8b02 0x2c2614b85aa960f 0x112a524ca4908f1 0x2c242f04b0b805a))) (q (q (w 0x284c2b14b098bb6 0x2c3647084c09427 0x2c465098b0f8cd2 0x2c42525c7b71495) (w 0xcbc3d68a4b09f2 0x17842ce83030656 0x1d0424985411582 0x29bc2f04b118936)) (q (w 0x6542734b138926 0x97c2dc88bb09de 0x1ea44cf87ad0f56 0x1d741a288db0682) (w 0x13ce0dd84f2962b 0xd143d5825f0f51 0x2c661a987ac962f 0xdda58dc0e3088d)))) (q (q (q (w 0x178458ec4b3096a 0x4245368741163f 0x13142b74b218f6e 0x2c961f584789647) (w 0x1474593c3a508f1 0x2ca617f84c907d6 0x2c24502c4251409 0x1114056840e9657)) (q (w 0x7e42994b2d8892 0x14ca597c5cd0ba2 0x13dc27246bf8d7e 0x11ea599c3811663) (w 0x3a40d44b3587d6 0xdb41c08b2c966f 0x2cee0c9856a9673 0x158a59ec38109c9))) (q (q (w 0xe244584b3f873a 0x2d062648aa89163 0x15e25a1c4c90a39 0x67c2754b4587f2) (w 0x2d162cd8b44968f 0x13aa5a4c1630e49 0x16742bd4b4b8702 0x1c94065875c969b)) (q (w 0x12325a7c16502ba 0xedc2464b51823a 0xddc1fe82fe96a7 0x13cc2db4b558f6e) (w 0x4844af44f38b66 0x15a426284e496af 0x15a405183f296b3 0xebc28e40a38ad6)))))) (q (q (q (q (q (w 0x4944af4b5b8a6e 0x2d76243848d080a 0x13ca579c40315e5 0x2d865978b5f86ce) (w 0x267a5b1c68d0869 0x29a42e846f58dea 0x1eb43d5830b16cb 0x12f25b3c337067a)) (q (w 0xbfa5b4c35311c6 0x2dae3db8b4106da 0x28a5b6c5fb0da9 0x18cc0cd49cd939a) (w 0x8041b5854a96df 0x13245a185270562 0x13b41cc84e696e3 0x2dd617b85e096e7))) (q (q (w 0x2832546ca8d0979 0x129c25e4b778612 0x2dee1c4844896f3 0x51a5bec3950889) (w 0xe6c5be4b7f91d2 0x1ea4162829e96fb 0x2e0e12c826d1703 0x2e162ce82690af5)) (q (w 0x2e1e07380df12bd 0x2e2624680b10819 0x122c2be81051215 0x2dac1d28b249217) (w 0xfac21a4b2596e2 0x15a25c5c91916d7 0x3145814b8d898a 0x2e3e2a08b089607)))) (q (q (q (w 0x25fa581cb0308f5 0x24ac1aa85d3045a 0x12fc35586a30cd6 0x29dc15a835292ff) (w 0x2e4646d85c50f5a 0x12be25784ab06ed 0x18de312863703b1 0xbb24bfc4f512fd)) (q (w 0x1ea412f8b938612 0xd041a287ad0f56 0x15242b14b958676 0x12340c381bf0786) (w 0xd14019852f0352 0x2e5e27a84e509ce 0x97c1768ad30add 0xd041a287ab0f52))) (q (q (w 0x299a569c75d14ee 0x6a25ccc4a70622 0x15042ed4b9b8066 0x2c5e1a08b16973b) (w 0x2e6e2738b9b09c9 0x2a3a5cfc44d0981 0xd142728b9b072e 0x11942244ba189f6)) (q (w 0x11342e24ba38702 0x2e9e15a8356974b 0x2e6a5d4c41d113d 0x139c54785c70552) (w 0x2eb629b851c9757 0x2ebe232846106ed 0x2cf25d8c4fb09c9 0x3cc5bd4b3d89f6))))) (q (q (q (q (w 0x2ed635387a89767 0xdda5d3c66b174d 0x10da5dbc46d08d6 0x10a44fc4bb9914a) (w 0x2ef627a893d1777 0x2efe21283cb10b5 0x2f061b684ff13f1 0xc2c2e88b0506a5)) (q (w 0xcdc19e87ad0f56 0x2e265c48486960b 0x2f0e29e89710bc1 0x171a5e2c53b06ed) (w 0xc2c1a94bc785be 0x122a5e5c7ad1793 0xc2c1aa4bcd8242 0x2f4627a8baa979f))) (q (q (w 0x2f4e2d182d10b85 0x1782526c3af1499 0x177a5eac53d0646 0x66a5ebc5a3063e) (w 0x32c51c46318c62 0x283c29d8b7497b3 0xdb41ce89f896eb 0x1eb442c8bce93f3)) (q (w 0x2c0e581814697b7 0x13142ed8ba11789 0x2c5c2b6856f0b02 0xcbc2f04ba18f6e) (w 0x2ba25eec53d178b 0x7142e34ae98326 0x2f7e29a85010ac6 0x292a5f0c5a31495)))) (q (q (q (w 0x2b725f1c32d065e 0x283256ec0c501e2 0x2f743a04be58616 0x17ba5f3c4930936) (w 0x2f8c2f24be9860e 0x2fb64c185d097d7 0x15fa547ca8f1735 0x248c5194bef8812)) (q (w 0x2fce3db82b117e3 0x1d025fac30b12fd 0x124c24d85df17c6 0x2fe610485de97ef) (w 0x2bc15282fd04e5 0x2fee2e1857d0512 0x121a5fec0c9028d 0x28ca5ffc3cf078e))) (q (q (w 0x2ffc5d74c01895a 0xf2c1bb4bff8806 0x301616b85c49807 0x2ffe5d78bff1801) (w 0x2eaa600c31306a5 0x58c4ad4c078992 0x302e2a185dc9813 0x30361bb85411465)) (q (w 0x15e2607c3fd1246 0x132459e46ed8dda 0x304e02d81e69823 0xcd446d88b30f55) (w 0x1eac19e8a0a982b 0x1eb442c8bdb06ae 0x188445a8069182a 0x1eec35583830cd6))))))) (q (q (q (q (q (q (w 0x11841ed83dd0976 0x11343db8baf08d2 0x17d41b38af8982f 0x2740278c199392) (w 0x10dc23c847b0042 0x24644788c1b886a 0xfbc25d86a1183b 0x305c610c7b1183f)) (q (w 0x1ef422687790f5e 0x2b245694c178a0e 0x18842fe897b07b2 0x1a8421e8105098a) (w 0x2264246851d0d56 0x2ebc5df83cd0976 0xec43de844d0f6e 0x226420e8b889593))) (q (q (w 0x1ecc1d88ac9177e 0x1f043db8c171593 0x305e27a896a95a7 0x2a244354ad395a6) (w 0x1a460a852317b6 0x19ac31083d90056 0x1eec355838309d6 0xf341ed83dd0976)) (q (w 0x11343db8baf075a 0x2f6e29b83769513 0x1de43d78a891841 0x2a2628387bd089a) (w 0x124408281550f3d 0x188448c843507d6 0x1a425e86ab0d42 0x1edc5448ac8982b)))) (q (q (q (w 0x2b261c184e49513 0x2b42610c3ef16c5 0xddc082852f08d6 0x2efc1ed83d30912) (w 0x188448c843507d6 0x1edc25e86ab0d42 0xe1c1bc839b089a 0xde43d88c210f66)) (q (w 0x131c4b584e51592 0x11343de8ad31512 0x107444c452f8f82 0x16c17a81e69513) (w 0x22d45e185e10a46 0xf0c1e6896b0706 0x2ebc2308bbf07b6 0x1a22568c52f0f6e))) (q (q (w 0x23c427e847b17c6 0x2efc25d85df0d42 0x1a2622687b70b76 0x141c4e4836706f5) (w 0xd9c26384e486cf 0x13c04e85f50cfa 0x11e423d83790042 0x24644788435086e)) (q (w 0xfbc34484bb0d42 0x1de43d78ad10f62 0xd9e297844d0f7a 0x1a26034877b0f3d) (w 0x12f43558621116a 0x121c0828405087a 0x118425683ab11f6 0x1e7e22687b7175e))))) (q (q (q (q (w 0xddc568c3ab1711 0x2b4e236846b1246 0xf4c2a3855d09c9 0x22642438209098e) (w 0x109c20e8a050bbe 0xe6c5df847106e2 0xd9c3d9879f15a6 0x30621b3c52f0f6e)) (q (w 0x8040f3452f813a 0x90c311863c8f3f 0x2b4e25988928c7b 0x305c5644c1986ee) (w 0x1dc1ec4c21898e 0x309621083769847 0xe0c596841f1125 0x2c5c3ae4c278caa))) (q (q (w 0x1e403b895e9853 0x2a8655083d89857 0xfec49e89751856 0xe0c1f58b2d0842) (w 0x30b61b384750caa 0x19fe497867f0751 0x15a42b782810b25 0x24f43398ae8985f)) (q (w 0x30ba574c7bb0c6a 0x19d436c86b30326 0x842974c3186d2 0x14be0278435086e) (w 0x171416f8c090f59 0xfa42e685d30b02 0x19fc39283bb077e 0x14bc228844f08aa)))) (q (q (q (w 0x11ec574804f0aaa 0x23c44bd892b08f2 0x1ed435086a31232 0x1f041f787790f5e) (w 0x1ef43db89f9097e 0x17045758baa809f 0xeec569837709f6 0x114422787411862)) (q (w 0x11e423d852f156e 0x1edc48c88f112f6 0x16c43bc87af0f6a 0x23ac2e4850707de) (w 0x30b43d887bd009e 0x2d8a027c50706ce 0xde416b872508aa 0x305c2e384e5151e))) (q (q (w 0x1ec41f7804f098e 0x13e1b387bd185a 0x55c3ae8885097d 0x3141d883d900d2) (w 0xe0c2248c210a5f 0x224c5c4467f8f62 0x226255bc7b71246 0x1d72574c4290842)) (q (w 0x4143a086a7172a 0x1edc44c8491095e 0x11545724b958762 0x2e4453b8a9295cb) (w 0x1a8c49586ab0cd6 0x10ec03488aa9813 0x302406c814b1843 0x2c143d48b9507d6)))))) (q (q (q (q (q (w 0x17f4310866b0762 0x24ac35089190d56 0x1edc3e089f90d46 0x13c3d987bd0cfe) (w 0xaa40d449f986ce 0xf642e3802b0382 0xaa61bf8a2b09f6 0xaa455b89f9097d)) (q (w 0x1ecc33f842f0762 0x2a3a027c367009e 0xdda154c5c705ae 0xdc4568467f95f6) (w 0x13d4491867f13f3 0x2ade2638bab09f6 0x13c2638c171755 0x2bfc1bb404f86ce))) (q (q (w 0x52c3ae43679246 0x2bfe082868895f7 0x30ba582c4af0919 0x841bd4b958db2) (w 0x1732604c437086a 0x155e2c185b30aae 0x1a4062815715f5 0xddc29d8b0895f7)) (q (w 0x145457d83d8985b 0x1edc1c1889b0896 0xfbc60d4c33883a 0x30b45028c330f62) (w 0x24ac43885570f82 0x1a94310891911e2 0x12ec35586a10d46 0x1edc226839b177e)))) (q (q (q (w 0x141c3df87790f5e 0x292260dc7bb0f7a 0xf641d28515157e 0x107c1fd84c51856) (w 0xfac596889b12ea 0x1edc32a83831672 0x30ce3d987bd0f7e 0x30d63d8896f183d)) (q (w 0x1de43d78c1b1866 0x1ef43d98507009e 0x2d862c18b609837 0x154c35b86bd15da) (w 0x1a94213892b10e2 0xf6c25d83770d46 0x1edc226839b177e 0x2cba576c5550a0e))) (q (q (w 0x1b4c37b85cd077e 0x19cc0c985691492 0x160c2a986350d7a 0x107c21089b50f82) (w 0x2bb432a8b2d07d6 0x1ef43d985070706 0x11ba1dfc7bf0aaa 0x1bde29a839b140a)) (q (w 0x1ecc60d83bf1869 0x1ef402787790f5e 0x131436743bf8a0e 0x12ec44d83eb0d42) (w 0xe0c1cd8bbf15e2 0x1ef42c187b7089a 0x14bc22446cf8f7e 0x1b3e367852f8706))))) (q (q (q (q (w 0x2efc44c841d1859 0x1b3c3e0852f0736 0x109454446cf8f6e 0x24ac43885569513) (w 0x155e25d86a30d4a 0x22aa576c7bb0f7a 0x2c44ba84351856 0x22642468c2d07d6)) (q (w 0x2bc61d887b71246 0x12440a581550eb9 0x55603483eb0866 0x180416682cb006d) (w 0x8dc33e8357011a 0x84561837b0f5a 0x1a460a8155086e 0xdfc1f083d90e0e))) (q (q (w 0x181c48c8af10716 0x1aac350866b0c42 0x1f043d887bb0976 0x1efc1d8896f15da) (w 0xefc02786cf009e 0x2a2443d8876806f 0x13c3db852f07b6 0x26d20aac037077e)) (q (w 0x1af45b087c11246 0x24ac43885530d6e 0xddc35186a515d2 0x1edc1ed83df0976) (w 0x25bc2aa85070f7a 0x1efc1df803702aa 0x30ac4ba4037809e 0xe0c32a8b2d07f6)))) (q (q (q (w 0x1d745528a4082ab 0x30ac03d837707f6 0x8de03487b707ba 0x11742248b870e49) (w 0x156c1ab43bf889a 0xeb45d643fb8b72 0x12342028afe8867 0x1742297c3b11132)) (q (w 0x1a24455455391ae 0xfac08280b1086a 0x18061d88899091a 0x2c545028b211605) (w 0x13bc2d985830f82 0x194447888711592 0x1aac35086a50c42 0x1ecc3de87bf0976))) (q (q (w 0x226c1ed83770aba 0x2b241ce804f0706 0x1ade3db8037098e 0x11243928003166d) (w 0x1af6226845d077e 0x160c32a8a050f81 0x21c41bb85b307ee 0x226c352855d07b6)) (q (w 0x1af435b839d0976 0x2b2427684ef0386 0x13c3df87b70706 0x1ade01b84c70f7a) (w 0xa6c13081151851 0xac2c286450352 0x15a42b785f30386 0x27427684e507b2))))))))) (q (q (q (q (q (q (q (q (w 0x841d2850f074e 0x10dc23c847b06f2 0x2464478897b086a 0x1ecc1f784bb0d42) (w 0x863dc87790f5e 0x160c55f89230f81 0x1edc277855d0b66 0xe9e2c185d084c3)) (q (w 0x248c25787c112b6 0xf4c24345858f6e 0x2b0c1f587ad0b0a 0x13941bc8929086a) (w 0x21c44b583df04c2 0x1a8c35289191256 0x25bc01084bb0d42 0x13c3df86b70f62))) (q (q (w 0x863de8037098e 0x12da01bc39d1135 0x8fc2fb404f86da 0x159c14f45858476) (w 0x1ade06c814a8c8b 0x1b3e21a837916b1 0x22ae1f585110add 0x22e246bc2b11651)) (q (w 0xdfc43c492984fe 0x11e41f582ff09f6 0x2dc41d283b10f66 0x1a84478802112b7) (w 0x2bb62008376954b 0x6a2552caa50979 0x2a944b54af18056 0xeb45a14aa58f7e)))) (q (q (q (w 0x30445a282b106ee 0x28ca581c4c90f6e 0x2fcc15886ed0f2e 0xde443c84fb162b) (w 0xfac58187b1086a 0x24642ca84c9145a 0x22d2590c4bd0d42 0x1954520846115f6)) (q (w 0x25aa57dc3830f6e 0x843df8aa51642 0x27ae1e289ea954b 0x1edc264803710f1) (w 0x2c864b580378706 0x2ca60108aa50b62 0x3c41d98a250eb9 0x2c92512c0c5159a))) (q (q (w 0x2dc2566c96b148a 0x1ecc592c96b0762 0x8455285b1159a 0xdb44b68434959b) (w 0x25b62bc86ed07d6 0x13bc43c837f11ad 0x21c44b685810b66 0x1a84352891911e2)) (q (w 0x11d42d887b10f6e 0x235e4b584bd0992 0x2d541bf839d10f1 0x16e24b6c4c9149a) (w 0x267c45d8a85950a 0x1eb412c826d0f52 0x25b64b6896a965f 0x2a9459488d70f66))))) (q (q (q (q (w 0x25aa46bc021159a 0x1efc35088f112b6 0x3b4223495b897e 0x165c2bc4aa5880e) (w 0x1242594c3f9159b 0x8259bc409025a 0x2c0c58a495b92b6 0x17042ca84fb0992)) (q (w 0x1134010895b0b2a 0x256e4b587bf11ae 0x256c2d88b2112dd 0x2eba46bc02111ae) (w 0x13aa4adc7b707b6 0x170c1bc82b513ba 0x11c406685970872 0x15f24eec7b10e4a))) (q (q (w 0x10743d485c3054a 0x194423889dd0b2e 0x277635089190d56 0x12f44ee846b1555) (w 0x8427a895b0f6e 0x26824adc39b11ae 0x15c456449dd87b6 0x2c5627a893d0caa)) (q (w 0x2682590c4f5180d 0x256c5acc3db13a2 0x256e46b80210f6e 0x2c525b0c3f913b9) (w 0x179a58ac7bf089a 0x11c03685ef0142 0x52c189823d053e 0xd5c0f580d90d4e)))) (q (q (q (w 0x1eb45258b9106a6 0x19ac31086510f52 0xad416b82df05b6 0x12fc2e28a170d56) (w 0xf7c38383770b2e 0x115439283e307b6 0x256c2268b150f62 0x1ebc3da87b70f82)) (q (w 0x235c3df80210ef2 0xe6c502837692b7 0x21b43554b158a6a 0xad41ac8b1890db) (w 0x1574181866b0b86 0x12ec51985df0d56 0x16543db844d177e 0xd642ca893c86b3))) (q (q (w 0x235c01087bf12b6 0xb1454282a086b3 0x21a43ae80f10f52 0x256e1c18a41018a) (w 0x256c3d98a251701 0x29040628b830f56 0x1944438857d04b2 0x1c941fc84270c42)) (q (w 0x21ec1bb86ab0d4a 0x1edc1ed83df0976 0x11341ac88d70042 0x17ac0d68630944b) (w 0xfc06d88bb06ae 0xcf445b87a9133e 0x1eb412c87790f5e 0x18c619a8b2e807f)))))) (q (q (q (q (q (w 0x2a1646d8ac310d1 0x2c661a28a9d0eb9 0x2a143d6899f0616 0x29d45da8a76965f) (w 0x242e245890b020a 0x1ecc5428b2f1795 0x242e2be82591216 0x1ea44cf8ab90eb9)) (q (w 0x1eac13683350682 0x9b62be82591216 0xc2c2e9850d05d5 0x19442fe826c9217) (w 0x109c20e866b0c42 0x2efc25d846f0d56 0x113451287b107be 0x16c446b80210f6e))) (q (q (w 0x1952136c7c106b2 0x1eca237c7b716c2 0x12ec5aa86a1183a 0x141c17f83eb07b6) (w 0x25bc3d887790f5e 0xa2c1394a258b62 0x28de27c8a36950b 0x1d041f584af0915)) (q (w 0x28f421b81050f66 0x2b0c35387ab115a 0xcdc3d4833511b6 0x273c2be4ac38f6e) (w 0x18c619e8631133e 0xc2c4858a570ba1 0x273e3d686310f56 0x142c3d48a710ba5)))) (q (q (q (w 0x10dc3d9847914a2 0x23c448c83eb07fa 0x12ec351892b0d42 0x29dc1a28a5294af) (w 0x22e2529c7ad0eba 0x16344858239047a 0x29d45b387ab141a 0x294c06c87a9067a)) (q (w 0xde421c8435013e 0x15943da8a57139e 0x1aac2fe86510cd6 0x21c4351892b1232) (w 0x1eb425d86a10d4a 0xddc1f187071586 0x1aac31087b707b6 0x1ee425d86a11232))) (q (q (w 0x25bc3d887c1144a 0x9b423783df0b62 0x9b61ac88d70042 0x3141578b810e49) (w 0x96432a8a4110f6 0x166c1fc86510afa 0xf6c25f83770d56 0xc0c58c42af8f6e)) (q (w 0x2af42ee8ac70f66 0x22ec3d447b98b36 0x15742758195055a 0x18c412c87ab0f72) (w 0xab63d6859b0afa 0xc0c1a98a51133d 0x107c1fe85df0f66 0x2b0c3d682ad07d6))))) (q (q (q (q (w 0x1944310866b0f62 0x21c435089190d56 0xabc4b784bd0d4a 0xf6c1bb859b0b62) (w 0x2a7437a42ad8f6e 0x121c18187b306a6 0x12f4355866b0bbe 0x42c5c946318f5a)) (q (w 0x248c25987b30e82 0x96401f87ab0c62 0x10e41f5809f0afa 0xde41e98387086a) (w 0x166c56182ad0f5a 0x17f448c83db06ee 0x1a8433586210ca2 0x1ec44b784bd0d56))) (q (q (w 0xf7c2d887b7055e 0x8446b835904da 0xfe382847a8043 0x2b22136c4530981) (w 0x21fc2d942ad89ea 0x13b427c86bc855f 0x14ba1acc3831592 0xe1435583d90c42)) (q (w 0x124c1d88b5d0982 0x12643d984a70e82 0x2dea318c96b0042 0xe141ec86bd8052) (w 0x11344b583b116ba 0x129c3a084930c62 0x843e084990f66 0x1bd61c383d88c63)))) (q (q (q (w 0x4944ba895f1856 0xec42468b890162 0x124c318896b1132 0x129c3a084990f66) (w 0x1802382c7c10042 0x1aac35086211232 0x180601084930982 0x1ec4300893d12dd)) (q (w 0xddc1fb8ae91512 0x1edc44c83db07be 0x8424c87b30926 0x1efc2c182ae8f73) (w 0x1f0456482ad09de 0xd643df48d78f62 0x1ec446b8359855a 0x2edc2358ad091af))) (q (q (w 0xde451c80cb0e4a 0x1edc27a84e51756 0x122a4e7c42f098e 0xe1c1f588cd16ae) (w 0x16cc27784e50d9e 0x129c3a0849310fe 0x25ec48c84990f66 0x1efc01085831146)) (q (w 0x12643d98493139e 0x1ee426388d70042 0x1b3e3de87050f82 0x1b3c2268bd112dd) (w 0x1ee426388d7085e 0x1b3e3e087bd0e0a 0x1edc31883f71341 0x47424683ab0916))))))) (q (q (q (q (q (q (w 0x129c3a086cf0eba 0x1f0424c87b30926 0x2c5c2b646318042 0x1efc2c188a312f6) (w 0xfac4b584c7172e 0x47424683b10916 0x1b3c3ae87b30926 0x126425387410f7a)) (q (w 0x25aa382c7c10042 0x18c4382896f172e 0x47424683b1098e 0x1d0424986cf0eba) (w 0x1f0424c87b3094e 0x31444a46318042 0x1d744af89f30d9f 0x122c082811d0242))) (q (q (w 0x2bcc201844d119a 0x18c425387410926 0x843e084990f66 0x1ee60d38a7c8e0b) (w 0x13aa451c4091799 0x273e0d388d7870e 0xeac512c3fd1341 0x1edc246848b14a3)) (q (w 0xbb413f826294a7 0x41858acf0c86 0x524561806b0f5a 0x19ac31085fd1232) (w 0x1aac35080d901a2 0xf7c26088950e0e 0x257c3ae801107c6 0x49c092811d0f56)))) (q (q (q (w 0x18044b58a53020a 0x1ec42b287790f5e 0x1d0431888a30e0a 0x1f0424c87b3094e) (w 0x2c92000c0210926 0x12643d987b716b2 0x11344b780210f82 0x631887050002)) (q (w 0x103a008c41d081d 0x18c66138afb08c2 0x25d40a1810108e5 0x30ac029839b14da) (w 0xed41ec81550d12 0x1eaa080c3830f66 0x14544ad85e314de 0x22d444d841d084e))) (q (q (w 0x188424987b70736 0x1a9443886ab0ca2 0x190e1c183d90f7e 0x14540a38a6d0bc5) (w 0x2cb444d80c50842 0x190c59c84491502 0xf641d68a110e4a 0x1aac31086310f6e)) (q (w 0x1ecc01084930706 0x103c54145e38002 0x178c61583d512ea 0x1884318810112be) (w 0x124c24d87410d56 0x40600087b30042 0x29045bd841d10ed 0xed44af80ef1422))))) (q (q (q (q (w 0x1d743bd83d9075a 0xe0c3db86310202 0x3be35586210002 0x40645988c11559) (w 0x22d41ee8ba10111 0x2bec2308baf07d6 0xe0c3de87b7184e 0x190c43d87248bc7)) (q (w 0xe0c1ec83ad0f6e 0x112405686548c63 0x56423946438706 0x18c411b808912ea) (w 0x242f186430736 0x18844bd80ef000a 0x126c3a086ab0d42 0x1ecc3d880210926))) (q (q (w 0x3be4b584c10002 0x13e42b181bf09d5 0x8de29a85e117c6 0x178e21084270ca9) (w 0xf6c2ae83770bca 0x139459981c317c6 0x3bc11b84c709da 0x1d0400084930f6e)) (q (w 0xe0c01087b30936 0x2a452040ef8f62 0x8dc31847058162 0xf0c1dc8655175e) (w 0xe94030847f07d6 0x1884478868907b2 0x1c1426086ab0d42 0x1edc1c180ef020a)))) (q (q (q (w 0x126c3a080010926 0x3be3d880210f66 0x1ec3ae81011691 0x1184569410180d2) (w 0x147c1da81e68c63 0x2f9c58986898a3a 0xed41df477b8a6a 0x55431883d90f7e)) (q (w 0x11341c18b2d046e 0x124c3d9849b0e82 0xaac2e241558042 0x226c0e1802f0352) (w 0xd6459684490842 0x195459c84ed09ca 0x131c22687b70706 0x43d880ef02aa))) (q (q (w 0x13f42dd8bf681df 0x282c56a86d682ab 0x16040cf87ad0ad2 0x2b041818be30656) (w 0x13ac26285150bc2 0x1edc5db815509ca 0x55624d87410926 0x8de27283a11135)) (q (w 0x24642c086e10b65 0x13bc0e18c0917ee 0x24bc27684e50ce2 0x30b4584838b0a2a) (w 0x124c3d787b50f6e 0x1ef41f78495092e 0x156c2d942ab8f7e 0x1b4433586e306aa)))))) (q (q (q (q (q (w 0xcac2b487ad0dae 0x14542f08abf0606 0xaac1b6889b098a 0x126c3a084930f6e) (w 0x1ef407783ef0042 0x1efc3dd80010f66 0xd6627882ae8557 0x2f9c5898c130a45)) (q (w 0xefc29d8090877f 0x55460c409187b2 0x30c41c580910786 0x1ebc3da87b70b62) (w 0x125424b80010b92 0x141c010849b0e82 0x24bc3388c088123 0x40415583d882ab))) (q (q (w 0x124c3db8c2d12ea 0xe2c000849b0e82 0x125c24a891902aa 0x2443da87af0042) (w 0x1aac31086a112f6 0x1ef43d980ef07de 0xcac55740918982 0x2a4404841018606)) (q (w 0x1ecc3de80ef07de 0xaae34786d48123 0x158c335822d0201 0x2f8c2b484f90dae) (w 0x26d426285e10b02 0x124c048877b0a6a 0xfbc010849b0e82 0x43d987bd01de)))) (q (q (q (w 0x13d454884e48123 0x13c61b88b8e877f 0x13940cf855d17d5 0x16045a7899f09da) (w 0xde41c685b90b66 0x21c421b843502aa 0x130435086a51232 0xefc3df87af0f6a)) (q (w 0x169c2a18a4a8c63 0x2f8c5fb83770bc2 0x124c3db84f909ee 0x25aa338c49b0e82) (w 0x125c00084930c62 0x8424d8741092a 0x1ecc3de80ef07de 0x171a048c091098e))) (q (q (w 0x2fda318c4fd05c2 0xaa2371cbe717c2 0x18c437184c7182e 0x25bc22a87250042) (w 0x3bc2178091089a 0x2dea048c0010f66 0x186401486a1173e 0xf6402c852f12be)) (q (w 0x22641d88405091a 0x3be1c180210926 0x27a40828add0351 0xf62154c48b1482) (w 0xddc1d588fb15fe 0x1edc15483f7080a 0x1641ec42a98706 0xbc1d588fb12be))))) (q (q (q (q (w 0x2bd4321844906ee 0x186435084c1089a 0x13b40e1839d0552 0xe0c07784c71592) (w 0x24401084930f6e 0x224c4b740ef8002 0xec43008b89089a 0x404880210926)) (q (w 0x2ec2154c0ef0f62 0xf4c272452f86fe 0x1806297867f09ea 0x982371c2a912d5) (w 0x1ef427284f710fe 0x121c1d586010f7e 0x124c15484c707d6 0x437187b70042))) (q (q (w 0xfac24383d30122 0x180601084930122 0xf7c3df826109c9 0x10d44b58379077e) (w 0x1a84352891910e2 0x3bc3d880910982 0x18043de82a9098e 0x113455b896e84c3)) (q (w 0x1edc07782a904c2 0xda048c0910002 0x70c52540379606 0xdfc5b9828f09ca) (w 0x132417f857f0af2 0x28cc29782b081df 0x22940aa42618992 0xd6415889b082ab)))) (q (q (q (w 0x9843df81550716 0xdc3d880ef07d6 0x1ed4264877b0f76 0x125424b84930f5e) (w 0x2443d9802117ce 0xb542e140ef8002 0x256c3d5415589fa 0x18843288871143a)) (q (w 0x1aac352859b07f2 0x13041bb87250f7e 0x11bc1ef887b175e 0x3bc4b58b110f6e) (w 0x1ecc00080910042 0x34403585e68553 0x1d7443488b301ae 0xb244cf85ef068a))) (q (q (w 0x8e415a85c30f7e 0x1ed456187ad06a6 0x1eac31087790f5e 0x287418181010356) (w 0x19ac48c85df17ee 0xddc35586a10b36 0xf8c1ef84c10e0e 0x2c4433882a90f62)) (q (w 0x24424987b712d6 0x1ecc24d87410002 0x25ba077c0ef0042 0x3bc4b58261006e) (w 0x8424980010122 0x165450b8bf6806f 0x25bc23780368203 0x2443d9844d0202)))))))) (q (q (q (q (q (q (q (w 0xde07780210002 0xdc048896d0001 0xe1c0d3894c81df 0xa2c4af82731496) (w 0x122c2be82f7015e 0x150c2a08a25119a 0x4063db85db0bbe 0x3bc080859b13b9)) (q (w 0x401084930f6e 0x10da000c091006e 0xfbc21a402187de 0x2462c18904806f) (w 0x3be1be84070889 0x40623c89450875 0x1712130c8f505dd 0x2efc2e042a98b46))) (q (q (w 0x32451842ff8bb6 0xefe2ce85de86b3 0x16b2237c2dd0b8d 0x19c62e18601884e) (w 0x15ea371c4a716c9 0xf2403347078992 0x1c96085847a8793 0x5d23a0c4c91135)) (q (w 0x23b23bcc02f015a 0xc943a1477b8b06 0x1eae24c849b0fb2 0x148a3d9c49917c9) (w 0x21b426047b583c6 0x129c53f47b7859a 0x1efe2be87d48f77 0xd523e0c2cd0fad)))) (q (q (q (w 0x23945e748778612 0x1324293487f8932 0xf641ee83b89127 0x112420e88b49137) (w 0x22e2476c9f3070a 0x22245e7494d8ace 0x16042c187be9113 0x256e2a687d08f7f)) (q (w 0x2da24afc54f0f51 0x1f424b6c45d059a 0x4442fa496f8aa2 0x153c3e9499f821a) (w 0x27a61648c009363 0xc4c1a982850ba1 0x8bc11885ee850b 0xc2c4cd8bce8463))) (q (q (w 0x43c08985f29417 0x287624d8b769423 0xb1e18282c706a5 0x1dfa4ebc4b313ad) (w 0x28963e7800d0016 0x291a529c5830ad1 0x1c5124a578936 0x109c20e8578944b)) (q (w 0x29be24c8c1e94db 0x1d7a529c4c514a5 0x8cc43f4a71868e 0x1ea43e187c50fb2) (w 0xd1c1a0833b136a 0xddc2138a890f96 0xe6c1f183db0e12 0x1ea253ac7cf177e))))) (q (q (q (q (w 0x29d43e9854f068e 0x1f2453787d894eb 0x52c0628a41136a 0x1f1c26086ab0c42) (w 0x29b2537c5070efa 0x272423f4a778992 0x1a445a4a7f87de 0x24d431087c31166)) (q (w 0x153c26087a90d56 0x227c1ed83cd0fa6 0xe6c22687cf06ee 0x257a541ca750ebe) (w 0xf6c3bf87d3010a 0x22d41bb80590162 0x2a241d88899091a 0x257e3e78bbf0736))) (q (q (w 0x2a0e4af8a830f95 0x287e1f78a1f10d1 0x290434a4a918f86 0x225447880c508fe) (w 0x13041d281150d42 0xcfc3ea83d90f86 0x153c3d48a7700fa 0xe6c22687d307d2)) (q (w 0x1f2c541841d06e2 0x1a5653a875f12be 0x2a742e8809f1299 0x21a411c823d148e) (w 0x2f3c14281150616 0xce419f87c50f86 0x1f5204fc4990f9a 0x27c50d8a7714de)))) (q (q (q (w 0x1a8c33586211256 0x1c243ec84c10d56 0x107434a83e3136a 0x257c3e58a83084e) (w 0x2efc2268a750ebe 0x295426346958f9e 0x157418184e505da 0x1f6408a8a050bbe)) (q (w 0x2efc19f809f0f86 0x107421385510f52 0x1f3c1cd83db06ee 0x1aac2fe86210cd6) (w 0x1c2426086a31256 0x15343e9844d07c6 0x16ca4a6c6950fa2 0x13bc27a87d70b06))) (q (q (w 0x1f4c3ea84c709ca 0xbc24afc7d10a9a 0x25345384a1b8a26 0x1a543e885510f52) (w 0x131c5fd848a929b 0x1f0a52ac4f509ca 0x8ac19f81cf05e2 0x1dfc0d284eb0ac2)) (q (w 0xf5408280af04b2 0x29be243848b0afa 0x13943ec855d1409 0x1ea453784c712be) (w 0x21c435585fd0aa2 0x1f2c22684c10d4a 0xddc213841d129a 0x15343e9839b07b6)))))) (q (q (q (q (q (w 0x1f3c5df86950fa2 0x29be04083d892bf 0x25343e5895f0766 0x1a543e885510f52) (w 0xddc20e88cc8d2b 0x1f3c5df839b07b6 0x10342648520929b 0xe0c0f18a891132)) (q (w 0x25343e9854d0fa2 0x2434a87cf177e 0x25361e685228a43 0x1f54452c8a5006d) (w 0xde422684c912bf 0x149c34a83830f92 0x1f4c2a687d103c6 0x177a53ac5210f96))) (q (q (w 0x1f543ec857d150a 0x18844958037013e 0x1a8c35289130cd6 0xcfc3af84c10d56) (w 0x11341c187c9068e 0x1f2c004869506f2 0x109c1f18709177e 0xe6c1ed8377083a)) (q (w 0xf4c2908a750f9e 0x29dc4af409f8d2a 0x1f2c34a8379089a 0x1f241ed83771512) (w 0x153c3e887d30706 0x1f3c04f87a90aa2 0x12ea04fc6950736 0xfbc4a344bb8932)))) (q (q (q (w 0x22943e54521806e 0xf345a187d51712 0xeb41c187c9177e 0xde422687cf06e2) (w 0x1a8425d48a58d2a 0x1f2c4a3c0371232 0x1a541bc844d1512 0x22941bb8a050fb2)) (q (w 0x1f2253ac7cf0736 0xddc54487cb128e 0x11343e7839b114a 0x251e34a83790faa) (w 0x1444e480d710d1 0x148423f82ef077a 0x1df419287c3022a 0x1a442fe862107de))) (q (q (w 0x1f6401b868b1286 0x126c2904a838606 0x25c54187430212 0x1f642ef83870efe) (w 0xde422687c9128e 0x1094283809f0d2a 0xddc54487cb084e 0x1f543e7839b114a)) (q (w 0x1a52290c6950706 0x148453849478706 0x14a424c85d294e3 0x1f0c3e2830b14ea) (w 0x2c543ec83410676 0x29c43d4854f0fa6 0x1f2401b868b1256 0x1f54290875f128e))))) (q (q (q (q (w 0x1f2c34a8379089a 0xe6c45283771512 0x126454e45218f9e 0x1f143e182590616) (w 0xce419f857d0ebe 0x1074213844d068e 0x251e3e7839b06ee 0x22941bb8a770a41)) (q (w 0x173a290c39b0f9e 0xf4c34a48a58a1a 0x154e2c1855294e3 0x29d624680b1090d) (w 0x1a541c3877f14e2 0x29c63e78bbf013e 0x177a541c7cf177d 0xf6c4a34a9d865a))) (q (q (w 0xdc3ea85510f52 0x1f4c25d86a11232 0x11341c187c90a9a 0x1a541bc8a710f96) (w 0x251e3ec85210fa2 0xcfc27181e90455 0x176c2af854314da 0xddc4a3895f084e)) (q (w 0x11343e783d707b6 0x1ea404f83790736 0x1f242a687d30aa2 0x1a5429087d10706) (w 0x27e5418a710f96 0x242290c19d09cd 0xf0c1dc46958616 0x11fc4a28434928f)))) (q (q (q (w 0x28963e78a2492bf 0x29c65a184c915c1 0x15ea541c3a106ed 0x522556c2690b32) (w 0x248c2454aaf8212 0x2efc02c8488956f 0x170255fc3b307b2 0x97c2b54ac19776)) (q (w 0x15a44c282a09587 0x17042e38581056a 0x11143bc8448958f 0x13bc0ca8996959f) (w 0x27d24cbc4e509da 0x266c1aa49f593de 0x26f615e89bc9337 0x1122568c90906ad))) (q (q (w 0x2ac0bc4ad38022 0x123420f8c0295bb 0x2bce1ca8ae18922 0x15fc2bc828f04e5) (w 0x2bee5d4844895eb 0x15fa57fc4030afd 0x2c0e2018579051e 0x100c58182730afd)) (q (w 0x2b4615e8ad09607 0x139427681c30351 0x27cc20e84489623 0x1e7c28e4b13870a) (w 0xe84275479f8a4e 0x111c50c89f4962f 0x2c661c184ec93eb 0x2c42579caf307b1))))))) (q (q (q (q (q (q (w 0xfac2b74b258706 0x2d2612f856c965f 0xfa25a7c967107d 0x97c14e4b558796) (w 0x135426b8ac896af 0x279457d8a4096b3 0x10f445a4afb8706 0x13344c4443d883a)) (q (w 0xe0c2754b5d86ca 0xe841cc844896c3 0x1984480829c96cf 0x2e060e3810296e3) (w 0x2e0e015802d09d9 0x2f3a5c3c3810891 0x107c2464b8f8466 0xfa255acab5081a))) (q (q (w 0x107c2064b919456 0xddc1fe8ab69727 0x2e8627a84e6972f 0x7045d4c4270b85) (w 0x2eae2738b9b151e 0x2f6a58bc37f162d 0x14f436f4bad8736 0xa2426b82fb0a3e)) (q (w 0x171450b85c10d36 0x12045d786ec9763 0x147c29385df09b2 0x15e42bd82fb05e6) (w 0x2a0c2e14bb58b2a 0x2a0e139869b0322 0x15e40598bb1176a 0x9ca5d8c5950af6)))) (q (q (q (w 0xf14145852505f2 0xbe629d85db0bba 0x1b7c29e83230bb9 0x170434d828909ae) (w 0x2ec2292c5c5142e 0x2cc17c852514da 0xbe62ca857b0af2 0x147c29384d9113d)) (q (w 0x15e40598a8305f6 0x149a292ca6d0af6 0x147244fc51f078e 0x149629283cd0786) (w 0x1d42541c0d9086d 0x2ec63f48771020e 0x1dc25dac5390a3d 0x2eee3e9894b0d4e))) (q (q (w 0xa725e5c54f0ff9 0x153c3e98bbb123a 0x5e41c384ed032a 0x1d4248ec259076a) (w 0x153c41487710212 0xbf41588143123a 0xff42118341067e 0xad41bb8b290f2e)) (q (w 0x824293889f176a 0x1a6c0ee851f0416 0x285c2e282890dbe 0x2cc29285c109ae) (w 0x28c2158c57b0af2 0x13ec158469b81b2 0x1aa2158c5250b82 0x149641d800b000e))))) (q (q (q (q (w 0x1f9400580070f05 0x107c207491d801a 0x2c34f4b298906 0x1db4006876d000e) (w 0x177421485aa9777 0x1e1a5edc5e1179b 0x1fe4003800b001a 0x158c1e685488ff3)) (q (w 0x130e26185b68a93 0x1d1a01ac3870069 0x13242764be182b2 0x2f9626484e697c7) (w 0xc8c29e8bcd17a9 0x2f9e20f840a979b 0x176a2d5c9cb0b55 0x14f428f49cb97f2))) (q (q (w 0x16a25f9c1db17d7 0x126c3ab45ab8b56 0x11743984bf78932 0x126c3a24bf9905a) (w 0x300629a856297f7 0x20ba603c5830985 0x2fde5fb874d094e 0x82608c5950bb9)) (q (w 0xf3c2a3468d8d1a 0xd42609c5dd0bbe 0x248c25b4b7196e2 0x30562148b1d0796) (w 0x2ed260bc5390a45 0x7142b14c1983b6 0x140c1ca84e49837 0x178e2f189dc8a07)))) (q (q (q (w 0x26d260ec79b06ed 0x1782583c535160e 0x158a60ac5dd182a 0x114c1574c2789ea) (w 0x1dd42c085e30ece 0xf6c25483670bb6 0x158c277876d13ba 0x144c4b8876e8953)) (q (w 0x23c4177847d074a 0x12fc35586a10bfa 0x12a43b4849b0216 0xcbc39f82030606) (w 0xf7c60a83230ec2 0x4c2254c76d0a86 0x2efc49e45e380c2 0x30a62d18bd70eda))) (q (q (w 0x285c2e385d51835 0x306e3b68bbf0a02 0xc0c3b18b0f06a5 0x170c2ef82b505ba) (w 0x30b622685011857 0x284e2f083031425 0x30c62a0876d10b5 0x11346188b0f1425)) (q (w 0x140460d8c2d0b42 0x284c19a87629427 0x306e2d089dc9427 0x30a45dd8a13142e) (w 0x7042734a138eda 0x14045ef85c7098e 0x17025efc93d0b2a 0x23941a94c298b46)))))) (w 0x2c7439f8309185b 0xb643b185df0926 0x168c3b682b50522 0xc3189fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1089990971155439762),(16,12618090910408166268950),(26,747680011046158471),(27,12618090910408166268998),(31,3394610782210705539086),(39,995415378108162204),(72,37783396492985339442855992),(79,14564114486),(81,916177787583101432530488442964),(119,1094493471136882835),(128,27808651550416138681237526),(143,707150362641645626),(145,4612172457219889520669),(170,136905573720233),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,23757406307),(205,1324083581899038726),(212,819750800968704134),(222,125732122414916735919767560),(236,10994736874783114616842),(243,837765199746654346),(244,1053944578930204810),(280,117269494144196338226946082),(283,9150666049830000468166),(299,8855301946026721869968),(304,1562782060006162458),(305,11289920813158069854226),(306,11289920815357093109778),(310,23623311447),(313,837769598330101906),(314,1089973376620331187),(315,1089971177462849682),(316,1089973376486105234),(317,1089973376620322962),(322,14020966716625669070901),(339,837771247530205330),(340,1139547609419415733),(341,3039575),(342,136905372745943),(343,66528238960728),(344,9187577560622870315190),(355,1441187618846318617),(380,9335174031210683580598),(383,9335174031760506552548),(428,2066283061724846432270),(435,76473745632148873740386504),(436,14794739153262386675778),(445,179225227747334),(467,14020088512500852293692),(468,1486246156249423882),(479,1139544311153000629),(484,914325292021031050),(505,12470404365078758055954),(506,12470512453668838203410),(509,113650833504979999760326712),(537,132506923581645),(542,1026940026482221198),(567,1121523865061171369),(596,1139543208487010334),(599,1026942225773822109),(604,1135028616293875868),(605,193522435842136),(609,544999332760977464),(611,16242262243),(613,130307832815788),(615,1621353595046060072),(632,9335169527061703000269),(633,113652309244507547402698824),(641,132506319397033),(642,1117024664621220008),(656,127558516859049),(658,8929034874177625145458),(662,20771479616325677961960456857401491490),(663,16711958729),(665,13429734148749316948012),(674,72846340947971635288604845),(675,1080994218401956012),(676,9298244509318241452204),(677,1135039063399170220),(681,13023964332520536506428),(683,4612231017211802386520),(706,123616834470152191827386402),(711,13724918087124272185396),(712,13724936101522781667380),(713,13724936103172250435636),(724,1135043461982863540),(725,9150688575525389566132),(726,1135041812513849524),(727,1135043461982617780),(753,7490215850328657715346),(755,14351864145614343323654),(756,1860017436120989718),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3449143),(765,3514460),(766,3547451),(767,37782916774058281973399612),(768,1135041812513890484),(770,3481873),(771,3547409),(774,3449113),(775,3514649),(776,3547417),(778,3416349),(779,3514653),(780,3383583),(783,3514655),(784,3547423),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,14499591248083033849922),(789,217710819360814),(790,1139547611231617208),(791,3186983),(792,136903694557337),(794,215511796105262),(795,2150183021712667094620374800023562),(797,3350827),(798,2271877479334687806636249575604240),(800,3186995),(801,14497276051),(802,93696068076206599713513494),(803,3350835),(804,2892087),(806,170976138674190),(808,3547447),(810,14497276114),(811,3416379),(814,1693419988129865753),(815,80273610948675),(821,3547457),(822,3187043),(823,13097638698481107927106),(824,76171514204269013099806900),(825,3219811),(826,14942313105852063088706),(827,15052993570294320398402),(828,3252579),(831,626472924366164552817562976456),(833,3187027),(834,3318099),(836,8707921672960638042284),(838,4243165518152600313878),(839,3514711),(841,3318105),(842,37783396492985339442847800),(843,2842911),(845,3209985700644520189966),(847,711649014735487006),(851,1288077325875011610),(852,1089951383434608754),(854,1080944184179867760),(855,1116972981198831736),(856,1053922586415644778),(859,1288077325875011598),(862,118761685377159),(863,14610325769466728251436),(864,2271899778577775247328590166507564),(866,8929287106547042967691),(867,76171071410338254386724999),(868,6862999541770378952839),(869,1292566082363998234),(870,11585118278274758623261),(871,83019033731098),(872,3416435),(873,3449203),(877,2515308503280075497729613917339700),(879,8412526043962317013138),(881,563013731001794589),(882,226503757889592),(883,1441187618846343197),(886,9003105606939157643476),(887,238048629981232),(889,2842716),(890,13557153927),(891,9335169526511544508630),(894,1080959577744744497),(898,14429675667),(899,134156727967922),(914,12765561280206010277917),(928,74962367014719950161510598),(941,11326598117525976858630),(956,116009685147786),(957,37783396492987538466111536),(959,819735405792378934),(961,837749804301860922),(963,864771402066083904),(964,10551947485560401289245),(966,963869287847886934),(968,981864992377716826),(969,7822338331537795268742),(971,133605831188693),(973,133605831123122),(975,8670987639222433071242),(977,1292583126337929242),(979,1135006073687965820),(981,6973711533054328791094),(985,4612095894376352800816),(986,1062978718233125003),(987,544983937785921561),(988,15168102535),(989,562998336295469085),(991,63475320946320323218677814),(992,9150404751430072582169),(1020,864790096045736000),(1057,118211795427475),(1068,864786795631353905),(1069,125358889926860),(1070,13557637262),(1071,2629919),(1072,176473696845846),(1073,2810177),(1074,157784281153584),(1075,1117024659184681049),(1076,1288079525166702614),(1077,6420237140058287759494),(1078,194068164837424),(1079,157784281120816),(1080,3449209),(1081,207262304403512),(1082,1445722008624889912),(1083,1441187618846277661),(1084,133606435258566),(1085,1026940026482163865),(1086,188568324718606),(1087,562999985562935344),(1088,66528238829624),(1089,2892063),(1090,194065882857486),(1091,3088695),(1092,37782916774043986845720624),(1093,2351192),(1094,3383611),(1095,1589803657770450970),(1096,1589803657770385434),(1097,133606435012778),(1098,48380592209942),(1099,117659422040150),(1100,129207382008018),(1101,8634058120076220022922),(1102,1094495670428688586),(1103,129207784546474),(1104,15302557841),(1105,1094495670428213395),(1106,14020088509751536091179),(1107,1950108670390165518),(1108,1080983767806247005),(1109,13651540937295543025707),(1110,10551947485560669921311),(1111,8855139778499468304443),(1112,118761685459079),(1113,1288079525166702606),(1114,1026940026280788110),(1115,1094477525801844870),(1116,282280554095039643588122443794),(1117,11437526296992653131814),(1118,11806479192865622130736),(1119,14430052502),(1120,1288059732078305294),(1121,851278747542053002),(1122,139104596893867),(1123,2629947),(1124,1445688469694595114),(1125,4611978784842518511658),(1126,120960977617035),(1127,127558516924591),(1128,1121523864993988761),(1129,1139547611231568050),(1130,2398346971950243561486),(1131,15570616455),(1132,3121244),(1133,12952387614),(1134,963850593868234838),(1135,3121523),(1136,3514721),(1137,2892097),(1138,2629724),(1139,1896046233139855382),(1140,2351196),(1141,3375196),(1142,1026938922607952007),(1143,50581897445424),(1144,3383643),(1145,2892123),(1146,2842939),(1147,2580767),(1148,1134987379708313724),(1149,139102919434394),(1150,1094495120471548102),(1151,194068164870192),(1152,3383607),(1153,36574286156372784414244886),(1154,4464634531777360658488),(1155,2629943),(1156,1445686270402805782),(1157,940929335145896711482962829362),(1158,2810167),(1159,1292563883072208918),(1160,16980418780),(1161,3449175),(1162,2810143),(1163,3247018808627060531226),(1164,3383639),(1165,3088727),(1166,8412553066109837049914),(1167,7896026205551691227270),(1168,9150548936445525671993),(1169,1139536064883155144),(1170,1117010367546597430),(1171,2892119),(1172,282280554205729115229634494482),(1173,3416445),(1174,1121530462063755417),(1175,14315123807345938333762),(1176,16980418748),(1177,16309330098),(1178,1062978718233223343),(1179,50583642456090),(1180,1400652473420890154),(1181,1139547611231699122),(1182,136905574195416),(1183,133606502391978),(1184,74959267578856266007511130),(1185,3416411),(1186,2842967),(1187,128657491845258),(1188,1139547611231748312),(1189,1121524414682103894),(1190,129206375235754),(1191,132504440135849),(1192,128653464576030),(1193,131957100101662),(1194,127556637876399),(1195,1134992872366907451),(1196,8929061886975671803965),(1197,128655075188790),(1198,2398328957551734079502),(1199,27506309415048039130251290),(1200,16309330130),(1201,1058470171004756141),(1202,9335151511563212128460),(1203,16711983288),(1204,1080983220869267598),(1205,16108044462),(1206,544986136809275417),(1207,128655074705455),(1208,129206173802669),(1209,138554573168812),(1210,16107872400),(1211,1441187618644942865),(1212,3039547),(1213,3383667),(1214,3039553),(1215,9187563984943204278332),(1216,7084382987553988771984),(1217,209461327659064),(1218,3039543),(1219,1445688469694595098),(1220,2028404384168011861222355525255174),(1221,1693481561117065272),(1222,4464634533977927376921),(1223,9298275992726473170974),(1224,1860050425496748082),(1225,9150639008432972570679),(1226,13651153631026661179442),(1227,68311614263863674535338006),(1228,1116976274834137143),(1229,2398346977998698528794),(1230,9150422825756194070571),(1231,123615100291544634567647238),(1232,132506453704908),(1233,3121467),(1234,129207784136843),(1235,129207314727054),(1236,129207784038539),(1237,1441218405574565936),(1238,1139543212648317098),(1239,1666466560019808306),(1240,131953609588783),(1241,139102985822269),(1242,1139544862318485724),(1243,7084261359569871495198),(1244,13651108582383788974135),(1245,9335079442422691348680),(1246,2398346975799809351702),(1247,1139531664621740211),(1248,139100838338653),(1249,139104060407989),(1250,11585073225236054728730),(1251,1103514963975757970),(1252,32039338462675541940060166),(1253,139104597278893),(1254,503637179181652529255754080857739783372866),(1255,15570755719),(1256,1121529914053034197),(1257,129207314825370),(1258,124258102853737),(1259,1139547609218121885),(1260,32040186972370535933100038),(1261,1080943079768596527),(1262,16175104212),(1263,14020088508102268911676),(1264,9150449786876590481433),(1265,1094495120404332698),(1266,14430060686),(1267,7084252354570109820987),(1268,1441220608355999797),(1269,1026942225639629000),(1270,8412710711340798935190),(1271,120410617782426),(1272,1103507267595632840),(1273,118211594076295),(1274,8412701704141543784598),(1275,1026940026280837319),(1276,1089992070801309901),(1277,13872496542762007986201),(1278,1693488158186733624),(1279,16616688732438838669006218255830958086),(1280,9298280542513307254996),(1281,139104060407869),(1282,139104060383445),(1283,990912329109119178),(1284,8043744272225300602907),(1285,4611978784841981575194),(1286,414379548592275504),(1287,1139539913039519898),(1288,122407096840658888262115334),(1289,76473745654644328734375966),(1290,1094498968963555482),(1291,136905573990569),(1292,118211594494102),(1293,11585037204685372932122),(1294,3357703773920434716701),(1295,34759975017706603835285526),(1296,19260997720),(1297,414379546310295574),(1298,819754099772031030),(1299,1288077324264357913),(1300,3394610777814538117142),(1301,1646758),(1302,134156727967954),(1303,1292566082363932698),(1304,2066283061724846407694),(1305,1139547611231781084),(1306,1441220604597829661),(1307,132506990420137),(1308,48384350666774),(1309,48380592209934),(1310,1288061931101593622),(1311,391851652568793113),(1312,14430126230),(1313,1558314196654440474),(1314,23287529560),(1315,414381199403401242),(1316,35063091961364546388115530),(1317,810743601982406702),(1318,1139539913509396685),(1319,139103993348301),(1320,8966203112692062511307),(1321,13651613000388079149138),(1322,616567892931500476081207132358),(1323,409875950105501722),(1324,1396214294534086678),(1325,1292563883072307222),(1326,2066283061724846440470),(1327,3247018815222519611406),(1328,134156726722611),(1329,132506319249577),(1330,396364598044999705),(1331,68726725247036),(1332,25569230936),(1333,563013732344225880),(1334,133605831155925),(1335,111063963394187),(1336,9298253519816232632522),(1337,130307430449352),(1338,120960977551507),(1339,133606435135701),(1340,8966176068551625236614),(1341,129758143275051),(1342,15167963271),(1343,470969905621178990970151087914569603039238),(1344,118761685926023),(1345,12617969311018801094687),(1346,851282596369686674),(1347,1589839395187032124),(1348,129207314882773),(1349,10588976081698453446681),(1350,414379550068850710),(1351,9187523508080217604270),(1352,3772978831213485594980855520157718),(1353,1711502556964552764),(1354,127558516924585),(1355,136904365760681),(1356,1121529913046130869),(1357,1121529911972389045),(1358,1139544860908757149),(1359,414381199403401290),(1360,891790797719691346),(1361,75263639121825537983979703),(1362,1094493471136735379),(1363,12765561280205473407007),(1364,76171477315282266889027794),(1365,132506453704904),(1366,1121529913046163637),(1367,1288079523287638030),(1368,1121530461929537689),(1369,3514715),(1370,599229175598864247485581377675),(1371,9335079442422691332250),(1372,11437373169657520209951),(1373,73752592536779443454320793),(1374,1139544861982810325),(1375,8412701705241055772811),(1376,76171514204269013838307544),(1377,13651113095330338922551),(1378,132506990280809),(1379,5050894460773731803735194545209366),(1380,15571108055),(1381,1058471270986375368),(1382,1121529913046376658),(1383,972895730300936330),(1384,2398324453952576495638),(1385,73148055835491134084399250),(1386,238048629981240),(1387,1292583676697788442),(1388,157784281153592),(1389,34758794281953104282992662),(1390,98416425255046),(1391,1139544860908806301),(1392,1026941125121343642),(1393,9298240006267967594700),(1394,1540278906819895321),(1395,91819019985034),(1396,134705946779861),(1397,1666466567536140370),(1398,8966144556550051135635),(1399,129207382007962),(1400,819750800968704143),(1401,1026941125120966798),(1402,8966135548799832473746),(1403,7626953570371634206016490371997718),(1404,224305204486150),(1405,125358755201166),(1406,120960977616923),(1407,1094498968963571890),(1408,1288114711418036255),(1409,73450582456316567458594962),(1410,8412701696994047139994),(1411,1139543212648267957),(1412,9335169527061367455956),(1413,968389378673074311),(1414,3514456),(1415,2629720),(1416,1017922379652120710),(1417,118211795402887),(1418,9335137998015148269772),(1419,14564270246),(1420,15168364710),(1421,972895731106177177),(1422,1139536064882999453),(1423,9335115476166841434269),(1424,9187573055923731234990),(1425,1666456664415027250),(1426,1017931725500956806),(1427,1558357077675171922),(1428,1089992620019769490),(1429,9335169527061367455961),(1430,8929206035155875692742),(1431,1666447868322136114),(1432,132506319397062),(1433,132506319511753),(1434,1558361475721682970),(1435,1094495119531794579),(1436,1089990971088363721),(1437,13652184952592550150194),(1438,136904366022857),(1439,132506990485680),(1440,76171477315286115313942738),(1441,133606502392010),(1442,1139544311555875029),(1443,127556637876393),(1444,13651113095329265180727),(1445,127557778874534),(1446,1139544311555596466),(1447,15369437304),(1448,990912328102043805),(1449,1058466873409224843),(1450,131956228030608),(1451,11437499272096421175334),(1452,1876183),(1453,1085496717980950733),(1454,245127845437653925773738852358),(1455,113652309244507547402698829),(1456,15571017894),(1457,414379550068850758),(1458,563013731270459452),(1459,128107534688406),(1460,414379548592275512),(1461,1540347076943732806),(1462,3039324),(1463,1819479540909793286),(1464,19647258430258388293517350),(1465,15168250022),(1466,9335110968170442760379),(1467,3394597262067853819933),(1468,193522435817501),(1469,118761685434503),(1470,14430126281),(1471,50579615465494),(1472,65288783458239153595138196),(1473,15167774855),(1474,1139544311555645621),(1475,118761685852310),(1476,8929215044004330766538),(1477,1860102650487038022),(1478,1666456664482406482),(1479,11806479192865622056977),(1480,131955086901392),(1481,1089992620221554834),(1482,990463861641951598581708914770),(1483,76473524235186243397812378),(1484,68726724976669),(1485,1044959370579132584),(1486,1139544862318362829),(1487,2883801),(1488,136905372745894),(1489,136903627710614),(1490,136905573728345),(1491,238056683085872),(1492,1121523865128444088),(1493,9187523508080016277678),(1494,8892398125847609549012),(1495,1121521666105204940),(1496,8855274911783164182555),(1497,118761685704839),(1498,1085496717980573866),(1499,1121521666105114777),(1500,48384350765078),(1501,810742502202261534),(1502,76171514204273961640632536),(1503,15302631641),(1504,76171514204273961640591561),(1505,1139539913106604205),(1506,1139540462862180509),(1507,1121523865061171353),(1508,1441220604597854264),(1509,131954280759343),(1510,76473708765686170228523181),(1511,1441220604597854256),(1512,1121528813534773422),(1513,1139547610493149365),(1514,1139539913106481325),(1515,1139547609687875765),(1516,396364600662286361),(1517,9335169527061367193780),(1518,1139539913106366621),(1519,1139547611097399465),(1520,864778549897723932),(1521,133606434980006),(1522,133606435258534),(1523,995415378779332754),(1524,960671696029296940649682370594),(1525,1139539913509019818),(1526,4612208486566060326968),(1527,1094498968963268755),(1528,76473745663678469782593736),(1529,1139539913509036205),(1530,9187563984943204278331),(1531,138553096110173),(1532,1117012564556595289),(1533,837755298839748666),(1534,1288059732078313497),(1535,76473745663674071132086487),(1536,1139543212648366256),(1537,125359158362312),(1538,1121530462130856089),(1539,4612231017210393067576),(1540,12619041168280206852168),(1541,1139544862318100653),(1542,626472924476876542457211945160),(1543,626472924476876542457144828104),(1544,1139547611231781052),(1545,9335151511563211866284),(1546,1139540463399272636),(1547,1085496716369961130),(1548,1085496717980590253),(1549,1139547611366039780),(1550,8966144564796388343986),(1551,284758248964468036412927131682),(1552,12618482721376321060879),(1553,111063963148427),(1554,1103507267192979656),(1555,136905372827824),(1556,1139547610493419701),(1557,5132066197616472013262972586229790),(1558,50581897445432),(1559,921139219441970303187357958226),(1560,5132066196709814384420758235865118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1712619c5350bb9 0x2eec2d18c291862 0x284e509876117be 0x30a6509876d177d) (w 0x305418188ff0981 0x1d8c1cd844d0eda 0x23fe11682510abe 0x30aa618c2dd0b85)) (q (w 0x158c2a083770b42 0xe6c226876d11fe 0x30a427a8a131776 0x284e2d185da91ff) (w 0x168c2ef82910b85 0x23fe27a8c2911fe 0x1412614c3e706ed 0x16fe2df81cb0742))) (q (q (w 0x24fc5a180631185 0x30ae2a7875c9187 0x21e261ac4990ed1 0x2d0a61bc3a1072e) (w 0x30ee1d68c39879a 0x30f63b68a7706ee 0x67413980090f3d 0x29e45dd8c3f833e)) (q (w 0x13242bc857f0b32 0x30f61bf8c3c9883 0x1dc4273819d1855 0xddc5dd843309fa) (w 0x13243b685970b32 0x31161da8c389887 0xbe41338a971775 0x1a7c1da8c4514e2)))) (q (q (q (w 0x310c2bd893d0166 0xdfc1c384c9187a 0x1a7c1d68aec987b 0x30f410081df1686) (w 0x2bb61bf83870eda 0xed41bb84010d3d 0x1db45768527113e 0x2bb61bf83870992)) (q (w 0x2eec61ec4fd09cd 0xeb45a1853f1882 0x165c2cc8377113e 0x13243b68aed0af2) (w 0x2d8a576c37f070e 0x2d8e3bb849908a6 0x14d4620c54f0ee1 0x149c0f1875d16c6))) (q (q (w 0x1da434f83b51686 0x1d9c1f583fd0802 0x30fc2734b638992 0x80453c8bbb09f2) (w 0x13245a1852714e2 0x15e42cf859b07a6 0x30ec1bb879b16c6 0xe1c1bf8aed0eea)) (q (w 0xde4264876d0706 0x10241db869e95db 0x14dc27b837696c7 0x14141b58a709877) (w 0x166461fc59d1876 0x2eec133857b0f36 0x78c0ef8b431622 0x70c3b6800300c6))))) (q (q (q (q (w 0x2bb443c84c909da 0x2cc0d2869e83bf 0x2ab42bc857b03ce 0x6940f34aad8b32) (w 0x15ec05982690d3e 0x167c61f4c438af2 0x14645dd8aad1886 0x13b40e1876d0402)) (q (w 0x77c57688790992 0x153c4ee87708a33 0x310c2cf875d0eda 0x2bb427681df031a) (w 0x126423c4c3f8992 0x21c422985b2988b 0x1da43b38c450d32 0x69434f8b63080e))) (q (q (w 0x2aa43bb83eb187e 0x1dd42c0859f0b3a 0x1db40c68aad1886 0x21e427784c909da) (w 0x2d0c1d281df15da 0x1b2434f45198a32 0x3102556c0b30d93 0x15ec3cd85af09ea)) (q (w 0x76c3ae81df155a 0x14645dd85c903ba 0x21e426484ed0386 0x9bc5884aad95da) (w 0x1b2627686c9000a 0x2ab43bb84a91881 0x7743ae86c90afe 0x77c28c8bbb03b6)))) (q (q (q (w 0x21e426484ed0386 0xed434f41df95da 0x1dc42a7875d034a 0x149c57684ed0a6a) (w 0x146626481df0a3e 0x6340d1833f04e5 0x16bc2bd86c99856 0x13b40e1850506da)) (q (w 0x6343b88aed10f2 0x147c28c889f0a96 0x1e6a3aec4c903be 0x1d7427d83770d92) (w 0x21e43b687710a96 0x227c28f8aed09da 0x1b2628c84c903be 0x114c16280cd132d))) (q (q (w 0xbc01381030e42 0x1d9c3af84ed1622 0x15c03081428ebb 0x1cfc3ae81a50d3e) (w 0xfe41fe87690246 0xa2414685790ec2 0x167c13382690516 0x2eec3cb8a770f36)) (q (w 0x13d45da8c3b0eea 0x1db428c87770d92 0x2bb443c84ed0386 0x147c2948527074a) (w 0x1e6a091c4c903be 0x2ed461d8bbb04d6 0x21e427681c30eda 0x13240ef851f15da)))))) (q (q (q (q (q (w 0x165c3a045198246 0x13ec1bb46c986da 0x2eec29e86c91552 0x1db4059826b0af2) (w 0x2bb443c84ed0386 0x13240ef889f0a3e 0x16ba091c5190246 0x152a364cbbb0a7a)) (q (w 0x13ec364818d0b3a 0x48c2bd879b06ee 0x77c28f889f0a32 0x2bb443c84ed0386) (w 0x402091c76d0992 0xe74282410187de 0x114c22a873a83bf 0x1b2622e872e8a33))) (q (q (w 0x9e23a0c45d0e41 0x15d614785750166 0x1d7628c86c9103d 0x1cd2554c8df0b9d) (w 0x115439c4aad88aa 0xf461e8806695db 0x2eb25b1c1230ee5 0x171c2a485c3084e)) (q (w 0x30ae2808548975b 0x1a0261dc6210295 0x14ec2f046818c76 0x310e2d38376987f) (w 0x30542ef83cd13e1 0x23ba4f8c39b177e 0x81c26548ef8612 0x2ca60588b288997)))) (q (q (q (w 0x1b221e4c0570791 0x166c55e46c988a6 0x1b7e00686de957b 0x2f02362c4d50d89) (w 0x5cc5ae4bc186de 0x2d760c68bcc82e7 0x30aa5e6c45517b1 0x63c2a24bd9830e)) (q (w 0x14b6268852c8a8b 0x2dd2615c4651671 0x180c03a4b75895a 0x1f9448e40758bda) (w 0x1e6c2d7857a8c07 0x24760148b0a8b5f 0x2c2e00180050261 0x122a622c31717d9))) (q (q (w 0xec45794c478926 0x135c26c85629893 0x139c5b985049897 0x188c32982ce989b) (w 0x194e2c186e2859f 0x7ec0f346e38622 0x313e49f8b4300c6 0x1a7a628c2970b85)) (q (w 0xe9a629c0850102 0x227c2a54c558622 0x343574c578a3e 0x316641f80070016) (w 0x208262dc3791471 0x147262ec81d0b06 0x145c2b14c5f8abe 0x318e1f7856898c3))))) (q (q (q (q (w 0x31962a185ab1815 0x1c005800d02f5 0x340ba4c6789aa 0x16b621085ac98d3) (w 0x1bd2635c5830fad 0x100c54046f5810a 0x31b6093848c9503 0x2752637c0590d3d)) (q (w 0x10942e249d586f2 0xe6c2e34c718b42 0xa46374c73873a 0x31d6074872098df) (w 0x311a63bc6d10ad5 0x154c25e4c4787d6 0x48e091876e8aa7 0x97c14f4c798ee6))) (q (q (w 0x2aa6554856a98f7 0x170c61882d918cd 0xb4416a8c669863 0x2a3c5d589f698fb) (w 0x1c3584a8f89ea 0x2eae419800d0016 0x31fe006800702ed 0x32062e185d70ac5)) (q (w 0x16c45a789f10b8d 0xddc2a08c149907 0x31c41bb4c858b42 0x32142ee85df0a82) (w 0x16c45a78c8309fe 0x320e083874c98e3 0x292a642c4f51735 0x2eac2a88a4b8672)))) (q (q (q (w 0x1c6338177135a 0x16c45a7800d0016 0x2d3e63883270652 0x170a643c6d30c39) (w 0x15443f34c898b2a 0x31c42808c809917 0x320a5a7cb4f04a2 0x150c5254c71822a)) (q (w 0x15445a782dd05b2 0xb6429a85431756 0x3212640cb4f05ba 0x319c1698c83841e) (w 0x292c5a782d905ba 0xb4e5a782dd05b2 0x2d3c2b185bd1815 0x32041698329049a))) (q (q (w 0x1cbc1ac87c885a7 0x364064872e8b7b 0x42c08a873e9497 0x32060848744969f) (w 0x1ca43b080cb0fbd 0x1c9c06587c8991b 0x342924a4b9496 0x323e03788b28a4b)) (q (w 0x23f24fac40313e9 0x5e21ccc3990742 0x2a042be80ab0766 0xe641bb89eb0852) (w 0x122c4f789f513c6 0x8cc1aa43998806 0x278e06c82a091fb 0x111a540c10717f9))))))) (q (q (q (q (q (q (w 0x7745f54c9195ba 0x324e15e835297d7 0xbac176804d03b1 0x8cc037895c992b) (w 0x2d261f78b48992f 0x1b7264cc5a513b9 0xa04131858f0c8e 0x163e2c08ba484c7)) (q (w 0x23e1cf808f0079 0xe7e26d84d70b81 0x191e4ed88590ff9 0x11f242cc00904e5) (w 0x1834352426184c2 0x1f245258ada8c1b 0x2e962a6881a93b7 0x2f742a18c9b9032))) (q (q (w 0x207c3ae87b6993b 0x2f3c41047b78e5e 0x1aac3a5866b163a 0x205c24984bf11de) (w 0x40d284e8993f 0x237440c855d0aa2 0xec41e984c70bb6 0x2e5c21083ff0766)) (q (w 0x27741ef8ab7091a 0x204c24983db102e 0x12fc25388210936 0xc0c1aa866911c2) (w 0x97c3e44ca18e96 0x10b41fe881d0686 0xbb40ea82950002 0x206410482ef0662)))) (q (q (q (w 0xb9c18189b50bb6 0x68c1154295820a 0x75412f80010f92 0x7f417783d505da) (w 0x206440e89bb0406 0x2ba42cd84210662 0x32840828295052e 0x205c4ee83df05ce)) (q (w 0x1134330888d0696 0x126c40984930982 0x238425f84a71042 0x1d2c18183550cd2) (w 0xa5e2a887b0852b 0xec4650c819067e 0xa543ef82f7091a 0x12fc249849b1026))) (q (q (w 0xc0c1aa866911c2 0x1bc0a442958e96 0x328e037876685ef 0x19d246cc8d90ba1) (w 0x14c42e94ca5893e 0x32a63308bce994f 0x127e251849f0ced 0x29f2652c4a31949)) (q (w 0x24841a94a7d834a 0x32b60b187109957 0x66a657c4f90a41 0x2d5c00f8c9502fa) (w 0x22344808c7b04be 0xb0c15c85f682fb 0x2bbe0938aee992b 0x2b0a658c18904e5))))) (q (q (q (q (w 0x173a561c81d18ba 0x18bc0cd49839306 0x32ce00f862f8bde 0x12fa65ac1db127d) (w 0x5943a54cb78932 0x32ee1d88a749973 0x1d2a65ec5f5093d 0x6342d74cbf894e)) (q (w 0x128c4bd89cc9983 0x198422c845b0932 0x27361a9809117da 0xbbc2fdc5fb0cb5) (w 0xc2c24c81151987 0x331e08885e6998b 0x204a664c4f50b85 0xbbc08a8ccb95e6))) (q (q (w 0x24841a98661111a 0x1712666c7f3102e 0x232c4908ccf973e 0xc2c175865b11c2) (w 0x1c1c40c4cd18fe6 0xa8400d814a8e0f 0x2234177899f01aa 0x198424f86191202)) (q (w 0x24141a98bed08b6 0x2054402881f1242 0x1fcc18587c90f16 0x30f60ce8c3c99a7) (w 0x30e41bb4cd58992 0x204c1d8822710ba 0x20640e78817198a 0x1c1c2c08cd30b2e)))) (q (q (q (w 0x1afa61cc1cf0fe6 0x156425186bf8c4a 0x16042e785d103ee 0x19843788cd106aa) (w 0x223415a82bb056e 0x207412f82eb1196 0x1f243c588151872 0x1d9c0e787f30616)) (q (w 0x333452888129197 0x153408281151036 0x1984113888d05de 0xc2c40b892106a6) (w 0x1522528c7f3039e 0x206c4a58c270402 0x11c416d878c9873 0x924123839b083a))) (q (q (w 0x206c61c8cc9127a 0x141c2e48a510a9a 0x1f7c465857d0ece 0x924123878c94a3) (w 0x16642a6881b1872 0x141c0e785c919a6 0x1d9c4658a510b02 0xc2c6554a518fbe)) (q (w 0x87c2734cab8fe6 0x141c2e4894b1872 0x22343308cab0a9a 0x2074263825f05d6) (w 0x73c465850714a2 0x1f7c3f9830b0f92 0x204c08a8a42843f 0x2772465c3a50762)))))) (q (q (q (q (q (w 0x15f4528c81307fa 0x173c2e985810932 0x24ac46585230a52 0xd4c330866311e2) (w 0x30e63b3830b102e 0x30e42648cc118ad 0x30e63f985c91242 0x14dc655c3ad0a45)) (q (w 0x1e6c29783769983 0x205c61c84c9113e 0x267c35a4c399032 0xbb4561801f0326) (w 0x22344bd88bb18f6 0x17243c588051202 0x2b0e40e825f0616 0xe441e085590d81))) (q (q (w 0xe9c2e781f7082e 0x1bc445e85b70b6a 0x317456186610dc2 0x2054402881f1242) (w 0x20743f9830b0b92 0x18e40be43918f92 0x33c02685f30c66 0x31ec17582ed003e)) (q (w 0x97c480888d053a 0xc2c3c588050dca 0xebc291417d903a 0x2edc40983c18a6e) (w 0x13d44bf85c70932 0x2cbc2484417902e 0x4542938813098a 0x25ec17688cb020a)))) (q (q (q (w 0x173a31cc88d11e2 0xd542ac84c10b1e 0x18e433086a10de2 0x1cbc18584171036) (w 0xe440be82b5057a 0x207412f88190fe6 0x30e43b3817d8f92 0x172c25f4391841e)) (q (w 0x174c24c8a50882f 0x205c2c0857d082e 0x105e2a6881b0616 0xc2c2e7850d19a5) (w 0x24ac47084170fe6 0xc2c1a986630cd2 0xff4245458f8fe6 0x143417789dd020a))) (q (q (w 0x172c20b85ce8b97 0x25fc24984991026 0x153440d830b102e 0x163c49588e1111a) (w 0xd4c33086630cd2 0x277220bc7f30616 0xad44908cc90b2e 0x205c2a6881b082e)) (q (w 0xfca20bc3910ece 0x15ac2b786870b0e 0x3542888115133e 0x31ec17582ed019e) (w 0x1984480888d12f6 0xfce12f830b06a6 0x18040c682230a91 0x252c66485c709ce))))) (q (q (q (q (w 0x206c1f982b51242 0x17243c588050a9a 0x131c3e4881d0fe6 0xe4420b83f38a0e) (w 0x87e3b387df043e 0xe462bf879b0815 0x149a10fc347043d 0xce410f441783c6)) (q (w 0x161e25384be843f 0x163e08a85fb05d9 0x23dc0a645cb8932 0xec4291463985de) (w 0x242c29488190d83 0xf22372c30b0ba6 0xa2c14681430126 0x228c2468273031a))) (q (q (w 0x24ac11086e50926 0x45440981050cc6 0x223417681070e96 0xc2c11683550cc2) (w 0x1f7c10f82590fe6 0xfce1f987668127 0xbac04981cf02fa 0x8b41aa8661111a)) (q (w 0xc2c10f8259041e 0x24e3b387df0fe6 0x15dc4e9813f1131 0x32f209fc3b10a4e) (w 0x16e406780d508b6 0x24ac438829f1216 0x198c3328901111a 0x207c49083530cc2)))) (q (q (q (w 0x15542a484ef1296 0x1f243c58815100a 0x20643f9830b0b92 0x4fc40c81d7174a) (w 0xa3c1448cd1039e 0xc2c2e58813031a 0x206a09fc2590fe6 0x12bc40c854d07be)) (q (w 0x2cc09088a313a6 0x204c40b813f04e6 0x9643f9830b0b96 0x23842c3413f8fbe) (w 0x161e08382ed0cb6 0xc2c12c813f0e96 0x26f209fc7df0fe6 0x172e3e4872f1496))) (q (q (w 0x87c3b38093027d 0x5f40e78cd08127 0x9d41f9828f0512 0x87c12c820f0126) (w 0x179a049c7670fbe 0x73c115413f81aa 0x24e1a3809282fb 0x2dfa10fc3110b0d)) (q (w 0xfce08a82898932 0x2062049c3390125 0x6fc40d854d17ca 0x1e322c3c2490392) (w 0x206a372c32d065e 0x13e4600490b8a02 0x9044728356937b 0x178459f8b1c94a3)))))))) (q (q (q (q (q (q (q (w 0x14f465a4ac38a86 0x2b0c40d854d1032 0x16044c54b2f902e 0x23c459a857c9317) (w 0x204c1ab81150cc2 0xa6424984b1056a 0x1e342ce80bf0bbe 0x161c372822d048e)) (q (w 0x6742648b72817f 0x2cd659f89228533 0xad449084f51911 0x30e62c386e4974b) (w 0x197440f4cb59042 0x32d42ef85810b2a 0x21c443488130962 0xd5c33086650c32))) (q (q (w 0x32d611682bd1042 0x81c2ce85870f19 0x30e661c85e10bbe 0x2ff265eccb50f91) (w 0x41c1a786610c32 0x8b465e874b0612 0xd3e3e482bd0ece 0xc2415e8ad91501)) (q (w 0x18643308c92997b 0x24ec6264ccd97fa 0x206c2a688190992 0x1f7c1118587017e) (w 0x1d9c3f980931042 0xddc1ef8546817f 0x176c2bd83c70a2a 0x13bc2904547902e)))) (q (q (q (w 0x16542b8881f0b6a 0x122c1fe85470b02 0x41408a8813091a 0xbbc034817c8a8f) (w 0x5f644686190292 0x4542a384b11025 0x1984332887102fa 0x67419787f306a6)) (q (w 0x13f464445478dca 0x1b942a382b51242 0x122c2b884e68a8f 0x5f408281151026) (w 0x1e342da819d09de 0x16042ca859d103e 0x124c25f45718bbe 0x21c447085710b0f))) (q (q (w 0xd4c33086650cd2 0x11b458e4571965e 0x24842ca85c50bbe 0x205c2a38571056a) (w 0x28ac1bb45478fe6 0xdda2b8c8170a82 0x153440c8299187e 0x1e340ce85711036)) (q (w 0x177c2f0859b0b3a 0xa6440c4c4d902e 0x1e3459f881b0a9a 0x24da14cc59d0baa) (w 0x45414c857d07d6 0x124c2588b1d1026 0x151c1818b2f189a 0x12344094299902e))))) (q (q (q (q (w 0xa622a3c105022a 0x20843b387df017e 0x32d43b340bf8126 0xec40f442998f92) (w 0x1a4409822b00c6 0x5f446088690a8e 0x324c0ce86610c32 0x1f7c181832f0dca)) (q (w 0x1cbc52580931042 0x2cbc62645d58f92 0x24c41085d5126f 0x1cbc3b38a4b0532) (w 0x1d7214cc7df0126 0x11ec25e83eb11a6 0x186c30c89430d42 0x12c4409811510d2))) (q (q (w 0x2fc52582990926 0x20843b387f30fbe 0x126c39240bf8126 0x175640b89dc8533) (w 0x2cbe2a684c91031 0x198440988f10531 0x2e942ea835307fa 0x15ec1f58b2f1036)) (q (w 0x17563f983090afa 0x24bc05b84a50275 0x96c02485e70c12 0xbb417780cf01aa) (w 0x223430a8a3d0292 0x116433086630c32 0x2484482835308b6 0x17542c08595103e)))) (q (q (q (w 0x1f243c58815100a 0x3ec08387f30612 0x1f7c04988210e96 0x1cba05bc767017e) (w 0x2fc3a580b7197a 0x1d9c3f987c90fbe 0x2fe20a8592816f 0x4ee18185df1041)) (q (w 0x22ec63d81b11965 0x205440f89210b6a 0x1f2440e825f0f16 0x164e3f98305060e) (w 0x1e342a68bdd1031 0x65427381c91296 0x1240a445d5898a 0x3540b9811105e2))) (q (q (w 0xa8c15d8ba5819e 0x164c2d185d516ae 0x21c409d85810ad6 0x1864480888d12f6) (w 0x97c41086610cca 0xc1418387c9103a 0x2e94151413b8fe6 0x22344bd856b0baa)) (q (w 0x207412f86191202 0x2e965cf85c68bab 0x2f7464d41c98392 0x7243c64c4d848e) (w 0x168c2ea86a1189a 0x248415d85df0b02 0x1f2409d8357056a 0xc0c1168821041e)))))) (q (q (q (q (q (w 0x4ee3f98305060e 0x22ac40c41c98ece 0x151c40983b10916 0x17561758105022a) (w 0x1984446897b05da 0x1fcc0e4822d06aa 0x1f2440e825f0ece 0x175c28085628393)) (q (w 0x18c43c645d78dca 0x20642608bdd089a 0x17540be48ab8a9a 0x207412f888d12f6) (w 0x170c455890a82fb 0x1a841a982b51242 0x1b940ce817d0cc2 0x1fcc3e48a9d0bbe))) (q (q (w 0xfac245881282fb 0xbb42b68105022a 0x15c22eac88d12f6 0x1784561878d033a) (w 0x1684455881b0bae 0x1a841a989210b46 0x5f42c085d50cc2 0x1fcc0498821102e)) (q (w 0x1f7c3e4881d04be 0x1b840c9899082fb 0x156c2c285b50d6a 0x205440f892106ae) (w 0x17562a687f30f16 0x19b440d854d0325 0x6ac0ce85ef0ae2 0x164c2d185a10f1a)))) (q (q (q (w 0x24044bd88710ad6 0x1e2c40a86610cca 0x1f2440e825f041e 0x16043f98305060e) (w 0x7c0d6862e8b27 0xc1c12f88bb18f6 0xf4c2a3401f860a 0x144427782f109ca)) (q (w 0x1b44370856b0b6a 0x7c32589010cae 0x206c29a8819098e 0x207c49085d506ae) (w 0x207412f878b102a 0x17843f983050f92 0x7e18185df0b02 0x206461f8bb70c61))) (q (q (w 0x6742b8881b0a9a 0x7c2d185a10f1a 0x177c2f08c9d0b26 0x1f7c40b817d0606) (w 0x7e0498821041e 0x15042808bb70b8d 0x72400f41ad85c2 0x2dc3b380930fbe)) (q (w 0x20642a68242803f 0x5cc28f863f00d6 0xcc40f581fd0c4a 0x13143c588150bc2) (w 0x6b42a1878c82e7 0x1ad40c941ad902e 0x206c2a685850487 0x168c2b58173035a))))) (q (q (q (q (w 0x33c06a8ccf0b02 0xad449082bb056e 0xd4c1aa8a3d0292 0x2084107878b102a) (w 0x196436988e10126 0x196c30f888d0cc2 0x1f2440e825f05da 0x1fcc3a58309020e)) (q (w 0x1d9c00f81738fbe 0x30e40e4401f816e 0x223417681070e96 0x208411683550cc2) (w 0x9ca0e4c7670fe6 0x204c49b88a3065a 0x198444682ed022a 0x20843ef892106a6))) (q (q (w 0x144612c87f30126 0x2cc40d8b2f0af1 0x177c1968273035a 0x5f428885951466) (w 0x333a0bec0931042 0xd4c15a89210b2a 0x196c44688e10cc2 0x1d2c0b9810705da)) (q (w 0x20843ef81c902fa 0x9643b387f30126 0xa2c4df4173803e 0x17940b183d082fb) (w 0x2940c6828f0286 0x9ec13a8009015e 0x58c10583d0835b 0x2405780a50286)))) (q (q (q (w 0x17842b9857515ea 0xc243a581ad0bbe 0x1f7c00f81730606 0x7e3f980931042) (w 0x96412f80b71039 0x1d9a05bc7c90fbe 0x1b2c54041738b96 0xd3c09d41ad820e)) (q (w 0x1d2c39787671496 0x4ee3f981730612 0x1d2c18189371041 0x4ec3f981730612) (w 0x1f7c04980b7003e 0x204c57e89da8277 0xfac327861f10d2 0x192c36885810ada))) (q (q (w 0x1f7c3e48a4b18f6 0xc0c09d881d0bbe 0x7c39782bd02e6 0x1fcc04988210f92) (w 0x204a00fc0b70ece 0x124c3b384b10b1e 0x5ce08389868277 0x33c06a80410bcd)) (q (w 0x17bc0838a3d0292 0x185c30f813d03ea 0xaec15b82ed0cb6 0x2054402835506a6) (w 0x124c3f987c90f16 0x4ec3a58173020e 0x23d455340418ece 0x179c024804b05e2))))))) (q (q (q (q (q (q (w 0x51c0a480cf01aa 0xfb422f404b822a 0x250c350847b097a 0x2074025861b0c32) (w 0x17bc0bf86930c5a 0x248415f82bb08da 0x1e2c40a8805056a 0x4541c580fb0f92)) (q (w 0x8f465640fb8fe6 0x2054402804b0bde 0x3ec1ab88e90f16 0x12c458e881311ca) (w 0xc1c18483050e96 0x1fcc3e488170082 0x2dfa020c4930ece 0x12c4409804b822a))) (q (q (w 0xc240d640fb8926 0x1cbc52580fb0e96 0x1f7c05b801f0082 0x1fcc04988210f92) (w 0x26d200fc3470ece 0x16542ef40418b02 0x198444689c48127 0x3ee42e8b54816f)) (q (w 0x4ee35585fd1389 0x7a0b9c25f1039 0xca43c6401f8672 0x7264a58ba4835b) (w 0x2eb42e384270a89 0x206c4a58c271992 0x7c1a441f5902e 0x64c251866e84f7)))) (q (q (q (w 0x27345f6845b08b2 0x201440e8c5d0122 0x2bca1a7c821102a 0xec43cf812b1352) (w 0xf4465b881287a3 0x19a4470834f0992 0x154440c881706a6 0x1f7c410830b0f62)) (q (w 0x1fcc00f881f1242 0x10cc547434f84f6 0x2d421e8c4c910f2 0x129c409874b0762) (w 0x20644bf84930932 0x1ec42a785511036 0x1f7c1a783ed8616 0x9ec3f98821003e))) (q (q (w 0x41c2538cc284f7 0xa84037864c869f 0x5940b38a4b0e22 0x117e3e4834f0e96) (w 0x1446264879b13b9 0x20822a2c9390539 0x144440e445f88be 0x1446518825904be)) (q (w 0xd3c3a581651496 0x1f7c41087c9102e 0x20642a7881b04f6 0x87400f87b10aa2) (w 0x1ec413d87df08be 0x229c409445f803e 0x151e46583b10d3a 0x97c10f8cb90b79))))) (q (q (q (q (w 0x1f242a38893103a 0x1f7c22f81cf0436 0x154440c882104f6 0x1d2a22fc01f0f62) (w 0x1f7c4108165069e 0x117c162872f04f6 0xd3e3e4881f0ece 0x1d2c4498173043d)) (q (w 0x73c10d81650a8e 0x117c162872f069e 0x1d9c13d87df0f92 0x1ec42a888191042) (w 0x14420b9c81f003e 0x292c38882c500de 0x205c0b281670e5e 0x20642a7881b0f92))) (q (q (w 0xc443a5881f0aa2 0x9ec41087df02e6 0x5ce00f87b10ece 0x1cbc2c082df1991) (w 0x1b4c26288c10ad6 0x196c32c84e70c3e 0x15141758195043a 0x97c2a7894b1036)) (q (w 0x171c64c8600869f 0x20741a782b51992 0x205c2a8881907a2 0x153c40d894b0f92) (w 0x160459d434f8f62 0x17dc66486d10d6a 0x230416082b50c36 0xc340b2872f0b7a)))) (q (q (q (w 0x1d2c3d8806f061e 0x97c1f18711043e 0x205c40c83d1103a 0x20543c588210f92) (w 0x2aa42c08c308583 0x149c2948539098a 0xb041a781cf0a46 0xf8c388806f0a8e)) (q (w 0x252c1e8881d04be 0x154440d881902e6 0x1f243ef88170a9e 0x1d9c13d801f0f62) (w 0x65c14e41739042 0x59439742c18586 0x117e1f1881a869f 0x4fa288c10d198d))) (q (q (w 0xcec0b9413f819e 0x12642e8417384f6 0x15c6336819284f7 0x230c3cd45758bde) (w 0x313c59f89dd182a 0x206c40c85350992 0x1ec440b854f0aa2 0x15122c7c173003e)) (q (w 0x207412f8b710426 0x1ec43e487df0b1e 0x23241a84545803e 0x207412f82150432) (w 0x1f243ef85450b1e 0x1fcc490801f0f62 0x163e2a083768a8b 0x252c29a8c1b05fd)))))) (q (q (q (q (q (w 0x164e40b854f1036 0x64c2b580bf0add 0x17bc2fb866d0dba 0x15442c98818817f) (w 0x5cc00f87b10b27 0xbe626482f88b7b 0x27722a2c5bd0a89 0x14d42f085bd8966)) (q (w 0x154440d88190b97 0x7c3d888170a9e 0xc243a5830302e6 0x15163f987df0a8a) (w 0x6b22e8c5511031 0x10a44ee41ad864e 0x28dc0d685e10bba 0x154440d88190a6a))) (q (q (w 0x7c3d888170a9e 0x206a00fc54502e6 0x2cc13941738a9e 0x15162cd85de835b) (w 0x7a2eaca4b0ecd 0x331466545d78686 0x149c4d481cf00be 0x206426488cb0f3e)) (q (w 0x23c43d888170aa2 0x1f7c18583530cc2 0x7a2f2c8210bae 0x17962f28767068a) (w 0x173c35985090325 0x198c22d892b194a 0xd4c5f68091139a 0x14260ac8cbe88b7)))) (q (q (q (w 0x1f7c185845b1039 0x179462e8805102a 0x224a22dc81f1042 0x20640e7821b0a8e) (w 0x17c57945478aa2 0x1e7c2f2c5271352 0x331440986178762 0x154440c84c90a8e)) (q (w 0x175c3d887df102e 0x7c1a288210ece 0x3314109877a8a8f 0x28a317c30b0932) (w 0x1a0c25e819308b2 0x8c44bd88e10cda 0xe9c3bd86f10df2 0x269c01281028147))) (q (q (w 0x49446e838701ca 0x123453a8a890182 0x129c3a583b11712 0x18bc40980a30926) (w 0x175c3d885511032 0xc2c00f878b102a 0x28e40e881f0fbe 0x1f7c185850911b1)) (q (w 0x151c62e80a30ece 0xad416682c90e5e 0x28e410881f08b6 0xb4616882d50f19) (w 0x81e0fd82070a45 0x1e321f2c3e51851 0x24a222cc253049e 0x116e17782eb0142))))) (q (q (q (q (w 0x142600f83430f61 0xb5c168824f02d5 0x7243f980a3003e 0x8b41aa866911c2) (w 0x28c3ef88210616 0x309a0e4c81b0fe6 0x7c168824f8a72 0x206c0e481f50146)) (q (w 0x14242a787f30146 0xfb20e4c5090ba2 0x28c4108509041e 0x28e3f981c90fbe) (w 0x72614982910bb9 0x322404983a11639 0x80c63241f58c5a 0x71462782d18f1a))) (q (q (w 0x26d20e4c5350392 0x16d425f85810926 0x1994334887111c2 0x13bc60a830306a6) (w 0x14d40e48c01167e 0xad440f820f102e 0xfb60e58a948393 0x2d320e4c1c902e5)) (q (w 0x11f22a3c4c904ce 0x223447882ef14f6 0x1d2c18483550cc2 0x248c58e88131412) (w 0xf9c2ebc493102e 0x14d43f9822d04aa 0x282410988908c5f 0x2c742eb84bf0606)))) (q (q (q (w 0x18bc59f8c151246 0x6240c68b070926 0x83c3f987df102e 0x175e05185350a12) (w 0x2cfc3c681fd1829 0x205c627893f137a 0x314081462f8a6a 0xc0c03788d50856)) (q (w 0x30543b389b51612 0x28ac1a28c9f0f6e 0x6fc12981c70e22 0x14d40e487df102e) (w 0x83c317801f0dee 0x83c31782d1045a 0x8cc1f18710838f 0x2cfc60a86e5052a))) (q (q (w 0x14d42eb81c7137a 0x1fcc0518509102e 0x16420b9c50902e6 0x71e2da85b90832) (w 0x5ce28481730ba1 0x5ca0e4c5a31825 0x28e05185090b26 0x171a0b9c3e7163d)) (q (w 0x94e16b84fb08da 0xa5611a845f0e21 0x323a168c26f17dd 0x158a1f3c4991442) (w 0xafc1a9445f975a 0x142615f874288db 0x20b22c8c75b04c9 0x26aa2ebc8570932))))))))) (q (q (q (q (q (q (q (q (w 0xfbc2b6462f8466 0x1d3c2a687508adb 0x17b4309811a8c7f 0x17b642f81488237) (w 0x184e1af83630875 0x16460b880a10b21 0x2326c54d1051 0x8f41ab466f92de)) (q (w 0x1dba349c2bb0d07 0x154400046cb8aa2 0x36452d86a68dbb 0x198406c85e88dcb) (w 0x1be603788d48bd3 0x2a0a29fc53f0a45 0x80c613475b9232 0x15343fe477b8412))) (q (q (w 0x1be611986f88f6f 0x12f2448c3390001 0x256c3e948a788a6 0x230e1d1803c9157) (w 0x288a464c54f0001 0x13f427548cb8212 0x242e2a887fa91b3 0x1cda494c4990d19)) (q (w 0x1c9a49bc7350a9a 0x1caa3e0c9990f82 0x1c8249cc99913c2 0x26462178a4b019a) (w 0xd5a4d5c1dd1769 0x13d41e849bf842e 0x27360058c7e87a3 0x276e2d182db0b89)))) (q (q (q (w 0x28824f0c53b1955 0x14723c4c7890936 0x114c3c44a099596 0x1dc429a876e9447) (w 0xda518c54f0aa2 0x126c4654a7b86f2 0x25864b0883a9197 0x1c22292c83b0a49)) (q (w 0x8cc540c71b057e 0x280a547c35506a6 0xedc2914a038926 0x1c7424c8712952b) (w 0x2b0e61a87769553 0x2b2e3a8831710a1 0x2bf6151821905e1 0x1984177821306a9))) (q (q (w 0x2c7e30d86190cae 0x2cbe22982bf16d1 0x1ddc59dcac317e9 0x85c10d8a0a96a3) (w 0xc2c08a8b1f1166 0x85c10d899a9417 0x2da658f814916ab 0x2c7a5b8c1bf0ac5)) (q (w 0x13d42e34ba58612 0x204c06c87ca975b 0x179c0dc85ee97df 0xd5c48389e28373) (w 0x187410a88e69853 0x1e40d3803491cf 0x25aa01ac03901ca 0xc0c10640398992))))) (q (q (q (q (w 0x30d608a87c2841b 0x1a7a4cec99d1091 0x114c2dc4c3981ba 0xc743c64c4d857e) (w 0x14262848754863b 0x313e51282bf18b1 0x2c003800d0d59 0x97c1f7856e98ff)) (q (w 0x158c10485489933 0x212c24c88269937 0x45c08c85f2993b 0xddc29d8a08822f) (w 0x327e2cc85c28233 0x29ea655c49b0e8d 0x11ac4ee4a7b889a 0x32b616b84f50b8e))) (q (q (w 0x522659c32918c9 0xb4c4244cb5820e 0xe4265cc84b108a 0x1c5265ec6df001a) (w 0x323e3f3876f191e 0x2aba65fc24d18cd 0x304a557c49b11d2 0xe42609c18d064e)) (q (w 0x323c4134cc38dbe 0x277a662c621191f 0x288c3a749df8de2 0x195c2fc8afc9447) (w 0x330a57ec61b0c3a 0x1e42661c00d18ce 0x331e006800b000e 0x31fa51bc535146d)))) (q (q (q (w 0x4543f64c7f906e 0x20946634ccb905a 0x224c1008b42998f 0x33462538754999f) (w 0x2082669c06f0295 0x215a66bc73d08aa 0xbdc3b34cd199a2 0xec43cf42f78e22)) (q (w 0x4140348af299b3 0x33762a7885099b7 0x32ca66fc6df1275 0x14d43444cb3831a) (w 0x1fbc08a882e99c3 0x8de11b844899c7 0x2212672c20f12d5 0x454385488580d2))) (q (q (w 0x52c0a3806f0e26 0x33a61b8847299cf 0x33ae07680f302f5 0x1222676c54d1091) (w 0x87c3aa4cef824a 0x8da678c7ed10ae 0x308a11bc38316b2 0x77c5644c23876a)) (q (w 0x19542108b2c99e7 0xe0c2244cf58706 0x33e62a7884e99ef 0x31a20f2c1e50a4d) (w 0x11ca634c00b000e 0x11ce223844b072e 0x1faa67dc3831169 0x2fec3f04cfd822a)))))) (q (q (q (q (q (w 0x340627c854899ff 0x1cd2128c18704a2 0x21a43a64d038aa2 0x5dc2934d05947a) (w 0x342621181029a0f 0x342e39b84551035 0x1f7a556caad1031 0x23a686c72908aa)) (q (w 0x21c6294025804a 0x191e1078646811f 0xe620a9c15318dd 0xa6c4c8439989ae) (w 0x314e1698cb29323 0x1afa632c18d18c9 0x5c44ff44d189a2 0x117e625845e8d7f))) (q (q (w 0x2b4a0a9c0a902a5 0x273248ec91d005a 0x42c52b42018402 0x295e085875693ff) (w 0x1f7a569c6131009 0x33c43ba47df88a6 0x32ce1a1800098df 0x1c52678c4531041)) (q (w 0x70c6794d0f80de 0xbb2679cac91632 0x344e1888d11820e 0x316262ac49d18a9) (w 0x269a68ac78d08a6 0x114c40d4d1780d2 0x1f7c3f64d19909e 0x347624d882c9a37)))) (q (q (q (w 0x347e5a78c710ed1 0x14b2690c17718ad 0x9ea296c7951012 0x2c12534c49914d2) (w 0x38461c4d23824a 0xfac2498a8c81c3 0x15f2546c491091a 0x21c41fd4c3987f2)) (q (w 0x130435586a50cd6 0x32ae65587f487f7 0x50a692c4b10915 0x114c40e4d27851a) (w 0x301e24c8c069a53 0x3192341c2cb0d05 0x34ae67089ad03fa 0x6140bc89ad0b5d))) (q (q (w 0x22ca696c17b02ee 0x7f46704d2f8f46 0x176459a49ad935a 0x2cd618585528bb3) (w 0x1d1a698c30905dd 0xcc2699c803094e 0x2c42bf4d358522 0x10741bb4d37815e)) (q (w 0x34ee1d88ae09a73 0x27ca69ec387134d 0x27ce0028b13081e 0xaca48ec0051239) (w 0x2c642bb84eb0b7e 0x16fe2cd8c388aef 0x2c4e13784070afd 0x2ad6004812f1569))))) (q (q (q (q (w 0x190c567817b1631 0xfe432a46438706 0x25e64bc89c49873 0x175255ac3b31569) (w 0x31452045d59322 0x34fe4438c7a9323 0x3482296c52b0a59 0x2d4a690c17b0306)) (q (w 0x6fc5ec4b538256 0x2f6664284f509ce 0x1ab26a0c3b11711 0x20dc1bb4d4380fe) (w 0x351e1e6851c9a8b 0xd424ecc36513b1 0x1f124c3c957130e 0x295c41749399272))) (q (q (w 0x352608a847a94af 0x98234bc8690d2e 0x265a130c10b0622 0x282c6594d4b858a) (w 0x353e2808cc69a9b 0x15e2153c0ab054d 0x2a9a6a8c5c109ba 0xd1c00046f38de6)) (q (w 0x29165228aa69aa7 0x209a6aac1e70a45 0x135c5cd464d8c9a 0x15fa6abc4d50316) (w 0x35662238af50156 0x2cfa487c90f028d 0xdac0274d5b8a6a 0x357616485ee809f)))) (q (q (q (w 0x2b661848ad91479 0x3d26afc5511089 0x2d3c1764d6182ca 0x22be45787fc9ac7) (w 0x11ea6b2c7c106ad 0x17f45a78d6314c2 0x298635088f10d56 0x359e3f3854d0fd1)) (q (w 0x2362680c1871a01 0x69427648d9833a 0x3245684d698712 0x2b5615e8ad49ad7) (w 0x30526b6c1650e51 0x35c64988d6f8a6a 0x1b3266fcc6719bd 0xe9a62acc551346))) (q (q (w 0x8aa4d1c2ed1346 0xa841168069032a 0x188432883570296 0x14042374d738cd6) (w 0x35d635b877288df 0x140416e867108dd 0x303216ec2d30312 0x17543af446f9222)) (q (w 0x127413045d59496 0x1bb42cc8cbc84c3 0x19c648a843a8b33 0x3202376c8f50e49) (w 0x1c42392c14710d2 0x2ebc32149159946 0x292e4f283dd00ee 0x2c6248ec0291239))))))) (q (q (q (q (q (q (w 0xec45d784c7159e 0xecc1c1883b0756 0x320635e8642981b 0x328e3358bc910a9) (w 0x24f45d682930b59 0xb8e14982e28b5b 0x17b608385ed10ed 0x171c2e284ff1849)) (q (w 0x21de234816a89ff 0x50a612c0a70285 0x2407b420b8416 0x540dc4cbd8006) (w 0x6e62028a40802b 0x31126bbc5a11279 0x2c3c4bb4c45894e 0x144430f81469af3))) (q (q (w 0x3f404c81469af7 0x153c3de4099818e 0x35f62a88846818f 0x109c2a7884d136a) (w 0x2ea41bb4d7f884a 0x13f4273852f0382 0x10e443183529753 0x13ac3ea8379019a)) (q (w 0xad40e082d50ffe 0x13f45d485c31862 0x20745db8739089a 0x1f5216ac83b175e) (w 0x12f41a186ab15aa 0x1d4c6bf849b0f7a 0x1494193832d0ffe 0x2f0c415830305aa)))) (q (q (q (w 0x109c2128a890bbe 0x11345db83770e72 0x20ec5df42d59076 0x30c608a891695ab) (w 0x207461883470ee5 0x31c46c83790706 0x30c62ed85a30a4a 0x30c26bfc39b05a9)) (q (w 0x11343f58d7f0a76 0x31a618c82b1786 0x14ec6bf4935926a 0x360e1ed8b149b03) (w 0x20ec6c08935109a 0x24d456a8c30926b 0x20ec6c1884d08ea 0x21435449358faa))) (q (q (w 0x2e2421e81e715ab 0x26ec02f8bc314ea 0x27845078b75095a 0x35fc544883b06d6) (w 0xe5c4aa80c6887b 0x213416a89350742 0x11f216ac83b1b06 0x126c08584bd11e6)) (q (w 0x2f5c19687eb0ea6 0x14f428a8ba90a4a 0xddc2138a050bbe 0xb541d2839b13d6) (w 0x10f216ac83b089a 0xd0c06343a18762 0x24d441d8d83109a 0xe8441582d5075a))))) (q (q (q (q (w 0xe8601087f485ab 0x10f6350897b0add 0x5320d1c1a309d9 0x41c37248f38ce2) (w 0x97c372493584be 0x27ae486843892ab 0xda507c3e302d5 0xfbc23f4bd78d1e)) (q (w 0x171414885de9863 0xaac21d4d7f8b46 0x25e64bc8b488557 0x273247fc8ff0ee9) (w 0x1b926c0c2e105b6 0x1a9a6c1c25f022a 0x30942454d8591ee 0x3343e24c258242))) (q (q (w 0x1f0449c4d878e56 0x362624984789273 0x305263bcc770d15 0x150c5e24d8b872a) (w 0x34be08a8d2e978b 0x24f46bb84db13b9 0x363649185de9aef 0x1c9668287250fc1)) (q (w 0x76226dc4db1835 0xef41d4c3a90d02 0x352423f81ef00a2 0x17f455982f105da) (w 0x4542b786d70daa 0x7be19f800080a3 0xc8418e468192ee 0xc861488c50863b)))) (q (q (q (w 0xa5260dc4dd0b81 0xb6464f42958466 0x170417185c685b3 0x314615e895c85c7) (w 0x1d9c3e4872f0baa 0x341624d847c993f 0x225a0e4c18d0391 0x28d244bc01f067e)) (q (w 0x16c43f9892110ea 0x28d619f801e90eb 0x26f40df83d309d5 0xc8c3c68d8f89f2) (w 0x364629a85dd063e 0x363e44b8d8f1035 0x164e263859316b9 0x30541f282551ab5))) (q (q (w 0x1e3418f85a716bb 0x14d43d888170b26 0xcd46c88d8f098e 0x14d400f8a350a46) (w 0x164e44b881b098e 0x1784214881716b9 0x225c40d85350bba 0x6fc6c584ea8b4f)) (q (w 0xbd42d384f9137a 0x206c29a8817066a 0x164c00f81dd112e 0xbda17ac4c7146a) (w 0xcd400f4593820a 0xafc62e89828b4f 0xa541aa4b5d9042 0x123a14ac6fb0cd6)))))) (q (q (q (q (q (w 0x11c4409841d024e 0x24f4170839b0932 0x173c24985811992 0x2d7440f82950ba6) (w 0x145429c878d0666 0x1fcc41084c70a52 0x18045d642958606 0x11644c083339992)) (q (w 0x123e40f8c270ef6 0x27745fb8abb0d91 0x25ec2b483eb1132 0x2fb422686610926) (w 0x31742d4809106a6 0xa5424785b1057e 0x1ec440e88170606 0x1fcc41084c7098a))) (q (q (w 0x11dc021811a852b 0xbdc2b4808b097e 0x181447080d5019e 0x19a464b861912f6) (w 0x1d9c48a86610cce 0x1c440ac82330c5e 0x1e2c44086c902c6 0x207400f82e7100a)) (q (w 0xafc2628a350f62 0x31742d387f30f92 0x2084622874b05ea 0x169c3f987c9057e) (w 0x164a021c2f518ba 0x1ec400f83010682 0x2604613408b946a 0x96404581dd0a2e)))) (q (q (q (w 0x198430c897b0ad6 0x131440e87110d02 0x169c14a87f3098e 0xccc00f87c9146a) (w 0x206c17a8043103e 0x225c40d83e3112e 0x124c5448d408117 0x238425d84bd1026)) (q (w 0xf8c38886810cd2 0x22c2c0893d089a 0x10c40f8333056a 0x7c26388971036) (w 0x169c3f982f51042 0xd0448a8c9e8117 0x206c27a845f05b6 0x95417a801f112e))) (q (q (w 0x8cc045818d0312 0x1fcc51a87b10e22 0x10c40f408b8b4e 0x225c40d83e30116) (w 0x204c636874a8087 0x22e2498499094e 0x1702067c4af15dd 0x160c40f8b9b1752)) (q (w 0x14a42ae85cd0b02 0xf6c021881d102e 0x1a8c4958821146a 0x46e44b881b097e) (w 0x1e3427c81a109d1 0x2f605e80c311ba 0x18bc32e834f0fe5 0x2efc5de881f18ba))))) (q (q (q (q (w 0xf2408280bd0286 0xed41e981dd08fa 0x46c28e851f074a 0x1a9433588f110e2) (w 0x126425f86ab0d42 0x10c3e480cf1026 0x20841f1871113ba 0x7c1ef88171ade)) (q (w 0x28d43d885511032 0x1d9a05ec8971036 0x30e23e81090682 0x23c41d283b11026) (w 0x12fc08d86a10a3a 0x208405e874b094e 0xf7c02188171ade 0x154440c88971036))) (q (q (w 0x2f600f8a350f62 0x12fc35088f10185 0x46c5b840c38936 0x208427c849909d2) (w 0x30c3a58325063a 0xe941d883d31026 0x225c40d8043003e 0x28d43d885511032)) (q (w 0x22c41040bd817a 0x2f428e85350236 0x206c00f85511032 0x10c51a87b1112e) (w 0x22e29a85d08087 0xf9438888e50c5d 0x2f640b85e10926 0x302c608859b103e)))) (q (q (q (w 0x206c3e483230a86 0x169c3f98043112e 0x30e00f833f0f62 0x166c40f808b0179) (w 0x225c40d87c90b2a 0x1ec42d387f30086 0x3282045c01f067e 0x7c04585dd0a6a)) (q (w 0x163a045c8971036 0x71420e85630736 0x140464489490afa 0x30042e840bd8b2a) (w 0x46c22c81688237 0x1ec41a088971036 0x7c18f8325067e 0x1e3427c85a70116))) (q (q (w 0x206c061808b063e 0x1c1a045c01f112e 0x142c23e40c38aa2 0x30c021411b8ba6) (w 0x58c31787108187 0x21d4375874b0cd6 0x22c41087c90b6a 0x2ed214ac7f309de)) (q (w 0x1e342a888190992 0x160406182fb04d2 0x225c40d8043052a 0x30e00f833f0f62) (w 0x243c1ac80a104c9 0x8c43208215042e 0x1642050c9e91aca 0x16d4023801b0b1a)))))))) (q (q (q (q (q (q (w 0x51c0a5829f0542 0x199430c890110e2 0x1cbc2ea80a10cc2 0xcfc3b387b10186) (w 0x20143c588150682 0x10c2b282e70f92 0x13bc00f808b1042 0x11e49087f3103e)) (q (w 0x154440c84c91355 0x11e2d380468143 0x11c44b84f91035 0xa5a023c8971296) (w 0x2e6a061c819146a 0x28d402380430992 0x6fc27342958186 0x11c02182950992))) (q (q (w 0x13242a440c38186 0xa560c4818d1736 0x21e426483951839 0x158c1e688170ba2) (w 0x10c050801e852f 0x149a050c8971036 0x132436383d314f2 0xa5c050854910f2)) (q (w 0xa542b183cd003e 0x22c02380c3041e 0x10e44b881b0086 0x7c021833f0f61) (w 0x10e4928652803f 0x1244515840915cd 0x10a4450404795c2 0x4a405780890afa)))) (q (q (q (w 0x11c2418b1102f6 0x15f2045c3d91aae 0xddc585842905fa 0x20c0158a2b095e) (w 0xf6402384830116 0xe2023cd570796 0x1645888ae107be 0xf646ab80470006)) (q (w 0x113c2288676808f 0x130449380208117 0x3412061c4550143 0x2c1c3ec42958216) (w 0x7cc1438988852f 0x26407e81b50026 0x4e0a580ff06ae 0xd4c11c823d1ab9))) (q (q (w 0x178c245409986aa 0xc8c63f41b5890e 0x4c1a941f3863e 0xa1e43083528027) (w 0x3ce07680f30d59 0x1da217ac3ef1515 0xde01b843917de 0xbde3f682bf0fb5)) (q (w 0x1fa217dcd750fa9 0xbaa18ec829022a 0xc7e32b892b114a 0x31ea199c8f71a25) (w 0x33421c834f921a 0x116658a8d768793 0x11de63d89071791 0x1952247c39b07d1))))) (q (q (q (q (w 0xfec23f844d07d6 0x35cc415869d022a 0xe9428d80c50762 0x33cc4f28afb098e) (w 0x1f441d8853057e 0xd0c3ea83390ffe 0xd1c3b9833f0fd6 0xfac23f45018aaa)) (q (w 0x2ebc30d86551286 0x20ac1ee8869022a 0x2bec1d28c0d018a 0x1fac03e883b13ca) (w 0x14041a38773067e 0x142e1f1884c8a03 0x104c1fa45018a02 0x10b2209c4390876))) (q (q (w 0xb7c5d645178b42 0x146e2268aed05bf 0x146c2c7c45310a5 0x16462a7884c8a37) (w 0x169e1a385938002 0x117440e8b1b0e71 0xc0c210890508a6 0x26d42f08b090b02)) (q (w 0xd143ea82bf0b62 0x169c29a833b0ffe 0x2c6c69484bc8b53 0x25b4334873911c2) (w 0x107c3a989590dce 0xafc1a087eb0966 0xcec3ff83450faa 0xe5460145d18926)))) (q (q (q (w 0x1ce44ac896c8bc7 0x112459680e30962 0x178c249833b0ffe 0x20ec1a085a90ba2) (w 0x19ac4bb871881c7 0x114c25e86ab07ca 0x124c2e880e3103a 0xd1c000883b0b52)) (q (w 0x1ffc1a287d5057e 0x46be85a70676 0xec458240e3868e 0x12643a9882b023a) (w 0xf961ef883b094e 0x15444708847097e 0x38c42a8bc90cd2 0xd043f583470002))) (q (q (w 0x1ffc1a287d5057e 0x2071c5a70676 0x17461a385a99afa 0x160435589b51945) (w 0x20ec5df88810982 0xafc1a087eb089a 0xcec3ff83450faa 0x38e2e880e30b4e)) (q (w 0x15446bb82d5108d 0x211c1f2897e85ab 0x442a830b0aa2 0x1ffc1a087eb068e) (w 0xb5407188530676 0x38c42983470002 0x17840fe851e81c7 0x4071859085ab)))))) (q (q (q (q (q (w 0x119c22440e3868e 0x364064881d0e72 0xd0c3ea804b018a 0x20ac2a787bd06fe) (w 0xc2c42a8b1d0962 0x38c3b9883b12b2 0x2072025c4930fd6 0x31403483e595f6)) (q (w 0x20ec43488b3115a 0x3202224c0e30ee6 0xe0c4f28a6f177e 0x1a9c66d82fa8b4f) (w 0x20ac1d885a7103a 0x18641a187d50892 0x153433087bd108e 0x20ec02583550a9e))) (q (q (w 0x12e3f580e30ee6 0xde42d3c671028d 0x121c1ec810507d6 0x153442345d1891a) (w 0x3642e885e38762 0x38c3b983430faa 0x29d2300c04b1192 0x20404286a90bc6)) (q (w 0x12c300854f0f7a 0x27945378ad48bc7 0x211c1d8838314ea 0x20742a7854d0f7a) (w 0x14922f1c04b0bc6 0x2f745db89db0c62 0x256439c8853187e 0x215415e82bf0606)))) (q (q (q (w 0x19845e7835706aa 0xd0c3ea84490c32 0x153c2a687bd108e 0x178c41587eb1076) (w 0xc140bf404b8096 0x454624882a8a4b 0x38c3b9883b020a 0xec42c385d08bc7)) (q (w 0x140440e80d900fa 0x38c3b983430faa 0x145e06085168ba3 0x214c42a83eb0ea6) (w 0x124c24d844d15da 0x130462683f30876 0xf644508379097e 0x207406c807d1076))) (q (q (w 0x1dcc1a187d50a02 0x145c450460181c6 0x2bb442988550ea6 0x31341f98295089a) (w 0x21c406c883b0982 0x124c30c86a10c3a 0x250c0718773154e 0xe9423f83eb0c36)) (q (w 0x1a842e8882b0c02 0x18644a188711226 0x178c353861b0c3a 0x211c280807d103a) (w 0xd0c3ea854d0ab6 0x8d412087bd0e32 0x1fac07187730096 0x2eb214ac50b0097))))) (q (q (q (q (w 0xafc39c8853176e 0x140641d82b5057a 0x20ec06280d907c9 0x145e1ed850087cb) (w 0x38c3b983e512ba 0x13d40e388528ab7 0x189c27386d909de 0xa841828195038f)) (q (w 0x198428b8bc906a6 0x187430c88710bf2 0x1e7441c83e50296 0x8f411c80e30ee6) (w 0x156e263884d0ab6 0x20722e8c51706ad 0x13b458c83790826 0xeac28082a1032a))) (q (q (w 0x4344cf8af30d0e 0x11240a3882b020a 0x203430c89011232 0x1dcc1f2883b0f3a) (w 0x35ec2f7441381c6 0xd4c14f83050c9e 0x174411c85170d7e 0xf9420986610d26)) (q (w 0x20342ad806d00d6 0x38c3b9879d1072 0x522209c4c7109a 0x71a06ac0d50a22) (w 0x2f241a98239060a 0x131c3ce883906ae 0x3546b941c78d26 0xc1437585ef0c42)))) (q (q (w 0xd5c1a981c70472 0x20e440686930a2e 0x1f5407187730f3a 0x2c6440e40d58686) (w 0x354330861905f6 0x104c03482270452 0x211c36e83430faa 0x21343f580e3098e)) (q (w 0x35614a87190096 0x1d4c0e3c3df1609 0x20ac08281070762 0x1dcc41d88b30292) (w 0x8a6330861901c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1089990971155439762),(9,29233222134314316329596799643072931737703702249482),(10,16616688727486171559200523809223426057),(15,14362787926),(16,12618090910408166268950),(18,11275460745),(26,100615582785671),(27,6937123890990246386647276030976070),(28,133606770761902),(31,3394610782210705539086),(32,1139543212648267893),(33,5030567475053165431379410838536221),(35,73450397988868684342804654),(37,1089973372056379457),(39,121510666248348),(40,2332739577330310856679650824142879),(58,163421989087055435124835434502),(69,15052993573043837698114),(71,96217066496030),(72,37783396492985339442855992),(73,1139547611231649980),(76,960738189015586725194300145681),(79,14564114486),(80,517963990832963606),(81,117660630597718),(91,11843327642267988451354),(94,76473745663681218561327273),(95,503638508511097502809284319162434658304034),(97,517963990765346838),(99,133052584837233),(103,8670996655768476278941),(106,1089999765167292481),(112,6752197464743073595422),(113,16241647730),(119,1094493471136882835),(121,8855405529915917942896),(125,1080985420160958606),(128,34760011924705551143452694),(139,122407096840672632358789126),(140,9335110972568959090888),(141,940939006552453628518105317402),(143,707150362641645626),(145,133601266843678),(157,13023919262985399754778),(159,117570471175457090184601610),(169,85222285762590),(170,136905573720233),(185,76473450484243692306800785),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,139102986346675),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,23757406307),(205,1324083581899038726),(209,124258102993071),(212,819750800968704134),(214,950361788171845811),(218,66499000698567076326113426),(220,120410952876179),(222,125732122414916735919767560),(227,8892357584653124870298),(228,9335174029561348718773),(236,10994736874783114616842),(239,136355549880488),(242,1058470170803527819),(243,837765199746654346),(244,1053944578930204810),(247,1531950),(249,9335133469124001595504),(250,76473745663674069051441309),(256,1067478468093370536),(259,129206173704365),(261,71636972226331059042861204),(262,8707655931444491026493),(271,562982392370028573),(276,97025226333702377156599822),(280,117269494144196338226946082),(283,1117024664151580822),(289,27381284963),(295,1121528814138425517),(296,1135039612953567401),(297,136902688039065),(299,8855301946026721869968),(304,4612095886679368613917),(305,36272091640008663909163026),(306,11289920815357093109778),(310,23623311447),(313,837769598330101906),(314,1089973376620331187),(315,1089971177462849682),(316,1089973376486105234),(317,1711436585662898236),(322,14020966716625669070901),(323,2398346976348290105366),(324,562999983280963606),(330,1089973374136762433),(331,72846451592388036992663606),(332,1558295504352665629),(339,102266997989527),(340,1139547609419415733),(341,1670883296013762582),(342,136905372745943),(343,66528238960728),(344,9187577560622870315190),(352,11437526291494759424041),(355,1441187618846318617),(359,2028399433919380983149711151349784),(360,1094498968963309715),(361,139104932995265),(362,9335115480016877224109),(364,1121529913448865973),(366,1121529364297031849),(367,1121528812863496345),(369,75264192533143952200892568),(378,86744892187379471762055193),(379,9150449853946866901047),(380,1139547611231772854),(383,9335174031760506552548),(398,8855419042361449373723),(399,126035128903319903525101618),(400,136904768463029),(409,10588994080701652656157),(423,12654984380961251581974),(428,2066283061724846432270),(435,76473745632148873740386504),(436,14794739153262386675778),(445,179225227747334),(456,8966135553199758000274),(460,1094502817254269082),(463,16711983320),(464,846816880412436791966988501014),(467,14020088512500852293692),(468,32039338462682140754927626),(479,1139544311153000629),(480,1085496717511073962),(484,284752808613717738307371589657),(488,75264598474127207082410158),(498,8928863705498363617303),(499,37782289566727782803955729),(502,124257230577833),(505,562999985160052758),(506,12470512453668838203410),(509,544997683224911928),(523,1058470170803429515),(537,132506923581645),(542,1589833896957722674),(556,9335174030111171969228),(557,52174511276858908223245567086349860904),(559,76171514199765411257778348),(566,1441218405574606903),(567,76473745663681218024734920),(569,9150553451042148909206),(571,37783174906860530037088278),(583,131955959627920),(591,15053106169082238533698),(596,1139543208487010334),(599,1026942225773822109),(604,1135028616293875868),(605,193522435842136),(609,544999332760977464),(611,16242262243),(613,15906717873),(615,1621353595046060072),(616,277331515939561726010775109666),(621,139104933028081),(632,9335169527061703000269),(633,113652309244507547402698824),(639,75264524628593670587252920),(641,132506319397033),(642,1117024664621220008),(644,9150404801458388541468),(645,133050638680176),(648,117570471193471488694116358),(651,8929309561862144598071),(652,136349643120727),(653,8929309605296142491735),(656,127558516859049),(658,1000285777286429109445917474850),(662,579393721486876025016562384936),(663,16711958729),(665,13429734148749316948012),(671,1058458625931321514),(674,1139544311153205436),(675,1139544312159592629),(676,9298244509318241452204),(677,1135039063399170220),(681,4612231017210393067580),(683,4612231017211802386520),(694,13651113095329869389874),(696,26106216547),(698,32040224014487368405155874),(699,4929219810498371659964846785740950),(706,123616834470152191827386402),(707,2883805),(711,1117025756145983575),(712,133057014022191),(713,133057014513778),(716,5050921699085469258634026959601832),(723,3210102802479893921814),(724,133056611860594),(725,9150688575525389566132),(726,9298280542513911234771),(727,9298276039463032750258),(734,1139543212178514077),(735,1139544310817661106),(741,9335137998015148032157),(744,96722994878732196121075760),(746,963870386419859479),(747,1135043460169924701),(748,76473450448211049077776560),(753,8929282555660831514651),(754,8670996659618042167435),(755,14351864145614343323654),(756,11843201539279130345503),(757,14499438098204019736582),(758,2398342468350616248334),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3449143),(765,2580572),(766,3547451),(767,37782916774058281973399612),(769,837768498281513018),(771,3547409),(774,2892057),(775,3514649),(776,3547417),(777,188022327369750),(778,3416349),(779,8670996659618042036398),(780,3383583),(783,3514655),(784,3547423),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,14499591248083033849922),(789,217710819360814),(790,1139547611231617208),(791,11806461178466844139537),(792,136903694557337),(794,215511796105262),(795,2150183021712667094620374800023562),(796,18136064199188363872485390),(797,3350827),(798,2271877479334687806636249575604240),(799,131957100085276),(800,3186995),(801,118761685336198),(802,93696068076206599713513494),(803,1080969473349263407),(804,2892087),(806,131957100593242),(808,3547447),(810,14497276114),(811,3416379),(814,1693419988129865753),(815,80273610948675),(821,3547457),(822,3187043),(823,128655075688502),(824,1292580927314640918),(825,3219811),(826,14942313105852063088706),(828,3252579),(831,626472924366164552817562976456),(833,1441218405574451217),(834,3318099),(836,8707921672960638042284),(838,4243165518152600313878),(839,3514711),(841,1441187618577784849),(842,37783396492985339442847800),(843,3394610782212584628246),(845,3209985700644520189966),(847,711649014735487006),(851,1288077325875011610),(852,1089951383434608754),(854,1080944184179867760),(855,1116972981198831736),(856,1053922586415644778),(859,1288077325875011598),(862,118761685377159),(863,2028404386284037923462673126735878),(864,129758144454826),(866,1090000867430719627),(867,76171071410338254386724999),(869,128653464035358),(870,11585118278274758623261),(871,83019033731098),(872,3416435),(873,3449203),(877,2515308503280075497729613917339700),(878,1425515),(879,1026919683100868776),(881,4612231017210124394525),(882,3209985700644520189978),(883,1441187618846343197),(886,11621863147636018077725),(887,238048629981232),(889,414381198463688735),(890,13557424263),(891,9335169526511544508630),(892,2398346971400487747601),(894,1080959577744744497),(898,14429675667),(914,10552519497145680912406),(928,711652312129151006),(941,15237406969485557424159),(942,136353804386393),(956,116009685147786),(957,136905372442797),(959,819735405792378934),(961,837749804301860922),(963,864771402066083904),(964,3357703786014794047517),(966,963869287847886934),(968,981864992377716826),(969,7822338331537795268742),(971,133605831188693),(973,133605831123122),(975,8670987639222433071242),(977,1292583126337929242),(979,1135006073687965820),(981,6973711533054328791094),(985,4612095894376352800816),(986,1062978718233125003),(987,131954281111616),(988,15168102535),(989,562998336295469085),(991,63475320946320323218677814),(992,1116992773347090489),(1007,963872582959571002),(1020,864790096045736000),(1057,118211795427475),(1068,837769598330101899),(1069,125358889926860),(1070,13557637262),(1071,2629919),(1073,2810177),(1074,157784281153584),(1075,1117024659184681049),(1076,1288079525166702614),(1077,6420237140058287759494),(1078,194068164837424),(1079,157784281120816),(1080,3449209),(1081,207262304403512),(1083,9187455948036882284688),(1084,133606435258566),(1085,1026940026482163865),(1086,188568324718606),(1087,562999985562935344),(1088,66528238829624),(1089,2892063),(1090,194073399123990),(1091,3088695),(1092,37782916774043986845720624),(1093,2351192),(1094,3383611),(1095,1589803657770450970),(1096,1581102),(1097,133606435012778),(1098,48380592209942),(1100,129207382008018),(1101,8634058120076220022922),(1102,1094495670428688586),(1103,129207784546474),(1104,15302557841),(1105,1094495670428213395),(1107,193522167414871),(1108,1080983767806247005),(1109,131957100298294),(1110,10551947485560669921311),(1111,8855301932278463569979),(1112,118761685459079),(1113,1288079525166702606),(1114,1026940026280788110),(1115,1094477525801844870),(1116,282280554095039643588122443794),(1117,11437526296992653131814),(1118,11806479192865622130736),(1119,14430052502),(1120,1288059732078305294),(1121,1049431081818857606),(1122,139104596893867),(1123,2629947),(1124,1425521),(1125,409875946682949654),(1126,120960977617035),(1127,127558516924591),(1128,1121523864993988761),(1129,1139547611231568050),(1130,2398346971950243561486),(1131,15570616455),(1132,136902486646953),(1133,12952387614),(1135,3121523),(1136,3514721),(1137,2892097),(1138,2629724),(1139,10588683330128273858582),(1140,2351196),(1141,3375196),(1142,1026938922607952007),(1143,414366903805804573),(1144,3383643),(1145,26297162157915291007500302),(1146,2842939),(1147,2580767),(1148,1134987379708313724),(1149,139102919434394),(1150,1441187618913378321),(1151,9335137963375833579550),(1152,3383607),(1153,36574286156372784414244886),(1154,4464634531777360658488),(1155,2629943),(1156,1445686270402805782),(1157,128655745876015),(1158,2810167),(1159,2066283055127776673814),(1160,16980418780),(1161,3449175),(1163,3247018808627060531226),(1164,3383639),(1165,3088727),(1166,1089990971020664967),(1167,7896026205551691227270),(1169,1139536064883155144),(1170,1117010367546597430),(1172,4612203982418220867606),(1173,3416445),(1174,1121530462063755417),(1175,14315123807345938333762),(1176,16980418748),(1177,16309330098),(1178,34759827313132582266462237),(1179,131957100052504),(1180,1116998272919207993),(1181,1139547611231699122),(1182,136905574195416),(1183,133606502391978),(1184,74959267578856266007511130),(1185,3416411),(1186,2842967),(1187,128657491845258),(1188,1139547611231748312),(1190,129206375235754),(1191,132504440135849),(1192,128653464576030),(1193,131957100101662),(1194,34759827313132582266462234),(1195,1134992872366907451),(1196,8929061886975671803965),(1197,128655075188790),(1198,2398328957551734079502),(1199,27506309415048039130251290),(1200,15369650290),(1201,1058470171004756141),(1202,9335151511563212128460),(1203,16711983288),(1204,1080983220869267598),(1205,16108044462),(1207,128655074705455),(1208,129206173802669),(1209,138554573168812),(1210,16107872400),(1211,1441187618644942865),(1212,287236849089221411937397956634),(1213,3383667),(1214,3039553),(1215,9187563984943204278332),(1217,4612208495362153349176),(1218,3039543),(1219,623968930305139101836910133274),(1221,1693488165703065656),(1222,4464634533977927376921),(1223,9298275992726473170974),(1224,14430126103),(1225,9150639008432972570679),(1226,13651153631026661179442),(1227,68311614263863674535338006),(1228,1116976274834137143),(1229,2398346977998698528794),(1230,9150639005139001606187),(1231,123615100291544634567647238),(1232,132506453704908),(1233,309521584070553912365539541018),(1234,129207784136843),(1235,129207314727054),(1236,129207784038539),(1237,1085496717980688557),(1238,76473450479738993235148974),(1239,1666466560019808306),(1240,131953609588783),(1241,139102985822269),(1242,1139544862318485724),(1243,7084261359569871495198),(1244,13651108582383788974135),(1245,9335079442422691348680),(1246,1139543212647907497),(1247,1441187618644942863),(1248,139100838338653),(1249,139104060407989),(1250,11585073225236054728730),(1251,1103514963975757970),(1252,32039338462675541940060166),(1253,139104597278893),(1254,1026919682631098536),(1255,15570755719),(1256,1121529914053034197),(1257,129207314825370),(1258,124255954870343),(1259,1139547609218121885),(1260,3911155618682440335366),(1261,1139547609419391129),(1262,16175104212),(1263,15200680128819680215100),(1264,139103993176234),(1265,11437373169657520111647),(1266,14430060686),(1267,7084252354570109820987),(1269,1400667868462891030),(1270,8412710711340798935190),(1271,120410617782426),(1272,139103523512508),(1273,1089990971020722311),(1274,8966144560948835467414),(1275,1026940026280837319),(1276,1089992070801309901),(1277,13872496542762007986201),(1278,1693488158186733624),(1279,409875950105747485),(1280,9298280542513307254996),(1281,139104059367485),(1282,139104060383445),(1283,990912329109119178),(1284,8707921674062834335944),(1285,4612095881731566329887),(1286,414379548592275504),(1287,132504037343384),(1288,122407096840658888262115334),(1289,1139547610761887925),(1290,1094498968963555482),(1291,136905573990569),(1292,118211594494102),(1293,11585037204685372932122),(1294,3357703773920434716701),(1295,34759975017706603835285526),(1296,19260997720),(1297,579403090957112436622434426911),(1298,819754099772031030),(1299,1288077324264357913),(1300,3394610777814538117142),(1301,1646758),(1302,134156727967954),(1303,1292566082363932698),(1304,1139541008456212510),(1305,1139547611231781084),(1307,1139543212648046761),(1308,48384350666774),(1309,48380592209934),(1310,1288061931101593622),(1311,391851652568793113),(1312,14430126230),(1313,1558314196654440474),(1314,3394610785512126373919),(1315,414381199403401242),(1316,35063091961364546388115530),(1317,9187505487633454342278),(1318,1139539913509396685),(1319,139103993348301),(1320,508957339790278673),(1321,13651613000388079149138),(1322,616567892931500476081207132358),(1323,9298140883638609731611),(1324,1396214294534086678),(1325,1292563883072307222),(1326,2066283061724846440470),(1327,3247018815222519611406),(1328,7160294778276284340555670570369083),(1329,132506319249577),(1330,396364598044999705),(1331,68726725247036),(1332,563013731203350588),(1333,563013732344225880),(1334,133605831155925),(1335,111063963394187),(1336,9298253519816232632522),(1337,130307430449352),(1338,120960977551507),(1339,133606435135701),(1341,12618550336945597931607),(1342,15168036999),(1343,470969905621178990970151087914569603039238),(1344,9150404794861318774800),(1345,12617969311018801094687),(1346,851282596369686674),(1347,1589839395187032124),(1348,129207314882773),(1350,8080583716077814079510),(1351,96723215973965195295293487),(1352,3772978831213485594980855520157718),(1353,1711502556964552764),(1354,1062978719373934731),(1355,136904365760681),(1356,1121529913046130869),(1357,1121529911972389045),(1358,1139544860908757149),(1359,414381199403401290),(1360,891790797719691346),(1361,75263639121825537983979703),(1362,1094493471136735379),(1364,1135026962529230864),(1365,132506453704904),(1366,1053959970750283865),(1367,50029859676174),(1368,1121530461929537689),(1369,3514715),(1370,1089991520709730443),(1371,9335079442422691332250),(1372,11437373169657520209951),(1373,73752592536779443454320793),(1374,1139544312226996437),(1375,8412701705241055772811),(1376,76171514204269013838307544),(1377,1135026963468754974),(1378,132506990280809),(1379,5050894460773731803735194545209366),(1380,15571108055),(1381,9298239962829606625341),(1382,1121529913046376658),(1383,972895730300936330),(1384,2398324453952576495638),(1385,188030850195478),(1387,1292583676697788442),(1388,2398342472748662759446),(1389,34758794281953104282992662),(1390,98416425255046),(1391,1139544860908806301),(1392,1026941125121343642),(1393,9298240006267967594700),(1394,1540278906819895321),(1396,134705946779861),(1397,1666466567536140370),(1398,1089954680358510679),(1400,819750800968704143),(1401,1026941125120966798),(1402,8966135548799832473746),(1403,7626953570371634206016490371997718),(1404,224305204486150),(1405,125358755201166),(1406,86742604520875811462660118),(1407,1094498968963571890),(1408,1288114711418036255),(1409,73450582456316567458594962),(1410,8412701696994047139994),(1411,1139543212648267957),(1412,9335169527061367455956),(1413,837756402579759239),(1414,3514456),(1415,2629720),(1416,1017922379652120710),(1417,1094498968694874259),(1418,9335137998015148269772),(1419,14564270246),(1420,15168364710),(1422,1139536064882999453),(1423,10588723865274370351130),(1424,9187573055923731234990),(1425,1666456664415027250),(1426,1017931725500956806),(1427,1558357077675171922),(1428,133055739748507),(1429,9335169527061367455961),(1430,8929206035155875692742),(1431,4464526444836547952695),(1432,132506319397062),(1433,132506319511753),(1434,37783396492987540009656379),(1435,1094495119531794579),(1436,1089990971088363721),(1437,5111783787105609190046617192325150),(1438,136904366022857),(1439,132506990485680),(1440,76171477315286115313942738),(1441,133606502392010),(1442,1139544311555875029),(1443,127556637876393),(1444,111829918476942290041921591),(1445,127557778874534),(1446,1139544311555596466),(1447,711654509138894875),(1448,623997044324415184327835869214),(1449,1058466873409265803),(1450,2398346977998631288847),(1451,11437499272096421175334),(1452,1876183),(1453,1085496717980950733),(1455,113652309244507547402698829),(1456,15571017894),(1457,129203220398110),(1458,563013731270459452),(1459,128107534688406),(1460,2398346977998631329818),(1461,1540347076943732806),(1462,3039324),(1463,1819479540909793286),(1465,15168250022),(1466,1139539913039519931),(1467,3394597262067853819933),(1468,193522435817501),(1469,118761685434503),(1470,14430126281),(1471,50579615465494),(1472,65288783458239153595138196),(1473,15167774855),(1474,1139544311555645621),(1475,118761685852310),(1476,8929215044004330766538),(1477,1860102650487038022),(1478,1666456664482406482),(1479,11806479192865622056977),(1480,131955086901392),(1481,1089992620221554834),(1482,990463861641951598581708914770),(1483,76473524235186243397812378),(1484,68726724976669),(1485,1044959370579132584),(1486,1139544862318362829),(1487,2883801),(1488,136905372745894),(1489,136903627710614),(1490,10588723864723809083418),(1491,238056683085872),(1493,1053941280395296874),(1494,136905372663992),(1495,1121521666105204940),(1496,8855274911783164182555),(1497,118761685704839),(1499,1121521666105114777),(1500,48384350765078),(1501,810742502202261534),(1502,76171514204273961640632536),(1503,15302631641),(1504,9298280542513911234761),(1505,1139539913106604205),(1506,1139543211641249949),(1507,1121523865061171353),(1508,1441220604597854264),(1509,131954280759343),(1510,47833453682713),(1511,1441220604597854256),(1512,1121528813534773422),(1513,1139547610493149365),(1514,1139539913106481325),(1515,15827824379233628250182),(1516,76171514199766513588027566),(1517,9335169527061367193780),(1518,1139539913106366621),(1519,1139547611097399465),(1520,864778549897723932),(1521,133606434980006),(1522,133606435258534),(1523,995415378779332754),(1524,960671696029296940649682370594),(1525,1139539913509134509),(1526,4612208486566060326968),(1527,8043744286519219970071),(1528,76473745663678469782593736),(1529,1139539913509036205),(1530,9187563984943204278331),(1531,138553096110173),(1532,1117012564556595289),(1533,837755298839748666),(1534,1288059732078313497),(1535,76473745663674071132086487),(1538,1121530462130856089),(1539,4612231017210325958712),(1540,12619041168280206852168),(1541,1139544862318100653),(1543,626472924476876542457144828104),(1544,1139547611231781052),(1545,9335151511563211907253),(1546,1139540463399272636),(1547,1085496716369961130),(1548,1085496717980590253),(1549,1121530462869323975),(1551,284758248964468036412927131682),(1552,12618482721376321060879),(1553,129205905006731),(1554,8117553784115227156620),(1555,136905372827824),(1556,26296534905579585715617823),(1557,1121529362753708233),(1558,50581897445432),(1559,921139219441970303187357958226),(1560,12765664862997775466522),(1561,1139544862318485692),(1562,6863008500583537827867),(1563,133606435135689),(1564,133605160050901),(1565,238046347968526),(1566,136904365695145),(1568,131951998918686),(1569,9335156008563756302517),(1571,120406858768467),(1572,1058471271455735950),(1573,16175112368),(1574,13872496536164938293303),(1575,74960116241692341310070841),(1576,19647073926775658361569294),(1577,1139543762806513837),(1578,37783396492986988307562525),(1579,9298240006267967209642),(1580,1116991675178483832),(1581,109407313256470),(1583,1085496717980811441),(1584,8892389116999019921579),(1585,13651113095330339184727),(1586,9335169527061702738093),(1587,124806650757288),(1588,1026919682631073959),(1589,9150404784419448447030),(1591,76171477058538600523563058),(1592,981870484633411611),(1593,16711753912),(1594,7932924197298468274200),(1595,1544798451580813362),(1596,86869069873182),(1597,11437499272096421175318),(1598,1121521114201645228),(1599,1080962878159519856),(1600,118761685377162),(1601,9187564040474582122543),(1602,9187564040474582171816),(1603,3039519),(1604,1139547611231748280),(1605,128655343173679),(1606,7896044219949998620695),(1607,708172432675303145588157923375),(1608,7969961829223145488518),(1609,1441187618913443865),(1610,123617129618052973334986786),(1611,2398328957001978265617),(1612,111829881506892948957519927),(1613,9298244509318241558704),(1614,1135035763588415581),(1618,14942425704639981224002),(1619,14020088496555383291949),(1620,1855551770315939888),(1621,981890282352779328),(1622,1121528813668720793),(1623,132506319184041),(1624,837769598262911122),(1625,1499182),(1626,1288061931101593614),(1627,23623344219),(1628,8633945489401927565418),(1629,129207382007955),(1630,963857191877664907),(1631,8892353066758370107560),(1632,132506923409578),(1633,73450656238788712510881960),(1634,1072126804225204946408500445231),(1635,981883686357368922),(1636,136905574195384),(1637,9150566947541339070491),(1638,2398346975798534291481),(1639,133606435012781),(1640,1135043456009175133),(1641,1288055334031769617),(1642,1121529913650045097),(1643,1135024764043100249),(1644,8670987648568281907338),(1646,138554572242991),(1647,76473745663674068514472104),(1648,76473450479738993033724076),(1649,9298140900131283918875),(1650,16108044335),(1651,86446239720610822038478870),(1652,1117012018358452376),(1653,1022435325195247754),(1654,136355146301553),(1655,8117553796212875042955),(1656,1135024762164027481),(1657,136355549823191),(1658,1103514964244234455),(1659,14497276054),(1660,136355548954671),(1661,1026940026482229390),(1662,8929061863884383838235),(1663,981886983817895994),(1664,1135039612953428137),(1665,128653061382168),(1667,8670987639219748421766),(1668,65289853522526062416937096),(1669,1080981568514555993),(1670,963872585039945786),(1671,8633724803119682150415),(1672,11584825526706189361181),(1673,11585118260681968443421),(1674,9150548929847785488473),(1675,129207314726927),(1676,1117024663345430617),(1677,1117010367815032890),(1678,1117012562409136157),(1679,981871590654828571),(1680,9298240006262598221958),(1681,8412701696994047139979),(1682,1139531116342124698),(1683,66497856869826268782346380),(1685,626472622208528154501192302766),(1686,74962367019223544285446278),(1687,3357676757270472679438),(1688,11584848044703789326362),(1689,1135012669683376192),(1690,7084401006901038776476),(1691,133605830647955),(1692,1026940026213728456),(1693,1058471271456112794),(1694,129207314268295),(1695,13909362977973501091862),(1697,8855153307995283177584),(1698,1080980472493310064),(1699,129207784546506),(1700,12765561280206010277919),(1701,68311614263863674467983382),(1702,6752071330963258826783),(1703,75264524651112766155096154),(1704,9187577560621595115719),(1705,1302574),(1706,71335294236807155785498762),(1707,15369420974),(1708,73450582442805770187129014),(1709,1139543212648112304),(1711,131957099724847),(1712,58337386122903750878314630),(1713,94906506713487256108621874),(1714,11807033199947460124720),(1715,131957100331066),(1716,124259243778183),(1717,2398324453952576544793),(1718,869296993200455704),(1719,9335137998015148130492),(1720,1139543212648104124),(1721,1072108970797933207916078424086),(1723,139104932995288),(1724,396352505094987793),(1727,1139547609688113333),(1728,9187505471138766872729),(1729,34759975013187610843996191),(1730,1418681715068755994),(1731,7084369463005371957271),(1732,1558366973212639306),(1734,9335151504965135564988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c1a183e50fa9 0x1a403785e30f7a 0x1dcc33086190452 0xed420b422981c6) (w 0x1dcc1f2814685f7 0xf961a187d501c6 0x1ce466682c717d1 0x1aa404b88430bce)) (q (w 0x1e7441c880d070a 0x117a209c0e30ee6 0x35dc1108d810aba 0x214c57685270a3a) (w 0x10e4226845307a6 0xbec209881d01b2 0x20ec2198c1906ee 0xd0c3ea80e30ee6))) (q (q (w 0x178c1f2861d1226 0x3184115422186f2 0x138c26e85d1045a 0x882209c3430faa) (w 0x2072110c41307be 0x215422284590b1e 0xfac2608a43089a 0x20ac1ed83a508fe)) (q (w 0x88420bc9a707b2 0x186c30c89430d42 0xd0c3ea869307ca 0x1b4037806b0f7a) (w 0x8a407187731076 0x20ec20b42218bc6 0xc2c31c43e58bc6 0x35dc2938855039e)))) (q (q (q (w 0x114c226885307a6 0x187448980d90872 0x104c1bc83430faa 0x250c30c86a107ca) (w 0x1dcc2f181490c36 0x35c442a441781c6 0xaf46668bc90606 0x1aa41bb88430e72)) (q (w 0x105c40e838506fa 0xf94209843305f6 0x8a441d83430faa 0x1864350861b1286) (w 0xa5438c82210292 0x3542f1804b109a 0xe1607187730fd6 0x215418185cb12b1))) (q (q (w 0xe140008b8f163e 0x20ec2f182210292 0x35411480e30ee6 0x12c42682950e32) (w 0xc0c2e542218fd6 0x17b41aa88550ea6 0x20ec0008233171e 0xe163f580e30ee6)) (q (w 0xf5629a83d50a45 0xf5442a85171791 0xe141a182270faa 0x354114822100d2) (w 0x21343f582950e32 0xce42c9404b8096 0x1c6206ac04b0ffe 0x38c3b9806f07c6))))) (q (q (q (q (w 0x12c3ff83390002 0xec40e3422181aa 0x1d4c41d8551108e 0x41408a81071056) (w 0x27720e3c0e30ee6 0xec44e9848d083e 0x146c48b42299076 0x20ec4ee4295903a)) (q (w 0xde41c18294870b 0xcdc3ea80e30ee6 0x21541958d6e852b 0x12fc55784990ea6) (w 0x1a8441d838506da 0x38c3b981490c32 0x40e38551108e 0x59458543d58672))) (q (q (w 0x224640893d0eba 0xf8c5448ae90982 0x8a44d3838500b2 0x211c14a83d51056) (w 0x52430c86a10aa2 0x406a8221038e 0x1dcc02587ff0672 0x26d2025c7eb01c6)) (q (w 0xf7c4ee892315d2 0x71e1d885e481ab 0x2172110c0a70205 0x58c03342298762) (w 0x3244ae4067984a 0xaf41ac4295857a 0xe1611689bc86b3 0x170c2d089f70b8d)))) (q (q (q (w 0x36433886b687ab 0x123425c849087cb 0x105e2a787168827 0x25321d0c3a10fe5) (w 0x108420744498786 0x116600885c5081f 0x1a5a0f0c1e10a3d 0x2de222fc3ef0932)) (q (w 0xe6c23844b988a6 0x14066648bad084e 0x115428bc0cd0871 0x156e1e183d88a37) (w 0x9ea199c3331479 0x112a13dcd490ace 0x163e1c1840701da 0x1caa2c9c66b11f9))) (q (q (w 0x19841a9880113f6 0x172e30e861910e2 0x13c22e8c4ad13f1 0x21c462644f1895a) (w 0xdb42d08d8c8bc7 0xdb41fb8ab68bcb 0x80626c82008c03 0x18162cd83fd0af9)) (q (w 0x12a31cc3eb0eb5 0x3940704653866a 0x17961ba85e481c3 0x1802333cc4b177d) (w 0xe7c560437586ea 0x19de4988c148c03 0x22820b7c16f0c6d 0x10bc01b463786da)))))) (q (q (q (q (q (w 0x15de2bb8a40806f 0x15da1b7c36f0c6d 0x62c05e45778706 0x8cc4328148817b) (w 0x114c261463780de 0x1a1e4db875e8d03 0x1d8c1a988e3114d 0xc67d8ace8d27)) (q (w 0x2c9458c8b830706 0x1b2642e8a728d53 0x2e62193c327077d 0x17457043bf8a56) (w 0xa9c2be452b80b2 0x1bee2cb8d50854f 0x1c1e39880c90f95 0x1c4639482cd0fd9))) (q (q (w 0x1d843bb887f0ec5 0x21640f3472f8ed2 0x101c138857e8e73 0x4ce02c813284e3) (w 0x1f0a3a5c6870ee9 0xafc42742f785ee 0x1cda3adc7d30ffa 0x824519475d82ca)) (q (w 0xafc5e4478b8126 0x1f261858ccc8f63 0x1d8c3b882410e05 0xc5c3f7472f8e5e) (w 0x2a723eac9570e8a 0x4cc0a147f38b3a 0x1dc0b4405380a6 0x12345c984908267)))) (q (q (q (w 0x207618588889027 0xed420587790441 0x80429342218762 0xecc69142018a3a) (w 0x11fc47a82f0903f 0x10ea410c3ef04be 0x200a421c2a3121a 0x211e2498499136a)) (q (w 0x2f1a429c3d318bd 0xcdc00f4859976e 0x11a422340a38146 0x2c405788d290c3) (w 0x5f469c857c90cb 0x1e6c3c948758b3a 0x1b7c0038c67001a 0x17ba003c8750016))) (q (q (w 0x6cc2e9828503ee 0x5ba005c35506a6 0xbb4175804d03da 0x1c841668774801b) (w 0x3c60788c7482df 0x7b639f83091ac5 0x32ca3c9cbbf1779 0xd0c36e48758a9e)) (q (w 0x48e3b9812310ff 0x2322444c8f51389 0x97c62a4897867e 0x23761a187d2914b) (w 0x1f840848b4f0e89 0x2b5c0a348f598e2 0x24562ca8a1691fb 0x195c4e289b31691))))) (q (q (q (q (w 0x324c39d49178da2 0xaf43fa49219002 0x30d43e549278e62 0x253612489bc9297) (w 0x255e3ba84570e41 0x10da4acc5651781 0x191648c89010c8a 0x277216ac53d05a9)) (q (w 0xa4466f496d86e2 0x24c3168915073e 0x26062648d36922b 0xfe43cd8a6d1921) (w 0x151625985449313 0x32fa4d9c93113e1 0x13c458a425184a2 0x216e544885a936f))) (q (q (w 0x13024f4c33f0fb5 0x31ec4f449f18d56 0x11744f880c90ca2 0x1cac49c87c51002) (w 0x27de22e84c093d3 0x1944460821d0541 0x44fb86ab0c42 0x200439580c913d2)) (q (w 0x1e1a460c9390f8a 0x2f8a4f4c0df01ce 0x274a016c02b005a 0x26a43c384091302) (w 0x2452016c02d0992 0x6fc64249158f16 0x230a0dfcba1184e 0xed453748c3839a)))) (q (q (q (w 0x28d6321838313ef 0xdda521c5831691 0xbaa539ca77186e 0x1fea53cc6ab0bfa) (w 0x45423f4a8b8a9a 0x1ee2560c3ef154f 0x318c40a4ad5898e 0x134c26688231072)) (q (w 0x134e2298434899b 0x205638b806f0ee1 0x2d0c56bc34312d5 0x259c1e189dd079a) (w 0x1e7a1e1c37105ae 0x153c3f44ae7875a 0x79c2248ad495db 0x141e18279031a))) (q (q (w 0xd0c07282b30006 0x1ee21e1c33d05ae 0x171414782790ae6 0x259c00283c3176e) (w 0xcf416b80e50566 0x15ce2a688328787 0x79c28f85511065 0x2b5626a818f09b2)) (q (w 0x31cc2e2842b06ed 0x156c56a8bb70206 0x394000833d0006 0xcc015834305ae) (w 0x273a013c3c3004e 0x299439b403389ea 0xd0c01c40e58ee2 0xfa21e1c0330f72))))))) (q (q (q (q (q (q (w 0x12bc03c803313f2 0x269c0418d3b1616 0x135c27d833d070e 0x1ee41e184c7139e) (w 0xfa443b8b7a87d3 0x269c03c80830052 0xe1c19b83c3098e 0x15dc4f943c38f72)) (q (w 0x69c0018ceb16f6 0xc7407243e98f72 0x153c05187711a16 0xd141a180270002) (w 0xcc1e183e9067a 0x2f2442f8868804f 0x396037871c8067 0x8321e1c66b171d))) (q (q (w 0x8361ab8353045a 0xcc21f4c9711aa9 0x1ed22bbc5df1396 0xde428d47b5876a) (w 0x95e0c4825690bf 0x7361d181cd0a09 0x299a1d1c45307f5 0x1ec57d48778ab2)) (q (w 0x2c442218af480f7 0x238e4718bc892e3 0x27ce38a82410ff5 0x27e66348c671741) (w 0x23b2532c5611591 0x2c645928af1005e 0x299e2ad837691db 0x2b564ee8bbf1871)))) (q (q (q (w 0x165c22382a70b89 0x32443442a787f2 0x101c0758a4095df 0x33ec041807f02f6) (w 0x2a146934af189aa 0x2d645334a8584e6 0x306c2224a678706 0x111426e8d589637)) (q (w 0x1374055844a9693 0x9c22bcc5790afa 0x16ec2228b4909ba 0x99c1c845798af2) (w 0x2d260ca8b1884cf 0x52c0a3806d0a21 0x124c58385d6969f 0x12e19f804a960f))) (q (q (w 0x3245fe82c514b5 0x31e063850a94b7 0x142e19185430bc1 0x35e2071c0e30ee5) (w 0x30a23b9c2cd08ba 0x20ec06a4b5d843a 0x41418b863696e3 0xf7c0678ae10ea6)) (q (w 0x20ec5b888550762 0x1c6432987ff0f7a 0x41431b4b71818e 0xf7c42a8ae10616) (w 0x2dc43f580d50762 0x1c6432987ff1076 0x1ef42c887bd018e 0x44c00a45918b52))))) (q (q (q (q (w 0x2341428315013a 0x25dc1aa814b0292 0x19ac31086071256 0x126425f86ab0d46) (w 0x18da00ac06f0466 0x35bc181832519fa 0x2abc3a9801510aa 0x20ac2a7884d07be)) (q (w 0x1c6403785a90b22 0x20e4406879d018e 0x194c3ff87bd1076 0xa82025c04b01c6) (w 0x23dc65a408d858a 0x18ec361409d9a26 0x19428681d90a66 0x4f42e981f1008a))) (q (q (w 0xea2063c6151256 0x11f40f8804500ca 0x195c4a1813d05de 0x115c28b40458c2a) (w 0x38e2ec89b480cb 0x19da09ecd5b1add 0xafc61441d9967e 0xa165878bce83e3)) (q (w 0x1eb2192c3ef00a1 0x1fea1d4c3370686 0x42c3a344578f6e 0x14ce2a783a88a2f) (w 0x12a2c8c42112c9 0x125c49745a997c6 0x8441754607892a 0x12a108c25f16ae)))) (q (q (q (w 0x113451d461595fe 0x1cdc06687d28c77 0x2f6416c84c68ca7 0x1ca216cc33709ea) (w 0x15fc02546c38192 0x1c662b28bda8aff 0x245a3a9c3350d11 0x234c025479d8926)) (q (w 0x1ef610786888f5b 0x46a3f5cced109d 0xbb208dc9431256 0x28b23ffc1150616) (w 0x322cfcb410b3e 0x360d9825f056e 0x20361d984af19dd 0x12a415c2fb0c2d))) (q (q (w 0xc443bb4839927e 0x1d063a087749077 0x9e2201c4030095 0x9a402542798aca) (w 0x9ae135804a84d3 0x12a2cec59d0095 0x15f4025457b8af6 0x1326264804a8afb)) (q (w 0x131a426c8b70095 0x159413b44c78aca 0x16562ca804a84ef 0x12a2cdc59b0095) (w 0xff402543f987f2 0x1006200804a87fb 0x1042206c5650819 0x102402544118aca)))))) (q (q (q (q (q (w 0x101e203804a8813 0x12a13ac56504e9 0x9bc02545978b2e 0x1b162b286c484df) (w 0x280242ac565138d 0x285402548b78aca 0x245e519804a91a7 0x12a49fca9b0095)) (q (w 0x159458449c79682 0x28562b28b2c9403 0x12a4e8c9d10095 0x21e40254a33968a) (w 0x1e5e3cb804a90f3 0x12a3cdc79b0095 0x2c840254a9b957a 0x2af65a1804a955f))) (q (q (w 0x12a57fc5651671 0x15945c44b0997fe 0x2cb6607804a9643 0x12a552caa50095) (w 0x15945954b37966e 0x29b6536804a9657 0x30aa077c0ef0095 0x29dc0254b398aca)) (q (w 0x228e451804a94ef 0x12a581cb030095 0x29c402542b18562 0x2d065cb804a94e3) (w 0x16aa300c5650c01 0x159459445ab8aca 0x24ee49d804a9653 0x31922d7c5af0095)))) (q (q (q (w 0x30440254b438aca 0x2d365a6804a968b 0x12a5b8cc890095 0x2fc40254af595ea) (w 0xe661cc804a96f3 0x12a4fac9f50095 0x24c0254b85970a 0x18b6316804a8127)) (q (w 0x12a0fac1f50095 0x2a6402545478a8e 0xe461c8804a9533 0x12a17cc2f90095) (w 0x224c02543d187a2 0x2e2666a804a9127 0x12a01cc0390095 0x28b40254b93999e))) (q (q (w 0x2e5e2b28cf4945b 0x12a5d4c56518a5 0xb440254b139626 0x16fe2df804a85a3) (w 0x13c25dac5651a55 0x159448e44f18aca 0x2ef6696804a923b 0x12a55ac5651569)) (q (w 0x22740254bc19a6e 0x2986530804a913b 0x16b216ec56505b9 0x330c02545ad8aca) (w 0x16662cc804a97b7 0x12a4a4c9490095 0x2f4025446f88de 0x2f8e5f2804a817b))))) (q (q (q (q (w 0x1162023c0470095 0x15942e844598aca 0x462b280108ba3 0x12a302c6050095) (w 0x159420749339266 0x163e2c7804a881f 0x12a37dc6fb0095 0x15944094acd959a)) (q (w 0x1e2e3c5804a9027 0x12a432c8650095 0xc9c0254be599be 0x1fce3f9804a864f) (w 0x12a138c2710095 0x2b540254007800e 0x15162a2804a95ab 0x12a3c9c5650f25))) (q (q (w 0x2604025426784ce 0x29ce539804a9303 0x12a578caf10095 0x1594266402d805a) (w 0x25c64b8804a899b 0x12a48ac9150095 0x262402542a7854e 0x15962b289b69313)) (q (w 0x12a2bcc5790095 0x2a04386404b8b3e 0x22be45787e88b3f 0x31ea376c6ed0d99) (w 0x310a4dbc6611202 0x6442f085df0a82 0x2fc6229882c9503 0x1d525fec8bb1059)))) (q (q (q (w 0xbd45134bff8532 0x30061b58ce885eb 0x2c82503ca071641 0x300e1b883af095a) (w 0x30360628cf70ba9 0x1f4c2a7833f0f51 0x177c17982728f53 0x2a6c4ee417d82fa)) (q (w 0x35da54dc18f0a86 0x30460c78c0f977e 0x80c2b185bb1aed 0x30442ddc5e11396) (w 0x8441a84c118a86 0x19ac000899d057e 0x97c2fe82eb0ca2 0x27146c2801e86a3))) (q (q (w 0x2adc0da81050e0a 0x26761a384a90536 0x248c4e58a010842 0xcbc1918303031e) (w 0x2d0c1018543167e 0x272a60aca9b1822 0x21242ec82bf13fa 0x30541a886dd0dd6)) (q (w 0x13bc1918303031e 0x2d0c10185430ac6 0x21a8ca9b1822 0x15444e58421133a) (w 0xd443fd85d906ee 0xc0c2788ba9031e 0x150c59f832f0646 0x2a6c6088b430406)))))))) (q (q (q (q (q (q (q (w 0x160468d890486a3 0x272c59584210caa 0x1f6c17b85d906ee 0x63c14d83510fda) (w 0xc8c18184f11752 0x2d0c1018543167e 0x172a1a8ca9b1822 0x7c35b81031272)) (q (w 0x1a40128b0b123e 0x8ac55b84450952 0xa6c0c682e5068e 0xc8c1818ba9030e) (w 0x137c26e8565065e 0x16042b181fd0a3e 0x13c41bb84210856 0xd442a180e3167e))) (q (q (w 0x30445a18203031e 0xc8c1a440259536 0xa6c0128c111686 0x2ada012ca9b1752) (w 0xddc2108025029e 0x150c0718b3f09e2 0x2d0c101818f06a2 0x1c62012ca9b1822)) (q (w 0x3212071c18d0646 0x53e0c38c27048e 0xb960c785bd1789 0x7621a8c3951661) (w 0x936194824d0a86 0x1f843ef87890ec1 0xca614d801f0e8a 0x1fd21cac2470db9)))) (q (q (q (w 0x13c2f044a98a2e 0x53c3bd84c71ade 0x176a027c543031e 0x23842da85810b0e) (w 0xd4c332866910e2 0x13bc3f682f70fb6 0x42c09d45178ac6 0xd4c3fa8747097e)) (q (w 0x42c416413b91ca 0x27142548509057e 0x4ec25f86ab0bfa 0x80c28b84930536) (w 0x13c0718b430606 0x150c126802505ca 0x21cc2da410b8536 0x20b42f187f48277))) (q (q (w 0x15964e289790cb2 0xbac2b6821917f9 0x1984480888d12f6 0x12a41a38001151e) (w 0xf8c00f85651a3e 0x2cac4e58581172e 0x13bc28b825f0216 0x38c18182030ac6)) (q (w 0x150c14d804f1686 0x13e12682e5004a 0x35da071c2bf0275 0x2982085c78b0cce) (w 0x277425f83470b36 0x212468e813b8dba 0x4ea28bc755105a 0x38c3fa87fb1956))))) (q (q (q (q (w 0xb94012818f0a2e 0x20e42b184ef049a 0x13c2a181d903fa 0x4ec607878a8277) (w 0x12da09dc04f031e 0x7662ee84290796 0x4ec10185e1004a 0x38a09dc2e50a86)) (q (w 0x17843f68203158a 0x2b12285c5430a16 0x1fb43f380e3072a 0xe5419181d8872b) (w 0x142c17280250a86 0x107c51643958276 0xe541e584b70b36 0x13c17280250a16))) (q (q (w 0x7642f043958276 0xe543ed832303b3 0x93417280250a86 0x80c085413b8276) (w 0x150c09d8b45072b 0xbdc616413b809e 0xc8e19187db072a 0x21c41768c4d0951)) (q (w 0x1aac35285170bfa 0x9342498323097e 0x13bc20f857d04b2 0x7c46288390ac6) (w 0xb941e584b715aa 0x150c2ed8c0b0406 0x4ec2c0818f004a 0x1b72126c29b009e)))) (q (q (q (w 0x42c1264323868e 0x4ec2c08c0b0406 0xc0c0ec410b809e 0x150c01282e50216) (w 0x188c1878ca68217 0x8c1bd867b0c52 0x27d2011c1b1071a 0x2c0c30a8bc10156)) (q (w 0x27c20186548277 0x31ac35c84f28363 0x1f5c3e387cd194a 0x4943bf41d990e2) (w 0xa2c13a42038242 0xb9616d8602849b 0xe565ab89851931 0x27e2254c8890531))) (q (q (w 0x91c5d6893d0526 0x11dc41742478492 0x2b92149c7f5124e 0x25412b44f387de) (w 0x153443b884a812b 0x1f544f3880284af 0x145e2a688368a17 0x13542a788cf0001)) (q (w 0x313a2b2c83709ae 0x20ca2b6c2b512ce 0x135c46745b58dba 0x2b8c41945bd89aa) (w 0xdcc26a88370a9a 0xcc6258833086e7 0x1e345dd819513c5 0x2b241a0890109ce)))))) (q (q (q (q (q (w 0x135c11683570cc2 0x63c0c8818b0ff2 0xa6c2b68c4b09aa 0x63c0c8818b0ff2) (w 0x15b446787ce8adb 0x13922b6c4d709aa 0x1b74625883310a6 0x15b42e5c4d709aa)) (q (w 0x24cc0d689608adb 0x2d6468a41ad8322 0x2384260844d073e 0x312c1168bcf0cd2) (w 0x63c0c587a70ff2 0x15b62b687e50322 0x63c26a8ce10b69 0x16d411184e68b6b))) (q (q (w 0x15b462584d709aa 0x15b419f85ca8adb 0x6b60d685650adb 0x24422b2c2bf0745) (w 0x63c0c889310662 0x16d65ac88168663 0xd1c34680d91775 0xe7c488844d0926)) (q (w 0x62c3fc8565107e 0x15b441b818f0322 0x20940d685bd0f9e 0x20dc46485b50662) (w 0x232441b43318ada 0xd1c3b6439f8ada 0x1e341f7884301b2 0x97c1b9882516b2)))) (q (q (q (w 0xde41cf88cf0f9e 0x135427384e5032a 0xcc43f2856d09ae 0x6b40c8818f0316) (w 0x13540f085728317 0x62c2b6883709b2 0x62e2b688371192 0x6460c583371aad)) (q (w 0x63c26a83390ea5 0x145c419818b09b2 0x312c1258190831f 0x10420c5c18b031e) (w 0x54c36e8c791026 0xa4056869f00ba 0x1dc46bb85ac80bb 0x436e854f18f2))) (q (q (w 0x1c0c07887730eea 0x17421f80010ec6 0x17619b80ad011e 0x1a7c070802712ad) (w 0x2b42088122811f 0x10dc48d85b881e3 0x273c3ba816f09de 0x32f407b808f004e)) (q (w 0x1d8c05683eb018a 0x316a047c767066e 0x1743ba83d908a6 0x153c3b883e3195a) (w 0xd0c0008767018a 0x23c07080f10766 0xed44a8408f8316 0x1dc3b880e187b2))))) (q (q (q (q (w 0x3c402e80e081e3 0x2ecc34f84430ee2 0x176047843f015a 0x386074833702d5) (w 0x17602e83e3011e 0x190a047c18b13b9 0x10fc5d983d900ee 0x4543d140e981c2)) (q (w 0x1c4c3858ce701e3 0x3c607888688247 0x2b5a0a9c7f50fb6 0x3a41da80e107c6) (w 0x38621f8bb30c86 0x3a62d483b907b1 0x5be205841106e2 0x131c51583fd06ed))) (q (q (w 0xa427689a70ab6 0xa40b7818f8316 0x38405684ed02f6 0x754698416f8ef2) (w 0x1fd441387e10e9a 0x186c32b894308fe 0x54a0c8c72511ea 0x58c18181230df2)) (q (w 0xd0c00081910286 0xe941da805700c2 0x32f419b83eb018a 0x102c2118be700ba) (w 0x2b4070816f067a 0x18636e882680af 0xf620a9c6dd0fcd 0x1fec37c830300a6)))) (q (q (q (w 0x14e53780010dba 0x14c0c8c6dd0e29 0x14e0b18a6f066e 0xf640d6c86b1125) (w 0x29bc001816300a6 0xf6403b81ac80a7 0x1d3a0d6ca6f0006 0x1b743fd87e7174a)) (q (w 0x1c9447a81ad03ab 0x15c537800100a6 0x102c2088423067a 0x32f419b80c517ce) (w 0x2b402e80e102de 0xff44ee896a80a7 0x5bc02983b314de 0x114c52f40578316))) (q (q (w 0x1b741ec884900d2 0x103442a841d180a 0x32f41f580c500ae 0x28c1d98a6f00ba) (w 0x2b40b78053067a 0x204c01c405781c2 0x20ac295805907be 0xcf45378057134e)) (q (w 0x3840b780530766 0x21f2029c18b015a 0xfac579843b00d2 0x120c05183b306f2) (w 0x4142d340578316 0xde41f58057091a 0x343a02bc0a30766 0x15a070c0010dba))))))) (q (q (q (q (q (q (w 0x110c02e80c5067a 0xcf4392405780a6 0xcf4051416f82c6 0x1a44310816e835b) (w 0x6b41f583790876 0x6b61d280f082df 0x28c000867119cd 0x7861bc83eb0686)) (q (w 0x782125c6fd06a9 0x31402b816f067a 0x2b401880f700ba 0x2f6a02bc0530886) (w 0x60c22181810822 0x14c0188057030a 0x1ac202ec18b015a 0xcf41a18cd90dba))) (q (q (w 0xc402b805d02f6 0x1c52029c0ad00a6 0x215a02bc76f19a6 0x1f543ed405d99e2) (w 0x114c5dc40f78a16 0xbc0c7416f9092 0x14c05680f90062 0xdc401480e88303)) (q (w 0x104401780030816 0x2b407c80310302 0x2aa425f40e980a6 0x60601785a881f3) (w 0xc601480311541 0xc20c7cac30ed2 0x132458840318932 0x10fc02980e7146a)))) (q (q (q (w 0x3d20f0c0e90886 0x14c05681e10302 0x2dfa0c0c0e90886 0xce40b541e191ea) (w 0x34bc01887ee8663 0x31ec15a845886e7 0xdcc3e587e117f2 0x1bc2fc86a10982)) (q (w 0x339c091861d0c32 0xa41ec83a5018a 0x14c07a818f0886 0x48e1f580e9015a) (w 0x1c4c3fa8927192d 0x8cc62843738f96 0x1f6438e880300de 0xcd41b980310e7a))) (q (q (w 0xcc4000818f0246 0x31407a8975136a 0x2b4207805307d6 0x110c0c08a15083e) (w 0x175a091c0e9087e 0x13fc25f88470c5e 0x12fa198c18b056a 0x543ec4373908e)) (q (w 0xcc43e6877d0f8e 0x1a841b9823312ba 0x1bc0a586190cc2 0x12fc44283d8802b) (w 0x540078aa9076a 0x103c19a833f0002 0x11ea198ca1506e2 0x540b28bf711ea))))) (q (q (q (q (w 0x18644a186a101f2 0x103c1f58ce70c36 0x23e41f98782802b 0xcc400a800113ee) (w 0x20b200aca1506e2 0x1b4449e8b1114a6 0xf64034814b0c36 0x1e4441783b513ee)) (q (w 0x25d420783eb002a 0x263c5c64015942a 0x1a844bd893d1622 0x1a7c4fb8975097e) (w 0x28541f580151586 0x26d44ba4015881e 0x31409180e7002a 0x107c056840f00a6))) (q (q (w 0x10fc2218181142a 0x39c321401581d2 0x1fba091c0e9087e 0x3c40188851112e) (w 0xa4c3f04031818a 0x153c000833f0672 0x63c01887cb1052 0xf8c0c083eb018a)) (q (w 0xa41ec83a5002a 0x2b4029812301ea 0x176a018c0e90886 0x63e1ec8b190a2a) (w 0x63a149c8c10ec5 0x48c07a80310052 0x107c056840f00a6 0x10fc2218181142a)))) (q (q (q (w 0x54611877901d2 0x28c200ac0e90886 0x12fc35586210296 0x124c0d4818712e6) (w 0x424685231456 0x27dc02c805b0a56 0x62c4d380690762 0x5dc0bd85268063)) (q (w 0xec401489dd0062 0x31400a83f7134e 0x3a42218053015a 0x1de458c40158316) (w 0x5420184c70053 0x29bc4b5403181d2 0xfdc22189dd0062 0xc60c5801501d2))) (q (q (w 0x131c01883b30051 0xa60748403002a 0x1de46408a2b14cd 0x27744a94031887e) (w 0x62c074801507f2 0x1d2c23b87768247 0x236c3b085db0ec6 0x254c156855d067e)) (q (w 0x13940178b25041e 0x103c263841f1632 0x3143af8123142a 0x110c21f8053015a) (w 0x48e014801501d2 0x20b43fa82bf08ed 0x160c481418181e2 0x6060c087ed05ee)))))) (q (q (q (q (q (w 0x63e41780f10fdd 0xcc63e580f10f85 0xce42ed818f0302 0x1574537833f074a) (w 0x139459282ad09de 0x6065678195098e 0x78467f80f10c99 0xbc19f8b24831f)) (q (w 0xf641d28163031e 0x3d40c0897500ee 0xfac0628acf005e 0x2b4207812300a6) (w 0x285420f8015098e 0xa4074843f0886 0x5407484c71632 0x5419f896a80a7))) (q (q (w 0x14c07483f9011e 0x19340788d668303 0x23c1f58a6f074a 0x3140c0896b07f2) (w 0x23c09180150052 0x3a4221805307f2 0x14c1fc8030802b 0x54400ac0e9002a)) (q (w 0x561a280148053 0x62c22084631169 0xcdc0018d608063 0xdc41d78b2080a7) (w 0x48e0c5837681d3 0x248a0a8c18b10f5 0x62c4e341818316 0x7860c589a0831f)))) (q (q (q (w 0x2eba156c18b06cd 0x62c33f43678316 0xdde0c58b1486e7 0x2efa1cfc18b1611) (w 0x62c59643b98316 0x103e0c584ae881b 0x2eda17fc18b05fd 0x62c58e44118316)) (q (w 0x10fe0c58abe8847 0x2b82220c18b15f5 0x62c57944438316 0x11ee0c586de88b3) (w 0x26ea241c18b1681 0x62c55b44af8316 0x135e0c589ec89ab 0x27d226cc18b16f1))) (q (q (w 0x62c0fa44ed8316 0x5ce0c5817283eb 0x28221e8c18b07a1 0x62c4e644ff8316) (w 0x145e0c58cac8a17 0x2c12295c18b19f5 0x62c69d456d8316 0x169e0c58d8c8ae7)) (q (w 0x2f6a2dac18b1495 0x62c2cc45bd8316 0x33e0c580ce8b33 0x3522e5c18b1141) (w 0x62c0e340d58316 0x4660c58118838f 0xf522ecc18b18d1 0x62c35443d58316))))) (q (q (q (q (w 0x18560c586c88bc7 0x2f92311c18b10b1 0x62c40f46298316 0x190e0c5896c8c5f) (w 0x1a33fc18b1891 0x62c56a40078316 0x1b260c587928d53 0x23b236fc18b14e5)) (q (w 0x62c09e47038316 0x1c660c589f8827b 0x185a03dc18b00f5 0x62c42d46178316) (w 0x12e0c5804a8ea7 0x4ea3b6c18b1019 0x62c555413b8316 0x62e0c582468ef3))) (q (q (w 0x2b62046c0cd0119 0xfac3d6424781b2 0x1e3636e8c788f13 0x2f6461382d904a1) (w 0x201406c8ad284a3 0x1e4619f86dc85b3 0x201c40280d901e1 0x19540148cf68f27)) (q (w 0x1e8e19c86dc8cab 0x19523d3c6551009 0x1f561ed87cf86ce 0x1d923efc30308d9) (w 0xba455c47e5868e 0x203615e8c93144e 0x2ae435382e906a5 0xe6c3bc42e98fe2)))) (q (q (q (w 0x203c6648bad084e 0x194417482b5057e 0x184c348866b0c42 0x1fc4191876501b2) (w 0xc8e3c887dd0f46 0x1954213c3db02a1 0x1de40a28a0e8ef3 0x1f943d18323100a)) (q (w 0xaf44df43238dba 0x1f7240bc0010f23 0xfdc245481f867e 0x20ae2498b7e904b) (w 0x11b411683030279 0x38a419c2bf06ae 0x13bc18184230082 0x14d42b1813d1ab6))) (q (q (w 0xd8c1b289b88083 0xafc5d6880e81c7 0x188432882e9056a 0x36430986910cd6) (w 0xba63f88655100a 0x158e26484330dbd 0x201c41bca89011d 0xba42b1825f00a2)) (q (w 0xc8c404836306ca 0xba619c881f041e 0x158c30b86550f25 0xb9c174836306c2) (w 0xd9619188090992 0x1e4e1b18361154d 0x5343a980d90f4d 0xbc40e7821b1982))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c2fe862104be 0x1e4c40382e90f5e 0xd9407186d51566 0x23a0a6c3231012) (w 0x1e9e4e9848d083e 0x201c1d8814d020a 0x38c36a8ab30f26 0x536191880906ca)) (q (w 0xc8c40483b10f4d 0x1e9e41b865486cb 0x3641c38d1711e5 0x1e9c09688050cbe) (w 0xd7c1b28105025e 0x1f74191880906c6 0x58c3964365829a 0x1c3c19a87f1102e))) (q (q (w 0x4243a483e500de 0x1a2c335894308fe 0x10bc06c8ad30d22 0x1ebc1b1836106be) (w 0x201c0a687dd05d2 0x126454f414d86ca 0xd8c1b083771022 0x201432a83db089a)) (q (w 0x201c1918809029a 0xd043b2414d86ca 0x9843a442e9829a 0x1e5c4698143100e) (w 0x48c13980a5015e 0x7fc21985af1022 0x73c0c6810b03fa 0x20e41a881bf0d12)))) (q (q (q (w 0x1f74264829b06c2 0xc8c404834705d2 0x224a052c14d0eca 0x1b1c39c8b1107a6) (w 0x14dc29a84c90b5e 0x15745cd41fd8a72 0x1b7c55781fd0312 0xa6c1a380a50a6e)) (q (w 0x2024264814d0eca 0x2042052c2e90646 0x2d5c0278215117a 0xb6c38c87af0fe2) (w 0x18c41a38bc7056a 0x114c40784f5175a 0x184c22680cd0e5a 0x1d941b1835f086a))) (q (q (w 0x1b5c328866b029a 0x29407186d50d1e 0x19541ed8376809f 0x7f424c881083fb) (w 0x20143d3880708f2 0x20241b18361009e 0x38c36a8ab30646 0xd043ee404f814a)) (q (w 0x13e0a68765009e 0x1f92052c3df081d 0x6842d4414d8f26 0x986264861683ff) (w 0xba61b1835f09a5 0x132432a8a6d0bc5 0x202c2a787ae8647 0xb621bbc04f06cb))))) (q (q (q (q (w 0x201c520814d128a 0x532217c9d30156 0xb64403868b1286 0x5361bb84070812) (w 0x1d940a6842f0afd 0x29f432f8981068e 0xddc07184c905f6 0x202c2a688090daa)) (q (w 0x13e1bb881f009e 0x1a3c1bb82d90fc9 0x2c3402740e3809e 0x13e0718655089a) (w 0x2aba071c6dd1011 0xd0c3d7414d8ac6 0x13c19e87c685b3 0x10be2a7880a86ef))) (q (q (w 0x11fe02783450f8d 0xb5c1a18bad06c9 0x113422a880f0e5a 0xd7c402843505d2) (w 0xba602787c706c6 0xba21afc3091a21 0x1a6403489130882 0x3c43c98d2f018a)) (q (w 0x11fc3b2836306c2 0x1c3c1f1842e86c3 0xd8e23f876500de 0x540a3810513a5) (w 0xf7c2b64015818a 0x5243a4810506cb 0x1a443108363196a 0x153c40587a705d2)))) (q (q (q (w 0x1d941b088070762 0x1952174c7dd08fe 0xddc17443618772 0x1f1c16c820f01c6) (w 0x1004566404f809e 0xb661bf812281c7 0xf3409142e98f36 0x1fec4ef880286c7)) (q (w 0xbb44c3888d0ffa 0x10be437814886ef 0x11fe57183b11a8d 0x4c2269c3f70245) (w 0x22229bc48d14ea 0x1e9c4f2891d07c6 0x134e26984d68ac7 0x226bca2f028d))) (q (q (w 0x165c23846139712 0x1a2608a84d68cbf 0x13c24b84950db5 0x1b1e07681b88d17) (w 0x15ea36dc4c90b5d 0x1b7c5c3470f9316 0x29dc295472d8246 0x1d262648b7b1706)) (q (w 0x1cb429d83ad1579 0x63a3b2c4c91466 0x132400484071312 0x213c3d887e88f27) (w 0x1ebe42887fd0fa6 0x1b7c39683f9088d 0x18c1e68abc8e5b 0x227c3a4879302ee)))))) (q (q (q (q (q (w 0x1102031c4c90e5a 0x1ce23c9c4c91352 0x9ac11281a9030e 0x2c4c2bc857f17c6) (w 0x1e4c0bb840704e2 0x1cb444f874900c6 0x1102031c7650992 0xa8400f81a9818a)) (q (w 0xd5c330890113c6 0x896034821d042e 0x172c260864710d9 0x7c67b844d08c6) (w 0x31406480d90e6e 0x2572138c7d30696 0x9c42bcc14b11ce 0xd2c3ad87d3044a))) (q (q (w 0x12c2ce8a2c844b 0x9c62c0857a8097 0x2d2a1a5c4550981 0xe242d4472d96ce) (w 0x111403b848e8e73 0xbc39c448f87b2 0x251c4f2402f8e92 0x19542348cf28e73)) (q (w 0x1ff44578ccc8e93 0x1d6a3b2c7710672 0x1a9c373881b10c2 0x196c446861f0cc2) (w 0x1cdc19c87fd06be 0x2c405481050eca 0x4843a881290ee2 0x1f4c09687e904be)))) (q (q (q (w 0x1f1e353881a8f27 0x41458f8b551969 0x22bc3a887e90ee2 0x48409487fd025a) (w 0x31c30d47dd8002 0x22bc23640c789ae 0x219419c884f0ffa 0xd0c3e98121025a)) (q (w 0x173c28682ee8fcb 0x19843f288510622 0x186c30c86571256 0x206c2c087d30d4e) (w 0x25ac0dc857d0686 0x2a40828981108a 0x4a43b880b1015e 0x4843a8812d0fd2))) (q (q (w 0x1e4e1a187928b9f 0x97c06c8afd0d4d 0xcdc0dc87d31036 0x4143c980010fba) (w 0x1fa409487710152 0x116a054c5cf025a 0x17f41aa83530366 0x263442741298cd6)) (q (w 0x3bc249844d08ca 0x15f42c084290246 0x13b406f80ab0e6e 0x1024054848b13de) (w 0x274c1a3896a81df 0x116e19c896a8367 0x19ac40687fd13a6 0x13b635586510c42))))) (q (q (q (q (w 0x12f427681b30ee1 0x122c24987371a16 0x206c3f484090152 0x92a276c7d301de) (w 0x57e0af8159115e 0x6ce20480a90365 0x2a4245849311d1 0x58c5d845cf8812)) (q (w 0x206c3b885cf0d4e 0xc2c00545cf81de 0x214427d86230ffa 0x24ac692840f169e) (w 0x1a8c5d8866b0c42 0x1e6425f8b7f0d56 0x1dc43f48493106a 0x3642e78717009e))) (q (q (w 0x27bc27681b30ee2 0x206c20480a90916 0x15f2005c7d301de 0x186c12c892b1526) (w 0xc4406c8a3d0666 0x10e401185b88367 0x24644958871011a 0x1a942c5858d0ca2)) (q (w 0x1a0435586a10d46 0x20d43cc82c5114e 0x13c3b880d90926 0x1b44cf8af88047) (w 0x246435386b70872 0x12fc35586a10c42 0x103c1c581670e2e 0x2a424584930f32)))) (q (q (q (w 0x1dc406c87e90812 0x13c0778d191036 0x28f444188a6811b 0x122c249808d0ea2) (w 0x213c3f484090152 0x3bc40d877101b2 0xc2c6928850811b 0x2343fe8b2f115e)) (q (w 0x1024054848b0926 0x213c077881b0fd2 0x2cbc69288ae811b 0x19ac3e987fd0f5e) (w 0x13b642788a70d56 0x2a424584930676 0x3bc046881b0812 0xe2005c00b0fa6))) (q (q (w 0x2c168808d8686 0x15fc19f80388017 0x10240058005109a 0x221c2db400b8012) (w 0xccc3a840ef9572 0x2456e81b885a3 0x274c56b458b800a 0x349460988ae8b9f)) (q (w 0x213c011875c8f27 0x206c207852f1a32 0xb4616887708047 0x103c011852f09d9) (w 0x122c24987e905a2 0x173c3e9877101b2 0x1d6c14340239036 0x304c3c98bb10ffa))))))) (q (q (q (q (q (q (w 0x8c4288d250392 0x41a3877101b2 0x1f4c12682751abe 0x274c26382590b9e) (w 0x206c00580b30152 0x274c4b540238b16 0x93605485ce8393 0xfac2c384c50879)) (q (w 0x25ac65d89d319b2 0x1fa412f80a90012 0x65427442d18016 0xa8c46184c5087b) (w 0x1b442fc81030ade 0x186c30e8379089a 0x36435b83e514be 0x29c1f5800b000a))) (q (q (w 0xd1c3b884051036 0x342c52f40a7815a 0xad434d44e99036 0x3641f584e9014e) (w 0x101440d83470ee2 0x1162053c3ff0b96 0xe7421e44818902 0xe2c1bf837b1086)) (q (w 0x120424683ab0246 0x19fc2f584c70cf6 0x29c034806d00d6 0x1e6404b85cb0e2e) (w 0x3641ff83eb0016 0x206c05483470ee2 0x29e46e804f080a 0x1f4c12f833f0fd1)))) (q (q (q (w 0x29e00580a70686 0x14044867f12d5 0xd0405380a90012 0xe741ff85ca873b) (w 0xd1416887d2873b 0x19fc044839d014e 0x2a4004800512d6 0x29e1ff85cb014e)) (q (w 0x29c0e4424d849a 0xb461a381c98152 0x1d6c297840f0915 0x1ff426384770536) (w 0x1fa44e98d2510a2 0x2a4053800b018a 0x10f60648476873b 0x2c011828f04e9))) (q (q (w 0x9d615e843c8047 0xe7405a80bb0e6e 0x1dc43f4800b0ffa 0x214414d802305a2) (w 0xce405480a71a4a 0x2ec43b240238392 0x1d2430f87c6816b 0xce43fe835f0cb6)) (q (w 0x1d445d880b50e6e 0x97c16887710046 0x2a405389d3098e 0x2e0e487e90016) (w 0xcfc005824d0fa5 0x2a405389d312d6 0x28f447b835e8017 0x29e4db86e68047))))) (q (q (q (q (w 0x56400588a9097d 0xd1c1a0815e8153 0x1aac33581610ffa 0xfbc37640a98152) (w 0x57e0758062816b 0xde44bb88630a35 0x43e98b11057a 0x56c3fe8717068a)) (q (w 0xe439b800502ba 0x25ac054815f1036 0x217c58841c9868e 0x1a8448c83450fa6) (w 0x140e488a9097a 0x342c40d80390e6e 0xd1c4b580a902be 0xd1432941c98016))) (q (q (w 0x72440d87370186 0x30e00588290152 0x93624c88e51791 0x1d440ad83470df9) (w 0x1f4c15e86e706ae 0x2a60548737068a 0x290459283eb1645 0x2a4330897b068e)) (q (w 0x30c07580050ffa 0xd143e981c904be 0x2a61a087e90676 0x30e3f4831d0f91) (w 0x1ff4185833d0fd1 0x205421740eb866e 0x7263b880010dfa 0xa3e3f4831d15b5)))) (q (q (q (w 0xa1a168c11b0c35 0x1ff43e9875b01b2 0x241401c8270867f 0x48c01d822084e3) (w 0x15fc3cd879f0dbe 0x2401c896b15ce 0xad406e826f0566 0x9bc2c78d1904e2)) (q (w 0x18dc38b833d109e 0xcdc3fe83430002 0x357a01dc0a90ee2 0x137c5b8422180c6) (w 0x282c42842719276 0xd0c3f4800104e2 0x20a416b82b3067a 0x9bc05487710016))) (q (q (w 0xd1e06e83370ffa 0x28ea075c0eb10a1 0x88468c8163102a 0x2a43b883430002) (w 0x22ba06ec34701ba 0xd1c01d80dd067a 0x98c176403b866e 0x291c35584150bfa)) (q (w 0x3ac24c84bb14d2 0xcf43f487ad10a2 0x2c41480970b62 0x1134203826f0536) (w 0x29dc56b40dd954a 0x3b455280dd08e6 0x1a2a06ec03b080e 0x27ec51f85b9071a)))))) (q (q (q (q (q (w 0x21c441a884f059a 0x1a8425d84bd0c3a 0x3ae40d8a270c32 0x2b463e82710565) (w 0x3ac3d6878b1276 0x214419e87e9058e 0x1a8425e84bb0926 0x342c51386190cc2)) (q (w 0xec39b80dd1036 0x20a419b826f0ffa 0xee05487710016 0xbb454182590f11) (w 0x2b7c181844d0fd2 0x21442ca8093122a 0x20a424988a90932 0x1874489861b0cae))) (q (q (w 0x206c06c86a716fe 0xec3e9800b015b 0x225206ec0a90ee2 0x34643e980eb81b2) (w 0x1dc440d80dd01db 0x299a06ec03b0152 0x2864445814900d2 0x101c062844708c6)) (q (w 0x1dc444a80c90e6e 0x37401d87d30152 0x98e06f84468443 0x101c110844d10ce) (w 0xa24428422181ba 0x111c06280ab0f5a 0x2a43b88829089a 0x88400580dd080e)))) (q (q (q (w 0xcac66687fc8157 0x124c42880930606 0x1d4435084bd0976 0x3240a388cb0c32) (w 0x1cdc234826284e3 0x101c11080ab04e2 0x20a401d87d301ba 0xee05487710016)) (q (w 0x17d2055c04f0be5 0x13c1b440dd809e 0x9c602786748443 0x179a144c04f125d) (w 0x13c2f542c7809e 0xd1e0278a108657 0x267a1afc04f183d 0x13c24f4369809e))) (q (q (w 0x4fe027813e873b 0x144220ac04f0d7d 0x13c08b443d809e 0x4e0278012822f) (w 0x1d2045c04f0115 0x13c5a74075809e 0x13e0278606888f 0x118e4b580390a39)) (q (w 0x2043b882250001 0x101c1fc86ad15e2 0x8de11b84411482 0x28a203c0810d59) (w 0x51447a447385ce 0x14e00480528903 0x4632a80111481 0x6240e582790565))))) (q (q (q (q (w 0x9c0d389cf03be 0x69e414833d0016 0x2da20e5c2171335 0x1dc40828125115e) (w 0xd0c1a288130002 0xcf43f483370ffa 0x2c0d386ad0766 0x172c38b41a79052)) (q (w 0x1ff43b888af0c6e 0xd0c0008105066e 0x4941fe833d0a9e 0x23c1a18001068a) (w 0xff404741df87fa 0x127e1d9849104f3 0x1162274c5330ff9 0x29c44b544ed8766))) (q (q (w 0x127c25884ed0102 0x14461b583b3091a 0xd14288813309d9 0xf3c2314133866e) (w 0x127c09981230686 0xecc246849107fa 0x1641d9885c8267 0x2343cb43cf8266)) (q (w 0x6d41e783cb0246 0xd1419e8009024a 0x1fea046c13303be 0x6d63b787150c6e) (w 0x404683e30aa2 0x12bc07b88930686 0x17c09281df079e 0xcf41a28133020a)))) (q (q (q (w 0x54a046c3370766 0xb5c5d641338686 0x11342298aad1092 0x2e3c33488e10982) (w 0xcdc3fd89e50146 0x29041fb808e82a7 0x1dbc37c80c51026 0xc2c0a9805900fe)) (q (w 0x2443f884b0ff6 0x2341a18001066e 0xf8c0c881330766 0x107421f41538686) (w 0x6461c18655011e 0x2340c88ab502a5 0x1c7431b877682a7 0x2e6438041df9006))) (q (q (w 0x2e643a343cf8e16 0x2e6439f443f8fb6 0xf3c21f86370ec2 0x3dc000852903be) (w 0x41409283430d8a 0xd140c88ab51026 0x241f18153038e 0x54e04683370766)) (q (w 0x105a0c8c12b1881 0x6460c881050c6e 0x2c7c4f28015034d 0x153c3f4877112d6) (w 0x54c04683b308ea 0x40958059020a 0x13a419b80f70686 0x1d4200ac33702a6)))))))) (q (q (q (q (q (q (q (w 0x153c3fe87e90bda 0x20400086471882 0x54c034807700fe 0x5600a84ed066e) (w 0x1db41b5837d091d 0x22fc31741a78766 0x2440981a70052 0x54092808d0766)) (q (w 0xd8455a401582a6 0x4bc1d9848d011a 0x22fc0c04015802a 0x204c248848d0052) (w 0x5404683b30012 0x2ca45be818082a7 0xc0c0c88bca834f 0x185404785cb0cee))) (q (q (w 0x69c24383f710ba 0x5404683370766 0x6460a980590002 0x25940d3c3e302d1) (w 0xa4415984e30c2e 0xcdc2ef85770516 0x10842e88125068a 0x121c01483d91642)) (q (w 0x23419e8191002a 0x2360a980590766 0x164046885d0301 0xd0c00a83b302a6) (w 0x2041d989e4802b 0x359c4aa88aa811b 0x215420e85c5056a 0x97c1bb4153803e)))) (q (q (q (w 0x8ac1168d671156 0x18042e284e1056a 0x233424983b90852 0x17c082800902a6) (w 0x54e097812501ee 0xff446683b90df5 0x6440a989528323 0x19c435341538256)) (q (w 0x254c45581df81b2 0x48c1e5848707d6 0x29bc1bc885d02a6 0x2040468015003e) (w 0xce409581050766 0x121c50385ac82a7 0x54c04781910d92 0x54e1d9808d14de))) (q (q (w 0x6462068a071aed 0xdcc1e685d109b1 0x54c25781810322 0x2341d9808110ba) (w 0x5a62e5816882a7 0x69c0b483710b21 0x20442e84af0302 0x49409583390766)) (q (w 0x49409581a682d3 0xa1c3b741918672 0x34642a689930ff6 0xa2e00f8a39124a) (w 0xa463a586930ee9 0xa4419f80d912b5 0x1f62145c01f0516 0x1f443e18743077e))))) (q (q (q (q (w 0x3642a6816e8523 0x254c07b833f0522 0xa2c249848707d6 0x54c0b480f70322) (w 0x7c1d98a6f06f2 0x4bc0828015011a 0x236092812b0672 0x152c0c080950aed)) (q (w 0x8ac574855f040e 0x148c27183cd0c2a 0x217419c808d038e 0x17c1d9808114de) (w 0x22aa046c12f024a 0x116204ac95301b2 0x2061d98081011a 0x1fec3f387b11091))) (q (q (w 0x272046c84b0fa2 0x1dbc3a7825f01c2 0x1b7442587d10fce 0xecc1b0848c813b) (w 0x1e341f287d082a7 0x20402383790dba 0x7c276807f00d2 0x54c0048813002a)) (q (w 0xecc248848d07d6 0x1fe47486b6808f 0x204c023805b1125 0xecc27681530012) (w 0x2714518883a808f 0x1dda02dc6d70bfa 0x15bc1f584af1732 0x148c262852900b6)))) (q (q (q (w 0x154412f876f038e 0x17c08280810002 0xecc00a875f10ba 0x1d84092873f00b2) (w 0x1e34023812f0256 0x16e023812b0102 0x20430a808f08c5 0x54e02380590766)) (q (w 0x1f4442581b30e9d 0x23342498c8b0aa2 0x40a983fd095e 0x217409781250102) (w 0x5402c89e5003e 0x17c1d9889300b6 0x77c3374153808e 0x41404084af07d6))) (q (q (w 0x16c1ec837910ba 0x1641d989e5003e 0x2720b4c047002a 0x2040b4896b07c6) (w 0x54c095812f024a 0x226204ec015008e 0x3640ef83eb1056 0x16c1ec8379020a)) (q (w 0x27400a89e5003e 0x16602380590766 0x2e643ec80d51361 0x14a402c87430f86) (w 0x494097809d0a46 0x204000804700be 0x341a00ac3b3002a 0x540bd80151976)))))) (q (q (q (q (q (w 0x100c245404794ea 0x16e15f8af680b3 0x136175804d05d9 0xa3a040c0b706a9) (w 0x286a04ec2bd0192 0x2de30d80f10cae 0x7c06c86a707de 0xa6c42284c70e92)) (q (w 0x1104051412584be 0xa3c372812f818a 0x54e18e87e904be 0x27439b84c70e91) (w 0x97c18e86e50146 0x1ac09f409d8fd2 0x10dc62384bc827f 0x1984334891911c2))) (q (q (w 0x5be586864e82d3 0x291a0c8c0c9053e 0x99408984970ace 0x182c32082c70442) (w 0x26c20d80b90c12 0x3fc07e8393002e 0x18444f840178502 0x19742dc82a1002e)) (q (w 0x64458686e90c9e 0x200bc45d0192 0xec4023409b842e 0x32641f782aa8173) (w 0x2bd20c8c4c50992 0x319c10041b38992 0x77e24988fc838f 0x2a520fbc1f70251)))) (q (q (q (w 0x30043a941e383c6 0x178456142078caa 0x97c52d42658926 0x2714463846c8503) (w 0xcb42118a808517 0x1fd408a87da8523 0xa9e23082a68557 0x2e6a159c91d005d)) (q (w 0x237c2b5433f8992 0xdae3ba898f074e 0x15aa1b8c46913b5 0x1952160c2c10aea) (w 0x2242018c4410062 0x5e42d743778a9e 0x484244437d82f6 0x113432a43a7880a))) (q (q (w 0xefe20f81228767 0x21e6c22b0001 0x9dc18043cf80fa 0x6160c2837c84ef) (w 0x8d611a83e31089 0xe00183871135 0x206422982df1091 0x195216fc44d0caa)) (q (w 0xcd43f3430188d2 0xf963bc845a86fb 0x1036251808b0981 0x240435b801b0545) (w 0x206220bc0d90c32 0xcdc3e883e501d6 0x1d3c08381610ede 0x1dbc19a87e702ca))))) (q (q (q (q (w 0xb7c4b5416182c2 0x15f20b0c1610672 0x1aac2c0865114b2 0x52a16fc4bd0d02) (w 0x2bc43b780c91116 0x156c2f18069098e 0xe0c3e7844d08c2 0x1cd419b87d10caa)) (q (w 0x33121f2c33902c2 0x1aac1bc8a5502ba 0x165c212841d0e9e 0x2e641a58a3913a2) (w 0x14a419a87e7011e 0x94465c84c707c6 0x25ac2a782d317b2 0x2ab42d883390002))) (q (q (w 0x1cd41f28819019a 0x94619b87d102c2 0xa7a1a5c62100ad 0x45444a429f8ca2) (w 0x15e0b3805687cb 0x402b845d1115 0x1d3c12888490672 0xcdc3e8876f0192)) (q (w 0x1d3c0ae81610e6a 0x32419d876e80af 0x58439a83370fa2 0x9c435c84ce82bb) (w 0x130430680fe82cf 0xd2a07fc1670726 0x25ac375833b07c6 0x2eac0d580ff0b72)))) (q (q (q (w 0xce400085811396 0x21240ae845d058a 0x1f440b0873504a2 0x12942508831066e) (w 0x129c4258493064e 0x1174162888100ae 0x58439a82511092 0x19207fc3370fa2)) (q (w 0x2d84275881906f2 0xa842dc819509de 0x1a94328891910e2 0x3fc25e86ab0d42) (w 0x21240ae845d058a 0x1f440b0873504a2 0x2d2440c4065866e 0x1a8432886450542))) (q (q (w 0xb1425e84c30d56 0x944424815d08ba 0xcdc3e881610e6a 0x271207fc065098e) (w 0x195c07e81370272 0x31ec327864b0c1e 0x57403280ff06fa 0x2124162845d00ae)) (q (w 0x1f440b0873504a2 0x1f7c2ef4057866e 0x220435585810cd6 0x5bc63d40658982) (w 0x3fe2c1888081fb 0x303209bc25f0545 0x13ec0c041398686 0x58648a894902bb))))))) (q (q (q (q (w 0x59e4568c871485 0x20b2193c8d90001 0x68c36e434b8042 0x1fd415582f486fb) (w 0xd3e1a7802085eb 0x5a1c9c8e30975 0x1f8c1948761026a 0x1d7a09ac7c30f02)) (q (w 0xb143e587c307ca 0x4d41f28b628837 0x12641af44218836 0x244c02d8436884b) (w 0x1fba02dc8710bf2 0x4a21bc7e11252 0x184415e8a270226 0x1e043f1866b0c42))) (q (q (w 0x287c34887c30fb6 0x4a089c0cb0042 0x444307861f0cc2 0x31ec52e864f1202) (w 0x1f2c3f082bd04be 0x44c3c788230fea 0x56c5fb40138196 0x10fe548875e8227)) (q (w 0x66e0cd80ab0c65 0x3222dc1630e85 0x28ea006cc7b069a 0x105c1b4434d820a) (w 0x16145e780810cc2 0x10da22ec30b04be 0x124c14b44639a36 0x1f2c3be835f084a)))) (w 0x14bc4530a0e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1053962169304072327),(3,626464158805286995980201558130),(5,131956093378672),(6,427446162770274953533887961668028731867158),(7,657604719695413264),(8,981902926334279795),(9,4422040718792915483331490442633241),(10,1794187),(11,20106601902529836385319151595296096281),(15,14362787926),(16,12618090910408166268950),(17,2398342469450127876118),(18,1139543211574140983),(19,16711606407),(20,1728663),(22,8670956108524597166144),(23,129207045775474),(24,14429659278),(25,37782289463144991978414102),(26,100615582785671),(27,846816880043695580120248672326),(28,131956630470770),(29,1080944732324888602),(31,3394610782210705539086),(32,626470506329796635004422856759),(33,5030567475053165431379410838536221),(34,69288159443515199456957111334787563537),(35,1058466873409618054),(37,1117021914298490994),(38,1414163272303001611),(39,1747451637243011144),(40,2332739577330310856679650824142879),(41,869281600038428811),(43,15705055338),(44,990912328974418034),(45,1042382087327481035551121268758),(46,1135043459901522009),(48,128657491607642),(49,129207045898354),(50,76472675203001665288863799),(51,4462672392202728040652061640122506),(58,13903901385238838151036934),(61,118208171524241),(63,414378998165135374),(64,34759015660898587941142554),(69,1837523629521952844),(70,792357796619918106011788296298),(71,1974484),(72,37783396492985339442855992),(73,1139547609687883890),(74,8855491097759551512599),(76,960738189015586725194300145681),(77,11677343759),(78,39881586497192807100286871427202080799),(79,14564114486),(80,517963990832963606),(81,14362820694),(82,132505984000157),(83,34759015656393339046174742),(84,131952066846832),(85,1823976541990764550),(86,5050914268422475807027588722057242),(90,309519769833269774274917711901),(91,5821316502922524411052459508842518),(92,129207382007942),(94,9335174030107346280562),(95,503638508511097502809284319162434658304034),(97,4868318102953192130084776423186457),(99,3200327095783662961285103501086088833869725713),(103,1058466322378612893),(106,139104396075227),(110,1841990940500246534),(112,1053937979980242959),(113,1121520566324584562),(114,9297807599668830658575),(116,8670960626972396986483),(117,396364599655653402),(118,614090802930751674358807388186),(119,299616551602849651702133833759),(120,3357676757270472679446),(121,8855405529915917942896),(123,1135012671697158205),(124,1585405621930426384),(125,1080985420160958606),(126,4243147486159757041686),(127,563016481593032760),(128,34760011924705551143452694),(133,139104395567159),(137,1135026963536289885),(139,14942272559708702466054),(140,1139539913509339336),(141,126035128862779262621941786),(143,707150362641645626),(145,14228750536),(146,39881586336239143449114232689430618138),(148,8782565638935674197615565276020778),(151,102264111546391),(153,128655344197690),(154,36225803781362845562769507873139916825),(155,11437499272096353927190),(156,972873737383903255),(157,8338914727845095194738),(158,1139543212648005808),(159,117570065252510226595323919),(166,1121528814138409074),(167,9187564045975093166253),(168,119311441690777),(169,4868318102953819332919920020611103),(170,136905573720233),(174,1139547610560569563),(175,1058464120603566194),(176,1139547609621004402),(179,309521584070549423609319186463),(180,11843796068308227907606),(183,2547800),(185,9335137998562219237521),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,9335151500564605853842),(191,14905419600110310195234),(192,139103053766856),(193,95117554827398),(194,9298275986130812846194),(197,1121528812863365295),(199,9298276035064046960754),(200,581900428362091132477839433750),(201,23757406307),(205,13904122840753210646413318),(209,124258102993071),(211,132504037343388),(212,14429569047),(214,7489787966576105086998),(216,986406528108871734),(217,8670915572832033456242),(218,579413972654719174769878884378),(220,120410952876179),(222,125732122414916735919767560),(223,9187564045975093166254),(227,1058456975187476648),(228,594263812959955475536252698650),(229,19647258443764788592066575),(230,136355549880457),(234,710648311794643223101957333018),(236,69955653766410860900824953935222079542),(239,8153870753227769856022),(240,16174973132),(241,1062978719373975691),(242,1058470170803527819),(243,837765199746654346),(244,1053944578930204810),(246,777474102996887604790609461278),(247,1531950),(248,36573216069575573567225887),(249,9335133469124001595504),(250,9335174000970690699378),(251,71946777736454542019397130780798230570),(254,139104396075223),(255,1058454775425720434),(256,1058470170803470504),(257,8080493645739030790198),(259,1117021914902749336),(261,71636972226331059042861204),(262,96722773211589328304087096),(264,6369444173129812637842476311650351),(271,562982392370028573),(272,1805998431794724936),(274,74962256072979098611605535),(276,129207314751630),(280,117269494144196338226946082),(282,8633729306720517627951),(283,41210936184968231988869548282672447553),(289,27381284963),(291,26296534919090934823247901),(293,11806997166751857778748),(294,562999985562935352),(295,1121528814138425517),(296,136904902713450),(297,136902688039065),(299,9298212917591000186929),(304,1058466321438982258),(305,972895731106128019),(306,8707845090874372104222),(307,68312352552513623454531698),(308,102816485367922),(309,99517816004722),(310,23623311447),(311,100617327632498),(312,1824012830304206920),(313,837769598330101906),(314,37783174906860529969782809),(315,465521978768795551508016021619),(316,132505849716850),(317,63145347823026137274167280543772074015),(320,36574249060222102396944409),(322,562998336295493680),(323,2398346976348290105366),(324,1747451636638908488),(325,36574249087246450819522586),(327,4868318102952823195198354429829142),(328,1139543210299138205),(329,74960485185573317101117504),(330,2398324453952106733582),(331,4888642612191689299958671172362294),(332,1558295504352665629),(335,1950089428668399638),(339,1121514519010951282),(340,1139547609419415733),(341,8043645209524696244251),(342,9335174027361318961352),(343,66528238960728),(344,9187577556224219463794),(345,1058465773629071495),(352,33800682143498843958459825322772186325648245358626),(355,1751918947952836614),(359,2028399433919380983149711151349784),(360,86745039725303814443991066),(361,139104932995265),(362,1139539913509404845),(364,14228750535),(366,1121528811319795827),(367,4259605632714138307346542117707798),(369,75264192533143952200892568),(370,75262495293066586417733690),(372,1017925679327887474),(378,4422040718790664980553946578018329),(379,9150449853955188408377),(380,1139547610694467698),(381,129207784300683),(383,1139547611298889960),(384,16711868569),(398,8855419042361449373723),(399,126035128903319903525101618),(400,136904768463029),(401,1058464122147291250),(402,2332739577330310879197648960995359),(403,136902486597678),(404,539806541522675632447970295863),(405,1769933346462318598),(408,539798078894022058797917528086),(409,4611951758295274070038),(415,8671014649824275660914),(419,14942272545964605792262),(421,846825948315337126360306606102),(422,85218056986638),(423,284753715345052498620337020950),(424,16175087817),(428,2398324455051618361358),(431,34760528438045414601187362),(432,1810647),(433,15906537672),(434,1085487920276807834),(435,136903762043084),(436,15089702383366206349318),(437,41875712296033391199970725645223608350),(439,1646737),(440,1139547609352282265),(441,76473745650166570851860680),(442,1139531116678127770),(443,1581169),(445,179225227747334),(446,124258102993003),(450,1139543212647850033),(456,8338910223695174844530),(457,4612095894376352800824),(458,284755831075917288663650066470),(460,1049459124130234482),(462,1837537374155546696),(463,9335174018015335997554),(464,846816881224440323224990384150),(465,544997683157803064),(467,8117553798961654112403),(468,12281446446),(473,1761369),(476,1810649),(479,121510196510920),(480,1085496717511073962),(481,15975443353523980722193),(484,284752808613717738307371589657),(486,792727004046802990),(487,9731956782),(488,9187564045422384496754),(490,9335174025161289031864),(498,409875948562014230),(499,37782289566727782803955729),(500,71335294236808805858263178),(502,124257230577833),(505,562999985160052758),(506,12470512453668838203410),(508,118211795902578),(509,544997683224911928),(510,120410819158130),(512,117112149532786),(513,120410953375858),(515,8855225365589321105520),(516,120410684416114),(518,15054128499942016917591),(519,121510733349021),(520,136903761952921),(521,9298145413631751454874),(522,247605841542286926641138581510),(523,15237402448291596328967),(525,4422025862302632822459620170866710),(528,2620634322611925143561297104948280174670192662),(529,139103053611165),(530,37783175091525709093068834),(531,132505715531929),(535,2398328957551734112270),(537,132506923581645),(539,623987673119707413600631472150),(542,14351832620417824284678),(543,3772978844210323613065008059432982),(544,14429634702),(545,120410080870554),(547,117578587760863920896786449),(548,15772262570),(555,131957100380224),(556,120410080493710),(557,819739254552182812),(558,4560672553392917500983468777805583707694972959),(559,37783175023969513712640022),(561,5111781304274059708644653447725078),(566,1441218405574606903),(567,76473745654662473360932978),(569,14362001467),(571,37783174906860530037088278),(573,98968060395688),(575,1135039063265132763),(576,981886983817388059),(577,9335038901779036323954),(596,284753715123569972545816076314),(599,1139531116342493384),(604,1585335796432035869),(605,193522435842136),(609,544999332760977464),(611,15705333875),(612,15772442738),(613,15906717873),(614,1666451723256750181),(616,277331515939561726010775109666),(617,8154447287109207785622),(618,1139531116342476954),(619,2213875024314985824278),(621,139104933028081),(628,131954281734208),(632,9335169526510470668403),(633,12618090910408098897945),(639,1062978719844040904),(640,1121528812729204888),(641,132506319397033),(642,1117024664621220008),(644,9150404801458388541468),(645,98967590625448),(651,136905372393625),(652,136349643120727),(653,1540278906014588953),(656,127558516859049),(658,1000285777286429109445917474850),(661,119311441756302),(662,579393721486876025016562384936),(663,16711958729),(665,12281847872),(667,66499000662538279307149450),(671,1058458625931321514),(674,1139527816330846322),(675,1139539910623404146),(676,9298244509318241452204),(677,1135039063399170220),(681,4612231017210393067580),(683,4612231017211802386520),(685,13758939278),(689,596758131260465426453343846515),(690,544997683157803063),(694,986399382491603098),(696,26106216547),(697,129207314743450),(700,19647110851797799667941390),(701,134155586650226),(702,134154512908402),(703,124258908258418),(706,123616834470152191827386402),(707,2883805),(713,1950094376806244369),(714,139104933027954),(715,136905641074802),(716,616562451916671906465533198450),(717,139104664330354),(718,139104664068210),(719,9150449851753615007760),(723,1139544860841803964),(724,129205905178738),(725,9150688572223633391731),(726,9298280541962477658227),(730,1121514518272417926),(733,9335174030111239012525),(734,8043744285425212391538),(735,1139528917520367730),(741,1736849),(744,1139531116610953331),(746,963870386419859479),(747,1135043460169924701),(748,98967590600871),(754,1139547609620979900),(756,11843201539279130345503),(758,2398342468350616248334),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(763,15089887040847405711394),(764,3449143),(765,2580572),(766,3547451),(767,37782916774058281973399612),(768,9298280537015010918515),(769,837768498281513018),(770,1139531116543623282),(777,1121525511173849134),(778,130306356625550),(779,1058470171944370350),(780,3383583),(783,3514655),(784,3547423),(785,1121523864255864985),(786,14647165183078376472610),(787,14794739135668052885538),(788,9335173996571838972018),(789,217710819360814),(790,1139547609419415666),(792,136903694557337),(794,215511796105262),(795,2398346971400487780369),(796,15237960912789815353375),(797,119299092201486),(798,2271877479334687806636249575604240),(799,131957100085276),(801,1974477),(803,1080969473349263407),(804,2892087),(806,131957100593242),(808,3547447),(809,8855256894083166822423),(810,1769687),(811,3416379),(814,1693419988129865753),(815,75264672153005564112339058),(819,132505983983792),(821,3547457),(822,3187043),(825,3219811),(828,3252579),(831,129207314366606),(832,544999332760969272),(833,1441218405574451217),(834,3318099),(835,7084369466306188484638),(836,3357577669831192469526),(838,4243165518152600313878),(839,3514711),(842,37783396492985339442847800),(843,3394610782212584628246),(845,3209985700644520189966),(847,711649014735487006),(851,1288077325875011610),(852,132505983967346),(854,1080944184179867760),(855,1116972981198831736),(856,1053922586415644778),(859,1288077325875011598),(862,118761685377159),(864,129758144454826),(865,6862873374452841963543),(867,120410953146515),(868,1135044011470069875),(869,128653464035358),(870,11585118278274758623261),(871,83019033731098),(872,3416435),(873,3449203),(877,9298276035061899214962),(878,1425515),(879,129207180558450),(881,4612231017210124394525),(882,3209985700644520189978),(883,1441187618846343197),(886,37782326473739374294351901),(887,238048629981232),(889,414381198463688735),(890,13557424263),(891,9335169526511544508630),(892,2398346971400487747601),(897,1017931725500956840),(898,14429675667),(899,8043600154838469697559),(903,113647624244424871515144248),(904,9150422813657874776121),(908,1121528810447405224),(914,10552519497145680912406),(918,118210990227606),(919,623994323392653745830646382622),(924,1053962174001692810),(928,1116979579207753758),(932,131956563697817),(933,9150449851754554531870),(937,129207314882764),(941,9150666030035837517881),(953,544971292194054161),(956,16174997657),(957,136905372442797),(959,819735405792378934),(961,837749804301860922),(963,864771402066083904),(965,1139547609687761010),(966,95668115750942),(968,11806208971389616201743),(973,124259109585010),(974,8458391237142673787398800298926106),(977,1581163),(979,132506923524311),(980,131953946181686),(981,6973711533054328791094),(982,1139547609016713330),(984,11806479223652350386231),(985,4612095894376352800816),(986,129758144094347),(987,131954281111616),(988,15168102535),(989,562998336295469085),(990,8707921672960638025775),(991,63475320946320323218677814),(992,1116992773347090489),(999,16711868620),(1002,16712081623),(1013,136355549888632),(1017,1139531664151781490),(1020,864790096045736000),(1023,94905288935630121780789279),(1033,8080637785666051260531),(1034,8855148803294063091727),(1038,4612172457769041354800),(1040,284753715308100463677694885914),(1042,990912328974901402),(1045,121498115457046),(1049,96723400707168341942870071),(1057,26297162157928486757777430),(1059,73753367385587379451158592),(1062,842271545871089778),(1076,1288079525166702614),(1077,6420237140058287759494),(1080,3449209),(1082,1499249),(1083,563012082002788401),(1084,129208187142258),(1087,1499243),(1089,2892063),(1091,3088695),(1093,2351192),(1094,3383611),(1095,1589803657770450970),(1097,129206173646962),(1098,48380592209942),(1100,129207382008018),(1102,990912328974811250),(1105,990912325082046578),(1106,37783396492986988307603485),(1107,193522167414871),(1109,131957100298294),(1110,10551947485560669921311),(1111,8855301948774091194429),(1112,118761685459079),(1113,1288079525166702606),(1115,9298280537014675341427),(1116,282280554095039643588122443794),(1117,11437526296992653131814),(1118,11806479192865622130736),(1122,139104596893867),(1124,1425521),(1125,409875946682949654),(1128,1121523864993988761),(1129,1017933926604423282),(1130,2398346971950243561486),(1131,15570616455),(1133,12952387614),(1136,3514721),(1140,2351196),(1141,3375196),(1143,414366903805804573),(1144,3383643),(1147,2580767),(1149,139102919434394),(1150,3394610782210705539094),(1151,9335137963375833579550),(1152,3383607),(1155,2629943),(1156,1445686270402805782),(1157,128655745876015),(1158,2810167),(1159,2066283055127776673814),(1161,3449175),(1162,1139547609688113266),(1163,1139547610761887858),(1164,3383639),(1166,981902925864427635),(1168,96723216019005593306497079),(1170,1117010367546597430),(1171,8043645190834743615543),(1173,3416445),(1174,1121530462063755417),(1178,34759827313132582266462237),(1179,131957100052504),(1180,1116998272919207993),(1182,136905574195416),(1183,1121511768218574962),(1184,74959267578856266007511130),(1185,3416411),(1188,1139547610493419634),(1189,8043618185727237677083),(1190,1139543212647899305),(1191,132504440135849),(1193,131957100101662),(1196,9298280541962477576307),(1199,27506309415048039130251290),(1201,1058470171004756141),(1202,9335151511563212128460),(1204,1080983220869267598),(1205,16108044462),(1207,128655074705455),(1208,4584356940863936239962730404036722),(1209,138554573168812),(1210,16107872400),(1211,1441187618644942865),(1213,3383667),(1214,3039553),(1215,9187563984943204278332),(1216,129203019341938),(1217,4612208495362153349176),(1223,9298275992726473170974),(1224,14430126103),(1225,9150639008432972570679),(1226,13651153631026661179442),(1227,68311614263863674535338006),(1228,1116976274834137143),(1229,2398346977998698528794),(1233,309521584070553912365539541018),(1234,129207784136843),(1235,129207314727054),(1236,129207784038539),(1237,1085496717980688557),(1238,76473450479738993235148974),(1239,1666466560019808306),(1240,131953609588783),(1241,16980320444),(1242,1139544862318485724),(1246,1139543212647907497),(1248,139100838338653),(1249,139104060407989),(1250,11585073225236054728730),(1252,32039338462675541940060166),(1253,139104597278893),(1255,15570755719),(1256,1121528812863660146),(1257,129207314825370),(1258,124255954870343),(1259,1139547609218121885),(1260,3911155618682440335366),(1261,1139547609419391129),(1264,139103993176234),(1265,11437373169657520111647),(1266,14430060686),(1268,7932964726946336424000),(1269,1400667868462891030),(1273,8633940996796946661425),(1279,409875950105747485),(1280,9335169523761758765171),(1281,139104059367485),(1282,139104060383445),(1285,4612095881731566329887),(1286,414379548592275504),(1289,1139547610761887925),(1290,8043753311868605218931),(1291,136905573990569),(1294,3357703773920434716701),(1295,34759975017706603835285526),(1296,19260997720),(1297,579403090957112436622434426911),(1298,819754099772031030),(1300,3394610777814538117142),(1301,1646758),(1302,134156190892146),(1307,1139543212648046761),(1308,48384350666774),(1309,48380592209934),(1310,1288061931101593622),(1311,391851652568793113),(1312,14430126230),(1314,3394610785512126373919),(1315,414381199403401242),(1316,35063091961364546388115530),(1318,1139539913509396685),(1319,139103993348301),(1320,508957339790278673),(1323,9298140883638609731611),(1326,2066283061724846440470),(1327,3247018815222519611406),(1329,132506319249577),(1330,132506319511729),(1331,118211728703630),(1332,563013731203350588),(1333,563013732344225880),(1339,129207180632178),(1340,1589803657770450986),(1341,12618550336945597931607),(1342,15168036999),(1343,470969905621178990970151087914569603039238),(1346,544749839051600474697813344396),(1347,1589839395187032124),(1349,128655746277440),(1350,8080583716077814079510),(1351,96723215973965195295293487),(1355,136904365760681),(1356,1121520564311597170),(1357,1139543211574141042),(1358,1139544860908757149),(1361,75263639121825537983979703),(1366,1053959970750283865),(1368,1121530461929537689),(1369,3514715),(1372,11437373169657520209951),(1373,73752592536779443454320793),(1374,129758144315506),(1376,104576326557677776622018591),(1377,1135026963468754974),(1379,5050894460773731803735194545209366),(1380,15571108055),(1381,9298239962829606625341),(1384,2398324453952576495638),(1387,16108044471),(1389,34758794281953104282992662),(1390,98416425255046),(1394,1540278906819895321),(1395,8670987640871700512906),(1397,1666466567536140370),(1398,131953878057007),(1399,10551947470167238500377),(1402,8338874179505261527154),(1407,981903480452620403),(1408,1288114711418036255),(1411,74962293205216308182843485),(1414,3514456),(1415,2629720),(1416,1017922379652120710),(1419,14564270246),(1420,15168364710),(1421,9187577551825502134482),(1423,10588723865274370351130),(1425,1666456664415027250),(1426,1017931725500956806),(1427,1558357077675171922),(1431,4464526444836547952695),(1433,132506319511753),(1434,37783396492987540009656379),(1435,986399381619105906),(1436,1121516168412733555),(1437,5111783787105609190046617192325150),(1438,136904366022857),(1441,9335169526508390031475),(1443,127556637876393),(1446,1139534962686836850),(1448,623997044324415184327835869214),(1449,1058466873409265803),(1451,11437499272096421175334),(1453,1085496717980950733),(1454,215421213946507966182945185807),(1455,113652309244507547402698829),(1456,15571017894),(1457,129203220398110),(1458,563013731270459452),(1460,2398346977998631329818),(1461,1540347076943732806),(1462,3039324),(1463,1819479540909793286),(1464,1139547610493157490),(1465,15168250022),(1466,1139539913039519931),(1467,3394597262067853819933),(1471,50579615465494),(1472,65288783458239153595138196),(1473,15167774855),(1474,1139534963089514610),(1477,1860102650487038022),(1480,131955086901392),(1481,129206173671538),(1482,990463861641951598581708914770),(1485,1044959370579132584),(1486,1139544862318362829),(1487,2883801),(1488,136905372745894),(1489,136903627710614),(1491,238056683085872),(1493,1053941280395296874),(1494,136905372663992),(1498,626472622171607639805522198643),(1500,48384350765078),(1501,810742502202261534),(1502,74962293205176722878677106),(1505,1139539913106604205),(1506,1139543211641249949),(1508,1441220604597854264),(1509,131954280759343),(1510,47833453682713),(1511,1441220604597854256),(1512,1121528813534773422),(1513,1139547610493149365),(1514,1139539913106481325),(1515,15827824379233628250182),(1516,76171514199766513588027566),(1518,1139539913106366621),(1519,1139547611097399465),(1520,864778549897723932),(1521,129208186880114),(1524,960671696029296940649682370594),(1525,1139539913509134509),(1526,4612208486566060326968),(1527,8043744286519219970071),(1528,1117012560395837527),(1529,1139539913509036205),(1530,9187563984943204278331),(1531,138553096110173),(1532,1117012564556595289),(1533,837755298839748666),(1535,104581233684353502224728123),(1537,9335110967620351402099),(1539,4612231017210325958712),(1540,12619041168280206852168),(1542,972877585674600471),(1547,1085496716369961130),(1548,1085496717980590253),(1552,12618482721376321060879),(1555,136905372827824),(1556,26296534905579585715617823),(1559,921139219441970303187357958226),(1560,12765664862997775466522),(1561,1139544862318485692),(1565,238046347968526),(1566,136904365695145),(1568,131951998918686),(1574,13872496536164938293303),(1579,9298240006267967209642),(1580,1116991675178483832),(1587,124806650757288),(1589,9150404784419448447030),(1591,76171477058538600523563058),(1595,1544798451580813362),(1596,86869069873182),(1597,11437499272096421175318),(1599,1080962878159519856),(1601,9187564040474582122543),(1605,128655343173679),(1606,7896044219949998620695),(1607,708172432675303145588157923375),(1610,123617129618052973334986786),(1611,2398328957001978265617),(1612,111829881506892948957519927),(1613,9298244509318241558704),(1614,1135035763588415581),(1620,1855551770315939888),(1621,981890282352779328),(1623,132506319184041),(1624,837769598262911122),(1625,1499182),(1626,1288061931101593614),(1627,23623344219),(1635,981883686357368922),(1636,136905574195384),(1637,9150566947541339070491),(1638,2398346975798534291481),(1640,1135043456009175133),(1643,1135024764043100249),(1646,138554572242991),(1649,9298140900131283918875),(1650,16108044335),(1651,86446239720610822038478870),(1653,1022435325195247754),(1654,136355146301553),(1657,136355549823191),(1660,136355548954671),(1663,981886983817895994),(1664,1135039612953428137),(1665,128653061382168),(1668,65289853522526062416937096),(1669,1080981568514555993),(1670,963872585039945786),(1676,1117024663345430617),(1677,1117010367815032890),(1678,1117012562409136157),(1679,981871590654828571),(1680,9298240006262598221958),(1682,1139531116342124698),(1687,3357676757270472679438),(1689,1135012669683376192),(1690,7084401006901038776476),(1694,129207314268295),(1695,13909362977973501091862),(1697,8855153307995283177584),(1698,1080980472493310064),(1701,68311614263863674467983382),(1702,6752071330963258826783),(1703,75264524651112766155096154),(1705,1302574),(1714,11807033199947460124720),(1715,131957100331066),(1716,124259243778183),(1717,2398324453952576544793),(1718,869296993200455704),(1720,1139543212648104124),(1721,1072108970797933207916078424086),(1723,139104932995288),(1727,1139547609688113333),(1729,34759975013187610843996191),(1730,1418681715068755994),(1731,7084369463005371957271),(1732,1558366973212639306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2e489805b0695 0x23f21d0c9130742 0xfbc08a883d009e 0x2fc4229845101b2) (w 0x1f5a247c473124a 0x20cc4174297852e 0x20b43fa86650f62 0x11cc06c8a1f0742)) (q (w 0x17f40068bce88e7 0x2d5a006c66b0ca2 0x124627785b9110e 0x1ab209bc0d9026d) (w 0xc2c3c2449f8016 0x114c2c1842514d2 0x1dd406c845e8947 0x133e492845300ba))) (q (q (w 0x1dd43a583fb0ee1 0x36450f44d98ec6 0x1f4445687e689c3 0x2fec47e44e3904e) (w 0x14460b2874289db 0xf92276c48109d9 0x3643aa855f88a6 0x20b415f82468acf)) (q (w 0x1fb22bac7cb0e9a 0x2dfa2bbc7c30652 0x18e4350458b8936 0x2c3c3d842df85be) (w 0x21442a6884a8b1f 0x16be54388a68b23 0xd541a982410b3d 0x163e229858e8b9f)))) (q (q (q (w 0x9522f1c2c70131 0x30cc0b985ab0312 0x5ce29a8b43027a 0xcbc1aa838518b1) (w 0x9560b98303065a 0xe165e289c318cd 0x1f5c42b830b1389 0xc2c14545ab9002)) (q (w 0x36403180a28bcf 0xb3404845eb818a 0x17ce416873117f2 0x1b5a2fac3b30145) (w 0x15a411686078dde 0xe142c08303137a 0x33fc4da85e10c13 0x1f6c68d835f0926))) (q (q (w 0x131429a85070f02 0x2c7a305c0a307de 0x454459803f1406 0x10a41ee84b68c1b) (w 0x5cc61985e10e02 0x1bc4cd83030612 0x14d430682170436 0x2e02214c1150002)) (q (w 0x10ac1c289bd038a 0x211c65580c51402 0x114c1af8a1f0926 0x1e1440082f50e56) (w 0x1bdc1f7860b0852 0xd0c5da81fd0146 0x28ea0e2c5070a6a 0x195422682f5822a))))) (q (q (q (q (w 0x3861f180e0870b 0x68e1c181a3070a 0x212422980e105e9 0x68c05183430dba) (w 0x68e0e284c70266 0x108a0e2c1d5191d 0x5cc2f082231456 0xd2a020c5350082)) (q (w 0x20cc06c86651a36 0x28c3ed87ed0f86 0x124c5ee874283ab 0xa5c1af89ff144a) (w 0x1440b8825f124a 0x253431586790326 0xfbc2838555041e 0x2004229847282e3))) (q (q (w 0x7f40b884290f8a 0x7f405181d507de 0x54439441718346 0x265c06481d587b6) (w 0x1fb432a8383089a 0x346c5dc42238f86 0x28c1f780a301b2 0x68c3e182f70446)) (q (w 0x1cea14bc171098e 0x113444a81510192 0x176433389c28697 0x27c27c810b0aba) (w 0x19545328b191592 0x36405b4385898e 0x1f5c42488ad04be 0x149205bc3ef022a)))) (q (q (q (w 0x2ac04c8683060e 0x1aac035866b058e 0xbd41f1826d0e12 0x1f343be80d101ae) (w 0x26622984e1143e 0x1f14214c45309c1 0xe1405180b70132 0x2de0d18171052e)) (q (w 0xb2c0a883bb09a1 0x7e426183130e22 0x1134535849914d2 0x1fb43c085550caa) (w 0x346c21241718a0e 0x141c0b880a30f02 0x4cc0b8c7ed0b06 0x68e05b87db0fde))) (q (q (w 0x7e64008d4d10ad 0x3961f180e51475 0x4541a180011416 0x1c3214bc655089a) (w 0x200c1f3831387c6 0x195422682970752 0xd0c0728000852f 0x45422984a3070b)) (q (w 0xa5e28382970146 0xeee3fd8d4d1095 0x7e414b84b790fe 0x118a0d1c0b70346) (w 0x131c11180a301b2 0x1f0c17b87ef02e2 0x5c60d180b70fb6 0x22b4097c069025d)))))) (q (q (q (q (q (w 0x196c30f88b310d2 0x7e608a87d70b56 0x1caa14bc4270e79 0xa0414b85e7084e) (w 0x200a231c655013e 0x28c04c87c502ce 0x5c408a81f908c6 0x319a04cc0b70346)) (q (w 0x2d1a05bcbc50fe6 0x1fcc301416789f2 0xfac4c84171978a 0x33fc3a28a471196) (w 0xe0c0b381710902 0x5c632a844d0d52 0x319c00385411385 0xbdc4a7810b0446))) (q (q (w 0xe6c0b883490f86 0x51432a83830d52 0x26b46b841718132 0x88e26481a386a2) (w 0xd0c00085510fce 0x118e259808e86a3 0x1fb42318d1b00c9 0x1f0c17b83290f86)) (q (w 0x1f6c3f6817106a2 0x28120b8c099028a 0x23c4d980070412 0x5d458c400787b6) (w 0x88e1a182228413 0x51421185510389 0x6d20e2c001022a 0x7142ef83030dba)))) (q (q (q (w 0xf7c1f1808f0b36 0x5c41a18001022a 0x6d604c8223028a 0x1aa41cd894f000d) (w 0x2d32003c6550706 0x29f42de8bbd04d6 0x13244a68c1905f6 0xc242b341c5800e)) (q (w 0x28a432b851305de 0x45445680d90c36 0x1aac11c812884d7 0x288c3e843298a26) (w 0x126c2b343519092 0xca4522426b84d6 0x126c1848a1d114e 0x1f5c49287090e86))) (q (q (w 0xd44051826b0f9a 0x24945b5426b8146 0x196c06c857d0d1e 0xbbc3448009150a) (w 0x73c0f4805f00aa 0x253c1bc83d70456 0x16f418184cb033a 0xa445e285450bb6)) (q (w 0x23c2cd826b08c6 0xf8c0b8811507be 0xd240e280070146 0x15604c81b5028a) (w 0x22b430c86a104d9 0x28c02a87c51002 0x5c40da8349000e 0x71a02ac099028a))))) (q (q (q (q (w 0x241da82671726 0x13dc43c405f8992 0x9bc3cd812306fe 0x1b7c32a805f177a) (w 0x132453187b90866 0x5c604c813300bf 0x1caa0cecd1b0975 0x12dc0b841b58196)) (q (w 0x5c604c805500be 0x11343dd801703a9 0x1f0c17b87810fc6 0x7163ed87ed0fde) (w 0x23c1fc86cf1481 0x71408a8655089a 0x5c402a80990caa 0x31340db85f0838b))) (q (q (w 0x21c418a83571572 0x43c2c6866b0ca2 0x1a0435586a5165e 0x346c0ce849901d6) (w 0x1fb43c087e30146 0x1f6c3f787c305ee 0x6760b880550132 0x10040258caf0b79)) (q (w 0xbec53e8bbd011e 0x1f62025c4c91832 0x1a8a0dbc05d01d6 0x249424c84bb0236) (w 0xfca08dc7d1022a 0x6dc185811b01b2 0x114c44a411b822a 0x46c3e2880101b2)))) (q (q (q (w 0x28c0ce81150096 0x5c402a8099038a 0x12e0b881450692 0x7f4263837d104d) (w 0x164c35540558706 0x35c413687130606 0x20b43fa83df07c6 0xd0c03080010133)) (q (w 0x15602580550146 0x88c030c34300c1 0x17ca02ac04b00aa 0x1aaa08dc655084e) (w 0xf8c13687130786 0x46c0518001105a 0x20bc1a187e10616 0x46c02f80608237))) (q (q (w 0x15602587f500aa 0x7f42398bf10145 0x12c02a87cb0fc2 0x11340ca849080bf) (w 0x18632a8b191592 0x193c470826d1059 0x131c03080a31572 0x1fd441682bf00be)) (q (w 0x1f8402a87cb04be 0xecc5f7405f8096 0x20bc18584770122 0x1f2c15f87e100be) (w 0x12c3fa882d00aa 0xde45f88a3880bf 0x118c3f98cc7129e 0x1c0518bef0aea))))))) (q (q (q (q (q (q (w 0x1f840a2810b0692 0x12c02a87cb0fea 0x2e7c32a400780be 0x17c2c780a280bf) (w 0x20bc3d8866911c2 0x20b402a87cb000e 0x1e02587e10fea 0x12e22686551a35)) (q (w 0x15600388750fd1 0x33aa02fc0691475 0x24622089e5076a 0x278208dc875109d) (w 0x1954159815110d6 0x67668c82f482e3 0x1cdc0ce81710061 0x25ac0e4806f059a))) (q (q (w 0x51438b83430002 0x10742e54171822a 0x3cc32a83830896 0x1de0348077033a) (w 0x6f2048c09119e5 0xe3c1c689430596 0xc14618895f02fe 0x2ac1638289060e)) (q (w 0x125c068899b1392 0x8740388073092a 0xd7c50f82170436 0x28c68c819d07de) (w 0x25ac36e80770122 0x21440b883430002 0x353408a8799106a 0x114c32a80a280ef)))) (q (q (q (w 0x21d403b40f3889a 0x15602a80070236 0x15403bc8751051 0x8f43124055800e) (w 0x141c38b842f0c56 0xc1c182807d00d2 0xa2c0008153013a 0xc74112884f0eb6)) (q (w 0x1f4c3f48799106a 0xfea04ec055000e 0x54e02587ed05ee 0x1884459813f10d1) (w 0x97c2f780bf0dae 0x2974097842e827f 0xc1409f82bb0dca 0x4541208081060e))) (q (q (w 0x15c4247412f84be 0x28c1f784e100a2 0x1952028c7d704be 0x1c6c1ee80510696) (w 0x1f5c0fc85c9025e 0x153c2a6883d0f42 0x15404e8153022a 0x125c4788a7e827f)) (q (w 0x1a84036806b01a2 0x9b417a8a1f06be 0x27c32a80a3124a 0x45415f859f0efa) (w 0x17d41fd40d182a6 0x676384856502e3 0x314220826d0145 0x1a430c88e110d2))))) (q (q (q (q (w 0xd5c21786610cd2 0x454068819d0482 0x27fc22d40d182a6 0xc4051892507de) (w 0x2b6a0cec2bf0f82 0x1954220809f018a 0x6dc1d180a2836f 0x4fc068807d033a)) (q (w 0x15340008153022a 0x27602a809d0a9e 0x3462b282bf02e1 0x27441688290f96) (w 0x17a02ac055000e 0x1954018805f889a 0x1cac21480a3013b 0x1fd429987c50502))) (q (q (w 0x20043fe87db0556 0x1cda02ac00700aa 0x28b40e680c51a12 0x166c5f18895147e) (w 0x28c68c837914ee 0xf6430a819f07da 0x2e4c55e81c713ca 0x1ee435683b51352)) (q (w 0x2b5c01d84c90a8e 0x1fa418e8d4d10a2 0x1dc02a800710ea 0x2407a4077800e) (w 0xc22080310e72 0x54c3f4400380fa 0x346203ec077000e 0x17ac01483e500c6)))) (q (q (q (w 0x1c01d87d315ea 0x45402a84c900ee 0x37c03140f580fa 0xc1c2fb808a827f) (w 0x12fc2e784970982 0x14220a9c7a1107a 0x1f04184817182c6 0x54c2c58170833b)) (q (w 0xadc3e0813f0146 0x1a8433081150576 0xbec35788690c32 0x17ac2a7800114fa) (w 0x3d403e80770fae 0x48a0a9c0550992 0x2dcc3cd871b07ba 0xd5c0ca82590482))) (q (q (w 0x19840a9890f14ba 0x1f5c2f588690c32 0x45402a80770992 0x173a0a9c0f500fa) (w 0x1ac33582c717d2 0x1c242608a3b0d56 0x223a035c77d0f9a 0x5c611d826d1172)) (q (w 0x6740b88a1d08b5 0x24941f280d700d6 0x1dfc09f80970146 0x1f0416482cb0f9a) (w 0x1f408a8077057e 0xbec53e815301ea 0xfea035c0550992 0x21c4387413f924a)))))) (q (q (q (q (q (w 0x65430e825917c6 0x17ac48788ad0dca 0x28c08a84c9027e 0x5c403588c882e3) (w 0x1f407a815319e6 0x1dc02a80070992 0x1ac0038d6680d7 0x314042823680fb)) (q (w 0x113400183e512d2 0x40a286550706 0x3b405140f5844a 0x1dc02a800701ea) (w 0x1f603e811500d6 0xfec076c2bf1155 0x4fa07ac655089a 0x3d405180ed0aca))) (q (q (w 0x1dc003807d19da 0x214203406b80d6 0x33cc2b280a280fb 0x193441688290992) (w 0x1c03b806b0f96 0x1c274806b80aa 0x33cc2af80a280ef 0x1fd402a84c90bd6)) (q (w 0x1f1400388010fb6 0x1ff4545806b00ee 0x222003c00700d6 0x41433f8813000a) (w 0xec40a2871b0c6e 0xd0c1f18001002a 0x35442b830b0f4e 0x13bc15740558fda)))) (q (q (q (w 0x1ae1d88047139e 0x124c20780f70aa5 0xe12035c58300d6 0x3541d8856d020a) (w 0x5241a1809a80ef 0x41c2498b7711d2 0x1fbc03b87570a6e 0x354051845300d6)) (q (w 0xf7c00a81450f4e 0x15600380550762 0x15cc03bc0690699 0x1954048844d08ce) (w 0x15408d4091840e 0x3b603b8d3c8137 0xec4005849f1026 0x28c229854f002a))) (q (q (w 0xd0c000809b0122 0x16aa02ac00700aa 0x15b408280d51b0a 0x28c06c80230eaa) (w 0x1fb43eb87a704be 0x1c1d883df00aa 0x2a3430e8b008123 0x1e9c05180d900b6)) (q (w 0x26e1d8804b0f86 0x97c15f81050dc9 0xc2c07b87d90ada 0x154c59787d881eb) (w 0x3d607a811b88a6 0x124c02380ed0919 0x35405180f508a6 0xf7c02a809b0f4e))))) (q (q (q (q (w 0x24604880070762 0x103c114806900fd 0x28c06c80230eaa 0x1bd4023849306c2) (w 0x1f5c427825f1192 0x16a04dc3b10fda 0x1a411440ed81b2 0x12c43a18cb50302)) (q (w 0x1f0c3e985570fb2 0x1aac352862101da 0xd840518453114e 0x153c11240f58926) (w 0x11c37a8001027f 0x24404d83b101ea 0x274a02ac00700aa 0x29f40bb84091302))) (q (q (w 0x15426488930c2e 0x15600383b1002a 0x28c401845300d5 0x13a43d383df01aa) (w 0x24602a80071002 0x119c2b981050139 0x41444a409b8caa 0x114c06c8a8d01eb)) (q (w 0x1f14149809b0146 0x15440081450122 0x1e1a048c0070762 0x185c22c86f51302) (w 0x5404884c9005a 0xb600380550762 0x234c1fe89810365 0x103c02340558992)))) (q (q (q (w 0x54e45387ec8123 0x5458c86c702e9 0xafc03041718f72 0x21220bbc655013e) (w 0x1aac136419d90fe 0x52c06b843c833f 0x6de11882170292 0x2d0c3a784b100cd)) (q (w 0x6dc1aa83030612 0x13c40cf866b0c42 0x5426387b90d62 0x18840db8bce80cf) (w 0x19c425819f0cd6 0xd0c00086dd0e6a 0x5c405182cd0592 0xc140db4067898e))) (q (q (w 0x19ac310835306ae 0x19c1a18001033e 0x131c0b880a30266 0x21fc4184067833a) (w 0x19c43f8794833f 0x215a033cad7033e 0x37c26a893908ee 0x6e42028705018a)) (q (w 0x2ccc58c8d6902ea 0x23a0cfc7d7002a 0x6f60908d2507fe 0x131c0de8a7d0d5d) (w 0x2dbc09b41c5802a 0x44448084170156 0x97c1aa80810cc2 0x73635584be8393)))))))) (q (q (q (q (q (q (q (w 0x8e40eac3e30e35 0x1a8420681cc83f3 0x18f422386190c42 0x15540fc85f70bde) (w 0x215c06c87a1107a 0x7363eb82b70576 0x734040810d0391 0xc2c3eb87a10576)) (q (w 0x71442b847710ae 0x28c06c80230eaa 0x154436e825f033e 0x131c3f688490fae) (w 0x67e003802d00ce 0xe0c0a886c3132d 0xc0c4e041c58caa 0x1bac23681530b6e))) (q (q (w 0x3b46b986650d4a 0x7a40e280a301b2 0x5426384f1004a 0x3fc3f740258096) (w 0xbdc36e802501ff 0x19c3f3804b0f86 0x960cf8007005a 0x1d0c0de8a7d0efd)) (q (w 0x54e00a84c70612 0x2ac51e80191969 0x74c0eb861902fe 0x41c1aa899b0cc2) (w 0x1242f180748033 0x28f465a82ef01ae 0x1aac33586210bfa 0x6f43a1810704da)))) (q (q (q (w 0x1f3400a877f012e 0x54c53e82bf0efa 0xafc3e885510dba 0x19c01281770146) (w 0x1c01684c7033e 0x114c06c80fc8093 0x238413640758fa2 0x54c1a980ab8cd2)) (q (w 0x3f626381770146 0x3b607686a504d9 0x5dc051845301fa 0x12403a86dd098e) (w 0x19c01281770146 0xb4263819f000e 0x1a941c681d88093 0x15541368a39055e))) (q (q (w 0x340207ec4530b06 0x58c1ef803d0492 0x2ec07e80c50206 0x46c04f80150efe) (w 0x1f6437187430616 0x1f4436e8a7d08a6 0x28c15a87c1057e 0x1c033802502ee)) (q (w 0x12401684c7033e 0x1a5407687d8807b 0x28c024803d08a6 0x131c0cf802502ee) (w 0x96003802d00ce 0xafc03a854d093d 0x25ac0518a7d0fd6 0x944558cf31ace))))) (q (q (q (q (w 0x5401684c700ce 0x15441d44025800e 0x27a449c403d8ff6 0x200400a80610372) (w 0x41c44a40498f8a 0x19e06c845300c3 0x58c386888b088d 0x364229830f0bde)) (q (w 0x19c3a382b90586 0x9b203ac7850fee 0x160c12f831f0d46 0x200403a89388177) (w 0x160c05d80ef0f8a 0x19c3a381bd1006 0x1e1c02480a308a6 0x1f1412f86dd14fa))) (q (q (w 0x1c00a84c7007a 0xb43fd88010fb6 0x943fd87b7004a 0x33ac5204025805a) (w 0x12600a840302e2 0x182033c02d0339 0x2da030c655089a 0x1d62588349129e)) (q (w 0x119c355866b1241 0x1134249840f097a 0x2dc07a8058816f 0x1d5403a88570616) (w 0x113452080c500c2 0x4ec32a83830806 0x1f5c00387ed028a 0x22c1fa8a5e80c3)))) (q (q (q (w 0x5fc2fb806d0d0a 0x1294250863d082a 0xaec0e981d70032 0x154412e825b11d2) (w 0x8c51e824709ae 0x6606c81070612 0x31643578387129d 0x12c43f983491146)) (q (w 0x135a03ac0151536 0x8ac24581cf020a 0x13ac047856107fa 0x1abc04281a5070e) (w 0x1b741ef840f1146 0x1d5403a88570616 0x18405180d90032 0x20f423a81450aaa))) (q (q (w 0xb442487ed0f42 0x1fac00380150fae 0x186012802d00ce 0x1aac31080e10295) (w 0x1d61ef818080cf 0x102427b89cf0d61 0x5447d848b0906 0x2eac1bf8166816f)) (q (w 0x150c2ce859b0246 0x2ee2f085df0a82 0x41405d830316d1 0x436e8075016e) (w 0x18840db40758686 0x2d9450686ab0b1a 0x2de1858453114e 0xa12033c06704d9)))))) (q (q (q (q (q (w 0x1cd401a87150466 0x228c35880670196 0x2dc24984a70e9e 0x1b7441887951096) (w 0x4cc03a83430002 0x28c00a802d08a6 0x18401280070092 0xd40168ad6806b)) (q (w 0x166c057817c806b 0xf6c04784830c0a 0x12600383df0302 0x2834355850d03ed) (w 0x19e18588a70b5e 0x1604216828d04e5 0x13bc1fe82af0f7e 0xf7c2ad84eb0246))) (q (q (w 0x1dfc0428387034a 0x124c25387431146 0x27c05186dd00ce 0x1f343e889250fb2) (w 0x19e00a81b10f86 0x31432a844d01e9 0x1d41dc805880eb 0x21632a84031482)) (q (w 0x36422982df114d 0x122c08280ea815f 0x2ee13c848a816f 0x124c22980eb020a) (w 0xafc04280a3015e 0xd4016804900ce 0x126003802500c2 0x65425e86490541)))) (q (q (q (w 0xe6402c8b610926 0xafc52080c500ea 0x19540d88403089a 0x12401688aa80b3) (w 0x1942c84067806a 0x2bc2498d670b1e 0x28c2298067057e 0x18401a802d00b2)) (q (w 0xd60248007004a 0xf601a802d0079 0x12600380250109 0x188451e80a50e8d) (w 0x2dc24988a70d56 0x28c22980d904f2 0x942a687fd0092 0xb43fd88010fb6))) (q (q (w 0x1c01a803d0f8a 0x359c083863e800f 0x11f2012c0f7050e 0xd63f0848119fe) (w 0x17ba01ec0c10285 0x12608a843d1046 0x1ffa02cc43d0bdd 0x2234478892b04f6)) (q (w 0x18618586610cc6 0x260a033c3e30e39 0x18ec35e40758a52 0xebc25740a580d2) (w 0x11435184be815f 0x1c243a183090936 0x2de0828168808b 0xa1a060c39d097d))))) (q (q (q (q (w 0x1a433f40b7816e 0x51c0828a8c81db 0x3d62d0812281df 0xc0c45784230bc1) (w 0xaec11f835681fb 0x46e1cf81608207 0xbb2099c9590245 0x186c2c2865704fe)) (q (w 0x22540a382870116 0x160403a8c268117 0x24f40c5830b056a 0x1d604f87d9175a) (w 0x3140ca83eb158d 0xe045d184eb088a 0x50469a413b89f6 0xfdc216853d0b8a))) (q (q (w 0xab42d085e506ea 0x2cf40a0c1810246 0x2bc1b34143949a 0x16041f58b1b08ca) (w 0x1314263856b0ade 0x29341b38142815f 0x51e2a687948287 0x54e0d7816d0335)) (q (w 0x1762024c30f0091 0x54c15141618342 0x54e12f8c7b021a 0x3ba0b1c17b0411) (w 0x22cc39440ef9106 0x110423480690e0e 0x36406480a30caa 0x11845334167818a)))) (q (q (q (w 0x165c55841698caa 0x5de28885d482e3 0x66e19b87a30fa1 0x19f41c583eb1811) (w 0xda43a1856d13a6 0x52465a80d7020a 0x1a8431089190296 0x66c1d8826d0d56)) (q (w 0x24943eb877d0146 0x1b8c3ec40d7866e 0x4c40588743095e 0x19fc11483870406) (w 0x1a40cd83b1134e 0xcdc3eb892501ae 0x15a058c015028a 0xfac4e940d78f46))) (q (q (w 0x1314178856f020a 0x4c600086170432 0x4c437a8587008d 0x1a8409b80d70762) (w 0x186432b86d10bf2 0x28c35b861b0c3a 0x11a098c0b104be 0x19fc1c381051056)) (q (w 0x1a406b83b1134e 0x28c05880d90262 0x132419c86168163 0x1f9a058c0b101ae) (w 0x114c07741318f46 0x4c4077c3b104da 0x28c19b87c301b2 0x1c0a058c0b10fda))))))) (q (q (q (q (q (q (w 0x2c6456481c30672 0x4c619b80b1098e 0xe6c4d380770885 0x11341c181310762) (w 0x2c404280b10caa 0x2c644586b680ef 0x5bc0a9413188a6 0x27ac15141498222)) (q (w 0xcfa00ec01b003a 0x5da0a9c4f70a06 0xfbc50f817793fe 0x51419b89250f96) (w 0x20a4214884e8337 0x222c0a486a6833b 0x97c06c80b1003a 0x2fc42298050803b))) (q (q (w 0x6742a6854f003a 0x7619b80a30336 0x213c140809d0e6d 0x39c0b14051863a) (w 0x160c416409d81be 0x142058c56b105e 0x7432a809f06ee 0x1fa200ec077066e)) (q (w 0x1f4a00ec01d06ee 0x3aa028c33706ee 0x42a7831d1a32 0x2b742bf40df8146) (w 0x2fdc51040298052 0xde46a540e78e4a 0x332c08a8731179a 0xce406f414981b2)))) (q (q (q (w 0x1f2028c07700a2 0x4542a689690076 0xe432680570006 0x19541c18cf30992) (w 0x1dc0a2833700a2 0x10846b64003803a 0x13242f58cf30aee 0x1f843e18d670096)) (q (w 0xcdc00e80030fda 0x5da001c077028a 0x24943e5843f07de 0x28c0a283370f86) (w 0x1461f18712803b 0x1384416813100de 0x28dc5838c6681bf 0x133c34b810b176a))) (q (q (w 0x37c5f8845307de 0xce400086dd00ae 0x7406c8145066e 0x37e05180770006) (w 0x37c3f0804b0141 0x1dc051801d01b2 0x290420e808e803b 0x34fc32e40a18caa)) (q (w 0x20bc06fc583058a 0xa5a098c82d0e62 0x29742eb8499058a 0xe9409881151452) (w 0x39c0298563013a 0x11340a280a1018a 0x27c12f80d703fa 0xc03b83370caa))))) (q (q (q (q (w 0x5a029c339003a 0x1d140b28729058a 0x1f8405080c51196 0x14c3f187810fda) (w 0x7432a844d013e 0x760018077066e 0x1f641f383e30e11 0x1b7402b84c90346)) (q (w 0x249400e80030002 0xce419b80770f96 0x5940a480ea80a7 0x68c06c807701ce) (w 0x1b7402b84c90006 0x594637409d803a 0x96404e84530a32 0x10cc1ef81230f36))) (q (q (w 0x1b7402b84c90346 0xce400e8003028a 0x4d2001c0a300a6 0x3640b287290836) (w 0x1f843e1804b0aee 0xcdc05180030fda 0x15a001c077028a 0x14e19b86dd0646)) (q (w 0xe00e80030672 0xf2c08280a501d1 0x25d45158d450886 0x5ec69e80790056) (w 0x153c1d886170016 0x7600a800112d6 0x1e7442840578672 0xfbc22f861b0d2e)))) (q (q (q (w 0x5a203bc0d9115a 0x28c32a8b3900be 0xc7441487e900ee 0xce4000854f0fa6) (w 0x15e001833700ae 0x45435587071875 0x226202fca3b0982 0x190c36487530b5a)) (q (w 0x131c19c8bd880ef 0x1f6204ec2d3066e 0xbaa050c7cb08be 0x20bc2c482f10092) (w 0x5b410c8199032e 0x97c09b8c990ad6 0x195c36885f90142 0x1754673861b0c3a))) (q (q (w 0xcdc05186430c46 0x1261f182d3028a 0x188c68685d5086d 0x1f5405186430092) (w 0x1dc0008b9b098a 0x51419b809d0672 0x15c16e84f505a6 0x185c4b540498006)) (q (w 0x2b201cc3390072 0x14c3e98057863a 0xe419b80010a9e 0xe619c80030092) (w 0xcdc36e83d104a1 0xc01c80490672 0xe624e86ec8007 0x48a024c4c902a5)))))) (q (q (q (q (q (w 0x14e264805516b6 0x1fa04ec0dd0181 0xec4034848d0926 0x276464c407f8cfe) (w 0x32dc3f740a181b6 0xf2c44e40a58fc2 0x153c46d40ad8756 0x1092060c0030ee2)) (q (w 0xedc40940dd88a6 0x2c2073c0090256 0x98a058c25f1932 0x2c8c4d240e9880a) (w 0xedc243848d07d6 0x302074c0e90d3e 0x2ce40b440c18676 0x4ae53e86ac81d7))) (q (q (w 0x4f2074c8b101d1 0x4c6060835d06b6 0x4141d88b5b0825 0x97c45289a30ed2) (w 0x4d63bb873f0622 0x130c2ea87a71585 0x263c3a082c501be 0x1c845b187770eea)) (q (w 0x28c22a835e81bf 0x1dc3ea87691586 0xcdc0b2872101be 0x1d843ac85070182) (w 0x37e0018b630262 0x1dd41b584c50269 0x129c5b1825f0182 0x1d8406f873f0622)))) (q (q (q (w 0x4d600181310eee 0x1f543b480b50145 0x1cfc253813500ee 0x1ddc5b1825f01be) (w 0x30400187610262 0x1cf4279882e816b 0x35c19d80b48183 0x35e0ed8000816b)) (q (w 0x22206fc1a50001 0x83c4354089841e 0x4d610781e68263 0x209ec20f0691) (w 0x21c0004145844e 0x5261228000810f 0x2e6a0a9c9630001 0x83c5e84163841e))) (q (q (w 0x5de1078b1082cb 0x185a0cbc20f1649 0x83c0d1419b841e 0x67e1078bd8833b) (w 0x20d0cd730001 0x2fcc00041a3987a 0x6be17d8000834b 0x6fa0d8c5210001)) (q (w 0x83c38141b7841e 0x6f63da80008373 0x2b9a0dfc20f12e1 0x83c12541c5841e) (w 0x62e0c58000839b 0x1e320e9ca7d0001 0x83c19141d7841e 0x536107814c83b3))))) (q (q (q (q (w 0xcfa0edc1e30001 0x83c1f441e3841e 0x4e609c800083cf 0x9520f4c94d0001) (w 0x83c13041f7841e 0x1f603e800083f3 0x5ca00ec20f0039 0x83c0704173841e)) (q (w 0x126107804881c3 0x2095c12b0001 0x1d400042038dea 0x13ec07a85c48003) (w 0x131464c84c880eb 0xc19d875e840f 0x7a001c0b5066e 0x2d622684550caa))) (q (q (w 0x2fb208bc11702fd 0x8263bb830b1586 0x1a8425783791715 0xec41368229134e) (w 0x1b9a107c08308a6 0x86e15f87570156 0x1adc08280ed0555 0x1d42076c0030d4e)) (q (w 0x3b43b1422382b2 0x5b402c40ed8006 0x1adc09b86a70036 0x1661d880908037) (w 0x153c048ca0b1051 0x1cdc15e839282db 0x41403f42279a16 0xe941ec422b8d4e)))) (q (q (q (w 0x10ec23c806906f2 0x188448c88f10296 0x1fd2119c6ab0d42 0x23dc3ff423788be) (w 0x14a42ff4239915a 0x8f6293851f074a 0x8fe3b180d9046d 0x17142e385a51a9d)) (q (w 0x104409987310822 0x11dc15a82390e62 0x4ce12f80d904ea 0x1ca468680cd086d) (w 0xa7a122c29b003e 0x1cf434882bd019a 0x295c25440c18182 0x3040ac80f70eae))) (q (q (w 0xc401882f07de 0x1154346424784be 0x5643958d870493 0x17ec175424b8e8e) (w 0x92c185823d039e 0x9461f780390932 0x30ca123c2470fdd 0x33423b42558606)) (q (w 0x17a41a9425b857a 0x98606c833284bb 0xd8400f8d5301d9 0xa6c1d88203008e) (w 0x98e6a9876281db 0x354c3ba845309b1 0x354c26c4267803e 0x99a135c655089a))))))))) (q (q (q (q (q (q (q (q (w 0x9ac001829b005a 0x99e001802d0536 0x7a104c98f0411 0x1ddc0fe88330156) (w 0x1dd434380f30d2a 0xb43b187610536 0xcb45dd426b8006 0x1dd408581e90082)) (q (w 0x124c07440418ec6 0x2fb4226874112f6 0x1ec418586950cc2 0x1043bb898f0412) (w 0x1d8c14d87750d0e 0x2ac419404184be 0x2ae22986950eee 0xf0426988250245))) (q (q (w 0xbac0ca81cf0e5a 0x347c480888d1176 0xa2c33080c5020a 0x1cfc18486e7014e) (w 0x1a1c055801f0082 0x97c3b1829b0eea 0x99c001802d0ec2 0x2ae57680419aa6)) (q (w 0x3a60018bcb0081 0x82633480f31619 0x99e001864706ae 0x1d4405380c500f5) (w 0xb4620826702b6 0x2ac2a782bf0006 0x275203dc04101d2 0x10d41038c4d032a)))) (q (q (q (w 0x24644bd88711176 0x29e33086651202 0x19b40c982150729 0x11b41ab83050462) (w 0x97c28383ef014e 0x83c35640a7857e 0x2144053882901ce 0x1ec00f8d190d2a)) (q (w 0x153c3cc88350152 0x104620829b057e 0x3a40558003005a 0x204a03dc04119f2) (w 0x84445e40ab8762 0xc2c33586510bfa 0x19444bd82c0818b 0xc3418786ab0d42))) (q (q (w 0x1fd42c18a690976 0x141c0fe87a71006 0x3a612f87f70f0a 0x1fd464c8b0d0da9) (w 0x1f6c0ce84c501aa 0xd920adc0f30006 0x1d1c107c3b1023a 0x200c25186e30fea)) (q (w 0x3cc074801f02b6 0x1ec02085070536 0xb43b188010fb6 0x182c3f040e98006) (w 0xc0ce81fd01aa 0x1fb417b804b01fe 0x954175404b8006 0x22ec2b582190b02))))) (q (q (q (q (w 0x1984480888d12f6 0x2ffa07fc25f1066 0x1b543358ab303ee 0x20b41f78c990dae) (w 0x3fc0fe80d5003e 0x12c074819d098a 0xa6c001804100f6 0xa5c3b9806681ff)) (q (w 0xafc32a844d0d2a 0x29c107882e80cf 0x1e94420805d0436 0x2652053c29b003e) (w 0x11dc06284310dae 0x19c00f80a70d2a 0x9ac12f829b057e 0x84c53c40678082))) (q (q (w 0x113441687b30976 0x29e18586550f4e 0x15ca0adc0831a79 0x541ef815b1282) (w 0x134050420f88ea 0x198406986d7111a 0x97c5e48477018a 0x14c440e404d8616)) (q (w 0x19b413885f70462 0x2c2050c6b30d6a 0xadc050819316da 0x113c228804d0576) (w 0x83c41685d706be 0x20f442b80a7003e 0x3fc13580670f42 0x141c14d804b04be)))) (q (q (q (w 0x10602080e900f6 0x12e06d81990545 0xc0168d5316c5 0x57c0df40678082) (w 0xbe264802f00c6 0xdb40c4850503c5 0x6cc1c8840b04e6 0x13242a780a90336)) (q (w 0xc0168b63005e 0x19c264819d00f7 0x354a033c29b0082 0x1045b1829b00f6) (w 0x1b6a03dc003005a 0x10240b1818904e6 0x154029818f09ee 0xb45b18d530992))) (q (q (w 0x2cc65840538006 0x13bc516857b02c6 0x132434085b90b02 0x1b345f0405588a6) (w 0x24e4047879b04b2 0x1a942fe887100aa 0x114c24c84bb0d56 0x13243ed88030fea)) (q (w 0x2d8c6a9802f003e 0x1560298003005a 0x28b40c4840104e5 0x16dc277858102c6) (w 0x7c22982bf189a 0xc0168b63005e 0x104264879b0536 0xd5c10a829c8143)))))) (q (q (q (q (q (w 0x284375866b0ca2 0x354c264879b04b2 0xc020802d16c6 0x1ec02a808f057e) (w 0x156033829b0082 0xbac17681d1022d 0x23ac480888d0096 0x934025c2bb056e)) (q (w 0xc2c047879b04b2 0x20043d0883d10ae 0x15441685d70fda 0x7c264807b00a6) (w 0x2d8c0338d53005e 0xa6c0208003005a 0x6542778be2805b 0x14e48682a08083))) (q (q (w 0x24d43a384b11539 0x1f6c14d8143003e 0x15601685a30006 0x7c06483710e55) (w 0x15415586e514ba 0x1f6c12f802d0536 0x4c39540558006 0x1f3c2088753003e)) (q (w 0xad4154844d149e 0x68c0d287f900aa 0x156016829b0006 0x19e36b862101d9) (w 0x1b943a381051a49 0x2bc1f5801f126a 0xb414d80670ade 0x131400187db04be)))) (q (q (q (w 0x324180872a80f7 0xaac3728a5d003e 0x97c016829b00f6 0x171203dc0030fb6) (w 0x2bc2c08c030ea6 0x97c01680670ad6 0x19e26280030fb6 0x23442d084dd1429)) (q (w 0x1302050c469125a 0x2bbc30c86a1016a 0x1fd414d80a10e56 0x284192801e8143) (w 0x1ec15a80670fea 0x1d8c12f8055098a 0xb409e85070fb6 0x71a02ac29b0006))) (q (q (w 0x10444ed40678762 0x35fc0ae82e280f7 0x19c03d87530143 0x293409e81a50346) (w 0x29e14d8003005a 0xb4057ca4f0f9d 0x180c6c18cc68163 0x316527807a8167)) (q (w 0x4c39440d3805a 0x4e00f80031a1a 0x1e3c06dc103017d 0x45436886611046) (w 0x1b943258901060e 0x4c12f8c7b04ba 0xa3c059827d01a6 0xa6c058801f01b2))))) (q (q (q (q (w 0x68c2e485b10a0e 0xd3a059c1a5005a 0x7c39085d508aa 0x1da452780af00f6) (w 0x29c05987611776 0x4f40d281a300aa 0x29e14d8003005a 0xb403387530551)) (q (w 0x4f40d281a3149a 0x2ce14d8003005a 0x331c0e383ef0359 0x138400940e98c06) (w 0xaa4069844d124e 0x2c400f80d901d2 0xb40d1829b0006 0x1c82058c2b5034a))) (q (q (w 0x2cc0588bbb018a 0x69405382b5057a 0xc016813d0346 0x502053c0550536) (w 0xb400183670276 0x319c1c483268163 0x14dc1d38bc302f6 0x12b41d781db1386)) (q (w 0xb409e80b10a76 0x2ce262829b0006 0x19c29e80d70d81 0xab2062c02d00f6) (w 0xb8c03384fb0a7a 0x300c06287530142 0xb409e80a70166 0xb62033c29b0006)))) (q (q (q (w 0xc9c3a98a170b42 0x29c0598c0300ce 0xa6c001802d027a 0x35fc1df8b1a80cf) (w 0x2862d1836715fe 0x28429d83611385 0x2c6a059c02d0143 0x48c2d089cb083e)) (q (w 0x35c4f0836715fe 0xc9a069c02d018b 0x3b601680e98706 0x2cc07680d318cd) (w 0x275c28a86148167 0xc0c24080690bba 0xb412e86e50d36 0x13b425a8a9c81a7))) (q (q (w 0x1f8400983ef00f6 0x2a72076c5a3003e 0x13ec270874d0846 0xad415485c3089a) (w 0x3b412f802301a6 0x2cc00f80d90b46 0x4f402a80a700ce 0x3b614d8003005a)) (q (w 0xd41f78d8917b9 0x26bc06940358fc2 0x1a7436b803504be 0x7c06c84c50342) (w 0x35c29e8523074a 0x15403380a70166 0x34e14d8003027a 0x30bc01084190ad1))))))) (q (q (q (q (q (q (w 0x1a6436c89130da6 0x1f8401a862707de 0x7ac2e487810fc6 0x104403a85c6806b) (w 0x249c1f780f080eb 0xadc01a89e100ea 0xe9406982b50576 0x16c429e80d70a46)) (q (w 0x2cc00f80d9098a 0x4f402a80a700ce 0xd614d8003005a 0xfbc318844d1771) (w 0x36401687e10026 0x2fa009c29b003e 0x1e3c18383050da2 0x64412e864b1046))) (q (q (w 0x141c009825f18f6 0x7c06c85c90b62 0xde40d5829b0166 0x31da05fc02d064e) (w 0x1134009803704be 0xad42e185c70b02 0x13f41938379017e 0x7c076803518ce)) (q (w 0xc016813d0166 0x29c26280550536 0x314633401380ce 0x177201ac0a101d2) (w 0x168c196807b0a76 0xc9c53d8630806f 0x2ce59385228143 0x14f406b832f04ca)))) (q (q (q (w 0x1c8401b80a118ce 0x1a3c55981ed15ca 0xfbc36b86d50bfa 0x97c01a801f040e) (w 0x19c00987610ed2 0xb409e8055014e 0xbfa009c29b0006 0x14d40f487190b46)) (q (w 0x4f400984f50216 0x4e016829b0006 0x79a01ac0031795 0x12b41d785e116a6) (w 0x131405840558a76 0x19e01680030286 0x153c054815b0d59 0x15403380e7014f))) (q (q (w 0xf5202ac0131aa6 0x13f427384e50382 0x194c15e834e80cf 0x20a403d87371a16) (w 0x19c2a787e918fe 0xd401687bd0a76 0x2312033c29b003e 0x147c1e284fb01ea)) (q (w 0x14f416a820102c6 0x2bc033818d030e 0xb40098d530536 0x55c008406780aa) (w 0x354c2a780a901d6 0x2e7c3184011805a 0x1cdc3a8803718ce 0x2acc4708ae50532))))) (q (q (q (q (w 0xfbc64c86d50d1e 0x13142a787e91052 0xb46a98011003e 0xa6c009805500ce) (w 0x1d442c38bdc806f 0x1b5455988e10532 0x1fa441483ef1932 0x4400f80370a9e)) (q (w 0xa6c02a8067098a 0xbfa008c0131aa6 0x4e27a853509b6 0x1fd2008c02d0022) (w 0xde00187db040e 0xb403b801108fd 0x8ac3b040558022 0xec409a852280cf))) (q (q (w 0x23a403340af802a 0x269c26e860080cf 0x148c1018145008e 0x1542a583b10ea6) (w 0x152c057802d0022 0xb400880770022 0x11c0a280fa80ab 0xebc29183dd0406)) (q (w 0x2bc008897300aa 0x1541ed801112e6 0x23c43508cb680ab 0x1f8424c83ef08f2) (w 0x200a057c0110fde 0x338c41040b1847e 0x1da205fc777105e 0x8ec00d40c5996e)))) (q (q (q (w 0xaec06286a7063a 0x19842668bc9179e 0x187c47085f90da6 0xbac32d8659111a) (w 0xc05880bf0616 0x7c057825f0022 0x9443fa401b8536 0x174c08980f8817f)) (q (w 0x1bc45e785590482 0x196c44688e10cc2 0x2a405f830b05d6 0x348413e801b048e) (w 0x68c0e981cf0a16 0x44016800318ae 0xa6c00f80af04be 0xc94417401b80aa))) (q (q (w 0x21dc0e440bf8eee 0x11742b7840d07e2 0xadc15d86ab0dae 0x1e3c5f7825d001a) (w 0x7c41488230ed2 0x316185825f0536 0x81c3b888770c0d 0x141c06282390932)) (q (w 0x131412f829b003e 0x141c05880bf0616 0x131412f829b003e 0x6c073cd5301a7) (w 0xe9405780110006 0x6f402a829b003e 0x246461086b68037 0x12fc35586a10c42)))))) (q (q (q (q (q (w 0x354c3b040e981b2 0x1fbc24c80e901db 0x7c3f083ef0022 0x39c14d802d0f9e) (w 0xc3e7801b0a3a 0x442a58055005a 0x52c03683468037 0x5fc3b0816716fe)) (q (w 0xd5407b831502b2 0xaec33586210e52 0x90435582b7057a 0x1c2c24c80a514a2) (w 0x1f6c3f487ef0fc2 0xa6c00187810fc6 0x51422440a5805a 0xc39740e781d6))) (q (q (w 0x34c4b9851c81e3 0xeb4016800301ce 0x15400d83dd014a 0x1a402f401b8022) (w 0x1954075844d08d2 0x90a02fc02d0536 0x20bc3c780c508ba 0xa6c00f88291046)) (q (w 0x6e6a9801a818b 0x21444148a0b0ee1 0xc576854f0ffa 0x12c02640e78022) (w 0x12e24c830b04be 0x7c07580831a85 0x2a442888290096 0x153c3cc88350ffa)))) (q (q (q (w 0xa6c00180e715da 0x136008802d0a0e 0xb9200dc0550036 0x9142088bad0c62) (w 0x1f5432180550022 0x2cea041c02d0036 0x19cc0c980bf0266 0x141c00180b10c6a)) (q (w 0x190c2aa80550022 0x6c01687d5003e 0x354c041825f0536 0x3d624c8bf481cf) (w 0x2eb431882db0e31 0x30440140ff8822 0x361c24c82488207 0x12a089c7f50e56))) (q (q (w 0x96c39887330e46 0x97c07f81030226 0x1f543218083003e 0x44283829b0006) (w 0x39c016801b00aa 0x87c09087468037 0x200c131825f00fe 0x60c00880030fb6)) (q (w 0x5400d83b10406 0x48401187568097 0x1563bb807f01b2 0x15440e830b10ed) (w 0x124c025806704be 0x60c023801f0016 0x80c29487cf1aa6 0x541d885230a7e))))) (q (q (q (q (w 0x35c008802d0536 0x17c078404b8036 0xb43e78d5307ba 0x1f6c02ac04b0022) (w 0xe4125405f8006 0x17c00f80b107de 0x200c3fa825f0932 0x4414d80030fb6)) (q (w 0xe94074405f8096 0x1d8400f83ef015e 0x12641ee8d530f9e 0xa6c3f787e1014a) (w 0x19e0258011005a 0x1144027405580aa 0x138406c866d11fa 0x1ddc1f78193022a))) (q (q (w 0x97c420882f017e 0x97415b80c4809f 0xa6c00f825f0472 0xfbc11e407f8616) (w 0xc2c03f87691586 0x7c00d80d7009e 0x141c02f80d30536 0x44025805500ce)) (q (w 0x132025cd530006 0x310200ec04b003a 0x13400a801d014e 0x19ac106401d8096) (w 0x12fc5d686ab056a 0x1f8412284990822 0x1dc00187db0fde 0x1f5432185390022)))) (q (q (q (w 0x7412781fb040a 0x2db2025c01b005a 0x200c3fa80370932 0x2e9c5d640378006) (w 0x30410384110dae 0x2fda026c25f105e 0x2fd407a8731007a 0xc2c12d8081020a)) (q (w 0x1b240258037009a 0x53c1168205003e 0x1dec3ea8643011e 0x7403b8539049e) (w 0x6c008802d0536 0xf7407181228023 0x74c0d780a50f06 0x14bc14d82f908fe))) (q (q (w 0x153c00884c9005a 0x54c091401b8fd2 0xa403180e30b32 0x184c0e981af1a42) (w 0x76264852f08fe 0x4401682f9006a 0x5b466e40298536 0x11fc00d801d0052)) (q (w 0xa6c01684c905f2 0x6e008850718f2 0xfac12c80390445 0x2a411381b30722) (w 0x2f2c2a788511052 0x11fc00e802f15da 0xb426482f90006 0x6e00d80110536)))))))) (q (q (q (q (q (w 0x2407181c50245 0x10cc2cb82d88013 0x6c27a82b110f2 0xa6c01680110992) (w 0x4400184568023 0xa62e883728037 0x1c016cd5312a5 0x24da017c0110006)) (q (w 0x1a4043895306b2 0x131c297874902d2 0x1b4433080da806b 0x192c4808305060e) (w 0xde12f8ab904ba 0x193409783dd0e29 0x254c2d885c90ba2 0x359c12f802f006a))) (q (q (w 0x15343ca88310036 0x1d439a40398022 0xdc15a8039057a 0x17242a688310f2a) (w 0xbc01a801f0b62 0xa6c00d8d6704be 0x342a01bc01112a6 0x193418e84e1024a)) (q (w 0x8c31f84230052 0x14bc4a98095006e 0xbc01a801f098e 0x4400d8d6704be) (w 0x95a014cd530536 0x25c35581c9081a 0x20c4358800d08ba 0xaec15b81470a9a)))) (q (q (q (w 0x3612f830b04ba 0x3400a800b0255 0x25411c864d002a 0x1c0e98035003e) (w 0x1644263829b12a6 0x115c6b3825f0052 0x33946a980030022 0x156c3e7400d8022)) (q (w 0xbe04380298706 0x1faa01ac0111acd 0xde008801b01a2 0x1c01ccd530ee1) (w 0x4401b8ce50006 0x108c1ee8964806f 0xf1c30a403d86de 0x23845cf89148097))) (q (q (w 0xd5c52886690926 0xcbc1968baa809b 0xad45b881f509fa 0x153438a89f3009a) (w 0x442ca8003007a 0x22c1aa403d801a 0x18644748661094a 0xc0400f80d90d4e)) (q (w 0x41c1848ccd0e6a 0x153431f88310f2a 0x4401a829b007a 0x44016801b006e) (w 0xc7401d807c805b 0xa9c08d86550a56 0x12a01dcd530ee2 0x1f448b89650c0a))))) (q (q (q (w 0x165400584b102fa 0x1dc401d8056807b 0x3401b802d1aa6 0xf400c87508097) (w 0x1e6401a804b08ea 0xec00f8845106a 0x354c3b880030ffa 0x3401b8011005a)) (q (w 0xb60088ce50536 0x12ac23583fd1575 0x164201dc5cb0b2e 0x193201ec011005a) (w 0x1dbc15e80c90066 0x1f3c0178735015a 0x1b404e402f8602 0x186447087150d6e))) (q (w 0x19a408681110076 0x2f2414380250cc2 0xb40a3830b0006 0xbc00f80d91062) (w 0xdc00d803d0a9a 0xa6c008800d006a 0x4b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,623997044324253003613557145646),(1,1581242),(3,136352328269855),(4,616565172294850879870416601135),(5,131956093378672),(6,131953878523959),(7,657604719695413264),(8,15772106807),(9,139104932995307),(10,1794187),(11,20106601902529836385319151595296096281),(12,1271294940597079006938286106783440059878334493),(13,131953878106167),(14,9298280541413996118062),(15,14362787926),(16,12618090910408166268950),(17,2398342469450127876118),(18,39881282181810616098987228706394980383),(19,16711606407),(20,16711868558),(22,139104328564791),(23,338961119039744456340230013958979049676846),(24,14429659278),(26,131953878057015),(27,136355549495351),(28,131948911902750),(29,9187464923347682467954),(30,131953878597687),(31,3394610782210705539086),(32,129200267534375),(33,5030567475053165431379410838536221),(34,30243101316563776975157241066790699034),(35,1058466873409618054),(36,8892389099953569284143),(40,132505781616656),(41,1544765462204956694),(44,1058466322378367110),(45,1042382087327481035551121268758),(46,1135043459901522009),(48,794795288396242611798003900447),(50,76472675203001665288863799),(53,343043676371025090325580483103105519345752),(58,1139547608614109337),(59,9298280541963752792179),(61,1139547608614084761),(66,120410952581151),(68,5829819724262903169071),(70,792357796619918106011788296298),(71,1974484),(72,594277109926341986565342224415),(73,1139547609687883890),(76,5132063720829809749261333729828911),(77,1058466323384967199),(79,14564114486),(80,846826248739159729581968777262),(81,14362820694),(85,8670956120619963531379),(89,104580791318307591615635538),(90,12214542361),(91,6511195727108971260405105671004182),(92,129207382007942),(93,1085488471173447794),(94,9335174030107346280562),(97,4868318102953192130084776423186457),(99,3200327095783662961285103501086088833869725713),(103,1058466322378612893),(106,139104396075227),(107,129204227498030),(110,37783396492995236792557602),(111,11208286254),(112,1085496156211109903),(114,76171218524859901470302234),(117,1121516168412250227),(118,102258474074142),(119,8670956069488175603734),(121,12483240025),(122,9187563984943137169467),(123,1135012671697158205),(124,1585405621930426384),(125,1080985420160958606),(126,626470204135343325131421122621),(127,1121528812058017945),(128,34760011924705551143452694),(133,139104395567159),(140,1139539913509339336),(143,707150362641645626),(145,14228750536),(148,8782565638935674197615565276020778),(152,6309498121124226056239),(155,93695994163116321102151711),(156,972864391131545623),(158,864793395251626031),(159,9150666024530427109407),(163,15704399907),(164,97318390079534),(166,1121528814137917487),(168,119311441690777),(170,136905573720233),(173,129207314407559),(176,98967590592647),(178,1121528813534773295),(183,2547800),(184,1121513417552896114),(185,5132063720829809632165548891463727),(186,91819019944070),(187,1017922379651792943),(188,98416089710726),(189,124804368777350),(192,139103053766856),(194,9298275986130812846194),(197,1121528812863365166),(203,1017931725500629039),(206,9335137998015013797935),(207,76171514199766513588027439),(209,136904365645870),(210,1139539913509019694),(211,132504037343388),(212,14429569047),(216,127558516809774),(218,7084234319280879165463),(219,9187564045975093166127),(220,1017931725500907567),(229,19647258443764788592066575),(230,11806997150253881720879),(233,15167709230),(234,136355616063504),(235,86869069389854),(236,1058464122146799663),(239,8153870753227769856022),(240,16174973132),(242,1058470170803527819),(247,1531950),(248,36573216069575573567225887),(249,9335133469124001595504),(251,435603471524802271033626058057252768063535),(252,1058466321438490671),(254,139104396075223),(255,1058454775425720434),(256,1058470170803470504),(257,13557096494),(260,21543469177),(261,71636972226331059042861204),(271,562982392370028573),(272,1805998431794724936),(274,74962256072979098611605535),(276,129207314751630),(281,106691098191775987575021590),(282,8633729306720517627951),(283,4422040700354324744388532863492118),(287,4422040710328331817204132031717431),(297,136902688039065),(301,37783175005943020575449113),(302,26296534923594534450774047),(304,37782141862168605111869469),(305,105557411610654),(306,8707845090874372104222),(308,102816485367922),(310,23623311447),(311,100617327632498),(315,465521978768795551508016021619),(322,562998336295493680),(329,74960485185573317101117504),(330,2398324453952106733582),(331,9298244499971251339288),(340,1139547609419415733),(344,9187577556224219463794),(359,2028399433919380983149711151349784),(360,86745039725303814443991066),(372,1017925679327887474),(378,409875948562014222),(380,1139547610694467698),(384,16711868569),(393,132504036573200),(398,8855419042361449373723),(400,136904768463029),(405,1769933346462318598),(408,539798078894022058797917528086),(431,34760528438045414601187362),(433,15906537672),(435,136903762043084),(436,15089702383366206349318),(439,1646737),(445,179225227747334),(456,8338910223695174844530),(462,1837537374155546696),(464,69955653855569445169670854628402978838),(476,1810649),(477,623992509044653055672379203615),(484,284752808613717738307371589657),(486,792727004046802990),(487,9731956782),(505,562999985160052758),(516,120410684416114),(519,121510733349021),(520,136903761952921),(529,139103053611165),(530,37783175091525709093068834),(537,132506923581645),(539,623987673119707413600631472150),(561,139104395960477),(567,76473745654662473360932978),(573,98968060395688),(575,1135039063265132763),(591,1080984316354281584),(604,1585335796432035869),(605,193522435842136),(609,544999332760977464),(611,15705333875),(612,15772442738),(616,277331515939561726010775109666),(625,708172432675303158779747164191),(628,131954281734208),(639,1062978719844040904),(640,1121528812729204888),(651,136905372393625),(653,1540278906014588953),(662,579393721486876025016562384936),(663,16711958729),(676,9298244509318241452204),(681,4612231017210393067580),(700,19647110851797799667941390),(702,134154512908402),(714,139104933027954),(715,136905641074802),(723,1139544860841803964),(724,129205905178738),(730,1121514518272417926),(733,9335174030111239012525),(735,1139528917520367730),(741,1736849),(746,963870386419859479),(747,1135043460169924701),(748,98967590600871),(758,2398342468350616248334),(764,3449143),(772,23112726809653141100019286473630176010341809012801),(774,5132033964928503271775723579498510),(780,3383583),(783,3514655),(788,9335173996571838972018),(790,1139547609419415666),(792,136903694557337),(799,131957100085276),(801,1974477),(803,1080969473349263407),(806,131957100593242),(808,3547447),(810,1769687),(815,75264672153005564112339058),(821,3547457),(831,129207314366606),(832,544999332760969272),(839,3514711),(847,711649014735487006),(851,1288077325875011610),(854,1080944184179867760),(859,1288077325875011598),(868,1135044011470069875),(869,128653464035358),(872,3416435),(883,1441187618846343197),(889,414381198463688735),(892,2398346971400487747601),(899,8043600154838469697559),(908,1121528810447405224),(933,9150449851754554531870),(956,16174997657),(961,837749804301860922),(963,864771402066083904),(965,1139547609687761010),(968,11806208971389616201743),(973,124259109585010),(979,132506923524311),(980,131953946181686),(981,6973711533054328791094),(982,1139547609016713330),(985,4612095894376352800816),(999,16711868620),(1002,16712081623),(1034,8855148803294063091727),(1038,4612172457769041354800),(1049,96723400707168341942870071),(1057,26297162157928486757777430),(1062,842271545871089778),(1080,3449209),(1083,563012082002788401),(1084,129208187142258),(1105,990912325082046578),(1109,131957100298294),(1110,10551947485560669921311),(1113,1288079525166702606),(1115,9298280537014675341427),(1125,409875946682949654),(1129,1017933926604423282),(1130,2398346971950243561486),(1131,15570616455),(1136,3514721),(1141,3375196),(1143,414366903805804573),(1150,3394610782210705539094),(1151,9335137963375833579550),(1152,3383607),(1155,2629943),(1156,1445686270402805782),(1157,128655745876015),(1161,3449175),(1164,3383639),(1166,981902925864427635),(1170,1117010367546597430),(1171,8043645190834743615543),(1173,3416445),(1180,1116998272919207993),(1182,136905574195416),(1183,1121511768218574962),(1185,3416411),(1188,1139547610493419634),(1189,8043618185727237677083),(1207,128655074705455),(1211,1441187618644942865),(1214,3039553),(1215,9187563984943204278332),(1223,9298275992726473170974),(1225,9150639008432972570679),(1228,1116976274834137143),(1235,129207314727054),(1237,1085496717980688557),(1240,131953609588783),(1241,16980320444),(1242,1139544862318485724),(1255,15570755719),(1256,1121528812863660146),(1261,1139547609419391129),(1264,139103993176234),(1265,11437373169657520111647),(1273,8633940996796946661425),(1279,409875950105747485),(1289,1139547610761887925),(1291,136905573990569),(1295,34759975017706603835285526),(1298,819754099772031030),(1310,1288061931101593622),(1311,391851652568793113),(1316,35063091961364546388115530),(1327,3247018815222519611406),(1351,96723215973965195295293487),(1355,136904365760681),(1356,1121520564311597170),(1361,75263639121825537983979703),(1366,1053959970750283865),(1372,11437373169657520209951),(1376,104576326557677776622018591),(1377,1135026963468754974),(1379,5050894460773731803735194545209366),(1380,15571108055),(1381,9298239962829606625341),(1384,2398324453952576495638),(1397,1666466567536140370),(1398,131953878057007),(1414,3514456),(1415,2629720),(1419,14564270246),(1420,15168364710),(1434,37783396492987540009656379),(1435,986399381619105906),(1446,1139534962686836850),(1448,623997044324415184327835869214),(1451,11437499272096421175334),(1453,1085496717980950733),(1454,215421213946507966182945185807),(1455,113652309244507547402698829),(1457,129203220398110),(1464,1139547610493157490),(1465,15168250022),(1466,1139539913039519931),(1473,15167774855),(1474,1139534963089514610),(1480,131955086901392),(1482,990463861641951598581708914770),(1486,1139544862318362829),(1488,136905372745894),(1494,136905372663992),(1508,1441220604597854264),(1509,131954280759343),(1511,1441220604597854256),(1513,1139547610493149365),(1514,1139539913106481325),(1515,15827824379233628250182),(1518,1139539913106366621),(1519,1139547611097399465),(1525,1139539913509134509),(1528,1117012560395837527),(1530,9187563984943204278331),(1537,9335110967620351402099),(1539,4612231017210325958712),(1542,972877585674600471),(1547,1085496716369961130),(1555,136905372827824),(1556,26296534905579585715617823),(1568,131951998918686),(1589,9150404784419448447030),(1596,86869069873182),(1599,1080962878159519856),(1601,9187564040474582122543),(1605,128655343173679),(1606,7896044219949998620695),(1610,123617129618052973334986786),(1611,2398328957001978265617),(1613,9298244509318241558704),(1614,1135035763588415581),(1620,1855551770315939888),(1625,1499182),(1627,23623344219),(1636,136905574195384),(1640,1135043456009175133),(1643,1135024764043100249),(1646,138554572242991),(1649,9298140900131283918875),(1650,16108044335),(1665,128653061382168),(1669,1080981568514555993),(1670,963872585039945786),(1678,1117012562409136157),(1687,3357676757270472679438),(1689,1135012669683376192),(1701,68311614263863674467983382),(1702,6752071330963258826783),(1705,1302574),(1714,11807033199947460124720),(1717,2398324453952576544793),(1723,139104932995288),(1727,1139547609688113333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a9a019c1710b95 0x1b41ce861906d2 0x2f3c46a881d0cc2 0x14b401989f30e2a) (w 0x113c01282b50576 0x51c185800308a2 0xbc00f80d91062 0xdc00d803d0a9a)) (q (w 0xa6c008800d006a 0xc2c05b8bc88097 0xcc4f98284809b 0x92019c04d056a) (w 0xcc228804b056e 0xbc00f80d90006 0xdc00d803d0a9a 0xa6c008800d006a))) (q (q (w 0x186443b8ca8804b 0x4414d84e3193a 0x132019c54d0616 0x945568735057a) (w 0x7c01680d90066 0x6c01e854d005e 0x440068035006e 0x21dc47740258536)) (q (w 0x31e2016c30b094e 0x342a680251aa6 0xec1d58b90804b 0x1ab431f820301be) (w 0x11d400580150032 0x7c42288350f32 0xb4200cc29b0602 0x193418e88ad0932)))) (q (q (q (w 0xa6c180801f0032 0xf41858037001a 0x94422801b006a 0x21400f40198022) (w 0x32406180b5009a 0xa6c00c8737057a 0xf400d8035001a 0x33940128039004a)) (q (w 0x1c131400d8022 0x1fec2a880198006 0x3b200dc0030022 0x192012c003000e) (w 0x2c3c373402f88c6 0x3cc017873f0067 0xa6c3b0874b0eea 0x3400d8003000e))) (q (q (w 0x264c01740359aa6 0xcc3a7402f9092 0x264c42480f3005e 0x4400185510fce) (w 0x6e01a801b001a 0x70403a83670a01 0x6dc641854117be 0x3322017c4f509ce)) (q (w 0x6542d18b57056a 0x131c0d184e70e32 0x146a019c4f50216 0xd639480cd00a6) (w 0xf243278bd70e61 0xd9c00f80350066 0x169c1dc8a130a82 0x11341cb82b505b6))))) (q (q (q (q (w 0x168c190893d1992 0x6c40ca83790e32 0x131c273802f09ca 0x13d408580110536) (w 0x11ba019c00d0036 0x1eb458b841d0772 0x2ae44f18259032a 0x13d45b882b51292)) (q (w 0x5bc14d87d5003e 0x16c40858d5311fe 0x13d40198949089a 0x340a01ac01b001a) (w 0x2e7448c80ff0a36 0xd5c1bc83b90cc2 0x42c0ca821509d6 0x2dc415a89490b2a))) (q (q (w 0xa6c3ea801f09ea 0x2f416d8628806f 0xa7406682590e6a 0xe615a810b0542) (w 0xd5c4bb82350e29 0xdc01c89010cc2 0x7c01a85510ff6 0xcc5b882b50faa)) (q (w 0x4414d800309ea 0x1dda00dc01b001a 0xc003801b1aa6 0x1dd41048bc88067) (w 0xc003829b0e96 0x354c00c80250066 0x23410488488033 0x4414d80190aa2)))) (q (q (q (w 0x122200cc0030036 0x210c1f5802587a6 0xde436487470242 0x87c00a819502ea) (w 0x8fc5d081d309ca 0x200c27a84c704be 0x1f5400f876301b2 0x37c46b40338536)) (q (w 0xf7c20788a2806b 0x31a01bc0150f0e 0x34cc3a38a3d020e 0xfcc3fa803701ee) (w 0x1d8c38680d90066 0x6c00187db1006 0x7c1f185550022 0x13d401a829b0faa))) (q (q (w 0x92019c00d0032 0x961ed81e107fe 0x11d400a811f0f06 0x131c36484f509ca) (w 0x3400c801b0022 0x4042878ac6806f 0x1f84226849907de 0x1d8406c8037086e)) (q (w 0x7c00d87e70fde 0x2e840ca829b0faa 0x4426384e506f2 0xde006801909ea) (w 0x309c2a48c9b0415 0x24f40c588b70856 0x1a9c21c8105089a 0x4dc327861f0d1e)))))) (q (q (q (q (q (w 0xde45d0819501b2 0xe627a84c709ca 0x1a7c012c1210049 0x1ddc07a8769002a) (w 0x1f5400f80370072 0x13d42728033006a 0x6c00c84c70d92 0xd614d8011001a)) (q (w 0x1fbc3a284a712fd 0x6c07b8019001a 0x36401140378006 0x2eb2011c7770eae) (w 0x97438f82b50822 0x129c5fa403984c2 0x8c12d80390e7e 0xd407b803704be))) (q (q (w 0x7c00d800307b6 0xa6c00680190faa 0x5d45d040238066 0xc0b5403382f6) (w 0x8c04789d108d6 0x354c006801907c6 0x4f408e80ba8047 0x209c24984a70e9e)) (q (w 0x212c07a8bf5098e 0x15440cf87fb0fce 0x4414d80030046 0x3600680190036) (w 0x1c0068cb30ebd 0x1f62008cd530006 0x1640c08743005a 0x661d880470452)))) (q (q (q (w 0x19ac2588bcf0fb1 0x9042f686ab0e86 0x1a41e78709097e 0x80c02384930032) (w 0x6645587d30762 0xb6c6bf813903bd 0x52426f83cc8037 0x6c51280d7034a)) (q (w 0x16842e285c1142e 0x1d7c1ee836f0246 0x108c6bf8a248047 0xb60d1852f034a) (w 0x244c5ee80a11449 0xcc434c8493181a 0x1d7c3e18ac10de6 0x195400f87cb07de))) (q (q (w 0x1c9a01ac00d013e 0x28fc2e38a2505c2 0x3ec1bc84dd17ba 0xb401a83a507b2) (w 0x7c1f78023008a 0x22ac3e9854d1296 0x1d7c00c86550f96 0x27c00187c50f86)) (q (w 0xaa2011c00d0022 0x13145ca401b8036 0xef401686d10442 0x11430d8451089e) (w 0x22cc17a803f1a5e 0x6c0118069079e 0x252c3e685b10b92 0x1534455801f07de))))) (q (q (q (q (w 0x6404f86550f96 0xc3e287c30ebe 0x6e00687d30022 0x126443b8061179d) (w 0x1f2c00d87d90616 0x1f0c3e9875f0032 0x32cc00680030f8a 0xbe400e40199aa6)) (q (w 0x3400880191156 0x354c3af40119966 0x35dc0004019800e 0x1f140088019013e) (w 0x32cc00687c30006 0x1ddc5618b348003 0x465b181fd0f4e 0x99439f86091369))) (q (q (w 0xfbc1af89ff0926 0x14d406a84c50132 0x3cc00880a3033a 0x141c5b1854f0ee2) (w 0x1d843b180010eb2 0x6600180070eea 0x154c3b484930171 0x643bb830b084a)) (q (w 0x1dc407980110146 0x1d8c2838b630a9e 0x43ba87610eb2 0x2b0a008c003000e) (w 0xc2c2a984f700d6 0x440798777139e 0x2d8c2a787710032 0x1d8c3b087750002)))) (q (q (q (w 0xc003800d0ebe 0xc00380010d96 0x462a78000800f 0x200cc00d0fa6) (w 0xc274401b95da 0x8e1a28006803b 0x124c59a402d8032 0xec406a80470fb2)) (q (w 0x1f0c00187c502b6 0x343eb80f3000e 0x15a44be8a8e800f 0x13142c083e30606) (w 0x1d0c0ce89b502e6 0xfbc24d87d90926 0x1c3e5842506be 0x404f86550146))) (q (q (w 0x1df400187c50a0e 0x1e00687d701e6 0x8bc10981290d55 0x1f6418587b30976) (w 0x13240fc819d0f96 0xc3e28001000e 0x1f5c07987cd0f86 0x1e011802d001a)) (q (w 0x343e885510001 0x4f2003c023000e 0x222011c0010006 0x11c0c0822907c2) (w 0x4c2016c0150762 0x3ac1d689e10b6a 0x8a01ac02d0f9e 0xb5c03a401d803a))))))) (q (q (q (q (q (q (w 0x1cdc0658a1e806f 0x72c30640399a16 0x278429d81cf01fa 0xfbc01c8253006e) (w 0x443b88829063a 0xd4051801d0036 0x9c0008003005a 0x127a016c0070046)) (q (w 0x9c00080150a9e 0x214201bc0070046 0xb400080110122 0x310400d801d006e) (w 0x5e41c840118002 0x8041d683b50f9e 0x2a5c2978a990012 0x400884c903f2))) (q (q (w 0x260038023004e 0x11ec31683b90f15 0x5543d6893f054a 0x2467240118b2a) (w 0x150c2dd40098002 0x131c5d08a970bb2 0x35dc5e983b90026 0x322c000401b89ea)) (q (w 0x129c012874e803b 0x15443fd884b17ea 0x13940ba86c9003a 0x1dc00a84c71742) (w 0x400d84f5004e 0xc00380230012 0x32346868436804b 0x6d411b402d8146)))) (q (q (q (w 0x335c07240379006 0x1c3ea800119c6 0x32c37c80508073 0xe46a6830b0e62) (w 0x28c28b802d006e 0x24000801b0faa 0x9400180070046 0x15441dd8826804b)) (q (w 0x165c047401d803a 0xcc13784090afa 0x2a8a013c027002a 0x445b8839b083a) (w 0x463ea84f51aee 0x8c0138003003a 0x1c0008025029a 0x1dc3b7401d8012))) (q (q (w 0x1ddc5fa85511586 0x2d4200dc7630036 0x1d8c00d80270022 0x1c001801d0ec2) (w 0x2600480010046 0x4600483450031 0x34003809f1aed 0x3d403b87ca8033)) (q (w 0x400c87d9029a 0x1f0c00187c5000e 0x4006896f001a 0xd1400440018022) (w 0x197c66440018002 0x12e44014003975a 0xb9c00040079002 0x3613480008013))))) (q (q (q (q (w 0x2008c1dd0001 0x4b40004019909a 0x7609380008037 0x2011c33d0001) (w 0xd04000402583de 0xb617e8000804f 0x2019c3350001 0x2dd4000403785e6)) (q (w 0xee59b80008073 0x201ecbd50001 0x2e14000403f8f56 0x11e0f28000808b) (w 0x2025c0cf0001 0x26ac000404d97d6 0x14e3d48000809f 0x202ac1f30001))) (q (q (w 0x2400b400184ee 0x1f6402187428013 0xf8c07c40178fae 0xa5410a82a08087) (w 0x339202bc0c9057a 0x9202cc02501c2 0xac0cb405f99ca 0x1cd400f80311632)) (q (w 0x264c2bc80c901b2 0xbc01985510ff6 0x131c012805900be 0x944b780250d96) (w 0x7f413687668057 0x23fc419866911c2 0xac01987630216 0x148a017c0251882)))) (q (q (q (w 0xf429e8001090a 0x18c402a8c7f0022 0x6005841100f6 0x1f3c01a80391239) (w 0x9201ac0250052 0x15601980399796 0x300c00040598026 0x14f424980b28003)) (q (w 0x18c463f8011007a 0xfbc010844d13b6 0x15c39b80011052 0x250c2fc89130a9e) (w 0x9435b861b0c3a 0x30a2000c01f01b2 0x35ac39b8075056a 0x20541ee821d042e))) (q (q (w 0x4c02c80010a9e 0xac0128035003e 0xf740984001805e 0x54404d891d13c2) (w 0xcc01282930062 0x19540158001005e 0xac01281fd027e 0x2002009c001005e)) (q (w 0x1bc189403588a6 0x1fd41f7803514be 0xcc012805501aa 0x7c06c80010056) (w 0x9201ac02f0026 0xd40178001027e 0x42468e88fc807b 0x20b40fb83ef0eaa)))))) (q (q (q (q (q (w 0x1adc30c86611066 0x359202ac0d90066 0x87410b82a1120e 0x242441940579332) (w 0x1bc10e81d5057e 0xd401e80d500aa 0x4009801f01b2 0x60158025005e)) (q (w 0x27c0128d771361 0x153c01240138002 0x124c01f85e0805f 0x7c3be892506be) (w 0x1f4c29a80d50f96 0x4c0158507005e 0x6000809f0caa 0x191a009ccdd0049))) (q (q (w 0x1f3c39b829507ba 0xae3fe80250602 0x2b2c1ec80790399 0x2ac0bd801d070e) (w 0xec400a847f0016 0x7465b8828803b 0x1adc30c86610d42 0x1ff4112802b003e)) (q (w 0x339400980250a9e 0x15c149401d804a 0x1a401280290062 0x269c1c3817a8057) (w 0x2e00a847f0016 0xdec21d891911d5 0x19ec24c835f08a2 0x1cc038810f0656)))) (q (q (q (w 0xfbc06c8799004a 0x126447e402f9052 0x2c41483ef005e 0x894014801f01b2) (w 0x94283854f0ffa 0x400e80690026 0x2e019802519ca 0xaf406488cb0011)) (q (w 0xa5c401882f10ae 0x2622687a51082 0x3243838c070e75 0x54414989990af2) (w 0x1f54226800907b6 0x2c01287a70caa 0x2bac49e40098002 0xfbc010844d02ca))) (q (q (w 0x249c20885c68027 0x4c3fa8579056a 0x9427a864300ee 0x244c30d86d101b2) (w 0x215a009c6b70c3a 0x76401805d00b6 0x861ef804b034d 0x23aa003c0070e8d)) (q (w 0x1c2bc82bf19a2 0x36401283df0096 0x4c35b86190d42 0x32dc5f84007803e) (w 0xe8430c86a1003a 0x7c35b861d01b2 0x2400f8013000e 0xaa003c0010016))))) (q (q (q (q (w 0x1bfa004c0690352 0x1314563401387c6 0x4c07f8411009e 0xc4c6b5805107de) (w 0x36427a864300ee 0x7c442b4013803e 0x374400401d9006 0x20b2014c7850fea)) (q (w 0x8cc021402b83e2 0x7c42eb402f80de 0xa401583ef005e 0x4c01080d9003a) (w 0x87410b8009003e 0x141c012800700de 0x16ca003c0010016 0x6c00740098376))) (q (q (w 0x269c33f838707c6 0xcc003400f802a 0x2b240e181b8800f 0x264c2bc40139632) (w 0x30a200dc5510ff6 0x87410b87fb1326 0x7c06c801b0aa2 0x131c0cf80130037)) (q (w 0x1c000800b004a 0x310401240078066 0x1aec5af400b800e 0xc6c0dd8c9509a2) (w 0x130c2e685b30506 0x129c49588710aa6 0x9b439f86a30d4a 0x263c3ba804b08a6)))) (q (q (q (w 0x1e9c03b83df0ece 0x43bb876b0eb2 0x2c2aa8507000e 0x1dd43a584c2803b) (w 0xcc561844d131e 0x1c00086550faa 0x305a010c01d0016 0x16040088a49074a)) (q (w 0x1c84008c0ff098a 0x2d43218165127a 0x3741af8775089a 0x1ddc3ac80251586) (w 0xfbc00585070002 0x743b480210ece 0x9400386cb000e 0xb3a005c053000f))) (q (q (w 0xc6443886810012 0x1a9425383170636 0x9b43a180170196 0x31ac492804b01de) (w 0x1df403b83df0fae 0x195400f87d90f9a 0x443934009813e 0x2d43218165127a)) (q (w 0x3741f7835f0fae 0x9400487cb0932 0x195400f87d90efa 0x2c4b78507013e) (w 0x9400080070ebe 0xed402340018046 0x60138000800f 0x1b8415080410b71)))))))) (q (q (q (q (q (w 0x146c34889190ca2 0x11542648d4b06f2 0x2dcc0b081768013 0x1e6c026811906fe) (w 0x8c01284c9169a 0xe1c0ff400b8002 0x1c026801908f6 0x4264800b008a)) (q (w 0x4601b85be8017 0x9200bc00b00bd 0x444d9401d9216 0x5c32a8001011e) (w 0x24c01b87ac8023 0xe6c23883b9083a 0x5c00080111aee 0x86005801c802f))) (q (q (w 0x942bc821716b9 0x75c011802512de 0x7c00580250042 0x4400b89390baa) (w 0x3392008c0010046 0x4011802503b2 0x86264847e802f 0x2c342bc86690f21)) (q (w 0x153c39b8d0b057a 0x945b180391362 0x401180170baa 0x1c5200bc02519ca) (w 0xad464b855107c6 0x5341ef87d50006 0x740eb8001004a 0x5c0a687d50baa)))) (q (q (q (w 0xe0008023004a 0x15e410b821d15a1 0x940ec801c802f 0x1fea00ec0010046) (w 0x7400f85510012 0xc4008939004a 0x401187c50192 0x612004c7630e56)) (q (w 0xec4007803b1706 0x5400084c90042 0x641748176801f 0x560008023004a) (w 0x16a400681c308f5 0x141c3839110f2 0x13c2198005802a 0x3840648578801b))) (q (q (w 0x8c0ec87350fa2 0x5601285510002 0x154439a80170fa1 0x3c003800c802f) (w 0x175464b80170992 0x942a78225002a 0x8c00189390022 0x940eb80010012)) (q (w 0xe01980270002 0x26469802d0f35 0x2e000800b0041 0x945ad80490245) (w 0x2c00084c90012 0xd8c27f40098046 0x132415885970a5e 0x4fc01c400b8002))))) (q (q (w 0x45b1800b004a 0x1c002400b8046 0x132402780130866 0x2c0048001004a) (w 0x27440f040058046 0xc00083db0822 0x17a003c00500be 0x1de40014009800a)) (q (w 0x1c012801b0012 0x14012896f000a 0x8c000802503ae 0x33004e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h55 h59 h80 h95 h97 h103 h104 h115 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4077,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),Z2100,Z3359⟩,⟨(R u103 Z342 103),(R u18 Z1297 18),Z2307,Z3670⟩,⟨(R u80 Z604 80),(R Z1498 u125 125),Z2691,Z3896⟩,⟨(R u82 Z901 82),(R u115 Z1780 115),Z2965,Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1157 95),(R u98 Z2151 98),Z3467⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R u48 Z2342 48),Z3758⟩,⟨Z651,Z1534,(R Z2749 u119 119),Z3919⟩,⟨(R u115 Z953 115),(R u98 Z1839 98),Z3003,Z4013⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4151,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1202,Z2205,Z3553⟩,⟨Z498,Z1402,(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z3816⟩,⟨Z703,(R u127 (R u95 Z1595 95) 127),Z2793,Z3943⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4033⟩⟩,⟨⟨(R u65 Z238 65),Z1256,Z2252,Z3614⟩,⟨Z544,Z1440,(R u115 Z2630 115),Z3858⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1666 1) 34),(R u104 Z2904 104),Z3965⟩,⟨Z1064,(R u104 (R u103 Z2044 103) 104),(R (R Z3227 u125 125) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4093,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2109,Z3412⟩,⟨Z347,(R u82 Z1316 82),(R Z2324 u111 111),Z3716⟩,⟨Z622,Z1503,(R u55 Z2701 55),Z3901⟩,⟨(R u82 Z907 82),(R u115 Z1792 115),Z2972,Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u95 Z1172 95),(R u98 Z2160 98),Z3493⟩,⟨(R u65 Z443 65),(R u95 Z1372 95),Z2361,Z3763⟩,⟨Z657,Z1541,Z2753,Z3924⟩,⟨Z964,(R Z1875 u39 39),Z3013,Z4017⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z518,Z1407,(R u115 Z2525 115),Z3821⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u95 Z1600 95),Z2804,Z3947⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),Z3177,Z4039⟩⟩,⟨⟨Z300,Z1268,Z2259,Z3618⟩,⟨Z548,Z1453,(R (R u115 Z2643 115) u119 119),Z3863⟩,⟨(R (R u80 Z827 80) u112 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z3971⟩,⟨Z1074,(R (R u104 Z2063 104) u112 112),Z3318,Z4061⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,Z1130,(R Z2116 u97 97),Z3439⟩,⟨(R u104 (R u80 Z388 80) 104),(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z632,Z1510,(R u55 Z2713 55),Z3907⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),Z2990,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2174,Z3500⟩,⟨(R u65 Z450 65),Z1381,Z2365,Z3769⟩,⟨Z665,Z1547,Z2773,Z3930⟩,⟨(R u18 Z974 18),(R u103 Z1892 103),Z3071,Z4023⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4164,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1226,(R u48 Z2228 48),Z3579⟩,⟨Z525,Z1424,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨(R u95 (R u80 Z756 80) 95),(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),Z3957⟩,⟨Z1025,(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4045⟩⟩,⟨⟨Z314,Z1280,(R Z2271 u112 112),Z3633⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),Z2664,Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2946,Z3977⟩,⟨(R u18 Z1082 18),Z2080,Z3324,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u55 Z1142 55),(R u34 Z2131 34),Z3460⟩,⟨(R u1 Z411 1),Z1337,(R u48 Z2332 48),Z3737⟩,⟨Z638,Z1519,Z2736,Z3915⟩,⟨Z934,(R u98 Z1828 98),Z2995,Z4009⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,Z1196,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨(R Z484 u2 2),Z1398,(R Z2381 u112 112),Z3799⟩,⟨Z690,(R u127 (R u95 Z1588 95) 127),Z2783,Z3937⟩,⟨(R u18 Z984 18),(R Z1903 u97 97),(R (R Z3096 u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u48 Z2235 48),Z3593⟩,⟨Z531,Z1433,(R u98 (R u82 Z2586 82) 98),Z3847⟩,⟨(R u80 Z804 80),(R u95 Z1633 95),(R u55 Z2863 55),Z3961⟩,⟨Z1046,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3223,Z4049⟩⟩,⟨⟨(R u103 Z333 103),Z1286,(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨Z564,Z1478,(R u115 Z2680 115),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R u18 Z1094 18),Z2093,Z3333,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z2102,Z3385⟩,⟨(R u103 Z344 103),(R u18 Z1299 18),Z2309,Z3697⟩,⟨Z615,Z1500,Z2692,Z3897⟩,⟨(R u82 Z902 82),(R u115 (R u103 Z1789 103) 115),Z2966,Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1160 95),(R u98 Z2152 98),Z3488⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),(R u48 Z2343 48),Z3759⟩,⟨Z652,Z1535,(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨(R u115 Z961 115),(R u98 Z1841 98),Z3004,Z4014⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4152,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1205,Z2211,Z3559⟩,⟨Z504,Z1403,(R (R u48 (R (R Z2461 u16 16) u40 40) 48) u64 64),Z3817⟩,⟨Z722,(R u127 (R u95 Z1597 95) 127),Z2794,Z3944⟩,⟨(R u82 Z1000 82),(R u104 (R u98 Z1932 98) 104),(R (R Z3119 u123 123) u128 128),Z4034⟩⟩,⟨⟨(R u65 Z239 65),Z1259,Z2253,Z3615⟩,⟨Z545,Z1441,(R u115 Z2636 115),Z3859⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3966⟩,⟨Z1065,(R u104 (R u103 Z2047 103) 104),(R Z3228 u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3417⟩,⟨(R (R Z377 u16 16) u40 40),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z628,Z1504,(R u55 Z2703 55),Z3902⟩,⟨(R u82 Z909 82),Z1799,Z2977,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1178 u119 119),(R u98 Z2163 98),Z3495⟩,⟨(R u65 Z446 65),Z1375,Z2362,Z3764⟩,⟨Z659,Z1542,Z2755,Z3925⟩,⟨Z970,(R u103 Z1880 103),Z3015,Z4018⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4161,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1217,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z519,Z1412,(R Z2539 u97 97),Z3823⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1606,Z2805,Z3950⟩,⟨(R u82 Z1011 82),(R u104 (R u98 Z1942 98) 104),Z3194,Z4040⟩⟩,⟨⟨Z302,Z1271,Z2265,Z3619⟩,⟨Z551,(R (R Z1469 u31 31) u61 61),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3864⟩,⟨(R (R u80 Z828 80) u112 112),(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3973⟩,⟨Z1076,Z2064,Z3319,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4114,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3445⟩,⟨(R u80 Z393 80),(R u82 Z1329 82),Z2329,Z3730⟩,⟨Z633,Z1513,(R u55 Z2716 55),Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),Z2991,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,Z2185,Z3505⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2374,Z3773⟩,⟨Z670,Z1552,Z2776,Z3932⟩,⟨(R u18 Z981 18),(R u103 Z1893 103),(R (R Z3092 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4165,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1227,(R u48 Z2229 48),Z3582⟩,⟨Z528,Z1427,(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z761,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3958⟩,⟨Z1032,(R u104 (R u103 Z1985 103) 104),(R (R Z3201 u61 61) u64 64),Z4046⟩⟩,⟨⟨Z317,Z1282,(R Z2275 u112 112),Z3637⟩,⟨Z558,(R u95 Z1474 95),(R Z2670 u51 51),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2947,Z3978⟩,⟨(R u18 Z1087 18),Z2086,Z3325,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u55 Z1145 55),(R u34 Z2137 34),Z3462⟩,⟨(R u1 Z414 1),Z1341,(R u48 Z2333 48),Z3739⟩,⟨Z643,Z1520,Z2745,Z3916⟩,⟨(R Z940 u51 51),(R u104 (R u98 Z1836 98) 104),Z2997,Z4010⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3525⟩,⟨Z486,Z1399,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3800⟩,⟨(R Z694 u16 16),(R u127 (R u95 Z1589 95) 127),Z2787,Z3938⟩,⟨(R u18 Z985 18),Z1905,Z3111,Z4030⟩⟩,⟨⟨(R u65 Z232 65),Z1236,(R u48 Z2240 48),Z3595⟩,⟨Z532,Z1436,(R u98 (R u82 Z2587 82) 98),Z3848⟩,⟨(R u80 Z805 80),(R u95 (R u80 Z1635 80) 95),(R u55 Z2866 55),Z3962⟩,⟨Z1053,(R u104 (R u103 Z2040 103) 104),(R (R Z3224 u125 125) u128 128),Z4050⟩⟩,⟨⟨(R u103 Z335 103),Z1287,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z565,(R u95 Z1484 95),(R u115 Z2681 115),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1769 u39 39) u51 51),(R (R Z2960 u123 123) u125 125),Z3982⟩,⟨(R u82 Z1103 82),Z2094,Z3337,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2103,Z3395⟩,⟨(R u103 Z345 103),(R u18 Z1303 18),Z2311,Z3704⟩,⟨Z618,Z1501,Z2699,Z3899⟩,⟨(R u82 Z903 82),(R u103 Z1790 103),Z2969,Z3987⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1166 95),(R u98 Z2154 98),Z3489⟩,⟨(R u65 Z440 65),(R u95 Z1368 95),(R u48 Z2344 48),Z3760⟩,⟨Z653,Z1536,(R Z2751 u125 125),Z3922⟩,⟨(R u115 Z962 115),Z1852,Z3007,Z4015⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4158,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z512,Z1404,Z2488,Z3818⟩,⟨Z724,(R u127 (R u95 Z1598 95) 127),Z2795,Z3945⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),Z4035⟩⟩,⟨⟨Z262,Z1260,Z2257,Z3616⟩,⟨Z546,Z1442,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3860⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1669 1) 34),Z2912,Z3967⟩,⟨Z1069,(R u104 Z2053 104),(R Z3229 u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1126,(R Z2114 u97 97),Z3434⟩,⟨(R (R Z378 u16 16) u40 40),(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z630,Z1507,(R u55 Z2704 55),Z3903⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2978,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2166,Z3496⟩,⟨(R u65 Z447 65),(R u95 Z1378 95),Z2363,Z3765⟩,⟨Z663,Z1545,Z2767,Z3926⟩,⟨(R u18 Z971 18),(R u103 Z1881 103),Z3016,Z4019⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1223,Z2223,Z3575⟩,⟨Z522,Z1413,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R (R Z750 u31 31) u47 47),Z1617,(R u63 (R u55 Z2808 55) 63),Z3951⟩,⟨(R u82 Z1012 82),(R u104 (R u98 Z1943 98) 104),(R (R Z3198 u61 61) u64 64),Z4042⟩⟩,⟨⟨Z305,Z1274,Z2269,Z3620⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z3974⟩,⟨(R u18 Z1077 18),Z2070,Z3321,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3452⟩,⟨(R u104 (R u80 Z399 80) 104),(R u82 Z1331 82),(R u48 Z2330 48),Z3733⟩,⟨Z634,Z1515,Z2732,Z3913⟩,⟨Z917,(R u104 (R u98 Z1826 98) 104),Z2992,Z4007⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,Z1191,(R (R Z2191 u47 47) u59 59),Z3509⟩,⟨Z455,Z1394,Z2375,Z3774⟩,⟨Z671,(R u127 (R u95 Z1583 95) 127),Z2781,Z3935⟩,⟨(R u18 Z982 18),(R u103 Z1894 103),(R (R Z3093 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1229,(R u48 Z2230 48),Z3589⟩,⟨Z529,Z1429,(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨(R u95 Z764 95),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2859,Z3959⟩,⟨Z1038,(R u104 (R u103 Z1988 103) 104),Z3220,Z4047⟩⟩,⟨⟨(R Z323 u39 39),Z1283,Z2276,Z3639⟩,⟨Z559,(R u95 Z1475 95),(R u115 Z2678 115),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2948,Z3979⟩,⟨(R u18 Z1088 18),Z2089,Z3327,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4121,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u55 Z1148 55),(R u98 Z2145 98),Z3463⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),Z2339,Z3741⟩,⟨Z648,Z1532,(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨(R u115 Z950 115),(R u104 (R u98 Z1837 98) 104),Z2998,Z4011⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1199,Z2198,Z3546⟩,⟨Z492,Z1400,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3810⟩,⟨(R Z695 u16 16),(R u127 (R u95 Z1592 95) 127),Z2788,Z3939⟩,⟨Z995,(R u34 Z1910 34),Z3112,Z4031⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u48 Z2242 48),Z3596⟩,⟨Z541,Z1438,(R u115 Z2623 115),Z3849⟩,⟨(R u80 Z806 80),(R u95 (R u80 Z1640 80) 95),(R u104 Z2897 104),Z3963⟩,⟨Z1058,(R u104 (R u103 Z2041 103) 104),(R (R Z3225 u125 125) u128 128),Z4051⟩⟩,⟨⟨(R u103 Z336 103),Z1288,(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨(R Z588 u16 16),(R u95 Z1485 95),(R u115 Z2682 115),Z3881⟩,⟨(R u18 Z890 18),(R u103 Z1777 103),(R (R Z2961 u123 123) u125 125),Z3983⟩,⟨(R u82 Z1107 82),Z2096,Z3339,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),Z2106,Z3399⟩,⟨(R u103 Z346 103),(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z621,Z1502,Z2700,Z3900⟩,⟨(R u82 Z906 82),(R u115 (R u103 Z1791 103) 115),Z2971,Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1169 95),(R u98 Z2157 98),Z3491⟩,⟨(R u65 Z441 65),Z1370,(R u48 Z2345 48),Z3762⟩,⟨Z654,Z1539,(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨(R u115 Z963 115),Z1872,Z3010,Z4016⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z513,Z1406,(R Z2511 u51 51),Z3820⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u127 (R u95 Z1599 95) 127),Z2802,Z3946⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),Z4036⟩⟩,⟨⟨(R Z296 u66 66),Z1265,Z2258,Z3617⟩,⟨Z547,Z1447,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3861⟩,⟨(R u80 Z817 80),(R u34 Z1719 34),Z2922,Z3970⟩,⟨Z1070,(R u104 Z2056 104),Z3317,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4099,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1129,(R Z2115 u97 97),Z3437⟩,⟨(R u104 Z386 104),(R u82 Z1323 82),(R Z2327 u125 125),Z3722⟩,⟨Z631,Z1509,(R u55 Z2712 55),Z3904⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),Z2989,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,Z2170,Z3498⟩,⟨(R u65 Z449 65),(R u95 Z1379 95),Z2364,Z3767⟩,⟨Z664,Z1546,Z2768,Z3929⟩,⟨(R u18 Z972 18),Z1886,Z3017,Z4020⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4163,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,(R u48 Z2224 48),Z3578⟩,⟨Z524,Z1415,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R Z1627 u16 16) u31 31),(R u63 (R u55 Z2815 55) 63),Z3956⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4043⟩⟩,⟨⟨Z308,Z1277,(R Z2270 u112 112),Z3632⟩,⟨Z556,(R (R Z1471 u31 31) u61 61),Z2647,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61),Z3976⟩,⟨(R u18 Z1081 18),Z2076,Z3323,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1139 55),(R u34 Z2128 34),Z3456⟩,⟨Z406,(R u82 Z1332 82),(R u48 Z2331 48),Z3735⟩,⟨Z637,Z1516,Z2733,Z3914⟩,⟨Z922,(R u98 Z1827 98),Z2994,Z4008⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4146,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1192,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨(R Z483 u2 2),Z1395,(R Z2377 u112 112),Z3793⟩,⟨Z678,(R u127 (R u95 Z1586 95) 127),Z2782,Z3936⟩,⟨(R u18 Z983 18),Z1898,(R (R Z3094 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1234,Z2233,Z3591⟩,⟨Z530,Z1430,(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨(R u95 Z767 95),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2860 55),Z3960⟩,⟨Z1043,(R u104 (R u103 Z1991 103) 104),Z3221,Z4048⟩⟩,⟨⟨(R u103 Z330 103),Z1285,Z2283,Z3641⟩,⟨Z560,(R u95 Z1476 95),(R u115 Z2679 115),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,Z3980⟩,⟨(R u18 Z1089 18),Z2091,Z3328,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,(R u98 Z2148 98),Z3465⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2341 48),Z3756⟩,⟨Z650,Z1533,(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨(R u115 Z952 115),(R u104 (R u98 Z1838 98) 104),Z3001,Z4012⟩⟩,⟨⟨⟨Z194,Z4150,Z194,Z194⟩,Z1200,Z2200,Z3547⟩,⟨Z497,Z1401,(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z3813⟩,⟨(R u80 Z701 80),(R u127 (R u95 Z1594 95) 127),Z2789,Z3940⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z3117,Z4032⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2247,Z3613⟩,⟨Z542,Z1439,(R u115 Z2624 115),Z3854⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1663 1) 34),(R u104 Z2901 104),Z3964⟩,⟨Z1059,(R u104 (R u103 Z2043 103) 104),(R (R Z3226 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨(R Z590 u16 16),Z1490,Z2690,Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 (R u103 Z1778 103) 115),(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨(R u82 Z1108 82),Z2097,Z3341,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
