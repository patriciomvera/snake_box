import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2386472 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 119311441649815) (lf 3342685)) (node (lf 113811198697607) (lf 35737953542169) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 51129237069845) (lf 56630687899719) (lf 203417436569650) (lf 51129237069845)) (node (lf 15637815465) (lf 53331750412365) (lf 3359007) (lf 15637815465))) (node (node (lf 13355835527) (lf 3557187603) (lf 66526963769417) (lf 3359083)) (node (lf 10134659219) (lf 106115288703129) (lf 13282196222757367775272) (lf 105564793733166)) (node (lf 15101075601) (lf 1646665) (lf 66527500640313) (lf 15101075601)) (node (lf 4094009387) (lf 123709085573321) (lf 3440943) (lf 4094009387))) (node (node (lf 13624254603) (lf 12416622771) (lf 136904298930329) (lf 3342709)) (node (lf 3691192343) (lf 172627352502298) (lf 199018181902378) (lf 1572928)) (node (lf 56628540153895) (lf 1663051) (lf 1941725) (lf 56628540153895)) (node (lf 26941189349391) (lf 5704933395) (lf 3506491) (lf 26941189349391))) (node (node (lf 3154255887) (lf 101717107859607) (lf 794719) (lf 3539327)) (node (lf 963853893275631750) (lf 35738222010417) (lf 70926083956785) (lf 1835104)) (node (lf 819750800968704134) (lf 14832771277) (lf 3227907) (lf 819750800968704134)) (node (lf 35737416622121) (lf 14832836821) (lf 3162443) (lf 35737416622121)))) (node (node (node (lf 9799024774) (lf 106114751733905) (lf 972895731106496662) (lf 3490145)) (node (lf 10035389090457605750796) (lf 66524816023593) (lf 15571148998) (lf 126454038577176)) (node (lf 157236471218198) (lf 12027664488512367419398) (lf 8121131093) (lf 157236471218198)) (node (lf 1400875) (lf 62127843434513) (lf 3490079) (lf 1400875))) (node (node (lf 9740205152083120300038) (lf 100617462112403) (lf 123709622509781) (lf 3244397)) (node (lf 12013756563) (lf 136902151184553) (lf 132506789404841) (lf 131953073193006)) (node (lf 123158188490896) (lf 7047094345) (lf 13872528070709319761976) (lf 123158188490896)) (node (lf 7315365933) (lf 123709085573265) (lf 3211569) (lf 7315365933))) (node (node (lf 11476885643) (lf 12685090997) (lf 9150593986187708924056) (lf 3449251)) (node (lf 5838659603) (lf 4362575925) (lf 1639371844329504812) (lf 136352327729216)) (node (lf 56628540137479) (lf 113813212455051) (lf 134156258083004) (lf 56628540137479)) (node (lf 1360113478899384334) (lf 117661972979858) (lf 3440961) (lf 1360113478899384334))) (node (node (lf 5301723147) (lf 101167352135830) (lf 1843297) (lf 100065222246416)) (node (lf 10330573028832560988168) (lf 1441222253865304112) (lf 13577380161131920359472) (lf 126458870415456)) (node (lf 1035927981531652230) (lf 1695823) (lf 3416479) (lf 1035927981531652230)) (node (lf 62126769446957) (lf 9003002018649834406036) (lf 3490127) (lf 62126769446957)))) (node (node (node (lf 2617368583) (lf 7084346957107568115856) (lf 53332287348821) (lf 3408231)) (node (lf 14027202705) (lf 101717107974297) (lf 66528037642343) (lf 105563585773596)) (node (lf 12953297049) (lf 127008023060679) (lf 16712114389) (lf 12953297049)) (node (lf 385067) (lf 62128917192777) (lf 3260709) (lf 385067))) (node (node (lf 5033271307) (lf 3825639475) (lf 136904298930391) (lf 3457393)) (node (lf 117110136316053) (lf 9150449853405433594024) (lf 136905372803241) (lf 117659958689846)) (node (lf 160532187676712) (lf 14564270279) (lf 136905574121688) (lf 160532187676712)) (node (lf 12685025453) (lf 132506252353737) (lf 3424567) (lf 12685025453))) (node (node (lf 86321394720907) (lf 9002857885867424759956) (lf 1567303803253391388) (lf 3219847)) (node (lf 47832446984199) (lf 106115557138589) (lf 15906480301) (lf 126457662455886)) (node (lf 100617059377319) (lf 7315497035) (lf 8658034785) (lf 100617059377319)) (node (lf 97318524477583) (lf 7852433491) (lf 3547567) (lf 97318524477583))) (node (node (lf 43433863536647) (lf 1515577) (lf 12987084341976450662480) (lf 1179664)) (node (lf 14564139161) (lf 12953526449) (lf 132506789224625) (lf 136354877866086)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 3547567) (lf 3825606697)) (node (lf 91882494582086001678942224) (lf 48934106488855) (lf 3277139) (lf 91882494582086001678942224)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 66526426882073) (lf 3539303)) (node (lf 1812127763) (lf 136902151184567) (lf 66527500754985) (lf 123155772080156)) (node (lf 15101075613) (lf 127008023044231) (lf 136355885252788) (lf 15101075613)) (node (lf 11544125578) (lf 101553901283135817486237712) (lf 3211559) (lf 11544125578))) (node (node (lf 2885902347) (lf 7852204085) (lf 136903762043033) (lf 3539315)) (node (lf 1237015) (lf 4094058523) (lf 7315677227) (lf 131953610063926)) (node (lf 12081004712) (lf 15638077641) (lf 136904768684216) (lf 12081004712)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 3359035) (lf 15906349229))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 14832803997) (lf 3408255)) (node (lf 118209782161559) (lf 12953559197) (lf 62129722695761) (lf 123159664394326)) (node (lf 100617059360903) (lf 7315628109) (lf 8657838145) (lf 100617059360903)) (node (lf 96218677297294) (lf 14564368595) (lf 3260741) (lf 96218677297294))) (node (node (lf 113809185431691) (lf 35737953558553) (lf 123709823844560) (lf 136349106503696)) (node (lf 221203) (lf 1745097) (lf 132506722107568) (lf 221203)) (node (lf 11879653543) (lf 114363102478478) (lf 3244303) (lf 11879653543)) (node (lf 106114751783081) (lf 12617996333166656798742) (lf 3490135) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 118211661586583) (lf 3318163)) (node (lf 783705509597364358) (lf 66524816023605) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 203417436438578) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 53331750412361) (lf 3408159) (lf 12416524425))) (node (node (lf 11208417415) (lf 3691405331) (lf 53332287234073) (lf 3391851)) (node (lf 12013707411) (lf 136902151184565) (lf 13282196226605859799080) (lf 113261375242286)) (node (lf 105563586494608) (lf 5436416071) (lf 13872528070710125199448) (lf 105563586494608)) (node (lf 7315234859) (lf 132505178595529) (lf 3457327) (lf 7315234859))) (node (node (lf 10403045515) (lf 12685058227) (lf 136903761928345) (lf 3252619)) (node (lf 5838675991) (lf 172627352436762) (lf 1941613) (lf 123158187999296)) (node (lf 30239724199943) (lf 5302231115) (lf 1941693) (lf 30239724199943)) (node (lf 26941189316623) (lf 5839151123) (lf 3522875) (lf 26941189316623))) (node (node (lf 5301739535) (lf 100617327796375) (lf 6376054863) (lf 83572547584016)) (node (lf 963870385950048390) (lf 1441187618913452080) (lf 13577380161132188991568) (lf 1884262)) (node (lf 1035927981531660455) (lf 15906513101) (lf 3293443) (lf 1035927981531660455)) (node (lf 35737416622097) (lf 16443449557) (lf 3359055) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 132504104607913) (lf 118761685827734) (lf 3514795)) (node (lf 11879456911) (lf 66524816023577) (lf 15571148966) (lf 131951596797976)) (node (lf 157236471218190) (lf 118211393167559) (lf 8121131061) (lf 157236471218190)) (node (lf 3154485291) (lf 62128917192781) (lf 3522847) (lf 3154485291))) (node (node (lf 900812294115631238) (lf 12081062034) (lf 136903762043093) (lf 3342701)) (node (lf 14161436819) (lf 136902151184537) (lf 136904835915977) (lf 136351119769646)) (node (lf 123158188458128) (lf 5436416009) (lf 136905641238745) (lf 123158188458128)) (node (lf 11879686315) (lf 132505178595473) (lf 3391797) (lf 11879686315))) (node (node (lf 13624369291) (lf 12416622741) (lf 1810525) (lf 3473785)) (node (lf 3691175943) (lf 4362575917) (lf 16175177933) (lf 117661569302606)) (node (lf 10846928735012546469894) (lf 13691871370) (lf 1056863) (lf 10846928735012546469894)) (node (lf 1360112928808026126) (lf 14228807826) (lf 3473729) (lf 1360112928808026126))) (node (node (lf 43433863536651) (lf 828762948696850582) (lf 12986944728738600517712) (lf 105562780467216)) (node (lf 12416393367) (lf 1441222253865271344) (lf 132507057856721) (lf 131956428636256)) (node (lf 1384489) (lf 12322848423588720623686) (lf 3449251) (lf 1384489)) (node (lf 35737416572945) (lf 1761367) (lf 3539279) (lf 35737416572945)))) (node (node (node (lf 4764852231) (lf 8855234388183685070992) (lf 53332287348809) (lf 3424615)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 62129454243913) (lf 113260167282716)) (node (lf 15100780697) (lf 127008023109831) (lf 16712114357) (lf 15100780697)) (node (lf 352267) (lf 53331750363153) (lf 3309861) (lf 352267))) (node (node (lf 1812062219) (lf 4094074931) (lf 123709622509721) (lf 3482023)) (node (lf 117110136348821) (lf 9150418326558640242840) (lf 1080992019110232232) (lf 1490998)) (node (lf 1417385) (lf 15638012103) (lf 136905574121656) (lf 1417385)) (node (lf 11879686285) (lf 132505178546321) (lf 3473719) (lf 11879686285))) (node (node (lf 95118293049483) (lf 1499191) (lf 15101305045) (lf 3416479)) (node (lf 100615582834835) (lf 12953559221) (lf 131957301805228) (lf 131955220676686)) (node (lf 127005338443943) (lf 5167996941) (lf 8658034753) (lf 127005338443943)) (node (lf 96768768688294) (lf 6241853525) (lf 3178821) (lf 96768768688294))) (node (node (lf 5301985295) (lf 35737953558581) (lf 15101305049) (lf 123154966773776)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 132506990739664) (lf 136355548954736)) (node (lf 3288670217) (lf 114912858267791) (lf 3383707) (lf 3288670217)) (node (lf 106114751783085) (lf 47834326425623) (lf 3342675) (lf 106114751783085)))) (node (node (node (lf 13355786375) (lf 3691421747) (lf 66526963769429) (lf 3211625)) (node (lf 3422740499) (lf 101717107875993) (lf 66528037642313) (lf 126454307012636)) (node (lf 12953264273) (lf 963883583378350214) (lf 2039929) (lf 12953264273)) (node (lf 11678343306) (lf 123709085573325) (lf 3309863) (lf 11678343306))) (node (node (lf 5033385995) (lf 4094074901) (lf 136904298930389) (lf 3178869)) (node (lf 1677910035) (lf 4093992987) (lf 199018853187658) (lf 136351656640566)) (node (lf 1368103) (lf 15638143177) (lf 2007277) (lf 1368103)) (node (lf 15906218125) (lf 8855446076609772716176) (lf 3391803) (lf 15906218125))) (node (node (lf 1140973579) (lf 1396146674501828630) (lf 14832738461) (lf 3441023)) (node (lf 118209782145171) (lf 12685058205) (lf 62129722695729) (lf 126458199326806)) (node (lf 127005875364007) (lf 14027432139) (lf 3162371) (lf 127005875364007)) (node (lf 1450033) (lf 14832804051) (lf 3293509) (lf 1450033))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 843875) (lf 85772107743256)) (node (lf 221195) (lf 1745101) (lf 1085497268139327664) (lf 221195)) (node (lf 12416524455) (lf 114363102445710) (lf 3490065) (lf 12416524455)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 3539287) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 118761685926086) (lf 3375457)) (node (lf 927820697673220230) (lf 66524279119897) (lf 1612345298024710182) (lf 1245208)) (node (lf 1812127759) (lf 56630151012359) (lf 203416228479026) (lf 1812127759)) (node (lf 15637881001) (lf 62128917192783) (lf 3440927) (lf 15637881001))) (node (node (lf 13355901063) (lf 450611) (lf 66526963769369) (lf 3457387)) (node (lf 12013723795) (lf 136901614280857) (lf 136905372803303) (lf 1425454)) (node (lf 123155772539024) (lf 7047028807) (lf 13872528070710125199416) (lf 123155772539024)) (node (lf 4094042157) (lf 114912858284177) (lf 3506479) (lf 4094042157))) (node (node (lf 11476787339) (lf 12148170901) (lf 8265118743802991411352) (lf 3375481)) (node (lf 47832447000599) (lf 172626681348122) (lf 7584194637) (lf 126456722931776)) (node (lf 56628540203047) (lf 5302214667) (lf 16443613405) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 1522263958689046546) (lf 3350935) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 828762948696850582) (lf 778327) (lf 85771570872336)) (node (lf 1253401) (lf 11806492703664571351088) (lf 13577380161132188991536) (lf 1966192)) (node (lf 1035923583082487942) (lf 15906611405) (lf 3326211) (lf 1035923583082487942)) (node (lf 62126769446959) (lf 14564368533) (lf 3440975) (lf 62126769446959)))) (node (node (node (lf 1006706695) (lf 132503030800529) (lf 118211594469526) (lf 3539297)) (node (lf 14026940559) (lf 66524279021593) (lf 15503769766) (lf 136349643374616)) (node (lf 157236471185422) (lf 127007486189767) (lf 66528305913909) (lf 157236471185422)) (node (lf 368683) (lf 53331750395921) (lf 3178789) (lf 368683))) (node (node (lf 900812294652502150) (lf 12215279762) (lf 119311441764505) (lf 3285391)) (node (lf 46732801122323) (lf 136901614182553) (lf 136904835915945) (lf 105565330604086)) (node (lf 1008911880117485712) (lf 7047159881) (lf 136905641238713) (lf 1008911880117485712)) (node (lf 12684992683) (lf 132506252353741) (lf 3359031) (lf 12684992683))) (node (node (lf 13624500363) (lf 16443187381) (lf 53332555767837) (lf 3539321)) (node (lf 5838659591) (lf 4362575901) (lf 16175177901) (lf 1687630)) (node (lf 10847144907794660253702) (lf 1679437) (lf 25636634718) (lf 10847144907794660253702)) (node (lf 97318524510375) (lf 1744981) (lf 3506497) (lf 97318524510375))) (node (node (lf 3154239495) (lf 101167352037526) (lf 12987084341976450695256) (lf 113259361976336)) (node (lf 14563877015) (lf 12953559225) (lf 132507057856689) (lf 136354475212896)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 3482023) (lf 3288670247)) (node (lf 62126769446953) (lf 48934106587207) (lf 3244369) (lf 62126769446953)))) (node (node (node (lf 2617434119) (lf 8855301943827497320592) (lf 66526963769431) (lf 3457383)) (node (lf 1204243) (lf 106115288719529) (lf 62129454243881) (lf 117658213859356)) (node (lf 12953297041) (lf 118211393151111) (lf 136905641074869) (lf 12953297041)) (node (lf 96218878664843) (lf 62127843385361) (lf 3326245) (lf 96218878664843))) (node (node (lf 2885804043) (lf 7852171315) (lf 136903762043081) (lf 3391859)) (node (lf 954848893111279762) (lf 9150449853405299277976) (lf 1117020816129196200) (lf 123157516910646)) (node (lf 1482921) (lf 13490512009) (lf 136905573990584) (lf 1482921)) (node (lf 15906250925) (lf 132506252353681) (lf 3506487) (lf 15906250925))) (node (node (lf 112711552966797) (lf 31339772796967) (lf 15101305037) (lf 3359103)) (node (lf 118207768879251) (lf 106115557073053) (lf 1974385) (lf 136353267253326)) (node (lf 100616656707719) (lf 6241787981) (lf 8657969249) (lf 100616656707719)) (node (lf 96768768688270) (lf 7852499029) (lf 3195205) (lf 96768768688270))) (node (node (lf 81605370723237347941498886) (lf 31339772813337) (lf 15101305041) (lf 126453501706256)) (node (lf 1269787) (lf 178126521466952) (lf 132506990739632) (lf 1269787)) (node (lf 7046832169) (lf 113813078204559) (lf 3227913) (lf 7046832169)) (node (lf 97318524526737) (lf 12617996333166656897094) (lf 3359063) (lf 97318524526737)))) (node (node (node (lf 10134610055) (lf 3557187603) (lf 53332287332377) (lf 3309929)) (node (lf 5570224147) (lf 136901614297257) (lf 66528037642281) (lf 131951865233436)) (node (lf 15100747921) (lf 1035941177416278150) (lf 66528306077785) (lf 15100747921)) (node (lf 1417261) (lf 132505178595533) (lf 3359023) (lf 1417261))) (node (node (lf 9597722763) (lf 7852236853) (lf 136903762026649) (lf 3277173)) (node (lf 30238247673875) (lf 1414163271698956314) (lf 199018853187626) (lf 113262583201856)) (node (lf 30239724216359) (lf 14564270217) (lf 2007261) (lf 30239724216359)) (node (lf 8707709976289488486540) (lf 1728595) (lf 3440955) (lf 8707709976289488486540))) (node (node (lf 25839664226315) (lf 1396146674501730326) (lf 6510338135) (lf 3473791)) (node (lf 118209782145159) (lf 12684992669) (lf 70926084153393) (lf 131955757547606)) (node (lf 127005338427527) (lf 14832738507) (lf 3187075) (lf 127005338427527)) (node (lf 35737416622125) (lf 16443416787) (lf 3342661) (lf 35737416622125))) (node (node (lf 113811198713999) (lf 66524279136297) (lf 1892455) (lf 100065759117336)) (node (lf 10403070090) (lf 14228750536) (lf 6644457523) (lf 10403070090)) (node (lf 15637749927) (lf 113813011087502) (lf 3227925) (lf 15637749927)) (node (lf 106114751783057) (lf 119311441748167) (lf 3195229) (lf 106114751783057))))) (node (node (node (node (lf 1204363) (lf 132503030833297) (lf 118761685926038) (lf 3440993)) (node (lf 927837190347636870) (lf 35737953443865) (lf 128108608413863) (lf 123155503644696)) (node (lf 1288081172219478030) (lf 56630687883271) (lf 2007157) (lf 1288081172219478030)) (node (lf 15637749897) (lf 53331750412305) (lf 3473695) (lf 15637749897))) (node (node (lf 13356032135) (lf 417811) (lf 66526426767385) (lf 3178861)) (node (lf 14161207443) (lf 106115288604825) (lf 132506789404873) (lf 123156980039726)) (node (lf 123158188490904) (lf 5973352521) (lf 13872528070710125068344) (lf 123158188490904)) (node (lf 7315267629) (lf 132506252353743) (lf 3522863) (lf 7315267629))) (node (node (lf 13624270987) (lf 16443154611) (lf 9150562459341049888920) (lf 3424633)) (node (lf 3691175955) (lf 1548349) (lf 7584194605) (lf 131954281152576)) (node (lf 56628003266567) (lf 1486230763086635018) (lf 16443482301) (lf 56628003266567)) (node (lf 1360113478899417102) (lf 118211795902611) (lf 3375425) (lf 1360113478899417102))) (node (node (lf 3154239499) (lf 101167352135846) (lf 778319) (lf 95667175669776)) (node (lf 10330573028832560988180) (lf 1441222253865304120) (lf 13577380161132188794928) (lf 2031736)) (node (lf 1035927981128999046) (lf 8707854109071898132620) (lf 3350935) (lf 1035927981128999046)) (node (lf 62125695688721) (lf 16443416725) (lf 3457359) (lf 62125695688721)))) (node (node (node (lf 1543626759) (lf 132504104607889) (lf 1777753) (lf 3359079)) (node (lf 14026940553) (lf 106115288719541) (lf 1908841) (lf 100066027552796)) (node (lf 10537345169) (lf 113812943986823) (lf 1675405039931916340) (lf 10537345169)) (node (lf 3154468875) (lf 62127843418129) (lf 3195173) (lf 3154468875))) (node (node (lf 1138699) (lf 1482805) (lf 123709622509769) (lf 3375473)) (node (lf 10182981059645553156114) (lf 7084382990303170461848) (lf 136905372803273) (lf 113261912113206)) (node (lf 434217) (lf 14027399367) (lf 136904835801273) (lf 434217)) (node (lf 15906218155) (lf 132505178579089) (lf 3408183) (lf 15906218155))) (node (node (lf 9887797121271134789642) (lf 16443220149) (lf 53332555702301) (lf 3187075)) (node (lf 5838921751) (lf 4094074909) (lf 132507057627309) (lf 123159127523406)) (node (lf 10847144912192706764806) (lf 6241755211) (lf 8658034801) (lf 10847144912192706764806)) (node (lf 97318524510351) (lf 6241820755) (lf 3522881) (lf 97318524510351))) (node (node (lf 5301723143) (lf 100617260679318) (lf 12987084341976450695248) (lf 117657408552976)) (node (lf 14563877013) (lf 12953559217) (lf 132507057660081) (lf 131956831289446)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 3514795) (lf 3825541159)) (node (lf 62126769446929) (lf 48934106587159) (lf 3162451) (lf 62126769446929)))) (node (node (node (lf 4765048839) (lf 8855301943827497287824) (lf 53332287348761) (lf 3506535)) (node (lf 1812111379) (lf 106115288719513) (lf 66527500755017) (lf 1277980)) (node (lf 15100780689) (lf 127007486173319) (lf 16443416757) (lf 15100780689)) (node (lf 11678351531) (lf 62128917192721) (lf 3162407) (lf 11678351531))) (node (node (lf 5033287691) (lf 4094107701) (lf 119311441666201) (lf 3424627)) (node (lf 954862087519248530) (lf 4094058539) (lf 1117024664621220008) (lf 126456051843126)) (node (lf 1482925) (lf 14564335817) (lf 1121530463204868280) (lf 1482925)) (node (lf 12684992653) (lf 8855446076609906966728) (lf 3522871) (lf 12684992653))) (node (node (lf 918820095555379338) (lf 31339772698647) (lf 15101304989) (lf 3383707)) (node (lf 100615582834823) (lf 12953559213) (lf 70926084186217) (lf 1753174)) (node (lf 127005875314855) (lf 7315529805) (lf 8657969217) (lf 127005875314855)) (node (lf 96768768655502) (lf 6241820693) (lf 3227973) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 35737953558569) (lf 15101272273) (lf 131951059927056)) (node (lf 237595) (lf 1679561) (lf 132506990543024) (lf 237595)) (node (lf 7046897705) (lf 114363102478534) (lf 3244301) (lf 7046897705)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 3424599) (lf 132503030849709)))) (node (node (node (lf 11208351879) (lf 434227) (lf 66526426865689) (lf 3342697)) (node (lf 5570256915) (lf 136901614297241) (lf 13282160193960348811304) (lf 136349911810076)) (node (lf 15101075609) (lf 1035945575462789254) (lf 66528306077753) (lf 15101075609)) (node (lf 3288703019) (lf 114912858316945) (lf 3408175) (lf 3288703019))) (node (node (lf 11476770955) (lf 93091568025198314593337364) (lf 136904298930377) (lf 3309941)) (node (lf 1677910023) (lf 172627352502314) (lf 199018852991018) (lf 117660629778496)) (node (lf 56628003282983) (lf 15638012041) (lf 2007229) (lf 56628003282983)) (node (lf 1433647) (lf 5839167571) (lf 3473723) (lf 1433647))) (node (node (lf 1140973575) (lf 1396146124410372118) (lf 6510338127) (lf 3506559)) (node (lf 819738705199775878) (lf 1581121) (lf 62129454063665) (lf 136353804124246)) (node (lf 127005875298439) (lf 15906480331) (lf 3195139) (lf 127005875298439)) (node (lf 26941189365777) (lf 14295916693) (lf 3211591) (lf 26941189365777))) (node (node (lf 113811198697611) (lf 66524279136281) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 1286173) (lf 1630279) (lf 203417436569682) (lf 1286173)) (node (lf 12416589993) (lf 1712209) (lf 3490073) (lf 12416589993)) (node (lf 132504104607919) (lf 119311441748119) (lf 3244381) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd633981e70d4d 0x1a860f381ef0d41 0x1a8433381e50cd5 0xe1422f836a8d43) (w 0x1be619b82fc8def 0x1bee1be832f06f1 0x160237ec6570c1d 0x1bfe2e385818cae)) (q (w 0x1c0630986490b41 0x12443764703838a 0x109434447058dd2 0x1c2632b85c68e0f) (w 0x1a2a385c6ff05d1 0x1c3637986eb084a 0x1ba22e7c5710b9d 0x1732383c6f10e0e))) (q (q (w 0x17362c482eb0ade 0x1724387c6490c8d 0x1c4617585250b93 0x167221bc43705f9) (w 0x1924303459d8cae 0x181e29384710c8e 0x148a323c46108e1 0x160430247138922)) (q (w 0x153238ac647021a 0x19122b9c5730caa 0x195c32a47178cae 0x1c6e2a686050e33) (w 0x1bf4322471d88e2 0x1244389847f0e3f 0x16e632b85b88e43 0x4c42ed86030b25)))) (q (q (q (w 0x15b430a472385ea 0x19d2393c4850e4b 0x1c64322472980c2 0x1cae389854d0e33) (w 0x12da38bc7170b59 0x741bd472d82fa 0x1cc61ad86f88e5f 0x195c317473386f6)) (q (w 0xbf239bc6550e6b 0x162a1cfc39f074a 0x1cee08587398ae2 0x7122bdc60b0af5) (w 0x794175473d828a 0x197e32f854c8e7f 0x162c2a685710cc1 0x168c31985868b17))) (q (q (w 0x1d0e166869c8e83 0x1a5a3a2c2ff06f5 0x1d261738747859a 0x11c23a5c0b904d1) (w 0x1ccc1be474d872e 0x1bbc0ab86b88e67 0x1d4623086e08e9f 0x13a23a9c191038d)) (q (w 0xbac23887558a42 0x1d5e2e386050c5e 0x1d6636b83130dc5 0x12d23adc27b04b1) (w 0xdda3aec333090e 0xcdc205475f8692 0xc440b24761865e 0x1cd43074763804e))))) (q (q (q (q (w 0x1d04085460f89c6 0x16e62dc85c68ecb 0x1d9e08881130d85 0x15f23b4c4a509e9) (w 0x56c245457d8c86 0x1db621c85388ed7 0x1bfe17486ff0219 0x179a304c60b0c11)) (q (w 0x182c2f445e78c66 0x16c23b7c5a50bd3 0x194c2dd456b8ad6 0x1b023b8c5830b63) (w 0xdda3b9c6e10ab2 0x196c2a647758626 0x115422982fc8cb7 0x10de21684368eef))) (q (q (w 0x1ab23bcc56d0b45 0xe6c17e477b84ba 0x16b632b85ac8efb 0x17da3bfc56f0b69) (w 0xfe42c285f78c92 0x17d632b85f48f03 0x97a3c1c56b0b09 0x19723bfc5890efe)) (q (w 0x1e162a685a30c66 0x7522d3c5710b4d 0x56c1374787832a 0x17d62fa86048f13) (w 0x14d23c5c56f0b11 0x9ec376478d8872 0x16923c7c6b50d86 0x15be2c481c90ade)))) (q (q (q (w 0x16522c4c5d305e9 0xbca2b3c1310ace 0x195c2f1459583fe 0xeb423c45e38c0a) (w 0x1444257877705fa 0xdea3c8c5350a72 0xec43bb47938626 0x153c2ab86c88f2b)) (q (w 0x1e662f385868f2f 0x1554376479b86de 0x1544364479d8a9e 0x154c376479f8d86) (w 0x1aea3cfc79f0ab2 0x4323d0c6b50aa2 0x168e2d1856d0b0e 0xdec1bb80470105))) (q (q (w 0x1e963c0810c8f47 0x7623d3c4650dad 0xc7c02687a982b6 0x1eae03f837b06f2) (w 0x153417487090ca9 0x1eb6166869a8e13 0x4323d7c4910905 0x91405b45cd8b9a)) (q (w 0x9162d181c8816f 0x168e22d82dd0205 0x10b43d8c3c7080d 0x13d419c84b4885b) (w 0x91c11547b389ee 0x5440fc81d68f6b 0x1ee607b869a8f6f 0x1bca3ddc58b0219)))))) (q (q (q (q (q (w 0x1e763ce86eb0aa2 0x1ef619b833b09f1 0xdf419b835b0775 0x15b431847bf86f6) (w 0xbe417d83ba8f83 0x1f1632b86208f87 0xbaa3e3c31706f5 0x192431b47c983c6)) (q (w 0x188639a86208c6f 0x84231cc5710c71 0x5ec0b1473582fe 0x1acc0a286e282c7) (w 0x1f3632285288f97 0x16343e7c64f0ab5 0x149a3e8c1310002 0x194c31a47d38a12))) (q (q (w 0x1f5e0c881ca8fab 0x156e2ae855b0001 0xdea2aec32f063d 0x15741bc47d9804a) (w 0x6ac0cc455d86fa 0x1f76329859e8fb7 0x9ec34647df8b76 0x64435547e184f2)) (q (w 0x1f8e1d182fc8d57 0x12122b8c5710b85 0x15b42d945c3828a 0x1f9e24885288fcb) (w 0x15b6318856d0b95 0x172e248839709d1 0x18d2318c3e30a31 0x18cc31246358fba)))) (q (q (q (w 0x6b40d881d48c4b 0x1fa60bc81d48c67 0x121412c87e50c29 0x1f9611282c08c2b) (w 0x16bc3f5c6530c45 0x4b61d5812c8fdb 0xdea3f7c29505e5 0x13bc26947f18746)) (q (w 0xb1c2dd82c289df 0x15c415f45698ad2 0x1fd625384f28fe7 0x17ba311c7dd0c45) (w 0x123c23f45ef8c9e 0x178632785e08fbb 0x75a3fbc3a708f1 0x78c33b47f983b6))) (q (q (w 0x6fc0f286a98d52 0x1aa635086a88ff7 0x1b223f3c54b0fcd 0xc2c20547fd84fe) (w 0x9342a447ff885e 0x184e32486129003 0x19260b2817b04d1 0xbf2401c31306f9)) (q (w 0x18e4282480587c2 0xcc420346398b6e 0x13dc0c084b4900f 0x10bc17e480989e6) (w 0xc54206480b8852 0x203e21f82fc901b 0xad2408c21904dd 0x1c7c24042b58266))))) (q (q (q (q (w 0x1fe4274471f8fce 0x85c09982148ff3 0x85e23d86c4842b 0x12ca409c17f055d) (w 0x20562988535030a 0xdda40bc3a10ef9 0x19241374819874e 0x43e785d28c93)) (q (w 0x88c3e845d385ea 0xec417e421b8436 0x1f3e24785328447 0x14d240dc3310635) (w 0x103240ec531030a 0x30c0844807900e 0x1c64293481f88ca 0x1c6c23647198a9a))) (q (q (w 0x20863b882c28e37 0x432411c0f7103e 0x148a412c25b0f06 0xcd401648278a0e) (w 0x60e0c188298036 0x11c2415c4a509f1 0x13e22fac3f90bea 0x14a40ed882d891e)) (q (w 0x203a417c28b05d6 0xeb4111480f8876 0x240ca81388447 0x422418c15d02a6) (w 0xc4c206483381ee 0x1fa63f481d8906b 0x20de1bd801f0f45 0x4223c1c78304b5)))) (q (q (q (w 0x20e606787818f02 0x20ee0ab84a90915 0x59241ec38308e1 0x19642a6483f82f2) (w 0x55414d826c8cb3 0x17762ee82f48537 0x14c2307c60f08fd 0x3142fa484189d6)) (q (w 0x195c302846e8beb 0x17e232ac54d0caa 0x15c433045f98c16 0x1c6a32bc54d058a) (w 0x17442db48438896 0x153412d86610b6f 0x101401284068ba3 0xde40108376908b))) (q (q (w 0x212600e837c908f 0x1012425c3a7108d 0x11ba426c845063a 0x211c18f484f870a) (w 0x10c423c485186ee 0x9a4011816490a7 0x33c084485584ce 0x2166420847890af)) (q (w 0x11fa39bc7370a99 0x29c134485b8922 0x122c0bd853890bb 0x55c245485f895a) (w 0xbd2431c4ad10c3 0x9c18d45d78bae 0x1232432c4890916 0x1cb42464317862e))))))) (q (q (q (q (q (q (w 0x194c32c472d8912 0x219e16185bb8b76 0xdea434c4a50a61 0x5f4259486b803e) (w 0x176e2ed82f490db 0x96a437c4311099 0x16ec1604871819e 0x21ce16382f28b77)) (q (w 0x101237bc3030ded 0x129427948758626 0x21e6031810a90ef 0x42a43dc2ff06dd) (w 0x14d23cdc0630f36 0x28c05b487d8532 0x1aa616f86a8816f 0x10b2389c54f0e25))) (q (q (w 0x1542d140d581aa 0xa6e06b829a80ab 0x1c82216c5550e99 0x119c3cd45a38a9e) (w 0x17d620b85f48e43 0x23a6c5530ead 0x159400045638ac6 0x157e2af80008acb)) (q (w 0x4c2000c5610001 0x163c09845618b1a 0x163e2c881308b1b 0x8fa098c5930261) (w 0x175417a423f8b56 0xbd62ec82f48b23 0x15322c9c6610a99 0x194c11f454d8cba)))) (q (q (q (w 0x15fe305857e847f 0x17f22cbc64f0b2d 0x19442af45ab8ca2 0x1636328858c8abf) (w 0x15d22c8c6510b21 0x190c00045758c86 0x175632185d68003 0xbd22c7c62d0b1d)) (q (w 0x180c2b142f58c5a 0x175e30185da8ac7 0x1d722b2c5c50ac9 0xd8c27745c582fa) (w 0x1766232885689df 0xb9a2edc0030f55 0xd9427b45fd859a 0x125c24c87228c07))) (q (q (w 0x1405386488c17 0x190e2b985c68c5b 0xd2a327c4cb1011 0xdec1bb8651808e) (w 0x1976312854c8ca7 0x334330c0c90ac9 0x190c1754757821a 0x1e6e05383c88ebb)) (q (w 0x123c17585c90a51 0x1eae27b84f303b6 0x42a42bc58b0211 0x9c4439487f80b2) (w 0x22060bc826690e7 0x220e15182a90271 0x11c001831f06f5 0x2144443c34b110b))))) (q (q (q (q (w 0x76c13882f29113 0x223605c840a9117 0x18723a5c2190e95 0x1f5427f488f8bae) (w 0x163430d849e9123 0xfe402c87448c37 0xbac2b684e88e8b 0x224e14c85388adb)) (q (w 0x1032316c0ab0c59 0x116c17e48958042 0x159c315445988b2 0x101405383ca88b7) (w 0x129c24448978816 0x226e18884889133 0x2276199832f09e5 0x227e27b833909e9))) (q (q (w 0xdae1aa834f06d5 0x17fe2ea85ff08a1 0x102a450c3850e39 0x12ea451c47f05fe) (w 0x187a452c359069e 0x2dc07948a78ace 0x1234199848a816f 0xc6618c840a9153)) (q (w 0x1eea455c5c705d5 0xc4444b48ad8186 0xa64179431185f2 0x12240138160915f) (w 0x90411548b18916 0x1cc2459c26f04da 0x3241fd473187b2 0x12bc17e48b58786)))) (q (q (q (w 0x10d421582fc916f 0x22ee25584889173 0x219244dc4ab1135 0xbf245ec4890662) (w 0x1be221ec443087a 0x14ca221c3e106c2 0x13fa37cc5130526 0x14e245fc65b0c6e)) (q (w 0x30408448c1853a 0x231618984889187 0x231e1bb833110a1 0xbfc464c47b08fd) (w 0x7c42c685a89197 0xc54397840a83e3 0xbe428888148b53 0x12c425281648e5f))) (q (q (w 0x141411a850e919b 0x144417e423589fe 0x233e01987d089ff 0xc7c012801b01e5) (w 0xbe418588968037 0x234e2c885de91a3 0xb5c46ac2d30271 0x7a40f6856691af)) (q (w 0x12640a0848091b3 0x236e067810c8283 0x139246ec01f02c1 0x14cc179848f03b6) (w 0x20161ae880491bf 0x13e23f1c39d0fc5 0x19441bd48e182fe 0x194a328c3130eea)))))) (q (q (q (q (q (w 0x239617b88e38616 0xc5a473c1930981 0xf641e5431782be 0x102c053887491d3) (w 0xcec39648eb8626 0xab429c48ed8912 0xc3445d48ef895a 0x22ee0bc8160861b)) (q (w 0x134a478c36305f9 0x124427448f385f6 0x23de10c826691eb 0x23e617b83310ca5) (w 0x12bc47dc54109e5 0x14cc27682f291fb 0x14ec26685431106 0x2406289853491ff))) (q (q (w 0x13ca412c0c11049 0x203a1b2c2fd06ca 0xaa429c49038736 0x241e2b1863e920b) (w 0xbca484c52b09e5 0x29c004490b83b6 0xc54205490d8046 0x244614586ba921f)) (q (w 0x75243dc87b0815 0xf6439949138312 0x245640683150816 0x245e07c80fb0ac9) (w 0x24660ee81e10ac1 0x246e164828105cd 0x24760ee81e10261 0x22ee00f81d11175)))) (q (q (q (w 0x75248fc20103a9 0x1fc1be492183ee 0x24961ec83c89247 0x249e3f4816703b1) (w 0x1f6e0eb87db03b1 0x1e92494c19903a5 0xf643cd47a58186 0x24ae1ad834a8f37)) (q (w 0x59a2f1c5e306d9 0x54c0e9492d82fa 0x24c60d884f6925f 0x1202499c3dd0a31) (w 0x243420549358c26 0x89412d490d880a 0x4cc0fb87b2926f 0x24ee27881d49273))) (q (q (w 0x203449ec8e90815 0x294004493f862a 0x24ae495837a9283 0x1cc61bd87310815) (w 0x103420383310639 0x6860d087d09287 0x5824a2c15b04d9 0x586244848d02fa)) (q (w 0xb0a4a3c1910389 0xeac33949498fbe 0x252e0f281e30dd6 0x12fa3efc7df057d) (w 0xc4c24644bf8c46 0x58618981608c47 0x4d40bd822b04d1 0x1f424a6c8b302ca))))) (q (q (q (q (w 0xc224a7c147027e 0x169c0e248d391a6 0x254e112825892a3 0xc4c40187311069) (w 0xcec199840a8e63 0x92417682ae906b 0x72a4aac535103a 0x8424647df8fbe)) (q (w 0x11242034957803e 0xbdc3b088e292b3 0xafc09d88f68ec3 0x238e2d38571038a) (w 0x1fc247bc1450dd1 0x129424547f1861e 0x257609d81c492b7 0x2042416c37f1059))) (q (q (w 0xd741a5495f8276 0x258e199831e92c3 0x14024b2c331063d 0x12bc279496788f6) (w 0x1cc030866c92d3 0x25b6181836e92d7 0x1eea4b7c38909d1 0x23dc35a497180e6)) (q (w 0xe142f1847091ef 0x3dc34945e38aaa 0x25d607b869c92e7 0x1af23f9c7f30b25) (w 0x7cc09c497780e6 0x22a418d497983f2 0x1b1418186be8637 0x5fc0bd81d292f7)))) (q (q (q (w 0x25fe1ed83c892fb 0x1b4a4c0c4cd1271 0x7624c1c387072e 0x109433d498582b2) (w 0x109434249878d3e 0x20d425a49898dce 0x263611184f89317 0x25624c7c2f103ad)) (q (w 0x256617b82fb0796 0x75a4c8c47b0d6d 0x75a0aec95702ba 0x21b24c9c01d0046) (w 0x265629985350676 0x25f40eb80450331 0x25f60bf817b0266 0x7944cbc49109c9))) (q (q (w 0x1d442ac871a9333 0x12c4470499b88d2 0x2676111847891c3 0x21663bb88590a91) (w 0x144c2a482490a65 0xece1d982fc933f 0x12da4d0c3dd102d 0x268e29781850676)) (q (w 0x122a4d2c1910979 0xd7432949a7895a 0x15224d4c851063e 0x99a4d5c45905ba) (w 0x1c9c2a649ad8532 0xce425b472788f6 0x105420c8686935f 0x1a3420b86ec9363)))))))) (q (q (q (q (q (q (q (w 0x109434149b39362 0x2ac11549b58db2 0x24ec25949b7848e 0xbec1dc493b8672) (w 0x26d436f43b985f2 0x105c36549b39366 0x91c13349b98d02 0x101c4db82689377)) (q (w 0x21324dec29910fa 0xbca4dfc4050666 0x74a4e0c1f305ae 0x29411549c3808a) (w 0x15224e2c26d04ce 0xbec22989c789a6 0x270e4e181d69393 0x272e1d383b512d5))) (q (q (w 0x27360c0817d03ad 0x273e4b1893b06f5 0x274617b834b0df5 0x274e20785391365) (w 0x1e9a4eac2050271 0x6d427749d787d6 0x1e6e1ff879a89df 0x25a24d8c9b11369)) (q (w 0x119c43c49b58746 0x22d623288b490f3 0x236a47cc33711f1 0x155442748db88ca) (w 0x26662a78998909f 0x17d24ecc55905cd 0x153c39545f588ba 0x1e9623287a48e57)))) (q (q (q (w 0x1eaa3abc4650ead 0x154c41747ab8aa6 0x276e21a88d0905f 0x17d2427c45f109d) (w 0x117c2f145f58ab2 0x273e3f489ce8bc7 0x1d24eec1af09a5 0x225203ac0010af2)) (q (w 0x5644594579803a 0x277e0d48722912b 0x1c8a4f0c47b0901 0x121c49649e3898a) (w 0xb4c17949e5804e 0x4e44f4c28f13cf 0x27b60d7819893d7 0x270c4f649ef809a))) (q (q (w 0xa3c17949ed83a6 0xa54147813893e3 0x8ac002816493e7 0x150c27a49f5938a) (w 0x27e61b9848c93ef 0x1eca4fdc31d0815 0x9b24fec15b02a2 0x56c4ca49ff803a)) (q (w 0xc7e4e8831e9403 0x2652501c04d0ab9 0x9b2502c53f02ae 0x22a425b4a079402) (w 0x16640a544b78916 0x229e45384a09413 0x1b3a505c4a50a65 0x99a506c6730712))))) (q (q (q (q (w 0x8a41334a0f9282 0xc6e18d848c9423 0xb2509c3dd080d 0x10ac43e4a15867e) (w 0x1fbe10587ee942f 0x84a50cc0d904d1 0x5f44e24a1b8242 0x15e02b81bc943b)) (q (w 0xbca0dec15b096d 0x149250fc2a903f2 0x941364a218922 0x289620080e09447) (w 0x289e28883e10a69 0x14e24ffc01f13fd 0x382514c339066e 0x2822515c4310882))) (q (q (w 0x36c1344a2d8b1a 0x1140268378945f 0x1b440a286ae9463 0x28d610582f29467) (w 0x120251bc4ed0a65 0x11ec0c881450e06 0x2d2381c6e30d66 0x1a92077c25101de)) (q (w 0x233450847038e06 0x492466c0050272 0x1a5a51cc26d01ae 0x28f60858a3b81ee) (w 0x28e409d896b0ade 0x1d4410781db108e 0x76c38188cd0012 0x201425284f1091e)))) (q (q (q (w 0x81429984af08b2 0x14d423986a5146a 0x15be2ca82f30a92 0x1c0e4a680ed0249) (w 0x4e4381822d01dd 0x11642b78003000e 0x14d425784a508e6 0x8142a48a270a66)) (q (w 0x165451a82f3041e 0x64425f875281df 0xbcc51b80ee897f 0x15be25288b081df) (w 0x18d628086350389 0x28d4077851313a9 0x169c3a940ef85e6 0x233616b81388e07))) (q (q (w 0xafa4eac8d701dd 0x28d62d88a278322 0x14ca51bca3d0b06 0x3bc2588a398a7e) (w 0x11ec37140ef93aa 0x28fe17680ee93ab 0x14b4257852f10b1 0x290e17884f49483)) (q (w 0x28fe0778a3f1482 0x14c428885451339 0x290651f84cb101e 0x14b425782ed10b1) (w 0x28fc265880f1482 0x133409c485981de 0x26943f68258947f 0x1fb6112847b028a)))))) (q (q (q (q (q (w 0x128c1a883d1111d 0x1414280832502ea 0x71424084850982 0x1de423d81910fda) (w 0x1f542d986250e4a 0x51411282590b5e 0x16ce44180ee8b5f 0x26ac0eb808d0249)) (q (w 0x270a441c00502ce 0x11aa447c00902ce 0x1b842da84170c12 0x1d4436b80c5126e) (w 0xf6c42286850d66 0xdfc44f888f05fa 0x220c27b83610896 0x129429785490d4a))) (q (q (w 0x13d444f84f70a5a 0xaa4155829904e2 0xb5c102885901de 0x15a062c8ff0b66) (w 0x30434140578336 0x16bc371419b819e 0x13d425284d50d66 0x3bc14c82710a36)) (q (w 0x31447f85b3040a 0x3be2a88654818b 0x11ae35d85af0de1 0x1fb44d287a10cb9) (w 0x1aca2d9c47b0ea2 0x22c432ec6e30fda 0x1a941388139051e 0x220e2a8871c90b3)))) (q (q (q (w 0x19f22d9c5b30dd1 0x16bc35d47ed8fda 0x1fb638387ed084a 0x16cc3f6888308d5) (w 0xa9c14a817b0916 0x9c426a86a510b2 0x220c37342a78ea2 0x16dc2c9446b8ea2)) (q (w 0x1544212867d12a6 0x1d44138846b0dce 0x6640ea446b8276 0x1b822d9c003003e) (w 0x27b409c82a108d6 0x130c15389f312fa 0xa9e233836e8543 0xdbe33886cd00c6))) (q (q (w 0x16dc235c9530d65 0x4ec17f836f0bd6 0xdbe138848b0912 0x5ec0b185b302cd) (w 0x19f406186b082c7 0x1974352419b8336 0x9c41b7816313da 0xed41d3837f0986)) (q (w 0x13e41bf82a113e6 0x31452184cd05e2 0x58c4fb82f282c7 0x254c28f84808543) (w 0x1f542b586130a02 0x5140e2859f0b42 0x1b8c0c8822508f6 0xdb21b7c6b30dce))))) (q (q (q (q (w 0x1a9228fc1c70ede 0x314458865d86de 0xa840ff820b03b6 0x231410c88548d63) (w 0x119c07b86cd058a 0x46451e86970f4e 0x167c2d285b10f16 0x19c40c880610ea6)) (q (w 0x82c0ed81630d4a 0x1b8415081ff041e 0x25442c941638d62 0x1aec0a286f08d63) (w 0x18438185928edf 0x1d4433886e70aa2 0x27c282470388d2 0x58c38186a48fdb))) (q (q (w 0xa840ed820f03fe 0x3dc4614163818a 0x21660f282e88e07 0x223e0b782390261) (w 0x1e7a461c4ad1209 0x1cc12248ff8a26 0x2546039810c920b 0x27de3fd86a10d8d)) (q (w 0x29062ab85530de5 0xad23aec27b0eb9 0x18408542b5826e 0x276614589d89487) (w 0x9b241ec4211079 0x126c2ee4a4581ae 0x71c008814e8937 0x540a64a47838a)))) (q (q (q (w 0x122c4e684b69493 0x15842cb8a46939b 0x1f1e03d87c6948f 0x292e2b085970299) (w 0x293615b84db0979 0x752527c6250979 0x2043ed4a5180fe 0x295607d855a94a7)) (q (w 0x269a52bc4410a69 0xed427b49a782a6 0x296e0f7896e94b3 0x19ba52ec13b04bd) (w 0x16448945cb8b96 0x297e15185349227 0x24b2530c0cb0ab5 0x205c23c492d803e))) (q (q (w 0x29961e8850e94c7 0x1c62533c5970ac1 0x23f2534c7511366 0x23f63bb84530446) (w 0x21e2535c54f1441 0x144c52f458b8b16 0x121419284a294bf 0x41412f44a38902)) (q (w 0x3e452a4a6d8396 0x2982537c56114ab 0x6443f94a61818e 0x29c628887e28fe7) (w 0x29962808a650a09 0x29ce03680670ac5 0x71a53ac3a709f1 0x2fc48b4a778e82))))))) (q (q (q (q (q (q (w 0x13e426788b694f3 0xebc1d944cf89ee 0x250245bc4cf0767 0x251413389c31326) (w 0xdfc38e4a7b82b6 0x270c4944a7d905e 0x12cc19d85349253 0x218253fc6f90a26)) (q (w 0x116c2644861830a 0x2a061a884c888b7 0x1322541c1e50e11 0x2a162b383510c56) (w 0x2992543c9a50982 0x1fac2604a898c82 0x99a545c47b0cb2 0x2472546c2430492))) (q (q (w 0x123c465491d94e6 0x29ce0a889c49197 0x25760c8895d0915 0x1d4a547c0b904d9) (w 0x15da4a4c1911292 0x1d040e540018002 0x75c3524577821a 0x76c02c813b0386)) (q (w 0x33c3c185d88e83 0x1fa603f87e88f07 0x158237fc0610dfd 0x6c43b44a9184e6) (w 0x78c37f41b98372 0xae19f802a8dff 0x260c33683850ced 0xe5c20a86f2867f)))) (q (q (q (w 0x14d24c1c46f08da 0x18c3dd4a938a8e 0x2a5e1c386cc952b 0x14cc1f0833b0889) (w 0x83427c4a998a6a 0x19f254dc3ab0962 0x19fa488c7e11222 0x9b23f0c7e10ffa)) (q (w 0x30c4a847fd81c2 0x144c152853492a3 0x1cde39b84e8953b 0x19a254fc1791161) (w 0x1772550c67904f6 0x2712227c44f089a 0x129429c4aa382ae 0x1b5c06786b2954b))) (q (q (w 0x2aa6321873e954f 0x1d72555c5110a69 0x2a0a556c55303ca 0x8942dd4a838aae) (w 0x9ec20a8528955f 0x1f7429c4ab18ab2 0x1abc13d86d48fbb 0x2ad61df85d29567)) (q (w 0x4e255bc4cb10ed 0x5144f04ab98356 0x36405b8a189577 0x4d409b8212816f) (w 0x1f7e0c887de957b 0x2afe36981e70cd9 0x28f2560c0f710f1 0x1992561c65f0f16))))) (q (q (q (q (w 0x2b164ba81e701ee 0xbca563c96b1585 0x83c0924ac9840a 0x109436a4acb85e6) (w 0xa4c4804acd8d02 0x1a044b9881e959f 0x2b4e061883295a3 0x2b5640f80610cc5)) (q (w 0x290c3374ad78216 0x2a3654689c49487 0x1d1256cc16d029d 0x1d1632d87bb0bee) (w 0xdfc3a24adb8186 0xcfc38a47458e3a 0x25cc42b4add92d6 0xc0c3d24adf92e2))) (q (q (w 0x2b8e4b886cc95c3 0x105c3a24ae58186 0x250a572cae50186 0x2b9e136840d004e) (w 0x434084807312e5 0x14cc21a84b295d3 0x40a21ac29910fa 0x2bae16a82f30366)) (q (w 0x80c04981b705e5 0x2bae5758124836f 0x2bb6202852b0911 0x2bbe13084030919) (w 0x19443ba835f09ed 0x2bce476840a95e3 0x14e16a80530205 0x1b9457ac1e70ce1)))) (q (q (q (w 0x15c41628105038e 0x102a57bc1910b4e 0x60e0168183067a 0x43457cc0610ce1) (w 0x49416889f095f7 0x1ac257ec1370426 0xedc0db4aff8322 0x1d8c22482fb0272)) (q (w 0x21c20684071052 0x9a411580070156 0x6de03985e2810f 0x1cb22f1c31315e5) (w 0x1d8e18988ed0622 0x20a6459815f0011 0x169c0e580390215 0x19c32f85930f16))) (q (q (w 0x22cc013894c91db 0x4d45514af38c5a 0x1cc1c287149547 0x12da38ac6dd0d96) (w 0xa545514b0184c2 0x21d41ee88969607 0xc4c2054b058626 0x2b2616b8ac8960f)) (q (w 0x11b422588270a91 0x16142c0870f0c0a 0xbcc08a84ed15f6 0x58c24784691596) (w 0x31456486e711aa 0x314373446d9606 0x1f362b987cc904f 0x11b4584c271104e)))))) (q (q (q (q (q (w 0x11b60b1848f0172 0x2b2c27684590a91 0x4e416989f1048e 0x58c2538ac904d2) (w 0x58c247846d1612 0x2bea236c4691606 0x8ac16989f1041e 0x13e2565c0b9014a)) (q (w 0x2154133820b02fa 0x4bc0574b09837e 0x17b42ba857d0052 0xf5c08080970732) (w 0x9c407480e70656 0x1840368acb1612 0x2e44b888570f76 0x1e2c2bf835509aa))) (q (q (w 0x58a014c37f0cbe 0x91c2a480af89da 0xa82080c2d313e2 0x140b2820b02fa) (w 0x9a413681010456 0x209c24787cc8203 0xa4080827102c6 0x11b438d871d0896)) (q (w 0x2622014c0e5037e 0xa60728029018a 0x40637283850d99 0x4be08680730d99) (w 0x166c0e58ad9038d 0xd1430685630b4e 0x1cc1c281b708e2 0x1b2c05d80bf0322)))) (q (q (q (w 0x1cea0dbc6dd0e2a 0x14c07ac60d01ea 0xcfc092896b08e2 0xcc4224405388d2) (w 0x1f32150c407081a 0x5e4179432b8922 0x11c21ccc26710aa 0x2ba42c086050202)) (q (w 0x2e41ebcadd022a 0x1e6c55544498052 0x45405a446d8796 0x15d61698afd04a2) (w 0x22ba2bec3130e65 0x16412281db119a 0x2bb421585750afa 0x4ec131846d10ea))) (q (q (w 0x1b5c18980db0c46 0x2a8c0df80b908d2 0x11b43b186d688db 0xa6414a8b0088db) (w 0x2b94072844908da 0x285c1e544498052 0x492236c0ab136e 0x28c45780550406)) (q (w 0x8ac09c853f0152 0x22e424386f90a66 0x2a8c2368407081a 0x6dc02ac26d04d2) (w 0x2b94072846904a6 0x28e224802908fa 0x15d636e88a10d95 0xb4c26983db0a91))))) (q (q (q (q (w 0x8ac4ac83cb026e 0x271a269c0ab136e 0x2baa2f6c13705a6 0x8ac09c80870152) (w 0xf8c1f283e10bda 0x2a8c20382a105f6 0x134c136815f04d2 0x11a40df82690146)) (q (w 0x11f40db844901ca 0x21e1298ae50052 0x28e1fe89a30911 0x45404980591585) (w 0x6ec0da80530153 0xf6c09c82d70a92 0x25641e583b707be 0x1522029c4691052))) (q (q (w 0xf1c17e84d11086 0x24cc09c82d700a6 0x60c14780a30622 0xa5414c84b702be) (w 0x11c407a810280a7 0x2a419f812512d6 0xedc2a481bb036a 0x18c417d83e507c2)) (q (w 0x101c20682a10662 0x60c09c82d700a6 0xa3c23484b702be 0x6dc04382950532) (w 0xa457280e504a6 0x1b5a029c44908fa 0x242c57f405580aa 0x2a8c136813b11ae)))) (q (q (q (w 0x1c7426f87cc810f 0x4ec36e86df15fe 0xa6414a84b70bc6 0x1124029808704e2) (w 0x26e2029c02915ca 0x22bc44b81db120a 0x14fc05c813b090e 0x144c2888055138a)) (q (w 0x103c23488930a6a 0x43453c810a80ab 0x16941a1878b0bba 0xbcc0ed87530a3e) (w 0x235c3558073070a 0x2a8c02a870d159a 0x10740df80e508d2 0x262202ac4250846))) (q (q (w 0x15607280550532 0x21e29a8b050dad 0x21c051c7631365 0xa640514087881e) (w 0x11a40298055010e 0x14e0148ae501ca 0x2e4134846d15cd 0x134c573405587ae)) (q (w 0x15457180b904d2 0x1244368405588d2 0x28f437287cd00e6 0x1e2c19f81150dce) (w 0x9c414c865f0e3a 0x8aa02ac57500aa 0x5f40b28855000a 0x224c29a8513138a))))))))) (q (q (q (q (q (q (q (q (w 0x2e42f4887a810f 0x1cc4b883850cbe 0x11a438689b3159a 0xa6404340a3881e) (w 0x6fc02a840f0146 0x14c0148ae501ca 0x51c22688d280ab 0x454240847f0d2a)) (q (w 0xe2c4d2866f09b2 0xe443f58613072e 0x196c38e871b08f6 0x28e36d86dd0cb2) (w 0x215421a85130455 0x5e429f88ae8153 0x2a409a89c5132a 0x1b43dd40a981b6))) (q (q (w 0xf3c2ee8565017e 0x1f5437283910a06 0x196438e871b11da 0x144c1a6822b012a) (w 0x4ec4ca88b90a0e 0x2a4134826d0432 0xda40df80870146 0xf5448b85dc8153)) (q (w 0x1b9437183910e56 0x215c3dd806d0dce 0x3d638e871b06aa 0xb1c16c8059146d) (w 0x5e41a582f306f2 0x25340b282fb000e 0x864269880d0542 0x3d405c826904da)))) (q (q (q (w 0x11a4051871d06fe 0x3940548369037e 0x1eec03689168147 0xef420380b910ae) (w 0x175c2ee863f046a 0x1f544d284c106a2 0x1aac32c847b0fd6 0x21c036c9b30e0e)) (q (w 0x103c20e8423084a 0x6fc07284690146 0x18c45098518810f 0x1b9419586e28147) (w 0x21c14c82710dce 0x108c212806c8153 0xa64054840f083a 0x6fc0298055010e))) (q (q (w 0xa457280e508d2 0x14e41b86228053 0x252202ac5070a91 0x206a036c06103ce) (w 0x84a043c0250802 0x15a417940a9836a 0x22ba072c1db0b06 0x59207acabd049e)) (q (w 0x124439b4147804e 0x6de4fa88548307 0x1a120ddc4b110a9 0x8d608880298052) (w 0x195a127c8330d2d 0x9a410c82a18322 0x28f412780b9020a 0x1e2c0148297046a))))) (q (q (q (q (w 0x1d940e340298cbe 0xcc61ef80f2846b 0xd0e34584170db9 0x27da1dbc1871429) (w 0x118c4b643d7837e 0x10762ab8a5a87fb 0x2412211c4611065 0x155c39f443588ce)) (q (w 0x113622f883c8893 0x254222fc54f132d 0x119441c446188c6 0x11962a8860688c7) (w 0x260a234c46712e1 0x119c2c5445d88ba 0x11362a8844c88db 0x22da238c5530eb9))) (q (q (w 0x8449e44d1840e 0x117c37244d38af2 0x137e0d7813889b3 0x1c7437283970ce1) (w 0x147e26684f68a07 0x15a61698abd13e1 0x262c09a82951439 0x131c098457582c6)) (q (w 0xa1414685090bae 0x1f34291838f072a 0x196c38784e509d2 0x1a62142c54d0f82) (w 0x30c07b86870ece 0x19ec03088ac8a47 0x1ce456b80f70cca 0x3dc52145798b26)))) (q (q (q (w 0x162e34a865f0f16 0x464090811f0af1 0x1eec291810a8af3 0x19cc030865f0f16) (w 0x1a62291c02905be 0x46c08a868715a6 0x1b6432f878b0a46 0x162c2bc85238052)) (q (w 0x148e29181210232 0x15e61fc83030dc5 0x1f322c5c38907f9 0x207a2f1c9b10e0a) (w 0x181e36e868b12ea 0x20cc23d83f110b5 0x1a72306c4190cf6 0x18fe36e868b15a6))) (q (q (w 0x1a6a365c78b049d 0x1c1e36d868915a6 0x1b7c3468ad30d3d 0x1cde1ca85d68e2b) (w 0x1cee3378adb0cc5 0x223239fc17d1251 0x5e40db475d85fe 0x4fc3914765938a)) (q (w 0x6444714767898a 0x4c41c78736901b 0x1cde4c38698871f 0x206e21283970cc5) (w 0x19da413cabd0ec9 0x20a6090897510f2 0xbca41bc13514e5 0x12da16ac2d503e6)))))) (q (q (q (q (q (w 0x3dc16048398276 0x272c3c9896a907b 0xe9c029479380b2 0xa5441b40538626) (w 0x21ee4ab80849087 0x136637184d90dcd 0x1a6410c80f70541 0x4d408a812110aa)) (q (w 0xa41788765104e 0x142c3b342a18d4a 0x107c21389a50902 0x1c14195847b0a4a) (w 0x1ba43768687033a 0x19643f581390dd6 0x109e32d86130e1e 0x86402c89150c91))) (q (q (w 0x2bec05c8af71586 0x197c3c585930d4a 0x109c08c8121158e 0x27c41388297052a) (w 0x1a94291802905e6 0x1c144f042a18542 0x219a213c6eb0dd2 0x4844068191158a)) (q (w 0x196c09d8613084e 0xbb416c8a8d0b26 0x1a9401482a1058e 0x192644088548543) (w 0x10b41bf873b067d 0x1cee32f86090e3a 0x14241c7c4c7071d 0x1cac22f828d09d2)))) (q (q (q (w 0x1a1c2f186730e0a 0x1f0439d86e90dda 0xcfa39dc9b30a9a 0x1a2c38e80c30e8a) (w 0x76c39d86dd0dd6 0x8bc09282d905e6 0x270441b89b30272 0x7f4179473b8542)) (q (w 0x20dc09c873b05a6 0x1c8a39dc2a11382 0x5bc1c74395872a 0xcac22f84e90a12) (w 0x15343e087050e56 0x19cc37586ed0dd2 0xbcc0ed8503084e 0x184c09c822f05a6))) (q (q (w 0xa844e088370cb6 0x10542e586da871f 0x113c02d85648b97 0x117408580cd0192) (w 0x19e420980f70846 0x1b72211c6df0d3e 0x108e21184150b96 0x11ec41983f108fd)) (q (w 0x1bac37486990e0a 0xbcc0ed84230db2 0x4441c7813905a6 0x18243c5873b0236) (w 0x1f0432d86130cbe 0xa844e088370a9a 0x108e06186ca871f 0x19bc28484c70729))))) (q (q (q (q (w 0x1e2c31f828d0846 0x13a434283570472 0x124409081db08be 0x1e2c08c863f0e0e) (w 0x1c3c389832b023e 0x20dc46b82f30cb6 0x1c1c2a687c10c7e 0x197c3c5811f0232)) (q (w 0x216c05f88d2851b 0x11ec419896f083e 0x183434a866f0d06 0x13a41ab828d064e) (w 0x235c17981db08be 0x18fc38a87070922 0xe3c08c811f0242 0x197c3c582a1106e))) (q (q (w 0x15343e0865b0c26 0x1c541958706851b 0x10b433a43278c7e 0x197c30485e30656) (w 0xe3439143579366 0x12643e9850b0e3a 0x1bbc3758677092e 0x1c3c53487cd06ae)) (q (w 0x19e21abc9b30cb6 0xd5c37986ed085a 0x4e40ce8327022a 0x197c304878b1366) (w 0xc9c30686d686af 0x46431f87150e0e 0xa3c14b829506ae 0x1e2c309828d04e2)))) (q (q (q (w 0x2702146c65f0cb6 0x1ba409c832b04e2 0xd5e2848722864f 0x1f3438c849d0a16) (w 0x4e40ce89c104e2 0x1c6c38e83550722 0x4ec2134327864e 0x18242168670871b)) (q (w 0x1c14142438f8cbe 0x76c1c786870ce6 0x1b9c19389e903fa 0xe32142c2a11086) (w 0xa1406c826d071e 0xc9c14789e903fa 0x1b9c32d86131086 0x182a142c2a1051a))) (q (q (w 0x1f3438c87d30a16 0xc9e0ce89c104e2 0x4e44f481fd0a05 0x1c743228355064e) (w 0x1bbc37585730e36 0xa8442182850de6 0x11ec05c88a2850b 0xc9e20787371066)) (q (w 0xe3617f813b0f5d 0x36414b840b04da 0x2e454a88d2871f 0x5c077840b114a) (w 0x120440d866305fe 0xc9c23d811508fe 0x103c1f58491071e 0x1e2c210841b084a))))))) (q (q (q (q (q (q (w 0x184c32c87eb0cbe 0xa3414286e30cb6 0x257c24243278dc2 0x102c1de82ff0a0a) (w 0x3644c4438f880e 0x1f54309838f072b 0x1bb423d86590cb6 0x103c14683270de2)) (q (w 0x270409c4327850a 0xbfc09d8726883f 0x36414b840b04da 0xc9c20786ef0e1a) (w 0x2782142c28d050a 0x93a14bc9c50276 0xc9e3d7813b151e 0x152417f8473112d))) (q (q (w 0x76c22f84c3064e 0xa5c16989e91392 0x1f0413885071382 0xcac395878b0c26) (w 0x124432f865b0a9a 0x1e1c09c42978232 0xf7400485ed12f2 0x101c1cd8817078e)) (q (w 0x1ffc3bb884308f2 0xa5c3714423922a 0xa5e150828d050a 0x1214212c13b0fb5) (w 0x1ccc1bc82ff0692 0x16423b84291016 0x2e40858427871e 0x1b543c587d50c26)))) (q (q (q (w 0x197c32c865b10ae 0x19e423d80f708da 0xa3414b86f10d3e 0xa1409081190542) (w 0xc9c09d898e852f 0x2e420582ff0f5e 0x1e2c561824f00b2 0x46432d86130cbe)) (q (w 0xa3414b840f050a 0x21fc21143278542 0x197c05c86d10f16 0x1ee433a885708da) (w 0x184c05c838e8847 0x196432d88570faa 0xc9c34f847b01ee 0x464150828d0846))) (q (q (w 0xa5c20782850242 0x1b4c05c8426852f 0x25d441488330216 0x184c23d81190d3a) (w 0x196432d878b0faa 0xa1414b86ef0cbe 0x1b82142c2a1051a 0x1e8a146c6a50052)) (q (w 0x4841d381631196 0xa5e08c86a515d2 0x184c14b88330d35 0x196c05c80dd0f16) (w 0x1a9429185750cbe 0xa5e14682850232 0xa864f488430271 0xa5c193c1ff1302))))) (q (q (q (q (w 0x20e40e54285850a 0x1b3c2c985a700e6 0xa40c88b030ec6 0xa1435285230d4a) (w 0x42c56281c6852f 0x197c2c9878b0b4e 0x1d8c352896b0322 0xa5c0908119050a)) (q (w 0x6f214bc6a50a46 0xa5e14282971086 0x46409087931585 0xa5c3528523051a) (w 0xdcc042428d850a 0x75c28f8021011a 0x27a409c848d1386 0x2c0c14681ff02b6))) (q (q (w 0x1a22010c285052e 0x5444e142858222 0x24c0288126851b 0x9bc05588b280a3) (w 0x9be3a286cc824f 0x277a14bc5cf0891 0x26641c582890506 0x171c317874d0892)) (q (w 0x108e0f285731506 0x1caa213c0210d81 0xe44211841b0a12 0x1b8c35281e50306) (w 0x101c36b4423884e 0x1b92213c40f082a 0x6a422f44238846 0x177446c85670e12)))) (q (q (q (w 0x1cac144828307aa 0x11762b9862f0656 0x1c6c1c583910dc6 0x4ec459445f9106) (w 0x102c17f86e30f5e 0x103c20a86d7072a 0x196c309800708be 0x117222fc0210d82)) (q (w 0x220c38d838b0722 0xbfc21287ae8723 0x1af4335807d06f6 0x220c450842d06fe) (w 0x196c30985730c0a 0x102c1c6812680fb 0x1b5c1c6c0db084e 0x2403e840f082a))) (q (q (w 0x2203ec65b0c26 0x103c20a86d7071a 0x196c309807d0722 0x117c21180210dc6) (w 0x1f34165860a80fb 0x171c14589d91236 0x1f4372438d8ae6 0x190c3e4407d8dce)) (q (w 0xbe41ec89fa8723 0x1dc48f43d98796 0x108e003894c80ef 0xbf21ecc3d91285) (w 0x7ec14644278c9e 0x1176207838e851b 0xddc17b835f1011 0xe74213445f8ca6)))))) (q (q (q (q (q (w 0x90c2a4446d85f6 0x1b3224bc22b048e 0x258c23f83770606 0x130c37184f3091e) (w 0x11ec54584bd0682 0x184c3f5837f0322 0x1b8c32d86590e3a 0x175c447449d882a)) (q (w 0x19c43e684810726 0x6240c680770c16 0x140426183bf097a 0x105410c84970a0a) (w 0x1fac32d86370c26 0x9ba03bc47b0cb2 0x197c2fc80b90af2 0xc0c22f86cc84df))) (q (q (w 0x99409d872705fe 0x8bc148807704de 0x260441781390d0a 0x1914225835506fe) (w 0x15cc38d871d0b8e 0x105437180210d82 0x12743528009051a 0x74a03bc07d0dae)) (q (w 0x9a2132c1fb02a2 0x99409c82290522 0x20bc0cc868501a6 0x171c322837f1302) (w 0x105436085730e3a 0x1dc00380210dae 0x1f436b849d0d4a 0x364417868480ef)))) (q (q (q (w 0x171c38e837f129a 0x8436085730c8a 0xda41a3426f80fa 0xe542c483d90bc2) (w 0xbc137841b0842 0x130425e83510012 0x64423d86590fd6 0x2022137c6a50dc6)) (q (w 0x18b41c7894311f2 0x184c38e837f01b6 0x117403e865b0c6e 0x12f4261826f01b6) (w 0x18dc3f5819108f6 0x1a9432d86590c26 0x11b421b426f8dc6 0x3641ec838f0ec2))) (q (q (w 0x1a144c48a7c851b 0x184c31b847b051a 0x15cc32d85c70c8a 0x1b8c01086c100fa) (w 0x1f4c1c68684851b 0x1c6c1388291114a 0xe3c114840f04d2 0x664132847b0272)) (q (w 0x184c31b87eb1302 0x15cc32d86590c8a 0x1c37180210d82 0x1dc137828d01b6) (w 0x2ac42e407780fa 0x9be16682c284cb 0x1522146c97b0d79 0x2a5c338429185b6))))) (q (q (q (q (w 0xd1e1e18ab485b7 0x1b321c6c0770dcd 0x564529438f88ce 0xe5600288948727) (w 0x134a210c005127d 0x10841c7445d800a 0x1b2233c7a701ba 0x1b635286711476)) (q (w 0x1b9224ec28b0ad9 0x1ddc23c44d380da 0x270a291c7510a07 0x10bc46845758276) (w 0x1cbc40b85228af3 0x9c438f45cb8ea2 0x2ac09382690276 0x103c248879b0796))) (q (q (w 0x22055c7510852 0x119c3af840d01b6 0x1a922f0c38f0f4e 0xbbc0ea85e38322) (w 0xdd426085490312 0xdd61c7834106be 0x20c305c837083d 0x183613480090452)) (q (w 0xde4306807f0845 0xa2c360812106ea 0x1fac32287e704e2 0x216c28386110dfa) (w 0x178417f84010b46 0xe3c233880b102e 0x10cc3428429081e 0x1b8c23d80ab0ea2)))) (q (q (q (w 0xb1c03640ab8f4e 0x1884271406d8732 0x1b21bac54b0976 0x8ac17682ef03aa) (w 0x1b943a885ed0232 0x76c0ea86a880db 0x1b4360828b0ada 0x1341ba84c30a92)) (q (w 0x12442a58341008e 0x11ec1cd83a906fe 0x205c20283dd0dc6 0x243a8838f08f2) (w 0x364342846701b6 0x1e9c37280ab0816 0x18bc3e289a480db 0xb1c2a484c309c6))) (q (q (w 0x1a94372854b09a6 0x1b04350849c8457 0x1b4491822b0232 0x3641ee80090d0a) (w 0x152c205840501b6 0xea41bf84910f4e 0x119c1c78479102e 0x11ec3a886e50156)) (q (w 0x92409c406d8dc6 0x54431982690457 0x2bcc09384970a92 0x1e9c1e3840307ba) (w 0x145c1488122824f 0x5440ca813913d2 0x2bd435289c303aa 0x101c06d80d90012)))))))) (q (q (q (q (q (q (q (w 0x18bc27481db024e 0x216c30786fd0986 0x11ec03682ff06e6 0x1b8c24887a70a96) (w 0x11e440b83a906fe 0x1b940558467071e 0xe3c2bc87770ea2 0x172a036c7510f4e)) (q (w 0x1b9c218838f0af2 0x1b63d3875100da 0x109a055c53d0a61 0xe9c2188429085e) (w 0x49c4688522824f 0x1e9c0368751074e 0x2434311406d871e 0x22c02941958626))) (q (q (w 0x1cb4311815b15e2 0x11c0ca8431085e 0x1d443ba831306f6 0x14e1c787a700da) (w 0x14c3a883a7071d 0x1d8c577853486eb 0x102c582842390ea 0xdd403683131016)) (q (w 0x1d44029838f0736 0x218455140538f4e 0xdd608f86c080db 0x19441af88bb09ed) (w 0x119e3ba86230afa 0x1a1224ec0530d65 0x1d4413f827b06ea 0x3ac06f4375893a)))) (q (q (q (w 0x188c20585350046 0x14c1898b0511d6 0x1e9c3a88431071e 0x119e233876289a7) (w 0x163228bc1270ea1 0x7e42ef8139045e 0xc8c360830903e6 0x74c0ed84e905d6)) (q (w 0x12ec26084c70312 0xbfc35283770682 0x50409d81450292 0x1f143e0848110b6) (w 0x191432585cf0dfa 0x1b943f384910c9a 0x119c371847b0a2e 0x11e4207842906ea))) (q (q (w 0x1e9c4eb80530a96 0x1d4424e838f06d2 0x1e9c3a888530dce 0x18bc3fc86a480a7) (w 0x185437e813b028a 0x152c17f837310b6 0x1b94248837f093a 0x5061c78751074e)) (q (w 0x2e41de863904b5 0x8940a0840b080a 0xe6c4058375093a 0x11ec1c787510f4e) (w 0x1b9c3d387630dc6 0xe3c3a88053074e 0x50426985ca8283 0xe9c1d0839b1016))))) (q (q (q (q (w 0x1d441c787a700a6 0x506185877680a7 0x239402987770ea1 0x1d4423a838f0f4e) (w 0xc1a5405380a6 0x19a420e86b88613 0x129445e43758d5e 0xe864208548871f)) (q (w 0x1ab220ec34b06f9 0x27b427b44678fc2 0x1eec0318670893b 0x197a25dc6cd00a6) (w 0x1e140e544d380a6 0x180a28bc053028a 0x12c4460452386c2 0x15b608786808a97))) (q (q (w 0x19522d1c29f1431 0x14c38d45cb80a6 0x1af42a986d48bbf 0x1b9c2a986c08bc3) (w 0x1e5c52086c68bdb 0x183617f87208c07 0x1b1a307c1e505c9 0xb12308c5550ab2)) (q (w 0x153c37246158ee2 0x154436a46218dce 0x1544370462d8d9e 0x2af231cc6e70c67) (w 0x1b1a31fc2f3022a 0x244417546438e86 0x193602987088c97 0x193e33a81450cd1)))) (q (q (q (w 0xaca328c0530f09 0x171c22446558222 0x1a0e0298aa88cbf 0x1a8637781450d71) (w 0x432084c0530211 0x14c1fa410d80a6 0x42e029810a87eb 0x10b2083c053020d)) (q (w 0x14c237442d80a6 0xfe602983f888df 0xfda1fdc05307f5 0x14c3a643f780a6) (w 0xdb6029836c8d53 0x1eea1b8c05306e1 0x14c12246cb80a6 0x173602985cc848b))) (q (q (w 0x174236dc0531065 0x14c2b945d180a6 0x164e02985928ae7 0x196232dc0530cb5) (w 0x14c2a6465980a6 0x195e02986568a9b 0xdaa36fc05310ad 0x14c38e436b80a6)) (q (w 0x1c1602987268dfb 0x1192383c053117d 0x14c395446580a6 0x1c360298a3c8e13) (w 0x1c0a2ddc0530b75 0x14c238470380a6 0x1c4e029888288e3 0x1fca077c05301dd)))))) (q (q (q (q (q (w 0x14c358471580a6 0x1c6602988668d63 0x2a5237fc0530dfd 0x14c556471b80a6) (w 0x1c7e02988248e3b 0x2aba393c0531505 0x14c11a472b80a6 0xa60298028846b)) (q (w 0x15da195c0530655 0x14c561457780a6 0x93e029824e8e5b 0x1f3239bc05315f5) (w 0x14c56f473b80a6 0x4be029812e8e87 0x1da010c0530041 0x14c1c8407780a6))) (q (q (w 0x1f6029807c8723 0x60a3a2c0531141 0x14c3c0418380a6 0x14e029838c8e9b) (w 0x221a1c6c01d1309 0xe9c27b885106be 0x1840a282448ea3 0xbfc02c87a48ebf)) (q (w 0x1d961bb876186f2 0x16403281d50d49 0x1dc62fc83f88ecf 0x1e061bd80271445) (w 0x13ea3c2c1910e79 0xc4b044fb9026 0x59a3c3c9a910a2 0x24b40ea4793803e)))) (q (q (q (w 0xff436b479783a6 0x2a4c23c479b8dc6 0x1ebe030866e8f4f 0x160a3ddc0630219) (w 0x7422e47c59122 0x1f3609d824488bb 0xaba3aec75d054d 0xeb455b47d3849a)) (q (w 0xa4c4dd85348fc3 0x1fce0ad89c48fcf 0x16062e385810db5 0x28ba3fcc07906f5) (w 0x36c3d847ff8452 0x11bc1ac84e681b7 0xe2e1c586050c5e 0xa9a237c0dd121d))) (q (q (w 0x1e6415347b180e6 0x203641a84b28f33 0x20da409c0f70215 0x29dc086481b82fe) (w 0x382413c061104b 0x174a414c003000e 0x71204fc3cf013e 0x5bc0d0483382de)) (q (w 0x71c04c8039002a 0x169c086810b0392 0x24c201cc2370e72 0x144443441a1899a) (w 0x21dc0da882a906b 0x21560bb88a69073 0xba2419c833148d 0xe62e782eb0072))))) (q (q (q (q (w 0x2ec07380970211 0x9cc16482e4812f 0x62c0c785630262 0x7240e3813d0286) (w 0x164a09ec5cf0b4e 0xb96083818f8e72 0x164a42bc8930041 0xcf4016485d8b9e)) (q (w 0xcf60c88656805b 0xdf21c6c38d01c1 0x56c24648619256 0x89407b878290cf) (w 0x220617f87b090ff 0x1a923b0c7611031 0x1e643dd48198392 0xa7c091479980c6))) (q (q (w 0x1fdc2bc87769107 0x4e2446c79f0af3 0x2246266853111fe 0x1dca44ac9b5095e) (w 0x11c00448a18af2 0x16a41bd83771147 0x229e202840b014e 0x184437585570d85)) (q (w 0x184440b88a68c23 0x184440b84790282 0x4dc4e441419142 0x207421182af12aa) (w 0x1844288853501d6 0xabe301872f160e 0x108e36285af0d59 0x5060a088a1055d)))) (q (q (q (w 0x228637485af0d69 0x108e45085590845 0x240b389c30d4a 0x13ac09c85a90526) (w 0xf6c2a484cd09da 0x15e428d84d5078e 0x14d4138881d0a62 0xabc44688350a22)) (q (w 0xabe24b826882cf 0x15e60a084310ee5 0x1232446c1a10421 0x18c42a448a183a2) (w 0x228410881370342 0x132c27b84f30952 0x1ddc17e83130afa 0xe9c214842f084e))) (q (q (w 0x5042bc879f0c06 0x22743fa845e8283 0x180c3fb83a70eee 0x1e7c3fb85410f3e) (w 0x144429842118c06 0x10be5188198884f 0x664001807f1405 0x6b42a4445f832e)) (q (w 0xa9409c41ad899a 0x1dca3fac2ad0af3 0x12bc44448a1874e 0x13dc41584f90996) (w 0x8ae0d0822a9113 0x13b429687870a91 0x1e1e44484af094a 0x8ac3c3889109e5))))))) (q (q (q (q (q (q (w 0x84445088e10282 0x1ddc2a089b49123 0x224610888910fee 0x1dca453c4ed0a71) (w 0x22141a5835d08f2 0x229c4da887710a2 0x50445088891122 0x155c37242118422)) (q (w 0x846360821106bb 0x8ae3cf88e10455 0xbf2442c8f90421 0xe9c21d88510fc2) (w 0x50410888850ee6 0x1df430848518bda 0x1afc3b2867e9123 0x110420781410aae))) (q (q (w 0x180c108843b1122 0x22864288611110a 0x228436e87650d15 0x184421d84411122) (w 0x103c0a088510c06 0x15223b2c8850422 0x13cc29584b1111a 0x5041ce84cb1112)) (q (w 0xe9c44348518422 0x180e3cf860308da 0x4e4091852b0521 0xa460fb81fb09e6) (w 0x1d9444281410c05 0x222414888508c07 0x221440281410882 0x180c108880f06be)))) (q (q (q (w 0x1b042ab86e50eca 0x2214108843b0efa 0x1b020a0c7730c06 0x203c3f0829186ba) (w 0x17b40a0821106bb 0xd7423c41418ee6 0xeac1d486108423 0x22c1bd435d8282)) (q (w 0x180e3bb84f7113a 0x14d414982710845 0x1e7c09c851b10ee 0x81c10086a50c06) (w 0x14f427b84f30302 0x13541ae81410a82 0x8ac2a444238522 0x81c09c88ff0a6a))) (q (q (w 0x11e43cf8a9b09ee 0xa440a0835d0846 0x92c0b383e88457 0xbf429885350f0e) (w 0x132c2a1853b0272 0x2a6c44a822b099a 0x50421184790f3e 0x231a0b3c29106ba)) (q (w 0x194c45c89650612 0x66c51d874c8457 0x51c00280251166 0x22c1bd82ff12ca) (w 0x1b5c3a8820d0402 0x59c47c840f024e 0xd7408b8291023a 0x17b20a0c1410ee6))))) (q (q (q (q (w 0xd743b981410422 0x5043bb87728283 0x1b3a0a0c16711f2 0x59e0a086bd0ab2) (w 0x8460a282250c69 0x119a184c4770ee5 0x203c2f6435d9222 0x9a435944238ee6)) (q (w 0xb8c1fc82790172 0x186430b85cf0bf2 0x1b04342847b08fe 0x1b3412182c70606) (w 0x68437181390282 0x604295852f0a92 0x13dc27981db091e 0x108c1c784550996))) (q (q (w 0x17b421884410dae 0xc243b9840f0282 0x155c36941a18522 0x14c2171c1410d7a) (w 0x14b44e243098a76 0x119e2a284fa8847 0x13ee43489bf0a61 0x88c4ce852d08cd)) (q (w 0x144428981a10f22 0x1516111887688cf 0x17a41fe87670ce1 0x11ec181847f0c2e) (w 0x180e2a084f68ab3 0x14e415684670ee5 0x17b42a584b1103a 0x25a2156c1a10522)))) (q (q (q (w 0x119e22987770446 0x14c2308c2490f21 0x20d42a24617895e 0x11e430883a08a8b) (w 0x185c3bb46118a26 0x1dcc2f685130c22 0x119a30bc1a10522 0xab430b8139099a)) (q (w 0x119e14885ed0ee6 0x1b5c51d860d0815 0x48c2ac8a5701d6 0x26ac0d6848f09e2) (w 0xec428884270ce2 0x11e44ce837f076a 0x13342a286e308ce 0xab43b986170272))) (q (q (w 0xa460d082910bda 0x1abc3cb85af0d49 0x6b413888830da2 0x13c409c87911356) (w 0x155c2a984270962 0xed41d886110d7a 0x267441a851108f2 0x5042f081670342)) (q (w 0x1444420829105c6 0x5042f08479133a 0x68414882e302ce 0x5042f0816711fa) (w 0x25720a0c29105c6 0x1a8c3e485c70b3a 0x1da433681db03ee 0x1af409c84cd09a2)))))) (q (q (q (q (q (w 0x217c25288350282 0x2a9413888690a26 0x132c18682fc82cf 0x20d40b387e310ee) (w 0x6862b988aa82cf 0x28fa0d6c30909e5 0x4e2148c1ad0962 0x42a156c1ad0962)) (q (w 0x232439442e380c2 0x1d4c02c837b05fe 0x196c2a686130ef2 0x6b424781410d4a) (w 0x13dc0fb820703b6 0x4aa148c291055a 0x14409542ad80f2 0xfa41e38009055a))) (q (q (w 0x92c2a088890fee 0x12bc26582fd09da 0x2a741db85130a6a 0x1b02028c1ad0522) (w 0xab60a0824b8342 0x16a402884f703b6 0x14d412482710f0e 0x59c0d682910a26)) (q (w 0x217417386c080a3 0x15ca0b3c2c70282 0x1f8a0d6c6050282 0x1440b382711556) (w 0x1b0c2fe86988493 0x9c42e582918282 0x1f8c288853510ba 0xc261d3837f0282)))) (q (q (q (w 0x1f8c22c85110741 0x14412483090746 0xc2642e82e68493 0xe8429a827102cd) (w 0x144124844b14e2 0x59e001886080a3 0x92628086370cb5 0x12221d0c0510d99)) (q (w 0x11fa197c865065e 0x2acc35e43018602 0x6843e08754876f 0x17e41fd43c78a9a) (w 0xfee090814087d3 0x1cc269878b0215 0x5444e1808488cf 0xeac27b44d18f6e))) (q (q (w 0x16a63d7810a8ab3 0x14e22f0c4a909f1 0x15322f6c5310fa6 0x1e4c0e9460d8c4a) (w 0x129c4c6461183aa 0x186a253c77708a6 0x954251461782ea 0x76c247871084ab)) (q (w 0xdea251c4f709e6 0xdd435646199176 0x186e44e877686eb 0x4643348ac10d1d) (w 0x1d2436046358242 0x6343e846a38282 0x42c1618035001e 0x16c4269878b0dbe))))) (q (q (q (q (w 0x104c2ee40358cb2 0x191441747118822 0x50432647498b8e 0x134a3a6c2df059a) (w 0x1d5618187518ee2 0x340d2823b0fa1 0xbac04b80e702e6 0x156a006c10d01d2)) (q (w 0x89438f4097860e 0x76c0d040e784fe 0x3600682e681d3 0x19620b9c40f0fb9) (w 0x1834260423b8282 0x183655383f8860f 0x1eca3b2c6510391 0x195a3b3c133099a))) (q (q (w 0x7940e24771844a 0xb2c537810a8ee7 0x1ce4065827304ee 0x164c36581a10c9a) (w 0x15823bec2df0282 0x41453082c10592 0x174452a8a908f0f 0x15c410d87870dbe)) (q (w 0x86e16f81410b26 0x9dc3c3c06900de 0xba4175877d0596 0xb7c0a085730b8e) (w 0x1e5e03082348f27 0x3823cfc9350cb5 0x9223d9c43114ae 0x2b84343424988f6)))) (q (q (q (w 0x1ba23e9c6e90db2 0x240c39747dd88f6 0x10f4070482f902e 0x11dc3df48419172) (w 0x50426947bf86f6 0xd0e1a186ea90a3 0x14d442ec3dd0795 0x10ec555487791d2)) (q (w 0x1ece3d985349107 0xcfe19f8a0d0dd5 0x432442c0b90d95 0x5e44e248878186) (w 0x22462a886e6911b 0x31437086a50052 0x22864b58244912b 0x2152316c0c50c59))) (q (q (w 0x110429c48558652 0x255c3ed48a7853e 0x22ae0ad831b0006 0xf8c3de82230889) (w 0x22b65058aa51056 0x1efa45bc80f0a71 0x107a45dc0ed144a 0x9a45038151048e)) (q (w 0x107e010829904da 0x22f601082991381 0x54450085130271 0x22f645e80210532) (w 0xcec45fc48d0965 0x1f9c12380870a66 0x26b414c81f912f2 0x2a3417948c78042)))))))))) (q (q (q (w 0x8414c88bd118e 0x54449448bd883e 0x16436548c78272 0x2a3429f8a009193) (w 0x232e010829905e6 0x22ee3df80251175 0x1234311802501c1 0x1be4076833b0966)) (q (w 0x26b44e280a50fce 0x25e2469c0210532 0xa644698a010a26 0x22f446581f90042) (w 0xd6c1bd441f883e 0x121c3df435b86fa 0x8414c887d0a66 0x1d443d78244917b))) (q (q (w 0xf8c3df857d05fe 0x1ebe05c86a5081e 0x18bc3c584e90c0d 0x47c43a857309a6) (w 0xbf41dd83dd0232 0x121c1bd835b06fe 0x1ebc42b848f0956 0x5e409c8203117a)) (w 0x8414c81db0c92 0x1ddc2630276 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,147885521977350),(6,53174921293828390166853875138845392906),(13,569517707961641409315949715604),(16,136352395354240),(20,869295341987176495),(21,1049431081818857606),(22,977373488317800582),(26,4722636727437274333202),(28,15975456864322124636174),(40,9187564034978701901902),(41,9150620989088540393569),(42,129757137567861),(43,4787153802823830214726680507973770),(54,15503646889),(58,23575750664013640577925126),(59,74961887142613322904313953),(62,74962256289190918019350625),(67,119310837670039),(75,14352030807941171003402),(79,28110587807869520008265734),(81,1117027412192166038),(84,8855504605810728960144),(85,136904768725208),(87,132507057529009),(91,534855084556336815274632355976),(98,16712081601),(106,118211795427475),(109,972895731307700371),(114,10589300394195723567130),(115,66524144672782),(116,97315369525304),(119,66526963794000),(122,616568195125877223662843969680),(128,131955220553809),(131,157231907782670),(132,19193348118),(133,19193348110),(134,19193315342),(147,8892366595151921602767),(150,72846045714492564115259544),(151,157243987582998),(152,222104838832168),(158,1072094762045691440149412593678),(160,1572993),(163,1035937327380496551),(174,127005405601927),(176,8523364149785366216838),(177,16175136961),(179,113812742193287),(185,108208048162776981355307078),(193,4722911480553876881456),(199,2351232),(202,1040450275608486026),(205,117659959230487),(208,70373106712624),(214,2891968),(219,8486331036855224877224),(220,1121528813870096557),(221,616566985941969825737838313646),(222,9150666051476381884584),(248,33851841631294956146851856),(264,35062649239486433507794986),(266,1080969475564880016),(267,126456722907200),(269,19647073908766206983225350),(273,132506252378321),(277,9187514495932623872204),(282,216198623455821838),(285,3408064),(287,126034796609696959604080660),(290,216198623187353614),(292,70376529649714),(293,105561706659888),(295,19194413078),(298,59822521210098784730594229708680224808),(306,116010826260627),(311,1414166019941048346),(322,1035934027704221720),(326,8486466157489234174016),(328,11806925119054230061112),(331,1950120765420929071),(333,100616656593031),(336,869295345209041068),(339,1504246261309030414),(342,12885360688),(343,8707854095876281778322),(346,1116998273120706712),(362,869295894897729693),(365,113259362132049),(369,157233317101585),(370,70370489188366),(378,220457719136328),(384,13208337187768711700553),(387,70375321452586),(388,70373106745400),(390,136904701501641),(392,127008090284233),(395,127007486042247),(396,1040450275608019079),(397,1040449175492542598),(399,69521130766659259036942470),(403,9150670554526924595375),(405,4722911480553876947000),(407,1044962121505972430),(408,65289853522526062416937096),(414,70372100005914),(415,1080987069696835665),(417,8855446079355061403737),(419,3210107309380807507974),(427,36574322923768938158719016),(429,113813212414094),(430,1116998272919207993),(434,8892375600151817486536),(437,1504253408134668358),(438,1504246261309063182),(439,1117019163639283759),(440,1504245711217672206),(442,911196412064140109638250856502),(453,15200693639617891115056),(454,64684283645937042022654098),(455,9187564043225710379214),(456,576496490189807633),(457,932345739924816007),(458,100617059221639),(460,69520355917831526730317998),(463,116562259992721),(464,1121528812863488078),(473,132505379938449),(475,9150512907648506642489),(476,1080981022584717456),(477,326705469933450053590394663923175375618176),(483,38690090848689662831632432),(491,1080969473349263407),(492,8486470661086043586694),(500,1932092074401251350),(506,1540279456911474758),(507,1540279456911474710),(508,1540279456911376406),(509,15100682369),(510,12322888959833724805134),(526,932357286340444298),(527,1080970025723355264),(528,118211392749703),(529,9187582058721449509030),(530,96216798019623),(531,136904768684245),(534,1585329197751664657),(535,114363102232747),(538,355810761995763734),(539,119311441690777),(542,136903761952921),(545,14832836817),(548,1441214007528063023),(550,1585333595798102089),(551,1837521980522823709),(556,14832697501),(557,4132561606655254822952),(558,14429577351),(559,1035945575932330155),(560,1288077327485755417),(561,396364600662482970),(562,4464634536726706651192),(563,70374046162970),(564,70374046162966),(565,170436516577318),(566,9150670554527864299720),(567,972895730905047175),(568,66524816007216),(587,129757137494162),(589,15053088161831360036940),(590,1085481871218172070),(593,596758433233332617566401077304),(595,1085494518890602672),(603,1117024664486740134),(605,113259362385942),(607,486429444907851790),(615,9187564032779745624237),(616,510089633608674139846841860230),(617,3506304),(620,13577920662914649129008),(623,130304208887976),(631,15906513073),(637,75264635367604908268863694),(639,136905641001160),(641,123709555343560),(651,4722830383870988599310),(655,132505111232685),(657,132505983885488),(674,9187564045975429062872),(677,1121528812863414441),(678,3473536),(684,1085497266461343889),(685,213856219643910),(686,8486466158039661658246),(687,216055242899462),(688,213308745809960),(689,222652312666118),(690,224851335921670),(691,224853617901608),(692,8855306450726129352848),(693,3449143),(694,927827844632526872),(695,9187564043223361241256),(696,3547451),(697,3383424),(698,96768768434215),(699,211692274780913678),(700,1121498023584923801),(701,3514641),(702,8523373161384681005198),(703,3514649),(704,21542182934),(708,213310893555784),(709,100949475365900790123339790),(710,216057524879400),(711,220455571390504),(712,216059672625224),(713,3539072),(714,1085473625686343855),(715,3186983),(718,3383599),(721,1121514516997619865),(723,3547439),(724,10552501459652729757722),(725,3219805),(726,3383607),(727,4427723037477165260847),(728,3416379),(729,792729753228730503),(731,3547447),(732,2629947),(733,70372771119130),(737,13208332681418425950255),(738,136355079839911),(740,3088705),(741,70375254491216),(742,4722659247634971279374),(743,3547457),(744,576491542320398358),(745,3099395317538511470598),(746,218258695880776),(747,222656742391880),(748,157236001693722),(749,64685206127272410331078795),(750,224306009833544),(751,70375254491224),(752,1085494517749383337),(753,1425451),(755,3481935),(756,3514703),(758,75264192533143952200892568),(759,3187027),(762,29319661219450040407744537),(763,3449175),(764,3514711),(766,1441222253865271325),(767,418880949934686236),(769,132505983910064),(771,10552618591730646843504),(772,3514721),(773,869295895434657967),(774,12618536816799055011910),(775,96718788444595699669467183),(776,8486322025807343861928),(777,3449191),(778,157783274373146),(779,33853797224871843798065196),(780,7674777888649905578151),(781,1085497267669672135),(784,16644964481),(785,127008023109798),(786,3481963),(790,8892339563107185598542),(792,136355885293748),(793,15033442425),(794,10552551026193108426806),(795,3449203),(796,16644833409),(799,72542670466868099532832925),(801,1080969474155085885),(803,1585337444088873040),(805,96723215973969597569703984),(806,70373106745392),(807,8486322008206566809616),(808,2482304),(809,114363102494918),(810,74960522092585459421347997),(811,70372099964954),(812,3408000),(813,3440768),(814,1117019163640315952),(815,1855545173246148655),(816,1842020077893926918),(833,576522879072927791),(848,8855473083357954695207),(849,175934746624056),(852,124523824041332732282282032),(853,136351119769643),(856,576487143736950822),(869,8590114830),(877,19193372694),(879,8590147606),(890,8264925050529462878257),(891,100949475365906288218857546),(892,136904768413877),(893,113813011112078),(894,70375254458448),(895,4722659249833927426065),(896,2941231),(897,157233853997081),(898,70375656964134),(899,70376529608786),(900,544999334170386520),(901,1292603466162077744),(902,19194413070),(903,3449209),(904,1837521980254511180),(905,66526963761232),(906,70372771119151),(907,3088695),(908,70372771053594),(909,70374045958161),(910,544997681681326127),(911,252231819058159630),(912,360331405596770321),(913,3099395317540793450536),(914,3481959),(915,62126769537071),(916,1035907085977903119),(917,70372771160090),(918,10470031374),(919,1121528264047395029),(920,1040449725315334286),(921,977397681265098894),(922,7084382987553988771984),(923,157239826833430),(924,3547423),(925,576527279736946744),(926,11142297321521979711530),(927,1049435481946030249),(928,3288653839),(929,927827293735608342),(930,576522881220673615),(931,10469515325),(932,124528251687765581851271193),(933,101167351095319),(934,4362469405),(935,8855198355534348337206),(936,576509136654090262),(937,166029477404686),(938,4722830402015615115286),(939,1842129483595890698),(940,113812808974422),(941,11437526296992653131814),(942,100953275899579284265820174),(943,3800277003555106373649),(944,596755108687684506235074961433),(945,1117024664487125199),(946,576487143736918030),(947,1117025214175510701),(948,1121528814205984944),(949,127558852468911),(950,1121523864993988761),(951,9150620988537844391975),(952,70372435509274),(953,11142342363015744405542),(954,1040449725382910154),(955,15101305032),(956,3481903),(957,93698835389548385819475990),(958,35737819283470),(959,1292563332980850710),(960,7674777880953391005831),(961,391843957598208026),(962,1360143716006101039),(963,2914878327861411119119),(964,1040432131183337622),(965,3514655),(966,1121530462063755417),(967,9150593972441799458873),(968,1121528813467664568),(969,43435071823920),(970,132506252452049),(971,216198623455821841),(972,360331405596737553),(973,12323460986805389221902),(974,136355549806721),(975,576517933821083686),(976,1117015865105063990),(977,7674777888649368436870),(978,396364600662237198),(979,9187491977384731058360),(980,1040432130981970062),(981,72846488431799447537066040),(982,1035913683047817277),(984,1504246261309030447),(985,75264635295529717749399686),(986,16443138194),(987,869295345141883022),(988,126454307012635),(989,157235464552465),(990,132505715417264),(992,3481969),(993,1080987070167130256),(994,157787704016978),(995,1040445877024596103),(996,11806492703664302841873),(997,126456051392551),(998,752127529204236302),(999,136905573728361),(1000,1918659564040838266886),(1001,569520125813064409160893456398),(1002,3416435),(1003,166029410222094),(1004,936862532081139847),(1005,96218408665226),(1006,126458870390880),(1007,270243468587352078),(1008,1121528813870391501),(1009,132505379938511),(1010,172627352543258),(1011,1121515066753458342),(1012,932341341543014539),(1013,3416427),(1014,1666385741552508947),(1015,1085473625686335657),(1016,1085481323139809415),(1017,1040432681274736815),(1018,136901614207129),(1019,1085491220020134095),(1020,936862535235281035),(1021,1080943079768596527),(1022,64684320575451787437424774),(1023,968375087236817043),(1024,1062970470956474549),(1025,1040449725315760270),(1026,121510599155912),(1027,118211594494102),(1028,9150670557827942711496),(1029,123709622509772),(1030,8855486620552029077654),(1031,136904298930380),(1032,100616455241779),(1033,19193372686),(1034,9187577558973267247304),(1035,123709286916303),(1036,1360182748199043086),(1037,100617193644201),(1038,136905573990569),(1039,157236001456153),(1040,157783945461786),(1041,391846155748876313),(1042,216198623455789070),(1043,216198623455789073),(1044,117657945956491),(1045,1121528813870252208),(1046,132502963167313),(1047,9187559539076864024783),(1048,8523206506205483950226),(1049,6125540257300004097690147737665578),(1050,1121528813870317781),(1051,101167352111273),(1052,1121528813870252205),(1053,132506654793897),(1054,172627352502301),(1055,1035925232752582790),(1056,9187455941986816770182),(1057,106115154436265),(1058,118761685926023),(1059,114363102478471),(1060,932356186828890247),(1061,1085491219147604103),(1062,8486475169637500305608),(1063,1585329197751697487),(1064,3506368),(1065,1121520017039089872),(1066,36271648864106050285371436),(1068,11806492730053185994799),(1069,13208413754460270772294),(1070,16443400338),(1071,136904701575337),(1072,113812742193290),(1073,136904701305001),(1074,1044962121505947848),(1075,127006882062511),(1076,1121530463808970968),(1077,936862535235461255),(1078,1080992019110232231),(1079,75264118786712700272099528),(1080,1396163716999209010),(1081,106114683740217),(1082,1040450275608510671),(1083,136903359135890),(1084,157235464585233),(1085,1040444773285093514),(1086,1121530462130938039),(1087,47832514355229),(1088,1504311682318065711),(1089,136904298897592),(1090,10134487054),(1091,157236001447950),(1092,9187564033879257505968),(1093,106115489013809),(1094,828762948831158441),(1095,1819518574713471015),(1096,16644055137),(1097,1121523865061171383),(1098,1085490668452110510),(1099,118761685942470),(1100,132506654941382),(1101,136904701567177),(1102,132506990485703),(1103,132506990485680),(1104,7600707103106110111766),(1105,111610229284998),(1106,199018182058061),(1107,1121523865665069209),(1108,15503794342),(1109,1040449175492681903),(1110,75264524642103368145567896),(1111,1121502422705299632),(1112,1044962119358202024),(1113,100616455241874),(1114,188022327394323),(1115,1121523865665241272),(1116,136903762043084),(1117,72543555996133886220435598),(1118,40546322221735677706746069744627073152),(1119,8855486604058213810342),(1120,1121523865061089449),(1121,1121523315305357481),(1122,127558852731087),(1123,824257699667894444),(1124,9597616150),(1126,106115557130408),(1127,15717659148627495421599750),(1128,118761685901513),(1130,106115557064872),(1131,12953559208),(1132,1842034374364004401),(1133,157236001693710),(1134,819750800968704143),(1135,7464543302034975121872213387386988),(1137,130873009199294453656182826),(1139,199018181902347),(1140,14564352146),(1143,1121523315305160857),(1144,130306356682952),(1145,131957301878956),(1146,111225898316026437949849648),(1147,8486511180284925698087),(1148,14564319433),(1149,132506722214096),(1152,136903694680245),(1153,1121520016837714127),(1155,205060126621702),(1156,9187582063123053093072),(1158,972895730300936330),(1160,1116992773347090489),(1161,96768767647759),(1162,968387729405624455),(1163,27447746566),(1164,1747432393037717551),(1165,1441222253865246745),(1166,2398310943704054120463),(1167,1085463728873414798),(1168,1085463729074946190),(1169,932356186829086859),(1170,119311374639250),(1171,8486322025257252274310),(1172,96768768704678),(1175,1040428282691272873),(1179,170428060852246),(1180,9150670557827942441133),(1181,70428415436174596618125454),(1184,98416425255046),(1186,1040432681274695830),(1187,166029477404710),(1189,67707557569739948162424879),(1191,31131758528153741401669642),(1193,170428060852262),(1194,9187577545776375971992),(1195,15503319175),(1197,136905372786854),(1202,1035947225669755014),(1203,203417436610610),(1204,1121528814205796553),(1205,113259361722383),(1209,113260167282715),(1210,131951865233435),(1211,927847080649941007),(1214,12416573609),(1215,121510397894802),(1216,1117025214175502509),(1224,126456051818550),(1225,96768768532615),(1226,9187577558973266985127),(1229,53332488683585),(1230,1085491220020134100),(1231,1121526065158389941),(1232,1103505617925578959),(1234,199018853187631),(1235,136904701239465),(1237,1099008064873668765),(1238,1121502422369714342),(1239,1117024664621293736),(1241,1117015867252736089),(1243,16443400371),(1246,9187451444437322227862),(1248,106115221545133),(1249,96768768655499),(1250,101167352152230),(1254,9150666051475844939918),(1255,576949579437753854169768378502),(1256,113812943519882),(1257,8560298174177856389209),(1258,1884259),(1261,136903627759817),(1262,131957301805227),(1264,196819561537574),(1265,34156176172663297475444776),(1266,128106460790951),(1267,106115221594288),(1268,106115154485424),(1269,869295345209016488),(1270,130303940485286),(1271,15906463915),(1273,106115288719532),(1276,1040446426780582031),(1278,74962293209700666021634215),(1279,101167351849095),(1280,75264635363083714307678375),(1282,75264487559447543635320999),(1283,75264635363083714307678358),(1284,14462490573459618586630),(1285,1121530463808970936),(1286,8265069165717538734161),(1287,6789226069126523469958),(1288,828762948898177171),(1293,72543851081002966320513192),(1294,1049439880529477801),(1295,1121502422705234089),(1296,113643749955257346237980728),(1299,172627352502319),(1300,136903225057464),(1301,9187491977930661314694),(1302,16322417233370934451429382),(1303,968375087236792467),(1304,114363102224523),(1305,8486430115490425069607),(1306,229252201332783),(1308,136904768463032),(1309,1277979),(1311,132507057422504),(1314,828762947891437703),(1316,10847144907794660253719),(1317,30829527068746484547903494),(1318,109411956112216439707295793),(1319,233653469462570),(1320,932341891634380939),(1322,26105569286),(1323,1121530462734844057),(1324,1085497267669303441),(1326,1396207697397170198),(1327,136903694753973),(1328,213858702778378),(1329,1013430876934668495),(1330,13726043988679308247090),(1331,162181455118376),(1333,13872496542763753201720),(1334,767614100285683728870908674075),(1335,234211372563652614),(1336,1121531013564604623),(1338,1085495068646301872),(1341,1040432681274704047),(1343,75264487744095128357609640),(1344,1639371844329496620),(1346,4132561606105499009064),(1347,896302441981360580113029480488),(1348,15054209561986395963442),(1350,103916198355110),(1356,75264635291046463315312792),(1359,8560329681782592356519),(1360,9150404794861318774800),(1362,1121528813870317752),(1363,14362787863),(1368,113643491624268673533354039),(1371,1121528813870252237),(1372,98967926169768),(1373,1612345848115945519),(1374,1080963428250927248),(1375,8855364976073895190575),(1378,8855139796090580492315),(1380,132504104665261),(1383,136903694672053),(1384,10552465437457210073166),(1386,86443804561210571946672143),(1400,8892371093253386789040),(1401,8486452642841458229398),(1404,9664061455),(1409,127006546518185),(1411,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386472,get4 s2386472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192634c80f70dbd 0xeec17981571199 0x26523d7c0210532 0xbcc3d7853f8a7e) (w 0xeee01082990776 0x3d601080f51179 0xa409081150c91 0xeec09a816501ea)) (q (w 0x3d601180b90d4a 0x98c14c853f0731 0x1bac37a824484c7 0x1dd44d08874848b) (w 0x47c51587b31052 0x20c0038047048a 0x8c09d80b90532 0x1a94014826300b2))) (q (q (w 0xe6604588ae84c7 0x2e401481210c91 0x3d413183bb822a 0x250207ac6a50042) (w 0x2712131c01d00f2 0x15f425946498532 0x46c17b82fb1052 0x1f9c12388410a66)) (q (w 0xa644a08649026a 0x2964d68263014a 0xa644578abd1389 0x1a9407a83bb0042) (w 0x3d40108299151a 0x251c51a859e81eb 0x8421889bc84c7 0x1a5403088868777)))) (q (q (q (w 0x98a3d7c6650cf6 0x19be36e866f03ce 0x1de43c58ad50395 0x2b1415e85bf0b82) (w 0x98e33782630322 0x22bc0ed8651128d 0x4ec3528263058e 0xeec08f82690432)) (q (w 0x46414c80f504da 0x1b8207ac1210042 0x80c09c42638052 0x1a9407a8262857b) (w 0x25ac0c8823481eb 0x1b3c1ddc11912e6 0x1a9407a8abf0052 0x3d43678121083e))) (q (q (w 0x3d620f86a50052 0x9441f280a10169 0x28628982d31202 0x4e205ac2090579) (w 0x2d417982d7140a 0x9a408a811b0142 0x1e72050c299135a 0x29413640b58242)) (q (w 0x1b3c3e3837b090e 0x3d405a81210532 0x121c18987fc814b 0x155436987c706f6) (w 0xcec04884b3014a 0x1be44f489010732 0x46c14c82430452 0x29607a80b50142))))) (q (q (q (q (w 0x90e16b8203115d 0x2d412180a50271 0x141c4b340a581ea 0x9b4398874f132a) (w 0x42c36d80590172 0x16f43c586370c0e 0x1a744ba82c10b82 0x46c10c82530da6)) (q (w 0xbcc16380a1022a 0x2d414c80a50412 0x1f7428042bd81ea 0x9b439889950a0e) (w 0x1b6c02c86d90172 0x1e2c31b810b103e 0x3dc16085c10b7a 0x155436786990d0e))) (q (q (w 0x82417982c7057a 0x46c0908115014a 0x2d414c80a10432 0x14fc17940a181ea) (w 0x271414a817902ae 0x1e5a052c295026a 0x210c35286ab03ce 0x19e408c869f01ee)) (q (w 0x8d205ac79d0a9e 0x1a744ba881301ca 0x1a940c880610232 0x1e7405a86771086) (w 0x28407a8295014a 0x2d631080f4814b 0x22ec31181cf0719 0xcec0768a110966)))) (q (q (q (w 0x27a44808a071402 0xa642b485130df2 0x2014221837681cb 0x1b82076c52b0a92) (w 0x21f429e851114c6 0x15a44e2848701da 0xfd2076c30d0532 0x3dc16285a909fa)) (q (w 0x1e2c3d781910982 0xd042d887eb0bee 0xd9c2cf85a10b4a 0x47c08c8903128e) (w 0xbfc17e86e1081e 0x2314244853d0a22 0x6cc07685331126 0xb5c45781db0152))) (q (q (w 0x6dc09d830d0272 0xa642b486a5138a 0x1b3c55f83ba81db 0x29405086a501da) (w 0x3d43728555016a 0xcec04388be81db 0x1be44808a071402 0x270409c80f58a26)) (q (w 0x3944e241b38532 0x4e2072c29902b6 0x27040d980e514fe 0xa6405280a101da) (w 0x10043d140a1816a 0x204c3d740a581c2 0x5940a3886a816b 0x19cc2a8867881cb)))))) (q (q (q (q (q (w 0x59607b879681db 0x6ce09a8a1d02c5 0x13da0e7c8950141 0xa5414783a7147e) (w 0x374052420985e2 0x91c22382690ffe 0x13b42a483e30c62 0x29606282ef02c6)) (q (w 0x294179854309ed 0xe9c08f87770fee 0x1d82052c1210412 0x1b9c36b86850832) (w 0x12fa104c047074e 0x8241bc834115f2 0x8261d386a50012 0x824003808313a1))) (q (q (w 0xc2c27c84c303b6 0x194c199889d061e 0x47c09080a505ee 0x28406281cf074e) (w 0x1d2c2dd40838d9a 0x31401040a58dbe 0x13420e7c0a10c5a 0x27a409c87b713fe)) (q (w 0x20c0ff81211382 0x21ea104c1cf0142 0x27f409081d71386 0xa5409c84cd0ece) (w 0x73c104828f0532 0x73e050808303fe 0x147c0ad89f903ad 0xa6414a81390ece)))) (q (q (q (w 0x27aa104c1ff051e 0x8260ff82091382 0x82409a8133118d 0x28404181cf03fe) (w 0xa3c168863e8107 0x73e243886c8143 0x8260a082490d89 0x8d617e87bd1339)) (q (w 0x91e1b488b900a1 0x392124c7f90f45 0x155c42c428f82aa 0x1de2a88076852b) (w 0xe2a15ec43b084d 0xc12442d18aaa 0x60e2a781828493 0x128a17bc3eb0c19))) (q (q (w 0x504174430b8aa6 0x146c03b42e985be 0xc362a7832a80ef 0x1d12187c29314fd) (w 0x1c2c085432b8aaa 0x1a921a0c06103c6 0x15f4486436780e6 0x188c4ab83130006)) (q (w 0x23c41bc437782c2 0x18cc010438b8df6 0xe3601088910dda 0x25d42a780f70d3d) (w 0x19e42a786768733 0xf8e05c87cc8777 0x2d42c387790ea5 0xf8c13343e58d4a))))) (q (q (q (q (w 0x186c44b43e384d2 0xf8c24b847308a6 0x46408f83e50ffe 0x76c352838d0242) (w 0x4e40b182f309da 0x4321f1c7ef1592 0xc6c20387390172 0xbfc1ee82a70bd6)) (q (w 0xdfc1b4848d0446 0x161c3bc87d687cb 0x4ec2e28405016a 0xc00383e510ba) (w 0x11d41d6854900ae 0x13343b3851f08ee 0x1a941f182f113e6 0x48408c811f0106))) (q (q (w 0x21202bc163071a 0x270c0eb88ab08ba 0x15c0ff832702b6 0xe34090808306d2) (w 0xbb40d9813880af 0x188402b82d305ae 0x6ce061868480af 0x1d9a02bc0570041)) (q (w 0x27a409c81d702b6 0x841dd81ff0f6e 0x16403980630cce 0xe34041812100ae) (w 0x1a7c2a7869c8043 0xc9e4e081b680af 0x8414c81370266 0x287409c438d88fa)))) (q (q (q (w 0x1e942078acf0a72 0xa6404183890cc6 0xeb60908021023e 0x841f1c30f0271) (w 0xa6444643e588fa 0x8220fc1350042 0x13740e444278c92 0x4ec0a884830d4a)) (q (w 0x184c1f28135084e 0xff42f585e50b4e 0xeb60418303075a 0x54435286f50391) (w 0x17ac2d384270276 0x20c1b48a0d07fa 0x155423e83e3026a 0x28744e943e58042))) (q (q (w 0x4d41f2811b0fa6 0xa6404183ad07c6 0x11f41f585550042 0x1a921c6c38d075b) (w 0x4e40e4815182a2 0x1de44e283e58276 0x8414c810d0b0e 0x109c0f381508877)) (q (w 0x19d434480c30876 0x2c0c374443b9606 0x155421d811f08bb 0x48422e443b8272) (w 0x10ee2aa81390876 0x2a6422288f30a91 0x8414c81210236 0x21e043848c888b))))))) (q (q (q (q (q (q (w 0x11142b48a071402 0x2404169830f0956 0x10ec09a85130df2 0x8414c808306d2) (w 0xe361c6843b87d6 0x2d2222c5550dc1 0x16943c58445023e 0x76c4e2813b0392)) (q (w 0xb5c4e082f30d4a 0x4dc1f580ff0486 0x2d60108299071a 0x1f420e7c333039d) (w 0x89c0178483060a 0x2426e819f043e 0x1ba4011813b07ca 0x2c0c517826904ce))) (q (q (w 0xb0c09c821902d6 0x27a416382d70582 0x8414c8083115e 0x107c1f1402f8aaa) (w 0x7f409242438042 0x144c3a9878d0d4e 0xa641218b030272 0x1a92092c1db0042)) (q (w 0x76c09289c10ea6 0x16c43098779005e 0x3dc2c185850b0e 0x8414c86d91026) (w 0xbe07f80b50aaa 0x2b3c4e281cf112d 0xa6444184310a72 0x2d436b81258042)))) (q (q (q (w 0x27a4324402f805e 0x27041b340b58042 0x73e01082990106 0x48405a896b02a1) (w 0x54620f808306d2 0x25ac09c80f50d49 0x20c1b4812102a2 0xa8207ac0210532)) (q (w 0x18c353867303fa 0x73c07a808300e6 0x182a017c02f0aaa 0x1b920a8c0210532) (w 0x7cc40c402f805e 0x28042b441cf83b6 0x90e01082990a26 0x23041d684310d29))) (q (q (w 0x4e40ab817d0d36 0x20c33280630042 0x48401781190486 0x30c092869482af) (w 0xbcc35281db086a 0x19ec0ab82d71382 0xa64041811f0232 0x55e09d802f0042)) (q (w 0xd4c0188001009d 0x15ec2f4808906da 0x1694000c0bf0176 0xb540e786a5048a) (w 0x76c0bc8139033a 0x283434382f300c6 0x90c08882d90ce6 0x15540ab8699022a))))) (q (q (q (q (w 0x8414c808306d2 0x10d2018c13b005e 0x73c35285a50002 0x5e409c819d05aa) (w 0x90c16c82f303b6 0x19dc375838700c6 0x44408a81190d16 0x20c09d80310d3a)) (q (w 0x601780210532 0x8414c81371389 0x1a64195869c8063 0x109c48080a1081e) (w 0x401782990106 0x21c187404f8042 0x20c1b481351202 0x21e010829904da))) (q (q (w 0x13e000804f02a2 0x1e6434a83030875 0x199407a8389024a 0x46401881210d3a) (w 0x9b405c802f0106 0x13c01082990002 0x22bc29f80b48003 0x4e2017c0210532)) (q (w 0xa6420f830f064e 0xbe017804f8042 0xda4090896b0ec9 0x20c35281db0002) (w 0xc450d40898276 0x4e2018c41f0112 0x21e4e0815b010e 0x8414c841f0062)))) (q (q (q (w 0x2c0c09c4031805e 0xc445789e905ae 0x204a017c021005e 0x1a64269878b00e6) (w 0xb6400086a50052 0x20c01088af005e 0x21a014c9e902a2 0x13c20f80210532)) (q (w 0x98c35240298052 0x31401780010052 0x1f743cf40218042 0x259c37140298dd2) (w 0x1e6c366402f8faa 0x1aca018c5e912d6 0x1c32027c6850182 0x3f2041ca3b1042))) (q (q (w 0xe1c2e540438086 0x226060810c810f 0x1bca050c64d0d81 0x2d635c86c704f6) (w 0x19c207ac32b0de5 0x10c08140fd8236 0xc0c1fa403d807a 0x4960f186708087)) (q (w 0x279a0a8c3a71461 0xd920abc1fd0546 0x238a0bec3e10886 0x62e0ee818b0596) (w 0x22720e7c9090a91 0x13c425942438a82 0x28ec39042458672 0xdfc08c86cd0ce2)))))) (q (q (q (q (q (w 0x1b32131c4790122 0xa6635986c10f26 0x229c14f87f30489 0x4dc0ed81230532) (w 0xa8604882150266 0x14e4125c2710495 0xb0e0a081db048a 0xb0c0ad84230ed5)) (q (w 0x4dc17d85190266 0x1e4c36342c3842a 0x1f041ba84e90da6 0xb0c2f6848f0a9a) (w 0x4cc0ed82a10226 0x4dc17d851906fe 0x152404881410736 0xa860d881b508f2))) (q (q (w 0x225c246819b0f99 0x1a9417f824512d6 0x47c0f982630a72 0x1464150802105e2) (w 0x4dc0ed82fb0736 0x11e404885490266 0x26ba131c1b1036a 0xa86099833909fe)) (q (w 0xd74325819b0ef5 0x2a9c12742c38282 0x1ce42db82c30226 0x7cc0a085930b9e) (w 0x122c45888750276 0xaf41ee813303b6 0xee42a482630542 0x6c40da84790122)))) (q (q (q (w 0x1640b389268587 0x6e089801b0e1a 0x50400d864b0d81 0x21141b989268037) (w 0x173c39c801b080a 0x7cc0a082b10b26 0x6ac099813703b6 0xaf41f383dd05f2)) (q (w 0xee42a482630542 0x6c40da84790122 0x76c161865d0586 0x152413182a1057a) (w 0x6e0d881b508f2 0x205c45b82f10531 0x4dc0ed801b0a32 0x152423c82630542))) (q (q (w 0x22da00dc1b1036a 0x50409b85190496 0x1b1451086c882cf 0x15cc32281a10d8e) (w 0x23d436441ab8282 0x92e0a086c70d8a 0x139c24a849313c5 0x44c34542c389d2)) (q (w 0x1bcc3a6828b0d3a 0x159c262849a85ab 0x139c16181770de2 0x193411b82d509d2) (w 0x15343e081ab0496 0x1dac0b383cd057a 0x6c0108141042a 0x6740ed82630542))))) (q (q (q (q (w 0x2441bf85490a0e 0x6e0d881b508f2 0x1a94426803110a1 0x28c05c88a08063) (w 0xc424588650276 0xe9c1ee82bd0d4a 0x13c40fb82050762 0x4dc0ed801b133a)) (q (w 0x11e4048837f0a92 0x1ddc00dc1b1036a 0x1d7c35240318956 0x7cc3598aa70ce2) (w 0x76c0a080010406 0xc0c32986cc8003 0x42a6872508fe 0x91422a83eb091e))) (q (q (w 0x4cc3bb84af0666 0x6c01886e308f6 0x444b86d68003 0x6c22987770666) (w 0xc643f86b28003 0x600d80010155 0xbc4048c2710559 0xc441b740ab83b6)) (q (w 0x76c3bb86a50042 0x59e00d800103e6 0x2de09180b70531 0x7d435281b706dd) (w 0x115c09981db016e 0x225c19a88d10156 0x40b387770622 0x6e09b801b08a6)))) (q (q (q (w 0x2ae34982cd0d79 0x1c6205bc4190e91 0x21cc3f241238322 0x15ac2c185b1126e) (w 0x45c33841678b0a 0x6c61a682f48357 0x6d634282790d81 0x7d635e84610cfd)) (q (w 0x652101c1e509cd 0x6563ba837b008e 0x3d636a80f50dd9 0x120210ac2db0df9) (w 0x20aa0bbc17702de 0x1bf2122c76906c6 0x17a41b84263882a 0x1da40bc856e8543))) (q (q (w 0xe9c1eb42ad92b6 0x61c01542bd8752 0x61e14f8a448057 0x2182161c9fd03ad) (w 0x22ca16ac00900f6 0x2416a8027004a 0x14d428a81b685ab 0x19fc364829b053e)) (q (w 0x1bf42078417082a 0x5041d387e30d86 0x1a920dbc37f0042 0x504442429b8726) (w 0xb6e03088b30042 0x1ac407281b707ad 0xb6c09d815f02aa 0x19ac0a081bf0322)))))))) (q (q (q (q (q (q (q (w 0xb54004829b0042 0xe20dbc0210d7e 0x19c330429b80c2 0xa6e0f1829a85ab) (w 0xb6e34481130d35 0x19da017c02f0cb1 0x1bf437042f180c2 0x56400187da85eb)) (q (w 0xa6c2c940818102 0x14d41f382fc82b3 0xd6c21e80f31452 0x20414f80d701ca) (w 0x9c0aa815f003e 0x207a00cc1870032 0x246c48c801f94aa 0x173c0f280278d16))) (q (q (w 0x21442c981a10f16 0x1a9400580210282 0x15820aac27101e7 0xa1c39382cb003e) (w 0x50434386eb1236 0xe200fc00b0042 0xb442ee86df05aa 0x164c20884130686)) (q (w 0xdfc3c0415f8ae6 0x61e01081410dfa 0x57c16889170e21 0x61a0afc5730686) (w 0x504170815f13fe 0x140db800b0042 0x20435286d70006 0x9c326415f8032)))) (q (q (q (w 0x9e2c985cf0e4e 0x2c079801f02be 0x1b5c0018005036e 0x1a94428878b0032) (w 0x5042c985cf0102 0x140db81550042 0x20400c86d70006 0xa7c06b8268803f)) (q (w 0x1414f8a570f6a 0x28ec08b873682ab 0x50442886df0f16 0x20435280210172) (w 0x125c13881ba82bf 0x76c26582eb09e6 0x222421f880f100a 0xda442583a700a2))) (q (q (w 0x6dc18b80210282 0x61e0408003000a 0x203c402835f055d 0x1a5a0ddc005087e) (w 0x211c0dd847908ae 0x9c4178271059a 0x1e2c2e7818701e6 0x50400588510b26)) (q (w 0x6dc36b83170042 0x1a940aa8003000a 0x11ba005c15f0102 0x1f62005c00b0862) (w 0x3944594027803a 0x2040028317053a 0xa3c13640e5804e 0x20418b802701ca))))) (q (q (q (q (w 0xe7445c846e804f 0xe4433940e5804e 0x55601081ac81e7 0x191c20b83910cc5) (w 0x840a080f302aa 0x6dc01383ab06fe 0x1a9436b8003000a 0x2c07280190102)) (q (w 0xda420783a08033 0x13ac29940f38042 0xb1c22c8a710a92 0x252c3a6864d0d32) (w 0x9c407986fd0746 0x6dc04086a50032 0xc013837f01ca 0x2c0108141000a))) (q (q (w 0x9e06e84208033 0x2e00c800b003e 0x1c4a00cc1470815 0x12da00fc1e5078e) (w 0x1992072c48b030a 0x13c430c40f3823a 0x51e18988c50c46 0x58446e80231229)) (q (w 0x13449141558c46 0x42402f8a5482bf 0x246c5374187821a 0x6de1528250835b) (w 0xcba0ddc1330e7d 0x1e22128c839094a 0x13443042418482 0x57c528426986fa)))) (q (q (q (w 0xc2415c85d082bf 0xa3e16f81410dbe 0xad214dc0210d81 0x840cc800901a6) (w 0x8841e0850481a7 0x189c314855b0baa 0x5d426d84c908b6 0xc9401b8013034e)) (q (w 0x169c4f081cb0d62 0x1f542a687250b26 0x11ec18383510cb2 0x15616380548443) (w 0xa960f181170cc5 0x6561d383130329 0xabe031875d0f75 0x155434680c50d15))) (q (q (w 0x18c35742b58aa2 0x155435a42d58cd2 0xad434343118d72 0xc5e22286e4856b) (w 0x1b9a192c5510c8d 0xc9e1fc86850832 0x592199c42d0ce1 0x1a9434786690322)) (q (w 0x19e4062867682cb 0x209c33985510aaa 0x1aea19ac6a50bc6 0x50401086b90a9e) (w 0xad615a81408673 0xd0e39e87011575 0x132c2a443518f9e 0x304342435388aa)))))) (q (q (q (q (q (w 0x28ec30a870c86bf 0xd9e010863486cb 0x194a1b7c9b7080d 0x90e22a87770486) (w 0x15dc0ed84a71465 0x4844b580c1104a 0x47c34080210d5e 0x1e540c882430282)) (q (w 0xdc60b181408487 0x484340896b01cd 0x8436a86af023e 0x552073c141018a) (w 0x50401081270952 0x1ce439b41278fee 0x194c17f83270bf6 0x111c17d8141018a))) (q (q (w 0xcec09386d70336 0x47c1d381210fee 0x84121837101ce 0x39e0a080c5037e) (w 0x4dc09986551591 0xcd2093c0c50042 0xad4060871f1116 0xd940a082d90222)) (q (w 0x31401087a1044a 0x6fc07680610282 0x39c0a080c50322 0x90e0b3810881db) (w 0x45415a8a3b0182 0x83c01087a10236 0x50406280e701da 0x5042a182f281cf)))) (q (q (q (w 0x504062863881db 0xbcc08f82b2822b 0x1b5a107c1410042 0x202c0a080210062) (w 0x464018c4790d2e 0x150407684eb04e2 0x132c08a814102c6 0x2002057c141015e)) (q (w 0x13c4179820f08ea 0x2bc0a080c502c6 0x1e2c38640ed822a 0x4644b581c70b4a) (w 0xfec07684f703b6 0xda40a08191015e 0x50446b811501ce 0x6440398082815f))) (q (q (w 0x50416c82c701ce 0xbcc0c281628107 0x20c0a080af0416 0x64411283648107) (w 0x19a40f38164815f 0x6fc0a080210d72 0x155434c40e78106 0x22433d40ed8d3a)) (q (w 0x504010868f023e 0x193c0f386a08113 0x50401081cb038e 0xbc208ac0830322) (w 0x59603086730aaa 0x844138850706a1 0x1fac25e84d70b5e 0x1cf423d83430b3e))))) (q (q (q (q (w 0x155437741858a36 0x2a7c245420b8dd2 0xc9e04183168423 0x429584730a91) (w 0x84425680a90426 0x1ca2000c1410042 0x76c0c880a9830a 0x6fc04183270002)) (q (w 0x46440980888003 0x40e385a50f16 0x50419381db0322 0x60a083270242) (w 0x2bc36b815512d5 0x6fc11280f70f06 0x9c434b81410042 0x1c0a044c1410552))) (q (q (w 0xb142e086850f16 0x79c0c240af81ee 0x2bc34e869b0cca 0x20c0c882250112) (w 0x46409082f30556 0x619381410002 0x1a3a044c0ff01cd 0xc4409080890232)) (q (w 0x40a080210106 0x1a3c09080888003 0xb6404180210622 0x2afa044c1410002) (w 0x4540e3848d1102 0x16fc09d87790bce 0x64411282bf0fbe 0x138437240af8106)))) (q (q (q (w 0x20c4b580af038e 0x89415f85bf0ef2 0xddc0cd40af8322 0x6fc01088830e6e) (w 0x137455d867481cf 0x45417880610152 0x2bc08f82ed01ce 0x17043bc87250f16)) (q (w 0x64411282bf0b7e 0x404482c70106 0x1743e840a98282 0x77c13a800f017a) (w 0x7144a9825f0396 0x644256848b0276 0x2a1202ec16b044a 0x130425e81df04ea))) (q (q (w 0x82c23d81850b5e 0x20c0c8867700ba 0x82a057c16b0a36 0x1bd4339818500ba) (w 0x6440df80af0aaa 0x59408a405d8106 0xbfc17b40af8106 0x103c21c84890dae)) (q (w 0xad4057885f095a 0x18942fc856b00ba 0x16fc2e085bd0ef2 0x2a409c8225057e) (w 0xb5c16381910042 0x2240a0800105a6 0x1c0c08d82b480bb 0x89415f85c10f16))))))) (q (q (q (q (q (q (w 0xb1c041819101da 0x2240a0800105b2 0xfec02e400180ba 0x4841dd40018002) (w 0xb142e0878b05c6 0x1e740c881410732 0x20c0008339044a 0x43ce81410232)) (q (w 0x151c4aa40018106 0x1760a0802108e6 0x20e167821f0581 0x1a94179897d041d) (w 0x22631c81410002 0xd4c0b184eb0061 0x22412685490c42 0x50408c82f304e2))) (q (q (w 0x11d430140318c72 0xc631086390062 0x1a9401881ff0c41 0x1c0a018c1410002) (w 0x13c3428a3b02ce 0x50401086b30d2e 0x15ac52e848c8113 0x93c231858505fe)) (q (w 0x46436b84b31476 0x14cc2078431087e 0x287c151851314be 0x1acc112804f018a) (w 0x1a94018811f0042 0x222054c1410002 0x2a409c81f30232 0x1a940188a1f023e)))) (q (q (q (w 0x31418b81410002 0x162a018c1410062 0xbbc018408980c6 0x235c01840a98282) (w 0x6ec51c40af8282 0x2a405782a90062 0x2f60a080010d4a 0x74c3f485b30011)) (q (w 0xb5c00086a508be 0x58a073c1410062 0x2bc00086a50376 0x90a057c1410152) (w 0x2bc02b835f01ee 0x2f408f803105b2 0x18e402bc0a90282 0x2a406283168153))) (q (q (w 0xc4202bc14100ae 0x50401087a1018a 0xef43e2810a8153 0x28a4437899105aa) (w 0x1e9c4618a630a0e 0x10c402e8883103a 0x484154811f0dae 0x4e4057833901ee)) (q (w 0x1a3c05482d305ae 0xc416c802100ae 0x25c242405d8282 0x2644041813b0ac2) (w 0x1abc07381d3012a 0x184c2f386b70112 0x16142c3892f0b62 0x6240c9818d0b06))))) (q (q (q (q (w 0x19f4411881f07d6 0x48433480f700ba 0x2a408f80af0d72 0x4e4347816b03f2) (w 0x4352802100ae 0xb4c16c82d7058e 0x63c000c1410062 0x15e00088c88063)) (q (w 0x119a02ec0010d95 0x430740838002 0x25e00082ea8113 0x14a2054c0010a4d) (w 0x429240af8002 0x39e00084e6817b 0x1392076c00109c5 0x417341158002))) (q (q (w 0x50600084e88243 0x177a0aac0010b99 0x42e841658002 0x616000857282cf) (w 0x196a0c7c0010b25 0x432c41df8002 0x7ce00084d283cf 0x195a105c0010a99)) (q (w 0x436f420f8002 0x90e000891a8427 0x1c1213ac0010df9 0x438342a38002) (w 0xad600085ca8553 0x1c52160c0010b75 0x432642cf8002 0xb6600086b085ab)))) (q (q (q (w 0x11a2171c0010f91 0x438c42e78002 0xbb600086fe85d7 0x1caa177c0010e35) (w 0x439642f18002 0xc5e000873a8623 0x1f2193c0010e85 0x4029407d8002)) (q (w 0xcd6000851680a7 0xe219cc0010975 0x40d040398002 0x4f6000813c8343) (w 0x1dc21a1c0010bf9 0x401a43518002 0x36000800c806b 0x1d521a9c001078d))) (q (q (w 0x418343658002 0xdc600088de860f 0x1d42172c00105c9 0x405243778002) (w 0xa60008028814b 0x8521a0c0010681 0x418442158002 0xcf6000833c8613)) (q (w 0x3a2050c0010141 0x40ac40e98002 0x48e000812282b3 0x21a1c4c0010d05) (w 0x400f40878002 0xbe000802e803f 0x6b2101c0010405 0x417a41ad8002)))))) (q (q (q (q (q (w 0x98e000826285eb 0x19aa000c0010441 0x68c39e42219542 0x175c30e81310942) (w 0x80c0a08359065a 0x68e0f287c10ef2 0x80e37281910ee5 0x168c06c843906dd)) (q (w 0x682196c29f0f1a 0xb34184435983de 0x254c2b581de86df 0xe4648881a0871b) (w 0x293a1c9c22502cd 0x12f21ccc20b08f6 0xe6e105862513aa 0x1b841d1c4150dcd))) (q (q (w 0xe6e261839a875b 0x1f9c0de43b18312 0x22cc20084df09da 0x1dac433806d03ae) (w 0x65c022800702b6 0x169c0c743b9835e 0x9c41c686b28777 0x150c0d781970b2a)) (q (w 0xa6e14d813b0d82 0xf064f684ed0915 0x1acc2db827b12a5 0x40a1e3c18f0dce) (w 0xf1c14d43cd8166 0x65c1e0815b0276 0xcba14dc3b1035e 0x129441588691172)))) (q (q (q (w 0x132c1e081cd0536 0x14ec0d781970762 0x24c10a86e08537 0x14c43fa840f005a) (w 0x11401f80030a66 0x7341d889a70a76 0x150442981af032e 0xb614d89dd06c6)) (q (w 0x225c206843901bd 0xf2c001802d13ca 0x1c14d89dd05f6 0x6bc0cb83b102b6) (w 0x894067825e805b 0x63c2db86b30127 0x4ec0ad802d0dae 0xb60d781970762))) (q (q (w 0x297c19f840f05e9 0xd8c2a0885302ae 0xb418d829b13ba 0xec44d384df0006) (w 0xee414c81af032e 0xb44f6831b03b6 0x6bc0cb80030762 0x55e1e386c0805b)) (q (w 0x55c179827108d5 0x56c0e6818f0b6e 0xa6c01689cd0276 0x6bc0cb80450762) (w 0xb60d781990a86 0x2a9a0abc40b0dad 0x1b9a0e6c0b90f12 0x2c42b581b70eb6))))) (q (q (q (q (w 0x17d415f86850b7a 0x1b0435982cd044a 0x8b41e686970dc2 0x200c0ad88310dae) (w 0x14ec2a085430312 0x54401f8049000e 0xdf417f837f0716 0x13ac0b189ef008a)) (q (w 0x28c427789c30276 0x6bc0cb8199005a 0xfac1518758807f 0x270c09d803f0aba) (w 0x28c41be84ef05fe 0x65c4f78003008a 0xfe01681af0332 0xfc4ee8363085d))) (q (q (w 0x41a01fc1af005a 0x47c1af40458efe 0x12dc24886e28093 0x24a40ed81f90282) (w 0x270408d8671072e 0x1b9c10587c10dca 0x122c0c082f28163 0x289c3e582c7096e)) (q (w 0x1acc112818f0ae2 0x47c37041078276 0x1b0408386a50162 0x9fc13d813b0d0a) (w 0x8940b3825f04e2 0x1b9c0c785b70d66 0xfb420286d68163 0x1c8c14480af081e)))) (q (q (q (w 0x259c2828509077a 0x2714133822f0432 0xbfc23d80210d82 0x504191813b0122) (w 0x131c262885b13c2 0x1b8c26c847b0922 0x1b940ed881b037a 0x1f5410587250f82)) (q (w 0x1b9c0ef870f03ce 0x34c0e940918042 0x34e4c982611386 0x278409d89c3141d) (w 0x34c53d86e30922 0x1c9437280911326 0x2e405886e70416 0x11ec3f6894e8123))) (q (q (w 0x12dc19e86e30066 0x99c16481350432 0x1f540c588e3138a 0x71c101813b03ce) (w 0x2c401086c103ca 0x1a940c886e50172 0x34e0c785a70122 0x131442d832306ad)) (q (w 0x11ec0c1813f14d6 0x1b8c26c82cb0592 0x34c13880e50112 0x1a9410181e50276) (w 0x2c401086c10122 0x169c2e786e50172 0x82c39287c1031e 0x22637381df0e1e))))))))) (q (q (q (q (q (q (q (q (w 0xfc428288110161 0xbfc20586d707da 0x11ec186885b081e 0x1c9437280e50dc6) (w 0x1b9c0f387d50416 0x2782048c2710112 0x6f437180d38922 0x8436082030d4a)) (q (w 0x4ec0bd89530d66 0x169c37282710122 0x82c392818f0b6e 0x80c35240918dce) (w 0x4ec010815b0d82 0x644536833c81cb 0x1c4c2908140827f 0xbcc37081db072e))) (q (q (w 0x4e433882d3023e 0x1a944e0811b02a6 0x9fc3608685027e 0x1acc11289530eb6) (w 0x4ec06986e301ca 0x63c2db85a70dca 0x1b9c10587250f82 0x24a4352411b8122)) (q (w 0x4cc0c0813f02a3 0x34c37184b70916 0x63c2db85a70dca 0x894373820b0e4a) (w 0x22408d826d0d66 0xbfc0ab413f8122 0x216c282840f07de 0x4f20a9c47b061a)))) (q (q (q (w 0x26416581e5119e 0x41c19e8a270d82 0x6ec05e86a50a16 0x122c0b5848f0302) (w 0x95c0a986e3096e 0x2c4112813f002a 0x24408d826d0d66 0x1c943ea870f0112)) (q (w 0x82c0f381df0ae2 0x22637286e7031e 0x76c17982ab009d 0xa5c36081050ea6) (w 0x169c19e8a27058e 0x157a048c18f0ae2 0x166404a835101f6 0x5740a680090312))) (q (q (w 0x76c0b689c303a6 0x256352813b08fa 0x44c3ac81010dc1 0x41451d88db009e) (w 0x5040c7873904a6 0x2c6372820b0f82 0x8f404e89070a1d 0x64c280850507a2)) (q (w 0x2c41a882f10972 0x123c0488095022a 0x4ec00a848b091a 0x146c372895304b6) (w 0x16dc11282530112 0x1f5410587c1031e 0x241a048c47d03ce 0x2562828a65013a))))) (q (q (q (q (w 0x2c607388550229 0x18ec06885ef0789 0x2541e8809d01a3 0x12e4280850514ca) (w 0x64c0c682370162 0x1f04112835105e2 0x39e0f387d50416 0x299404a83d101a1)) (q (w 0x2c425c85010a0a 0x4e44e086c0812b 0x2c6138822f04e6 0x8940c9818d0129) (w 0x79c3ea820b0f82 0x1b8204ac0e70132 0x103c25587770666 0x144c52f85330a92))) (q (q (w 0x270417981fd0272 0x1df43604099934e 0x130c29d837081a3 0xafc16380d10132) (w 0x146c0738105012a 0x18240c78571044a 0x11f410587c103e6 0x2564d380b104e2)) (q (w 0x3464e088d505e5 0x158415f819314c1 0x34436081e905c2 0x2c404a81db02e2) (w 0x63c2b88225134e 0x41419e409584e2 0x95c04a86a50fae 0x2560c785a7044a)))) (q (q (q (w 0x1d0408a84c714dd 0x1b02073c20b0f82 0x1d4c0ed81e505e6 0x289c163823701ce) (w 0x15c42d38143067a 0x16dc12f816f04e2 0xb8415f40e7831e 0x3440e986c10312)) (q (w 0x1df2068c27103b6 0xb1c04c86c10022 0x53453284b9057e 0x15842b385970c82) (w 0x34408a84c3098e 0x12b407386a50162 0x4ec0b7848b091e 0x244138809504be))) (q (q (w 0x22428d86e508fa 0x63c2b885b7044a 0x82c3e081f30c12 0x6ea048c1e70faa) (w 0x2aec25986a50302 0x14cc29a848f0676 0x141c10587250112 0x89404886e312ce)) (q (w 0x1b5a04ac1e70faa 0x123c406847f07e6 0x103436b40998172 0x2e41de82ff07e6) (w 0x22e40d885f08163 0x124c17b86d7078a 0x14c420780b108fe 0x274352897d0132)))))) (q (q (q (q (q (w 0x9c44a9825b0f96 0x141428383d1012a 0x244371847b12ce 0x16dc2fc87250faa) (w 0x63c0f9820b03ce 0x2243728253044a 0x90c46c8a888123 0x9c414f8685012e)) (q (w 0x146c4b385070a66 0x25623d80210d82 0x189404b8a4d0611 0xefc2eb40998416) (w 0x22dc218834d0dae 0xf3c22785fe813b 0x1b844cd827506aa 0x6740988567013a))) (q (q (w 0x80c35288370272 0x103c283813b0552 0x9c429c8533138a 0x1be404a821f0132) (w 0x1b9424784950926 0x1acc01086c10112 0x6142e3847b0122 0x79c3ea818f0b4e)) (q (w 0x26609a830e812b 0x25c1c4816d1459 0x4e4342819d0486 0x2714138829d053e) (w 0x11fc09d80170132 0x171c392809513c2 0x11f40c2847b0416 0x8436080890dca)))) (q (q (q (w 0x1a5a04ac0910d66 0xb3435289ed1356 0x684184838903b6 0x1b9424588a90a5a) (w 0xa4c09c82710d82 0x8404a86e300da 0x1b604480910d66 0x56c2ce865f0d49)) (q (w 0x1b94138806d01ca 0x24435980210d82 0x392036c0950dc6 0x1b8c04886b30776) (w 0xddc36b4099812a 0x2e43f3840f0802 0x123413689c505fe 0x254371806d0132))) (q (q (w 0x1b604480910d66 0xbba048c2250679 0x9ec09040958336 0xcdc47d85488133) (w 0x13344d582dd0676 0x267204ec1370c62 0x15242888223039e 0x2c616e84cd08ae)) (q (w 0x15ba017c225005d 0x346099876903ee 0x94c2a48507005e 0x1162017c2dd099a) (w 0x39601784cd12d2 0xdfc22582b50dc1 0xbe01780b101ca 0x227444c409d813a))))) (q (q (q (q (w 0x59a058c4cd08b2 0x396360822504f6 0x1b32073c4070172 0x1fdc0898671012a) (w 0x10542324095822e 0xc2c1bf80950dc2 0x94c1f586c104f6 0x1524283809d024e)) (q (w 0x25626682dd0162 0x49c04a80e70dad 0x4dc28c83dd013a 0xb740588549005e) (w 0x25601786e7099a 0x1b1204ec7850de1 0x169c04e84710f0a 0x1d9c35281db031e))) (q (q (w 0xbc09380951302 0xbf42918548805f 0x133444f81370a32 0x89451d8782812b) (w 0xf6c04a409d8dae 0x27405184070a92 0x9c415980f101d6 0x31416b82051592)) (q (w 0x1334099813704a6 0xcc42034095805e 0x2e41d98437013b 0x13dc04783af0726) (w 0xbc2668129040e 0xac04e408f812a 0x2e41c9402b8632 0x13dc27a82230056)))) (q (q (q (w 0x10cc00d8a590ece 0x4dc15884cd011e 0x23e04a813304a6 0xdfc1a187ab0d3d) (w 0x63c2e782750d82 0x63c2e782910746 0x28ec048409d8dae 0x2c6352802f0147)) (q (w 0xe9c18d813b0719 0x24e40ae84f7013a 0x25401784cd03ee 0x84a047c0b1011e) (w 0x11204eca3b019e 0x18c00480b90aea 0x88c1db80d50056 0x13dc27a815d032a))) (q (q (w 0x10cc00d80b10ece 0x88451d809d0dae 0xac401784cd023a 0x23c1128133026e) (w 0x75a00dc253012a 0x354352891f1062 0xedc04683b30106 0x81c2ac876709ee)) (q (w 0x133409b81291476 0x23c129801b005e 0x98c373402b812a 0x1a940fb84f706fe) (w 0x1e3c01586d70146 0x1334129808f0036 0x1a4a00dc095005e 0x1b02015c6bd06de))))))) (q (q (q (q (q (q (w 0x94c0ed80458722 0xa9c3a08044811b 0x179c09d848d05fe 0x94c1ae89530416) (w 0x1161bf818f0b6e 0x11401583a70259 0x1334046876709ee 0x94c00d835d005e)) (q (w 0x1d1c360401b812a 0x8940c78571057e 0xbc09986110312 0x94c00d80d1012a) (w 0x184c55d402b899a 0x1a9404881df0f72 0xbc27a848f0056 0x94c266801b01a2))) (q (q (w 0x1ee40a282d88057 0x7dc35280910322 0x344017802b03b6 0x6e12984cd0036) (w 0x18f430f825514c9 0x9cc13b858f0ace 0x2f42e481208057 0x292412c402f84f6)) (q (w 0xe7427b404584b6 0x1054186408d8996 0x25608e8668811f 0xaa204ec37f04e9) (w 0xc02051c3bf07aa 0x93409c40b18652 0x7ec0fb8aa510d2 0x39e42f85ec81ab)))) (q (q (q (w 0x7ca078c3890dd5 0xdfc076410787d2 0x37606e839481db 0x188a08ac29f0ed9) (w 0x46e40a853504c2 0x15e05c805706f9 0x486338806100b9 0x17c0d641278172)) (q (w 0x25c0868109050e 0xb2c0c785cf0e72 0x17e01086850d82 0x19c402f80210141) (w 0x2402681d503b6 0x1a9405383ff08de 0x2e402b80d9024e 0xffc23780a71146))) (q (q (w 0x11bc004405f80ae 0x1b0a050c0a707fe 0xf7440a805301e2 0xeac1d286230d4a) (w 0xdec0ec83a9073e 0x9c41ff846f0042 0x28402f807904c2 0x15e02b80a1009a)) (q (w 0x14143ee872f00f9 0x99c10c81df0c6e 0xffc23783bd0c46 0x1ba424880288143) (w 0x14dc02986ed0dd6 0x1d8a014c13b10da 0x11bc05080290236 0xeac1d283dd07fe))))) (q (q (q (q (w 0x15c1bd83a9073e 0x84a014c05f00f2 0xa400440579476 0xa605383ff08de) (w 0x1cdc4d983a908f1 0x7cc2fb878b07ee 0x20435286d703be 0xef405c80e10016)) (q (w 0xa4053897f124a 0x17c06b800880bf 0x44c02b405f814e 0x98429b80530dc2) (w 0x1ea40ec87e91276 0x20a400180b90bb6 0xf241ee82f9124a 0x11c02680a70052))) (q (q (w 0x644137404780be 0x160c2d886c10d2e 0x1b0203cc24f1476 0x43c163867105da) (w 0x11c35280790206 0x8405c80410096 0xf241ef897f1052 0x106053802900be)) (q (w 0x43c49181210d49 0x20a405c804100ae 0x1b5a014c02900be 0xbfc1de80b9020e) (w 0x682014c0290806 0xaf4030824b0442 0x18bc1d383a906fe 0xc20e4041830a)))) (q (q (q (w 0xa4071801d004a 0x7605383c905f6 0x57a012c26903b1 0x1b9a023c161028e) (w 0x249a025c6b301ca 0x11c0b4807f04d2 0x43c02b4047921a 0x37c32980470f86)) (q (w 0x29c01480b90046 0xffc201889705f6 0x1fc0124023803a 0x1cdc087824e804b) (w 0x9435281f30f16 0x29c05c800301be 0xa400e80230806 0xd2c42480088047))) (q (q (w 0x225c17d80a70046 0x8e00e83ff0806 0x2e402e805910c1 0x172012c01d0806) (w 0xc35281610082 0x47c20180b90492 0xa4012800301be 0x10600e8023014e)) (q (w 0x37c02080eb10ed 0x29c01480250006 0x3ac3c6804a8083 0xdec40b83dd023e) (w 0xc06f804100fe 0x742018023004a 0x7605380b90052 0x1db2011c1910669)))))) (q (q (q (q (q (w 0x16041a140258962 0x745834029819e 0x1c94105401d90ea 0x11e166883c8083) (w 0x1cca025c05902a9 0x15e189801d0852 0x141417f83bd0811 0x142c30b405f88fe)) (q (w 0xfda030c0af0152 0x2d41844079813e 0x27e0c285c7052a 0x28636983b70711) (w 0xe141ba811d11ed 0x11c435b81830922 0x1de43e081c90ede 0xd7405081e50416))) (q (q (w 0x1ad2053c2df0712 0x1adc0c18385023a 0xb7c1ae81e50d76 0xb7c08e835c8153) (w 0x213c1e981a281af 0x35c3c780f5070a 0x2a84054871d04ee 0xe2411b80a700ca)) (q (w 0x27c0f986090416 0x156a032c2df0142 0x72a035c07100d6 0x8cc48c806b056e) (w 0x97412c84710136 0x1ae435086f3016a 0x77c2b580a100ca 0xb7c04f820b0ef2)))) (q (q (q (w 0x1ae20a832480cb 0x2142038ca111389 0x204a04dc7b10bd2 0x5242b1409f8382) (w 0x33c438825f111e 0x1f5c48e82d88143 0x28ea053c20b0ef2 0x841d040a981fe)) (q (w 0x35e0628246816b 0x20ba06cc5b31251 0x1c01e40df874e 0x1a440188812800f) (w 0xba415d81c6807b 0x173c2d3810b01c3 0x38e428818f0f16 0x2782072c0f705d5))) (q (q (w 0xe40c740418082 0x56c100849c8073 0x3c608b896a81d7 0x239a07ac0c30cc5) (w 0x87411f4103868a 0xb24141850d015a 0x16642af85910b1a 0xa840f940ad8296)) (q (w 0x9044a241078606 0x1f942dc80988213 0x9c409d8258821f 0xb1c0c482f303a6) (w 0x16d42e087e5058a 0xd3c15a411b844a 0x7cc2f4838106da 0x48610685e0823f))))) (q (q (q (q (w 0xb24165816d03e1 0x49e04c84710eb6 0x75c0ec817f1571 0x4b610086a48253) (w 0x245a01cc1e50071 0x109412f413380de 0x63c02e85b700b2 0x9d44168316826f)) (q (w 0x4fe0fb86a4827b 0x1e2006c0330019 0xc8c009803306aa 0x84c02e81650bf2) (w 0xbd437081f306ee 0x1e2c2e3800c8027 0x84c02e81b50afe 0x1b0435981f3030a))) (q (q (w 0x1e649086a4801b 0x1a4085803b020d 0xdac1c18043068e 0x33439c85f70bce) (w 0x77c105816504ea 0xee1818365031e 0x41e0a685630b35 0x157c03480fb05c9)) (q (w 0x97c13e814d0b32 0x63c2db8225126e 0x2bc38b89528283 0xeb436b40af891e) (w 0x1c2444780d2828f 0x2c42eb86e5011e 0x77c309847b0146 0x23e0b2827506aa)))) (q (q (q (w 0xd141fe806f0ba5 0x1bdc1c2836b116a 0xa2051c84f0606 0x1acc34b86e704f6) (w 0x2c609489448053 0x2c2022ca670089 0x43a058c15b0212 0x1b043738697059a)) (q (w 0x42c02c80b10d66 0x7cc35280b90f16 0x42651d80830426 0x42c05c80590161) (w 0x2c60f9878b0426 0xdfc1c380eb0ce1 0x106c1b585fe81d7 0xbfc075871301de))) (q (q (w 0x182422685e910ce 0x3ae37086e703e6 0xe1c077c40f055d 0xe4c0938061154e) (w 0x11341128099034a 0x1b9c359879304f6 0x11f407586e10d82 0x1e2c08480ff09aa)) (q (w 0x173c0f986090bd2 0x614322818f0b6e 0xbc0a740eb837e 0x166424f85090592) (w 0x157c30f85dd1232 0x78400a85650ab6 0x38407d80f90fae 0x113408f8083025e)))))))) (q (q (q (q (q (q (w 0x1cc37086c10dce 0x173c2d380eb0d4a 0x7cc0c7878b0c12 0x561b484d508fa) (w 0xa2c18480550179 0x1dac1e08685091e 0x56c51d811308ae 0xbe0c286450162)) (q (w 0x59c3518113009d 0x1b04359822504f6 0xc4202ac18f0b9e 0x1a9403981590356) (w 0x1b9c3608055005e 0x13c45184015802a 0x56c3d482c30fb6 0x76c02587da805f))) (q (q (w 0x2bc2025c49d0bb6 0x19c40e283ab03b6 0x63c0ac81910b4e 0x188c433813b0d4a) (w 0x73402540558626 0x1c409c82710452 0x1fc24e800903ee 0xf04454802f06e6)) (q (w 0x20441d88670ed6 0x1f5a017c05502b6 0x12341bd813b00b2 0x16ac02384508097) (w 0x53c13585990432 0xa0c14480a70276 0x29e0c8825304e2 0xefc05380e90279)))) (q (q (q (w 0x33402582ff07ea 0x4c1aa80b90192 0x1b840a3816504c6 0xeac05b8685023a) (w 0x169c2b886710bf2 0x6140c7815910a2 0x15436b802f0d4a 0x1b3437386c108fa)) (q (w 0x4ec057402f802a 0x7431188c5081e 0x1ac19480608097 0x9ec37083ad1562) (w 0x2dc34240558dce 0xb2c02a83a70226 0x171c3228099012e 0x21c42da85ad0c12))) (q (q (w 0x11f402586d70052 0x9ec00a86cd09aa 0x1acc11286c10dce 0x1aa200ac089005e) (w 0x20ca014c1ef072e 0x17a4077402f8322 0x63c0f982750e72 0x7e1c2801e8097)) (q (w 0x1740f481ed0f0d 0x1cc01c40558f26 0x12e1c3804a8073 0x204c36d806914c1) (w 0xafa030c5ff0b12 0x1c4004406b831a 0x226065810c80e3 0x25e02e81330425))))) (q (q (q (q (w 0x25c06580c70ac9 0x4340788326814f 0x2462057c1f30f16 0x2c608580e114aa) (w 0x2de0c285c70d45 0x2ae04180ab0245 0x1a941ca826507b1 0x101c05b82710156)) (q (w 0x1e2c12780b91476 0x37403b40ab83e6 0x1b9c37086a5016f 0xe5457940bd825e) (w 0x1b84205840700a6 0x6441cd88088193 0xe5447486a5100e 0x9d41bf8053000a))) (q (q (w 0x2e406486e1081e 0x160f9878b017a 0x51c371803b0d99 0x1437080150dae) (w 0x392002c6b3002a 0x47c0304053859a 0x11342848063010e 0x1b9c3718967024e)) (q (w 0x1e2c0c286050b8e 0x77c31b856b03e6 0x1cc0114061844a 0x1b3437080610dc6) (w 0x13540028023802a 0xc5413186d6800b 0xd2c1bc837d06fe 0xe00187f108da)))) (q (q (q (w 0x16403d812501c5 0x1dc04086a50006 0x1acc00280150dce 0x147402f40038dc2) (w 0x103c371896708f6 0x2e4067813d0dae 0xa3c309863703b6 0x9ec11281df08e2)) (q (w 0x1b8400180150dce 0x1b3400f86e48007 0x1b5c0808262800b 0x32c1648a4a803f) (w 0x2643ad81e903da 0x1adc112847100aa 0x15ac0c285c70da2 0x14352405f83be))) (q (q (w 0x54373801f016e 0x8c35c40058006 0x298404b401f8006 0xc142c485dd015a) (w 0x7b4081847f114a 0x106c248847b03d2 0x213c02f80d306a6 0x113400f83850656)) (q (w 0x1403286cd0dce 0x77c30981850c0a 0x54001823b0fd6 0x1b94263808e800b) (w 0x51c23d89a50dce 0x9c35286d70dc6 0x8ec3f5807d0102 0x1acc00280150006)))))) (w 0x3f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4021854117866118660134),(1,1117025213772988481),(2,9150593980139051950145),(3,8117414155483744428171),(5,136903090692231),(6,7084369463005438746646),(9,123151208603670),(10,16644890816),(12,69521204589650608743833750),(13,16174653495),(14,127008090284239),(15,9150593972436094951478),(16,1581239),(18,9187564034427402395801),(20,15200662114420499423249),(21,61484056204829929571723992932211417132),(22,15906488491),(23,747746613439941906456316862508),(24,287),(26,270244567629119506),(28,62127709102127),(29,463924093839401039),(30,105563585773582),(31,1941675),(32,6980165670),(33,12618036865563303231567),(34,6287799533827022899667315317899304),(35,172627688046621),(36,123708010586135),(37,118204010192913),(39,12215058455),(40,9187564034978701901902),(41,4362420253),(42,508950192964689942),(43,1040455223410811022),(46,180238),(53,172627352502317),(54,240),(56,828762947891314822),(58,23575750664013640577925126),(60,1085462629361762350),(64,113811735830663),(65,5301985306),(68,157233853874183),(70,132505044361392),(72,3691372570),(73,170430141227046),(74,1013409981984587792),(76,1441218405574606903),(77,864735114222420015),(78,14026547288),(79,1288056434617311261),(80,6287836686234260446678971253407754),(81,58492969225598849476556813701491581000),(82,101167351169050),(83,224855429931018),(84,237595),(85,69521204589668202540621980),(87,123708882935830),(88,792372909593854653166228979718),(90,1121528812863414350),(98,16712081601),(104,9187564045975428710573),(105,1612355194636263462),(106,9187564043225642967215),(107,1121528812796502220),(108,96768768704647),(109,972895731307700371),(110,118209782341767),(111,1121522766153654479),(113,864726865804648462),(115,75264192600711141422186648),(118,1657439569421631592),(120,1013423176392499215),(121,1013395688333213712),(122,684626314036174864),(126,12953264144),(128,131955220553809),(129,199018181943307),(131,30829305680793252013359110),(133,19193348110),(134,19193315342),(138,1121523864993980569),(141,15791282218592226435098),(143,53331616178190),(144,1085494517749325969),(150,132503030603822),(151,157243987582998),(152,222104838832168),(155,788205804783550486),(159,132503030833198),(160,299612320030295486485401583622),(168,96768567328814),(172,4362461201),(178,6510313560),(185,108208048162776981355307078),(187,1612345298024603689),(190,1085495068377948360),(194,413),(195,213874204917777),(199,432),(208,4362534960),(214,96716463844080291867205638),(217,10201260055),(220,1121528813870096557),(239,420),(243,416),(248,33851841631294956146851856),(249,428),(250,86445797025779051504599087),(260,1035933475196633138),(261,424),(263,3355787290),(264,1044962119358226606),(265,213014),(267,126456722907200),(269,19647073908766206983225350),(273,132506252378321),(277,9187514495932623872204),(282,8892344074404670046384),(285,3408064),(290,1121528813870227632),(295,19194413078),(296,9187564043225508987053),(314,6510280784),(322,1035934027704221720),(326,8486466157489234174016),(338,68007870315544916653367320),(342,9187564045975428710574),(346,6510313552),(352,4026941466),(359,4026941487),(360,1855545175393804336),(362,4362567728),(364,26391433527334),(365,1035951616198672408),(369,1441187618644942865),(371,5301985302),(387,6577274922),(388,4362567736),(390,544997684231733304),(399,69521130766659259036942470),(406,136903627563161),(407,1044962121505972430),(412,13825605654),(414,3355828250),(416,292766964282245137),(424,3691331610),(428,62126769504273),(429,113813212414094),(431,10200997911),(435,1288153201438744630),(452,62126769504303),(455,9187564043225710379214),(460,7248601130),(473,132505379938449),(492,8486470661086043586694),(510,12322888959833724805134),(542,136903761952921),(548,1441214007528063023),(557,4132561606655254822952),(560,1288077327485755417),(568,66524816007216),(615,9187564032779745624237),(623,130304208887976),(637,75264635367604908268863694),(639,136905641001160),(641,123709555343560),(674,9187564045975429062872),(677,1121528812863414441),(686,8486466158039661658246),(688,213308745809960),(689,222652312666118),(691,224853617901608),(693,3449143),(694,927827844632526872),(695,9187564043223361241256),(696,3547451),(698,96768768434215),(700,1121498023584923801),(710,216057524879400),(711,220455571390504),(723,3547439),(731,3547447),(737,13208332681418425950255),(748,157236001693722),(750,224306009833544),(755,3481935),(756,3514703),(764,3514711),(767,418880949934686236),(777,3449191),(795,3449203),(801,1080969474155085885),(892,136904768413877),(902,19194413070),(904,1837521980254511180),(910,544997681681326127),(914,3481959),(915,62126769537071),(919,1121528264047395029),(920,1040449725315334286),(922,7084382987553988771984),(924,3547423),(939,1842129483595890698),(962,1360143716006101039),(965,3514655),(968,1121528813467664568),(969,43435071823920),(977,7674777888649368436870),(982,1035913683047817277),(988,126454307012635),(997,126456051392551),(1000,1918659564040838266886),(1008,1121528813870391501),(1011,1121515066753458342),(1013,3416427),(1021,1080943079768596527),(1023,968375087236817043),(1031,136904298930380),(1033,19193372686),(1045,1121528813870252208),(1050,1121528813870317781),(1051,101167352111273),(1052,1121528813870252205),(1055,1035925232752582790),(1064,3506368),(1065,1121520017039089872),(1069,13208413754460270772294),(1071,136904701575337),(1072,113812742193290),(1073,136904701305001),(1084,157235464585233),(1092,9187564033879257505968),(1099,118761685942470),(1101,136904701567177),(1106,199018182058061),(1110,75264524642103368145567896),(1116,136903762043084),(1123,824257699667894444),(1133,157236001693710),(1143,1121523315305160857),(1148,14564319433),(1161,96768767647759),(1163,27447746566),(1167,1085463728873414798),(1172,96768768704678),(1179,170428060852246),(1191,31131758528153741401669642),(1193,170428060852262),(1197,136905372786854),(1202,1035947225669755014),(1203,203417436610610),(1209,113260167282715),(1211,927847080649941007),(1216,1117025214175502509),(1231,1121526065158389941),(1234,199018853187631),(1235,136904701239465),(1250,101167352152230),(1255,576949579437753854169768378502),(1261,136903627759817),(1278,74962293209700666021634215),(1284,14462490573459618586630),(1285,1121530463808970936),(1299,172627352502319),(1309,1277979),(1311,132507057422504),(1324,1085497267669303441),(1330,13726043988679308247090),(1333,13872496542763753201720),(1334,767614100285683728870908674075),(1335,234211372563652614),(1336,1121531013564604623),(1338,1085495068646301872),(1344,1639371844329496620),(1347,896302441981360580113029480488),(1350,103916198355110),(1362,1121528813870317752),(1371,1121528813870252237),(1383,136903694672053),(1384,10552465437457210073166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xd44085819300e9 0xb2406580c714de 0x26412d81e903da 0x894238827b0e3a) (w 0x1b9c3728029003e 0x6142e3800506d2 0x77c2b581f30f16 0xc1a001c6e10006)) (q (w 0x299415b84bd1502 0xb2c2b3862b0c82 0x160ef86370592 0x7e0c681a70979) (w 0x5d4011c16d0081 0x11ec18481a1000a 0x3c01b8562804f 0xadc109810b060e))) (q (q (w 0x190453282270572 0xb2416585670262 0x77c31b81f30f16 0x158c02d810a801f) (w 0x61c05f80bb035a 0xa6098856103e2 0x1a5a01bc35f126d 0xa2c34280418226)) (q (w 0x17e166800300b7 0x19ec01484990045 0x1c04240238d36 0x13e453a81d5076a) (w 0xbe405984b5007e 0x132c09a8457046a 0x231c06c892913fa 0x135401b80230d66)))) (q (q (q (w 0x7cc3c581850b8e 0x6840ed81df0ad6 0x1e0208981037e 0x8e23d8191150d) (w 0x8c33a403f8d36 0x78c0f0803f022e 0x17c0d080070d4a 0xb1c16682c90596)) (q (w 0x1fac26a86e70006 0xd2003c0150476 0x8e07b8047044e 0x1a5c02989131025) (w 0xd60ed81f30f16 0x77401f809f00a5 0x1e2c26a80350d4a 0xa2414182d503e6))) (q (q (w 0x3fc02d40358612 0x1c18480350006 0x1b9c00a823b0fd6 0xd608b8674800f) (w 0x44c321835901e5 0x10626180ec807f 0x11e34e81ef01e5 0x19942cc81590295)) (q (w 0x4742c6885b002e 0x190c3d6847b01a6 0x1a1413d81df0c26 0x1a14089828b0512) (w 0xb2c16482cd0516 0x5e00b8a0880b7 0x34c23d858d08fe 0x1eb4248844903da))))) (q (q (q (q (w 0x7ac014405f8c86 0x1a2c08b87fb0cee 0x11e4020854880c3 0xc34535840f0a0e) (w 0x1841ac80350922 0x171c01b805f08ae 0x1e2c0c286450c5e 0x77c309856b03e6)) (q (w 0x68416582c9058e 0xb3402d803f00b6 0x163400b885a806b 0x11ec069801f03ca) (w 0x11a00bc68b0d12 0xa0c0c785710046 0x44c16a83090512 0xa0c1458289002e))) (q (q (w 0xd418482d50132 0x171c00386e70006 0x1fac0ef8613030a 0xa2001c0150476) (w 0x1b02003c1710502 0x7a410d40038006 0x563c9806903da 0x1a9200bc2710149)) (q (w 0x5c18440238102 0x22e441a82fc802f 0x34408a812a8053 0xd840bc899f0272) (w 0xa41228ab70996 0xc4ad84a51136 0x2a9406a87348053 0xcbc128838f1056)))) (q (q (q (w 0xa60018029094a 0x4e410086f90add 0x129441c882b0242 0xcbc2158834806b) (w 0xa425280350766 0x47c22840298006 0x29c1e981050c02 0x3ec13a82b500aa)) (q (w 0x1b201ac0a90d66 0x1bc04440298052 0xfe14987fe806f 0x6fc003832d0d09) (w 0x47c22d400789aa 0x1cc51389a5043e 0x5ca020c18f0ae2 0x1c36b803b0606))) (q (q (w 0xb5400f80410d4a 0x9c0bb8271000a 0x1b3426a851b08f6 0x7cc3c581850b8e) (w 0x1fac37181df0c26 0x1601480030476 0xc8418e872f112d 0x37405580ff0bfe)) (q (w 0x104c05140078006 0x11ec45280070dae 0x17e43f580390d4a 0x181420783d30bd2) (w 0x9d415a81f30476 0x40436686e5030a 0x1b8400280290dc6 0x5401a810a800b)))))) (q (q (q (q (q (w 0x1b3435986e5006e 0x1e0f9878b0202 0x10e4063800d0d09 0xfac27d83c5081e) (w 0x282006c3bd0d66 0x17cc00686d70786 0x1414053850707a2 0x11ec081801f12ce)) (q (w 0x1b343598793044a 0x77c31b856b0dc6 0x1c001823b0fd6 0x1637080050052) (w 0x25ca003c29d106d 0x17408580c30ada 0x56433681f30f16 0x464024824e801b))) (q (q (w 0x1aba00ac1f30f16 0x7cc3c5801506ce 0x46451d40158042 0xa60b78106803f) (w 0x50201ac0c500d9 0x1b9c36680f90022 0x174109812f04be 0x77c2b581f30f16)) (q (w 0x12c07e4037844a 0x1b5c37086cd009e 0x11f40108037019e 0x1aca00ac035002a) (w 0x5600a80358042 0x24dc07c802904bd 0x4440274029844a 0x7cc3c5870d0042)))) (q (q (q (w 0x1b5c05c873100b2 0x1b8201bc015019e 0x15c207837b013a 0x4a01cc01d0626) (w 0x7c36b86e1082a 0x84c02c86e70072 0x7e01b801500ba 0x1b5c00e8439009d)) (q (w 0xb44388401d819e 0xa448b86e50386 0x24c1388011154a 0x4c370840f126e) (w 0xcc01c86d70232 0x174109824f00b2 0x5423e8021003a 0x15ac0f9878b030a))) (q (q (w 0x4e01a801f03be 0x1ee200ac7cb14d9 0xf441e2401d850a 0x7200fc5050a02) (w 0x245c2f9801f08f6 0x4c06780cb0182 0x97a00ec0f9044a 0x18dc00e81370aea)) (q (w 0x8940ff81df0ad6 0x624107401d80da 0x1e2c085805903aa 0x7fc112801d0236) (w 0x5200ec03500da 0x6440108091044a 0x63c2d381df0ad6 0x7401a86a50026))))) (q (q (q (q (w 0x561e781648027 0x64d280010b85 0x1a9200ec15b0d49 0x1fc352401f83a2) (w 0xce0df87a28043 0x1a9201ac91f0d49 0x6fc2b74037939e 0x1060df883e8073)) (q (w 0xab2023c9a70d49 0x6fc00c4049837e 0x12e0df82108033 0x1a92003c0070d49) (w 0x13fc29a405581ba 0x4c00140578956 0xb240b680448007 0xc240d089530596))) (q (q (w 0x116112818f0b6e 0x15e21e80570a71 0x10f455288ef0af1 0x17600986c080b7) (w 0x254a02fc013000a 0xb3c0a2878505c2 0x440144061844a 0x33c46d85d901f6)) (q (w 0x76c0a840118126 0x22e445640298276 0x132c42f817b00ae 0x122c02480390096) (w 0x9c0224039894a 0xaa013c1e70fd6 0x15c423d800f00d6 0x18dc1128613031e)))) (q (q (q (w 0x142007c27703be 0x1b5c002843906d2 0x1ce400986890022 0x9c13c818f0b6e) (w 0x1b426a80030a36 0x1354013800f00ba 0x174001806d0a36 0x254c01481a0804f)) (q (w 0x1b40c785b70036 0x254c1388a0a8053 0x122c09c813b0a26 0x9c252801b008e) (w 0xc036818f0b6e 0x6440a28000804f 0x1fac30986c5042e 0x2c2000c1df03ce))) (q (q (w 0x6840a182c90386 0x6142e389530612 0x63c2db87390b4e 0xae00980270002) (w 0x63c2db85a700c1 0xb2c0a187d0808b 0xb3c07c80fb14da 0x16dc2d38191067a)) (q (w 0x9cc13b8225031e 0x9c00980010056 0x1b412980270072 0xa402e40278006) (w 0x19d408b87ac8053 0x417181450612 0x9c00989530052 0x63c2db81850b8e))))))) (q (q (q (q (q (w 0xe640d482be8003 0x5dc31e858f031a 0x1b1410b823914ca 0x184c0c785710412) (w 0x1e42014c1df0c6e 0x3c008402b8862 0x1b5c0c785b70e72 0x9c03684d50056)) (q (w 0x894000802904e2 0x3e00980030a36 0x11416d82cd059d 0x40148279001e) (w 0xc28d8013044a 0x16c0734001804e 0x425287e1101e 0x6c1298013004e))) (q (q (w 0x133a000c00300da 0x4359400f827e 0x276c06f85028023 0xc7c430401b8862) (w 0xa60d9810c804f 0x1e401b86f90271 0x8c2ae8027009a 0xfc004402780da)) (q (w 0x3c1bc81390692 0x9c06b842b073a 0xa2004c02300da 0x35c21e86d70062) (w 0x4c028800900b2 0xc003836900da 0x14bc038400f8022 0x2341ce84f3003e)))) (q (q (q (w 0x24010800f0996 0x14400880070046 0xda4001806d0026 0x26409867a800f) (w 0x74036895b0005 0xb62003c011000e 0x3e033894f0322 0x1c11380f90679)) (q (w 0xb2c007802e803b 0x1c9c1c480e3046e 0x1c000801303ca 0x74372818f0b4e) (w 0x2a342a4400f80ba 0x104279852f0a56 0xdfc115808d0996 0x2c0b282750896))) (q (q (w 0x14420780070022 0xda4001800f0026 0x29c42a4401d8dc2 0x4e426688390372) (w 0x1be447c817d10c6 0x7e252836900a2 0x440018013003a 0x22c019401d801e)) (q (w 0x2224407896506b6 0xe9c1b480510036 0x44005800f003a 0x7c00380130006) (w 0x3c00180110026 0x22005c05f000f 0x2712004c46100e6 0x123c241813b0fce))))) (q (q (q (q (w 0x1c9401d840f0a72 0xcb436b828d0416 0x1ab436186c5053e 0x1c00080130d7a) (w 0x1c0098004801f 0x1e42007c00f000b 0x4c356801b853e 0x76220806d0002)) (q (w 0x5c4118887903e1 0xb541608739033e 0xb340c780530612 0x4357868f01ee) (w 0x6c03684d5000e 0x74220806d0226 0x9b2007c003001e 0xa7c21c80250032))) (q (q (w 0x177400a80428033 0xff43ab83830e22 0x17e407d80190dae 0x47c05c87390bce) (w 0x63c10581f30106 0x25dc362806d05ce 0x1435e86ad0d86 0x1600380010026)) (q (w 0x1c00989770079 0x3dc1a08094802b 0x44c000868f059a 0x44c22080150036) (w 0x1b4001800f000a 0x10c405a806c8003 0x3e22b8852800b 0x15419c80b907b1)))) (q (q (q (w 0x45c007822301b6 0x56218806d000e 0x2b3c09684df14b1 0x1641668665006a) (w 0x28ec386801710f2 0x1b42a5818f0e72 0x4402e8005002a 0x56001800b0862)) (q (w 0xce200bc0070d99 0xb452c401981ea 0x18c00c8035025a 0x1c00b802900b2) (w 0x1b436b818f0e72 0x5600a800b0002 0x26c386837f001d 0x4027800500e6))) (q (q (w 0xbfc00988510f16 0x1c05780b90816 0xc0058431002a 0x1c00981f4800b) (w 0x2b44078800c801f 0x21443c5800f000e 0xa9407140078026 0x1e2c039800908c2)) (q (w 0x1e2c007800710a2 0x54000801310a2 0x600286d70016 0x203c2a58a3f0a89) (w 0x4425286f90fc2 0xc000806d0016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h29 h31 h45 h55 h59 h79 h80 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u53 := (R (R (R Z4128 u45 45) u109 109) u117 117)
  have u57 := (R (R (R Z4130 u45 45) u109 109) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2386472 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,Z2205,Z3749⟩,⟨Z345,Z1406,(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z678,Z1754,(R (R (R u57 Z2934 57) u59 59) u61 61),Z678⟩,⟨(R u82 Z1009 82),Z2013,Z3460,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),Z2240,Z3801⟩,⟨(R u65 Z434 65),Z1432,(R Z2671 u50 50),Z4019⟩,⟨(R u80 Z823 80),Z1799,Z3091,(R u80 Z823 80)⟩,⟨(R u18 Z1081 18),Z2042,Z3539,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1316 82),Z2268,Z3849⟩,⟨(R u15 Z518 15),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z4069 u45 45) u109 109)⟩,⟨Z926,Z1852,(R u126 (R u125 Z3211 125) 126),Z926⟩,⟨Z1132,(R u57 Z2074 57),Z3595,Z1132⟩⟩,⟨⟨(R u15 Z308 15),Z1375,(R u63 (R u15 Z2392 15) 63),Z3886⟩,⟨(R Z560 u79 79),Z1617,Z2879,(R (R Z4124 u45 45) u109 109)⟩,⟨(R Z964 u81 81),(R u98 Z1942 98),Z3321,(R Z964 u81 81)⟩,⟨Z1187,(R u98 Z2154 98),Z3661,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1225,(R Z2220 u123 123),Z3762⟩,⟨(R Z377 u16 16),Z1412,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3934⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R Z1768 u33 33),(R u57 Z2968 57),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨Z1023,Z2021,Z3465,Z1023⟩⟩,⟨⟨(R Z164 u2 2),Z1264,Z2250,Z3813⟩,⟨(R u65 Z449 65),Z1438,Z2680,Z4030⟩,⟨(R u80 (R Z827 u79 79) 80),(R u34 Z1811 34),(R Z3096 u59 59),(R u80 (R Z827 u79 79) 80)⟩,⟨(R u18 Z1094 18),Z2046,Z3546,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1325 82),Z2275,Z3861⟩,⟨(R u15 Z525 15),(R u29 Z1501 29),(R (R Z2779 u50 50) u62 62),Z4077⟩,⟨Z937,Z1882,(R (R u126 Z3229 126) u128 128),Z937⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3616,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1390 u95 95) u123 123),Z2435,Z3901⟩,⟨(R Z590 u16 16),(R (R Z1630 u16 16) u31 31),(R Z2884 u55 55),Z4135⟩,⟨(R Z969 u81 81),Z1958,Z3331,(R Z969 u81 81)⟩,⟨Z1197,Z2166,Z3686,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1229,Z2224,Z3786⟩,⟨(R u80 Z399 80),Z1423,Z2652,Z3946⟩,⟨(R u80 Z815 80),Z1780,(R u126 Z3003 126),(R u80 Z815 80)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2028,Z3493,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1290 18),Z2255,Z3829⟩,⟨Z501,Z1442,Z2691,Z4039⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),Z2054,Z3575,(R u82 Z1113 82)⟩⟩,⟨⟨Z275,Z1337,(R (R Z2354 u45 45) u62 62),Z3868⟩,⟨Z532,Z1538,(R u126 Z2799 126),Z4108⟩,⟨Z948,(R u34 Z1911 34),(R u63 Z3270 63),Z948⟩,⟨Z1161,(R u34 Z2125 34),Z3620,Z1161⟩⟩,⟨⟨Z319,Z1394,(R Z2460 u16 16),(R (R Z3908 u45 45) u109 109)⟩,⟨(R u80 Z610 80),(R u80 Z1649 80),Z2904,Z4156⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z3339,(R u18 Z981 18)⟩,⟨Z1205,Z2179,Z3703,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2233,Z3792⟩,⟨(R u1 Z417 1),Z1427,Z2656,Z3952⟩,⟨(R u80 Z819 80),Z1792,(R (R Z3015 u114 114) u121 121),(R u80 Z819 80)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2034,Z3500,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2259,Z3841⟩,⟨Z512,(R u29 Z1453 29),(R u53 Z2707 53),Z4046⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),Z2060,Z3589,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R u126 Z2374 126),Z3882⟩,⟨Z548,(R u126 Z1542 126),Z2871,Z4115⟩,⟨Z960,(R u34 Z1922 34),(R u63 Z3274 63),Z960⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3637,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1400,(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z3385,(R u82 Z997 82)⟩,⟨Z1213,(R Z2195 u59 59),Z3722,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,Z2211,Z3756⟩,⟨(R Z347 u79 79),Z1407,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z722,Z1763,(R (R (R u57 Z2935 57) u59 59) u61 61),Z722⟩,⟨(R u82 Z1010 82),Z2016,Z3462,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1247 29),Z2241,Z3803⟩,⟨(R u65 Z440 65),Z1433,(R Z2673 u50 50),Z4022⟩,⟨(R u80 (R Z824 u79 79) 80),(R u34 Z1800 34),(R Z3092 u59 59),(R u80 (R Z824 u79 79) 80)⟩,⟨(R u18 Z1083 18),Z2043,Z3540,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2269,Z3854⟩,⟨(R u15 Z519 15),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2753,Z4070⟩,⟨Z934,(R u53 Z1855 53),(R u126 (R u125 Z3212 125) 126),Z934⟩,⟨Z1135,(R u57 Z2080 57),Z3596,Z1135⟩⟩,⟨⟨(R u15 Z309 15),Z1381,(R u63 Z2399 63),Z3895⟩,⟨(R Z564 u79 79),(R (R Z1627 u16 16) u31 31),(R Z2880 u55 55),(R (R Z4127 u45 45) u109 109)⟩,⟨(R Z965 u81 81),(R u98 Z1943 98),Z3325,(R Z965 u81 81)⟩,⟨Z1190,(R u98 Z2157 98),Z3680,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1226,(R (R Z2221 u111 111) u123 123),Z3763⟩,⟨(R u80 Z387 80),Z1413,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3936⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1777,(R u57 Z2969 57),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u29 Z1025 29),Z2025,Z3467,(R u29 Z1025 29)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2252,Z3817⟩,⟨(R u65 Z452 65),Z1439,Z2681,Z4032⟩,⟨(R u80 (R Z828 u79 79) 80),(R u34 Z1812 34),Z3111,(R u80 (R Z828 u79 79) 80)⟩,⟨(R u82 Z1103 82),Z2047,Z3564,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1328 82),Z2329,Z3862⟩,⟨(R u15 Z529 15),(R u29 Z1502 29),(R u126 Z2793 126),Z4103⟩,⟨(R Z938 u17 17),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3235 63),(R Z938 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3617,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z316,(R Z1391 u123 123),(R Z2457 u16 16),Z3903⟩,⟨(R u80 Z597 80),(R (R Z1631 u16 16) u31 31),Z2897,Z4137⟩,⟨Z970,(R Z1979 u55 55),Z3333,Z970⟩,⟨Z1199,Z2170,Z3688,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1231,Z2228,Z3787⟩,⟨Z402,Z1424,Z2653,Z3949⟩,⟨(R u80 Z816 80),Z1789,(R u126 Z3004 126),(R u80 Z816 80)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2029,Z3495,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),Z2256,Z3830⟩,⟨Z504,Z1444,(R Z2696 u114 114),(R (R Z4040 u45 45) u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),Z2056,Z3577,(R u82 Z1114 82)⟩⟩,⟨⟨Z281,Z1341,(R u126 Z2367 126),Z3875⟩,⟨Z541,(R u126 Z1539 126),(R (R Z2802 u114 114) u117 117),Z4110⟩,⟨Z950,(R u34 Z1912 34),(R u63 Z3271 63),Z950⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3632,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1395,(R u80 Z2474 80),Z3909⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R (R Z2906 u119 119) u128 128),Z4163⟩,⟨(R u18 Z982 18),Z1991,Z3341,(R u18 Z982 18)⟩,⟨Z1210,Z2185,Z3706,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u29 Z1236 29),Z2235,Z3794⟩,⟨(R u1 Z420 1),Z1428,Z2664,Z3955⟩,⟨(R u80 Z820 80),(R Z1794 u97 97),Z3071,(R u80 Z820 80)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2039,Z3505,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1305 18),Z2261,Z3842⟩,⟨(R u15 Z513 15),(R u29 Z1455 29),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4048⟩,⟨Z917,(R u98 Z1839 98),(R u126 (R u125 Z3208 125) 126),Z917⟩,⟨(R u82 Z1121 82),Z2063,Z3591,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1364 u31 31) u59 59),(R u126 Z2375 126),Z3883⟩,⟨Z554,(R u126 Z1545 126),Z2872,Z4118⟩,⟨Z961,(R u98 Z1932 98),Z3317,Z961⟩,⟨Z1182,(R u98 Z2148 98),Z3639,Z1182⟩⟩,⟨⟨Z333,Z1401,(R u57 (R u53 Z2499 53) 57),Z3918⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z1739 98),(R Z2911 u128 128),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z3397,(R u82 Z998 82)⟩,⟨Z1215,(R Z2196 u59 59),Z3724,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R (R Z2217 u111 111) u123 123),Z3758⟩,⟨(R Z348 u79 79),Z1410,(R (R Z2620 u55 55) u59 59),(R (R Z3930 u45 45) u109 109)⟩,⟨(R u15 Z735 15),Z1765,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u15 Z735 15)⟩,⟨(R u82 Z1011 82),Z2019,Z3463,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u29 Z1248 29) 57),Z2242,Z3806⟩,⟨(R u65 Z446 65),Z1436,Z2678,(R (R Z4024 u45 45) u109 109)⟩,⟨(R u80 (R Z825 u79 79) 80),(R u34 Z1802 34),(R Z3093 u59 59),(R u80 (R Z825 u79 79) 80)⟩,⟨(R u18 Z1087 18),Z2044,Z3542,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),Z2271,Z3858⟩,⟨Z522,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u53 Z2756 53),Z4073⟩,⟨Z935,(R u53 Z1868 53),(R u126 Z3220 126),Z935⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2086 u33 33) u45 45),Z3613,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R Z1388 u95 95),(R u63 (R u15 Z2401 15) 63),Z3896⟩,⟨Z565,(R Z1628 u31 31),(R Z2881 u55 55),(R (R Z4129 u45 45) u109 109)⟩,⟨(R Z966 u81 81),(R u98 Z1948 98),Z3327,(R Z966 u81 81)⟩,⟨Z1191,(R u98 Z2158 98),Z3683,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1227,(R (R Z2222 u111 111) u123 123),Z3764⟩,⟨(R u80 Z388 80),Z1414,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3938⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1778,Z2981,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2026,Z3488,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1287 u81 81) u93 93) u121 121),Z2253,Z3823⟩,⟨Z469,Z1440,Z2682,Z4035⟩,⟨(R u80 Z829 80),(R u34 Z1813 34),Z3112,(R u80 Z829 80)⟩,⟨(R u82 Z1107 82),Z2051,Z3572,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2342,Z3864⟩,⟨(R u15 Z530 15),(R u29 Z1503 29),(R u126 Z2794 126),(R (R Z4104 u45 45) u109 109)⟩,⟨(R Z940 u17 17),Z1905,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z940 u17 17)⟩,⟨Z1156,Z2117,Z3618,Z1156⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),(R Z2458 u16 16),Z3906⟩,⟨(R u80 Z598 80),(R u80 Z1644 80),Z2898,Z4139⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z3335,(R u18 Z971 18)⟩,⟨Z1200,Z2172,Z3691,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1232,Z2229,Z3789⟩,⟨Z406,Z1425,Z2654,Z3950⟩,⟨(R u80 Z817 80),Z1790,Z3007,(R u80 Z817 80)⟩,⟨Z1052,Z2030,Z3496,Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),Z2257,Z3835⟩,⟨(R Z507 u66 66),Z1446,(R Z2697 u114 114),Z4041⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),Z2057,Z3578,(R u82 Z1115 82)⟩⟩,⟨⟨Z293,Z1343,(R u126 Z2369 126),Z3880⟩,⟨Z542,Z1540,Z2859,Z4112⟩,⟨Z951,(R u34 Z1916 34),(R u63 Z3272 63),Z951⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3633,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z323,Z1397,(R u80 Z2476 80),Z3912⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2907 u119 119) u128 128),Z618⟩,⟨(R u18 Z983 18),Z1997,Z3353,(R u18 Z983 18)⟩,⟨Z1211,(R Z2191 u59 59),Z3716,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1241 29),Z2236,Z3799⟩,⟨(R u1 Z421 1),Z1429,Z2665,Z3957⟩,⟨(R u80 Z821 80),(R Z1795 u97 97),Z3085,(R u80 Z821 80)⟩,⟨Z1076,Z2040,Z3536,Z1076⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1306 18),Z2265,Z3847⟩,⟨Z515,(R (R u29 Z1468 29) u31 31),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4067⟩,⟨Z922,(R u98 Z1840 98),(R u126 (R u125 Z3209 125) 126),Z922⟩,⟨Z1126,Z2064,Z3593,Z1126⟩⟩,⟨⟨Z303,(R (R Z1366 u31 31) u59 59),(R u63 Z2388 63),Z3884⟩,⟨Z558,(R u126 Z1546 126),Z2877,Z4120⟩,⟨Z962,(R u98 Z1936 98),Z3318,Z962⟩,⟨Z1184,(R u98 Z2151 98),Z3641,Z1184⟩⟩,⟨⟨Z336,Z1403,Z2594,Z3923⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u57 Z2932 57),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3415,(R u82 Z1000 82)⟩,⟨Z1216,Z2198,Z3743,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1224,(R (R Z2219 u111 111) u123 123),Z3760⟩,⟨(R Z352 u79 79),Z1411,Z2630,Z3931⟩,⟨(R (R u15 Z746 15) u16 16),Z1766,Z2965,(R (R u15 Z746 15) u16 16)⟩,⟨(R u82 Z1012 82),Z2020,Z3464,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u29 Z1254 29) 57),Z2243,Z3810⟩,⟨(R u65 Z447 65),Z1437,Z2679,Z4025⟩,⟨(R u80 (R Z826 u79 79) 80),(R u34 Z1810 34),(R Z3094 u59 59),(R u80 (R Z826 u79 79) 80)⟩,⟨(R u18 Z1089 18),Z2045,Z3543,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2273,Z3860⟩,⟨(R u15 Z524 15),Z1500,(R u53 Z2757 53),Z4075⟩,⟨Z936,(R (R Z1874 u33 33) u45 45),(R u126 Z3222 126),Z936⟩,⟨(R (R Z1153 u31 31) u55 55),Z2094,Z3614,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),(R u63 (R u15 Z2402 15) 63),Z3900⟩,⟨(R Z588 u16 16),(R (R Z1629 u16 16) u31 31),(R Z2883 u55 55),(R (R Z4131 u45 45) u109 109)⟩,⟨(R Z967 u81 81),Z1955,Z3328,(R Z967 u81 81)⟩,⟨Z1192,(R u98 Z2163 98),Z3684,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1228,Z2223,Z3784⟩,⟨(R u80 Z397 80),Z1421,Z2647,Z3944⟩,⟨(R u80 Z814 80),Z1779,(R (R Z2991 u50 50) u62 62),(R u80 Z814 80)⟩,⟨(R u29 Z1037 29),Z2027,Z3489,(R u29 Z1037 29)⟩⟩,⟨⟨Z194,Z1288,Z2254,Z3826⟩,⟨(R Z484 u2 2),Z1441,Z2690,Z4038⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z3117,(R u18 Z891 18)⟩,⟨(R u82 Z1109 82),Z2053,Z3574,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1332 82),Z2344,Z3866⟩,⟨(R u15 Z531 15),(R u29 Z1506 29),Z2795,Z4105⟩,⟨(R Z941 u17 17),(R u34 Z1910 34),(R u63 Z3269 63),(R Z941 u17 17)⟩,⟨Z1158,(R u34 Z2122 34),Z3619,Z1158⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1393 u95 95) u123 123),(R Z2459 u16 16),Z3907⟩,⟨(R u80 Z604 80),(R u80 Z1646 80),Z2901,Z4154⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z3337,(R u18 Z972 18)⟩,⟨Z1202,Z2174,Z3697,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1233,Z2230,Z3791⟩,⟨(R u1 Z411 1),Z1426,Z2655,(R (R Z3951 u45 45) u109 109)⟩,⟨(R u80 Z818 80),Z1791,(R u126 Z3010 126),(R u80 Z818 80)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2031,Z3498,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),Z2258,Z3837⟩,⟨(R Z510 u66 66),(R u29 Z1452 29),(R Z2699 u114 114),Z4044⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R Z3121 u123 123),(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),Z2058,Z3579,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1349,(R u126 Z2371 126),Z3881⟩,⟨Z546,(R u126 Z1541 126),Z2870,(R (R Z4114 u45 45) u109 109)⟩,⟨Z952,(R u34 Z1917 34),(R u63 Z3273 63),Z952⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3635,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1399,(R u80 Z2479 80),Z3914⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3375,(R u18 Z985 18)⟩,⟨Z1212,(R Z2193 u59 59),Z3719,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 (R u29 Z1242 29) 57),Z2239,Z3800⟩,⟨(R u1 Z424 1),Z1430,(R Z2670 u50 50),Z3959⟩,⟨(R u80 Z822 80),(R Z1796 u97 97),Z3086,(R u80 Z822 80)⟩,⟨(R u18 Z1077 18),Z2041,Z3538,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1311,Z2266,Z3848⟩,⟨(R u15 Z517 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4068⟩,⟨Z924,(R u98 Z1841 98),(R u126 (R u125 Z3210 125) 126),Z924⟩,⟨Z1129,(R u57 Z2067 57),Z3594,Z1129⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1367 u31 31) u59 59),(R u63 Z2390 63),Z3885⟩,⟨(R Z559 u79 79),Z1606,Z2878,Z4122⟩,⟨Z963,(R u98 Z1937 98),Z3319,Z963⟩,⟨Z1185,(R u98 Z2152 98),Z3644,Z1185⟩⟩,⟨⟨Z342,Z1404,(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z671,Z1746,(R (R (R u57 Z2933 57) u59 59) u61 61),Z671⟩,⟨(R u82 Z1007 82),Z2011,Z3437,(R u82 Z1007 82)⟩,⟨Z1217,Z2200,Z3745,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
