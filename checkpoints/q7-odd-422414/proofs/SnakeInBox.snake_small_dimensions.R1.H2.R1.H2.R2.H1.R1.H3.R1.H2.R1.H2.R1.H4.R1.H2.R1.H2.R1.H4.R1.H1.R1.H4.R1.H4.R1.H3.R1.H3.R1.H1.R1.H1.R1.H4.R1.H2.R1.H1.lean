import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 15504007335) (lf 1753174)) (node (lf 7600842271574514024582) (lf 4094009373) (lf 549502933931933778) (lf 7600842271574514024582)) (node (lf 14832607389) (lf 15906611405) (lf 1007679) (lf 14832607389)) (node (lf 129205167022219) (lf 66526426882073) (lf 100066027552796) (lf 129205167022219))) (node (node (lf 13356032135) (lf 101717107957927) (lf 4501501009324950700106) (lf 131956428636256)) (node (lf 14161240211) (lf 4228341791) (lf 1135043461982863540) (lf 14161240211)) (node (lf 10537345169) (lf 62128917192781) (lf 3326211) (lf 10537345169)) (node (lf 61026184060967) (lf 136903761928345) (lf 1294366) (lf 61026184060967))) (node (node (lf 13624500363) (lf 8120639513) (lf 139104127639757) (lf 138555109113976)) (node (lf 30238650327047) (lf 1630279) (lf 576527280542253112) (lf 30238650327047)) (node (lf 127005338443943) (lf 132506252353681) (lf 3342691) (lf 127005338443943)) (node (lf 3288719405) (lf 6510338127) (lf 133052584837166) (lf 3288719405))) (node (node (lf 113809185431687) (lf 4501284809600976371738) (lf 7449927727) (lf 113809185431687)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 4722929499901061333084) (lf 7969822186296669536392)) (node (lf 12416524425) (lf 16443482325) (lf 136349106503696) (lf 12416524425)) (node (lf 1080961229026328720) (lf 194621209395299) (lf 123157785346106) (lf 1080961229026328720)))) (node (node (node (lf 9799024774) (lf 12685058227) (lf 66528037642343) (lf 133055269191766)) (node (lf 14026940559) (lf 139100906021045) (lf 16443662547) (lf 14026940559)) (node (lf 423372451913875470) (lf 114912858300615) (lf 576527829895462974) (lf 423372451913875470)) (node (lf 1053944578930204810) (lf 119311441764505) (lf 1277980) (lf 1053944578930204810))) (node (node (lf 756688309946753158) (lf 12282388647) (lf 130307900137643) (lf 128658296356966)) (node (lf 99516071190675) (lf 4094107697) (lf 2040023) (lf 99516071190675)) (node (lf 86871888822416) (lf 132505178595533) (lf 3260709) (lf 86871888822416)) (node (lf 4058562945784431853582) (lf 53332555767837) (lf 131951999451166) (lf 4058562945784431853582))) (node (node (lf 25840603766799) (lf 136901614280857) (lf 132507057627309) (lf 25840603766799)) (node (lf 87421443301511) (lf 113812943986823) (lf 16712114361) (lf 87421443301511)) (node (lf 127005338427527) (lf 1728595) (lf 83572547584016) (lf 127005338427527)) (node (lf 7583703087) (lf 6375989279) (lf 113261912113206) (lf 7583703087))) (node (node (lf 96217938911371) (lf 102816351084699) (lf 132507057856689) (lf 96217938911371)) (node (lf 87421711769739) (lf 15638012041) (lf 139104664527037) (lf 87421711769739)) (node (lf 58827026571307) (lf 1761367) (lf 95667712540696) (lf 58827026571307)) (node (lf 63225610018867) (lf 16242262243) (lf 133053390143546) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 132506789404841) (lf 1884262)) (node (lf 1812127763) (lf 139100905906333) (lf 2007157) (lf 1812127763)) (node (lf 10671546511) (lf 114363102478534) (lf 8658034801) (lf 10671546511)) (node (lf 11879686315) (lf 136903762043081) (lf 131951865233436) (lf 11879686315))) (node (node (lf 5033287691) (lf 1515577) (lf 1062978719843958954) (lf 131957099724906)) (node (lf 117110136316053) (lf 70372905418800) (lf 1990839) (lf 117110136316053)) (node (lf 1482921) (lf 114912858284177) (lf 3244331) (lf 1482921)) (node (lf 97318524510351) (lf 139103322218701) (lf 102266258800686) (lf 97318524510351))) (node (node (lf 25840603750407) (lf 1116994424628641944) (lf 7584211051) (lf 25840603750407)) (node (lf 100615985488019) (lf 118211393151111) (lf 1121530463204868280) (lf 100615985488019)) (node (lf 3825541159) (lf 117661972979858) (lf 102264245534736) (lf 3825541159)) (node (lf 132503030849709) (lf 576514084926324816) (lf 126456051843126) (lf 132503030849709))) (node (node (lf 113810124955783) (lf 103366643761306) (lf 132506990739632) (lf 113810124955783)) (node (lf 102815008776339) (lf 129206509461643) (lf 139104597278908) (lf 102815008776339)) (node (lf 10994736881380184383498) (lf 423386749323493398) (lf 117657945423896) (lf 10994736881380184383498)) (node (lf 102816619602099) (lf 495453140528185382) (lf 1687630) (lf 102816619602099)))) (node (node (node (lf 11208351879) (lf 279253966913945638) (lf 1080992019110232232) (lf 2031736)) (node (lf 12013707411) (lf 516155) (lf 139104664576213) (lf 12013707411)) (node (lf 15100797085) (lf 1712209) (lf 1056881) (lf 15100797085)) (node (lf 15906250925) (lf 123709622493337) (lf 100066161770526) (lf 15906250925))) (node (node (lf 11476787339) (lf 8120639543) (lf 68727060930667) (lf 133057014022256)) (node (lf 1237015) (lf 1679561) (lf 1117025763931635894) (lf 1237015)) (node (lf 56628540153895) (lf 132506252353741) (lf 3293509) (lf 56628540153895)) (node (lf 96768768688270) (lf 139103053652125) (lf 123156980039726) (lf 96768768688270))) (node (node (lf 96216999387275) (lf 67624059232283) (lf 7449960551) (lf 96216999387275)) (node (lf 118209782210711) (lf 1035945575462789254) (lf 8255332459) (lf 118209782210711)) (node (lf 15637749927) (lf 14832804051) (lf 123154966773776) (lf 15637749927)) (node (lf 132503030833297) (lf 123709823844560) (lf 138550679928886) (lf 132503030833297))) (node (node (lf 7600770206283894702214) (lf 4094124061) (lf 1990771) (lf 7600770206283894702214)) (node (lf 837756402512576650) (lf 14832738507) (lf 1056863) (lf 837756402512576650)) (node (lf 129205167038635) (lf 972895731106496662) (lf 128653061865496) (lf 129205167038635)) (node (lf 102816619585683) (lf 15638257863) (lf 131955220676686) (lf 102816619585683))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 15503777959) (lf 123159664394326)) (node (lf 1187857) (lf 8389107741) (lf 549502933931933746) (lf 1187857)) (node (lf 8117414155484147122316) (lf 1695823) (lf 909407) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 66526963769369) (lf 102265050841116) (lf 837765199746654346))) (node (node (lf 7305658333200028598407) (lf 12416639155) (lf 4501501009324950700074) (lf 133055940280416)) (node (lf 14161436819) (lf 4228309039) (lf 1117027414004367540) (lf 14161436819)) (node (lf 15100780697) (lf 62128917192777) (lf 3350935) (lf 15100780697)) (node (lf 61026184060943) (lf 9150593986187843240136) (lf 123155906297886) (lf 61026184060943))) (node (node (lf 7453250302387237781643) (lf 101717107974297) (lf 139104127639725) (lf 7453250302387237781643)) (node (lf 47832447049751) (lf 56630687948871) (lf 576527279736946744) (lf 47832447049751)) (node (lf 100616656707719) (lf 8265082710607389065360) (lf 3285391) (lf 100616656707719)) (node (lf 3288719401) (lf 6510338079) (lf 136351119769646) (lf 3288719401))) (node (node (lf 96217938927759) (lf 103916399648939) (lf 7449731119) (lf 96217938927759)) (node (lf 1269787) (lf 14564335817) (lf 4722929499901061333052) (lf 1269787)) (node (lf 15637881001) (lf 14832803989) (lf 138548129792016) (lf 15637881001)) (node (lf 1080961229026295952) (lf 133606435250403) (lf 126456320278586) (lf 1080961229026295952)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 66527500754985) (lf 136353804124246)) (node (lf 114910844559501) (lf 103916399599773) (lf 16443662515) (lf 114910844559501)) (node (lf 423372451913842702) (lf 114912858300559) (lf 8658067577) (lf 423372451913842702)) (node (lf 1417261) (lf 123709622509769) (lf 123155772080156) (lf 1417261))) (node (node (lf 900812294115631238) (lf 12282388631) (lf 129207851638955) (lf 131956831289446)) (node (lf 117108257235091) (lf 34088887451696) (lf 2039991) (lf 117108257235091)) (node (lf 123155772539024) (lf 114912858316945) (lf 3309861) (lf 123155772539024)) (node (lf 4058562945784431820814) (lf 68725987057693) (lf 136350046027806) (lf 4058562945784431820814))) (node (node (lf 43432789811215) (lf 136901614182553) (lf 1080994218401956012) (lf 43432789811215)) (node (lf 100615985504407) (lf 118210990497927) (lf 16712016089) (lf 100615985504407)) (node (lf 1035923583082487942) (lf 1522279351851835410) (lf 85771570872336) (lf 1035923583082487942)) (node (lf 3288670225) (lf 1843297) (lf 117659958689846) (lf 3288670225))) (node (node (lf 113810124955787) (lf 846779546229620890) (lf 132507057660081) (lf 113810124955787)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 139104127525053) (lf 102815008792731)) (node (lf 58827831894059) (lf 52232641470535) (lf 100065759117336) (lf 58827831894059)) (node (lf 63225878470707) (lf 1892455) (lf 136351925076026) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 12685058197) (lf 136905372803273) (lf 1917034)) (node (lf 5570224147) (lf 851282596235411612) (lf 68727597867123) (lf 5570224147)) (node (lf 87421510402190) (lf 114363102478478) (lf 8658034785) (lf 87421510402190)) (node (lf 12684992683) (lf 119311441666201) (lf 136349911810076) (lf 12684992683))) (node (node (lf 2885902347) (lf 3825655861) (lf 129758144315562) (lf 133056611369066)) (node (lf 810733705035423890) (lf 70372905386032) (lf 1892567) (lf 810733705035423890)) (node (lf 1482925) (lf 132506252353743) (lf 3309875) (lf 1482925)) (node (lf 96218744414351) (lf 123709890863261) (lf 113261375242286) (lf 96218744414351))) (node (node (lf 43432789794823) (lf 1116994424494424216) (lf 7584211047) (lf 43432789794823)) (node (lf 118208171532435) (lf 127007486173319) (lf 8389615731) (lf 118208171532435)) (node (lf 3825606697) (lf 133055135768722) (lf 113259361976336) (lf 3825606697)) (node (lf 97318524493969) (lf 15101305049) (lf 128655075131446) (lf 97318524493969))) (node (node (lf 113811198697607) (lf 102816283967642) (lf 132506990543024) (lf 113811198697607)) (node (lf 102815008776331) (lf 113263389532298) (lf 139104060407996) (lf 102815008776331)) (node (lf 102816082665643) (lf 423386199232135190) (lf 1245208) (lf 102816082665643)) (node (lf 100617462112403) (lf 495452590436827174) (lf 123159127523406) (lf 100617462112403)))) (node (node (node (lf 13355835527) (lf 279253966913945622) (lf 1117020816129196200) (lf 2064508)) (node (lf 10403111059) (lf 516151) (lf 139104664576181) (lf 10403111059)) (node (lf 10671562897) (lf 62128917192783) (lf 1056865) (lf 10671562897)) (node (lf 15906349229) (lf 136903762026649) (lf 102265185058846) (lf 15906349229))) (node (node (lf 13624270987) (lf 66524279136281) (lf 139104396091627) (lf 136355548954736)) (node (lf 30238650343447) (lf 1745097) (lf 2039929) (lf 30238650343447)) (node (lf 56628540203047) (lf 132505178579089) (lf 3342675) (lf 56628540203047)) (node (lf 96768768655502) (lf 1008927826794610844) (lf 126455514972206) (lf 96768768655502))) (node (node (lf 113809185431691) (lf 4501284810151336230954) (lf 7449960527) (lf 113809185431691)) (node (lf 7896026202252887867526) (lf 1035945575865442438) (lf 8255332411) (lf 7896026202252887867526)) (node (lf 12416589993) (lf 16443416787) (lf 126453501706256) (lf 12416589993)) (node (lf 132503030800529) (lf 1859683) (lf 113262180548666) (lf 132503030800529))) (node (node (lf 7600842263877932630150) (lf 8389107771) (lf 67627817787443) (lf 7600842263877932630150)) (node (lf 1286173) (lf 15906480331) (lf 1056831) (lf 1286173)) (node (lf 102816082649227) (lf 1777753) (lf 136349643374616) (lf 102816082649227)) (node (lf 133603213631667) (lf 15638257831) (lf 133054732320846) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 1044962122311188646) (lf 126458199326806)) (node (lf 9731956873) (lf 95509714816837451367415836) (lf 549502383035138098) (lf 9731956873)) (node (lf 1302559) (lf 4058707078566841499718) (lf 909375) (lf 1302559)) (node (lf 1053944579064430763) (lf 123709622509781) (lf 113260167282716) (lf 1053944579064430763))) (node (node (lf 84122371432583) (lf 12416639143) (lf 4501501008774590709802) (lf 136354475212896)) (node (lf 7748434236364146507923) (lf 4228309023) (lf 2040051) (lf 7748434236364146507923)) (node (lf 15100780689) (lf 62128917192721) (lf 3178789) (lf 15100780689)) (node (lf 61026049777679) (lf 9150562459341049888920) (lf 126454441230366) (lf 61026049777679))) (node (node (lf 918828891648401546) (lf 101717107875993) (lf 139104396091597) (lf 918828891648401546)) (node (lf 87421443301523) (lf 118211393167559) (lf 16712114409) (lf 87421443301523)) (node (lf 100617059360903) (lf 8855378520966094717072) (lf 3252619) (lf 100617059360903)) (node (lf 26941189333009) (lf 6376054863) (lf 138550143057966) (lf 26941189333009))) (node (node (lf 113810124972175) (lf 103916399648923) (lf 62129856716849) (lf 113810124972175)) (node (lf 32437673631771) (lf 15638077641) (lf 4722929499901061201980) (lf 32437673631771)) (node (lf 8560118009301034123400) (lf 16443416725) (lf 85772107743256) (lf 8560118009301034123400)) (node (lf 1080961228892078224) (lf 15705358563) (lf 128655343566906) (lf 1080961228892078224)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 136905372803303) (lf 138552827412566)) (node (lf 11879456905) (lf 139100906021037) (lf 16309313715) (lf 11879456905)) (node (lf 10671579287) (lf 114912858267791) (lf 8658067569) (lf 10671579287)) (node (lf 3288703019) (lf 136904298930391) (lf 126454307012636) (lf 3288703019))) (node (node (lf 1812062219) (lf 12282290327) (lf 129758144512202) (lf 136354877866086)) (node (lf 99516339658901) (lf 576494841190875184) (lf 1990887) (lf 99516339658901)) (node (lf 160532187676712) (lf 123709085573321) (lf 3326245) (lf 160532187676712)) (node (lf 4058562945234340462606) (lf 139103322218709) (lf 138549069316126) (lf 4058562945234340462606))) (node (node (lf 43433863553039) (lf 1116994424628740264) (lf 1135037413930401964) (lf 43433863553039)) (node (lf 118208171548823) (lf 127007083520135) (lf 16712016057) (lf 118208171548823)) (node (lf 1035927981128999046) (lf 118211795902611) (lf 95667175669776) (lf 1035927981128999046)) (node (lf 7583703057) (lf 576514084926357592) (lf 1490998) (lf 7583703057))) (node (node (lf 113811198697611) (lf 103366643826858) (lf 132506789224625) (lf 113811198697611)) (node (lf 102814874558611) (lf 1663051) (lf 139104597410012) (lf 102814874558611)) (node (lf 58827026554891) (lf 423386749323591750) (lf 102264782405656) (lf 58827026554891)) (node (lf 63225610002451) (lf 495453140528414790) (lf 138550948364346) (lf 63225610002451)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 136905372803241) (lf 1966192)) (node (lf 3422773267) (lf 1135011022429913260) (lf 66528306159669) (lf 3422773267)) (node (lf 10671595673) (lf 114363102445710) (lf 1056889) (lf 10671595673)) (node (lf 15906218155) (lf 136903762043033) (lf 138548935098396) (lf 15906218155))) (node (node (lf 13624254603) (lf 3825655849) (lf 129207784521898) (lf 136355146301546)) (node (lf 954862087519248530) (lf 70372771168304) (lf 1892535) (lf 954862087519248530)) (node (lf 12081004712) (lf 123709085573265) (lf 3277117) (lf 12081004712)) (node (lf 792729753094504590) (lf 139103322218653) (lf 117659421818926) (lf 792729753094504590))) (node (node (lf 43433863667727) (lf 1531963) (lf 7584211023) (lf 43433863667727)) (node (lf 100615985488007) (lf 963883583378350214) (lf 8389615723) (lf 100615985488007)) (node (lf 11879653543) (lf 1744981) (lf 117657408552976) (lf 11879653543)) (node (lf 132503030849705) (lf 15101305041) (lf 131953610063926) (lf 132503030849705))) (node (node (lf 113811198828687) (lf 1548349) (lf 132506722107568) (lf 113811198828687)) (node (lf 711654513434574986) (lf 128656552321162) (lf 1056891) (lf 711654513434574986)) (node (lf 129204361732267) (lf 14564384967) (lf 123155503644696) (lf 129204361732267)) (node (lf 102816485367955) (lf 15638257891) (lf 126457662455886) (lf 102816485367955)))) (node (node (node (lf 11208417415) (lf 279253966913847318) (lf 1117024664621220008) (lf 126458870415456)) (node (lf 12013723795) (lf 516143) (lf 139104933028053) (lf 12013723795)) (node (lf 15100797081) (lf 53331750412305) (lf 3162371) (lf 15100797081)) (node (lf 8707709976289488486540) (lf 136904298930377) (lf 113260301500446) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 8120639541) (lf 132507057873101) (lf 138554572243056)) (node (lf 47830836387863) (lf 1745101) (lf 576527280542384216) (lf 47830836387863)) (node (lf 100617059377319) (lf 132506252353737) (lf 3318163) (lf 100617059377319)) (node (lf 96218677297294) (lf 1135028616360984732) (lf 128654538260526) (lf 96218677297294))) (node (node (lf 87420906365063) (lf 4501284810151336230938) (lf 7449960495) (lf 87420906365063)) (node (lf 1253401) (lf 14027399367) (lf 8255266875) (lf 1253401)) (node (lf 11879653513) (lf 14832836821) (lf 128652524994576) (lf 11879653513)) (node (lf 797232803100295312) (lf 63229100089443) (lf 117660227125306) (lf 797232803100295312))) (node (node (lf 7600842271574581174410) (lf 68723570860061) (lf 64329148424243) (lf 7600842271574581174410)) (node (lf 14832345243) (lf 14832771277) (lf 1007727) (lf 14832345243)) (node (lf 129205167055019) (lf 66526963769431) (lf 138548666662936) (lf 129205167055019)) (node (lf 133603213598867) (lf 128108608413863) (lf 136353267253326) (lf 133603213598867))))) (node (node (node (node (lf 1204363) (lf 12416622771) (lf 1908841) (lf 128657222615126)) (node (lf 11879456911) (lf 103916399665309) (lf 16443662563) (lf 11879456911)) (node (lf 423372451913875478) (lf 4058707078566841466894) (lf 778303) (lf 423372451913875478)) (node (lf 1053937981860438154) (lf 136903762043093) (lf 117658213859356) (lf 1053937981860438154))) (node (node (lf 92919001391241) (lf 100617327796375) (lf 130307900334283) (lf 138553498501216)) (node (lf 86321931657363) (lf 4228243487) (lf 2040039) (lf 86321931657363)) (node (lf 15100747921) (lf 123709085573325) (lf 3227941) (lf 15100747921)) (node (lf 4058562945784431853606) (lf 1810525) (lf 128653464518686) (lf 4058562945784431853606))) (node (node (lf 1171471) (lf 136901614297241) (lf 139104396091565) (lf 1171471)) (node (lf 100615582834835) (lf 127007486189767) (lf 16712114393) (lf 100615582834835)) (node (lf 127005875364007) (lf 8855446076609772716176) (lf 3187075) (lf 127005875364007)) (node (lf 3288719377) (lf 6376054815) (lf 102266795671606) (lf 3288719377))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 132507057856721) (lf 113811198713999)) (node (lf 87421711769747) (lf 15638143177) (lf 139104664527069) (lf 87421711769747)) (node (lf 1400875) (lf 9003002018649834406036) (lf 86871619387416) (lf 1400875)) (node (lf 1466419) (lf 16242229475) (lf 131953878499386) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 132506789404873) (lf 1835104)) (node (lf 14027202705) (lf 139100906021021) (lf 1099011914909499570) (lf 14027202705)) (node (lf 10671579279) (lf 113813078204559) (lf 1056893) (lf 10671579279)) (node (lf 4094009387) (lf 123709622509721) (lf 128653330300956) (lf 4094009387))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 129758144512170) (lf 138553901154406)) (node (lf 117108525703317) (lf 70372905418808) (lf 1990871) (lf 117108525703317)) (node (lf 1417385) (lf 132505178595529) (lf 3162411) (lf 1417385)) (node (lf 97318524510375) (lf 123709890928797) (lf 100067235512366) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 1116994424628740248) (lf 1135039063399170220) (lf 25840603750411)) (node (lf 100615582834823) (lf 127008023109831) (lf 136905641238745) (lf 100615582834823)) (node (lf 1035927981531652230) (lf 133055269994707) (lf 100065222246416) (lf 1035927981531652230)) (node (lf 97318524526737) (lf 576514084926357584) (lf 123157516910646) (lf 97318524526737))) (node (node (lf 96217938911367) (lf 103366643826842) (lf 132506990739664) (lf 96217938911367)) (node (lf 102814874558603) (lf 129206509478091) (lf 139104597409980) (lf 102814874558603)) (node (lf 10994736874783114616842) (lf 423386749323591702) (lf 113259898847256) (lf 10994736874783114616842)) (node (lf 11289920815357093109778) (lf 495453140528414758) (lf 117661569302606) (lf 11289920815357093109778)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 132506789159081) (lf 1982578)) (node (lf 10403094675) (lf 1135011022027194524) (lf 139104933028083) (lf 10403094675)) (node (lf 10671595665) (lf 113813011087502) (lf 8657969249) (lf 10671595665)) (node (lf 12685025453) (lf 136904298930389) (lf 95668115193886) (lf 12685025453))) (node (node (lf 10403045515) (lf 3825655833) (lf 1941613) (lf 138554169589866)) (node (lf 954862087519273109) (lf 178126521466952) (lf 1761463) (lf 954862087519273109)) (node (lf 1368103) (lf 132505178595473) (lf 3350935) (lf 1368103)) (node (lf 96768768688294) (lf 139103053717661) (lf 1425454) (lf 96768768688294))) (node (node (lf 87420906365067) (lf 33539064422427) (lf 7584210991) (lf 87420906365067)) (node (lf 118208171532423) (lf 1035941177416278150) (lf 8389615675) (lf 118208171532423)) (node (lf 12416524455) (lf 14564368595) (lf 1179664) (lf 12416524455)) (node (lf 132503030849681) (lf 15101272273) (lf 136351656640566) (lf 132503030849681))) (node (node (lf 6420178585566483398790) (lf 4094124085) (lf 1085497268139327664) (lf 6420178585566483398790)) (node (lf 837755303000948874) (lf 14027432139) (lf 1056879) (lf 837755303000948874)) (node (lf 102815948431499) (lf 14430036119) (lf 126454038577176) (lf 102815948431499)) (node (lf 133603213615283) (lf 128108608643239) (lf 128656685744206) (lf 133603213615283)))) (node (node (node (lf 13355901063) (lf 279253416822489110) (lf 1925227) (lf 128657893703776)) (node (lf 12013756563) (lf 516127) (lf 139104933028021) (lf 12013756563)) (node (lf 15100797073) (lf 62127843434513) (lf 3293443) (lf 15100797073)) (node (lf 1433647) (lf 123709622395033) (lf 117658348077086) (lf 1433647))) (node (node (lf 13624369291) (lf 8120639529) (lf 132507057873069) (lf 138554706460786)) (node (lf 47832447000599) (lf 14228750536) (lf 576527280542384184) (lf 47832447000599)) (node (lf 96218610196615) (lf 132505178546321) (lf 3162467) (lf 96218610196615)) (node (lf 1450033) (lf 6510338135) (lf 131953073193006) (lf 1450033))) (node (node (lf 96216999387271) (lf 4501284810151336165402) (lf 7449927759) (lf 96216999387271)) (node (lf 12416393367) (lf 14564270279) (lf 2072701) (lf 12416393367)) (node (lf 15637815465) (lf 16443449557) (lf 131951059927056) (lf 15637815465)) (node (lf 1080961229026328744) (lf 194620672491619) (lf 1523770) (lf 1080961229026328744))) (node (node (lf 7600842271574581174406) (lf 4094074909) (lf 67627683438643) (lf 7600842271574581174406)) (node (lf 121506572230805) (lf 15906513101) (lf 1007711) (lf 121506572230805)) (node (lf 129204361715851) (lf 53332287348761) (lf 95667980976156) (lf 129204361715851)) (node (lf 1089971177462849682) (lf 15504007367) (lf 138552290541646) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190e0e681c90a99 0x191622984550be9 0xc4a323c2e3057d 0x16ea324c31705ba) (w 0x16fa325c62b08ae 0x192e325845308c2 0xfca326c1c70565 0xe0c2bb464f8276)) (q (w 0x194e01c80768ca3 0x187232ac32b0625 0xaca328c62d0ca2 0xe4c15f4657839a) (w 0xa7414d85ae8727 0x196e12082b28cb3 0x86232ec29f0215 0x191a32fc29b0472))) (q (q (w 0xafa330c31505ee 0x6f2195c32b0662 0x4ec0d3433182fa 0x19960e482b28cc7) (w 0xf42333c2790b21 0x13742ef4669864a 0xa6414d85c68cd7 0x114422c862a8cdb)) (q (w 0x183c1df86008cdf 0x198633083168ce3 0x19ce30783c30b41 0x16c614e82990b61) (w 0x44a33ac1fd0011 0x10241f8467781b2 0x19ee20484c28cf3 0xb7416b8329057d)))) (q (q (q (w 0x64c0ca84ee8cfb 0x1a0613d82ae8cff 0x10b2341c43b08dd 0xa7c15846858876) (w 0x16bc03a85c88d0f 0x1a2e03480088d13 0x22346c2990561 0x1782347c0ed01de)) (q (w 0x143c31346918a36 0x1a5628d860e8d27 0xc4234bc68f0bbd 0xeb415f4699859e) (w 0xe241c9469b8762 0x16dc03a85f08713 0x1a761e286008727 0x1a7e004806b0be1))) (q (q (w 0x1a86004806b0be5 0x1a8e1e083c50c05 0x1a962f980750b71 0xefc2f780750b69) (w 0xc9c15f46a78d4a 0x1aae11c860a8d53 0x173c356c2390c49 0x1ac603a81b88d5f)) (q (w 0x6f2359c4d309c9 0x148c29646b5845a 0xa6c2cc4523825a 0xf1c1df85a28a5b) (w 0x1ae607880088d6f 0x5f40db46bb81e6 0x3cc03481128d7b 0xa7414d86888d7f))))) (q (q (q (q (w 0x1b060be84328d13 0x10ba361c0750225 0x14542d543e387c6 0x146c28a86248d8b) (w 0xc4401d80768d8f 0x19ac30946c9862a 0x16841e386008cd7 0x16a422885a68d97)) (q (w 0x1b360a381bc8b53 0x165613d82790b29 0x1632367c4d30a11 0x6f2368c5e304f2) (w 0xa742cb46d382f6 0x3fc05a4597853e 0x167a07fc09706c6 0x1ade35b86030786))) (q (q (w 0x6e205ac20b0169 0xa9c0d546d582f6 0x19f633e8474854f 0x11cc23882e50835) (w 0x116422986308daf 0x1694072858c8db3 0xb9c23a46db8bc6 0x11742df46dd85c6)) (q (w 0x11442de46df8c62 0x170a36fc6df08ae 0x187a370c5b506fa 0xbfc22746e388ba) (w 0xaec15e83468dcb 0x1ba624984c08dcf 0xaba375c2d30629 0x4c412746ed8506)))) (q (q (q (w 0x13e4326424f84a2 0x7ac12e42518a0e 0x1bc627f84828ddf 0x1bce18b82f705e9) (w 0x13e415946f5862a 0x1407b46f78a0e 0x1bee0ad81dc8df3 0x1622011c2d10045)) (q (w 0x93c08a861b0dda 0x141c27c8671096e 0x9442ab46fd8462 0xf042f8839300ca) (w 0xeac14186b28dff 0x173409d86108e03 0x1c0627c87008e07 0x130237ec6fd0ce5))) (q (q (w 0x10e427047058706 0x13fc0f584828873 0x1c2616883168e0f 0x22385c1e70905) (w 0x19ea386c0d701a6 0x83c137470f89f2 0x5ac0d64711840e 0x1c5628385030e27)) (q (w 0x9bc1398193030d 0x1bf425486708e2f 0x1c435d87168dfb 0x151c28e471980d6) (w 0x147609680010a4a 0x15420b4c16902da 0x5b62ed859b00ca 0x1c6e35d805d0aad)))))) (q (q (q (q (q (w 0xf040b682730ce6 0x2c0b4416d8786 0xdc087819f00ee 0x177c0b381e704e6) (w 0x59c0b68083038a 0x7b40f481ad0356 0x11c28385030e2a 0x5b6307861703ce)) (q (w 0x17dc2d387190bc9 0x18cc1e083c303d6 0x79c0cf816d0c3e 0x5b4257867082db) (w 0xe4a0b6c5070432 0x19cc0d6c60f0782 0x7120b6c16d038b 0x1c620b6c16d0276))) (q (q (w 0x1adc2f785dd00ea 0x18420e2c3bf0782 0x5b433881e98966 0x1c7625b85cc82db) (w 0x4dc389471f82da 0x120c0f3822f038a 0x1814068849307ba 0x12d4004860b0c12)) (q (w 0x1ac03884ab0962 0x18342f786a70b96 0xefc38f86b70c0e 0x141c28184ff0782) (w 0x18260b680470dfa 0xdac117813707e5 0x13fc241848103ce 0x1c400480d10a06)))) (q (q (q (w 0x124c1ee85f300d6 0x187435186b70c06 0x12d425b86250c46 0x187c2e784ab0962) (w 0x1bf40b686090c4e 0xdae0fc871882db 0x19c425b84a90d5d 0x8e40b643f382da)) (q (w 0x18b4259860a82db 0x129c25486048c13 0x1c2c0e246098c12 0x18241ee84ff0e0e) (w 0x7161f983bf02da 0x5b40e284a90c31 0x7160e381aa82db 0x186a351c2390c69))) (q (q (w 0x108237ec6190926 0x7142aa442185da 0x17bc35380650276 0x12ec25486090d6e) (w 0x141c281816d0dfa 0xf041df8613008e 0x12bc30b416d87e6 0x5b41f9c671038b)) (q (w 0x18260e381a882db 0x5b4353c71d0ce1 0x1ade16e82d882db 0xc52382c23b0e09) (w 0x1adc189470b803e 0x6440c446b7862e 0xac2389c1bd0376 0x9d41574719837e))))) (q (q (q (q (w 0x1c860df82b28e3f 0x8e42bd47238376 0xf742124725846e 0x17ac0b585c2884b) (w 0x183c1e085f08e4f 0x1c1638285728783 0x240f3804104e5 0x35c06986f1062e)) (q (w 0x185c075811306ee 0x1c1c2ef4729895e 0x124c38085890e52 0x184430b861907ba) (w 0x12a425b86130b9a 0x1bc2394c4af0966 0xf7425486250926 0x188c259861d0c3e))) (q (q (w 0x186c1e08729095e 0x1bd2378c16d0ce2 0x1cae35d80f305a2 0x34c18b80410011) (w 0x44c139837701ae 0x178437881e70e56 0x188c1ee84930e0e 0x187c2e786250c3a)) (q (w 0x5b430d83c10e52 0x12bc25984a9096e 0x4ec10e416d8ce2 0x5b60b686728de3) (w 0xafa383c23b0981 0x9ec30d4729865e 0x141c27f81eb04b6 0x1c042c4472b82ce)))) (q (q (q (w 0x12a430c849301d6 0x44c11c86fe8e03 0x3362548619019a 0x124c38087058e0a) (w 0x12a430d86190bbe 0x19cc27c872b0ce2 0x138a395c3f30d4e 0x13e438085df04f6)) (q (w 0x12a430c849309fe 0x10bc24984370e0a 0x12a425983e70c32 0x11e4338861b0d4e) (w 0x13e4339872b07e6 0x9cc2f0416d82da 0x942380c1e703d6 0x19435285590d5a))) (q (q (w 0xbc418b47058226 0x35c069870d0d42 0x10d2350c30306ee 0x183a395c03d007e) (w 0x10dc271416d82da 0x12dc38085ce8e5b 0x10d2380c4af0c46 0xaca397c0390076)) (q (w 0x10ec21747318472 0x16e409d82188e67 0x173c35087048e6b 0xc0c33884a9096e) (w 0x8ec37f47058782 0x33438685730226 0xbc438286a70c32 0x1c1633884a90782))))))) (q (q (q (q (q (q (w 0x4dc39bc1670379 0x13fc10c82610e73 0x9e4157473b8a0e 0x1cfe28384f90e7b) (w 0x1d0627983610775 0x8a3a1c17d0371 0x1cd2011c15502ba 0x1cd628381eb0e76)) (q (w 0x4dc09d83310b71 0x1d1e14481348e8b 0x10bc13680230886 0x1882011c17d0e86) (w 0x13e4217843b0cca 0x13ba3a4c16d0a0e 0x1d2421482670e82 0x8640f380230b72))) (q (q (w 0x178435d80eb0e8a 0x5b4283810f0e6a 0x12dc2e780e307ce 0x12bc31184b30c3a) (w 0x19c4382803f0e1a 0x1ab41e082ef0ce6 0x19c425484b70b9e 0x1cd60f582188047)) (q (w 0x5f42ef81eb0e75 0x4dc09d85b7037a 0x19ee33d86148e77 0x13b23a0c5070e69) (w 0xd6c37387458876 0xe241bc835306b2 0x3ac168812b062a 0x43c25786bb01e2)))) (q (q (q (w 0xe243a085de8713 0x12cc308873b05de 0x1a9c1f980e3021e 0x19cc382803f0e1a) (w 0xe261e0816d0ce2 0xb4418a83370cf5 0xe0c39f85df0d76 0x46c08b85730b12)) (q (w 0xf0430c86110712 0x8c25984a909f2 0x19cc382810f0ce2 0xe2611c86188047) (w 0x12a4011867b8d4e 0x12941f340238ce2 0x12d41f346e7894e 0x19ea39dc4b10e0b))) (q (q (w 0x177a3a4c6710952 0x45c35d85890e7e 0xb141bb83470226 0x1bfc18b831305a2) (w 0x10ec1e086730e92 0x12bc1f3842d0882 0x5b401186710966 0x178439f858a8dff)) (q (w 0xb4400486bb01ce 0x1d24087803d062e 0xf9c21a83c10ce6 0x19c425780230966) (w 0x9442ac40238dfe 0x8c08986a500ca 0x19cc35083030e92 0x8e37f86710782))))) (q (q (q (q (w 0x1a8609984a30cfd 0x86a37fc35f0945 0x4ec38a474983d6 0x13cc10a84ec8e2b) (w 0x6540cc81b88e97 0x64c0cb81b88e9b 0x1d460aa81b88e9f 0x6f40aa801d0299)) (q (w 0x1c4c2db47538372 0x1a9c3a081370276 0x1d561f980230bbe 0x4ec3abc1bd0b6d) (w 0x1d5401e8741026e 0xfcc308867b0bbe 0x1aec25984a90d4e 0xdde33983770226))) (q (q (w 0xfce389803d0379 0xdde1e082d106ed 0x13cc27682150945 0xaf417c82fb0e83) (w 0x12a4011816d05ea 0x16da3aac03f095e 0x141c308867b0de2 0x1a9c05c84b30952)) (q (w 0x34c00480410ea6 0x19cc3aa811301ae 0xf0233dc4b70966 0xdde1bb867b062e) (w 0x112a33dc32f0629 0xddc33846f188d6 0x1d56207846e86ef 0x4aa3acc2750561)))) (q (q (q (w 0x19c41bb8065019a 0x9c414783c10ce6 0x177a066c5df02da 0x1433980cd0d76) (w 0x1c043568218819b 0x4ec06685e10d76 0x19cc00284a90a0e 0x336353867103d2)) (q (w 0x7a618180710d3d 0xf061bb86730782 0xf0234fc23904a1 0x11c38a40cd819a) (w 0x1844353861306ee 0x33433884b30046 0x1a9e1b084f2819b 0x64c33f81950d42))) (q (q (w 0x5b400380cd030e 0x19c425784a90046 0x19cc0d683c1033e 0x124c2ff402386ee) (w 0x5b619983d8819b 0x195a0d6c1bf0375 0x157a1bbc50709f2 0x7241e0c5bf038e)) (q (w 0x190c1e04657833e 0x190e24884be8783 0xc4a338c35d057d 0xb14188467380ea) (w 0x1a8609981e48cff 0x11bc239815f0835 0xe141c582be8d5b 0x1c561ce82be8e03)))))) (q (q (q (q (q (w 0x13823adc2df057d 0x124c25f44e1886e 0x78c09781e08ebb 0x78e186811283c3) (w 0xc5a3afc32d0d51 0xccc188476180ea 0x1d9624884c08ec7 0x17c23b3c33d057d)) (q (w 0x7ec13947698d3a 0x1db61af84ec8ed7 0xaba3b7c2790d19 0x41a3b8c50109ea) (w 0xf9a3b9c3c7017a 0x1dca3bac4af0966 0x143c376477781ca 0x1de628a82ae8ddb))) (q (q (w 0x14223bdc3010899 0x103423a477d8a32 0xe7c1cc82be8eff 0xe7e1cb87148733) (w 0x1dea38ac3390ecd 0x1d9e23a846f0332 0x1dee106821504d9 0x1e0615080e5020d)) (q (w 0x1e0e20483830985 0xc4a3a8c7510379 0x130a3c2c03f006e 0x110421647878482) (w 0x30c1b8478985de 0xa9406181068f17 0x1e3e18e83d08f1b 0xf323c8c3a70799)))) (q (q (q (w 0x117c28447938756 0x2c605880e08f2b 0xfb23cbc4d70a11 0x1ac08943ed8812) (w 0xc4c00d83108f33 0x1e761c087068f37 0xb623cfc3330f35 0xf623d0c3110f36)) (q (w 0xbfc1ec47a3871a 0xbbc3d047a58602 0x1ea615f875f0f4f 0x12f215bc539056d) (w 0x40a25ec4090a22 0x1041794539808a 0x13b23d5c42f085a 0x1ebe24c87ad875a))) (q (q (w 0x1de23d8c40d08dd 0x8dc15947b38482 0x2d604c80b48f6b 0x86a28bc5170cd1) (w 0xefc1b84669854a 0xa861508776877f 0x41a3bbc51b0799 0x143c36743c38786)) (q (w 0x1e0e28987828d9f 0x228fc51f0001 0x149409640018a42 0x1496293812c8a43) (w 0x4b2293c5290259 0x151c29f412d8a56 0x14ae2a3852e8a53 0x149a292c5450a49))))) (q (q (q (q (w 0x14f428f45278a86 0xade29e82b68a3f 0x1bc2000c5370001 0xf1c3c6452f85fe) (w 0x14f61e3878a8a6f 0x14221b5c07506d5 0x106c23a453f88b2 0x150e2268199025e)) (q (w 0xc0423945458d5a 0x1bc601e81868a8f 0x1a323c5c0f504dd 0x147c299478d84f6) (w 0x1ede22286ac8a67 0xbd2334c0c30cd1 0xc5418887b98076 0x11d40cc844c8f77))) (q (q (w 0x66c22547bd88de 0xe40c347bf89e2 0x9c43c286748f83 0x1c8639084728f87) (w 0x7723e2c0c30215 0x11cc2798411032e 0xc523e3c44508de 0xec00187c985b2)) (q (w 0x1e843e6c2f50f97 0x1f4606880088f9f 0xa3c27847d381aa 0x1f5e00c80088fab) (w 0xd6c38fc71f09e1 0x12f624984bc8fb3 0x3823edc4d90a11 0x9041bb47dd8056)))) (q (q (q (w 0x1efe3df84ec8fbf 0x38c29b47e1893a 0x85610a84f28fc7 0x1a323f2c2f90859) (w 0xee415f47e7837e 0x65c27943b9876e 0x1db61ae876c8fd3 0x12cc35647eb8e82)) (q (w 0xb8416e846e8fdb 0x11cc17284708fdf 0xc400680008fe3 0xd2c29d8307060a) (w 0x61b683710126 0x10e2006c6e107a1 0x8240ff40318926 0x9cc182c2710127))) (q (q (w 0xb8c17386828697 0x10e6077827086db 0x10d42168179089d 0x1fce0bc82708a77) (w 0xf9a3fac4450e81 0x10ec34187ab081e 0x1fe614681348fef 0x5ba3fdc3c10565)) (q (w 0x13b20b7c5250a62 0x10f42164525888a 0x1ff620982be8a63 0xe1e1c88387057d) (w 0xe461d0839b057d 0xe861ae82fd0c8d 0x13ca323c43d08dd 0x13c23ffc443051a)))))))) (q (q (q (q (q (q (q (w 0x7fa400c49f0512 0x200e1368271013e 0x1a0a402c19103b9 0x1c5432348078e2a) (w 0x11de0ec84768c8f 0x13ba1e1c0b90785 0xb7c3d04809888e 0xe84276480b8622)) (q (w 0x203e17782be901b 0xafa408c49d057d 0x136429f47e18fc2 0x7c00a80e08a7f) (w 0x11043a0401585b2 0xe41894813857e 0xdb43b683a2902b 0xbbc29848178876))) (q (q (w 0x1ace24986b28a63 0xfba40cc2bb0775 0x19c209cc40b0272 0xbc4189440b85f2) (w 0x195617786548ce3 0x1ca240dc2fb08dd 0xcbc33f47298652 0x1e9e15c87a68cff)) (q (w 0xdb43b6c76d057d 0x1ee418a481d8876 0x1eea3dcc2cf0d32 0xbec2a1481f858a) (w 0x208640d87bc8a87 0x9ca2a1c5430d59 0xaf43fa482383fa 0x209615e844a8feb)))) (q (q (q (w 0xc52413c5170a99 0x19d413748298592 0x5c1a983789057 0x1ea2364c6c9000a) (w 0x1a6c409482d894e 0xb7c1b687ba9027 0x119c276482f8572 0xafc180846e9063)) (q (w 0x11bc26784ec9067 0x59c2114835888a 0x174c22d85c8906f 0x20ee0b381a89073) (w 0x175a41ec3ab0eed 0x5f4139483f8482 0x210e1c185169083 0xac2422c18104e5))) (q (q (w 0x1540d44847839a 0x212e0e482b09093 0x21360e081c30a41 0xf641d983af057d) (w 0x9c410482728767 0x138624984e0909f 0x6da428c4cb08dd 0x75c0dc485387f6)) (q (w 0x215e0be827090ab 0x6e242cc3e70869 0x11b40dd485b88d6 0xd5c1a843fb87f6) (w 0x1d440a681bc90bb 0x218610484f090bf 0x6f2431c4030379 0x75c0dd48658042))))) (q (q (q (q (w 0x21a603a831490cf 0x21ae1f2848f0971 0xbca379c6f310d1 0x21b621a842f05f6) (w 0x1d6a437c1fd04dd 0x1d6e189831505f2 0x532438c0670375 0x5640a648738806)) (q (w 0x21de0a081b690eb 0x21e6138809f04d9 0x128a43dc19708e5 0x108a244c48906b6) (w 0x10dc211487d82d6 0x220610681fe90ff 0x1b5a441c40707dd 0x942442c12f03a2))) (q (q (w 0x8dc1574887846e 0x222e28384f91113 0x65c446c209052d 0x222e13c888a911f) (w 0x1472448c09d0011 0x5ec1a5418f831e 0x141c27c87b48a3b 0x13bc18083ba9127)) (q (w 0x14ac290489589e2 0x14ae0e487b48a43 0x113a1f8c13b07e1 0x7240d448978336) (w 0xc00380da9133 0x226e09b81a681b7 0x19ea44ec2830ef1 0xb8418a467b8592)))) (q (q (q (w 0x1ef619787bd113f 0x4742ab88870ae5 0x221e3658023023e 0x228606280c90011) (w 0xac2451c0710dd5 0x196c30c48a5838e 0x196e28384f90956 0x155c0e3811d0ae6)) (q (w 0x229e01186cb023e 0x221e45388870b99 0xbd2453c7d30d95 0x104c3e448a985f2) (w 0xb623e4c0230666 0xb7c16c48ab85c2 0x22be28386ec915b 0x15cc45385cd046e))) (q (q (w 0x1b2c08c8589023a 0x129c3a048b18046 0xaf41d882fb05b2 0x9cc0be82f50572) (w 0x434189888b0bbe 0x229c2e688b10c36 0xe4c18a801f1122 0x162408e85730d3a)) (q (w 0x16dc01186cb0232 0x1de2458c769110e 0xbd40be85df04f2 0x18643a982d90572) (w 0x8dc45884a5095a 0x141c00f88a70b9a 0x4742b981190b12 0x16dc18a83130046)))))) (q (q (q (q (q (w 0x1b2c44383930ed2 0x8439148a78d3a 0x8dc44585df0d76 0x4642c4850709f2) (w 0xc54011811d0ae6 0xe4c45381130ed2 0x1b2c44385b70d3a 0x79427985428e47)) (q (w 0x56c25582f905f6 0x5f40b9822f05ea 0x6f40dd826904ce 0x1aec45182c90042) (w 0x22c608983150626 0x186420187c908e9 0x73412081bb0c2a 0x13e43b782af037e))) (q (q (w 0x4742b985570a0e 0x16242ef8279062a 0x173445880f7000a 0x4643b4811f0e46) (w 0xe4c45381130046 0x1b2c44385b70d3a 0x6f411680da8807 0x100c01f80410226)) (q (w 0x16dc34e83930626 0x8c08e8769110e 0x196c2e643938d96 0x73408e85731126) (w 0x1da41c983330c2a 0x1b2c011811f0aae 0x100e209846e8727 0x196e21782fb0869)))) (q (q (q (w 0x42a286c50d0f2d 0x724343469d80aa 0x167407285848d0f 0x10fc21747238bb6) (w 0xf6407e83bc8edf 0x10bc44b82708f2f 0x12c42e047c98cb6 0x21e400445af8b5e)) (q (w 0x6e40db8019006e 0x141c27d83ce8b83 0x17062e08270910f 0xdc3eb489382e6) (w 0x9c23ebc1b9036e 0xa7c296489781e6 0x229e1ac83528a5b 0x22c627783610945))) (q (q (w 0x88c13648b389e6 0x166c0c88197116b 0x8940db48b7826a 0x166c09a8173116e) (w 0x91412185970532 0x1132112c29f0a5a 0x22de238847505fe 0x22e606280f10225)) (q (w 0xf3a45dc1f904dd 0x1cec43648bd863a 0x2306107826c917f 0x230e0ad8157036d) (w 0xa3422188b10ffd 0x231614688029163 0x128a463c35906a1 0x5d438946a78d4e))))) (q (q (q (q (w 0xc7418348c9837a 0x15442f085db0586 0x141c28285dd0bc6 0x23360b981349197) (w 0x12dc03a88cb04e6 0x232e0898047096a 0x4d445d819304e5 0x46c08e88cb0b62)) (q (w 0x90c14c82250446 0x111c44248cb848a 0x2346221842e919f 0x1bc08948d382ea) (w 0x5cc3a7827091ab 0x44c037868a91af 0x32345c8cb044a 0xc7425b850709f6))) (q (q (w 0x7a42d9811d0b72 0x894123811b0a9a 0x44c345829d1196 0x37c14d85cd044a) (w 0x37e10388c0801b 0x6d60ad81570369 0x12820f4c29b0b99 0x1aec2f042478d4e)) (q (w 0x1a2e14c85de8b67 0x6f43a7822104da 0x894006810f03d2 0x1a9e14e85b68443) (w 0x91412181350442 0x5cc353422183d2 0x90c1228221026a 0x1bc0dd48c183d2)))) (q (q (q (w 0x64446085b1028a 0x7a41218245026a 0x1a2a2d8c221044a 0xf411285b10d72) (w 0x11d2006c00d0442 0x13ec3c742218e2a 0x1e0c2df42258a0e 0x170c2b485bb0b72)) (q (w 0x1ae63c185e68b63 0x93a3c1c43b08e1 0x93e25b800d0952 0x44a3c7c10f04e1) (w 0x1ec08948c18036 0x35c46048919122 0x16241d5861a9183 0x33606685fa9197))) (q (q (w 0x112a24bc49709dd 0x55c0dd444b8602 0x23660be886c82af 0xef2435c4ad10d5) (w 0x183a1dec2b90576 0x12b41f248db9196 0x28443c848f02fa 0x112c27848dd90de)) (q (w 0x5f445b444b89de 0x12bc46348df836e 0x5240dd48c7891e 0x238e0e8813491c3) (w 0x1a6c1dd48e583aa 0x239e1b083b905fa 0x166a474c1750edd 0xe40c448eb8d1a))))))) (q (q (q (q (q (q (w 0x76c09a40398376 0x8543a248ed83b2 0x239c27942158876 0x103423848e789de) (w 0x127c14484ee881b 0x37c378871091df 0xf2c011877691e3 0x23d638a83d891e7)) (q (w 0xafa47bc43b09dd 0x146c34948f9867e 0x16e637085b88d27 0x1b862f583810ad9) (w 0xd1603a80630689 0x15d220ec2e50839 0x189247dc37d0702 0x23ee47d857b06fe))) (q (q (w 0x182c30183830ae1 0x5640dd460391f6 0xae43de460b82be 0xae417a86488f7b) (w 0x44c0d9827291f7 0x1b5247ec0d103f2 0x1aec08946d580d2 0x24061b4839291ff)) (q (w 0x229a297c1990a5d 0x1a2429648a78142 0x21ce01088728d13 0x100a3c6c50f0f19) (w 0x142c3594903865e 0xb8e171882e8d67 0x22c21e3c3c70f89 0x137443e47c58266)))) (q (q (q (w 0x1ba628586e8905f 0xc23f6c4a90fd9 0xd743ad403189b2 0x14ae14d852a8eb7) (w 0x142243ec29d1131 0x143c272450b8a16 0x241614e81a89163 0xf423dac29b0f69)) (q (w 0xa7433249078a26 0x242e28a87209213 0x1f603e800300fd 0x237203fc2a5078d) (w 0x117441741fd83fa 0xc62888030878f 0x1472288c3a10eb5 0x1464295451d800e))) (q (q (w 0x20be22b887c8eb7 0x1fda285c4d30a15 0x1d437947f78572 0x21f628c89088de7) (w 0x2376200848d07cd 0x882484c03f05e9 0xa0c458490d83ae 0xfb622983ec921f)) (q (w 0x21d237cc0030df1 0x6221fec02107fa 0x24462148041032a 0x1aca489c2b90899) (w 0xbdc179427d84fa 0x4c425a814a922b 0x51c09e86d68297 0x244e489841a922f))))) (q (q (q (q (w 0x1bcc48cc8fb05b1 0x247602086b69237 0x60a48fc03d0fad 0x2486217842d0082) (w 0x22491c0710cf5 0x196c227492580da 0x354117444f885e 0xbc435b4927828a)) (q (w 0x44a495c0031253 0xb041df492d81a2 0x1ad602086b4877f 0xaec16b492f8fa6) (w 0x24ce04d80f49263 0x10b249ac175036d 0x9ba49bc4730616 0x111c27949398136))) (q (q (w 0x111c12388089277 0x24f600280f4848f 0x14d249fc1f10269 0xc9444345278a4e) (w 0x9c401f80f48a6b 0xf5c405488790f2 0x250e0be85c09283 0x8ba4a2c2f10869)) (q (w 0x7c413541438286 0x12ac251426b850e 0x22cc41284a2928f 0x3bc13544a38896) (w 0x9ae0fc826c81df 0x10ba412c72f0661 0x22da4a4c44f0332 0x7c425149139226)))) (q (q (q (w 0x616180008947 0x243a4a5c28904dd 0x5cc43c490f8926 0x17d409d85c8929b) (w 0x97e14c825e929f 0x2546230845d0c51 0xf1a4a9c0e50b11 0x12415343c787ba)) (q (w 0x1bbe26d86ee92ab 0x255e151813b0e69 0x256606180bb0ae1 0x172a39ac2990e69) (w 0x25664ac856b017a 0x256e2eb813b0c59 0x14324aec33708e9 0x30c10e450d8532))) (q (q (w 0x97614c825c92bf 0x23424b0c1e70cbd 0x127c36348d182f2 0x15415346938d26) (w 0xa7c2d0496388c6 0x259e14c850892cb 0x25a6231845d0bed 0x18ea4b5c15b03bd)) (q (w 0x4d24b6c5190a2a 0x21524b7c2490496 0x4fc0dd497180c6 0x25d60df878c92e7) (w 0x69c0d5802f02e1 0x25de0fa826e82e3 0x2239bc7370845 0x59c44d497981da)))))) (q (q (q (q (q (w 0x1cc0a281ba92f7 0x25fe14c82ae92fb 0x10ca4c0c27b0a1e 0x26024c1c43d05de) (w 0x11c0dd49858472 0x26262088782930f 0x21d24c5c4eb0fe1 0x136c4b348758032)) (q (w 0x92c20a84d0931b 0x26462098220931f 0x13c24c9c1370e69 0xa64377499586be) (w 0x25fe13c897e8ddf 0x1cd24cbc4610a11 0xa6412d41a18342 0x266624e872884b7))) (q (q (w 0x13e028804f0a3d 0x11ca28fc49909e1 0xed4279499b8876 0x167e4ac859e933b) (w 0x231a4cfc37b07b1 0x11d2463c48f0142 0x11243fe49a18666 0x23e2224c47308ea)) (q (w 0x83c27747fd8676 0x268e09a88f98422 0x259a4d2c2990a7d 0xcfc23a49a789ba) (w 0x227c35649a9881e 0x26ae20b82be913f 0x202a4d6c03b05e5 0x1b6431444218842)))) (q (q (q (w 0x8e4157466f8cde 0x26be26a86128db3 0x185a4d8c2390b01 0x14cc0f749b389a6) (w 0x14ce0e3873083df 0xf3221cc17b0871 0x10444ae49b591b6 0x9cc0c9829692bb)) (q (w 0x11743ed49b784de 0x26ee03981ba9373 0x7ba4dec1bb0b6d 0x1cc4704095812a) (w 0x8d40e582b283df 0xa1629382848397 0x149e26a84d30c65 0x1032319c2c30c9d))) (q (q (w 0x6f2206c19b032e 0x114430a48e180e6 0x116c22885f8937f 0x26ce4d9861a9383) (w 0x270e23184610be9 0x186229ac3ab0a69 0x8dc2a449c586fa 0x76c23a45498a9e)) (q (w 0x15aa4e3c337082a 0x159a2b5c725107e 0x159e1b48959017e 0x20fe2b7845b0af1) (w 0x6ea2b4c29d0ad1 0x18224e4c1d3027a 0x203c216460982ce 0xafc22284f2901f))))) (q (q (q (q (w 0xa343a349cb8772 0x273e11c8668939b 0x8fc11e82810259 0x27460e486650562) (w 0x266a332c2390cc9 0x17e24e9c33703b6 0x153a4eac46308ae 0x71c4ebc5610472)) (q (w 0xd0a4ecc2b1055e 0xdc07a434385fa 0x277614186b293b7 0x16b21f8c2c307e1) (w 0xa4449d49df8f1a 0x27860af81dc9277 0x17324f1c4d70c35 0xaca4f2c6010186))) (q (q (w 0x185a4f3c51b053e 0x14224f4c61309b2 0xc49e49eb9366 0x4d449f894a927b) (w 0xc00280f893db 0x11cc4f0846e81f3 0x1c9e393863493c3 0x152a4f7c23913cd)) (q (w 0x145433249f184f2 0x1f8e3f1826e8ccb 0x186a0edc1db12b9 0xdf4261495d935e) (w 0x4d24d7c51b0472 0x164a4f9c28b050e 0x8e42fe49b19362 0xa7415849f58b92)))) (q (q (q (w 0x11c40cd88b693ef 0xafc220880e93f3 0x27f622287b093f7 0x57c4ffc1910269) (w 0x280e26c86369403 0x14f61be82c30a79 0x28162f584dd0c69 0x281e2d384dd0b35)) (q (w 0x17b2504c4d70bc9 0x177a26ac4dd09aa 0x135c31f44dd93c6 0x134c2f449e389b6) (w 0x9b22f4c9e30bda 0x136c30b483b9076 0xe0c2f549e38bbe 0x145c30a43838ada))) (q (q (w 0x13545044a0b8aae 0x248621d89209413 0x18fa506c72f1255 0x18da293c5271406) (w 0x184226ac4d51412 0x142c31c463f88c2 0x60421a450b8c7a 0x17ac35c85e28c73)) (q (w 0xb3e16786608d73 0x1422501c411116d 0x1e042c44a098bd2 0x283e32589ea8f03) (w 0x10d2508c4ab1165 0xdfc2ee4a13910e 0xeac3594a158ada 0x1ae635c856c942f))))))))) (q (q (q (q (q (q (q (q (w 0x159a484c2f91211 0xa641304567842e 0x286608e802284c3 0x193249cc09d1271) (w 0xa6c0e5464d853a 0x18ce22f86328397 0x23f2123c133048d 0xaec4c848fd81e2)) (q (w 0x14ce14e85329323 0x19921f8c45f07e1 0x144c26046658546 0x1cc614d87309437) (w 0x109234ec3c90d39 0x14644e8442588b2 0x61e2800093a3 0x1d22152c2a512bd))) (q (q (w 0x145429943c58532 0x1cc628a87308a67 0x2742212c4d90849 0xbf435644d9853a) (w 0x13bc1b083bb0572 0x12d4325474989e6 0x1b8637085dc92bf 0x52e104814b045d)) (q (w 0x113a4e8c2c30c21 0xe042bc4a1d8336 0x7e40044a1f8c0e 0x8bc063878a9443) (w 0x154428b85e08f17 0x1842511c2990bce 0xdf42f04a2588a6 0xa6451185dd8bba)))) (q (q (q (w 0x18ac22f85f8944f 0x20dc136462b8c8a 0x244e48986d68c8b 0x28a630e845f0be5) (w 0x1ada515c45f0bfd 0xc2516c1b90852 0x1b44954031874e 0x189c1be860c9257)) (q (w 0x179422c85e28c1b 0x28c622c8612945f 0x1242ae4a338c22 0x28de0d88312946b) (w 0x15b42f088430aa1 0x28e622d85f49087 0x178a515ca2b0c5d 0x96a51dc5e708a6))) (q (q (w 0xe40db4a3d82ce 0x17762ee85ea8073 0x28fe31d84530c59 0x210e2f588430bcd) (w 0x16c2520c24110f9 0x15a41e5829d0482 0x180c50545b1941e 0x45c4da4a0b8796)) (q (w 0x259450583cb0c06 0x34447e822e936b 0x5f43e448fd83f2 0x282e1f389eb0cde) (w 0x19bc0be89490fad 0x282e1f38a0b13d6 0x113c521c19b10f1 0x27ac337817d085e))))) (q (q (q (q (w 0x16c41f389b51416 0x1e4c08b85828b63 0xa7c2f688430b42 0x16c41e586030532) (w 0x210e51286148f27 0x16c42f487930a12 0x1b922d8c4b70962 0x6e421983130332)) (q (w 0x1e4e0bf82f100da 0x15fc2e285350b7d 0x46c08a829d0a9a 0x1afc00445358b2e) (w 0x34065854d91fa 0x14d42e2c9650aff 0xa742dc45358b62 0x283a2dcc3cb096e))) (q (q (w 0x1cac3e449b58a6a 0x26cc29a85088f93 0x5ec3e449eb944a 0x113c52180088f93) (w 0x113e3e4817d085e 0x27ac227866f0a15 0x12c429a83e7136a 0x46c25b8a26889f)) (q (w 0x142e1e5829f0b42 0x142c2f48a250a11 0x113e30a85b1089e 0x142e1be84b70c01) (w 0x15a2227c4b1089d 0xa742dd84090f0e 0x209c08d85968a6b 0x14d62dc829d0a6a)))) (q (q (q (w 0x15a6138828d13d9 0x1a413982270379 0x165e0bd86bf01e6 0x44c14780630255) (w 0x7e406880f104de 0xf2c2cbc5970012 0x16c614f85a10afe 0x12dc1e5857f0c05)) (q (w 0x113c2d885348aff 0x15b412086b88a6b 0x46c51145b18532 0xa7c2d083cb0b62) (w 0x12dc2ee45b18a6a 0x14d42d882990796 0x16842e285968a6b 0x179c14e829f0b7e))) (q (q (w 0x113c1e582990a6a 0x15a40bb89ec8a6b 0x21f412085728ad3 0x5dc25145978b6e) (w 0x1d64138826f0302 0x14d425885b70392 0x28841374177889e 0x16dc0e487590947)) (q (w 0x27a20bbc53502ee 0xfc3258509086a 0x14d4258803d07ce 0x25ec3c545b182ee) (w 0x72407a81f904d6 0x16dc43e82310d2e 0x72435d875904aa 0x192c0bb85b10b6e)))))) (q (q (q (q (q (w 0x5de30a85970a6a 0x1424135c4b113c5 0x16c33845978c96 0x19ac18c83250aae) (w 0x14d40bb859680b7 0x19bc494862a82ef 0x19bc4a2862a8b2f 0x209409e85688b63)) (q (w 0xf9c2d8850913d2 0x15a60bd827303f6 0x10c220808b068d 0x1b40dc83130c92) (w 0x18ac0bf82f10866 0x16c2f840438cde 0x142428583d10636 0x113c1e585690086))) (q (q (w 0x1422021c1770a6a 0x12dc2cb405b8a6a 0x21644f4408b806e 0x16c01e803f0962) (w 0x9ca021c0430116 0xaca045c17d03f2 0x16a1a3c3d108ca 0x12c44f4405b944a)) (q (w 0x24135808b08cb 0x14d6021817700b6 0x8ba1a3c3470a11 0xa3409a813d1186) (w 0x27a40be88790512 0x9ac04d809f0962 0x10c29a805b0012 0x1854021c177089e)))) (q (q (q (w 0x1a433b405b8c32 0x9ae06886c282ef 0x1afc4b880cb0255 0xa744dc444f82f6) (w 0x12c42db86130c2e 0x2232227c3cb089e 0x1ccc13982710ede 0x12c41f3844f0302)) (q (w 0x1d4407788e2889f 0x3be0bd80690daa 0x904077864d0b6d 0x45c08a85730aae) (w 0x3be2d0805b089e 0x1422227c16710fd 0x28cc3ed45359466 0x17c22b4c29f0c26))) (q (q (w 0xa7c2b48a0d0f2a 0x12c41f386110c2e 0x10440a40ef81de 0x3be25b80ee8ad3) (w 0x186c2c488db13b9 0x52e388814a8b2f 0x19f2045c08b0011 0x155a2d8c2b3037e)) (q (w 0x17c40898063044a 0x16dc2bf826b01a2 0x89614f829d0b42 0x184411289970b6d) (w 0x14d2135c0ef0012 0x24112826b0116 0x216c21840ef81de 0x5fc178806d0626))))) (q (q (q (q (w 0x9ae3db82be844b 0x91a14fc63f0a11 0x15fe49087330326 0xc4415c82fb0d59) (w 0x24dc0dd45b98f76 0x4d417981d5027a 0x10ec21682150fea 0x9aa2e2c7910b7f)) (q (w 0xa7a338c2bd0652 0x177a33bc5df0532 0x8942f8467d92ce 0x2433e8a3308be) (w 0x19dc2db83e70c22 0x4f40db422580b6 0x10fc44246b983aa 0x21c429880448edf))) (q (q (w 0xa540ea813d0206 0x11600381f3026a 0xd5c07081210055 0x29409e834f0576) (w 0x236c0538045045e 0x15cc06384e5074e 0x9ec3bc82310482 0xa641e5861b0926)) (q (w 0x1dbc2e286170bbe 0x19f4519845f0be2 0x19dc2db8225000e 0x184402d860106fa) (w 0x12c425b83e701de 0x9040638572808b 0x12241b28779014a 0x1ddc1d387450e82)))) (q (q (q (w 0x9d4144860106fa 0x2425184b703f2 0x27a4399843b0302 0x14041f389e31366) (w 0x1ccc0c98920814f 0x11425880a6818f 0x117c2ed404580b6 0x83443040a78bc6)) (q (w 0x40e51c862881df 0x165a0f9c7290621 0x9541e586170d2e 0x28cc33e420d808a) (w 0x22c2112c20d0a4e 0x1cac02242958756 0xa7a1abc22507ce 0x1a2c504429f8bd2))) (q (q (w 0x6bc516891686cb 0x1cb421744898366 0x1de4118822f0912 0x117c249827b0be2) (w 0x184430b861b0bbe 0xf9c14f85b706ca 0x1a2c2f4805b044a 0xd5c004809b013e)) (q (w 0x26e25b8045041a 0x3cc106c9650a69 0x22112c0450012 0x27a4112429f8e56) (w 0x8961f38045053e 0x10ec39982670e91 0x27a4106429f87ce 0x89407880ed053e))))))) (q (q (q (q (q (q (w 0x26c022805b0796 0x8344f1867c841b 0x117c2fb42259466 0x169a081c10308b2) (w 0x1e4214fc5a508b2 0x12dc30085bf06fa 0x10ec2bf872b110a 0x26c1f38045044a)) (q (w 0x116258820d00b6 0x215204dc30b05e5 0x11430c420d80ce 0x16841e485f0844b) (w 0x514039871286af 0x6f40ad88cc86cb 0xf0437b43c98376 0xf2e25b83928783))) (q (q (w 0x1226011869b07b1 0xabc1bb89f10aa1 0x184425e861689cb 0xa417544bd8c2a) (w 0xfb61ee83ec8053 0x139628384f909c9 0xe341c2838b04d5 0xc042a245278666)) (q (w 0x14d62dc82c50d5a 0x9ca2cbc17d03b9 0x1bb42c445bf8456 0x18a60e389f68b8b) (w 0xe3438082ff0fd5 0x12fc248871e871b 0x13ca33bc50709f2 0x1a5e217867d84ce)))) (q (q (q (w 0x15ca37bc3cb0b99 0x5b41bd838f0e0e 0xd5c365802309f2 0x185c30c84930dee) (w 0x12cc4cf84bc8e0f 0x186436580230e0e 0x1c1e1778700897b 0x1a64356843d0e01)) (q (w 0x1cb60b6838b0e0e 0x1b2a25ec4bd0c35 0x8e437b47418966 0x13e425fc4bf0e93) (w 0x124c3a086110812 0x185430c86170c36 0xd5c01184bd0666 0x8a25ec6cb0952))) (q (q (w 0x1c3c30a47778a4e 0x1d2425986110eee 0xd5c36583d906f6 0x1e8c30c8023097a) (w 0x1efa387c6cb0046 0xc9c3a484f90c86 0x12cc3088409097a 0xccc30a86190d96)) (q (w 0x12a41ab80230e1e 0xe2c40946438d96 0x8c3d183d9070a 0x10243a48676870b) (w 0x185430c87410c22 0x12f432183850666 0x12a41ab80230d96 0x159c2cf43858d96))))) (q (q (q (q (w 0xe1425786ca897b 0x1a6417c87b8870b 0xe1401183330a6a 0x1a6a29ac3570d96) (w 0x14d42dc8567858a 0xd5c1c280230666 0xe1229ac6cb0966 0xec440f40318062)) (q (w 0x8c018861b0d36 0x184c1ab86cb070a 0x8c29a861507aa 0xc630b8619070a) (w 0x1a6c3f684e10c35 0xe141d384ff09f2 0x8c1ab86cb0666 0x5e40be89e089c3))) (q (q (w 0x9ec2ef82710852 0x124c08081251162 0x13fc30d8797077a 0x1c041998385074e) (w 0x1b2c33f82bb0046 0x21c364410186ae 0x4044cd87330362 0x138415d82c5062a)) (q (w 0x8c19985310e02 0x1b2c3ba861706ae 0x186c24984be8203 0xe1401184f90d36) (w 0x186a25fc6150812 0x13863a484f90eba 0x5f421784eb110d 0x167e4ab86f68a6b)))) (q (q (q (w 0x167c2db806709c9 0xb1418a87490bbe 0x12fc27083b506ae 0x12cc30886150812) (w 0x185c36580310202 0x167e1c280230c32 0x16da321c87d0c29 0xed42cf86430a6a)) (q (w 0xb14188874909c2 0xd5c1c28023097e 0x185420487750c2e 0x12cc30880310202) (w 0x8c1ea86190d96 0x12a436584af070a 0x1cfc2f340318d96 0x8c01881190b22))) (q (q (w 0x227430d410189ca 0x111448543118a0e 0xddc30a43578a0e 0x18641888357070b) (w 0x47c2ab81190b12 0xe3c1e585cd0e4a 0xc4601187010062 0x15aa1abc8af0b11)) (q (w 0xf2c011838f823a 0xecc2e244bf8062 0x173411c80230a0e 0x122430d86190796) (w 0x1bb2188c3110767 0x8c283811d0ad6 0xde2244c0310796 0x12242c344e181ae)))))) (q (q (q (q (q (w 0x240401880230232 0x36c08944e58622 0xe941af871e81b7 0x1a6c35585071432) (w 0x173401184e50c36 0x240427c80310796 0x16da188c3b30622 0xb2c27043b384a2)) (q (w 0xaec01883530012 0xb2e01187690716 0x141c27c82e10b61 0x139600284e18576) (w 0xf2c2e681eb0bbd 0x262a29ac4ff090a 0x14d4139826f0362 0x284051811300f6))) (q (q (w 0x34c27283790692 0xe2c01882cb000a 0xf741de80230ed2 0xb2e30986110c2e) (w 0x16da270c00309c1 0x222c2ef851d0d3e 0xd4c2708379021a 0xaec3fb82cb000e)) (q (w 0x155c2c483cb0b9a 0x4641de84b3095e 0x4742b983d9023e 0xe2c30c84bf0062) (w 0xe143b480230622 0x12fc018811f0aae 0x252c3fc42cb8046 0x1a0c2bf841704de)))) (q (q (q (w 0x1dd41a980a30ff6 0x15ac1de8379095e 0x46408f8111021e 0xf6443487bb062a) (w 0x141c27c838b058a 0xb2c15d82b90796 0xc440118031023a 0x15ac15941118726)) (q (w 0xc4613a88888597 0x165a1c2c4a90ed1 0x10bc237815f0322 0x12a41c9438b88e6) (w 0xf5401141118222 0x122430d44bf8222 0x8c01881190b12 0x155c39283768913))) (q (q (w 0xc4011811d023e 0xc2270c3cb0b9a 0x1c3401844e59432 0xd341bc45358ed2) (w 0x1da416b80090b0f 0x14bc33e42d78a6a 0x9442db81bb037a 0xc4460801b0042)) (q (w 0x155c25f87690222 0x165e3eb85b684a3 0x108c0b3827302d2 0x79c0f6843708d6) (w 0x120424284ed092a 0x9441bc834906b6 0x177c27f85030272 0x1f7c30a87151116))))) (q (q (q (q (w 0x4642c4811f0aae 0x8c088838d0062 0x12fc27285730476 0x185c30983dd0ed2) (w 0x2c00283cb0b9a 0x185438a853505ae 0xc408f85570fbe 0x8c0888489071a)) (q (w 0x12fc27285730c32 0x1da425784b30c22 0x3cc28e83b28017 0x155c44585df0016) (w 0x8ec08c811f0b12 0x186425784e50ae6 0x17343b480310046 0x2e3b484a90796))) (q (q (w 0x44419e84e10c29 0x1da4254800b0046 0x2c19986148017 0xdda09cc1110046) (w 0x155c1e580dd0ad6 0x8c00583350272 0x4742b9400b8222 0x2c011803101bb)) (q (w 0x4e60bd885e8017 0x2e1c984a90015 0xf120b4c69b0fc1 0xdda128c23b017e) (w 0xd5c30d42d7846e 0x4641e585cd0476 0x15cc30c80310046 0x9cc0c08008867b)))) (q (q (q (w 0xd5e00583cb0126 0xe4a19ec3850679 0x1e4c1e0435b895e 0xcf419a83330016) (w 0xf2c011856b0222 0x4cc37243778012 0xd9c18484a1085a 0x43404b80a106f2)) (q (w 0x1804199800b01ee 0xc408c83d51202 0xe16011811107ae 0x35c1c9c0710225) (w 0xd340f1837881af 0xc406b837701a6 0xf5c4808601067a 0xe121a6c0230222))) (q (q (w 0x2c19e834d0e56 0xc9c3ba82bf06b6 0x444011833d065a 0x180425489010c02) (w 0x34c2c3434d9202 0x25243a143778062 0x15ac18587fb02fa 0x13e43ba84a90a76)) (q (w 0xcd419383cb0a0e 0xcf408880230666 0x15521a6c34d0016 0x15c42e5861505ae) (w 0xcd419983cb069a 0x24040888023067a 0x10ec3d5433d89ca 0x1f7c30a8339069b)))))))) (q (q (q (q (q (q (q (w 0x4443ba84a90c32 0x155c3b4800b067a 0x15cc0118031023e 0xccc080438589ca) (w 0x4640888385066a 0xf2c2b580230062 0xcf2080c4e50952 0xde21d9c00b0d2e)) (q (w 0x13e421a83090fb2 0xf2c2b5875f0a0e 0x43427284a9071a 0xcf43ba80310222) (w 0x4360058023070a 0x43421487090011 0x1cac08780f10766 0xe1400587750062))) (q (q (w 0xd5c1848376821b 0x1dd40888271086a 0xc41c280d70016 0x34c0f18376821f) (w 0x35c08781810012 0xe343af8101021a 0xd6c1c281110062 0x8c19e800b097e)) (q (w 0x185416b85ca8017 0x44419a85550666 0x15c41e58023070a 0x240400580311432) (w 0x18c2011c5090017 0x1e02018c9c108aa 0xa6434041018016 0x43e005850c821b)))) (q (q (q (w 0x432088c00b0799 0x43628785cd0472 0x11ca0f1c00b1179 0x116c2f842d792ea) (w 0xbf42a3433d8c26 0x17c422f861086af 0x270401885f686b7 0xdde00589668063)) (q (w 0xf3a1c2c1cd0ab5 0x14542fe438d8016 0xf0628a86188767 0xf2e2f9845b0c3d) (w 0x1fc2083c00b020d 0xae440c43cd8876 0x120614e884a879f 0x153a242c50f0c35))) (q (q (w 0x280a244c55b0276 0x10e44154495825e 0x42600581088943 0x156225fc1d512e5) (w 0x25e425044e18c9a 0x5ec00444398872 0x6fc13a85c08943 0xbe436044e5855e)) (q (w 0x139415943018602 0x1894332862089cb 0x10ec47386ac89f3 0x33606685fc89ff) (w 0x140e2fe845b0c69 0x141e2ff845b0c6d 0xf42085c00b0215 0x2c28b43d18016))))) (q (q (q (q (w 0xdc600583708a13 0xdba1b9c00b06e5 0x2c183436f8016 0x1436005865c860f) (w 0x2632287c00b0d9d 0x2c41e45178016 0x14ee005853e8a6b 0x269a29fc00b120d)) (q (w 0x2c4d245478016 0x1556005877c8a9f 0x16a022c00b0089 0x2c021405b8016) (w 0xd1e00583468087 0x6f2005c00b0449 0x7e41138009002e 0x1e8417d87cc844b))) (q (q (w 0xe7a2acc33308e6 0x132c40d4571906a 0x1e822c3c333073e 0x13ec3b9459f8f62) (w 0x256425e85988b63 0x170605f8370897b 0x185a2e2c2c106e1 0xb0c1b945cb894a)) (q (w 0xa616d802886e7 0x16342d282a10bc5 0x640a642a18aee 0x21d40dc40198372) (w 0x5f4509458d836e 0x19de05d850c8cbb 0x120233ec3a70719 0xce44fe467f84ea)))) (q (q (q (w 0x440a8818e8d03 0x6ac0d480910066 0xac4102810b0212 0x111c43d40118566) (w 0x54602a80108123 0x10ca0c7c0f31089 0x1c48f41ab85fe 0xbfe14e8554840b)) (q (w 0x422aac9e90045 0xbdc04d46978392 0x1a664c483e68137 0x6f217fc45705fd) (w 0x8b406a87d3123a 0x8ac0c7469f896a 0x8ae39d88d90d7e 0x2492355c1450661))) (q (q (w 0xc7c18346c991c2 0x2411488e0863f 0x88c13946cb83f2 0x1b960be885e8d9f) (w 0x1bd2376c8d70269 0x2dc05246f78042 0x51447f40a5869e 0xd3e18c853e816f)) (q (w 0x2362384c3d50629 0x26ac403470f8eea 0x1cfe0ea85b68e3f 0xbca3a0c1b11009) (w 0x21cc175474985f2 0x4a20a6c14d0026 0x4cc12486fb00ea 0x1464310475d810e)))))) (q (q (q (q (q (w 0x255c2e746218a36 0x1da628d861d0c46 0x1c7c1e68741085d 0xb1418a85b90876) (w 0x5b41d683b10d36 0x1b1c4b683330a4e 0x12143ba84b30952 0x1dce28a85ea8e83)) (q (w 0x15a417a8a37030d 0xcb415f47778322 0x12141d683b10eee 0x13440ad89a28efb) (w 0x11b42358729093a 0xbe42cf47818322 0x1e043bb82b9088a 0x167e242877d0c42))) (q (q (w 0x111423784c50a49 0x12141ec87770c42 0x1e2e3c084848f0f 0x182c0ad881109a1) (w 0x79419683270362 0x1e1c3c5862103c2 0x1d0424281910b3e 0xc9c0b441918782)) (q (w 0x5a62428621065a 0x624001806d1239 0xc48e4185830a 0x1a520c4c1870f82) (w 0xf040b483278666 0xcb628d861c82d3 0x111420982f50f41 0x1dfc23984750ad2)))) (q (q (q (w 0x1e2e28c86148f0f 0xf040c881690f0e 0x1e9a0b4c4850e82 0x240c39482bf0f62) (w 0x1d1434d86948323 0xf044818191093a 0x12143c5843b0e82 0x187a0b4c1690f0f)) (q (w 0x37c40147918a36 0x12ac25287690d22 0x640db47698462 0x10540ad84748033) (w 0x111420987ce8f27 0x266c239877f08ea 0x1e5610781348eff 0x23923d1c4850122))) (q (q (w 0xb24255885f0eba 0x10ec0ee87bb094e 0xec434d8903088e 0x1e4c34a816d076a) (w 0xf04193877f02d2 0x188a3aec4850e82 0x108c1ee86238a36 0x5ac19684f709ea)) (q (w 0x7542db86910f22 0x13a440183d9026a 0x12ac253849f09ce 0x111c21d846909a2) (w 0x108e24284a5086e 0x13cc3a580910269 0xbd417c84e9890a 0xf9c20a87cb0e66))))) (q (q (q (q (w 0x240c3d8846f0f42 0x1dfc3ae84a50846 0xf043a08485064e 0x13420b4c78b02d2) (w 0xe7431043278492 0x1e4c3d1442392da 0xb8c21146918d8e 0x15ea211c169090a)) (q (w 0x1a0415f457b8a2a 0x1a5419983970f42 0x1d040b484230782 0x1aa4310475d890a) (w 0x1d0421183971016 0x1d744b681690c42 0x1aa63ae896d094e 0xccc3c386710f99))) (q (q (w 0x1d0424286c712da 0x5a23aec6a90846 0x1854354875d0b0e 0x1b1a2c3c6950a32) (w 0xf023aec587094e 0x1e1e3ae8169072e 0x1e4e4b687c70909 0x1e4c0e8874b0269)) (q (w 0xbec239846f0822 0xe9419983990816 0x5a43a0848512da 0x1d742c386a90846) (w 0x5a62c384a70f0e 0x12141cf86810f15 0x21c167440b87b2 0xaf42228473074a)))) (q (q (q (w 0x1d543b642cf8572 0x161e04386608847 0x1a0615f89a905be 0x1dcc4a985b10af5) (w 0xd7c27882890c02 0x108c22381350d02 0x1b140ed82cf0e02 0xf64242840b12da)) (q (w 0x5a40938125023e 0x1f2c40e82f4859f 0x149c4a082bb057a 0xb3c1ec896d090a) (w 0xb7c2c386dc86bf 0x25b4293835f074a 0x5a409383d9090a 0x15c43c542cf859e))) (q (q (w 0xb3e24283d9059e 0x13dc27a83870841 0x188c1ee8445086e 0xcb421d8791094a) (w 0x271c24284e9094e 0xb3c36381690c42 0x11a4254877e865b 0x13c4348832d09a2)) (q (w 0x13a422381350d26 0xb3c3638621138e 0x1882167c48502d2 0xcb60b48337066a) (w 0x11a42cf876909a1 0x75c2db843b09d6 0x76409a8693094e 0x271c242832d0efe))))))) (q (q (q (q (q (q (w 0xcd6363862102d2 0xf9c17a81830e65 0x1e8425287cb05f2 0x129c19a890311de) (w 0x1dfc0ec81d7026a 0x271c19682cf090a 0x12a436381690c42 0xb8c15f41838d8e)) (q (w 0x60c1ae8485088a 0x2144310832d059e 0xcb436386210306 0x1fbc04383148307) (w 0x8dc4ab433588e6 0x15cc30885cd0bbe 0x49c1e085cb0956 0xeb448685b7058e))) (q (q (w 0xec421d87bb05c2 0xb3c0c1869b066a 0x221c2428169065a 0x26843be80870626) (w 0x10ec27587bb05c2 0x5a434d811f066a 0xb3c0c183b50762 0x5a63c58485065a)) (q (w 0x17ca0c1c2e10f75 0x1a52163c1690a36 0x1cec43542cf87ae 0x9e4377432d891e) (w 0xe1e1d887f486bf 0xf5e34a839f0781 0x12141eb83b11069 0xb3e34a83c1059e)))) (q (q (q (w 0x1e2a1ebc4e708dd 0x14642fc42cf859e 0x1274268440b82d2 0x1c541eb88f48843) (w 0x9ca1ebc49d098a 0x3c404c83dd106e 0xa4c05986130c22 0x1d1421b84470426)) (q (w 0xf541b384ed09e2 0x46427b84f50e2a 0xf041eb84a70b96 0xb3c3c5811d0692) (w 0x191438940b3890a 0x534103800300de 0x1bec0ad81350052 0x10dc22384eb07ba))) (q (q (w 0x2644309861109a2 0x1a6c20987f70806 0xf5c08e80b307b2 0x5a427b84f5023e) (w 0x172c23c8485059e 0xf0425484a70956 0xdca059c6950f16 0x12a42e68601017e)) (q (w 0x129c30880b30956 0x2ce34a811d0ae6 0xa4e47a849d0f59 0xf021b3c15b0269) (w 0xf543fb40b38166 0x104c48643738d36 0x12c2db85570d36 0xeb41e0878b00aa))))) (q (q (q (q (w 0x108e05985a1090a 0xd042d0804b0aad 0x2cc167842307b2 0x4d2211c6950f16) (w 0x104c23a415782ae 0x13ec4f2810a891f 0x2cc2d084ab0846 0x2ce1e084a90782)) (q (w 0x83c1e0c83109a1 0x108e24f83d909e2 0xb1c16782930909 0x2cc20581690766) (w 0xaae0e382aa8527 0xaac2db88371185 0x119c09a84d10462 0xf741498437088e))) (q (q (w 0x13c42fa85f704ea 0x127425385530e8a 0xf6447a84230682 0x172c27d84f709ea) (w 0x102c16381690766 0xa4e24282cf0166 0xa4094806f0e6d 0x1344254814d12de)) (q (w 0x744201843709ce 0x13dc27a81d703aa 0x104c1ea8475076a 0x17dc2fa83dd0d36) (w 0xb3c23c829306e6 0xecc16385cb090a 0xa6059840b02d2 0xf1c09a88f10bb5)))) (q (q (q (w 0x134421b844702b6 0x17dc20983d70806 0xf5423a80290b6e 0xa4c1b9869b0826) (w 0xb1c1d985cb08f2 0x17d4242840b059e 0xecc25581690166 0xecc25380b302d2)) (q (w 0x422014c1690166 0x254401140b38092 0xa4011414d8b6e 0x12f408085de82d3) (w 0x5437c86c30b42 0x6c418a88ab003e 0xd8c09a88ef018e 0x24417a82bf0e66))) (q (q (w 0x13bc3e582f90772 0x133423487a109da 0x12ac2098415098a 0x31e254877f0dce) (w 0xa418781bd0299 0x12f408580470626 0x21cc25289e90b42 0x19b412487bb0262)) (q (w 0x11143bb80df0956 0x12a43bf868308de 0x40624f80c709a2 0xc4c48480db05e9) (w 0x1d403281dc81b7 0x924278810101b6 0x4c424f84d1041e 0x1a0c254877f0956)))))) (q (q (q (q (q (w 0x31c2378445088e 0x1a2403a814c81b7 0x75409a41018052 0x27a401189510b6e) (w 0x12a43bf8447094a 0xa4e25580290a5a 0xc42f86590299 0xa4c080831305ea)) (q (w 0x27a4222877701b6 0x1dfc063868308de 0x12a425584a50052 0x1cf42c540c7894e) (w 0xaba06dc0290bc2 0xe3430741018052 0x53619983190052 0x9d40804293818e))) (q (q (w 0x13c41e0823112ca 0x31c14983a71332 0xaae22c861e8527 0x13c2163c43b11cd) (w 0x11ac0ab42cf9332 0x83c26484ed088e 0x55e03a89990782 0x1d144a884a50aa9)) (q (w 0x55c32c85b71332 0x12ac0a683a7059e 0x129c06382930052 0x10b417b87aa818f) (w 0x55e0e88892829b 0x8a063c0c70be1 0x5f42724293853a 0xece19b8472859f)))) (q (q (q (w 0xe8a1e0c3a711e5 0xb7e16f83b9132a 0x77a1d1c41108e9 0xe321dcc1310266) (w 0x6c16a43c7864a 0xb562488a1a8037 0xd42201c2750ee1 0xc3420243518142)) (q (w 0x13ba186c1bb08ea 0x6a205c2890ef6 0xe8c0dd840505ba 0x134200dc4110282) (w 0x6fc39842dd8722 0x10ec25388b28747 0x108e1f483e70262 0x1de2233c23b1435))) (q (q (w 0x117401144858472 0x1c4421d86f0898b 0x9b2264c8f901be 0xd42266c26f0de2) (w 0x1184331435186b2 0x86611b821886b3 0x9b2272c7ef0d35 0xae40c144e98f86)) (q (w 0x12cc1ba85b88307 0x1e8417c87cc86eb 0x5c411a85208a33 0x1e820b8c13b0566) (w 0x1b9c1f286ad084e 0x1c040b644278eea 0x147425687528a43 0xfa4202452d82f6))))) (q (q (q (q (w 0xa41654553895a 0x11b4305841c8597 0x217a2aac4a7080a 0xf422b8c07510c6) (w 0xf4c175457b8052 0x1b02175c3d50d36 0x259439e43d38876 0x22d41174587820a)) (q (w 0x6f401b82248b3f 0x19bc0114225844e 0x17e611c85ea8b63 0xc160c781810609) (w 0x182e09784470dad 0x21da166c2cd0809 0xe042e0462183aa 0x188e40e80c68b83))) (q (q (w 0x4420c8c43d0321 0x5fc21a464586fa 0x57c341465985e2 0x13d40a846639336) (w 0x42336c4fd0a02 0x55419840118092 0xac20aac17d0372 0x1d620dcc50109ea)) (q (w 0x12ac401468189ea 0xb1e1e682c68d13 0x102c09a46919336 0x26cc21d81d503a2) (w 0x1a4e4f189e902fa 0xf1e27a83a7078d 0x55401b86cb117d 0x1ffc27881e51102)))) (q (q (q (w 0x215c4d983c70d2b 0x18540be887904da 0x278c4f489430d26 0x1a544a143c78106) (w 0x5f443c826d10ae 0x1dec4a388808d2b 0x1aa60be887904da 0x574401822501c1)) (q (w 0x110c0f281311186 0xe6405a86a909de 0x1a541da83b1075a 0x26cc04183c70c1e) (w 0x1a4c0be826d10ae 0x20e4f189e91286 0xf3a05ac3c30b41 0x46c05a42258242))) (q (q (w 0x183c071850101c2 0x49c11282bf06ba 0xc0442b80df0416 0x74c0e7813501de) (w 0x26cc4a180830aae 0x278c4f4817d04da 0x250c0418557011a 0x2362041c9e313d2)) (q (w 0x19c02c887707ce 0x1660aa817d03a6 0x5643c188470c29 0x5f428084f5036e) (w 0x4d402c855704ea 0x26cc0418289051a 0x9d438c89e313d2 0x20e28084f50106)))))))))) (q (q (w 0x2364d989cd13c5 0x1e0c2ab81cd0c29 0x6dc046815900b2 0x5f44d981bf1286) (w 0x186202cc9e313d2 0xacc13a82410d12 0x140427a81310562 0x15cc4f189e902fa)) (q (w 0x173202cc0590106 0x236433b83e7096a 0x2403780730b42 0x20c2b98047006e) (w 0x164046887910ae 0x2d64f189e902fa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282283578217531748765074587727),(5,9150620989088540393569),(6,12416393279),(8,38689684790613918022361105),(10,569517707961641409315949715604),(12,8486322025807343861928),(13,596756922740528242234702028969),(17,70376932360254),(20,129),(24,131957100494959),(28,8633913992795529773222),(33,5030631862444457987395752072978529),(34,74961887142613322904313953),(39,1823983689688825871),(44,133052652396667),(45,74962256289190918019350625),(62,927837191354318991),(63,47832447049742),(65,133052652265595),(69,71031291808897980798419078),(70,133053591912571),(72,1139543210836074669),(73,1089975025887764626),(74,34456525915544701768908806),(77,114912589373578),(82,40213487833089871499438319610413367443),(83,1035941176476033082),(88,65289853400927223210492040),(89,279249017500811281),(90,133052652183675),(91,56524034363536646295699598),(99,1139547611097399374),(102,9298276038911934242894),(107,968387730009702535),(109,8264979100320919961656),(110,15100796952),(111,102816753819818),(119,139102986346675),(124,102265185853575),(127,121508115734677),(128,4161241144),(129,128658297176175),(131,34086941048854),(132,34086941048846),(133,34086941016078),(134,100063947726907),(135,68727060938811),(136,70375254491224),(150,222104838832168),(156,69520134529876093897367686),(161,6789226075724801294471),(165,467997858884264306003884032134),(166,1062978719844016334),(168,38689684867182808336293919),(170,1058448728514699406),(171,1085470876840091821),(180,8188182590),(182,1085491220020134095),(183,32038452888361113923944458),(184,174242850898652988262160353693054580154412),(187,7932924206644854997131),(193,1053970419869671625),(194,70730646913613845308473515),(196,70730646913613844503167147),(199,1058448728715944075),(200,75264524660117768534352077),(208,34760712756848120325087279),(213,1058460825156141226),(214,96218408665137),(218,833262149740863630),(220,8254881840),(226,1761394),(229,70372435501073),(237,1085494517682217105),(240,131953275027600),(241,576514084792033297),(244,1491007),(247,1040445325188653191),(249,1085484072322023622),(254,9003105586046356021395),(258,96768768565387),(262,1085481321395208337),(266,1139543212648267957),(268,279253416822489113),(272,1085495068646342832),(277,8670897558983347134623),(291,9335169527061702738093),(295,14429921343),(296,4464630027627574779929),(301,549472143847866410),(302,549472143847866394),(303,549472143847800858),(304,549471593488007194),(309,76473708761179823500034248),(318,4612231017210392829981),(322,37478951172067865624117276),(329,70376932360239),(330,4612235521360111566877),(335,1053968767246000158),(336,69520097528291110731694167),(338,391843957598109727),(339,4058499894839288782862),(341,1053965465556934752),(347,222656742391880),(355,9335137998013872963760),(357,1116992773347065904),(358,8560329705973458714759),(359,8670811983989665415224),(362,1103448435669532728),(363,1085497266528034875),(366,9187577554573475643545),(367,626472621544337269909907538077),(369,1139543211440201929),(373,9335097460120473878664),(383,8188207151),(386,599234010305928438636254216331),(387,495439944778039310),(390,596757225156504630374375481510),(392,851250702478401561),(399,4169459600052776476686),(403,9187577554574280925337),(405,116562259992721),(406,74962403921718345767469234),(408,1058448728514674830),(410,8892393607403165786257),(414,15705161839),(417,8265136755452319170704),(418,72543260834744847966658703),(419,38690127742182208834093112),(421,8929066404872709161106),(422,9335137998015013961932),(423,114907086069848),(424,121510397894811),(427,132505983885488),(428,3800308532600855978026),(429,15436726383),(431,517946396431851546),(434,70729798237272470224715911),(435,101716906614956),(437,70729798241776068778418319),(438,1139543212648243401),(439,48384350765078),(440,48384350666774),(441,76473487400253688637006030),(442,74962293200712161082081487),(443,70376932360251),(449,9150422813660022513722),(450,1035907086716551217),(451,9335169527061703041229),(452,16643465271),(453,72846488553454369890590864),(454,70375254491216),(455,1117016414861123641),(456,136903761952921),(457,932332544376094855),(460,123709622419609),(463,136904298930380),(464,14832836817),(465,11879260215),(473,1085497266461343889),(476,131953543487662),(478,138553297805468),(479,896269658066968598),(480,14831853656),(482,517946396499173398),(484,6899915548466227757198),(485,1053965471932342368),(486,1139543212648112304),(487,123160135016604),(488,70375254458448),(489,9335137998013403193519),(491,9335174032310597853400),(497,1094504467595583658),(502,4464630041924447559750),(504,3837386685927263756335),(505,8633913992245169840270),(509,8892380109248801398926),(510,128106460790951),(513,12684582968),(517,1139540460647653546),(518,1121528813870096557),(526,1117024664621293736),(528,9335174025162094452920),(529,9335142504913243177129),(530,517972787932512298),(531,8892366596250829185224),(540,8965964399368870273158),(548,9187564032779745624237),(549,9335151511563211866284),(551,8744526873552199966818),(562,15704973435),(563,4464634536726706446361),(571,8892393620597372199057),(576,70376327970863),(578,66524614721591),(580,8486322008206566809616),(583,1121528812326690992),(586,9298244509318174343337),(587,1139547611231781052),(592,842269349062525062),(593,6936818045460759527558),(606,963870386419859479),(607,1085463728806281351),(610,576527829693874223),(612,76473450263543670596026540),(614,8633923006042299809964),(618,138554170097787),(620,1819520777494847517),(622,16912957563),(624,8264789933743407562799),(626,9335137998564702789831),(628,73449918319471875046326406),(636,9150666047622251733039),(639,76473708761182573486997692),(641,1117021364273741935),(643,1135035762783256687),(644,62128917250065),(645,100613434908761),(646,2080555022),(647,68727195156542),(648,121510599188622),(651,70376462598203),(652,70730646945142892467445960),(654,8929066404873044705419),(655,1139544311153205436),(656,8892344074404871397580),(657,224853617901608),(658,1139544862318362829),(659,76473450457220447221768399),(660,3187043),(661,576522878401765401),(662,56523997470041351514079371),(663,130307833077937),(664,1085496717980852429),(665,66524144853009),(666,68725987016733),(667,47832447049754),(668,4462635249165255837419295248351370),(669,576523981403512894),(670,36573806509518714615291935),(671,66526963761232),(673,623996742093032377856596467912),(674,623996742093032377856596476104),(675,70376127029307),(676,819738704729284624),(678,56524071293057988780277894),(679,576523981403512891),(681,1053969871657287846),(682,571996610170284746407102693518),(684,596757829582516449792287637680),(691,9335065932723656450247),(692,114363102224523),(693,136351656902713),(696,62569253788949747051257990),(701,6510280784),(703,626472622208528154501192302766),(707,576493191654793245),(710,8597218666330316988586),(714,138548934582331),(715,792727003308638254),(719,56826413428427738337034390),(724,1080992564033478686),(727,95665162469422),(728,8855491124145817600062),(729,8264857502583775559738),(732,74962293200719307437891782),(735,842273747041992855),(736,544983388365709337),(738,109407313256470),(741,2039922),(750,9150593984536695742522),(756,138554706968699),(764,1116994966062047287),(769,1117015867252736089),(772,6309281903255692124174),(773,9335169526511208628397),(774,9298167937122211668057),(784,1085494515534741673),(785,9335174030111171772494),(788,70372771094545),(789,131956832059503),(793,3800470679781707800623),(796,1058470170803527819),(799,15435948079),(801,16106586159),(802,576527279267217495),(803,8892389116998885998797),(804,113813011112078),(805,131956831797359),(806,70372502659089),(807,4058747620858488348719),(808,9150621011629736509529),(809,6420237140058287759494),(810,1058459725644046478),(811,131951059410991),(812,1058470171138973835),(813,129207784546474),(814,71032730677460326759514268),(815,66524144877606),(816,977397681265098894),(817,1139543212648169641),(818,66528037232687),(819,1080949679992578107),(820,391843957598208031),(821,15704998011),(822,553986188097478687),(823,131957100691567),(824,76473708761179823164465352),(825,936862535503962271),(826,1094477525801844870),(828,4464621033075656671270),(829,1085481323139809415),(830,121504625598544),(831,103912439685167),(832,103912103723056),(833,1139543212648366288),(834,1139543212648317130),(835,576522878737309727),(837,1523775),(838,70372771192880),(839,102814874558598),(840,1139543212648005808),(843,38689795687258838974849038),(844,76473487400253688770855081),(845,139103322218696),(846,355818458577100822),(847,64685169125684126348927118),(848,1080963428250878096),(849,1117021357562339383),(850,8264857495984155508782),(851,1425471),(853,8670811988390866698375),(854,9150670557827942711496),(855,1117015865104793657),(856,932341891634380959),(857,563016481593065532),(858,7490202348875288789131),(859,8486466158039661658246),(860,1085468127255675049),(861,102815008776326),(862,1058448728581857446),(863,842269348257251467),(865,932341340804694166),(868,7637740269920173834383),(870,1040432130981970062),(871,842274847426166938),(872,1035930179346415677),(873,842269348726947979),(874,842269899086880907),(875,9150670557827942449320),(876,576527276918145079),(877,8486340030308973068315),(879,131957100232815),(880,9150548933144977547322),(881,1053965465556877359),(882,71032878246906568029356166),(883,2040035),(884,563016481593032760),(885,1040445877024571527),(886,6899893027718841974926),(887,517946946456313882),(889,8634008580482332352650),(890,1053956125546889354),(891,8634008563437687357575),(892,102265051635847),(893,833263249520951440),(894,138555109056627),(895,1117027414004408500),(896,123709622509772),(897,126456051392551),(898,16242204855),(899,8670983143871089336523),(900,1013431426086387854),(901,936862532081139847),(902,118208171532426),(903,8670938101825622368394),(904,102816753819802),(905,8633913992245169733770),(906,132506252378321),(907,8633918497494601515146),(909,842260551895736336),(910,1761334),(911,76473450479738445022986409),(912,8892393607397863047224),(913,7600896314770914394139),(914,136349642858551),(915,9150639005139001606187),(916,132505379938511),(917,129207784136843),(918,614091105937163543278098448591),(919,129207784038539),(920,8120623152),(921,1139543212648317098),(922,517946396499173414),(924,96216797241383),(925,1859767),(927,132503030800430),(929,1058448728581857422),(930,1139544862318485724),(931,1139514622124327080),(932,121509860958346),(933,139104060407989),(934,130303873360014),(935,103915594293390),(936,96218677321870),(939,93469629595694),(940,103912439267376),(941,62126098341913),(943,123709286916303),(944,932356186829086879),(945,1085491219147604166),(946,1103452285570842680),(947,9298244509318241820880),(949,1094477526070542490),(951,9150670557278186627245),(952,8254881848),(954,1859799),(955,8634013089031708352683),(956,66524614721592),(957,134702725243050),(960,626472924402976965725456310443),(961,1139543212648366256),(962,114363102093451),(964,1139539913509298381),(966,8389091376),(967,846779545692659855),(970,103916265373864),(971,76170628643448889009602715),(972,932332544376094859),(973,114363102478471),(974,4722911482202070376473),(975,1085491219147604103),(976,8486466158589753508040),(978,130307229155533),(980,71032878418060948539039944),(981,1062978719843991756),(983,1139544312227045589),(985,66524614721561),(986,70372435558425),(987,76473708761179823231574216),(989,1053956675907190982),(990,9298244509316563935374),(994,9335169527061300076717),(997,69521130771167260804972683),(1000,824246153117778054),(1001,100615985488010),(1002,1139544860908806301),(1006,4381495706021261461097490666356870),(1009,6936818042707483484191),(1010,1062978719844114637),(1011,97315369484347),(1012,1139540462862213293),(1013,9335169527061367455961),(1015,132506990485703),(1016,132506990485680),(1017,1058449279075852442),(1022,132505379938449),(1023,1139539913106481325),(1024,1139547609687875765),(1025,8929070911221921120426),(1026,797232803033186448),(1027,9335137998015416770772),(1028,1139544862318100653),(1030,1139544861982793937),(1031,8707921672962383143112),(1035,76473708761182573084483798),(1038,1139543212648243404),(1040,9298244509318241714379),(1041,1094477525197996179),(1044,936862535436583047),(1046,75264303254152887746027720),(1047,62125561430030),(1049,8892375600151817486536),(1052,1053955574717079606),(1053,465521978620906287563681423374),(1055,1053955572703813656),(1056,1058448728716075162),(1057,16108011631),(1060,33248374904215516744073247),(1061,576522878871633967),(1062,213308745850927),(1063,102816485294234),(1064,1121528814205870288),(1065,1049465718582927530),(1067,1058449279075868826),(1070,119311374639250),(1071,8486322025257252274310),(1074,896312544523829383),(1075,1085463728604979342),(1076,936862535235526815),(1078,1058470171071824010),(1079,1094478076094660755),(1084,103366643761299),(1086,7583760431),(1087,8744306190573187645482),(1088,1103514961828012178),(1089,1049399193229869094),(1090,9150670557827942441133),(1091,7490224873471770607772),(1092,576494841190866969),(1094,1135011021960085660),(1095,1135011021960126620),(1096,510085402036187522577743298694),(1097,846779546095444141),(1098,9335151502765642449052),(1099,846779545692659851),(1100,4169459590705384341518),(1101,6161707950666083065898),(1103,614091105974093065719624884366),(1104,87421443301514),(1105,1040445877024710791),(1106,576494841190801425),(1107,133055739748507),(1108,128657693171850),(1109,1049465171377447046),(1110,1035947225669755014),(1113,9335169527061367193780),(1115,9298244509318241452204),(1116,842260551761551502),(1117,846779546565034131),(1119,1058459174412042378),(1121,101716571013289),(1122,76473487157030168680571050),(1123,9003105606939358675099),(1124,6862977020473640075402),(1125,138548934877277),(1127,9335169526511208620205),(1128,1139539913509134509),(1129,1139539913509036205),(1130,788217356300238983),(1131,842269349196808334),(1132,8670987641421523443850),(1133,138553498763357),(1134,15235178663),(1135,623994626140594960057253593254),(1136,932341341542989959),(1137,1085466478122492072),(1138,132503232192687),(1139,1139540462124204220),(1140,1085496717980590253),(1141,6862900434533848842270),(1142,132503232192657),(1143,1139547610761617589),(1145,6510313560),(1146,1085491220020134100),(1147,1139544862318485692),(1148,139104060121269),(1149,1053956125748215946),(1150,6899911046515867771027),(1151,842260551560183942),(1154,495422350444281870),(1156,128657693171867),(1157,8892393607397393285176),(1159,4612235524110098858013),(1160,130305752514731),(1161,623996742093032377854448730280),(1162,114912791191690),(1163,74962293209700666021634215),(1164,579425459516324627911827079302),(1165,4746653364357731243776642494054534),(1169,1085481323139948679),(1171,6789226075725204021383),(1173,8671005660219421614219),(1174,824246153319178382),(1175,7490202348875825733774),(1176,1035945026109628550),(1177,711654513434615946),(1178,1058442681200779430),(1180,103366643605651),(1181,1139543211641249949),(1182,86871888846983),(1183,842273747646120104),(1184,8486515703133926711498),(1185,1058449279075877039),(1188,9298240006267967250602),(1189,1139513522210095258),(1190,846779546028318867),(1191,8486430115490425069607),(1192,128658296397871),(1194,4058499894839288782865),(1197,9150620988537844391975),(1198,16913350779),(1199,131953677680751),(1200,98414411309094),(1201,355810761995763743),(1202,1294399),(1204,128656685785135),(1205,1080965627274182828),(1209,792729753027199111),(1211,846779546430816403),(1214,932345739992227975),(1215,70372704059421),(1216,8389091384),(1217,1085496716705767594),(1218,68727597391927),(1219,96768768655375),(1220,9335137998015349260457),(1223,9187577559522083152025),(1225,752164363649351735),(1228,9335174032310597722319),(1229,1139543212648169648),(1230,1139540463197847709),(1232,1085495068646301872),(1237,1085495617529675945),(1238,113263389532303),(1239,544992736026746935),(1240,1116992773615460380),(1241,16913416315),(1243,9298001285247925452954),(1245,932341891634348167),(1246,96768164479022),(1247,16107036779),(1249,126457662529583),(1250,136345952133207),(1252,824254950418817166),(1253,9335137985368885264541),(1254,139100906021032),(1255,544983387359035423),(1256,126449676312647),(1257,9335137998013738590353),(1258,131955220668463),(1259,1116992772810154000),(1260,74960116079538558355341359),(1261,711654513434574991),(1263,1134993971475775518),(1265,16241868923),(1266,117659958239255),(1267,53330072436767),(1268,16242262139),(1271,544988884917157919),(1273,103916399558813),(1274,1117005969499996217),(1276,9298244509318241558704),(1277,9335110971468507898056),(1279,98967926169768),(1280,128105185681579),(1282,1117021362931589240),(1283,1053944577990287390),(1288,9335142502161846821044),(1290,7896044216647773003834),(1291,4612231017210728382493),(1293,544999333096521784),(1294,76171182140359338062487722),(1295,8634040080387332194393),(1296,842273747645841542),(1300,1035951073422860384),(1301,1135033563760001135),(1303,1053968769125048378),(1304,15704383591),(1305,15705358447),(1306,8633724803119682150415),(1309,1080990366889271354),(1310,770182610516664370),(1311,1117024664419237999),(1312,66528037167129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc0a383e711a5 0x74c10c85cc83a7 0x79c05a8331026e 0x140402c808d04da) (w 0x278c4f4817d1366 0x276a02cc0830ae6 0x4d2041c0fd013e 0x27a44f1808d0fe6)) (q (w 0x16443e85b6816b 0x72427a82b283a7 0x1e0c0e986148417 0x27c05a815b02c6) (w 0x81c0ff89e91366 0x155a05ac2230462 0x2445f80610166 0x14042db80e3006e))) (q (q (w 0x2ce240861480c3 0x9d427a873b0e66 0x27a44d9806104e2 0x278c0fc80590b6e) (w 0x20bc30a40618b42 0x98c25588b30876 0x74e0f8804702ce 0x27a402c85b700c2)) (q (w 0x2292030c9e31366 0x15c138855704ea 0x278c27a80090d76 0x15e28080590b6e) (w 0x15c0018071117d 0x278c0fc81d300c2 0x1642db89e91366 0x278c049878e80af)))) (q (q (q (w 0xfd40b2406180ae 0x21404383e711ba 0x155a042c89110da 0x23404280650c52) (w 0x1c04f887904ea 0x278c27a8061000a 0x2d402c85b713d2 0x21627a868680c3)) (q (w 0x23404289d30c29 0x21e403b808104ea 0x26cc4f18005000e 0x168402c85b713d2) (w 0x20c077407780c2 0x1dc04981ff04e2 0x15c4d989e300c2 0x17432b890480c3))) (q (q (w 0x13f4440800911ee 0x11c02c85b71366 0x27a40c0816700ae 0x1764f1806104c6) (w 0x14042db84fd1131 0x1640308167008e 0x22cc4cc814c80ef 0x10ec211866311ee)) (q (w 0x7d409a80770c2a 0x27a40bc89b300ba 0x1764f1806104c6 0x22433186970c29) (w 0x140fa81350ca6 0x16dc4d984fd09ea 0x1840bc850100b2 0x1742d089e913c6))))) (q (q (q (q (w 0x226430a405d808e 0x98c02e888111ee 0x13f402b806102ce 0x16dc4f489b313c6) (w 0x15e023850100b2 0x17627e85011075 0x16dc27e84f50d2d 0x1684023850100b2)) (q (w 0x1de01d809a80c3 0xf9c48281bf1311 0x1dc219842d02ce 0x16dc27e808d0cc6) (w 0x27a421d804700b2 0x1ca403e40819366 0x6fc02e407d8ffa 0x23dc1b0807d1336))) (q (q (w 0x16dc4f1808109e6 0x10ec02b804700b2 0x26cc4f480610c2a 0x9b4304871a80c3) (w 0x11c27e850104de 0x9d404080b280fb 0x13d402b806100fa 0x15e02c85b713c6)) (q (w 0x72430a86990e65 0x99c030c681037e 0x1642db808d13c6 0x1f64d989e90a02) (w 0x212a040c8a10225 0x12e2041c50109ea 0x6fc4c48783082a 0x44c0dc870d0fa6)))) (q (q (q (w 0x63c03e80830c2a 0x15c02c85b713d2 0x26cc4f1808d04ea 0x1f4131806080fb) (w 0x1642db808d13c6 0x1864d989e90a02 0x185203ec181112d 0x26cc39d87330a12)) (q (w 0x46c2ab811d0c1e 0x142c30c408393d2 0x47430780830956 0xc9433e80ee8107) (w 0x7fc44088f70c2a 0x26cc27a826d0106 0x46c2ab811d0c1e 0x15c45c89e900c2))) (q (q (w 0x5c4308408393c6 0x8cc1408619094e 0x13d415982b10a66 0x71c20f84fd0a02) (w 0x3ac2c482550aae 0x1f4040811b0b6e 0x15c4f189e900c2 0x90c09a408580b2)) (q (w 0x226c1174087848a 0x9a404285cd010e 0x71c041816702f2 0x204450811b0aae) (w 0x140402c85b709fa 0x27a4030807d00ae 0xcbc48a408193c6 0x10ec27f842d1216)))))) (q (q (q (q (q (w 0x18641208a410c2a 0x1642db89b30956 0xf9c04085730a02 0x27a4030807d096a) (w 0x1d6c30a408393c6 0x13d423d879c810b 0x8ec30080bf0436 0x140425386190966)) (q (w 0x20c2e680810ae6 0x248c40740898c2e 0x23dc21683610e92 0x21403e843b09e6) (w 0x16dc4d9808907ce 0x1734040857300b2 0x18403e80090106 0x44a040c9e313d2))) (q (q (w 0x20407880839272 0x18603089e300ae 0x2204040c8f70771 0x21613688791006) (w 0x206440808103fd 0x484093835d1129 0x7843ad857301c2 0x26cc47b84f10c2a)) (q (w 0x22602c85b713d2 0x279432a869d0be1 0x38437f84a90722 0x18540f0875b0ae6) (w 0x140402c85b713d2 0x1842d085cd00ae 0x5341d087808127 0x13cc33184231166)))) (q (q (q (w 0x57404480930876 0x24e40fa809913fe 0x16404285cd0102 0x2064f189b313d2) (w 0x23bc30c82390e41 0x155c2f888ed066e 0x13d402e804900aa 0x140402c85b713c6)) (q (w 0x10ec0df80610b42 0x24a02ec9b313d2 0x13cc07f80fd1266 0x9bc0c0806109de) (w 0x1740ef815d0772 0x2140bc85cd0102 0x27a44f189b300b2 0x24e04783128113))) (q (q (w 0x13f404988490be1 0x15c28080590b6e 0x10a40df80610b42 0x20402e81e10112) (w 0x16404281670b9a 0x1764f489e31366 0x25ac37d84c911d9 0x164042817900ba)) (q (w 0x1764f489e31366 0x172040c6650c31 0x140427a81bf0eb2 0x9c4aa855680bb) (w 0x1342013c24b02ca 0x4d424f88010a22 0x7b4027812d0316 0xa9c10f8233046a))))) (q (q (q (q (w 0x12a430089e5054a 0x9242e684fd0a02 0x1d22027c8d1026a 0x1ffc0ce8433006a) (w 0xb7201ac1790886 0x924477849f0882 0x13c01a8134810b 0xfac1f38057011a)) (q (w 0x14ac2b980850392 0x168402e87830c2a 0x1642db813b00c2 0x27a430b85cd09ea) (w 0x108201ac9e31366 0xc5432a832b0722 0x17c415380490aae 0x279410f847f0c66))) (q (q (w 0xd412584a90c02 0x18540e4852b0ae6 0x27a427e84f50f06 0x17403085a100ae) (w 0x140402c85b70276 0xd64d986170b9a 0x140410f847f07dd 0x2792027c13b09fa)) (q (w 0xd4203804f0952 0x1642db80610b42 0x193201ac6170b9a 0xecc3d5404f89ea) (w 0x190c21d899b0676 0x186411c804f0aae 0x26cc1f583e7006a 0x173402c85b713d2)))) (q (q (q (w 0x129c30c403580ba 0x16dc43e804f8472 0x173401a861100b2 0x49c00885568113) (w 0x1842d084fd09ea 0x23447340118392 0x10ec4cd83cd1312 0xd430880890c2a)) (q (w 0xd602e89e91366 0xf9c0a683090859 0xf34473808d1312 0x27a44d9843b1336) (w 0x16da044c03500ba 0x22430a80590cfe 0xd8c00a409389ea 0x127412584f10952))) (q (q (w 0x185404089fb0736 0x5442f8401587ce 0x27a44d984fd002a 0x14ac2b981c9006a) (w 0x168428080590b6e 0x13d4044861500c2 0x231200ac0930b9a 0x19e2040c13502f2)) (q (w 0x4ec01a82c109fa 0x22430a80590b6e 0x9c04040938b9a 0xb841648085029e) (w 0x27a44d989e309fa 0x14ac2b9803500ba 0x17c4049861909ea 0x1734308813b12c6))))))) (q (q (q (q (q (q (w 0x16dc04486150392 0x9e03085a100b2 0x5420c80850101 0x15cc4f489b313c6) (w 0x185402c85b70a56 0x18642e684f50112 0x5601386110126 0x16dc044820b0c29)) (q (w 0x1734027850100b2 0x9e2558015802a 0x5201ac73b0029 0x49c1c5404f896a) (w 0x10ec1c3834d0666 0x234131814280bb 0x1d22040c9e3002a 0x20427f84f30cf6))) (q (q (w 0x13d43078045019e 0x1f14043861900ae 0x10ec2168015004e 0x26cc01a87330302) (w 0x17402789e913c6 0x27a44d989e3006a 0x4430a4035804e 0x140402c85b7006a)) (q (w 0x13e1be83d08023 0xde418c805d8c02 0xaec1648661062a 0x12dc18d805c8103) (w 0xaec1a980810be2 0x1400a805709ea 0x2060e4866c80bb 0x162416f80af01c1)))) (q (q (q (w 0xadc24084d904ea 0xc8c1908025062a 0x14241e885570632 0xd5425b860106fa) (w 0x17404085f113f6 0x183c25a8043019e 0x168402b84f50022 0x1f14043861900c2)) (q (w 0x278c4f489b3004e 0x16dc01a8615002a 0x1404085401180b2 0x543828010804b) (w 0x12ac52086188023 0x15cc00a80590b6e 0x942d040278022 0x12d444f402580c2))) (q (q (w 0xcdc476868311de 0x1542ab85f10766 0x1642db89e30092 0x5403085a100ae) (w 0x27a401386150876 0x12dc00a40279366 0x180405e8024802b 0x442b98027002a)) (q (w 0x6da008c0610b42 0x560f886b911c6 0x8a012c0110045 0xa401240278c96) (w 0x10e17b81aa806b 0xa4a02ac8db0221 0x1ac36940578052 0x176141854a80b3))))) (q (q (q (q (w 0x109a030c17d085d 0xbbc19481f307fe 0x20615c82bd0a62 0x2163af88290f51) (w 0x1b32043c0b70661 0x3643e9892b02fe 0x12dc48d408980ea 0x56c493408d80ea)) (q (w 0x1c4c0b9826903ca 0x1b0c0a288e10376 0x232049c0750fa6 0xe92046c093096a) (w 0x242415e816d0956 0x23ec004879f05ea 0x12dc04380f1011a 0x177c03a811d0d86))) (q (q (w 0x12dc16c408d8532 0xf43b086490d9a 0x1b0c0468003007e 0x1ad435b403d80ea) (w 0x36403a869e807f 0x5ec2df403d807a 0xf40f4408d81e6 0x9ca01ec6a70b42)) (q (w 0x3cc0bd8059044e 0x1a9c2d081e90fa6 0x24e03a892e80b3 0x285404983bf0ec1) (w 0x32c02c85e10c02 0x7a414c80b901b2 0x16601e86a70b42 0x249a049c46b03c9)))) (q (q (q (w 0x514470800d04d2 0x3c407580090256 0x164361868b0d7e 0xf435385a103d2) (w 0x15a404781ba807b 0x1f4c01f86cd028e 0xfe03a80d501b2 0x166102808f0f09)) (q (w 0xa640a288ff0bbd 0x16cc255805a8133 0x15202dc4fb0532 0x84410780870896) (w 0x12ac301825301ee 0x1d436184fb124e 0x3dc134860f000a 0x26402d8005037a))) (q (q (w 0x16c16880750d86 0x75c43484b50d86 0x47c4e481cf011e 0x1d402c81170236) (w 0x6ea02ac03f0d86 0xf401f80550132 0x7a435385a100ea 0x17fc43f88f8807b)) (q (w 0xf742fe83810dd2 0xf242fa84ab0ade 0x249c25a8231001a 0x12c40b382690bf6) (w 0x3c40048145037a 0x12dc2f785050a02 0xa642ed80870bee 0xf42d086a703d2)))))) (q (q (q (q (q (w 0xf6201fc5a10226 0xaec3f58471068a 0x1404052887f057a 0x12c42fd83dd0a0a) (w 0x6c40b388410bee 0x4644db82eb001a 0x12ac2fe80450d4a 0x12dc16d819f09f6)) (q (w 0x4d40b1816100de 0x1b3c45d81930e22 0x1a9c47e84b50bea 0xf42ed80f103f2) (w 0x242d081e90532 0x1a9c2d0803f00de 0x176c35385a10d7e 0x22006c299007a))) (q (q (w 0x3406a80d1011a 0x1a9c0f4803d0bb6 0x2592006c2990b42 0x1562006c00d020a) (w 0xbb4212403d882e 0x15609988c4807f 0x1b6202cc9ab0441 0x11d202dc50109ea)) (q (w 0xdf450d4087882a 0x26615e8646811b 0x60a04dc2a306b1 0x115418f40a585ca) (w 0x1162898044815f 0x1cb2059c7cb0f41 0x12a41ba40b58666 0x32e19b8334817b)))) (q (q (q (w 0x6a06cc29d13b1 0x1c182401b83aa 0x3fe28d834681ef 0x8a000c45f0001) (w 0xa415840238a2a 0x11625d80448223 0x1132090c5370c01 0x1cc4b9412d8336)) (q (w 0x53e06488d48287 0x15ca0a8c4a513d1 0x9bc13a85cd1112 0x56e232850109ea) (w 0x17c416184ad0c21 0xe041b882c10de6 0x27a407984a50c32 0x58623285cd017e))) (q (q (w 0x15ca0b2c31104d9 0xcb20adc15b02c2 0x8ec1b783490eca 0x65424b86190702) (w 0x27a427a8267030e 0x173405f815b06d2 0x2574079857308ca 0x173428084f502ca)) (q (w 0x9ba0adc57308ca 0x15cc2e6815b0622 0x56e232850109ea 0x13d413782750db1) (w 0x186423285cd0a02 0x13c20b0c9e9094a 0x25744f4832d06a2 0x183c1be823905aa))))) (q (q (q (q (w 0xda40b08267023a 0x186423285cd02b6 0x4d20b0c9e9094a 0xa34144806f0ea2) (w 0x2574139826d0d76 0x129406c416582c2 0x16dc23289e909ea 0x58408d826d04ea)) (q (w 0x56e335815b02ca 0x16620a8c1510c31 0x3c04a41618472 0xa94334827f005a) (w 0x3e157807f0a6e 0x3a0b2c28f0fc5 0x11e427a85010472 0x1734335825513d2))) (q (q (w 0x56c2d0815108ca 0x3c0b28588801f 0x56c2d0866b12ba 0x261a007c4650b9a) (w 0xbec2794151837e 0x3c257860082b7 0x2744300400f93d2 0xdfc2b94165860e)) (q (w 0x1cbc0aa417187a2 0x3be07781348307 0x11ba0c1c18311b1 0x10f40a684731402) (w 0x9042f5419d8cb6 0xa3c21c41ab8ada 0x5d60ba80188373 0x16aa04ac2030129)))) (q (q (q (w 0x17e42e341c982c2 0x175411c863a839f 0x6760ce834c83a7 0x17b20efc9650201) (w 0x7862ca85830506 0x7b62fe845f0c59 0x6f20f9c4af0021 0x7ec38142038d92)) (q (w 0x7ee3358011001e 0x22102c3330ad1 0x81e19880f10042 0x1d0c358891108e1) (w 0x6bc2aa420b80ea 0x100421741af8856 0x82c23581af037a 0x1d443483fb0ec2))) (q (q (w 0xd741d08832835f 0x21e0ea80868417 0x1864108c4a50021 0x5be0c6816e8433) (w 0xce12e825b0066 0x18020c6c1490379 0x114c1c242218966 0x89622986148447)) (q (w 0x1a6c17086831465 0x1392113c8430666 0x210c11381030876 0x141427b82b0844f) (w 0x4d424d84ef04ea 0x12944cd876f037e 0xd341f387150e3e 0x270c08185b70876)))))))) (q (q (q (q (q (q (q (w 0x1cca11ac3b1075a 0x65c1238809090e 0x266c43481dd100a 0x23aa11dc3330cc6) (w 0x38413a80b90a1a 0x23e420580a909de 0x4a41f38009090e 0x6c40e88733026a)) (q (w 0x184423085b700e6 0xba40df80cb0476 0x11c34d881d0c46 0x266c331843b05e2) (w 0x1eec3b183150d06 0xed411a83030666 0x210c11384f70762 0x32e00186f48153))) (q (q (w 0x15ca113c2c307d9 0xa4c2db4235846e 0x6644f480291126 0x8ee14684f30ffe) (w 0x111c11d84b50cdd 0x8ee14687ff09e6 0x2a4181800d0069 0x1f1211dc23b096a)) (q (w 0x4cc50842458956 0x89c2e14249851a 0x16bc2dd85bd0b6a 0x12dc10b8035053a) (w 0x8a40db85f10c2a 0x65413680310956 0x91411d82490332 0x91a01ac4b5051a)))) (q (q (q (w 0x12c414680350956 0x26604c8700806b 0x6561cb839d1059 0x6664f481f7001d) (w 0x147a0c8c2bd0321 0x840654227876e 0x32e03a81bd10be 0x16da04dc16b0135)) (q (w 0x1e143cc416b8362 0x266c33181dc8453 0x91633a88408477 0x92621d87e50699) (w 0x6ea125c37d069d 0xdf429f425d922e 0x9fe03986aa84c7 0x96014863f0049))) (q (q (w 0xa4006827f0b61 0x12d418184b10022 0x44014800d004e 0xa0618184b1096a) (w 0x1814316804f0c39 0x12c40068024809f 0x9625a83030b6e 0x13a149c5430f35)) (q (w 0xccc0b480291462 0x12d433d82930632 0x94140807304fe 0xc0c00684b10022) (w 0x14bc3a388e6809f 0xa4c33887768527 0x5cc33d84b5009e 0x5140dd81d511c2))))) (q (q (q (q (w 0xa04012827f00e6 0x90c11740258956 0x1c2a027c9ff127e 0x12c41004243802e) (w 0x9fe39485b88403 0x42100c201045d 0xc1b242818962 0xc03681388527)) (q (w 0x5cc0e881b680db 0x4c43504139828a 0xa8e20489ae8533 0x44a153ca1d085d) (w 0xddc2f542af81aa 0xa43f386b10a06 0x1c9c0b38a050b56 0x250a12bc5eb04ae))) (q (q (w 0xac60be82a71292 0x8ea15bc4290ec5 0xaf621d899b0fd2 0x8ee11d8091048d) (w 0x10440a081d50619 0x7400b833083ab 0xb2620088e8803b 0xb560b9803500a9)) (q (w 0x10618b80410de9 0x51e0a281470089 0xb6e0dd83fd0629 0x11d216ec0290f69) (w 0x9d434842db85b6 0xb961e0821485bf 0xce419989ad0861 0xba6238847307ee)))) (q (q (q (w 0xb8447a831506e5 0x1ccc341836d0362 0x1632175c2bb1336 0x12ac35642ed88d2) (w 0xbae1f3843b05d6 0x185a17bc2b90f6d 0x39c0044301895a 0x12c2fe40e781d2)) (q (w 0xe0430c404b8ac2 0x3a616083710ae6 0x27e04f848b1101 0x9fa182c3330625) (w 0x9fe20d82bb05c2 0x164a183c4870c2d 0x1d8a072c25701ca 0x1bc157425785f6))) (q (q (w 0x213c0aa86ec855f 0x208c30b42fb82fa 0x5960b2859c8613 0x9d413d86911455) (w 0x8cc019430d8c56 0x24d2019c15303d6 0xa41bb415383a2 0x1224026894e8623)) (q (w 0xc7e1f18616809b 0x286a190c0290a2d 0x12c430b40cd819a 0x7de0fb86168647) (w 0xfa2195c6750c2d 0x123430b433588f2 0xace01482b28673 0xab215ac0290569)))))) (q (q (q (q (q (w 0x11e40ff42ad8052 0xcee24c861683ff 0x130a1a2c0290981 0xa427143478052) (w 0xd36014838c8693 0x185a1a7c4790971 0xa434643518916 0xd5623c83e686a7)) (q (w 0x1e721acc7af0c2d 0x11e428e435d8052 0xd9623c88a686c7 0x14ea1b4c8c70c2d) (w 0x21bc30b436d8052 0xdd623c87c486e3 0x151a0fec1fd0c2d 0x11e412343778052))) (q (q (w 0xdfe24b8616848f 0x153a1c2c4791165 0xa4326438b8052 0x72e01481ca871b) (w 0x15fa1cbc4790bd1 0xa4005439b88f2 0x78e01481e28017 0x185a1c3c479070d)) (q (w 0x11e4401439d8ed6 0xcb619686168743 0x161a1b9c47906e5 0xa44bf43a58052) (w 0x36601480d88763 0xb3a1dbc4e90c2d 0x11e407b42cf8052 0xee6014864481ef)))) (q (q (q (w 0x420b8c02902e1 0x11e41a5401188f2 0xefe23c89e88697 0x185a02ac47900a9) (w 0x89c30b41b98372 0xf0e01484e0844f 0x8ea013c029004d 0x91430b423b88f2)) (q (w 0xa601484c4848b 0xbaa16ac47905a9 0x11e406642eb88f2 0x173411c8218819b) (w 0xc16886f2878f 0xf460818168879b 0x12cc0378331079a 0x4425b85cd0536))) (q (q (w 0xa6c0b443e3838a 0x12dc1f4c5cd07cf 0x24a1f6c1c50022 0x184434874d011e) (w 0xfb21f7c74311b2 0x4fc1f783cd0206 0x12cc3ba83e30042 0x9c21e6c06f0006)) (q (w 0x5a21b8c3710942 0xf3435d43e38c56 0xf361e6800887db 0x34c1f686c30e1d) (w 0x12a431a43ef879a 0x9d41f781010472 0xfbe1e6829b10f2 0x1b0c1f384b30205))))) (q (q (q (q (w 0x5f41f683cd01a6 0x12cc1e843ef87de 0xfb41e680d30d86 0x1c7414d83ef083e) (w 0x1a429640d383e6 0xfb406981770d7e 0x1a40bf885e81a7 0x440b441778006)) (q (w 0xf364e2860e82ff 0x184a1f6c45d0b6d 0x11442ea43ef937e 0xd940e243f78ba6) (w 0x10dc1a443fd86f2 0x9f61d5827c87ff 0x123a126c20f0499 0xc0430543ab83ae))) (q (q (w 0xcfe19f84768813 0x11c418184cf018d 0xa4412344118206 0x4cc1468384882b) (w 0x10660cb8408882f 0x108614884471339 0x441aa824907a1 0xc0c148844706fe)) (q (w 0x24ec14d84a7018e 0xdec479860e87a3 0x108449d83a707a2 0x2321e8c41506f7) (w 0x7cc30786010472 0x124427983b502d2 0xa6c223829109de 0xdec46785b712a2)))) (q (q (q (w 0x101c1f88600811b 0xecc19f85fd038a 0x26c142433f83b2 0xe340e381cb0466) (w 0x272c19f80d90ac2 0x16dc04686350c5a 0x62c10b84df119e 0xf44113837b01f6)) (q (w 0xc02046c291088e 0x11ba046c08d07a2 0x78c2fe87291106 0x18942b0895b08c2) (w 0xc7c1ed87310c5a 0x7444ff85b70e66 0x23434881bf03b2 0xdec0978133042e))) (q (q (w 0x13cc1da83a7044e 0x236223829107a2 0xd1a04dc2630c31 0x5cc00c40fb880e) (w 0x441f3418b825e 0x25440ab85b68397 0x55e2f188d1051a 0x744474818b145d)) (q (w 0x72c0ab84610b6e 0x31a0abc355042e 0x23a42088473101a 0x11842db81d1110a) (w 0xd54308844708be 0x72c19081568397 0x72e253824682af 0xe9c1a686af01b5))))))) (q (q (q (q (q (q (w 0x124415f84ed075a 0xf6c19a84830086 0xa6c24240438632 0x10c39980e501b7) (w 0x244377825b0fe2 0x9d420681970326 0x85c12a81eb0396 0x440ab808d088e)) (q (w 0x73c08040438536 0x105c12382750086 0x111c14d8157094e 0x172c2048043842e) (w 0xc0435640918086 0x10c1e7837f05fa 0x13cc27783610776 0x2342238091032e))) (q (q (w 0xa6c0548168811b 0xf1c4854091811a 0x85c18080910432 0x1c5422380430536) (w 0x10c046844706b2 0x23420c84f2811b 0x10e02185cb088e 0x21b2046c27506a5)) (q (w 0xc40bf409186aa 0x55e249835c81cb 0x140a0c9c0f306c5 0x6320e5c3cb06fa) (w 0x8dc1c6418d80de 0x21e40d9808283b3 0x243a381e381e2 0x213c09a42478326)))) (q (q (q (w 0x5040a4824684b7 0x8e41564247896a 0x6fc43c82750536 0x634004861902fa) (w 0x129c0c986bd02fa 0xa1612384b50b9a 0xa2413781f50011 0x39600d80e48523)) (q (w 0xa4403a8335026a 0x64c14d806f0d76 0xe8c0dd4291896a 0x91c2e682850522) (w 0x140c0b442ad896a 0xa141df829b055a 0xab625a84a70b9a 0x1014236815f0839))) (q (q (w 0x1bca0afc8a305a6 0x3c408980b901d2 0x57c25080e99172 0xa440de81bb055a) (w 0x17341238285066a 0x12d43008193094e 0x1d407442478b6e 0x5240af40e98326)) (q (w 0xcd4074800903de 0x3a625a8193094e 0x15c420081af0561 0x1d40be8331031a) (w 0x3a630080e9096a 0x4d419a829b01c9 0x1aec137800903ea 0x6dc0be84b50b9a))))) (q (q (q (q (w 0x1a4037824701d2 0x1bc35d827081cb 0x1862072c0e50362 0x129c0afc5cd01b6) (w 0x3960728275096a 0x50403786bb04b5 0x12142ec41938366 0x3960c980e4835f)) (q (w 0x4042b588b90011 0x6ec36a814903d2 0x6fc088419384ea 0x4460f482750326) (w 0x64e19e83bf07d1 0x1f40f1818d0011 0x64a0f1c17d0662 0x3a608881e301d2))) (q (q (w 0x446018801b0269 0x3a612380e501d1 0x64e2db84b5094e 0x3fa0f1c2930089) (w 0x220f4c23906fa 0x18720f7c95105e2 0xfb451a42478556 0x1834320425b8b6e)) (q (w 0xa4617a8316850b 0x6a2155c6af0785 0x1364e181a7009a 0x12120d3c3b90b45) (w 0x6fc16f41a984f6 0xab611c82b3090a 0x54615981510215 0x25da16fc4e707b1)))) (q (q (q (w 0x4bc0ba42fd850e 0xa940168094825f 0x5d629b807f043e 0xc7e4e1873f0c55) (w 0x175431d81a90bcd 0x67c01341a98c7a 0xcf60d182b2804f 0x175419fc0c30441)) (q (w 0x74c02b833d0216 0x124c1a44057804e 0x74e12482148217 0x1a2a124c1810e65) (w 0x1a9c4b2806f0a9a 0x6f4134822e867b 0xcf408986a70d16 0x259419e80b712ca))) (q (q (w 0x1f4a05bc6a70d16 0x1a2c35385bf02f6 0x35435d80b712ca 0x2de3458965016e) (w 0xcf64b286bb0d15 0x5144b2806f0359 0x6f422788f8835b 0xad4141861b0792)) (q (w 0x8c42828501035a 0x1a2c0a2806f016e 0x162430983dd12ca 0xc0c1aa88d9067a) (w 0x259434580eb01e6 0x16dc191800d07d6 0x12d430841ad853a 0xabc4b241ad835a)))))) (q (q (q (q (q (w 0x93c30042af835a 0x2bc00642b5816e 0x185443f8470815f 0x184c2ab83dd015e) (w 0xad416185050a02 0x58c0318047001a 0x1a2c4b28711026a 0x39430880b7035a)) (q (w 0x2dc127829d0362 0x5f40b9816712ca 0x44a006c3230d16 0x340d689650fa2) (w 0x1a9c34582af02f6 0x6b405b868b0d9e 0x5a4006c29b0b9a 0x2be0e8844880c7))) (q (q (w 0x67205bc10300c5 0x38c17d40e583a6 0x58e03f8537008e 0xe820b4c00d0435) (w 0x18a0bcc28b02f2 0x341b6419d88c2 0x86e3378062835b 0xec2127c00d07c5)) (q (w 0x34083428b846e 0xa6e00682b2820f 0x872084c00d0211 0x34080421d801a) (w 0x87e006821e8203 0x1de214ec00d0a1d 0x3448542af801a 0x3fe00680fe8567)))) (q (q (q (w 0xb2a011c00d0045 0x3416742b5801a 0xb3e00687b28597 0x132014c00d0051) (w 0x340f4404d801a 0x5fe006817e83d3 0xab20d7c00d035d 0x340a842ad801a)) (q (w 0x5d6006817482a3 0x9a0d4c00d0351 0x3402b4027801a 0x15e2548194801b) (w 0xbea0bcc13302f1 0xb240a94195840e 0x4460888102840f 0xfda074c0d301d1))) (q (q (w 0x18a164c5a90186 0x261431a433d877e 0xd261088062868f 0x5a207dc0fb08e9) (w 0x5a611c834508fa 0xa6a1a2ca2b00c5 0x270c0314353837e 0xdee053806286db)) (q (w 0x219a1bfc96900c5 0x1cec46c405f80be 0x93a1d1c0730006 0xece0088073096a) (w 0x29c0f6830d055d 0x4c4100823102fe 0xc3408543bb8956 0x4451580a703da))))) (q (q (q (q (w 0xeec36b843702fe 0x22fc0d883b301ca 0x1400183550956 0xe8c25a8073028a) (w 0x1c8a00bc323002e 0x802085c6db08be 0x18a0d8c1bb06ce 0x49c09282a1044a)) (q (w 0x23240d88299023e 0x12d40dd80050006 0x5c19884b70c02 0x7b60a283230022) (w 0x896199846b0299 0x5fc053878d1455 0xc8c0dd84b5037e 0xa660a280170662))) (q (q (w 0xc1433d84290d59 0xd5411282990543 0xc8c25a84ab0376 0x5c0a281bd03da) (w 0x6f411282a103a6 0xc46481b10376 0xc8c25584b506aa 0x5c198800503da)) (q (w 0x6ac0a841b1828a 0x6ae0a2859b0956 0x51400b83530375 0x15f4120864083a7) (w 0x6ac0e984ab0f1a 0x6c405c80d5019e 0x5c19881bb037e 0x85409a41ab828a)))) (q (q (q (w 0x13ca0e9c62b063e 0xccc2148a3b011a 0x2a40e98315062e 0x23240d584b502fe) (w 0x6ec0df81bd0006 0x5c19881b1003e 0x161200bc323028a 0x6ae1f6845b0d62)) (q (w 0x5fa0d8c28100c5 0x115430a41bb88c2 0x1ce413041bd8be2 0x9ec15741d38cbe) (w 0xe0c233856c83db 0x275403142258bd6 0xc6018806284c3 0x8342db42998022))) (q (q (w 0x75e0eb85b6841b 0x3ea150c96902fd 0x15ec18c829b037e 0x3ee1df80ff0c62) (w 0x16da186c1d10b6d 0x4e42db417382e6 0xc7e46b85b68273 0x16da0aac1550b6d)) (q (w 0x864031416382c6 0xd9e33580628433 0x16da165c2cb0b6d 0x5a41b742fb85f6) (w 0xdbe04385b682d3 0xce1e282a90065 0x30c0b4c1690c31 0x7a430a42a98c02))))))))) (q (q (q (q (q (q (q (q (w 0xce019878c8707 0x18a17ec0ed05f9 0x116431a43a39476 0x11642e943b38c5a) (w 0x18b40d686348777 0x62e0e8818a8787 0x7462ea84530ba1 0x162430c82390749)) (q (w 0x8c41a943a58b9a 0xcee19d87288793 0x12a0d4c1e90351 0x189a025c04710ce) (w 0x48c2b941e99302 0x1864167857287a3 0x9ec1ff82d6859f 0xf6e19982d78926))) (q (q (w 0xf341c083d10749 0x177c25982a90c02 0x1772154c5cd0c32 0xdf411043818966) (w 0x73c07f85e08443 0x73414d40ff8702 0xc0425a82a8839b 0xe061cb80628553)) (q (w 0x36a0d7c6b3035d 0x3fc2f343a583c2 0x18d4228863a81ff 0x306060850c87a3) (w 0x2da12ec25d0b6d 0xd5407283dd8022 0xd5407243e38552 0x12fc172813487cf)))) (q (q (q (w 0x183c1e6804500e6 0x23a425b86010c32 0xb962e683550736 0xb941cdc2ad0c31) (w 0x18a172c3e30552 0x28cc19e43e3945e 0x18d2172c2e50552 0x17421bbc3b306ee)) (q (w 0x210c0bf43bb8776 0xb9617282a907d3 0xe021f6c66f0679 0xaa41ad838185ca) (w 0xffe172861a87e3 0x17c05682090a71 0x2040a98201045e 0x118406785b7028e))) (q (q (w 0xb3c1188589074e 0x7b413e86b30c22 0x114001800501f2 0x4141ff810d04f6) (w 0xfc41c086190552 0x18a040c60f0bbe 0xe5c15480ad9086 0xf8a040c08105ca)) (q (w 0xe2c31a40cf872e 0x2041bb80ce81f3 0x16da0a3c2a905ca 0x18c081895103c6) (w 0x18c4c283ba83c7 0xe5c1ff814703c6 0xaa41728081019e 0x17841c5861c819f))))) (q (q (q (q (w 0xaa404080cf0c3e 0x33e51f80628103 0x2a41ec816d0299 0x10ec1c3881d00c6) (w 0x51e04082a906aa 0x186a0a6c39901c1 0x28cc0314147828e 0x2b40a382a903c7)) (q (w 0xa74056c0110552 0x117c1ed856e828f 0x7b426982410aee 0x82626982d68403) (w 0x42412f802f02dd 0xccc08289c30216 0x107c269878d0412 0x2b40a385df04f6))) (q (q (w 0x8fc11e82a90102 0x80409181ed0c32 0xaa40a386190bbe 0x17aa017c0ad0102) (w 0xbc154862d01f2 0x41626983e281f3 0x51c08183330411 0xaa401780f9020a)) (q (w 0x43a017c0ad0102 0x3e62f5863b147e 0x88a082c4d30745 0x114c2bb878d024e) (w 0x7b407c82410c2a 0xbc07c8105028e 0xbe1548081015a 0xf1c3b84081838a)))) (q (q (q (w 0xbc2ef82590646 0x7342a840ad80c6 0x19ec18c86ac81f3 0x1ab2082c04504c6) (w 0x42e21d868305c2 0x43e08381c513c9 0x2b6056802f0646 0x16da0a3c2930b6d)) (q (w 0x150c182416f92fa 0x23d2100c3330f7a 0xaca111c0a906b2 0x8e42e642318496) (w 0x8c415685ce847b 0xbc191843b047a 0x2b451980810c02 0xb9c13540818552))) (q (q (w 0xd641118715100e 0xbd44a042238876 0xb8c17b85270166 0x88c081833302da) (w 0xbc15480810152 0x2b430c8843015a 0x432040c61b0552 0x20401786190646)) (q (w 0x135c320402f8bbe 0x14c06040818bd6 0x21c057813480a7 0x2b637e8482810f) (w 0x2be18b886510bd 0x19e19b806705b5 0x14410f80950439 0x41c286802d0276)))))) (q (q (q (q (q (w 0x146008824e805b 0x2560f580110159 0x1942056c1ad0b49 0x19cc2db40b38966) (w 0x43616185c08183 0x6b62be82510c81 0x16da059c0b30c05 0x5f42db413d827a)) (q (w 0x5160a285b682fb 0x16da039c0730b6d 0x4fc2db41498292 0x1be03785b6827f) (w 0x16da03dc19f00f5 0x67c0c341b7836e 0x7760cf81dc830f 0x192a0bdc17b0b6d))) (q (q (w 0x1a42db421f833e 0x6ce0d985b680d3 0x16da03ac0750b6d 0x67c36f41418282) (w 0x8f61f985b68463 0x16da11fc19f0df5 0x1d842db42418e9a 0x93e3a785b68497)) (q (w 0x16da128c7510b6d 0xfec2db425990a6 0x98e42f85b684bf 0x16da135c6f30b6d) (w 0x237c2db427d86c6 0xb3e47285b68527 0x16da16bc8c30b6d 0x7f42db42db91b2)))) (q (q (q (w 0xb8619885b683fb 0x16da0dac1b50b6d 0x249c2db42e38d86 0xb9e43485b685cb) (w 0x16da18bc94d0b6d 0x67c0a543318d72 0x22e04585b68297 0x16da1b1c19f0e2d)) (q (w 0x8ac2db43778b1a 0x6260cf81888457 0x16da1c0c65d0b6d 0x21042db43bb90ae) (w 0xf8e35885b687b7 0x16da1f8c19f0999 0x6c2db406180c2 0xfce32c85b68037))) (q (q (w 0x16da1fdc9430b6d 0xf4c2db40198032 0xffe31085b687a7 0x16da203c7430b6d) (w 0x53c2db4015802a 0x22604485b6829f 0x16da0a1c1430b6d 0x80c2db41838306)) (q (w 0x6560ca85b68407 0x16da15ec19f0579 0x81c2db41d583aa 0x8ee0cf823a840f) (w 0x16da065c0cb0b6d 0x1b42db4245848a 0xac615885b680db 0x16da204c9bb0b6d))))) (q (q (q (q (w 0xb542db401d803a 0xbae17585b685ab 0x16da176c2ed0b6d 0x54c2db41b98372) (w 0x103625085b682a7 0x16da088c1110b6d 0xeac2db418b8316 0xdc61b885b68757)) (q (w 0x16da0bbc1770b6d 0x67c12d418d831a 0x34e06985b684b7 0x16da074c0e90b6d) (w 0x5442db40398072 0x104637285b682a3 0x257a097c12f0b6d 0x17c2db419f833e))) (q (q (w 0x5e00b85b680bf 0x16da033c0670b6d 0x2bc2db404b8096 0x21e04385b6815f) (w 0x16820e9c1d30b6d 0x38c1714415805e 0x74e1e281d30172 0x105e30c82ad07d1)) (q (w 0x180430882a30c29 0x105e3078417038a 0x86620b8a3f0431 0x862085c10b05cd) (w 0x180210cc619055a 0x8641f481c50352 0x8e41d181e9042e 0x6a610c84dd0432)))) (q (q (q (w 0x8640d48081019d 0x106c21484708103 0x248c010813f0496 0x87405c82e301ce) (w 0x7841f189bd026e 0x8643988101037e 0x105403a82390102 0x15041f0864e8043)) (q (w 0xc5429187350582 0x1940e081c304ee 0x158c3988101066e 0x18bc1c6813b08c2) (w 0x178a032c2390bda 0x840328985033a 0x20410c8415083e 0xd14010c21909ba))) (q (q (w 0x841bd89850432 0x8630c821909ba 0x29c032c3330215 0x105401080631476) (w 0x4641d885908103 0x36a053c23908a6 0x29e05381190da2 0x29c111806507cd)) (q (w 0x1054010808100c6 0x47c19982bc80cb 0x18c054821f1386 0x19620a802100ca) (w 0x105403281190749 0x3e42f340658042 0x9e40e6854a8103 0x47c04081010cce))))))) (q (q (q (q (q (q (w 0x8e401084150232 0xd6438a82b28103 0x20421d8011078e 0x13740328021042e) (w 0xe3c080406580ca 0x4642c9808184f2 0x16ac2f58021042e 0xd24010c02f00ca)) (q (w 0x188a053c84300cb 0x82054c3030f12 0x107c01940cf8952 0x186c2d086010186) (w 0x177c1aa80a90422 0x18fc0678021014e 0x28f4131403380ca 0x45445082e30df2))) (q (q (w 0x84413d8981046a 0x186c0f5817700ea 0x2a401982170bbe 0xce01080a706aa) (w 0x172a032c1d700cd 0x18a019c0210066 0x8410880678c7e 0xd6c03140338066)) (q (w 0xcc0108211014f 0xce00880fe8043 0x136c30783830c31 0x85c01080330c02) (w 0x82019c0210966 0xaa42d040a98966 0x2fc0b440cf8042 0x180408e86e10ada)))) (q (q (q (w 0x39e01980cf0152 0xb8c2b280e306bd 0x4741e280b9017e 0x3e61908119037a) (w 0x39c07c811d0e49 0x2a43008033019e 0x7b415685ac8067 0x166c10b85ab02c2)) (q (w 0x2a601980210552 0x33e2f081150449 0xe5c0f082950b05 0xab42f68493019e) (w 0x33e01985e10bd6 0x8e40f681150359 0x3e615684b30c02 0x3e407fc2ad0749))) (q (q (w 0x2a406780330042 0x46405440cf8c32 0xab401940f9819e 0x784157413b8bd6) (w 0x17ac0e780f90276 0x46407f40f9842e 0xce01980a9019e 0xcc2c982170101)) (q (w 0x33c05480f90232 0xa6c0d083108067 0x206019823909b6 0xbfc31d40a981ce) (w 0x39c26d80330152 0x21343c640a98736 0xf7c04a40cf8a52 0x19044c08233019e))))) (q (q (q (q (w 0x107c2ef80a90102 0xce019802107d6 0x206199811f0475 0x129c01983010041) (w 0x2b42d340218042 0x15e4145858e8067 0x2a60108366812b 0xb8a056c02107de)) (q (w 0x74a067c075047a 0x39e03a823903d6 0x2b402189930071 0xd4c11c85df0042) (w 0x6fc15a40398472 0xe601c861881f3 0xa7a07fc0230b55 0x8450380ff0602))) (q (q (w 0x32a07fc039005e 0x10c0108217030a 0x4ee05681c50602 0xc0409d81030151) (w 0xe601c802101fe 0x842d38a070051 0xc0207fc039005e 0x88431a86a301f6)) (q (w 0x254422e86e30c6a 0x4ee01c80210152 0x179408e81190129 0x3fc01c80a908ba) (w 0xd2401cc0210276 0x18041ca8578812b 0x7ac1e286690176 0x172c22f80c7145e)))) (q (q (q (w 0xe4010861108b2 0x2e406740bb815a 0x8439a83c5026e 0x28bc4a880bb0b42) (w 0xe401085cb0206 0x111419488508177 0x2ec11b85790722 0x40c22f8459018e)) (q (w 0xe405680210c22 0x129c01c4095812a 0x82c2924039812a 0x8451940958572) (w 0x39c2d640ad8152 0x260205dc5070c82 0xe426a80bb0712 0x177c01780a90042))) (q (q (w 0x11741a386368177 0xe401085df0176 0xc0405640218152 0x173405684a70042) (w 0x8201cc4b50043 0x2b642180a98362 0x1bd205dc2810435 0xe405640c79232)) (q (w 0x1cc21d8104815b 0x6fc4ef85ab008a 0x12dc022860102de 0x166c2d58021015a) (w 0xccc17540cf805e 0x39c10485ac81cf 0x166c06785a30666 0x84056802f0b56)))))) (q (q (q (q (q (w 0x2ae05580e0819f 0x33e01084ab019d 0x169c2d2838b0b35 0x84255802f019e) (w 0x6fc04684fe805f 0x42c12e85df065e 0xbc03a80210876 0x2c307408d815a)) (q (w 0x1d5a070c147019f 0xbd41028229045a 0x384199830505ee 0x1d401080ad011a) (w 0x33c010408d805e 0x6fc3c6861a819f 0x2342ef80cf02de 0xaec3cb40cf8042))) (q (q (w 0xbbc25b88ad05b2 0xccc00b830505ce 0x2b404482e3019e 0x23401780750042) (w 0x22410080e08113 0x1d401080ad011a 0xc8c01084ab005e 0xbe01084b50042)) (q (w 0xbe017863f0151 0xba014c0290b4d 0x2e42e2402f8072 0xe60358229062a) (w 0x188a035c38d0aad 0xc4a044c3030322 0x44130408d9042 0x2b64e1817e8153)))) (q (q (q (w 0x8425a802f06b5 0x12d41b6402f82fe 0x8401783228173 0x82017c2550043) (w 0x7d401040cf83e2 0x39e0fb802081c3 0x8207fc2890041 0x6040104105850e)) (q (w 0x4ee0be80208217 0x8209fc32b0041 0x9a401040f381e6 0x5a61328020828f) (w 0x82075c0eb0041 0x3b401040f181e2 0x5be136802081db 0x820bec2710041))) (q (q (w 0xa3c010418184de 0x6461398020830b 0x820b9c1730041 0x7e4010417b82f6) (w 0x6861468020833b 0x820d4c2670041 0xdac01041ad8d76 0x7063bd8020837b)) (q (w 0x820e1c7ff0041 0xc2401041cd9002 0x74e43c8020839f 0x820ebc27d0041) (w 0xb6c01041e18526 0x7ae1ba802083d3 0x820f6c1fd0041 0xc7c01041f185c2))))) (q (q (q (q (w 0x37e06f802083eb 0x820fbc93f0041 0x221c01041f99272 0x8164a5802083fb) (w 0x82104c3170041 0x52c010420b93e6 0x22e04580208297 0x8210bc4a30041)) (q (w 0x26dc01042198d1e 0x8861b18020843f 0x82111c22b0041 0xe7401042258c72) (w 0x8ae1d080208453 0x82116c3810041 0x63c01042338776 0x8d61ed8020831f))) (q (q (w 0x8211bc5bf0041 0xfc4010423d8816 0x9562cf80208497 0x82030c0610041) (w 0xf4c010425d87f6 0x9961db802084c3 0x820aac1550041 0x3dc01042678596)) (q (w 0x1f603e802081ef 0x82134c9cd0041 0x101c010426d91a2 0x5600a802084df) (w 0x82041c0830041 0x15401042718696 0xd601a802080ab 0x820c1c1830041)))) (q (q (q (w 0x65401041998332 0x9ce3ea8020832b 0x82122c2450041 0xac4010406d80da) (w 0x13e027802084ef 0x82012c0250041 0x7401041398272 0x9e616a8020803b)) (q (w 0x8213dc84f0041 0x103401041b98372 0x62e0c5802084fb 0x82143c3710041) (w 0x3a401040d381a6 0x64e0c9802081d3 0x82144ca210041 0x1044010428b85fa))) (q (q (w 0xa3e17d8020851b 0x820bac02f02e9 0x58c01042498492 0x860bc802082c7) (w 0x4d2016c02f0059 0x5e60fa802f84a2 0x12dc01241f584f6 0x50e39f81428527)) (q (w 0x91e1d98045048d 0x102214ac46500c5 0x180214dc0730dee 0x17340f986110546) (w 0x186409d821b0c2a 0x16c2e6429f8c1e 0x1cc0bc405b80c6 0x5e60e7827b0012)))))))) (q (q (q (q (q (q (q (w 0x57a0e7c0db0b99 0xa7c0be815f84ea 0xaa600780628547 0x99a158c13b07d9) (w 0x18c0e882b38472 0x1bda15cc21b0c32 0x74c09f820300e6 0xce4136420382de)) (q (w 0x6140b780e7026a 0x11c1468155127a 0x99a136c0e30212 0x73a0e4c26d0392) (w 0x9dc19c816f04ea 0x4414f86190392 0x3a0e4c2a30572 0x440e4820302d2))) (q (q (w 0xa7c03682a30572 0x72639581e882d3 0x1420e7c7310b31 0x43c2d0405182d2) (w 0x14602882a301c6 0x17342d081f30241 0x58c300410f80c6 0x5a63ba82768243)) (q (w 0x44031807f03a1 0x74614780470b42 0x38c2d089e5020d 0xfb430081d10407) (w 0x7a20e8c5cb0952 0x1420ebc1c903ae 0x7410c405183a2 0x11c147401d9266)))) (q (q (q (w 0x41e083850d01c6 0x4d401780770cc5 0x4ec21d8261047a 0x186415985cc805f) (w 0x17340b185a083a3 0x58e0e884a90c02 0x78a0ebc35503ad 0x19ec4e541e382c6)) (q (w 0x6140dc822700e6 0x4fc0a181348373 0x78c008800f0332 0x1440b1818b00da) (w 0x62c1bb88b680a3 0x58c02883dc827f 0x184429e86188287 0x71430085cd0be2))) (q (q (w 0x183c02881430b42 0x58c02881030692 0x50e149800a80a3 0x50c0f480030015) (w 0x1441aa860f0287 0xf0a0b1c0510646 0xa52022c293008a 0x1440b18293048e)) (q (w 0x1440b18465016e 0x4d40d0820882c7 0x14425581628333 0x58e398862480a3) (w 0x78e02880d3069d 0x5dc122806f051d 0x183c1dc861883d3 0x56c17a420991b6))))) (q (q (q (q (w 0x23ec06980c10a32 0x14bc473415b80ea 0x31c14d88fb02b6 0x23ca0adc0d300ea) (w 0x3ac30088db079a 0x7c17181a902b6 0x9ac0698075018e 0x1440e8806d0196)) (q (w 0xa6c0df85cd02c6 0x34c03a806d018e 0x2dc0b1c1d100a2 0x100c14341d183a2) (w 0xc74000414f829e 0x46c1dc85570752 0x15cc0a780eb0b12 0x8e4161837d0b82))) (q (q (w 0x17342f886110c32 0x78c069860103a2 0x6307805102c6 0xc8c1aa81430089) (w 0x1bc08940458c1e 0x13a0a1c00b01aa 0x1d5c4de812b0e7e 0xc6c30a813900be)) (q (w 0x514300809b0be2 0x3c400480d500de 0x34c0a180eb01e6 0x1a4144404f808a) (w 0x17e147823500de 0x13c51482230529 0x60008051008a 0xa3c135801f018d)))) (q (q (q (w 0x34c03a806d05c6 0x7c0eb81e8803f 0x13e0818348808b 0x144000801f008a) (w 0x10bc120809280d3 0x9bc0aa813b06aa 0x9bc173808f0b96 0x56a047c075032a)) (q (w 0x302049c05101e6 0xc643088613007e 0x172c0658167069a 0x32c0d4809311b6) (w 0x3cc0758001011e 0x172a01fc05100d2 0x2dc01f800103ae 0x183c0008211007e))) (q (q (w 0xd3a000c0010956 0xfe27583d90e0e 0xb3c028c3771341 0x9ec03b803f04ee) (w 0xa3c119843500c2 0x1a61aa813b03ae 0x1eea047c00107da 0xccc1c385210ace)) (q (w 0x1a41a7808f0127 0x24c402c40c18002 0x30405b405986f2 0x30600080690022) (w 0x22ac22680bd0f49 0x6cc0b581e108e6 0xccc10085b900e6 0x5cc0008069011e)))))) (q (q (q (q (q (w 0x5644de40c18182 0x2da095c8b71226 0x403480110182 0xb3c04980588183) (w 0x14051809d0332 0x9ec0c8834f0e02 0x4034838704e2 0x6fc39885cc80b3)) (q (w 0x23c02c809d827e 0x403480c10c32 0x1a609d821a80b3 0x273a047c0e70409) (w 0x3c2e6860103ce 0x1a40f985a10c32 0x16aa051c13b00d3 0x14c4fa40c1839e))) (q (q (w 0x14e06182a502ea 0x14c02381371379 0xf44d0405380fe 0x180402985cc807b) (w 0x168439f81c500a7 0x23c09a873f007a 0x28c0e281730276 0x143201ec0590002)) (q (w 0x4ac02385a113ca 0x4ae10080b6811f 0xf44ae808f02d6 0x4ec0b980a3038a) (w 0x5e201ec0590002 0x4d419c81830e5e 0x5f40c8827b0342 0xce413b40a3851e)))) (q (q (q (w 0x16401e81910146 0x4de03681788147 0x19bc0be827500b5 0x16e01e86190146) (w 0x11d418c805302c9 0xddc02381830222 0x7d400c81c50672 0x4dc02d818b059e)) (q (w 0x16401e827b0322 0x1cc1688314807b 0x5ac1ab854480a7 0x2f410082c502da) (w 0xccc1a780930b72 0x2dc09d80010562 0x79202cc13b077e 0x944137893d024a))) (q (q (w 0xed4116405b851a 0x16c03b803f07b2 0x9dc13c834f0e0e 0xfe1aa8061086a) (w 0x3f4187893306f1 0x26405a826306ca 0xccc176834f00a6 0x421a8061007e)) (q (w 0xd3a01fc06d06aa 0xfb404e80010126 0x16401e8619007e 0xfc0eb80b6807f) (w 0xed4139403f8022 0x74c0b780f5013e 0x9b40b081de80a7 0xf4000805304ea))))) (q (q (q (q (w 0x4ec30c806d007e 0xbbc1cc80b080b3 0x4c0428135049a 0x2bc0f8824f097a) (w 0x11c0b4828d04a2 0x38c00081070212 0xf402c801d0276 0xce40b7401380da)) (q (w 0x9dc09d803f0026 0xaa009c5a100b2 0xe640a6816d077a 0x84c49e89330252) (w 0x39c06f816f020a 0x19402882cf0e7e 0x4c0c5802f1306 0xfc01e80010276))) (q (q (w 0x76034801380da 0xb640f682df0fdd 0x4a449e80f50732 0x71419981b905ee) (w 0x5ac047402b8002 0x7142dc802b0402 0x6a400e80650666 0xfc01e800102e6)) (q (w 0x43a00ec01300da 0x4c01e80e30cde 0x28442e816c8057 0x39c0e0832d06d2) (w 0xac02881c5059e 0x400983e5003a 0x77a009c03f007a 0xdc03c81270ad6)))) (q (q (q (w 0x614134893d02aa 0x419c816f04ea 0xf40e4813b007e 0xfc0e2401d8026) (w 0x3b409882968057 0x4bc12e85970032 0x48406040198276 0xac00c81bf0b9a)) (q (w 0x43a00cc03d003a 0x38c00980190206 0x13ac1ec4013807a 0xa3c11980198616) (w 0x16c00c8052803b 0xbc41cf8443003a 0x196c03081d704ee 0x4009813b086a))) (q (q (w 0x66008821b06aa 0xe7c26584c70129 0xd044c78128803b 0x7341ec8273026a) (w 0x21c19381288057 0xeb41ea83ab0826 0xf5c01583b50d36 0x62c0008013003a)) (q (w 0x12a4009401d8032 0x14413d82ce8057 0x2943b3402f8276 0x132c41040378a32) (w 0xccc01b816d1282 0x4009801d006f 0x7f2015c02b0032 0xebc1b084d10f2a))))))) (q (q (q (q (q (w 0xbc3cb82ed02da 0x10d432d806100ae 0xccc1b7802b0276 0x62c1aa80010026) (w 0xf7200cc01d0032 0x4c2e5801903ae 0x9dc46e816e8027 0xccc0f281c3049e)) (q (w 0x55413782e70e12 0x1d409d819503e2 0x80410d4019823e 0x51c0d4800f02b6) (w 0x1b400f80190196 0x76009800100ea 0x17c42e6810d01b9 0x180400086190c22))) (q (q (w 0x76009801d01a6 0x722015c0450025 0x5dc373802b0032 0x66000801d0026) (w 0x64027801f0025 0xdc1f6401f803a 0x32c2e581a902b6 0x4c079800101a6)) (q (w 0x13c00f801d0032 0x8ba009c01d0032 0x24cc09a813d05ae 0x4ec0b7818501fe) (w 0x37c1de87dc8033 0x3d409a83d9012e 0x48c1cc81271266 0x82c094401d8666)))) (q (q (q (w 0x9dc198801d041a 0x22c0b7819b0032 0x18432d83f30512 0x400b832306aa) (w 0x1cba00cc13b0026 0x8d4114828906aa 0x4c0008017051e 0xd54191401d8276)) (q (w 0x7400c80130392 0x7600980bb0033 0x11d200fc4b70025 0x7c06388ab02d6) (w 0x16e4009829302f6 0x64200fc0010666 0x9fc23a830d03ee 0xccc009801f0662))) (q (q (w 0x12ac009402b8002 0xbe00c801d0056 0xbc08182950025 0x514004402f8032) (w 0x26f41e4822e806f 0x119400f80b6807b 0x7e009801d0032 0x5bc01fc0ff0269)) (q (w 0x11c0954035806a 0x119419880350212 0xc8c01780e30066 0x4c00c801f003a) (w 0xb3c2cb40198002 0x7400c80cf033a 0x12ac0178013003e 0x17c05d40198026))))) (q (q (q (w 0x2200ec0190026 0x5e07880f3002e 0x4740da820f04a5 0x35403782e504aa) (w 0x4400b821a803f 0x4c000801d0646 0xac05b40178032 0x4c02f8465002e)) (q (w 0x1bc01e401d8032 0xdc0a387d304fa 0x6400e80f301e2 0x7c0d6402b8026) (w 0x3c401b802b002a 0x400b801d01e6 0x4c25580190026 0xfbc11a82a88003))) (q (q (w 0x10742a94013846a 0xb4c03986eb0262 0x413e81ff0292 0x4ec19e40158276) (w 0x6611c8150802f 0xfdc1e885a90592 0x38409a8141002e 0x425980150c02)) (w 0xc409d801302e6 0x4180813b077e 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884206),(5,1117019163707097185),(6,74962256072984599323861023),(7,15704932475),(8,1007731),(9,74962256073011540446625838),(12,6124863998266139992086),(13,72846304045474638944608302),(16,1058445979601313907),(17,8188272750),(18,117661637206151),(19,131956831371311),(20,1053929182410956830),(22,4206321549807121063958),(28,7674777867206542426199),(31,139100905898152),(32,1053956125547126926),(33,139104395567159),(37,614091104866986619638005358607),(38,69520835506133846121111594),(42,1139510772894089331),(46,702640715096104976),(49,999534),(51,15436038191),(53,9664135215),(57,113809051148334),(58,113810124955694),(61,7600707155339020124207),(62,129205234032779),(63,47832447049742),(64,5132063720829809780794782089371695),(65,846764151456030862),(68,9335174030111171854543),(70,76171219020335036124225678),(72,8671005655818891772019),(77,136345952116816),(83,15436726394),(84,131955220701231),(85,65289853400911829846352008),(86,126457662562351),(89,1117015863091576921),(92,113261979582511),(102,5111781300643850835637586866323512),(105,14429708334),(107,968387730009702535),(108,1116992772810178607),(109,8120664119),(112,12148170899),(114,1139543212648317134),(116,74961924031618763497300014),(117,10671595675),(119,1139531664017686696),(120,10671579283),(121,10671579275),(123,8670789457197181001843),(124,136351657107608),(125,70726625077493882205962296),(128,491576),(133,15771984011),(150,1135037413930401981),(157,15771983918),(164,127004801294382),(165,57128497300358411217584175),(169,1085496714423746606),(171,4612231017210057252889),(175,16644546742),(181,97318255845422),(184,83569393983568),(185,11611234350),(190,12617859226),(191,942190),(192,12617924762),(195,1053936882281431087),(196,70730646913613844368941103),(198,1040424983082360878),(199,129204562944139),(200,11946770586),(201,8523359626942741372974),(207,131953677164591),(211,8264852980289631871006),(212,12684976283),(213,53199008672186855043457052),(214,10671579270),(215,9297978734809967198268),(216,1499246),(219,96768433111086),(221,7718363183),(222,8634008572234921304207),(226,1761394),(229,74962034901253078580404311),(234,8892371099300633321518),(236,30239724085265),(237,1085494517682217105),(238,797231703320035375),(245,1139547060938580083),(247,69520872494198690998509615),(252,12617703571),(253,1053968764896665639),(255,819754100241612915),(257,117659959279771),(258,139100369076378),(259,1085496718316118062),(260,1135043460572872791),(266,1139543212648267957),(267,846777345595490438),(270,30790016876566),(271,1135006074090520730),(272,1053940179675463727),(274,129207784521867),(277,846776797584769139),(280,131957099716655),(281,129205233991726),(283,100616723710103),(285,626472622171607629907098492975),(287,833263249386504239),(289,114363102060679),(292,1139543212648317067),(293,1053945678844493871),(295,103915459821614),(299,8892398120348642025670),(300,1049465718582886446),(301,8633724805868461219855),(303,8892380109248801128494),(306,7674777883151541780594),(312,819748601005752435),(315,1135039063265132590),(317,12148097178),(318,94018043166766),(320,1499259),(322,9298276029016866521177),(324,100617327558790),(325,12147990675),(327,129202952192046),(328,8634008583782410600586),(329,13893034119),(332,131957100494963),(334,8389550190),(336,128656685817903),(339,9298240006267967348906),(341,9150593966941691183151),(342,1139543212647456823),(343,8120664120),(346,136351656902704),(347,72846525446941967486861483),(350,76473450479735695974989871),(355,9335137998013872963760),(358,8560329705973458714759),(359,132503232192558),(366,3691380761),(372,4888645093211510583189242364878991),(383,8188207151),(384,1892466),(387,16443531378),(390,132503030833198),(401,1499250),(410,15705333875),(413,9335156015710917484658),(414,15704416366),(415,126997284249623),(417,8265136755452319170704),(423,1117019165787865203),(424,16443138162),(426,15436898419),(430,544999332425162777),(441,76473450479738445626982515),(447,128656685875247),(450,9335169523759611019379),(451,9335169526510873321587),(454,3758481425),(457,932332544376094855),(461,1139547061341741111),(479,15704481907),(480,14831853656),(485,1053965471932342368),(487,123160135016604),(507,1080992565644091446),(510,8154433776309922652310),(511,1085494515199189038),(586,9298244509318174343337),(636,9150666047622251733039),(639,76473708761182573486997692),(643,1135035762783256687),(646,2080555022),(665,66524144853009),(666,68725987016733),(676,819738704729284624),(693,136351656902713),(741,2039922),(785,9335174030111171772494),(811,131951059410991),(834,1139543212648317130),(845,139103322218696),(849,1117021357562339383),(854,9150670557827942711496),(881,1053965465556877359),(885,1040445877024571527),(897,126456051392551),(914,136349642858551),(916,132505379938511),(921,1139543212648317098),(925,1859767),(927,132503030800430),(930,1139544862318485724),(932,121509860958346),(933,139104060407989),(973,114363102478471),(1015,132506990485703),(1035,76473708761182573084483798),(1038,1139543212648243404),(1052,1053955574717079606),(1055,1053955572703813656),(1078,1058470171071824010),(1086,7583760431),(1094,1135011021960085660),(1095,1135011021960126620),(1105,1040445877024710791),(1108,128657693171850),(1125,138548934877277),(1133,138553498763357),(1139,1139540462124204220),(1145,6510313560),(1159,4612235524110098858013),(1169,1085481323139948679),(1174,824246153319178382),(1192,128658296397871),(1200,98414411309094),(1204,128656685785135),(1220,9335137998015349260457),(1229,1139543212648169648),(1232,1085495068646301872),(1240,1116992773615460380),(1249,126457662529583),(1259,1116992772810154000),(1267,53330072436767),(1271,544988884917157919),(1274,1117005969499996217),(1276,9298244509318241558704),(1291,4612231017210728382493),(1295,8634040080387332194393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6da00ac15f0465 0xfda00bc1970802 0x5f413a806301b6 0x541df80130c32) (w 0x15413d81348027 0x40098300802b 0x101412f83148027 0x760a482d300e6)) (q (w 0x17642c08a170b9d 0x236c0d7401f8bae 0x75409a828b0c32 0x4ec19a827502e6) (w 0xfe412b812c8057 0xbe19989a108e6 0x5ac02083f90119 0x6040158333005e))) (q (q (w 0x4d4102801d04fa 0x4ec19a800103aa 0x9f407081730026 0x40ea8135003a) (w 0x4ec19a81730026 0xae39f8494803b 0xb32017c15f0301 0x30c00c4031881e)) (q (w 0x1fa019c1a70033 0x173401985ab0096 0x9f40a480310d36 0x4d407780e1074e) (w 0x425986010036 0x4ec19a81730026 0x173200dc02f003a 0x18640a485a10032)))) (q (q (q (w 0x38413e84b30c02 0x4009802b026a 0x4ec00d802f02e6 0xba406d801e8033) (w 0xb3c0108153087e 0x8cc13d8275026a 0xffc00a8619051e 0x6e00c80010026)) (q (w 0x9ec167825913f1 0x641ff801502fa 0xc04009801b0002 0x12cc10140138002) (w 0x14d2009c0130002 0x5628383cb0396 0x4e00084b50025 0x4a00cc4a70001))) (q (q (w 0xc02009c001094e 0x40b9801b81d2 0x93c0be401d8026 0x5c115401f80ea) (w 0x34c0c9805504ee 0xa640008013003a 0x740698193003e 0x418080010026)) (q (w 0x5c099801a802f 0x2200bc0130002 0x3cc0008173031a 0x6c00ec01301e2) (w 0x129c0098001002e 0x81c0c940178002 0x6ac2c7401b81a6 0x20fc08e8015022a))))) (q (q (q (q (w 0x20e4283849306ba 0x154300801b067a 0x5cc1868619003e 0x7400c80d30326) (w 0x4c06980010326 0x12d40008301002e 0x4403380018002 0x56153822a8027)) (q (w 0x7e412181ef00c5 0x1ca41a787ef07fa 0xd84311881d057e 0x13cc27782f90e92) (w 0x10ec12486850352 0x5e1aa80010e66 0x1a8c09389e70c3d 0x96c16e84a70af2))) (q (q (w 0x419e845d0346 0xcfc28640198026 0xa400980190037 0x8a00cc3bf0002) (w 0x129c2eb800108ba 0x642e983bf0026 0x266c01f82c68033 0x129c009401d9312)) (q (w 0x862598012803f 0x400882ff0019 0x872006c01f0b42 0x8e3928063034a) (w 0x6400f839b0019 0x6c009400d8b9a 0xefc1bf80008033 0x5fc22b86148037)))) (q (q (q (w 0xa7430d401f8002 0x27bc30c400d801a 0x49c2ab40298c1e 0x30c25380290046) (w 0x340d180210c02 0x4400080190092 0x362e685a10026 0x6c40064013896a)) (q (w 0x661788224801b 0x3423080130c21 0x4cc0c3400d8002 0x4e110827103fe) (w 0x8e00680f70011 0x362014c73b01c9 0x1bac473833704ea 0x400b843b0112))) (q (q (w 0x1c449183030022 0xca41484017801a 0x332015c6eb05a6 0x17f42e489f5055a) (w 0x17bc1be84b5094e 0x25a425385fd0966 0x118c2f989c3003e 0x1ca2017c00102fe)) (q (w 0x77411f815d0156 0x31408d801d0476 0x40bf84610166 0x3425381eb005e) (w 0x76c06c401d803e 0x854279813504ea 0x7ac00e83c10876 0x7c2538001005e)))))) (q (q (q (q (q (w 0x173c1568624803b 0x7c2538817003a 0x164c14180d8803b 0x2cc1be82850236) (w 0xc646588f30c02 0x45c08a856b00d5 0x162a018c4610062 0x15d408a88db121e)) (q (w 0x173c312862702ae 0x34253801d0062 0x1804000817f09fa 0x5fc23080230c22) (w 0x3ea00ec0210002 0x129c351863506fa 0x744a886e30ba6 0x5fc22e80210c02))) (q (q (w 0x2c30e401d8002 0x5fc23084ab096a 0x5c2005c01d0002 0x35c30786010192) (w 0x2c1c982430632 0x32005c02f001a 0x9400b401d835a 0x7c017801d0966)) (q (w 0x12cc30082090016 0x3400580eb094e 0x5fc00084610c22 0x5c0158950802f) (w 0x2c079801d00e2 0x34000817f005e 0x3408f800b803e 0x1340728656802f)))) (q (q (q (w 0xabc2fe401d86aa 0x270c25389f5003f 0x20c13a817f08c6 0x8c07b801700f6) (w 0x18a011c00d0002 0x4014802b833e 0x8dc08940298022 0x22340cd84330076)) (q (w 0x24085818f00fa 0x44a014c00d0052 0xa400380d100f6 0x340008023002e) (w 0x1e005800d0232 0x10bc00a843f1119 0x5613d81910456 0xccc00080890475))) (q (q (w 0x7642bb40238016 0x425385d10ab6 0x223c1fa89a08053 0x9ec0c8822b002a) (w 0x11cc1fc82b6802b 0x5407c83331342 0x18540118029069e 0x840bf846108ae)) (q (w 0x2c003811f0002 0x340058119001a 0x6425a8354802b 0x87c040802a8033) (w 0x2408c80d10296 0x12ac00c8289042e 0x400380150502 0x6c003c00b001a))))) (q (q (q (q (w 0x40402e8562802b 0x1c19e4019871a 0x15740ec85d28037 0x400d845d0af2) (w 0x34005811f000e 0x8e0de892c8043 0x241998a1f0071 0x117411886070c6a)) (q (w 0x12dc25580230036 0x400380150042 0x132003c00b001a 0x71c2a440158cae) (w 0x39400dc04d0032 0x47c0008119002a 0x59c00584a706aa 0x34003800504e2))) (q (q (w 0x90c1998026802b 0x129c00a83930022 0x2c00680070002 0x1400180010026) (w 0x118c00f4015800e 0x13cc13a801100c6 0x15ac054843b06e6 0x7e000800b002a)) (q (w 0x7c010c56b0031 0x2c08f80010232 0x185200ac00d002a 0x90c008833305fe) (w 0x3400080150726 0x400980070016 0x1600380050006 0x3541c984b50159)))) (q (q (q (w 0x40068007000a 0x16005800d023a 0x242003c00d035a 0x3400280f3094e) (w 0x59c255801c8027 0x4e25380010026 0x3cc43681670035 0x4c00084a706aa)) (q (w 0x5c006800501d6 0x6a421940138956 0xdcc179874b070a 0x405483870876) (w 0x4c006800501e6 0x3ac01040158016 0x5c00980150172 0x3400280110002))) (q (q (w 0x3408e80010542 0xa4c15a40118016 0xa2009c11f0cae 0x47c00084ab0376) (w 0x2200ac00d0016 0x3cc00580010026 0x44006800501e2 0x941a74005802a)) (q (w 0x1c4451831505a2 0xccc00a800d000e 0x474008800b000a 0x172c002c00d0016) (w 0x260028322800f 0xc02005c0050389 0x2fc10e400d800a 0x15ac00087030ae6))))))) (q (q (q (q (w 0x1c005800d0c02 0xb430840118b9a 0x42009c001000a 0x4a008c0050646) (w 0x2c30085cd0186 0x2600485a1001a 0x4e004811b0021 0x21f200ac1150021)) (q (w 0x5e04d832513ae 0x180400b84f90b9d 0x400380130016 0x157c299863a802f) (w 0x400980170baa 0x25842e64017800e 0x3e007861903f6 0x1d141e783430d59))) (q (q (w 0x5421d80e5060e 0x6e00480050b96 0x82200ec9d70031 0x6c0058601022a) (w 0x2400880050b96 0x3c0068013002e 0x29c000800d000e 0xcec15e4007801a)) (q (w 0x2e00280010e8a 0x13fc13a80d90001 0x54009800b079e 0x1c00280090b96) (w 0x13c2005c00d002e 0xd44001879b1152 0xc640c4824b04ca 0x172c2e6809b0086)))) (q (q (w 0x400281c50c02 0x2c06c82750556 0x3400280010b96 0xe00b80070026) (w 0xa0c2ec85330c81 0x5400e80191362 0x400185cb01b2 0x4740098009000a)) (w 0x1419180090022 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h45 h80 h95 h96 h109 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R u123 Z2635 123),(R (R Z4114 u45 45) u109 109)⟩,⟨Z352,(R u32 Z1514 32),(R (R Z2933 u59 59) u185 185),Z352⟩,⟨(R u80 Z713 80),(R u98 Z1948 98),(R u63 Z3240 63),(R u80 Z713 80)⟩,⟨Z1069,Z2233,Z3944,Z1069⟩⟩,⟨⟨(R u65 Z130 65),Z1369,(R Z2721 u181 181),Z4137⟩,⟨(R u65 Z450 65),(R u63 Z1569 63),(R Z3013 u114 114),(R u65 Z450 65)⟩,⟨(R u80 Z814 80),Z2025,Z3327,(R u80 Z814 80)⟩,⟨Z1136,Z2269,(R (R Z3971 u45 45) u109 109),Z1136⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1413 32),Z2787,Z4167⟩,⟨Z529,Z1746,(R (R Z3094 u59 59) u188 188),Z529⟩,⟨Z950,Z2057,Z3774,Z950⟩,⟨(R u32 Z1184 32),(R u63 Z2390 63),Z4031,(R u32 Z1184 32)⟩⟩,⟨⟨Z333,(R Z1473 u157 157),(R u63 Z2824 63),Z333⟩,⟨Z615,(R u98 Z1828 98),(R Z3198 u190 190),Z615⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3916,(R u82 Z1010 82)⟩,⟨(R Z1232 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4056,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1319 82),Z2652,Z4121⟩,⟨(R u80 Z388 80),Z1533,(R u123 Z2941 123),(R u80 Z388 80)⟩,⟨(R (R Z748 u16 16) u143 143),Z1985,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R (R Z748 u16 16) u143 143)⟩,⟨(R Z1074 u81 81),Z2253,(R (R Z3951 u45 45) u109 109),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z188 u66 66),(R u123 Z1382 123),Z2736,Z4153⟩,⟨Z488,(R u32 Z1617 32),(R u127 (R u123 Z3050 123) 127),Z488⟩,⟨(R (R u80 Z824 80) u96 96),Z2040,Z3493,(R (R u80 Z824 80) u96 96)⟩,⟨(R Z1153 u151 151),Z2342,Z3977,(R Z1153 u151 151)⟩⟩,⟨⟨Z308,Z1436,Z2795,Z308⟩,⟨Z543,Z1779,(R u123 Z3101 123),Z543⟩,⟨Z962,Z2064,Z3895,Z962⟩,⟨(R u32 Z1191 32),(R u63 Z2402 63),Z4038,(R u32 Z1191 32)⟩⟩,⟨⟨Z340,Z1490,Z2898,Z340⟩,⟨Z646,(R u98 Z1841 98),Z3221,Z646⟩,⟨Z1027,Z2170,Z3922,Z1027⟩,⟨Z1239,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4062,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2680,(R (R Z4127 u45 45) u109 109)⟩,⟨(R u1 Z417 1),Z1546,Z2965,(R u1 Z417 1)⟩,⟨(R u80 Z755 80),(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63),(R u80 Z755 80)⟩,⟨(R u82 Z1103 82),Z2257,Z3957,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1394,(R Z2749 u119 119),Z4158⟩,⟨Z501,(R (R u32 (R Z1630 u16 16) 32) u160 160),(R u127 (R u123 Z3057 123) 127),Z501⟩,⟨(R u82 Z907 82),Z2044,Z3521,(R u82 Z907 82)⟩,⟨Z1158,Z2369,Z4018,Z1158⟩⟩,⟨⟨Z317,(R Z1445 u96 96),(R u63 Z2808 63),Z317⟩,⟨Z550,Z1790,(R Z3123 u128 128),Z550⟩,⟨(R u18 Z972 18),(R (R Z2112 u97 97) u109 109),Z3902,(R u18 Z972 18)⟩,⟨Z1212,(R (R Z2460 u16 16) u176 176),Z4044,Z1212⟩⟩,⟨⟨Z344,(R (R Z1497 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z344⟩,⟨Z656,Z1894,(R (R Z3226 u125 125) u128 128),Z656⟩,⟨(R Z1048 u17 17),(R (R Z2195 u59 59) u171 171),Z3929,(R Z1048 u17 17)⟩,⟨Z1262,(R (R Z2619 u59 59) u179 179),(R (R Z4104 u45 45) u109 109),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1363 u59 59) u155 155),(R Z2696 u114 114),(R (R Z4131 u45 45) u109 109)⟩,⟨(R u65 Z440 65),(R u63 (R u32 Z1557 32) 63),Z2997,(R u65 Z440 65)⟩,⟨(R u80 Z807 80),Z2011,(R u63 (R u32 Z3273 32) 63),(R u80 Z807 80)⟩,⟨(R u82 Z1115 82),Z2262,Z3964,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1401 32),Z2755,Z4162⟩,⟨Z512,(R u98 Z1735 98),(R u123 Z3068 123),Z512⟩,⟨Z926,Z2051,Z3639,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),Z2375,Z4025,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1457,(R u63 Z2817 63),Z329⟩,⟨Z557,(R Z1796 u97 97),(R u63 Z3135 63),Z557⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3909,(R u82 Z1000 82)⟩,⟨Z1224,(R (R Z2482 u111 111) u128 128),Z4049,Z1224⟩⟩,⟨⟨Z348,(R u32 Z1503 32),Z2912,Z348⟩,⟨(R Z670 u109 109),(R u98 Z1936 98),(R u63 Z3235 63),(R Z670 u109 109)⟩,⟨Z1058,(R Z2218 u111 111),Z3935,Z1058⟩,⟨Z1273,(R u123 Z2628 123),Z4110,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R u123 Z2640 123),Z4115⟩,⟨Z353,(R u32 Z1516 32),(R (R Z2934 u59 59) u185 185),Z353⟩,⟨Z722,Z1958,(R u63 Z3244 63),Z722⟩,⟨(R Z1070 u81 81),Z2242,Z3945,(R Z1070 u81 81)⟩⟩,⟨⟨Z139,(R u123 Z1371 123),(R Z2722 u181 181),Z4138⟩,⟨(R u65 Z452 65),(R u63 Z1571 63),(R Z3015 u114 114),(R u65 Z452 65)⟩,⟨(R u80 Z816 80),Z2028,Z3328,(R u80 Z816 80)⟩,⟨Z1139,Z2270,Z3972,Z1139⟩⟩,⟨⟨Z244,Z1423,Z2788,Z244⟩,⟨Z531,Z1763,(R (R Z3096 u59 59) u188 188),Z531⟩,⟨Z951,Z2059,Z3823,Z951⟩,⟨(R u32 Z1187 32),(R u63 Z2392 63),Z4032,(R u32 Z1187 32)⟩⟩,⟨⟨Z334,Z1478,(R u63 Z2826 63),Z334⟩,⟨Z618,(R u98 Z1836 98),(R Z3199 u190 190),Z618⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3917,(R u82 Z1011 82)⟩,⟨(R Z1233 u96 96),Z2525,Z4059,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),Z2656,Z4122⟩,⟨Z395,Z1534,(R u123 Z2942 123),Z395⟩,⟨(R (R Z749 u16 16) u143 143),Z1988,(R u63 Z3265 63),(R (R Z749 u16 16) u143 143)⟩,⟨Z1076,Z2254,Z3952,Z1076⟩⟩,⟨⟨(R Z190 u66 66),(R u123 Z1383 123),Z2745,Z4154⟩,⟨Z489,(R (R u32 (R Z1627 u16 16) 32) u160 160),(R u127 (R u123 Z3051 123) 127),Z489⟩,⟨(R (R u80 Z829 80) u96 96),Z2041,Z3495,(R (R u80 Z829 80) u96 96)⟩,⟨(R Z1154 u151 151),Z2345,Z3979,(R Z1154 u151 151)⟩⟩,⟨⟨Z309,Z1440,(R Z2802 u114 114),Z309⟩,⟨Z544,Z1781,(R u123 Z3105 123),Z544⟩,⟨(R Z966 u81 81),(R (R Z2089 u33 33) u45 45),Z3896,(R Z966 u81 81)⟩,⟨(R u32 Z1199 32),Z2435,Z4039,(R u32 Z1199 32)⟩⟩,⟨⟨Z341,(R Z1494 u95 95),Z2901,Z341⟩,⟨Z647,Z1850,Z3223,Z647⟩,⟨Z1038,Z2181,Z3923,Z1038⟩,⟨Z1248,Z2594,Z4063,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1331 82),Z2690,(R (R Z4128 u45 45) u109 109)⟩,⟨(R u1 Z421 1),(R Z1547 u96 96),Z2966,(R u1 Z421 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2258,Z3959,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1395 32),(R (R Z2750 u119 119) u125 125),Z4159⟩,⟨(R Z506 u66 66),(R (R u32 (R Z1631 u16 16) 32) u160 160),(R u127 (R u123 Z3061 123) 127),(R Z506 u66 66)⟩,⟨(R u82 Z910 82),Z2045,Z3560,(R u82 Z910 82)⟩,⟨Z1167,Z2370,Z4022,Z1167⟩⟩,⟨⟨Z318,(R Z1446 u96 96),(R u63 Z2811 63),Z318⟩,⟨Z551,Z1791,(R u63 Z3125 63),Z551⟩,⟨(R u18 Z981 18),(R (R Z2115 u97 97) u109 109),Z3906,(R u18 Z981 18)⟩,⟨Z1214,(R u80 Z2474 80),Z4045,Z1214⟩⟩,⟨⟨Z345,(R (R Z1499 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),Z345⟩,⟨Z658,(R (R Z1900 u97 97) u109 109),(R (R Z3227 u125 125) u128 128),Z658⟩,⟨Z1051,(R (R Z2196 u59 59) u171 171),(R (R Z3930 u45 45) u109 109),Z1051⟩,⟨Z1264,(R (R Z2620 u59 59) u179 179),Z4105,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1364 u59 59) u155 155),(R Z2697 u114 114),(R (R Z4132 u45 45) u109 109)⟩,⟨(R u65 Z443 65),(R u63 (R u32 Z1560 32) 63),Z2998,(R u65 Z443 65)⟩,⟨(R u80 Z808 80),Z2019,(R u63 (R u32 Z3274 32) 63),(R u80 Z808 80)⟩,⟨(R u82 Z1120 82),Z2265,Z3965,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z2781,Z4163⟩,⟨Z518,(R u98 Z1736 98),Z3071,Z518⟩,⟨Z935,Z2053,Z3706,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2377 u109 109),Z4028,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R Z1469 u157 157),(R u63 Z2820 63),Z330⟩,⟨Z562,(R Z1798 u97 97),(R u63 Z3137 63),Z562⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3912,(R u82 Z1007 82)⟩,⟨Z1227,Z2488,Z4053,Z1227⟩⟩,⟨⟨Z349,(R u32 Z1504 32),Z2919,Z349⟩,⟨Z671,(R u98 Z1937 98),(R u63 Z3236 63),Z671⟩,⟨Z1063,Z2223,Z3938,Z1063⟩,⟨Z1274,(R u123 Z2629 123),Z4111,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),(R Z2643 u119 119),Z4118⟩,⟨(R u80 Z384 80),Z1525,(R (R Z2938 u59 59) u185 185),(R u80 Z384 80)⟩,⟨Z724,(R Z1979 u167 167),(R u63 Z3245 63),Z724⟩,⟨(R Z1071 u81 81),Z2250,Z3949,(R Z1071 u81 81)⟩⟩,⟨⟨Z172,(R u123 Z1376 123),(R Z2726 u181 181),Z4139⟩,⟨Z455,(R u63 Z1572 63),(R u127 (R u123 Z3045 123) 127),Z455⟩,⟨(R u80 Z818 80),Z2031,Z3488,(R u80 Z818 80)⟩,⟨Z1148,Z2273,Z3975,Z1148⟩⟩,⟨⟨(R Z296 u66 66),Z1428,Z2793,(R Z296 u66 66)⟩,⟨Z539,Z1777,(R u123 Z3099 123),Z539⟩,⟨Z960,Z2060,Z3854,Z960⟩,⟨Z1188,(R u63 Z2399 63),Z4033,Z1188⟩⟩,⟨⟨Z335,Z1479,Z2869,Z335⟩,⟨Z621,(R u98 Z1837 98),(R Z3200 u190 190),Z621⟩,⟨Z1021,(R u98 Z2163 98),Z3918,Z1021⟩,⟨(R Z1234 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4060,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2678,Z4123⟩,⟨(R u80 Z396 80),Z1535,(R u123 Z2953 123),(R u80 Z396 80)⟩,⟨(R u80 Z751 80),Z1991,(R u63 Z3266 63),(R u80 Z751 80)⟩,⟨(R u18 Z1077 18),Z2255,Z3955,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u123 Z1387 123),(R (R Z2747 u119 119) u125 125),Z4156⟩,⟨Z497,(R (R u32 Z1628 32) u160 160),(R u127 (R u123 Z3055 123) 127),Z497⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2042,Z3496,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1155 u151 151),Z2367,Z3980,(R Z1155 u151 151)⟩⟩,⟨⟨Z310,(R Z1442 u96 96),(R Z2804 u114 114),Z310⟩,⟨Z545,Z1782,(R u123 Z3106 123),Z545⟩,⟨(R Z967 u81 81),Z2094,Z3900,(R Z967 u81 81)⟩,⟨(R u32 Z1202 32),(R (R Z2458 u16 16) u176 176),(R (R Z4040 u45 45) u109 109),(R u32 Z1202 32)⟩⟩,⟨⟨Z342,(R (R Z1495 u95 95) u125 125),Z2904,Z342⟩,⟨Z650,Z1852,(R (R Z3224 u125 125) u128 128),Z650⟩,⟨Z1039,(R (R Z2191 u59 59) u171 171),Z3924,Z1039⟩,⟨Z1251,(R (R Z2615 u59 59) u179 179),Z4064,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),Z2691,(R (R Z4129 u45 45) u109 109)⟩,⟨(R u1 Z423 1),(R Z1548 u96 96),Z2969,(R u1 Z423 1)⟩,⟨(R u80 Z804 80),(R (R Z2009 u111 111) u119 119),(R u63 (R u32 Z3271 32) 63),(R u80 Z804 80)⟩,⟨(R u82 Z1109 82),Z2259,Z3960,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1399 32),(R (R Z2752 u119 119) u125 125),Z4160⟩,⟨(R Z510 u66 66),(R (R u32 (R Z1632 u16 16) 32) u160 160),(R u127 (R u123 Z3062 123) 127),(R Z510 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2046,Z3602,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),Z2371,Z4023,(R Z1176 u95 95)⟩⟩,⟨⟨Z320,Z1447,(R u63 Z2814 63),Z320⟩,⟨Z555,(R Z1794 u97 97),(R u63 Z3126 63),Z555⟩,⟨(R u82 Z997 82),Z2117,Z3907,(R u82 Z997 82)⟩,⟨Z1215,(R u80 Z2476 80),Z4046,Z1215⟩⟩,⟨⟨Z346,Z1500,(R (R Z2910 u119 119) u128 128),Z346⟩,⟨(R Z666 u109 109),(R (R Z1903 u97 97) u109 109),(R u63 Z3232 63),(R Z666 u109 109)⟩,⟨Z1053,(R u123 Z2204 123),Z3931,Z1053⟩,⟨Z1267,(R u123 Z2622 123),Z4108,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1366 u59 59) u155 155),(R Z2699 u114 114),Z4135⟩,⟨(R u65 Z446 65),(R u63 (R u32 Z1562 32) 63),Z3003,(R u65 Z446 65)⟩,⟨(R u80 Z810 80),Z2020,Z3317,(R u80 Z810 80)⟩,⟨Z1126,Z2266,Z3969,Z1126⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1407 32),Z2782,Z4164⟩,⟨Z519,(R u98 Z1739 98),(R (R Z3092 u59 59) u188 188),Z519⟩,⟨Z948,Z2054,Z3756,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2380 u109 109),Z4029,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z331,(R Z1470 u157 157),(R u63 Z2821 63),Z331⟩,⟨Z565,(R u98 Z1826 98),(R u63 Z3139 63),Z565⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3913,(R u82 Z1008 82)⟩,⟨(R Z1229 u96 96),Z2499,Z4054,(R Z1229 u96 96)⟩⟩,⟨⟨Z350,Z1510,Z2922,Z350⟩,⟨(R u80 Z701 80),(R u98 Z1942 98),(R u63 Z3238 63),(R u80 Z701 80)⟩,⟨Z1064,Z2229,Z3939,Z1064⟩,⟨Z1280,Z2630,Z4112,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2647,Z4119⟩,⟨(R u80 Z387 80),Z1532,(R u123 Z2940 123),(R u80 Z387 80)⟩,⟨(R (R Z747 u16 16) u143 143),(R Z1983 u167 167),(R u63 Z3246 63),(R (R Z747 u16 16) u143 143)⟩,⟨(R Z1072 u81 81),Z2252,Z3950,(R Z1072 u81 81)⟩⟩,⟨⟨Z184,Z1381,Z2732,Z4140⟩,⟨Z486,(R u63 Z1573 63),(R u127 (R u123 Z3049 123) 127),Z486⟩,⟨(R u80 Z821 80),Z2039,Z3491,(R u80 Z821 80)⟩,⟨(R Z1151 u151 151),Z2329,Z3976,(R Z1151 u151 151)⟩⟩,⟨⟨Z300,Z1430,Z2794,Z300⟩,⟨Z541,Z1778,(R u123 Z3100 123),Z541⟩,⟨Z961,Z2063,Z3866,Z961⟩,⟨(R u32 Z1190 32),(R u63 Z2401 63),Z4034,(R u32 Z1190 32)⟩⟩,⟨⟨Z336,Z1481,Z2897,Z336⟩,⟨Z645,(R u98 Z1839 98),Z3220,Z645⟩,⟨Z1023,Z2166,Z3919,Z1023⟩,⟨Z1235,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4061,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2679,(R (R Z4124 u45 45) u109 109)⟩,⟨(R u80 Z399 80),Z1536,(R Z2963 u125 125),(R u80 Z399 80)⟩,⟨(R u80 Z752 80),Z1997,(R u63 (R u32 Z3268 32) 63),(R u80 Z752 80)⟩,⟨(R u18 Z1081 18),Z2256,Z3956,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1388 u95 95),(R (R Z2748 u119 119) u125 125),Z4157⟩,⟨Z498,(R (R u32 (R Z1629 u16 16) 32) u160 160),(R u127 (R u123 Z3056 123) 127),Z498⟩,⟨(R u82 Z906 82),Z2043,Z3517,(R u82 Z906 82)⟩,⟨Z1156,Z2368,Z4017,Z1156⟩⟩,⟨⟨Z314,(R Z1443 u96 96),(R Z2805 u114 114),Z314⟩,⟨Z546,Z1789,Z3111,Z546⟩,⟨(R Z969 u81 81),(R (R Z2111 u97 97) u109 109),Z3901,(R Z969 u81 81)⟩,⟨Z1211,(R (R Z2459 u16 16) u176 176),Z4041,Z1211⟩⟩,⟨⟨Z343,(R (R Z1496 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),Z343⟩,⟨Z652,Z1881,(R (R Z3225 u125 125) u128 128),Z652⟩,⟨(R Z1046 u17 17),(R (R Z2193 u59 59) u171 171),Z3928,(R Z1046 u17 17)⟩,⟨(R Z1260 u17 17),(R (R Z2616 u59 59) u179 179),Z4103,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,Z2692,(R (R Z4130 u45 45) u109 109)⟩,⟨(R u65 Z437 65),(R Z1552 u96 96),Z2992,(R u65 Z437 65)⟩,⟨(R u80 Z805 80),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63),(R u80 Z805 80)⟩,⟨(R u82 Z1113 82),Z2261,Z3963,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1400 32),Z2753,Z4161⟩,⟨(R Z511 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u123 Z3063 123) 127),(R Z511 u66 66)⟩,⟨Z917,Z2047,Z3613,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2374,(R (R Z4024 u45 45) u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z328,Z1455,(R u63 Z2815 63),Z328⟩,⟨Z556,(R Z1795 u97 97),(R u63 Z3128 63),Z556⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),(R (R Z3908 u45 45) u109 109),(R u82 Z998 82)⟩,⟨Z1218,(R u80 Z2479 80),Z4048,Z1218⟩⟩,⟨⟨Z347,(R u32 Z1501 32),(R Z2911 u128 128),Z347⟩,⟨(R Z669 u109 109),(R u98 Z1932 98),(R u63 Z3234 63),(R Z669 u109 109)⟩,⟨Z1057,(R u123 Z2216 123),Z3934,Z1057⟩,⟨Z1268,Z2624,Z4109,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1367 u59 59) u155 155),Z2700,Z4136⟩,⟨(R u65 Z449 65),(R u63 (R u32 Z1563 32) 63),Z3004,(R u65 Z449 65)⟩,⟨(R u80 Z812 80),Z2021,Z3325,(R u80 Z812 80)⟩,⟨Z1129,Z2267,Z3970,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1412 32),Z2783,Z4166⟩,⟨Z522,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3093 u59 59) u188 188),Z522⟩,⟨Z949,Z2056,Z3765,Z949⟩,⟨Z1182,(R u63 Z2388 63),Z4030,Z1182⟩⟩,⟨⟨Z332,(R Z1471 u157 157),(R u63 Z2823 63),Z332⟩,⟨(R u80 Z597 80),(R u98 Z1827 98),Z3177,(R u80 Z597 80)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3914,(R u82 Z1009 82)⟩,⟨(R Z1230 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4055 u45 45) u109 109),(R Z1230 u96 96)⟩⟩,⟨⟨Z351,(R u32 Z1512 32),Z2930,Z351⟩,⟨Z704,(R u98 Z1943 98),(R u63 Z3239 63),Z704⟩,⟨Z1065,Z2230,Z3943,Z1065⟩,⟨(R Z1285 u81 81),(R u123 Z2634 123),Z4113,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
