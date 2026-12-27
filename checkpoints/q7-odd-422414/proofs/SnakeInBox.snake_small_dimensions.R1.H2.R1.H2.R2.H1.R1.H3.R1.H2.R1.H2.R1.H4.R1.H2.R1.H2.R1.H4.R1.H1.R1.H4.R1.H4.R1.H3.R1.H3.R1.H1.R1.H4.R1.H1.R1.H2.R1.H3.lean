import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2561585 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12685090997) (lf 990912328639266970) (lf 128653061865496)) (node (lf 47832447000599) (lf 516155) (lf 1908841) (lf 12214640694)) (node (lf 6509830175) (lf 14698520779) (lf 8121147447) (lf 133056342933606)) (node (lf 15772016811) (lf 133605361361107) (lf 3162411) (lf 15772016811))) (node (node (lf 1400975) (lf 100617327796375) (lf 121510666338460) (lf 128653330300956)) (node (lf 119307280490633) (lf 34088618950688) (lf 129758144512202) (lf 12483231802)) (node (lf 1417385) (lf 14832771277) (lf 545000433077911608) (lf 1417385)) (node (lf 26941189316623) (lf 16443449557) (lf 3162439) (lf 26941189316623))) (node (node (lf 25840603750407) (lf 94300641405253634983526424) (lf 436900846807679008) (lf 16241279006)) (node (lf 10404369013426366930962) (lf 98531217785703672605851654) (lf 7449927759) (lf 133054732320846)) (node (lf 100067236446375) (lf 4058707078016750108686) (lf 67077994676284) (lf 100067236446375)) (node (lf 3288719377) (lf 118761685926086) (lf 3252619) (lf 3288719377))) (node (node (lf 7674638256168252833928) (lf 103366643826842) (lf 1941733) (lf 113261375242286)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 4501537041969656250418) (lf 14630715482)) (node (lf 12416524425) (lf 114912858284177) (lf 3260675) (lf 12416524425)) (node (lf 92487031319405306755432466) (lf 119311441764505) (lf 128652524994576) (lf 92487031319405306755432466)))) (node (node (node (lf 4764852231) (lf 16443220149) (lf 53332555817037) (lf 10469269532)) (node (lf 47830836371463) (lf 4228341807) (lf 15638257865) (lf 133053121708086)) (node (lf 53328528744465) (lf 15772278987) (lf 7986798679) (lf 16241328242)) (node (lf 4094042157) (lf 133055538430163) (lf 3162419) (lf 4094042157))) (node (node (lf 1663147) (lf 100617260679318) (lf 6510338135) (lf 11677319198)) (node (lf 7969822190145161576596) (lf 811075) (lf 129207784521898) (lf 786499)) (node (lf 1876141) (lf 8707854109071898132620) (lf 1007675) (lf 1876141)) (node (lf 4058562945784431853606) (lf 9003002018649834406036) (lf 3162451) (lf 4058562945784431853606))) (node (node (lf 11745239183) (lf 101716906541208) (lf 106994141352965631956762658) (lf 12482723875)) (node (lf 14698373275) (lf 127008023109831) (lf 1941713) (lf 14362124374)) (node (lf 3288670247) (lf 114363102478478) (lf 1007711) (lf 3288670247)) (node (lf 97318524526737) (lf 1777753) (lf 85771570872336) (lf 97318524526737))) (node (node (lf 5570224147) (lf 4094124085) (lf 57731273482311) (lf 11677769774)) (node (lf 3468267126628559306766) (lf 14564270217) (lf 134156727763122) (lf 15704342624)) (node (lf 32438747504683) (lf 941365585509941392) (lf 3350935) (lf 32438747504683)) (node (lf 133603213631667) (lf 1794139) (lf 10200793112) (lf 133603213631667)))) (node (node (node (lf 110511187435657) (lf 65424767508519) (lf 6241869901) (lf 10469531676)) (node (lf 12215058583) (lf 4228243487) (lf 61030211084387) (lf 117660227125306)) (node (lf 10805805200) (lf 5436448843) (lf 66528440393785) (lf 10805805200)) (node (lf 12684992683) (lf 6241820755) (lf 3211577) (lf 12684992683))) (node (node (lf 13758603405) (lf 3825655833) (lf 6376087631) (lf 13825064990)) (node (lf 1269787) (lf 1745101) (lf 13429720636300764741676) (lf 983107)) (node (lf 56628540153895) (lf 44535523139599) (lf 8255266907) (lf 56628540153895)) (node (lf 97318524477583) (lf 4353854988144777773126) (lf 3162467) (lf 97318524477583))) (node (node (lf 113261375783055) (lf 4501284810151336230954) (lf 133056343867619) (lf 786467)) (node (lf 121508719730843) (lf 1646665) (lf 1908913) (lf 133055269191766)) (node (lf 7046832169) (lf 53331750412365) (lf 974911) (lf 7046832169)) (node (lf 11879702673) (lf 53332287348761) (lf 102264245534736) (lf 11879702673))) (node (node (lf 99516339658901) (lf 4094124061) (lf 4353927053985891008550) (lf 133052584837166)) (node (lf 18144022470673) (lf 58829174317131) (lf 8121131123) (lf 15436914790)) (node (lf 102816082665643) (lf 50033618214931) (lf 3178789) (lf 102816082665643)) (node (lf 1482805) (lf 4501428942933745811482) (lf 102264782405656) (lf 1482805)))) (node (node (node (lf 1269901) (lf 4353710855362368028694) (lf 6510321693) (lf 10469769244)) (node (lf 3246879176145877778452) (lf 3825606689) (lf 4501501008774590709802) (lf 15369453626)) (node (lf 417827) (lf 7315628109) (lf 66527500640313) (lf 417827)) (node (lf 15906349229) (lf 14832804051) (lf 3227973) (lf 15906349229))) (node (node (lf 17043571204103) (lf 8120639541) (lf 53332555800609) (lf 827422)) (node (lf 50031738724379) (lf 47834058006599) (lf 1067481769849749676) (lf 13825253454)) (node (lf 100617059377319) (lf 61028197523471) (lf 8255283261) (lf 100617059377319)) (node (lf 96218677297294) (lf 119311441748167) (lf 3309929) (lf 96218677297294))) (node (node (lf 7674566190327676371080) (lf 103916399583387) (lf 893029) (lf 983075)) (node (lf 6936696433977169445004) (lf 3837319128084159971336) (lf 1990771) (lf 15369715802)) (node (lf 11342766217) (lf 53331750363153) (lf 549504033107984446) (lf 11342766217)) (node (lf 63225610018867) (lf 53332287332377) (lf 119856431841296) (lf 63225610018867))) (node (node (lf 17044108140563) (lf 103916399665309) (lf 127558852821190) (lf 113261912113206)) (node (lf 2214846489) (lf 120410416455883) (lf 134705476960436) (lf 16242221170)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 3309861) (lf 129205167038635)) (node (lf 12416622771) (lf 120960977617098) (lf 119856968712216) (lf 12416622771))))) (node (node (node (node (lf 1006706695) (lf 12416622741) (lf 120410617757850) (lf 133051108442136)) (node (lf 30238650327059) (lf 516151) (lf 66527500755017) (lf 15369420854)) (node (lf 2214830105) (lf 15772262603) (lf 7986896999) (lf 15436021862)) (node (lf 15772115115) (lf 133605361377491) (lf 3244331) (lf 15772115115))) (node (node (lf 1663119) (lf 101167352135846) (lf 121510666272924) (lf 133051376877596)) (node (lf 119309428007049) (lf 581699) (lf 129758144512170) (lf 13825065027)) (node (lf 1482921) (lf 15906513101) (lf 1007731) (lf 1482921)) (node (lf 61026184060967) (lf 16443482325) (lf 3342663) (lf 61026184060967))) (node (node (lf 43432789794823) (lf 101717107974297) (lf 1859683) (lf 983070)) (node (lf 12550643867) (lf 118211393167559) (lf 7449927727) (lf 13825409102)) (node (lf 126455515512999) (lf 113813078204559) (lf 67077457805372) (lf 126455515512999)) (node (lf 3288702993) (lf 118761685926038) (lf 3187075) (lf 3288702993))) (node (node (lf 1812111379) (lf 103366643761306) (lf 2007269) (lf 117659421818926)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 133605898215603) (lf 827488)) (node (lf 15637881001) (lf 14027448465) (lf 3285391) (lf 15637881001)) (node (lf 102816619602099) (lf 119311441666201) (lf 133050571571216) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 1499191) (lf 6510321755) (lf 95667980976156)) (node (lf 47832447049751) (lf 4228341791) (lf 15638257833) (lf 12214796342)) (node (lf 6509830169) (lf 15772377291) (lf 7986798647) (lf 6509830169)) (node (lf 7315267629) (lf 133055538446547) (lf 3277107) (lf 7315267629))) (node (node (lf 909820593553129612) (lf 1515577) (lf 6510338127) (lf 12214255646)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 1941613) (lf 15435874371)) (node (lf 1876149) (lf 1695823) (lf 8255332459) (lf 1876149)) (node (lf 4058562945784431853582) (lf 1761367) (lf 3277139) (lf 4058562945784431853582))) (node (node (lf 13892722831) (lf 1531963) (lf 106994141370980030466244642) (lf 13825064995)) (node (lf 119859250954395) (lf 117661570236615) (lf 1941681) (lf 15369683030)) (node (lf 3825541159) (lf 114363102445710) (lf 1007679) (lf 3825541159)) (node (lf 11879702701) (lf 53332287348821) (lf 9663922192) (lf 11879702701))) (node (node (lf 3422773267) (lf 4094124077) (lf 4353927054535982596166) (lf 15369355310)) (node (lf 3468267126628559273998) (lf 15638012041) (lf 1099011914909499570) (lf 16241279072)) (node (lf 58827831894059) (lf 1728595) (lf 3244303) (lf 58827831894059)) (node (lf 102266796671155) (lf 51133398278171) (lf 10200834072) (lf 102266796671155)))) (node (node (node (lf 109962438246537) (lf 65424767508503) (lf 6241869853) (lf 113260167282716)) (node (lf 14362542231) (lf 4228358201) (lf 59930565173323) (lf 119859250413626)) (node (lf 10805772432) (lf 6241755211) (lf 66528440164409) (lf 10805772432)) (node (lf 15906218155) (lf 6241853525) (lf 3350935) (lf 15906218155))) (node (node (lf 95118293082253) (lf 8120639543) (lf 6376087583) (lf 14362001438)) (node (lf 17044376608787) (lf 1876181) (lf 15906726093) (lf 117661569302606)) (node (lf 56628540203047) (lf 44535523106831) (lf 8255266875) (lf 56628540203047)) (node (lf 96768768688294) (lf 4353854988144777773078) (lf 3309923) (lf 96768768688294))) (node (node (lf 1187857) (lf 4501284810151336230938) (lf 133056612303075) (lf 15435874339)) (node (lf 121508719763613) (lf 5436416071) (lf 15638077617) (lf 14362280022)) (node (lf 7046897705) (lf 53331750412361) (lf 909407) (lf 7046897705)) (node (lf 11879686289) (lf 66526426882121) (lf 9664225296) (lf 11879686289))) (node (node (lf 117108525703317) (lf 499765) (lf 128108608643239) (lf 11677925422)) (node (lf 2214846493) (lf 58829979639883) (lf 7852679221) (lf 15704342629)) (node (lf 11745468587) (lf 63227757748243) (lf 3195173) (lf 11745468587)) (node (lf 3825639475) (lf 4501428942383386017818) (lf 10201096216) (lf 3825639475)))) (node (node (node (lf 1400973) (lf 4353710854812276670486) (lf 121510733455517) (lf 10469810204)) (node (lf 3246879176145877778440) (lf 34088887451696) (lf 130307900334283) (lf 126456320278586)) (node (lf 811043) (lf 14027432139) (lf 545000433883349080) (lf 811043)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3260741) (lf 8707709976289488486540))) (node (node (lf 25840603766799) (lf 3825541145) (lf 436900847076180048) (lf 1875998)) (node (lf 32437673615379) (lf 56630687899719) (lf 7449960551) (lf 15369617486)) (node (lf 127005338443943) (lf 4058707078566841499718) (lf 8255152189) (lf 127005338443943)) (node (lf 1450033) (lf 119311441748119) (lf 3244397) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 102816351084699) (lf 958565) (lf 100067235512366)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 4501537042520553046098) (lf 126458467762266)) (node (lf 15637749927) (lf 14027448525) (lf 3162371) (lf 15637749927)) (node (lf 63225878454323) (lf 66526963769417) (lf 9664462864) (lf 63225878454323))) (node (node (lf 17044108140551) (lf 103916399599773) (lf 127558852821158) (lf 117659958689846)) (node (lf 53328528793625) (lf 129206509478091) (lf 8121147507) (lf 983141)) (node (lf 15772000427) (lf 102158438020455122562727954) (lf 3326245) (lf 15772000427)) (node (lf 12685058227) (lf 990912328639266970) (lf 10201333784) (lf 12685058227))))) (node (node (node (node (lf 1543626759) (lf 16443187381) (lf 1810525) (lf 10201530392)) (node (lf 47830836371475) (lf 516143) (lf 66527500754985) (lf 126456051843126)) (node (lf 2214830097) (lf 129207314800843) (lf 7986896983) (lf 133056611369066)) (node (lf 3288703019) (lf 119861130461395) (lf 3309867) (lf 3288703019))) (node (node (lf 1400987) (lf 101167352135830) (lf 121510263619740) (lf 10469965852)) (node (lf 6789122479188201341064) (lf 614467) (lf 1062978719843958954) (lf 14362001475)) (node (lf 1876137) (lf 15906611405) (lf 1007723) (lf 1876137)) (node (lf 61026184060943) (lf 14832803989) (lf 3162443) (lf 61026184060943))) (node (node (lf 43433863667727) (lf 101717107875993) (lf 63229100089443) (lf 11677319203)) (node (lf 14698127515) (lf 127007486189767) (lf 7449731119) (lf 119861129461846)) (node (lf 126456052383911) (lf 114363102478534) (lf 1007735) (lf 126456052383911)) (node (lf 3288670225) (lf 118761685827734) (lf 3219847) (lf 3288670225))) (node (node (lf 1812127763) (lf 102816283967642) (lf 1892455) (lf 119858445107246)) (node (lf 17044242358287) (lf 15638077641) (lf 134156727894226) (lf 1876064)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3293443) (lf 8560118009301034123400)) (node (lf 133602945179827) (lf 119311374647496) (lf 9664659472) (lf 133602945179827)))) (node (node (node (lf 4764917767) (lf 31339772796951) (lf 53332555816989) (lf 100066027552796)) (node (lf 84023517546404981246148614) (lf 4228309039) (lf 1049465172316979368) (lf 12482797626)) (node (lf 6509830161) (lf 1053962173398221003) (lf 7986667575) (lf 6509830161)) (node (lf 7315365933) (lf 1744981) (lf 3309875) (lf 7315365933))) (node (node (lf 10537279629) (lf 3825655861) (lf 6510338079) (lf 12482723870)) (node (lf 7969822190145161576584) (lf 1679561) (lf 7315742797) (lf 15704342595)) (node (lf 125356406571176) (lf 44535523139655) (lf 8255332443) (lf 125356406571176)) (node (lf 4058562945784431820814) (lf 48934106587159) (lf 3342675) (lf 4058562945784431820814))) (node (node (lf 113811198713999) (lf 33539064422427) (lf 133606435250403) (lf 14362001443)) (node (lf 1286173) (lf 126457663258823) (lf 15906513073) (lf 126458199326806)) (node (lf 2751782921) (lf 113813011087502) (lf 974959) (lf 2751782921)) (node (lf 97318524493969) (lf 53332287348809) (lf 95667175669776) (lf 97318524493969))) (node (node (lf 5570256915) (lf 4094124061) (lf 4353927054535982596134) (lf 126455514972206)) (node (lf 3468267126078467915790) (lf 8560262142083443769480) (lf 133605831098546) (lf 983136)) (node (lf 10994736874783114616866) (lf 50033618231379) (lf 3293463) (lf 10994736874783114616866)) (node (lf 133053122248883) (lf 4501428942933745877066) (lf 95667712540696) (lf 133053122248883)))) (node (node (node (lf 109962438312073) (lf 4353710855362368127014) (lf 6510321749) (lf 117658213859356)) (node (lf 14362787991) (lf 4094107697) (lf 59930565173291) (lf 12483035194)) (node (lf 319523) (lf 6241787981) (lf 66528306077785) (lf 319523)) (node (lf 12685025453) (lf 6241820693) (lf 3178821) (lf 12685025453))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 6376054815) (lf 14630469662)) (node (lf 32437673631771) (lf 125358554317000) (lf 15906726061) (lf 119860592590926)) (node (lf 88858040197222780681601030) (lf 61028331806735) (lf 8255135803) (lf 88858040197222780681601030)) (node (lf 96768768688270) (lf 4353854988144777674774) (lf 3342691) (lf 96768768688270))) (node (node (lf 44532435656719) (lf 4501284810151336165402) (lf 827491) (lf 15704342563)) (node (lf 121508719730837) (lf 5973352521) (lf 1712305) (lf 14630518874)) (node (lf 11879653543) (lf 53331750412305) (lf 909375) (lf 11879653543)) (node (lf 11879653521) (lf 66526426882073) (lf 113259361976336) (lf 11879653521))) (node (node (lf 116560313417877) (lf 499757) (lf 128108608413863) (lf 102266795671606)) (node (lf 53328528793629) (lf 12175256455500821782594) (lf 8121131061) (lf 15705350250)) (node (lf 129204361732267) (lf 63228026183699) (lf 3227941) (lf 129204361732267)) (node (lf 4094074931) (lf 121510733439179) (lf 113259898847256) (lf 4094074931)))) (node (node (node (lf 1663117) (lf 101717107957927) (lf 121510733389981) (lf 15369207836)) (node (lf 84122774184073) (lf 34088887451680) (lf 130307900137643) (lf 128655343566906)) (node (lf 434221) (lf 14832738507) (lf 545000433883349048) (lf 434221)) (node (lf 1433647) (lf 14295916693) (lf 3293509) (lf 1433647))) (node (node (lf 43432789811215) (lf 8120639529) (lf 436900847076180000) (lf 15435874334)) (node (lf 50029859659795) (lf 56630687948871) (lf 7449960527) (lf 126457662455886)) (node (lf 127005875314855) (lf 4058707078566841499662) (lf 67077994807388) (lf 127005875314855)) (node (lf 3288719405) (lf 119311441649815) (lf 3309933) (lf 3288719405))) (node (node (lf 7674638256168252850316) (lf 846779546229620890) (lf 1876195) (lf 102266258800686)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 4501537042520553046066) (lf 128657491050586)) (node (lf 12416589993) (lf 114912858316945) (lf 3187075) (lf 12416589993)) (node (lf 63225878470707) (lf 53332287234073) (lf 15369109520) (lf 63225878470707))) (node (node (lf 30238650343447) (lf 103916332548268) (lf 127558852591782) (lf 119858981978166)) (node (lf 2214846481) (lf 13893214411) (lf 8121147495) (lf 1876088)) (node (lf 12550791339) (lf 120410953392339) (lf 3162407) (lf 12550791339)) (node (lf 12148170901) (lf 120960977617050) (lf 10201374744) (lf 12148170901))))) (node (node (node (node (lf 2617368583) (lf 12685058197) (lf 53332555817045) (lf 10469228572)) (node (lf 30238650327047) (lf 516127) (lf 13282128667113555558440) (lf 128655075131446)) (node (lf 6509830173) (lf 14698537163) (lf 7986896951) (lf 15704457322)) (node (lf 4094009387) (lf 133055269994707) (lf 3211569) (lf 4094009387))) (node (node (lf 1663131) (lf 101167352037526) (lf 6510338139) (lf 286750)) (node (lf 7969714099905612644488) (lf 680003) (lf 129758144315562) (lf 14630469699)) (node (lf 1482925) (lf 14832738445) (lf 1007707) (lf 1482925)) (node (lf 61026049777679) (lf 16443416725) (lf 3342667) (lf 61026049777679))) (node (node (lf 9961593105863934074886) (lf 101717040857256) (lf 106993846205060452603936802) (lf 12214255651)) (node (lf 120409073885339) (lf 127008023060679) (lf 1941737) (lf 14362083414)) (node (lf 126456052433063) (lf 936862535504150670) (lf 1007727) (lf 126456052433063)) (node (lf 11215841098488869093392) (lf 118211594469526) (lf 83572547584016) (lf 11215841098488869093392))) (node (node (lf 3422740499) (lf 1548349) (lf 61029942616163) (lf 11677728814)) (node (lf 3468267126628559306774) (lf 15638143177) (lf 134156727894194) (lf 15435874400)) (node (lf 1400875) (lf 14027399313) (lf 3326211) (lf 1400875)) (node (lf 133603213615283) (lf 119311240331416) (lf 85772107743256) (lf 133603213615283)))) (node (node (node (lf 92919001391241) (lf 31339772698647) (lf 6241869909) (lf 102265050841116)) (node (lf 118209782161559) (lf 4228309023) (lf 1925227) (lf 113262180548666)) (node (lf 88521223381137) (lf 1679437) (lf 66528440393817) (lf 88521223381137)) (node (lf 11879686315) (lf 5973385299) (lf 3326259) (lf 11879686315))) (node (node (lf 11611021453) (lf 3825655849) (lf 6376087639) (lf 548894)) (node (lf 7969822190145161560200) (lf 1745097) (lf 7315742765) (lf 16241279043)) (node (lf 1368103) (lf 61028331806795) (lf 8255332411) (lf 1368103)) (node (lf 4058562945234340462606) (lf 65426915254295) (lf 3318163) (lf 4058562945234340462606))) (node (node (lf 13892968591) (lf 67623924883483) (lf 128658297356515) (lf 14630469667)) (node (lf 121506840682651) (lf 126458200129735) (lf 1908945) (lf 128657222615126)) (node (lf 3825606697) (lf 1712209) (lf 974943) (lf 3825606697)) (node (lf 11879702697) (lf 66526963769431) (lf 100065222246416) (lf 11879702697))) (node (node (lf 5570453523) (lf 499771) (lf 4353927054535982366758) (lf 128654538260526)) (node (lf 1318945) (lf 1663051) (lf 2007157) (lf 15435874405)) (node (lf 10994736881380184383522) (lf 63228026216531) (lf 3293467) (lf 10994736881380184383522)) (node (lf 133053390684339) (lf 4501428942933745877018) (lf 100065759117336) (lf 133053390684339)))) (node (node (node (lf 1171597) (lf 4353710855362368126998) (lf 6510321741) (lf 119857237147676)) (node (lf 1253401) (lf 4094107681) (lf 4501501009324950503466) (lf 12483076154)) (node (lf 352291) (lf 7315529805) (lf 66528305946681) (lf 352291)) (node (lf 15906250925) (lf 14564368595) (lf 3195205) (lf 15906250925))) (node (node (lf 1171471) (lf 3825639449) (lf 6375989279) (lf 786462)) (node (lf 50029859676187) (lf 1630279) (lf 15906480301) (lf 13825212494)) (node (lf 88859811120682653817520134) (lf 61028197556239) (lf 8255348797) (lf 88859811120682653817520134)) (node (lf 96768768655502) (lf 4353854987594686316566) (lf 3211625) (lf 96768768655502))) (node (node (lf 6493974569610265067656) (lf 4501284809600976371738) (lf 860261) (lf 16241279011)) (node (lf 121508719730829) (lf 5436416009) (lf 129757943038128) (lf 14630559834)) (node (lf 12416524455) (lf 53331750395921) (lf 778303) (lf 12416524455)) (node (lf 1466419) (lf 66526963769429) (lf 117657408552976) (lf 1466419))) (node (node (lf 1237015) (lf 499741) (lf 127008828350631) (lf 12214362166)) (node (lf 18144022437905) (lf 12175328513094859710530) (lf 134706483601589) (lf 16241279077)) (node (lf 12550774955) (lf 102157552558725185994768402) (lf 3260709) (lf 12550774955)) (node (lf 4094107701) (lf 121510733439131) (lf 117657945423896) (lf 4094107701)))) (node (node (node (lf 1269903) (lf 101717107957911) (lf 121510666338508) (lf 126454307012636)) (node (lf 119307280507017) (lf 34088887386144) (lf 129207851638955) (lf 133053390143546)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 545000433883217976) (lf 10773348927599370633250)) (node (lf 26941189349391) (lf 14832836821) (lf 3342661) (lf 26941189349391))) (node (node (lf 43433863553039) (lf 8120639513) (lf 436900847076114464) (lf 15704342558)) (node (lf 50031738740763) (lf 56630687883271) (lf 7449960495) (lf 128656685744206)) (node (lf 127005875364007) (lf 4058707078566841466894) (lf 67077994807356) (lf 127005875364007)) (node (lf 3288719401) (lf 118211661586583) (lf 3285391) (lf 3288719401))) (node (node (lf 7674638256168252850312) (lf 103366643826858) (lf 1908965) (lf 11677491246)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 4501537042520552914994) (lf 133055537627226)) (node (lf 15637815465) (lf 14027448521) (lf 3227907) (lf 15637815465)) (node (lf 92487031301390908245950482) (lf 66526963769369) (lf 126453501706256) (lf 92487031301390908245950482))) (node (node (lf 47830836387863) (lf 103915929829532) (lf 127008761233574) (lf 12214599734)) (node (lf 53328528793617) (lf 129207314784459) (lf 8121147479) (lf 128658296356966)) (node (lf 129205167055019) (lf 133605092925651) (lf 3260711) (lf 129205167055019)) (node (lf 16443154611) (lf 120960977551514) (lf 126454038577176) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad2385c3830781 0xb6c1a4470d85c6 0x13f4235470f869a 0x1c4e0e082a08e23) (w 0x17fa38ac13308e1 0x2fc073471787be 0x841a44719850e 0x1c0c38b86e68e37)) (q (w 0x1c76119851c8e2f 0x11e238fc0bf0d29 0xf8c15a4721889a 0xa14141865a8e47) (w 0x1c9e14380ea8e4b 0x852394c1570449 0xfe2395c2830466 0xe0c1fc472d860a))) (q (q (w 0x1cc618d870c8e5f 0xbf415a47338696 0x1cde011834a8e6b 0xd761ae83610569) (w 0xd861a6870f059d 0x110239cc17f0371 0x7a412f473b869e 0x1cfe03b82248e7b)) (q (w 0x1a4a3a0c4810a35 0x1b323a1c5310a66 0x1b4a3a2c4fd09fe 0x1d163a287030a12) (w 0x4043a3c0bf01d1 0x19cc27f86628e93 0x13fc286868a8e97 0x1b4c280867a8e9b)))) (q (q (q (w 0x1ccc1a6474d8e9a 0x13f428086848e67 0x1a2c28587028e9f 0x7c1ff474f8e9e) (w 0x10b431a4751869a 0x10cc31b4753884e 0x6aa3a9c7530daa 0x3f42ed475582d6)) (q (w 0xa0432e47578202 0x170c2c44759850a 0x77e08f81df0ae2 0x162616f84750919) (w 0xf123adc20509f1 0xad23aec2db05c6 0x1d7e16d82cd06b6 0x12d40da8023094d))) (q (q (w 0x3aa3b0c1750396 0x1d8e14780fb00fa 0xa723b2c1f903d5 0x11ea3b3c10104de) (w 0xa1c14f4769827e 0x1db6140829e8ed7 0x1a4a3b7c42f0c69 0x31434947718a4e)) (q (w 0x15a42cf47738186 0xd123bac57b0556 0xf8439147778592 0x1de60eb82528e47) (w 0x1dee36185010cf1 0x1df6315850d0c65 0x1dfe33d82330da5 0x1a2a3c0c13f0451))))) (q (q (q (q (w 0x1e0e33f867b079e 0x1e1633f82330dd9 0x47c2c885c50ae5 0x1b1c27f86ec8f0f) (w 0x1e2e29185408f13 0x15dc0f085630b15 0x15de365812c8ac7 0x1a822c5c5950555)) (q (w 0x190a365c69109fe 0x190a3c6c63309fe 0x1e46315878f8a02 0x15a608f85690af5) (w 0x6e22bdc04f0371 0x98c12f821d003e 0xc1c1ff479382e2 0x1e5e141862a8f2b))) (q (q (w 0x1e6621a84290c6d 0x11743cdc46309cd 0x984012825e8f3b 0x1e860bf81b28f3f) (w 0x1bb23d1c17f094d 0x128a3d2c67f0a02 0xb241a547a7889a 0xe9406a80748f53)) (q (w 0x8c1a240d5840e 0x14d436e42078696 0x18ca3a1c7430d3a 0x10cc362476f8ede) (w 0xfe23b7c76f086a 0x4fc0dc47ab860e 0xd2416780290f5b 0x18c23d7c04f0696)))) (q (q (q (w 0x18fa3d8c63d0982 0x15623d9c631097a 0x9dc30547b58a46 0xa1c14286288f6f) (w 0x1bec3c382408f73 0x1acc26086cc8f0f 0x1b1c21686328f77 0x10b431e47998f32)) (q (w 0x111431f47bd8dce 0x111437447bf8c82 0x1f063df842d0dd6 0x1b9203ac1fd00e9) (w 0x13920fec63b085a 0x6d23e1c45d08c6 0x6b23e2c04f02fa 0x12dc26b47c78522))) (q (q (w 0x2d430f47c986b6 0x19ca3e5c69b0c7a 0x1ba23e6c663079e 0x104c36a47cf897e) (w 0x66425347d18c32 0x9dc14e47d38322 0x9c40b582548fab 0x1f660ee82528faf)) (q (w 0x1f6e00d802100ad 0x1f760908127048d 0x1f7e33e81330db5 0x6aa3f0c36b09b5) (w 0x118425c47e38376 0x7e410082608fcb 0x1fa613885428fcf 0x156a3f5c16b035d)))))) (q (q (q (q (q (w 0x42b887ed8b86 0x13c432147ef823e 0xba617480128fe3 0x1e2a3f9c2330e0d) (w 0x156c00047f584e2 0x13c42a0455b8aba 0x1fde27884de8abb 0x10923fcc77f0539)) (q (w 0x6ec14f47fb8732 0x1ffe0dd82a08ffb 0x200611882330c09 0x200e350816b0ce5) (w 0x992402c2330cb5 0xd7c15a48078052 0x106413885409013 0x1142406c5491017))) (q (q (w 0x9c254445188ba 0x1862408c025101f 0x12ac2a148138fea 0x8c2544815894e) (w 0x4cc0d648178042 0x206e11982a09033 0x2076215842d0c61 0x207435b84370c6d)) (q (w 0x207e3a98305103b 0x6d2410c26d0539 0x77410a482382fe 0x19fc216862a904b) (w 0x20a60ee84e0904f 0x18a2415c07d042d 0x18fa416c667085a 0x6d2417c6e9085a)))) (q (q (q (w 0x6d2418c191032a 0x1f841fe483382aa 0x154c2a484988fc3 0x16a62e185a8906b) (w 0x170c2d248378b2a 0x20e618284028b4b 0x20d241dc4ef0a39 0xb0c1e2483582d6)) (q (w 0x20fe1c18402907b 0xd32394c7290285 0x7c1a448418592 0x21161cf82b49087) (w 0x211e190875d0786 0xf0a424c2c30689 0x13c426d484b85ba 0x213e0eb8228909b))) (q (q (w 0xff2428c1210491 0x9c1fe4853863a 0xe0c42bc3f910ab 0x216e01383f890b3) (w 0x8a242ec30b0805 0x1fb42ca47298e52 0x13e23f6c2ab0002 0x110c273485f8412)) (q (w 0x218e0f4822890c3 0x47a432c1e904c9 0x10bc33247758eea 0x117422748678cc6) (w 0x21a616e82ca889f 0x108621082b10845 0xf0a211c0270699 0xe8c272486b8706))))) (q (q (q (q (w 0x21be1c083fd10db 0xd12438c26d0ed9 0x212c1e34873860a 0x201640282169097) (w 0x21d632d803b0b9d 0x100a2b1c563023d 0x7a4276485390a6 0x21e623b845090ef)) (q (w 0x21ee145826f04a5 0x156243ec4fb0ab1 0xb6c23e487f884e 0xc9425c488185ca) (w 0x220e39285588973 0xea61df83bd0751 0xfc2442c2e10029 0xdb43f64887817e))) (q (q (w 0x2dc1f8436d86e2 0x147a1b8c53105e6 0x126214bc43d052e 0x82412f488985e6) (w 0xf4074488b83fe 0xa2c05a80e6911b 0x224616483c6911f 0x224e293840b07e1)) (q (w 0x210a419c8330371 0x13142ac4843804e 0x159c2c985a6912b 0x15622d3c00105ee) (w 0x7a4273489789fa 0x226e1aa833c9133 0xd3c19d489d807a 0x228601e80ea913f)))) (q (q (q (w 0xed2451c03d0e4d 0x22c07348a58116 0xb401548a7851e 0x22ae0c188649153) (w 0x22b609e848b08f5 0x10f2457c3530881 0x102c21e48b187be 0x22d6202843c9167)) (q (w 0x104c13380e10c15 0x14f245bc53d0a7e 0x106421e48b98816 0x18a438c865c9177) (w 0x149c27788b8917b 0x167e2cf82aa917f 0x18a2460c5290ab1 0x132442148a5914a))) (q (q (w 0x230e0c181e904ca 0x18a421980fb1179 0x17b44618667117b 0xe841e18077011e) (w 0x10242d383f29187 0x164c2d6837907de 0x1ec03c80010ace 0xf0c1f085ed117a)) (q (w 0xe3424786450cbe 0x2fc21385350756 0x17b22d3c65d0c52 0x169c03b808f117a) (w 0x13a40f486670656 0x22ca2d3c4d91186 0x12ac45c45ad8202 0x1916333852709de))))))) (q (q (q (q (q (q (w 0x142c314828f1055 0x17b411a81d70cda 0x1914274865b07c2 0x196c1478804846b) (w 0x196c336850b100b 0xf0c03b81d70c52 0x22e61a7843e9057 0x191427482351055)) (q (w 0x8d633285a70ce6 0x12c2e680ff0881 0xd343e6834f0c52 0x219c33382cf068a) (w 0x10c44414235846a 0x13f42d3c4c10a4e 0x19140f488bc8c8b 0x199c27485ed0ce6))) (q (q (w 0xf0403b83a107c2 0x1562322c66d078e 0x14242d3482b8a4e 0x219e3ac85588b4f) (w 0x13a429385a703d2 0x10c428484c1117e 0x191433386630956 0x199411a8661059a)) (q (w 0x9c412942358cda 0x19743ac85290b4f 0x182c05881d70192 0xfe41d184e9018a) (w 0xb3211ac2350806 0x22da322c3c10612 0x220e00e80270a4e 0xe9c27784ab0cca)))) (q (q (q (w 0xc2c24d84e50746 0x42c21e4235846a 0x21ee05f887a8937 0x197245bc34f0875) (w 0x40414e48bd9182 0x230e45681ea917f 0x11340c98183025a 0x231444184a8918b)) (q (w 0x13dc277866b0956 0x139427683a3074e 0xe9e3328235089a 0xe8c1d3885b10dd) (w 0x8d611a844d09ca 0xd121d3c2cd0781 0x3fc21f485b859e 0x231625982b49107))) (q (q (w 0x88a11ac66b046a 0x48c0a148c78286 0x7fc27c48c98446 0x1134465c4e509da) (w 0x233e05f83ee919b 0xec2468c2cd0789 0x109c45b48d3857a 0x234c33048d58816)) (q (w 0x1f3446a885b90b6 0xad41bf86630a12 0x8d41b5866b0966 0x234e33384270cda) (w 0xfb246bc1e90eb1 0x234c17785270816 0x199c11a836b084e 0xc8c3e6885a91a7))))) (q (q (q (q (w 0xad42848429063e 0x19941c183810cc6 0xdac335866711a6 0x156242dc66d046a) (w 0x170c2ca48d38866 0x89a2cac2ab0b62 0x40431448d982ba 0x237609e847a91b7)) (q (w 0x11e22ccc5990555 0x1c6c25448df8596 0x238e22688e18612 0x794165814108fd) (w 0x113446f848b025a 0x199c3e688d491cb 0x199427388e511c6 0xad41c0837f0736))) (q (q (w 0x8d433584b50966 0x20aa11ac85b089a 0x2fc12b485b884e 0x238e012885291ab) (w 0x234a2cec59d0555 0x60c25348d38a4e 0x1d6c46484f891cb 0x129a473c1e909d2)) (q (w 0x23ae1ad88e98e36 0x19ac15a823505f6 0x21fe260887e91db 0x21fc39288e70eb1) (w 0x149c33388ed0cc2 0x19ac336867309fa 0x239e1e4843c90ff 0xbfc11a88e3094d)))) (q (q (q (w 0x21fc332866b056a 0x20de41b82aa90ff 0x100a46bc8d70e49 0x9420148e38192) (w 0x100c12d88bc91db 0x14d444348bd894e 0x17342058882910f 0x129c0b382508b9b)) (q (w 0x17b408588b29107 0x1f342d6862891df 0xa425045ad8cce 0x18a2479c4a311e3) (w 0x19b427e808f100a 0xf7c21d480580ee 0xd241a788050bda 0xf0c32284a70042))) (q (q (w 0x199c3398235074e 0x23ba322c4e903ae 0x19ac32283c90e46 0x199c205887f0562) (w 0xd8c2e646458b5a 0x129c0108349069e 0xe841d383090c52 0x21fc11a86670c8a)) (q (w 0xc2c45e45ad8b5a 0x173633284fd0982 0x151c12d88830cb9 0x129c45e84030f6e) (w 0x198439683050836 0x13a40eb88d70b9a 0x19cc27e887f046a 0x96e2d686650cda)))))) (q (q (q (q (q (w 0x404246873b09ad 0x9fc3148121032a 0x127c32e825f018e 0x17342ac84ed0a52) (w 0x19cc27e82350cd6 0x19943dc866d0982 0x198433387cd0b5a 0xe8c1fc83fd0e5a)) (q (w 0x199443f825b09ee 0x1cb41d345cd8b5a 0x1cee18583f88c8b 0x96c1d083a30c89) (w 0x21fc2d686650b9a 0x75c128425b905a 0x173616483c08b5b 0x19163d3844d11e1))) (q (q (w 0xa7212dc23504b6 0x56400a47b7847e 0x162622f8588802b 0x13e23adc4630eb5) (w 0x117c24644f988c6 0x20161d1885e891b 0x121a0b6c11702d9 0xa9417b448788ae)) (q (w 0xbd615282f485ef 0x7820b7c11702dd 0x45409a41e18232 0x116622c84b0826b) (w 0xdda1bdc2a706f5 0xa9c1bc4377854e 0x4de08a813686f3 0x1122160c2a30581)))) (q (q (q (w 0x46c22344498236 0x112e08d844a888f 0x1c62258c42d0ec5 0x109c44947638866) (w 0x1d26216874890bf 0x1e1a0efc11903bd 0x14a43eb47878cb2 0x1d9e14387668faf)) (q (w 0xed243fc28f042d 0x10ac22048838852 0x223621b888c9127 0xdb245ec4271165) (w 0x10b4073436d854e 0x15962b2800091af 0x22b3c5670001 0x1584000455f8abe))) (q (q (w 0x15862b8811e8003 0x47a2b8c573023d 0x15e408f45738aea 0x15d62cb82aa823f) (w 0x16c2155c59b0555 0x170c2d045798b86 0x15f62e1857c8b2f 0x15c22c0c5c30b01)) (q (w 0x17142ba45718b8a 0x157e2e0855e8aeb 0x16622b9c5c10ae5 0x16fc2bf45998b82) (w 0x62df80008aff 0x15b2155c5bf0555 0x16bc2b7456d8b5e 0x15962d785648adf))))) (q (q (q (q (w 0x163a2cdc5af0b39 0x164c2b3458f8b26 0x112615484488acf 0x112a223c2a9088d) (w 0x1154224444b8552 0x111e22a84468893 0x114a225c4550895 0x56c2c4445388ba)) (q (w 0x164e23188048b13 0x229a2cec5010e55 0xa2c3a445a1886a 0x16c614487d68b5f) (w 0x22322dfc433110d 0xadc1a245c181fe 0x171625d85588b87 0x156210fc21f0ec9))) (q (q (w 0xbcc1f6472b8a62 0x120c24287748e93 0x1f5e137876c8ecb 0x15622c6c5650b19) (w 0xe6443648058a4a 0x139c1cd84ec90db 0x23be045887e910f 0x1562395c4bd0e55)) (q (w 0x3a431448f1897a 0x23de3a5855891eb 0xdc247cc2750ad1 0x7a43cf48fb8826) (w 0x23fe1b584e891fb 0x2182480c5010ab1 0x22c075486183ae 0x241622184da9207)))) (q (q (q (w 0x14f23fac7f50cb9 0x241e1f684db0926 0xeca484c0b907dd 0x1502485c3d500fe) (w 0x13c4296841304ee 0x243e03b83c4921b 0x16f239fc1d70e7d 0x16f60c684590b36)) (q (w 0x1562488c36b0761 0x148c43e49138a56 0x245e0f78222922b 0x156248cc0130155) (w 0xc1c1a4491b8a5e 0x12f4179833a923b 0x24861b784da923f 0x168e2b385a30581))) (q (q (w 0xbbc491c0b107fd 0x249e05885a0924b 0x19ba494c36b0785 0x14b41f6492b91e2) (w 0x19bc1b58748925b 0x54e0a98486925f 0x47a498c36b07d9 0x1162499c29d0472)) (q (w 0x63629e878b031a 0x14f43c583510b79 0x19a446d84f1087e 0x19cc1eb83db0cbe) (w 0xb1c244847888b3 0x13ec4788458926b 0xa5c3c544598ce6 0x19cc22c84fb09e2)))))))) (q (q (q (q (q (q (q (w 0x116622184dc852f 0x63249bc36b07dd 0x10f20c6c5990b76 0x102c14b459991b6) (w 0x16ee2268934852f 0x8d2036c06d06f1 0x12ac29e49398b76 0x217c03683ec9277)) (q (w 0x112c196871080db 0x166c2d585b300da 0x10fc28a83510556 0x24e433684c10a7a) (w 0x19c432f86690956 0xf3c1eb88f10cde 0x1ffc26b45b387b6 0xcb438884810a32))) (q (q (w 0x113418184a0865b 0xad442d84c10cda 0x19c4335825b06fe 0xc0e2d988f10cde) (w 0xaac2d5832d00d9 0x130421f834f06a2 0x16ec479866d0886 0x23c433785b30606)) (q (w 0xf6c338865f0cd2 0x24ba036c3d7079e 0x23c49d83c30c8a 0x1404287866d0cb6) (w 0x17b446d806d09fa 0x19cc1e487cd07be 0x1b62cc82970ce2 0x1b214bc44d0941)))) (q (q (q (w 0xb1c1e2406d8816 0xcb604783c48607 0x534001820f0269 0xb6419f846f0a42) (w 0x15fc15583530906 0x4d6260865f0cd2 0x4d42d5887d06f5 0xc54189833a826b)) (q (w 0xed41c88069026a 0x19cc26082bd0762 0x1f343a5866300da 0xed4034837a826b) (w 0x1224390414d8762 0x244446542ab846a 0x8d415582af056e 0x1f343a586630cd6))) (q (q (w 0x191425e866f089a 0x147a155c4bd0cde 0x15d42db851b02a6 0xec41b5873a82a7) (w 0xb6415c815285b3 0x198c202865f0cd2 0x13c420b87cd0e96 0x199415586730ce2)) (q (w 0x19b447b84bd0cde 0x4d620a806d026a 0x75c10682250cb5 0x54e115807709be) (w 0x137426d806f06ed 0x12cc17f84a080df 0xaae06283fe841b 0x12f433782d98616))))) (q (q (q (q (w 0x199420c860b0ab2 0x19c427d806d080a 0x19cc202813510b2 0x109209ac06d0cca) (w 0x1502189c83f018a 0x4d42cc437784de 0x3243fa860a86f7 0x13c41858403018a)) (q (w 0xad448289348723 0xdac1be818d061e 0x19a4335848f0722 0x19941eb83db0cbe) (w 0x636338892b09e2 0x14f4255830b0941 0x20dc037430f89e2 0xc3c3378445095a))) (q (q (w 0x63433684510a7a 0x197c334867109e2 0xf5c1e783db0cca 0xab41578312831b) (w 0xc3e1c1825b0616 0x4d40c688591256 0xdec03686650f9a 0x31441f41358ce6)) (q (w 0x19c4047886a831b 0x4d428084fb0cb6 0xf243e683df0bda 0x19cc036866506f6) (w 0x32418583fe80db 0x1b42918670826b 0x59600781648627 0x11341bdc1830951)))) (q (q (q (w 0xc4c294865d0616 0xb7c23d439180da 0x201c1ff446f88fe 0xe44292866e895b) (w 0x14a432e439180da 0x96c15784f88a33 0x13a4227849f1116 0x196a24fc1e910ee)) (q (w 0x18a407a849f114e 0xfe405880c70c16 0xc4c1c8851907fa 0x232224fc06d0cc6) (w 0x98228cc4f90eb6 0x13a42128593018e 0x96c0f482ad055e 0x1494294866f0cba))) (q (q (w 0x196c15e88a48aeb 0x1f341c8866d0aea 0x127c18985450cc6 0x82427c449f80da) (w 0xaf4488849e8aeb 0x1b42a283910cda 0x19921c8c7cd0cc6 0x1b41c8849f8a4e)) (q (w 0x98c0fd81ec8723 0x19ba2d9c2650aff 0x14bc295865d026a 0xe4442c806d0ce2) (w 0x1494187866e8b6f 0x17b60148262861f 0x1b42db830f0625 0x1b6036849f0722)))))) (q (q (q (q (q (w 0x60c187c0c304c5 0xe4628b85408627 0x215a036c06d0ccd 0x7a4111449f870e) (w 0x197620c843e8b6f 0xad2334c22b0539 0x5b2388c41d0836 0x11ea0b6c5730b06)) (q (w 0x7e40f745738282 0x1cc22c1c229044e 0x2141db4731872e 0x12cc250437386e6) (w 0xe7c190870c8e77 0x1d2e05a82548e1b 0x235a3fac00f0159 0xc8415a47ff80ee))) (q (q (w 0x217e2028922906f 0x112a43ec1e904c1 0xe1427248a58b2a 0x231e0f488c6914f) (w 0x23de22585790ac1 0xec41f682ef0b85 0x241616484788b87 0x23d2491c36f0761)) (q (w 0xec41b584030162 0xd141a482b7006e 0x199c1e4859891eb 0x71c2b885869257) (w 0x161e025834c838f 0xbde2c585a505ed 0xe6e1d1839b0e59 0x1dda497c52b0b89)))) (q (q (q (w 0x24ee16489398e6e 0xffa49ec20904c1 0x34160493f8e22 0x170a160c3b30762) (w 0x24ec33045c386de 0x250646d88b900da 0x238239dc2fb0e75 0x236c4a084511172)) (q (w 0x22e6333806d0cc2 0xffa2e1c52d0b85 0x1f342cc49419086 0x22e633388b90b33) (w 0x24ea3c5c4f10f15 0x147a267c905099e 0xdbc27883b302a6 0x54e337852b09f6))) (q (q (w 0x198418388db11e9 0x54c33284fb00da 0x133c33187cd116e 0x19cc333806d0cc2) (w 0x54e33888b908a6 0x19b2267c3070689 0x19bc29581530b8a 0x19c433984fb1172)) (q (w 0x1214098846c82a7 0x77e0f981de8263 0x2112295c2c304b5 0x12c48e47cd863a) (w 0x22e649483ee916f 0x12c46dc3090691 0x14ae29583c091eb 0x202248ec2fb0689))))) (q (q (q (q (w 0x23ac15a494386b6 0x14ac1bf866b046a 0x14ae1af8848846b 0x19be33785250b89) (w 0x19ac15a837f04b5 0x2126045876284b7 0x173449d837f1285 0x81a335c66b11d7)) (q (w 0xbec12d49458586 0xd7c4a24235846a 0x13f4337823504b7 0x1b4330866b0cda) (w 0x54c333892b0b32 0x75c27041538ce6 0x10140628794846b 0x102c33284190c16))) (q (q (w 0x1b4330866702a6 0x54e0aa814080db 0xeca2ccc3070e1d 0x75c111466186de) (w 0x19ae05b888c8ccf 0x1502336c36f1259 0x10a421e466f8832 0x18aa214c67b0f06)) (q (w 0x132c0da470f8202 0x22d41ff4795894e 0x1a1c25e8678916b 0x1d34164874e9257) (w 0x251e0be8262925b 0x19f24a4c1670355 0x252e202840b07fe 0x10fa4a6c23f0d15)))) (q (q (q (w 0x5fc132494f881a 0x254e1ef88bc92a3 0x9924aac44d0951 0x1c3c21f49578306) (w 0x252c4acc62b085a 0x30c13382630052 0x9bc33a82770c1a 0x19e402281aa92b7)) (q (w 0xa1c4ad834f0692 0x12fc01081670c56 0xc4c343817d0cb6 0x30c13382630052) (w 0x9bc33a82770c1a 0x43c45885ee92b7 0x18ac216834f00ba 0x7042e7843f0d16))) (q (q (w 0x196c4a5895b0376 0x84014801b02fa 0x183433a80c304c6 0x1c3c133827704de) (w 0xd224adc62b085a 0x173c4aec04b06c6 0x13c1a4495f8382 0x14a4143874a92c3)) (q (w 0xbac3f284d68e97 0x18340878015055a 0x17402d86750e96 0x6c0be81730302) (w 0x7440da81b702ce 0x19e41aa85cf0092 0xd3c4ad862b12c2 0x2c3f7401592b2))))))) (q (q (q (q (q (q (w 0x3a4075823900ca 0x6fc0de829d035e 0xbae21682870356 0x1504294852502dd) (w 0xa7a08ec11d09ea 0x1daa3a5c287037e 0x4743a5811f030a 0xbac1eb859b0b0a)) (q (w 0xd4426280450d16 0x5432d895906a6 0x18ac387895b1296 0x10f433b86470d02) (w 0x252c315842d0e1e 0x19e44af829e8e97 0x252c00a865b0e96 0x256c315870f050e))) (q (q (w 0x252e49685588e97 0x7042e783630696 0x1a1c29284bf0ed6 0x10b438782870612) (w 0x257e011895b0c56 0x15942c2811d023d 0x3ac1a080b3001a 0x174087860d01d2)) (q (w 0x1edc175834f0bde 0x1a04323867712b2 0x256c216870f050e 0x131400e802305de) (w 0x18ac4af8679008a 0x173c0df81bd0376 0x24ca059c68b0382 0x1a2c05984150b36)))) (q (q (q (w 0x191c33b81bd037e 0x18ac38782870d02 0x1c3c143829f12b6 0x252a059c95b0c56) (w 0x1a1c1038525097e 0x256208ec30906c6 0x173c08e867906a2 0xa1c20b829f0382)) (q (w 0x256c315842d0e1e 0x256416a843c823b 0xbae315842d0e1e 0xd4c33d83cd1125) (w 0x215c33c82b506fa 0x102c33e83070602 0x2cc16882eb080a 0x2ce3878683023a))) (q (q (w 0x47613d82790259 0x2cc32d87fd0369 0xa1c3a580230052 0x2ce4ad870f0c56) (w 0x102c30680c50cf9 0x11407442eb8832 0xd3c32d83490cf2 0x9c1758959002a)) (q (w 0xa1c05980b1003e 0x56315842d0e1e 0xa72059c0bb0acd 0x1582175c23904e6) (w 0x15922c2c1bd037e 0x8dc14e474b817a 0x6fc08f493384d2 0x140c48d494b837a))))) (q (q (q (q (w 0x98c0fd82649237 0x256e341812c92b3 0x13920a9c1b102a5 0x19fa0d8c3a1072e) (w 0x7440da4015802a 0x258e0bf826292bf 0x6d24b2c1c10fad 0x11340d84967899a)) (q (w 0x25a6027834c8363 0x25ae41981450371 0x6da43cc4d910f1 0x4ec23d496d83a2) (w 0x224e1aa889292df 0x125a4b8c15b0289 0x154428f42f185e2 0x25d609d81b292e7))) (q (q (w 0xfc2330c5050cc1 0x10cc074497785e6 0x7c2014979816e 0xd0c3cc8753077e) (w 0x29c124497b903a 0x44413f81210026 0x7e403a81ef04c6 0x4cc41382270452)) (q (w 0x20b41cc87110772 0x13c41f83ff0806 0x7f4010804b003e 0xd0c161812f0ea6) (w 0x1e6440e82c90f7a 0x7c1a6407592f6 0xd0e40e87990592 0xff2413c4030ea5)))) (q (q (q (w 0xfea4bdc2b5073e 0xd141a6870d003e 0x20740fe897d860e 0x25fe3cc83c10ea6) (w 0x21b432087f11019 0x324190862d056a 0x1c4430388271086 0x113c31b875303fa)) (q (w 0x20744bf82c308ca 0x1d4c40e87ab0f32 0x203640e8753060e 0x11c2413c7f109b5) (w 0x153c413407580ea 0x1f04320836b0a92 0x1e643a9880d0706 0x209e19188e0901b))) (q (q (w 0x1e640fe82c3056a 0x260640f881d0942 0xc8c4c1c52b0569 0x1144250898110e6) (w 0x1e640fe838306fa 0x260640f8753103a 0x1cb4439870d0781 0x18b425587e890e7)) (q (w 0x152401280c9094e 0x181c40f8403080a 0x1e6443982c30e22 0x7f43a9881d0e5a) (w 0x1fa6232880d1302 0x7f4406c97d0b99 0xc1c3a948738592 0xc844c14985903a)))))) (q (q (q (q (q (w 0xd0c0fe877707fe 0x18f43cc89850ea6 0x20321a1c81d0fd2 0x18f4164834306fa) (w 0x20743cc81fd0fd2 0x21cc3cc43438ea6 0x210a3f4c753103a 0x214c1fc880d8642)) (q (w 0x1d4c40e887385f2 0x3242d386949307 0x13a4058861903ae 0x1cb41cd883f0836) (w 0x1d4c2a48557103e 0x25fc1618983056a 0x10b40fe8799103a 0x21b43d5439b8686))) (q (q (w 0x260c15a839b089e 0xb0c3f4875303fa 0xe6e3cc881d12fe 0x1d4c202841b1025) (w 0x169e2788343085a 0x169441682f51069 0x120c097858b0372 0x153c2a9846b08e2)) (q (w 0x1d4c1f4881d0656 0xd0c21686e30d52 0x9c42a0853f0632 0x7c01280c50c32) (w 0x1bb427885a707f6 0x1f0418388e30d2a 0x1ef43a98549105e 0x20744bf82b70fd2)))) (q (q (q (w 0xd0c216839b0dd6 0x23b425442f5871a 0x11443a982f5103e 0xad217ac7e90736) (w 0x25fc16182f510e6 0x1e643a9881d03fa 0xad41ad881c85eb 0x1d4c3cc82f506fa)) (q (w 0x1d4c40e894103fa 0xc6416187508633 0xc1c3a98799103a 0x1d218cc753103a) (w 0x1f041a28349056e 0x154c3bb87bd1302 0x1e641c1881d0a9e 0x1d4c17a831907ea))) (q (q (w 0xc64190880880eb 0x1d4c3cc82f506fa 0x1d640e807503fa 0x6540fec1fb04fd) (w 0xffc1cc883685eb 0xd0e16d83198806 0x13b427281ff03d5 0xd2c39883c4871b)) (q (w 0xf0c16e82cc8737 0xe0c276446b878e 0x13940ff84ec8a93 0x61c3f741ff8706) (w 0x7fc0f584ec830f 0x5f42d9454f8706 0x169e429897a8b4b 0x502398c13f044d))))) (q (q (q (q (w 0x50623c847f02b6 0x4160e0810510e1 0x11c23a8c2c908fd 0xd0c1a44753856e) (w 0xb240a04343869a 0x55c0f782248f33 0x50e2c181430246 0x11c20f7c4c9094d)) (q (w 0x241437847bd8886 0x22423e0c45d08be 0xe6e16488410736 0xee61cb83b90e65) (w 0xf1223ec2c908f9 0x1f5a16fc2e705be 0x5ac12847e98376 0xf0c16385a68fdf))) (q (q (w 0xf243a045a7878e 0x204e1e483c49013 0xffa3aec75d1289 0x207647183870732) (w 0x6a4128812f0ccd 0x207e1cc83868ccf 0x213a416c1330dcd 0x66c096482f825e)) (q (w 0x128c18f84a8906b 0xfc02285ca906f 0x18c401d85d4909f 0x114075484f909e) (w 0x20b6416867e90e3 0x21ce045850d0765 0x184a476c2770c31 0x25163478631016a)))) (q (q (q (w 0x4b24bdc4b50945 0x1a64096497f8df2 0x260e00f81b49303 0x4b40b8898584c6) (w 0xa1c3cb49878c76 0x26263c586408f2f 0x18b24c5c1950f25 0x4b23c9c2810f26)) (q (w 0x221c3ad498d8c76 0x10643c5475b89ce 0x26460a281b2931f 0x11ea4c9c355087d) (w 0x80412f4995889a 0x5740ab81b2932f 0x266e1cc83849333 0x26760b8883104c5))) (q (q (w 0x22924cbc1f9132d 0xf7c2f344838906 0xf7c2fc48a58c4a 0xb7c246499f8dc2) (w 0x1a54206860e85bf 0x268e205878a9343 0x269620584190c2d 0x10f24d3c4f10d81)) (q (w 0xaf433c49a9934a 0x26b6011883e9357 0x23fa4d7c17f0951 0x26943e848ff89de) (w 0x26c604883c28fa3 0x26ce0be80490369 0x26d60e781cb1319 0x65c0908127130d))))))))) (q (q (q (q (q (q (q (q (w 0x6544c149878332 0x7a44dbc25f04ca 0x1b409f863c9373 0x154c2aa84bf0976) (w 0x26ee0ba897a8aa7 0x6da1b4c2b106d1 0x5740ab89990042 0x74c0ea898c937b)) (q (w 0x270601b81b4937f 0x126a484c5351211 0x1efc26e449b80ea 0x27162e2863e9387) (w 0xff21b3c3670569 0x102c31a49c7818e 0x272e1ad891c9393 0xb9e17382dd0e41))) (q (q (w 0xc2414b844d104d 0x18dc1e783b0904f 0x18cc1b583810ede 0x60c461898c8edf) (w 0x113414b84a90326 0x273624584d69187 0x139427b83091185 0x209c15a88870ede)) (q (w 0xb2416286430f1a 0x1dbe15b844d0c76 0xb1c465830b0709 0x209e226863b055e) (w 0x273e226897b1319 0x1e4431487251129 0x122c23d813d0276 0x139427b8527139e)))) (q (q (q (w 0x18d421882cb06fe 0x20dc41382b50616 0x18c4226863b0052 0x13dc46148278ede) (w 0x1134443837f09ca 0x1dbc31d82cb118a 0x16a44ac827052e 0x6bc0d4884f0376)) (q (w 0x6c3148759098a 0x18c440b81810306 0xb6c41384a902ce 0x11bc097876f05c2) (w 0xad200dc44d112a 0x79444384b30912 0x5ec14b8141131a 0x56c31d80290302))) (q (q (w 0x6c390844d08fe 0x5060ce814082b7 0x128c00d84c70e41 0xd2200dc44d02b6) (w 0x14a4316415b860a 0xf3c1ea85fa82f7 0x18141e886ec87ab 0xf7c2fb43d187aa)) (q (w 0xdac27643d58d8e 0xf441ea86d28c53 0xf5601081b287a3 0x6da3b7c08f0c65) (w 0x6c32043d587aa 0x6d244ac63d104f 0x230e421802509aa 0x231620283fd0fa1))))) (q (q (q (q (w 0x1d5c2e5810d0c6d 0x273e19184a68eaf 0x274613880b504a5 0x1d524e9c0450cf1) (w 0x41c14f4755897e 0x118425c49d584da 0x21ce21a88728973 0xdc2330c42f0cc1)) (q (w 0x10c447d43718862 0x10ce219874691f7 0x4c21b9c43506e5 0x141449141318a02) (w 0x248e14089328e8f 0x232a481c4351205 0xa9417b47c38f86 0x232e08388ba85ef))) (q (q (w 0xfb221ac4351215 0x109c21f490b885e 0x275e14281aa9267 0x199a3b2c4570ec9) (w 0x109c21e42898512 0xa2e14584328ccf 0x1d1a1b9c50506e5 0xa3c4814433885e)) (q (w 0x276625e88888e8f 0x10d2395c4310e55 0x42c3db443589fe 0x24be281892e93b7) (w 0x170a336c42f0cd9 0x1414489442f885e 0x221c27c84e68b87 0x244e20283fc89f3)))) (q (q (q (w 0xd0a4eec2cb0e41 0x11d44b849df860a 0x17241aa861293c3 0x2796138878a93c7) (w 0x8924f3c1810369 0x944c149e983f6 0x27b6271845093d7 0xd824f7c6fd0259)) (q (w 0x13c436849f18612 0x5d60ba81b293e7 0xd2a18fc31f0fc9 0x8922c4c1b70b12) (w 0x1dbc2f447e5811e 0x27d60f4875a8edf 0x16dc27c813d089d 0x13c437c49f783d2))) (q (q (w 0x4b24fcc12d0dfa 0x78c09649fb88ba 0x27fe0bf898493fb 0x159a500c38309c9) (w 0xc2c4714a0380f6 0x281e3f884de940b 0x994131827b13f9 0x9e40f1825c9413)) (q (w 0x114401187ac9417 0x261c3d184a31372 0x1e8e140862d02fe 0xa04316817d0f71) (w 0xf1c16e8844930f 0x7c13248458786 0x1ee40b882810c5a 0x6cc10e82810c5a)))))) (q (q (q (q (q (w 0x26340b881951062 0x1ee4140862d0402 0x8743c987b8843b 0x18b40be825e8f27) (w 0x1eb24dcc7b90502 0x27f44dc4a0d803e 0x18b431d821d0f26 0x261c0d9421d8502)) (q (w 0x8743dc815d02ae 0x26d40d9421d8f2e 0x26e60618a0a8f27 0x282e14080c30c59) (w 0x222c4c4893709d1 0x152c20989b7131a 0x2c413386430aae 0x32431a8a0b0c0e))) (q (q (w 0x4e4140862d04ca 0x8743cb82230f72 0x155e04785e8843b 0x1e5c10e81e30f25) (w 0x270a3c9c2810c5a 0x4fc4fe863d0f46 0x18ec3f887930272 0x19040eb85510a96)) (q (w 0x18b43cb821d03d2 0x97c10ec7b90502 0x98a3c9c2810c5a 0x874140862d101e) (w 0x11443c981d71386 0x19042a8854b08ca 0x18b43cb821d0e7a 0x28343cb47938502)))) (q (q (q (w 0x1e4c31e82630f72 0x1fc410e82810c5a 0x1e5c10e873d0c82 0x88a10ec2810c5a) (w 0x261c10e4793827e 0x1e8e1b58912843b 0x894113813d13f9 0xfbc47f8540901f)) (q (w 0x244e15e863091ff 0x24de320801b0c7d 0x27ea4c3c5230a4a 0x22624c4c9971332) (w 0xa441f493d927a 0xfd41e04999804a 0x282e37a812c9387 0x19e2506c6bb0259))) (q (q (w 0x952507c6bd0266 0x12fc37f4a118502 0x1d640364a138986 0x285e05a8616942b) (w 0x1fba3aac2810ea9 0x12fc24b47ef8502 0x1f6224bc53302d6 0xd9415a47d98a5e)) (q (w 0x285e05f8a169433 0x1c022dfc2f30b7d 0x1f42fb4a1b8a16 0x22c42f845f78116) (w 0x180a50ec0750d2a 0x287e03a86eb1162 0x209614085071049 0x2e605c80bf0c0d))))) (q (q (q (q (w 0x19ea510c0b70c1d 0x17de2fb85ef00fe 0x3de07b80fb0bb5 0x4b2511c6e50259) (w 0x22c43004a258de2 0x214c42283fc9163 0xb8c38548538706 0x10dc1a04a2785b6)) (q (w 0x230614088c09453 0x94a515c08b0431 0x27b413242538502 0x238c06481830952) (w 0x27b429286e893db 0x28b6294869508ca 0x28b4517c5270da9 0x1b5418586e8945b))) (q (q (w 0x28b651685270a4a 0x167423684ef10c1 0xd8c26b446d8a3a 0x28c607c829c90c3) (w 0x1ada519c4cb0945 0x1143e34a35808a 0xec39347c7898a 0x28e6143821c946f)) (q (w 0x20d251dc2810ab1 0x1afa41ac021002e 0x13a251ec4c5097e 0x49c4284a3f83d2) (w 0x290629a83f090a3 0xa2a521c40501bd 0x232427c4a45806e 0x128436748c98eb6)))) (q (q (q (w 0xbbc22184ab0926 0x15a427a851c8927 0x291e26c844b0b6a 0x1b2452389f30a39) (w 0x15a2523c6d30c9a 0x148c22585b505d6 0x227c3594a498a7a 0x12ac249886109ae)) (q (w 0x1b2431981011492 0x124e36380750c9a 0x105c21c82eb0ec9 0x1a9428a849307ae) (w 0x120436386d30c9a 0x13d428f446988d2 0x245422585b50ad2 0x1b243bf8a4708d2))) (q (q (w 0x1b4c23287450c9a 0x11a614284c300ea 0x1b4434881e91191 0x18ca249c5230a52) (w 0x227e36385158202 0x15e428d84f10895 0x15623b2c5610eca 0x7042eb84690926)) (q (w 0x130c14281bf037a 0x11943a28443033a 0x2182234c1bb00ea 0x6d41a48589093a) (w 0x1a4224ec363009a 0x9bc27789f31132 0x18cc080829d0a3a 0x139c4f945898d8e))))))) (q (q (q (q (q (q (w 0x167428e81d709de 0x21842c4867a90c3 0x1d142428149047a 0x23da2c4c6d308ca) (w 0x1a42430c4f109ea 0x2326133826f13fe 0x15042a1818b10c1 0x291e0c5853e91ef)) (q (w 0xbac14e811f0a2e 0x23dc20b84390b36 0x12a208fc3db07ae 0x1a440bf84398616) (w 0x145e29385290d8a 0x1b243528589023d 0x232436386d30c9a 0x6ec23486630a2e))) (q (q (w 0x47e51c84430d9e 0x1d14242823d0a41 0x166a2c4c6d308ca 0x218428d4a49882a) (w 0x119c24e85d70386 0x1d1432686c90f76 0x16240dd86d308ca 0x119e36784690cc6)) (q (w 0x120e29089150905 0x1acc22583530b29 0x175c29f849d09e2 0x1d9422081c30316) (w 0x105424182390532 0x162423388f7082e 0x1d1432686c90d4a 0x1b1c03a86d308ca)))) (q (q (q (w 0x11a433185171192 0x28e422186cf0376 0x4343eb411f823e 0x7440bf85d70d22) (w 0x145414f418b9466 0x110c0c586c71192 0x62e08f86c70d9e 0x14720e1c0750ab1)) (q (w 0x8f40e1829b0a6e 0x1b4c2328745090a 0x62c33184c3023e 0x11a613988f888cf) (w 0x112c3bf85b50536 0x193436485230926 0x62c08f84650886 0x227c14f411f88ce))) (q (q (w 0x130c08f855888cf 0x11943a2818b0cc6 0x185208fca3900ea 0x22644f9418b8626) (w 0x1454150448389de 0x124e1378466890b 0x24f444380c90709 0x1a440f4887709f2)) (q (w 0x12143bf8493093b 0x1d1440245178d8e 0x119408f84bb00ea 0x14543eb411f9472) (w 0x162647e86908a43 0x165620b84150b3d 0x1b123b2c17d1309 0xf6c45748778816))))) (q (q (q (q (w 0x23de20b8a48913f 0x23e629f84ab11e5 0x6a2524c5210d8d 0x2924348416982d2) (w 0x99c13b818a9493 0x292428a829f0317 0xf52524c6cf0d8e 0xa743bf8a4b827e)) (q (w 0x198c3638515149b 0x292413781bb0d9a 0x218447c4a4f823e 0x1b4c52781bf037a) (w 0x1934364852904de 0x218652486cf0886 0x6cc14e813f0efd 0x1614331817f1192))) (q (q (w 0x1b1c369851505d6 0x193436488610d22 0x111c2bc86cf0d9a 0x111e52481bb023e) (w 0x1b32430c4d9122d 0x14543fc811f1496 0x11242bc85850cc6 0x193436484f109ea)) (q (w 0x13d60dd86d3023e 0xa7411587930efd 0x12442ac47f98a2a 0x1d422385250a7e) (w 0x9bc363852109ea 0x12fc2ac44918d22 0x1dfc52584f58cc6 0x145414f829d0376)))) (q (q (q (w 0x47c36680750d8e 0x292a290c4470a4a 0x110c464c76909a2 0x4da47cc11f0d9a) (w 0x1e0d481ab000e 0x98c29e80c710ed 0x12fc0038167092a 0x15842be88f90cc6)) (q (w 0x1dfc119823d0906 0x193436486c7090a 0x185436985250886 0x99c139827504ee) (w 0x47c22384910a42 0x4de245896e800f 0x6ec03a876509e9 0x12442908267000e))) (q (q (w 0xa22003c4470a4a 0x1534292829b0456 0x13e20d4c16b04de 0x6a42c281f10b5a) (w 0x1934364826f02d6 0x15e422385250886 0x23e4331811f0892 0x1d3436984fb0da2)) (q (w 0x13ec368849d000e 0x110c00386d30e9a 0x19e03381e0800f 0x26da003ca39000d) (w 0x222c27c411f82fa 0x4fc0c0857a8353 0xa26026815a847b 0x7a414f82670f3d)))))) (q (q (q (q (q (w 0x13ec22686d08537 0xd2a223c6d30e8a 0xa6c3bf4449806e 0x205c4f3429b8542) (w 0x124613387648907 0x8ac3bf813f0b6d 0x1276525874c892b 0x604290c04f0369)) (q (w 0x15f618589ec8af7 0x124c34885150535 0x60c12f429b8d8e 0xa7c13384dd03ae) (w 0x148c36989f3000e 0x1a4428a829b0da2 0x1a4214dc6c70926 0x113c28b44938926))) (q (q (w 0x125424245178536 0x13d428b84930d8e 0xa6c367852500ea 0x13c4618264890b) (w 0x13740eb817d0a2f 0x124c3678525000e 0x121436989f30da2 0x23c435944858536)) (q (w 0x1b3c2928075090a 0x1b3c29284f50536 0x1b3a14dc0750536 0x1eea242c1bb0af6) (w 0xa743bf84851496 0x9bc249c29b0376 0x1b3227ac6c70a2a 0x6ec27a84bb149a)))) (q (q (q (w 0x1b1c28a826f0536 0x1a4429480750ab2 0x16b61b188e089eb 0x1b3c36686b3089a) (w 0x175c25f84c3098a 0x15643b2c6630382 0x13d4348852900ea 0x16a42c2477f8536)) (q (w 0x105426e806f03b6 0x1b444f9878b0816 0x9bc27a86630efe 0x193436486910a52) (w 0xa6c36986c7000e 0x1eec226848280df 0xa6c0dd86cf0af6 0x1b3424a829c83b7))) (q (q (w 0x1bc28a81db0976 0x6ec3b284910d8e 0x12a20edc06f0536 0x2814185826509c6) (w 0x70c29386c50192 0x76c03786cf0306 0x76e0ed8075100a 0x124636385150925)) (q (w 0x1acc249c36311e9 0x198c0e084c50bae 0x1564367829b0922 0x76c368852300ea) (w 0x12440c5806e8923 0x1f14331418b8d9e 0x156425e84bf0d66 0x76c36885230316))))) (q (q (q (q (w 0x1d414d81bb00de 0x62e288829c80df 0x1bc36986c70a2a 0x7042d685d683b7) (w 0x1b3c22384850cc6 0x1fe214dca4900de 0x26ec09b857703ca 0x1b443a2874d0d8e)) (q (w 0x1bc22386d309f6 0x12162a28540826f 0xb4447984c711bd 0x1214175894b11ee) (w 0x76c14d81370cc6 0x1a9436784471492 0x14543a2864d0d92 0x4de369806f0d8e))) (q (q (w 0x1d120c5c18b0909 0x1bc23381bb093a 0x954492849883b7 0x1a440ed866302d6) (w 0x4dc2a2854d000e 0x62c20586c5080a 0x1b1c369806f0a2a 0x7a406384ac800f)) (q (w 0x10643628615000e 0x1d340c584050816 0x13ec36886c70a2a 0x1622003c6d300de) (w 0x1b44003826704de 0x1b4c037874d09f6 0x5f44c440079472 0xa0414e406f90a2)))) (q (q (q (w 0x10142a0413784de 0x12cc17d84a683b7 0x12cc17f84a68537 0x13b4443838485f7) (w 0x59c0dd81b4888f 0x1216119813688cf 0x156a248c037036d 0xa044e84495810e)) (q (w 0x10b438c449d8a52 0x131e25d86cc895b 0x156227ac2810fb1 0x112c09845118986) (w 0x145614082508263 0x15842c4c0bb0ab5 0x125604184948b5b 0x167221dc3db0875))) (q (q (w 0x17dc31946638266 0x1c6613384f48d8f 0x14a420580bf11fd 0x1dfe1798a408ecb) (w 0x12a440b80250685 0x1f6647b894a8f77 0x1d923fcc26f1345 0x14a414080bf0ef2)) (q (w 0xd9e1b283668ecb 0x954128806b03bd 0xcc02e41df8502 0x1de6140891a84a3) (w 0x1b42402c281125d 0x14cc51d487789f6 0x58e0b188dc9117 0x88a46ec10f01bd)))))))) (q (q (q (q (q (q (q (w 0xa2a111c1fb0402 0xfc4eb48f1808a 0x23e6038827c807f 0xa7247fc4f10c45) (w 0x12f4360491b8466 0x149c36e49258e0a 0x8cc306496f8a4a 0x26de29186de9347)) (q (w 0x274627f85050e11 0x1b820f0c58d03c1 0x22f4370458d8816 0x27ce45e867c93db) (w 0x1c1a187c17d061d 0xa9c1db4a49925e 0x1ac0f04a4d8546 0x7043b5406b8232))) (q (q (w 0x1dae51c855883c3 0x26da527c04f1065 0x148c38249b78a4e 0x9dc3094a518a4a) (w 0x1c5615e871494a7 0x6e3d9801b0f61 0x220a477c50d11dd 0x9fa15cc2b9079a)) (q (w 0xf344574a5583c6 0x295e2538a12915f 0x1af252cc0370e8d 0x1b0a52dc4c50986) (w 0x1d1c33f4a5d90e2 0x1434284868494bf 0x5c40e481b494c3 0x274e4e9862a94c7)))) (q (q (q (w 0x2536400894d0bdd 0xeac2fb80810bd1 0xeb61d683ee8103 0x1fb240cc4c31031) (w 0xdd41c783110082 0xb541f783f112f2 0x2dc206843f087a 0x1ab432a83758a5a)) (q (w 0x1bce38286210de6 0xeb621e83ad01cd 0x129a01fc1c1007d 0x292438149798616) (w 0x1cac31f4a498e12 0x24ce205893294cb 0x234a533c40b0bb1 0x246c3214a698a02))) (q (q (w 0x9dc3c54a6b8c56 0x2fc29a83ac94db 0x29c63b185d094df 0xa2a539c9370c79) (w 0x67c1454a758076 0x2fc13787d704aa 0x22ec307419f8a6a 0x116c22b851a84ab)) (q (w 0x4bc115822694ef 0x189253cc1ad0542 0x19f253dc60d0a02 0x275a53ec6c50116) (w 0xc5c2de4a7f82ce 0x156218bc53d0a82 0x74c128453d850e 0x40414382a084a3))))) (q (q (q (q (w 0x14ee29d829c8b7b 0x102421f831107e1 0x2a0e0bb8a089503 0x98a542c3750c29) (w 0x2a143624a8782ee 0x1b4435286c90c9a 0x1b161e788bc8c9b 0x188a542c4690b29)) (q (w 0x2fc33a4a898832 0x37c47c80da9517 0x2a36013832891f3 0x2a3e20d807301b5) (w 0x1c1a548c0710149 0x8443e348039006 0x1f1e11985bc8423 0x1fd2549c4fb0d81))) (q (q (w 0x7943f247f5848a 0xa1c0cf4a958486 0x2a5e0168058833f 0x66a39fc73f04a5) (w 0x2a660198179096a 0x1562546ca8d01bd 0x4342e44a9b850a 0x21dc3694a9d820e)) (q (w 0x141c44a487793a2 0xd4c21d48958a16 0x2a7e51e85588877 0x263238ac50d0e29) (w 0x28324c6c27b04f2 0x1892550c61304f2 0x8cc36149a39346 0x8cc4f74aa38cf2)))) (q (q (q (w 0x142c33d495b92b6 0xa7a33dca610d9a 0x13f431e46cd850a 0x41c3094aa58c86) (w 0x2aa620586dc954f 0x2352555c4c3112d 0x10341b848d582d6 0x63e0c7812c86e3)) (q (w 0x2ab628385030d09 0x286e5568a1b0d11 0x2abe4c085331415 0x1afa558c74f0ab1) (w 0x19f2559c68f0a66 0x1c1a55ac6e10a02 0x18b255bc6a10a66 0x1b8255cc63f0a66))) (q (q (w 0x1a7255dc7070a62 0x22ec4f14abd8a52 0xe5c1f249e38882 0x2afe292863e87cb) (w 0x2b0634780450c59 0x1dc2561c52f0c81 0x3d444747718a52 0x225644a862a958b)) (q (w 0x2b1e31685350c69 0x1a7a564c5291301 0x1a82565c5290a46 0x1762566c6750a02) (w 0x149c36d4acf8a4e 0x3c6078861895a3 0x17a2569c4ff0d85 0x17fa56ac1010216)))))) (q (q (q (q (q (w 0x1b0a56bc5ef0a16 0x25da56cc5f507be 0x1b6409649778a62 0x2b761ef86a095b7) (w 0x2b7e4aa8193052d 0x189256ecadd0be1 0x10643094ae18832 0x3fc08485e895c7)) (q (w 0x172c07d85c68213 0x2b4c35941098212 0x189427f86148b8f 0x245e111891695a7) (w 0x2af2572c8ab089d 0x12b44cf4abd8a4a 0xc7401544ad95ba 0x2ba623b83c695cf))) (q (q (w 0x2292575c0fb0ec5 0x107a576cadd158a 0x13f43504aef8642 0x2fc2e84af18d36) (w 0x3ac073803b0bb2 0x13ec27e870095e7 0x2bde281870895eb 0x179257cc0c507f5)) (q (w 0xd542f14afb89f6 0x12743124afd8d82 0x12c1a54aff8d42 0x2c0e18485869603) (w 0x2bd657a8af70e05 0x2a4c3614af78ab2 0x2c1616483c49527 0x1562583c16b1421)))) (q (q (q (w 0x2c2e57a8b099426 0xf0c1e382dd07cd 0xf1e4d0869285bb 0x21a245dc8bb0c41) (w 0x4f40964869877a 0x26860478a95044e 0x2c3644787630c2d 0x18ca587c61d0259)) (q (w 0x28743504b118a0a 0x2061058080943b 0x247a12bc28104ad 0x10b4562491f8862) (w 0x276629889d8885b 0x24f2515c50d1455 0x10ac44f493d83c6 0x1c4e1428712913f))) (q (q (w 0x1c5254cc1d31531 0x8044f447158982 0x1fbe29987ee93d3 0xfa146c28d1031) (w 0x3f40f0403f898a 0x206607e8a3683c3 0x6aa298c53111a9 0xa0c40d48d5898a)) (q (w 0x10de21b88709037 0x10ba3f5c4bf0fd5 0x48c4fb442f8a0a 0x28de10e8a6a93ef) (w 0x70a3b2c4270ec9 0x109c1ba45398a72 0x109e22684e486eb 0x28aa272c04f1185))))) (q (q (q (q (w 0x10ac21d48c3851e 0x10ee13d8a988857 0x14c2218c43112ed 0xa044ea45318502) (w 0x22fe14388be92ef 0x62a4eac291086d 0x3d41ba418b8aa2 0xda6157836886eb)) (q (w 0xa8c35784330d49 0x64e0c9812c9457 0x175e2eb84ff0bc9 0x18f2483c523120d) (w 0x1d8c34a49139226 0x1f443c54a6b8daa 0x1e8254cc6ed0dd6 0x27b437647a18272))) (q (q (w 0x1a441e7869493db 0x2b1657f86428d23 0x1c022a9c5530c7d 0x1b3a57fc7050976) (w 0x130435b44c7898e 0x3c431b4b138dce 0x27c2078ca9d0bb6 0x95434a4b15809e)) (q (w 0x1a7425d869a84ab 0x187c25d8620962f 0x1b6c25d86dc9633 0x2c7601d85e09637) (w 0x1b6a487c2b7121d 0x229430c4b1f8816 0x2c8627e8a3a914b 0x24a2591c0b11119)))) (q (q (q (w 0x1dc4ea49298792 0x2c9e5848a14964b 0xe0c42b886d0f85 0x1d560dd87549653) (w 0x234a595c4bd0d79 0xf3c5114b2d8982 0x18b2597c57713de 0x1a443504ac39586)) (q (w 0x1a5429986e88d23 0x138441784709663 0xf0c1e2836b056e 0x2cce0b8812c905f) (w 0x38a59ac13907a9 0x111441740198032 0x2ce6185844e966f 0x26640da89831359))) (q (q (w 0x279e02489e6935b 0x2cee227893d09f1 0x22d259ec1e91156 0x9bc4ed4b3f8616) (w 0x26a606189a89683 0x2cda46ec02d11b9 0x30c59e4b37811e 0x2d0e08381010c0e)) (q (w 0x27c25a2c26f0d3d 0x31449f4b478096 0x17e41ba86029693 0x17ac2f985e90bce) (w 0xdd438045eb8bfa 0x1bbc31e861f0db6 0x9921bac6530d56 0x23c00345fd94fe))))))) (q (q (q (q (q (q (w 0x1936326863294ff 0x1a5a5c0c30c0d 0x2d361e483cf0786 0x1ca40b581d704ad) (w 0x2d3e0dd83d484af 0x1dc0478aed0bd1 0x23c25685e895db 0x60421c44ad80ee)) (q (w 0x1dc073876e8873 0x41c08086068edf 0x2d460808630820f 0x41a5a9c1010c79) (w 0xba40524b558186 0xd6402340a58152 0x157c2cf856b115e 0x11e00280850ace))) (q (q (w 0x2842174c01100b1 0x219457a43599006 0xf243ff88b88abf 0x2fc140856b887a) (w 0x2d5e37086a10c86 0xfbe21e892907dd 0x14b435088ab0e11 0x14b63708abb0a6a)) (q (w 0x10f21d6c3ad0da5 0x24a631983cf1392 0xe24157839711a1 0xdac50348d188d6) (w 0x23c39483c303ae 0x10f41e483df0bd2 0x20ba503c641154a 0x10f41e483df0aae)))) (q (q (q (w 0x190431f87bf0976 0x128c2658482905f 0x281c0be882f0907 0x20be228863d154a) (w 0x2712494c9291392 0x2a9431e89291156 0x25ec52a4929843a 0x27160c1826504c6)) (q (w 0x281e08c811b09c1 0x21415d859f0ace 0xdbc33084330112 0x29561e788b28577) (w 0x188a5accb1b0ab1 0xf7c05b85eb166e 0x269421e856b0792 0x1b450983750de6))) (q (q (w 0x2c621bacaf50f72 0x271429e8aff121a 0x17ae57a84511252 0x1b2379c0290e35) (w 0x257a38dc7b91616 0x2bd429e49c58092 0x2d6e0e5812c966f 0x24a25aec7c5149e)) (q (w 0x2d7435f4b37966e 0x5f425d84c10dea 0x293c0e58a2496bb 0x1bfc25e86bd0f8a) (w 0x5f44dc8b3716ba 0x2bda2f5c5eb0e36 0x60c51981b50f72 0x296c2f58451102e))))) (q (q (q (q (w 0x28cc0da87b900da 0x60c40b84a90612 0x17ae59e84510bd6 0x13f449482870a21) (w 0x29b2519c5eb0db6 0x14f2536c6170fa2 0xc2435a453d89fa 0x14f458d84c10952)) (q (w 0x1144519866502fa 0x14f62f586db1252 0x13f429e88ab16b1 0x24a42f586db050e) (w 0x9940bf8b3a8a7b 0x225c36d45eb83d2 0xafc169836c9253 0x19841da83b30cae))) (q (q (w 0x18f215fc6610e02 0x1a6c50a836d833e 0x28e450a8af70986 0x24bc3204a338a7a) (w 0x11c1454b378c7e 0xaec34f8657008f 0x2cdc21e8409080e 0x11c34d42bb833a)) (q (w 0xafc15d863d0ca6 0x101c2048a2b14ee 0xf3c0ce843d0882 0x2bd43b54047800e) (w 0x2ac121812c8577 0x27140da80130396 0xd8c12189188027 0x4c0b986f3025a)))) (q (q (q (w 0x160c1c4839d0272 0x4e027875d169a 0x1bd430086bf011e 0xf7c1e484bb0982) (w 0x23c00986bc8157 0x1bc437f8717097a 0xaec45e83c90156 0x14f451c8af5008e)) (q (w 0x295400340139466 0xd244b384a4808f 0x2ae0c08309009e 0x2b741ef87f90c05) (w 0x2ac468808f1166 0x11445198013008e 0x8e44a540138a7a 0x2a9457585fe857f))) (q (q (w 0x62a252c077011e 0x246620587f984de 0x28e442d496795e2 0x216a519cb171457) (w 0x12ec3004a558502 0x2fc45c47178e2e 0x2bae25d863d1173 0x23c57588b90c7d)) (q (w 0xf242058a550e2e 0x1b1400388bd07be 0x22e629e89671466 0x285457885110d35) (w 0x6fc0ef49678eb2 0x14f43ac885a9467 0x2954261836c94ab 0x246429e8967142a)))))) (q (q (q (q (q (w 0x129a1b6c53d12ce 0xc242bd8961099a 0x102c4c944cd8302 0x6044e285d10d1e) (w 0x73c59a457b899a 0x120e0c0848292cf 0x17a405f840b0ad5 0xf3c1ef8007152a)) (q (w 0x27ec2bd82811166 0xdb44b387610906 0x4e29e80131172 0xdda149c29312e5) (w 0x1b6a1b6c40b09e2 0xdde34982811556 0x15ee34982811251 0x2c6c26080ab0d69))) (q (q (w 0x285422886db0af6 0x4e40d9437786ee 0xa042884139839e 0x1a4c50a857b89fa) (w 0x15ec34947618db6 0x130458a86b48af7 0x15ec50a8b211636 0x1ad22bdc6930db6)) (q (w 0x1b6c58d84c1099a 0x13f414087610ab2 0x14f400986db0d26 0x26dc59e87708027) (w 0xa440e40138026 0x1714512453d84c6 0x1f82459c99d1416 0x1e2c57e47e1880a)))) (q (q (q (w 0x8c1ff8405087e 0x27140f188b3009e 0x28e44b3817d04ca 0x2bd438d894704ce) (w 0x1c6e009857d0026 0x1a6c3eb82eb0fb1 0xd0c35e47d98ca6 0x156423084c3098a)) (q (w 0x2c2c18588170942 0x1c6c3ac8a1508a2 0x1572459c01315ea 0x11143f084f10526) (w 0x1a6c34f869d09e2 0xc1c35f42938502 0x1af2222c4bb0982 0x111437f84bd060e))) (q (q (w 0x156421e840507fe 0x130434742938526 0x2cfc14944458d36 0xd241be89428527) (w 0x1bd435f804f06c2 0xa4a2aec4bb0982 0xa4e0098af50e36 0x18b4347889d0ba1)) (q (w 0x257c0da81bb0fae 0xbbc0118029060e 0x12f44b086bc8fc3 0x157437886ff0ebe) (w 0xa43f481b48abb 0xf141be855d0046 0x2c5c38b808f169a 0xf7c00384390576))))) (q (q (q (q (w 0x22cc14983c9079e 0xa4e38d84510026 0xa8c00382bd0fb1 0x219c1858a128577) (w 0x2cf43f0455d942a 0x6d43f484448e2f 0x1c5c0118029060e 0xe0c3a28b3d0aba)) (q (w 0x4c14983fd07fe 0x1c5e3fc8af08abb 0x2bb4227841b0f85 0x1c1c183c310ba) (w 0x10f41e483cf07be 0x10140098293167a 0x2cac37f42938aba 0x1c6e1e788b48abb))) (q (q (w 0x1d7e52881351595 0xa4c5658a0514a1 0xfd41bd47d98026 0x2944565875f0fb2) (w 0x1d7e22880130526 0x1d7c1498b3d1579 0x1f66009885d0527 0x1c6a3f0c9430689)) (q (w 0x1f641c180070616 0x4e149875f0026 0xf7c326876f0785 0x1b421e83c9079e) (w 0x2c406187b9134a 0x193653686de8527 0x26941c5882f06ea 0x294400980c30526)))) (q (q (q (w 0x2d3425680068527 0x2c221bac3cf07be 0xa4c3ac8a1514a2 0x26a4009429395ea) (w 0x1b4451c87b48e37 0x2292263c3cf098e 0x23c2fc8603121a 0x4c06184c70786)) (q (w 0x1c6c1ef83c915ea 0x26942b5864c898f 0x30c4d2882f1472 0x4c05884c70716) (w 0x22f41bb44c794a2 0x23421bbc4c714a2 0xf7c00384e5095a 0xa4c0098377079e))) (q (q (w 0x5ac45d4293898e 0x95612a826f1422 0x11044f1834f1085 0x31412a8a15138a) (w 0x202a12ac0b1004a 0x2bfc58b8b1909e2 0x28e45288af686ef 0x32452880c506ee)) (q (w 0x4a149c0130526 0xa4e14984511022 0x1afa1bbc2770cdd 0x131e2ae84bb0982) (w 0x157631e84bb0c7d 0x15ae013801f06c1 0x7a444c80250351 0x6a622782930026)))))))))) (q (q (q (q (w 0x19363ac8743164d 0x6a43a180470af5 0x15ee0d4864c808f 0x13f437f84a504ad) (w 0x4c058857b15e2 0x1d0c3b08a15008e 0x22f458d42578352 0x1c5a252c7430ab2)) (q (w 0xfba2bdc4fd163e 0x1f5c34943ef8816 0x12941ef84ad07de 0x940da81bb1472) (w 0x1d0c00980b1003e 0x6a412b857b008e 0x1c1e78254808f 0x11c00980c9157a))) (q (q (w 0xa4c22780471652 0x48c4cb88c6808f 0x30c3cf87d304fe 0x48e0f48027004a) (w 0xf3c3b888bd0ec1 0x11c0098123000e 0x138c39441a98526 0xf7c4088375095a)) (q (w 0x48c3b88761117a 0x4c14980470352 0x7c01287948353 0x4c0d48255804e) (w 0xaec48841a9808e 0x2b8c53b83f9115e 0x1c1e7843d080a 0x56a12bc74513e2)))) (q (q (q (w 0xabc1cf83a70992 0x95c1c183f9084a 0x9406284a70966 0x1d6450a8027003e) (w 0xa4c02380130246 0x4c02382550352 0x40442d86348027 0x1b45a984c315ea)) (q (w 0x2b1a023c0130f72 0x13f42ac81238202 0x2d0c0098b530986 0x11c00987b900da) (w 0x1c8c180893e808f 0x2a0c09641a987c6 0x1ca40f181a90fea 0x10143c541a9811e))) (q (q (w 0x14f44e3826704af 0x18ec0d48641070e 0x1d5c0168a8f0202 0x6a608380ef15aa) (w 0xaf43188363099d 0x1de43164293856e 0x130c0d481010c82 0x11c3dc806d16a6)) (w 0x1a98026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,1753174),(9,8486326499165166354464),(10,1490998),(12,8117414157133615947924),(13,133604488110110),(31,43433863757841),(35,69521278232511712351494238),(51,11289920815357093109783),(53,34456821090472030252523526),(54,95663820357678),(55,1022419932166873240),(58,95),(64,83568722632727),(82,55616786528941771532173456),(85,129207784562863),(89,123615100291544634567647238),(92,85768014356507),(106,14832607381),(120,10470162465),(123,79167052046361),(130,32438747373585),(131,10469777441),(132,83572548182049),(142,1026924631440031901),(143,102816284008621),(145,981886981603336225),(152,876498122026445680206932271145),(154,129207382007995),(155,3959881760),(156,100617059385513),(160,1040455772025569327),(161,8929260061856581927062),(166,6855746634341390205314186816946246),(169,100067437764751),(173,1058466322915647630),(177,1040455771153162409),(178,70124486732194071539032209),(180,33247747701406211737231398),(182,262473513392659557448776220706),(183,1342130966965354539),(186,1058442681200779430),(189,12483256350),(195,2028404386888390116774549011972102),(197,545000982028189728),(198,1094495120404332701),(199,1026919682966642856),(201,1067478468093370536),(207,409860004838113311),(212,599232499001043936212096393310),(216,1094503917571219669),(225,67078129041470),(227,247603725700719154157431570448),(237,121504223100988),(239,20273039378020927273554197639621591080),(240,32988503203857),(247,129206643671210),(254,103915862720668),(255,1094498968963571893),(259,13960339654),(262,129207784661197),(264,35968457975834282608156703),(270,516126),(271,102266997989527),(273,103916131229862),(282,6604483882421463040082),(286,1058472919918108847),(296,7674624745370176069774),(297,549472143847866394),(298,15772016795),(299,121504155983932),(301,14430101705),(324,8670956117324985655441),(325,409860003831472142),(326,463901001410535438),(329,8080326982861440213022),(331,1094504467595583690),(333,129206509478058),(341,120960977551517),(348,4353868498393367126038),(351,122105972343534686463975458),(352,6612357715470792692375182931247176),(364,129207382007965),(366,968390482211307670),(367,1049465171444301974),(371,1094503917571219657),(372,62871558931738411075223692),(373,66524614664224),(376,36876296268389994860224554),(378,103915862761628),(379,32040223946947669793529928),(381,129207314784426),(385,1040450275608436886),(391,103366643802269),(393,129205234262173),(395,2474741205774841982925106936610882),(396,8412701700842472407194),(399,130307833028780),(406,972895730301067417),(417,8412701699742960402574),(428,579412159856186491689601818650),(430,1026937277300465809),(432,1035945575932575886),(435,125358554357905),(436,117112015798416),(438,4501550552768471326779),(440,3948040130970779901981),(441,517961790601289747),(443,67077994717213),(444,12470512451469814947858),(445,129207784521915),(454,1094498968359354550),(456,4501550540123550482489),(461,8523422700980246069390),(467,8486475169637500305608),(468,73752592532275843088703636),(470,291301979245388385910683633381264710688794),(476,8412692696942356586638),(483,981886983817895994),(488,14362542169),(490,11812593830),(498,119311374639304),(528,14832844956),(529,113812742299790),(531,1099011915513651410),(532,7896026172012357926944),(533,544988887400439881),(534,436881601528569878),(535,62871780089971773629202519),(536,481935743771074586),(537,517963990832963654),(538,544983389170819097),(539,2914864812663677116438),(540,129207784661167),(541,1058448728380383377),(546,1035941176476033082),(547,1094498968896454834),(548,114363102445583),(549,194621209395299),(551,15705358563),(552,16242229475),(553,16242262243),(556,8375371313497647243314),(563,96216797290539),(564,1842027227269890082),(565,1035946125889749142),(566,4928925150844233405804474259660838),(567,127008761258150),(574,1044962121573064870),(577,15772434607),(578,66524413354016),(579,1621353597059530792),(582,128108541313192),(584,96768768655375),(585,15772278929),(586,14351864157160289329175),(587,486447588594638895),(589,53332488683545),(590,32438948716573),(591,1089992070801309908),(600,436879402505281550),(604,130307833176236),(611,128658297176175),(614,15772278959),(626,13892968603),(634,517946946456313882),(636,133605830852786),(648,4501537035372317884463),(650,549472143847866410),(651,932347939149701290),(652,9039940540592490430638),(656,113811266068650),(661,118211393175753),(662,981885334416482424),(664,3948013091778883608607),(668,531485236484620349),(669,553993885618470944),(676,1094498968963571890),(679,8966135553749580988598),(681,1053942929326727198),(683,968374535332282392),(685,1751936541212688390),(686,128658296397854),(687,8486344547653435736183),(688,14315123789751604543522),(689,2312442300355490579888528234397714),(690,1823994135250616326),(691,1842008533760098310),(692,15089887040847405711394),(693,126458200187035),(694,3318039),(695,3318043),(696,14499591230488700059682),(697,8560329705972183711912),(698,16443408573),(699,963869287847886934),(700,3187043),(702,129208053096635),(703,8929066404873313271962),(704,3186987),(705,1089973376687325334),(706,14315123789751940145186),(707,113813011087505),(708,117570471193471488694116358),(709,14315123807345938333762),(710,119854821285981),(711,3350835),(713,16443482301),(714,15052993577442286829634),(715,3187015),(716,120410416423054),(717,14942313105852063088706),(718,66524144877606),(719,15052993570294320398402),(720,391843406298734618),(721,252563344724350999822212415494),(722,1089973926376104090),(723,69823878784448976383066262),(724,3187027),(726,16616688732437931716369072554770653190),(727,436899195593678862),(728,481917598876016666),(729,1089973926376063130),(731,1094477526137757862),(733,1094503917571203273),(734,53330072436767),(735,3948017612972643278879),(736,3579024168757156331537),(737,4243246591742388658238),(738,4501537037571945381950),(739,117661569572942),(742,1040450275608510671),(747,117657408823312),(757,8966153550553756852378),(758,111613048217754),(763,963870386016215063),(766,56523849801488973494083598),(788,133605830836307),(802,133606502392039),(814,436900846270414877),(816,517963990832963606),(817,544992183452057647),(819,436899747497443360),(820,101708986810400),(821,27505977261037230997348369),(822,517964540790104138),(829,126458199982199),(840,117660227149882),(866,544988887333396512),(867,963870386016665623),(869,117660227395642),(870,32988570443808),(889,13960339627),(901,1094495120471548102),(902,125359158403281),(903,100062068129825),(904,1026942225773822109),(905,30789479956497),(906,3800470679781707800623),(908,851243555451494426),(910,545000433883349047),(911,837722313356206107),(912,1094503917638443206),(913,1026940026482163865),(914,12215238719),(915,423355959239426062),(916,1035928531555958934),(917,531483586009358398),(918,1058466873409683663),(919,1094495670428688586),(920,1040432681274695830),(921,8412692695292820635790),(922,1026937277166215368),(923,114363102486726),(924,1058448728514674830),(925,129207784562893),(926,1094478076094898346),(927,55617339760076063580045335),(928,1049405241550602328),(929,128657491705979),(930,15436791927),(931,391843406298734606),(932,36876185524866912287866959),(933,122407096840658888262115334),(934,14362787959),(935,15436529783),(936,1040455773166624934),(937,7342335626572483805222),(938,797195961876471822),(939,1179681),(940,12483674175),(941,133605830893746),(942,118211393167510),(945,409860003831472150),(946,8965554519018503102495),(947,53330273828895),(948,1044962122311065775),(949,67078129041502),(950,32989308649504),(952,14631256187),(953,86322065391674),(954,2028448957264014187371642338213922),(955,1040449725382910154),(957,113261912449102),(958,117659958960158),(959,32342234076958386618327066),(960,1040432131183337622),(961,117659958714422),(962,12214599737),(963,36269877760486248263516184),(964,14362271840),(965,66528171753532),(966,14362271774),(967,7986405406),(968,12214788126),(969,1040432681274720431),(971,1491007),(972,8523413693780991590574),(973,133606032556210),(974,16309330098),(975,12617998514),(976,8670811988390934077609),(977,120406858768467),(978,12214788192),(979,1094504467595583658),(980,1040449725382910094),(981,120960977617103),(982,1040432130981970062),(983,7896143326083057901743),(984,126457662529566),(985,128656685785118),(986,531487985331060798),(987,544969643799085081),(988,1425471),(989,8670996659618042208458),(990,8375353294700218466342),(991,1089999759597133854),(992,125908511481958),(993,133605831114962),(994,113812004274351),(995,544988884917157919),(996,1044948926762188973),(997,1035930179346415643),(998,1026942225639629000),(999,128650310320175),(1000,14631010397),(1001,129206173802669),(1002,34088618819613),(1003,3959816224),(1005,792727553399988360),(1006,12416630957),(1007,8486484158686758821927),(1008,1026937277166207174),(1009,6530642832140206948366),(1010,968375087236792473),(1011,102816753819802),(1013,3947882487389488463886),(1014,247613398103517356855681761286),(1015,481918149437308975),(1016,7852679198),(1017,128649974456375),(1018,65288746528717261354746001),(1019,4501550554418946654258),(1020,545000982028181536),(1021,121510196510876),(1022,97310940299296),(1023,5571353593511147724826),(1024,10201014327),(1025,1053944579064004651),(1026,517972787932676155),(1027,111612981035162),(1028,1049458018310078580),(1030,121509928083611),(1031,69823878640316744065187990),(1033,118210788769881),(1034,8670879535234894495804),(1035,15772434575),(1036,423364205576634385),(1037,66524144861216),(1038,8929210537655118815386),(1039,133055739773139),(1040,279255616248348701),(1041,1058448728581857422),(1042,517946396499173414),(1043,129208119345182),(1044,36876591447815424003498039),(1045,531485235478224958),(1046,1035927976296177703),(1048,103915594293390),(1049,96218677321870),(1050,71335035919336430667890831),(1051,129207784546474),(1052,1058466323049865370),(1053,1103448437078949944),(1054,972895730905194646),(1055,1094495120404332698),(1056,1040449725315760270),(1057,13960339611),(1058,8412710711340798935190),(1059,8412710711340798976150),(1060,3357699267022003896351),(1061,118211594494102),(1062,4501550554418946785362),(1063,113259361722383),(1064,12416557208),(1065,8966144560948835467414),(1066,120960977617099),(1067,14765744338),(1068,133605428519127),(1069,531485235679551550),(1071,120410079993883),(1072,6863017558368784269427),(1073,1094477526070509718),(1074,1094477526070542490),(1076,119310837670039),(1077,1094495120471548054),(1078,133605831188693),(1079,1094498968963555482),(1080,28412671625756449282711574),(1081,396364601467789343),(1082,6715398548333900587023),(1083,16242098295),(1084,124807925784691),(1085,549489186278096927),(1086,1094478076094898330),(1087,4353683833214512390166),(1088,127007620407462),(1089,4353868498943659786262),(1090,109412682498185),(1091,133605831123122),(1092,36876296263881448235851818),(1093,531485236350664763),(1094,2914864804417272758289),(1095,3468253615829677219862),(1096,1040449725517127830),(1097,436897547668422673),(1098,129204831051806),(1099,4501550550020094935102),(1100,1099011914909311159),(1101,33249039131134402605752334),(1102,33249039131134402605867025),(1103,544988886527975456),(1104,28412671625748202878320657),(1105,3468343687822224572433),(1107,9003105606939157643476),(1108,7453250304037310570638),(1109,1094503914618151066),(1110,127008761110697),(1112,579401882031292825292264669216),(1114,66196141802114401211973664),(1115,120410483581073),(1118,53332421574688),(1119,53330340937759),(1120,64878568783931),(1121,391843957598109727),(1122,115459191160925),(1124,127008761110703),(1125,53332622901277),(1126,8966176092744169717970),(1127,36875705900513246224801823),(1129,531485235276660767),(1130,2914864813214439653390),(1131,3578947591070816616470),(1132,824256049930616982),(1133,129206576603278),(1134,8117414155484147163281),(1135,8560329705974331457736),(1136,129207784571087),(1137,120410617757883),(1138,129758144315579),(1139,977334451762331680),(1140,1062978718636040394),(1141,8966158076695587512527),(1142,10469769277),(1143,391843957598208031),(1144,3357663238224448061471),(1145,15839617250),(1146,129206576603281),(1147,14942313113000029519938),(1148,544749838682580024830702329996),(1149,481935193209561117),(1150,133603280773303),(1151,1089956879851757596),(1152,4501550550019490693175),(1153,3210012722241076453390),(1154,1044962122311327951),(1155,292188912363351642918806577234),(1156,3468402267056396263453),(1157,4501419935184466886730),(1158,66528171745309),(1159,118761684787223),(1161,1035941169831927838),(1162,544998784213172286),(1163,8929075414271926919334),(1164,4464648047525789917216),(1165,544969643799273504),(1166,1058460275534569670),(1167,481935193277063238),(1168,36876591452328370553708631),(1169,32439150051353),(1170,1089999766509469807),(1171,698105774689484831),(1173,1053955574717079606),(1174,113812809629815),(1175,517972787932676158),(1176,7785075489943191248970),(1177,53332421509152),(1178,127008761372873),(1179,127001244287006),(1180,1040449725382910150),(1181,127008023118031),(1182,8966135536155247419546),(1183,8412701696994047139994),(1184,990912328505090250),(1185,125358554357967),(1186,927843788289327131),(1188,6309281903255759478798),(1189,14905419600110645796898),(1190,12215058489),(1191,3579091738697773875229),(1192,1058448728716075162),(1193,544988887332945945),(1194,1094503917571096746),(1195,129205167079578),(1196,102816485294234),(1197,819754099772031033),(1198,13893189777),(1199,96218677125262),(1200,114363102478511),(1201,1058449279075868826),(1202,32438747398161),(1203,12282355881),(1204,113813011087535),(1205,1035927981598785678),(1206,96218408689806),(1207,15705260155),(1208,128108541165735),(1210,1040428282691272873),(1211,53330273763357),(1212,129758144454826),(1213,129207784284330),(1214,8412701705241055846598),(1215,1089970077414260850),(1216,837768498281513018),(1217,96768768688283),(1218,846779546095444138),(1219,15503155230),(1220,8375664084311025746090),(1221,6899915550115629490349),(1222,851283145185796126),(1223,544998783340478493),(1224,8486322025807343861928),(1225,3579091739247462580241),(1226,1094503917638443174),(1228,133605361377451),(1229,121510666354899),(1230,842269349196808334),(1231,981868288160776281),(1232,601708682971461231134605934745),(1233,100066027577372),(1234,119857237205085),(1235,1089984367642452046),(1237,7600878270131204579382),(1238,1094495120404119727),(1239,1058470170803527855),(1240,972895731106365592),(1241,102816149790865),(1242,98967926202398),(1243,16242131067),(1244,842273747780321437),(1245,129207784300717),(1246,12416573609),(1247,98967925956638),(1248,96768768688143),(1249,8154447287659701821638),(1250,11745443985),(1252,119853277749278),(1253,129206509478086),(1254,1062976519612530857),(1255,1058460825156141226),(1256,16241320023),(1257,927841582420713487),(1258,355810211233259542),(1259,495422350444281870),(1260,481939042305957930),(1261,544988885387018265),(1262,73450914556265487358607560),(1263,8670996655768945770638),(1264,128106460790951),(1266,544998783004925981),(1267,129204428857489),(1268,103916131229846),(1269,11812593819),(1270,119854821212192),(1271,98967590600824),(1272,1058472370632253582),(1273,8043600124601765904416),(1274,1094498966815842487),(1275,8966171564952333508777),(1276,1089970077414260853),(1277,124806650757288),(1278,8412557571359201657000),(1279,1058449279075877039),(1280,1099011914909573335),(1281,123615100178952994213257234),(1282,129207314825403),(1283,549504033443430435),(1284,68915671624569631903293594),(1285,1053941280395296874),(1286,927840490828922958),(1287,8486430115490425069607),(1288,549472143847800858),(1289,128658296397871),(1290,102266259095598),(1291,981870484633411611),(1292,1026937277300408465),(1293,133056343490679),(1294,837753099749113888),(1295,8928908745346887942176),(1296,6862891406993494630427),(1297,98967590600800),(1298,1035926881885814886),(1299,1094495120404390089),(1300,4058639521273291726862),(1301,64878568808539),(1302,8255234144),(1303,14630740064),(1304,279256166004154393),(1305,166076738584747436224955987066529188773930),(1306,927794302950825999),(1307,100059584921630),(1308,63),(1309,549504033107984443),(1310,128656685785135),(1311,1099011913835569335),(1312,3468402267055859392538),(1313,6936696433977169379421),(1314,644064778452729887),(1315,549502930240544813),(1316,8929278100440118706238),(1317,127005875372207),(1318,531476438915244054),(1319,113811198918825),(1320,16242262139),(1321,113260167282749),(1323,8707899141767287398447),(1324,644062579161038879),(1325,126457662529583),(1326,510067567428432247008644030486),(1327,6715047236225407901710),(1328,126456051982423),(1329,842269349196734606),(1330,8633607701285181046814),(1331,981863890114289680),(1332,4464607511828662509599),(1333,8043618138446761287702),(1335,1967626492090249233019706968113183),(1336,56220363684218645332017168),(1337,62679277158430),(1338,3357573159633824243729),(1340,453131393155247674991562719246),(1341,100066028085276),(1342,8043744286519219970071),(1343,100615582834774),(1344,36875816589984887401087002),(1346,247617327739620402908436430882),(1347,103366643785882),(1348,1089956879381831773),(1349,6863008500583537827867),(1350,584374197137547170308611612812),(1351,66196547657538609962229900),(1352,55617266144289887205113992),(1353,133054732361806),(1354,1094492919233421465),(1355,7674566196924947480712),(1356,1089990967060856892),(1357,549504033107984431),(1358,85771571437601),(1359,70729761055518207089557551),(1360,62266653421680964301078556),(1361,113261912113209),(1362,15436013598),(1363,927827291655487521),(1364,1053962166686457949),(1366,126456051982451),(1367,8633913994994351669371),(1368,8486321996116167213118),(1369,1053955574985613390),(1370,119858982215770),(1371,128655343706232),(1372,128655343706142),(1373,128657491189880),(1374,15704998011),(1375,15704481822),(1376,927843781712404495),(1377,133053390217246),(1378,102265051349042),(1380,837768498281513083),(1381,16241868923),(1382,102266796171322),(1383,119856432111632),(1384,126458467934310),(1385,117658214129692),(1386,10201341985),(1387,1035927980054863896),(1388,927825092632322126),(1389,981883686357368922),(1390,837753100084912186),(1391,1094503917571096749),(1392,85769960824925),(1393,927827291655610446),(1394,8966153572544257908890),(1395,8154384211972057055372),(1396,8523418197380820164758),(1399,121510666338513),(1400,126456320417850),(1401,4422025850815476087144288507650070),(1402,16242229367),(1404,990912328639266973),(1405,79172824096784),(1407,1089999768120082543),(1408,114363102445713),(1409,129206509420689),(1410,1040450275608486038),(1411,4501487472134567878682),(1414,65892212976519090115174422),(1415,810742502202245148),(1416,117655731068958),(1417,126457662529632),(1418,1058472370632253615),(1419,1053968769125048378),(1420,1053968767111782428),(1422,8633724803119682150415),(1423,1035947767908540509),(1425,5718846481307531468817),(1426,680086977596620831),(1430,4353895522190154514463),(1431,963869287847886937),(1432,128655343706208),(1433,8412557569709665771688),(1436,126459072700619),(1438,1094501165839081626),(1440,544988885387010073),(1442,133053390143549),(1443,1058472370632253585),(1444,1026941125121343645),(1445,102814739316764),(1447,11745411121),(1448,113256207859745),(1449,126450683093025),(1450,102814739865633),(1451,4422097664032509024058237065592864),(1453,1026919682966675624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561585,get4 s2561585 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561585 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c185844f0f85 0x40414983b08577 0xdac1c18007079e 0x3bc0168a8f0576) (w 0x13f4083875715aa 0x4c02381a916a6 0x4c0238107018a 0x1efc4448630808f)) (q (w 0x6a608086350c7e 0x23e4149c86d083d 0xd941b184c70352 0x5f402e844f0e86) (w 0x1244f3816702e6 0x2b5407789c5005a 0x1d5c0e88b53020e 0xb3a0d4c0470026))) (q (q (w 0x7444f542bb8022 0x11c00981a90eae 0xdd6080863a8353 0x2a3c02e80111431) (w 0x271401680490fb6 0xd8c1a5438783a2 0x11c077838687df 0xdd4083875715aa)) (q (w 0x41c06280130352 0x22da009c0130352 0x130c3b5404786c6 0x4c57a87030ce6) (w 0x6a600987090a46 0x14c41f981d70c51 0xd24227870705de 0x179436183630926)))) (q (q (q (w 0x16bc53a88f1006e 0x40459e86a1017e 0x1b840d486730c86 0x1d92252c0130a5a) (w 0x144433944ad84de 0xc1c03b8a5c899f 0x1bf43a2883f10a6 0x14a426745118ce6)) (q (w 0x129459e86a10a22 0x40451c87030352 0x1c1a0d4c0130c86 0x1b0a055c0ab0b8a) (w 0x14b437080ab165a 0x6a43218a390e06 0x2ae0098af508a2 0x114405584391491))) (q (q (w 0x2ae0d480131472 0x12ec36184cd0e0d 0x4045ab44a58982 0x2fc20583ad0c86) (w 0x190c0808a390dc2 0xeb600986a10a52 0x27ba267c8c10d41 0xc2c0e5844f03fe)) (q (w 0x133c3a2883f135a 0x2ac2f584a5075a 0x4c38181a912ce 0x6a611f87128157) (w 0x17620ffc26f1421 0x5f413243ad8e26 0x133e064881c894b 0xffa288c16b13ad))))) (q (q (q (q (w 0x2502296c3010192 0xdfc2e64531860e 0x15ee0ee87f68a7b 0x1b1a267c307099d) (w 0x5f44b540818102 0x18a6185872e8b8b 0x193622e84610941 0x1a82337c5010d0d)) (q (w 0x5ac46a46739036 0x1c5e03a8b0c8d8f 0x1c6e31a8a650c61 0x1caa3afc075119d) (w 0xdac3af47618a02 0xda61b48aee8edf 0x1de633f89010dd9 0x17a23cac9930bb1))) (q (q (w 0xa0431b86431682 0x17ec07b86368f7f 0x8cc3b340f78212 0x1f665a886b68213) (w 0x18d23f4c1010dd1 0x1fa431f480b8202 0x207607c85e69023 0x2302417cab50ab1)) (q (w 0x1d421e485d80ea 0x19be337870690cf 0x222603a82811055 0x19f2452c16b007d) (w 0xabc20f48af890a 0x1d44c948b3855a 0x1b7425e86b4916f 0x22ee0c586c29173)))) (q (q (q (w 0x1ba2460c4ad0d6d 0x6c46084bd095a 0x10f41c888be9183 0x2fc3bf439180ea) (w 0x202c36a477f8fd2 0x11341928292918f 0x2a9444442938c8a 0x233e27e88888c8b)) (q (w 0x1b6a3cac4050f29 0x216a468c6b50982 0xa0431b86431232 0x23e62df86e891ab) (w 0x235444488bb095a 0xa0438d48d584de 0x244649883c29203 0xbcc4808791011e))) (q (q (w 0x23543ec863f0f7e 0x1d4202824b0ee2 0x101446a87d90efe 0x1d7c322477f80ea) (w 0x1dfc14983a706d6 0x22cc1258771080a 0xa4c3b783a68c8b 0x1014322801b1182)) (q (w 0x6e459824b0ee2 0x1b84322c26f0721 0x1d7e36a86351016 0x92c3b884050036) (w 0x1c6e3c8871a8037 0x19f23b7c8cf0dcd 0x1d451d477f8a16 0x1bb425686428f7f)))))) (q (q (q (q (q (w 0x1af4285867891ab 0x1bfc28586869203 0x246628585ce8dff 0x2072494c075087d) (w 0x1dec54f481d81e6 0x18c43ec83909263 0x1dc4361826f0d6e 0x23e431b49418496)) (q (w 0x251e38787a491f3 0x1cc409787eb1429 0x18401b80a3044e 0x40431f89bf00ba) (w 0x251c0478a9511f2 0xa043fc80ef0eae 0x235403a85010496 0x10144a088c11112))) (q (q (w 0xa4c20f83270642 0x6c459839f07ce 0x92c3b884050ebe 0x1b54405843c8147) (w 0x22f44678b52864f 0x1ec23afc8d50ede 0xf243af8b13095a 0x6c1e48405064e)) (q (w 0x1b6a00dc0750146 0x23c450a40a38efe 0x1c1a193c0750496 0x1d439586e91162) (w 0x12b43a4866e895b 0x1b544cf843c895b 0x117c2b9474980ea 0x18da3afc45d024a)))) (q (q (q (w 0x1dbe083861901e6 0x1dfe35b84bd0dd1 0x39a334c6690e61 0x142c33f40e780ea) (w 0x126e24d85f48fd7 0x1fe635d872b0de9 0x1462444c7590e55 0x181a28cc89903d2)) (q (w 0x40e40e85e90206 0x207608f822304fd 0x1dc43b5c0750ed5 0xc9418e88e49163) (w 0x230611f85f8863b 0x173a467c0751561 0x1a5246ac5df0266 0x239634785d1116e))) (q (q (w 0x23c6459839f07cd 0x1a8433a84bd14d1 0x1a3c34e88f98c5a 0x251e0f38b329283) (w 0x292c4b38a9516b5 0xc3c34c8a391282 0xc3c50e49418226 0x6c2028941021e)) (q (w 0x250621080d301de 0x6c4a0830f0d25 0x126a4a0c42101a6 0x18da24dc6b715b2) (w 0x1b24b9c075087e 0x4b23f1c0750fc6 0x1f8c0bb84b9139a 0x59c0f381e90ebe))))) (q (q (q (q (w 0x213c472826304c2 0x3bc00d840506d2 0x28f421080cf01a6 0x1d7e03a87b900da) (w 0x26c424d836b0959 0x43c50e826103d2 0x25bc00d84050ebe 0x108406780d301de)) (q (w 0x126e03a89410f72 0x1d24119810f0759 0x1a4c370887d0cfa 0x25043dc806d0936) (w 0x34c077801b080a 0xeb603a8421019e 0x176a24dc43d0da9 0x59c0d581c1117a))) (q (q (w 0xf2420288e504c6 0x126c03a806d147a 0x25043dc806d109e 0xeb41e488f1021e) (w 0x34c077801b080a 0x33e03a8421019e 0x292a1d6c0751139 0x174447c849b83a2)) (q (w 0x1a543168a39075a 0x12b634e82f3097a 0x1a3a3a4c1010c59 0x1caa256c01b095a) (w 0x1d7e35b86e90f4a 0xf5c1ed83570ee9 0x10fc1398275038a 0x17541c8881b117a)))) (q (q (q (w 0x192c36186310cf2 0x1dd603a86b90d46 0x19ba3f1c8b70b95 0x22761d688d305e6) (w 0x17842f287610b9d 0x1d7c3ba87e3113a 0x251c130475f8f2e 0x9ec550426184c6)) (q (w 0x33424580c304c2 0x28340e784d6819b 0xc3c13c827b0972 0x1fe42108369019a) (w 0x12f44c985e0819b 0x15343bf80cd00ea 0x25bc20287970ebe 0x1bc4fa40cd895a))) (q (q (w 0x4fc11485b7011e 0x1be25680cd03d2 0x216c066c0750ef1 0xf52130c96f0f2e) (w 0xe4451143698276 0x10141b489ef131a 0xc3c13d827904ce 0x25bc037877583a2)) (q (w 0x288a037c421095a 0x9ec1b4812d06ea 0x1d5c0e8830f04f2 0x1be21084ad00de) (w 0x1d435a87950da9 0x1a4c36a880b0eea 0x25bc210801b00de 0xda620288e480df))))))) (q (q (q (q (q (q (w 0x7040f48b230bf9 0x1adc2ed86370ebe 0x1cf2256c84f147a 0x22ec0e082671292) (w 0x3a23bac84f0baa 0x62c2f240e980ea 0x21f42fe82670382 0x1dd43f180e90162)) (q (w 0x70c0f4884f147a 0x1b451e84ad0ebe 0x10141b480750f72 0xda6037896f0036) (w 0x74e0e981d51301 0x1a644c082451341 0x20d412844ad952a 0xe9420f8321064a))) (q (q (w 0x12b4090803301b2 0x2c434c8a9503a6 0x1d84133867501d2 0x18b45608a1d0722) (w 0x33c4b784050d42 0x1bc3ac8a1506d2 0x108434a868f0d3a 0x1de20e9c0750036)) (q (w 0x12b603a83a5947a 0x1d43dc893100d9 0x1d6603a89108bfb 0xbcc438807711ce) (w 0x17f438d81c30cde 0x1ee403684ad147a 0x1d4202896f00de 0x7540b08056895b)))) (q (q (q (w 0x994096802113ee 0x34413c80d704f6 0x12b40f4879d11fa 0x74c1b480cf0842) (w 0x1d4142882e81af 0x99c1c8863483a7 0x1a4c37081d311fa 0x1b5433286dd097a)) (q (w 0x6c20280d70d6a 0x1a5206bc06f12de 0xe9403641d38e92 0x15621b4c0750e4a) (w 0xda403a81010f22 0x25bc392806d147a 0x1be03a806f01ae 0x5743ab81610fb5))) (q (q (w 0x9ec132812d13ee 0x1e7447e80d104f2 0x33c0e9806f03d2 0x1be00d842101ae) (w 0x1a745788a390e55 0x99c18740cf8d1e 0x1d3c13040d78722 0x17aa0b0c06f098e)) (q (w 0x108406781610186 0x2222067c06f0036 0x586347869d15e2 0x1ee4263896f119d) (w 0x33c0b0844f0a32 0x1bc227886d0036 0x58603a83ec819f 0x18d436a880b01ad))))) (q (q (q (q (w 0x199206bc6e1080a 0x1b8427e80d71536 0x33c03a86db0d26 0x108400d806f098e) (w 0x1fac373406f92de 0x35e05880e8819f 0x167c2bc813108d1 0x10f41a883d70b16)) (q (w 0x18b408088bf087e 0x101433a82330856 0x1a3c324848f09b2 0x1a54350868d0d2e) (w 0x1bc149869b088a 0x4a098c0750036 0x1a54098801380ea 0x6c350806f0526))) (q (q (w 0x6ec13389848037 0xe7c1d34131853a 0x8cc23642618732 0x98418e841e86d3) (w 0x1bc14988b30036 0x1be02280e88037 0xa82130c0751145 0x40432141318262)) (q (w 0x1c3c33f42938dda 0xe961798758863b 0x1c221d3c9a70d85 0x1a2a1f6c5010a0e) (w 0x10861f6868909f6 0x10ae36184bd0e0d 0xfc403a832f087d 0x1d4075432f80ea)))) (q (q (q (w 0xec603a83b081d7 0x3b221ec0750881 0x1d41f840ed80ea 0xed603a83b487e3) (w 0xeca1dbc075076d 0x1d41f943b380ea 0xcf603a833c87e7 0xcea19fc075067d)) (q (w 0x1d41a0433b80ea 0x10fe03a87268683 0x2452220c0750f69 0x1d4447446d80ea) (w 0x53603a814c895b 0x1b228cc0750cb9 0x1d4160406d80ea 0x156603a88ca8583))) (q (q (w 0x24ba2bcc0751211 0x1d42e145eb80ea 0x17f603a888a8b87 0x20aa32ec0751481) (w 0x1d4402466580ea 0x1c6e03a894e8e1f 0x2a02393c07514dd 0x1d4526474980ea)) (q (w 0x1d8603a88188ebf 0x225a3bac0751141 0x1d444d477980ea 0x1e5e03a8af28f2b) (w 0x22d23dac075120d 0x1d405547b980ea 0x2ae05883f280eb 0x18aa3f1c0b501d1)))))) (q (q (q (q (q (w 0xeda040c5f70102 0x1dc07545f7857a 0x19e447786308fd7 0xbbc19e47f98d66) (w 0x20164b881b2867b 0x202e07387631441 0x1dda40cc03b01d5 0x1f421f482b85f2)) (q (w 0x20d6487833e905f 0x1a7a427c4051251 0x36a187c623061e 0x7340964871805a) (w 0xf742cf41cd8392 0x154415043d987b2 0x222609b869e87bb 0x10fa445c03701d5))) (q (q (w 0x1e84229488f806e 0x21444fe815d02c6 0x58e09f87310452 0x15342a8883501d5) (w 0x1143d486c08f43 0x144c15047a9806e 0x190408085510e12 0x11419f45138dd6)) (q (w 0xd442048928867f 0x225e03b843e90a3 0x282244dc34f1251 0x2b5421f489d818e) (w 0x228603b808f0c82 0xdc43b86eb0e62 0xfb43448af50f5a 0xfb445086889147)))) (q (q (q (w 0x43415048a18dd6 0x25fc0e485e3021b 0x2284114815d03f2 0xdc0dd88a30456) (w 0x1bac2a887ad0366 0x1a2457a813f10ee 0x58c2c141c987da 0x4fc11386f9048a)) (q (w 0x58e1f6868915ea 0x58c4bf81710b05 0x89c11481f90392 0xfb43448af5027e) (w 0xf40e885e282c7 0x2b54420843f0d82 0x841ea80290c82 0x7240b18077011e))) (q (q (w 0x1a2457a8877027e 0x10f20b1c6eb07da 0x40432041c9869e 0x1b02450c6eb044f) (w 0x58c338804506c6 0x98c34f48a38c82 0xe5403187ec9167 0x228c3d48af480c7)) (q (w 0x21dc32081630ce2 0x228403b855101d6 0x20642f143958c82 0x1dc4508641072a) (w 0xe560b186710aa2 0x194005814b030d 0x3ac07481ad0356 0xe6c43b414b83ee))))) (q (q (q (q (w 0x61e1ca86f915ea 0x15920fbc43d0dd5 0x1ea62a8843700ca 0x6bc0b3824d1165) (w 0x9cc4a587a90016 0x1abc37b829d04ce 0x2c4022854d0cae 0x1b040b18671086e)) (q (w 0x16540c547a98aa2 0x1bac35786f71147 0x90403d85649167 0x15a42b885911166) (w 0x195c35786f71296 0x19c40de81bf07da 0x90614a806502c6 0x1ea412082390e11))) (q (q (w 0x58c3388551086e 0x1bac0fb86c106a6 0x19c4022855101d2 0xa7a120c6c102c6) (w 0x1bdc0a5c2a10296 0x15342a886570d5e 0x1b040b18671008a 0x219c37542418482)) (q (w 0xbe420586de8ae3 0x8fc1e286030e46 0x21dc38487770592 0xd3c1ca86eb0df2) (w 0x19042b8824103ee 0x7de57a85510542 0x7040c3804b0bc5 0x58c338824103ee)))) (q (q (q (w 0xb2457a41878c82 0x1b441e48395078a 0xe920fbc18713a2 0x1c141be86df0816) (w 0x1be425b84b5056a 0xe541e186eb0a8a 0x203c5a288a28483 0x25fc0f882430ad2)) (q (w 0x195c35786f70df2 0xe5437583ed0d12 0x9ec544854083e3 0x5dc017819b04ce) (w 0x90426b84750b06 0x1b041f686890a8a 0x19c40e085e303ee 0x1c241e282c70a1e))) (q (q (w 0x58c37585130376 0x1b4457a83c9072a 0x592017c18713a2 0x59609e848b048a) (w 0xf6c0de81bf03e1 0x1c241ef860302ca 0x19c40e085e30dd6 0x61c28981bb02c6)) (q (w 0xbc1f6868915ea 0x1b441e487a0805f 0x58c338804513a2 0x7dc360834f0c82) (w 0x52a017c02f030e 0x89c0174163808a 0xd9c02c402f8dd6 0x66e01781c2830f)))))))) (q (q (q (q (q (q (q (w 0x61e04e8073030d 0x2be06d870d015d 0x21720f8c0bf0dbd 0x2a5a0fbc69f005e) (w 0x8c02e42278096 0x28403042418652 0x70a1cac03501b6 0x11451443a5850a)) (q (w 0x11d61e4886687db 0x11fa25bc04914c5 0xbcc1f9447f827e 0x144e1a7891e8a1f) (w 0x23ba2b8cb0700d9 0x13c015459183ba 0x1e8618388430de6 0x3a23d4c26d09e9))) (q (q (w 0x284c0e148a38076 0x1e5c03648b380da 0x1a544108618916b 0x1c5c40586929043) (w 0x202e25d86e88e2f 0x70a392c72500d9 0x4c245dc2810a5e 0xb6c23c413182fe)) (q (w 0x1d340e148cb91be 0xbcc25e83ac919f 0xd41b28060875b 0x84610883dc86cb) (w 0xd2a0fac1f50ac5 0x12fc0e1415382a6 0x1fb22b1c52507bb 0x1d242bc8069071e)))) (q (q (q (w 0x2d407380e9000a 0x16494886705aa 0x1a61e583cd0b3d 0x284216ac0290699) (w 0x10c21c7c7d708ce 0x14a42a144138826 0x8cc350443184de 0x150e079862488cf)) (q (w 0x1a2432088a10e8d 0x1fb61c18a1a8af3 0x25d2469c1990971 0xbfc49f48df839e) (w 0x239e1e7886691cb 0x1efa478c39b0da1 0x22c47847bf897e 0x6aa478c6f900ee))) (q (q (w 0xa3c10e41ab8a8e 0x1eee18287ba91f3 0x58e2a3854b02c5 0x5fc0da81550e71) (w 0xd9c4a180508e73 0x9141218ada80a3 0x24261e7843c920f 0x89242fc2ef10bd)) (q (w 0x100a487c24303c6 0x3aa3fdc3ff0ff6 0x2d6c0d949118522 0x70a09cc1e30272) (w 0x3e431b4915936e 0xeca497cad50bf6 0x273a3d1c8670f46 0x5f409c49318636))))) (q (q (q (q (w 0x251e51c829e9283 0x21c24a4c9c90c6d 0x3bc3b787570186 0x25c620586b4929f) (w 0x70a1bac3750dc9 0x30c3e8498194a2 0xc2422947d18192 0x128a4c6c7511082)) (q (w 0x13ec0e144a382fe 0x265e29a86d49327 0x23f2393c40b0e4d 0x914096499f84f6) (w 0x55c3f3812c9343 0x26a645e8694934f 0x26c601287ad0ad5 0x26fe1a6831b0695))) (q (q (w 0xd2a39fc73f01cd 0x32449e49c7809a 0x1ee24e6c1e909f2 0xf3c13c8aa70052) (w 0x219436186b70d66 0x27da3dcc0c910fa 0x6443dc89fb048a 0x324226886510fa)) (q (w 0x273436186b70026 0x27ec4cf86128f73 0x219a4cfc2450ab2 0x1b0c35983cf0fb2) (w 0x1ee435a840b0d6e 0x99c4ed47b98d6e 0x1ee42fa89cd91fa 0x1ee651c86c30d6e)))) (q (q (q (w 0x204a4e6ca391399 0x13e4114899f08ee 0x17d454a87e5011e 0x1b0c3dc8013139a) (w 0x1ca23dcc1e90d6e 0x23c122812d023e 0x4c3028a950fca 0x47e0f4879d11d6)) (q (w 0x226a409c56b00e9 0x226e42187d116aa 0x11dc2db82231341 0xa44a1834d110e) (w 0x219437981910042 0xf4440988fd1136 0x7a43ce83c9023e 0x181427f8882933f))) (q (q (w 0x88c03b812d048a 0x11dc00388630b6e 0xd344208887056e 0x64401080291286) (w 0x23f40f4879d0de6 0x268444d82649343 0xa6a4cfc99f03d2 0x13e4394844f02fe)) (q (w 0x47c54a808f0e46 0x267c00986051026 0x99208fc1e90f3a 0x1b214dc6f31086) (w 0x13542ed87c503c2 0x23f4133829b06c6 0x47c394c1e90c6e 0xe841cb8a3e823f)))))) (q (q (q (q (q (w 0x1e7414d88eb1286 0x72414d43a183d2 0xe841e881e90216 0x25e394811f012e) (w 0x250c44d8ae5110d 0x1e7439480970536 0x2424003409783d2 0x28e404b87b8823f)) (q (w 0x269c4fd879a812f 0x55c0f488650322 0x894114887d0402 0x3cc31f429b83d2) (w 0x1ca612c89828743 0x135a3cdc8fd14a1 0xa7c2f081bb06ce 0xffc1d084b9007e))) (q (q (w 0x1afc4b786f50a96 0x59c01080290686 0x11cc064806d10ca 0x18841c0844f027e) (w 0x9e44b78899147e 0x1e6c13382090446 0x1bd4528854b024e 0x25bc1c18092807f)) (q (w 0x4f42db824514a2 0x96414d81911416 0x164c1ff412794a2 0x49c22784e712de) (w 0x964014803f14a2 0x164c200896e807f 0xa4528803f147e 0x324432403f84b2)))) (q (q (q (w 0x23f44b78a51007e 0x64a01fc52514a2 0xfc55e412788c2 0xe0c574844e807f) (w 0x14cc2f041918a92 0x223c0dc41938ba2 0x183c299862084b3 0x14943f48abe853f)) (q (w 0x100629287e88743 0xcfa25cc17912f5 0x7540b2433f898a 0xfb626283ec82cb) (w 0x1fda3cdc2810fc5 0x3e441747b989f6 0x1fde07e87128fc7 0x1b1a148c2910f2d))) (q (q (w 0x45c0b646c78502 0x1e5e00f89b082db 0xe52409c28f086d 0x43c1c34395821e) (w 0x61e0878186870f 0x52a334c2810cd1 0xa1453c414b850e 0x161408004850b)) (q (w 0xe1a143c5230f71 0x142c1b44387818a 0x1ee62d0800686d3 0x25bc43ec0c91579) (w 0x23ae29286869137 0x240c02283430d7d 0x152c13280210052 0x226c4b78abd0742))))) (q (q (q (q (w 0x149437a803f11d6 0x2af444d84a48743 0xe862a583a100da 0x25bc5288807107d) (w 0x25bc55e80c9157a 0xe8655f83a1000e 0x1a2a252c5250e0d 0x8cc315454b8b42)) (q (w 0x12460dd8490900f 0x189438388fb0dc1 0x240e03b89109137 0x18942f2866b0dc1) (w 0xfc0f487428cd7 0x5840588a42807f 0x14a434a499f87e6 0x18f428486329343))) (q (q (w 0xc3618d830c8a13 0x19f218dc8170e71 0x1f433e49a78a4e 0x6406549b18bf2) (w 0x1ad405f868e8033 0x2fc28740cb8c62 0x246648c85de8a1f 0x22da46cc15511b1)) (q (w 0x7cc03548b781fe 0x1dba4e6c21b0432 0x190a4e7c0ef01be 0x119c33a49d1900e) (w 0x16206800488cf 0x278e3498add1179 0x22f2504ca350c6d 0x9dc3074a0b8792)))) (q (q (q (w 0x149c3ef4a1184de 0x285629386348fbf 0x5e00b801f01c1 0x2d6a00cc01901b9) (w 0x130438140dd839e 0xd406f40e18d86 0x207c2014035821e 0x49c254481f87fe)) (q (w 0xc1c5a441278942 0x16c08788848953 0x142c0e1405b80ba 0x1a14045863c910b) (w 0x636185818c9433 0x2b2250dc5290d1d 0x287609581250252 0x183a510c5290ba1))) (q (q (w 0x26ac50c4a238a52 0x21ce1d983b110e6 0x244a4d5ca2d0dcd 0x1652439c3b110e6) (w 0x244e433843d06a6 0x5b628a818502d9 0x6162f4823f0c85 0xb0c4a187370a55)) (q (w 0x1cde10e81c28a2b 0x2afc39b4a198f1a 0x2b410180a68e6f 0x2dc05c860e814f) (w 0x80e179865c8173 0x2e650b80b90d25 0x19f250bc26d0c25 0x2a8c3fc4a2d9516))))))) (q (q (q (q (q (q (w 0x28d641f801a8ff3 0x8bc2c281690ac1 0xec3cd4169845a 0x154407e88a2845f) (w 0xdfc1f083c28f37 0x18e16b80629477 0xeca16bc4d90b65 0x130c3de45b3879e)) (q (w 0x28fe49788bc8f7b 0x2906164830912d1 0x6c60d882e70569 0x722173c0f10a31) (w 0xd3c4994a43879e 0x293605f83f29493 0x25a52ac243031d 0xec0a54a5d8656))) (q (q (w 0x13c426e414b8382 0x1bdc49086c889bb 0x26dc22d84550dae 0x1b261e783b088b7) (w 0x10ca01fc03f136d 0x67c36d4921965e 0x90c5484a638c7a 0x190c12788a294cb)) (q (w 0x6ac47385e50d42 0x93e4cb86948357 0x1424cbc5270bf1 0x11444ef8777009e) (w 0x238c1bd80c906fa 0x26dc182864d099e 0x1dc452eca5d14a2 0x29b652e8aca94d3)))) (q (q (q (w 0x64a537c95513e1 0x14c41ae80e90076 0x29bc55c829f01e6 0x314012801f00da) (w 0xffc3cb83810162 0x297451c872f07f2 0x297455e40f3860e 0x3f40d589a08327)) (q (w 0x1c0bd8a210382 0x13c00f806d10a6 0x101451c80370096 0x27c41fb88468357) (w 0x11340d589df0692 0x297407981930f76 0x2aba079ca6d060e 0x49409484610942))) (q (q (w 0xc1c079812b08ba 0x23a2079ca6914ba 0x1d840bd41ab8612 0x2c545a3806d1442) (w 0x19343dd844d1472 0x235c4d0429f860a 0x6340bd81030162 0x28e414f808f107e)) (q (w 0xc14079807714ba 0x64c52e8acb14d2 0x40e02785c481e7 0x64e190832509ad) (w 0x185c0c189550af9 0x148c2938a230c46 0x10141ff89a4853f 0x26941c188c487f3))))) (q (q (q (q (w 0x149414f86208a63 0x99c47e8a10853f 0x14c4013872e8b8b 0x17140c58405134a) (w 0x29ec56986230ede 0x14c630c862509f6 0x28e430785710c41 0x32414f89550f5a)) (q (w 0x2c40138025003e 0x171431286190026 0xa7447b82be8ae3 0x1b430782d10fae) (w 0xe043d68865056a 0xa40118a390602 0x26942b883ff118a 0x182430d861d080a))) (q (q (w 0x189430c80130c22 0x12bc51942bf8b8a 0x5ac21887d7053a 0x1884036860f1446) (w 0x28e418587ad10ca 0x82c30d80290046 0x136431286190026 0x12be2b882bf0b8a)) (q (w 0x12bc41f88e70c29 0xafc31286190ae2 0x258426a83d4857f 0x12f43058613027e) (w 0x189430c8013097e 0x79454a8446895f 0x113456f88ad161e 0x179c42d84af0c42)))) (q (q (q (w 0x1864009853113b6 0xafc30b85c50c4a 0x250440e879e895f 0x25742e444d5827e) (w 0x181c4ea81e10c26 0x99c13f89e900ee 0x22b213fca3900da 0x1e7c0eb89fd08b2)) (q (w 0x188c14f853104fe 0x135451c84af11fe 0x187431286190026 0x116625a84a684ff) (w 0x11642b8c5630c41 0x1354036827f02ee 0x186400985310c3a 0x184a13fca390c4a))) (q (q (w 0x228c2e4804700de 0x7c30387ad00da 0x28e44d283f90162 0x1e2c31286190026) (w 0x28e425786230c4a 0x150222cc27f1422 0x284422c802507f2 0xa7c25788ff04fe)) (q (w 0x9fe51c86190c4a 0x181a1fcc78b0c49 0x188c15f8617033e 0x1eb4036860f07f2) (w 0x4c13f80290046 0xafe51c86250c32 0xafc43283f90c45 0xafe13f8029004e)))))) (q (q (q (q (q (w 0xfe613382631421 0xafc4d2830b0ae1 0x8c3d6806d07f2 0x4c13f80270052) (w 0x28e429886190c4a 0xafe51c829c84ff 0x1fea22cc27f1346 0x284429687d10bda)) (q (w 0x10144d2845904ce 0xbc430944598c32 0x252c1a485390b36 0xf6c494881b069e) (w 0x188443384bf07ae 0xa40c1806d053e 0x186c0b3817d0042 0x186431286110c12))) (q (q (w 0x9fc3068a390a62 0xbc6508827308b2 0xa7c51c85310385 0x99c1788263004e) (w 0x132452b44af9422 0x1394421884100da 0x1c257832f0c26 0x2d2c14f86170b42)) (q (w 0x2c4013801f0192 0x99c50882f104c6 0x9fc3068a390c32 0x9fc4d1829d08b2) (w 0x11ea13fc76f1472 0x164c131429f89a2 0xe0c1fe838d1402 0x1a84101870685e3)))) (q (q (q (w 0x1d4426981528407 0x4da0a9c2c9120a 0x190c55a87630426 0xa4a109c20b0a02) (w 0x84e10984598a02 0x190c10585af0f49 0x26fc15a44af8a02 0x1c2a7821289a3)) (q (w 0x141c017820b0a1a 0x3dc46b42138496 0x216400344d58f4a 0x14b6283802f0a1a) (w 0xd6c1b1872309a9 0x82c28680070aa2 0x135628086fd0c86 0x13541a58037095d))) (q (q (w 0x190c2968ab5017e 0x143400382c90a02 0x22442e680770416 0x80a257c50d000e) (w 0x113412587a50b1a 0x2ad405f8507005e 0x190c10582130a5a 0x12bc36182038a02)) (q (w 0x29141a542138a02 0x1b0c1648943095f 0x84c1bf84590406 0x1434003852d156a) (w 0x190c283802f0416 0x6a101c5010dfa 0x1c3429e42139276 0x84e00d82131286))))) (q (q (q (q (w 0x10141e488670f49 0x1e9222cc20b0406 0xb1c3888a7b085a 0x1164435870b00ee) (w 0x1bf410182130c86 0x82c28680070a02 0x14041498507005e 0x1b9a101c20b0e9e)) (q (w 0x82c3a7442d96a6 0xb243e084d088b3 0x13562e6837f09a3 0x1952296c1e5088d) (w 0x14c608b811b13b2 0x3ac07380390b11 0x248c2d642818502 0x66e51c819a8a73))) (q (q (w 0x66c28f853713b5 0xf7c02386c1098a 0x19c451c802f047e 0x1c2229bc7090c06) (w 0x1b7c205810b143e 0x167a29bc5370c06 0x219c21e840706a6 0x1c221a9c85107b2)) (q (w 0x180c0858713047e 0x14de33885370bc6 0x1baa085c10b0351 0x124c36041a98a6e) (w 0x19c425f84c50e0a 0x66c2498a508a6f 0x11441bd453d8a6e 0x14dc0cd8acb14a2)))) (q (q (q (w 0x66c4db8a510616 0x275433845718a6e 0x14f6450853d0d82 0x5e44bc459380ee) (w 0x2b2c487897f096a 0x29444db81a902ca 0x8cc29d88668353 0xad40c182fa896b)) (q (w 0xf0c1e2837d058e 0x1be456584b50792 0x294445086eb1472 0x1a2404586d1136e) (w 0x14dc0cd85930352 0x100a0d4c5710a7a 0x1c2217dc0d7067a 0x2c445141a98352))) (q (q (w 0x1b04182835f0632 0x1abc32b814b098a 0x19c451c86f90dee 0xc660d485e31142) (w 0x195c38284bf0295 0x228433886f70d5e 0xc6419ec1a90bc6 0x1abc32b814a8633)) (q (w 0x178c45086710dee 0x210c40f435f8352 0x1c0436083050eee 0xc641af84c3098a) (w 0x1b4218cc33d0ce2 0x1b7c37587770d8a 0x1c0438484c50d82 0x178c18c814b0986))))))))) (q (q (q (q (q (q (q (q (w 0x1abc37b88a10352 0xcf418486710cae 0x178c0a584c50d82 0x1abc37b88a10352) (w 0x1b7c52486710cae 0x190445086eb0632 0xc6606489628353 0x28e401b80e90c81)) (q (w 0x28e447880e6867b 0x14a40ff433d867a 0xd7e51c87fc83ff 0x25444ba81fb12fd) (w 0x1a7a25ac1a902fe 0xf3c38441ff83fe 0x14ee0fc87808a6f 0x6a451c81311111))) (q (q (w 0xd2a29ec2331142 0x15f22b8c1b713c2 0x25440fd81ed027e 0x27fc0bf89830366) (w 0x66c52889b703ee 0x22844a341ed8352 0xc6413381ed0376 0x66c4db8a510352)) (q (w 0x2520cdc19b1596 0x13c014813f1082 0x6a44928aff07aa 0x14dc44141ed8336) (w 0x1b4415b88f103ef 0x4fc1cd834d0d12 0x7b41ea804f0052 0x19040d4802f0df2)))) (q (q (q (w 0x7b60cd8aff124a 0x66c49285210351 0xce40fb41ed83da 0x2fc36f89df0d82) (w 0x15e401b88230d3e 0xbc37c808b0b42 0x19040cd88a10352 0x178a017c68903da)) (q (w 0x228451c877513ce 0x6a452086c10c82 0x59c0ff41f783da 0xdc07281b51046) (w 0xb62072c6410352 0x2fc31186df0e22 0x25420fdc6f9016a 0x7ec34f817f0afe))) (q (q (w 0xf1416380e501d2 0x6a451c81f700ee 0x1b440f686411142 0x11cc26b40e5805e) (w 0x6cc41b89310332 0x6a44ff817f096a 0x239436f41f783da 0x1a7c05a80bf0c46)) (q (w 0x180c39183e303ee 0x28e437c80e90962 0x1a240f686411142 0xbe072802f0da2) (w 0x22840fbc3350879 0x7c419e419b8336 0x7c645086f913be 0x1a7c0f8819b0d81))))) (q (q (q (q (w 0xf2401780371046 0x7b432081a901ca 0xbe0d48a4b0d12 0xbe01780130e11) (w 0x7b4384853d0d11 0xbe0d489eb005e 0x99c3eb8277061d 0x6a40dd88a106be)) (q (w 0x372017c6eb005e 0x3963c98a4b03ca 0x14520cdc26f160d 0x141c0e141a9855e) (w 0xf441a877483cb 0x13d41f584de83db 0x140427881dd0f16 0x102c32e41f18a52))) (q (q (w 0x101c204858a83f7 0xc3e255843083ff 0xba18cc549005d 0xf436143398eca) (w 0x13b4017433d8bca 0x1026045800687d7 0x10c6164802712d1 0x1e5c36985430a95)) (q (w 0x2c421886430186 0x17ac4d787068863 0x40c04b802f08a2 0x1c0c1958a39004e) (w 0x65429044318862 0x293c4ac826313de 0x1eb457a44318862 0x255444d447390ca)))) (q (q (q (w 0x10c436187ad0842 0x9c06180c9003e 0x1ff44f544b58c86 0x2bd439e829304ce) (w 0x12d62a884b50e9e 0x2364398898b13dd 0x3f401b81e30fd6 0x137e32180490bca)) (q (w 0x11cc09f81b304ca 0x19aa239c4b50aa2 0x9ec25b89ad0a86 0x98c46f89ef032a) (w 0x10843a6878f12b2 0x10c436184730d16 0x1d3a239c4b50aa2 0x11ce25a84730abe))) (q (q (w 0x1bf44ac80dd0365 0x12de55d81c2896b 0x1dc23584e30636 0x20fc21880e108e6) (w 0x3f43ba808b0da6 0x23e432182650d86 0x17940da80230d16 0x21940a281551366)) (q (w 0x24520aac431096a 0x10c40708a3908e6 0x10e44c0431b82aa 0x3842398a390636) (w 0x5560aa84510862 0x256439c899d13dd 0x8c3e9431b82fe 0x5fc4ac826313de)))))) (q (q (q (q (q (w 0x28e426f44318636 0x4ec0af89950b4a 0x99418d843112ea 0x4ee00f817f02aa) (w 0x190a0afc5c3005d 0x238a07ec5e501fa 0x11ca0bfc3830046 0x29440e1831b82fa)) (q (w 0x4ec2158a3902fe 0x28e40af870682ff 0x5fc369813b0856 0x22c14d868a82bf) (w 0x57c06b877500ee 0x179407e817f0da6 0x190c51c80370092 0xc6c25b40d78d86))) (q (q (w 0x35c09d842b1472 0x67c34740d7809e 0x4ee03780fd8d6a 0x1afa0afc5250c01) (w 0x9bc27a417f8a4a 0x10c61b7884c8637 0x109e46684f7084d 0x53c0ee822d02d9)) (q (w 0x5d60e5817482db 0x2be2235c0491151 0xba239c3070e22 0x14642e444b58f4e) (w 0xe0e1c1802e896f 0xba0f3c1e7005d 0x13a401744df89ce 0x13a6275802e89cf)))) (q (q (q (w 0x114a226c44d005d 0x138c017445389b2 0xe2626c838889c7 0xba1bfc37f005d) (w 0x13641c543818702 0x7a60f4802e8717 0x1142275c83f005d 0x21bc017445189b2)) (q (w 0x13de3e1802e89db 0xba28ac8ab005d 0x2334017453790c6 0x150e2dd802e8a7b) (w 0xba2a4c721005d 0x221c017454b90da 0xa5e14b802e8aa3 0x127a2afc70b005d))) (q (q (w 0x229c017449f89b2 0x153e2a7802e8af3 0x160a0a1c4d90285 0x13642d2457f89b2) (w 0x164e3ad802e8b07 0xba27cc4f9005d 0x2804017459b93ba 0x16b626c89f88b4b)) (q (w 0xba2d7c899005d 0x27dc01745b78b6e 0xe361c6802e8b77 0xba2e1c999005d) (w 0x21ac01745c5927a 0x178e513802e8b93 0xba2f6c853005d 0x111c017460393ea))))) (q (q (q (q (w 0x182e4aa802e888f 0xba309c4d910ed 0x136457a461595be 0x188e26c8a928c3b) (w 0x245a320c4d91531 0x1364565464d89b2 0x195e26c8ac28cab 0x133a32ec9ad005d)) (q (w 0x136421044cf89b2 0x6e00d802e8843 0xba335c72f005d 0xda4017467191fa) (w 0xe9e26c83a686d3 0xba344c865005d 0x25c017469f932a 0xa6e14d802e812f))) (q (q (w 0x26da0c8c191005d 0x136452846af89b2 0x1b4626c898c8d83 0x207a369c79d005d) (w 0x18a401746df89b2 0x1bae51a802e8c53 0xba0c6c18d005d 0x14b401742138426)) (q (w 0x6c60d8802e8a5b 0xba22dc4d908b5 0x28ec01744d589aa 0xbc6178802e89b3) (w 0xba072c0e5005d 0x140c0e1402f884e 0x1a3c25e869c884f 0x1be621081c28def)))) (q (q (q (w 0x15562aa84bf00d9 0x2792380c8670cfd 0x28402c47058832 0x9f60ca827c8e13) (w 0x1102123c201048d 0xc7c26b44419472 0x1341b183490ae2 0x15c61018acc863f)) (q (w 0x1482385cadd10cd 0x5c44c8417382e6 0x1e1441041718242 0x1c86064854e8e27) (w 0xbc639085c305e1 0x1c861c188550cd5 0x10141e4831d0e01 0x235c31547018e42))) (q (q (w 0x113c33f88390162 0xe0c18e85cd1472 0x1c042e4807705e2 0x18ac256860c8e5f) (w 0xc74502818d0cea 0xe0c38085c900ee 0x9c447581da8e73 0x113c16387110c1a)) (q (w 0x1a0c380855f05e2 0x127431542718e42 0x9c427784e703ae 0x1c4430683830cea) (w 0x157c178844f058e 0x1ce439086830e02 0x10dc0dc865a84e3 0x28e447185c30046))))))) (q (q (q (q (q (q (w 0x113c23b82710c56 0xbc41c1831d0e72 0x1c042e480770abe 0x532138c72f0cf2) (w 0xc5420a858b0b52 0x1a04473889f087a 0x1c1f4831d0cee 0x1a2c3a6878304e2)) (q (w 0xe32178c67f04e2 0x83424482b50702 0xaf4342844d0a92 0x1c34182f1056e) (w 0xdbc16042bd84e2 0x1adc36286c28583 0xf3c21542f18d6a 0x1dc142449d8efe))) (q (q (w 0x16362c686ec8abf 0x130c37a84a300d9 0x196e230845d0976 0x1daa380c2f307d9) (w 0x28e448d47218a02 0x117418284a08e5f 0x167437e44a188c2 0x10e42b947398266)) (q (w 0x14942d786d90dea 0x118c0928a1d0a4e 0x1cf6291845d08be 0x1a0c251873900d9) (w 0x287429285af0dea 0x289429186d303ae 0x1184231845d0e7a 0x28e4094812b024a)))) (q (q (q (w 0x15cc3318a248e73 0x49422f845d00da 0x1a0c51c81290256 0x256c477863a8ae7) (w 0x16942bb86d303ae 0x1a0c092812b0252 0x198e22e84630b5e 0x11b239ec4c308d9)) (q (w 0x1ce43b5475b9472 0x1bd425086ba8ecb 0x1bf2250c555098a 0x1b4250879d8eb6) (w 0x11b23cfc6631472 0x1e7c3b48a250cb6 0x28e422f845d0dfa 0x4ac09481250cc6))) (q (q (w 0x2414597851e88db 0x196c25e86f10d76 0x117425186f50eca 0x141c51c846108be) (w 0x198c2d686fd0d06 0x11b4092812b12b6 0x12840e145ad8252 0x1ce451c85ad00da)) (q (w 0x198c23686830a0e 0x74408685dc88db 0x4363728a390376 0x135c1a783751265) (w 0x11b436c845f021a 0x82c4ad84610dca 0x436094812b024a 0x1da4512865b0f39))))) (q (q (q (q (w 0x117c22e810d0d06 0x4ac09481251472 0x1f044908576821b 0xadc3ce84c50d76) (w 0x117409586f108f2 0x1b422f8129024a 0x1b6437e873d1472 0x28e4086806d08da)) (q (w 0x1aec4828102821b 0x15cc25186f50e56 0x75c34186fd0a02 0x43436985af0af2) (w 0x118c22e846d0db2 0x28e4230845f0566 0x7ec05f863a821b 0x49c17783050db2))) (q (q (w 0x12ec26086f50d76 0x4ac09286e508ba 0x28e439c877883f7 0x1bf4086869903f6) (w 0x75c3ad84de83f7 0x9bc231845d0fde 0x1b447986f50aaa 0x43434c8a3908c2)) (q (w 0x1b4a159c45d0dfa 0x256c412812b03d6 0x4bc15987690d06 0x11740fd86f108f6) (w 0x494086869908be 0x70a086c12b0252 0x1d5a092ca390a12 0x130c21341298096)))) (q (q (q (w 0x4ac1bf87e08257 0x1b401180f3077e 0x434027863d1472 0x3cc31e84c3024a) (w 0x49651c804f00da 0x25c49b85110c59 0x172c0e0876b1622 0x24dc36f838a8257)) (q (w 0x7c01b812b0aaa 0x4ae51c806d0046 0x172c2ab810b0c85 0x3cc0958a3900da) (w 0x42e02781250656 0xcac04b84cf0715 0x4ae0098642824b 0x18cc321878d0b65))) (q (q (w 0x7ae31b836b00ee 0xd3c06d871b0c0d 0xd341a5801d004e 0x18dc1df810b0226) (w 0xe641ce808f125e 0x42e0f5837d0c6a 0x42c0fdc3631601 0x1f82085c1eb077e)) (q (w 0x6a608681a90e6a 0xace086835d1601 0x7ac1df810b0351 0x12c1ae83468217) (w 0x1dc497891083d7 0x28e40368037011e 0x25a1a3c10b009e 0xd1c1a643758a06)))))) (q (q (q (q (q (w 0xa442138096868f 0x28e42ef83070986 0x109e3b080f30656 0x1194368888109a9) (w 0x884132829088bb 0xc1c014802708ba 0xd1c1a580f7084e 0x1dc08583bb011e)) (q (w 0x70c1ba85d0884f 0x29c21baca390eda 0x12ec1ba826704ba 0xdd62ef85d90bc2) (w 0xfcc05c8113133d 0x14e2089c0f306d6 0x3ac073823b0072 0x17e4349826b0542))) (q (q (w 0x44c353864f0dae 0x3dc51c826704ba 0x44e1bf89428073 0x28e436d81c30a06) (w 0x1daa11dc10d01e6 0x3dc3b1845d95e2 0x26e4320445f81e6 0x974418812d00ea)) (q (w 0xe411d845f012e 0xdd41a58a4f003a 0x6d40dd81b90442 0xc2401480270f5a) (w 0x28e4213806d060e 0xd1c177808f01ee 0xcac03b80f30216 0x202c3734039821a)))) (q (q (q (w 0x1eb401c807501ef 0x1b41848029004e 0x8c1a38a39084e 0x3aa01cc1fb068e) (w 0x4a41a640758892 0x108c06d423b860e 0x3bc0948757005a 0x9c06d425d8ede)) (q (w 0xe7412e4347803a 0x8ee11d899b070a 0x6e42278221088d 0xc2401c838b0f5a) (w 0xa42110c0230052 0x1b438b8347021e 0x8ec03b8a390442 0xe744cd810b0126))) (q (q (w 0x88601c8125070a 0x25a403685870521 0x222c1a6425d9472 0x494110825c86eb) (w 0x42c01c823b00ee 0x7ae08681ea824b 0x8ec03b8a3906e9 0x49418380390216)) (q (w 0xc1c44783428073 0x1d5a092c10d07ee 0x12a416d82e1044e 0x43409280ef0ede) (w 0x3143b780e6824b 0x28e409283ff0162 0x155458e4125860e 0x14141db422180da))))) (q (q (q (q (w 0x42c03b8124844f 0x43c43841258072 0x8ec04b87168477 0xcac51c80e70162) (w 0xb86195809684bb 0xe7427f829304b9 0x266c1c58385000e 0x1c1b582b7076e)) (q (w 0xe7651c88b484bb 0x6dc4b38a5501c9 0xe7402787ad027e 0x974170810d0eae) (w 0xe141c582af059e 0x24c0858077024a 0x1b9a01cc039077e 0x42e36d87030d8a))) (q (q (w 0x4962ed8a671251 0x162a12ec0390129 0x193c36b86930502 0x299c20584170d4e) (w 0xa06494843d0726 0xb3e51c830906e9 0x18d41848a490689 0x1dc3ab82cf0c6e)) (q (w 0xefc581825d077e 0xc143f042cf84ba 0x9741df82cf06fa 0xefc3f042cf821a) (w 0xc1c086825d06fa 0x18ac442863c85c3 0x1574170896f0072 0x24e21a2ca39059e)))) (q (q (q (w 0x9741a283bf0226 0x54c2904113821a 0x114c3cc804f05aa 0xe41a2811302a7) (w 0x44e167825d077e 0x13c1a2c2d512d5 0xb3c01c8153028e 0x1dba0a3c25d077e)) (q (w 0x6e20a9c0ef068e 0x28e4459804f05aa 0x2ab417083bf12de 0x114c12e81470ea2) (w 0x27320a3c039059e 0xec02085d311aa 0x28e4081806d10ea 0x206448c42cf8496))) (q (q (w 0x39c16780ea868f 0x28e4081806d068e 0xd1e2718264859f 0x135401482e5120a) (w 0xb9649c8465069a 0x13c01083470f31 0x7c21142e585ca 0x1dc15982cf05ca)) (q (w 0x51c1bf81130776 0xace01c825d077e 0x1dc03aca3900e9 0xa441a2806c859f) (w 0xa4651c80eb006e 0x1344168828114d5 0xd741488465009e 0x22d4086837f069e)))))))) (q (q (q (q (q (q (q (w 0x28e415982cf06ba 0xdfc08982e100ee 0xe412e83bf028e 0xba415a4113821a) (w 0x12c0f582fd003a 0x1d5c00ec10d06ba 0xe4048811301de 0x9740a3837f077e)) (q (w 0x12e3f6867a8073 0x4341de83e10e65 0x51e01c83c08227 0x7ae0188ae701bd) (w 0xad20e1c6550385 0x434391425d821a 0xa4608688468503 0x4b2159c10d0a79))) (q (q (w 0x434386412d821a 0xb3e0868710856b 0xe6a168c10d12f9 0x4341a142e1821a) (w 0xba608685a685cb 0x250a17ec10d0771 0x4343e64343821a 0xd1e0868844868b)) (q (w 0x17b21a6c10d101d 0x43449f4375821a 0xe4e08687e08717 0xd9a1c3c10d070d) (w 0x4340c34367821a 0x2be08680ae830f 0x4721cdc10d1139 0x4340c7411d821a)))) (q (q (q (w 0xd76086835c831f 0x4e21cec10d0f75 0x4340284139821a 0xee608684a880a3) (w 0x277a06ec10d01b9 0x43410943bb821a 0x6c608681b08427 0x392017c10d005d)) (q (w 0x43423940e5821a 0x43608681cc877b 0x3620e6c1f90b25 0x18c04d43f780e2) (w 0x29ca031c3150132 0x87403685550986 0x8761f686a28133 0xc5615382a91099))) (q (q (w 0x18bc211c08b0ebd 0x173401c8b04884f 0x59c4e08340888f 0xaa415282a30932) (w 0x14043584449897a 0x1126292844888bf 0xcec02a881b0d61 0x12f415282a30682)) (q (w 0x11240dd81d10ba6 0xa8c1f6862e80ab 0x1541058725054a 0x1b2435240558d46) (w 0x1674097847d0893 0x1ac435482a70546 0x75c02a848b08be 0x5ce06e817288c3))))) (q (q (q (q (w 0x1c94141845f0ac5 0x4b40b984638416 0x5ce02a81e708c2 0x118c0be851700a9) (w 0xc54358417382e6 0x5ce0b9845f0a4a 0x1a9a213c45f084d 0x40441580370516)) (q (w 0xa04354835b137e 0x1f8a230c4470592 0x11842f98463806e 0x5cc34684270d4a) (w 0xbf4168446d80aa 0x1a9c22382c908da 0x17cc07c807d0ec6 0x1a3421386a508c2))) (q (q (w 0x156317805502e6 0x1a3207cc3ed0cbd 0xc520b9c131026e 0x8cc0b942fd8a46) (w 0xa3c02a86ad0d62 0x20a2147c6a90202 0xc5615382a90a5e 0xa941ce8a4d0d4d)) (q (w 0x154356844d054e 0x197c15282a3043a 0x293210ec529051e 0x872213c2a7054a) (w 0x1aa2101c203062a 0xb3c3a3861101ea 0xe4c3bb82c50d4a 0xffc01b83990686)))) (q (q (q (w 0x1ab418283bb1072 0xe8c314421d80aa 0x150c10685a504ba 0xa8c1f64305889a) (w 0x32410e4315854a 0xa3c32f83150d46 0x108a101c2030d1a 0x28fc354421d88be)) (q (w 0x111c4e583c90502 0x1ab410e86a50592 0x15610186a700aa 0x154101c3150d45) (w 0x156317828f0cbe 0x197a10ec50b05f9 0xe420b9c4c302e6 0x2814508868d0a52))) (q (q (w 0xe0c3148405031a 0x4040b9885b0d4e 0x5ce35486b10c5e 0xe0c27b854b10ad) (w 0x12ec42d86a7051f 0x1aac0b986ad089e 0x8cc10e84490d52 0xa8c14186b10d52)) (q (w 0x154355850b054e 0xa9c15186c880ab 0x87629a842682e7 0x18ba141c7ff0521) (w 0x120441d421d843a 0xbf622687988523 0x138218ac30705c9 0xa5a1f6c2a70552)))))) (q (q (q (q (q (w 0xa0c317430f861e 0x13ac54e80b11086 0xc1c3d58a390772 0xe0c354825b008e) (w 0x1aac30586ac84b7 0x197a211c4c1097a 0x28a4022842792be 0x7c2e085d30846)) (q (w 0xa9415180b1004e 0x9e354862f1472 0x1dd42e98437084d 0xdd427580770046) (w 0x18bc51c8101004e 0x96c35185c30d52 0x96e27f86b0804f 0x96c0b9c1730d61))) (q (q (w 0x9e01386a50d52 0x1dc055c0ab0535 0xa9415184ff076e 0x1ac402a8677054e) (w 0x96e01386a70a4e 0x19dc15382a50155 0x9c353852700aa 0x99c11f8a308157)) (q (w 0x23c33885f30c5e 0x28e412d86a50156 0x2ae35880550cee 0x1a9c055821d0d19) (w 0x2ae1f68027804e 0x8762a681730d49 0x19dc35480130d61 0xad43bb425b80aa)))) (q (q (q (w 0xa8c11342b5888e 0x81a113c027054e 0x111c16483c90392 0x40403b82270d4a) (w 0x72612d86a90c5e 0xb2444883970351 0x5ca1f6c25b088e 0x7241f686a50a0a)) (q (w 0x18bc10186a9004e 0x9c27d86b082e7 0x1eb403b888a8393 0x12640eb81670f02) (w 0xaa415281c90156 0x19dc31781011472 0x197c12d86a900aa 0x1d4410e40ab82e6))) (q (q (w 0x114c05584bd0d46 0x4fc3548027091e 0x19dc12d81730cbe 0xaa411a40ab80aa) (w 0x59e2a68027054e 0x8ac150849101d5 0x59c3c0879300ee 0x1aa431781011472)) (q (w 0x197c02a8677027e 0x174a0b3c25b02e6 0xd041aa803712da 0x1aa415282a30676) (w 0x15433b81c9827e 0x59c12d81730cbe 0x8ac098857e82cf 0x40451c80270e62))))) (q (q (q (q (w 0x197c09f86a90c5e 0x15433b825b02e6 0x1b42055c0ab0d5a 0x89c07586a5006e) (w 0x59c35180ab00ee 0x9c0b9865f027e 0x19dc31781011472 0x9e12d86a900aa)) (q (w 0x3cc35185470391 0x15433b802704b6 0x9c07986a301f2 0x19dc15282a30c5e) (w 0xe14159402780aa 0x1e45014055855e 0x23c2bf4079804e 0x3e61be825c8157))) (q (q (w 0xd1a0b3c9930c85 0xb720b9c41f0732 0xd1a0e4c3c3073e 0xa4426f420381f2) (w 0x4bc1d0844d0d3e 0x140410b821903ae 0x25bc43e8374843b 0x9740d88302844f)) (q (w 0x8d41bf83c2846b 0x12cc14b42358362 0x113411a88370052 0x96e0138494846b) (w 0xa82148c07705c1 0x242d14297834a 0x39c1db83cd017a 0xdbc282866101d6)))) (q (q (q (w 0x4c3504009804e 0xa8e51c866481d7 0x23d210bca39042d 0x130c3b542a586ba) (w 0xa740a781de854f 0x17aa0efca390eda 0x29641dd429d9472 0x39e51c80e68553)) (q (w 0x6ba0d6ca390359 0x28e415041af9472 0x3a651c80e88543 0x862076ca3901d9) (w 0x28e410a42199472 0x86e51c821a842b 0x170216eca390fa9 0x9c00043039472))) (q (q (w 0xcee01385648003 0x162a1a0c0270acd 0x9c2cf4385804e 0xfb6013855a873f) (w 0x276a20fca391119 0x28e403644239472 0x109e013874a80db 0x2ca175ca3905d5)) (q (w 0x9c47b40b3804e 0x11260138594886f 0xc5a22fc0270b11 0x9c0354317804e) (w 0x118651c877880d7 0x228a1ecc02707b1 0x9c034446d9472 0x4c651c813080d3))))))) (q (q (q (q (q (w 0x158a002c0270009 0x28e439344739472 0x11ee51c873e88f3 0x3320b1c02702c5) (w 0x9c48940cd9472 0x5a651c816888fb 0xd4a0a5c0270295 0x28e43db4353804e)) (q (w 0xbee51c82fa8923 0xf7209dca390275 0x28e403743dd9472 0x12560138a8480df) (w 0x7b20ffc02703fd 0x28e437c41ed9472 0x70e51c81c28933 0x882250ca39119d))) (q (q (w 0x9c03142219472 0x18e51c8282804f 0x59a0f2ca3903c9 0x28e438941679472) (w 0x87651c821c8507 0x2214bca39052d 0x19c10c40099472 0x128e061868880cf)) (q (w 0x1b210bc1d7042d 0x14d400241038206 0x12a61058570800b 0xeca07fc0ff04c1) (w 0x298443943b389fe 0x10c627f843089ab 0x1daa002c0f50009 0xd0c1a440f5897a)))) (q (q (q (w 0x137e1c08307003e 0x1e342eb822f0d95 0x4142f0422f95a6 0x1dac2aa869d0c42) (w 0xee43b7806d045e 0x25c079860b058a 0x1bcc02384eb0656 0x100c1c083930686)) (q (w 0x41618382e5009e 0x1a6c32484c30295 0x18b2117c5d10d2e 0xb1603685cb12ca) (w 0x9364a3824d13ad 0x7042ed80130bc9 0x93612680e88773 0xb141dc87d7045d))) (q (q (w 0x4a4036832b012e 0x11c172804f020a 0x7c2cc4105860e 0x203442b422f820a) (w 0x56a162c10509be 0x9742a5844f03de 0xc1c00f8025058a 0x41426f8857045e)) (q (w 0x18fc23685e0858b 0x1efc48486948773 0x11c56284ff0772 0x9741d184e703ae) (w 0x1b4003834f0642 0x182c3d688410692 0x215c3b7822f058a 0x94062801f09be))))) (q (q (q (q (w 0xcac04b81050162 0x1a82082c0f3060e 0x1554220422f89f6 0x134c1a442c5820a) (w 0x4fc027876907aa 0x1a7411782c48747 0xc1c08284530746 0xe8c2aa876a845f)) (q (w 0x18fa162c0f3060e 0x1b4162826f03c2 0xc1c08284530746 0x11cc2f041e1845e) (w 0xe8c036804703c2 0x786183810508a6 0x111c0d4839705a1 0x184c0f0422f8592))) (q (q (w 0x786082822f099e 0xc1c1d5856b0dbd 0x284c3b542c5820a 0xe8e027806d05a3) (w 0xfec2a980b500c5 0x25dc0dd89eb07aa 0x284c58c806d01ee 0xef4078876b162e)) (q (w 0x3cc1a4834306fa 0xb14003852b008e 0x3cc1d1830703c2 0xc43d043a383c2) (w 0xdf412e83430286 0x14ac08283bd0072 0x1e6c0364031860e 0xd2431e87cb009e)))) (q (q (w 0xb9c3734143860e 0xc430f8143069e 0x1c1d185030bbe 0x7840238105058a) (w 0x48424687c88063 0x98c13281fd05ea 0xe416780210406 0x238c1ff852b05ca)) (w 0x78401884cf0192 0x18c105060e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217926),(2,30226724568576032986357789),(3,1753174),(4,19109721485375612037220243545558081558),(9,126456119107681),(10,1490998),(11,990895282651824271),(12,66498963705999737239085204),(13,995415378846400626),(14,7822351841238105399441),(19,136128400828878993366299575973528671010822),(23,1058472920119418994),(24,128657558986935),(26,66498484090637877469454481),(31,128657491681403),(35,14698537105),(37,1035948324979916919),(40,116562259722383),(42,8671010166018542215282),(45,515043206896254627164032450700),(49,547234484875516184432147161114),(51,6206709527023208433034036066541606),(52,15052993577442018517068),(53,4206118886174890352646),(54,1425454),(55,355810211233259546),(58,7674777888639838052374),(60,1841990941372784663),(64,117659959230487),(75,102816619053134),(76,95665162936350),(81,1035947773277429850),(82,55616786528941771532173456),(83,7969808679346279465096),(85,7932937721842253373555),(87,4239479217460481894408915371786376),(89,15089702383366206349318),(92,981886983817388059),(101,981897980947316763),(102,100063746310240),(103,126456051982432),(106,14832607381),(107,102816082419832),(110,12081045679),(112,126457662603375),(114,1040432681274695794),(115,17594266632214),(116,17594266632206),(117,1035930181158314042),(118,17044175241230),(120,10470162465),(121,13893034107),(122,67078129016911),(123,128658296397920),(124,986406530055766216),(126,65894058065268073155526687),(127,436892596644790289),(129,1035941726299537454),(130,120410416275570),(131,10469777441),(132,544988885185650719),(133,1035947767908458528),(134,98967926202513),(137,8006855315719552426126),(142,103916399558813),(143,963836847220981792),(145,981886981603336225),(146,981863888972939280),(147,1058470170803470504),(148,13892706337),(149,126456118911006),(150,12081004712),(152,1058448728513773600),(154,129207382007995),(155,3959881760),(156,6899906540717217235110),(157,65894058065251029718655002),(160,1040455772025569327),(163,972895730905170071),(165,33249149599904920546566161),(166,836883134074858718549053702214),(169,120959903367201),(170,8486344543255389225080),(173,1058466322915647630),(175,128653062004760),(176,549489738181656650),(177,304563475724495675623580368927),(178,1040432130579177617),(179,67077927714846),(180,7869847303250813371053856885358626),(182,20273059675297900691747828174088970286),(183,1342130966965354539),(184,8486344547104082747565),(185,995415378846384278),(186,129204361732262),(189,12483256350),(191,128656685883470),(194,10201014302),(195,47455983803686217311174796),(197,545000982028189728),(198,1058466323385000050),(199,98967926169768),(200,70730241089731879131857010),(201,127558181560496),(205,549497982371094554),(207,409860004838113311),(212,118211728761030),(213,129758144364751),(214,495422350444249102),(215,495421800352890894),(216,1058472920589369458),(225,102262501171310),(227,247603725700719154157431570448),(228,995413729242972310),(230,124257230561394),(233,12482723873),(237,121504223100988),(239,2474736252199820223820883953008672),(242,67077927714871),(243,102816485367922),(244,102816619585650),(245,61964384996721368115658894),(246,534855080792732592693710151697),(247,129206643671210),(248,4464630029826665177143),(250,2312442301262406305528384630046738),(251,4095614081911188881423),(253,13893157009),(255,14315123814493904920648),(259,13960339654),(262,129207784661197),(264,35968457966823234995486751),(265,1040453024588947570),(266,531455546046693414),(267,806209208243904534),(268,531455546046595094),(269,531454995955236886),(270,69820004526785198222139414),(271,102266997989527),(272,8633859932003519160335),(273,103916131229862),(275,1053960520372019314),(279,127008291610831),(282,1058472920454709362),(285,8117274542246364086417),(286,1058472919918108847),(288,584374197137547163711541747852),(291,103916265455784),(294,33247636971401622816284686),(295,119859250684000),(296,7674624745370176069774),(297,549472143847866394),(298,15772016795),(299,121504155983932),(300,6457126128996608892950),(301,1751930493898842135),(302,14228750536),(304,355801964828868625),(312,986406528108871734),(318,103916332548273),(319,1277980),(320,119311441690777),(321,837769596718809120),(322,55313890766013748052492302),(323,66528171671602),(324,8670956117324985655441),(325,409860003831472142),(326,463901001410535438),(327,124259512541298),(328,1040449725315268631),(329,983073),(331,499930348118081551),(333,842273745968218226),(334,7718396007),(335,127008761061542),(336,3758489632),(337,7919747163),(338,129206845038737),(339,67078128984111),(340,581898014790398278840720031775),(341,120960977551517),(345,1058472920253874290),(346,1040453024387555530),(348,4353868498393367126038),(349,8486466153638326837385),(350,71032472414033342697693238),(351,4026990624),(352,6612357719400096767539256075337800),(359,121510733349021),(360,1053968764830138415),(362,113812742430862),(363,842273197286178931),(364,129207382007965),(366,3758358557),(367,1049465171444301974),(368,1040449725315334286),(370,986402131404865678),(372,8523382168583801094294),(373,8120606752),(376,981897974303539232),(379,32040223946947669793529928),(381,542281209871170356056636514318),(382,71032915266509249380204658),(385,436892596644823057),(386,1058472920723677298),(390,1053962173599563979),(391,8671010157215737413691),(393,129205234262173),(394,120410416038030),(395,302092432345561765493787467848),(396,1017933926738837618),(397,63225878470682),(398,12214255649),(399,70729798219254223424815249),(403,6419876808651683659807),(406,972895730301067417),(407,302090920856209824533436432410),(412,4206294548001438785567),(413,222653386473478),(414,927820696128839695),(415,360331405596942367),(416,224852409729030),(417,14228791503),(418,121510599155912),(419,995413729243398294),(422,8523238036351483216022),(425,123314123386406114666217497),(428,579412159856186491689601818650),(430,116562259992721),(431,11878760480),(432,1035945575932575886),(434,7563957791726800871560),(435,14228791441),(436,36574212396444478840692774),(438,4501550552768471326779),(440,3948040130970779901981),(441,517961790601289747),(442,986406526230118514),(443,67077994717213),(444,12470512451469814947858),(445,129207784521915),(447,118211795902578),(448,120410819158130),(449,120410953375858),(450,1747451636638908488),(451,986384536198914193),(452,119860996235379),(453,986399382491603098),(454,1017928976990388338),(455,52895744032929103753773082),(456,36876702047211772956639263),(457,116562125734086),(458,4462667441652123926058495919726737),(461,8080516178031825715357),(462,129207784661199),(463,1837523629186318408),(464,15704932475),(466,67078129041455),(467,113257550340174),(468,73752592532275843088703636),(470,3948040130970779901969),(472,531473140380483654),(473,544983939262595094),(474,531473140380385302),(475,531472590289027094),(477,1058466322848104590),(483,981886983817895994),(488,14362542169),(490,11812593830),(492,15052993577442018426905),(494,67078129016879),(498,119311374639304),(501,124258908258418),(502,213857293451270),(503,113812742217870),(504,549489738181591066),(505,549489187821797402),(507,56826191963904516446953612),(508,93468958605373),(512,128651115110431),(516,117651435413527),(521,481935193209544730),(527,355801964828901393),(528,12214788211),(529,66526963531801),(531,14942272545964605792262),(532,7896026172012357926944),(533,128656685858927),(534,15435874337),(535,62871780089971773629202519),(536,4501550552768538435671),(537,517963990832963654),(538,544983389170819097),(539,1824012831176761416),(540,129207784661167),(541,1058448728380383377),(542,53332220182560),(543,17594266599438),(544,7919788142),(546,1035941176476033082),(547,127008090284239),(548,1837523630058872904),(549,194621209395299),(550,129208120270962),(551,15705358563),(552,15436898419),(553,15705333875),(556,15436013623),(557,981902374430728293),(558,1035930177064779834),(559,14351832620417824284678),(560,67078330368103),(561,78618772627481),(563,102266795671609),(564,1842027227269890082),(565,7453272829182474403985),(566,211686776753045521),(567,127008761258150),(569,7919722543),(570,119303521927200),(572,3579078225698459222047),(573,455617247314543112848134103066),(574,15052993577441951342624),(575,1040455772025577647),(577,15772434607),(578,66524413354016),(579,1621353597059530792),(584,66524480274457),(585,15772278929),(586,30226724577590380878692386),(587,486447588594638895),(588,100063746351214),(589,127005875363985),(590,1053955569952170071),(591,990912328907784307),(592,117659958984814),(593,842273747042017394),(594,15704481912),(596,12483223607),(598,265729972281516054),(599,62871780463769990797197343),(600,436879402505281550),(602,1062978720179241074),(603,5756032722675404374032),(604,129207784399021),(611,128658297176175),(614,15772278959),(616,69823399137573463825432678),(618,8486430115491096485970),(620,968391028141899890),(622,4501550554418946785330),(626,13892968603),(627,134154512908402),(628,1099002567986659442),(629,986406529451376754),(630,1017933926604423282),(634,517946946456313882),(635,124259042738290),(636,124256894992498),(647,36876185511350615042121759),(649,941311152100073542),(650,1058448729051447410),(652,53331682918429),(662,8338910223695510675570),(664,128648968003619),(667,842273746773524594),(669,8523229028602338467990),(676,1058473471284658290),(679,8338914727845095194738),(680,124259109585010),(682,11677851755),(684,6510280733),(687,55312414747264123628871694),(688,14315123789751604543522),(692,15089887040847405711394),(694,3318039),(695,3318043),(698,16443408573),(701,36876702141800010991755319),(702,129208053096635),(703,837770147146154099),(704,3186987),(705,842273197621723251),(706,14315123789751940145186),(710,14630715485),(711,3350835),(712,4243142982560129671199),(713,124257230536818),(715,3187015),(717,71032952232058840738758770),(718,66524144877606),(720,391843406298734618),(724,3187027),(727,1099002566443196530),(728,481917598876016666),(731,842274297670320242),(733,8633918500793740501106),(734,53330072436767),(735,3948017612972643278879),(738,8338770595064497520754),(739,117661569572942),(740,986407080079573106),(753,986406529921523826),(763,4353895519991332724758),(766,64878568890427),(769,1017916332539568242),(773,1058472919582457970),(777,14362271859),(778,1058472919582482546),(782,15436013683),(785,113257684557902),(788,1058466873409724530),(802,36876702047211772889530399),(806,6973707030560253460595),(810,12483256435),(811,102262836715550),(814,986406527706718322),(819,436899747497443360),(820,69822218379288214724108320),(821,990912328974811250),(822,517964540790104138),(823,128655075237994),(824,103366643867762),(825,837701420219498528),(829,126458199982199),(836,842273747041992818),(840,117660227149882),(847,1058473471284396146),(855,14630740083),(864,15704481907),(866,544988887333396512),(867,3947959048583220944910),(869,117660227395642),(870,32988570443808),(879,986405979695562867),(885,8154429267762761384050),(891,1053955574985515066),(895,1053968768856678506),(896,3948013102775342063647),(898,544998783340470301),(900,537328847096122236276697055372),(901,6862873395895801954336),(903,63229100089403),(906,3800470679781707800623),(908,851243555451494426),(910,545000433883349047),(911,837722313356206107),(912,67078330368055),(916,851283145722814619),(918,1058466873409683663),(919,66524480462880),(920,1040432681274695830),(923,128650780196894),(925,129207784562893),(928,1049405241550602328),(929,128657491705979),(930,15436791927),(931,391843406298734606),(932,4501442453181932240922),(934,14362787959),(935,15436529783),(936,1040455773166624934),(937,7342335626572483805222),(938,797195961876471822),(939,1179681),(940,65289927034748691030958154),(941,8121114734),(942,118211393167510),(944,25840603807761),(945,409860003831472150),(947,53330273828895),(948,1044962122311065775),(949,8188248174),(951,1277985),(952,14631256187),(953,86322065391674),(957,113261912449102),(958,117659958960158),(959,128656685785184),(961,117659958714422),(962,12214599737),(963,36269877760486248263516184),(964,14362271840),(965,66528171753532),(966,14362271774),(967,7986405406),(968,12214788126),(969,1040432681274720431),(970,4058720588815631785998),(971,963884131993116827),(972,8523413693780991590574),(977,542264285204920222572702072854),(978,12214788192),(980,517946396431851546),(982,1040432130981970062),(983,7896143326083057901743),(984,126457662529566),(985,128656685785118),(986,35667591841229448464261202),(988,963800558974787610),(990,8375353290849712988198),(994,113812004274351),(995,544988884917157919),(999,128650310320175),(1003,3959816224),(1004,13825064993),(1005,792727553399988360),(1006,12416630957),(1007,8486484158688973414439),(1010,968375087236792473),(1011,102816753819802),(1012,128649974259743),(1016,7852679198),(1017,128649974456375),(1018,65288746528717261354746001),(1019,30789479948305),(1020,963883582169399346),(1021,986400482137440410),(1024,10201014327),(1025,1053944579064004651),(1026,8597218666330316988586),(1027,100063678767134),(1028,1049458018310078580),(1032,15704342561),(1033,2914833287466285522966),(1034,8670879535234894495804),(1035,15772434575),(1037,66524144861216),(1043,129208119345182),(1045,8523382168583667310797),(1046,1035927976296177703),(1047,247715573772001294),(1049,96218677321870),(1054,972895730905194646),(1056,1040449725315760270),(1057,13960339611),(1060,3357699267022003896351),(1061,118211594494102),(1063,121502545084448),(1064,436899196936232992),(1067,14765744338),(1070,7919747131),(1071,120402764980251),(1072,6863017558368784269427),(1075,53332488683552),(1076,119310837670039),(1084,124807925784691),(1085,549489186278096927),(1087,4353683833214512390166),(1096,1040449725517127830),(1097,436897547668422673),(1098,129204831051806),(1099,83015275634702),(1103,544988886527975456),(1106,481928594797748241),(1110,127008761110697),(1111,8043600137796039696416),(1112,119859250643054),(1115,436899746691670033),(1116,1053962173397459034),(1117,64878904459323),(1118,53332421574688),(1119,53330340937759),(1120,981868289771388985),(1121,391843957598109727),(1123,14630469665),(1124,127008761110703),(1125,8560329705974331482318),(1128,1035947774887977050),(1129,130307833176253),(1133,129206576603278),(1134,8117414155484147163281),(1135,127005338452137),(1136,129207784571087),(1137,120410617757883),(1139,544988887400505376),(1141,128655075270710),(1142,10469769277),(1145,15839617250),(1146,129206576603281),(1149,481935193209561117),(1152,1035941176207663182),(1153,680069384403935246),(1154,1044962122311327951),(1155,8043613682685285965914),(1156,544988887064903712),(1157,4501419935184466886730),(1158,66528171745309),(1159,842273747780182166),(1166,1058460275534569670),(1167,481935193277063238),(1171,698105774689484831),(1172,53332488618016),(1173,1053955574717079606),(1174,113812809629815),(1175,1245217),(1177,53332421509152),(1178,127008761372873),(1179,127001244287006),(1186,927843788289327131),(1187,4026925088),(1188,14630494238),(1189,14905419600110645796898),(1190,12215058489),(1191,120958829625377),(1193,544988887332945945),(1195,129205167079578),(1196,102816485294234),(1202,32438747398161),(1206,96218408689806),(1207,15705260155),(1208,981897974974750798),(1209,50582903848990),(1212,129758144454826),(1213,129207784284330),(1217,96768768688283),(1218,846779546095444138),(1219,15503155230),(1220,8375664084311025746090),(1223,544998783340478493),(1227,119856968982552),(1230,842269349196808334),(1232,12483256416),(1233,100066027577372),(1235,119858982248502),(1236,837719564376031264),(1237,15436046432),(1240,8043600154838469697559),(1242,98967926202398),(1245,129207784300717),(1246,12416573609),(1249,8154447287659701821638),(1250,11745443985),(1251,936862535235526801),(1252,119853277749278),(1253,129206509478086),(1255,990895282450432033),(1256,12214280222),(1257,927841582420713487),(1258,355810211233259542),(1259,495422350444281870),(1265,8043618169237449162784),(1267,129204428857489),(1270,119854821212192),(1271,98967590600824),(1272,1058472370632253582),(1273,8043600124601765904416),(1277,124806650757288),(1283,549504033443430435),(1284,113256140496911),(1285,119303521919008),(1286,927840490828922958),(1287,8486430115490425069607),(1288,12483526717),(1289,128658296397871),(1290,14630739998),(1291,927827290380279867),(1292,117655932354590),(1293,113262180917326),(1301,64878568808539),(1302,8043618185727237677083),(1303,14630740064),(1307,100059584921630),(1310,128656685785135),(1313,941318849084186656),(1315,549502930240544813),(1317,127005875372207),(1321,113260167282749),(1325,126457662529583),(1327,6715047236225407901710),(1329,8486484114704213336096),(1330,55315034689386229911437448),(1331,981863890114289680),(1342,8043744286519219970071),(1343,100615582834774),(1347,103366643785882),(1350,584374197137547170308611612812),(1351,66196547657538609962229900),(1355,7674566196924947480712),(1361,113261912113209),(1362,15436013598),(1364,1053962166686457949),(1366,126456051982451),(1369,1053955574985613390),(1370,119858982215770),(1371,128655343706232),(1372,128655343706142),(1374,15704998011),(1375,15704481822),(1382,102266796171322),(1383,119856432111632),(1384,126458467934310),(1386,10201341985),(1387,1035927980054863896),(1388,927825092632322126),(1392,85769960824925),(1393,927827291655610446),(1405,79172824096784),(1411,4501487472134567878682),(1417,126457662529632),(1418,1058472370632253615),(1419,1053968769125048378),(1420,1053968767111782428),(1423,1035947767908540509),(1426,680086977596620831),(1432,128655343706208),(1436,126459072700619),(1447,11745411121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561585 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe62ed846d0c6d 0x11b4090c5190c0d 0xd3c0368039096e 0x314421879701e2) (w 0x114411786df0162 0xc1c0238031073a 0x18743b54031820a 0x13c27282e48073)) (q (w 0x1b043b54105860e 0x78609483148287 0x11441ce8a130285 0x13ac556810500da) (w 0xffc15a8031060e 0x1d1c21441fd860e 0x1c0f08315006e 0xc1c1ff840503fa))) (q (q (w 0xc5401b8a5f0062 0xc40fe800703c2 0x8be239863e8407 0x41403682030efa) (w 0xe4a101c1fd0062 0x26431e81330ea6 0x1a2a162c06d0c56 0xb1400382a911ce)) (q (w 0x182c1ce84430096 0x10141cc82030042 0x7f436f840307fe 0xc4082831503c2) (w 0xaa433f42e5860e 0x110c02582c505ca 0xe64101839d0c16 0x1c20183ff0dbe)))) (q (q (q (w 0xc5401081e103fa 0x12e0828031060e 0x18c2ed803b01d9 0x1dc02380f112e6) (w 0x19ac1c18405068e 0x27c4228834f0646 0xc1c1ce84a702b6 0x94058810500da)) (q (w 0x18e025801f018a 0x177a090c1210c6d 0x48423685e1053a 0xd241b0834f0a9e) (w 0xc4183804701e2 0x32400f80c50162 0x1b4031844f0096 0x11c0784063820a))) (q (q (w 0x18da023c04b018a 0x11c1a4834f0a32 0x314303801f060e 0x11c49340f18096) (w 0xc1c420800701e2 0x18e031804b003e 0x18c30685190cfd 0x7c1a4834f008e)) (q (w 0xc1c018804b018a 0x10fc19983b48063 0x12e1c183fc808f 0x1daa031c3ed0709) (w 0x2c407440f1898a 0x486236806c820b 0x56e09f804d12d9 0x1daa0f0c7450ed5))))) (q (q (q (q (w 0x75c43d41fd8982 0xa763d8876a8407 0x1daa0d6c1bb0359 0xc01342a9947a) (w 0x39c2588867087a 0xf7c03e80fb0136 0x9e078806c8007 0x1d5a04dc44d0719)) (q (w 0x7444f340fb8926 0x13140368757058b 0x17207dc0fb0fb2 0x12408380ef005a) (w 0x27ec09342e58eae 0x1240168056824f 0x73c0838ad5001e 0xb92083c0ef0eae))) (q (q (w 0x1daa0e7c75706ce 0x6044bc42e581e6 0x25c42608b1e85cf 0xc1e29d873085eb) (w 0x10fa18acaa30541 0x24a41c2833504b6 0xcce1ed83d710a2 0x39c02180bd0681)) (q (w 0x1a041a98079087e 0x292c03640bd8c8e 0x71a1a3c1bb1296 0x1674134826b0292) (w 0x1b2134c72f1036 0x1e2c149426b80de 0x73e0e881ce86a7 0x70a1b0c1330431)))) (q (q (q (w 0x139a1c6c24b0a0e 0x1a820fcc20503f2 0x25bc3b542058eb6 0x4be097821a8727) (w 0x44e1708113088d 0xe2a170c2c704b9 0x299c2ed43998602 0x89e11a8226873b)) (q (w 0x63a1d1c44f09ed 0x63e0db81b902ba 0x1dba091c123049d 0xd9c17641b98556) (w 0x22ec5898489058e 0x1d5c497801103a6 0x13140e7806c849f 0x1d5c0e9824f1176))) (q (q (w 0x1074140841b0fb2 0xc4375892f059e 0x73e3b780c50372 0x1bac0e784fb0525) (w 0x6e43b78031018a 0x37c038827c8373 0x270c0e7c02d0476 0x4402c805705b6)) (q (w 0xc04547828104ba 0x24bc077802d0046 0x6e406287570ede 0x9bc0f841b98ede) (w 0xaae1588388849f 0x9740b980730475 0x23c3ab876f0556 0xcfc4a44173925e)))))) (q (q (q (q (q (w 0x1eb403682930f16 0x8d40b9801f004a 0xd3c137891f1022 0x1f640dc88c703a6) (w 0x23c16d82cd056e 0x247c4084173925e 0x6e428988c68557 0x15fa158c2b70fb2)) (q (w 0x204411a88f308ee 0xf0c14083230562 0xb34497808f02e6 0x7c411a417385b6) (w 0x21a4149891f1022 0xb3415b87d9069e 0xdac2bd41f185b6 0xac628083c3046a))) (q (q (w 0xac41df824f0135 0xc740dc88c703a6 0x7c416d82cd0526 0x231c0b9831d04de) (w 0xd3c15581d30372 0xadc3ec81b9118e 0xf841b387568137 0x3ec4084173925e)) (q (w 0xf0207dc7d9097a 0xd9c1c681f186fe 0x1d5c497832d063a 0x26c0b981d301f6) (w 0x3ee552876a8137 0x26e04d83630ead 0x5ce11587e50f09 0xa4a127c04d00d9)))) (q (q (q (w 0x2042155c42d08c2 0x1d5c15584bb11ea 0x14fa158c42d0136 0x7f2166c4f104de) (w 0x1f64216829309fa 0x7c02e42b18562 0xb400c823b04fa 0x16400f81ce85b7)) (q (w 0x135a176c02d00c2 0x74427d83c90e82 0x1b2180c29309e2 0x10141a94323938a) (w 0xac40dc84470036 0xd4a196c1d304de 0xb6a19fc1d304de 0x1cc05480190402))) (q (q (w 0x3bc04783c30712 0x1d5c3b7809b0372 0x2c438c42db865a 0xbb21a9c0db0032) (w 0x1cc1c483c3013a 0x1d5c3b7809b01de 0xc741a981b9065a 0x74c0dc80ef05b6)) (q (w 0xcb43ab876f005a 0x7c61d481f085b7 0x125c176c1d100d9 0x97419483538956) (w 0x82410080a903e2 0x654408812d05e6 0x174305800f0022 0x6400f802500b2))))) (q (q (q (q (w 0x26c07780db02a6 0x1f640dc88c703a6 0x1dbc01682b1088e 0x6616d832d0eae) (w 0x1b430586c71021 0x43401b80230042 0x27403080590376 0x1f640e9809b01de)) (q (w 0x1d5c01682b1088e 0x1dbc00c807105b6 0x1840ae80ac813b 0x66412040db801e) (w 0x97406d812d04fa 0x3bc04e83c5058e 0x1d5c01682b10136 0x640398071065a))) (q (q (w 0x65c546409d8ede 0x3c008812d04ba 0x273c00f805900ba 0x640388073013a) (w 0x1dbc3ab802d065a 0x1c2200cc09b01de 0x3bc4e780e3003e 0x9a04ec7570ede)) (q (w 0x97419287570602 0xd1415a87d907c2 0x6c14984fb07c6 0x26c04e8345056a) (w 0xb40dc83e30562 0x27600c87570ede 0x3bc12b81cf0729 0x204206dc7570ede)))) (q (q (q (w 0x6c30583950eaa 0x12400f806d01b6 0xdc09480230042 0x6e40e982b10136) (w 0xa4c1f083e304ba 0x99c00c87570ede 0xbcc1a9401f813a 0x8d40a988110652)) (q (w 0x1dbc01688c70036 0xb32071c7d90eae 0x54c19441958956 0x54e3ab876f005a) (w 0x6540a980d101b5 0x17404f80a101c6 0x99c00f84d100b2 0x974149802d013a))) (q (q (w 0xf8c3b7875703a6 0x6e4077801907c2 0x24bc15884650136 0x14cc0c688108033) (w 0x19543b781d30246 0x8c54b40198032 0x13ac16780110bc6 0x24bc07780c70096)) (q (w 0x7e00c87570ede 0xa94016801b01bd 0x17600c80ef0186 0x643b780c312ad) (w 0xa3414c82148137 0xdc21681330a16 0x11ac015860b00da 0x2763ab876f005a))))))) (q (q (q (q (q (q (w 0x274011836700b1 0x4b4007809b03ae 0x3bc02e827b04f2 0x1d5c016801f125e) (w 0x30c28a831d0306 0x6a02ec0190ede 0x174039894f0926 0x1dbc00c801f125e)) (q (w 0x754030405d8eae 0x1cc096800f06ce 0x273c4a7827b04f2 0x3bc01581290036) (w 0x64061801f125e 0xae3ab876f005a 0x186038827901b1 0x3c04dc1d50fb5))) (q (q (w 0xb40308177025a 0x24bc3b780c30eae 0x2ba04ec0ef0032 0xc340ae835d00e6) (w 0x15e007805900ae 0x1cc00e82c304b9 0x37c06c81eb0036 0x8c02b812d04f6)) (q (w 0x174030809d0056 0x3bc00f80c3005a 0x1d5c3b7892f0032 0x9ec0618a86803b) (w 0xd9200fc76f0032 0x3c077828103aa 0x1d5c497801f025a 0xb5c00e402b8ede)))) (q (q (q (w 0x7600c876f0186 0x4b400e808f0fe9 0x3bc4978757003e 0x1dbc06180610056) (w 0x26c0778019125e 0x30c030812d001e 0x1dbc497801901de 0x1d5c016801f0eae)) (q (w 0x8c410c400f8ede 0x7605887a28033 0x1b200fc6c103c9 0x2674036402b8396) (w 0x16650a876a80af 0x108a02ec4ff0ed5 0x1e243b5406184ce 0x11e023843c80e7))) (q (q (w 0x10fa04dc21d0ed5 0x4c4036409d83ee 0x1b426280fc813f 0x8c414b843e8143) (w 0xb042cb81fe815f 0x219c21e843305a6 0x36647d860c81a3 0x5b206dc71f0da9)) (q (w 0x60412c40df852a 0x27434740e380ee 0x1fe207ec08b0d22 0x774003808b013a) (w 0x2140448340813b 0x344004874900d2 0x1c0c25d870680d3 0x4c625d868681a3))))) (q (q (q (q (w 0x6ba0a9c1cb02e1 0x179208ac117022a 0x28b4034411784c2 0x14141b78a070cfe) (w 0x2406d40698d5e 0x281c034808b0b42 0xdbc357850508b6 0xf7436e4009800e)) (q (w 0x19d4002860c80d3 0x29f434086470cfe 0x2e400380e70116 0x5b60c7873082bb) (w 0x1a120b8c08b0135 0x44405241778982 0x2cc43bf876a814b 0x24ac24286f68223))) (q (q (w 0x9bc51b418d8856 0x45e08b86c2831f 0x65604582bd0cf1 0x77a0cbc3af1125) (w 0x1f5c0b581b9837a 0x112c1a085b48397 0x6d60da806c839f 0x1b20efc5270d69)) (q (w 0xc1c0b6406980d2 0x1433e416d827e 0x1a0432386750c1a 0x24a419883f0800b) (w 0x186c134862483cb 0xf1c20681dd0c12 0x185a0eec6af03ca 0x140ee86930f52)))) (q (q (q (w 0x107c01b816d0506 0x39c036807701d2 0x77605c876f00de 0xafa002c0050cfd) (w 0x7ae072822b1422 0x10341bc850f0c41 0x7942d583c7080e 0x14c407482830002)) (q (w 0x39c04580870106 0x1405c876f0e86 0x57403b82348003 0x1cba0aec0b901ce) (w 0x1a4c370861704da 0x1dbc002815d0002 0x7ac135400183ba 0x1dbc05c81dd0002))) (q (q (w 0xdc4b6833c8003 0xcac09f828b000b 0x1b8414986a1064e 0x5b20aec4fb0842) (w 0x7760748077006e 0x121433f41e581ce 0x1daa0f8c6ed03d7 0x164a0aec6af02ba)) (q (w 0x7de2268235043e 0xeb42e881d107a9 0x4fc07281f70d3a 0x36c05f8a2d0d96) (w 0xdc4b641ff8952 0x4fc18185d101d2 0xb2a100c695159a 0x39423f846f03ee)))))) (q (q (q (q (q (w 0x62a0fbc44d027e 0x1a2c13787a50816 0x17841ce85be843b 0x3a401b803d12da) (w 0x80410e813f03ee 0x12a40ae832b03fe 0x174401a828083ff 0x1a7417983ad0eb2)) (q (w 0x6c133808f046a 0x1b2c205818b13c6 0x36c05f8a2d0d42 0x3a42a2832b0162) (w 0x12a40ff806d008a 0x6458815d0002 0xa4c007805d000d 0x275a000c0010246))) (q (q (w 0x10dc1a340358372 0xe4444f82eb0cfa 0x1dc43eb826f0e5e 0x1b5446386930dc2) (w 0x6000864f0dae 0x4fc3348005112d 0x17618d868a800b 0x19a20a5c14b0ba1)) (q (w 0x230409b415d80ee 0x3fc03b857e83ff 0xb14100c13f0ba2 0x1d8c10ec6950d3a) (w 0x77425e84c500da 0x1314036821d017e 0x2aa419741dd897a 0xccc28f421d8efe)))) (q (q (q (w 0x19d423384f10816 0x1a5434b86490d42 0x102c197421f8a9a 0x95e05f85470483) (w 0x2fc12b831b0cfd 0x77600081dd043e 0x22c1f9833701d9 0xdbc05f849b063a)) (q (w 0x3c003875703a6 0x1314036854703ba 0x5743b140ed8002 0x7dc37b81dd84de) (w 0x3f4003421f80da 0xb40c340fd8d2a 0x3fc2e880490476 0x3f400d823500ee))) (q (q (w 0x2c405c80030be2 0x19d4233840b065e 0x1a5c32486a10d3a 0x1b425e85470d2a) (w 0x426280ed043e 0x90433f40038656 0x8d4003401b8a8e 0x2fc07380770116)) (q (w 0x151c195821c8093 0x2fc00d8049097a 0x1314076821f0006 0x2a2001c32b0002) (w 0x1c40e683e5012a 0x166c245812d005e 0x204422689bb00aa 0x1dbc00780ef125e))))) (q (q (q (q (w 0x3b400187570936 0x131403684bd0656 0x12442fc40038002 0x38c398401b8dc2) (w 0x5d40ff813f120e 0x1263708693027e 0x231c3708693115e 0x131403680031172)) (q (w 0xa42000c32b0002 0x4ec0364003806e 0x15600080cb03ca 0x1bb405cca0b088d) (w 0x1abc3b584fb0c26 0x1a4445e405580aa 0x1b0c242867881c7 0xc14540ed8d1e))) (q (q (w 0x3b400482050ec6 0xe000846500aa 0x882004c0ab15b1 0x19e202ac03707de) (w 0x28413781dd09ea 0x26a2050c68f0196 0x32e22380ab8792 0x32c071c0e30d29)) (q (w 0xe00080030142 0x2860cf81dd00d9 0xc6c00a40cb8006 0xe0658003017e) (w 0x434780a101d9 0x14b430a81268197 0x6c4223844d0612 0x3fe22688ad0e76)))) (q (q (q (w 0x13e02782d50f59 0x1b42aa81fb0295 0x192434b82c9009e 0xc06580ff0d3a) (w 0x4fc5a782a0809f 0x1b2093c0e50456 0x13c365812708e6 0xc06580ff0d3a)) (q (w 0x13e16484ae8007 0x4da001c0a10005 0x13c1ad8281129a 0x32c22380ab088e) (w 0x2124345404f8006 0x121423c867e8143 0x38c00180070142 0x114c4644003809e))) (q (q (w 0x14448e40498092 0x6c089828107c2 0x236a027c4470592 0x19344308071002e) (w 0x5c43c88e0802f 0x1c1430b801b040e 0x8ac36a878b080a 0x1a4c13786e1057e)) (q (w 0x1c37086d51486 0x1a4349826f009e 0x3cc37084fb0092 0x6e35a8127002f) (w 0x1b7400d81cb00d9 0x3cc137801701fe 0x435a86d70416 0x1a4a00bc0030d26)))))))) (q (q (q (q (q (q (q (w 0x5c33e8233026e 0x2042001c0030dc2 0x1b41378493160e 0x231c0e980bf02b6) (w 0x66c40840178eae 0x3cc00b401b80da 0x5e00080030fb2 0x1340e88251063d)) (q (w 0x3bc249801b0093 0x5c3b7877106c6 0x43ec81d3017e 0x600188c70eae) (w 0x1b2001c3630091 0x1b200bc06f03ca 0x111c003401b847a 0x1642024c3c9079e))) (q (q (w 0xfda027c31d0f0a 0x9401680930446 0x6dc3d6816d021a 0x482012c04d027e) (w 0x14605a826d000a 0x144312884f05b1 0x2bec35086ed06aa 0x1e52028c4fb0c46)) (q (w 0x5c01e88b710be 0xf634786950ba2 0x14600080510ed5 0xb6418584051029) (w 0x105c49440218042 0xf6423e406986a2 0x1a411b85690127 0x94454783668143)))) (q (q (q (w 0x1b32019c10f0066 0xcec09b82371296 0xa02055c26f00f6 0x44054838b05fe) (w 0x2994121801180e2 0x43c010803313de 0x9bc055860502ca 0x2ec312843f00ee)) (q (w 0x196437d80b1016a 0x13ec309849b00da 0x126c036804501d2 0x427d86230d42) (w 0x28444c7405180a2 0x1443b540718c1e 0x126c100868e80a3 0x1a3c34a84c500da))) (q (q (w 0xb9a054c65500a2 0x2ae09f83d50996 0x1314065c9650ba9 0x14400080ab00da) (w 0x126c055c0a90caa 0x28340088a6481ff 0x22401080070066 0x17d419d8165021e)) (q (w 0x4dc211894b0456 0x192c35c806d05d6 0x2ec4a2807704de 0x694074843f0162) (w 0x131436186b70fae 0x2a405580ff00da 0x46000865500a2 0x147c1ed84951251))))) (q (q (q (q (w 0x121c21b85b88043 0x714010871d0a82 0x13c428f83db0542 0x1a5c21084650caa) (w 0x119c33a86a10c92 0x174434a868f06aa 0x14bc06f40218022 0xce37d868b0ece)) (q (w 0x14621e83c903d9 0xcc08480110029 0x123c00880210fae 0x2a629780f08067) (w 0x840f880330196 0x1262010c0110842 0x112449440338caa 0x71c0a8851c8157))) (q (q (w 0x9cc324869700a6 0xcc15f84c504ea 0x19d423384f10ce6 0x44210868f0d42) (w 0x123c06f40338042 0x1bec3eb87670a5e 0x96c0b440bb8d16 0x13144ea82bf041e)) (q (w 0x1b0c345826f0176 0x2aa05dc6fb0cb2 0x10e02183350166 0x4dc0a78a47038d) (w 0x9bc27882eb0fae 0x42429786810c8e 0xcc05d84210152 0x3b4008802100a6)))) (q (q (q (w 0x4401981f10022 0x5e05880168023 0x1b0c1e78009000d 0x22404283ec8013) (w 0x58c17589d50b0a 0x1a5c0fb806d01e2 0x26a010c6a10c92 0x19d4233819501fa)) (q (w 0xc1400386cb0042 0x8635080110002 0x17943fd802d00b5 0x6ec0e0830b102e) (w 0x12242a488cb0d9a 0x22b410684ed04ba 0x9bc00b8305089a 0x3c200bc1f700da))) (q (q (w 0x1b4294802d89fe 0x1c010801703ee 0x5e0088001060a 0x217421f80430b41) (w 0xae437d86590d16 0xcc1e780468067 0x1c00b81950e9a 0x840088001060a)) (q (w 0xce21c806c802f 0x22422f82390b09 0x2754037824d057e 0x7aa021c4c5008a) (w 0x9bc021806d03ee 0x440008305000e 0x1bb437186510042 0xb4c0a64017802e)))))) (q (q (q (q (q (w 0x16144a585a9086e 0x1f5c1c88239082a 0xf3c1378909117e 0x1ae432586c30043) (w 0x7dc036404387d2 0x171c09b8aa30086 0x41828a1b000e 0x4400b86b70d1e)) (q (w 0x1b2008c0010062 0x1d5c0e9849b0152 0x1f64080800f0f12 0x74c003804f0022) (w 0xc40088101001e 0xfd418740178002 0x1dbc202841b0566 0x1dbc0e9800105b2))) (q (q (w 0x1a52008c0170022 0xd6200bc6a100e2 0x13ec31280b5000a 0x1e2c21540058d82) (w 0x5c50880050286 0x272021c4050022 0x11e495877f093a 0x268c05a878b00b9)) (q (w 0x101400b8a11057e 0xaa403640438086 0x24d424486130ed2 0x812027c6c108a6) (w 0x11c3b540538dee 0x13c003861300a6 0x443608453126a 0xcfc0008043059e)))) (q (q (q (w 0x140a14043880a 0x1600880171422 0x5e1578935093d 0x3141fe839901f1) (w 0x14360876b0c26 0x5c00080110086 0x10c00884530002 0x5e1aa8050800b)) (q (w 0x4436080050931 0x1cc453f8600800b 0x146c115823f079e 0x12042a684bd0a3a) (w 0x10e27884530ed2 0x13c402180090a35 0x114c3b4813f0902 0x28f4036842b0a9a))) (q (q (w 0x24084892a8013 0x14215877f0dee 0x184c0e140058022 0x20443ec84bd001e) (w 0x11f2002c011000a 0x1a444f839f07ae 0x401880048013 0xcf41aa82fa800b)) (q (w 0xd2021c6c30bca 0xd60368803008a 0xe0c13780430936 0x2adc35086fb000e) (w 0x10ac361820b0dda 0x17940cb81168087 0x9bc01a86c30936 0x1bb455b86a10df6))))) (q (q (q (q (w 0x10c21586c30416 0xa4c2158ab70ed6 0xc40008011000a 0x12a43b540358002) (w 0xd43458ab70087 0x401880110856 0x284420c8390806b 0x1a5401a860f157a)) (q (w 0x101438540478022 0x1dcc1ba804b011e 0x126c013404f87d2 0x13c3658abd007a) (w 0x1a3c0008005008e 0x9e00886f70d2a 0x9c01ec4ad04fd 0x2844334826a808f))) (q (q (w 0x1dc1ba80b1004e 0x13e0028001008e 0x19a4028cb0700d9 0x2c402786bf142e) (w 0x44023807706ea 0x15140028001004e 0x23c0628374808f 0x3944de81f90492)) (q (w 0x2c9442540538706 0x16e1c18857059e 0x31402584050c89 0x9c01a8545008e) (w 0x142023c0050002 0x1afc4a28a1703ca 0x9c008804f1566 0x16c559876a809f)))) (q (q (q (w 0x13c029806d147a 0x140008011008e 0xf60ae803c808f 0x2d401e85b100d9) (w 0x212a01ec26f0c32 0x1b41678a091206 0x1ba401e805310ae 0x40088383008e)) (q (w 0x1b201ec027000a 0x8ac3b340478936 0x192c010404f81ca 0x1b455e802d0d72) (w 0x4400083e9009e 0x1c27f8027000a 0x13fc0888035007a 0xd4008803d000e))) (q (q (w 0x14cc00780728043 0x20443ec8101097a 0x86008802103a6 0x5242c780670b39) (w 0x9cc0c481c70012 0x1a5c40d88bf002e 0x19d437b868f0c92 0x240b880068013)) (q (w 0x1bdc33a8467159a 0x1401080350022 0x1c841384009833a 0x9e2428270802f) (w 0x4455e80210941 0x24013818d005b 0xd400280110002 0xdd400340098042))))))) (q (q (q (q (q (q (w 0x2af400b802c804f 0x4004806d147a 0x8401a80050022 0x2cc43bf80cc800b) (w 0x160108011000a 0x1f643a6853301e9 0x1400781d31022 0x39a002c0110042)) (q (w 0xc40024009803a 0x140413840018002 0x9bc0dc40058e9a 0x2c5c3b540178fae) (w 0x3442fe8706803b 0x401c40218c3a 0xd60988684805b 0x382016c6550059))) (q (q (w 0xf6222826f0f16 0x1b401e843905e9 0x11440168a5b1626 0x9bc1c7403d8002) (w 0x1b8405f828b006e 0x1b401886a10caa 0x13e00087030986 0xf6c1eb83171251)) (q (w 0x4c233840b0a3e 0x14627886970c3a 0x402880310d25 0xb4027848f0caa) (w 0xdb44574051807a 0x13c32a80010026 0xc4028803d005a 0x80c0b9404f807a)))) (q (q (q (w 0x2c54376823f0bf6 0x130c36a806d007a 0x1a5401680010dce 0x1a5409b8655009e) (w 0xb601e8031009e 0x7632a861d0039 0x86000802d0042 0x1dac01ac4850069)) (q (w 0x195430e80210026 0x76000802d003a 0x1ba434a870f0dcd 0x76000802d003a) (w 0x9a010c00108b9 0x1b0a013c0770116 0x1daa016c08b0bee 0x8ac23d403d8e9e))) (q (q (w 0x1dc4010404f857e 0x1b8400980da80a3 0x144137804f017e 0x1dc401e87710002) (w 0x3ac4d0404f8002 0xe8a010c0010042 0x146312841b0616 0x14400984910bf5)) (q (w 0xdd4275804b011e 0x2d40f080b10706 0x14a4027801d0002 0x18a2025c02104de) (w 0x139c22784ef03b6 0x14a412981d70632 0x12c0f0826f0706 0x7400080210a52))))) (q (q (q (q (w 0x2ce42754021809e 0x7402780010a9e 0x22025c0b10042 0x1c04586950d22) (w 0x43a7804f0096 0x39c004c0210cea 0x19ac20e860e8097 0xa0434a82ff0ab2)) (q (w 0x1f42e485f10792 0x153c227804b00ee 0x19d4027801d0002 0x19d400487b90042) (w 0x843a7885d0042 0x4c34a40098002 0xdc1a788da8043 0x2c5c205843f1252))) (q (q (w 0xc440b0404b888a 0x96c1e1838506d6 0xf241ed83d700ee 0x102c45e804b1252) (w 0x192434b85470d2a 0x38c35080210cea 0x2422280310d26 0x5dc55140218002)) (q (w 0x9bc19c404b8466 0x401088d1003a 0x12c09b401d8012 0x400e8b128097) (w 0x130c531401d8012 0xa0441e825c809f 0x13c266806c80a3 0x7400080090042)))) (q (q (q (w 0x3dc0098034803b 0x24000801d01a2 0xc4070401d8042 0x12c0098b12806b) (w 0x24010801d006a 0x2600e80310002 0x13402f82bb138d 0x2c4c03681d106c6)) (q (w 0x4155401d8986 0x1d5c00e80090246 0x3bc000842d125e 0x760048101001e) (w 0x26ac00082ab0011 0x8600080090202 0x130c1b1828900d9 0x10b43ab80f71626))) (q (q (w 0x4080801d0042 0x11d43ac40018012 0xdf4170400980ee 0x219a00ec3c3078a) (w 0xa0400e402195c6 0xd63c189f2803b 0x73a025c5551021 0x7f433c404d8236)) (q (w 0x8640f9806a809f 0x10609980410436 0xb0c140814700a1 0x10421f405184ba) (w 0xc84335404181ce 0x19fa029c82b05f2 0x120c036405b8852 0x17e0c0806c80bb)))))) (q (q (q (q (q (w 0x1b2033c1b300d9 0x4fc036406b82fa 0x1ce3e2806c80e3 0x1b2042c7af00d9) (w 0x160c036409b9066 0x2ae0ce8798813b 0x1b2059c98500d9 0x260c03640b5936a)) (q (w 0x2fe1ea806c8177 0x1b2062c4e500d9 0x262403640cb8ed2 0x36e32e806c819b) (w 0x1b206fc25500d9 0x201403640e3870e 0x3b646f806c81d7 0x1b207ac72900d9))) (q (q (w 0x4e403640f98f26 0x37606e806c81fb 0x1b207fc96d00d9 0x35c036410982aa) (w 0x396072806c81af 0x262086c15300d9 0x67417e4099833a 0x446183806c821f)) (q (w 0x12a083c10700d9 0x67402a404b833a 0xe001806c80ab 0x1a012c02500d9) (w 0x51407f406d801e 0x28ac2618107049e 0xc431a818f0eae 0x4316863d0c6e)))) (q (q (q (w 0x1164105817b053a 0xf4c03140ff8002 0x14626c805080c7 0x63a070c0e10ed5) (w 0x1fc428f41078416 0x18dc083806d079e 0x82c32188070f1e 0x45e07f80110c5a)) (q (w 0x4861da82b70281 0x29c3ee81570259 0x45c41340a7815a 0x10a008c0ff0022) (w 0xa82021c011157a 0x408340ad8346 0x1dbc00187b281ff 0xe02580ef0eae))) (q (q (w 0xc07f80010c59 0x402180110416 0x1d5c012876e8007 0xc18e800f01de) (w 0xc000862a8023 0x43218013004b 0x6c021c0010c6e 0x134c042401b804a)) (q (w 0x32c3a8846f017e 0x10c038801b08a6 0x4dc316401b804a 0x4072822b010b) (w 0x6e02180250036 0x4600d80110085 0x4431e84c305c9 0x4001862b154a))))) (q (q (q (q (w 0x22f401886348037 0x6c32186370092 0x272421740258002 0xd8c01880490c6a) (w 0x1b432187570c6e 0x400d8827004a 0x6c1ee863e8037 0x94007878d0022)) (q (w 0x4001862b01e6 0x195c4138ab88023 0x4023862a8037 0x190c27d80a90006) (w 0x10c00886310c5a 0xc00b40258002 0x5ac00086390c5a 0x18b40128937008e))) (q (q (w 0xc000862b0086 0x5e00080430036 0x23c08880b5017d 0x47c001862b00e2) (w 0x18c4321863706aa 0x400b85cb0022 0x61404240258086 0x24da012c001004a)) (q (w 0x190c3b584fb114a 0x1314021801b0c5a 0x172c01280110c62 0x18c200bc001002e) (w 0x11c3ab402581e2 0xc000862b0086 0x6c3b54003802e 0x18c4262800f0f1a)))) (q (q (q (w 0xc00b80010022 0x1a404940018086 0x3e01086b68007 0x2008c24b0001) (w 0x15f400040178206 0x8604e80008037 0x2021c1e30001 0x5e4000404783ce)) (q (w 0x1a60c180008093 0x2042c0c90001 0x30c0004093818e 0x2a612f8000813b) (w 0x205ac2630001 0x440b740bf84ca 0x30600880c08187 0x2063c1e90001))) (q (q (w 0x9ec000406b80d6 0x1ce03980008193 0x2065c5370001 0xc4c00040e5826a) (w 0x3fe471800081df 0x2059c0b30001 0x1f9c000405780ae 0x41e2d780008207)) (q (w 0x2088c5b70001 0xd3400041178b76 0x48e2e28000823f 0x2093c6030001) (w 0x10ec00040cd819a 0x4d633880008263 0x209bc37b0001 0xe6c00041398d12))))))))) (q (q (q (q (q (q (q (w 0x47608e80008277 0x204bc0970001 0x3f400040f581ea 0x4fe14d800081fb) (w 0x20a2c2d70001 0x243c00041478972 0x27e04f80008293 0x2084c1090001)) (q (w 0x35c000414b92b2 0x436086800081af 0x7d2000c4a30001 0x44020414d8022) (w 0x15c04d812c8023 0x31c1d040418296 0x1e1415f40578d82 0x190c01687028137))) (q (q (w 0x1c26a8783079e 0x13c41bb402d8e9e 0xf601e80d11632 0x24c01e88ed0135) (w 0x6c03586c1028a 0x99c1af80f4807b 0x17ea04dc0a9017e 0x10d401682e3014e)) (q (w 0x109451b84d701a6 0xe040c988d304ba 0x25407f83ff06d6 0x5c06d8023000e) (w 0x3ac0ac810904ce 0x19c05d80b3036a 0x26c02380dd025a 0x434035801b007a)))) (q (q (q (w 0x1dbc0718756805b 0xca016c02d125e 0x21402f813908a2 0x34400980f68067) (w 0x25c30e81430027 0xf601680330656 0xcc02b84c70071 0x31c09184f8808f)) (q (w 0xf4019844f008e 0x27a016c085005a 0xf637080338466 0xce3a7803301c1) (w 0x1d3c019804f0d09 0xf433e4033802e 0xce01680330a4e 0x17c01983230ead))) (q (q (w 0x131c01683928067 0x5e3a78033002e 0x4e2019c45100b9 0x5c02f803301be) (w 0x4c01f876a8067 0x187400b802d0066 0x15442ba81348027 0x113c00980c7020e)) (q (w 0x1b82009c0170066 0x36433e40178a4e 0xb631586870cf2 0xeca019c07710fd) (w 0x354052808107a2 0xffc003809506d6 0xf612380db0806 0x19e433e83710cfd))))) (q (q (q (q (w 0xf451b872f0d0e 0x9fc19180730046 0x66406484b50ede 0x99c09680dd01ae) (w 0x3b405a814b0082 0x86009802100d6 0x37c0104023810a 0x75c35784dc807b)) (q (w 0x1060628020807f 0x11e03580bb0041 0x1b8436184130c49 0x274016881b0e0e) (w 0x10401180470376 0x8e01080b1007a 0x8c3ab82ed0175 0xa7a010c06b0042))) (q (q (w 0x3f401580f9019a 0x84038806b00ce 0x8b410a40138026 0xb44009402183b2) (w 0xae15386848047 0x1502016c2330159 0x96c205856104ea 0x1b6c21f80210dce)) (q (w 0x13c452d802d0062 0x4c26186530dde 0x124c2ef4021955a 0xd3c1b18124805b) (w 0x10640d8702807b 0x6fc3b581a50041 0x18f455680130082 0x2ab400982a70e06)))) (q (q (q (w 0x148c55680130056 0xae0d082188043 0x1061858069094d 0x200424c81a70431) (w 0x275400940478a0e 0x1762838440809f 0x76a02fc9870ed5 0xbfc1c583ff14a6)) (q (w 0xa82033c01d055a 0x102c2a082731296 0x19c35a84270d6e 0xe9c32586b90026) (w 0x17d420480e90162 0x10fc03b807d010e 0x1742a384c51546 0x17a033c0210026))) (q (q (w 0x18c426280210a0e 0x1c8202fc01300ce 0x4c02286c30a46 0x69418a406780be) (w 0x4c02f804500ce 0x18c44c380f080bf 0x141c010801300be 0x19e154801280bf)) (q (w 0x17e02f86c10a0e 0x17c0098113008d 0x1aba023c0370042 0x13c4302406b8062) (w 0x110c48e84db0502 0xdac1cb80ab0686 0x1c16484471122 0x10fc03b807d0116)))))) (q (q (q (q (q (w 0x17c03585070026 0xa4402340718042 0x11e01b805f0042 0x1b82039c03100bd) (w 0x242a042c6d50f8e 0xdc01e834905de 0x206c2c640378076 0x1cc042836f006e)) (q (w 0x1740d28047000e 0x17c035801300e2 0x1f3c3f985bc806f 0x7c01dc4bf034a) (w 0x2ac003808b087e 0x17c01b801308a6 0x274428f401f8042 0x111c1e487f10c86))) (q (q (w 0x7c02f85070042 0x18dc36286428043 0x1cc31a80210c66 0x275200ac015003e) (w 0x4b200fc0450abe 0x2fc081813d0092 0x4ea010c2250452 0x225c14240298052)) (q (w 0x28423482be806f 0xf600181bd037e 0xe4ea80790005 0x75c143836b05d1) (w 0x148c07840478042 0x45419d894a80bb 0x1ae02e801280bf 0x160400580c3035d)))) (q (q (q (w 0x6f4032858500be 0x1014072858c8017 0x13cc139854080bf 0xdc262800a80e3) (w 0x2754074805f00e2 0x4c02284c5091e 0x13ec37d86590a8a 0xfa416e80c08017)) (q (w 0x23400687010dc2 0x252c3c3856d0ade 0x196400181bf037a 0x4c10587070df6) (w 0xa41ff400380ca 0x1bb42028ae10b1a 0xc27982730a82 0x11407486ed0162))) (q (q (w 0x131400f40038026 0x114c456804f0006 0x151427d85050016 0xe009801500d6) (w 0x10fc005c1a50ed5 0x12cc020400d8a46 0x8fc2fa808f003a 0x3ba00ec6c30542)) (q (w 0x7e4a3827f04ce 0x7435983cf0ab2 0x2dc00f40298d86 0x188c00680290d6a) (w 0x5400180e70026 0xa602386c2801b 0x4c41fc8ae30f15 0x5940a48a0d0092))))) (q (q (q (q (w 0xde03b807f0bea 0x47c09682450be9 0x9fc213813100f6 0x1ad403880b71296) (w 0x84014804312e2 0x1ae40588037000e 0x1dc29186c30c96 0x8600981c10baa)) (q (w 0x4c010800b01d1 0x3ba005c5230c46 0x9fc115811f0192 0x1acc1e785590542) (w 0x7a00ec6c3003a 0x2c00e86b5121a 0xc361800d00ee 0x28f4220400b802a))) (q (q (w 0xc31180130016 0x1102001c0030d6e 0x4c0018a5b0c3a 0x13144c381668007) (w 0x2e00980030c62 0x140c009805d0c61 0xe001800b0c7a 0x27b2005c309026d)) (q (w 0x13ec30984470792 0xc00a82e50062 0x76228800a801b 0xc079800d0071) (w 0x7bc103400d802a 0xc164830900d2 0x202200ac003003a 0x1c1c482844709e2)))) (q (q (q (w 0xc00a84531426 0x4c00684bf0a9a 0xd5c17b866c802b 0xf3424985e51266) (w 0x163437086670796 0x12fc19586fb0dda 0x5401880070026 0x2fa00ec003001a)) (q (w 0x110c2648843007e 0xc24034800b094e 0x342a68031003a 0x1b143e7401d8006) (w 0x1c1c36780310dba 0x3425f8015003a 0x1102001c0030026 0x1f64262806d0a0a))) (q (q (w 0xc4006c0130006 0xec40448062802b 0x7628283b706e6 0x104400e82b7040d) (w 0x46c22a87b5081e 0xdbc35785050862 0x124c3f484f100da 0xd8c1498015118e)) (q (w 0x36001800d0eae 0x5603685050049 0x190c249804b0eb5 0x342918013002a) (w 0x17d2001c0030eae 0x8d2006ca0f0032 0x113409040158122 0x1d3400380030026))))))) (q (q (q (q (q (q (w 0x1dc058813e8033 0x25c00989d501d2 0x25c00980450006 0x8c433c401d8006) (w 0xf4400c401f8bea 0x5600180150102 0x662f482310c55 0xf2404985590bcd)) (q (w 0x1dac4cb85c906ea 0x1dc001807d0bf6 0x9c405e89b08043 0xc010867f0bde) (w 0x296c3a7801313aa 0x1f410c40218026 0x17d433c8a0f1202 0xf2010c0130042))) (q (q (w 0xa8400986390c4e 0x842f486310c6e 0x8600a892f129a 0x19e4012c0110d79) (w 0xa6009800313aa 0xa431583610c79 0x13c00c40298026 0x20433d8029003e)) (q (w 0x5600a892f0042 0x4f4104897b0259 0x49c088813500d2 0x66001844d020e) (w 0x24bc00e86370256 0xcc1384015802a 0xe844b7822703ae 0x14344e9843e803f)))) (q (q (q (w 0x57c118801e8043 0x28f4001876b11d6 0x5fc3b5401f8026 0x140425886048053) (w 0x254c33e4033808a 0xcc2f782710d16 0x7c00980030f4a 0x24bc00a801f0ef6)) (q (w 0x27540bf83a4803f 0x2040108013147a 0x4c00a801f000e 0x57c3b5401f925e) (w 0x8600989d500fa 0x19fc13880bd0cf9 0x8600180210bde 0x2752019c07d13a9))) (q (q (w 0x28c20582f30012 0x33c56b803304e2 0x4c01085450dfe 0x240401440098006) (w 0x4c00a8a3d0012 0x13a004c01f125e 0x3433c40218102 0x24040867b0042)) (q (w 0x264978013003e 0x240098015045d 0x74004c0090f22 0x99c09a400d925e) (w 0x190c0308134802b 0x3431b85e90006 0xc2c09b40098012 0x2a006c003089a))))) (q (q (q (q (w 0xc4004401f889a 0xa604c876a8043 0x22019c4730d0d 0x841c98003003e) (w 0xd8c231834a806f 0xe628086050bca 0xe42e7836300e9 0x25c009892d0ec2)) (q (w 0xe600480030656 0x22443ae837f07cd 0x1d34223803900ee 0x24001832b012e) (w 0x1a1c02a882e8073 0x25c08782c90c02 0x4c25f80030656 0x18040578686807b))) (q (q (w 0xf4040801f097e 0x25c0098039006e 0x7e00180090656 0x7c49b879108e5) (w 0x2419580970026 0x44568401f8006 0xcac04b874f0026 0x25c3a7876b0006)) (q (w 0x19f201bc0030656 0x1d3c01080370546 0xcac04b8021803e 0x1cb201cc0030012) (w 0xf603b83830392 0xe401e82a31361 0xcac04b801f0e9e 0xe4a01cc0030012)))) (q (q (q (w 0x1d3c01c844f051e 0x241958097003e 0x20401040398006 0x2419580970072) (w 0x1f405740218006 0x8426186850bfe 0xcac04b801f0026 0x4a010c0030012)) (q (w 0x2852014c0030052 0x1d3c01080290062 0x241958097003e 0x8a004c92f0006) (w 0x2754012401f92de 0x4a010c0130006 0x82008c0030022 0x6a011c0070116))) (q (q (w 0xd433f401b801a 0x5e00b876a804b 0x75c245812f0d3d 0xefc01783eb025a) (w 0x4c11a80770282 0xbe001844d028e 0x1c04589d505e1 0xbe00d8013005e)) (q (w 0x19f433c84c50545 0x6c009802f006b 0x1dec5928234805f 0xc009802f0e9a) (w 0x2e001844d0016 0xf1415b804d08e1 0x24017c48f0502 0x12041b440398006)))))) (q (q (q (q (q (w 0xc01c84b309ae 0x243a7802e8073 0x75401c402f8006 0xd9c043808315a2) (w 0x1d3c409807709b2 0x1fdc56780030012 0xe600987df0466 0x4c25981ad09ad)) (q (w 0xd9c01c82df005e 0x1dc041808709b2 0x1fdc0228813159e 0xc3ef8ad103be) (w 0x296c00b82330012 0x1af2017c74f0026 0x4640a6403981e2 0x4cc1b4859d08ae))) (q (q (w 0x20c0de81bf0072 0xbc010881b057e 0x296c3a780170466 0xd401180030026) (w 0x2c3a7801b0026 0x272c15b87bc802f 0xdc03b80510e76 0x151c00180090026)) (q (w 0x4c3ef89a715a2 0x1d8401640218e9e 0x6aa011c0130986 0x1dc028835b0966) (w 0xc004876b0046 0x2c3a7801b0042 0x440854017802e 0x5c00380250116)))) (q (q (q (w 0x2e00d800b0e9e 0x2c50a88950051 0x4600e800b8036 0x640088a1501f5) (w 0x6c0058097098a 0x1ada005c0030026 0x28bc3b584c50926 0x14343ab8013001a)) (q (w 0x2c080831d00da 0x24c09483ba801b 0x230a008c00b0ede 0x404006882d0f0a) (w 0x2c036831d0026 0xdac22184e8801b 0x147c26a871509de 0x75c28680030026))) (q (q (w 0x4cc00887d90b3a 0xc7400188270c7a 0xa4c1e789d10026 0x3431b800b00da) (w 0x1434006809900b2 0x1b40018013063a 0x1a4000400d8016 0x2c3b7800d0006)) (q (w 0x2a8c015881a8003 0x2e4ea843f0d86 0x22c21f803b0ed5 0x4611984a4801b) (w 0x3a00bc105004d 0x2c404983c900de 0x2c03b80270b92 0x2752007c0130006))))) (q (q (q (q (w 0x3c3bd8045002e 0xa02007c0030026 0xc007844700a6 0x2c009400f8012) (w 0x1c3a6808b0062 0x143b5400b801e 0x1a1c34588eb097e 0x400180130016)) (q (w 0x144b78066800b 0xf840d4400b8002 0x2400584470592 0xd9c1ca82808017) (w 0x275403b84d90eb2 0x6ec31285e50162 0xbcc1b883ad01d2 0xc00980450422))) (q (q (w 0x3e20585010012 0x3c3bd8475088d 0x1e943378ab50816 0x25bc00182130016) (w 0x32005c001000a 0x4c00580070e9a 0x2e000800512de 0x3a42e780b111b9)) (q (w 0x4c4e98679075a 0xc10980b90012 0x9dc306805b0cfa 0x19f4205839104ce) (w 0x2c33f86870d16 0x16000800512de 0x22c1d08011042d 0xcc0098a13074a)))) (q (q (q (w 0x113c001828f000e 0x143a780010026 0x1d3c000801e800f 0xa2002c007000a) (w 0x4315878f157e 0x6440654005800a 0xc0638009011e 0x2e00e8004800f)) (q (w 0x131402b80071431 0x1e0098003012e 0x15c00980f1012d 0x540c5400d8006) (w 0x190c00389c9001a 0xc002800b0c6e 0x420040058002 0x4c025876b000a))) (q (q (w 0x1b418e850d0002 0xc742868737000a 0x4c002804b00da 0x91408b40078002) (w 0x400380090006 0x1dbc08e81348003 0x40018007000a 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h62 h69 h79 h95 h96 h120 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2561585 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1325 82),(R Z2327 u125 125),Z3935⟩,⟨Z522,(R u63 (R u32 Z1557 32) 63),Z2647,Z4042⟩,⟨(R u32 Z787 32),(R u69 Z1887 69),(R u63 Z3025 63),Z4155⟩,⟨(R u69 Z1065 69),Z2096,Z3517,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1381,(R (R Z2378 u112 112) u126 126),Z3956⟩,⟨Z606,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R Z2747 u119 119) u125 125),(R Z4063 u124 124)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R (R Z3096 u64 64) u188 188),(R u82 Z906 82)⟩,⟨Z1135,(R u98 Z2157 98),Z3642,Z1135⟩⟩,⟨⟨Z317,Z1418,(R (R Z2460 u64 64) u176 176),(R Z3978 u79 79)⟩,⟨(R Z643 u5 5),Z1769,(R u63 Z2823 63),Z4111⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1984 u167 167),(R (R (R u62 Z3200 62) u64 64) u190 190),(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1190 32),(R (R Z2217 u111 111) u123 123),Z3854,(R u32 Z1190 32)⟩⟩,⟨⟨Z405,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4022⟩,⟨Z722,(R u98 Z1829 98),(R Z2938 u185 185),(R Z4131 u124 124)⟩,⟨(R u82 Z1010 82),Z2044,Z3323,(R u82 Z1010 82)⟩,⟨Z1260,Z2253,Z3913,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1332 82),Z2331,Z3941⟩,⟨Z530,(R u63 Z1568 63),(R u120 Z2679 120),Z4047⟩,⟨Z795,(R u69 Z1894 69),(R u63 Z3035 63),(R Z4165 u124 124)⟩,⟨(R u18 Z1087 18),(R (R Z2115 u73 73) u97 97),Z3553,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1393 u95 95) u123 123),(R u63 Z2388 63),(R Z3963 u79 79)⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),(R Z4085 u112 112)⟩,⟨(R u82 Z912 82),Z1955,(R u63 (R u62 Z3128 62) 63),(R u82 Z912 82)⟩,⟨(R Z1151 u151 151),Z2166,Z3697,(R Z1151 u151 151)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1446 u96 96) u124 124),Z2512,Z3985⟩,⟨(R u69 Z664 69),Z1789,(R u128 (R u120 Z2899 120) 128),Z4116⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),(R u63 Z3239 63),(R u18 Z971 18)⟩,⟨Z1211,Z2223,Z3896,Z1211⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1501 32),Z2597,Z4026⟩,⟨(R Z748 u143 143),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),(R Z4136 u112 112)⟩,⟨Z1025,(R Z2059 u112 112),Z3328,Z1025⟩,⟨Z1274,Z2276,(R Z3919 u79 79),Z1274⟩⟩⟩,⟨⟨⟨Z185,Z1350,(R u62 Z2337 62),Z3947⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u63 Z1573 63),Z2701,Z4054⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1906 34),Z3075,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3582,(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1400 32),(R u63 Z2396 63),(R Z3969 u79 79)⟩,⟨Z618,(R u98 Z1739 98),(R Z2776 u56 56),(R Z4099 u124 124)⟩,⟨Z926,Z1962,(R u63 Z3138 63),Z926⟩,⟨Z1161,(R Z2191 u171 171),Z3765,Z1161⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R Z1469 u157 157),(R (R Z2538 u81 81) u97 97),(R Z3999 u112 112)⟩,⟨Z707,Z1799,(R u128 (R u120 Z2903 120) 128),Z4121⟩,⟨(R u18 Z983 18),Z2013,(R u63 Z3243 63),(R u18 Z983 18)⟩,⟨(R u120 Z1218 120),Z2230,Z3902,(R u120 Z1218 120)⟩⟩,⟨⟨Z497,(R u62 Z1510 62),(R Z2620 u179 179),Z4031⟩,⟨Z779,Z1855,(R u62 Z2966 62),Z4142⟩,⟨Z1051,Z2077,Z3488,Z1051⟩,⟨Z1288,(R Z2300 u173 173),Z3924,Z1288⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1366 u155 155),(R u62 Z2345 62),(R Z3952 u112 112)⟩,⟨(R Z588 u140 140),(R u32 Z1623 32),(R Z2726 u181 181),Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3091,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3635,(R u82 Z1120 82)⟩⟩,⟨⟨Z305,(R u32 Z1407 32),Z2448,(R Z3973 u79 79)⟩,⟨Z628,Z1751,(R Z2804 u126 126),Z4106⟩,⟨Z948,Z1977,(R u62 Z3186 62),Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2198,Z3799,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z401,Z1481,(R u34 (R u18 Z2560 18) 34),(R Z4013 u124 124)⟩,⟨Z718,(R Z1824 u164 164),Z2912,Z4126⟩,⟨(R u82 Z999 82),Z2029,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z999 82)⟩,⟨Z1239,Z2236,Z3908,Z1239⟩⟩,⟨⟨Z513,Z1532,(R (R Z2641 u119 119) u123 123),Z4038⟩,⟨(R u32 Z783 32),Z1880,(R (R Z3017 u124 124) u126 126),Z4148⟩,⟨Z1058,Z2088,Z3495,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3930,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3937⟩,⟨Z524,(R u63 (R u32 Z1560 32) 63),Z2655,Z4043⟩,⟨(R u32 Z789 32),(R u69 Z1888 69),(R u63 Z3029 63),(R Z4156 u124 124)⟩,⟨(R u69 Z1069 69),Z2102,Z3521,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3958⟩,⟨Z611,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z4079⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R u63 (R u62 Z3125 62) 63),(R u82 Z907 82)⟩,⟨Z1136,(R u98 Z2160 98),Z3651,Z1136⟩⟩,⟨⟨Z318,Z1423,Z2488,(R (R Z3979 u79 79) u124 124)⟩,⟨(R u69 Z652 69),Z1777,(R u63 Z2824 63),(R Z4112 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),Z1997,(R (R (R u62 Z3201 62) u64 64) u190 190),(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1196 32),(R (R Z2219 u111 111) u123 123),Z3866,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z4023⟩,⟨Z723,(R u98 Z1836 98),Z2958,(R Z4133 u112 112)⟩,⟨(R u82 Z1011 82),(R u120 Z2047 120),Z3324,(R u82 Z1011 82)⟩,⟨Z1262,Z2258,Z3915,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1341,(R u62 Z2332 62),Z3943⟩,⟨Z531,(R u63 Z1569 63),(R u120 Z2680 120),(R Z4048 u124 124)⟩,⟨(R u32 Z796 32),(R u69 Z1898 69),(R u63 Z3036 63),(R u32 Z796 32)⟩,⟨(R u18 Z1089 18),(R (R Z2116 u73 73) u97 97),Z3559,(R u18 Z1089 18)⟩⟩,⟨⟨(R u69 Z244 69),Z1394,(R u63 Z2390 63),(R Z3964 u79 79)⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),Z2753,Z4091⟩,⟨(R u82 Z914 82),Z1958,(R u63 Z3135 63),(R u82 Z914 82)⟩,⟨(R Z1153 u151 151),Z2170,Z3703,(R Z1153 u151 151)⟩⟩,⟨⟨(R u69 Z330 69),Z1447,Z2513,Z3993⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1794 u67 67) u97 97),(R u128 (R u120 Z2900 120) 128),Z4117⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3240 63),(R u18 Z972 18)⟩,⟨(R u120 Z1212 120),Z2224,(R Z3897 u79 79),(R u120 Z1212 120)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1502 32),(R Z2615 u179 179),Z4027⟩,⟨(R Z749 u143 143),(R u98 Z1841 98),(R Z2963 u125 125),(R Z4138 u112 112)⟩,⟨Z1038,Z2064,Z3385,Z1038⟩,⟨(R (R Z1282 u73 73) u81 81),Z2283,Z3920,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1351,(R u62 Z2339 62),Z3949⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u32 Z1607 32),Z2706,Z4055⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1910 34),Z3081,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3613,(R u82 Z1109 82)⟩⟩,⟨⟨Z287,(R u32 Z1401 32),(R u63 Z2398 63),(R Z3970 u79 79)⟩,⟨Z619,(R u98 Z1742 98),(R u120 Z2782 120),Z4103⟩,⟨Z935,Z1965,(R u63 Z3139 63),Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2193 u171 171),Z3773,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z353,(R Z1470 u157 157),(R (R Z2539 u81 81) u97 97),Z4005⟩,⟨Z713,(R u34 Z1800 34),(R u120 Z2904 120),(R Z4122 u124 124)⟩,⟨(R u18 Z985 18),Z2016,(R u63 Z3244 63),(R u18 Z985 18)⟩,⟨(R u120 Z1224 120),Z2231,Z3904,(R u120 Z1224 120)⟩⟩,⟨⟨Z498,(R u62 (R u32 Z1513 32) 62),Z2624,(R Z4032 u124 124)⟩,⟨(R u32 Z780 32),Z1866,(R u62 Z2972 62),Z4143⟩,⟨(R u69 Z1052 69),Z2080,Z3489,(R u69 Z1052 69)⟩,⟨(R u18 Z1290 18),(R Z2302 u173 173),Z3926,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1367 u155 155),Z2362,Z3953⟩,⟨(R Z590 u140 140),(R (R (R u32 Z1628 32) u64 64) u160 160),Z2732,Z4059⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R (R Z3092 u64 64) u188 188),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u98 Z2151 98),Z3637,Z1126⟩⟩,⟨⟨Z308,(R u32 Z1411 32),(R (R Z2456 u64 64) u176 176),(R Z3974 u79 79)⟩,⟨Z630,Z1754,(R u63 Z2817 63),Z4107⟩,⟨Z950,(R Z1979 u167 167),(R u62 Z3187 62),Z950⟩,⟨Z1182,Z2200,Z3813,Z1182⟩⟩,⟨⟨Z402,Z1490,(R u34 (R u18 Z2561 18) 34),Z4017⟩,⟨Z719,(R u98 Z1826 98),(R Z2933 u185 185),Z4127⟩,⟨(R u82 Z1000 82),(R u120 Z2040 120),Z3317,(R u82 Z1000 82)⟩,⟨Z1242,Z2240,(R Z3909 u112 112),Z1242⟩⟩,⟨⟨Z517,Z1534,(R (R Z2642 u119 119) u123 123),Z4039⟩,⟨Z784,Z1881,(R u63 Z3019 63),(R Z4149 u124 124)⟩,⟨(R u69 Z1059 69),Z2089,Z3496,(R u69 Z1059 69)⟩,⟨(R u82 Z1319 82),(R Z2324 u111 111),(R Z3931 u112 112),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),Z2329,(R Z3938 u124 124)⟩,⟨Z525,(R u63 (R u32 Z1562 32) 63),Z2656,Z4044⟩,⟨(R u32 Z791 32),Z1892,(R u63 Z3030 63),Z4159⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3524,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1390 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),(R Z3959 u124 124)⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z4081⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R u63 (R u62 Z3126 62) 63),(R u82 Z909 82)⟩,⟨Z1139,(R u98 Z2161 98),Z3661,Z1139⟩⟩,⟨⟨Z320,Z1428,Z2499,Z3981⟩,⟨(R u69 Z653 69),Z1778,(R u63 Z2826 63),Z4114⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),(R u63 Z3237 63),(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3868,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2594,Z4024⟩,⟨Z735,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),(R Z4134 u112 112)⟩,⟨Z1021,(R u120 Z2053 120),Z3325,Z1021⟩,⟨Z1265,(R (R Z2270 u112 112) u124 124),(R Z3916 u124 124),Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1344,Z2333,Z3944⟩,⟨Z536,(R u63 Z1571 63),(R Z2697 u124 124),Z4051⟩,⟨(R u32 Z797 32),(R Z1899 u97 97),(R u63 Z3037 63),(R u32 Z797 32)⟩,⟨(R u18 Z1094 18),Z2117,Z3560,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z275 69),(R u32 Z1395 32),(R u63 Z2392 63),(R Z3965 u79 79)⟩,⟨Z616,(R u98 Z1735 98),(R u62 Z2761 62),Z4093⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1959,(R u63 Z3136 63),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R Z1154 u151 151),Z2174,Z3706,(R Z1154 u151 151)⟩⟩,⟨⟨Z336,Z1455,Z2525,Z3995⟩,⟨Z671,(R (R Z1795 u67 67) u97 97),(R u120 Z2901 120),Z4118⟩,⟨(R u18 Z973 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3241 63),(R u18 Z973 18)⟩,⟨Z1214,Z2228,Z3900,Z1214⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1503 32),(R Z2616 u179 179),Z4028⟩,⟨(R Z750 u143 143),Z1850,(R (R Z2964 u123 123) u125 125),(R (R Z4139 u112 112) u124 124)⟩,⟨(R Z1046 u5 5),Z2065,Z3428,(R Z1046 u5 5)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2297 u173 173),Z3922,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1363 u155 155),(R u62 Z2341 62),Z3950⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u32 Z1617 32),Z2707,(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),Z3085,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3632,(R u82 Z1113 82)⟩⟩,⟨⟨Z288,Z1404,(R u63 Z2401 63),(R Z3971 u79 79)⟩,⟨Z621,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2783 120),Z4104⟩,⟨Z938,Z1968,(R u63 Z3140 63),Z938⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2195 u171 171),Z3774,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z362,(R Z1471 u157 157),(R u34 (R u18 Z2551 18) 34),Z4007⟩,⟨Z716,(R u34 Z1810 34),(R u128 (R u120 Z2905 120) 128),(R Z4124 u112 112)⟩,⟨(R u82 Z997 82),Z2020,(R u63 Z3245 63),(R u82 Z997 82)⟩,⟨(R u120 Z1227 120),Z2233,Z3906,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u62 (R u32 Z1515 32) 62),Z2630,Z4034⟩,⟨Z781,(R Z1874 u5 5),(R u62 Z2978 62),Z4144⟩,⟨Z1053,Z2083,Z3491,Z1053⟩,⟨(R u18 Z1293 18),Z2307,Z3928,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1369,Z2364,Z3954⟩,⟨Z593,(R (R (R u32 Z1629 32) u64 64) u160 160),Z2736,Z4060⟩,⟨(R u18 Z894 18),(R u98 Z1936 98),(R (R Z3093 u64 64) u188 188),(R u18 Z894 18)⟩,⟨Z1129,(R u98 Z2152 98),Z3639,Z1129⟩⟩,⟨⟨Z309,(R u32 Z1412 32),(R (R Z2458 u64 64) u176 176),(R Z3975 u79 79)⟩,⟨Z631,Z1763,(R u63 Z2820 63),Z4108⟩,⟨Z952,(R Z1982 u167 167),(R (R (R u62 Z3198 62) u64 64) u190 190),Z952⟩,⟨(R u32 Z1184 32),Z2205,Z3816,(R u32 Z1184 32)⟩⟩,⟨⟨Z403,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z4018⟩,⟨Z720,(R u98 Z1827 98),(R Z2934 u185 185),Z4128⟩,⟨(R u82 Z1007 82),Z2041,Z3318,(R u82 Z1007 82)⟩,⟨Z1248,Z2241,Z3911,Z1248⟩⟩,⟨⟨Z518,(R (R Z1548 u96 96) u126 126),(R (R Z2645 u119 119) u123 123),Z4040⟩,⟨(R u32 Z785 32),(R u69 Z1882 69),(R u63 Z3023 63),(R Z4150 u124 124)⟩,⟨(R u69 Z1063 69),Z2091,Z3498,(R u69 Z1063 69)⟩,⟨(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3932,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1331 82),Z2330,(R Z3940 u79 79)⟩,⟨Z529,(R u63 (R u32 Z1563 32) 63),(R Z2670 u56 56),Z4045⟩,⟨(R u32 Z793 32),(R u69 Z1893 69),(R u63 Z3031 63),(R Z4160 u124 124)⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3546,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),(R Z3961 u79 79)⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z4083⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R u63 (R u62 Z3127 62) 63),(R u82 Z910 82)⟩,⟨Z1148,(R u98 Z2163 98),Z3670,Z1148⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1442 u96 96) u124 124),Z2511,Z3983⟩,⟨Z654,Z1780,(R u128 (R u120 Z2896 120) 128),(R Z4115 u112 112)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2006 u111 111),(R u63 Z3238 63),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1205 u56 56),(R (R Z2222 u111 111) u123 123),Z3895,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1500,Z2595,(R Z4025 u112 112)⟩,⟨(R Z747 u143 143),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),(R Z4135 u112 112)⟩,⟨Z1023,(R u120 Z2056 120),Z3327,Z1023⟩,⟨Z1268,(R (R Z2275 u112 112) u124 124),Z3918,Z1268⟩⟩⟩,⟨⟨⟨Z184,Z1349,(R u62 Z2335 62),Z3945⟩,⟨Z548,(R u63 Z1572 63),Z2700,Z4053⟩,⟨Z814,Z1905,Z3074,Z814⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3561,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u32 Z1399 32),(R u63 Z2394 63),(R Z3967 u79 79)⟩,⟨Z617,(R u98 Z1736 98),(R u62 Z2762 62),Z4097⟩,⟨Z917,Z1961,(R u63 Z3137 63),Z917⟩,⟨(R Z1155 u151 151),Z2180,Z3756,(R Z1155 u151 151)⟩⟩,⟨⟨(R u69 Z342 69),Z1467,(R (R Z2537 u81 81) u97 97),Z3997⟩,⟨Z701,(R (R Z1796 u67 67) u97 97),(R u128 (R u120 Z2902 120) 128),Z4119⟩,⟨(R u18 Z981 18),Z2011,(R u63 Z3242 63),(R u18 Z981 18)⟩,⟨(R u120 Z1215 120),Z2229,Z3901,(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z426 1),(R u62 (R u32 Z1504 32) 62),(R Z2619 u179 179),Z4029⟩,⟨Z777,Z1852,Z2965,Z4141⟩,⟨(R Z1048 u5 5),Z2076,Z3447,(R Z1048 u5 5)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2299 u173 173),Z3923,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1364 u155 155),(R u62 Z2343 62),Z3951⟩,⟨Z565,(R u32 Z1618 32),(R Z2724 u181 181),Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),Z3087,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3633,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u32 Z1406 32),(R u63 Z2402 63),(R (R Z3972 u79 79) u112 112)⟩,⟨Z622,Z1746,(R u120 Z2795 120),(R Z4105 u112 112)⟩,⟨Z941,Z1974,(R u62 Z3184 62),Z941⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2196 u171 171),Z3794,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R Z1473 u157 157),(R u34 (R u18 Z2557 18) 34),Z4011⟩,⟨Z717,(R u34 Z1812 34),(R u120 (R Z2908 u119 119) 120),Z4125⟩,⟨(R u82 Z998 82),Z2026,(R u63 Z3246 63),(R u82 Z998 82)⟩,⟨Z1235,Z2235,Z3907,Z1235⟩⟩,⟨⟨Z512,(R u62 (R u32 Z1516 32) 62),Z2636,Z4036⟩,⟨Z782,(R Z1875 u5 5),Z3001,Z4147⟩,⟨(R u69 Z1057 69),Z2086,Z3493,(R u69 Z1057 69)⟩,⟨(R u18 Z1299 18),Z2309,Z3929,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1370,(R (R Z2376 u112 112) u126 126),Z3955⟩,⟨Z600,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2745,Z4062⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z3094 u64 64) u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1132,(R u98 Z2154 98),Z3641,Z1132⟩⟩,⟨⟨Z310,(R u32 Z1413 32),(R (R Z2459 u64 64) u176 176),(R Z3976 u79 79)⟩,⟨Z634,Z1766,(R u63 Z2821 63),Z4109⟩,⟨Z961,(R Z1983 u167 167),(R (R (R u62 Z3199 62) u64 64) u190 190),Z961⟩,⟨(R u32 Z1187 32),Z2211,Z3823,(R u32 Z1187 32)⟩⟩,⟨⟨Z404,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4020⟩,⟨Z721,(R u98 Z1828 98),(R Z2935 u185 185),Z4130⟩,⟨(R u82 Z1009 82),(R u120 Z2043 120),Z3321,(R u82 Z1009 82)⟩,⟨Z1259,Z2242,Z3912,Z1259⟩⟩,⟨⟨Z519,(R (R Z1552 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),(R Z4041 u112 112)⟩,⟨Z786,Z1886,(R u63 Z3024 63),Z4153⟩,⟨Z1064,Z2093,Z3503,Z1064⟩,⟨(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3934,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
