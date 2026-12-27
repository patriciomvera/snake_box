import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1532079) (lf 1135043461982863540) (lf 141838208024582)) (node (lf 954862087250813074) (lf 1080987069898653896) (lf 3318163) (lf 954862087250813074)) (node (lf 53328528777241) (lf 68725987057741) (lf 126458199326806) (lf 53328528777241)) (node (lf 1466419) (lf 136904835670185) (lf 1466419) (lf 1466419))) (node (node (lf 92919001325703) (lf 127008023060679) (lf 16712114409) (lf 92919001325703)) (node (lf 118209782145159) (lf 6241820693) (lf 102264782405656) (lf 118209782145159)) (node (lf 56628540203047) (lf 139103322218653) (lf 138554572243056) (lf 56628540203047)) (node (lf 12685090997) (lf 68727060930667) (lf 12685090997) (lf 12685090997))) (node (node (lf 2080514063) (lf 13758980235) (lf 139104597409980) (lf 2080514063)) (node (lf 12550643867) (lf 118211661586583) (lf 131951999451166) (lf 12550643867)) (node (lf 15637749897) (lf 15101305041) (lf 15637749897) (lf 15637749897)) (node (lf 66524279136281) (lf 7584210991) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7674638256168252850316) (lf 495439944442494990) (lf 8658034801) (lf 7674638256168252850316)) (node (lf 423355959239458830) (lf 16711950489) (lf 1523770) (lf 423355959239458830)) (node (lf 495422350444281894) (lf 128108608643271) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 12550824107) (lf 134706483716307) (lf 12550824107) (lf 12550824107)))) (node (node (node (lf 9799024774) (lf 1433759) (lf 8121147495) (lf 9799024774)) (node (lf 47830836387863) (lf 63227757748243) (lf 3219847) (lf 47830836387863)) (node (lf 123705863954589) (lf 15101305037) (lf 131956428636256) (lf 123705863954589)) (node (lf 133603213615283) (lf 1925227) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 900812294652559497) (lf 126457260597382) (lf 8389615723) (lf 900812294652559497)) (node (lf 252219172996694024) (lf 14295916693) (lf 138548666662936) (lf 252219172996694024)) (node (lf 127005875314855) (lf 6510338135) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 139104127639757) (lf 1499191) (lf 1499191))) (node (node (lf 3154239499) (lf 6241787981) (lf 1056891) (lf 3154239499)) (node (lf 12550627475) (lf 14430150809) (lf 126455514972206) (lf 12550627475)) (node (lf 102815948431499) (lf 1859683) (lf 102815948431499) (lf 102815948431499)) (node (lf 136901614297257) (lf 909415) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 3422773267) (lf 1712209) (lf 3187075) (lf 3422773267)) (node (lf 10805829775) (lf 1117010369560772760) (lf 131953878499386) (lf 10805829775)) (node (lf 11879702699) (lf 127558852821158) (lf 11879702699) (lf 11879702699)) (node (lf 1548349) (lf 134156727894194) (lf 1548349) (lf 1548349)))) (node (node (node (lf 10134610055) (lf 1745097) (lf 7986896983) (lf 10134610055)) (node (lf 47832446984199) (lf 14295916691) (lf 102264245534736) (lf 47832446984199)) (node (lf 123705863938193) (lf 14832803997) (lf 131956831289446) (lf 123705863938193)) (node (lf 1089973376620331187) (lf 130307900334251) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 11476885643) (lf 15638012103) (lf 8255266875) (lf 11476885643)) (node (lf 32437673615379) (lf 16443482325) (lf 138548935098396) (lf 32437673615379)) (node (lf 1035923583082487942) (lf 6376054815) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 531454995955236886) (lf 139104396091565) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 87420906365067) (lf 13758980237) (lf 1007711) (lf 87420906365067)) (node (lf 8117288054694580748428) (lf 16711868617) (lf 1490998) (lf 8117288054694580748428)) (node (lf 11879686315) (lf 133606435250403) (lf 11879686315) (lf 11879686315)) (node (lf 549472143847866410) (lf 132506990739664) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 14161207443) (lf 7583965201) (lf 3211559) (lf 14161207443)) (node (lf 1318945) (lf 14161633435) (lf 1753174) (lf 1318945)) (node (lf 1450033) (lf 66528037642343) (lf 1450033) (lf 1450033)) (node (lf 103916399599773) (lf 68727597867123) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 13355901063) (lf 5839069255) (lf 7986667575) (lf 13355901063)) (node (lf 100615582834823) (lf 16309182611) (lf 138548129792016) (lf 100615582834823)) (node (lf 1482921) (lf 139103322218709) (lf 131957099724906) (lf 1482921)) (node (lf 12416622771) (lf 129758144315562) (lf 12416622771) (lf 12416622771))) (node (node (lf 95118293082253) (lf 1908937) (lf 139104664527069) (lf 95118293082253)) (node (lf 102814874558611) (lf 531476438915268630) (lf 117658348077086) (lf 102814874558611)) (node (lf 12416589993) (lf 436900847076114464) (lf 12416589993) (lf 12416589993)) (node (lf 12282290327) (lf 1135039063399170220) (lf 12282290327) (lf 12282290327))) (node (node (lf 96217938911367) (lf 15906611405) (lf 576527830432464990) (lf 96217938911367)) (node (lf 1302559) (lf 15101239449) (lf 131953610063926) (lf 1302559)) (node (lf 15906250925) (lf 1892455) (lf 15906250925) (lf 15906250925)) (node (lf 12685107371) (lf 132506722107568) (lf 12685107371) (lf 12685107371))) (node (node (lf 7748434236364146507923) (lf 132506252353737) (lf 3293509) (lf 7748434236364146507923)) (node (lf 18144022437905) (lf 14765605018) (lf 1966192) (lf 18144022437905)) (node (lf 132503030849681) (lf 136904835915977) (lf 132503030849681) (lf 132503030849681)) (node (lf 139100905906333) (lf 139104664576213) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1138823) (lf 1532063) (lf 1117027414004367540) (lf 1138823)) (node (lf 1237015) (lf 1008921229187940496) (lf 3309923) (lf 1237015)) (node (lf 53328528777233) (lf 68725987057693) (lf 136353804124246) (lf 53328528777233)) (node (lf 63225878470707) (lf 1080992019110232232) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 92919001391241) (lf 118210990497927) (lf 16712114361) (lf 92919001391241)) (node (lf 6715326495144419672198) (lf 1745107) (lf 1245208) (lf 6715326495144419672198)) (node (lf 10847144907794660253702) (lf 139103053717661) (lf 136355683172466) (lf 10847144907794660253702)) (node (lf 16443187381) (lf 139104396091627) (lf 16443187381) (lf 16443187381))) (node (node (lf 3154255887) (lf 15772246155) (lf 139104597278908) (lf 3154255887)) (node (lf 10671579283) (lf 118211594469526) (lf 136350046027806) (lf 10671579283)) (node (lf 8560118009301034123400) (lf 15101304993) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107974297) (lf 7449960551) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7674638256168252850312) (lf 495447641426575374) (lf 8658034785) (lf 7674638256168252850312)) (node (lf 423355959239426062) (lf 16711753881) (lf 123157785346106) (lf 423355959239426062)) (node (lf 495422350444281870) (lf 128108608643239) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 12550824091) (lf 134706483585203) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 2617368583) (lf 102266796621982) (lf 8121147479) (lf 2617368583)) (node (lf 47832447000599) (lf 14430150867) (lf 83572547584016) (lf 47832447000599)) (node (lf 123705863954577) (lf 16980386013) (lf 136354475212896) (lf 123705863954577)) (node (lf 133602945163411) (lf 4501501009324950700074) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812062219) (lf 5436416071) (lf 8389615675) (lf 1812062219)) (node (lf 6789122479188201341064) (lf 1810645) (lf 1277980) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 794719) (lf 127005338427527) (lf 127005338427527)) (node (lf 531455546046693414) (lf 139104127639725) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 25840603750407) (lf 14027432139) (lf 1056887) (lf 25840603750407)) (node (lf 12550627467) (lf 15101255881) (lf 131953073193006) (lf 12550627467)) (node (lf 129204361715851) (lf 63229100089443) (lf 129204361715851) (lf 129204361715851)) (node (lf 136901614297241) (lf 7449927727) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 5570256915) (lf 6510223437) (lf 3195139) (lf 5570256915)) (node (lf 10671579287) (lf 14832787659) (lf 133053390143546) (lf 10671579287)) (node (lf 11879702695) (lf 127558852591782) (lf 11879702695) (lf 11879702695)) (node (lf 68723570860061) (lf 134156727763122) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 7986896951) (lf 11208351879)) (node (lf 100615582834835) (lf 16309215443) (lf 1179664) (lf 100615582834835)) (node (lf 123705863905425) (lf 16980353229) (lf 133056342933606) (lf 123705863905425)) (node (lf 1089971177462849682) (lf 129207851638955) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624369291) (lf 13490512009) (lf 2072701) (lf 13624369291)) (node (lf 32437673615371) (lf 1761367) (lf 100066161770526) (lf 32437673615371)) (node (lf 1035927981531652230) (lf 778271) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12416639155) (lf 132507057627309) (lf 12416639155) (lf 12416639155))) (node (node (lf 96216999387275) (lf 14832771277) (lf 974959) (lf 96216999387275)) (node (lf 8117414157133615939732) (lf 14430052505) (lf 117659958689846) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 15705358563) (lf 12684992683) (lf 12684992683)) (node (lf 549472143847866394) (lf 132506990739632) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 12013756563) (lf 132506252353741) (lf 3309875) (lf 12013756563)) (node (lf 18144022470681) (lf 14765670602) (lf 1835104) (lf 18144022470681)) (node (lf 62125695688721) (lf 136905372803303) (lf 62125695688721) (lf 62125695688721)) (node (lf 139100906021037) (lf 139104933028083) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13356032135) (lf 6912925767) (lf 2039929) (lf 13356032135)) (node (lf 118207768879239) (lf 1089988771796639890) (lf 85772107743256) (lf 118207768879239)) (node (lf 1482925) (lf 123709890928797) (lf 133056611369066) (lf 1482925)) (node (lf 12685058227) (lf 1062978719843958954) (lf 12685058227) (lf 12685058227))) (node (node (lf 112710479126669) (lf 1646729) (lf 139104664395965) (lf 112710479126669)) (node (lf 10537361555) (lf 4353854987594686316566) (lf 123155906297886) (lf 10537361555)) (node (lf 11879653513) (lf 576514084926357536) (lf 11879653513) (lf 11879653513)) (node (lf 828762948696850582) (lf 7584211051) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 6493974569610265067656) (lf 14832738445) (lf 8658067577) (lf 6493974569610265067656)) (node (lf 18144022421519) (lf 16711852185) (lf 133053121708086) (lf 18144022421519)) (node (lf 12684992653) (lf 4353927054535982596134) (lf 12684992653) (lf 12684992653)) (node (lf 12685107355) (lf 1990771) (lf 12685107355) (lf 12685107355))) (node (node (lf 86321931657363) (lf 123709085524113) (lf 3342661) (lf 86321931657363)) (node (lf 53328528793625) (lf 14094516378) (lf 1982578) (lf 53328528793625)) (node (lf 132503030833297) (lf 136904835915945) (lf 132503030833297) (lf 132503030833297)) (node (lf 851282596235411612) (lf 139104664576181) (lf 851282596235411612) (lf 851282596235411612))))) (node (node (node (node (lf 1204359) (lf 1499311) (lf 1135043461982617780) (lf 1204359)) (node (lf 17044108140551) (lf 1080978823225868432) (lf 3342691) (lf 17044108140551)) (node (lf 53328528744465) (lf 12839492372788570325020) (lf 126458870415456) (lf 53328528744465)) (node (lf 11289920815357093109778) (lf 1117020816129196200) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 110511187435657) (lf 127008023044231) (lf 136905574121656) (lf 110511187435657)) (node (lf 1253401) (lf 14832804051) (lf 117657945423896) (lf 1253401)) (node (lf 127005338443943) (lf 139103053652125) (lf 138554706460786) (lf 127005338443943)) (node (lf 12685058197) (lf 132507057873101) (lf 12685058197) (lf 12685058197))) (node (node (lf 25840603750411) (lf 128656552321162) (lf 139104060407996) (lf 25840603750411)) (node (lf 10671579275) (lf 15101255893) (lf 138549069316126) (lf 10671579275)) (node (lf 1400875) (lf 15101206689) (lf 1400875) (lf 1400875)) (node (lf 136901614297269) (lf 909419) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 7674638256168252833928) (lf 495447641426542606) (lf 8657969249) (lf 7674638256168252833928)) (node (lf 423355409148067854) (lf 1117015867253227720) (lf 126456320278586) (lf 423355409148067854)) (node (lf 495422350444249102) (lf 128108608413863) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 12550758555) (lf 133605898215603) (lf 12550758555) (lf 12550758555)))) (node (node (node (lf 4764917767) (lf 178126521466952) (lf 8121147447) (lf 4764917767)) (node (lf 47832446984211) (lf 133605092925651) (lf 85771570872336) (lf 47832446984211)) (node (lf 88521223381137) (lf 15101304989) (lf 138553498501216) (lf 88521223381137)) (node (lf 133603213598867) (lf 4501501008774590709802) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 11476787339) (lf 5436416009) (lf 8255332459) (lf 11476787339)) (node (lf 1269787) (lf 2007253) (lf 126454307012636) (lf 1269787)) (node (lf 127005875298439) (lf 6510338079) (lf 127005875298439) (lf 127005875298439)) (node (lf 531455546046693398) (lf 130307900154029) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 2080497671) (lf 14832738507) (lf 1056879) (lf 2080497671)) (node (lf 6862900449933387776138) (lf 16711950551) (lf 136351119769646) (lf 6862900449933387776138)) (node (lf 837765199746654346) (lf 194620672491619) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 833265998702641304) (lf 909359) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 10403111059) (lf 6510223433) (lf 3293443) (lf 10403111059)) (node (lf 10671579279) (lf 14832787611) (lf 136351925076026) (lf 10671579279)) (node (lf 11745452199) (lf 127008761233574) (lf 11745452199) (lf 11745452199)) (node (lf 103916399665309) (lf 133605831098546) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 13355835527) (lf 14228750536) (lf 7986798679) (lf 13355835527)) (node (lf 118207768879251) (lf 14430134419) (lf 128652524994576) (lf 118207768879251)) (node (lf 725166411895472272) (lf 14832738461) (lf 136354877866086) (lf 725166411895472272)) (node (lf 1089973376486105234) (lf 129758144512202) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13624500363) (lf 1712329) (lf 4722929499901061333084) (lf 13624500363)) (node (lf 87421711769739) (lf 531476438915366982) (lf 102265185058846) (lf 87421711769739)) (node (lf 11879653543) (lf 1843297) (lf 11879653543) (lf 11879653543)) (node (lf 12282388631) (lf 139104127393965) (lf 12282388631) (lf 12282388631))) (node (node (lf 87420906365063) (lf 15906513101) (lf 974943) (lf 87420906365063)) (node (lf 8117414157133615939724) (lf 16711868569) (lf 126456051843126) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 16242229475) (lf 15906218155) (lf 15906218155)) (node (lf 549471593488007194) (lf 1085497268139327664) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 14161240211) (lf 123709085556881) (lf 3350935) (lf 14161240211)) (node (lf 18144022470673) (lf 120960373571738) (lf 1884262) (lf 18144022470673)) (node (lf 132503030849709) (lf 132506789404873) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021021) (lf 136905641320661) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 7305658333200028598407) (lf 5839052807) (lf 576527280676700216) (lf 7305658333200028598407)) (node (lf 118208171532435) (lf 6241820755) (lf 86871619387416) (lf 118208171532435)) (node (lf 12081004712) (lf 139103322218701) (lf 136355146301546) (lf 12081004712)) (node (lf 12148170901) (lf 129207784521898) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 1663051) (lf 139104127525053) (lf 1171471)) (node (lf 102814874558603) (lf 14430134471) (lf 126454441230366) (lf 102814874558603)) (node (lf 15637815465) (lf 4722803383716721328160) (lf 15637815465) (lf 15637815465)) (node (lf 1515577) (lf 7584211047) (lf 1515577) (lf 1515577))) (node (node (lf 7674566190327676371080) (lf 15906480269) (lf 8658067569) (lf 7674566190327676371080)) (node (lf 17044242358287) (lf 16711950537) (lf 136351656640566) (lf 17044242358287)) (node (lf 15906349229) (lf 4353927054535982366758) (lf 15906349229) (lf 15906349229)) (node (lf 103916399648939) (lf 4501537042520553046098) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 99516339658901) (lf 132505178546321) (lf 3342663) (lf 99516339658901)) (node (lf 53328528793617) (lf 1810525) (lf 2031736) (lf 53328528793617)) (node (lf 132503030800529) (lf 136905372803273) (lf 132503030800529) (lf 132503030800529)) (node (lf 1135011022429913260) (lf 139104933028053) (lf 1135011022429913260) (lf 1135011022429913260))))) (node (node (node (node (lf 1204363) (lf 1499295) (lf 8121147507) (lf 1204363)) (node (lf 30238650343447) (lf 1728595) (lf 3187075) (lf 30238650343447)) (node (lf 88521357631633) (lf 15101305045) (lf 128657893703776) (lf 88521357631633)) (node (lf 133602945179827) (lf 1117024664621220008) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 900812294652502150) (lf 117661167575174) (lf 8389615731) (lf 900812294652502150)) (node (lf 252219172996694036) (lf 16443416787) (lf 126454038577176) (lf 252219172996694036)) (node (lf 100616656707719) (lf 9298167940976408625308) (lf 138555109113976) (lf 100616656707719)) (node (lf 16443220149) (lf 132507057873069) (lf 16443220149) (lf 16443220149))) (node (node (lf 2080497675) (lf 6241755211) (lf 1139544861982818492) (lf 2080497675)) (node (lf 12550660251) (lf 16711868629) (lf 1425454) (lf 12550660251)) (node (lf 58827831894059) (lf 123709823778976) (lf 58827831894059) (lf 58827831894059)) (node (lf 101717107875993) (lf 7449960495) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1812111379) (lf 495447641023889422) (lf 3162371) (lf 1812111379)) (node (lf 10805829787) (lf 1008923978503880856) (lf 128655343566906) (lf 10805829787)) (node (lf 495421800352890894) (lf 127558852821190) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 846779546229620890) (lf 134156727894226) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 13355786375) (lf 1679561) (lf 7986896999) (lf 13355786375)) (node (lf 47832447049751) (lf 16309199059) (lf 86871082516496) (lf 47832447049751)) (node (lf 123705863938201) (lf 16980353237) (lf 128658296356966) (lf 123705863938201)) (node (lf 837769598330101906) (lf 130307900334283) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 13624270987) (lf 1646791) (lf 8255332411) (lf 13624270987)) (node (lf 32437673631771) (lf 1745045) (lf 136349911810076) (lf 32437673631771)) (node (lf 819750800968704134) (lf 778327) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 531455546046595094) (lf 139104396091597) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 3154370575) (lf 15906480331) (lf 1007735) (lf 3154370575)) (node (lf 6936696433977169445004) (lf 15101255833) (lf 102266795671606) (lf 6936696433977169445004)) (node (lf 1053937981860438154) (lf 194621209395299) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1531963) (lf 132507057660081) (lf 1531963) (lf 1531963))) (node (node (lf 12013723795) (lf 7584096337) (lf 3326211) (lf 12013723795)) (node (lf 720663361889681550) (lf 14832722075) (lf 138550948364346) (lf 720663361889681550)) (node (lf 792729753094504590) (lf 1908841) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 139100906021045) (lf 2007157) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 11208417415) (lf 1630279) (lf 7986798647) (lf 11208417415)) (node (lf 118208171548823) (lf 133605092909203) (lf 136349106503696) (lf 118208171548823)) (node (lf 1417385) (lf 16980353181) (lf 138553901154406) (lf 1417385)) (node (lf 3825639475) (lf 129758144512170) (lf 3825639475) (lf 3825639475))) (node (node (lf 86321394720907) (lf 15638077641) (lf 4722929499901061201980) (lf 86321394720907)) (node (lf 10671595675) (lf 531476438915366934) (lf 1294366) (lf 10671595675)) (node (lf 15637749927) (lf 576514084926357584) (lf 15637749927) (lf 15637749927)) (node (lf 100617327796375) (lf 1135037413930401964) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 96216999387271) (lf 14027432077) (lf 909407) (lf 96216999387271)) (node (lf 8117414157133615890572) (lf 16711950549) (lf 128655075131446) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 16242262243) (lf 12685025453) (lf 12685025453)) (node (lf 12685107379) (lf 132506990543024) (lf 12685107379) (lf 12685107379))) (node (node (lf 14161436819) (lf 132505178579089) (lf 3178821) (lf 14161436819)) (node (lf 53328528793629) (lf 14765670554) (lf 1917034) (lf 53328528793629)) (node (lf 132503030849705) (lf 132506789404841) (lf 132503030849705) (lf 132503030849705)) (node (lf 139100905971869) (lf 136905641320629) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 84122371432583) (lf 12027736550504451858438) (lf 576527280676601912) (lf 84122371432583)) (node (lf 118208171532423) (lf 7852499029) (lf 100065759117336) (lf 118208171532423)) (node (lf 1368103) (lf 123709890863261) (lf 138554169589866) (lf 1368103)) (node (lf 16443154611) (lf 1941613) (lf 16443154611) (lf 16443154611))) (node (node (lf 25840603766799) (lf 15772262603) (lf 139104597410012) (lf 25840603766799)) (node (lf 10537361547) (lf 14430134423) (lf 128653464518686) (lf 10537361547)) (node (lf 15637881001) (lf 576514084926259232) (lf 15637881001) (lf 15637881001)) (node (lf 66524279136297) (lf 925807) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 7674638247921714299016) (lf 5436399631) (lf 8658067553) (lf 7674638247921714299016)) (node (lf 423355959239458838) (lf 15101141145) (lf 138550679928886) (lf 423355959239458838)) (node (lf 1433647) (lf 4353927053985891008550) (lf 1433647) (lf 1433647)) (node (lf 103916399648923) (lf 4501537042520553046066) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 117108525703317) (lf 132506252353681) (lf 3178845) (lf 117108525703317)) (node (lf 18143888220177) (lf 68725987057749) (lf 2064508) (lf 18143888220177)) (node (lf 797232803100295312) (lf 136905372803241) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1532087) (lf 139104933028021) (lf 1532087) (lf 1532087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a62498173098d 0x1322295c2350429 0x132a1e0c5110782 0xf061e083bd0796) (w 0xd9a264c12106bd 0xb4c10a44cb86a2 0x14be09b83868a5b 0x1402295c24b0a55)) (q (w 0x140a298c4090816 0x14c62988515082a 0x14ce205841909b9 0x14cc281840d09a5) (w 0x102420684d48a07 0x137420b85148a67 0x51c0b145338a66 0x6360c680088a6b))) (q (q (w 0x14de07d808701c5 0x13fa29cc199031d 0xf4229dc4f30616 0xa8c295453d8746) (w 0xbe417b853f868e 0x150e1f983ea8a83 0x13fa2a2c1c70155 0xc6410a454788be)) (q (w 0xb242964549863a 0x152e18585408a5b 0x1536199832f0971 0x153e06180c50011) (w 0x1546278841909a1 0x13022a9c3130429 0xefc27c4555877e 0x13f420384fa8aaf)))) (q (q (q (w 0x134420684fc8ab3 0x13c420884fa8ab7 0x157e1f983e88abb 0x13f22b0c45b09f9) (w 0x118c27e446188c2 0xf34263456389e6 0x159e18a80d08acb 0xf622b4c3b307a1)) (q (w 0xe122b5c135026e 0x15b61eb83d3046e 0x15be11a823907b1 0x15c6019839906ad) (w 0x15ce0a9815d0731 0xeda2bac18303a5 0x15de1ec83d304aa 0x15e604f809d0011))) (q (q (w 0x15ee22b814702cd 0x2243c48708cd 0x6ba233c46908ce 0x47c0d744698382) (w 0x13b40a384cc8afb 0x15fe06382f6899b 0xe7221bc1eb086d 0xe5a2c0c0310066)) (q (w 0x9c413045838746 0x6ae0c181aa84c3 0x154a138c3a3087d 0x16161798553861e) (w 0x10fa2c3c1210af5 0x11122c4c445034e 0xcbc278458b8562 0x5860a381608b1b))))) (q (q (q (q (w 0xc1c184822f0429 0x16460e084fc8b1f 0x12da2c9c2c50429 0xbea2cac333040e) (w 0xc2417c45978526 0x166e18482148b33 0x4ca2cec30905e5 0x6c161459f8412)) (q (w 0xaac10a45a1802e 0x169612982350b47 0x12dc2d0854f05f5 0x16322d3c58d0666) (w 0xb2c10a45a9858a 0x31c0d584e08b57 0x8540e0830905f2 0xb3416584a309fa))) (q (q (w 0x134408f8455059e 0xccc25b85a90b2a 0x16342d3829309f6 0x115619584f28383) (w 0xd0c17b41c18382 0x2412082148687 0x8841a182950516 0x153c07782090266)) (q (w 0xc1c17b41338036 0x9042cf8221042a 0x153c09982c10af2 0xccc19584b709e6) (w 0x6c0e085950b1a 0x8a611782288267 0x98424945958036 0xd1c1e8810b09f2)))) (q (q (q (w 0x14ac10a824d049e 0x16541108365058a 0xccc19584b709e6 0x115c10b8133007a) (w 0x4ce0e0823d0b1a 0x274130c333096d 0x4cc2c682950586 0xb2c27941338012)) (q (w 0x164a1b2c58d0656 0x13cc1b2858d0482 0x4ce0e081330656 0x131c27b80430af5) (w 0x82411f849309c2 0x3bc10a810b0406 0x168414582f10596 0x4c0e0858d023e))) (q (q (w 0xccc25b8133002e 0x10da099c32b09e6 0x4f41c241c187e2 0x852178c3d107ae) (w 0xcc1224365855a 0x13cc0738346870b 0x115e16285aa886f 0xcac19784f309e2)) (q (w 0x7ea2bdc385047e 0x10dc25b459382ae 0x92c12683330656 0xdb427a44378af6) (w 0x8fc27b83570b0e 0x10c16582bd042a 0x131c26882930516 0x81c249834309c2)))))) (q (q (q (q (q (w 0x3bc08582030412 0xcbc25b84f309e2 0x10dc09983330656 0x85415582f68597) (w 0x10de16e82148687 0xbac29580e9068d 0x12dc16582c30546 0x13c419584f30666)) (q (w 0x93417b40e9865e 0x2414a84570af7 0xbc07480150a9e 0x13cc19984b70596) (w 0x3a619784f10656 0xd542c3839d09ed 0xdac021814d09ea 0x50426384d1022e))) (q (q (w 0x138410482070052 0x3142a780c7003a 0xccc24984b701de 0x3a4099834504ea) (w 0x39c17c4029841e 0xd1c19984b701d2 0x51c27040298052 0x3a407682f88267)) (q (w 0xa4c0148333096e 0x16341618457059e 0xc2422b402988aa 0xb2e19584f30283) (w 0xbca014c58d0052 0x13c401482bd01d2 0xc1c2cd4587865e 0x153c11185870b2b)))) (q (q (q (w 0xccc19784b709e2 0x163c01442238052 0xa6074822305f2 0x1152074c2a305e5) (w 0x15e413040298052 0xb2c17b42238052 0x98401982f284c3 0xa2111c2cb0446)) (q (w 0x732014c223057e 0x82426342238332 0xa6014858c84c3 0x834000848708ed) (w 0x9e613c8214857f 0x10fa165c235068d 0x8bc1134455855a 0xc4c11f82f888ef))) (q (q (w 0xbdc15883e6890f 0x112419d4587851e 0x8bc161445188a2 0x15ee2bd82fa8b1b) (w 0x163e198808901bd 0x163a2cdc40708b1 0x57421f459f815e 0xbdc1c282f28b4f)) (q (w 0x16a612c83b6870b 0x16ae1df826f04c5 0x8ce0078233004d 0x8522d6c37307b1) (w 0x10da2d7c2df05b2 0x9cc13c443785ae 0xf440ac85a884f3 0x10407045a987b2))))) (q (q (q (q (w 0x16ce1e684588b63 0xae22dac3a90729 0x23c15c45b78116 0x16ee04780de8b73) (w 0xcea2dec26d067d 0x4d409845bf85fa 0x11ee23d820c8263 0x11622e0c42b08b1)) (q (w 0x93c17945c388ba 0x86c15a45c584b2 0xdec09483688b8f 0xfdc0c383e88b93) (w 0xda400d82268b97 0xdb22e7c3670b9b 0x10fa297c3670a5e 0x8fc2ce45d187e6))) (q (q (w 0x174e2a985d08b3b 0x17561fb818707d5 0xbca106c4790419 0x67c2024479847e) (w 0xbea2ebc3e707da 0xc3c21f45d98196 0x176e1558346861f 0x7742eec1530299)) (q (w 0x178611f82148bbf 0x171a2f1c37307a1 0xcb429b45e5882a 0x179e19482b88a6f) (w 0x16c22f4c32b067d 0xcb406f45b18666 0x16e620c85b8865b 0x2236c46d0001)))) (q (q (q (w 0x11ac000446f88de 0x120423640018912 0x836240820c88d7 0x16ea236c47508dd) (w 0xcac2d5446f8662 0x1206018857088eb 0x16e2244c0f30b3d 0x10642db45718662)) (q (w 0x16ae19785e48b3f 0xf5a2dbc2870569 0xebc17845b984b2 0x11ae23584728b77) (w 0xa9e1f482a707d9 0xf441ec8159076d 0x9d40888346876f 0x20c0774473863e))) (q (q (w 0x16a61b985a88bcb 0x11622f5c08f01c5 0x89416145ed8862 0xd2e1a583dc8bdf) (w 0xee22f8c3bf08b1 0x17d61ce85f382aa 0x38a2fbc42f08b1 0xff421f45f98112)) (q (w 0x17ee0d3844487fb 0xb0a2fec1a70805 0x17f422245ff802a 0xc9410a45fd887e) (w 0xaac22a43258646 0x5f40bd811c88ab 0x180e22a85fc8c03 0x1816110837506cd))))))) (q (q (q (q (q (q (w 0xf4a1efc34907bd 0x175a11bc3d7046e 0xd441ca460786a2 0xfe414683e68c13) (w 0x61c1fd83e88c17 0x183e11f83948c1b 0x2fc0044611874a 0x184e17982f9052a)) (q (w 0x17ba128c25100b9 0x6e41b540a18142 0x6e611083750b1a 0x50a2f7c24305f1) (w 0xc41ce46158046 0xda230bc24305f2 0x1112118c36d0462 0x9bc19f461983b6))) (q (q (w 0x55401a814e8c37 0x8d411c853c8c3b 0x188603d80788c3f 0x188e17c80750535) (w 0x84c184823f0b3a 0x189e13c83468c4b 0x189a314c22f0995 0xdd41db462b858a)) (q (w 0x84c2fe462d841e 0xebc2fe462f84aa 0x1d412282f88bfb 0x9161c2829b000e) (w 0x852318c3030679 0xc4410a463385b6 0x9642f94635862a 0xcf22f9c395073a)))) (q (q (q (w 0x6c097433d84de 0x18de1d7843e8037 0x6e1b4801b06cd 0x18e61d2827707a1) (w 0x85231dc37d0429 0x532163c2d1058e 0xe541ce83ad0062 0xd9c11785ce875b)) (q (w 0x18ce17186328c7b 0xbca31fc3a507a1 0x15cc22246238c46 0x2ec17b45738756) (w 0xffc0e284248c83 0x16d611f85b48c87 0x1112322c0890bcd 0x72408e464783f2))) (q (q (w 0x192e0a8817e8c93 0xfb231fc2790c7d 0x8d4316464d8532 0x193e18985d08c5b) (w 0x194614985c5058d 0x193a329c2530429 0x1102327c2c70ca2 0xebc2e846518762)) (q (w 0xa3c2a98655842a 0x19662d2843e8caf 0x85232dc1550299 0xbe21fec55307fa) (w 0x1154172465d8c6a 0x168a32fc3a30c3e 0x8e42974661849a 0xfd61fa83e68cc7))))) (q (q (q (q (w 0xf9a332c24f07a1 0x115410a4667851e 0xb92334c3a30c3e 0xb92335c20f0426) (w 0x19941db466d8472 0x19961d18236876f 0x1902337c29105ed 0x4d41b546418532)) (q (w 0x198e33183668ce3 0x10922fec2130bf9 0x175a339c37b0392 0xc24311467586a6) (w 0x9e233bc437059a 0xb742a4467985ae 0x108421f467b868e 0x85412c83d08cfb))) (q (q (w 0xebc33e83d08cff 0x1a0615183848cfb 0xd442974683842a 0x1a162df82f68a5f) (w 0xe72343c5bf05f1 0x10ac267468986a2 0x1a3602780e08d17 0x1a3e05880b308d9)) (q (w 0x1a4618f831b0429 0xdaa2fbc40f0bed 0xab4333469382d6 0x1a561df84d88ccf) (w 0x110a34bc3510ccd 0x5a41eb46998336 0x1a760d080aa8d37 0x1a7e17c807505e5)))) (q (q (q (w 0x1a8616b863f086d 0x1a8e0ab81590889 0x17d630483510be9 0x18f4352c2390429) (w 0xfa2353c3510d2e 0xf5a0c4c18907ee 0x51c1c546a982ae 0x1ab62a982f68d57)) (q (w 0x15b22bec57d06d5 0xa0a357c11702ea 0x1bc00446b18496 0xbe415286528d67) (w 0x67c0c742a585f6 0xb0a329c3ed07ce 0xa4c1f642298452 0xf9c0cf83ec8d6b))) (q (q (w 0x63c1f646b78526 0xd0a35bc2930d6e 0x4dc09743438af6 0x85235cc36706da) (w 0xf42f242918522 0xd0e2c683428bcb 0xb4c31a46bb852a 0xe7432d83948d7b)) (q (w 0xd7e10b835e8cb7 0x1aea0b2c04302c9 0x51c0e846bb8186 0x4c00a836c83a3) (w 0x56090835e8027 0xd7e05b831705f1 0x1afe10a828f0d59 0xd1a360c37306d1)))))) (q (q (q (q (q (w 0x22c23446c3863e 0x1b161be83d088d3 0x75c1ce82eb0885 0xfcc1f383e903c2) (w 0x14e435284248d8f 0xf9c03b86c70d4b 0x63a363c3f307d2 0x9340cd839b03ba)) (q (w 0x7761d4843f0882 0x1dc0ee86670d8d 0x7761f983e907ce 0x45c09c83d90771) (w 0x14ac11c8425039a 0xe5c1ce8633042a 0x77435281e10312 0x199c1f483e700ee))) (q (q (w 0xe5c127839c8313 0x12442d884b4839b 0x124622e85c08737 0xe6c27f8551077e) (w 0x2b41cdc0f109f2 0x153417c805f068e 0xdb4112823305ce 0x534009812b0412)) (q (w 0x63c08d81190012 0x89a119c07703c2 0xc0a586b9057a 0x8cc1cd80aa844f) (w 0x153400c819d0a72 0x5a4007805f044a 0xdb417c80ad0026 0x53410480090256)))) (q (q (q (w 0x1dc0f0818f0236 0x9741d28383044e 0x83c12c8255049e 0x7340f0818f0232) (w 0x14e4212860f00ee 0x7740c481cd03c2 0x199c1f483e700ee 0x10c027848e801f)) (q (w 0x626232861a80bf 0xada0cec04f01c5 0x124a0f0c08f0832 0x3f627984b701fa) (w 0xbe2113c23f0b31 0x13c25b42338be6 0x97614385aa84b3 0x13c21cdc35106d9))) (q (q (w 0xda2247c4f50436 0x162c201454d86a2 0x9e41ec44018802 0x162e1d183d28807) (w 0x110214bc2970451 0xd241c5459987e6 0x9d413d82148717 0x16ae0aa811c84f7)) (q (w 0x16c612180bf05f1 0x9c2307c2130505 0x11122fdc3a30bf6 0xdcc1e946a58aa6) (w 0xffc0f784408d8f 0x1b261d1844083df 0x852365c3ff087d 0x8e431446cd84fa))))) (q (q (q (q (w 0x1b3e1bd83688c53 0x3a368c2430011 0xe720c3c3e9030e 0xdd410a46d38486) (w 0x10ac26246d5874a 0x151c27946d7896a 0xc940fc84468a8f 0xc2412082f4888f)) (q (w 0x1b6e10785ae8db3 0x111236ec03b0a59 0xc342a046df8752 0x1b8612a83988a83) (w 0x10ac0f580af03a5 0x7ae1e3853483a7 0x1a94221825506c9 0xd1a1b2c2350b4a))) (q (q (w 0x84c17345358216 0xfe418746e3841e 0x78619881e0861f 0x6222f5c3310bd5) (w 0x119419e41898656 0x1aae21886aa867b 0x166a194c3290b3d 0x11942f8445b88b6)) (q (w 0xcc619885f88b37 0xad22cfc3bb0b85 0x118c19f45c3865e 0x17c616b8676867f) (w 0x1aaa19ec32b0679 0x109c22d45f9878e 0x166e195859a88b7 0x167a22fc45f0c61)))) (q (q (q (w 0x10141f4459f8852 0x442ff42a7854e 0x10160bc84028023 0x173626583510b99) (w 0x145a2ffc21b0b85 0x40425545178436 0xda411883868c63 0xe5401a814c8cef)) (q (w 0x69c21246ab872e 0xe5c0e683b8834f 0xec42008650872f 0x194618f84568803) (w 0x1762372c0c105f1 0x8bc2d145d98486 0x8941b545a38586 0x19260e286488dcf))) (q (q (w 0xd601880350b2d 0x7522d3c5a70885 0x1ba617c81d5815a 0x1bae1e583c70a1d) (w 0x15d2376c3f30849 0x4840d54575885e 0x10b427341ab882e 0x21c25246ef885e)) (q (w 0x105c1ae44a5811e 0x104c0d6435d8242 0x40424541ad8306 0x224269448b8206) (w 0x7aa252c4a5093e 0xa4c1a146f1807e 0x165c11c86608687 0x99a330c29305ee)))))))) (q (q (q (q (q (q (q (w 0x14a427c46f38666 0x1bd61d085f88a53 0x99610d83c904c9 0x11ea106c2ff0419) (w 0x83217fc30105fe 0x2cc233420d8602 0x119e1b984248603 0xd4423dc1250d9d)) (q (w 0xe9411f83988d9f 0xd4430886a68def 0x1bee1bb858a8df3 0x16ba37ec2370aa5) (w 0xb5c31346ff84aa 0x35e15780d68e03 0x1c0e1a382d904f5 0x178a382c3f30885))) (q (q (w 0xd242fc470784d2 0xc0605883008bf3 0x15d2384c6290429 0x11cc21b470b815e) (w 0xc2618484368e1b 0xc7e1a3831f086d 0x110a387c35103b9 0x9fc1a3471187f2)) (q (w 0x12e2389c10b04ff 0x8bc1b544b9894a 0xd1c37f86028e2b 0xea421b46ff8616) (w 0x1c660bc83d68e2f 0x1c6e0a881590731 0xf5c1ec83b30c75 0x18ee13b86cc87af)))) (q (q (q (w 0xf2c2fb43d787ae 0x68c0d084408d9b 0x1c1411c83248347 0xd44306471d8dda) (w 0xdd413e83d88c1b 0xff613b83fc8e3f 0x1c0a326c18b0c99 0x9e418f41138226)) (q (w 0x11ac0c2431b8636 0xc7e14381e0830b 0x135a034c0690309 0x109c28d41858bd6) (w 0x86c264446b8852 0xf8c1f2800e8993 0x5740ab86c6801f 0x1c0e02785ea87cb))) (q (q (w 0x38a10cc2190bcd 0x179e25b84c704b2 0x137a390c37b06d5 0x105426a47238852) (w 0x8e417347258832 0x128a393c4250556 0x22c24e45918b22 0x134224ec2b3094a)) (q (w 0x17ac268472988de 0xe62395c4b704b2 0x10c249472d8486 0x1cc60be86fa8e5f) (w 0x1cce0fc803901a9 0x342274c5c109d1 0x2aa39ac31100fe 0x133428e473780fa))))) (q (q (q (q (w 0x1ce601b805c899b 0x342264c4190991 0x105c269473b8b4a 0x342269c7250a02) (w 0x1162280c1fd02b6 0x3dc255473d8ab6 0x1d0621784e08e7f 0x1bbc27584310a35)) (q (w 0x1bbe216851e8a37 0x14723a1c21b0ae1 0x12d23a2c4ed0862 0x139a3a3c4bf0862) (w 0x10a427744e78856 0x10a426247498862 0x10ac29244bf897e 0x109c275474b885e))) (q (q (w 0x13b2275c74b09de 0x128a276c4cf081a 0x105c25344ef81f6 0x7dc08e449f893e) (w 0x1d3602783308e97 0x122c24d81050919 0x1a240aa86088917 0x12363a484e682ab)) (q (w 0x1bb4333838105cd 0x126e1d186aa8703 0x11ae23586ef0a49 0x12363a4848d0a3d) (w 0x139e27284310a1d 0x7aa287c6670bad 0x1024289417382e6 0x103c2914513880e)))) (q (q (q (w 0x149612782f88a3f 0x144e289851f0a29 0x1bac22c451588b2 0x8fc2f986228a3f) (w 0x3141a146678426 0x14a60af85288ddf 0x99224ec1a90939 0xcac2de4265865e)) (q (w 0xcbe1e484c88657 0x11a2200c11b0801 0x10c40e84469881a 0x1076231841c83a3) (w 0x1ba20cec3330339 0x5ec1eb4333885e 0x118e308866687af 0x1392264c2110c1d))) (q (q (w 0x176c17445bd8436 0xd1c29586228bb7 0xb6616c86268c1f 0x199e1df83c90a21) (w 0x115a01fc03f0929 0x124224ac2930b3a 0xa4c17944918812 0x9d613a84568dd3)) (q (w 0x131a3a4c0830339 0x10242f6474f8a3e 0x1d4627784b68bdb 0x1382082c1050925) (w 0xf0427a84ff0922 0x1972248c20503fe 0xf042744753817e 0x148410285110812)))))) (q (q (q (q (q (w 0x128a248c1ff0922 0x17b427b4105820a 0x12ac18b82f90486 0x138410384b701ee) (w 0x124430d83c109ea 0x1d2c06944e983fe 0x8c01283250e66 0xe40fc80ce864b)) (q (w 0x2ac0e181c7023a 0x3dc255807b064a 0x1d4407e84b70126 0x240c480f1040e) (w 0xc962748491066a 0x124603d810d0155 0x12dc07b80bf0955 0x12da07bc61b040e))) (q (q (w 0x30c05d84e98e7e 0xc9430d80f70012 0xc96121868681ef 0x1b4a07bc0f709f1) (w 0xa341f545218296 0x13dc21684fa851b 0x186e18b82f68bdb 0x3de27e820501ed)) (q (w 0x13da343c48f0b85 0x1d3a1e1c4f50786 0x16ec10a46d38a62 0x160c0a984008b77) (w 0x81426347338936 0x4dc09f81ba8e7f 0x4de1d1858b0ada 0x126a098c1bb0262)))) (q (q (q (w 0x13da09fc58302a6 0x1bf22c5c4f50696 0x1b3427d46fd887a 0x16cc26346cd89c2) (w 0x1a622d9c2050a26 0x1b44375419f833e 0x14c410284c708b2 0xbdc17c82990526)) (q (w 0x13aa2d9c5bf0b66 0x146a34cc5b303fe 0x16cc07b81ff0e66 0x1a66102869906aa) (w 0xa4c278844f0b8d 0x1a140ff84e7050e 0x16f2273c6990b66 0x2228bc5170856))) (q (q (w 0x1a643428299064a 0x11ac28f432589ce 0x11ae1028513098e 0x70427f83030955) (w 0x138427d84ff0956 0x160400480bb09d6 0xc9423581ff06aa 0xc0e375873e8383)) (q (w 0xc0c0ff851b0a29 0x111405d81fa8607 0x1abc17780090bf6 0xe8c3998581072a) (w 0xd540e081ff0606 0x1d1a0e0c32501ee 0x2405680c50d1a 0xc940ff84c70da6))))) (q (q (q (q (w 0x1cc03a83ec8607 0xcc2df82f288d7 0x11ac18182930012 0x81419281c106a6) (w 0xbcc24785b68607 0x139e278833b05fa 0x1b5c070804f0dad 0x139e29884e689d7)) (q (w 0x168c15881b507d5 0x139c14982f3064e 0x2fc1cc83a3074a 0xcd400480330062) (w 0x70418180f7064a 0xf342758458836b 0xbbc38d42b1898e 0x4dc09c811d0d46))) (q (q (w 0xac2098c3fb0262 0xfac09882290a62 0x1b403a80c90186 0x2b407b81b500e6) (w 0x8140e08303064a 0x131c36684f480db 0x90c33a407583fe 0x3de17b82fb062e)) (q (w 0xa4c278848f0569 0xdc39a80f7050e 0xcd407e875101e2 0x3de27a840909d2) (w 0xa640c580930c41 0x1d4403a80f70012 0x1d6036820709d2 0x24e05f80bb0011)))) (q (q (q (w 0x1b410384e900ea 0x12ac081849280db 0x1b6102806c80eb 0x3de1cc871b0299) (w 0xbca081c3f90519 0x30c33741318482 0x84c1278622826f 0x6d60a083468317)) (q (w 0x115a098c1310709 0x12e20e0c2cd0c5e 0x39c2924229893a 0x5ce021817281cf) (w 0xa36109828f0709 0x18f2158c0c50bdd 0x8d42ca42b586e6 0xc0e014845885df))) (q (q (w 0x1462192c59109a1 0x1cf2193c3c5077e 0x3cc25b44598052 0xcea079c4ab0946) (w 0xf1427b433b8052 0x127612985b8878b 0x127225cc3c909e9 0x13d2126c24d0e36)) (q (w 0x13e2204c4fd0812 0x105c26c445d88ba 0x118427c449d8a22 0x139e27484f288c3) (w 0x1c7a06fc02901bd 0x9bc26044eb82f2 0x14e02980088a23 0x13ca232c46509f1))))))) (q (q (q (q (q (q (w 0x187c10a4105820a 0x146613784f88a2b 0x58a28dc56109fd 0x38202fc05f0a52) (w 0x16942d440e18052 0x49609287208a3f 0x1496112812b06d9 0x13fa2b0c0ad01c1)) (q (w 0x13c070445d88ba 0xc6418e85148b53 0x124c29481648633 0x1456043819c82cb) (w 0x1a922d9c20309cd 0x104c29145b78746 0x101c26e4523881a 0x38a26dc52309b6))) (q (q (w 0xa407240e38052 0xce6014833881cb 0xae219bc029066d 0xa415d42b98052) (w 0xade01482b68577 0x99a131c02904c5 0xa422d42678052 0x117e014845e88b7)) (q (w 0x167a291c0290bed 0xa419f459f8052 0x16e601485c0867f 0x1b22dec0290bcd) (w 0x2bc07040298052 0x192409c822280db 0xd4c1b9846707b2 0xd4a111c3b3074a)))) (q (q (q (w 0x10dc11185e30b3a 0xb841f583e704f2 0x129411484b28447 0x112c34384f08453) (w 0x22c15b44a5859a 0x13c422584a309a2 0x178c23383b30c92 0xb3413c8437094a)) (q (w 0x88e111828705c2 0x170a0d9c1b30a71 0x22c15c44a5850e 0xada29cc44b0967) (w 0x51c1c545bf850e 0x5dc2b584c706d2 0x112427b84e1023a 0xf441cf8577089a))) (q (q (w 0xb7432a83f704f2 0x13421c5c2230842 0x13c425182170a72 0x47409a836b03fe) (w 0xfdc17082cd0716 0x195411184210aee 0x9e421b856905ba 0xcc21c5c2230842)) (q (w 0x134410384b701f2 0x123c24980430a72 0x5f426384f10946 0xf441d9811d02ee) (w 0xb3413c84370806 0x8a415c404385c2 0xfdc1c580428767 0x108435082230842))))) (q (q (q (q (w 0x86c13340438446 0x13ec16b80428447 0xe2e04180e28087 0x98a021c3090085) (w 0x86c29c4309847a 0x14e610d82b88807 0x8522b4c201098d 0x1ac15f4577849e)) (q (w 0x19c15f406b853a 0xbfc19d40678542 0xa861d886a8853b 0x4a41bb81c70c29) (w 0x178c0ac85ac8253 0xafe1d386c682b3 0xc0a17fc0b701dd 0x169403243a7879a))) (q (q (w 0x152616f85488b83 0x3422e3c3bf0605 0x1bca2f3c037016a 0x3e425145ef809e) (w 0xa601484fc8bef 0xcfa133c23d04cd 0x9f41fe433f84d2 0x55c0ad806487fb)) (q (w 0x18562d484c682b7 0x18922f8c3db0be1 0xb34021862187b6 0x151c22e851b086e) (w 0x131c38c84928c5f 0x3c4198804f0082 0x9cc16e8595068e 0xb3427882e10946)))) (q (q (q (w 0x151c22e851b086e 0x10c1ed82cd0316 0x146c21b82dd0b2a 0x982020c54708ba) (w 0x10425b87130e5e 0x146c22e82dd0b2a 0x113413340418a8e 0x10422e80430be2)) (q (w 0x151c28d82cd091e 0x18bc1ab82cd056a 0x146c22e804307b6 0x1bc425b40418a8e) (w 0x13ca133c49309ee 0x6ac268445d88ca 0x4720d5c4f509f6 0x1040f7844103e6))) (q (q (w 0x68408e41ef86fe 0x1172220c0410542 0x1092232c46105ba 0x195c03b81b30472) (w 0x1de1f9855f07ce 0x12dc39480af0955 0x131c0bc820901fa 0x13c422181ab062e)) (q (w 0x47416384410c86 0xec41d781bd0272 0x1dc1e883d9084a 0x158c22e81cf06a6) (w 0x19f434141ab8082 0x10e40d543e78aa6 0x8e436282d1048a 0x1dc1f3820f0422)))))) (q (q (q (q (q (w 0x11742b1804106a6 0x154c33e4077839e 0x10403b861f0cd2 0x7ba03bc45d0ac6) (w 0x11742b183d10842 0x7fc10183b28357 0x13c410d84f10896 0x6ac1d78633058e)) (q (w 0x10427a807709c2 0x138203bc45d0ac6 0x53c17681e702c2 0x5ac263812f0006) (w 0x854117836b023e 0x110c0cc82ab07d6 0x4e43248441023a 0x18f41ab83f30dda))) (q (q (w 0x5c41d784f7058e 0x16b42f181590a7a 0x104226807706e6 0x1a9203bc45d0ac6) (w 0xe64133414f83ae 0x10435282070bbe 0x64400386b102be 0x5c40a784e1032a)) (q (w 0x16941e786cb0ba2 0x8d42b1845d0082 0xe2c0dd414f80ee 0x12dc07e811d026a) (w 0x10fc10381570846 0x16941e786cb0d4a 0x1dc11a845d0082 0xbe209ac563029e)))) (q (q (q (w 0x1042d283cf0c32 0x1dc11a86b108ba 0x13dc1ef849a829f 0x10fc0ab83ef03d6) (w 0x53c27081830d4a 0x112c224813509a2 0x13ec0b8815f046a 0x158c22e83cf0ba2)) (q (w 0x180403b85a50082 0x158c02083cf0d96 0x4d603b85a508ba 0x53e15186690709) (w 0x1040b0c63b04ee 0x64603b85a508ba 0x13dc14383ef0695 0x112430882f3087e))) (q (q (w 0xa0c12a86b10896 0x1174264865509f6 0x13d41aa85630082 0xa0c32a82550d8e) (w 0x10409a81910992 0x8d42d2845d0ac6 0x584397413580ee 0x169422e8041026a)) (q (w 0x1b2c08e413580ee 0x158c020817502ee 0x108431b416188ba 0xa0c12a816107a6) (w 0x8d409a84c70322 0x158c22e80770b4a 0x115431340778082 0x1dc1a283410082))))) (q (q (q (q (w 0xe8c3408626826b 0x9cc1a08041026a 0x134209ac077068a 0x53a0b0c4a30116) (w 0x53e10980410556 0x10422b830b0489 0xc742fe419180ee 0x6543348190832b)) (q (w 0x64603b814f0082 0x19f20cac077086e 0x4d40208195063a 0x16ea0c8c0770322) (w 0x10c0a7804106b2 0x1dc09a819107b6 0xa8408e41958472 0x4d40ca84f506ee))) (q (q (w 0xf4402084450b12 0x15f427a4195826a 0x8bc11c844b0806 0xc94268814f042a) (w 0x16bc22b84f102c2 0x1dc0c883db0086 0x13c38984b68087 0x6ae19884b682c3)) (q (w 0x10a0f7c33109e1 0x1dc2d784a3040e 0x6ac0208195075e 0x13c409a834701e2) (w 0xebc2d784a308ae 0x10e03b8041032a 0x131c02181610e5d 0x82408a404380ee)))) (q (q (q (w 0x4741fd844303ee 0x10c202856f02ee 0xebc2d782150472 0x1040a781950762) (w 0x1dc09a83470322 0x10e03b80410616 0x42e085827b068d 0x171208ac20709b1)) (q (w 0x15d426841358b7e 0x13ec2bf820709c2 0x11142bd80ad03d2 0x85418e82cd0316) (w 0x10c232846105ae 0x12da0a7c04100ee 0x15ec056814f0b1e 0x3c417084a309e2))) (q (q (w 0x119410a831d0c1e 0x1184166804105ae 0x123a0a7c0770086 0x1423b85c306ce) (w 0x10840a782870536 0x112c1ab818b087e 0x85418e82cd09e2 0x1dc232846105ae)) (q (w 0x53e02180410712 0x174412a80e70cf5 0x118416b8215063a 0x10403b804308ca) (w 0x12dc044813481cf 0x112c0a785d101ce 0xb8425182cd09e2 0x118416b8215063a))))))))) (q (q (q (q (q (q (q (q (w 0x10403b804308ca 0xea42e8862481cf 0x85418e80e709ee 0x118423282cd05ae) (w 0x10602080770086 0xc0a021c3b10c8d 0x122c27940778082 0x4d6217830281cf)) (q (w 0x160c12681530889 0x7c031414f8762 0x1a4416c415380ae 0x2642a241618db6) (w 0x9dc03240218042 0x10419d418b8076 0x6560d081a68323 0x152a0d0c2a307d5))) (q (q (w 0x152408940c7818e 0x5860878160834f 0xbda0d5c3c70605 0x17a2117c3e303c6) (w 0xb7c2ca42458082 0x13bc279424d8226 0x45c1d8856c84cf 0x9de209830284e7)) (q (w 0x126a14ec32b0539 0x14b20a7c669029e 0xb6607080ad090e 0x13ea128c24b04a1) (w 0x83c29642df8e82 0xc8408783468657 0xcc60ce84c6821f 0xd721a2c0b9019d)))) (q (q (q (w 0x99c25d434b86e2 0x92c370435d8ea2 0xdde33c815886e3 0x7160e283f708cd) (w 0x8c21c5c0730011 0xa2c35643b38256 0xdfc1ec42118422 0x79c100861c86ff)) (q (w 0xf6621684f6879f 0xf9e270843109ed 0x1112201c45109e5 0xfe40d04405849e) (w 0xfe630d84e68343 0x22211c1ff07cd 0xf3c17c442580a2 0x7d40608317088a))) (q (q (w 0x12dc07a8492879f 0x3cc08980f58956 0x3c42d9830b018e 0x13fa063c3e7079e) (w 0x18fa089c4f70852 0x29413343cf8426 0x10b618985fc84cf 0x179a094c17d0251)) (q (w 0xf342f7442f820e 0x10e62da84628863 0xae2014c0410051 0x105429c443f8822) (w 0x113602084588883 0x5920e0c3410381 0x31c0894165879a 0xb0c1128352818f))))) (q (q (q (q (w 0x13c404182930d6a 0x31c2f6846f01be 0x2b421184d70683 0x123406580c90012) (w 0x10a41a084de88a3 0x24056842308a2 0x32624680cb0192 0x6721a0c72309ad)) (q (w 0x108c1a0808f018e 0x11462468201098e 0x14742c8841d0a0d 0x15ec29682c708ae) (w 0xfbc1a0844f0192 0x1144278829307d6 0x143222cc5ed0846 0x115c2938591083a))) (q (q (w 0x3242bd852d058e 0xfac1f78341089e 0x108c22884f10526 0x32622c84290bda) (w 0x12340648203097d 0x114610183e68193 0x142a22cc20f0709 0x116417e830b0676)) (q (w 0x3242a180c70892 0x80419844498bda 0xf9c063808f0663 0x114425b842309a2) (w 0x30c1128008818f 0xa4c37783430586 0x76c21d82f68187 0x11642bb844483b7)))) (q (q (q (w 0x13c414981030dd2 0x40e06485ed018e 0x14ec29683250839 0x113c0ed81030626) (w 0xfbc20d80c90866 0x31c278829307d6 0xfbe1f385ed0846 0xa4c22485530205)) (q (w 0x17b406480c709e2 0x150c1f5874503b6 0x31c27880c90526 0x138a063c3ef0bda) (w 0x34a064c50d0856 0x35427341038a02 0x21c19643ef81e2 0x133c20b84e4865b))) (q (q (w 0x1c140ae85d08837 0x107604a849082bb 0x1e2211c04f0981 0x16ac1ce4079812a) (w 0x23c25e4395872a 0x17741cc439d89aa 0x3ee07d874c8877 0x13fa224c68b09bd)) (q (w 0x116627084518856 0x19fa22ec5170949 0x170a230c2ab0b4a 0x119622784638a2e) (w 0x6541c1860d0e1d 0x66408e43838232 0x22c253446f8a86 0xa1c2ff82b709aa)))))) (q (q (q (q (q (w 0x464321846f0117 0x6ca237c2df089e 0x22c2a182fb00e6 0x4740e481dd071e) (w 0x8e4278872708de 0xeac31482e305a2 0x154c16f83f3089e 0xb7c2cc83e70616)) (q (w 0x6ce11c86ec8117 0x10f40d1831703f5 0xeae16e84028347 0xeac078815b01cd) (w 0xb7411d81a303f2 0x154c17e82e3046a 0x1d4279408b8116 0x154c04581b280eb))) (q (q (w 0x10ac250408b85be 0xb4427840e78952 0xb7c10b84cb0a2e 0xca4073415b891a) (w 0x6ce16a84f08347 0x22e270808b08a1 0xeae227845d05e5 0x55416a84f10116)) (q (w 0x1234319823f05be 0x100e10b85c282ab 0xeaa21ec28708c9 0x1b3c04583ab847e) (w 0xdfa228c48d05be 0x1144278437f82ee 0x1a242314451823a 0x113c001814d08bb)))) (q (q (q (w 0x536246823f09e2 0x534004803108b9 0x1a7c27882df089e 0x8fc179828705f2) (w 0x554228808b091a 0x1192018c63305aa 0xeac246414d86a2 0x172c00741558116)) (q (w 0xfdc0aa835107d2 0x13c401882f305be 0x1234319823f05aa 0xfdc0c3400f8116) (w 0x1674143814d0063 0xacc107821305ce 0x53616f848d001e 0xacc35385170345))) (q (q (w 0x53421b80c9001e 0x17520aac2df091a 0x1a9c0aa8449087a 0xacc16f848d029a) (w 0x10dc21e859c829b 0x11ec1ca4155891a 0x8fc0aa8351075a 0x123416f8437044e)) (q (w 0x8140c74155829a 0x191436b418780e6 0x5340c382f68347 0xb9c156828f07d6) (w 0x22c00782b302aa 0x81c0c7418785be 0x131c07d86d7026e 0xa3c15683eb030e))))) (q (q (q (q (w 0x39c0aa80c905ce 0x22c00782b3029a 0xca4224413785be 0x1b5c11c815b040e) (w 0x4dc16e80c901f6 0x68a0a6c00f01ce 0x324073844f0412 0x3c11c815b05ba)) (q (w 0x3e0a684c7026e 0x1ba4064c23f058d 0x22c16f800f09e2 0xc41ca400f891a) (w 0xbcc11485be8063 0x7741c7844f06be 0x1c140ae81c903f6 0xb1c27886330232))) (q (q (w 0xb7c2e883e70752 0x852073c00f0116 0xe0411c838f01d2 0xb1c21b80e70dda) (w 0x17441f383a90c66 0x39e04582df001e 0x4740ca82390705 0x1c141f383a301ce)) (q (w 0x22c007815d0ba2 0x86c1ce400f85be 0x3ca045c2b70b86 0x3042a040e783ea) (w 0x4de03d834481d3 0x11820a6c47308ad 0xb84079415586e6 0x61e0bb86fa82b7)))) (q (q (q (w 0x123a0cac74d0945 0x115a0d1c2170a5e 0x1414b41c9879e 0x8e62bd82c683bb) (w 0xa5e36382550b59 0x1c42156c35108d5 0xc4c22242b38646 0x6e409742df875e)) (q (w 0x15ac0b582930b42 0x8841ba856f06d6 0x4be1b282df042a 0x13820dcc42d0cd1) (w 0x134404381ad0402 0x19a110c4a3064a 0x6bc0058045045a 0x14dc06f80a9014e))) (q (q (w 0x1042f4833b0492 0x131c043833504ce 0xc9426884a30442 0x11610485648017) (w 0x42033c4090605 0x1b425540118526 0x19e020806680db 0x29e24981610bed)) (q (w 0x352054c6970e11 0x1c01b8081034a 0x1041f383028103 0x886103835c834b) (w 0x139a0e1c1c30e6d 0x8b607a80f3049a 0x92614982030ca5 0x80c10484cd0719))))))) (q (q (q (q (q (q (w 0x90c28e82490692 0x15e406282fb047a 0x114c14980c3013a 0x13ec20c84f1089e) (w 0x10340d485330826 0x2d402880ee8493 0x1ae4160865284cf 0x103412484c28583)) (q (w 0x30c075823885bf 0x104c27d82490526 0xb1a061c41909e2 0x6a410540eb852e) (w 0x1a4a061c0c3039e 0x119c0cc83eb057a 0x5dc0ba811d07ee 0x13c41b980eb0186))) (q (q (w 0x13f420984fb0832 0xb5424f40c3881a 0x14cc20c84f10202 0xb4431a40eb8352) (w 0x3ac16685048203 0x14cc20c84f1082e 0xcec28240eb8352 0x40425680eb059a)) (q (w 0x30c29984170896 0x6a420c84f105fa 0xfb403781dc81d7 0x11e41a941758ca6) (w 0x73c20984fb02ea 0x3ac20c84f1058e 0xa4c06181a90a66 0x1064278841309f6)))) (q (q (q (w 0x1ba417e83368187 0x9bc22582c7047e 0x5d41a980c3093a 0x13ec0e785330526) (w 0x6a420c84f10826 0x13c416684170a0a 0x3ae0d485330832 0xbea0bac10704cd)) (q (w 0x19c20ccc5610612 0x101c2cf413d827a 0x187c22a82e88473 0xe6c27d42678746) (w 0x10bc157808085cf 0x1ad427d4081816a 0xba604384a2816b 0x17ea17dc30b05ed))) (q (q (w 0xde438a43038632 0x31c0c685ec8613 0x13ea18cc007000a 0x93407a41dd83ba) (w 0x1042dc432381e6 0xca61bf84c6864b 0x9da19bc0410b8d 0x10409a42778082)) (q (w 0x1041e681348677 0xd1602083a6826b 0x13ea149c29309f5 0xfac27d436587f6) (w 0xd461a884fa86d7 0xd5a0c6c18d09f5 0xf8427d435787b6 0x64e1ed819286ff))))) (q (q (q (q (w 0x107a1c0c3f309f5 0xa3c27d43838082 0xa6e1ed829a851f 0x13ea14cc29909f5) (w 0x10421a438d87c6 0xe9e1ed855c8737 0x12021d5c3db0ab1 0x165c27d43af87b6)) (q (w 0xd561ed8354879f 0x13ea1f0c58709f5 0x181c27d43e38bae 0xfae30584fa87d3) (w 0x13ea1f6c4cb09f5 0x182427d430f861e 0xfde32784fa87e7 0x180a1fdc3db0c45))) (q (q (w 0x104291441787b6 0x10b632084fa883f 0x13ea217c6b709f5 0x1afc27d44358bea) (w 0x112635384fa887b 0x13ea153c2a709f5 0xf6c200444b8b9a 0x113e2cc84fa8803)) (q (w 0x13ea228c65309f5 0x174c27d4035806a 0x117633084fa88ab 0x1bfa1a1c34309f5) (w 0x1c7427d446387b6 0x11be2e584fa88cb 0x144a23bc70f09f5 0x125427d447b87b6)))) (q (q (q (w 0x10e61ed84388903 0x702245c64d09f5 0x11ac27d41c187b6 0x12461ed84da88d7) (w 0x13ea146c28d09f5 0x153427d44958dd2 0x8be11784fa8937 0x13ea0e2c1c509f5)) (q (w 0xfd427d41a18342 0x5760ae84fa87eb 0xa720d5c0410355 0x68c27d40418082) (w 0xc601884fa8347 0x13ea097c12f09f5 0xab427d429d8566 0x2a605484fa855b))) (q (q (w 0x13ea159c2c109f5 0xf6c0dc42c18a1e 0x4600884fa8373 0x159a1edc6f909f5) (w 0x105403b410d821a 0x127e1ec8076893b 0x1da250c3c7098d 0xed422344a58822)) (q (w 0x8fc18983fa876b 0xa8c1fd44478426 0x19a414044a785e6 0x92c1c28215058a) (w 0xa0624a82350526 0x1b920fec15703f9 0x75c0c74385847e 0x13b2221c19f0886)))))) (q (q (q (q (q (w 0x55c37e44a98186 0xec40aec15d089e 0x1d40c884f2889f 0xc2c18b82fd02f6) (w 0x12b62a983b1046e 0x18ec358849505c9 0x55c11b82a104f2 0xec418784ad088a)) (q (w 0x1da0aec3b102ba 0x16941e842a1801e 0xb961d8855306fa 0x169c0ab842107a5) (w 0xb961d882e5088a 0x131c104870b096d 0x60c25584f703a2 0xb9420081f903d2))) (q (q (w 0x10040f984e102ba 0x13c20e8c15d05ca 0x6e40e841e98bd6 0x1920aec15d05ca) (w 0x13420dcc17b0072 0x8ec02e41d1840e 0x128c31884f283e7 0x8ee1ec827683f3)) (q (w 0xd0a13bc2fb07f1 0x1be05a846b00de 0xeec03b42e5885e 0xc3e214807685f7) (w 0xcea0dec1bd0705 0x128401f437d877e 0x123403b403f898e 0x141c0f584e28707)))) (q (q (q (w 0x3ae075841a83d7 0x12ac279845f09fd 0x12340cf818e8763 0x1d0403b419f818e) (w 0x84c11f83fa8777 0x30e061807687a3 0x806100835105c9 0xd441fcc6110151)) (q (w 0x45c1c3844a8803 0x8840c443878772 0xb5427983a509f2 0x1852110c2cd058e) (w 0x109c27f43a5840a 0x108610187408837 0x33617c869f0199 0x128c24980f9096d))) (q (q (w 0x109e33382a081f3 0x1232153c351054d 0x2406580330b0a 0x16341618073044a) (w 0xce06382930686 0xd44039c5b50151 0x89414982c28197 0xd0c1c580b48853)) (q (w 0x10a405481cd006a 0xf2424e403586a2 0xe2e1e28076839b 0x10a400b822505cd) (w 0x130421185ea802f 0x108e1e6856885cf 0xa42217c0950b45 0xa4631a82f707a2))))) (q (q (q (q (w 0xd1a1e8c09d0069 0x3aa18ec457063a 0x6a425440eb8352 0x117e20584b28897) (w 0xada18dc31b0e01 0xef41a5446b8816 0x22e392808a8697 0x17a005c4910015)) (q (w 0x1b4270405f81b2 0x3f405380f48923 0x104416684f0814f 0x38c12f82b881eb) (w 0x12a614982f684bf 0x13da256c01f04a1 0x8241ae41338266 0x12ce2b280a5066a))) (q (q (w 0xcd42b2820901f9 0x8241e584c6866b 0x11461a88450897f 0x1d4a029c05700a5) (w 0x5bc1b183d3071e 0xdc030827d0296 0x5e4274805301e2 0xf3426383bf09f2)) (q (w 0x131c2908045066a 0x2aa1b1c009079a 0x6427e836f037a 0x114c1b686c106d2) (w 0x54c31d807f003e 0x13a425984a301e2 0x13e40bc83630256 0xf342638335077e)))) (q (q (q (w 0xa1c2354019808a 0x13c4041863505e6 0xd8427e852d003a 0xe4c1c883d30d8e) (w 0x62c13e816f0032 0xd8c00f81530256 0x131c27c817900a6 0xcd407883cd077e)) (q (w 0x11427484b30946 0x7608f81668033 0x116027826f0331 0x1cb2029c3c90445) (w 0x91c19c40ab8296 0xeea08fc26b04c6 0x52e0e7812b8826 0x54e24c80ff0961))) (q (q (w 0x59e25780ff092d 0x14b20b7c3510035 0x106c03b418b8dee 0x88e120865c837b) (w 0x93c20b845b09fd 0xf3418a83430cba 0x14b4167807509fa 0x15416a80ed0656)) (q (w 0x3b610484c7013e 0x3b407780b700e9 0x1da123c0f1013e 0xf34268824f81d6) (w 0x95c02d426b898e 0x3dc0cf405b80c6 0x14001825504a6 0x17412d8494800b)))))))) (q (q (q (q (q (q (q (w 0x16c1358741000a 0x81c104852d04a2 0xb3c123801f0406 0xca002c0f101da) (w 0x16e3a08033806a 0x824031c345098d 0x81c26882d50492 0x27c101800500b6)) (q (w 0xf3422d8152800b 0x42c1a381670382 0x131c0fc84a3059a 0x3bc10482ed016e) (w 0x18a02dc2a301e2 0x1344209805b00b2 0x27c11282c3000a 0x27c214405b840e))) (q (q (w 0x1084019405b80b6 0xd1a019c09f00b6 0x14a40b1814506e2 0xf407881410c56) (w 0x11ec24f810508ae 0x41426383cd059a 0xcc002805500b2 0x16e13a81b480b3)) (q (w 0x2dc24980ff0955 0x16407780050946 0x7e2031c0f1013e 0x18c02dc05b016e) (w 0x27c078805901de 0x16c0774059800a 0x1404f80f100aa 0xa14125849480b7)))) (q (q (q (w 0x164177862b046a 0x16c0788005020a 0xb141a983e280c7 0xc741498481059a) (w 0x16402d810500c6 0x1607880050066 0x8b407886c308ad 0x12b42964033800a)) (q (w 0x1254019835d01fa 0x46008800501e2 0x16631a82d306b9 0x1411680110ca2) (w 0xd7435e84e68023 0xd1202dc141000a 0x1d0416a84fd080e 0x15c26380c10022))) (q (q (w 0x139c296803b00ba 0x3f41ae801f01e2 0x13fa031c0050066 0x7d427c84f70472) (w 0x3b600284e7070a 0x7ac11e847509f1 0x3b40fe84870cba 0x1f40ab811d02fa)) (q (w 0x131c031810d01aa 0x19401e805702e2 0x14b427e803b00ba 0x4407882d505a6) (w 0x3f400f84e700b6 0x46002803306ba 0x3cc019c14d01f1 0x15e1678005007b))))) (q (q (q (q (w 0x1694164852b0dc9 0x15c1ae84e70022 0x101c1dd405b800a 0x13e41df805b092a) (w 0xb2427e863b0a56 0xd7407e85a505aa 0x16002801100ae 0x4614a80bb05e9)) (q (w 0x16427380050c25 0x9dc27f405789ce 0x16627382950176 0x2402dc2410a59) (w 0x15c1ae800500b2 0x16e02d835c80b3 0x1af4069819b0205 0x2403d829500f2))) (q (q (w 0xd7400280f100b6 0x164049843309ce 0x15e00284e700ae 0xc8c02b8033059e) (w 0x27435d403380ae 0x115c36c800880af 0x142a78057000a 0x16e002854e80b3)) (q (w 0x124c13d81410a69 0x12ac16784a301fe 0x164145805b0a82 0x14004405981e2) (w 0x197202dc03300ae 0x25c077802f05a6 0xf340a5406381e2 0x7ca032c209098e)))) (q (q (q (w 0x1942548635046a 0x81c028803709a2 0x16c031810509c2 0x16e019805901e2) (w 0x1d404b842501dd 0x15c002805b03f2 0x153c019805901e2 0x9a019c0050066)) (q (w 0x9e02e80610276 0xf1202cc58d0429 0x2540ee40198032 0x1861d5807680b7) (w 0x1ce2031c179098d 0x240128235005e 0xf3c2bd842f0c6a 0x3c406082930952))) (q (q (w 0x3f4273835d000a 0x7b4067402f8066 0x64c0f3406580fa 0x2f40a4807583fe) (w 0xe40f881370012 0xcc00280f10236 0xbc07e84e706ba 0xcc032807480f3)) (q (w 0x108c22d407581e2 0xd7401782d509fa 0x139c01981f509fe 0x2f4003802f00ea) (w 0x1e019835d09ce 0x85412981d907dd 0x17439d807f046a 0x4740118007005a)))))) (q (q (q (q (q (w 0xcc07880bd00ca 0x1e407e84e706ba 0x107409c85c0800f 0x194068811d0046) (w 0x1c00480b900f6 0xd74019800501e2 0x1b7403c80fd09ce 0x161ae84e701fa)) (q (w 0x1e00280a50079 0x1400382cf0945 0xbfa002c0330406 0x41c0048055013e) (w 0x7cc013400780ae 0x41c2d280808047 0x14400181070046 0x1c0ba8097006e))) (q (q (w 0x1e09284c68007 0x12da011c40b00ed 0x912005c4f30016 0xa3c1fa402784be) (w 0xf9415580d6805b 0x392017c03907ae 0x11c400080470166 0x6b40d881bf0246)) (q (w 0x7dc36440018306 0x23c268403386ca 0x18cc1d48454806f 0x127427a403985c6) (w 0xd3c2368484807b 0x1461cf839a808f 0x15625181610955 0x20c047803509e1)))) (q (q (q (w 0x19620581aa80af 0x117203ac45f0945 0x6dc359849b0b02 0xd4401a8017016a) (w 0xeac09a84e080f3 0xe640b4823680fb 0x181203fc3a30aa6 0x74c255863507be)) (q (w 0x1d0403f84ff07e2 0x1fe27084d10306 0x1fc19981450315 0x13440c183ab09fa) (w 0x23c013407f89c2 0x1fc049c4f10103 0x131c39f84d10016 0xeac27980d900fa))) (q (q (w 0x2c296809280fb 0x8fc09a873f09a2 0x138406c83ab00fa 0x13ca005c40109e6) (w 0x2c03ec4f90312 0x1b5434d86f68017 0xb1413c81c908ae 0xbac1f4407f8416)) (q (w 0x24e1a883070be6 0x19dc1c381170d55 0x2411f812d0462 0xd4424580790cb6) (w 0x24c30b8095840a 0xab422840978196 0x2761a883e1051e 0x27e1a882e507b5))))) (q (q (q (q (w 0xfc4251810f09fd 0xd3410f83dd0112 0x34347848508fa 0x98c21882690456) (w 0xbdc17c8287047a 0x16a424880ad061a 0x36412c819d079a 0x1384005838906b2)) (q (w 0x361d5874109fa 0x2c03f837d09f1 0x1fe27083ab01b2 0x38c058804d0001) (w 0x1fc278808f01be 0xeac006873f09a2 0x3627e84e106b2 0xe9404480af00a9))) (q (q (w 0x13c439f84e1033a 0xd44005809700f2 0xecc004400b801a 0xaec2de81a30a42) (w 0x32c1f482870532 0x27404f805709e2 0x2c268855b05ca 0x2e06c800d06a2)) (q (w 0x361a880730129 0x3c406c827f014d 0x102c09a873e809b 0x15e205833a80ab) (w 0x15940bc805107a9 0xfc41ba827d00ae 0xc5c2cd84ff09f2 0x3f420582fd0c6a)))) (q (q (q (w 0x1427884f301b2 0x13f402a84f080a3 0x156005800509c2 0x17ec02187310239) (w 0x1c4012869c80e7 0xbdc148810301a6 0x15c00c80bb00f6 0x1427880f100e6)) (q (w 0x14427980fd06ba 0x13f406c822d0e82 0x129a00cc00b09c2 0x36412c8263047a) (w 0x2012c005077e 0x15c40f0821d0512 0x9439f84d1011e 0x14400c84f90a32))) (q (q (w 0x102c11684e106b2 0x13f400284f109e6 0x600580d90e82 0x10d436a840307d9) (w 0xfa414382eb07e6 0x102c1888317062a 0x6627e800509e2 0x96268831f08a1)) (q (w 0x2c000800507b5 0x144006802480a3 0x8b400c85b1085a 0x2c00284f101b2) (w 0x15422640018002 0xc3402684f9077e 0x2c06c8741045a 0x85c33140198002))))))) (q (q (q (q (q (q (w 0xdc22882870576 0x13c427e840b001a 0xd4402685b1000a 0x41868019085a) (w 0x606c800b045a 0x41ec83c500c1 0x10b409880088017 0x18d43a4858c801b)) (q (w 0x3614980a1001a 0x134200cc02309e1 0x340364023881a 0x96400084e10016) (w 0x13f400c873f01b2 0x427b83c707ce 0x194278400b8e7e 0xf9c27e800b000a))) (q (q (w 0x2e00084f70e7e 0x2c2ad83e70715 0xc9c1c1400b8002 0x164c13981fa801b) (w 0x6630f83030b6e 0x96005847b0775 0x92026c1770239 0x176a012c00b0972)) (q (w 0x534088827b0596 0x1102028c321034e 0x10f202ac05301ba 0x4fa02bc4870cca) (w 0xe8c138844506fe 0xe8c30f82f080c3 0x1942a9828080cb 0x13c2032c2930b1a)))) (q (q (q (w 0x1960418065006e 0x132036c4b900ed 0x186c18b80610086 0x19a019c03300ae) (w 0xcc25540438016 0xce27080ad015e 0x10c21584ff074a 0x37a026c02509c2)) (q (w 0x13fc019804d00ca 0x2c27080430856 0x62427c4033804a 0x12e427980330087) (w 0x1cfc01b40338016 0x8f402a40378b52 0xc3424082f909e2 0x138405680af0956))) (q (q (w 0x120401b84f0809b 0x13d4012804d01be 0x692012c0330016 0x2c20480250786) (w 0xbdc18684aa804b 0xbca019c0ad015e 0x36c029823d04ba 0x14278821b0572)) (q (w 0x19b40a14037861a 0x5f40e38127055e 0x6e40e1811d0042 0xa41348519003e) (w 0x20c06d84d104ca 0x13d407884410ae2 0x13cc06c80fd06ba 0x8b4002848f09e2))))) (q (q (q (q (w 0x8601280d90016 0x14298803709e9 0x364012822d0016 0xff429e400b8042) (w 0x5ac0bf40218746 0x960ac85ad0ad6 0xbe2014c2d102a9 0x1b9a01bc0290192)) (q (w 0x9a41db404d825a 0x472029c19905e6 0x7141c0844f0ce6 0x15e15e836680ab) (w 0x662030c0c90d3d 0xb1c02785c50e0e 0x1961498205098e 0x11bc1ca823f0151))) (q (q (w 0x119a033c3510b92 0x8541bf86e30396 0x147c029828d0b9e 0x15410284c7009e) (w 0x154316806706e6 0x2fc111405380ce 0x15843a4834280ab 0x1ce33580a880e3)) (q (w 0x112203cc4a109ed 0x184410a407f847e 0x1a2044c351013a 0x12c0d881af032e) (w 0x37c071802b0242 0x12e34a80768057 0x82a034c6510c55 0x5b4263409582be)))) (q (q (q (w 0x27e0af83c0812f 0x6a050c169098d 0x57c1d6401b82be 0x29e0af865a814b) (w 0x16f2058c15f0d55 0x57c0a740b982be 0x2f629284c68177 0x192a05fc4eb098d)) (q (w 0x57c15940c982be 0xfe0af803e819f 0x131a068c201098d 0x57c0b740ab8156) (w 0x35e0af843a81ab 0x1e206cc187098d 0x14278407982be 0x37600584b681b7))) (q (q (w 0x123c1a540df84c2 0x1f400284f509f2 0x14f2072c4fd01be 0xf2c1ad836f067e) (w 0x13f427984f50242 0x37c05d834901d6 0x1432f40ed81ca 0x93a072c0e501da)) (q (w 0x138407284ff0856 0x39627a80dd097e 0x99a076c0eb0689 0x1a6084806902c2) (w 0x37a077c1a702c9 0x123c03a40ed81da 0x11a407784a280eb 0x1d04090848109e2)))))) (q (q (q (q (q (w 0x39407680df09ea 0x3bc034801881df 0x3b422c80dd01ca 0x1a6075806c8033) (w 0x130200cc01909f9 0x3ca036c4bd077a 0xb8421b80f908e6 0x3ae310843681cb)) (q (w 0x6600c800f00d1 0x124a034c00f0689 0x425b40038006 0x11d2076c2610032) (w 0x8f414382b70bca 0x2dc1af831705ee 0x138416f833a81df 0x3b41e680190002))) (q (q (w 0xd41e880ce81db 0x62067c351002e 0xa9a065c0ed0196 0xa6400d8119031e) (w 0x27404483e906ea 0x425b826106a2 0x3b4065807d0037 0x29a044c1a90032)) (q (w 0x6c04982b100fe 0x32c13080cf0112 0x641a88001096e 0x1ca03fc0ed0352) (w 0x64076807f000a 0xac429f80a68113 0x27400d83e90126 0x3c406582610112)))) (q (q (q (w 0x3b425b835100fe 0x600c81a90002 0x200dc4130542 0x894003407f858e) (w 0x442b98009023a 0x8fc0558589019a 0x25403f83a90626 0x1e0d480010032)) (q (w 0x4209800f066d 0x1962008c0430a12 0x36429e811d07fe 0x441b9815d0746) (w 0x6400081a9012a 0x111415880d68023 0x10e1d48313047e 0x1a203fc37b0c79))) (q (q (w 0x4413080898826 0x111c31940118002 0x984049c35d000a 0x7e2055c0110002) (w 0x3c427c863301de 0x6a4055809501b6 0x1422384130002 0x4d413040ab8022)) (q (w 0x4400084130126 0x18ca049c0ab09c6 0x3f408282610086 0x4404983730042) (w 0x1622008c0190002 0x2dc0fd40218e2e 0x188411386df000e 0x441858021086e))))) (q (q (q (q (w 0x8fc21b40078002 0x4418580070ae6 0x23c21f40078002 0x6c2aa82c709e2) (w 0x98404b836d042e 0x41cb83b90162 0xad2008c019000e 0x640008011058e)) (q (w 0x29405e80088023 0x8cc2f9869f0b02 0x44308823f0872 0x6a003c0070032) (w 0x18c14140118aae 0x6e2f186c7046a 0x169405f80250611 0x6c1c784a708c2))) (q (q (w 0x4404482c706e6 0x1e00c8001000e 0x11e41fd82bd0279 0x18e40aa80a10192) (w 0x441b986f7052e 0x1c1078213047e 0xa0a003c0190002 0x8d40bd81510dee)) (q (w 0x40088159057e 0x3aa003c0070032 0x1e0038001059a 0x155c06885510649) (w 0x423b84e109fe 0x460d48019000e 0x8ca00dc3b90161 0x6a010c243018a)))) (q (q (q (w 0x8541bc80d5022e 0x27401080a7047e 0x4404a835108ee 0x1c0d480190002) (w 0x64003835107f2 0x13e417d84f68003 0x4193812a800f 0xaa403d829a8023)) (q (w 0x6618b861b01a6 0x2c16f8001000d 0x128a00dc00107ce 0xfdc2a84021865a) (w 0x440d4800f000e 0x32003c01b0002 0x82006c0070002 0x40425482d5015a))) (q (q (w 0x12dc010c5190762 0x6a400682610aa2 0x13cc003801b0022 0x142a88076804b) (w 0x12340d480250087 0x960038001064e 0x13cc03b80210aa1 0x1c246801b064e)) (q (w 0x460d480110002 0x14640b980030761 0x1dc2a88011096e 0x13e424684e10352) (w 0x1c000832709ee 0xc9c021802509e6 0x4003848d0352 0x7))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15772106807),(1,131956429242423),(2,1761313),(5,16644522015),(6,131953878548535),(7,16711630971),(9,127008760782983),(10,60148413452881787332517935),(11,1058472920454586482),(12,626462344346448235736973123699),(14,752161614064861198),(17,12214804599),(19,4353868498390212665366),(20,1121528813870358743),(21,2393606614691834101841524385112086),(22,136904366006386),(23,75264524642080826546430097),(24,9187537018878160076914),(25,1013425368838955035),(26,1058472920454709362),(27,9187564045425673167002),(28,1139547610694230130),(30,126452025376855),(31,8633724805868461219855),(32,224308761468960),(34,63472774989377978509819935),(35,4206335084793312657414),(37,1080963974315294774),(38,1044962121572868231),(40,9335169517713907490961),(41,41377110001515992488477957235006504991),(42,112713364906123),(43,1044962122311327955),(44,968390482211733654),(45,1035946122064060530),(47,8855085734203220115487),(48,1121525514597228691),(50,5050916748231600495773308248391711),(51,1121525515335164018),(52,136901680873519),(53,28110587807869520008265734),(54,1080990365010223134),(55,124259243548786),(56,7932613387893298421774),(57,9150643533480996814962),(58,8486466127797655625783),(59,8188248174),(60,15704383535),(62,16107962400),(63,1121523315976618153),(64,4353868498391756177439),(69,1035927980457254994),(79,131956831281199),(84,129208120082546),(90,124259243802738),(92,86864572973078),(93,9335137998015013797935),(97,1085434587788042295),(99,15704932475),(106,71032952232041246001872943),(109,704545),(110,16644522142),(111,16644522030),(112,17594266632206),(113,17594266599438),(114,136904298446881),(115,9334903784441547784225),(116,123707608793245),(121,86871888822305),(122,136904298127475),(124,86871620321313),(125,436896995765116953),(126,123155906691105),(133,1013430876665798801),(137,16913350779),(138,131952066560054),(143,495449290492346382),(148,8892371075658583056529),(151,76473450461718548955234418),(153,128655343083563),(173,1121520012877856801),(178,131951059394598),(185,508965585724760081),(194,70728875539728028401917966),(198,842271545871089778),(200,6510313504),(202,684594975270502431),(204,7748127950899635281934),(208,139102516559986),(213,67078129016879),(217,16711360598),(222,138546384887918),(226,9187564043223428407410),(230,8188125271),(232,1302582),(234,698125016411553834),(237,1139545409993547963),(244,963800558974787598),(247,963787914523910158),(262,1824026575072108616),(264,139102651064474),(268,531478088182734870),(272,1121526615115489463),(276,963870386419859479),(278,10604478497),(279,1103502867535650930),(285,128650578870327),(290,6510215200),(294,15100747921),(296,7564079388915934544008),(300,10603585551),(304,1302574),(306,56630687957006),(315,1139526165050114081),(316,132506252378321),(329,14430134386),(334,1139527816330846322),(336,136901680873582),(338,114912522731674),(352,1135043460707532914),(364,76473229028697973461344270),(371,72541378852456033413357600),(372,83566574952471),(384,1751932692720738310),(391,68727396483179),(396,128655411011707),(397,1121528813467205789),(404,1121528812326428718),(407,463924643527843887),(408,102806484934678),(414,62128917282848),(416,1135035761172635702),(417,118207835979890),(424,129208120270962),(426,15436898419),(427,15705333875),(430,123155906756641),(437,134154512908402),(443,1121528813870391469),(448,139104933027954),(450,1058466872469971101),(454,134704335839346),(462,8486322015906839584791),(467,14362271859),(471,1062974317032202355),(474,9335151492319476555933),(482,1917039),(499,15704998011),(501,1139534964968824946),(514,1139531665762771132),(527,63229301415995),(531,1121528264047149174),(545,9335151500564605853842),(549,1117025211222253623),(561,9335169517710417797235),(562,9335174000970690699378),(580,391845605254864921),(581,124257096065138),(594,67077927714903),(617,126458199982199),(627,123155906789409),(641,136353804632183),(648,1080950778497736734),(650,247723820176367641),(662,14430077081),(665,136354878374007),(680,14362787959),(681,16980353224),(685,16644489335),(688,85214298890254),(692,1531950),(701,14094540954),(706,139102315430088),(709,70730646499233746624864338),(710,118211594494102),(714,15101305032),(724,25840670990362),(727,15101165721),(748,129206710657163),(752,129206845006024),(753,1121528814205984976),(764,1022376496222134319),(793,16711778457),(819,16108011631),(825,1121530463137489065),(839,1842004685268148230),(864,1121528813870399654),(885,128658296397871),(890,4612194984015730008111),(891,132506923409578),(897,391843407305375775),(902,136904298438801),(917,819741999438880800),(927,1499182),(929,56630687752223),(933,1139514621117661341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x342a882cd0ab5 0x37a001c0030352 0xc22584f70356 0x1382003c00107ce) (w 0x1c00780030186 0xc00083c48007 0x12d4036841e8003 0x1342001c00b097a)) (q (w 0x2e39f80078002 0x1d2a006c00103a1 0x18cc1718673076a 0x460e5838108ca) (w 0x13d2001c4270005 0x372001c003081e 0x38200dc6670542 0x105427882930066))) (q (q (w 0x138425b825909ea 0x1f400580030036 0x12a001c007040e 0x37c007873f0002) (w 0x1c10380dc8037 0x6c1e682a10043 0x1f401080f50037 0x1f41668020804b)) (q (w 0x128c24484aa8067 0x1c3412684e1096e 0x1f4010803309e2 0x12dc099805e8067) (w 0x19c00d84530066 0x840058007004a 0x1654085401b8006 0x1f401082d705ba)))) (q (q (q (w 0x5cc27b40338036 0x1c03384e10926 0x6c010800304c2 0x408a8033004a) (w 0x129406d40038036 0xc01e80da800f 0x6e3338021001e 0x3e2012c70d02b5)) (q (w 0x84019c0fd05c2 0x3c003403d8006 0xc27c83bf000f 0x19c26840438042) (w 0x154004404b8002 0x134437a83490916 0x13fc27084e70002 0xa9202ac00309ee))) (q (q (w 0x4c02e825103aa 0xec270800f01e2 0x6ec0c0801f09ce 0x4b41ae81cb0132) (w 0x1382009c00109a2 0x13e427b83a10bf2 0x51c02a801309fe 0xb6c10a804b09ee)) (q (w 0x2c021801105c6 0x13441ae84e709c2 0x8427c801b0002 0xf4012803d0006) (w 0xe00680030042 0x13d403484150365 0x372008c0dd0016 0x2ec2c54013859a))))) (q (q (q (q (w 0x9b403584ff053e 0x6440208355060a 0x1a3c1a1847f048a 0x2b405980af0602) (w 0x16a408f8083010a 0x13841e680030172 0x6e251825909e6 0x6c207825900e1)) (q (w 0x2c27a800f0022 0x96425181ef01ba 0x4e009800b0022 0x13c400881950015) (w 0x15a008c4b70026 0xdc0cc8009075e 0x1342f1826900c2 0x426883730442))) (q (q (w 0x1a41d38029079a 0x7436040138006 0xf3400983570266 0x44005800304b2) (w 0x194029401381ba 0x4c00583cd09a2 0x4406e80030002 0x4740e284d08037)) (q (w 0x9e41bb80010652 0x65406e800305ae 0x4c16682e109e2 0x12dc00880dd0036) (w 0x4400380dc8023 0x13d2003c00b079a 0x4a408e400b839a 0xd7400581c5005e)))) (q (q (q (w 0xcc003822d0636 0x4407880db09a2 0xc00080dd001e 0xe0e78001801a) (w 0x2003c18d0001 0x77c000400b8182 0x3e0fa8000801b 0x2008c1ff0001)) (q (w 0x80c00040138ad2 0x760f180008037 0x200fc1e50001 0x1764000402183ae) (w 0xa61178000804b 0x2017c1db0001 0x39c000403381d2 0xee18c8000806f))) (q (q (w 0x201ec3850001 0xc01540018662 0xae14982c08007 0x1642a984050b09) (w 0x1d0c27a40418b1a 0x3c4019822c8087 0x13603a84fc8097 0x62029c72b09e1)) (q (w 0x139c1ae800f801e 0x6600280f101ca 0x134400983cd0475 0x21c16c84a280ab) (w 0x7a402a84b701c6 0x4c25b804f096e 0x104c0de404f89a2 0x13440278013079a)))))) (q (q (q (q (q (w 0x2c273404f8022 0x3a00cc0e50032 0xcc079400f8016 0xce02780f108c6) (w 0xcc273800f06b9 0x64027800501e2 0x36c20881bd009e 0x6c009804f079a)) (q (w 0xd403780a2801f 0x134200cc01706a2 0xce25184b70a2a 0x3e401b829d00a1) (w 0x128a01ac00f045a 0x12dc00984f301f6 0xde007801909e2 0x1782027c0b90025))) (q (q (w 0x1fc06a803106f2 0xc3401e80a88063 0xdc027800f045a 0x6600780190452) (w 0x1bda01bc35d0065 0xa4c1a18059003e 0xde01b8012809f 0x132019c0330025)) (q (w 0x8b426880f90e1a 0xdc019800501b6 0x11a00cc0110032 0xa422140338092) (w 0x134417480008053 0x13dc18784fe808f 0x106400983cd0093 0x134407c870d006a)))) (q (q (q (w 0x6402380db045a 0x6c00884b7006e 0x12f402285048033 0xc00940358026) (w 0xb5400c4003801e 0x4c0168031006f 0xb600783510022 0x2d400b8025000d)) (q (w 0x1e00783510526 0x5e007802d00e6 0xc600c800f0071 0xcf201cc0530025) (w 0xcbc1a78483041a 0x426284bd0432 0x4c007838909e6 0xc401b84d309e2))) (q (q (w 0xcc1974031802e 0x24425d851104ca 0xc4047839d011a 0x5c0098389001e) (w 0x4a018c03709e2 0xc5401e403385ce 0x13c40188032807b 0x22a018c4d1006e)) (q (w 0x1bdc00f857b050e 0xdc27880190c66 0x5c00880310022 0x26c00a82c2803f) (w 0x161401580090692 0xd429682d3047e 0xa4c27c805b004a 0x7c2998019001e))))) (q (q (q (q (w 0xe400b8013013e 0xb24027401589a2 0x16c01280090136 0x2600c800f0526) (w 0x24278808f0001 0x134425b8017002a 0xc28240158022 0x5e17080188007)) (q (w 0x13c4009870309a1 0x9340b24007800e 0x134427a81210032 0x24029401f8026) (w 0x4c0038015003e 0x261678018800f 0x1e0088007096d 0xb4002800f00e5))) (q (q (w 0x10c06d4005800e 0x12dc002800709a2 0x1401e85ae800b 0x1c11680190022) (w 0x13c42a88080800b 0x1e279801905aa 0x20c047834309e1 0x12dc00384d0802b)) (q (w 0x84108812e800f 0x4ba00ec00f003a 0x740d0836b005e 0x13c200ec00f0526) (w 0x1f4009801d0e06 0x158400a401d89a2 0x4c00780b904b2 0xf1c0118076803f)))) (q (q (q (w 0x7c26b84dd0682 0x7400380050026 0x540068040803b 0xfac14980010106) (w 0x141a9800f016a 0x14cc0134001803a 0x13c40478003011e 0x1c00e85330002)) (q (w 0xe34221400189a2 0x4c37580488007 0x7429980050002 0x600884b7000e) (w 0x2c18b800304ed 0x8b408980c70076 0x1dc0008005001e 0x1064002801300f2))) (q (q (w 0x4400080db09a2 0x3c18580288003 0x4002803b018e 0x2001c0050226) (w 0x5c00040078012 0xf1c01f81848013 0x93400c400b80ee 0x13c4281800b0002)) (q (w 0x140098009000e 0x2001c4b70006 0x6c00880030096 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h95 h96 h97 h103 h108 h109 h114 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u127 (R u95 Z1594 95) 127),(R Z3013 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z509 u66 66),(R Z2058 u103 103),Z3756,(R Z509 u66 66)⟩,⟨Z790,Z2343,Z4118,Z790⟩,⟨Z1235,Z2693,Z1235,Z1235⟩⟩,⟨⟨Z175,Z1780,(R u108 Z3111 108),Z175⟩,⟨Z558,(R u34 Z2135 34),Z3924,Z558⟩,⟨Z935,Z2371,Z4164,Z935⟩,⟨(R u82 Z1325 82),Z2755,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u39 Z309 39),(R u109 Z1887 109),(R (R Z3225 u125 125) u128 128),(R u39 Z309 39)⟩,⟨(R u109 Z654 109),Z2211,Z3977,(R u109 Z654 109)⟩,⟨(R u82 Z1012 82),(R u108 Z2472 108),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1404,(R u63 Z2815 63),Z1404,Z1404⟩⟩,⟨⟨Z403,(R (R u39 Z1981 39) u167 167),(R u63 Z3269 63),Z403⟩,⟨(R (R Z748 u31 31) u143 143),(R u108 Z2268 108),(R (R Z4050 u32 32) u96 96),(R (R Z748 u31 31) u143 143)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2623,(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R u95 Z1484 95),Z2946,(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u127 (R u95 Z1599 95) 127),(R u63 Z3023 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z519,Z2080,Z3868,Z519⟩,⟨Z807,(R u109 Z2357 109),Z4137,Z807⟩,⟨Z1268,Z2700,Z1268,Z1268⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1795 u97 97) u103 103),(R u63 Z3126 63),(R Z193 u66 66)⟩,⟨(R (R Z590 u44 44) u140 140),(R u98 Z2152 98),Z3939,(R (R Z590 u44 44) u140 140)⟩,⟨Z952,(R u63 Z2388 63),Z952,Z952⟩,⟨Z1341,Z2787,Z1341,Z1341⟩⟩,⟨⟨(R u39 Z316 39),(R u34 Z1916 34),(R u63 Z3232 63),(R u39 Z316 39)⟩,⟨(R u109 Z663 109),(R u108 Z2253 108),Z4028,(R u109 Z663 109)⟩,⟨Z1057,Z2488,Z1057,Z1057⟩,⟨Z1429,(R u63 (R u39 Z2823 39) 63),Z1429,Z1429⟩⟩,⟨⟨(R u1 Z423 1),Z2011,Z3318,(R u1 Z423 1)⟩,⟨(R u95 Z758 95),(R u108 Z2273 108),Z4061,(R u95 Z758 95)⟩,⟨(R u95 Z1157 95),(R (R Z2642 u119 119) u123 123),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z1500,(R (R Z2960 u123 123) u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1736 98),(R u63 Z3030 63),(R u65 Z125 65)⟩,⟨Z532,(R u109 Z2097 109),Z3902,Z532⟩,⟨Z818,(R u109 Z2362 109),Z4154,Z818⟩,⟨(R Z1283 u81 81),Z2733,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),(R u63 Z3139 63),(R u65 Z237 65)⟩,⟨Z630,(R u98 Z2160 98),Z3960,Z630⟩,⟨(R Z966 u81 81),(R u63 Z2401 63),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z1367 u31 31) u155 155),Z2794,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z328,(R u98 Z1938 98),(R u63 Z3239 63),Z328⟩,⟨Z719,(R u108 Z2257 108),(R (R Z4035 u32 32) u96 96),Z719⟩,⟨(R u82 Z1103 82),Z2525,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1469 u31 31) u157 157),(R (R Z2906 u119 119) u128 128),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z2021 39),Z3500,(R u65 Z447 65)⟩,⟨Z777,(R u109 Z2320 109),(R (R Z4068 u32 32) u96 96),Z777⟩,⟨Z1182,Z2652,Z1182,Z1182⟩,⟨Z1534,Z2966,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u39 Z1751 39),(R u63 Z3037 63),(R u65 Z129 65)⟩,⟨Z546,(R u109 Z2109 109),Z3917,Z546⟩,⟨(R u82 Z907 82),Z2367,Z4158,(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z287,(R u108 (R u98 Z1839 98) 108),Z3220,Z287⟩,⟨Z650,(R (R Z2195 u44 44) u171 171),Z3970,Z650⟩,⟨(R u82 Z1007 82),(R (R Z2457 u44 44) u176 176),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u95 Z1384 95),(R Z2805 u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩⟩,⟨⟨Z343,(R u98 Z1948 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z343⟩,⟨Z724,(R u108 Z2262 108),Z4046,Z724⟩,⟨(R u82 Z1115 82),Z2594,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u95 Z1475 95),(R (R Z2910 u119 119) u128 128),(R u95 Z1475 95),(R u95 Z1475 95)⟩⟩,⟨⟨Z455,Z2054,Z3639,Z455⟩,⟨Z782,(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z4075 u32 32) u96 96),Z782⟩,⟨Z1218,Z2681,Z1218,Z1218⟩,⟨Z1546,Z2997,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u95 Z1595 95) 127),(R Z3015 u114 114),(R u65 Z24 65)⟩,⟨Z512,(R Z2059 u103 103),Z3773,Z512⟩,⟨Z792,Z2345,Z4122,Z792⟩,⟨Z1248,(R Z2696 u114 114),Z1248,Z1248⟩⟩,⟨⟨Z184,Z1781,(R u108 Z3113 108),Z184⟩,⟨Z559,(R u108 (R u98 Z2145 98) 108),(R (R Z3925 u32 32) u96 96),Z559⟩,⟨(R Z940 u17 17),Z2374,Z4165,(R Z940 u17 17)⟩,⟨(R u82 Z1329 82),Z2781,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u109 Z1898 109),(R (R Z3226 u125 125) u128 128),(R u39 Z310 39)⟩,⟨(R u109 Z657 109),(R (R Z2222 u111 111) u123 123),Z3979,(R u109 Z657 109)⟩,⟨Z1021,(R u108 Z2474 108),Z1021,Z1021⟩,⟨Z1423,(R u63 Z2817 63),Z1423,Z1423⟩⟩,⟨⟨Z404,(R (R u39 Z1982 39) u167 167),(R u63 Z3270 63),Z404⟩,⟨(R (R Z749 u31 31) u143 143),(R u108 Z2269 108),Z4056,(R (R Z749 u31 31) u143 143)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2624,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u95 Z1485 95),Z2948,(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u95 Z1600 95) u96 96),(R u63 Z3024 63),(R u1 Z100 1)⟩,⟨Z522,(R u109 Z2091 109),Z3895,Z522⟩,⟨Z812,(R u109 Z2358 109),Z4139,Z812⟩,⟨Z1277,(R Z2722 u181 181),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1800 34),(R u63 Z3128 63),(R u1 Z205 1)⟩,⟨Z612,(R u108 (R u98 Z2154 98) 108),(R (R Z3946 u32 32) u96 96),Z612⟩,⟨Z962,(R u63 (R u39 Z2390 39) 63),Z962,Z962⟩,⟨(R (R Z1363 u31 31) u155 155),Z2788,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z317,(R u98 Z1932 98),(R u63 Z3233 63),Z317⟩,⟨(R u109 Z664 109),(R u108 Z2254 108),Z4030,(R u109 Z664 109)⟩,⟨Z1065,Z2499,Z1065,Z1065⟩,⟨Z1430,(R u63 Z2824 63),Z1430,Z1430⟩⟩,⟨⟨(R u1 Z424 1),(R u39 Z2013 39),Z3319,(R u1 Z424 1)⟩,⟨(R u95 Z762 95),(R u109 Z2307 109),Z4062,(R u95 Z762 95)⟩,⟨(R u95 Z1160 95),(R (R Z2645 u119 119) u123 123),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z1510,(R (R Z2961 u123 123) u125 125),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R u63 Z3031 63),(R u65 Z126 65)⟩,⟨Z541,(R u109 Z2102 109),(R (R Z3903 u32 32) u96 96),Z541⟩,⟨Z821,(R u109 Z2363 109),Z4155,Z821⟩,⟨(R Z1285 u81 81),Z2745,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1829 98),Z3177,(R u65 Z238 65)⟩,⟨Z632,Z2170,Z3964,Z632⟩,⟨(R Z969 u81 81),(R u63 (R u39 Z2402 39) 63),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u95 Z1368 95),Z2795,(R u95 Z1368 95),(R u95 Z1368 95)⟩⟩,⟨⟨Z329,(R u98 Z1942 98),(R u63 Z3241 63),Z329⟩,⟨Z720,(R u108 Z2258 108),Z4039,Z720⟩,⟨(R u82 Z1107 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z2907 u119 119) u128 128),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z449 65),Z2051,Z3560,(R u65 Z449 65)⟩,⟨Z778,(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z4070 u32 32) u96 96),Z778⟩,⟨Z1192,Z2678,Z1192,Z1192⟩,⟨Z1535,Z2992,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u39 Z1763 39),Z3071,(R u65 Z130 65)⟩,⟨Z547,(R Z2114 u97 97),Z3918,Z547⟩,⟨(R u82 Z910 82),Z2368,Z4159,(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),(R Z2751 u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z288,(R u108 (R u98 Z1840 98) 108),Z3222,Z288⟩,⟨(R u109 Z651 109),(R Z2196 u171 171),Z3972,(R u109 Z651 109)⟩,⟨(R u82 Z1008 82),(R (R Z2458 u44 44) u176 176),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1391 u123 123),(R u63 Z2808 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z400,(R u98 Z1949 98),(R u63 Z3265 63),Z400⟩,⟨Z729,(R u108 Z2265 108),Z4047,Z729⟩,⟨(R u82 Z1119 82),(R Z2616 u179 179),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u95 Z1476 95),Z2912,(R u95 Z1476 95),(R u95 Z1476 95)⟩⟩,⟨⟨Z486,Z2055,Z3641,Z486⟩,⟨Z784,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4076 u32 32) u96 96),Z784⟩,⟨Z1224,Z2682,Z1224,Z1224⟩,⟨(R Z1547 u96 96),Z2998,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u95 Z1597 95) 127),(R Z3017 u114 114),(R u65 Z25 65)⟩,⟨Z517,(R Z2060 u103 103),Z3774,Z517⟩,⟨Z795,(R Z2354 u45 45),Z4135,Z795⟩,⟨(R Z1260 u17 17),(R Z2697 u114 114),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z185,Z1792,(R (R Z3119 u123 123) u128 128),Z185⟩,⟨Z565,(R u98 Z2148 98),Z3929,Z565⟩,⟨Z950,Z2375,Z4166,Z950⟩,⟨(R u82 Z1331 82),Z2782,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z314,(R (R Z1901 u97 97) u103 103),(R (R Z3227 u125 125) u128 128),Z314⟩,⟨(R u109 Z659 109),(R u108 Z2250 108),Z3980,(R u109 Z659 109)⟩,⟨Z1023,(R u108 Z2479 108),Z1023,Z1023⟩,⟨Z1424,(R u63 (R u39 Z2820 39) 63),Z1424,Z1424⟩⟩,⟨⟨Z405,(R (R u39 Z1983 39) u167 167),(R u63 Z3272 63),Z405⟩,⟨(R (R Z750 u31 31) u143 143),(R u108 Z2270 108),Z4059,(R (R Z750 u31 31) u143 143)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2630,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R u95 Z1487 95),Z2958,(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3025 63),(R u1 Z103 1)⟩,⟨Z528,Z2093,Z3896,Z528⟩,⟨Z814,(R u109 Z2359 109),Z4140,Z814⟩,⟨Z1280,(R Z2726 u181 181),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1812 34),(R u63 Z3135 63),(R u65 Z232 65)⟩,⟨Z618,(R u108 (R u98 Z2157 98) 108),Z3955,Z618⟩,⟨Z963,(R u63 Z2392 63),Z963,Z963⟩,⟨(R (R Z1364 u31 31) u155 155),Z2789,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R u39 Z318 39),(R u98 Z1936 98),(R u63 Z3234 63),(R u39 Z318 39)⟩,⟨Z665,(R u108 Z2255 108),Z4032,Z665⟩,⟨(R Z1070 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1441 u96 96),(R u63 (R u39 Z2826 39) 63),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z2016 39),Z3325,(R u65 Z443 65)⟩,⟨(R u95 Z764 95),(R u109 Z2309 109),Z4063,(R u95 Z764 95)⟩,⟨(R u95 Z1166 95),(R (R Z2646 u119 119) u123 123),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z1532,(R (R Z2964 u123 123) u125 125),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3035 63),(R u65 Z127 65)⟩,⟨Z542,(R u109 Z2103 109),Z3913,Z542⟩,⟨(R Z824 u96 96),(R u109 Z2364 109),Z4156,(R Z824 u96 96)⟩,⟨(R Z1286 u81 81),(R (R Z2747 u119 119) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u108 (R u98 Z1836 98) 108),(R Z3198 u190 190),(R u65 Z239 65)⟩,⟨Z646,(R (R Z2191 u44 44) u171 171),Z3965,Z646⟩,⟨(R u82 Z997 82),Z2435,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u95 Z1379 95),Z2799,(R u95 Z1379 95),(R u95 Z1379 95)⟩⟩,⟨⟨Z331,(R u98 Z1943 98),(R u63 Z3242 63),Z331⟩,⟨Z721,(R u108 Z2259 108),Z4044,Z721⟩,⟨(R u82 Z1109 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1473 u31 31) u157 157),(R Z2908 u119 119),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z450 65),Z2052,Z3613,(R u65 Z450 65)⟩,⟨Z779,(R (R u109 Z2324 109) u111 111),(R (R Z4073 u32 32) u96 96),Z779⟩,⟨Z1212,Z2679,Z1212,Z1212⟩,⟨Z1536,Z2994,Z1536,Z1536⟩⟩⟩,⟨⟨⟨Z139,(R u39 Z1764 39),(R (R Z3094 u44 44) u188 188),Z139⟩,⟨Z551,(R u34 Z2122 34),Z3919,Z551⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2369,Z4160,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1322 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,Z1852,Z3223,Z300⟩,⟨Z652,(R u108 Z2198 108),Z3975,Z652⟩,⟨(R u82 Z1009 82),(R Z2459 u176 176),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1394,(R u63 Z2811 63),Z1394,Z1394⟩⟩,⟨⟨Z401,(R u98 Z1950 98),(R u63 Z3266 63),Z401⟩,⟨Z735,(R u108 Z2266 108),Z4048,Z735⟩,⟨(R u82 Z1120 82),(R Z2619 u179 179),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1478,(R Z2933 u185 185),Z1478,Z1478⟩⟩,⟨⟨Z497,Z2056,Z3651,Z497⟩,⟨Z786,Z2329,(R (R Z4077 u32 32) u96 96),Z786⟩,⟨Z1227,Z2690,Z1227,Z1227⟩,⟨(R Z1548 u96 96),Z3003,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u95 Z1598 95) 127),(R u63 Z3019 63),(R u65 Z28 65)⟩,⟨Z518,Z2064,Z3866,Z518⟩,⟨Z805,(R u109 Z2356 109),Z4136,Z805⟩,⟨Z1265,(R Z2699 u114 114),Z1265,Z1265⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1794 u97 97) u103 103),(R u63 Z3125 63),(R Z191 u66 66)⟩,⟨(R (R Z588 u44 44) u140 140),(R u98 Z2151 98),Z3934,(R (R Z588 u44 44) u140 140)⟩,⟨Z951,Z2381,Z4167,Z951⟩,⟨(R u82 Z1332 82),Z2783,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u39 Z315 39),(R u34 Z1910 34),(R Z3229 u128 128),(R u39 Z315 39)⟩,⟨(R u109 Z660 109),(R u108 Z2252 108),(R (R Z4019 u32 32) u96 96),(R u109 Z660 109)⟩,⟨Z1038,(R (R Z2485 u111 111) u128 128),Z1038,Z1038⟩,⟨Z1428,(R u63 Z2821 63),Z1428,Z1428⟩⟩,⟨⟨(R u1 Z411 1),(R (R u39 Z1984 39) u167 167),Z3317,(R u1 Z411 1)⟩,⟨(R u95 Z753 95),(R u108 Z2271 108),Z4060,(R u95 Z753 95)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2641 u119 119) u123 123),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R Z1498 u125 125),(R (R Z2959 u123 123) u125 125),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1735 98),(R u63 Z3029 63),(R u65 Z118 65)⟩,⟨Z531,(R u109 Z2096 109),Z3897,Z531⟩,⟨Z816,(R u109 Z2361 109),Z4153,Z816⟩,⟨(R Z1282 u81 81),Z2732,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u108 (R u98 Z1827 98) 108),(R u63 Z3137 63),(R u65 Z233 65)⟩,⟨Z621,(R u108 (R u98 Z2158 98) 108),Z3959,Z621⟩,⟨(R Z964 u81 81),(R u63 (R u39 Z2399 39) 63),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z1366 u31 31) u155 155),Z2793,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z1937 98),(R u63 Z3237 63),(R u39 Z320 39)⟩,⟨Z718,(R u108 Z2256 108),Z4034,Z718⟩,⟨(R Z1072 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1447,Z2901,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z2019 39),Z3327,(R u65 Z446 65)⟩,⟨(R Z772 u111 111),(R u109 Z2311 109),Z4064,(R Z772 u111 111)⟩,⟨(R Z1178 u119 119),Z2647,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1533,Z2965,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1746,(R u63 Z3036 63),(R u65 Z128 65)⟩,⟨Z545,Z2106,Z3916,Z545⟩,⟨(R u82 Z906 82),(R u109 Z2365 109),Z4157,(R u82 Z906 82)⟩,⟨(R u18 Z1290 18),(R (R Z2748 u119 119) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z275,(R u98 Z1837 98),(R Z3200 u190 190),Z275⟩,⟨(R u109 Z648 109),(R (R Z2193 u44 44) u171 171),(R (R Z3966 u32 32) u96 96),(R u109 Z648 109)⟩,⟨(R u82 Z1000 82),(R (R Z2456 u44 44) u176 176),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1381,(R Z2804 u114 114),Z1381,Z1381⟩⟩,⟨⟨Z332,(R u98 Z1944 98),(R u63 Z3244 63),Z332⟩,⟨Z723,(R u108 Z2261 108),Z4045,Z723⟩,⟨(R u82 Z1113 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u95 Z1474 95),(R (R Z2909 u119 119) u128 128),(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩,⟨⟨(R u65 Z452 65),Z2053,Z3632,(R u65 Z452 65)⟩,⟨Z781,(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z4074 u32 32) u96 96),Z781⟩,⟨Z1215,Z2680,Z1215,Z1215⟩,⟨Z1545,Z2995,Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z172,(R Z1770 u33 33),(R (R Z3096 u44 44) u188 188),Z172⟩,⟨Z556,(R u34 Z2134 34),Z3923,Z556⟩,⟨Z917,Z2370,Z4161,Z917⟩,⟨(R u82 Z1323 82),Z2753,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z308,(R u109 Z1886 109),(R (R Z3224 u125 125) u128 128),Z308⟩,⟨(R u109 Z653 109),(R u108 Z2200 108),Z3976,(R u109 Z653 109)⟩,⟨(R u82 Z1011 82),(R (R Z2460 u44 44) u176 176),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1403,(R u63 (R u39 Z2814 39) 63),Z1403,Z1403⟩⟩,⟨⟨Z402,(R u39 Z1965 39),(R u63 Z3267 63),Z402⟩,⟨(R (R Z747 u31 31) u143 143),(R u108 Z2267 108),Z4049,(R (R Z747 u31 31) u143 143)⟩,⟨Z1129,(R Z2620 u179 179),Z1129,Z1129⟩,⟨Z1479,(R Z2934 u185 185),Z1479,Z1479⟩⟩,⟨⟨Z498,Z2057,Z3742,Z498⟩,⟨Z788,Z2341,(R (R Z4078 u32 32) u96 96),Z788⟩,⟨(R Z1229 u96 96),Z2691,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3004,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
