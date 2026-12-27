import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2575397 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16241279043) (lf 548871) (lf 548871)) (lf 12685025453) (lf 63228026183699) (lf 3514795)) (node (lf 3154239495) (lf 100617327796375) (lf 9150593986187843240136) (lf 3359067)) (node (lf 119309428007063) (lf 106115557187757) (lf 13060808269526108487714) (lf 9664593936)) (node (lf 53330676293649) (lf 14430036103) (lf 133605831098546) (lf 12214255662))) (node (node (node (lf 10134560903) (lf 15369715802) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 6241853525) (lf 3211559)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 1810525) (lf 3342691)) (node (lf 12550643867) (lf 9298023808194401697964) (lf 1859783) (lf 10201415704)) (node (lf 1876137) (lf 15638143177) (lf 9298262528114529304756) (lf 105565330604086))) (node (node (node (lf 110512261243017) (lf 16241279077) (lf 110512261243017) (lf 110512261243017)) (lf 133602945179827) (lf 119311441649815) (lf 3391803)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 121510733455517) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 12953551024) (lf 1630362445917274154) (lf 10469851164)) (node (lf 3825606697) (lf 7315628109) (lf 66528306077785) (lf 117660227125306))) (node (node (lf 1155085) (lf 12685058227) (lf 123709622509781) (lf 3342661)) (node (lf 118209782161559) (lf 1548349) (lf 9298167940976408625308) (lf 3539325)) (node (lf 10403111055) (lf 11953940565911115726914) (lf 1990771) (lf 14362632278)) (node (lf 58827831861259) (lf 1712209) (lf 1711436585126035516) (lf 12885819456)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 118211795902611) (lf 3293453)) (node (lf 1187857) (lf 100617260679318) (lf 1794139) (lf 3539291)) (node (lf 972861642219094152) (lf 139100906021045) (lf 893029) (lf 85772107743256)) (node (lf 811043) (lf 7047028807) (lf 68727597867061) (lf 1597486))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 16443416787) (lf 3309867)) (node (lf 3422773267) (lf 101717107875993) (lf 53332555816989) (lf 3309929)) (node (lf 102814874558603) (lf 9298023808193998979228) (lf 127558517047462) (lf 138548666662936)) (node (lf 1026919682631073954) (lf 6107537483) (lf 991287) (lf 119858981978166))) (node (node (node (lf 1812062219) (lf 16913309820) (lf 1812062219) (lf 1812062219)) (lf 133602945163411) (lf 118761685827734) (lf 3277117)) (node (lf 99516339626131) (lf 1414163272303001642) (lf 139103322218709) (lf 3277173)) (node (lf 121506572230805) (lf 614467) (lf 62129722712141) (lf 138548935098396)) (node (lf 12416524455) (lf 14832771277) (lf 136905641107641) (lf 12483117114))) (node (node (lf 112709673787531) (lf 12416622741) (lf 136904298930391) (lf 3342663)) (node (lf 12282159239) (lf 68723839311931) (lf 1585320401323098192) (lf 10939924496)) (node (lf 1261710) (lf 1679561) (lf 64329148424243) (lf 1876003)) (node (lf 94569476931722) (lf 7583965201) (lf 139104597409980) (lf 14362001475)))) (node (node (node (node (lf 1597579) (lf 14362124374) (lf 1597579) (lf 1597579)) (lf 1360113478899417126) (lf 133605092909203) (lf 3391773)) (node (lf 82209907429036952849055752) (lf 66524279136281) (lf 1558295504352788506) (lf 3473761)) (node (lf 1269787) (lf 106115557138589) (lf 1941733) (lf 102264782405656)) (node (lf 1859747) (lf 7047159881) (lf 136905641320629) (lf 827438))) (node (node (node (lf 7305658333200028598407) (lf 15033303136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105564995944616) (lf 14564368533) (lf 3457327)) (node (lf 10403094675) (lf 136902151184565) (lf 68725987057749) (lf 3457387)) (node (lf 14698111123) (lf 1441187618913452080) (lf 13282196222757233557544) (lf 102265050841116)) (node (lf 100616656707719) (lf 99740291233316286277107722) (lf 1684412238985347126) (lf 12214681654))) (node (node (node (lf 10403029131) (lf 16912449642) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3473729)) (node (lf 1237015) (lf 103916399648939) (lf 139103322218653) (lf 3342711)) (node (lf 121508719730837) (lf 1663171) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 15637815465) (lf 14832738445) (lf 136905573990584) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 16443154581) (lf 136903762043033) (lf 3408207)) (node (lf 7896026202252887867526) (lf 68723839311925) (lf 12986944727638820388896) (lf 105562780467216)) (node (lf 35736342732825) (lf 1876173) (lf 134706483716307) (lf 917539)) (node (lf 4094009387) (lf 123709085524113) (lf 1139544861982818492) (lf 15033172035)))) (node (node (node (node (lf 4764803079) (lf 133055269191766) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 8929206032956583854226) (lf 3260709)) (node (lf 114908697059465) (lf 66524816023577) (lf 990912328639266970) (lf 3162467)) (node (lf 50031738707987) (lf 139101174472861) (lf 15638225063) (lf 117657945423896)) (node (lf 1417379) (lf 13490512009) (lf 139104933028021) (lf 16241279022))) (node (node (node (lf 92919001325703) (lf 868453) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 5973401671) (lf 3309875)) (node (lf 12013723795) (lf 136902151184537) (lf 123709890977997) (lf 3342701)) (node (lf 120409073868947) (lf 106115557171377) (lf 59930565173291) (lf 117658213859356)) (node (lf 819747502366670982) (lf 119860392116362) (lf 8121131065) (lf 138550679928886))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 3825639445) (lf 53332287332377) (lf 3178821)) (node (lf 12282175639) (lf 103366643826858) (lf 8265136760400524181660) (lf 3391869)) (node (lf 990895282651873428) (lf 630851) (lf 1657386792527921232) (lf 1597475)) (node (lf 1400875) (lf 183623811153990) (lf 2072701) (lf 119859653066816))) (node (node (lf 1171471) (lf 3691405351) (lf 136904298930377) (lf 3162451)) (node (lf 101715094462613) (lf 68723570810909) (lf 15101296848) (lf 119856431841296)) (node (lf 53330676293661) (lf 5839069255) (lf 134156727894226) (lf 16643981347)) (node (lf 7315365933) (lf 1728595) (lf 3293443) (lf 868419))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241942642) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686285) (lf 102158438002440724053245970) (lf 3547567)) (node (lf 9731956875) (lf 101167352135846) (lf 8265118743802991411352) (lf 3391835)) (node (lf 119309428007061) (lf 106115557187741) (lf 1089996469384528034) (lf 133050571571216)) (node (lf 319523) (lf 963880284776317062) (lf 2007157) (lf 12482723886))) (node (node (node (lf 11208302727) (lf 14630600794) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 5973385237) (lf 3309863)) (node (lf 936845489248256140) (lf 106115288719529) (lf 53332555817045) (lf 3178857)) (node (lf 14698127515) (lf 9298023808194401697948) (lf 1859751) (lf 10201464856)) (node (lf 1482925) (lf 14564270217) (lf 9298276040562678857908) (lf 12214362166))) (node (node (node (lf 900812294115631238) (lf 16242221170) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213615283) (lf 118761685926086) (lf 3473723)) (node (lf 15944596496403) (lf 9150449853405299277976) (lf 139103053766861) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 12953518256) (lf 1630361895557480490) (lf 10469900316)) (node (lf 7046832169) (lf 14027432139) (lf 66527500640313) (lf 119859250413626))) (node (node (lf 9887797121271134789642) (lf 12148170901) (lf 136903762043093) (lf 3162439)) (node (lf 12282159251) (lf 35738222026805) (lf 1843297) (lf 3383707)) (node (lf 10335993998) (lf 1646787) (lf 7852679267) (lf 14631067738)) (node (lf 90067113590792198824411146) (lf 6510223437) (lf 139104664527037) (lf 133053792796736)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 133605361361107) (lf 3457297)) (node (lf 44532435656719) (lf 1515577) (lf 1558296054712647754) (lf 3318163)) (node (lf 972878684850667668) (lf 103916399599773) (lf 958565) (lf 10939990040)) (node (lf 1368227) (lf 4899528713) (lf 112434528969722038816768052) (lf 14362001454))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 14295916693) (lf 3326251)) (node (lf 5570256915) (lf 136901614297257) (lf 68725718605909) (lf 3342697)) (node (lf 120407060603019) (lf 1581121) (lf 1908841) (lf 10940022812)) (node (lf 1368103) (lf 7181393995) (lf 942167) (lf 123157516910646))) (node (node (node (lf 2885804043) (lf 917610) (lf 2885804043) (lf 2885804043)) (lf 133603213598867) (lf 118211594469526) (lf 3350935)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 123709890928797) (lf 3342709)) (node (lf 103914386186381) (lf 680003) (lf 62129722712109) (lf 376867)) (node (lf 11342766217) (lf 15906513101) (lf 136904835801273) (lf 12483166266))) (node (node (lf 95118293049483) (lf 16443187381) (lf 123709622509721) (lf 3162443)) (node (lf 14429642887) (lf 68723570860085) (lf 1585320401323098144) (lf 9664053264)) (node (lf 1228942) (lf 1745097) (lf 7718330451) (lf 1876131)) (node (lf 102266058326154) (lf 62128917192777) (lf 139104597278908) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 1360113478899417102) (lf 133605361344659) (lf 3522845)) (node (lf 97316511015053) (lf 66524816023605) (lf 121510733439179) (lf 3490145)) (node (lf 50029725442067) (lf 139101174472885) (lf 2007269) (lf 105563317338136)) (node (lf 434217) (lf 14027399367) (lf 139104664576213) (lf 1876014))) (node (node (node (lf 13745036271623) (lf 133055940280416) (lf 13745036271623) (lf 13745036271623)) (lf 97318323159184) (lf 16443482325) (lf 3506479)) (node (lf 12013707411) (lf 136901614280857) (lf 68725987057741) (lf 3506539)) (node (lf 12550627467) (lf 1441187618913452064) (lf 16712016073) (lf 105563585773596)) (node (lf 12282306727) (lf 120410282221707) (lf 2039929) (lf 12214730806))) (node (node (node (lf 10403045515) (lf 16241279088) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 53332287348761) (lf 3506497)) (node (lf 10268893331) (lf 103916399648923) (lf 139103053717661) (lf 3187075)) (node (lf 121508719730829) (lf 1728707) (lf 139104127393965) (lf 12483584058)) (node (lf 12416524425) (lf 15906480269) (lf 1121530463204868280) (lf 12885450816))) (node (node (lf 112711552966797) (lf 1499191) (lf 136904298930389) (lf 3457359)) (node (lf 1253401) (lf 35738221912093) (lf 123709890961617) (lf 9664225296)) (node (lf 53328528777241) (lf 1876181) (lf 134706483716275) (lf 1335408)) (node (lf 4094042157) (lf 114912656949392) (lf 3162371) (lf 15033983072)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 35737416622125) (lf 1744981) (lf 3309861)) (node (lf 114910844559503) (lf 94300641405253634983526424) (lf 120960977617050) (lf 3195235)) (node (lf 50031738707979) (lf 139100905971869) (lf 1908935) (lf 119856968712216)) (node (lf 1482915) (lf 14564335817) (lf 136905641074869) (lf 16643981358))) (node (node (node (lf 92919001391241) (lf 1876074) (lf 92919001391241) (lf 92919001391241)) (lf 32439284441139) (lf 5839151175) (lf 3326259)) (node (lf 14161207443) (lf 136901614182553) (lf 139103322218715) (lf 3285391)) (node (lf 120409073868939) (lf 106115490054320) (lf 59930564976683) (lf 119857237147676)) (node (lf 1384489) (lf 1679437) (lf 8121032793) (lf 105565599039546))) (node (node (node (lf 13624369291) (lf 138554706460786) (lf 13624369291) (lf 13624369291)) (lf 7852204085) (lf 66526963769417) (lf 3195205)) (node (lf 14429659287) (lf 103366643826842) (lf 9298167940976811344028) (lf 3416479)) (node (lf 990895282651873420) (lf 696387) (lf 1657386792527921200) (lf 1335363)) (node (lf 58827831877675) (lf 183623811153934) (lf 1711436585663037532) (lf 123158187999296))) (node (node (lf 1140973575) (lf 3691307031) (lf 123709622395033) (lf 3277139)) (node (lf 119307280507029) (lf 68723570745373) (lf 15101264080) (lf 123154966773776)) (node (lf 35736342700049) (lf 12027664485213765386246) (lf 134156727894194) (lf 16644333688)) (node (lf 11879686315) (lf 50033618231379) (lf 3326211) (lf 1597546))))) (node (node (node (node (node (lf 1138823) (lf 16643981379) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 120410953392339) (lf 3383707)) (node (lf 9731956871) (lf 101167352135830) (lf 9150562459341049888920) (lf 3473755)) (node (lf 119309428007049) (lf 139101174472891) (lf 827491) (lf 136349106503696)) (node (lf 352291) (lf 1646665) (lf 68727597867123) (lf 12885426222))) (node (node (node (lf 10134610055) (lf 14630649946) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 14564368595) (lf 3326247)) (node (lf 936845489248256136) (lf 106115288719513) (lf 53332555817037) (lf 3211625)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 15235342503) (lf 133051108442136)) (node (lf 1876141) (lf 15638012041) (lf 991347) (lf 13087719478))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619585683) (lf 972895731106496662) (lf 3506491)) (node (lf 46731190542357) (lf 1531963) (lf 121510733389981) (lf 3506545)) (node (lf 86322065875085) (lf 1597507) (lf 1941613) (lf 133051376877596)) (node (lf 7046897705) (lf 14832738507) (lf 136905641238745) (lf 123157785346106))) (node (node (lf 86321394720907) (lf 16443154611) (lf 119311441764505) (lf 3211591)) (node (lf 14429642899) (lf 35738222026797) (lf 53332555800657) (lf 83572547584016)) (node (lf 10335993998) (lf 1679555) (lf 7852679251) (lf 15033172003)) (node (lf 90068884532266470469812234) (lf 7584096337) (lf 139104664395965) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 133605361377491) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 35737953558553) (lf 1558296054712647706) (lf 3375457)) (node (lf 972878684850667656) (lf 139100906021037) (lf 1876195) (lf 10200924184)) (node (lf 1400995) (lf 5973352521) (lf 139104933028083) (lf 14630469678))) (node (node (node (lf 13355901063) (lf 15369764960) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 14832836821) (lf 3359023)) (node (lf 5570453523) (lf 136901614297241) (lf 68725718605901) (lf 3359083)) (node (lf 120409073885339) (lf 35738221944865) (lf 66528037642313) (lf 10469359644)) (node (lf 30239724216359) (lf 6107521035) (lf 942135) (lf 12214640694))) (node (node (node (lf 5033287691) (lf 16241279082) (lf 5033287691) (lf 5033287691)) (lf 6863008549520194945170) (lf 1777753) (lf 3375425)) (node (lf 954862087250813074) (lf 1414163272302936090) (lf 139103322218701) (lf 3162487)) (node (lf 121506572230797) (lf 811075) (lf 68726792478765) (lf 1335342)) (node (lf 12416589993) (lf 14027432077) (lf 136905574121688) (lf 133053390143546))) (node (node (lf 112710479093899) (lf 12685058197) (lf 136903762043081) (lf 3195211)) (node (lf 14429905047) (lf 68723570860077) (lf 1585320401323032608) (lf 100065222246416)) (node (lf 10335993998) (lf 1876169) (lf 7718330419) (lf 868387)) (node (lf 1417261) (lf 62128917192721) (lf 139104060407996) (lf 14630469699)))) (node (node (node (node (lf 1597587) (lf 14362165334) (lf 1597587) (lf 1597587)) (lf 1360113478899384334) (lf 8043744303020015894674) (lf 3178789)) (node (lf 114908697059469) (lf 35737953443865) (lf 121510733439131) (lf 3514795)) (node (lf 50029725442059) (lf 106115557073053) (lf 1908963) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 139104664576181) (lf 868398))) (node (node (node (lf 40133852274697) (lf 136354475212896) (lf 40133852274697) (lf 40133852274697)) (lf 105564995944592) (lf 14832803989) (lf 3522863)) (node (lf 14161191059) (lf 106115288604825) (lf 68725987057693) (lf 3539307)) (node (lf 14698111115) (lf 1441187618913386528) (lf 16712016041) (lf 10469531676)) (node (lf 11342766215) (lf 119860459299010) (lf 8121131113) (lf 133053121708086))) (node (node (node (lf 11476787339) (lf 16643981424) (lf 11476787339) (lf 11476787339)) (lf 7852171315) (lf 66526426882073) (lf 3522881)) (node (lf 118207768879251) (lf 102816351084699) (lf 139103053652125) (lf 3219847)) (node (lf 846763051944411276) (lf 1859779) (lf 138554371768492) (lf 12885426211)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 136904768684216) (lf 13087801408))) (node (node (lf 918828891648401546) (lf 3825655859) (lf 123709622493337) (lf 3490127)) (node (lf 84628054252200188107210772) (lf 68723839311917) (lf 123709823844560) (lf 13087408144)) (node (lf 35736342732817) (lf 1026937276964864194) (lf 134706483585203) (lf 16241279011)) (node (lf 3288702989) (lf 123159329734800) (lf 3195139) (lf 1876035)))) (node (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 5973385299) (lf 3326245)) (node (lf 792713258540826760) (lf 106115288719541) (lf 120960977551514) (lf 3260771)) (node (lf 10537361555) (lf 139100905906333) (lf 1908903) (lf 123155503644696)) (node (lf 1417385) (lf 15638077641) (lf 9298276040563618513076) (lf 16912449582))) (node (node (node (lf 110511187435657) (lf 917605) (lf 110511187435657) (lf 110511187435657)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3211577)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 123709890977949) (lf 3375473)) (node (lf 8043618171440365453450) (lf 106115490054320) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 3825541159) (lf 6241755211) (lf 8121032761) (lf 12482797626))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 7852236853) (lf 53332287234073) (lf 3227973)) (node (lf 100615582834823) (lf 103366643761306) (lf 9298167940976811278492) (lf 3473789)) (node (lf 8117414155484147122316) (lf 630857) (lf 1657386792527724592) (lf 1597603)) (node (lf 32438747488267) (lf 183623811121166) (lf 1711436585663037500) (lf 15369502784))) (node (node (lf 3154255887) (lf 101717107957911) (lf 136904298930329) (lf 3293523)) (node (lf 101715094462601) (lf 95509714816837451367415836) (lf 123709823844560) (lf 15369109520)) (node (lf 53328528744465) (lf 14430052551) (lf 134156727763122) (lf 16912449571)) (node (lf 12684992683) (lf 63228026200147) (lf 3350935) (lf 917571))))) (node (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 133605092925651) (lf 3195149)) (node (lf 79174434898054) (lf 101167352037526) (lf 9150593986187708924056) (lf 3490139)) (node (lf 828746454143238280) (lf 103916399665309) (lf 860261) (lf 138548129792016)) (node (lf 417827) (lf 5973286983) (lf 68727597867093) (lf 548910))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 14832804051) (lf 3162411)) (node (lf 936845489248239752) (lf 136902151184567) (lf 68725987057755) (lf 3260777)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 1630375) (lf 136349643374616)) (node (lf 1876149) (lf 1663051) (lf 991319) (lf 117659958689846))) (node (node (node (lf 1138699) (lf 16912449637) (lf 1138699) (lf 1138699)) (lf 133603213631667) (lf 118761685926038) (lf 3522875)) (node (lf 86321931657363) (lf 33539064422427) (lf 139103053766813) (lf 3539313)) (node (lf 103914386186389) (lf 581699) (lf 68727060930667) (lf 136349911810076)) (node (lf 11879653543) (lf 15906480331) (lf 136905641238713) (lf 15369453626))) (node (node (lf 95117487743115) (lf 12685090997) (lf 123709622509769) (lf 3293511)) (node (lf 118209782145171) (lf 35738222026781) (lf 53332555800609) (lf 85771570872336)) (node (lf 1261718) (lf 1745091) (lf 7852679219) (lf 15033720928)) (node (lf 102815948431499) (lf 6510223377) (lf 139104597410012) (lf 138551351017536)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (lf 26941189349391) (lf 120410953375891) (lf 3522841)) (node (lf 82209907429036952849072136) (lf 66524816023607) (lf 1558296054712582170) (lf 3408225)) (node (lf 972878684850651272) (lf 139100906021021) (lf 1908965) (lf 100065759117336)) (node (lf 1466531) (lf 7047094345) (lf 136905641320661) (lf 15033172014))) (node (node (node (lf 13356032135) (lf 15033253984) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 16443449557) (lf 3408175)) (node (lf 10134659219) (lf 106115288703129) (lf 68725718605853) (lf 3391851)) (node (lf 12550627475) (lf 35737953509409) (lf 66528037642281) (lf 100066027552796)) (node (lf 10846928731713944436742) (lf 7181262859) (lf 712759) (lf 15369420854))) (node (node (node (lf 9597722763) (lf 16643981418) (lf 9597722763) (lf 9597722763)) (lf 8929043885775664726162) (lf 53332287348821) (lf 3408193)) (node (lf 954862087519248530) (lf 1414162721943142426) (lf 123709890863261) (lf 3252619)) (node (lf 121508719730843) (lf 1630403) (lf 68727060930605) (lf 12214255651)) (node (lf 11879653513) (lf 15906611405) (lf 136905574121656) (lf 136351925076026))) (node (node (lf 95118293082253) (lf 16443220149) (lf 119311441666201) (lf 3359055)) (node (lf 118209782145159) (lf 68723570860061) (lf 1585320401054597152) (lf 102264245534736)) (node (lf 18143888220177) (lf 1745101) (lf 7718199347) (lf 1335402)) (node (lf 3288703019) (lf 123709085556881) (lf 1139544861982818492) (lf 14631329882)))) (node (node (node (node (lf 873787397950750854) (lf 14362214486) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360112928808026126) (lf 8929188018558074372242) (lf 3195173)) (node (lf 97316511015049) (lf 66524816023593) (lf 120960977617098) (lf 3539297)) (node (lf 50031738724379) (lf 139101174472877) (lf 15638225095) (lf 13087473688)) (node (lf 1384611) (lf 15638012103) (lf 139104933028053) (lf 917550))) (node (node (node (lf 84122371432583) (lf 138553498501216) (lf 84122371432583) (lf 84122371432583)) (lf 105564995911824) (lf 1761367) (lf 3162419)) (node (lf 10403111059) (lf 136902151184553) (lf 123709890978005) (lf 3244397)) (node (lf 14698373275) (lf 1441187618644951072) (lf 1117020815994978472) (lf 13087506460)) (node (lf 12282290311) (lf 112163810721930) (lf 8121131097) (lf 136351656640566))) (node (node (node (lf 13624270987) (lf 16912449648) (lf 13624270987) (lf 13624270987)) (lf 4094107701) (lf 66526963769429) (lf 3547567)) (node (lf 10268893319) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3375485)) (node (lf 990878240020267148) (lf 598083) (lf 130307430383788) (lf 12886237248)) (node (lf 15637749897) (lf 5436432399) (lf 1121530463204868280) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 3825655847) (lf 136903762026649) (lf 3539279)) (node (lf 84628054252200188107210760) (lf 68723839311901) (lf 15101296856) (lf 117657408552976)) (node (lf 53328528777233) (lf 1630279) (lf 133605898215603) (lf 16241680498)) (node (lf 7315267629) (lf 123159329702032) (lf 3260675) (lf 1876163)))) (node (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 7852433491) (lf 3162407)) (node (lf 936828446616682632) (lf 101717107974297) (lf 120410617757850) (lf 3309923)) (node (lf 10537361547) (lf 7084401006900703232156) (lf 15637995687) (lf 15369175064)) (node (lf 1482921) (lf 14027399305) (lf 9150688575524852891828) (lf 102266795671606))) (node (node (node (lf 110512261177481) (lf 1876080) (lf 110512261177481) (lf 110512261177481)) (lf 102816619602099) (lf 119311441748119) (lf 3359035)) (node (lf 14161240211) (lf 9150449853405433594024) (lf 139103053766869) (lf 3408241)) (node (lf 1286173) (lf 12953551032) (lf 1630362445917470762) (lf 15369207836)) (node (lf 7046766631) (lf 5436448781) (lf 8120901689) (lf 13087752250))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 66526963769369) (lf 3293509)) (node (lf 118207768879239) (lf 102816283967642) (lf 9298154428528259072156) (lf 3506557)) (node (lf 990895282651824268) (lf 696393) (lf 1657386792259289136) (lf 14362001443)) (node (lf 58827831894059) (lf 183623408467982) (lf 1711436585662906428) (lf 12885770304))) (node (node (lf 3154239499) (lf 101717107859607) (lf 136903761928345) (lf 3342675)) (node (lf 119307280507017) (lf 106115557187765) (lf 1859683) (lf 9664544784)) (node (lf 53330676293657) (lf 118210990497927) (lf 1099011914909499570) (lf 16912769148)) (node (lf 15906218155) (lf 63228026216531) (lf 3482023) (lf 1597552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3a42fc40d0885 0x1542430c6fb044a 0x8ac3c248638a12 0x88c3784865844a) (w 0xf62432c8650dd6 0xe6c1ba486787ca 0x21ae371864c90d3 0xb6a32ac6030ca9)) (q (w 0x11bc1ba486d8222 0x21c6371862c90df 0x18b231fc6e30c7d 0xa2c142462d90d6) (w 0x21d6206849690e7 0x1af243bc3c310d1 0x1b3c35b48798dc6 0x15461b085510cba))) (q (q (w 0xcda32ec8710d79 0x12a43a146b78446 0xb9c3a146cf904a 0xfb40be84ee90f7) (w 0x21fe06f844890fb 0x22063cd85a70f15 0x220e2d385af0f6d 0x220c40d85a90f4d)) (q (w 0x221e0d987b2910b 0x157a444c1df0425 0x1af419b84ef0b86 0x5a2e1c64d0d1a) (w 0x18da445c18f0496 0x65411e86150da6 0x2236076816c8c6f 0x168a447c2e90661)))) (q (q (q (w 0xbac2ee489184d6 0x8c02248938b12 0xe4c1cd84488047 0x225e2938448912b) (w 0x17a244cc25f0499 0x193244dc1fd03fe 0x109443b489d8c7e 0x127424d84f709f2)) (q (w 0x227e23885d490ef 0x6a2450c58d0af9 0x11ec27d48a3855e 0x1b6436d868e914b) (w 0x22a606d816a914f 0x1e2c455c0db02cd 0x36406d87a6915b 0x1d8400b48af82ce))) (q (q (w 0x181436b48b18fd6 0x36c23781089167 0x22de34a8692916b 0x22ee27688b98ca6) (w 0x1b0c33948bd866a 0xae423e85d68ce7 0x175e2878513108a 0x18cc33ac6950ce9)) (q (w 0x1b6436d864e917f 0x49c09580169183 0x231637186809187 0xc640af48c78d1a) (w 0x232e30086449193 0x1a1a466c6db0c81 0x230c3e148cb9196 0x5a461c7bf0ea6))))) (q (q (q (q (w 0x4a43b1c7ef0ec6 0x230e461812d024a 0x5a467c8c50dad 0x5a468c77f1016) (w 0x5a3abc7d50eae 0x5a3b3c7670fe6 0x47c3a9c7bf0ea6 0x80419348d3823a)) (q (w 0x235e19f834311ab 0x18741b085fd0cc1 0x1334264837491b3 0x2376102834091b7) (w 0x228a46fc3170bda 0x119443748a3856a 0x238645c833490df 0x18c2471c4bb10ed))) (q (q (w 0x194410a86318bfe 0x144c18f85e891cb 0x239e0d281a70a22 0xdd43b5c76b002d) (w 0xd441a9849691d3 0x23b611c82ca91d7 0x23be28885130bcd 0x23c640e85a710b9)) (q (w 0x23ce3eb85af0f41 0x23d63d28751002d 0x23de15280d9020d 0x206a31ac6030c69) (w 0x23e63eb87a7051e 0xdd247dc5af0f71 0x11443db48fd8986 0x1b6247fc7ab0f4e)))) (q (q (q (w 0x11c42e849018db6 0x203c2d388349207 0x180434984ec920b 0x21243bf88a28c03) (w 0x228a483c301060a 0x1e7c3d787510602 0x242609980168ea3 0x242e40987610351)) (q (w 0xb62486c65906c1 0x17a2487c18d031e 0x228c488c5110a26 0x1dfc0d448a3921e) (w 0xad4451877f9092 0x169c3e7490f855e 0x11f444249138f82 0x17f430e491588d6))) (q (q (w 0x96433085fd832a 0x34c0b3425986c2 0x174248bc12f0c3b 0x246e23e89198b1a) (w 0x1d863b087eb1211 0xc0419e81fb05b1 0x2476289857a9213 0xc1416d491f8a1a)) (q (w 0x248e02a82de9243 0x1a32492c13302d2 0x24a610a892790e2 0xa22495c40f088d) (w 0x1d8a496c18b031e 0x24be09b8133025e 0x24c61a783530895 0x24ce3d085a90fc9)))))) (q (q (q (q (q (w 0x24d63d585a91069 0x13c249bc5af0f55 0x16342bd4939914e 0x22ce459866e9277) (w 0x59a49ec8e50669 0x1b8c337493f8262 0xf744a1c68d1283 0x1a0e36d8682928b)) (q (w 0x6a24a3c58d0b99 0x17442ea826f03a2 0x63c14149498402 0x11f42eb89490316) (w 0xa9419f83430b66 0x10d40a880ce8baf 0x13dc4a4c0af04da 0x204a4a5c10f021a))) (q (q (w 0x33a4a6c8450b4e 0x10c413680b1028e 0x36447b894b02ce 0x1d224a5c2a5067e) (w 0x1f324a7c2e905ce 0x1e724a8c74505ce 0x5a4a9c72d05ee 0x5a4aac74d0f12)) (q (w 0x33a496c931125a 0x255e05884350292 0x15e24acc4c502ad 0x111a4adc50d0a26) (w 0x8fc16c495d8812 0x144c2e7495f85fe 0x17fc36049618a1e 0x1e2c228879a92c7)))) (q (q (q (w 0x20dc257881e92cb 0x1b8c35649678e7a 0xbbc0ef82cc8dc7 0x6740d182c092d3) (w 0x25b6110833692d7 0x14fc2ad88790d59 0x25c643586ac92df 0x25ce0ce81a3057d)) (q (w 0x25d61a783530889 0x1b5a4bbc8c10665 0x99c19349798dc6 0x3ac072801692f7) (w 0x97c13382da92fb 0x17ce36985f292ff 0x4dc49780850df1 0x260e0ef82169303))) (q (q (w 0x33a4c2c097020d 0xe8c02149878862 0x84c31683349313 0x1814356853e9317) (w 0x263648086be8d5b 0x18ba4c7c1310ecd 0x1c9a320c6410db6 0xb324c8c28d051e)) (q (w 0x77c3cd489d913a 0x4dc24d49938f9e 0x180e3018646932b 0x19ba323c63f0dad) (w 0x17fc328466f90f2 0x12fc47e45ff8d82 0x21e605d81668d83 0x126a47ec42f0b3d))))) (q (q (q (q (w 0x1b0c35849978272 0x15024cdc6431333 0x266c166499d83be 0x1b6c357499b8a82) (w 0xb842a285ec8d5f 0x268632e8212933f 0x127a4d1c4330bd9 0x19e24d2c35106a6)) (q (w 0x19aa33cc6590da6 0xe8c053466b8da6 0x26a618285ea934f 0x1c024d5c2190ab9) (w 0x88c4d6c7970442 0x26b643289ac935f 0xb7a4d8c5470bc1 0xa443f249b383b2))) (q (q (w 0x26de206849e936b 0xdd24dcc5470ab9 0xbbc39949bb8972 0xac017844a937b) (w 0x27062168374937f 0xdd24e1c42f06e9 0x4f24e2c46108ce 0x11e41ba49c7817e)) (q (w 0x272e11c82889393 0x1eea4e6c19d0585 0x9ac2d049cf83be 0x26ea4e8c5cd0baa) (w 0x67411a49d3896e 0x160c2e64235846e 0x17524eac52b046f 0xaf24ebc28b0a56)))) (q (q (q (w 0x1c2c00b49d984be 0x99c1a0470b8e2e 0x68c11989db8686 0x1b5c2f049dd833e) (w 0x11404f46058c0a 0x277e04180a3045e 0xd8400185f30cb1 0x30c01a80330be7)) (q (w 0x5bc07a80f7018a 0x934130833e93c3 0x9bc2d149e39132 0xc0c26f45e58bca) (w 0x109c27b49e5860a 0x65c00b49e7888e 0xcfc0e682c0832f 0x144c4e849e98682))) (q (q (w 0x20c0b449eb8b9a 0x27be18a815e93db 0x13da4f8c2470511 0x12144f9c4fb0792) (w 0x5aa4fac36906de 0xb7a4fbc169016e 0xc0416e49f9848e 0x236646c819493f7)) (q (w 0x27f61a18201067d 0x27fe27c839b09ed 0x179a500c2e10bd9 0x7441194a03885e) (w 0xd0c2e78a0593fa 0x203408b8738940f 0x1e04146870c9413 0x68401f83749417))))))) (q (q (q (q (q (q (w 0x28361ca8382807f 0x1372507c8e109d5 0x13ba26dc4db06de 0x1a5436244dd87da) (w 0x284e20684469423 0x21fa50ac007010d 0x10cc2bc487f90de 0x286625d85ea942f)) (q (w 0x286e2e681d50ba1 0x287624f83c50935 0x13e250fc2470b01 0xeb42f94a2187de) (w 0x11a422343a98752 0x289610485e69447 0x126c24b805b076d 0x28a617b8332944f))) (q (q (w 0x28ae13285750b3d 0x1a02516c13705b5 0x13a2302c48b0c0a 0x28be1f283db1286) (w 0xdd2518c5470a79 0x2722519c47b08ea 0x1b0c34249c988e6 0xeac2a1848b0d62)) (q (w 0x28c00f80448d63 0x129c2474a35814e 0x123446384ea946f 0x1a4e50886929473) (w 0x15ea114c2290ab5 0xf942ae4a11848e 0x8a629782289477 0x13b251ec12302d1)))) (q (q (q (w 0x20c0b14a3f87ca 0x13bc4a183d89483 0x29161f285589487 0xcfa523c3e50f2d) (w 0xaa41434a498632 0xcfa526c1b11497 0x19841b04a4f8606 0x294646085e08cc3)) (q (w 0x294e34b86551451 0x2956221802d088d 0xb2a529ca5309d5 0x1a4c2744a5785de) (w 0xb643c14a598ab2 0x156252dc2e105de 0xf944338a5d8cde 0x298615585d494bf))) (q (q (w 0x1c32531c46909e9 0x1b4c32c4a65855a 0xa0a32cc3610d32 0x16bc3c04a678546) (w 0x114c532878094d3 0x1a3c1f284e894cb 0x176a36cc6d90db6 0x26342ed4a6b8b6a)) (q (w 0x16ec2db8a6d8ab2 0x29c6206888094df 0xb6a539c5b90bb9 0x27843754a7584de) (w 0x29e62c685e694ef 0x15f253dc3e109f1 0x121a53ec5910482 0x29fe221844b01c2))))) (q (q (q (q (w 0x168a32fc65f06c1 0x2a062bc858104ca 0x5ac08e8085002d 0x1cb4375811f12fa) (w 0x1d340bc8181115a 0x13b23a6c4370f12 0x25f61ed88ad9286 0x1a1a33cc67906c1)) (q (w 0x4ec24f46878d2a 0x1a0643586808d2b 0x179a435c4bf0bcd 0x2a162c98a838992) (w 0x128425385e70f39 0x2a26088848c950f 0x2a2e27c842d09f5 0x2a36090830305b5))) (q (q (w 0x177a547c8db0bcd 0x14c0b54a918c8e 0x1c3254ac1671527 0xddc1ee4a9788fa) (w 0x2a6e14683369533 0x8a54ec2a70ba1 0x63c12840238396 0x6e60c581b884a3)) (q (w 0x167a20ac3530829 0x144c2d0459f8a26 0x140e0c885028b43 0x93a1c1c34f0705) (w 0xd4c20c424f831e 0x7a60c681e88833 0x167220bc353082d 0x63c126459d8a26)))) (q (q (q (w 0x22462898890849b 0x7aa2d1c5130b45 0x14442ab41eb831a 0xede1a883b68aaf) (w 0xee21dac3510769 0x143c29b43b986a2 0x155628885548a6f 0x26b244cc18f1131)) (q (w 0x144c47e49ad8656 0x28361a78a0c91fb 0x1792515c5131455 0xd1c1bd45e58866) (w 0xec61a483b086f7 0x14c20f2c18503c9 0x142c2c545318a0e 0x8f60c3823c8b17))) (q (q (w 0x78a201c34b0805 0x60c0d741e3830a 0x14060c48500835f 0x29323a8c2a50ea1) (w 0x241c4874a4d81ba 0x243e0c789e2920f 0x13da0c3c1870c6d 0xd241d446378996)) (q (w 0x17e62fc80028753 0xa2fdc5fb0005 0x17dc00145f58bea 0x17de30a81948007) (w 0x65230ac6170329 0x186c0ca46178c32 0xd8632d8360832b 0x16c230cc6d10b61)))))) (q (q (q (q (q (w 0x1b6c30845b18d9a 0x182e361860a8c23 0x183a306c6570c19 0x195c309460f8cae) (w 0x186e36986988c27 0x187a32bc6d30cc5 0x1b4c313461f8da6 0x16c636985b08c4f)) (q (w 0x181a32dc6d50d35 0x1b5433646078daa 0x17d636a85f48cc7 0xd8230ac6d50c29) (w 0x1aec34e43618daa 0x1a6635d86a68cdb 0x185a001c6bb0005 0x1a2c30446178d76))) (q (q (w 0x199e34586668c13 0x17e233ec68b0cf9 0x1a2c32f45f98d16 0x189632586248cbf) (w 0x18ea315c64b0c55 0x192c2fd463b8c96 0x62e0c580168bf7 0x5a0cdc19b002d)) (q (w 0x63400b41918322 0x63e0c78016831b 0x5a0ccc199002d 0x1ddc00b464b8eb6) (w 0x1a6e3b980168d17 0x5a34ec72b002d 0x1dbc00b46a78ef6 0x5e37480168d77)))) (q (q (q (w 0x6a2004c0090351 0x4c0d4400f801e 0x6a63ae81a88027 0x1406282834d0a01) (w 0x140a361c7f70ed5 0x10a451545038a1a 0x179628985e48d9b 0x192a0c8c3550321)) (q (w 0x1fdc0d4464b868a 0x1a2e401868a8353 0x1a7234dc7ff0d35 0x201c353469d8e6e) (w 0x1aee3fd86ba8d4f 0x228a00bc6f5002d 0xe0420a46d1860a 0x19c2369c0c1031e))) (q (q (w 0x45c52b46d58d06 0x1ba613e88988db7 0x1cae0078009031d 0x3c23adc3ab0921) (w 0x1640f4475d804a 0xb6c0fe81e88ed7 0x3405f876f85be 0x1dde16385408ee7)) (q (w 0x1dee19a85ff0ab9 0x6ac14348a385d2 0x28ae1d9849c93c7 0x160250bc427142d) (w 0x173252bc57b0852 0x2a864408a9f8a2a 0x14842214aa3886e 0x2a8c553c78b154b))))) (q (q (q (q (w 0x109c2198a171547 0x27244404aa9885a 0x1e4c3c48aa308c2 0x1e6c2d38aa69547) (w 0xdd4551842f0b1e 0x1e02551c7890f26 0x1e2c22385a901da 0x10bc2c7879b0b4e)) (q (w 0x1e4c1ba8aa30af2 0x10a45504aa38f12 0xdd45518425080e 0x155a550c7890f26) (w 0x2a0c553c5eb0412 0x151c25786049507 0x1cb43ce8785129e 0x18dc54182a70f06))) (q (q (w 0x1e042e882470f2e 0x1e541d585af1102 0x2a8452b8aa90f16 0x101c21284290f1a) (w 0xdd455183f90816 0x28c231bc7890f26 0x48416d4aa192f2 0x2aa617a85fc9547)) (q (w 0x45c2f088cf091d 0x62a555c2ef095e 0x13c0ab4aad836e 0x642557c11f02d2) (w 0xd02558c0e901c6 0x17fc19a4ab3862a 0x14b446c4ab585d2 0x13fc29e452f8a5e)))) (q (q (q (w 0x1b5c54088d98dc6 0x254c30285e107f2 0xdbc3c984a1099e 0x27cc31b4ab78bb2) (w 0x1e041238a5a9573 0x105252dc5e103b2 0x13fc5184abb8176 0x59c080833e957b)) (q (w 0x123c2f0811105c2 0x1acc4cc86870dba 0x105454084ff1462 0x27d455b89170f0a) (w 0x1764244836f0f26 0x1cb455587830942 0x105255bc547099e 0x183c53b4abf8182))) (q (q (w 0x255435a829113da 0x3b40728a310f02 0x59c27f802501a2 0x44408a8a8102d2) (w 0x1e4c245848f07f2 0xdbc3a587870f22 0xa463cd85d90776 0x33253bc4ff0b01)) (q (w 0x55c0ad80af04da 0x6dc1434ac182ce 0x14042fd86a09587 0x2b1e2678a20958b) (w 0x7a2534c24714d1 0xb7c1808ac980aa 0x2af2565c16905b6 0x105434285811332)))))))) (q (q (q (q (q (q (q (w 0x2b2c088812f091e 0x1e0c257848914d2 0x1e2c3ca85471556 0x4440ec89f894d3) (w 0x28a424785411416 0x1b5c32a88c50dc6 0xbdc0b885e10dc2 0x11f43868a690f0a)) (q (w 0x1e0c257836f156e 0x282e3ca85471556 0x219417b81710ef5 0x29a41f083ef0f0a) (w 0x1e542a3836f09f2 0x2ade1f4877a94d3 0x282c4408a69152d 0x282e3cb8ab90c6e))) (q (q (w 0x1b5c2a085a914b5 0xa4434288c51332 0x11a4235879b0e1a 0x12bc55587831416) (w 0xeac3cb8547089a 0xa4631b8ab90f2a 0x1574505c98d0bb9 0xd0c50382190b06)) (q (w 0xb8418a8009056e 0x296e4ee80cd02be 0x1e14432817b1145 0x4743c1895514b6) (w 0x1c345608121023e 0x1bac3cb879308fa 0xf6c36a84909147 0x5ac225807907f2)))) (q (q (q (w 0x4744aa838101d6 0x11ac5608111023e 0x13e41e688a31102 0x1cb42678a7b158e) (w 0x2ae431b836f0522 0x1e541d587970a8e 0x228e2fd867e8523 0x3c009800912a9)) (q (w 0x29a61fc857c94b7 0xfa42ae4a7b8472 0x29e41e584f8952f 0x1e7426688811573) (w 0x1daa55ec6370522 0x2b2e16d82d90aa6 0x3b42244acd8bda 0x21c003813c959f))) (q (q (w 0x3b40b58167152a 0x2b4624483050632 0xf6c569c07902d5 0x19344a080ed15ab) (w 0x1e14432817b066a 0x1c342d4878115a2 0xb841d589f308d6 0xf2c37585ed0f2e)) (q (w 0x13343ca83e107de 0xa443ce8abd0f36 0x133427c4ad18c6e 0x8e41fc8a7695af) (w 0x2b66088849094ef 0x18dc2668ad109f1 0x298a568c2910f3a 0x2af45688a790796))))) (q (q (q (q (w 0x18dc148879d099a 0x92407182848523 0x2b461d58aaa957b 0x8e44394adb8a8e) (w 0xa0c0db895490e7 0x2b7e357853c95bb 0x125a570c3050bd9 0x1e3425c83c314e2)) (q (w 0x13e2538c6370522 0xa443c68ae38972 0x1e0a538ca710c6e 0xccc39682e9025a) (w 0x71c1414ae59452 0x27f450382330aea 0x16bc3c082a70686 0x12e451083c3092e))) (q (q (w 0x254a503c4b909f2 0x254e0bd83350246 0x1c34573c47d13e5 0x1574363865512a6) (w 0x12743cb89ad0a8e 0xf841f783c30dd6 0x2b8c3ce84b90f2a 0x125a4a9ca070f0a)) (q (w 0x12e4531840d0786 0x1e2c55c89528787 0x1e3425c8a710786 0x112a148c6370522) (w 0xe0422546378822 0x281e170834092a7 0x10041d44a718432 0x2b8e1bb83d89573)))) (q (q (q (w 0xf62574c8cf0919 0x151c1d585db1166 0x2bae2d2879a9167 0x2bbe1488aed8f32) (w 0x181256fcadf0ce1 0x110a578c5470756 0x16ac3c58af38a36 0x2bde2d5878a95eb)) (q (w 0x109c2168af50b99 0x1e243c983750866 0x2bd657782910f32 0xbbc08b8ae90bbd) (w 0x2be633983de95d3 0x177c36d85690919 0x156433783d88ad3 0x26ae2a289aa95f7))) (q (q (w 0x110a57ec30f0bd5 0x15142ac4aff95c6 0xfcc27a4b018bce 0x2c16042816a9607) (w 0x126c05b805b12a9 0x2c1e2238a55092e 0x8ca574c4af15d1 0x2c261a1833f0402)) (q (w 0x2c2e09a813112a9 0x13da586c5470ab1 0xdd4577847315ea 0x1b6a577c7890f26) (w 0x12bc2b785651522 0x15be55385e68acb 0x44424e4af58b2e 0x160c5364b0f874e)))))) (q (q (q (q (q (w 0x12bc08b85689623 0x2c4e2ff855e8ad3 0x27542af4b15866e 0x2c661518232962f) (w 0xcfa58dc26f0b3d 0x8641a04b1d854a 0x56c05880cc963f 0xa42254b2182be)) (q (w 0x179c58d85ec9647 0x12845538a869637 0x1e243c983750b26 0x100c00e88a2954f) (w 0x123c1ed81e10156 0x150c1ec87830916 0x1e5427f82470756 0x1e0420385790afa))) (q (q (w 0x1b8c2d488810b4e 0x13a43468941118a 0xdd420d8593154e 0x1d2c3c387930f12) (w 0x1e5c1f287990f36 0x228e076844683c3 0x225c22486d30511 0x228c369c0ed152a)) (q (w 0xdbc3c485a90f02 0xd7c2014b258f36 0x17ec334867f06f6 0x123c00e80490156) (w 0x78233fc8670916 0x2c96440878d164a 0x283a52dc79314b5 0x19e42014b2782f2)))) (q (q (q (w 0x2c96592879c8cf3 0x219c594c01d06f5 0x2c92595c3e507b6 0x2c963cd878f0b4a) (w 0x12400e85fb0cd1 0x219c1ed8b2b0802 0x2cb61f2848b091e 0xdd2597c0db088d)) (q (w 0x1b4a598c4d309aa 0x16a43c08b2f080e 0x259422f870d0f12 0x1b4e57587990f36) (w 0xeac2dd8a5d1655 0x114422d85450f2a 0x2cce32a867694bb 0xeac2df8b2b0666))) (q (q (w 0xb8418c87850f2a 0x11443cb8a5d0bda 0x1cb427284e70942 0x12941b086650952) (w 0x116c22b87870f22 0xf6c59483d888af 0x1e3c3698b2488b7 0xddc1fc844a89cb)) (q (w 0xeac433848b09cf 0xdbc24380e10f2a 0x16a444081e10f02 0x169434688c51282) (w 0x1e3c22683e509d2 0x7863ce879b0f2e 0x1a7c595850115bd 0x1b4e1b0865f0cca))))) (q (q (q (q (w 0x156435e894115a9 0x1e0407086d30a5a 0x15143ca83ab0b52 0xf943cd87870f22) (w 0x292a296c4370f2e 0x16a43c080e10366 0x17b42ca831d14b6 0x121c240852d150e)) (q (w 0x2bac3cc8aa706de 0x129425184a90e5a 0x1e6c3c781e10942 0x10b450141e18f3a) (w 0x784272452d9636 0x5fc19941e18f1a 0x280e2a385da89cb 0x110a3a6c74d0e19))) (q (q (w 0x219c245837707f2 0x110c05d84189497 0x5fc3a64a5d8892 0x2a9e07084488e9b) (w 0x2b5624484e303c1 0x38456a837d0891 0x259422685a90f02 0x2b7e3cd845f0e1a)) (q (w 0x2b7c53785470f29 0x29be3cb83e50f36 0x1a7a56fc0db0891 0x2ac28084030cfa) (w 0x1b8c51b848b0a7a 0x19f62ed86d7118a 0x1e541d5867f145d 0x169c3468941118a)))) (q (q (q (w 0x1d2c3c383e509d2 0x19fe5378aeb0f36 0x12400e80ab1589 0xf6c247848b0a7a) (w 0x231437183d914df 0xeac274868d1282 0x19fe33f8796958b 0x1994201835f08b5)) (q (w 0x2ac00185f50cf6 0x123c2458049003a 0x250446283d907b6 0x1e72001c4e90d1a) (w 0x19fc3cd84a708ae 0x164c203857888af 0x1e4436987949637 0x16542bd46d38f0e))) (q (q (w 0x1e52594c241164b 0xe143698b2b8756 0x122427181e10a8a 0x129c25184a515d6) (w 0x1e5c3cd85a70cfe 0x13bc4a1845a83c3 0x1e143ca874d0756 0x19942f683850632)) (q (w 0x1e1c3c8838506c2 0x2b52369c79707ca 0x169c0f086d3094e 0x1e7439684571102) (w 0x129425384a30952 0x7863cd867f0942 0xd0c189822f14b5 0x1e1437588df067e))))))) (q (q (q (q (q (q (w 0x3a22bc17902ee 0x1341d8467f8622 0x254a026c3dd07b2 0x126c58586d381de) (w 0x16943c08799081a 0x2204250879b0b52 0x14f2375c1e10f1a 0x2c1a1dec3c1077a)) (q (w 0x17f4355474d881a 0x2b561be84428d57 0x2bae2ef88a709d5 0x2c1e19988b909d5) (w 0x1e542a38a6b0ab1 0x1a4434789631202 0x1bac3cb83e509d2 0x2b8c53f4a6b8f36))) (q (q (w 0x125c1b4836f074e 0x3b42254ae3944e 0x2b8c360837d166b 0xf94274868d1282) (w 0x1034535879d0f2e 0x16a42d287810f32 0x1e6c3c987891102 0x1bac0f0878d09c6)) (q (w 0x1e640708a128dd7 0x1c342d485a50f02 0x1bac226896508be 0x7863cd81e10f1a) (w 0x7a2375c1b70511 0xb724b2c2df061a 0xb9c5934a13860a 0x2b8e13785a294d7)))) (q (q (q (w 0x93a593c3810891 0x2cde16f82dd04c2 0x2ce624e80bf082d 0x1dca59dc0bd0509) (w 0x7ec3b547738182 0x25240874b3d85b6 0x29724a4c33f021a 0x297259fc36b0726)) (q (w 0x2b3a5a0c36b06fa 0x1e6c2d4878106fa 0x2204576829108ce 0x2b520f0c1e10f1e) (w 0xedc24e479b881a 0x105c00680bf1103 0x91c1414acf944e 0x43c05780ce95db))) (q (q (w 0x17f436540af821a 0x131426083749687 0x13162c185ce8983 0x24325a2c0eb164d) (w 0x1122026c04d0cd6 0x19bc2ae437f86fe 0xa9c19e466b87b6 0x13b445385e0921b)) (q (w 0x942453c4b505de 0x2d1e144828704be 0x4c45a4c0e9036e 0x3b40b381371616) (w 0x16ac2d6878b0f02 0x11225a5c78d0f32 0x2a625a6c37d08da 0x2a660b6844900f2))))) (q (q (q (q (w 0x2d3e236846306e9 0x13a25a8c0ef164d 0xdd2227c4b1089e 0xd0a5a9c47f08ee) (w 0x10cc4e84b558572 0x10b41e4886896af 0xe9c2498afe90d3 0x2ce659c849695ff)) (q (w 0xcca5acc2b90ba9 0xba419a4b5b85d2 0x72413f81b896bb 0x9fe22485290056) (w 0x2c025afc51b0891 0x173a580c52b0b8a 0x17525b0c5990542 0x2d961be8b6384fe))) (q (q (w 0x2d9e2cc83090bd5 0xb6416e80bd049d 0xdac1ce89d096d3 0x2bde2348af696d7) (w 0x258c2ed89d50ab1 0x275634789010d22 0x17325b6c2a10ba1 0xaac52d4b6f8b2e)) (q (w 0x2dce29a8a6096e3 0x157a5bac8cb0919 0x1b8c5184ab5956a 0x156453686bd0ac6) (w 0x14ac3cb83e50a8e 0x129c3ca83ab0f32 0xf843004b779696 0x151c4ea84ec8c03)))) (q (q (q (w 0x1e140bf879707ca 0x1e0415682a70e1a 0x1e640f085ad0baa 0x2ddc5a584a70f2a) (w 0x296a5bbc78f0f3a 0x29725bcc31b063a 0x1ac2ab4b7b8b2e 0x10241b7895502ba)) (q (w 0x110c52e8b510856 0x14f42b584910222 0xddc35e88c50dc6 0x12242a28a5f0ab2) (w 0x16ac3c587950756 0xf943cc85ad0f02 0x1cb45bc85ed0f2e 0x14d429584a10952))) (q (q (w 0x25044628b2c96fb 0x156452c86bd070e 0x297e1f283ab14be 0x1a0c24583f91145) (w 0x106c52e48a38ce2 0xe1c22d866506c2 0x292c341868f09d2 0x1524451886706ee)) (q (w 0x1e5c1f28b7d14be 0x16ac2d6878b0f02 0x1d2c3c387910a56 0x1e541d587990912) (w 0x7845bb878f1696 0x106e2a985ec870f 0x2de452d8b4106ea 0x1e042cb859916e6)))))) (q (q (q (q (q (w 0x16ac2d685cd0f16 0x1e4c25084a90e5a 0x1e245a584890f32 0xe1c0f08b770f1e) (w 0x292e4628a4a94bf 0xf9427688a30d1a 0x1c343c2817f0f2e 0x1e2c3c082ad054e)) (q (w 0x1e642ea85ab0b5a 0x1e3c5a587950756 0xe1e52f838703c2 0x13da451c9f315dd) (w 0x2d044514a5f91b6 0x12243cc85ab0f16 0x2ae21c3c3871696 0xfe459a43fd87fa))) (q (q (w 0x23141ec848b06ee 0x228e274868d1282 0x1e042d5878b094e 0x2ae622687990b5a) (w 0x2ae2577c2e9141d 0x2d2c1c38a471656 0x16ac451878a9573 0x228e1f285ad0f02)) (q (w 0x12a43968b790bd5 0x1e5c4518b2d8942 0x11345a585c50a6a 0x1e643c78ab90f3a) (w 0x290a59ac38703c2 0x6cc0bf852906ee 0x2dde18c8b790f0a 0x6cc2948441050d)))) (q (q (q (w 0x17ac2a985c914b6 0x12a43968b770bda 0x1e4c5a7844d0942 0x2d84238870d0f12) (w 0x2ddc451879696ef 0x1e2c2d68781089a 0x2cd42818a470b56 0x1e3c55c879d1696)) (q (w 0x1e240f083870f32 0x2832451cb4b1656 0x4440b34ab9805a 0xe1c57b88a29657) (w 0x110a1c3c1e10f32 0x16445b648a3872e 0x25de4bb85de95ef 0xa59ac5330b99))) (q (q (w 0xe3a58787148e 0x2d2e1f2854714b1 0xa5b6c52b0f2e 0x2b125bbc3870ac2) (w 0x1e5c25383e50a8e 0x1d2c2b08795089a 0x1e3c3ce83870f0e 0xc29a8b2c958b)) (q (w 0xccc45c84ee8007 0xf943c2817f16fb 0x1cb43cb82e10632 0xa2c25084a90bd6) (w 0x1c3400185cf16ee 0xeac2b0843708e2 0x7842c6844d0f2a 0x10ec2454003870e))))) (q (q (q (q (w 0x1a344a088c510ce 0x2cb421dc3e509d2 0x1e5a5bbc5350f2e 0x1e541d5844d0876) (w 0x1e3c56280030f16 0x2e0610485ea96ff 0x296c5bf84a1150e 0x2ddc2e78b610556)) (q (w 0xc3c585af0f02 0xe1c2268ac50b1a 0x1e541d5878f03c2 0x292e4a08a4a8007) (w 0xf942a385590d7a 0x1e543cb84a70756 0x1a4c2764a878a56 0x231420e848a958b))) (q (q (w 0x176c27486d70cfa 0xeac1f2854713aa 0x160c3cb8437094e 0x1e543ce8a870b9a) (w 0x19f60f083870ac2 0x2bea4eaca4b0d19 0xf942a3843b0872 0x129c1d5852b0f2e)) (q (w 0x123c123886c8877 0xb8417488c50f06 0x5fc27589770d1a 0xa9c386878508a6) (w 0x17542c1828b055a 0x129c0f083870b9a 0x1e2c2d787810876 0x1e541d5879d0cfa)))) (q (q (q (w 0xc5c0bc87848877 0x99c5bc8a5b0e5a 0x1af446c8a168cfb 0x15141e7855906ea) (w 0x13b433e85eb0bd2 0x1e241f2853313aa 0x286c2e883ab0f26 0xe1c2c685cd0a56)) (q (w 0x10ec3ca879703c2 0x16bc5328b768cfb 0x286c596867d0f16 0x10ec2c685cd0ba2) (w 0x7841c383ab0006 0x14c2001c7950f1e 0x1b24352858b06be 0x9740f986170c2a))) (q (q (w 0x15742ed85e10386 0x1a4434789631202 0xf942a38b4b09d2 0xf1c24b41f38ac2) (w 0x7cc3cb425d879e 0x1e542d9874b0f22 0xd7e1c381e1089a 0x1e7421dc4c314f1)) (q (w 0x10345a7825d06be 0xe1c0f087930f12 0x11342d981f286bf 0xe1c3a587910f2e) (w 0x7843c787950f3a 0xf942a28a5883e7 0xe84360879714f2 0x11343c987890a56))))))))) (q (q (q (q (q (q (q (q (w 0xe8c05389ac8cfb 0x17a436088690416 0xccc10c82e10bd6 0x13ac34b8655066e) (w 0x1c343c28a5b02fe 0xa2c15682a70556 0x163433e8b610b9e 0x1e2c2d7878103e6)) (q (w 0x7843c9878906be 0xe1c001878d0f1e 0x48c24d41f3889a 0xe9c24b435f881a) (w 0x17142bc84ff1462 0xde432c85008cfb 0xde62a38afb1462 0x19664aa80dd1585))) (q (q (w 0xde41d3849d0256 0x19f421284130906 0xe842ac86bd0dc6 0x1e1c3c8852b0b96) (w 0x1e0425984b10ac2 0x1cb41af878b0b5e 0x1e340f984a1096a 0xf940f083870006)) (q (w 0x19f63ca85470f1e 0x1e0c0bf82e916f9 0xa9c123870d0f0a 0x173c2be828b055a) (w 0x120a364c1e1070e 0xda409581270cb2 0x163c3c48a270936 0x1e0422686c90b92)))) (q (q (q (w 0x1cb41af878b0b5e 0x1e340f984a1096a 0xf940f083870006 0x78a093c67d0f1e) (w 0x28c429f82e9075e 0x140432a86e30666 0x18ac34f86970d1a 0x7b4330865f09de)) (q (w 0x1e1452d838502fe 0xa9c155870d0906 0x1e4414582a1055a 0x12c422685610f0e) (w 0x1e2c2d787810966 0x128425a872d06be 0xe1c001878d03e6 0x151c3c783e503c2))) (q (q (w 0x3340ab43af8f2a 0x12741d9837508fe 0x296c4aa812b00d6 0x15d414181b3036e) (w 0x104c1d785cf0b22 0x1e4c3c48127084a 0xd7c3c585af0f02 0x7cc25084b50e5a)) (q (w 0x7841c380030f1a 0x1aca093c67d0f1e 0x5fc277435f916e 0x11fe101815e875f) (w 0x49e3ce81270f2d 0x976206825d169d 0x1b1422b88b709dd 0x2de41f28b010e5a))))) (q (q (q (q (w 0x11342e585350f2e 0x2d845b885ce88af 0x1e2c2d7878108ae 0x29e42f5820904ba) (w 0x7cc25081270b1a 0x1e3c0f087930f12 0x49e1c380030f1a 0x1e5c2bc85471621)) (q (w 0x1e542958a470a2e 0x7ce22184a10f3a 0x250457f8b0b136d 0x17342c185db0dae) (w 0x103452a874d0942 0x1e5c3ce854707ca 0x1e543a6840d03e6 0x1c3415685d083e7))) (q (q (w 0x2db453684530b06 0x1e5c2a383e50a56 0xe9c250849688af 0x1e4422b84b306f2) (w 0x1b8c1c385610f0e 0x1b1445b844f0d7a 0xf9429585470ab2 0xeba1bcc1e10f2e)) (q (w 0xa9c386878508a6 0x4ac56e43af855a 0x15d42ee82e102b6 0x1cb403985d10b06) (w 0x115c52d84a1096a 0x1afc480853515ee 0x14cc20583750826 0x22dc1d787890f26)))) (q (q (q (w 0x14ac2a385590d8a 0x7841bc879707ca 0x91c16d4379870e 0xb841748783089f) (w 0x5fc32a833315ca 0xebc38687850d2e 0x78414582ad054e 0xde41f285d5070e)) (q (w 0x7cc3c585af0f02 0x1e543ce81e1070e 0x228c36041f38f2e 0x1e4c3c4874d081a) (w 0x1b045c08a7886f3 0x1e0457b853314b6 0x286c1bc878b0b5e 0x49c0f9858d0b9a))) (q (q (w 0x1e4c3c480030f1a 0xe3c781e1070e 0x15f2093c3e51619 0x10ea0f9c5910486) (w 0x15ea12ecb4f04ba 0xa421bcc579157e 0x7841c380030a66 0x10ee180833c875f)) (q (w 0x29ba22bc67707b9 0x1b5c4a088c50dc6 0x151c1d588b30bb6 0x15843a587870f2a) (w 0xebc2e685830f3a 0xc1c3829108f2 0x13ea315c78d03c2 0xa9c432865987e2)))))) (q (q (q (q (q (w 0x1e6c3c585af0f02 0x176c36e89630aba 0x160c3ce87950a8e 0x11e41d785d50b9a) (w 0x18ac0f083870522 0xf8427d43af8006 0xc1488479075e 0xebe3cb81e1070e)) (q (w 0x11e41d784a109ed 0x78400183870522 0xebc2c68b34875f 0xe1c001829108f2) (w 0xbbc2b4400383c2 0xe1e2cd85d083c3 0x174a1d7caf506e9 0x1a4c2ae45698516))) (q (q (w 0x18ae1b584d88b37 0x156a129c253030d 0x173c19e852b0432 0x19f6153833e8cc3) (w 0x241a34fc3c51381 0xc1419f8341045a 0x1cb65a1858a8d93 0x1d2e20880e7088d)) (q (w 0x9323a6c411088d 0x1a4c277478384c2 0x114427747898ab2 0x1e4604b80428f1f) (w 0x6e23c9c4250831 0xaac2e74795838e 0xdbc2ab47978a6a 0x1e76349855e8f37)))) (q (q (q (w 0x2b7a436c3ed09ba 0x38c0b348a390de 0x232e46582cc9167 0xdd246cc2390505) (w 0x11e446d49078866 0x291e27d84f912ab 0x1aca52cc5950bd5 0xadc2ea4a5b8cea)) (q (w 0x29b610285e894cb 0x173c537c42f0b41 0xfb42cd84dc950f 0x12d40bb8aea89bb) (w 0x1e763ce84ee8b37 0x157a55fc0d902d5 0x2b764b18ac387ca 0x5ac0e780971611))) (q (q (w 0x45c2464adf821a 0x2bd645b8a3e95cb 0x2bee01580bb0315 0x2bba57fc0eb02d9) (w 0x108c12c4aef894e 0x5040e081f5077e 0x47447a41438286 0xf7421c84ee83eb)) (q (w 0x294a12cc6770d2e 0x12d450743bf896a 0xa643db442385ee 0x25164a284e894a7) (w 0xf72580c0db0e1d 0x2d72585c64d1282 0x2c0245dc4a71176 0x138c3db88ff08be))))) (q (q (q (q (w 0x2c0617b87b891ff 0x1ec2586c3ab091d 0x47c0fa4b118756 0x2cb62ff89b883eb) (w 0xbc4199825b0bbd 0xba444e8b5c84b7 0x133c26583749687 0x2db62548a6a9697)) (q (w 0x23d25b8c137093d 0x2dde3d78013001e 0x133c2668b010e5d 0x1e5601387949603) (w 0x15e25bbc00916ed 0x10525bcc42f084a 0x10b44dd4b7d884a 0x2dfe09081689377))) (q (q (w 0x150a55dc4251575 0x231c2454b818756 0x23d25c2c4eb1707 0xf6a5c3c133025e) (w 0x2e2e2758b899286 0xd0a5bbc7af16ed 0xabc19f4b8d856a 0x2ace1168ab2971f)) (q (w 0xcfa5c8c24b05b5 0xc445bb4b938622 0x2c40af4b95862a 0x8142f64b9782b6) (w 0x12d43974b998402 0x90c2c8857a9737 0x17062e085da973b 0x2e7e18082ff16ed)))) (q (q (q (w 0x2e8616e80bd05b1 0x55c0ac820700e9 0x2e9611282129747 0x2dda5d3c11712d1) (w 0x26c25d4c2af056a 0x191e17789690c8e 0x8525d5c6c10935 0x24e44d84bad8356)) (q (w 0x2d5c2e6493987da 0x110c57d844896af 0x2e4012818e975f 0x26e40ef89a09763) (w 0xdd4216849a9343 0x2ed644e83349767 0x11225dbc2610651 0x3ac3b34bb98f26))) (q (q (w 0x2ef605c818e9777 0x16042bc82650499 0x24fe072893e977f 0x16025e0c40d0b01) (w 0x2f0e206857904ca 0x10345e1824d0b01 0x2ece50e8bb2978b 0x2cb61158b2d16b9)) (q (w 0xcd25e3c17f0e35 0x263a5e4c2e702ea 0xbfc127498f826a 0xb225e5c2dd05be) (w 0x3940b34bcd8c82 0x1c64072870a979f 0x2f4e263815a97a3 0x13c25eac37d06e9))))))) (q (q (q (q (q (q (w 0x1362278c9b90d26 0x2f5e2f585e9079e 0x191a5ecc57b05a6 0x8943774bdb896a) (w 0x160c505855a97bb 0x282e2ea85d10a56 0x2a6a5efc9611089 0x18b41084be18446)) (q (w 0x2f8e17787428c5b 0x112c223837d1765 0x131c24e4be59262 0x38c4584be78246) (w 0x259416d4be981d2 0x105c213849c92cb 0x3407846958d2a 0x2fa40b64beb800a))) (q (q (w 0xb240d588d897db 0x236631a86030422 0xa1c14180e91779 0xdd42058baa97df) (w 0x2fc60d582108817 0x8ee11d82eb0591 0x5025f9c0b102cd 0x28420a0c1130186)) (q (w 0xfa42af4bf58b1a 0x1e261f2878897ef 0x13ba5fcc3e90df5 0x1cf25c4c3e51712) (w 0x4840b34bfb85ee 0x2ffe25a84ea97fb 0x30063d485af1019 0x18a2601c3e507b5)))) (q (q (q (w 0x1a2a0f1c1e30bf2 0x18a6421800f0012 0x1f1c00780090ea5 0x301e09b82de980b) (w 0xf6a604c1310c39 0x301236ac48f0daa 0x4cc16e4c058026 0x1062606c1e71817)) (q (w 0xf6a24ac495084e 0x19be1d589b90cde 0x2400780130ead 0x295c4484c0f8fba) (w 0x4bc0b64c118af6 0x4cc3ab4c1381a6 0xeac4be4c15825e 0x99c16c497d87ce))) (q (q (w 0x30661868b68982f 0xeda60dc4270829 0x167a1dbc49f143a 0x2f414449a39346) (w 0x307e250849c983b 0x167260bc25f182d 0x12a43a4459d9346 0x4bc3b349a3894e)) (q (w 0x157a610c7c50266 0x103409e4ac5958a 0x30961f284ee9847 0x309e414845f0e35) (w 0x1402614c94107b5 0xf62615c5fd0d42 0xeac1ed4c2d8756 0x30c608e8bce985f))))) (q (q (q (q (w 0x133c27c83cd02bd 0x2f3e0978bce9867 0x122c1bb8af90d09 0x30d6076892c95f3) (w 0x30de15882b70011 0x24b261cc3c71389 0x30ee0768083010a 0x24b40148bb90da5)) (q (w 0xb7261ec133026e 0x12d44154c3f826e 0x21324d1c9a30e76 0x15416e4c418b0a) (w 0x137a621c13302d2 0xb5a622c4f713e6 0x2ec416d4c4784be 0x16342f44bb182d2))) (q (q (w 0x2ec66218bb09893 0x1bb2625c057136d 0x261c0834c4d80fa 0x261e06b8039021a) (w 0x155a627c2ff067d 0x73c0834c51879e 0x5641e8807498a7 0x160c5344c5582aa)) (q (w 0x3443c83b694d3 0xda41b584de90f3 0x259e4d1896698af 0xd0a62ccc5713fd) (w 0x31442f54c5b856e 0x5f426e4c518bd2 0xfc41ba44dd88be 0xda41fb4c5d87de)))) (q (q (q (w 0xf408443f587ea 0x317e182833c87ef 0x17a25bac11716e9 0x173a630c5990612) (w 0xc6c2f54c63856e 0x319e1d0853698cb 0x8f20eac5cb03aa 0x188c31c81af0326)) (q (w 0xb3400d80a90bf2 0x18fc10882130592 0x77c198864d10e2 0x84c02482cc8327) (w 0x64c32688710c7e 0x14fa0c9c1df0662 0x12842f645cb83be 0x188e29983748bf3))) (q (q (w 0xc8e19181a30649 0x14da192c2a70505 0xa9c2ea4639873a 0x114422a871c98d3) (w 0x1c9c229883488ab 0x117c38c445588aa 0xa8c1a1445f901e 0x307660e88b298d7)) (q (w 0xe744834c6d81c6 0x241e27d89f309ee 0x31be1b5836f07e5 0x13d65ab89d109ea) (w 0x117e22a845f1035 0x22c24e8c3ab10a1 0xecc24c4c71925a 0x114c3904c738972)))))) (q (q (q (q (q (w 0x114c4194c75905e 0x2e41284c778e4a 0x17c263cc2870506 0x31ee1b784c90aae) (w 0x2234099812f18e1 0xae419f4c7d81da 0xd8400081ae98ff 0x14c435186a50c3e)) (q (w 0x1eca000c507037e 0x8bc5bb4c8187ca 0x12f443b4c83845a 0x321e4e284fa990b) (w 0x2f4a644cc5d0465 0x5e445e4bd38246 0x119c4dd48bd85ce 0x34c06b88f49377))) (q (q (w 0xda41b784829917 0x140e1aa8502991b 0x2aea57dc35315f5 0x2fc24a4abb887e) (w 0x2fa60768be8892b 0x1a7a5d4c2a51751 0x364645469f86a2 0x21ae2c9886a9917)) (q (w 0x2c12395c0130e55 0xe6c59f4c8f81ae 0x2fb64468bec967f 0x289a43fc00b10fd) (w 0x256c5404a2791d6 0x19e61a586789503 0x78a5a4c0071691 0x143c48341e3830a)))) (q (q (q (w 0x108e0bc8422920f 0x21e24c3c19f130d 0x144ef48798262 0x2b3e4758ace93bf) (w 0x1caa5d9c9a51765 0x1c4c3472b8352 0x15961778564930f 0x3012648c96b0875)) (q (w 0x168c2bd4c058f8e 0x945914c9394ae 0x32408e8c549647 0x13aa064c00d0622) (w 0xc4c19e4c55916e 0xf9c3834c95853a 0x32664e48a9c992f 0xa1a64dc2610509))) (q (q (w 0x24044d84c9d804a 0x4744594c9f8d1e 0x328e2a3853e9943 0x329600781a90315) (w 0x22ca653c1730e65 0x5a2654c0e31676 0x1b045154cab823e 0x2c0a205c0110816)) (q (w 0x2c0e1b5836f084e 0x23a656c0d902cd 0x14c2019c03300f6 0x148c2bd407b8d56) (w 0x27b4028809e8d57 0x71c63c4caf8106 0x32ce02889de9963 0xa1265ac26f0b9d))))) (q (q (q (q (w 0x1a9a65bc5cf04ca 0x2114004800f0026 0x2cee0718b3a9973 0x2c4588be91261) (w 0x20cc2d5880e9977 0xe961d28044997b 0xb6a65fc0b705b5 0x68c4af876b8ed6)) (q (w 0x384142495f85fe 0x330e1238c109983 0x2712662c3ab1851 0xfa44dc4cc7899e) (w 0x332e29585289993 0x2400780130321 0x8fc3954ccd8a1a 0x3346009818a999f))) (q (q (w 0x1682669c1a9001e 0xfa43814cd58852 0x1d1c257882899af 0x185e30b864899b3) (w 0x28fa324c40d0af1 0x4b424e4cdb993e 0x26c44c689b899bb 0xc1c11f82d6931b)) (q (w 0x337e12382d885af 0x91c576802b0509 0x6c4667828499c3 0x1a4c4dc4ce38056) (w 0x16742f44ce589da 0x24c41ca89c08b3b 0x33224e0c4470896 0x167a673c6dd12c6)))) (q (q (q (w 0x1e6e628859d0f36 0x3272674c8b71849 0xe6c2ea4c9d804e 0x8fc2d04ceb873a) (w 0x8142ce45a1848e 0x29a42ef4ced8f36 0x2a1c6344a69891a 0x33be0778286950f)) (q (w 0x33c62e78a6f0ba9 0x2522679c2b70a6a 0x33d61a184f7039e 0x173c63182b11999) (w 0xa841558ccc98c7 0x33e618482da99ef 0x26da53aca751421 0x174267dc05900ba))) (q (q (w 0x3ac5e84cfd857a 0x23941984cff886e 0x3c009870a9a03 0x340e38f80090e3e) (w 0x17aa682c7730af9 0x2435d4a25944a 0x341e41d8013001e 0x342600980090319)) (q (w 0xa9c1518ccd1925 0x1f41d58b8a9a17 0x343603e86ee9717 0x1312687c07d1111) (w 0x16342e744c58a56 0x266e0ef899a9a23 0x1f0c37784a91715 0x2e2e3e487310f8a)))))))) (q (q (q (q (q (q (q (w 0x23d2689c3ab103d 0xc1416c4d158b5a 0x1e7c0ef87b09a2f 0x346e2d286a69a33) (w 0x12a43b14d1d8d16 0x1d9a68fc69d0ece 0x348600780130012 0x348e0bb81730dc9)) (q (w 0x57c0ac805100e9 0x21642d687b680eb 0x16942d487b49a4b 0x169441a4d259a4a) (w 0x34a661787b09a4f 0x3482695c00f002d 0x249c1094d21905a 0x34be189833e9a5b))) (q (q (w 0xf6a314c0130c51 0x150245fc213117e 0xf9c5c54d31874e 0x1cc4377817709c6) (w 0x34ce2068be49717 0xe5e1cb83a110bd 0x34d61c9839b10bd 0x1a7c50b851710bd)) (q (w 0x26944db839706ea 0xe5e206849b143a 0x224269bc1cd1a41 0x940b34891885e) (w 0x34ee11183349a73 0x299269ec1bf0a61 0x18ec3654a658a6a 0x8f612a823d0b16)))) (q (q (q (w 0x162e2d685af1031 0x18ee2e889070ba9 0x26402146cb88fa 0x143c2e64099873e) (w 0x21943f04d3f8a26 0x223c3ef4d41935e 0x29444474d4390a2 0x8c60e6823094a3)) (q (w 0x1ce426787eb1465 0x2a026a2c46b1026 0x351e1aa835306ce 0x352618081e719bd) (w 0xd026a5c2470af9 0x68c4e64d4d845a 0x232e465848e939b 0x186c35e85010d59))) (q (q (w 0xa5c2de85f70ab6 0x28c37b46ad8b4a 0x56a045c3e10116 0x19542724d4f8942) (w 0xbc61788aa889cb 0x2aa60b4811f1161 0x4845d8cbb102cd 0x12e02581e49aa3)) (q (w 0x8520f2c3e51371 0x842025c2110096 0x16246154bcd979a 0x71403d45858b0a) (w 0x84c00d81ae8b13 0xe44277401b8422 0x7921f5c3eb0ab2 0x13a20f2c65112c6))))) (q (q (q (q (w 0x79419a45c18b82 0x76c2c3852e83cb 0xef42ee88930ab6 0x1b8c48089630a7e) (w 0x2944326864f0ca2 0x76e2a382e9111e 0x22a1dec1251161 0x47430e408b80f2)) (q (w 0x17dc30f801a8a5f 0x15461e085508a7f 0xdea2c3c4a709d9 0x22c22fdc5fb0cd2) (w 0x47c4f6461f991e 0x1b7c2df8c548cd3 0x2c1a449c5df12ee 0x16de44985b90b6e))) (q (q (w 0x1b8c1668b0f0a85 0xc0c6a848938c7e 0x2c1e23e85d092ef 0x2c3e27b84cb18b9) (w 0x4440b44d5389f6 0x355e1158bf69aab 0x3566069811d02c5 0x295e2c08a570829)) (q (w 0x29a6480868314d1 0x2e3a6adc3151215 0x316c6ad4d5d8622 0x22126afc34113b6) (w 0xc446ad4d618562 0x358e15885d09ab7 0xfb42c34d658b22 0x359e1588b928b0f)))) (q (q (q (w 0x242a6b4cc5d09f5 0x17e26b5c31b063a 0x22dc2ae84ed0a8a 0x17e6328865312c6) (w 0x194a6b6cc491109 0x1841064af595ea 0x83629a8d1080c3 0x23e6145891b11f1)) (q (w 0x317248dc43102bd 0x11d627b84f908ea 0x4f26b7c58d0bd5 0xc5c4854d7197d6) (w 0x358e2cc8d629ae7 0x8446bac2790591 0x2f326bbc8710c7e 0x1934447827504ee))) (q (q (w 0x205a447c2e91aee 0x77c4478bcd8446 0x1e2c3d387c1102a 0x20526bcc7d7103a) (w 0x12e44e44d7b83be 0x35fe158833e9afb 0x129c6c0c9b1102d 0x8646bb4d83901a)) (q (w 0x28246c18d5f0dae 0x3c410c8b549b07 0x9443c83e51342 0x5a40b38079102e) (w 0x1e9c08888151b06 0x12840be8ce49b07 0x205c0ad86f707da 0x1c644858203045a)))))) (q (q (q (q (q (w 0x86415882b9056e 0xbbc1a0833f0e72 0x20540ef8d8305c2 0x35e43c587c10222) (w 0x3396442881d101e 0x84a6c1c4a70bbd 0x28f46af80790432 0x129c25a880d0e72)) (q (w 0x18c436b88151b02 0x1e2c16686430c7e 0x20326c2c78b1af6 0x1e445b8a3d0b0e) (w 0x5f44dc89a10d8a 0x205c37b83ed102a 0xadc38c890b045a 0x1ce410c82b10572))) (q (q (w 0xb841778341067e 0x1e2c3e08ce51b0a 0x22144078d79103a 0x36164e484fa99cb) (w 0x81c37b80210139 0x27dc4bd822501e2 0x2d541a1881702d6 0x86403c8d5f0682)) (q (w 0x20540ef8211042e 0x1e2c3e08d79110a 0x25ee11289b88043 0xf841f788170dee) (w 0x128427b84f91392 0x18fc4b186d71b02 0x1e2c3f588130c86 0x2fac1f780869abf)))) (q (q (q (w 0x13dc27c89151392 0x18bc4808d810942 0x5a40b38021004a 0xb34164811104f2) (w 0x20743f588131abe 0x1e9c442881503be 0x357e3c587c119ca 0x13e427d84cf1391)) (q (w 0x9e613c82ce9b03 0x180c0b480210222 0x268436380790c6a 0x205c6c083e11372) (w 0xbbc1a087390432 0x20540ef8d5f05c2 0x1e9c3f58813110a 0x35e43e0881d0f16))) (q (q (w 0x2f34108402199ca 0x35dc326833099cb 0x357e40a81df179a 0x18c46724d7984ea) (w 0x20540ef82c90c86 0x357a672c7a71af2 0x1e9c3e08ce504ee 0x1aca672c7d70f16)) (q (w 0x1c642e5817f18aa 0x13fc2268b53102a 0x131c29983790b9a 0x12842698b3109aa) (w 0x16346248d6f0a8a 0x162c40787eb1026 0x2214173873905c2 0x1e9c3e087d719ca))))) (q (q (q (q (w 0x35ca62ac0210f16 0x14d46314ce58626 0x13a26afc31719ca 0x113410b84eb0116) (w 0x1acc2e68635116e 0x81410585330d6a 0x15142ab83750b96 0x312425083cf084e)) (q (w 0x15f427f8d5f0bd6 0x16343f588131276 0x3122045c81503be 0x13fc6af85cb0a8a) (w 0x285c1d74d5f8b1a 0x17aa6b9c36b06de 0x344418985330d82 0x3041bc8899049a))) (q (q (w 0x26646af85791ae6 0x204c11c82c90c86 0x20540ef858d0fd6 0x35ce3c587c10042) (w 0x357c35a86031ae9 0x77c6b9893b0116 0x203c62a87a7102a 0x22143e0878b0042)) (q (w 0x932045c7a70b16 0x23742ab4d5f8182 0x162c6248d6f079e 0x315401087a7110a) (w 0x1ce2045c08b05c2 0xb841738d6f09a2 0xa3447c87188aaf 0x35da46ec7d70f4e)))) (q (q (q (w 0x1e9c198864d1af6 0x843e0855711ba 0x1f5c442808b179a 0x166406648dd8f16) (w 0xf341e58b970be2 0x272423e84731866 0x1ce42688d8109ee 0x1fac40982e105ce)) (q (w 0x1e9c46e858a91f3 0x2e5e15c8b0691bb 0x154c46d89c91669 0x33944858c491ade) (w 0x1fac40982b1056e 0x14d46724c558b1a 0x34444e484cd1ade 0x1fac4098c551232))) (q (q (w 0x2374442808b0042 0x22e28185288043 0x863d380210b15 0x64a46ec3ab1195) (w 0x1d7c3f48815179a 0x15843e082e904e6 0x315640e878b0042 0x31546b9c5a51031)) (q (w 0x48c4574c559036 0x129c25a880d0e72 0x2140298c709aeb 0x604457816b0dee) (w 0x203c1398d750b6e 0x8406c87c105d2 0xa2c40e8021157a 0x206c62a82990e32))))))) (q (q (q (q (q (q (w 0x20642d2881a8b6f 0x206c2db8d7298ab 0xba411181e48b6f 0x2b6056823c83cb) (w 0x94a11ec1df0591 0x94e16682c90152 0x203c3c581e51029 0x35ce40b87c1103a)) (q (w 0x1f5a6bac4a7147d 0x32a430f4d739ae6 0x1bdc15680d9152a 0x35cc0bf81810e32) (w 0x203c3eb80210b6e 0x35bc1d08b308b6f 0x94a30fc9191a22 0x64c32682970c7e))) (q (q (w 0x156a6b9c1df066a 0x64c2a58d778b7a 0x19442d289631ae6 0x28fa2a5c223066a) (w 0x11346124d738942 0x156c1f585889af3 0x22dc32686bd066e 0xb3a1f5c63310e2)) (q (w 0x58c2c4c1111396 0x222410880790356 0x14c4584d8783be 0x3284457816b191e) (w 0x361a6c4c0d904e6 0x205a6c3c6350c06 0x20443f4878b0a96 0x8413987c10ebe)))) (q (q (q (w 0x362437b4d8b9036 0xa6403e8d898e32 0x843e083371112 0x170c2fc88711b1b) (w 0x1e2c40b822307ca 0x362c17082e70e72 0x203c40a87c11036 0x152421085f28b87)) (q (w 0x28fc27780a90722 0xb24166855f0aba 0x20431f8963116e 0x1934328865300fe) (w 0x88c1f283351316 0x20443f482e1102e 0x1f043c581df0ebe 0x1fe3eb880f102a))) (q (q (w 0xfac2f9cbf118f1 0x17b42f585450b32 0x17ca1f5c2230b66 0x14cc34b8b610c6a) (w 0xfac2508b31147e 0xb8c14587390c3e 0xcd435b82e505ce 0x205c11183e50bf2)) (q (w 0x170c3c581df00fe 0x1d7c4098811102a 0x203c01087c10fd6 0x1ce203fc5b70fae) (w 0x5e40bf81811b12 0x1f5c010880f00fe 0x984133828280ff 0x15146988b3887d7))))) (q (q (q (q (w 0x12ec50c85ed0b2e 0x170e1d5899c8b6f 0x4442f9c07902d1 0xba45a1898b0bf3) (w 0x28664e484f6933b 0x35ec4ce4b3987de 0x207440b878b0446 0x13ea4cec7d70f82)) (q (w 0x13da5a1c4f91afa 0xfbc62e89c9096e 0x13e25a1c6f71686 0x18d46c64b399672) (w 0x15142e186b50caa 0xb9c39c84d10bda 0x1e2c40a854b05c2 0x20443f4881b102e))) (q (q (w 0x1f5c01082730ebe 0x1f04406899d00fe 0x34c66aa82cc97e3 0x34c26bdc3f111b5) (w 0x262c32680790c7e 0x20540ef88f9066a 0x1f5c3e08bf10f16 0x1e2a47cc99d00fe)) (q (w 0x23e43eb8bcd979a 0x15041eb855c91f3 0x21c437189631112 0x1ab419b864d0ca2) (w 0xb9417185ed0a8a 0x20540ef854b05c2 0x20443f4878b102e 0x8413987c10ebe)))) (q (q (q (w 0x267403f88f90976 0x1f5c5e687d71036 0x204c03e8b4285c7 0x1abc2db454b8fd6) (w 0x262c31782e10aae 0x20540ef854b1112 0x1fc3eb87c10f16 0x2f3417188f9133a)) (q (w 0x5ec38c42e38fae 0x222432082cc8a97 0x268440a455783be 0xf8440e87c100fa) (w 0x16de03f878b09f2 0x2ce423e854b0ded 0x152e27b87eb1026 0x1c6437b8c5d1149))) (q (q (w 0x1ce41ba817102ea 0x204c25e84b70972 0xfc445246ad8fd6 0x26760ba873891f3) (w 0x40c6198d6b0b6d 0x21c39c8c9d149a 0x1bdc54a816b02ea 0x204c23a80d91466)) (q (w 0x205c11184f70fd6 0x1f5c03f82e30f16 0x2c1445845b78042 0x1ce45578ca117d2) (w 0x5ec0b884310dee 0x152c2db8719090a 0x1fc01089ff09ee 0x4222a5c2e30fae)))))) (q (q (q (q (q (w 0x52427d8375073e 0x1ce46a284cb099e 0x34022dbc7eb1026 0xa2c0d588170446) (w 0xb9c09e8b3b18da 0x1e43c585b7027e 0x3644578a9502d6 0x1ab401082730f82)) (q (w 0x16de3eb807f05c6 0x205c11181db1029 0x206454084ff0f16 0x360440d82990b4a) (w 0x132c40e841518ba 0x1bdc39c84d11942 0x16dc38c817b02e2 0x20443f4854b0d5a))) (q (q (w 0x1f043f5875f1026 0xb8c3eb807f0042 0x356c6a6890a80ff 0x8403f829d0546) (w 0xd0c1178d5a83b7 0x76e03f81db067e 0xa8c4858ce51a99 0xb8e010807f053a)) (q (w 0xcfc1a1822f19c9 0x84a171c07f05c6 0x21622a5c22100fa 0x20a22dbc5a70b56) (w 0x169c3f246ad8b4e 0xb7c0fe83288f83 0x185c17e481185b6 0xf9c1f2870085fb)))) (q (q (q (w 0x10ec0fd89fa8c2f 0x206e2d786ec8877 0x173a2d0c4330b41 0x16bc3d94b438a6a) (w 0x2fc62d7870e979b 0x173c21683a10905 0x294c3874d318ba2 0x26d43894a539322)) (q (w 0x3c68449919322 0x16341bc49b58352 0x35ae2ff855a9a13 0xa5c14982f30329) (w 0xa4e11186b7066a 0xb6214bc95b1085 0x210c31442f38ed6 0x1dae03e87028c53))) (q (q (w 0x258c19a855d0fc1 0x13bc34b86910caa 0x88403e898a9afb 0x1c1414786ec9b13) (w 0xa3e19a83330442 0xa0a51dc2231475 0x240078d8b8316 0x363e1f287e09b1b)) (q (w 0x28fa6c8c07d0de1 0x29126c9ca3b0d26 0x2b126caca3f0d26 0x129c37c4ac587ca) (w 0xbdc42b4d978e0e 0x22e435b4d998e86 0x16a43d44d9b947e 0x16a43dc4d9d9052))))) (q (q (q (q (w 0x16a43a34d9f90ba 0x368e2d2885a9b43 0x213a6d2c1b318f1 0xa2c1434da78b4e) (w 0x36a610a83370356 0xef26d0cda10e5d 0x1bc0ad43bd8252 0xccc35b8d989b57)) (q (w 0x3c6678cf89b5b 0x36be2d2870499f3 0x34ae00480131a55 0x21726d8c4b50e89) (w 0x36aa6d9c74705ee 0x32c0834dab863a 0x36363958d8c9b6b 0x36de065831b02b1))) (q (q (w 0xa1a6c5c18f1b15 0x264c42741cb8396 0x36ee2d4879e9b73 0x122a6dec5331661) (w 0x23ec40e46818d02 0x5e40c086e691f7 0x31562db8c549b7f 0x12326e0c1b70321)) (q (w 0x205a1fec48f07fa 0x37163d98dc38b5e 0x371e21684350211 0x58a6e4c24305b5) (w 0x373606b8dcb810a 0x1a726e7c86902ad 0x374600780090026 0x29026e9c2bb1685)))) (q (q (q (w 0x4c34d4dd5823e 0x208a6ebc00f0012 0x55a6ecc851094e 0x364a6edc321040e) (w 0x4326eec4a10a8a 0x16442e741cb8396 0x37862b985ce9bbf 0x1f5a6f1c4a90e65)) (q (w 0x296c5184de58b4e 0x37a646785da9bcf 0x1a2a6f5c1fb1369 0x2400780130b5a) (w 0xc143cd4ded96ee 0x37be1178c048f37 0x37c618b83131999 0x37ce3e781df109d))) (q (q (w 0xad45d485a91971 0xc4c6284df5855e 0x1cac1794df78346 0x37ee3958a569bf3) (w 0x21743a38ba71051 0x212a6fec7cf109e 0x1c026ffc7cb03be 0x1bbc37f87071342)) (q (w 0x380e1898b8e9c03 0x1bec5fc807d1341 0x71c06c82869c0b 0x6a40098d8c9c0f) (w 0x67c0d182329c13 0x2f765ee87ca9c17 0x1f3a6fac2b91be9 0x383e3cf8e0d8b52)))))))))) (q (q (q (q (w 0xf6a708c5af1215 0x6cc1414e138cee 0x385e36b89b09c2b 0x1f8270cc3011a99) (w 0x215270dc72302fe 0x37ea70ec7b30b52 0x1d8a6fdc013199a 0x387e009800f0012)) (q (w 0x21526ebc83f1bad 0x169c4854e218b4e 0x208470f4e239972 0x1c142d386f69c3f) (w 0x1ab6356880c9c4b 0x333c713c9b51a2d 0x1f47124ccf9222 0x1c640be86f69c53))) (q (q (w 0x1bf637e8d2a9c57 0x348c384817d0dcd 0x340c0b98dd09a57 0x38be18b8d4c9c5b) (w 0x2072718c4b50e8d 0x375a719c72908a6 0x38c442e4e35845a 0x38de2d286289c63)) (q (w 0x2a1a71cc22f18b5 0x67c0e381d115da 0x24e44274e3b8546 0x1ce249cc70510aa) (w 0x205271ec7470b4e 0x23c43568739174e 0x2e9e6fe85a71226 0x1ca26fec07d0df1)))) (q (w 0x365c0be871b094e 0x1c9c0be87049c7f 0x205a720ce2b0b4e 0x13a41f28e219c42) (w 0x259c5d38645116e 0x5cc3a14ba789c6 0xe438e46 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,91284746309640615218200616),(16,117660227911766),(17,109962371203209),(25,82209907429036953385967623),(31,7822338328240803946633),(37,747805852612901954708832616486),(38,55497419007053436558229601451265015874),(48,8707709976289488486413),(58,66498447197157976588845200),(61,297137347420929252496962289698),(63,117660630597718),(69,133056477839526),(76,941344690694856838),(86,36272091640008665855344691),(87,65289816507438526236926088),(100,7121258458552978268304),(147,13577366650333239771233),(160,703177750965524787600633831443),(161,212523165492200682788326650029407069528578917757329434),(195,282280554095039643588122443794),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,155186539079191546771280519075977541050402),(202,14905419600110310195234),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,1324087979945549830),(220,100066833784966),(229,7969822202790619062422),(234,15638143161),(237,963872585375948886),(240,940939013525403965817992208413),(241,163425616307353245215308726278),(242,309519165923789298674753200160),(244,11544125578),(245,12483649674),(249,1121529911972421813),(250,819741454247182390),(262,1139547611231355049),(276,13577348635934797078569),(280,105565532856492),(282,12886352016),(283,136904768684149),(285,11585118260682304167978),(286,11585037196439035723823),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(297,52174511276858908223245567086349860904),(300,15938423776683032313870),(301,114859759342597481028821024),(302,626472924476817990714052501698),(316,11584821020907001929754),(319,8560307182478703509689),(327,792356585258722879859044245536),(328,133605763907630),(329,67132504457827065467285634022837059613),(331,15369650290),(363,6899906541816393212058),(369,1139528365952344150),(376,123617277192009961460531234),(377,103366643826860),(382,2515266397298923014271456770277404),(401,1135012671898730652),(402,1121502422369714342),(431,2974049),(432,14499591248083033849922),(444,9003105606939157643476),(445,1468220762355195910),(447,972895730502123655),(449,117661167575174),(451,1121515068766748853),(459,8966167083895043580058),(466,1049431082355728518),(468,247615514018863101733507317766),(471,76473745596115677668245698),(472,12175328519691929477130),(474,14631403723),(475,120410617364618),(476,14631395466),(478,7896048723000072126550),(479,37782510927659966457446429),(481,9187573047126564462797),(501,103916131229862),(506,15034097808),(507,7969898747490334834833),(510,7017998479299053705291418459914246),(513,12470512451469814947858),(517,76473524235186243129000075),(522,981902380739747986),(523,1089988771796639890),(524,1089990970819895442),(525,1139531665762648237),(529,4612122915974116933661),(541,869297544769151130),(551,1094478076094898330),(554,1117015863091470423),(555,237499880882190),(557,12323893262000872570952),(559,1117015867252736089),(570,8412728728487013326993),(575,8117414166480538542228),(586,133055739748507),(608,8412710713539151020189),(610,136901546647657),(621,1135030266232520860),(622,36574175493945280184918033),(626,15975317252734481530905),(627,118207566995527),(632,2535581007247682056356713288040480),(634,623997044361371761363683836048),(640,23757471843),(641,1982691),(662,9335169527061367455961),(663,10537345171),(664,1621361843598065704),(667,136355079848104),(671,50180385215554181418736295569766285346),(677,1360122824748253201),(680,2515288693821595332952751874785324),(682,16913375404),(683,32340979549718945017839630),(690,4612203982417885093917),(692,1121530463204868153),(695,139104597278924),(706,309521584144376938896866738210),(707,106390084321065885076029457),(708,94907429095762128271794218),(709,16242098231),(717,37783211944479808718872593),(718,9335169527061367193780),(719,1117027414004367540),(720,9298262516566905512115),(721,1135043461982617780),(728,1751966233395904566),(731,16644980823),(736,7708187196958688130282974519984208),(737,13355929156955450859567),(741,13355929156955920621615),(747,1121520015226888345),(754,136355885326525),(761,1261583),(762,14499438098204019736582),(763,14315123789751604543522),(764,221199),(765,212947450041573385342862573574),(766,15089887040847405711394),(767,3023169),(768,1932159145617358880),(769,3547451),(770,37782916774058281973399612),(771,3219725),(772,3318029),(773,3481873),(774,3547409),(775,3547417),(776,3416349),(777,3547421),(778,14499591230488700059682),(779,9664471121),(780,1837534626315943990),(781,3187043),(782,10336018579),(783,626472924476817976968210743453),(785,9187528012779088347330),(786,3350823),(787,3186987),(788,1089970077414260850),(789,8265136760399987286172),(790,1445681871819456550),(792,3481903),(794,3547439),(795,1094492920239800467),(796,136355079921832),(797,1121520016770482360),(799,3383611),(800,2580783),(803,309519165923766777377276010522),(804,1099011914909573335),(805,80273610948675),(810,3547457),(811,3187015),(812,123709555286161),(813,3219811),(814,3023151),(815,14942313105852063088706),(816,911199133549191299056666550380),(817,3219787),(819,3318087),(820,10537279627),(821,4169450593403546238990),(822,3285347),(823,37783101309053013345042446),(825,3481935),(826,3514703),(828,282280555275775397087943393298),(830,136902151209143),(831,68915893012521213693763723),(832,1445706064028385354),(833,3416411),(835,3514715),(837,1089951383434608754),(841,3023201),(842,599229175598864247485581377675),(844,3285353),(845,80273610948720),(846,702641815480746012),(847,1026942225639629000),(851,1116972981198831736),(853,134156727500967),(854,136354073329754),(855,3416427),(856,3948044635120968810538),(859,11806425149669892284448),(861,80273610948714),(864,9335079443522806939842),(865,125903880405126),(868,9334921798839721664636),(869,1121520015294005401),(870,136355885244595),(871,981870488190722141),(872,9334921798841869369497),(873,118211594346631),(874,3394610781114079592462),(876,1715933586945441880),(877,11585118278274758623261),(881,3383659),(884,837771247530205330),(885,100617260548231),(894,810742502202146832),(901,684627416971264024),(917,1026919683100868776),(918,2434178864865468816020628893401122),(933,1094493471136735379),(934,1094493471136465043),(936,7121294494496553648182),(937,837749804301860922),(939,864771402066083904),(941,1558304301049856026),(942,7896026202252887867535),(944,7896048721899956518998),(945,981864992377716826),(947,1008886590141939808),(949,1089950282311655439),(951,102816283836554),(953,14161502355),(955,109411771653769707727052827),(957,34156139261156903793066016),(959,1135006073687965820),(961,851282596369686674),(964,4169450606599229603872),(967,12987052816778589241376),(968,7379494858986439647366),(969,1089990971155439762),(970,100067437764751),(971,136905573720233),(973,76473708765663080484339884),(974,34155991763778153507848224),(992,136352327458880),(1032,76169411027718040785748122),(1037,100065222516752),(1071,1094495120471548102),(1072,1008885488952279089),(1073,13429788191944845393964),(1074,105562780868657),(1075,1504264404458881094),(1076,1026942225639678146),(1077,1139544312226996437),(1078,34155991763778151360233489),(1079,8412692696941886718105),(1080,3383599),(1081,100615380738099),(1082,1094495670428688586),(1083,8412728728488691384474),(1084,1794195),(1085,702623118883528763),(1086,12987016787981636935697),(1087,8412683683694915035271),(1088,990912328236220554),(1089,16644489303),(1090,16644751542),(1091,92919940644918),(1092,11142315338119512449038),(1093,8965991420966902775942),(1094,118209782169742),(1095,37781330205429361757511722),(1096,1135043461982658745),(1097,1022604971449958754996294475818),(1098,118211527385238),(1099,118761685573782),(1100,837771247731761298),(1101,139104596893867),(1102,1445688469694529562),(1103,1121523864993988761),(1104,1139547611231568050),(1105,8412683683694915371161),(1106,123709018415257),(1107,37782916796570231252451357),(1108,14429659278),(1109,14429667481),(1110,1508759207657734176),(1111,84672663699510),(1112,963850593868234838),(1113,12282183827),(1114,968384431072116872),(1115,3514721),(1116,2892097),(1117,309514329630138468605683433504),(1118,29319845686888028321480733),(1119,2951812344557387202574),(1120,3121473),(1121,707150362641645626),(1122,3383643),(1123,2892123),(1124,9335043399328464011404),(1125,27808651491857247890653210),(1126,3416379),(1127,3121499),(1128,1134987379708313724),(1129,837755852756664378),(1130,9298010295745849467036),(1131,9298028310144627409052),(1132,1072111691360620170398830813226),(1133,9335079445721964413122),(1134,32342160285461448380203034),(1135,139102986444973),(1136,1589806406616612896),(1137,9335079445721830146202),(1138,1445681871819423758),(1139,1139536612692541596),(1140,64080595611984007657504902),(1141,14765744323),(1142,1414228693312036890),(1143,16980418780),(1144,138555109851260),(1145,117660630564928),(1146,819735405792378934),(1147,869295343665315976),(1148,123708548259985),(1149,138552827887740),(1150,1117027414004408500),(1151,9150404798711757217846),(1152,3416445),(1153,1121530462063755417),(1154,136354475982944),(1155,1103510016911671490),(1156,869297544769192109),(1157,963869287847886934),(1158,1121502422705299632),(1159,869296994879168658),(1160,16980418748),(1161,136353804664890),(1162,123709622239385),(1163,12550611091),(1164,1139547611231617208),(1165,8117544790661948219532),(1166,133606032556210),(1167,16309330098),(1168,1139516821147631770),(1169,842270997189091467),(1170,12550815883),(1171,2892079),(1172,1589797059895279630),(1173,986407080079573139),(1174,7932924192900087103622),(1175,102814740168794),(1176,14430003350),(1177,136352328237120),(1178,136354475720800),(1179,123157516910679),(1180,5030394146220287973092688564551712),(1181,1139547611231699122),(1182,19647258394225192422604814),(1183,14698602643),(1184,3383631),(1185,2892111),(1186,3579082729849252003854),(1187,1139547611231748312),(1188,8154433764214355206280),(1189,1013416031312617608),(1190,16644874454),(1191,1134992872366907451),(1192,8929061886975671803965),(1193,118211594076295),(1194,76473745596118427588305090),(1195,121508115734677),(1196,8080597228530393317516),(1197,16309330130),(1198,972895731307430035),(1199,869297544702107826),(1200,16711983288),(1201,3481969),(1202,1139513522008572042),(1203,1135030266030686301),(1204,94905289007684416478355482),(1205,1116994424628682904),(1206,11806208971939372072977),(1207,34156139382775536758947882),(1208,2974017),(1209,1116998273120780461),(1210,118761685803158),(1211,106665581437085),(1212,3121515),(1213,111225787599529898594918417),(1214,32342344757422825721176078),(1215,102816753819802),(1216,842258352066740240),(1217,11142315338119445266446),(1218,55617118538808251510825103),(1219,828755250638954631),(1220,977373487780929670),(1221,19647258394225192691040270),(1222,37783101309053563100954672),(1223,1008926723457204320),(1224,1116998270905163831),(1225,1116994970223206443),(1226,120960977617083),(1227,990912328639144083),(1228,3481963),(1229,32644945066126123295170586),(1230,7895909072372920229905),(1231,139102985756733),(1232,309519165923712734181814820878),(1233,1135026963334570077),(1234,14698438810),(1235,8006823787225169404044),(1236,1139544860908855483),(1237,1657454966879428688),(1238,9664208945),(1239,79169199677487),(1240,14020088508102268911676),(1241,102816283836459),(1242,1026919682631098536),(1243,1094495120404332698),(1244,13577366650333239574576),(1245,68917073748282960992985282),(1246,7084252354570109820987),(1247,118211594215559),(1248,8412710711340798935190),(1249,9039931536143424225474),(1250,8412728726839155589314),(1251,8043730777923791315082),(1252,9187505493132019597506),(1253,100616455241779),(1254,1116998273120706712),(1255,7084387452663326171179),(1256,138546787344459),(1257,8412728729038447247554),(1258,874050957662346575839704604746),(1259,136903694032953),(1260,7084382990303103352984),(1261,12953493680),(1262,12953493648),(1263,62871522186868501603516555),(1264,3122240455364105195389349438561857214248787978),(1265,101167351906343),(1266,66801195268999683409158331),(1267,1013428677844312214),(1268,9150454358654328406168),(1269,9298280542513307254996),(1270,10335953035),(1271,8117436682278578323596),(1272,1094477526070509718),(1273,15101264077),(1274,1117016417008984216),(1275,1204366),(1276,1094477526070542490),(1277,869297544030929050),(1278,12953518253),(1279,15101296841),(1280,139104060407869),(1281,14020088509751939129436),(1282,1049444828398887056),(1283,12953452605),(1284,8043744272225300602907),(1285,616559428347343398083389521968),(1286,119311374540934),(1287,29319845722916825407553568),(1288,1099011914909311159),(1289,1139516821147566234),(1290,80823769489546),(1291,133605831188693),(1292,9187505493132220924098),(1293,136905573990569),(1294,120410617782426),(1295,1094498968359362743),(1296,123709823754385),(1297,1121520016703504534),(1298,139104597278893),(1299,120960977617100),(1300,11806479192865420607517),(1301,990912328303329419),(1302,120409141239986),(1303,4169401060405654667278),(1304,13356005721448725102666),(1305,8412728726838417309849),(1306,62871522110316104501043340),(1307,12765709902292852490266),(1308,29319845736440270149648410),(1309,13577312604388260847663),(1310,14698127502),(1311,1585329197751697440),(1312,84672462856331),(1313,3579064711052293357600),(1314,1657386792527921249),(1315,9335174022963675136194),(1316,139101174431901),(1317,1022603762376592208827599511626),(1318,100616656593031),(1319,106115422945437),(1320,309517654212968340240143417392),(1321,1116992773347090489),(1322,118761685926023),(1323,8966135553199758000274),(1324,1139544311153000629),(1325,2974031),(1326,8929206035155875692742),(1327,9335079445721628868802),(1328,1121523865061089449),(1329,1121520017039089872),(1330,136903694753961),(1331,869295345343209638),(1332,1032515441575152628765896966170),(1333,29319845722916825340444701),(1334,1139544858761240749),(1335,1135041812513890484),(1336,12952510513),(1337,14020088512500382269497),(1338,73450582312183786861117594),(1339,133597307232307),(1340,1139547611231781084),(1341,134156726722611),(1342,1121529911972389045),(1343,614085967264501865862003212471),(1344,9298276039463033012434),(1345,9335151503315935338700),(1346,1139544312227045589),(1347,623997044361371742119478616244),(1348,1558330689396105298),(1349,15101239504),(1350,106115422896285),(1351,76473561164708137047490754),(1352,1418702609883824188),(1353,10403102859),(1354,1228939),(1355,1657386792527462417),(1356,12323397936965328486480),(1357,11806208971389683367961),(1358,1121530462130938039),(1359,136905574080728),(1360,14056981996249688064074),(1361,103366643826845),(1362,124809067028690),(1363,972895730301067417),(1364,7895913608963064643670),(1365,4612172457219889520669),(1366,873798944232194186),(1367,120956816359563),(1368,124806851911818),(1369,106114483200145),(1370,309519165813032273038830600224),(1371,34156139193600159798001681),(1372,119311374540951),(1373,119861331779735),(1374,133603012305043),(1375,12282175630),(1376,8117522241875204046988),(1377,1657386792259428400),(1378,4169432588352093552672),(1379,123708816728209),(1380,11544125583),(1381,9335119967121279770802),(1382,9335043405927614472370),(1383,8929215044004330766540),(1384,4612172466017123393565),(1385,1228815),(1386,118761685926089),(1387,139103322112205),(1388,1558330689328922698),(1389,4612194984015260246045),(1390,1914091971019546672),(1391,7969862735737558081686),(1392,1139540462862344379),(1393,1135043461982617789),(1394,12765561280206010277917),(1395,136904298832025),(1396,4612208486017445355549),(1397,37783211944482009621430304),(1398,1094477526137757862),(1399,309514329630174497402702397472),(1400,37783101309053563839332412),(1401,128107601912018),(1402,1445717609303212064),(1403,1121529912375042229),(1404,7342218522535402225678),(1405,116009685147786),(1406,1139544860908806301),(1407,118207835914375),(1408,68010231737541454230691894),(1409,1013428677710078096),(1410,10067517575),(1411,1121530462734844057),(1412,106115221487760),(1413,176476985540622),(1414,1558304301117038618),(1415,68917073725759463754014865),(1416,100061665648694),(1417,1445717609772875824),(1418,34155991687204313848217632),(1419,111230362855936439955882032),(1420,7121276479000144085136),(1421,1139544311555875029),(1422,106115490046105),(1423,12953550897),(1424,66498742345067553988214924),(1425,118211594018951),(1426,1139544311555596466),(1427,118761685434503),(1428,1139544311555612853),(1429,1228827),(1430,309519165923712737481087778833),(1431,118761685926041),(1432,9335079443521531822237),(1433,2744641),(1434,136905573990601),(1435,8929066404872709161106),(1436,9187505493132220842129),(1437,101167351947411),(1438,846779546229678251),(1439,1089990971021205705),(1440,1089990971088363721),(1441,136905573728425),(1442,14497276039),(1443,8929061901822569136274),(1444,133053390708871),(1445,8412728729037172129949),(1446,136903627710614),(1447,9187505488733838868674),(1448,118761685704839),(1449,9187505488733100589209),(1450,136902151110809),(1451,76171514204269013838307544),(1452,1121523865061171353),(1453,11806479192865622130720),(1454,11806479192865622065184),(1455,128107601911958),(1456,1139547610493149365),(1457,9187523508080217874630),(1458,9187523508080217874633),(1459,1139547609687875765),(1460,8929070911221921120426),(1461,76171514204266814009647305),(1462,29319808829428677921341469),(1463,1139547610493419733),(1464,120410617757883),(1465,136903694672041),(1466,11621863147636018077725),(1467,819754099772031030),(1468,133605831155925),(1469,626472924550668016853850972358),(1470,981904030141407378),(1471,12550643854),(1472,1630361895557619754),(1473,1589821252104241226),(1474,29319845736440270149992480),(1475,842273196279382070),(1476,4169401058205691543566),(1477,539798077935070602788583456815),(1478,106114684625049),(1479,106115490029721),(1480,1094478076094660755),(1481,106115221594269),(1482,7121294492848293650486),(1483,1121530462734917785),(1484,139102986313901),(1485,6715317473098133643318),(1486,1121529913046163637),(1487,7121294495598012334134),(1488,103366643761299),(1489,66498447057536491931697290),(1490,11142342353119804006414),(1491,5111781304274059708667194107428911),(1492,869296444452053046),(1493,76472970792326687394119834),(1494,1360178899908419598),(1495,7969961822627082592394),(1496,106665245892762),(1497,8412701705241055789210),(1498,19647258443765338347929626),(1499,9298023808193931870364),(1500,73148055835491134084399250),(1501,8265109701964690702432),(1502,873796744135131270),(1503,8966135548799832473746),(1504,1094498968963571890),(1505,1094498968963571893),(1506,73450582456316567458594962),(1507,8043465016613079097377),(1508,11806208973588706598929),(1509,73147133372170714242826386),(1510,12214730839),(1511,14429937811),(1512,5608490317826732245016),(1513,1139531114865729676),(1514,8412683688093364576450),(1515,76473561110659443088392348),(1516,42041784876348427154792627861454028955),(1517,309519165923789295375412863002),(1518,837748699420827695),(1519,15369437304),(1520,96718234826095207838384153),(1521,702630268863225915),(1522,8412701704141543784598),(1523,139102919409821),(1524,100615448510550),(1525,963870386017198219),(1526,824243403734728790),(1527,873799495061913738),(1528,100065759387672),(1529,10067550355),(1530,9335174031210079281335),(1531,1657386792259026961),(1532,1008885488952279121),(1533,8264843975289668640829),(1534,12550643862),(1535,12987070831177165439005),(1536,119861130215514),(1537,1504264404458881038),(1538,837768498281513018),(1539,120409074057386),(1540,14698094739),(1541,103366643761291),(1542,103366643785867),(1543,864790096045736000),(1544,9298276039463032791218),(1545,102814606057614),(1546,864793943195304000),(1547,102816753819818),(1548,76473487157030168680571050),(1549,995415378779332754),(1550,100616455241875),(1551,120410080493661),(1552,1008891537675518010),(1553,601703846640862854327546560650),(1554,1585329197751664672),(1555,9150566928848098377817),(1556,227054520451086),(1557,34458075653716626754568226),(1558,1504261105521393734),(1559,1504261105521393678),(1560,14429692051),(1561,1013422628717961364),(1562,968374534997622918),(1563,9187505475537685807239),(1564,71637267540893617756922050),(1565,968374534997680271),(1566,599227965676834866890716364943),(1567,120409141239978),(1568,1089939837421527146),(1569,12617998475),(1570,9298172442927037055132),(1571,6936818046562083356826),(1572,1139547611231781052),(1573,8966104026349072146571),(1574,819734300642893839),(1575,106115422945461),(1576,139104597016748),(1577,6789199049178161004692),(1578,16644980950),(1579,1135028616763613340),(1580,1135030815786868892),(1581,136902151110825),(1582,8412728724089973784721),(1583,1139516821147680944),(1584,1139547610761617589),(1585,9187577554575019221164),(1586,1139544860908757149),(1587,136355079987368),(1588,1121523865061171383),(1589,106115154444457),(1590,12282282131),(1591,14295900304),(1592,6752183951195412414550),(1593,8302021236950171861131),(1594,1008889886528970839),(1595,8929233021562488823895),(1596,8929061902373466046630),(1597,9335151503315465371820),(1598,7932942225440269975638),(1599,136902151209113),(1600,100062068351030),(1601,7121262966551994310710),(1602,8412728727937257545882),(1603,8412728725739174199490),(1604,564568667813847574484555759784),(1605,84122774093878),(1606,1008925627905581208),(1607,10268844167),(1608,74960522101592658407694488),(1609,9298276039463032750258),(1610,1139516820879220912),(1611,1134986279256858705),(1612,616567892451844588970341572791),(1613,851281496925184150),(1614,101167351849095),(1615,13023964328121953124412),(1616,12282208403),(1617,13356005721448725102634),(1618,68915413320611904489668742),(1619,7084252339176946802713),(1620,12349530259),(1621,10537255051),(1622,12282183833),(1623,114358941212808),(1624,73146875104243433854083241),(1625,62871522186870151340761227),(1626,1121523863249158325),(1627,9187523484988258820246),(1628,1116991675178483832),(1629,878302542450212950),(1630,133055941099616),(1631,846779546229465235),(1632,968375087236792473),(1633,76171477315281164759933111),(1634,1860045476083662862),(1635,68917073748281861346967709),(1636,13577366650333239312401),(1637,124258102853737),(1638,124806650757288),(1639,626455997486016870419141066920),(1640,564559297457987292910505246854),(1641,8412526040113757872262),(1642,1135041812513841332),(1643,1089950282312196177),(1644,9150566931049000927325),(1645,37783101309056312685330464),(1646,990912328102273181),(1647,1094478076094898346),(1648,1094477526137757831),(1649,68915671629080378624761991),(1650,9335016377732847435862),(1651,14056981996249687654417),(1652,1932106369059192864),(1653,136903225057464),(1654,9335169527058145902769),(1655,968375087236694151),(1656,9298280542513306992820),(1657,9298280542510689714345),(1658,8302007716804031750297),(1659,1121521114201645228),(1660,626466575550026989830371754123),(1661,1094495120404078731),(1662,616567892008974100318041473176),(1663,968357492902936600),(1664,19647258430254539801411598),(1665,810742502202212376),(1666,1099011912291991699),(1667,98967590600810),(1668,76473745663672971553325268),(1669,623995229164649726271867469996),(1670,837748699420811279),(1671,11142315338119512449041),(1672,1139547611231748280),(1673,1008926170479853643),(1674,819735405792378995),(1675,1139516821147631786),(1676,837769589873303595),(1677,1116972981198831731),(1678,1117025758293868678),(1679,67707889381477186628796509),(1680,1008905284121591904),(1681,684626314707345437),(1682,16644980918),(1683,136354475171936),(1684,12323244746403310125070),(1685,702645114417979425),(1686,1589797059895312398),(1687,139101174431925),(1688,75264635291046463315312792),(1689,8966144560948835467414),(1690,1094495120404390089),(1691,8264974609920868843616),(1692,10335936647),(1693,11806425149670160719904),(1694,1621361843598065703),(1695,16711983320),(1696,105562780344367),(1697,96723363592932890121797680),(1698,8302030247994227081244),(1699,138555110088899),(1700,8965986917367544127627),(1701,1099011913835569335),(1702,106115489964177),(1703,846763051944345693),(1704,106665245892765),(1705,8412728726287990104209),(1706,1163291),(1707,1657386792259166225),(1708,86321931640974),(1709,7896075762190894997590),(1710,106115020071065),(1711,950361788171845811),(1712,963876435545997493),(1713,1139547609419489461),(1714,1121529912375124149),(1715,136902151151773),(1716,8412728726289198366865),(1717,1445717610041507888),(1718,9335147005763219062966),(1719,1139547611231649980),(1720,4422095188154644224748008728879250),(1721,1585388572453380128),(1722,12987070839973862924320),(1723,13577348635934797013040),(1724,1585386373430124576),(1725,76472970819354333076275345),(1726,475401619661780331600334422048),(1727,136902151209141),(1728,9187505493131415535773),(1729,14020088509750865256508),(1730,9187505493131415617730),(1731,130872972157213357795311663),(1732,2398346971401226027025),(1733,7158165463545855164550),(1734,564559297605610791693488291986),(1735,105559626489920),(1736,864770297587687439),(1737,34156139337732941200875552),(1738,4169450606599229636640),(1739,9298140877039728304144),(1740,1134992875521056829),(1741,34155733486830477442932768),(1742,136354073067610),(1743,138555109589116),(1744,136351656935452),(1745,138554706460793),(1746,8929061902373466046633),(1747,16643866711),(1748,6491118844266153468700924303376398),(1749,9335043388333347782801),(1750,96723363430780763346690080),(1751,136349106462736),(1752,8928926761944420720733),(1753,9298275991627162460221),(1754,6789217056979600720008),(1755,9335043392731394293913),(1756,136351925076011),(1757,102266796187706),(1758,76473745618638074992410781),(1759,702640713217089569),(1760,1022417731935420554),(1761,14362214455),(1762,14362787952),(1763,995412625906122888),(1764,1094478076094881946),(1765,84672462856327),(1766,84672664182919),(1767,564566249851460306447029665932),(1768,8412526040113757782044),(1769,136905573605529),(1770,86321730297995),(1771,98967590600816),(1772,1135026959979126877),(1773,5111711971772919562686222809907348),(1774,71637008782007446792429600),(1775,1121529913448792245),(1776,9187573050975391776947),(1777,7084252339178893434944),(1778,117660630065216),(1779,12359881541468409315402),(1780,1562817797959811164),(1781,1026919682966642856),(1782,8929251052458102587560),(1783,58337533795946528882434106),(1784,1139535513248047272),(1785,1116994970222714923),(1786,106115288629401),(1787,139104597057717),(1788,8412562077157919391912),(1789,73450656238788712510881960),(1790,981863889644150799),(1791,102262097961003),(1792,623978000163466346395756265486),(1793,139101174407321),(1794,4543616315732389673539115950669871),(1795,828762948629766297),(1796,8412544060560386654376),(1797,12148154512),(1798,136351924568119),(1799,136351925583930),(1800,963869287847886903),(1801,237499880914958),(1802,101167352135849),(1803,15200680128819680215100),(1804,106115422855313),(1805,864774698855833633),(1806,16644489328),(1807,981883686357368922),(1808,16644751472),(1809,1117010367413059752),(1810,136353804320784),(1811,626466575771405937512113602728),(1812,1117010364996116495),(1813,7895891089862395871265),(1814,564555065922452715532454731809),(1815,139101174341777),(1816,9298275991627162722397),(1817,9298122867041077305433),(1818,7121253957702868148336),(1819,1089970077414260857),(1820,136902151053457),(1821,76171513983567890065268905),(1822,136353804419100),(1823,76170370100764090078830625),(1824,9150548914452743069729),(1825,702645112270495777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575397,get4 s2575397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa722c12105b9 0x38b67168d0302e6 0x332723c3eb18f1 0x39260aa815b086a) (w 0x1caa725c22d0c2d 0x8b419d4e4d97be 0xc541888e1e8677 0x3946395893a9c9f)) (q (w 0x35bc51283131be2 0x37c45bc4e538b1a 0x34c41d08d6f0906 0x39562c68d111232) (w 0x369272bc02513e1 0x148c2c04da5833e 0x378272dc3251cb3 0x146c42f4de18a2a))) (q (q (w 0x149c2254e5d98d2 0xa0422085289cbf 0x37843248e5d0b8a 0xa0a72dc40d1cb6) (w 0x2de45404e599cb2 0x397611289a096f3 0x398614e872b1a15 0x15fa731c3150675)) (q (w 0xc446524e65885e 0x13c2652ce63067e 0x1ac0ae4e67844a 0x6cc533406b862a) (w 0x342e14e8d0a9cd3 0x27c415385231985 0x642661c247050a 0x32e2735c0e701de)))) (q (q (q (w 0xc5433f4cb99c6e 0x36c66d8885a8cff 0x214271bc5a510a5 0x31c2736c7d103be) (w 0x1272737cb47036e 0xa8c6d24e71878e 0x257e11f895e9ce7 0xf9471bce3710a9)) (q (w 0x39de2d288549ceb 0x327e25a8c9f09d5 0x39e634683e71851 0x3c0d4800919a1) (w 0x15e472d8aba99a3 0x147428a8e55050e 0x163468889190a6a 0x148458d84869cab))) (q (q (w 0x2c6e223844b072a 0x121a536ca6d18a1 0xe56223844b072a 0xcf272dc897050d) (w 0x62c1924e7b838e 0x1cac0048e7d8026 0x357418a800f0352 0x39fe28e85ce9abb)) (q (w 0x3a0601684411419 0xc942e785730a52 0x6cc5328535050e 0x3a1610282329d07) (w 0xcfa65cc3151971 0x24326aec9611aba 0x3102705ce0b04de 0xfb44dc4c418a8e))))) (q (q (q (q (w 0xd4c3608e529d0f 0x11dc238857906f2 0x163429a85330a2a 0x11de1528d111232) (w 0x2bea436c22510d9 0x24244af8e59001e 0x6cc123828517be 0x148c649490995da)) (q (w 0x2bee1238aed12be 0xcea6e8c73f1ba1 0x16946d8433b8602 0x169c40a4db19c62) (w 0x23644448db91c63 0x5a434b80790c6a 0x2fbc30b811f09de 0x86419f82e11a8e))) (q (q (w 0xa1c07689130686 0x394e5848e830366 0x1ca439089a10e45 0x3804729817d0e22) (w 0xa1c076845f0432 0x5a403c861709c6 0xd0c6a38bef023e 0x380658481b31d06)) (q (w 0x166a26ec54709b9 0xbbc112855f098a 0x214442586ff0e82 0x1f472e44c58f92) (w 0x12d437387430b37 0x26e45f14e538c2e 0x61a5f1c1df11b2 0x2a4380854d043a)))) (q (q (q (w 0x26c42f0850b04aa 0xb842ef823d059a 0x394c5f18219067a 0x185c2b0827303be) (w 0x12d473340a98c06 0x2a437787310f96 0x1f45d240a98c2e 0x61e3838e6d10ae)) (q (w 0x8763918453102d 0x131212ace831611 0x131642586ff07da 0x2e9637383ed0e85) (w 0x177a729c9b11049 0x21b425a82ef0b6a 0x212c37f8741109e 0x258c34b80a90f92))) (q (q (w 0x13bc34789010d22 0x1a5c31a81870c2e 0x396a054c61709de 0x61e226845f01da) (w 0x34ac27182550152 0x151c45340a99c02 0x1d0c1128be284ab 0x13722dac6e70e82)) (q (w 0x1f243e587cf044a 0x2c2226ec7110dde 0x2a45c983431962 0x2a1c70585ce914f) (w 0x1b9c436874297c7 0x26c42b388529963 0x240426285df047a 0x1a44347860312c6)))))) (q (q (q (q (q (w 0x12d417784eb0d2e 0x1c1c4368856898b 0x1bbc43687ca9c03 0x13166588e01098a) (w 0x1744705851d18f1 0x2f8c29584c5089a 0x131605488a71a56 0x17822dacba50b69)) (q (w 0xbbc2ef89391882 0x1a3c4b189010b6a 0x36c427586970d22 0x137669584dd1c6e) (w 0x61c26e8da310b9 0x2a445384e3098a 0x47c64e8d8a8153 0x25ea0c3c16702d6))) (q (q (w 0x1c1442a884f12c6 0x13bc47885a70d22 0x3b44988186898b 0x3a46c544dd9942) (w 0x6a20c3cabd030e 0x61c1a18b93045e 0x2e9a2dace630cd2 0x1aaa453c4e308be)) (q (w 0x24e612083eb04de 0xd0c116897b864e 0x2e9605485b5067e 0x2e9e041813502d1) (w 0x2fbe6c581b717dd 0x76a620c0e91609 0x19a434584dd0b56 0x2e940548ca11882)))) (q (q (q (w 0xfac1378e7e89bb 0x19f41a1822d064e 0x368e076816a9963 0x32c462a8db19876) (w 0x2a426e8ba51952 0x35740e38b548153 0x4340e5804289bb 0x2d5426e88d48397)) (q (w 0xd9c0e584810cfa 0x362c120892d06c6 0x2af41428287193a 0x3640b3816b00a6) (w 0x369402188f68397 0x362c128826306c6 0x14c6548285193a 0x72c06c816702d6))) (q (q (w 0xd9427084968397 0x4f41a9836706a2 0x94655e85b51b16 0x31c426ec5ab0d15) (w 0x59c0b580531952 0x14c0e58c8f04a2 0x2a406c816702d6 0x169c5f440a989c6)) (q (w 0x169c63841cb8d4e 0x2a415386a70396 0x253400741cb9942 0x3b40278e49062a) (w 0xa7408f816702d2 0x328415182a7054a 0x13146c3881484a3 0x392c2748e410d2e))))) (q (q (q (q (w 0x129c18a83410432 0x244c4a686ad0012 0x48c151829d11e2 0x9440e580e902ce) (w 0xa9c15284e308be 0x11fc1a045b58152 0x135c004847f862a 0x121c066836906da)) (q (w 0x16d42248b23080e 0xa9c152829d09c6 0x59c0918ca10546 0x72c074816b0052) (w 0x20520e5c0a904a2 0x131437b88170b36 0x34ac30b88f11226 0xa94271845f0396))) (q (q (w 0x3992128c0a9054e 0x131622583950a4a 0x103409a895b1a65 0x16d62bb85288b37) (w 0x1b4a46ac053010d 0x14c46a80071846 0x944076816702d6 0x103459141cb8396)) (q (w 0x351c0cc8e6084a3 0x1b0e36182a3054e 0x25366208ca10cd2 0x1b0c5d2c1311165) (w 0x112658cc41174e 0x357604e80a3073e 0x72c4a68cb1114d 0x229e05482a7054a)))) (q (q (q (w 0x10443a584c518d9 0x229c0768db10492 0x2a415382a509c6 0x78441441cb8396) (w 0xa9c0e58c5483c3 0x15c04344c58152 0x253608f8166914f 0x361e0b388d502d5)) (q (w 0x32e47244e0181da 0x347408f8169009e 0x380462a4cb99942 0x72c05482a71692) (w 0x32e66208cb89a3b 0xddc2268e751289 0x259c05f844b088e 0x59c0b5893f00f2))) (q (q (w 0x32e426280ed1b62 0xa9c15181cb1a3a 0x138c054829d054a 0x72e03e87048153) (w 0x2620ebc1d70749 0x36c67f4099803e 0xe5e2878396874b 0x32ea262c22f1c69)) (q (w 0x10dc63e49458022 0x32de1508cb698fb 0x32265cc0b9197d 0x67c67940c98346) (w 0x32fe15a8cf49977 0x2a0a53ac23f14e9 0xdb45b54a838992 0x326e1338c9a96d7))))))) (q (q (q (q (q (q (w 0x2c0a03dc50700f5 0x6242c24b03884a 0x33ce1258d048b0b 0x2a1a2a8c5090aa1) (w 0x544a24a87854e 0x2a0e2c98a82928b 0x16121cdc39b16d5 0xba4528450b8a16)) (q (w 0xefe0bc83be8b0b 0xf6a528c5ab1215 0x30f40b54b6b87ce 0x242261ecbcf02ce) (w 0x632484cafb0b66 0x220267ac0e901c6 0xedc20b842706de 0x33fe1538c549103))) (q (q (w 0x31545f18a050685 0x38ec0d48d8c940b 0x19f4654834305fe 0x281419d8c5512c2) (w 0xcee05489090152 0x7ec1a0490999fe 0x91c685830119be 0xcee054833b1212)) (q (w 0x242659180291771 0xcec0768c3d0151 0x2a419d80ed1986 0x1674102879a8153) (w 0x389a19dc30512be 0x19f419d479b8e56 0xcee05483050682 0x113422f80d915bd)))) (q (q (q (w 0x165c2414a058686 0x71c70444838baa 0xc4c56fc31718f2 0xa9c4b0867d0686) (w 0xcee054833b18aa 0x31440e885730a51 0x213a5dcc19d067a 0xb8411e8be39c62)) (q (w 0x38a41ee83771772 0x2daa5dcc2391226 0x22225b5c6ef00fa 0x205440b8cff844a) (w 0x215467f884e9a0b 0x38a47128d050b4e 0x1a5c31a8cff9226 0x347630b84ef1a0b))) (q (q (w 0xd0462181fb03d1 0x18826c6c30519be 0x34721d8c3b10cc6 0x1886054833b1b1a) (w 0x198e22f82a51409 0x34ba502c22f18d5 0x381c6954c6b853a 0x347652483431612)) (q (w 0x128430b8d0509d1 0xc641a0823311be 0x347415182a51a56 0x363427186630c42) (w 0x388a310c0a90676 0x31ac3108e2f140a 0x11dc72a46218152 0xcec31082a712c2))))) (q (q (q (q (w 0xa2219dc0a909c6 0x45c3a04477912e 0x81461d8b188c43 0x16745e7833f0682) (w 0x4a2cecc6b060a 0x2814152839506e6 0x235465480bf1c5e 0x10dc2ce8b491cde)) (q (w 0x59c0b5805318d6 0x3274496459d81da 0x59c0b580531952 0x3a141a0466381da) (w 0x4f42ba83190bd2 0x2c8c013840d0512 0x5ac0298c3b125a 0x198c15180ed02ce))) (q (q (w 0x225c2088b1a912f 0xa94076859d1b1a 0xcec33182a70cc6 0x20ba152c4e30152) (w 0x894664433b9c0a 0x15e22cec815102e 0x89437f48d586a6 0x2fba58cc1df1bfe)) (q (w 0x19a43b34d059952 0x13ec54584849a3b 0x2c22697c9f507e6 0x45c3a44d8d9b4a) (w 0x132c48d84f69b4b 0x381651984fa9237 0x39f265ec2a51979 0x6a47268009001e)))) (q (q (q (w 0x25842d982ff1c76 0x2a1a703c201054e 0x3292543c19f03a2 0xc9c63c80090026) (w 0x317403489de864f 0x25843f58be91932 0xa9c2e884730bae 0x14cc1428cbd0b56)) (q (w 0xc9c130826f0b9e 0x25841008e071612 0xa9c1a18a870cfa 0x32cc4f6426198aa) (w 0x984401868b18ba 0x6dc29984731952 0x9bc1f585cf0ba2 0x32f42eb8b09064e))) (q (q (w 0x19f4703820112c2 0x31541538343150e 0xc9e586881484c3 0x19f41a1830515bd) (w 0x31ac62a82a712c2 0xa8c19f426184c2 0x337c0fd8d0a95bf 0x14146154ca5848e)) (q (w 0x30ae1f489a08a0b 0x244c40a8cb39c52 0x213a65ece2511e2 0x244c65e85a71966) (w 0x8b47108e2511e2 0x86414e8adf1c46 0x98419f8341194a 0x16742d38db895bf)))))) (q (q (q (q (q (w 0x21c446686bd0592 0x299c11c8cff0c5e 0x244c50281c71c4a 0x329449c8e22994b) (w 0x2bec10082e111e2 0x24e61308adf0672 0x329612383011a15 0x38942ce865d19fd)) (q (w 0x282425786468b3b 0x167232ec7390d5a 0x244c40a865d1962 0x32cc712459d91e2) (w 0x32ce08b86469413 0x32f63a386ad19b2 0x213c65e8cb11411 0x23c4489859d0b4e))) (q (q (w 0x2054658865c8b3b 0x32f232ec8f11226 0x19742d3884f1962 0x38842ce82251c4a) (w 0x244c4788e23062a 0xd0c65282a313b6 0x16761308adf1272 0x197627d89a71469)) (q (w 0x24e61ed83ab17c5 0x18cc46686751771 0x389467f83e90c5e 0xc140e38a671c42) (w 0xa8c502833f0686 0x333a4d3c2610b3a 0xc1466f834103f6 0x19d449c4a0998d6)))) (q (q (q (w 0x12ec1f486330d5a 0x237c7148cff1c4a 0x24147118e21045a 0x282463582a50682) (w 0x986130859d134e 0x269c13083171c45 0xc130c59d18d6 0x24e625384ea8b3b)) (q (w 0x2c324d3c8611061 0x1e46d14a67822e 0x1862a2806095bf 0x23141658a7b15c9) (w 0x2a5409e4a7b8c7e 0x8946154bb982ce 0x33346a486c297c7 0x2bec07780e71926))) (q (q (w 0x91c6618e6912be 0xcee19d87c48d87 0x112a57dc4af14d1 0x3b461e4ca58a42) (w 0x2fc72f4c3d8b3a 0x59c7008db118da 0x279a658cb4901da 0xfbc4988c5d138a)) (q (w 0x30f4658859c93cf 0xd0c100897a987b 0x308c591497b867e 0x15fa611c053000e) (w 0x92422585251122 0x31c42088c6d0e96 0x59c0b580531846 0x25ec448c43701da))))) (q (q (q (q (w 0x25ee2ce8c3d0d86 0xe040ea85b50511 0x31c45918b27036e 0x32840b3811f02d6) (w 0x308e21b80ed0cc6 0x2f5256acad506e9 0x32c6498844913e6 0x25ec2ce8c231879)) (q (w 0x198c61188908b3b 0x308e50b8a8092f7 0x231e51f88c71619 0x22fa65ec1170952) (w 0x2822661c07d1a26 0xd0419f8ced0546 0x3482504cc6b060a 0x397c6364ccf9566))) (q (q (w 0x3b444b841119db 0x28240018261187a 0x10bc1ca42618b3a 0x1d2c12480e70afa) (w 0x39c49543958822 0x24ae0be86f0912f 0x28263dd817f0e21 0x2d1a61ecce90ca5)) (q (w 0x30b2674c2890182 0xc3467c4cff87ca 0x79c67c4d0b85ba 0x15142f74cf99a16) (w 0x342e1878d508bdf 0xb7416d82450319 0x4bc090869c9a93 0x18b631683349c17)))) (q (q (q (w 0x1a5c2de86550d6d 0x16f611184ef0f3a 0x17fc35b4e2387ca 0x88c2dd85bf0abe) (w 0x1c4a713c3e50b7f 0x111c03f4e299256 0x24b2228c44d08a2 0x28fa718c13117d2)) (q (w 0x101c2be4e358952 0x378e6f187d89c6f 0x1d6e3ef875b0fb1 0x26260858989020d) (w 0x1a9a131c26302b9 0x1a5271dc12f0266 0x30fc6a4805d001a 0x63c4b24695934a))) (q (q (w 0x10dc09a8e309a93 0x2f405f85809c63 0x6040bf86e49c83 0x4cc0bc8e0a9c97) (w 0x5e434e4e55982a 0x1ccc0bb86f09cb3 0x1544464dbf9b7e 0xb2a34ac695187e)) (q (w 0x194c322833310e6 0x21ce11c823c8c8b 0x22760ef889d1791 0x38da484c0071211) (w 0x10442c04e378b26 0x9144b24e5b8492 0x39862348d3e9cbb 0x110a24bc3b3092d)))))))) (q (q (q (q (q (q (q (w 0xb0a731c353069e 0x63c6c5828901b2 0x39960cd81970316 0x2232733c39b07e5) (w 0x4d45154e69817a 0xecc09d849c9457 0x1adc11188e48767 0x644735863691cb)) (q (w 0x103c4cb46378a06 0x125e24b8a26932f 0x1272735c2230ab5 0x4cc49148a7914e) (w 0x3802491cc7d048e 0x6ac2944e759b62 0x211440383749cfb 0x398a73fc46908ce))) (q (q (w 0x1f45f14e8388d2 0x3a2609b8bb097c7 0x2c12745c1750dc9 0x12540b34e8d81d6) (w 0x5c40bd86e69d1f 0x1d36072874c9d23 0x1c8a745ce8b0e11 0x2632749c70102f6)) (q (w 0x8ac54b4e958456 0x3a5e17b89b0952f 0x2f5274cc17b002d 0x332274dc85f1cc6) (w 0x27642bd4cc98456 0x25824ecc5d11436 0x3a760d381a1057a 0x1f243e58e970fa1)))) (q (q (q (w 0x3a5c40e4e9f8e62 0x3a8639c8815102e 0x1a6a751c9710a79 0x13da752c12f0266) (w 0x3c40b54ea79696 0x4d43454ea993ee 0x3ab653889b89d57 0xdd274ac2f71d29)) (q (w 0x5aa757c83f0ffe 0x17fc1984eb181ae 0x1bb4596879e9d67 0xd4c00a8bbe9d6b) (w 0xba44c64eb786aa 0x3aee09989ec9d73 0x1ee43d98ab50f3d 0x43413480ce956b))) (q (q (w 0x3a447454ebd8212 0x1c440b887309d17 0x26464c887a09d7f 0x1ec439786470f65) (w 0x2c344154ec18f72 0x36944154ec390a2 0xed61e283b49b4b 0x1c221e2ce531045)) (q (w 0x77c45f4e5382ea 0x942244ec58756 0x2b6c3f34ec78052 0x1f8439987d90fbe) (w 0x3b262d4884495b7 0x1bb2765c5a9109d 0x222403e81cb0b52 0xeac24586890c6a))))) (q (q (q (q (w 0x3b2e76587b09d9b 0x3b367658ecd1b39 0x20dc3f3818109d9 0x6044d887009d9f) (w 0x6043ec4ed185d2 0x60437f4ed38df2 0x3b5e53889b09dab 0x151c35e86d70aba)) (q (w 0x3b6e0be87209db3 0x1d02448c8910cc5 0x1cea76ec72102e2 0x2d2a76fc71b02e2) (w 0xa770cadb0fba 0xbbc4654ee383be 0x367a772c3ab022e 0x2f1c3ec4ee784c2))) (q (q (w 0x1f7c0bf8720978f 0x1f841f284f09dd3 0x153439644f195de 0x7043b8883d083e) (w 0x2d6c4d88d830bc2 0x1dda20fc2e904b6 0x107c3f089b10a8e 0x2c341d5848b09e2)) (q (w 0x1b8c46286970caa 0x13ac34789010d1a 0x1f6417483c4883f 0x153641286d909e3) (w 0x22fa36cc22b1535 0x3ab41e2472d80fa 0x2bbe1308eca9537 0x3ab65598e391a0d)))) (q (q (q (w 0x23141d587771619 0x3b5c4dc47778dc6 0x1a3c4b189011daf 0x3ac5de4eeb8d22) (w 0x3bb62d488f4977b 0x29a2777c1df1dc9 0xdac26b48ed91da 0x29dc2454ef186d2)) (q (w 0xeac0ef823d0a86 0x29de37188c50c7e 0x20ba779cec7010d 0x39e42764ed59daa) (w 0x1bea73cc3e700fa 0x392e725871d02f6 0x59c0b5811f1de5 0x3bde7258ef581b6))) (q (q (w 0x237277cc17f0ecd 0x1c1a46ec84f1b72 0x325e41b8c971d9e 0x1934327863f11d9) (w 0x36e627f8c2291db 0x2f5256ac95b15a9 0x256c22184cb099e 0x2bc455583f91b42)) (q (w 0xba476583ab0a8e 0x2f5625089331c3a 0x2f54767c2c512f5 0x2f547678d9c97ab) (w 0x25041bb8c2c97ab 0x26c41fc86d70886 0x3b2c77dc3e515e2 0x3b3c77ec9351c3a)))))) (q (q (q (q (q (w 0x24ca77fc2e90942 0x49a767ceff1d9e 0x153436e89630b76 0x209427888291046) (w 0x12845ea8ecf103e 0x258c58f89b897ab 0x122c302868505c2 0x2b5427d83f907c2)) (q (w 0x2aac6d084cb099e 0x2bbc70e85470756 0x18165ea84a104c2 0x70c2e0877900f5) (w 0x13a42ac89b90722 0x1ddc34686bd0dae 0xbac17683e50a8e 0x3bf449a8e1d1d96))) (q (q (w 0x2f54250860504c2 0x2c7e1308d9c8c0b 0x324a302cbd50c0a 0x9325eac1a70a1a) (w 0x188c2e64ecf8822 0x188e26584cf1a7e 0x212c3a18dff1dc9 0xa2c31d4efd858a)) (q (w 0x23b477e82230662 0x29dc36b463b85d2 0x1d043a18eff9362 0x3b84174863b022e) (w 0x2d8a31dc4a118ae 0x14cc1be8ee18ae2 0x133c3118b4b15aa 0xc31d8f018996)))) (q (q (q (w 0x1b7231dc6051a7e 0x151c2ef882f15ba 0x175450585830a56 0x88c198828b0ba2) (w 0x112428b857a9417 0x386c6d880db1132 0x17341458b5b1da2 0x1b5c2ef85830ba2)) (q (w 0x20c44258a770c9a 0x2b7616280030e9a 0x20bc2ef83e5162d 0x194453b890112c6) (w 0x88c505864d0c9e 0x1f7a505c00315ba 0xc50587e11dfe 0x2b761c8807a9417))) (q (q (w 0x26e42748559043e 0x1ddc1f2868d0d7a 0x1f843ef87db0a8e 0xba417582ed0eaa) (w 0x87e2d980031416 0x13a409381c315b9 0xf9434686bd1372 0x1f7c3ed85470eee)) (q (w 0xbac17687550fc2 0x18ec10f41c385d2 0x1ba210fc6050942 0x37a458642eb8172) (w 0xab466042ed8a8e 0x26c44678b0c8ab3 0x10cc54f8a168c77 0x33ac2b8827e8dd3))))) (q (q (q (q (w 0x2b54311853306fa 0x34fc37484df06ea 0x1d5630289f309f6 0x173448785150af5) (w 0x3b6c37f4777953a 0x28fc4fe8ab30572 0x22dc425882f1a0e 0x177c36b86df14ee)) (q (w 0x1aec176869a919f 0x3924088811f168a 0x233c170833f0572 0x135c1e887770b06) (w 0x128453286e90006 0x136c6b3874d058a 0x87e302821f0eaa 0xbb62e685170af1))) (q (q (w 0x15e42bd82b11d9d 0x3c02374ca9d0ba2 0x88c00147779a7e 0x27f61768442919f) (w 0x1d8a505c4270866 0x1d345a280db1baa 0x22dc37c8a3f178e 0x208c4c686df0456)) (q (w 0x136c40f83e509e2 0xba441284a10eaa 0xdd236fc21f0fb2 0x47c7244add93e6) (w 0x1d8c70f82030572 0x2d146b38341067e 0x1b7c5328e4f0e9a 0x87c3aa84db0c0a)))) (q (q (q (w 0x232c7368002843f 0x36944a788510756 0x87c41582c50942 0x188c2998ee08c0b) (w 0xdf422480ed1b3e 0x132c2678b4b15aa 0x181610f88490c0a 0x5fc0b280db0e51)) (q (w 0x1a3464b8a3f0106 0x2d14468811f1496 0x20dc42883ab0e9a 0x20ac250860509b6) (w 0x181610f88570fce 0x150c27f8a1715b9 0x39b41d586851332 0x315c6d288511d86))) (q (q (w 0xc41588490942 0x1ddc77346df858a 0x1816302821f0dbe 0x1c1c77a817d0e51) (w 0x1d345a288d10cd2 0xeac525868d147e 0x181426d883710a2 0x87c42b882b0942)) (q (w 0x23b42a38620843f 0x88c52983310b0a 0x2b6c4bd8efd05d2 0x11a423584a10006) (w 0x13c22c2c2c5043e 0x5c4514864f1202 0x1c6c3ec873b0532 0x11a425085851052))))))) (q (q (q (q (q (q (w 0x20fa278c21f08d6 0xfe4174883b15e2 0x331c410895b0fba 0x13c610f84a109e2) (w 0x3bf46d08cb315dd 0x2c7c16280031122 0x13c410f84690942 0x1044130824c8b0b)) (q (w 0x69c4ad8bd50c0b 0x188466385848c43 0x87c162846909e2 0xf941118eb889e3) (w 0x387449a89331d96 0x1284162897b0006 0x3bfc417458589e2 0x385c70d46219062))) (q (q (w 0x107e2b0841f14ee 0x1f7c111817f1175 0x107c425872107ca 0x207a0e1c1c30c42) (w 0x70c001441f8a9a 0x16142d98471083e 0x13c410f844d0942 0x107e6508db08387)) (q (w 0xcea2a6c2611269 0xcfc10c82b7199e 0xb1431082e10682 0x15346b380031062) (w 0x161626d881f0942 0x123435d83f91645 0xf9470e4621961a 0x1884462868d09d2)))) (q (q (q (w 0x47c08e8d9d04c2 0x22a406d81670222 0x3bc4216848704c2 0x13c426d81c30b0a) (w 0x1886250821f089a 0x28d236fc07d002d 0x281a3aac4c51c72 0x1a343808a77098a)) (q (w 0x1dde1d584eb1cf2 0x1ddc0be87550e01 0x359c391884b0006 0x1dde2a385c28eab) (w 0x34f403186070d49 0x2341d680350a9e 0x1f4047855d042a 0x18d41128e7910da))) (q (q (w 0x1a444b186970c1a 0x3ab2047c3e509d2 0x5f404743ad9ace 0x1ddc39083ad0dfe) (w 0x1a3437185b3027e 0x1d5400183e509d2 0xf441e483bb0942 0x135c77884db089a)) (q (w 0x23e2388585085a 0x1a3c4b189011535 0x20941f284e90d22 0x188404788230942) (w 0x87c278844d0b0a 0xeac518408f8386 0x19344628ec28387 0x253c14c81710666))))) (q (q (q (q (w 0xeb66d287490942 0x1ca41d68ee70fcd 0x11a42358cc710ba 0xeb60478849043e) (w 0x5a446281111d85 0x28bc27480790d1a 0xeac250885707ca 0x20dc226882b10a2)) (q (w 0x23e10f808f075a 0x1d3422380ed177d 0xeb61738d88843f 0xfe40018d411d99) (w 0xe4c44a844301da 0xb1447384fb18ba 0x22941c988a289e3 0x132425084f08a9f))) (q (q (w 0xb1426888e711b6 0x299c76544f1811e 0x16164628d9d1b42 0x24d449981791b41) (w 0x1886774882e8c0f 0x24d2352cdb11de9 0x38746d08ecb197a 0x2d143a68e750eab)) (q (w 0x45c17388ca9123 0x1cf468981df11db 0x16fc2de497b905e 0xf9446788bc8b7b) (w 0x1f6439d881f104a 0x1d3473a45bf9122 0x16fc3038891968a 0x28fa2dfc4f10942)))) (q (q (q (w 0x3b2c49a83ab13aa 0x1a9438f49d59c3a 0x21143ee8d9b0532 0xdf45988eaf105a) (w 0x275407684490006 0x1354269874d0942 0x23fc2d487268d4b 0x219c1bb844901b6)) (q (w 0x1a14346867309d2 0xeac0bf848b1496 0x24cc765893507ca 0x128435288911c3a) (w 0x13542698ad507f2 0x11240768d9c89a7 0x134c4108b3106fa 0x134e04785bf09e2))) (q (q (w 0x15ea278c3690c55 0x3bc1bf45bf849a 0x18ae111833086ff 0x34fc352c53311b5) (w 0x2d7a448c58d0b9a 0x36c15e48ff81da 0x145c5eb844904ce 0x23fc44c893b1c6e)) (q (w 0x163450d85cd1232 0x224416288998e9a 0x34fc6de808f09a6 0x23c269858d0b9a) (w 0x392c71487da89a7 0x256c302857a91ff 0x181646d81a70a1a 0x87e2218521043d)))))) (q (q (q (q (q (w 0x367449a8d2b13a9 0x64422480db13be 0xc4c126857b0a42 0x13645eb83c907a2) (w 0x12845a2821f084e 0x18143a68261058a 0x87e04784d3058a 0x367457781df0d61)) (q (w 0xfe42bd84ff0006 0xe4c0768443049a 0xb143a684fb1772 0x128410f84f11bee) (w 0xd0210fc4d3011e 0x87c18c86b194da 0x27a210fc08f09a6 0x3672503cbb901b6))) (q (q (w 0x98450347558eaa 0x87c2ca85e5058a 0x281e04784d30e9a 0x59c1cc81490211) (w 0x13544f480db1146 0x16542f284d31662 0x87c289808f140e 0xdd210fc4d304c2)) (q (w 0x132426686050a26 0xdd421384428733 0x31241e785330a2e 0x173450d86e91be2) (w 0x134c10f858d1a7e 0x236a10fc08f058a 0x25ec3ed44d388ce 0x13ac2c2868c8c0b)))) (q (q (q (w 0x181400145858c0e 0x239c26946058942 0x23c10f860511cf 0x88c5b64605858a) (w 0x25ee3ef87411096 0x232c43dc87b0fc1 0x32b403c8111145e 0x77c1d580e102d6)) (q (w 0x18142c2800312f6 0x13c4243844d0942 0xb1404788e7085a 0x233c53540e1843e) (w 0x1f6440f873b104a 0xb1425088e701c2 0x38610f844d011e 0x1e461d8bf9117d))) (q (q (w 0xc11181df1b46 0x20bc6898935072a 0x20b43ed883110de 0x38426a84d1043e) (w 0x6142a14585811e 0x46432d85f50a02 0xd1c00e86650236 0x1b8c433845b161a)) (q (w 0x13a43468941118a 0x38741d583e5145e 0xb1c69641199d96 0x392c51c84e9141e) (w 0x30ec1fc8d410c2e 0x3b46d189c100f2 0x2b7c517411b8942 0x46c3ef87e10756))))) (q (q (q (q (w 0xe1408c83950006 0x128421b848706da 0x46e216844d0ac2 0x9342948a951559) (w 0x15ec55d8411087a 0x1434289850f12b6 0xb1408d886f034e 0x38426a84d1043e)) (q (w 0xa08dc585011e 0xe5614c82c79b36 0x20944378bc70e36 0x208441487d9103e) (w 0x38426884d50236 0x38610f808f0942 0xe6208dca53066d 0x87c162854d08ce))) (q (q (w 0x39021ccc08f01c2 0x2ee40b38411194a 0x13c424382c501b6 0xe64271821f085a) (w 0x9842b08118887b 0xc644888b31070a 0x11342508437087a 0xe6404780e1043e)) (q (w 0x46458f80e08233 0x45c77188ca81c3 0x11a4417873d1a26 0xe6653b868c8233) (w 0x13ac27483e51c35 0x1d0408b8a7a887b 0x390a1ccc68d0732 0xe6427584e907ca)))) (q (q (q (w 0x113425081190006 0x10b45eb82e108e2 0x384234808f0b1a 0x233c4124119843e) (w 0x113425087d9141e 0x16342168bd705c2 0x1c6c39d8173011e 0x11a408c881f08e2)) (q (w 0x8321ccc21f01c2 0x37dc18b8e1f056e 0x10b45eb81190732 0x3842c6821f08d2) (w 0x13943444119811e 0xb8418c848b0fba 0x24441fc828b0756 0x256c4b0883b0e3e))) (q (q (w 0x464598882d1042 0x11c4234808f0942 0x23e10f80e108da 0xd9c6a38e8309ad) (w 0x251475b40e186ca 0x23e21b82c5011e 0x1b8c54084ff0385 0x3a7c57886d707f2)) (q (w 0x1cc43dd87cb05ee 0x368208cc7c90fa2 0x367c7658e1d1d2e 0x294c199864f1202) (w 0x16a46d9421f9266 0x128410f89331602 0x39d407686ea843f 0x87c1ccc247179e))))))))) (q (q (q (q (q (q (q (q (w 0x1284047811909be 0x3aec372421f89b6 0x143e0b881750e16 0x1a7409989ed1d21) (w 0x3a2a287c50f0e12 0x143c075816b010a 0xe64499854d979e 0x12840478119043e)) (q (w 0x305417b863a843f 0x3a9470588d10d76 0x59c76381110266 0x11ac06d89171152) (w 0x46410f84a109b6 0x2a9208cc4a1011e 0x4642138a1708c2 0x34ec148411989b6))) (q (q (w 0x1b8432a84db18ae 0x20ac39d82f7078a 0x87e41284a10fb2 0x22a406d898102cd) (w 0x87c0b881750e36 0x1f6439d808f0f86 0x16746dd41198232 0x87e08c808f0f9e)) (q (w 0xa4622185211845 0x310a1ccc42708c2 0x1b5c0c889b105c2 0x28c422586e301d6) (w 0x2f3c54084ff0a42 0x15040ec8c16878b 0xb844cc89e9067e 0xfe42458af10d0a)))) (q (q (q (w 0x38742a383ab078a 0x11ac2508d9f15de 0x136c3618399188a 0x367210fc119043e) (w 0x46608c821f0b3a 0x1ada10fc3e91d29 0x30a432643998d02 0x248c63843c580fa)) (q (w 0x34ea2c2c43701da 0x11a450545f59182 0x136c08c8469188a 0x18161d58e788233) (w 0x1bc232dc0df164d 0x1dba302c7df0c0a 0x195c1bd46819116 0x11241fc8af886f7))) (q (q (w 0x1b0e2268657888e 0x1bae0db80ef13e1 0x113c02c81250319 0x48445548c199be) (w 0x176c114850a92f7 0x258c4cc86d70386 0x122c17a8685118a 0x8a62a383ab15e2)) (q (w 0x132c2678cc715a9 0x1b5c2e0812685eb 0x1acc37188b70d7a 0x70a093c3e50a8e) (w 0xbd43e281271b72 0x1f2c3e7822907f2 0x1f1c3e487d10f76 0x26640e141278942))))) (q (q (q (q (w 0xeac2458e1d0d0a 0x128427f8d9f1d96 0x8a4422450b87f2 0x8a641d87dd107e) (w 0xdf422480ed0a15 0x14346638b4b05ea 0x24cc5298d0085eb 0xb4402f810f00f2)) (q (w 0x2ec4170815302a2 0x4a40dc819f1926 0x9fc0d58baf0056 0xe741cf8d410a52) (w 0x132c00184fb18ba 0x2d2c1be844905ea 0x12846cf8229198e 0x132c17a8a8107f2))) (q (q (w 0x28442f288c08057 0xbd401581518dd6 0x54e09281908057 0xb7c114cac902d1) (w 0x15dc551814f0616 0x23c08c81270522 0xa464bd848684ff 0xac778827f085a)) (q (w 0x23c08c83b5024e 0xb46334870a84ff 0x24cc4ea8e4b02fe 0xbd64bd8b45126a) (w 0xbd2285c3e51095 0x2a0420881510522 0xac778827f142e 0x46404784a1024e)))) (q (q (q (w 0x14cc5b2402b876a 0x2b5469f85711696 0x132c26784690c46 0x28fc19689b8824f) (w 0x1acc37188b70d7a 0x25e44d8415187ca 0x20dc41788310386 0x4940c682d884ff)) (q (w 0x5444c642919116 0xc0e1822307ca 0x1f443dd87cb0f8a 0x4a472441518f92) (w 0x4945c842f58322 0x4a40a9412585ea 0xf741d5850a82a7 0x7cc09242f587be))) (q (q (w 0x14345a783d108e2 0xcb6075844a824b 0x54455281250702 0x464015812709fe) (w 0x2a8a092c4a1011e 0x13fc0a881250aee 0x23c08c802b024e 0x3bec3f041258942)) (q (w 0x1a341988c970fbe 0xbd433b89410caa 0x110c2e983770516 0xb7c6a085770ae6) (w 0x64403c8ac90cd2 0x13fc13f874d02d2 0x23c0a885350006 0x38521dac4a109fe)))))) (q (q (q (q (q (w 0x1f7a285c24719ee 0x34a41d582770662 0x18d44a0821507b6 0x13a434b868d0caa) (w 0x1e43348d410c2e 0xb845e781690322 0xb841da844d04fe 0x33342858003029e)) (q (w 0x544092830b060e 0x23c08c812709fe 0x5a213fc02b0942 0x143b785771646) (w 0x544092814f04fe 0x49c04784a109fe 0x292a092c1190056 0x364c35e8a0908e2))) (q (q (w 0x88c1f285471372 0x1f2c3e280030756 0x5463e487d10f76 0xa4213fc5f51361) (w 0x35440a841298252 0x9fa148c4a1024e 0x20bc3ed88311dee 0x238430243b5906e)) (q (w 0x3bec3f345c189da 0x17047258e1b0c42 0x19a46a083b50c2e 0x5a456482df1116) (w 0xc2c170800312f6 0x2ebc29a8528876b 0xed400283810012 0xdc4148814f0616)))) (q (q (q (w 0x12840938151173a 0x22dc2ef8c968523 0x85431786331202 0x14d42c185290356) (w 0x19a400785791a82 0x1a0403c84411576 0xc5ce816902ce 0x14d40da8528876b)) (q (w 0xc2c1da83810012 0xa446a882e1029e 0x135c1b88151173a 0xac0938125142e) (w 0xae08c808f0942 0x1bac46189230d01 0x2f1a092c7c31b3a 0x207c3c68d9312f6))) (q (q (w 0x20942a38125024e 0x20ac3e187d91046 0x46404784a10056 0x79c6fa89e88057) (w 0x4a434082dd12fe 0x3222092c303067e 0x331c43f84fb12d6 0x4a60e684cf0996)) (q (w 0xe040948ec90f5d 0xc0c1a0833f024a 0x383a092c2611c1e 0x25dc3e280030152) (w 0x464015808f024a 0x2acc4a08b6a8153 0x7344dc8c050d7a 0x359c1a0833f0432))))) (q (q (q (q (w 0x38e45ee412587ca 0xb8418a898d180a 0xf940018d67024a 0x1f443e587c50756) (w 0x49c25089770f92 0x4944bb87c2824b 0x464047802b0152 0x2a60908afe8057)) (q (w 0x4660bf828d1b35 0x10cc0f98a1b19f9 0x275c5624125884e 0x224470641279b36) (w 0xac3e384d30f3e 0xa342724129811e 0x2f5c388869705c2 0x1134216847109d6))) (q (q (w 0x1f1439881790942 0xa2c16387ca82a3 0x1cc40bc81511232 0x1eec3e2879f0942) (w 0x2d3c59a41518b1a 0xa4626a8b3103e7 0xac707858d02a2 0x54604781290f8e)) (q (w 0x1ba2163c08f1c1d 0x28a1dac5cd0a2a 0xf4403c8e2f1bde 0x2d3c4348a2f1716) (w 0x128400183b5089a 0x1f0c3e483ab0f8e 0xac3e5858d1bee 0xb1c2c68291011e)))) (q (q (q (w 0x1f143e3802b02a2 0x46a094c08f0252 0x19542a78b450a1e 0x88c08dc48b0d12) (w 0x213c3f288550756 0xfe420885a91052 0x3b2446d84d315aa 0xc26484cd0942)) (q (w 0x46a0a8c02b0252 0x88c56a83f90822 0x1ecc1d588db09a6 0x1ea43d787b10f42) (w 0x4a4250800302a2 0x46e01584c9099a 0x290c5c280db09cd 0xf94226842d090e))) (q (q (w 0x387430389d50756 0x12846ce89351d96 0x20c208dc11b09e2 0x46a0a8c74302f2) (w 0x46e094802b1a16 0xc146288a6d1921 0xb1c2ca89e8858f 0x16d468b42c7860a)) (q (w 0x7ec29b83811646 0x1e5436882b50332 0x245c1a0833f1886 0x46c18282c71152) (w 0x27a2163c02b0252 0xda42a783b593ba 0x24441b489c50cb2 0x4a416384f1060a))))))) (q (q (q (q (q (q (w 0x46c4bb802b0236 0x11a4448411b8252 0x4962168124858f 0x2840418085032d) (w 0x3334688823103a6 0x17043ec44e58a2a 0x35046958617141e 0x392c1e2896c89cf)) (q (w 0x20c437d8bf91a26 0x1134273882f0fb6 0x139468885cd0516 0xf16001858d0a2a) (w 0x2f644ec8abb02cd 0x128467983c50af2 0x2f5c186830905c2 0x13641e883c90b1a))) (q (q (w 0x46c1638129024a 0x333472841258056 0x109c5eb830d078b 0x246450d82b313fa) (w 0xb1c09284711a7e 0xac08d858d0252 0x49418286b0824b 0xac08d858d0252)) (q (w 0xc3c48881f2824b 0x244459884d50b1a 0x4a408d8125061e 0xfe41cc411b8056) (w 0x1c4414c8ad50006 0x1f3c3dd83ab1d7e 0x153a092c7cb0f92 0x239c46d81250f8e)))) (q (q (q (w 0x1f1c25084cd0992 0xddc1fc8a7e824b 0x292c433848b085a 0x28fc3468941118a) (w 0x5e41d584a10f96 0x49427887bb0f8a 0x1f0c08d802b0e62 0x2822092c08f0f92)) (q (w 0x1a34276837d154e 0xe52094c3e51496 0x4a423787111412 0x1f143dd87cf0f96) (w 0x134459887c90756 0x12843e387c3024a 0x49608d802b011e 0x4a6227805919bd))) (q (q (w 0x46c09286eb0b09 0x396c2908636824b 0x46c0928007001a 0x34ea092c11b04c2) (w 0x1a5c17081f38caa 0x10b42758bd70f96 0x12840018899089a 0x5e401581250b1a)) (q (w 0x23c3dd87c50e62 0xa440158125058e 0x1f1c01581250b1a 0x142c6664291811e) (w 0x6440948309061a 0x352c2088bf50dd6 0xa9400142b38b1a 0x2a7426987c5058f))))) (q (q (q (q (w 0x163415987c70522 0x23c015811b024a 0x5450f8eec8057 0xd541a9800b0022) (w 0x3842bc858d100e 0xac1aa83530f7e 0x3a3c223402b811e 0x16a42d68858811f)) (q (w 0x2d2c6638b4081c3 0x49615883868237 0x3932148c35511a9 0x36943e842418482) (w 0x45c46542b39d86 0x15740fc807a870f 0x14ec42643958abe 0x13663b580028733))) (q (q (w 0x2d52272c0251211 0x22a40868b09012e 0x25e15c847101b6 0x32c2273c47114ca) (w 0x2cfa278c4f7084e 0x13ec46d850b8976 0x143e401884309ee 0x59c05f80530d15)) (q (w 0x36c597854f82d6 0x3842c58471168a 0x14ac58983308b0b 0x88c2e885cd0516) (w 0x46e25e811a8b6b 0x5aa2e0c8031086 0x32f43e645db81ca 0x19a409988270e8a)))) (q (q (q (w 0x3ac072868b026a 0x162c426816b02d2 0xa26cc07909b2 0x109c57945f580fa) (w 0x13ec27b8c5d16ae 0x11a42fa87030a1e 0x200c42184d91066 0x3aaa26cc58b01c2)) (q (w 0x24fc0b5816901d6 0x1a2c09a88a68beb 0x18162fa893f0942 0x140c303cccb10d9) (w 0x1e6422684691066 0x18141c08ec7004e 0x162c2fa80e10112 0x2e9c042868a8c0b))) (q (q (w 0x24fc2fa86050e06 0x11a427b46058b16 0x209c25488330c47 0x3842c584a10c0a) (w 0x8b4041809c8c0b 0x3946f6868b00ce 0xfcc4f38045024a 0x2d145328b4106ea)) (q (w 0x210c23489f309f6 0x162c2c282731006 0xeac426463781c2 0x1a344a083db0d63) (w 0x18dc41983e5147e 0x1ba630284d9104e 0x29b43ca85c70a51 0x316a2e3c341067e)))))) (q (q (q (q (q (w 0x1f346f688890432 0x210c1898305062e 0x216c2e380e104e6 0xf741bb87991dae) (w 0x18d44a089631202 0x1a5c34686910d1e 0x181426c83e5147e 0x1ba442685030bea)) (q (w 0x171e07082730b16 0x143c27b839b13a5 0x20cc23485f589f6 0x200c42186e90b8e) (w 0x39222e3c0e10b16 0x39e2302c123127e 0x18dc41984a70d62 0xd041018605104e))) (q (q (w 0x2acc18a87990e06 0x210c42d8cbb1bda 0x359c2c5858504e6 0x181607085c70e8a) (w 0x30644138ec50f99 0x7ec3cc8cd717a6 0x8646f68e2f0406 0x29244268341056e)) (q (w 0x1d146b386050632 0x136413988430b8e 0x2f84001420381c2 0x161439282030fc6) (w 0x4d41d38c1e8b8f 0x110c05d8b450d16 0x162c22683770892 0x194c45b84ef147e)))) (q (q (q (w 0x19344a083db07ba 0x2d8a302c4d90b8e 0x27b43818d570a56 0x140c05d868b026a) (w 0x11a45a284430892 0xf741bb86051066 0x1f8c26c858b01c2 0x258c32689410406)) (q (w 0x13ea302c5c70ca2 0xf9441986b188d2 0x1446ae46e987c2 0x2c5404189ed0432) (w 0x39429585350d16 0x143c27b89e716ae 0xa34374884309f6 0x161439282030fc6))) (q (q (w 0x162c0708469168a 0x17341bb8b7a8a1f 0x250429583dd09ea 0x1b64115864d162a) (w 0x210c234850f0e06 0x80c3f1828d09b2 0x1ba430285850e4a 0x216a27ac0e10b16)) (q (w 0x129c2268a5d16de 0xf7451f84ef06ee 0x19343298941116e 0x1ba4302882709b2) (w 0x13d441980e10b16 0x117411385508a1f 0x2c541d584a70946 0xf6c5228a3f09de))))) (q (q (q (q (w 0x25044b188b70a56 0x193432886530a1e 0xa3426c88010b8e 0x161439282030fc6) (w 0x162c3748605104e 0x80e27a883301c2 0x1d1423485c109ed 0x89e0bf81711066)) (q (w 0x210c23485f50c6d 0x80c11387e31006 0x3842c585850e4a 0x38e45598dec8947) (w 0x5cc38187451ace 0x1f8c251883302fa 0x3844218203044e 0x162c2c2872504e6))) (q (q (w 0x34ec00140e190a6 0xd0c10086288407 0x89e1538a050cfa 0xa9c6c683051c0d) (w 0xcdc3b58b0a8947 0x13c422344d98f32 0x1ed4421846901da 0x8ac26c44f181c2)) (q (w 0x1f8c429808907d2 0x1ed42ea828b18d2 0x31041c144d981c2 0x5ec26c43838cb2) (w 0x13c41bb83830e06 0xab43928c690fc6 0xe0e07087b50baa 0x21c42818e7d0429)))) (q (q (q (w 0x5ec4b6807d0c9a 0x13dc46d8b5689b3 0x88c26c87030cb2 0xab439283830f32) (w 0x31a42ea87e30516 0x1ed442988031086 0xbdc2da438381c2 0x2a7442d87450fc6)) (q (w 0x1e641f088db1696 0x210c27d84f7120e 0x3843da88531006 0x361a1c1c3830a66) (w 0x1ed40ea8287036e 0x341226cc38301c2 0x59c0b584f180a6 0x280449e44f5854e))) (q (q (w 0x18a43b588db0aa6 0x6ac0d9879914de 0x272423c82870b9e 0x8ac26c8cb71086) (w 0x13d43f1817b10a6 0x1c0c40180e10f6a 0x13661c1847d0e4a 0x1dac109839907b5)) (q (w 0x258c2ae80030733 0x193432888711282 0x5ec26c828b066e 0x214c3818cd70456) (w 0x1f8c1c1847d0e4a 0x200c07087b509ea 0x31b40d5893c89b3 0x216c0b8868b05ee)))))))) (q (q (q (q (q (q (w 0x1d1403c80830446 0x2b1c0b58799148e 0x1f8c26c8c4107de 0x11f44e4872509ea) (w 0x1ed440188430706 0x21321c1c85301c2 0x193431f82cd03be 0x1f344a887991a76)) (q (w 0x1d14088813302e2 0x1a2c429866913da 0x36439280e901c6 0x157226cc0e10f6a) (w 0x21c44a089630732 0x8ac66b864d0ca2 0xb5c72443998e06 0x4cc5bf8055009e))) (q (q (w 0x2d7417b87cd0e8a 0x3a4071868b01b2 0xf2c2f642d785c2 0x31bc675837511b6) (w 0x283429444f5948e 0x216a287c53516e6 0xa2c17082d709ea 0x210c1cc83371a76)) (q (w 0x5ec429822b1006 0x36439284d90e06 0xc07087b50706 0x32641f789de85af) (w 0x9bc18984d998b2 0x27b41138ba700a2 0x19f41a184a30cd2 0x1a2c16b87e3054e)))) (q (q (q (w 0xe0c07480e301b2 0x3843da88031086 0x214c1cc8002844f 0x1ed411382610fc6) (w 0x23c27b42d781c2 0x2b4c49e408f88d6 0x9843f181ab0f32 0x315407087b501da)) (q (w 0x31b46d84383844e 0xcdc1c182d70733 0x3b404787250532 0x1ed462a82610fc6) (w 0xb5e113885901c2 0x1c0c3a2811d1875 0x5ec0b8816b02ce 0x1f8c047872505ae))) (q (q (w 0x3843da80ed04c2 0x214a047c22718aa 0x1ed413087e30456 0x397a16bc22701c2) (w 0x1c0c62083990a9e 0x3843da80ed05ae 0x254216bc22718aa 0xe0e6d88ca1179e)) (q (w 0x24221ccc0071c01 0xe643458e6f026e 0x16dc0b5816700a6 0xb5c047838301da) (w 0x89c62a82610fc6 0x1f8a047c0e10f6a 0x3843da82a50446 0x13b2113c08f1066))))) (q (q (q (q (w 0x1f8a152c3e3094a 0x20cc07087b5058e 0x22dc32242d7811e 0x1664628438389d6) (w 0x5fc06c87248733 0x23c41980e10f6a 0x3643da44a385ae 0x7e429f44a581c2)) (q (w 0x28ec27ac257052a 0x18d44b18337066a 0x13bc34b86910caa 0x31dc429822707ca) (w 0x129439280ed1032 0x1ed43ba884103b2 0xb5c047883301c2 0xcd2252c4a30f32))) (q (q (w 0x195431a833709ea 0x23c612883289eb 0x13d627a8a3a8aa3 0xb8416b8c0b12a1) (w 0xd403180908aa7 0x21b41f6807b06ba 0x5541388d30806b 0x1c0c0328e4902b6)) (q (w 0x154c09f811f006a 0x13d40f881950c12 0xa2c12b829505c2 0x18344b18337066a) (w 0x154434b86910caa 0x20cc3ba8841044e 0x1294251879905ae 0x1a2c023872518aa)))) (q (q (q (w 0x31dc2d380e301d2 0x36404780ed1032 0xd642980e10f6a 0x218a031c1bd0421) (w 0x17a2048c1df16ba 0x12c2a3885b0906 0x1e64113808f058a 0x2443e689e30a8a)) (q (w 0x18f421b829b01e6 0xd7431385b10d72 0x17dc2fe8615070a 0xb840fc853f072a) (w 0x15741458257038a 0x18d44b18337066a 0x14ac34b86910caa 0x1dd4420879d09de))) (q (q (w 0x23c41980e10f6a 0x214c113803505ae 0x1ea025c8590f32 0x18c29f407b838a) (w 0x20cc1f2804a8123 0x20cc7118853011e 0x1e6442982d7011e 0x23c71388328097)) (q (w 0x12c429879905ae 0x2d142a78446832b 0x6f6025844d006a 0xab46828a931959) (w 0x200c0de881918ee 0xd404780e10f6a 0x12e0ca88590096 0x65632a86351b51)))))) (q (q (q (q (w 0x32b408e8c8f0d15 0x1c943a287031baa 0x12c0bf81790302 0x23c41982d7006a) (w 0x29a01ac0e10f6a 0x27a025c10910d2 0x255c084408f829a 0x47c0ab40e189ee)) (q (w 0xb842f7414d80ca 0x19544b183351476 0x88c27786970d22 0xbdc69d41bd87ca) (w 0x89e2eb859c83e3 0xb7a138c1370939 0x143a14dc245016e 0x3943ab42d78366))) (q (q (w 0x99c2f5435d81d6 0x80410380a6872b 0x120e1d5884e840f 0x2da2251c2150005) (w 0x294c4c844a5982e 0x14fe25d8ace89eb 0x2fba2a7cc5d09f1 0x134427b45518542)) (q (w 0x161632c8a5e8aa7 0x1faa2cec4a11619 0x83c00145b59cc6 0x4400a80168b6f) (w 0x171e0998cf88b83 0x175e00380e9168d 0x16662cc8c170ba1 0x20322f7c2231629)))) (q (q (q (w 0x200a2fac8270b56 0x17522fec7eb0b56 0x1f5a302c2871572 0xc1e17f8307133a) (w 0x5bc3eb8b8f0e31 0x245c458460982ea 0x22c2306cc8f0cd2 0x185648b8c8f1d76)) (q (w 0x1362163c2c70041 0x9bc4f68051174e 0xa9c65488d71162 0x9841138c410cfa) (w 0x76c17182c7101e 0x76e40987eb0042 0x3864502895f1215 0x358419f42c783b6))) (q (q (w 0xb1c0ed82e385fe 0x316c163888489b3 0x386426c890b045e 0x185438c41db83b6) (w 0x76c3eb807f02e2 0x2fa44e48884858f 0x27b45fe8ac71aa6 0x76c03f88130fd6)) (w 0x1fc09082c70e72 0x1366163873903b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,91284746309640615218200616),(16,117660227911766),(17,109962371203209),(21,133605495619799),(25,82209907429036953385967623),(26,1982578),(31,7822338328240803946633),(37,37887480772766443021092091777892057224),(38,55497419007053436558229601451265015874),(48,6936768500368373817357),(49,11142090152090762821673),(53,66498041301226114029617291),(58,66498447197157976588845200),(61,36271648728984866989113378),(63,117660630597718),(69,133056477839526),(71,66800826086393288456257672),(72,50180385222982426264936842372453842978),(75,1121514517668626585),(76,114910240563337),(84,968376734759108743),(86,36272091640008665855344691),(87,65289816507438526236926088),(100,869294244422115472),(112,68010047157495888950247560),(140,34155733486830477375823897),(141,73148424815414103248486557),(146,1121515068766822581),(147,5050854815561970706672098897944608),(148,1094478076094898315),(160,703177750965524787600633831443),(161,212523165492200682788326650029407069528578917757329434),(166,990878239617589387),(168,1008892085954682913),(169,1022419930287661190),(195,8965991419317903925386),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,155186539079191546771280519075977541050402),(202,1072111387911702669827462397966),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,1324087979945549830),(220,100066833784966),(222,5132053810958133362695615044509728),(225,13356005721448725102683),(229,1116971880478531599),(234,15638143161),(235,128103306305670),(237,117660697370710),(240,63145348291007673556275872826944610333),(241,163425616307353245215308726278),(242,309519165923789298674753200160),(244,11544125578),(245,12483649674),(248,96718677764131256539545629),(249,15975389310328519385120),(250,819741454247182390),(257,1441214007528095776),(259,936852637952909448),(262,1139547611231355049),(270,963853890657984601),(271,37783101309053562094067729),(275,1135030814108999833),(276,11544125594),(280,105565532856492),(282,12886352016),(283,136904768684149),(285,11585118260682304167978),(286,11585037196439035723823),(288,73449032767664997121982584),(294,837769598330101906),(295,1089971177462849682),(296,1094495120403849351),(297,52174511276858908223245567086349860904),(298,309519165923789306921090285597),(300,15938423776683032313870),(301,114859759342597481028821024),(302,626472924476817990714052501698),(304,16644579511),(305,66497856869826268782346380),(312,120960977551547),(316,11584821020907001929754),(319,309519165923766780676683456544),(327,792356585258722879859044245536),(328,16376553667),(329,67132504457827065467285634022837059613),(331,15369650290),(333,842273747041968275),(338,1585320401255899168),(345,104581381537565557044248668),(355,963850040621932573),(360,5792962266562240233496),(363,9187496479883168915590),(369,963876435680215221),(373,102266997989527),(374,9187577560621595115719),(376,123617277192009961460531234),(377,103366643826860),(378,1504255607963172878),(382,2515266397298923014271456770277404),(387,64684505060915164949520401),(401,1135012671898730652),(402,1121502422369714342),(403,12766110719910909493274),(406,118211594469511),(413,554653357963687748722053480495),(430,968379483135492160),(431,2974049),(432,14499591248083033849922),(444,9003105606939157643476),(445,1751947538879537158),(447,972895730502393991),(449,30409133005208674505372812331022811162),(451,27808651491857247890653213),(458,1139544860908789941),(459,1094502817254269082),(460,1139547607540342956),(461,1135044011537080521),(466,118207634554904),(468,247615514018863101733507317766),(470,19647221496230696194383889),(471,76473745596115677668245698),(472,10884056434532260864010),(473,990912328303599755),(474,9150454358654328176784),(475,120410617364618),(476,14631395466),(478,7896048723000072126550),(479,4612122915974116999197),(481,9187573047126564462797),(482,76473745663674068514472104),(501,103916131229862),(506,15034097808),(507,7969898747490334834833),(510,7017998479299053705291418459914246),(513,12470512451469814947858),(517,76473524235186243129000075),(522,981902380739747986),(523,1089988771796639890),(524,1089990970819895442),(525,1139531665762648237),(527,118209782194321),(529,4612122915974116933661),(541,869297544769151130),(542,12987372602589373497432),(551,1094478076094898330),(552,63475689917244338323857497),(554,1117015863091470423),(555,237499880882190),(557,12323893262000872570952),(559,1117015867252736089),(570,8412728728487013326993),(571,972895729294393494),(575,990898032504709268),(577,136347495653451),(586,133055739748507),(587,120960977617035),(593,166029477330958),(594,8929070911222122463402),(608,8412710713539151020189),(610,869293696008462448),(617,76472970819354333613318338),(620,1013427573634023457),(621,1135030266232520860),(622,1089951383434608727),(626,1089990971020664967),(627,136903627645081),(632,873799495061823631),(634,1116998272919207993),(640,23757471843),(641,1982691),(642,4206303533759142887458),(645,76473487328188397346496713),(647,75263971163202919756775558),(662,9335169527061367455961),(663,10537345171),(664,1621361843598065704),(667,136355079848104),(671,76473487328187297767784652),(677,1360122824748253201),(678,7932942210597533524001),(679,8412728728488221622417),(680,9187352347652528423050),(681,139103322177693),(682,16913375404),(683,32340979549718945017839630),(684,1121514516997619865),(690,4612203982417885093917),(692,1121530463204868153),(695,139104597278924),(706,9335079445721628819601),(707,106390084321065885076029457),(708,94907429095762128271794218),(709,16242098231),(716,9335174016364055011498),(717,1094495120403906699),(718,1558366974286454810),(719,1117027414004367540),(720,9298262516566905512115),(721,1135043461982617780),(728,1751966233395904566),(730,14497112150),(731,3288686607),(734,36574175444396339576037408),(735,73753441132027985081565330),(736,107212048482320),(737,13355929156955450859567),(739,9335079424828693086347),(741,13355929156955920621615),(747,1089973376687325319),(749,14429610126),(754,136355885326525),(759,34155991687204313848209440),(761,1261583),(762,133055538446426),(763,14315123789751604543522),(764,221199),(765,212947450041573385342862573574),(766,16242098371),(767,3023169),(768,1932159145617358880),(769,3547451),(770,75264192524140601371189414),(771,4584314844855425441466253473742865),(772,64684468140353189407072273),(773,3481873),(774,7896048722999937998934),(775,3547417),(776,3416349),(777,3547421),(779,9664471121),(780,1837534626315943990),(781,3187043),(782,10336018579),(783,626472924476817976968210743453),(784,1008911879848673313),(785,136904298954967),(786,3350823),(789,11806425149670160793647),(790,19647258394225192691089440),(792,3481903),(794,3547439),(796,136355079921832),(797,37783101309053563839152154),(799,3383611),(800,2580783),(802,1059731987518848873676346228762),(803,309519165923766777377276010522),(804,1099011914909573335),(805,80273610948675),(810,3547457),(811,65289927034732198289293326),(812,123709555286161),(813,118761685459079),(814,68009751991583457846370444),(815,14942313105852063088706),(816,911199133549191299056666550380),(817,14429913271),(819,3318087),(820,10537279627),(821,4169450593403546238990),(822,3285347),(823,37783101309053013345042446),(825,3481935),(826,3514703),(828,282280555275775397087943393298),(830,136902151209143),(831,8412584596254762442891),(832,8965991420965225054342),(833,3416411),(835,3514715),(841,3023201),(842,599229174639565999459250823302),(844,3285353),(845,80273610948720),(846,702641815480746012),(847,1026942225639629000),(850,76473745618638075261067458),(851,1116972981198831736),(853,134156727500967),(854,136354073329754),(855,3416427),(856,136904298914000),(859,11806425149669892284448),(861,80273610948714),(864,9335079443522806939842),(865,64985297241889630476386318),(868,9334921798839721664636),(869,1121520015294005401),(870,136355885244595),(871,981870488190722141),(872,9334921798841869369497),(873,118211594346631),(874,3394610781114079592462),(877,11585118278274758623261),(879,5387097863744825712655),(881,3383659),(885,1094492919501873287),(894,810742502202146832),(901,684627416971264024),(917,1026919683100868776),(918,2951812344557387202577),(933,1094493471136735379),(934,133605160050835),(936,7121294494496553648182),(937,837749804301860922),(938,74961665939336815505268768),(939,864771402066083904),(941,12766128789284396204058),(942,7896026202252887867535),(944,7896048721899956518998),(945,981864992377716826),(947,1008886590141939808),(951,102816283836554),(953,14161502355),(955,109412398870107955571154991),(957,34156139261156903793066016),(959,1135006073687965820),(961,851282596369686674),(964,4169450606599229603872),(967,12987052816778589241376),(968,7379494858986439647366),(969,1089990971155439762),(971,136905573720233),(973,76472970675220451356410024),(974,34155991763778153507848224),(992,136352327458880),(1032,76169411027718040785748122),(1037,100065222516752),(1071,1094495120471548102),(1072,1008885488952279089),(1074,105562780868657),(1075,1504264404458881094),(1076,1026942225639678146),(1077,1139544312226996437),(1079,8412692696941886718105),(1080,3383599),(1081,11585361481450796834863),(1082,1094495670428688586),(1083,8412728728488691384474),(1084,1794195),(1085,864776897878794299),(1086,12987016787981636935697),(1088,8929210537651897254026),(1089,16644489303),(1090,16644751542),(1091,92919940644918),(1092,11142315338119512449038),(1093,8965991420966902775942),(1094,118209782169742),(1095,37781330205429361757511722),(1097,1022604971449958754996294475818),(1098,118211527385238),(1099,986407080079843475),(1101,139104596893867),(1102,2170378777931900061016850704842769),(1103,1121523864993988761),(1104,1139547611231568050),(1105,8412683683694915371161),(1106,123709018415257),(1107,8117553765422657036422),(1108,14429659278),(1109,14429667481),(1110,1508759207657734176),(1111,84672663699510),(1112,963850593868234838),(1113,12282183827),(1114,968384431072116872),(1115,3514721),(1116,2892097),(1117,309514329630138468605683433504),(1118,29319845686888028321480733),(1119,2951812344557387202574),(1122,3383643),(1123,34156102444244795526479898),(1124,9335043399328464011404),(1126,3416379),(1127,7583834161),(1128,1134987379708313724),(1129,837755852756664378),(1131,9298028310144627409052),(1132,1072111691360620170398830813226),(1133,9335079445721964413122),(1134,614074478963793655494406004762),(1135,139102986444973),(1137,9335079445721830146202),(1138,34154552733070276633559054),(1140,64080595611984007657504902),(1141,14765744323),(1142,27808651491859996669722653),(1143,16980418780),(1144,138555109851260),(1145,117660630564928),(1146,819735405792378934),(1147,869295343665315976),(1148,123708548259985),(1149,138552827887740),(1150,1117027414004408500),(1151,1008911879848984609),(1152,3416445),(1153,1121530462063755417),(1154,136354475982944),(1157,963869287847886934),(1158,1121502422705299632),(1159,869296994879168658),(1160,16980418748),(1161,136353804664890),(1162,123709622239385),(1163,12550611091),(1164,1139547611231617208),(1165,1013427026764472460),(1166,133606032556210),(1167,16309330098),(1168,1139516821147631770),(1169,8966085996559346000006),(1170,12550815883),(1171,2892079),(1172,1589797059895279630),(1173,7084198295981418356761),(1174,7932924192900087103622),(1175,102814740168794),(1176,14430003350),(1177,136352328237120),(1178,136354475720800),(1179,123157516910679),(1180,12987070831177367224352),(1181,1139547611231699122),(1182,19647258394225192422604814),(1183,14698602643),(1184,3383631),(1185,2892111),(1186,13087727702),(1187,1139547611231748312),(1188,8154433764214355206280),(1189,1013416031312617608),(1190,10537320587),(1191,1134992872366907451),(1193,118211594076295),(1194,76473745596118427588305090),(1196,8080597228530393317516),(1197,16309330130),(1198,972895731307430035),(1200,16711983288),(1201,3481969),(1202,1139513522008572042),(1203,1135030266030686301),(1204,94905289007684416478355482),(1205,1116994424628682904),(1207,34156139382775536758947882),(1208,2974017),(1209,1116998273120780461),(1210,118761685803158),(1211,106665581437085),(1212,3121515),(1213,118210050629785),(1214,32342344757422825721176078),(1215,102816753819802),(1217,11142315338119445266446),(1218,55617118538808251510825103),(1219,828755250638954631),(1220,55616786497414924738887814),(1221,19647258394225192691040270),(1222,37783101309053563100954672),(1223,1008926723457204320),(1225,1116994970223206443),(1226,120960977617083),(1227,990912328974688403),(1228,3481963),(1229,32644945066126123295170586),(1231,139102985756733),(1232,309519165923712734181814820878),(1233,1135026963334570077),(1234,14698438810),(1235,123154966773809),(1236,1139544860908855483),(1237,1657454966879428688),(1238,9664208945),(1239,79169199677487),(1240,14020088508102268911676),(1241,102816283836459),(1242,1026919682631098536),(1243,1094495120404332698),(1244,13577366650333239574576),(1245,68917073748282960992985282),(1246,7084252354570109820987),(1247,118211594215559),(1248,8412710711340798935190),(1249,9039931536143424225474),(1250,8412728726839155589314),(1251,8043730777923791315082),(1252,9187505493132019597506),(1253,100616455241779),(1254,1116998273120706712),(1255,7084387452663326171179),(1256,138546787344459),(1257,8412728729038447247554),(1259,136903694032953),(1261,12953493680),(1263,62871522186868501603516555),(1264,3122240455364105195389349438561857214248787978),(1266,66801195268999683409158331),(1267,8412728725739240865937),(1268,9150454358654328406168),(1269,9298280542513307254996),(1270,10335953035),(1271,8117436682278578323596),(1272,1094477526070509718),(1273,15101264077),(1274,1117016417008984216),(1275,1204366),(1276,1094477526070542490),(1277,869297544030929050),(1279,15101296841),(1281,14020088509751939129436),(1282,106115154387089),(1284,7084387477404552478753),(1288,1099011914909311159),(1289,1139516821147566234),(1290,80823769489546),(1291,133605831188693),(1292,9187505493132220924098),(1293,136905573990569),(1294,120410617782426),(1295,1094498968359362743),(1296,123709823754385),(1297,1121520016703504534),(1298,139104597278893),(1299,120960977617100),(1300,11806479192865420607517),(1301,120960977576075),(1302,120409141239986),(1303,4169401060405654667278),(1304,13356005721448725102666),(1305,8412728726838417309849),(1307,12765709902292852490266),(1308,29319845736440270149648410),(1309,13577312604388260847663),(1310,14698127502),(1311,1585329197751697440),(1312,84672462856331),(1313,3579064711052293357600),(1315,9335174022963675136194),(1316,139101174431901),(1318,100616656593031),(1319,106115422945437),(1320,963869287847886963),(1322,118761685926023),(1323,8966135553199758000274),(1324,1139544311153000629),(1325,2974031),(1326,8929206035155875692742),(1328,1121523865061089449),(1329,1121520017039089872),(1330,136903694753961),(1332,1032515441575152628765896966170),(1334,139104597016753),(1336,12952510513),(1337,14020088512500382269497),(1338,8966135536155247419546),(1340,1139547611231781084),(1342,1121529911972389045),(1345,1139544311488749772),(1346,1139544312227045589),(1347,76171514204247570341306537),(1348,1558330689396105298),(1349,15101239504),(1350,106115422896285),(1351,76473561164708137047490754),(1352,1418702609883824188),(1355,1657386792527601681),(1356,12323397936965328486480),(1359,136905574080728),(1360,14056981996249688064074),(1361,103366643826845),(1364,7895913608963064643670),(1365,4612172457219889520669),(1367,120956816359563),(1368,124806851911818),(1369,106114483200145),(1370,5111627788824797183853636775968800),(1371,34156139193600159798001681),(1373,119861331779735),(1374,133603012305043),(1375,12282175630),(1376,8117522241875204046988),(1377,1657386792259428400),(1378,4169432588352093552672),(1379,123708816728209),(1381,9335119967121279770802),(1382,9335043405927614472370),(1384,4612172466017123393565),(1385,1228815),(1387,139103322112205),(1388,1558330689328922698),(1389,9298140903431966556219),(1392,1139540462862344379),(1393,1135043461982617789),(1394,12765561280206010277917),(1395,136904298832025),(1396,4612208486017445355549),(1397,37783211944482009621430304),(1398,1094477526137757862),(1400,37783101309053563839332412),(1402,1445717609303212064),(1403,1121529912375042229),(1405,1032515441575152628214060523546),(1406,1139544860908806301),(1407,118207835914375),(1409,123709354041488),(1410,10067517575),(1411,1121530462734844057),(1412,106115221487760),(1414,1558304301117038618),(1415,68917073725759463754014865),(1416,100061665648694),(1418,34155991687204313848217632),(1420,6862837346205176291371),(1421,626472622245345070458755809430),(1422,106115490046105),(1424,66498742345067553988214924),(1425,118211594018951),(1426,1139544311555596466),(1427,118761685434503),(1428,1139544311555612853),(1429,1228827),(1430,309519165923712737481087778833),(1431,118761685926041),(1432,9335079443521531822237),(1433,2744641),(1435,8929066404872709161106),(1436,9187505493132220842129),(1437,101167351947411),(1438,846779546229678251),(1439,1089990971021205705),(1440,1089990971088363721),(1441,136905573728425),(1442,14497276039),(1443,8929061901822569136274),(1444,133053390708871),(1445,8412728729037172129949),(1446,136903627710614),(1447,9187505488733838868674),(1448,118761685704839),(1449,9187505488733100589209),(1450,136902151110809),(1451,76171514204269013838307544),(1452,1121523865061171353),(1453,11806479192865622130720),(1454,11806479192865622065184),(1456,1139547610493149365),(1458,9187523508080217874633),(1459,1139547609687875765),(1462,29319808829428677921341469),(1464,120410617757883),(1465,136903694672041),(1466,11621863147636018077725),(1467,819754099772031030),(1468,9298276039463033053394),(1470,981904030141407378),(1471,12550643854),(1472,1630361895557619754),(1473,1589821252104241226),(1474,29319845736440270149992480),(1475,842273196279382070),(1476,4169401058205691543566),(1478,106114684625049),(1481,106115221594269),(1482,7121294492848293650486),(1483,1121530462734917785),(1484,139102986313901),(1485,6715317473098133643318),(1486,1121529913046163637),(1487,7121294495598012334134),(1488,103366643761299),(1489,66498447057536491931697290),(1490,14698340499),(1491,14698029195),(1492,869296444452053046),(1493,76472970792326687394119834),(1494,1360178899908419598),(1495,7969961822627082592394),(1496,106665245892762),(1497,8412701705241055789210),(1498,19647258443765338347929626),(1499,9298023808193931870364),(1500,981886983818363026),(1501,8265109701964690702432),(1502,968380584526274698),(1503,8966135548799832473746),(1504,1094498968963571890),(1505,1094498968963571893),(1506,73450582456316567458594962),(1508,11806208973588706598929),(1509,73147133372170714242826386),(1510,12214730839),(1511,14429937811),(1512,5608490317826732245016),(1515,76473561110659443088392348),(1517,309519165923789295375412863002),(1518,837748699420827695),(1519,15369437304),(1520,96718234826095207838384153),(1521,4612194984013112664081),(1522,8412701704141543784598),(1523,139102919409821),(1524,100615448510550),(1525,963870386017198219),(1526,824243403734728790),(1527,873799495061749898),(1528,100065759387672),(1529,10067550355),(1530,9335174031210079281335),(1531,1657386792259026961),(1532,1008885488952279121),(1533,8264843975289668640829),(1534,12550643862),(1535,12987070831177165439005),(1536,119861130215514),(1537,1504264404458881038),(1538,837768498281513018),(1539,120409074057386),(1540,14698094739),(1541,103366643761291),(1542,103366643785867),(1543,864790096045736000),(1544,9298276039463032791218),(1545,102814606057614),(1546,864793943195304000),(1549,995415378779332754),(1550,100616455241875),(1552,1008891537675518010),(1554,1585329197751664672),(1555,9150566928848098377817),(1557,309519165923618152542258733070),(1558,1504261105521393734),(1559,1504261105521393678),(1560,14429692051),(1561,1013422628717961364),(1562,968374534997622918),(1563,9187505475537685807239),(1564,71637267540893617756922050),(1565,968374534997680271),(1566,1445717609303179296),(1567,120409141239978),(1568,12282110087),(1570,9298172442927037055132),(1571,6936818046562083356826),(1572,1139547611231781052),(1573,8966104026349072146571),(1574,819734300642893839),(1575,106115422945461),(1576,139104597016748),(1577,6789199049178161004692),(1578,16644980950),(1579,1135028616763613340),(1580,1135030815786868892),(1581,136902151110825),(1582,8412728724089973784721),(1583,1139516821147680944),(1584,1139547610761617589),(1585,9187577554575019221164),(1586,1139544860908757149),(1587,136355079987368),(1589,139101174423733),(1590,12282282131),(1591,14295900304),(1592,6752183951195412414550),(1593,8302021236950171861131),(1594,1008889886528970839),(1596,8929061902373466046630),(1597,9335151503315465371820),(1598,968376736503939206),(1599,136902151209113),(1600,100062068351030),(1601,7121262966551994310710),(1602,8412728727937257545882),(1603,8412728725739174199490),(1604,564568667813847574484555759784),(1605,84122774093878),(1606,1008925627905581208),(1607,10268844167),(1609,9298276039463032750258),(1610,1139516820879220912),(1613,103916131229846),(1614,101167351849095),(1615,309519165923789311319203905565),(1616,12282208403),(1617,13356005721448725102634),(1618,124808999878806),(1619,7084252339176946802713),(1620,12349530259),(1621,10537255051),(1622,12282183833),(1623,114358941212808),(1626,1121523863249158325),(1628,103366643605651),(1629,1135044011536949417),(1630,34156102444244243623182365),(1631,1013428676367556761),(1633,4543799525417410410631884586696721),(1634,1860045476083662862),(1635,68917073748281861346967709),(1636,13577366650333239451665),(1638,124806650757288),(1640,1026919682631073959),(1641,8412526040113757872262),(1642,1135041812513841332),(1644,9150566931049000927325),(1645,37783101309056312685330464),(1646,990912328102273181),(1647,1094478076094898346),(1648,1094477526137757831),(1649,68915671629080378624761991),(1650,9335016377732847435862),(1651,14056981996249687654417),(1652,8929174493463661822102),(1653,136903225057464),(1654,968389380887724179),(1655,968375087236694151),(1656,9298280542513306992820),(1657,134156727574675),(1658,873798944500670602),(1659,1121521114201645228),(1661,1094495120404078731),(1663,12322934006826255736902),(1664,19647258430254539801411598),(1665,810742502202212376),(1666,106664977424522),(1667,98967590600810),(1668,76473745663672971553325268),(1669,139101241565341),(1670,837748699420811279),(1671,11142315338119512449041),(1672,1139547611231748280),(1673,1008926170479853643),(1674,819735405792378995),(1675,1139516821147631786),(1676,837769589873303595),(1677,1116972981198831731),(1678,8264848490437457002592),(1679,67707889381477186628796509),(1680,1008905284121591904),(1681,684626314707345437),(1682,16644980918),(1683,136354475171936),(1684,12323244746403310125070),(1685,702645114417979425),(1687,9150598488137263153296),(1688,75264635291046463315312792),(1689,8966144560948835467414),(1690,1094495120404390089),(1691,8264974609920868843616),(1692,10335936647),(1693,11806425149670160719904),(1694,1621361843598065703),(1695,16711983320),(1696,105562780344367),(1697,96723363592932890121797680),(1698,8302030247994227081244),(1699,138555110088899),(1700,76471716269583697118838918),(1701,1099011913835569335),(1702,106115489964177),(1703,846763051944345693),(1704,106665245892765),(1705,8412728726287990104209),(1706,1163291),(1707,1657386792259166225),(1708,86321931640974),(1709,7896075762190894997590),(1710,53198934853679317580349574),(1711,950361788171845811),(1713,1139547609419489461),(1714,1121529912375124149),(1715,136902151151773),(1716,8412728726289198366865),(1717,1445717610041507888),(1718,9335147005763219062966),(1719,1139547611231649980),(1720,4422095188154644224748008728879250),(1721,1585388572453380128),(1722,12987070839973862924320),(1723,13577348635934797013040),(1724,1585386373430124576),(1725,76472970819354333076275345),(1726,475401619661780331600334422048),(1727,136902151209141),(1728,9187505493131415535773),(1729,14020088509750865256508),(1730,9187505493131415617730),(1731,10067509382),(1732,2398346971401226027025),(1733,7158165463545855164550),(1735,105559626489920),(1736,864770297587687439),(1737,34156139337732941200875552),(1738,4169450606599229636640),(1739,9298140877039728304144),(1740,1134992875521056829),(1741,34155733486830477442932768),(1742,136354073067610),(1743,138555109589116),(1744,136351656935452),(1745,14429905038),(1747,16643866711),(1749,9335043388333347782801),(1750,96723363430780763346690080),(1751,136349106462736),(1752,118209782104209),(1754,6789217056979600720008),(1755,9335043392731394293913),(1759,864776900026572833),(1760,1022417731935420554),(1761,14362214455),(1762,14362787952),(1763,995412625906122888),(1764,1094478076094881946),(1765,84672462856327),(1766,84672664182919),(1767,564566249851460306447029665932),(1768,810742502202245148),(1769,136905573605529),(1770,86321730297995),(1771,98967590600816),(1772,1135026959979126877),(1773,5111711971772919562686222809907348),(1774,71637008782007446792429600),(1775,1121529913448792245),(1776,1121529913113247923),(1777,8043645193034236928064),(1778,117660630065216),(1779,12359881541468409315402),(1781,1026919682966642856),(1783,58337533795946528882434106),(1785,1116994970222714923),(1786,106115288629401),(1787,139104597057717),(1788,8412562077157919391912),(1789,73450656238788712510881960),(1790,981863889644150799),(1791,102262097961003),(1793,139101174407321),(1794,8412728721890614984857),(1795,76171513983568989845381297),(1796,8412544060560386654376),(1797,842258351731556380),(1798,136351924568119),(1800,963869287847886903),(1801,237499880914958),(1804,106115422855313),(1805,864774698855833633),(1806,16644489328),(1807,981883686357368922),(1808,16644751472),(1810,136353804320784),(1813,7895891089862395871265),(1814,54408008319310178454085665),(1815,139101174341777),(1816,986406528176316550),(1817,9298122867041077305433),(1818,12987016787981838319645),(1819,1139544310817661106),(1820,136902151053457),(1821,1116995522328051832),(1822,136353804419100),(1823,76170370100764090078830625),(1824,133605830647955),(1825,702645112270495777),(1826,103366643761309),(1827,8929075414271926919334),(1828,56826155056903920744022156),(1829,1008889889078911009),(1830,6789212565475876470904),(1833,5756068733877083111441),(1834,7084391982655930638369),(1835,8965959893569615552647),(1836,47153494035810483368894497),(1837,1094498968694874259),(1838,9334894775043001311370),(1840,136904567431383),(1841,14497276099),(1842,74960559017599351705911430),(1843,9298280542511763652752),(1844,968374537212289166),(1845,13577312604388730609711),(1846,1135009369000632363),(1848,1067474072664383642),(1849,1089977225179488425),(1850,118209782104198),(1851,16643940464),(1852,3579082722150455705617),(1853,869298094524932263),(1855,8302012232500166361208),(1856,14564253847),(1858,130304007536784),(1859,111225787599529899735777297),(1860,120409543901371),(1861,702645114417717281),(1862,14429593735),(1865,684626315714240545),(1867,114852565058373786924490781),(1868,44131105699797613446176793),(1869,73450656243293413999018188),(1870,1121522214183026840),(1872,114857250986259009550073921),(1873,1445714861195280458),(1874,102814740168816),(1875,8412728726288393060509),(1876,963870386017124486),(1880,10268819591),(1881,1661864000654606384),(1882,30908242657111673064529238687224348704),(1883,133603750527158),(1886,65289816381322892860866696),(1887,6862891440529069260833),(1888,623976791680422638778923212826),(1889,12766281925968196763674),(1890,32342123342433154566053902),(1891,118761685377159),(1892,16644874295),(1893,16644489322),(1897,8043645186437167136801),(1898,1008885488482263073),(1899,940945658153299779342303985744),(1900,124526480426531339891343440),(1902,702645111867580449),(1903,8043483061248158343201),(1905,7181131819),(1906,37782879880570133010530333),(1909,106694824587215559564427344),(1911,37782879880570133010571293),(1912,1135030266232520905),(1913,972895726676861066),(1916,67705232969259177191153689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c0bf860d0e31 0x1f5c163873909b2 0x2aa20edc1db00fe 0x1bdc0bb87391ab2) (w 0xb1e0ed880f1c56 0x8426cc30305b9 0x22c40298055195a 0x5dc39c852f058e)) (q (w 0x38ac37b81810fae 0x2c72163c1db101e 0x7c01088f7028e 0x35c0b3816b0242) (w 0x38ac3eb8739058e 0x1bdc407818102ee 0x252c01042c783b6 0x59c00f812100fe))) (q (q (w 0x183616380d702d6 0x261a30acc7f1109 0xc1c180890b056a 0x7c4a580210c2a) (w 0x5d43eb80d702d6 0x76c37b860d0e72 0x34e45bf460d858e 0x19f413046158242)) (q (w 0x1f5c30a80210c4f 0x1c640b7873902f6 0x18a60ed86f70c1a 0x18a46ad82a31939) (w 0x18540108be902d6 0x5ec0b787d70e72 0x1bdc002860d0e32 0x31bc560460d83b6)))) (q (q (q (w 0x36042ea84f30c53 0x32ac029804f04c2 0x5bc39c8ca11162 0x204c3f5894b0e32) (w 0x183416381db0dee 0xa8c1a181d1039e 0x5bc11387188547 0xa8c6ad8ce50e72)) (q (w 0x189c16381db0dee 0x5bc7228738844f 0xae415887191bd6 0x840ed86f71026) (w 0xd0419f81cd044e 0x245c60588b08547 0x27a46f580210c1a 0xcfc0e682271026))) (q (q (w 0x3c2151c2a30682 0x1ce41de81670192 0xcfc15182af0c12 0x8430681db0dee) (w 0x245465f40c9844e 0x1ce4485816f0e32 0x32418183070602 0x76c37b82270042)) (q (w 0x3ec55740c9858e 0xb844c642279a8a 0x154c6a88815103a 0xfa411384f70942) (w 0x22c43c58221102e 0x1ce41de891702ce 0x1f5c0bd81750e32 0xb1c30680c900fe))))) (q (q (q (q (w 0x3263f581db0dee 0x76e2e4826b057d 0x55a113c0951b9d 0x16bc3d842a3818e) (w 0x99c65a42c7902a 0xcdc13b8210860f 0x31221dec6550c6a 0x15142a3881d061a)) (q (w 0x13cc6b5833689e7 0x1744485852b0516 0x18260648a1b0b9a 0x183601087eb1761) (w 0x12842a28a791039 0xf9451f8a3b1372 0x22140648817058e 0x258c40787a70b16))) (q (q (w 0xcd432988b70ca2 0x3a82313c0c905c2 0x360427c8a470942 0x18de40987eb07c2) (w 0x207453c8955128d 0x157c4dc85450a56 0x205c16386370aba 0x194448089630c4e)) (q (w 0x1fac17083350c9e 0x162c44288130192 0x68c30446278f4e 0x16342668c511392) (w 0x205c40987eb1ade 0xbdc257827e8c13 0xb1c30488fb0c6f 0x162c44280c9102e)))) (q (q (q (w 0x300409087390f4e 0x84313860d026e 0x205c46382c68c13 0x182440784a90192) (w 0x48409b87391802 0x84313860d0222 0x2074630890a8c13 0x13ce2a2854709e6)) (q (w 0x377a304c6090005 0x339c2ee460d8562 0xcfc11782e10dee 0x23ec2c1854718b6) (w 0x205c15b8d110b9e 0x162c30487d7110a 0x30fc40642b78f4e 0x84c1ed81d90756))) (q (q (w 0x1af431a89410c4f 0x1f41f4855d0d8e 0x13cc1808e190dee 0xc40b82b71216) (w 0x1e9c2c588850c1a 0xade30487d70042 0x242a313c07d0c4d 0x189a31ec2ff0602)) (q (w 0xc70c86f707d2 0x250431e8d7f1216 0x156c36386bd0c6a 0x14ac29a881709e6) (w 0x1e9c2c58885056e 0x205430487d70042 0x88c62d87d6856f 0xadc10c8003102e)))))) (q (q (q (q (q (w 0x12bc31d44f3910a 0x1f5c70c86f68b17 0xadc0108223044a 0x13cc48588170006) (w 0x189e158833c8c13 0x205c11187d70c7a 0x86427980030c12 0x860108885056e)) (q (w 0x304c647876102d1 0x13ce5a98918856f 0x13b2304c13711c5 0x23e446d463d87da) (w 0x3124252468b88ea 0x123a35cc1fb040a 0x68c1cc46d98952 0x1ba61158e868733))) (q (q (w 0x85410b8b1917b9 0x14b6269852c8e4b 0xd0419f81cd1bd5 0x1d8622984ee8e8b) (w 0x59a36cc1170db1 0x322c0b3476b83ea 0xbe417d85f68eeb 0xc241868dd685f3)) (q (w 0x1e361008dd685f7 0x3be07380ef0d35 0x1e5642884af0e81 0xd0a3ccc2230421) (w 0x1e9e153867d1c0e 0xd241a6853d0ff1 0x17fe2ff8a3a8f6b 0x294053804f00ed)))) (q (q (q (w 0x4e43b983b680ef 0x17fc69d47cd801a 0x20061878e448bff 0x206619f825f0e89) (w 0x20da413c30f1545 0x91426e48339806 0x34c226ecbe9048e 0x10942e845a18b42)) (q (w 0x26e220bccd5082e 0x16ac01a48418446 0x214e2d587d6909b 0x21665a58ac71431) (w 0x106e266830d0835 0x20c226ec0e909b9 0xbdc13f485b843a 0x8fc21d872a90c7))) (q (q (w 0xb5c26e813304fa 0x91c28184dd000a 0x181404542d781da 0x21b6123884c8c0b) (w 0x25041ed807d0f15 0xeac6ab83e90d7a 0x205c3eb880d0dee 0x1814295886d102a)) (q (w 0x91c4f6896105ae 0x4cc076828104fa 0x274c2d042d789ba 0x33c420b8533132a) (w 0x9144b0850f0b8e 0x14140827d047e 0x3b428180d90022 0x8fe26e82d7048e))))) (q (q (q (q (w 0x1f6a140c4290831 0x2fe441842d797f6 0x19c6ae44178c2e 0x366c40b4429800a) (w 0xa9c5ef8e0889bb 0xb8419f450f8b66 0x20dc777873c8b43 0x259c3e2881f105e)) (q (w 0x21b669f8d688c0b 0xf7243fc1d91701 0x25fc4da489187d2 0x377c66648998392) (w 0x230667b81b30a32 0x1e9e33e83050f4d 0x28141a1820119a5 0x19f41208e469187))) (q (q (w 0x16cc1a1822f045a 0x29b2120c325054e 0x259c4d848c78b1a 0x38bc6358e4c9197) (w 0x230c33e48d5940a 0x230e153896118d6 0x238618b822d1219 0xa7614e83eb067d)) (q (w 0xc94471c23f050d 0xb44f848e7854e 0x9c72b48f7805e 0xa6c0fe8cb8920f) (w 0x2264666891c9213 0x72412389f903fa 0xd4c50f489984ce 0x32e4485c18d0322)))) (q (q (q (w 0x24240f4491d99be 0x113a14dc00d0536 0x91c14282891132 0x22642918e409133) (w 0xa6e123829b0512 0xb7a484c1391cb9 0xecc02e856f0d9a 0x4ec25d849b093a)) (q (w 0x238e47182828d9b 0x22aa484c00d1211 0xaac471494b826e 0x172c42549518362) (w 0x255e4c3819692ab 0x382a4afc4611cfd 0x16342bc49618266 0x26061b78a8292db))) (q (q (w 0x13e24c8c4b91455 0x4a448e499d89a2 0x27567318bae923b 0x3b92491c0051245) (w 0x22a415b49d9895e 0x10a60ce8428856f 0x2d5a120c7a70481 0x80435c49dd9a7e)) (q (w 0x1a5609986948d73 0xa1c2948e8114c1 0x278e29a81b30556 0x22120c8c30481) (w 0x59a461c2b5055e 0x30f435b49fd8246 0xc341848ccc9403 0x17ac1e78c48940b))))))) (q (q (q (q (q (q (w 0x14d42998a0506ea 0x28142f54a078b1a 0x4c41c081909417 0x10342cd8d330896) (w 0x14b461c849c8b37 0x45c39e452d8976 0x210c01585e6941b 0x2962421c5130a22)) (q (w 0x24443cd4a0f8626 0x1a0c2ce479b860a 0x22241f0862f09f2 0x13c724459d9d8a) (w 0x122c0888d4e9433 0x34447394a358922 0x291613082a70a6a 0x2914287c50f04c1))) (q (q (w 0x294e03e87009497 0x31e419e8e851891 0x68c0ce831711c2 0x238613088e7054e) (w 0x143c14e851d060d 0xa9c1a1867d0402 0x15cc4f1429d84c2 0x2a1c0e883250b9e)) (q (w 0xa9c1a1829d038e 0x14742ea41c784c2 0x143e3d38260853b 0x2c2228ecc491099) (w 0x98415381b70482 0x9060e3850f148a 0xc9447088d50465 0x98415385b30482)))) (q (q (q (w 0x9060e3850f148a 0x325462f83171495 0xa9c0e38241121a 0xf9412a41c784c2) (w 0x20c4430833a8483 0xa9e175857c84c3 0x1f12175c4531485 0x163c17643259412)) (q (w 0x5666ed815885db 0xa6638882990f9d 0x1be219dc5a90e1d 0x1bbc37887071176) (w 0x104412585808a1f 0xee602b83b88cfb 0x215c41989d11055 0x29e4104872a8f4f))) (q (q (w 0xcf2415c93b1ade 0x168a19ec5ed1356 0x77c5c0442f885e 0x35bc1048a789067) (w 0x1bec30b850e8413 0x14f452d83da8a1f 0x1cc417b87d091ab 0x165463248e1929e)) (q (w 0x4d4098875691cf 0xdfe1bf8198921b 0x2d624d5c041015d 0x71c01049d196a6) (w 0x5d437d407f80fe 0x278e6df873d0fb6 0x282606b801f02d5 0x2282522c0370211))))) (q (q (q (q (w 0x1a5a525c0bf017a 0x7dc2fb41f383e6 0xccc0e085e104b6 0xe340a141f7866a) (w 0x4a40f48cde8287 0x43e21a810e84b7 0xe366c083f110b1 0x19544b18d770661)) (q (w 0x2c3a198c6e10dba 0x17865638c87138a 0x13442a989ff1385 0x28cc4d588da8bef) (w 0x13440cf81a1056a 0x8236ec4cd0992 0x21342da4859909a 0x13240d2853306ea))) (q (q (w 0x8146248b99099a 0x81428e49ab8402 0x2314193451d8402 0x1f5c06483370c9a) (w 0x4441458021038e 0x1fc40682dd0baa 0x12840fd82190a3a 0x2e6410089ab0976)) (q (w 0x29741be88da864f 0x312419384370b6a 0x13241008205034a 0x3492193cb990976) (w 0x9a4084451d8056 0x31243e0410d821a 0x16ac40947e38fc6 0x1f543ee88da9357)))) (q (q (q (w 0x1cfc39b88da94b3 0xae44424a5b89a2 0xd0419389e894bb 0xc9e0e381a3062e) (w 0xfe117803f00ed 0x1fa03bc58d1435 0x169c4034a1b8b56 0x298664186ec94bf)) (q (w 0x299e0e3831913d1 0x29ae38d828d0fb1 0x1572537c0b302ad 0x17f44e44a779d66) (w 0x6941408a2309ee 0x8fc5d08a250836 0xc342f681ff05b2 0xebc4e4837e847f))) (q (q (w 0x8fc475813b0a7e 0x289420d81a50b2e 0x17b40ff82dd1742 0x23f427b423f861a) (w 0x8fe51281a3047e 0x2d02140c3ab0cd5 0x21fc16e437f938a 0x122c088856b0a7f)) (q (w 0x193446286e3161a 0x20543c586b70756 0x213406487d7102e 0x272429985d50516) (w 0xc3420d81a30b3e 0x236c0e384c90942 0x1ea2cfc23f034a 0x1adc101855b04ae)))))) (q (q (q (q (q (w 0x1a1432a89630b4a 0x1e2c1118b0d0d12 0x3243eb8817102a 0x4442d581c70ebe) (w 0x226c2f482dd0a8a 0x128418681ed0b3e 0x8fc0d288db070a 0x8fc25d85f5006a)) (q (w 0x16944af455b8bfa 0x236a2cfce631006 0x6942ad859f06fe 0x8fe11f84bb0836) (w 0x241c4e680dd02d5 0x7fc4858c4919c2 0x8fc66f81290536 0x13ea06ec1c7061a))) (q (q (w 0xe5211fcc670c72 0x1a2c41a437f84d6 0x5d40bc87270e0a 0xe56422880702e2) (w 0x1c1220dc9b70055 0x78a2adc8350302 0x45408981ef041e 0x2c342a089b9003a)) (q (w 0x23143718963185a 0x28fc34686911282 0x1bcc38084170a8e 0x33141d586fb096a) (w 0x105c51f8cbd0d1a 0x44e37d84b50e02 0x16bc27f8a1f0dd9 0x1b5c1fc86e31462)))) (q (q (q (w 0x1bc417b8e9715e2 0x151c55586ef095e 0x71c40d41158756 0x90c3a24115822a) (w 0x348a0f1c2db05ba 0x1bdc382811309ce 0x1bb437d85af0b52 0x188c3824113838e)) (q (w 0x45437b85a90056 0x44c0e386ed0912 0x1bb42d687030e02 0x16ec69e4113838e) (w 0x34fc13383c4822b 0x7be6b7891900ee 0x90e2038465088d 0x1c4a232c1df111d))) (q (q (w 0x139e384871d02f2 0xb322cfc1710e79 0x2d2c27c45bb9522 0x17a62d287e48bab) (w 0x59a2fac0570ead 0xd7469945fd81da 0x2c8c4868c4b0fba 0x23e44e94639881a)) (q (w 0x7be10481ee8e07 0x34c23afc2ff1b91 0x163427989191392 0xffc20085fa89e7) (w 0x2c34245801d0092 0x25044628c2f07b2 0x9b40ad401d8756 0x1260068065019a))))) (q (q (q (q (w 0x56e0918d391479 0xffe3f08d411371 0xc82200c4250211 0xa7c6da4425840e) (w 0x100621584008bf7 0xc740af820b0be1 0x1e2e111879c863b 0x200e2f58a25063d)) (q (w 0x295c05f80bb1131 0x13ea05dc247143e 0xd240dcd3f13ce 0x11ac27d487f8b4a) (w 0x11d41e88a32911f 0x2e9c34e48fd89f6 0x279e5bc8a549233 0x1a9a52bc5a50e8d))) (q (q (w 0x2f1253dc0eb01ca 0x34cc2cd8131026e 0x19242f282dc94ff 0x2a06206849b177e) (w 0x2a0e24f805702d1 0x29fc53d8135081a 0x16b401a85a9108a 0x2a1e13985af0042)) (q (w 0x1f3a548c02b09ed 0x47435348dd91ba 0x1f46174a93823e 0x10fc5df4a9587d2) (w 0x24d40b987549537 0x2a6c27b87559b42 0xd42d780210056 0x16a43e782730b5a)))) (q (q (q (w 0x1c9c65581691c76 0x3ac06d80e514f6 0x2a1c2d7802102d6 0x2e0254dc5a904e6) (w 0x2a762d489939326 0x1c140e582250b39 0x367c4c0854f0006 0x1acc3438b0d19b2)) (q (w 0x1f3c0158755153a 0x36c5498e3b0e4e 0x5a40b5811101d6 0x8454d84ff10aa) (w 0x201c2d680350b5e 0x9cc5438d9d108a 0xa3a3aac5a9109e 0xb843f28da1072a))) (q (q (w 0x17b432a8ae11002 0x151433b87cf03b2 0x23546178ec5117e 0x153c38283e9044a) (w 0x260401580030756 0x211440385af0042 0x213c1398a871b3a 0xd43aa80790b52)) (q (w 0x5e471a428f8b5a 0x1f940ec88011b42 0x1abc3468ae11702 0x235433889410a8a) (w 0xac1d583e51806 0x16b401a85af0042 0x16a44278a871b3a 0xa3c49a875500f2)))))))) (q (q (q (q (q (q (q (w 0x1abc4c948d584e6 0x24d446a8c030ce2 0x1d541d58079051e 0x2a1c6ce85a9109e) (w 0x39040b3428f84e6 0x13fc2d48a7b0d4e 0x9cc2d78021051e 0x22fa46ac5ad006a)) (q (w 0xfa4112866b0a72 0x20c29cc7050006 0x21429c499380f2 0x1e4147899311aa) (w 0x16a442787550756 0x38741398a871b3a 0x19f43e7428f84e6 0x1abc518877709fe))) (q (q (w 0x112c1bb83df0ce2 0xc53d86a70822 0xeac03c80850106 0x842d680350eaa) (w 0x2a1c6ce884f0b5e 0x2154139828f1b3e 0x89400145398b52 0x14e438283e90cd6)) (q (w 0xa3c6cf88550a8e 0x213c3aa80790756 0x9cc2d48a871b3a 0xf8453184168d4f) (w 0x129c3618a2e91ab 0x1b0e13985af0042 0x264e41788611371 0xd4244802b11aa)))) (q (q (q (w 0x9cc2d780210b5a 0xf6c4a086bd0c46 0xd4244802b11aa 0x9cc2d780210b5a) (w 0x20da361c6a70d86 0x16b401a81ef09ee 0x1514430866a950f 0x11a441b8a791527)) (q (w 0x122401588d5150e 0x16bc01085ad006a 0x21943354a8784e6 0x29e46b785450632) (w 0x2e245178d2b1c7e 0xac46a844d08e2 0x16bc01085ad006a 0xee40b64a9b84e6))) (q (q (w 0x894335854507aa 0x2344088806d0006 0xe041be83750922 0x21244d183f9080e) (w 0x195c22384490e0e 0xfd454d874d03de 0x24c43618a8709c6 0x23541ed86710d06)) (q (w 0x16b401a84890056 0x9cc2d780210d4e 0x157c69e82148d87 0x1aa40018a87844a) (w 0x28fc210845d0cbe 0x1ca40be887d054a 0x7bc38388471012 0x19dc31a85a91536))))) (q (q (q (q (w 0xf6c4a086bd0d1a 0xd4244802b11aa 0x9cc2d780210b5a 0x29e42348a9290fb) (w 0x23542d6803503de 0x2a4e13985af0042 0x21f45498623106d 0x16b401a84890056)) (q (w 0x21f613985af0042 0x8446a86231325 0x250435e82730b5e 0x16bc01088d507b6) (w 0x5f400b462384e6 0x264e07280eb074a 0x89454383910abd 0x14040e180030dfe))) (q (q (w 0x100c33d866d0d32 0x28bc245841d0156 0x21f431184a7146e 0x1abc35e86c301b6) (w 0x19c44a086350d06 0x16a446a83db0cee 0x84244802b0d4e 0x16b401a82730b5e)) (q (w 0x111c15385d08157 0x1e0a201c4070b1e 0x16344b6857b0822 0x235c0158aae883b) (w 0x17240c88a1d019a 0x2efc4508b4f0b22 0x5844878eb70afa 0x3ac21f846308e2)))) (q (q (q (w 0x32ac46b462381ca 0x20cc03e86fe8cdb 0x1724336467b9bfa 0x1834126857d1142) (w 0x10fc5df85150322 0x1a9c31180e501d6 0x842d68035058a 0x15fa311c2730b5e)) (q (w 0x69c2868513049a 0x8421f80e50c46 0x16b401a82730b5e 0x129c76b4623858a) (w 0x1a3c42489631202 0x30941f288430d22 0x20ec41f86491c3e 0x69c0d08513034a))) (q (q (w 0x59c08e85be8cdb 0x104405e857e8b7f 0x59c0b58053027a 0x29fc16285bf0aff) (w 0xd4311844d0cda 0x9cc2d780210b5a 0x1a6616288d68b7f 0x15541ea809b07e9)) (q (w 0xd0c1dc83150296 0x1a640b3816b067e 0x11a42df858d0b92 0x29fc0158931169e) (w 0x1a9c311844d0cda 0xd413985af0042 0x359c2bf43b98b5a 0x19b453f83b90b22)))))) (q (q (q (q (q (w 0x188c353844d058a 0x16bc01085ad006a 0x1cc4f743b984e6 0x3346318bb900e7) (w 0x148422584110ae2 0x2d3c01585150c1a 0x24c41dc850d0b36 0xb142d680350c46)) (q (w 0x84353846308e2 0x1c221dcc2730b5e 0x29ac14682cb022e 0x1954301833304ea) (w 0x2b6c275894f0d2e 0x1b8c4aa427592ce 0xf56275868d1b2a 0x14ac1ea87890d9d))) (q (q (w 0x200c2a283070006 0x9d42c68a791ade 0x11a422682c50056 0x16bc01086a708e2) (w 0xd427f83b904e6 0x4d40c843d58b5a 0x287407580e50aab 0x15fe286840d14fe)) (q (w 0x98e126878304c5 0x15f42c880cd02b1 0x10fc1dc84711142 0x644036811f04c6) (w 0xf5401580e501d6 0xd542868b4f0afe 0x16b401a86a708c6 0x9cc16285af0042)))) (q (q (q (w 0x222413b8d4282b3 0x18d4371867b0e4a 0x13bc34b868d0caa 0x98e16284171a82) (w 0x258c2e5855d1095 0x1a3434885450dc6 0x350413184ef14f2 0x11340018dd5082e)) (q (w 0xf5427f83b908d2 0x14345a7857f0056 0x16bc01086a706aa 0x5642d6803504e6) (w 0x105c6a08d7c8b37 0x173c0e98031010a 0xb840018535036a 0x35bc4738545199a))) (q (q (w 0x11a42268a790412 0x15fc01583d50772 0x1a9c1aa850d169e 0x6441c0844b0ae2) (w 0x16bc01081590b36 0xc62d6803504e6 0xc40018b0504c5 0xee4234844d0322)) (q (w 0x15fc2cd815909fe 0x1a9c1aa850d169e 0x16bc01085ad006a 0x1044652403184e6) (w 0x16b401a81590062 0xc613985af0042 0xcdc42b822b0e0d 0x2cb4372415996b6))))) (q (q (q (q (w 0xa3439187290e42 0x10746b7415982b2 0x1aec0f2875684c7 0x16021eac8d10d36) (w 0x1c4208811d14de 0x3a3474e8b4f07aa 0xac13a8eb70cd2 0x113416285ad006a)) (q (w 0x84353847108d2 0xc41dc82730b5e 0x3945f242758006 0x10345e2813112b6) (w 0xac1318274883b 0xb143538031083a 0x16bc01085ad006a 0xffc3ef427584e6))) (q (q (w 0x19544b181590fce 0x105c27786970d22 0x1074015826304ea 0xd41dc80310006) (w 0x11a422682c50b5a 0x16bc01086a708e2 0x38e4690403184e6 0x1f6c6b381599566)) (q (w 0x1bec35a865517c2 0x20dc3028be30eee 0x20c4001802b04c6 0x207c41784710e3a) (w 0x16b401a82c5083a 0x8435384690062 0x1bea13ac2730b5e 0x17645f1860502b2)))) (q (q (q (w 0x318a0acc82f058a 0x56441b858d0412 0x2f843ed85150c1a 0x77c2a186b50caa) (w 0x15fc0158d130006 0xd4417827509fe 0x11c438e88310b5a 0xc43f9882d169e)) (q (w 0x9cc2d7802108d2 0xeac05540318d4e 0x9d615385d282b3 0x1412153c0830851) (w 0x77c651823b0312 0x1b8c36386030b5a 0xbb422141898d7a 0x5aa11dcb4f06ea))) (q (q (w 0x3440b642ed81d6 0x246c0378c7a8773 0x13e45638c5d0bee 0x24a431e43ff89a2) (w 0x35fc3a24429844a 0x166e13481548a0b 0xa122dfc47d197d 0x11a463345f7855a)) (q (w 0x71c60a85fc8c47 0x19b625d849c8c7b 0x5a233dc1c70f09 0x45c39946999432) (w 0x36446a088888d87 0x1c9c0e3833a8e4b 0xc3c72983348677 0x19dc2f6865505c2))))))) (q (q (q (q (q (q (w 0x1f433583db0a8a 0x1b923c1c22307d2 0x1c7c1d587830a9e 0x14b23c1c7130e2e) (w 0x1b3409b83a51a66 0x118446d87830e36 0xcec391870d0e42 0x11a4233871f0e2e)) (q (w 0x1aac21f89f08d9b 0x1c2c0948ae31a96 0xd437582470536 0x1b342d4870f0b4a) (w 0x1aae234872708c2 0x10343698e311765 0x16942d480350e1e 0x119c38f84690e4e))) (q (q (w 0xcee234833a8d9b 0x317445f807d0dc9 0x1e0e38b871f07c2 0x1b9417381171139) (w 0x1c7c2ea854f0e12 0x77c11187830e2e 0x1aac38884610e1a 0x1c84366871b0756)) (q (w 0x119c38f871711b6 0xcee391833b0e26 0x8ac1988a7314ed 0x16a4387867b05d2) (w 0x17843728be307d2 0x1c8c2a38aab0e12 0x1c6c1d5833b0e52 0x1c7c35587110d9a)))) (q (q (q (w 0x1c8423487270e2e 0x195419782028677 0x16e42ee86e10662 0xcc62d68034865f) (w 0x4bc2dccb450e15 0x28540b6467b8676 0x1aae1d280890cf6 0x5b43558ec70e15)) (q (w 0x19ee1d2833b0cf6 0x1b947468bcf0e15 0x106c27b467b8cf6 0x3b438785ad006a) (w 0xcec0b4816700ae 0x251a33dc67b0266 0x1ca4352c1ef0d4a 0x1c34111872108ca))) (q (q (w 0x1c7c2d686a7006a 0x1c4c391833b0e2e 0x1aae387867b0e22 0xac366cd3513a5) (w 0x1aae6d186aa8dc3 0x1c823c1c9b70661 0x1c3c3c1871b1d8a 0x1c344d683e90bfa)) (q (w 0x15c04180530dca 0x1c4c39186ab00f2 0x59a33dc67b0e22 0x1c3633d86ab874a) (w 0xe9422380bf0b71 0x16e6386833b0cf6 0x1e6a33dc1ef0e51 0x141453283270b32))))) (q (q (q (q (w 0x1b8427b4599860a 0x1c3619d87170e3e 0xf24733850b07e5 0x1c3c38683308a17) (w 0xcec27d85b9038e 0x1c662d787188e1b 0x19a47468c310e15 0x126024814c8f0b)) (q (w 0x5366208ca105a1 0x53438787850e31 0x536725832b09ce 0x1e0a168cbc10069) (w 0x28f4091870b00ae 0x71c387815b127e 0x1c2a195c14d0e26 0x34ac5d38e8d127e))) (q (q (w 0x1c3a195c71d0656 0x19ea273c1c70662 0xf942748ed7089a 0x1a3436b85390e46) (w 0x2c3434288c512c6 0x1c3c273802b0e42 0x1c7438d84a9038e 0x1c2c04181690222)) (q (w 0xeac39044e79d1a 0x1e439183e50daa 0x394388816b022e 0x1c2425484e7179e) (w 0x1c6c38e814d0e26 0x71c42c44e78656 0x20c44308cc28cf7 0xc20b882f0df6)))) (q (q (q (w 0xd0435c89e88daf 0x68c18281c7067e 0x1c660e38a5c8e13 0x1c6462f82051ad9) (w 0x1c2433d8305038e 0xc142c68c508e13 0xed233dc67b0e12 0x19ec44243b5838e)) (q (w 0x77c3cf467b838e 0x1c2601085af058e 0x5a45f58025010d 0x197238cc1c702ce) (w 0x19764368c5d08fa 0x1e0e3cf89d90e5d 0xbca2c0c5810069 0x12ec47542f3860a))) (q (q (w 0x216659e8d169067 0x3442430c8c70069 0x21f601a893b0a2a 0x22765238d7b1671) (w 0x5a2473c5951bed 0xd2475c9f7027a 0xac53c48a19142 0xb8e0e382e29237)) (q (w 0x71c3d78deb05b1 0x842d78339039a 0x1b52494c1c705c6 0x298436ac3e91622) (w 0x1ee43d987a9095e 0x253e08881c70b5e 0x25560e38c831899 0x8416e894f0b5e)))))) (q (q (q (q (q (w 0xb8c19c81c70006 0xb543fb8bb0929f 0xce4494894f0a0a 0x73407982e30582) (w 0x4dc4d242d5838e 0xb5619c82d51d12 0x5a404287cd01e1 0x71c09b871902ce)) (q (w 0x27941b880128673 0x21427c8a8b01e2 0x59c0b4822f0136 0x3c618081c70e32) (w 0x71c282c5af0041 0x255425786d48f9b 0x1ecc3d48c830dda 0x44400187cd0f72))) (q (q (w 0xb8c19f833901e2 0x3c60e382d501e6 0x1c2a079c14d0e25 0x1c243c142d582fa) (w 0x16bc1638c0111f6 0xce656d87ba85c7 0x37f2384c5ab0041 0x8423c1ce1f045a)) (q (w 0x1ad431a860304f2 0x32ac46881110eee 0x1fc61882ed02d2 0x77c16280790b5e) (w 0x30141168d0c84f3 0x1f3619f8859039a 0x301403e822f0ddd 0x2efa42cc305062e)))) (q (q (q (w 0x15d40b4867b1c82 0x27a43e688a90ae6 0x1f3642c8079038e 0x1f43778d4d1bdd) (w 0x1f34536492990b2 0x734252879b0d72 0x2444494833f0e8a 0x141235cc1c710b2)) (q (w 0x1b7c3a2c16b01d6 0x71c0f1812f0266 0x37e2198c33100f2 0xcc64aa83311a9a) (w 0xf841f284f91059 0x123c34289631372 0x4846e884df095e 0xdcc1b881a50222))) (q (q (w 0x13140b483ab1092 0x3a2403e87830dfa 0xcc40d287f71076 0x18ea198c0790432) (w 0xc0c6e884af1aaa 0x131403c833105c2 0x1e0c116877f1a0e 0x9e46e84331845e)) (q (w 0xeac1988c051556 0x151c4aa82190f06 0x8bc3bf84c51a0e 0xf5c4dc4279845a) (w 0xbbc321899b12c6 0x44409b8c0512d2 0x9e451e8dd102d2 0x1e410c8d070a8e))))) (q (q (q (q (w 0x8b4117877f098a 0x1ae403e86fd04f3 0x6b41084331858a 0x77c36381890c6a) (w 0x11a44f98c868313 0x1b9a0d6c3e1082e 0x30fc3c189770226 0x6b44dc81890dde)) (q (w 0x1f437a86ff0e0e 0x16b40108035118e 0x8640e385af0eaa 0x7b40d2819d00f2) (w 0x68c4aa820103f6 0x1cea089c22d14a6 0x15fc51341899ace 0x129c0c4840d1786))) (q (q (w 0x62625081c7096a 0x1ca40b98d670e91 0x164415889030312 0x16bc6b38b9a8313) (w 0x13a40c4802111f6 0x2b0c3ce86c5116e 0x113429581c707ca 0xc20c4c60d1aca)) (q (w 0xbfc48187cb1c86 0x359c2d7833f0042 0x8640e381890f66 0x239c6b285910562) (w 0x1cbc5ed879e8313 0x38740fa8b871b3e 0x3a3408888e71d96 0x221435386ed02d2)))) (q (q (q (w 0x1f403c81c70312 0x191c2578d9c8313 0x1cbc3cf8ba71b3e 0x23d44738ecb1c3a) (w 0x44407585e1170e 0x27dc0b587a50dda 0x221449a86a702d2 0x18120d6c1a7038e)) (q (w 0xcfc74682ff131e 0xac43118d6702d2 0x18346b2819f11ce 0x274c17f8d7083f7) (w 0x27dc0b58b071672 0x1e943d5833f02d2 0x7ec01085af1ace 0x18346b283a10466))) (q (q (w 0x6240d682b10b22 0x1e40e3819f034e 0x2a420c4c07d0226 0xcc4690841d08d2) (w 0x44c0e3822f199a 0x1bec2348a64835b 0x1f408981ad0dfa 0x25542d780210d4e)) (q (w 0x17720d6c1c70312 0x151c35f89010b42 0x1bfc2c187071372 0x173c688861714a6) (w 0x86437e81d1039a 0x2554353807d0226 0x9e20d6c1ad0312 0xcc420e802b04c6))))))))) (q (q (q (q (q (q (q (q (w 0x840d6822f199a 0x6244aa85af0d4e 0x1e720c4c113038e 0x188c1f087ab02e6) (w 0x14ac1d089df089a 0x9bc18380510ba2 0xcfc38780b711ea 0x1ecc0b48e8d02d6)) (q (w 0x1bb45c988a90e5e 0x255403e819f0562 0x349442685ad0042 0x8640e38189006a) (w 0x16d4436418980f2 0x49621b8469024a 0xd20d6c2b1189d 0x164401a41d1881a))) (q (q (w 0x8062ca803483f7 0xd2108c57b0069 0x15f401a42638af2 0x9e6445803484df) (w 0xd2158c5610a05 0x15dc01a43318ae6 0xf5e2b880348743 0x1062127c561049d)) (q (w 0x163401a440d8ac2 0x10762c980348833 0xd2203c4070069 0x104401a44138826) (w 0x140e2ba80348823 0xd2123c2470069 0x92c01a45718b1e 0x92612480348497)))) (q (q (q (w 0x27aa2b9c9b70069 0x287c01a45758ac2 0x15e653c80348aef 0xd22bdc9f10069) (w 0x2a1401a457d94fa 0x163e4c080348b1b 0xd21e1c3c30069 0x285c01a4591957a)) (q (w 0x165643580348b27 0x2d222d0c85f0069 0x97401a45dd8ac2 0xe6e2b0839a84bb) (w 0xd2306c561167d 0x1d2c01a437986f2 0x1ae657b80348c47 0xd23a5cbc50069))) (q (q (w 0x15845a347559786 0x1e765fa80348f07 0x2f2a3e6cb9d0069 0x15844ee484d8ac2) (w 0x12562b0849490b3 0xd242fcc110069 0x324c01a486b9276 0x192632480349117)) (q (w 0xd2205c40b0069 0x284401a48c799c2 0x24a666f80349207 0xd249dcaed0069) (w 0x2c9401a494f9892 0x25a66a3803492b7 0xd24c0c5611975 0x344401a49b79a96))))) (q (q (q (q (w 0x27965df803493bb 0xd24f5ccfb0069 0xe5c01a49ef94ea 0x27c66998034872f) (w 0xd24fbccf30069 0x187c01a4a119ade 0x285659480348c3f 0x315250bca690069)) (q (w 0x61c01a4a198ac2 0x287e58d8034830f 0xd252ecde10069 0x38dc01a4a619cb6) (w 0x13962b084e494d3 0x1a52535c56119d1 0x248c01a46958ac2 0x29b672080349247))) (q (q (w 0xd2537c5611a49 0x1bac01a402b8056 0x21d643a80348dd7 0xd2094c1290069) (w 0x3adc01a4a739d36 0x1d363a6803494eb 0x175a340c6810069 0x158404545d78ac2)) (q (w 0x27e64fc80348117 0xd2440c5611101 0x15842524a779bf6 0x29e66848034894b) (w 0xd24b6c96d0069 0x251c01a42918522 0x29f66b28034928f 0xd2227c44f0069)))) (q (q (q (w 0x281c01a48c19182 0x2a1657d8034940f 0x14b2485c90b0069 0x226401a452d8ac2) (w 0x247648e80349133 0x1e4a543c561166d 0xa6c01a47938ac2 0x241e48380348537)) (q (w 0xd248fc91f0069 0x82401a48f791ee 0x292e52580348413 0xd21e2c3c50069) (w 0x283c01a441b8836 0x20ae4158034941f 0xd20f1c1e30069 0x1dc01a425b84b6))) (q (q (w 0x19f633e803480ef 0xd2279c4f30069 0x29fc01a475f8ebe 0x8ee11d803494ff) (w 0xd213ac2750069 0x100c01a41ef83de 0x90e12180348807 0xd24f3c9e70069)) (q (w 0x2ec01a457f8afe 0x2a0654080348177 0xd231cc6390069 0x158408d425184a2) (w 0x21fe2b0887e8237 0xd2366c6cd0069 0x1b8401a46a58d4a 0x142e2b0850a8dc3)))))) (q (q (q (q (q (w 0xd2106c20d0069 0x246c01a456191ce 0x128e43284a2806b 0x1f2a381c70308e9) (w 0x5fc49548e790f6 0x24ae581840c9237 0x23d2548c1d1076d 0x2dd436d4a93986a)) (q (w 0x2a762d4895e9537 0x2a8e3ef89d90e65 0x3472552c17f0299 0xf945214aa79d1a) (w 0x1ec467f87b29553 0x2ab62388a6e9557 0x129255ccc8b0ed5 0x158c3308ca303b2))) (q (q (w 0xb843d084a58b06 0x151c4d88e971406 0x1b8c3dc87b30f62 0x240434889630d1a) (w 0x1c3c0b984eb0d1e 0x1134250872f08e2 0x2e022b1c4690f56 0xe242b58ac50b6e)) (q (w 0x34a41d5801d170a 0x1e8c3a787b11556 0x13ac34686e31282 0x763d983e5089a) (w 0x5cc2b184c30f52 0x2d3c234870f0f56 0x1ebc3d284a108e2 0x2b822b1ca6f0e5e)))) (q (q (q (w 0x2b322dbc3051596 0x2d3c5b38997049e 0x1eca330c7af0f4a 0x22a0dec5e3037a) (w 0x179c2e28381036a 0x19841868b77037a 0x93c47a85b70f42 0xc22689970766)) (q (w 0x2d3c5b384690f56 0x720dac7af0f4a 0x158c0da87a90952 0x1c3c23487ab02e6) (w 0x280a00ec72f08e2 0x1e843d88547094a 0x2e7a0dac00303e2 0x7c40da87a11302))) (q (q (w 0x1b8c4b189010f66 0x1a34348868f0caa 0x1ee425a8bff0d2e 0x1c3c3d58173003a) (w 0x1cbc226847108d2 0x2884376401d8006 0x7453741b582de 0x6f62348a6e803b)) (q (w 0x1b8c449899f0b95 0x44473885ec894b 0x15b416482cf05c2 0x1a5c3468603094a) (w 0x1b040018d19184a 0x1e7c22687a50f5e 0xbbc64f42c98f62 0x1e7c22682c90f72))))) (q (q (q (q (w 0x6f43d58173003a 0x1ebc3d28b4f0e5e 0xb263d88a6f08da 0x1ecc1648cbd0f51) (w 0x5cc00e879f0f62 0x7639781bd0f56 0x7600e8aad0e1d 0x6f66048ba711e9)) (q (w 0xb2638786ed191e 0x1c22252c68b0dd9 0x11a4384401d803a 0xf34560456394de) (w 0x89c5d145b786ea 0xdbc230843117d6 0x13e40b481670b6e 0x10c609184bd13fe))) (q (q (w 0x38e42f1cb950681 0x3af2330c17f0f42 0xe7c45a8445016a 0x154c46d84c90726) (w 0x112205ac0db10d2 0x1ebc3d288690726 0x26445448b581b6 0x10d46e3810b03a6)) (q (w 0x21a406d88b506ea 0x10d61e487af0f4a 0x236c39781730f55 0x22d63d287af1662) (w 0x3a34618866911e9 0x267e6b38997910a 0x1cbc18c83411906 0x5f40b987a10dda)))) (q (q (q (w 0x134c4424aab82fe 0x5bc376889d0cb2 0x2aac3d584d10e5e 0x1e943d7870f116a) (w 0xcfc1898c82916b 0x2aae7178ba90686 0xd043c081130da9 0x1ecc5bb8117062e)) (q (w 0x12ec36e8e030f52 0x2aac37681770f56 0x12843d2867b0f3e 0x12943d54113916a) (w 0x1e943d7817902ea 0x1eac2668c86894b 0x2aac376843502ee 0x1ebc25287a10226))) (q (q (w 0x7d2089c8b50f4a 0x22bc06d846f164e 0xae43db85a70042 0x22d40c087a11492) (w 0x1eac3d787a51662 0x10d6089872f09a2 0x37541fb80c711e9 0x1b763348c8a8dab)) (q (w 0x1e943d78b310daa 0x35c0a483f68dab 0x1e9459886d51b9a 0x21404741498f5e) (w 0x194645408f9b9a 0x1dd21fbc165013e 0x23c0fa83f70106 0x2cc401e814910d2))))))) (q (q (q (q (q (q (w 0x10d437687af0f4a 0xf645a81130e5e 0x2140fa82a311e9 0x23e0b480950106) (w 0x23c04acc8f03e9 0x17ac0e681da811f 0x52c6458a45020e 0xfdc03281f5028a)) (q (w 0x23c55580a5013e 0x20c0428ab8811f 0x36dc5bb408f811e 0xdc01d81f51b56) (w 0x1e82047c03d011e 0x23c39784a51556 0x28844e28884811f 0x5cc3d5889d0b0a))) (q (q (w 0xf43d287af0e5e 0x17aa052c08f0e1e 0x29241a08c8304d6 0x158c2c741138632) (w 0x5fc3d585530a9e 0x1e943d781130f42 0x294047870f007a 0x9ac0818a66811f)) (q (w 0x13dc2f58c330b92 0x237c5d440a58632 0x2943d541138e1e 0x1bb401e811302fa) (w 0x17aa052ca49011e 0xc644ff84f71386 0x1eac0be8112828b 0x1ebc52480a5028a)))) (q (q (q (w 0x23c376803d0f4a 0x1c3c48a8552814b 0x1e840c0817b0f56 0x29604786ed014a) (w 0x26443d48ec50f61 0x1e046c389551916 0x2ddc1a189870432 0x19ec46f879f1752)) (q (w 0xf84519846b1c06 0x1eac3d084f909ee 0x5bc0bb81750e1e 0x23c37680a50e5e) (w 0xf63d287af007a 0x27cc0da89150e1d 0x2cbc442408f8e5e 0x81c46b8b55020a))) (q (q (w 0xf40d1822d1a9a 0x5dc37681730e1e 0x26141a140a58e5e 0x2fc05880a51752) (w 0x23d40b3816b122e 0x5cc3878c8f1916 0x1cbc3d581770dda 0x320c2d58a7c814b)) (q (w 0x27c010888501fe 0x1a4454816b0146 0x5dc37680a50106 0x23c3d581730e1e) (w 0x2e1c17140a58e5e 0x1e0445481690042 0x323c0de803d0136 0x45c760878081ff))))) (q (q (q (q (w 0x3fc1a183410ea2 0x1ea401e87b9096a 0x5dc3768c8f037a 0x29439781730e1e) (w 0x3b02047c08f0f56 0x3fe3cf80a5822e 0x2ea43c0833f173e 0x1cbc01e822d045e)) (q (w 0x41664781bd0f52 0x1d3445780830279 0x220c5cf88a910de 0x2e341a08a6f110a) (w 0x6f425a810516aa 0x1ebc23a8c8f0f56 0x1cbc01e87b90f4a 0x11844424105811e))) (q (q (w 0x1eac2a784f71672 0x1ebc082870f02e6 0x13da082c72f0f4a 0x5dc38787ab1466) (w 0x1ebc08286ed02de 0x23e047872f0f4a 0x136c0b981770591 0x1cbc047803d0f56)) (q (w 0x2cbc5cb8884820b 0x28cc1ba84270866 0x44e3d787a511f2 0x23c089891513e5) (w 0x3fc3c04113820a 0x1ea438784a101e2 0x12e44f985630056 0x414089803d011e)))) (q (q (q (w 0x316c32e40f18e5e 0x158c01589f501e2 0xdbc25c83d113e6 0x41404787a50f5e) (w 0x18ec3d840f18226 0x1e7c3d4811701ff 0xfc45cf89d30f66 0x1e943d78d8518b6)) (q (w 0x23c250803d0f72 0xd0417080f1020a 0x1b8444241458e5e 0x1ebc26f8a8b0b4a) (w 0x414047803d0f4a 0x5140a4c7b701e2 0x12dc1f8803e836b 0x25ac16081b513a6))) (q (q (w 0x1ebc1a189db028a 0x44c082808f0f4a 0x119c442403f81e2 0x1ebc0a489d30cb2) (w 0x516082808f0f4a 0x3aa44e9800511d5 0x4940d683f10136 0xfc64181451b0a)) (q (w 0x1e943d7811301e2 0x3ac201fc105011e 0x25241cf80430132 0x16fc23e82b909f6) (w 0x10c45488848087 0xfc376816f0e1e 0x26e397808f020a 0x5bc387891509f5)))))) (q (q (q (q (q (w 0x1cbc082803f0dda 0x414021888481e3 0x1bb40b7870f011e 0x22ba089c72f007e) (w 0x44c21b80db01c2 0x32fc04c8949055e 0x1c3c04d80f110d2 0x1ebc01f86ed02de)) (q (w 0x414397808f0f4a 0x8644c687b0807f 0x1ecc23a83e10942 0x1ee417b891509f6) (w 0xf40b8870f0f4a 0x5e43d581750dda 0x1ebc397803f0f42 0x27402889ec811f))) (q (q (w 0x11d46e38c8b0106 0x1e943818915188a 0xf40b8870f0f5e 0x5e43d581750dda) (w 0x23c397803f0f42 0x26407e816a811f 0x245427d808f0076 0x5d437681710e1e)) (q (w 0xfc3d081790f56 0x44407f408f8e5e 0x2a2c04c87b302d2 0x1ea423a84a105ee) (w 0xf43d287030f72 0xec3d781790f56 0x5c438781750dda 0x26e397803f0f42)))) (q (q (q (w 0x1c0c04d89151889 0x1bb43d281790f56 0x5c438787af02ea 0xf4397803f0f42) (w 0x23d45f981068137 0x1c3c04180851916 0x1e840ba86ed02e2 0x26c047872f007e)) (q (w 0x21a40878c5c81e3 0x3f447e809e81fb 0x11d4047809b01e2 0x5d43d5870f0dda) (w 0xfc3d0817902e2 0xfe3d287af0e5e 0x5a2047cb531109 0x23d204ac03f012a))) (q (q (w 0x31c04dc083010a 0x41a07ec09501e3 0x25404180ff9916 0x3c601f809501e2) (w 0x320c5ca804b02bd 0x1e943d782af056a 0x12e0818101007e 0x55a082c2310139)) (q (w 0x26c08e89590056 0x16940258973020a 0x11c443787b700e2 0x40c01f87a50f5e) (w 0x99c212410581e2 0x4740b28155044e 0x43e081810117fa 0x1ebc087809b02d5))))) (q (q (q (q (w 0x40401f803d0f4a 0x1c4047410181e2 0xfc3d287af0202 0x1bc025408f820a) (w 0x3c401f808f1752 0x1be36e803e8097 0x12c03780fd0211 0x7d430e404b807e)) (q (w 0x12c01b803f0136 0x73c07f4037812a 0xcfc5ca8b8d155e 0x11fc5d4404b807e) (w 0x13da025c03f0096 0x1e840c087ab122a 0x12e01b86ed0096 0x1f4037c66f0f61))) (q (q (w 0x1ea411583e10f02 0x2d2c25e87b3114a 0x1ebc3d081810f56 0xfc01e87b90f4a) (w 0x23e02580370dda 0x1e0403e822500dd 0x1ecc1fa84bd0f52 0x1bb401f803d0f72)) (q (w 0x25602583e1006e 0x1ec2078c4cf1c09 0x1e7c3d980fd97c6 0x13c0aa830301ff) (w 0x1ee408f8cab0f02 0x1bb401f808f007a 0xac2404101806e 0x4246e382b914de)))) (q (q (q (w 0x27f400f8ef1020e 0x40464588f502d6 0x23c04a80f10a5e 0xf43d287af0096) (w 0x2c9c010404b807e 0xae408187b70b4e 0x51c06388f5067e 0xfc64581670096)) (q (w 0xba42ab87b0811f 0x1e7c04787a10442 0x1ee40b381110242 0x1e0403e8c8b007a) (w 0x23e01f80370dda 0x12f41f0806f0f51 0x1eac27b84fb0f66 0xf43dc81810442))) (q (q (w 0x1e0401b86ed00fa 0x47c025816701f6 0x293c07f406f807e 0x59c07c806f0f42) (w 0x1ee4047811f0f02 0xdc376803f007a 0x1ebc2ea40378096 0x8e4137404b8f4a)) (q (w 0xe342f0888480df 0x2563d287af011f 0x2f8c3dc40c7807e 0x1e7c3c087b1007a) (w 0x1ecc01f89e90606 0x31c376817b0f42 0x1e02078c0370e1e 0x3e6090879f01fa)))))))) (q (q (q (q (q (q (w 0x36042398b4b0b6e 0x1bb43d980f108f2 0x1ee43d287af018e 0x31e01b803f007a) (w 0x8da07dc39b1d4d 0x2d2c4808a03073a 0x26e427b86bf0942 0x1ee43d880fd87c2)) (q (w 0xfc01e84fb0432 0x1ecc06387af0f4a 0x1694015871881ff 0x5ec3d089e9029e) (w 0x13dc3db86ed097a 0x1e943d780ff1aa6 0x31c01b870f007e 0xd0462d8b9481ff))) (q (q (w 0x354c376817b0f42 0x1c3c01f87a50f5e 0x31c07f80f1006e 0x320c3308996818f) (w 0x5fc3d0817d0dda 0xdc38780c70f56 0xc441a040c7807e 0xfc4cf80c681e3)) (q (w 0x1e840be86ed01ff 0x1eac01b870f02fe 0x322464388848203 0x30cc07f80750996) (w 0xc446b38b9304d2 0x67c01f87a50f5e 0x1d608080c70346 0x1e840bd808f0dd9)))) (q (q (q (w 0x1e943d78075011f 0x40401b870f007e 0x1e943d7808e80eb 0x40401b870f007e) (w 0x31c01f807501e2 0xfe0918c84806f 0x1ebc02581610b6d 0x7d40b440758f4a)) (q (w 0x112c03a888501d6 0x119c3d787a5198e 0x3b1203ac88508c2 0x1a0c56c408f80fa) (w 0x1ec433883ab02ce 0x5ac1f080791a52 0x74455d87a90096 0x119c2b1807507f2))) (q (q (w 0xe043b5404b910a 0x12e442804b0882 0x12f403ac51d1109 0x245402540c789ee) (w 0x3e4560404b818e 0xf343d985790f72 0x272423988690796 0x360404a86ed08fa)) (q (w 0x31e3d787a50096 0x1ec407e82250f01 0x154c3dc80950dda 0x1ebc3d28d810f66) (w 0x3ea04ac04b018e 0x360404a85630aa6 0x12e3d287af0096 0x78a04ac4bd0055))))) (q (q (q (q (w 0xe543a340c78606 0x156c3f240f18fca 0x2c0ba85c081f3 0x13341ba8a5914b6) (w 0x3f652d85f081f7 0x1eec39881790f89 0x1cdc0b8871681ff 0x1b0c3ec41018faa)) (q (w 0x426506881e820b 0x43e3a381171051 0x322089c5ad0079 0x16bc06441258b56) (w 0x44e0e38112828b 0x30c43348e8d0ead 0x3cc3ed891b0293 0x1d9a0a7c12509a2))) (q (q (w 0x556176816b1326 0xda0abc0e51775 0x53c72585ad083e 0x53e26881250226) (w 0x1f6a0dac17f0b3d 0x6d607981b5194e 0x19644e489c51431 0x1c4c52c816f0de2)) (q (w 0x133408087dd0e66 0x1cfa0dec14f036a 0x4920fac71f02e2 0x3a2c0fa8585138a) (w 0x4040da84cd037a 0x1d9a0a7c113029e 0x6f67468ba7127e 0x81e37e81771ba1)))) (q (q (q (w 0xf2113c11313c5 0x53c0e38043051e 0x5d46e8403d844e 0x1d2021cc0f0dfa) (w 0x10405782a90576 0x10c0d080fb08f6 0x89c25d84c9029e 0x2d40924041807a)) (q (w 0x1d607d88a506c6 0x104264803d034e 0x1d2020c14f044e 0x53c01e8041034a) (w 0x1b2201ec2270992 0x323c3ab40418bb2 0x139203ac22310ca 0x15ec42985fd026e))) (q (q (w 0x23ca057c025004e 0x5643ec40b584a2 0x1e43ef80b501f7 0x1e842d687a1010a) (w 0x214c4fc40af815e 0x1f7a05acc150c7a 0x16b4479863901f6 0x15404180b50f42)) (q (w 0x2be03c80af0eae 0x2d669d82231ad5 0xb4453680b913e1 0x7444ca40b98e96) (w 0x29ca07dc7af0172 0x7443d28a1d169e 0x4dc05c41258f5e 0xb429441598f5e)))))) (q (q (q (q (w 0x1ebc4f88397137e 0x27ac540402d83a2 0x92c092802d11ea 0x164c3d780b905a2) (w 0x254a016c0fb02b2 0x23d207dc0eb03a2 0x126c02d80fb0262 0x1ba02dc1d110ea)) (q (w 0xbbc57582cb0b06 0x4dc3dc80370f3e 0x1a7c397841b0222 0x12840e884c10d82) (w 0x1eac61286970c06 0x1e943d7805b1376 0x1e02037c037089a 0x284c33387a10526))) (q (q (w 0x2a441d389eb08b6 0x4fc27081370ae6 0x10b421b874f0f5a 0x250434b865507ca) (w 0x26ec3d58c250d1a 0xe1401b844d0f4a 0x1bc1b4846d0f6e 0x1ec207dc7af00b6)) (q (w 0x1ee42b983a71462 0x3ec39784c7025a 0x1a34371802d09fe 0x1e944dd87ab184a) (w 0x1ebc02d8037089a 0x150c0ef878081f7 0x1b8c01684ff0f62 0x26ec3d58c250d1a)))) (q (q (q (w 0x16c01b844d0f4a 0x1ecc07d879f0f5e 0x3ac09a8a9281f7 0x3ec1d3841b016e) (w 0x1ecc03783691382 0x16e3d7805b03a2 0xb402d85210b41 0x29bc5a78020805b)) (q (w 0x16e3d787a50b56 0x7e40e2825705f9 0x28ec35b8d3b0f16 0x258c34b865507ca) (w 0x1e82037cc250d22 0xb8418c8c2503e6 0xdc1e385ed0f66 0x742268be709aa))) (q (q (w 0x1e0402d85630f56 0x250c69440b78f72 0xdc1f3807d09de 0x32043d540fb8f02) (w 0xb8451a41258ac6 0x2e042b6856b047a 0x1b8c3d88d190756 0x1a5c3468603118a)) (w 0x1bb4038812509de 0x1e7c05b87a901f6 0x158c3d58037089a 0x2de02d801d0f02)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,46),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,91284746309640615218200616),(14,977381185167450166),(16,14362787926),(17,109962371203209),(21,121510666362994),(22,986406528108871734),(24,119300971487264),(25,82209907429036953385967623),(26,9335174027361251942514),(27,12214255649),(30,9335047882586253582369),(31,1026944424797028509),(32,1139516821147426961),(33,58035080944080241179099169),(36,66498742205441671552966795),(37,123707273224246),(38,55497419007053436558229601451265015874),(45,977393281540186166),(48,6936768500368373817357),(49,11142090152090762821673),(53,66498041301226114029617291),(55,168798831366707087146093347214982329401372),(57,8117490736470296862868),(58,58034084702790174990802991),(59,1139547609419292786),(61,36271648728984866989113378),(63,14362820694),(69,127556637737075),(71,32342123342433154566053905),(72,50180385222982426264936842372453842978),(74,1013431426622922866),(75,1121514517668626585),(76,114910240563337),(77,819735406262214710),(82,5111617877446022400994876284330013),(84,968376734759108743),(85,5313171250018989301774),(86,36272091640008665855344691),(87,7084391977708732424256),(90,34156139369243294849949728),(91,8006724697584516882486),(92,68917110632761708053446770),(93,8338910223695779127410),(99,8412584595154512593010),(100,14362001441),(110,1139534413333717165),(112,68010047157495888950247560),(119,968374535333167216),(120,9335169499568207233057),(121,1008911879848075288),(124,9150593972439249518625),(126,76473561164706486102229020),(127,8265006138415385100321),(128,878307490923741217),(130,8043645193032022056987),(132,8265123215508995792923),(134,972877035583225992),(135,9150566931048664883227),(137,139101173866529),(138,1621353596187115559),(140,34155733486830477375823897),(141,68917073748280760425750643),(147,5050854815561970706672098897944608),(148,846779546564911218),(160,703177750965524787600633831443),(161,25942769225122153660669548427196984680334556897306),(162,14361747489),(164,968379483538202688),(166,1008889883777048600),(167,1139532211961094177),(168,1008892085954682913),(169,1022419930287661190),(170,67707778655975648854622241),(171,1008924524165546080),(173,14698127495),(195,7158165463546593362034),(196,106114750734351),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,155186539079191546771280519075977541050402),(202,1072111387911702669827462397966),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(214,136902151200949),(215,1324087979945549830),(218,1008911880117485601),(220,100066833784966),(222,1008926727483826272),(225,13356005721448725102683),(227,1581239),(229,1116971880478531599),(232,120410953375858),(234,15638143161),(235,128103306305670),(237,9039881982802352586920),(240,63145348291007673556275872826944610333),(241,8412584595706281672818),(242,309519165923789298674753200160),(244,11544125578),(245,12483649674),(247,1139547609688113266),(248,96718677764131256539545629),(250,1031410086775889953),(251,64475265903537215234865257122017591328),(253,136905640812658),(256,139104664068210),(257,1441214007528095776),(259,54408008319310177917214753),(260,1139547609687761010),(262,1139547607271809138),(264,134155586650226),(270,963853890657984601),(271,37783101309053562094067729),(276,11544125594),(282,12886352016),(285,616563056268883230543186509938),(286,11585037196439035723823),(287,136355080052904),(288,37783101309056310470508573),(289,968391028141899890),(291,102816619585650),(292,100617327632498),(294,837769598330101906),(295,819754100241612915),(296,986406525491798130),(297,52174511276858908223245567086349860904),(298,309519165923789306921090285597),(300,15938423776683032313870),(301,846779546565181554),(302,626472923923375135006473601138),(304,8264979093725796630575),(305,134155586912370),(311,134154512908402),(312,120960977551547),(314,616567892599378012461369319538),(316,7158178972145177116786),(319,309519165923766780676683456544),(320,34156139382768388725407758),(327,16980574263),(328,16376160370),(331,15369650290),(332,9150422813657874776121),(333,102816619323506),(334,136903694680231),(337,8117274542246364078220),(338,1585320401255899168),(339,792728652374745227),(344,1859699),(345,104581381537565557044248668),(347,842257252689756246),(355,14362787946),(362,45944568216195854193926161),(363,8265006121920630620221),(373,29319661219452239766355993),(376,123617277192009961460531234),(377,1139516821147631788),(378,1504255607963172878),(380,117270416639030957860732957),(381,1139514622124294256),(387,136904768463029),(398,9335151500564001693844),(401,1135012671898730652),(402,8265006138415116664865),(403,9335065929973400707224),(405,8265127751547974066200),(406,118211594469511),(407,37783396483989135304392761),(408,134705409581170),(412,9298140903433980575808),(413,1013429227599626264),(414,911200341589567198147782778960),(430,968379483135492160),(431,2974049),(432,14499591248083033849922),(444,9003029041347177382002),(445,1751947538879537158),(447,139102986379445),(449,30409133005208674505372812331022811162),(451,27808651491857247890653213),(454,9187505493130475708561),(459,1049459124130234482),(460,139104932561077),(461,1135044009322422387),(464,124808731189362),(466,118207634554904),(468,247615514018863101733507317766),(470,19647221496230696194383889),(471,76473745596115677668245698),(472,10884056434532260864010),(473,990912328303599755),(474,1116998823077675152),(475,120410617364618),(476,10335928343),(478,130868618297737561342558240),(479,4612122915974116999197),(481,9187491979034468393074),(482,76473745596093685287944306),(490,5111642633226190853694257642201120),(491,134705409843314),(501,103916131229862),(510,7017998479299053705291418459914246),(511,76472970819339488259711121),(512,959382729375531144),(513,9187451444438664429682),(515,118211795902578),(517,76472970792321186748522610),(518,981901281160478835),(520,118211661160562),(521,120410684416114),(522,981902380739747986),(523,15033565265),(524,139104933027954),(525,995413728706117746),(526,139104664330354),(527,118209782194321),(529,4612122915974116933661),(532,279803768724034196522601160718),(535,1135043461982658740),(536,564568668072138020313843867800),(541,869297544769151130),(542,12987372602589373497432),(551,846779546565034098),(552,63475689917244338323857497),(554,1117015863091470423),(555,237499880882190),(557,12323893262000872570952),(559,1117015867252736089),(562,37782879758955350617096239),(571,972895729294393494),(577,136347495653451),(586,121510196109427),(587,120960977617035),(593,11142698190821445124110),(610,869293696008462448),(617,76472970819354333613318338),(620,869297543829495962),(622,529867656659856667282709536800),(626,981902925864427635),(627,67707778701016043375304728),(632,873799495061823631),(633,5132066192780362879432480383238258),(634,1116998272919207993),(640,23757471843),(641,134704335839346),(642,14362787895),(645,75263934301257564599484531),(647,5111721883151362353668155370635280),(662,42041865968848338166986069059206070387),(664,1621361843598065704),(667,136355079848104),(668,16644186167),(671,109414723493153454997389403),(677,1360122824748253201),(678,7932942210597533524001),(679,8412728728488221622417),(680,9187352347652528423050),(681,139103322177693),(682,1022437522339414150),(683,32340979549718945017839630),(684,1121514516997619865),(688,139101174407282),(689,123709622239347),(690,4612203982417885093917),(692,1121530463204868153),(695,139104597278924),(696,136905641074802),(697,986406529451376754),(698,9298280537014675341427),(699,1017928977057505394),(700,1139547610761887858),(701,842273746773524594),(702,1121511768218574962),(703,8375808215993789366386),(704,124258908258418),(706,9335079445721628819601),(707,106390084321065885076029457),(708,94907429095762128271794218),(709,37783101309053012002709530),(710,1139540463198052466),(711,139103322153074),(712,101167351881842),(713,124259646742642),(714,1139540462795399282),(716,626472923923402156053005557912),(717,6936809037162194616460),(718,557105359801668975219615940622),(720,986407080079966322),(721,1135043461982617780),(728,1751966233395904566),(730,14497112150),(731,4624934147330646503405674399219864),(732,1013428126544494616),(733,37783211921946417352228890),(734,36574175444396339576037408),(737,13355929156955450859567),(739,9335079424828693086347),(741,13355929156955920621615),(746,8412728721890346549405),(747,837770147146031219),(749,14429610126),(750,102266863411315),(752,8412728725738234290321),(753,7121262964352367173686),(754,136355885326525),(756,136352327688256),(759,34155991687204313848209440),(761,1261583),(762,7490242865328479584320),(763,1121496924475826326),(764,221199),(765,6752323568832181616776),(766,14429905050),(767,34156139337718097458356256),(768,1932159145617358880),(769,3547451),(770,76170591758953643703533615),(771,4584314844855425441466253473742865),(772,9335079445721830146235),(773,3481873),(774,981902930294153331),(775,3547417),(776,3416349),(777,3547421),(778,12550643847),(779,9664471121),(780,1837534626315943990),(781,3187043),(783,626472923923262529070790058098),(784,1008911879848673313),(785,972895729294139506),(786,3350823),(787,1121502422705283248),(788,66498631524977229295648908),(789,11806425149670160793647),(790,19647258394225192691089440),(792,3481903),(794,3547439),(795,309519165923762277076183547933),(798,968376736503873600),(799,3383611),(800,2580783),(802,1059731987518848873676346228762),(803,309519165923766777377276010522),(804,1099002568590942322),(805,80273610948675),(810,3547457),(811,65289927034732198289293326),(812,123709555286161),(813,118761685459079),(815,14942313105852063088706),(817,14429913271),(820,10537279627),(821,4169450593403546238990),(822,1139534415481356442),(823,37783101309053013345042446),(825,3481935),(826,3514703),(828,282280555275775397087943393298),(829,139102583791803),(830,1017931725836279922),(831,8412584596254762442891),(832,7158178958401281769586),(833,3416411),(835,3514715),(837,9335079445720152088721),(841,3023201),(842,66195625441946407068024947),(844,56826155056903920744022155),(845,80273610948720),(846,702641815480746012),(847,1026942225639629000),(850,76473745596118427252572274),(851,2031671),(853,118207835881496),(854,136354073329754),(855,3416427),(856,136904298914000),(859,11806425149669892284448),(860,1121515066753458290),(861,80273610948714),(864,9335079443522806939842),(869,1121520015294005401),(870,564568668145934015354621149298),(871,981870488190722141),(872,9334921798841869369497),(873,118211594346631),(875,1008926172962881578),(876,12765583798203610259485),(877,11585118278274758623261),(879,5387097863744825712655),(880,68917073748280761432686706),(881,3383659),(884,111225787599529899735916561),(885,968376736503881842),(894,810742502202146832),(900,14362787955),(901,684627416971264024),(902,123709487775768),(908,963876433465376912),(914,91280983579205981667024943),(917,1026919683100868776),(918,2951812344557387202577),(930,100065088692279),(934,118761685409906),(937,837749804301860922),(938,1017933926738862194),(939,864771402066083904),(941,12766128789284396204058),(942,7896026202252887867535),(943,869297544567668850),(944,12986944724889504055321),(945,981864992377716826),(947,1008886590141939808),(951,102816283836554),(953,14161502355),(955,109412398870107955571154991),(957,34156139261156903793066016),(959,1135006073687965820),(961,6863013045421294633075),(962,968360241749172248),(964,4169450606599229603872),(965,279805884528870633537433624608),(966,851279297499168880),(967,12987052816778589241376),(968,7379494858986439647366),(969,981904029939548275),(970,1134992875118633051),(971,136905573720233),(972,11142342363015744405542),(973,9334921798841533825192),(974,9335174021861613166706),(979,12323560071504010903566),(986,24294293571),(992,136352327458880),(998,1121520564580032626),(1009,76473265818622576407797824),(1024,139100771664029),(1025,76473561092630749182853276),(1032,76169411027718040785748122),(1036,1026926830530486443),(1037,9187491977385200500881),(1043,139100771729565),(1045,626472923923406661850783613042),(1049,139103322202307),(1056,111225787599529898595065903),(1057,1139536614437609586),(1062,58337570698438026057629811),(1065,117660630016064),(1068,9298280537015010918515),(1069,1008923974476628057),(1071,9298276030114432434290),(1072,1139547607540310130),(1073,309519165923766780675810918429),(1075,1504264404458881094),(1076,1026942225639678146),(1077,1139547610090455154),(1078,9187491977384999534737),(1079,8412692696941886718105),(1080,3383599),(1081,11585361481450796834863),(1083,8412728728488691384474),(1084,1794195),(1085,864776897878794299),(1086,1139547607271882866),(1087,991347),(1088,8080637759277235257459),(1090,16644751542),(1091,92919940644918),(1092,11142315338119512449038),(1093,9298276030114096889970),(1094,118209782169742),(1095,123709488234649),(1096,1504264402646474766),(1097,1022604971449958754996294475818),(1098,118211527385238),(1099,986407080079843475),(1100,842273745968218226),(1101,139104596893867),(1103,1121523864993988761),(1104,1139547609016713330),(1105,8412683683694915371161),(1107,8117553765422657036422),(1108,14429659278),(1109,14429667481),(1110,1508759207657734176),(1112,963850593868234838),(1113,12282183827),(1115,3514721),(1116,2892097),(1117,309514329630138468605683433504),(1118,29319845686888028321480733),(1119,2951812344557387202574),(1120,9187500966439627841650),(1121,8412584594056007590023),(1122,3383643),(1123,842274297670066290),(1124,9335043399328464011404),(1125,7707939638875323974224144726057020),(1126,3416379),(1127,7583834161),(1128,1134987379708313724),(1129,837755852756664378),(1130,1121517267923894353),(1132,1072111691360620170398830813226),(1133,9335079445721964413122),(1134,74960263545384967711719450),(1135,139102986444973),(1136,1135009371148263485),(1137,1121499123901980838),(1138,34154552733070276633559054),(1139,864793393506418749),(1140,64080595611984007657504902),(1141,981886983818297482),(1142,27808651491859996669722653),(1143,16980418780),(1144,138555109851260),(1145,117660630564928),(1146,819735405792378934),(1147,896319142465953906),(1149,138552827887740),(1151,1008911879848984609),(1152,3416445),(1153,1099002566443196530),(1154,136354475982944),(1155,842273745229897842),(1156,1139531114798833811),(1157,56524034345510701504708722),(1158,986393881913376832),(1159,869296994879168658),(1160,16980418748),(1161,136353804664890),(1163,12550611091),(1164,8080376546100734115868),(1166,6936818045460558168178),(1167,15369388146),(1168,1139516821147631770),(1169,968376736503914610),(1170,12550815883),(1171,2892079),(1172,846779546565165170),(1173,8302016733896340799603),(1174,7932924192900087103622),(1175,102814740168794),(1176,14430003350),(1177,136352328237120),(1178,136354475720800),(1179,123157516910679),(1180,12987070831177367224352),(1181,842274297670320242),(1182,19647258394225192422604814),(1183,14698602643),(1184,3383631),(1186,13087727702),(1187,1139547610493419634),(1189,120410953179289),(1190,10537320587),(1191,1139547610761625714),(1192,1121499123834757255),(1194,7121253957695216934927),(1195,58639691414322749289676938),(1197,1139534962686836850),(1198,972895731307430035),(1199,1013429227600052344),(1200,102814740168732),(1201,3481969),(1202,1139513522008572042),(1203,1135030266030686301),(1204,138555109695602),(1206,1139547610090717298),(1207,34156139382775536758947882),(1208,2974017),(1210,118761685803158),(1211,106665581437085),(1212,3121515),(1213,118210050629785),(1214,32342344757422825721176078),(1215,102816753819802),(1216,1135044008248418419),(1217,11142315338119445266446),(1220,55616786497414924738887814),(1221,19647258394225192691040270),(1223,1008926723457204320),(1224,123709756645515),(1225,7932780074412939157537),(1228,3481963),(1229,32644945066126123295170586),(1230,139103322112157),(1232,309519165923712734181814820878),(1233,1135026963334570077),(1234,14698438810),(1235,123154966773809),(1236,1139544860908855483),(1237,15369683059),(1238,9664208945),(1239,79169199677487),(1240,14020088508102268911676),(1241,102816283836459),(1242,1026919682631098536),(1243,1098993770350174322),(1244,13577366650333239574576),(1245,68917073748282960992985282),(1246,7084252354570109820987),(1247,118211594215559),(1250,8412728726839155589314),(1251,8043730777923791315082),(1252,9187505493132019597506),(1253,100616455241779),(1254,1116998273120706712),(1255,7084387452663326171179),(1256,75264192587193745604616345),(1257,8412728729038447247554),(1258,972895730300936330),(1259,136903694032953),(1260,4612167953619255377949),(1261,12953493680),(1262,1139547610493157490),(1263,62871522186868501603516555),(1264,3122240455364105195389349438561857214248787978),(1265,1008911880117420065),(1266,8338874179505261527154),(1267,76171477238713925323776114),(1270,10335953035),(1271,8338770595064497520754),(1272,8412701704137785655410),(1273,15101264077),(1275,134152969150578),(1276,842273747041992818),(1277,869297544030929050),(1278,14698127510),(1279,15101296841),(1280,34155733468816078933450784),(1281,14020088509751939129436),(1282,1139535512979595432),(1283,5132066194291778466918991987695730),(1284,10268778631),(1285,9335151504415446753448),(1287,1139531664957284466),(1288,1139547609687883890),(1289,1139516821147566234),(1290,1139534962821079154),(1291,1032495794575179479632694444058),(1292,16644751475),(1293,14362820723),(1294,120410617782426),(1295,626472621544328260508475113586),(1296,123709823754385),(1297,1121520016703504534),(1298,139104597278893),(1299,120960977617100),(1300,11806479192865420607517),(1301,120960977576075),(1302,120409141239986),(1303,4169401060405654667278),(1304,13356005721448725102666),(1307,12765709902292852490266),(1308,29319845736440270149648410),(1309,13577312604388260847663),(1310,14698127502),(1311,1585329197751697440),(1312,84672462856331),(1313,3579064711052293357600),(1315,9335174022963675136194),(1316,139101174431901),(1317,1139547605325471858),(1318,100616656593031),(1320,963869287847886963),(1321,79172353777679),(1322,118761685926023),(1323,136349911769116),(1326,1121521114134503538),(1327,16644595799),(1328,1017931725567844466),(1329,1121520017039089872),(1330,136903694753961),(1331,9335169500119573962904),(1332,1139528917520367730),(1333,7785363769252576936051),(1335,16644489331),(1336,12952510513),(1337,68916852364833878982623346),(1338,107214867447922),(1339,68916815462319288170643570),(1340,76473745587107379573063794),(1341,1117010915222438008),(1342,1121515067424546930),(1343,8412701704139664703602),(1345,120410617364619),(1346,1032495794575179479080858001434),(1347,6899902032168378056819),(1348,1558330689396105298),(1350,106115422896285),(1351,76473561164708137047490754),(1352,986406526230020210),(1353,968354193495605302),(1354,12322934006825852723217),(1355,1657386792527601681),(1356,12323397936965328486480),(1357,37782326473739374294351901),(1358,1013429227600052279),(1359,136905574080728),(1360,14056981996249688064074),(1361,58034195288653183261827114),(1362,1008889885924794401),(1363,8265109705263225643104),(1364,4169401058205691854880),(1367,120956816359563),(1368,124806851911818),(1369,106114483200145),(1370,5111627788824797183853636775968800),(1371,34156139193600159798001681),(1375,12282175630),(1376,8117522241875204046988),(1377,1657386792259428400),(1379,123708816728209),(1384,4612172466017123393565),(1385,1228815),(1387,139103322112205),(1394,12765561280206010277917),(1395,136904298832025),(1396,4612208486017445355549),(1402,1445717609303212064),(1406,1139544860908806301),(1407,118207835914375),(1414,1558304301117038618),(1418,34155991687204313848217632),(1424,66498742345067553988214924),(1425,118211594018951),(1427,118761685434503),(1429,1228827),(1430,309519165923712737481087778833),(1431,118761685926041),(1432,9335079443521531822237),(1433,2744641),(1436,9187505493132220842129),(1437,101167351947411),(1441,136905573728425),(1442,14497276039),(1445,8412728729037172129949),(1446,136903627710614),(1447,9187505488733838868674),(1448,118761685704839),(1449,9187505488733100589209),(1450,136902151110809),(1454,11806479192865622065184),(1456,1139547610493149365),(1458,9187523508080217874633),(1462,29319808829428677921341469),(1464,120410617757883),(1465,136903694672041),(1467,819754099772031030),(1470,981904030141407378),(1471,12550643854),(1472,1630361895557619754),(1473,1589821252104241226),(1474,29319845736440270149992480),(1475,842273196279382070),(1476,4169401058205691543566),(1478,106114684625049),(1482,7121294492848293650486),(1483,1121530462734917785),(1490,14698340499),(1491,14698029195),(1492,869296444452053046),(1493,76472970792326687394119834),(1494,1360178899908419598),(1496,106665245892762),(1498,19647258443765338347929626),(1499,9298023808193931870364),(1502,968380584526274698),(1508,11806208973588706598929),(1510,12214730839),(1511,14429937811),(1512,5608490317826732245016),(1515,76473561110659443088392348),(1519,15369437304),(1520,96718234826095207838384153),(1521,4612194984013112664081),(1522,8412701704141543784598),(1523,139102919409821),(1524,100615448510550),(1525,963870386017198219),(1526,824243403734728790),(1527,873799495061749898),(1528,100065759387672),(1531,1657386792259026961),(1534,12550643862),(1535,12987070831177165439005),(1536,119861130215514),(1537,1504264404458881038),(1538,837768498281513018),(1539,120409074057386),(1542,103366643785867),(1543,864790096045736000),(1546,864793943195304000),(1549,995415378779332754),(1550,100616455241875),(1552,1008891537675518010),(1554,1585329197751664672),(1555,9150566928848098377817),(1557,309519165923618152542258733070),(1560,14429692051),(1562,968374534997622918),(1563,9187505475537685807239),(1565,968374534997680271),(1567,120409141239978),(1568,12282110087),(1570,9298172442927037055132),(1571,6936818046562083356826),(1576,139104597016748),(1577,6789199049178161004692),(1579,1135028616763613340),(1580,1135030815786868892),(1582,8412728724089973784721),(1585,9187577554575019221164),(1590,12282282131),(1591,14295900304),(1592,6752183951195412414550),(1593,8302021236950171861131),(1594,1008889886528970839),(1598,968376736503939206),(1600,100062068351030),(1603,8412728725739174199490),(1606,1008925627905581208),(1607,10268844167),(1613,103916131229846),(1616,12282208403),(1620,12349530259),(1621,10537255051),(1622,12282183833),(1623,114358941212808),(1630,34156102444244243623182365),(1635,68917073748281861346967709),(1636,13577366650333239451665),(1640,1026919682631073959),(1644,9150566931049000927325),(1645,37783101309056312685330464),(1646,990912328102273181),(1649,68915671629080378624761991),(1653,136903225057464),(1654,968389380887724179),(1655,968375087236694151),(1658,873798944500670602),(1659,1121521114201645228),(1664,19647258430254539801411598),(1665,810742502202212376),(1666,106664977424522),(1667,98967590600810),(1669,139101241565341),(1671,11142315338119512449041),(1674,819735405792378995),(1675,1139516821147631786),(1676,837769589873303595),(1677,1116972981198831731),(1679,67707889381477186628796509),(1680,1008905284121591904),(1683,136354475171936),(1684,12323244746403310125070),(1685,702645114417979425),(1687,9150598488137263153296),(1688,75264635291046463315312792),(1691,8264974609920868843616),(1693,11806425149670160719904),(1695,16711983320),(1696,105562780344367),(1700,76471716269583697118838918),(1706,1163291),(1707,1657386792259166225),(1710,53198934853679317580349574),(1711,950361788171845811),(1713,1139547609419489461),(1715,136902151151773),(1721,1585388572453380128),(1722,12987070839973862924320),(1724,1585386373430124576),(1728,9187505493131415535773),(1729,14020088509750865256508),(1732,2398346971401226027025),(1733,7158165463545855164550),(1735,105559626489920),(1736,864770297587687439),(1737,34156139337732941200875552),(1739,9298140877039728304144),(1740,1134992875521056829),(1741,34155733486830477442932768),(1742,136354073067610),(1743,138555109589116),(1744,136351656935452),(1745,14429905038),(1747,16643866711),(1750,96723363430780763346690080),(1751,136349106462736),(1752,118209782104209),(1760,1022417731935420554),(1761,14362214455),(1762,14362787952),(1765,84672462856327),(1768,810742502202245148),(1769,136905573605529),(1770,86321730297995),(1771,98967590600816),(1772,1135026959979126877),(1774,71637008782007446792429600),(1777,8043645193034236928064),(1778,117660630065216),(1779,12359881541468409315402),(1781,1026919682966642856),(1785,1116994970222714923),(1786,106115288629401),(1787,139104597057717),(1791,102262097961003),(1793,139101174407321),(1798,136351924568119),(1800,963869287847886903),(1801,237499880914958),(1804,106115422855313),(1805,864774698855833633),(1806,16644489328),(1808,16644751472),(1810,136353804320784),(1814,54408008319310178454085665),(1815,139101174341777),(1816,986406528176316550),(1817,9298122867041077305433),(1820,136902151053457),(1822,136353804419100),(1823,76170370100764090078830625),(1825,702645112270495777),(1828,56826155056903920744022156),(1834,7084391982655930638369),(1836,47153494035810483368894497),(1840,136904567431383),(1841,14497276099),(1842,74960559017599351705911430),(1844,968374537212289166),(1845,13577312604388730609711),(1846,1135009369000632363),(1850,118209782104198),(1851,16643940464),(1852,3579082722150455705617),(1853,869298094524932263),(1860,120409543901371),(1861,702645114417717281),(1862,14429593735),(1865,684626315714240545),(1867,114852565058373786924490781),(1868,44131105699797613446176793),(1870,1121522214183026840),(1873,1445714861195280458),(1874,102814740168816),(1880,10268819591),(1882,30908242657111673064529238687224348704),(1887,6862891440529069260833),(1889,12766281925968196763674),(1890,32342123342433154566053902),(1891,118761685377159),(1892,16644874295),(1893,16644489322),(1897,8043645186437167136801),(1898,1008885488482263073),(1899,940945658153299779342303985744),(1900,124526480426531339891343440),(1902,702645111867580449),(1903,8043483061248158343201),(1905,7181131819),(1909,106694824587215559564427344),(1912,1135030266232520905),(1913,972895726676861066),(1916,67705232969259177191153689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a443d089630679 0x1eb41f28c2500de 0x1ee416280370e9e 0x4fc2268afd0b92) (w 0x13543c085630f56 0x1ee405b830f0f66 0x16e537805b003a 0x8643d089810bc5)) (q (w 0x1ec44b189b91082 0x1ecc1f28c250d22 0x1eac00e8037089a 0x16c2ec87810ac6) (w 0x6043f3405b94de 0x1be7698d97094e 0x1d5a05bce590ead 0x3ee00b87670302))) (q (q (w 0x1f9a01cc039020d 0x23a2092c8e1137a 0x2e9c474412d8cd2 0x144c528890282b3) (w 0x169448141c58a1a 0x34fa0f9c5130a1a 0xdc40f9884512be 0x144c286890314a2)) (q (w 0x7ce0d281a70342 0x5ec650812d0df9 0x6841b681a703ea 0x1fdc1b98371034a) (w 0x3f442441f58e3e 0xdb417082e905ce 0xde207ec5110a26 0xdcc289850d1356)))) (q (q (q (w 0x151c197819283f3 0x1694421877f1076 0x1fd43b48e61108a 0x303c3e380fd04e6) (w 0x7cc0d281a70342 0x233c00181f9107e 0x69c0d08c0f107e 0x88c41f41f3834a)) (q (w 0x3a7423e8d3e83f3 0x7cc113c7af1d92 0x8ae2358b2e83e7 0x7cc28985a50c91) (w 0x8c673088450a1a 0x6840d381a51c22 0x69411881c4846f 0x8dc3d781a1034e))) (q (q (w 0x6841188a50838b 0x20ea118c1a5034e 0x18fc11c8003047a 0x1f1c07e83350c9a) (w 0x694118891f181e 0x3f60d081c5034e 0x303c07e81f90005 0x3f60d281a70342)) (q (w 0x10c5d28c4102b1 0x6940d0836d034e 0x7cc3fb837306e2 0x56c474404381fa) (w 0xdcc1b8836d174a 0x7cc11380430fee 0x4ac65681f482b3 0x68407e8c0f000a))))) (q (q (q (q (w 0x7cc02181a7034a 0x31f2021c22702b2 0x357c14b40fd80f2 0xde2095c1a7123e) (w 0x244418f84c71086 0x144c28681a70bce 0x5662888373034a 0x71669f84711d39)) (q (w 0xab4145814f1b35 0x16943d7884517be 0x69c0d08c0f0b5a 0x20fc021882d034a) (w 0x23bc0ac80030942 0x204c0e2884482b3 0x7163d785af0b52 0x1bf46508c410259))) (q (q (w 0x5e40c087af0e7e 0xc11181e508ca 0x1f1c0ac877f1076 0x1fdc1b9837106da) (w 0x6940d381a1181e 0x4b641f8043105a 0x5e438f897b0e7d 0x69c0d08c0f02fe)) (q (w 0x4b4021882d034a 0x7ce156889e82b3 0x210417089111091 0x1a4432a89631a76) (w 0x34fc2268c250d2e 0x204c1f2883b02b2 0x240c2d285ab108a 0x10c41685130a1a)))) (q (q (q (w 0x69c0d08c0f025a 0x364a021c83f034a 0x712096c4a70a8e 0x4aa021c0030086) (w 0x6840d3879b0b5a 0x10c0e387af034a 0xeac5c184e88257 0x20ec1f284a7089a)) (q (w 0xfe432488211a7e 0x16a414b8813108a 0x144c28685ad0b5e 0x1dfc02181c70f5e) (w 0x69c0d281a10256 0xc0c1a0412b907e 0x204c730884482b3 0x71c3d785af0b52))) (q (q (w 0x10e095882d0086 0x1eea095cb8309d9 0x31a092c12511c2 0x365c27640c78086) (w 0x9543f341a18df6 0x1f6c3ef87e10f76 0x1a4c2c341a58e66 0x19fa0d3c3ed1372)) (q (w 0x103401541c58086 0x7e602185e083eb 0x236a113c04306e9 0x10c43742318086) (w 0x92e0218876846f 0x271212ac0430d81 0x10c4e442698086 0x4e02180128527)))))) (q (q (q (q (q (w 0x22007c043001d 0x10c54740098086 0xaee0218b4e852f 0x972160c043075d) (w 0x10c434425d8086 0xb460218a468593 0x228a171c04316a5 0x10c59842ed8086)) (q (w 0xbf6021872a85ef 0x2f92188c0431755 0x10c62e431f8086 0xcf6021869e865f) (w 0x102a1b6c043186d 0x10c67143718086 0xdd602189f086e7 0x36021bcc0430c3d))) (q (q (w 0x10c4da43858086 0xe7602184d2872b 0x274a1cfc04314e5 0x10c66343af8086) (w 0xfc60218b4a87a3 0x16121fac04314ed 0x10c2a743f78086 0x103602185c68817)) (q (w 0x1822212c043190d 0x10c34544338086 0x11d60218dea886b 0x281a23fc04319a1) (w 0x10c29644818086 0x130602188c2894b 0xf12264c04313a1 0x10c41543c58086)))) (q (q (q (w 0x78e02181e2899b 0x13ca1c6c0430719 0x10c53f44d38086 0x8ee021823a89b7) (w 0xffa26fc0430ba9 0x10c40c43ff8086 0x13ce0218b3889df 0x1662286c0430d49)) (q (w 0x10c08d45118086 0x144e02186e08237 0x16da28ec0430d99 0x10c218452d8086) (w 0xfe021803e8863 0x26ea05cc0430171 0x28c47f40438086 0x18d4444833700f2))) (q (q (w 0x20c435a82230caa 0xc102820b0b96 0x1eac0e38cf70fb6 0x203c53c84ff0b5e) (w 0xaec21682c905c6 0x1fcc4ee85cd0516 0xf3c2a2882f0832 0x164a102ca11129e)) (q (w 0x81429982270a2a 0x253c1e787c50fe6 0xdcc47142059422 0xb42105c1a30542) (w 0x219c1ec87f107c2 0xb261a28349068e 0x1654261825d073d 0x14f42a285e7006a))))) (q (q (q (q (w 0x106416486710d5e 0xb261a683450692 0xf643f883e10d61 0x28c4359867510ce) (w 0x1fa43fc82c91012 0x16b42d485af100a 0x1ff41a68349068e 0xdce51887f88593)) (q (w 0x219c1f281791159 0x12ec26387f10e6a 0x14be1a483470942 0xd141348e311439) (w 0x153e16487a303a2 0xdf432583af092d 0x1b4c2a785a1112e 0xb243d1834503a2))) (q (q (w 0x156e2d388048a9f 0x1dba2b1c2e71769 0x2a8474b456b826e 0x12f440487350ffa) (w 0xd341a484a10976 0xb243d181c70fa6 0xecc2b545858ff2 0xece16487a3048e)) (q (w 0x15142a385791011 0x18d43cc800112de 0x1ef40ef85430d6a 0xd341a482230766) (w 0x1f4c1ad835706b2 0x1e1c16487a3038e 0xa4c3fe88050ff2 0x161427b85a7100a)))) (q (q (q (w 0xece2a787e9068a 0x15e225fc4bf0581 0x14f440485450a5e 0x71c3e9834d1462) (w 0x19c435782c90f46 0xd241d987f110ce 0x169c40287f9068e 0x126a29ec7fd0fd2)) (q (w 0x28c4404852f1c62 0x1abc0e387d30ff2 0x1fc443386d30ce2 0x1ff41a383490766) (w 0x74416487a3069a 0x169c3f443b38a7a 0xd2c1a4812a8a5f 0x20246f383d88257))) (q (q (w 0x11a453181ef07c2 0x1ff41a68349068e 0x202229ec3b30056 0x4ac22684a703de) (w 0x1fc41f28aa51486 0xd1c2ac802b0a7a 0x1fb40e387d30692 0x1e8c3fc82470ffa)) (q (w 0xbaa095c3b30592 0xd1c3f883e5154a 0x1e8c0e387d30692 0xbae38a87fd0592) (w 0x12441708111089d 0x1acc32a86870c56 0x3744048a310d6a 0xa2c1568cf705d6))))))) (q (q (q (q (q (q (w 0x2ec29187871276 0xd243fc812b0fd2 0x71c3e9834b069a 0x1e8c3fe83b30fda) (w 0x14f62ad812b8592 0x1244342899906e5 0xd341a488990222 0xb243d187fd0696)) (q (w 0x3b41d987ed1012 0xb243d1853d0fd2 0xb2407687a286e7 0x14f609588050a5e) (w 0x4a22a7c5230af5 0x2854325847f061a 0xdcc0db854f0cfa 0x15ec12382850392))) (q (q (w 0x14bc16487a30a7a 0x2022095c12b100a 0x1ed45188545129e 0x1ff41a683490ff2) (w 0xb246d187a2869b 0xbac06c816286e7 0x1244088888d0fd2 0x1fc443386710d06)) (q (w 0x1fb41a58349068e 0xb243d187fd0766 0xe34191834c82c7 0xfa440286f305a2) (w 0x26641ec85a707c2 0x355424886850ce6 0xd1c0b183730fd2 0x71c1a583450692)))) (q (q (q (w 0x1fb409582c90f46 0x2fda0b1c7fd0766 0x128c37989ad0002 0x192c3f489ed0b4e) (w 0x59c65080e901da 0x1f4c1ad835706b2 0x1af433b8635038e 0x45c39a81111282)) (q (w 0x19c4341834b0922 0x1ff40b1807907be 0xecc3f68349068e 0xb243d1812b0f7a) (w 0xb242fe87a28257 0xbc3c9844882c7 0x4743c1864b137e 0x4ac0918121023e))) (q (q (w 0x58c16487a301da 0xbae2d587e882c7 0x4aa0b1c12b02c6 0x2d4407e434b8b56) (w 0x88c33b844d032a 0xd241a388671552 0x1e8c07681c70fa6 0x3f63fe87870592)) (q (w 0x1ff44338b330405 0xd1c07e87bd05ce 0x5e41a587e90692 0x71c3e981630e6a) (w 0x3f63f882c90f46 0x1ff20b1c5a51009 0x71c3e981950446 0xbaa101c2c90f46))))) (q (q (q (q (w 0xf7c33b820301da 0xb243d18349068e 0xd2c3f442038256 0x80c03c816b01da) (w 0x1bca101c2c90f46 0x1cd40ba80ed1036 0xd1423484f70236 0x1e8c09581c70fa6)) (q (w 0x4ac0b180fd0592 0x1e1c09582eb0406 0x46e2708a2681fb 0x328462086690ead) (w 0x23cc01a89328257 0x2a8c2f687e682c7 0x36c4392417583be 0x26645c084ff14c2))) (q (q (w 0xb8416686430c62 0x1f942d3807f02ea 0x58c08282c50af2 0x12240ef8aa30fce) (w 0x1f5c17087e282c7 0x58c250802b070e 0x1f9c39983ab0912 0x1c920b1c1df1546)) (q (w 0x1284137841d0816 0x123c11c87db07f2 0x1a1c16786d90eb6 0x1ad435986350c06) (w 0x1f540b185450b86 0x122408287330756 0x4160ef8aa30fce 0x89a0b1c9510011)))) (q (q (q (w 0x4dc57f4175880a 0x4dc0758dca8407 0x3ac07288d08593 0xd162d7804a85d7) (w 0x36621a3ca2104d1 0x7a40ff894f0242 0x1ecc094844f1252 0x205c2d585af1c42)) (q (w 0x58a0ffc7cb05c2 0x7bc6ec41638416 0x25dc721420b8942 0x38745c284711c36) (w 0xd2622687ff094e 0x2bf470d86cf1709 0x209420c84711352 0x215c70e834b889a))) (q (q (w 0xfe459386eb0692 0xeac1c080eb0896 0xd26015884b104a 0x20c41a6c4691c39) (w 0x3ac59386eb0692 0x1d0c33487008693 0xd5e25383bf1cf2 0x98c19984ff1d45)) (q (w 0x10641fc82e10a8a 0x215c1a58a11006a 0xa34752868106ae 0x11343ff87e11c36) (w 0xc3d984710e46 0x209442583ab0056 0x39e44f687008697 0x25dc3408e430d9e)))))) (q (q (q (q (q (w 0xeac00187ff1d4a 0xd2c1abc8251096 0x38741a5c4710692 0x4ec34d43599062) (w 0x16b43d941398272 0x103c077831e8277 0x70412940ef902e 0x195430183350666)) (q (w 0x16ac07787b284a7 0x3be098800d0b5a 0x16bc018874d102d 0x3420983b686b7) (w 0x10f2077c0ef0262 0x1d32098c83110b6 0xdce35385ad08e2 0x22cc1d9c7b31b8a))) (q (q (w 0x5e42288382876f 0x1f843a187cb0d9e 0xe0e42a81c711ce 0xe0c418822b1c41) (w 0x3a9408e80bd0bee 0x3bc1db8111017e 0xe0e1d980d3000e 0x13aa1adc5ad06b5)) (q (w 0x20c442d86cf1c86 0x16bc61888168767 0xedc65087b2876f 0x21ac4ad82c2876f) (w 0xf666ff8d88877f 0x193443889831095 0x1e414581ab0666 0x5ac6548c6d0006)))) (q (q (q (w 0x38c3f088e702e2 0xb141c18723038e 0x288a1efc3b70e86 0x1ecc2d68e1d0822) (w 0x1ecc6e183df01ca 0x390c1ad441d87be 0xf7c3d9841d1062 0x1f2a1adc383076e)) (q (w 0x22621c1c35b179e 0x1f2c09780e30b56 0x2f341c1881706b6 0x13da1adc383102e) (w 0x2b5c21243838a26 0x15c419783f2876f 0x2e5c27d89f319d6 0x23221efc47d0572))) (q (q (w 0x3f44f0441d89aa 0x123e07e865e88a3 0x1321b0c0fd06c1 0x3f40c9404d81fa) (w 0x3f607e81428327 0x1954199828b1685 0x1b3c3f084eb0d2e 0xb8418782fb060a)) (q (w 0x2a7c2c941438832 0x10642718bd7085a 0xcca17dc1431422 0xb1433d87e103fe) (w 0xde414584890056 0x13ac34b865505f6 0x215c0a18a110942 0x23020a1c4890ffe))))) (q (q (q (q (w 0xb6c16f88e303fa 0x285c19981110516 0x91c05d87e103fe 0x205c2d787b3038e) (w 0x19542538489058a 0x50c49c868f0d2e 0x1c8c75288aa83ff 0x7dc19985b1051a)) (q (w 0x7de21b8771107a 0x1f84180851518c5 0xb842ef858303ee 0xbee24483490b66) (w 0xd2c2e683d70885 0xd2e0e385210a2a 0x36640a986e30a7d 0xbec1a587e103ee))) (q (q (w 0x12242d983491096 0x54e27f84a70bb2 0x1f820fbc3ab1095 0xbe41788743018e) (w 0x14040dd86a10c36 0x7640f38543072a 0x212c16e8771107a 0x28dc08881f70dc6)) (q (w 0x98c2c18d8305c2 0x1a6c0fb8b8507f2 0x54c3e6867d0692 0x1a5c32a84a70912) (w 0x1a3c480868d118a 0x50e0ff81431272 0x1c045aa81ad0989 0x390c0a881770fc2)))) (q (q (q (w 0xcfa0a9c74309c6 0xae45328b550f1a 0x7de180834082ef 0x29f40fb8a651bad) (w 0x50c0ac815283ef 0x31a0acc1f7089a 0x1d12063c1530242 0xc0416e8ea51d8e)) (q (w 0x5dc6eb8475043a 0x29f40e387b314ca 0x5640638143089a 0x164017892c818f) (w 0x3b444c82890892 0x3f2017c2470822 0x28a419a84ed0c26 0x1d0c327868f0d12))) (q (q (w 0x4440908a17091a 0xbc49489f905c2 0xac0f78857094e 0x1f843b8883d048e) (w 0x8740638e1b089a 0x36b2017c3f90912 0x1a2438086550cd2 0x212c1d5848b1cf2)) (q (w 0x10441fc869b0006 0x215c25387b3051a 0xbc226802b03de 0x386c3918489043a) (w 0x8741a480c70fc2 0x1ffc5d8402f8912 0x28741ab40599d4a 0x10fc23482bb1062)))))))) (q (q (q (q (q (q (q (w 0x1641808dd714ca 0x36c0e387ff1c3a 0x13ea02ccea50ebe 0x59a063c46b0706) (w 0xd2202ccea500b2 0x59a07ec059026e 0xd2402c415381d6 0x564075837482b3)) (q (w 0x80a02cc05901fa 0x74454140fd84a2 0x3f409c80ef0d36 0x221c64d82c281df) (w 0x91c1448129050a 0x215402c8e1d0b52 0xd6c07783490d36 0x13da07ec46b08d2))) (q (q (w 0x3f407781398056 0x5444bd8e1a81fb 0x22a20a8c8310fc2 0x215c253865700f2) (w 0x20c40a181ef005e 0xeac015805902a2 0x209407e84471096 0x91c23b402f81de)) (q (w 0xd22017c02f1c3a 0x3a9444c415981de 0x11340a181591c3a 0x20c40778825005e) (w 0xbe02c80fd02a2 0x3f6077834d06b1 0x122c0a082a50cf1 0x194c4628611116e)))) (q (q (q (w 0x36b46cc864d0c9e 0x39e438086690e86 0xd6c34d884b0756 0x1c8c146845908ba) (w 0x544253814301b6 0x215c1a481391062 0xc07e8e1d03de 0x1f8421b883d0f66)) (q (w 0xac017882500b2 0xbe01780ed01de 0x2a9202cc1c71729 0x20cc21940ef89c6) (w 0x5060fa8c1a81fb 0x2132095c1c70255 0x71c4874143838e 0x4a634a812882a3))) (q (q (w 0x12920acc1c71cc9 0x3434c41779066 0x1f4413f87c883eb 0x1bb20fbc7bb0f96) (w 0x3ad43d941ff965a 0x16bc47982c711f6 0x7fc3dc42038042 0x1ecc3d887a10f3e)) (q (w 0x8760e8849a83ff 0xa12152c67d0171 0xb0e12388c7123a 0x1644463892511a1) (w 0x2dfc40842f9848e 0x22644bf8cf500aa 0x71c123880b05be 0x3a40b542df85f2))))) (q (q (q (q (w 0x4cc09788d1120e 0x123c35442df85be 0xc0c27782dc85f3 0x1f7a17dc121151a) (w 0xb5400b4349939e 0x17142d785b485ab 0xd362d589448697 0x242a1abc5ab1161)) (q (w 0x7ae0c681eb069a 0x6740dc85370a51 0xd2c131434d83d2 0x6740dc85291a2a) (w 0x7ac47a834d03d2 0xd3c1a983630322 0xe4403d41b9831a 0xcd419b8c2504ae))) (q (q (w 0xda03dc64d0d1a 0xd2e0e381eb8b5a 0x3a3446884a70ec5 0xd366188d970cd2) (w 0x127c05c80570321 0x48c51e815b12ee 0xd3e49f81d1038e 0xd66746893f1231)) (q (w 0x71c1bcc6a7006d 0x100e23184028707 0x1cc470c81ad1c59 0x48426c442d9c72) (w 0x359c5598395180a 0xe0c71c8173085a 0xd040498e48885b 0x26c44bc87768127)))) (q (q (q (w 0x1d8c1a68dd70d76 0xc6446885ad069e 0x5a4001809305c2 0x359c71c8ab30352) (w 0x6a67468c310cd2 0xf9458688c51db1 0x375c468834d0d76 0x1d8c6b385ad078a)) (q (w 0x44409184339862 0xdc55986690352 0x38e4746817d038e 0x28ba22cc383085a) (w 0x113403c8a4b12ce 0x3943a6816b02ce 0x624762447589c6 0x1446ae82190006))) (q (q (w 0x11d434e808302d2 0x1d0c3a083e50756 0x11641ac873b0b5a 0xdc7468e39085a) (w 0x5ce1c18173038e 0xd660b58cab1325 0x1bfc1d580ab0e01 0x1bd42d6834f0df2)) (q (w 0x5cc695835900f2 0x2ae0be81c7006e 0x5ce135825f04dd 0x5f627184e71a55) (w 0xb5418a805303e9 0x30c45328ec71a06 0x5f46b3878506b2 0x2314246426b8156)))))) (q (q (q (q (q (w 0x1c6c71f84e90d1a 0xcfc088814b083a 0x2c8c1b6816707f2 0x2abc03982d51326) (w 0x113423182bb019a 0xac38b8d6704d6 0xf9c271832b0696 0x1e143728c3106b2)) (q (w 0x299a039c0ab02fa 0x1a9a055ca4906fe 0x1ce0e3803700e6 0x2a9a0a5c70d0e39) (w 0x166c0fa417d9862 0x59c0b48157009e 0x2aa135c3191492 0xd0427288610056))) (q (q (w 0x2f8c41842d58632 0x20dc18ac7c5105e 0x1d9c0aa800305aa 0x30c40908123023e) (w 0x556039817d0df6 0x9ac41b817d04c1 0x136403981550006 0x59c0b4815700aa)) (q (w 0x1d9a0aac07302aa 0xb145e78c2113da 0x191c41742619d1a 0x42440f873d095e) (w 0x8045eb426b8f8a 0x9ac41b811314d2 0x54400180731062 0xd0469b833e8227)))) (q (q (q (w 0x44c13588371c5e 0x3413081bd1062 0x1cf40b786fb0006 0x44e039814b02aa) (w 0x34841358313106d 0x806117822d1062 0x357404e81d30685 0x14400181130402)) (q (w 0x6f4746808302d2 0x1cf40b786fb04c2 0x276039814b02aa 0x2fc3028a4b143d) (w 0x1d9c0b380030b5a 0x6f4130809d02ae 0x1cf40b786fb1d1a 0x52c0e3803702aa))) (q (q (w 0xe741a3409d80e6 0x288c353411387ee 0x23ac09e8161017e 0x55e2d680b882ab) (w 0x58601b893f0322 0x16b404a8a9d09ed 0xdc0b08155158e 0x556746809d038e)) (q (w 0xac27b843f0b01 0x3a340c881618b5a 0x6440ab80e502a2 0xdc0aa816701ca) (w 0x556746809d038e 0x59c100c9a51779 0x25a2116c137180e 0x13645438c4508d2))))) (q (q (q (q (w 0x2ef41b38a13038e 0x5840b3822d179e 0x6e4116819102ce 0x13ca0b0ce8d179e) (w 0xac2c0888b06a6 0x345c16c82ff0b5a 0x2f3c0dc822d0322 0x97c17e426b9d1a)) (q (w 0xb4c1a0833f045e 0x55470c816104d6 0x55604e81c7006e 0x13dc0b0c5ad0055) (w 0x277c1f78269045f 0x27b4089805118b2 0x5540088669174e 0x55604e81c7006e))) (q (q (w 0x97e377816f0e61 0x13dc135c4690d4d 0x4d42d6802b058b 0xb5604e81c7006e) (w 0x71c01b841b0589 0xb540b48057013a 0xb160e380370b5a 0xb5623083d11581)) (q (w 0xb66380816f0e85 0x12e4015846914ad 0xbf621284f909f6 0xf43a48be30e81) (w 0xbf413584f70a26 0x2740e380370dce 0x1cc0a5815504be 0x144c2858dae807b)))) (q (q (q (w 0x5bc13584f709f6 0x2740e38037007a 0xb64039814b02aa 0xf60aa80730296) (w 0xf437a816f0e6d 0xf60aa80730296 0x398c4af85a513c9 0x71c1aa835306ca)) (q (w 0x29ea12fc09d1862 0xe4c28584450b4a 0xfc404a84bd0282 0x9ac27b84fb0996) (w 0xb1401e8c3104be 0x55404e81c7006e 0x97e2d48036807b 0x6e4116426b838e))) (q (q (w 0x106a0a9c13702a6 0x54c02a80570286 0x4dc0b489a50496 0x5bc3824143979e) (w 0x315c1f941538e8e 0x13dc4f984fb0a22 0x1cc0a5815308d2 0x27401e814302aa)) (q (w 0x311c0fa407384d6 0x185419f808700aa 0x1cc5bf81210606 0x16d201ec03d02aa) (w 0x1ce1b2843712be 0x16940a9409d8b52 0xf601e80028287 0x2520a5c34709ed))))))) (q (q (q (q (q (q (w 0x8420a9c3f10c1a 0x55c01b41558b06 0x130401c800882af 0xdf4113403981be) (w 0x21c128802a81bf 0xf445588a900a6 0x130452480ce845b 0x283c04380070072)) (q (w 0x36c121822d11be 0xf445588a900a6 0x2e3415a8c528073 0xe2009c0b10026) (w 0xe60e380370b5a 0x9342d6886b051d 0x10471780130322 0xdc70180391d1a))) (q (q (w 0x22a402980db038e 0x4f201cc03d1156 0x3a3404481110866 0x25c35340418d4e) (w 0x22ac0298013032e 0x36c45489311d1a 0x2c41b981988163 0x3a3449888ab00a6)) (q (w 0x222a058c0db1152 0x1a9a067c191031e 0x8b64548ec708e2 0x51e19f81471311) (w 0x65c3b382071bea 0x22ac45480530026 0x36c49880b1018e 0x71c01b803d045a)))) (q (q (q (w 0x11c4217826e8027 0x66420880bd0e9a 0x71c01b822d0026 0xe445588a900a6) (w 0x4e01e80db1262 0x41c2378a090f21 0x276c19f826d0216 0xabc0cf80db1152)) (q (w 0x382009c013007a 0x16b4009403988d6 0x20da009c1c7006e 0xf63f387070302) (w 0x2314346861709d1 0xfe4769806f091a 0x8842ab882e80df 0x1f1437d87db05d2))) (q (q (w 0x2c8c226803d00de 0x59c08880791d8e 0x25ec07589fd0006 0xf6009808513c6) (w 0xc72037c4711d8d 0x2428184070282 0x1b4c2eb8ec70206 0xde41438a4d0512)) (q (w 0x278c4fe897b007a 0x21400380130072 0x59c0378027003e 0xf4c2f8403981d6) (w 0xbdc08381db02be 0xf406585fb0636 0x11bc11b846b13c6 0x4c01c819f021a))))) (q (q (q (q (w 0x7c04280eb0016 0x11243c9844a8073 0x3ac01c816a807b 0xa241698e888073) (w 0x7ac0db85dd02ce 0x3ac0058007007a 0x2bc16c40b18702 0x23fc090870d0a9a)) (q (w 0x4c746816b02ce 0x32e01c80eb000e 0x1f643ef83e91d89 0x1e43dd86f10fc2) (w 0x167437f41039a82 0x40c0bd86ef0df2 0x1e438680031a82 0x4c746816b11fe))) (q (q (w 0x444065803901d6 0x3ac1c0844b03a2 0xe607581670162 0x1cca058c49502cd) (w 0x32e74586f102de 0x12641a8843109ed 0x142c0a14103897a 0x13ec25b851d065e)) (q (w 0x4c080870d09ee 0x31cc7458756820f 0x118413480430816 0x40449f8039020e) (w 0x59c06d80ed0206 0x6440ab41038026 0xe408181351c62 0x38c40f54103927e)))) (q (q (q (w 0x41e08181d10072 0xe434e81710d55 0x2e9c745410d927e 0x1bc2086c10d1156) (w 0x22ac386816f174e 0x4c08687330eae 0x137a086c93f0072 0x22ac25e89ff0a5a)) (q (w 0x50e06d89fc8283 0x101408381410219 0x27f2081c10306a6 0x1d9c3ab817f074a) (w 0x40c49f80390026 0x50c5d388fe820f 0x41e0818013020e 0x59404180b70ecd))) (q (q (w 0x41c0da89e301b6 0x40c49f80390026 0x48c05b898e820f 0x24fc0818107026a) (w 0x1d1a05bc0390026 0x11c42d285e902f2 0x2dc09e80bf165e 0x1602081c013036a)) (q (w 0xda083cc6d0a4a 0x40c225810706e6 0x2fc05e81b501b6 0x40e05b8013027a) (w 0x24d2086c1050fbd 0x2fc05e844b020e 0x40c59784711a4e 0x36c05b813d017e)))))) (q (q (q (q (q (w 0x36c0b38013036a 0x5aa05ec013036a 0x36c4f180bd0106 0x5f405ec013036a) (w 0x5342d682428207 0xdc009814902fe 0x4f608180bd083e 0x4c06d80ef06b9)) (q (w 0x50e07781488283 0x19a408181410279 0x73c0224103817a 0x122022c09f0146) (w 0xf240224049823e 0xac0a784d71de2 0x50404180650092 0x50a024c03901b6))) (q (q (w 0xa8a032c0bd0026 0x14e401b40a3823a 0x16ec0ef86ba827b 0x21ac46884a705d2) (w 0x6440098757027a 0x107c0aa80030072 0xd940c781910ec6 0xe46ea80710146)) (q (w 0x107c01b80b70b5a 0x375403880a30ea6 0x1940b08b2b0072 0x40c024841f006e) (w 0xbb2032c0bd016e 0x1d5c077893101be 0x375401c80131862 0x2f405b81030092)))) (q (q (q (w 0x12605e817d00ca 0x4c01c8c3101f5 0x4c47f80db129a 0x13da024c0bd0092) (w 0x2f42032c26902a6 0x1bd4498822b02f6 0x10dc1a980110faa 0x89a038c0390026)) (q (w 0x36c1158895084e 0x2f6065870c8147 0x13dc00980650146 0x1eea051c07104d2) (w 0xb5206fc6ef02f6 0x1b6235811f00da 0xcec0368e990ead 0x133c61884fd08d6))) (q (q (w 0x2f2036c0390026 0x14c4e340bd8026 0x36c11588a902ce 0x1b421240ef817a) (w 0x382036c07101de 0x11ac45588a90132 0x65c0bd85b9074a 0x4c3ab80170336)) (q (w 0x26661880710072 0x28a07dc8ab0c51 0x32ac02780fb099e 0x3bc0368099023e) (w 0xafa036c049016e 0x42c01d8db10336 0x2cbc21584010812 0x206c01c8013065e))))) (q (q (q (q (w 0xee06d846b12ea 0x13f401580b10455 0xee06d846b0076 0x295a04cc02b09f1) (w 0x13e41e885e902e2 0x346c2348013002a 0xe427d84690132 0x14e204cc03b0e1a)) (q (w 0xdc0b88dd1071a 0x1d5c0cd8199032e 0x176c01c80131b62 0x2c6072895c8147) (w 0x1a6c11189a11a0d 0x66c0cc819711a2 0xc05887570ea6 0xcbc1fb80a300f2))) (q (q (w 0x398c1f080390026 0x36c412f40a38e1a 0x28c134895f002a 0x2dc01d809907de) (w 0x119204cc06d0092 0x2dc11740a38446 0x9a40068db1006e 0x1b404c801107de)) (q (w 0x1a402240b18092 0x223c27d846704d2 0x2c404180110072 0x126024806d0132) (w 0x3ea034c47103dd 0x1a9c2d686b1012a 0x36c05e8169009e 0x59c076803713da)))) (q (q (q (w 0x340a027c0490266 0x65c0cc817b1152 0x1c400b80870336 0x4c0248bcf0eae) (w 0x252c01d406d8072 0x7e42a6403b8092 0x1245e787570076 0x2a4c04e80390026)) (q (w 0x1b40248039179e 0x194212403b809e 0x98472a8166809f 0x4c0da89e301b6) (w 0xe601d80490072 0x23fc0be817f0291 0xec01c897b01e6 0x1a6a009c0130092))) (q (q (w 0xc009834d1b36 0xa345e781b91002 0xee1008c068073 0x23d44bd80390f09) (w 0x48401d8089083e 0x2ff40758bcf0372 0x311c19f40398cd2 0xe40a483030126)) (q (w 0x3ac33481690372 0x2f3c4bd812104c2 0x6a429c403997fa 0x1d4c20f88f50112) (w 0x19a406d8e8d1862 0x14e471c80408077 0x2acc20f88f50083 0x3a343348c310246))))))))) (q (q (q (q (q (q (q (q (w 0x66c067403b8076 0x59c09180408093 0x107c47a8ab30076 0xee7468c310cd2) (w 0x1d8c26688bb11a1 0x66c0cb822307ca 0x16d434d80b90056 0x10dc01885390b5a)) (q (w 0x6443a988f50026 0x19a401d81490006 0x5f420f8e8d1862 0x19a435d40398072) (w 0x1aea020c16701a6 0x323c020811f023a 0x188476a81790e82 0xb1a020c4e30fbe))) (q (q (w 0x4c0208065838e 0x14c05f86ba8083 0x36c59788ab164e 0xb1c76584711152) (w 0xdac1cf406d838e 0x2874038c2bb0476 0x1fec2d681d1026e 0x22603281c70f62)) (q (w 0x16b4018857f073d 0x16b405c84030127 0x10403280890f92 0x85a044c1c70f62) (w 0xa2c13b8a5d1366 0x641d440958b5a 0x3dc06280c30716 0xbd4517809501ea)))) (q (q (q (w 0x1b439088390eda 0x1a5c30786350006 0x12a4276868d1282 0x71c3d889770e82) (w 0xf9402088230ff6 0x662f980891096 0x123435d83f90659 0x148400c81110266)) (q (w 0x13b434688c5179e 0x1fec4bb87410952 0x212c1f280411046 0x181a00cc08900ca) (w 0x372c0b686ff004e 0x112c1fc8a390222 0x25602080eb0702 0x1e4214827708a1))) (q (q (w 0x1db4520816d0dfe 0xc03687211072 0x1a5c30781c70f62 0x10441184a909da) (w 0xeec226884b07ca 0x22403287fb0576 0x39ec6834047808e 0x360c21d852905c2)) (q (w 0x21442c185c90b8a 0x10fc220896d04c6 0x25435d8133008e 0x2f3c00180190f9a) (w 0x12a4276868f1202 0x1ec42d689770e82 0x10441187fb038e 0x224032884b07ca))))) (q (q (q (q (w 0x1e42144019889a 0x4cc52083b90dfe 0x11e06880030082 0xe8451c81110edd) (w 0xe0404a844b07f2 0x34413d80470d76 0xc020844d0032 0x25dc3a084a9179e)) (q (w 0x71c3d885ad1096 0x22441180650ff6 0x1aec1808c0c8033 0x29945a28a7d1a0e) (w 0x16b40328bcf0032 0x2a1200cc1c70f62 0x1ac3a0811705de 0x9343e48403019a))) (q (q (w 0xa9c37f4047838e 0x11a035c18900fa 0xddc22183f91512 0x2504462806b05ea) (w 0x1aec428868d0d1e 0x29f40f784ed1a0e 0x82c5328b450e9a 0xf9400c87c90062)) (q (w 0x1042d6802b1096 0xc03681c70f62 0x6604480651046 0x11e0e2811f03e9) (w 0x660e380191d95 0x952031c1c100c5 0x1960f789470a66 0x1cf2035c2e50669)))) (q (q (q (w 0x21841a0406d898e 0x69c3764089862e 0x1ec412087b2812b 0x1fa04cc79f0e5e) (w 0x86c12940b18f82 0x2f60098a18816f 0x1ee1f2807b0abd 0x30e1f184b309d9)) (q (w 0x193403586bd00f5 0x60c3cc877080d7 0x316016888480f7 0x12dc25c8043073d) (w 0x34625488ec8087 0x15ba036c4bb00d9 0xba449e40d3878e 0x3d62cb822681df))) (q (q (w 0x1fa07bc5ad00b5 0xac03440fb8b5e 0x40e2368b6480d3 0xe7a085c25d00c9) (w 0x4761b4836b08da 0xeba09ec3770b41 0x2a6a0a0c4f70cb2 0x50e57484af0ace)) (q (w 0x1c60e883c300e1 0x16615c8059067d 0x5042798479075d 0x5261bb808a8283) (w 0x2fdc44881ab0a56 0x27fc1f9414d842a 0x104417414f89f2 0x51600981448083)))))) (q (q (q (q (q (w 0x644174153806e 0x25b406081508033 0x161c3e540c190d6 0x5463e186ef0fa2) (w 0x69a052c0a50e5d 0xad40554155844a 0x22463140ab9492 0x22606084190a2a)) (q (w 0x46a060c5ad0d4e 0xd3c05c81d10afe 0x1a9c07d81c70806 0x51a08dc0c10b5a) (w 0xae445580db045a 0x2c9a0a3c47114ca 0x1f4417588d10062 0x1bba0abc5af00fe))) (q (q (w 0x5a0afc7c302aa 0x57c0188be3168a 0x55c00185af00fe 0x57c3e84157808e) (w 0x55c53280310006 0x1fc618803b1ace 0x39e400141578b5e 0x209438083ab094e)) (q (w 0xec0a3815710ae 0xaca01dc5af00fe 0x23144b189011dae 0x28fc34686910d1e) (w 0x27620a3c9a307ca 0x215c41287431dc6 0x1a9c01d81470f96 0xee06080190236)))) (q (q (q (w 0x1fa07dc1bd01f5 0x3ec49b860502fa 0x20dc00183150df6 0xee0e380c10076) (w 0x18cc45b8d7311bd 0xc11281891112 0x38bc18b86ed0682 0x29bc6b18a6516ee)) (q (w 0x643d5879f0f66 0x30601d81c700b6 0x2ddc02c80470331 0x26046b38b451862) (w 0x2642d58a6f00fe 0x3043dc805b0f56 0x2dda023c1c70076 0x237c65e8da10156))) (q (q (w 0x1fc016802b0f52 0x158404487b70b4e 0x1eac3d980190f3e 0x2f8c3764059838e) (w 0x28f43c0809b0157 0x28fa060c1c710f2 0x3043d484a71dd6 0x320402c87b90132)) (q (w 0x71c3d5879f0f66 0xee01d80470032 0x11e2d780310b69 0x217202cc03b0f7e) (w 0x4e2060c7cf03c2 0x1b6c41140fb88d2 0x32208dc8510e82 0x3d42e840c98026))))) (q (q (q (q (w 0xae426482e30a66 0x51e2548b0c81eb 0x4c0b3875d02d1 0x1660a2805882af) (w 0x16401b87a50075 0x16bc3f5403b838e 0x2b9c07a405980e6 0x16b4038850481eb)) (q (w 0xec35381c702bf 0x16b407d850482c3 0xec35381c702c2 0xec35385b300b2) (w 0x1ea408b858a80b3 0x4d45d4895682c3 0x237c1258d2f16ee 0x21e401689ff0816))) (q (q (w 0x71c02587a50976 0x1cb20b2c58f0ac2 0xedc37683e1044a 0x1ea41d588850226) (w 0x1e940018d1902ca 0x1edc2d287b30f62 0x59601d8059038e 0xbbc0b081c70189)) (q (w 0x1ecc2d281650f72 0xec025872f0f3e 0x71c02c87b10f6e 0x50e2b28142818b) (w 0x3d46b1832716ed 0x3d653281c70f4a 0xe6c1d781430f51 0x13dc27d80f50f72)))) (q (q (q (w 0x12c39787a5003a 0x2ac001401d838e 0x2ae0e387a50282 0x151c0558ad10f51) (w 0x1ec400e80890f72 0x12c39780c50f66 0x71c01d80590f3e 0xee01c86f0803b)) (q (w 0x12fa02cc1ab0291 0x61403d408986d6 0x2ae091821c80f7 0x151445b8d730af1) (w 0x31669d85ff0ca6 0xb845088ddd129d 0x16b470680c5818a 0xc3e5801d0f76))) (q (q (w 0x2ac3e140f58f8a 0x364c09284a1094e 0x151c2d780210bfe 0x9cc3e280f50fa2) (w 0x743dd87c90b5a 0x3ea055c0030f96 0x16bc01080f580e2 0x9cc05585a90f9e)) (q (w 0xf6a055c7bf0b5a 0x2a5c03e83e90a76 0x51405541438a96 0x5261128d0e8157) (w 0x840f780650055 0x2ac13985af0062 0x1a9c2d6827314ea 0x28c41b4161828a))))))) (q (q (q (q (q (q (w 0x59600988f28147 0x363c5f1803b0349 0x1f84055827311e6 0x1f6c0b087e70fbe) (w 0x740b28003003a 0xbe408a403b84e6 0x21c41c884210f32 0x1ac6128a3f0a92)) (q (w 0x1a5c3638ac31476 0x1df44238e6d077a 0x16cc0b080ab10a2 0xc01d82230d4e) (w 0x376409e804c822b 0xc445d83910962 0xf946128a3f0186 0x25044b188b71586))) (q (q (w 0x193432886531072 0x8408a8b5d08ca 0x16b413982230b5e 0xc01d81610156) (w 0x145c2b88274809b 0x74426d85a10126 0x1d0c4ec88250172 0x16bc01080310072)) (q (w 0x212c6ff8465135e 0x16b4139804d10ae 0xec35381610156 0x28c417404d8006) (w 0x2ac001804d1062 0xee0a2803b02c2 0x13642881430e0d 0x11c01080710271)))) (q (q (q (w 0x9cc2d786a70062 0xc601d80ab0b5a 0xee383817b0e51 0x11e39181710e85) (w 0x1c42018c1450061 0x5ec390409381be 0x1ba437c40a38dfe 0xdbc04440ab9046)) (q (w 0x1bb41f681fe8113 0x2e601887b3003a 0x1cf2061c01d0691 0x37e47f87670cd2) (w 0x1a5a08ac2530d2d 0x234c65640b7816e 0xdc00e832501fe 0x306c0f740ff8062))) (q (q (w 0x104c450413d96fa 0x63c10841458492 0x20b0c2910322 0x12b4255862d071e) (w 0x26c442081df016a 0x1d2439d87410a8e 0xfec05640018446 0x46c3ca8ae50bbe)) (q (w 0xab436540ad9046 0x85402c83dc816b 0x40e299810280b3 0x1ee405c80390131) (w 0x15b444940998062 0x22f43d4823d0942 0xe43978cbd05ce 0x34643d8854b0dda))))) (q (q (q (q (w 0x1e7c03588710c7e 0x32042de82230e9e 0x1ecc00e87a10006 0xa2205cca1b0062) (w 0x6ac03c87831cd2 0x21c46f987990426 0x1f3c3bc822300d6 0xc00e85a50bd2)) (q (w 0x17d208dc0b901da 0x2234188849d081e 0x10dc4a2890d04aa 0x35046c888be82cb) (w 0x32f41d587330256 0x1f7c06181650fb2 0x2d3400e8d8f0f76 0x4ac378416581da))) (q (q (w 0x1f7c0b7c1a517c6 0x363c2ee81650fce 0x2e4001801d0f76 0x15c549411b8236) (w 0x954188849d081e 0x3b4718816682cb 0xf20bcc0b90bba 0x5f607687830a4e)) (q (w 0xa2c223844d1401 0x6060768b3b017e 0x1a5c0c2cd791531 0x223403c81950cee) (w 0x3b40be83e50302 0x65422b417d8446 0x49457a8d3a8303 0x5f20c4c01d12ce)))) (q (q (q (w 0x2e4001811b02f2 0x35040ca411b9436 0x5e607680791876 0x215a0bec11b1ced) (w 0x30ec0b28d4101de 0xc4718888d00f2 0x1f2c00e87e10ffe 0x180405040ef86b6)) (q (w 0x1b3c08880510c8a 0x30ec20f888d10f6 0xd6c3f08219135e 0x294c0c040a181da) (w 0x11741fe4191882e 0x19145b680810d0e 0x1d0c3678111127a 0x30ec20f888d10f6))) (q (q (w 0x1c8c01180a10322 0xf41bb851f03e6 0x2d3434d80ef104a 0x3b43c181ab0bba) (w 0x1f8441e87710006 0x46c1ad87cb003a 0x8e50d80b902fa 0x24f40d58a6b063d)) (q (w 0x1e40b2883705d2 0x1fcc3e2898f111a 0x1eac076801d0fb6 0x1f40c040a18062) (w 0x20c411184170df6 0x2ed40ef882e8173 0x3be39e810905ce 0x107c01e83770171)))))) (q (q (q (q (q (w 0x2d3405080ef1942 0x3b42d288350bba 0x88c01887ab0f8a 0x8c418801d0fb6) (w 0x39d2011ca1b0006 0x2862268623168a 0x7441ba86d31c61 0x4ac08287d90173)) (q (w 0x1a5c31a81490de2 0x3b43ef80a1184a 0xc400e87bb0f42 0x32042de87b68143) (w 0x17ba08dc03101df 0x6c3cc8063037e 0x37cc035862510e2 0x16f43e787790c32))) (q (q (w 0xc4050822307ca 0x6e21b80030046 0x3b12031c0ed0171 0x4140958d411b22) (w 0x1f7c03187d90143 0x743dd87a11b1e 0x31404c40b98062 0x8c00180b90036)) (q (w 0x54445d80aa8133 0x19dc34b86c70f4e 0x107c287807d032a 0x18c1f280c50312) (w 0x2e4111809901da 0x8c001801d0036 0x26600e80b10037 0x2ae3ab890d1481)))) (q (q (q (w 0x2ac0db85891b95 0x18d430181490de2 0x1942268c250d2e 0x2ae3ea87df028a) (w 0x30c055816f0fcd 0x1eec00180230fbe 0x746c780310f42 0x2843dd40ab8132)) (q (w 0x286018801d0f42 0xc01180b18fbe 0x17a05cc01d1b1e 0x228444d80670926) (w 0x134c5b0827d078a 0x1e5c64685330ade 0x69420c806506e2 0x524378812b0106))) (q (q (w 0x1c4c3b086970c6a 0x38c06c8757121a 0x1f6405587df01d2 0x1e846c780990172) (w 0xc400e87bb0faa 0x6c03f80030046 0x19e001811b00bf 0x1e3c34b8ad30329)) (q (w 0xf94111807f0f9e 0xc00d805f00ce 0x21c456988888133 0x169c3bc884f00d6) (w 0x17c03f80990446 0x369a04cc0030036 0x95c172809103be 0x195431a8d3b00f6))))) (q (q (q (q (w 0x1e2c14c86970a0e 0x36422a8a01184a 0xc403383e50132 0x17c111801b00fe) (w 0x7943d840678006 0xc43cf80c50f72 0x19c001805f0046 0x48c65687108123)) (q (w 0x129c09287610f86 0x1b146c985ff116e 0x1f443e488410a8e 0x26606283e5003a) (w 0x250431a807b00d5 0x1e62035c2230cee 0x18d40d58b5d1cda 0xa2c34b82870caa))) (q (q (w 0x31d2055ca01184a 0x49205cce3303ca 0x34ec5ae804d0cd2 0x1a4432a863512c6) (w 0xf5405c8c250d2e 0x7407480e301b2 0x26403580c50446 0x17c03380910b66)) (q (w 0x8c001801b00fe 0x10e4569818080d7 0x17c04883e50446 0x1ac001801b00fe) (w 0x31404c806b0156 0x17c11180670122 0x8c001801b00fe 0x35045298ec48037)))) (q (q (q (w 0x3443a1841f082e 0x20944258dff0756 0x1f8401887b300c6 0x388402fc7cb003a) (w 0x19e001801b0046 0x962035c1351481 0x105c6a08a53032a 0xc43d9801d0fc2)) (q (w 0x6c001805f00fe 0x310434d40918046 0x6c3d9835b00d6 0x1a6a035c0910062) (w 0x3443a18c410cd2 0x20944258dff0756 0x743f0809100d6 0x6c3d9835b0f96))) (q (q (w 0x452035c0030062 0x12846eb813103da 0x3234299856f16c2 0x106403283710f2e) (w 0x1f2c00e87e1107a 0x19c02f8dff01b2 0x4d401180030ffe 0x1ecc03580e90d36)) (q (w 0x19e00d835b0062 0x215c21180b717fd 0x20f443d874300ce 0x216c3e5801d0fc2) (w 0x17c0358dff01b2 0x6c01180310f66 0x249c2a540678006 0x24620b87010ec2)))))))) (q (q (q (q (q (w 0x19c41283ab01a1 0x37fc04886690e86 0x36434d87231096 0x17c03f806b01d2) (w 0x1f843e5835b0006 0xc400e801b0f66 0x4242b1401b8046 0x77c36b841f0e7a)) (q (w 0x20c41118063105e 0x743ed8003120a 0x6c01887ab0f8a 0x1b4508405f8046) (w 0xb8417482e7106e 0x2d744b8877680cf 0x21cc141406b8446 0x193414581ab0c7e))) (q (q (w 0x88c69d81930c5a 0x81441b406d83be 0x1b417082e900ce 0x20c4001805f105e) (w 0x1eac3e287650fb6 0xc400e80230036 0xdbc1b2852c8037 0x53c4ff84f9195a)) (q (w 0x562011c4bd0246 0x17e5d28ba71882 0x48c51e815b114d 0x4343ec4067897a) (w 0x2afa048c12b00be 0x384a04cccad09e2 0x1bbc1f4807d032a 0x50c3e440ab8446)))) (q (q (q (w 0x45c5da40b78dde 0xb417387a91a32 0x29bc44282230e5e 0x743d0879f0096) (w 0x2c43ec40b98062 0x1bc403f83e900c6 0x17a43f280910b4e 0xc05c801d0f76)) (q (w 0x3043a340b18036 0x532060c05f083e 0x258c0608daf0396 0x18fc4a088c51202) (w 0x1934327865110e2 0x88c05c885d16ba 0x3062d287cf1432 0xe9c4148be70e8d))) (q (q (w 0x362445f8ec505ce 0x213c6d781cb07d2 0x1f3c06081131be6 0x30611185a51432) (w 0x92420881070895 0xeac05580c39b62 0x18c07687c30f92 0x30a055c0b91226)) (q (w 0xffc71e40c381da 0x1b447882e105ce 0x169c3bc884f00d6 0x17c061807f0d5a) (w 0x30405580b90062 0x1ae00d80030162 0x1b4c2f383d70a51 0xa401383cb03aa))))) (q (q (q (q (w 0x154c4ce8e750cc6 0x3b4650816b009e 0xb2a027c0630056 0x18fc0d580c39396) (w 0x45c03e864d127a 0x1bfc41182e71792 0x60c31640c58e82 0x3460ef822300da)) (q (w 0x1b9c39d83e9011d 0xc406280d105ce 0xe84294408f8446 0x9c36981d50512) (w 0x39d43318ec70052 0x3b40478ca102d6 0x8c71e406380c6 0x3b14036882905ce))) (q (q (w 0xfa403e8779109e 0x18c03f8e250b4e 0x88c06080ab00d6 0x6c01880b90162) (w 0x13c42b406b8006 0x37fc4c588e705d2 0x38846d88d4114a6 0x1f843e5835b1cee)) (q (w 0x74001806b0f66 0x13da027c01b0062 0x1ae23486b10a16 0x1af435b89d70abd) (w 0x2844092408f8c9a 0x494118801d05c2 0x88c55a40ab803a 0x2164076852b0f42)))) (q (q (w 0x1ac427b881b07c2 0x11a4018801d0226 0x6c02785ab00fe 0x16ac03f806b0006) (w 0x2c52035c01b009e 0x17442e6828b0a56 0xce42b883e10446 0x74286886d09f6)) (w 0x13c0a0838d0006 0x58c01b00d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,284383375906949729694021266730466922839906483685294108),(1,46),(4,98967590600839),(7,98967590600843),(9,1761313),(11,657604719695413264),(12,15033966698),(13,15033909280),(14,1581242),(16,14362787926),(17,1013430324963811472),(21,121510666362994),(22,986406528108871734),(23,118210050277488),(24,1523767),(25,82209907429036953385967623),(26,9335174027361251942514),(27,12214255649),(28,123159732002961),(29,9297843639466133561377),(30,8043748798918967836787),(31,123709756555421),(32,15033253921),(33,8302030249097900343410),(34,62871522002217068389302406),(35,702645112270233633),(36,76171477094560799264915570),(37,123707273224246),(38,7464753769373254538540397038673967),(39,136352462487584),(44,827035228701822136277371576334),(45,119309226369078),(47,1117013117131743377),(48,6936768500368373817357),(49,35726775368035473209310567498900693024),(50,9335174018015268716658),(51,123709756252304),(52,9335174017465445458034),(53,873800590009704480),(54,249105636377244114334683364944168351973408),(55,1121514514984067207),(56,9187491979034468302962),(57,123709488128120),(58,58034084702790174990802991),(59,1139547609419292786),(61,166030618255395),(63,14362820694),(68,1139547609620979906),(69,127556637737075),(71,8356969316130215917717508625653792),(72,5030517960476048495603379687874607),(73,7084387477407706595361),(74,30242857880608927872891971993631850528),(75,1121514517668626585),(76,106664977424537),(77,819735406262214710),(78,123709488128055),(80,56219256951664255678545967),(81,684626315311587361),(82,623976791680422656371444858927),(84,968376734759108743),(85,616562149021044129867422908477),(86,2329652158738987332084584165281590180397926292052699955229),(87,7084391977708732424256),(88,7969867240434549268512),(90,1121520015293997209),(91,7464753769370819568316616842625071),(93,8338910223695779127410),(94,16643940385),(97,94907429095759373452927002),(99,1013428126678720626),(100,704545),(101,7084252369418885275673),(103,623996740358795194363834056818),(104,30408402878081556925620527947286175776),(105,1139544862049927371),(110,1139534413333717165),(111,554655171647659662982215114780),(112,68010047157495888950247560),(119,614073269779742127537380515872),(120,9335169499568207233057),(121,1008911879848075288),(122,1121520016703373426),(123,14564114547),(124,9150593972439249518625),(125,1121520016904872050),(126,139103322202299),(127,1008908580105437217),(128,878307490923741217),(129,136904366022857),(133,9335174018015201607794),(135,9150566931048664883227),(137,1139534415212855441),(140,34155733486830477375823897),(142,1121516718168547442),(146,1135012671697158205),(147,5050854815561970706672098897944608),(148,8080520683831348519046),(149,100615851221056),(150,309519165923789312968807014432),(152,106393737231308272828285020),(156,1013429777423065202),(157,12214755440),(158,76473745551076383328977010),(160,1121520016971808913),(161,911224825362320089968539983889),(162,9335174018013053739122),(163,12765628837499559452698),(165,1013430876867412113),(169,1490977),(170,309519165923789312967598931985),(171,819739804778512417),(172,9150458859502760444038),(175,9187491979033058918455),(176,1098958582689349746),(177,1121499123834781831),(185,115461137539186),(186,8080642294216836841666),(187,626472621581239766906922287219),(188,8782815730633257514524709551988768),(194,7140235189417075700316158772772896),(195,7158165463546593362034),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(201,18943669318712983088976300106284654626),(202,1072111387911702669827462397966),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(208,871585958248666644077842006032),(214,136902151200949),(215,1324087979945549830),(218,1008911880117485601),(225,13356005721448725102683),(227,1581239),(232,120410953375858),(234,15638143161),(235,128103306305670),(241,869298094726135922),(244,11544125578),(247,1139547609688113266),(248,96718677764131256539545629),(251,623979815101776320324457324576),(253,136905640812658),(257,623986464415568535110386581536),(260,1139547609687761010),(262,1139547607271809138),(270,990912328974418034),(271,37783101309053562094067729),(275,116561924391106),(276,11544125594),(280,1139534415615557826),(282,12886352016),(285,75263565316830446589853810),(287,136355080052904),(291,102816619585650),(295,819754100241612915),(298,1139532216458084546),(301,846779546565181554),(304,1008924526581522528),(312,120960977551547),(316,7158178972145177116786),(319,309519165923766780676683456544),(320,34156139382768388725407758),(327,16980574263),(329,1121520016837673154),(331,9335151509363584729282),(333,102816619323506),(334,136903694680231),(338,8338914727844826472562),(344,1859699),(347,842257252689756246),(352,9335174018564219273410),(353,846779546632380530),(355,14362787946),(356,986406528444670087),(360,1139547610023592130),(363,8265006121920630620221),(367,1135009922716500082),(369,1121515617918664857),(376,123617277192009961460531234),(377,1139516821147631788),(379,1139532215182966941),(381,12953542813),(387,136904768463029),(401,1135012671898730652),(407,1013426478418247825),(408,134705409581170),(412,9298140903433980575808),(414,121510599155912),(418,123707273224279),(427,963850593868234867),(429,1204336),(431,2974049),(432,1769969634775760968),(444,16644489249),(445,1751947538879537158),(450,1121520016233611421),(451,27808651491857247890653213),(454,1121520015293784209),(458,98967590625448),(459,1049459124130234482),(460,139104932561077),(470,19647221496230696194383889),(471,1013431426891710658),(472,10884056434532260864010),(473,106393737249334766234435696),(474,1116998823077675152),(479,626465971271593633750669525106),(482,9335173996571838972018),(492,56219182975519731845693457),(495,9187491965289096224882),(501,103916131229862),(504,1013431425616593053),(506,8043744285425212391538),(507,1139534415279964305),(517,1013430876666085521),(518,1139513522344231051),(520,118211661160562),(522,981902380739747986),(523,15033565265),(524,139104933027954),(538,1139534413803233425),(542,12987372602589373497432),(551,846779546565034098),(557,12323893262000872570952),(559,1117015867252736089),(575,98967590600871),(576,626472924107878601790399668338),(577,136347495653451),(587,120960977617035),(614,76473745587108476802629746),(621,986406528109166706),(622,529867656659856667282709536800),(623,1013424278791012509),(634,1116998272919207993),(642,14362787895),(646,9335174021313803599986),(649,8302030246898474434674),(662,544757698065646745701106008216),(664,1621361843598065704),(679,1022419932032450674),(680,9187352347652528423050),(682,1022437522339414150),(692,1121530463204868153),(695,139104597278924),(696,136905641074802),(697,986406529451376754),(698,9298280537014675341427),(699,1017928977057505394),(701,842273746773524594),(702,1121511768218574962),(710,1139540463198052466),(711,139103322153074),(713,124259646742642),(721,1135043461982617780),(734,36574175444396339576037408),(750,102266863411315),(754,136355885326525),(756,136352327688256),(759,34155991687204313848209440),(763,1121496924475826326),(764,221199),(767,34156139337718097458356256),(773,3481873),(779,9664471121),(780,1837534626315943990),(787,1121502422705283248),(789,11806425149670160793647),(790,19647258394225192691089440),(794,3547439),(795,309519165923762277076183547933),(798,968376736503873600),(799,3383611),(800,2580783),(804,1099002568590942322),(810,3547457),(813,118761685459079),(820,10537279627),(821,4169450593403546238990),(822,1139534415481356442),(823,37783101309053013345042446),(825,3481935),(829,139102583791803),(832,7158178958401281769586),(845,80273610948720),(846,702641815480746012),(851,2031671),(859,11806425149669892284448),(860,1121515066753458290),(861,80273610948714),(872,9334921798841869369497),(879,5387097863744825712655),(881,3383659),(900,14362787955),(901,684627416971264024),(908,963876433465376912),(934,118761685409906),(938,1017933926738862194),(939,864771402066083904),(943,869297544567668850),(944,12986944724889504055321),(945,981864992377716826),(947,1008886590141939808),(951,102816283836554),(953,14161502355),(955,109412398870107955571154991),(957,34156139261156903793066016),(959,1135006073687965820),(964,4169450606599229603872),(971,136905573720233),(974,9335174021861613166706),(979,12323560071504010903566),(1025,76473561092630749182853276),(1032,76169411027718040785748122),(1043,139100771729565),(1056,111225787599529898595065903),(1065,117660630016064),(1068,9298280537015010918515),(1071,9298276030114432434290),(1073,309519165923766780675810918429),(1077,1139547610090455154),(1080,3383599),(1084,1794195),(1086,1139547607271882866),(1087,991347),(1088,8080637759277235257459),(1090,16644751542),(1092,11142315338119512449038),(1094,118209782169742),(1100,842273745968218226),(1101,139104596893867),(1104,1139547609016713330),(1108,14429659278),(1109,14429667481),(1112,963850593868234838),(1113,12282183827),(1115,3514721),(1116,2892097),(1122,3383643),(1125,7707939638875323974224144726057020),(1126,3416379),(1128,1134987379708313724),(1130,1121517267923894353),(1132,1072111691360620170398830813226),(1134,74960263545384967711719450),(1135,139102986444973),(1137,1121499123901980838),(1138,34154552733070276633559054),(1139,864793393506418749),(1144,138555109851260),(1145,117660630564928),(1147,896319142465953906),(1149,138552827887740),(1151,1008911879848984609),(1152,3416445),(1153,1099002566443196530),(1154,136354475982944),(1155,842273745229897842),(1156,1139531114798833811),(1161,136353804664890),(1163,12550611091),(1166,6936818045460558168178),(1168,1139516821147631770),(1169,968376736503914610),(1173,8302016733896340799603),(1174,7932924192900087103622),(1175,102814740168794),(1177,136352328237120),(1178,136354475720800),(1179,123157516910679),(1181,842274297670320242),(1182,19647258394225192422604814),(1184,3383631),(1186,13087727702),(1187,1139547610493419634),(1191,1139547610761625714),(1194,7121253957695216934927),(1200,102814740168732),(1201,3481969),(1202,1139513522008572042),(1203,1135030266030686301),(1206,1139547610090717298),(1213,118210050629785),(1214,32342344757422825721176078),(1216,1135044008248418419),(1217,11142315338119445266446),(1224,123709756645515),(1229,32644945066126123295170586),(1232,309519165923712734181814820878),(1233,1135026963334570077),(1235,123154966773809),(1240,14020088508102268911676),(1243,1098993770350174322),(1244,13577366650333239574576),(1247,118211594215559),(1254,1116998273120706712),(1258,972895730300936330),(1260,4612167953619255377949),(1262,1139547610493157490),(1265,1008911880117420065),(1267,76171477238713925323776114),(1270,10335953035),(1271,8338770595064497520754),(1275,134152969150578),(1276,842273747041992818),(1277,869297544030929050),(1279,15101296841),(1280,34155733468816078933450784),(1281,14020088509751939129436),(1282,1139535512979595432),(1285,9335151504415446753448),(1288,1139547609687883890),(1292,16644751475),(1294,120410617782426),(1297,1121520016703504534),(1298,139104597278893),(1301,120960977576075),(1302,120409141239986),(1308,29319845736440270149648410),(1309,13577312604388260847663),(1311,1585329197751697440),(1313,3579064711052293357600),(1320,963869287847886963),(1321,79172353777679),(1322,118761685926023),(1327,16644595799),(1329,1121520017039089872),(1330,136903694753961),(1332,1139528917520367730),(1335,16644489331),(1336,12952510513),(1340,76473745587107379573063794),(1346,1032495794575179479080858001434),(1347,6899902032168378056819),(1352,986406526230020210),(1353,968354193495605302),(1354,12322934006825852723217),(1355,1657386792527601681),(1367,120956816359563),(1368,124806851911818),(1371,34156139193600159798001681),(1375,12282175630),(1376,8117522241875204046988),(1414,1558304301117038618),(1418,34155991687204313848217632),(1424,66498742345067553988214924),(1437,101167351947411),(1442,14497276039),(1448,118761685704839),(1450,136902151110809),(1464,120410617757883),(1465,136903694672041),(1470,981904030141407378),(1471,12550643854),(1475,842273196279382070),(1476,4169401058205691543566),(1494,1360178899908419598),(1499,9298023808193931870364),(1510,12214730839),(1511,14429937811),(1520,96718234826095207838384153),(1521,4612194984013112664081),(1524,100615448510550),(1525,963870386017198219),(1526,824243403734728790),(1527,873799495061749898),(1528,100065759387672),(1534,12550643862),(1536,119861130215514),(1537,1504264404458881038),(1539,120409074057386),(1546,864793943195304000),(1550,100616455241875),(1554,1585329197751664672),(1555,9150566928848098377817),(1557,309519165923618152542258733070),(1562,968374534997622918),(1565,968374534997680271),(1567,120409141239978),(1568,12282110087),(1570,9298172442927037055132),(1576,139104597016748),(1580,1135030815786868892),(1590,12282282131),(1591,14295900304),(1592,6752183951195412414550),(1600,100062068351030),(1606,1008925627905581208),(1607,10268844167),(1616,12282208403),(1620,12349530259),(1621,10537255051),(1622,12282183833),(1623,114358941212808),(1636,13577366650333239451665),(1644,9150566931049000927325),(1645,37783101309056312685330464),(1646,990912328102273181),(1653,136903225057464),(1654,968389380887724179),(1655,968375087236694151),(1658,873798944500670602),(1659,1121521114201645228),(1664,19647258430254539801411598),(1666,106664977424522),(1667,98967590600810),(1669,139101241565341),(1676,837769589873303595),(1679,67707889381477186628796509),(1684,12323244746403310125070),(1688,75264635291046463315312792),(1693,11806425149670160719904),(1696,105562780344367),(1700,76471716269583697118838918),(1707,1657386792259166225),(1722,12987070839973862924320),(1732,2398346971401226027025),(1733,7158165463545855164550),(1735,105559626489920),(1736,864770297587687439),(1737,34156139337732941200875552),(1741,34155733486830477442932768),(1742,136354073067610),(1743,138555109589116),(1750,96723363430780763346690080),(1751,136349106462736),(1752,118209782104209),(1760,1022417731935420554),(1765,84672462856327),(1769,136905573605529),(1772,1135026959979126877),(1777,8043645193034236928064),(1778,117660630065216),(1787,139104597057717),(1791,102262097961003),(1804,106115422855313),(1806,16644489328),(1808,16644751472),(1810,136353804320784),(1820,136902151053457),(1841,14497276099),(1845,13577312604388730609711),(1850,118209782104198),(1851,16643940464),(1860,120409543901371),(1861,702645114417717281),(1862,14429593735),(1865,684626315714240545),(1874,102814740168816),(1880,10268819591),(1887,6862891440529069260833),(1889,12766281925968196763674),(1890,32342123342433154566053902),(1891,118761685377159),(1893,16644489322),(1899,940945658153299779342303985744),(1902,702645111867580449),(1903,8043483061248158343201),(1913,972895726676861066),(1916,67705232969259177191153689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2142052c0a50f51 0x4052806d015a 0x2314480896300f6 0x193c32888710c7e) (w 0x7dc19c8d3b0c9a 0x102c05584a10462 0x11a4239847900fe 0xe3400181410162)) (q (w 0x13c2d98031003a 0x80a052c06b0036 0xc400e86ed07d2 0x6c0278071014a) (w 0x2f8c3f340b180d6 0x743dd86f10fbe 0x2340ec80608173 0xfa403e8d89152e))) (q (q (w 0x2dc06886ff1a0e 0x21c44a089630c16 0x2e469d864d0ca2 0xc8c0588b730d72) (w 0xfc018850d024a 0x13c00182351a82 0x29400e806b0036 0x1bb468c8d8880c3)) (q (w 0x294018801d0f42 0x18423c80ab0006 0x6c027806b007e 0x5142a88802811b) (w 0x6ba058c01d0832 0xf6c0ee81bf0762 0x36246ab8033127a 0x1bfc39083e900fa)))) (q (q (q (w 0x258c30580b701a2 0x193432888711282 0x23405880b91a76 0xebc05583bb1322) (w 0x18423c847d0526 0x122401f80031a82 0x6c0278031003a 0xeb2019c0a500d6)) (q (w 0x12c376872f1a32 0xc400e87a10f3e 0x13417485de807f 0x19444808963016e) (w 0xa2c2c186b70c9e 0x33ac43889410b9a 0x12841f8808f0a66 0x35041c284f707c2))) (q (q (w 0xc28680b9003a 0x29400d804f00d6 0x4056807e80c3 0x2dc026806d00c6) (w 0x2314480896300f6 0x1944438863f1282 0x49469d864d0c9e 0xc428680b900c2)) (q (w 0xc01f801d0b66 0x2940358033009e 0xfa405040618036 0x7437887d90fbe) (w 0x1e5c1f583c480c7 0x8c41048a110a46 0x2da046ca790832 0x258c07481b70186))))) (q (q (q (q (w 0x664438863f1282 0xb84190864d0ca2 0x15441458b210d6e 0x14b4088811f030e) (w 0x32841f884df079a 0x2047c03f003a 0x2dc026806d015a 0x2314480896300f6)) (q (w 0x1944438863f1282 0x49469d864d0c9e 0x1fc031808d011e 0x11cc23c847d0526) (w 0xc01f806108d2 0x7403580a50066 0x13c2d9801b0062 0x16344ff808c8003))) (q (q (w 0xe1c42b85450942 0x77c1d589d91336 0x45c2d5884b0006 0x239c3a1882500fe) (w 0x741c681411b62 0x6c1ad87cb009e 0xce01880010f66 0x6c01188e707b1)) (q (w 0xc43d9801d0fc2 0xc00080330e02 0xf841c288e6807f 0x212c6ff8ec51b12) (w 0x3504529803f104a 0x1f2c01987010006 0x7402780010fc2 0x169c4a240018036)))) (q (q (q (w 0xc400087a5100e 0x25b4174880a8067 0x1fec2d580d1007f 0xcc2d9807300fe) (w 0x1f543df87ff0006 0x41aa83530f4a 0x6018801d0036 0x6e650866902b1)) (q (w 0x4019c5ab0191 0x169c0788124809b 0x260c31788cd059a 0x31b40d5804103be) (w 0x44403c805302b2 0xc0da8cad157e 0x6c064801d01fe 0xc400080371882))) (q (q (w 0x34040d58c6c8083 0xce409281590446 0x10d403c80530516 0x746568abf0132) (w 0xc02f8c410036 0xc400080370082 0x7404887ba809f 0x6cc23f40618006)) (q (w 0x22cc05f89cd02e6 0x32bc0ac8d0518da 0x163c19784850746 0x2372035cc4107ee) (w 0x169c478810f19b2 0x3afc76f806b024a 0x17c026804f00c2 0x74620801b0082)))))) (q (q (q (q (q (w 0x401b80c90026 0x169c07c40418062 0x10400080c9003a 0x8c41988a24809f) (w 0x38411f847b0a52 0x23c4615884e80bf 0x17c2d38e251226 0xa400f80090512)) (q (w 0xaa414f85dd036e 0x26403c8053010e 0x4c06c8cad157e 0x13c0018d410192) (w 0x1040008031006e 0x8c031401f803a 0xdc00e87130196 0x1c9a02fc0310002))) (q (q (w 0x17c2d38e2502f6 0x13c001801f009a 0x406480130082 0x7e00080131c42) (w 0x2afc65480531b15 0x37a020c2ad195a 0x4fc650812b02fe 0x310402080f3036a)) (q (w 0x47c1568d04809f 0x13c4f188ff195a 0x13e0188037003a 0x27a023c0470fc1) (w 0x17440eb8473065e 0x316402240618b9e 0x1842b88419065e 0x362c04189ed00a2)))) (q (q (q (w 0x1041c681411952 0x11cc19740459882 0x3b72028c3f705a2 0x1934438807b0326) (w 0xa2c75f82230c56 0x49401980450672 0x104023800300a2 0x746208141071a)) (q (w 0x7c0278031006e 0x47c5f740418002 0xfcc1f883cd1582 0x31bc65080b519d6) (w 0x3a4c3f04045870a 0x14600e8092808f 0x1b7c45089a10efd 0xea030c18f0332))) (q (q (w 0x2abc03c84d11342 0x1904167403b9956 0x44403c82391112 0x6dc0b3816b0512) (w 0x77c01d806101d2 0xc6a0805f0146 0xaac15080cd009a 0xf846378415008a)) (q (w 0x4c65083850046 0x2d4028801d008e 0xc401b801f009e 0x1c4a011c0010082) (w 0x8c01dce8b0196 0x7c0278041016a 0xc40008037003a 0x7c52f80c8803f))))) (q (q (q (q (w 0x16ac01f40238002 0x85431788cd0596 0x44403c81ab0472 0x2afc03a8287050a) (w 0xab406c8003195a 0x54008835306aa 0x12f424c403f8faa 0x236435a40418246)) (q (w 0x77c0c987770516 0x25b440587fb05d2 0x1fbc00182230b56 0xd441a983550082) (w 0x1c5c0bf87f30eb2 0x1efc3ff8023007e 0x1f540648031006e 0x40400f8001003a))) (q (q (w 0x1efc3ff8023007e 0x40648037003e 0x3be2000c031003a 0x23fc0798c410cd2) (w 0x6e620801a803b 0x200fc13d12d9 0xc24000402385fe 0xfe13c80008063)) (q (w 0x2020c1370001 0x48400040458266 0x1360978000808f 0x2027c2dd0001) (w 0xc3c000405185b6 0x186123800080bf 0x2031c3050001 0x79c000406b848a)))) (q (q (q (w 0x1ce186800080db 0x203ac30b0001 0x1b44000407b922e 0x236497800080ff) (w 0x2047c5770001 0x1dcc00040918af6 0x2665c380008127 0x204fcb7f0001)) (q (w 0x259400040a18f3a 0x29661f80008147 0x2055cc150001 0x2f3c00040ad93f6) (w 0x2de48180008163 0x205cc93b0001 0x27bc00040bf936e 0x30e4fb80008183))) (q (q (w 0x2062ce190001 0x258400040cb9a92 0x2a60548000819b 0x2068c8110001) (w 0x25ec00040df9d4a 0x3c617d800081c3 0x2079c76f0001 0x337400040f98d02)) (q (w 0x4064fc800081ff 0x2082c2710001 0x3a240004107881a 0x3f607e80008213) (w 0x2086c2b70001 0x2dc4000410f889e 0x45e5028000822b 0x208dc8e30001))))))) (q (q (q (q (q (q (w 0x2264000411f8902 0x48e48e80008243 0x2092ca870001 0x28b4000412b904e) (w 0x4ce14d8000825f 0x209ac9070001 0x23dc00041379212 0x37606e8000827f)) (q (w 0x20a2c1e30001 0x282c000414984b6 0x53e3af8000829b 0x20a8c9210001) (w 0x19ec00040bb8176 0x596491800082b7 0x20b5c63d0001 0x342c000416f835a))) (q (q (w 0x5ee603800082e7 0x2094c1290001 0x2ff4000417d85e6 0x2be057800082ff) (w 0x20c0c54f0001 0xb24000416382c6 0x61e16f80008307 0x2017c02f0001)) (q (w 0x98400041898586 0x1d544f380ce8003 0x125a067c1d1054a 0x74406785a30b26) (w 0x6d2067c7550c92 0x336c3d5401d803a 0x16bc3d987b10f72 0x6464658018831f)))) (q (q (q (w 0x68c0be82651bed 0x8e011862682fb 0x14ac438894100b1 0x88c35b85ef0c9a) (w 0x128407f872e80b3 0x300c51f84b5074e 0x46a07fc6970cee 0x46a0c9c2ab0366)) (q (w 0x164226828b053a 0x33b20ccc3e5184a 0x22a049c0e70126 0x5d2073c1b70702) (w 0x5d61d784971456 0xa2c31a8bad0235 0x88c0cc80590d2e 0xc6018839880b3))) (q (q (w 0x141c2848e6b1079 0x6660c681248237 0x494065805d0209 0x10443c818304aa) (w 0x6962d68098833f 0x1ea411184a9024d 0x16c3d587a10e5e 0x16e09d80030b5a)) (q (w 0x841588103033e 0x22040c180ca824f 0xf209bc041026e 0x24c61a813b8702) (w 0x2fb459d8bee8307 0x1646cd80790516 0x203c39c83e50952 0x60c40b87d7101a))))) (q (q (q (q (w 0x64c0838be9026e 0x49e0b981270006 0x9540658a2b044d 0x40c02d88790112) (w 0x28a02dc0210562 0x16c0028007049e 0x3ac01e405b8062 0x10402681a50702)) (q (w 0xb041e985ec8113 0xbdc12780b302ba 0x22402d812b00be 0xc415880210206) (w 0x1bdc03e805880b7 0x105c40b87d7101e 0x2d440ea8bee80b3 0x1640498c3501ce))) (q (q (w 0xc02d8193020e 0x1a7202dc5ab024e 0x17e468869b03e2 0x1ecc3d884b510c5) (w 0x1eac3d0872f0f72 0xc01080390b5a 0x7a2049c5ab00b6 0x3cc092824f0346)) (q (w 0x664072816c8147 0x1540b440b3810e 0x24c059800d024a 0x24c07b8b448127) (w 0x35d43b340938e12 0x32e3b188d10d36 0x2262d580890041 0x88c1ad40938126)))) (q (q (q (w 0x1e4076819502f2 0x2be05787e081cf 0x129c17081291019 0x20542a38d930ef6) (w 0x205c45883e50446 0x39d4429880f103a 0x5ac42940f78b56 0x6ac03c828b11ca)) (q (w 0x38c60e8bed050a 0x3dc006806b06b6 0x2d1402c400d8b56 0x372c014808b03aa) (w 0x6dc0748bef17da 0xc0068005000e 0x362d5809300b6 0x4ec42984dd101d))) (q (q (w 0x31c40018bef0516 0x1344b385ab17d2 0x340228041008e 0x36019805b0126) (w 0x342f4405994de 0x20d41f2818480b7 0x39c2d286770d2e 0xc50c80ed111a)) (q (w 0x39dc02c805b001a 0x764052405b801a 0x18d469d821305c2 0x13409d406b8caa) (w 0x2864074808b8082 0x164022804d02b2 0x2f202cc00d00b6 0x2ba006c059001a)))))) (q (q (q (q (q (w 0x5a44598cad003a 0xa401e8a18803b 0x13e0f4804e80b3 0x1ec202dc0eb0115) (w 0x22e39787a9028e 0x114076813b1525 0x24e139804d0082 0x54202ac0550249)) (q (w 0x2f60e3817d049e 0x260411980230729 0x5a42d6809a81ef 0x1b407b4127838e) (w 0x8cc011800e81ef 0x29bc4c080f7015a 0x71c05e81270166 0x71c38480b1001a))) (q (q (w 0x71c0514023801a 0x8c0038005001a 0x21604281688047 0x8c00681c70349) (w 0x2cc02d80228167 0x3600681c70e12 0x3622011c0550145 0x1443d086ed05c2)) (q (w 0xc018824f0b5a 0x34089812503b2 0x40c0ba405194de 0x15600682b10146) (w 0x21642ba8c6f14c5 0x18dc3d9405b88d2 0x1cbc3d487b10f72 0xc02a85ad0f42)))) (q (q (q (w 0x12a028ca6f00a2 0x1c2400680510b5a 0x144058870880a3 0x213c54a882880a3) (w 0x19dc43f8daf1cee 0x41c336819301ce 0x24b402b8c3b02d6 0x15644680b101da)) (q (w 0x11a4224851b00b5 0x16e4468c3b01da 0x21743828cc910a9 0x39c363887f109e) (w 0x2c461d805500b6 0xd5c02ac88d02d6 0x16e001800d00a2 0x28e08381931431))) (q (q (w 0x19bc363806b1019 0x151c03e83e9152e 0x205c40a881d0dee 0x2c66a088530b56) (w 0x16c4f680a30006 0xc006805100aa 0x3b1a02ac0511166 0x374058405b88d2)) (q (w 0x5b4042816300b6 0x2edc027405b81d2 0x33bc1448177139a 0x1c0028ef3007a) (w 0x9c014817f010a 0x16c50c80e902da 0x34001805500a2 0x59c06d8708800b))))) (q (q (q (q (w 0x160028cad004f 0x1c2407285ad1525 0x5a401281c713da 0x394011402982ce) (w 0x1c640e3816902ce 0x8e0e380270052 0x1601180330009 0x33405581710e15)) (q (w 0xd5a011c04d008a 0x1140448c41186a 0x2952013c005009a 0x12014c85308d2) (w 0x30d452840338112 0x64c06e81630336 0x140268045001a 0x12bc10f403d8066))) (q (q (w 0x1aec00b88d101be 0x11404680cd0156 0x1145f74017809a 0x50a027c005009a) (w 0x146438894112c6 0x194440a86f7102e 0xa2c6d685ab0c9a 0x3a40148a23009e)) (q (w 0x134023892b002e 0x3400180050082 0x9c01d8033007a 0x2862013c005008e) (w 0x140138a6f0126 0x1405a8088804f 0x2862006c00d004e 0x21a014c04d1b62)))) (q (q (q (w 0x36455f802900b2 0x114013800d14de 0x360028041009a 0x5bc0628e390011) (w 0x340e380888013 0x5342664005800a 0x10641068d31001b 0xa60778934804f)) (q (w 0x1732019c0050215 0x10640c0811f087e 0x18453480a11142 0xdec351403b800a) (w 0x1e241c485310102 0x113452181bb1712 0x7bc1d58545078a 0xac3ec80350412))) (q (q (w 0x10dc00180310066 0xbc3ef85b30026 0x336a01ecd8f000a 0x17425080a505c2) (w 0x1042b9821d1522 0x83c4dc404f8026 0x1b8c4b18c030a82 0x35d434686911282)) (q (w 0x151c02787d90756 0xbc6c7803d0fce 0x1f7c0098003000a 0x3e201ec7db1266) (w 0x11c4f68157000e 0x13e00281b511fe 0x19aa01ec03d11e5 0x151c1f08d411b22)))))))) (q (q (q (q (q (q (q (w 0x1f9c53183ab13da 0xac3ec80ab0eae 0x1f840388b450a1a 0x11a43a687df0006) (w 0xa043ec4055800a 0x1bc46c8810507d2 0x102c2a283c71a82 0x11e41498231052e)) (q (w 0x1f7c20c858f0a1a 0x16600180050fc2 0xf601e805511e5 0x16e05780ab02d1) (w 0x1f6201ec03d1265 0xfe46f1844d1472 0x2a44ea81110082 0x48409a813f137e))) (q (q (w 0x594076816b0122 0x1f6c002803d0026 0x5ec67a812080e3 0x20600280610082) (w 0x33dc09e889b02f5 0xc401388a10186 0x1403080a10832 0x336c2508104810b)) (q (w 0x20400e82e100ba 0x184020817b025e 0xd7c21e4089800a 0x1f6427f84a70386) (w 0x2140c380890176 0xf400287e10fbe 0x1f6c03887d708a6 0xefc42f40718e26)))) (q (q (q (w 0xa1400381b11b82 0x594076816b0122 0x1e3f28de500c2 0x1c6002803d00e2) (w 0x34418385150181 0x2260308041025e 0x3a415080ab01a1 0x2ec29180910172)) (q (w 0x164057809f0112 0x154002813300c2 0x1401e8071000e 0x74c0e680a6800f) (w 0x1dec29a88d513ba 0xb841e283d30796 0x15142f582090ade 0xc401980350056))) (q (q (w 0xbc11180130832 0x366a01ac003000a 0x128419e85710ad2 0x8741cb8a1d044e) (w 0x1040e88573023a 0xf600980050006 0x22dc01c81430341 0x268c438894112c6)) (q (w 0x193432886531bb2 0xf9400986b71b36 0x151c17885fe80ab 0x1eb43d887b90c32) (w 0xc14682950e9e 0x140178013086e 0x1c84096871a80b3 0xf402a80590e52))))) (q (q (q (q (w 0xbc00985b30006 0x87201ec035000a 0x9fc25089670082 0x50c37d803905ae) (w 0x1944438894112c6 0x20bc41b8be10c9a 0xc01e871d0f56 0xd4002802f0026)) (q (w 0x28fc49b4035800e 0x128432988b70262 0x3234170856f0666 0xaf40ce807718a2) (w 0x106401880270516 0x13c0108005000e 0x26e43dc4027806a 0x1a4414689630f62))) (q (q (w 0x88c22987611402 0x2f3449b8bf107ca 0xc003804f004e 0x120a013c0350042) (w 0xe9c0828c270b7a 0xe441b0866508b6 0x2c5425083c10842 0xf946cd8a3b184a)) (q (w 0x19344a08223086e 0x258c08d8653116e 0x24d400986b70ca2 0x9c27a8003000e) (w 0x9c4428005005e 0x19b406985e68027 0x9e00284190976 0x1ee201ac15f0025)))) (q (q (q (w 0xfa401386c71082 0x1ec402087b300d6 0x504376807d0442 0x1c01a80278006) (w 0x10443c81570026 0x14021821c806b 0x10e01a8884807b 0x1402186a70059)) (q (w 0x1407d4035806a 0x10e28280350026 0x15141708ab70dd9 0x8c414b8a110816) (w 0x10642c7850d08f2 0x1ecc1118037000a 0x18dc3dc404f8006 0x1cbc3d987a9009e))) (q (q (w 0x10c01b87b10096 0x4c01a8003000e 0x194402886ec806f 0x1adc1478ecb0c9a) (w 0xc002802f0226 0x13d40098007110a 0x18dc3974043806e 0x3b2c6ce8d9f0096)) (q (w 0xc0218e1d0d4e 0xdc01a8013000e 0x8a2009c03706f2 0x5ec097803583fa) (w 0x1400980610082 0xee01d8084806f 0x1346e081c9077d 0x3b40798091050a)))))) (q (q (q (q (q (w 0x14009806102ca 0x388450089048087 0x6cc08b404b88be 0x12c14580b90312) (w 0xc01d80430176 0xdc0028013000e 0x207c16b8a848077 0x193c6cd804b8e7a)) (q (w 0x11c145833712ce 0x48414282230222 0x18400180ed005e 0x12a027c005030e) (w 0x194c45b83b3147e 0xa2c4b38dad0c9e 0x4841428111008e 0x140c380610006))) (q (q (w 0x4c01b803b009e 0x2df42e9404b800e 0x3c28c81fb0afa 0x2ec67b81930172) (w 0x34400d8e2480a3 0x3624028852307d6 0x11408081d903fa 0x38c0918ab105c2)) (q (w 0x13c05d804b01d2 0x4c03080070076 0x6e01b8003000a 0x6c0da80470039) (w 0x17244ea401b8026 0x370409f80b710be 0x244142804d0316 0x1840b280ed01e6)))) (q (q (q (w 0x3624712401d800a 0x21ac67b887c806f 0x174336403b80c2 0x184020808102f6) (w 0x7646c4404b800a 0x102c02281011c4a 0x2fc04885e51562 0x12c05d84150a46)) (q (w 0x10c0a482e10076 0x1c06e81330b1e 0x6c00180050026 0x18b40d583ea8077) (w 0xb840338d410652 0x4bc4f681d903fa 0x184020808102f6 0x342021c003000a))) (q (q (w 0x99c67b804500ea 0x2e407481231562 0x12e03085230122 0x76417089ed006d) (w 0x184080810f01e6 0x24201bc003000a 0x1140268ab11b82 0x10c05d804b006e)) (q (w 0x1c002803b003a 0x43a00dc01b0026 0x760028101006a 0x11c0118c411d15) (w 0x1c009801b003a 0x2844019802a800f 0x287411d4013800a 0x6e002811d03a2))))) (q (q (q (q (w 0x4a00ece3907e9 0x10400d401380c6 0x3c03680ac8037 0x53c5328b4501f2) (w 0x6443d3400f800a 0x5a40a2807905c2 0x1a3434789411202 0xbc007844d09d6)) (q (w 0x14078801b12ce 0x3a3430b400f8026 0x1be2011c4ed0196 0x26e41fc8225091a) (w 0x3ac1c084170896 0x280c2c181611d1a 0x23144b189011d86 0x8c34686910d1e))) (q (q (w 0x3c0888045009a 0x259c01780190006 0x4c00280f10036 0x1bec03e866e801f) (w 0x207c0008417134e 0x4c00d800f106e 0x1400c8003005e 0x1a9c00381c70a0a)) (q (w 0x3e00280f48003 0x5a45f5802501f1 0x1c0e3800502ce 0x71c00785048027) (w 0x600086a7000e 0x231469485f90115 0x3204276868d1282 0x1eac01687a90952)))) (q (q (q (w 0x71c00280f10e5e 0x8e00080070037 0x26c46408a710ab9 0x12d43d980190a8e) (w 0x3c439787ab0f72 0x1a3c4b18901038e 0x114c25a84eb0d22 0x8c0ad80210f72)) (q (w 0x4397870f0f56 0x8e00381c701e2 0x1f4031866f0f71 0x1bb41da83e1044a) (w 0x1ea4015814b09f2 0x1ecc001802d001e 0x71c00280230f62 0x1bb2007c001000e))) (q (q (w 0x1a140048673152a 0x1ea42578b0d110a 0x1ee408880410132 0x1ec4007815b0026) (w 0x439780030f66 0x600381c701e2 0x260b780c50039 0x1c0e381530001)) (q (w 0x104406a84468003 0x32003c0050002 0x10641718dd30986 0x4002803100ca) (w 0x1423e850c801b 0x155401e400f8002 0x11ac067865b000e 0x1e4428001000a))))))) (q (q (q (q (q (w 0x400280db09b5 0xf3c17189468027 0x1cc00f894f0a2a 0x30c1e280690412) (w 0x3420c80311ba6 0x23ea006c0050002 0x1e403585af01fe 0x88c010804102d2)) (q (w 0x2f3401089370006 0x34009802111e6 0x323c03d805a8027 0x1f9c3ec81550de2) (w 0xc3ed87df0fc2 0x22e402f401d8002 0x59c00b80830196 0x384238865b1152))) (q (q (w 0x3400e800301b6 0x5a200bc00100f6 0x323c2d780990136 0x300200fc00100f6) (w 0x16bc16388fb012a 0x5c0108937003e 0x34009801d0446 0xbc282400d8006)) (q (w 0x36002800d0f66 0x1a9c01440139266 0x340028003005e 0x54c0068013110a) (w 0x142358138801b 0x2bc75840138002 0x221200bc07b00b6 0x3c07e80138026)))) (q (q (q (w 0x16bc013400f801a 0x13ec2898021002e 0x14000847d09ee 0xd146224017801a) (w 0x8400b801f18de 0x11f427b84fb0a26 0x140078001001a 0x5c0078006802f)) (q (w 0x5c0068013001a 0x6dc0ac400782a6 0x4842fb8045009a 0x1c03080d90122) (w 0x1fa003c001000a 0x18c000833f11be 0x14084802b000e 0x36003806302b6))) (q (q (w 0x140c6803f02f5 0x1040b380d700f6 0x12840c7400f8002 0x840078057093a) (w 0x424455816905c2 0x1c00681c70082 0x25c024400f8002 0x22a44558053032e)) (q (w 0x4647807b000a 0x140044013800e 0x71c0098885000e 0x26003800d001e) (w 0x21c03786a70035 0x22a400488ab008a 0x25f2009c001000e 0x2d543d586ed12aa))))) (q (q (q (q (w 0x221460085af02de 0x259c00180010032 0x24078800d001e 0x1c0e380130042) (w 0x2600381c702a6 0x141ef80c71109 0x40038009038e 0x2002c3550003)) (q (w 0xd8c00040078016 0x2e1a980008013 0x2006c3670001 0x54000400f8022) (w 0x4e1a880008023 0x11345c483ab0ff5 0x406487eb1cc6 0x2743f540158b5e))) (q (q (w 0x1fcc00bc5af0002 0x4543f7869b002a 0x2c00080070022 0x23a00ac00f0026) (w 0x2a4c3d287eb0b56 0x1c00080150033 0x3c008800b000a 0x25b476b880a802b)) (q (w 0x16b43ea89631202 0x309408c86910d1e 0x1c5c243844d1a3e 0x1fac0868e630072) (w 0xf943fd81150192 0x14000869b0fe6 0x44003800f0016 0x16bc009800d0012)))) (q (w 0x3c00a86df00f2 0x6400b8011000e 0x1c000800b000a 0x1800f0022) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h39 h59 h79 h80 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2575397 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4097,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1113 82),Z2083,Z3337⟩,⟨(R u39 Z319 39),Z1381,Z2270,Z3733⟩,⟨Z601,Z1528,(R Z2512 u51 51),(R Z3914 u120 120)⟩,⟨Z797,(R u115 Z1792 115),(R (R Z2964 u123 123) u125 125),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u34 Z2128 34),Z3500⟩,⟨Z402,Z1424,Z2329,Z3774⟩,⟨(R u79 Z647 79),Z1548,(R u119 (R u115 Z2632 115) 119),(R Z3935 u117 117)⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z3016,Z4035⟩⟩,⟨⟨⟨Z187,Z4147,Z187,Z187⟩,Z1265,Z2205,Z3591⟩,⟨(R u65 Z452 65),Z1444,Z2362,Z3829⟩,⟨Z694,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),(R Z3956 u117 117)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3085,Z4054⟩⟩,⟨⟨Z247,(R u82 Z1319 82),Z2250,Z3641⟩,⟨Z548,Z1500,Z2381,Z3879⟩,⟨(R u79 Z761 79),(R u34 (R Z1729 u2 2) 34),Z2912,Z3996⟩,⟨Z1043,Z2011,(R (R Z3201 u61 61) u64 64),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),Z2094,Z3378⟩,⟨Z353,(R (R Z1393 u95 95) u123 123),Z2276,Z3741⟩,⟨(R Z613 u80 80),Z1533,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2978,(R Z4021 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,(R u98 Z2151 98),Z3524⟩,⟨(R u1 Z423 1),Z1428,Z2333,Z3799⟩,⟨Z652,Z1552,(R (R u115 Z2644 115) u123 123),Z3939⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1854 39),(R u63 (R u59 Z3025 59) 63),Z4040⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4152,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1277,(R (R Z2221 u111 111) u123 123),Z3602⟩,⟨Z491,(R (R Z1469 u31 31) u61 61),Z2367,Z3847⟩,⟨Z704,(R u34 (R u1 Z1666 1) 34),Z2756,Z3960⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3113,(R Z4060 u117 117)⟩⟩,⟨⟨Z277,(R u82 Z1328 82),Z2255,Z3651⟩,⟨(R u79 Z555 79),Z1504,(R (R Z2456 u47 47) u64 64),Z3899⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1735 98),Z2922,Z4002⟩,⟨(R (R Z1072 u87 87) u117 117),(R u39 Z2021 39),(R (R Z3225 u125 125) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3452⟩,⟨Z379,Z1404,(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z618,Z1538,(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2995,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4137 u120 120),Z139,Z139⟩,(R (R Z1230 u87 87) u120 120),(R u98 Z2158 98),Z3540⟩,⟨(R u65 Z437 65),Z1433,Z2341,Z3806⟩,⟨(R u79 Z657 79),(R (R Z1628 u31 31) u64 64),(R Z2671 u51 51),Z3945⟩,⟨Z951,Z1877,(R u59 (R Z3042 u51 51) 59),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4161 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,Z2229,Z3617⟩,⟨Z512,Z1478,Z2371,Z3857⟩,⟨Z716,(R u98 (R u65 Z1692 65) 98),Z2778,Z3984⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4064⟩⟩,⟨⟨Z288,(R u82 Z1334 82),Z2259,Z3682⟩,⟨Z562,Z1513,(R Z2461 u64 64),Z3903⟩,⟨Z789,(R u98 Z1740 98),Z2946,(R Z4009 u120 120)⟩,⟨(R u18 Z1081 18),Z2055,(R Z3229 u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2115,Z3493⟩,⟨Z386,Z1413,(R Z2324 u111 111),Z3765⟩,⟨Z637,Z1542,(R u115 Z2624 115),Z3929⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z3004,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z175,(R Z4143 u117 117),Z175,Z175⟩,Z1235,(R u59 Z2178 59),Z3560⟩,⟨(R u65 Z446 65),Z1439,Z2357,Z3817⟩,⟨Z663,Z1643,Z2707,Z3950⟩,⟨(R Z964 u87 87),(R (R Z1904 u103 103) u117 117),(R u59 Z3075 59),Z4049⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1302 18),Z2236,Z3632⟩,⟨(R u79 Z544 79),(R (R Z1495 u95 95) u125 125),Z2377,Z3874⟩,⟨(R Z720 u80 80),(R u34 Z1715 34),(R (R Z2880 u55 55) u64 64),Z3990⟩,⟨Z1023,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3177,Z4069⟩⟩,⟨⟨Z300,(R u59 Z1356 59),Z2266,Z3697⟩,⟨Z594,Z1519,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3908⟩,⟨Z793,(R u39 Z1751 39),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u18 Z1094 18),Z2064,Z3325,(R Z4093 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4098,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1114 82),Z2088,Z3339⟩,⟨(R u79 Z328 79),(R (R Z1389 u95 95) u123 123),Z2271,Z3735⟩,⟨Z607,Z1529,(R Z2539 u117 117),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u103 103),Z2965,(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4128 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u34 Z2132 34),Z3505⟩,⟨(R Z403 u80 80),Z1425,Z2330,Z3793⟩,⟨(R u79 Z648 79),Z1549,(R u119 (R u115 Z2633 115) 119),(R Z3936 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z3017,Z4036⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4148,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨Z460,Z1446,Z2363,Z3830⟩,⟨Z695,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),(R Z3957 u120 120)⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3091,Z4055⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1322 82),Z2252,Z3642⟩,⟨(R u79 Z550 79),Z1501,Z2435,Z3881⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1730 98),(R u59 Z2914 59),Z3998⟩,⟨Z1044,(R u39 Z2013 39),Z3221,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1121 82),Z2096,Z3395⟩,⟨Z362,Z1394,(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨(R Z614 u80 80),Z1534,(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),Z2989,(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,(R u98 Z2152 98),Z3525⟩,⟨(R u1 Z424 1),Z1429,Z2335,Z3800⟩,⟨Z653,Z1606,Z2647,Z3942⟩,⟨Z917,(R u39 Z1866 39),(R u63 (R u59 Z3030 59) 63),Z4041⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4158 u117 117) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1280,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2368,Z3849⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),Z2757,(R Z3981 u87 87)⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3117,(R Z4061 u120 120)⟩⟩,⟨⟨Z281,(R u82 Z1329 82),Z2256,Z3661⟩,⟨(R u79 Z556 79),Z1507,(R (R Z2458 u47 47) u64 64),(R Z3900 u87 87)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1736 98),(R u59 Z2926 59),Z4004⟩,⟨(R (R Z1075 u87 87) u117 117),Z2028,(R (R Z3226 u125 125) u128 128),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z3458⟩,⟨Z382,Z1407,Z2307,Z3762⟩,⟨Z625,Z1539,(R u98 (R u82 Z2587 82) 98),Z3925⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2997,(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z146,Z4138,Z146,Z146⟩,(R (R Z1231 u87 87) u120 120),(R u98 Z2160 98),Z3542⟩,⟨(R u65 Z440 65),Z1436,Z2343,Z3808⟩,⟨(R u79 Z658 79),(R (R Z1629 u31 31) u64 64),(R u115 Z2681 115),Z3946⟩,⟨(R u115 Z952 115),Z1887,Z3071,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4162 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),Z2230,Z3618⟩,⟨(R u79 Z539 79),Z1479,Z2374,Z3866⟩,⟨Z717,(R u98 (R u65 Z1694 65) 98),Z2799,Z3986⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),(R Z3121 u123 123),Z4065⟩⟩,⟨⟨Z293,Z1341,Z2261,Z3684⟩,⟨Z565,Z1514,Z2472,Z3904⟩,⟨Z790,(R u98 Z1742 98),Z2947,(R Z4010 u120 120)⟩,⟨(R u18 Z1087 18),(R (R Z2060 u103 103) u120 120),Z3317,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1184,Z2117,Z3495⟩,⟨Z389,Z1418,(R (R Z2325 u111 111) u125 125),Z3767⟩,⟨Z638,Z1545,(R u119 (R u115 Z2626 115) 119),Z3930⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z3007,(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z184,(R Z4144 u117 117),Z184,Z184⟩,Z1236,(R u59 Z2184 59),Z3561⟩,⟨(R u65 Z447 65),Z1440,Z2358,Z3823⟩,⟨Z664,(R (R Z1653 u80 80) u95 95),Z2710,Z3951⟩,⟨Z970,Z1905,(R u59 Z3079 59),Z4050⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1303 18),Z2240,Z3633⟩,⟨(R u79 Z545 79),(R (R Z1496 u95 95) u125 125),Z2378,Z3875⟩,⟨(R Z721 u80 80),(R u34 Z1716 34),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨Z1032,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z4070⟩⟩,⟨⟨(R u39 Z307 39),(R u59 Z1361 59),Z2267,Z3703⟩,⟨Z595,Z1520,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3909⟩,⟨Z794,(R Z1770 u51 51),(R (R Z2960 u123 123) u125 125),Z4014⟩,⟨(R u82 Z1103 82),Z2065,Z3327,(R Z4094 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),Z2091,Z3341⟩,⟨(R u79 Z331 79),(R (R Z1390 u95 95) u123 123),Z2273,Z3738⟩,⟨Z611,Z1530,(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2966,(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4129 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,(R u98 Z2145 98),Z3506⟩,⟨(R Z404 u80 80),Z1426,Z2331,Z3794⟩,⟨Z650,Z1550,(R u115 Z2636 115),Z3937⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R u63 (R u59 Z3019 59) 63),Z4037⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1273,(R Z2218 u111 111),Z3595⟩,⟨Z472,Z1447,Z2364,Z3831⟩,⟨Z702,Z1659,Z2753,Z3958⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3111,Z4056⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2253,Z3644⟩,⟨(R u79 Z551 79),Z1502,Z2446,Z3895⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1731 98),(R u59 Z2915 59),Z3999⟩,⟨Z1048,(R u39 Z2019 39),Z3222,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,Z2102,Z3399⟩,⟨Z377,Z1400,(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨(R Z616 u80 80),Z1535,(R u98 (R u82 Z2577 82) 98),(R Z3922 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2992,(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,(R u98 Z2154 98),Z3536⟩,⟨(R u1 Z426 1),Z1430,Z2337,Z3801⟩,⟨Z654,Z1620,Z2664,(R Z3943 u87 87)⟩,⟨Z922,(R u39 Z1867 39),(R u63 (R u59 Z3031 59) 63),Z4042⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4159 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1282,Z2223,Z3614⟩,⟨(R Z509 u66 66),(R (R Z1471 u31 31) u61 61),Z2369,Z3850⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),Z2762,(R Z3982 u87 87)⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z4062⟩⟩,⟨⟨Z282,(R u82 Z1331 82),Z2257,Z3663⟩,⟨(R u79 Z557 79),Z1509,(R (R Z2459 u47 47) u64 64),Z3901⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1737 98),(R u59 Z2927 59),(R Z4007 u117 117)⟩,⟨Z1076,Z2031,(R (R Z3227 u125 125) u128 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4119 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1154 u31 31) u55 55),Z2112,Z3488⟩,⟨Z383,Z1411,Z2309,Z3763⟩,⟨Z627,Z1540,(R u119 (R u115 Z2621 115) 119),Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2998,(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,(R (R Z1232 u87 87) u120 120),(R u98 Z2161 98),Z3543⟩,⟨(R u65 Z441 65),Z1437,Z2345,Z3809⟩,⟨(R u79 Z659 79),(R (R Z1630 u31 31) u64 64),(R u115 Z2682 115),Z3947⟩,⟨(R u115 Z953 115),(R (R Z1899 u103 103) u117 117),(R u59 Z3073 59),Z4047⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4163 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1297 18),Z2233,Z3619⟩,⟨Z542,Z1490,Z2375,Z3868⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2801 u117 117) u120 120),Z3987⟩,⟨(R u82 Z1011 82),Z1955,(R (R Z3122 u123 123) u128 128),Z4066⟩⟩,⟨⟨(R Z296 u66 66),(R u59 Z1345 59),Z2262,Z3686⟩,⟨Z588,Z1515,(R (R Z2482 u111 111) u128 128),Z3905⟩,⟨Z791,(R u98 (R Z1745 u66 66) 98),Z2948,Z4011⟩,⟨(R u18 Z1088 18),(R (R Z2061 u103 103) u120 120),Z3319,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,(R u34 Z2119 34),Z3496⟩,⟨(R Z400 u80 80),Z1421,(R (R Z2326 u111 111) u125 125),Z3771⟩,⟨(R u79 Z645 79),Z1546,(R u119 (R u115 Z2627 115) 119),Z3931⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z3013,(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z185,(R Z4145 u120 120),Z185,Z185⟩,Z1259,Z2198,Z3582⟩,⟨(R u65 Z449 65),Z1441,Z2359,Z3826⟩,⟨Z669,(R (R Z1654 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u59 Z3080 59),Z4051⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1306 18),Z2241,Z3635⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2379,Z3877⟩,⟨Z722,(R u34 Z1719 34),(R (R Z2883 u55 55) u64 64),Z3992⟩,⟨Z1037,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3199 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u39 Z310 39),Z1370,Z2268,Z3704⟩,⟨Z599,Z1525,(R (R Z2487 u80 80) u128 128),Z3911⟩,⟨Z795,(R u115 Z1780 115),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R u82 Z1107 82),Z2070,Z3328,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),Z2093,Z3373⟩,⟨(R (R Z349 u87 87) u103 103),(R (R Z1392 u95 95) u123 123),Z2275,Z3739⟩,⟨(R Z612 u80 80),Z1532,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2977,(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u98 Z2148 98),Z3517⟩,⟨(R Z405 u80 80),Z1427,Z2332,Z3797⟩,⟨Z651,Z1551,(R u119 (R u115 Z2639 115) 119),Z3938⟩,⟨(R u82 Z914 82),Z1852,(R u63 (R u59 Z3024 59) 63),Z4039⟩⟩,⟨⟨⟨Z194,Z4151,Z194,Z194⟩,Z1274,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z486,Z1455,Z2365,Z3832⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),Z2755,Z3959⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3112,Z4058⟩⟩,⟨⟨Z276,(R u82 Z1325 82),Z2254,Z3649⟩,⟨Z554,Z1503,Z2448,Z3896⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1732 98),(R u59 Z2916 59),Z4000⟩,⟨Z1057,(R u39 Z2020 39),(R (R Z3224 u125 125) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1132,Z2103,Z3439⟩,⟨Z378,Z1401,(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨(R Z617 u80 80),Z1536,(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2994,(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1225,(R u98 Z2157 98),Z3538⟩,⟨(R u65 Z434 65),Z1432,Z2339,Z3803⟩,⟨(R u79 Z656 79),Z1623,Z2665,Z3944⟩,⟨(R Z941 u51 51),(R u39 Z1868 39),(R u63 (R u59 Z3037 59) 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4160 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1285,Z2224,Z3615⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u61 61),Z2370,Z3854⟩,⟨Z707,(R u98 (R u65 Z1689 65) 98),Z2768,Z3983⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4063⟩⟩,⟨⟨Z287,(R u82 Z1332 82),Z2258,Z3680⟩,⟨Z558,Z1510,(R (R Z2460 u47 47) u64 64),Z3902⟩,⟨Z788,(R u98 Z1739 98),(R u59 Z2928 59),(R Z4008 u117 117)⟩,⟨(R u18 Z1077 18),Z2052,(R Z3228 u125 125),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4120 u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2114,Z3489⟩,⟨Z385,Z1412,(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z628,Z1541,(R u115 Z2623 115),Z3927⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z3003,(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨⟨Z172,Z4140,Z172,Z172⟩,(R (R Z1233 u87 87) u120 120),Z2170,Z3553⟩,⟨(R u65 Z443 65),Z1438,Z2356,Z3813⟩,⟨(R u79 Z660 79),(R (R Z1631 u31 31) u64 64),(R Z2699 u120 120),Z3948⟩,⟨(R u115 Z963 115),(R (R Z1901 u103 103) u117 117),(R u59 Z3074 59),Z4048⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4164 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1299 18),Z2235,Z3620⟩,⟨(R u79 Z543 79),(R Z1494 u95 95),Z2376,Z3873⟩,⟨(R Z719 u80 80),(R u34 Z1714 34),(R (R Z2802 u117 117) u120 120),Z3988⟩,⟨(R u82 Z1012 82),(R u39 Z1962 39),(R Z3123 u128 128),Z4068⟩⟩,⟨⟨(R Z298 u66 66),(R u59 Z1350 59),Z2265,Z3688⟩,⟨Z590,Z1516,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3907⟩,⟨Z792,Z1746,Z2958,Z4012⟩,⟨(R u18 Z1089 18),(R (R Z2062 u103 103) u120 120),Z3323,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1189,(R u34 Z2125 34),Z3498⟩,⟨(R Z401 u80 80),Z1423,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R u79 Z646 79),Z1547,(R u115 Z2630 115),Z3933⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z3015,Z4034⟩⟩,⟨⟨⟨Z186,(R Z4146 u120 120),Z186,Z186⟩,Z1262,Z2200,Z3589⟩,⟨(R u65 Z450 65),Z1442,Z2361,Z3827⟩,⟨Z671,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),(R u59 Z3081 59),Z4052⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2242,Z3639⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),Z2380,Z3878⟩,⟨(R Z723 u80 80),(R u34 Z1720 34),(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨Z1038,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64),(R Z4074 u117 117)⟩⟩,⟨⟨(R u39 Z316 39),Z1375,Z2269,Z3706⟩,⟨Z600,Z1527,Z2488,(R Z3913 u117 117)⟩,⟨Z796,Z1781,(R Z2962 u123 123),Z4016⟩,⟨(R u82 Z1109 82),Z2076,Z3335,(R Z4096 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
