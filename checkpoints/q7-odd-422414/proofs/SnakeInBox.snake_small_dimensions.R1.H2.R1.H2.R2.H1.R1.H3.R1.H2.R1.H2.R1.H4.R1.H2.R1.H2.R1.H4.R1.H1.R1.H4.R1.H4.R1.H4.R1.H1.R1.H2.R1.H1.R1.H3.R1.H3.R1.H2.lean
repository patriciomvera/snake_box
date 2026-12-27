import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2569788 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16107044931) (lf 155659) (lf 155659)) (lf 1859747) (lf 7315529805) (lf 3187075)) (node (lf 1171471) (lf 15906250925) (lf 1540279456911474710) (lf 3195205)) (node (lf 47832446984211) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3375485)) (node (lf 103914654638221) (lf 1581243) (lf 1067481769849749676) (lf 136350046027806))) (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 6510223437) (lf 3424537)) (node (lf 1187857) (lf 7583834161) (lf 66526426882121) (lf 3342675)) (node (lf 118209782145159) (lf 35737953542169) (lf 1612345848116297766) (lf 128652524994576)) (node (lf 10671579287) (lf 869298094524989600) (lf 7718199347) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 7046897705) (lf 1080987069898653840) (lf 3260709)) (node (lf 1204243) (lf 63225610018867) (lf 136903762043033) (lf 3309923)) (node (lf 119309428007061) (lf 7084382990303170461848) (lf 108807751488355205353373736) (lf 128653061865496)) (node (lf 53328528777241) (lf 6912925767) (lf 136905641320629) (lf 131953610063926))) (node (node (lf 10403045515) (lf 129204227498123) (lf 1744981) (lf 3359031)) (node (lf 14161436819) (lf 4094107701) (lf 1843413) (lf 3457393)) (node (lf 10671595675) (lf 68723839311931) (lf 130307900334251) (lf 133051376877596)) (node (lf 123705863938201) (lf 13490512009) (lf 136905574121656) (lf 12885450816)))) (node (node (node (node (lf 1138823) (lf 123159664394326) (lf 1138823) (lf 1138823)) (lf 1417379) (lf 15906480331) (lf 3293443)) (node (lf 2080497675) (lf 8707709976289488486540) (lf 118761685926086) (lf 3211591)) (node (lf 47832446984199) (lf 12416639143) (lf 1089999767986790562) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 1532063) (lf 1657386792527921200) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 15033401440) (lf 11208351879) (lf 11208351879)) (lf 88859811120682653817520134) (lf 6510223377) (lf 3326235)) (node (lf 82209907429036952849072136) (lf 106114751766673) (lf 66526963769417) (lf 3490135)) (node (lf 1253401) (lf 101717107974297) (lf 127558852821190) (lf 9664692240)) (node (lf 18144022470681) (lf 811075) (lf 133605898215603) (lf 16241680498))) (node (node (node (lf 900812294652502150) (lf 133056611369066) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 47834460741651) (lf 3162411)) (node (lf 1812127763) (lf 102816485367955) (lf 136904298930377) (lf 3457383)) (node (lf 7969822186296669536392) (lf 4094124075) (lf 136904835915977) (lf 10201563160)) (node (lf 35736342700049) (lf 127007083520135) (lf 1103514964915290292) (lf 105565599039546))) (node (node (lf 13624369291) (lf 1417261) (lf 5973385237) (lf 3522871)) (node (lf 117108525703317) (lf 7852236853) (lf 1679517) (lf 3178869)) (node (lf 10537361547) (lf 35738221912093) (lf 129758144512170) (lf 100066161770526)) (node (lf 123705863905425) (lf 15638143177) (lf 1024115) (lf 15369502784)))) (node (node (node (node (lf 1335435) (lf 128657222615126) (lf 1335435) (lf 1335435)) (lf 1876137) (lf 1941709) (lf 3482023)) (node (lf 2080497671) (lf 166029477330958) (lf 118211594469526) (lf 3359055)) (node (lf 100615985504407) (lf 31339772813337) (lf 958565) (lf 100065222246416)) (node (lf 17044242358287) (lf 35738222010417) (lf 132506990739664) (lf 548899))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 819747502366670982) (lf 123709085556881) (lf 3408159)) (node (lf 114910844559503) (lf 132504104607913) (lf 123709622509781) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 1908841) (lf 100065759117336)) (node (lf 18144022437905) (lf 1679561) (lf 1099011914909499570) (lf 105565330604086))) (node (node (node (lf 1812062219) (lf 136355548954736) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 133605092925651) (lf 3359023)) (node (lf 5570256915) (lf 133603213598867) (lf 9150593986187843240136) (lf 3211625)) (node (lf 17044376608787) (lf 3959775259) (lf 132506789159081) (lf 102265050841116)) (node (lf 88521357631641) (lf 1646665) (lf 66527500640313) (lf 12483076154))) (node (node (lf 15944059559947) (lf 7315234859) (lf 14295916693) (lf 3375425)) (node (lf 17044108140563) (lf 12416622741) (lf 1843297) (lf 3375481)) (node (lf 12550660251) (lf 106115557187765) (lf 1941613) (lf 117658348077086)) (node (lf 8265006124671624773784) (lf 1663051) (lf 942139) (lf 133053792796736)))) (node (node (node (node (lf 1006706695) (lf 14362312790) (lf 1006706695) (lf 1006706695)) (lf 1026919682631073954) (lf 183623811153934) (lf 3293449)) (node (lf 87420906365063) (lf 3288702993) (lf 48934106603545) (lf 3539279)) (node (lf 118209782161559) (lf 66524816023607) (lf 2007269) (lf 117657408552976)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 1990771) (lf 15033720928))) (node (node (node (lf 9740205152083657170950) (lf 1015909) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825606697) (lf 132505178546321) (lf 3522847)) (node (lf 7674638247921714299016) (lf 1080969475564863656) (lf 136904298930391) (lf 3514795)) (node (lf 101715094462601) (lf 106115288604825) (lf 66527500754985) (lf 117657945423896)) (node (lf 53328528793617) (lf 1876173) (lf 66528305913909) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 16644014200) (lf 5033385995) (lf 5033385995)) (lf 7181017131) (lf 14430134419) (lf 3522863)) (node (lf 12013723795) (lf 1482805) (lf 1728667) (lf 3244397)) (node (lf 32437673615371) (lf 12550758555) (lf 9150666052578913616040) (lf 15369207836)) (node (lf 123705863954577) (lf 7047159881) (lf 1693419987324829752) (lf 131953878499386))) (node (node (lf 95118293049483) (lf 11879686315) (lf 1745045) (lf 3506497)) (node (lf 30238247673863) (lf 9002857885867424759956) (lf 193520556703776) (lf 3506553)) (node (lf 1286173) (lf 103916399599773) (lf 132507057873101) (lf 126454441230366)) (node (lf 811043) (lf 128656552321162) (lf 8389500989) (lf 15033172035))))) (node (node (node (node (node (lf 548875) (lf 16241279043) (lf 548875) (lf 548875)) (lf 368681) (lf 5436448781) (lf 3195139)) (node (lf 2080514063) (lf 12684992653) (lf 1540279456911376406) (lf 3227973)) (node (lf 30238650327047) (lf 1396146124410372118) (lf 133606435250403) (lf 3391869)) (node (lf 103914386137229) (lf 1581239) (lf 1080994217999302828) (lf 10604216350))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 6912663591) (lf 7583965261) (lf 3522841)) (node (lf 44532435656719) (lf 7583703057) (lf 66526426882073) (lf 3359063)) (node (lf 6715326495144419672198) (lf 66524816023605) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 10671579279) (lf 581699) (lf 63228563054643) (lf 16107044899))) (node (node (node (lf 110512261177481) (lf 136354877866086) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 1080987069898621072) (lf 3309861)) (node (lf 1812111379) (lf 32439284424723) (lf 136904298930389) (lf 3342691)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 136905372803303) (lf 131951596797976)) (node (lf 35736342732817) (lf 98531217821732469624815622) (lf 134706483601589) (lf 133053121708086))) (node (node (lf 11476787339) (lf 129205167022219) (lf 5973385299) (lf 3424567)) (node (lf 7748434236364146507923) (lf 3825639445) (lf 1843405) (lf 3482023)) (node (lf 102814874558611) (lf 68723570860061) (lf 130307900137643) (lf 10469998620)) (node (lf 106113677893777) (lf 14564335817) (lf 136905573990584) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 1482915) (lf 1712333) (lf 3326211)) (node (lf 2080497675) (lf 3288653839) (lf 972895731106496662) (lf 3162443)) (node (lf 87421443301523) (lf 12282388631) (lf 827491) (lf 85771570872336)) (node (lf 1302559) (lf 1499295) (lf 1657386792527724592) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 7583965201) (lf 3391773)) (node (lf 79724190736521) (lf 132504104607917) (lf 53332287234073) (lf 3539287)) (node (lf 48930482233367) (lf 136901614297269) (lf 127558852821158) (lf 85772107743256)) (node (lf 18144022470673) (lf 696393) (lf 134156727894226) (lf 1015843))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 63227757748243) (lf 3244331)) (node (lf 3422740499) (lf 133603213615283) (lf 123709622395033) (lf 3506535)) (node (lf 7969822190145161576584) (lf 4094124059) (lf 136904835915945) (lf 86871887822876)) (node (lf 53328528744465) (lf 127008023044231) (lf 1117027413064843444) (lf 12482797626))) (node (node (lf 13624500363) (lf 3288703019) (lf 14564368595) (lf 3211577)) (node (lf 954862087250813074) (lf 12416622771) (lf 15101239453) (lf 3277173)) (node (lf 12550643867) (lf 68723839311917) (lf 129758144315562) (lf 102265185058846)) (node (lf 123708011454617) (lf 14564270217) (lf 1024107) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 1679501) (lf 3514795)) (node (lf 122887) (lf 166029074677774) (lf 1777753) (lf 3440975)) (node (lf 118208171548823) (lf 66524279136309) (lf 1876195) (lf 102264245534736)) (node (lf 10551681742394114621454) (lf 1441187618913452080) (lf 132506990739632) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 16107044965) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 132505178579089) (lf 3440927)) (node (lf 114910844559501) (lf 132503030800529) (lf 136903762043093) (lf 3440993)) (node (lf 84122774184073) (lf 106115288703129) (lf 66528037642343) (lf 102264782405656)) (node (lf 35736342749209) (lf 1745097) (lf 133605831098546) (lf 12214362166))) (node (node (node (lf 2885804043) (lf 16107143280) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 16309199059) (lf 3440943)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 3228009)) (node (lf 17044376608779) (lf 12685107371) (lf 136904835670185) (lf 105563585773596)) (node (lf 88521357631633) (lf 7047028807) (lf 1693419988130267224) (lf 15369453626))) (node (node (lf 42333143965709) (lf 4094042157) (lf 1777877) (lf 3408193)) (node (lf 30238247673875) (lf 16443187381) (lf 53332287299617) (lf 3424633)) (node (lf 12550627475) (lf 106115557187757) (lf 68727060930637) (lf 123155906297886)) (node (lf 319523) (lf 12175328511995280900106) (lf 876603) (lf 136352327729216)))) (node (node (node (node (lf 1543577607) (lf 15033213024) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 183623811121166) (lf 3457297)) (node (lf 86871083442314) (lf 4362477609) (lf 53332287348809) (lf 3162451)) (node (lf 118208171532435) (lf 31339772715033) (lf 1892455) (lf 123154966773776)) (node (lf 1288046537603203086) (lf 12953526449) (lf 7852679219) (lf 15435874339))) (node (node (node (lf 84122371432583) (lf 1876092) (lf 84122371432583) (lf 84122371432583)) (lf 3288670217) (lf 132506252353681) (lf 3178789)) (node (lf 7674638256168252850316) (lf 1080961228892078224) (lf 123709622509721) (lf 3539297)) (node (lf 119309428007063) (lf 136902151184553) (lf 66528037642281) (lf 123155503644696)) (node (lf 53330676293663) (lf 125358554317000) (lf 112434528969722038816768052) (lf 15369420854))) (node (node (lf 5033517067) (lf 90068884532266470469812234) (lf 133605092909203) (lf 3162419)) (node (lf 14161207443) (lf 3825639475) (lf 1663131) (lf 3285391)) (node (lf 10404224881745549475850) (lf 846779546229620890) (lf 1925227) (lf 126454307012636)) (node (lf 123708011454623) (lf 14027399367) (lf 136905641238745) (lf 133053390143546))) (node (node (lf 112710479093899) (lf 12684992683) (lf 1761367) (lf 3522881)) (node (lf 47832447000599) (lf 1499191) (lf 1585320401054597152) (lf 3539321)) (node (lf 10478020867438799962132) (lf 106115557138589) (lf 132507057873069) (lf 128653464518686)) (node (lf 1368227) (lf 1679437) (lf 68727329366077) (lf 827459))))) (node (node (node (node (node (lf 548883) (lf 16643981379) (lf 548883) (lf 548883)) (lf 10773348927599370633250) (lf 14027432139) (lf 3227907)) (node (lf 2080514063) (lf 15906349229) (lf 1540278906820018198) (lf 3293509)) (node (lf 47830836371463) (lf 12416639155) (lf 1053968771944571042) (lf 3416479)) (node (lf 10537312397) (lf 1581215) (lf 1974385) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 6912532487) (lf 6510223433) (lf 3162395)) (node (lf 82208726765350394861289480) (lf 62126769446953) (lf 66526963769429) (lf 3424599)) (node (lf 7896026202252887867526) (lf 66524816023577) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 720663361889681550) (lf 614467) (lf 134706483716275) (lf 16107462768))) (node (node (node (lf 110512261243017) (lf 15436054630) (lf 110512261243017) (lf 110512261243017)) (lf 12416524455) (lf 1728595) (lf 3326245)) (node (lf 3422724115) (lf 92487031319405306755432466) (lf 123709622493337) (lf 3359079)) (node (lf 7969714099905612644488) (lf 1531963) (lf 132506789404873) (lf 133051108442136)) (node (lf 53328528777233) (lf 127008023060679) (lf 136905641074869) (lf 136351656640566))) (node (node (lf 13624270987) (lf 837764100167843978) (lf 7852433491) (lf 3473719)) (node (lf 86321931657363) (lf 7852204085) (lf 1843357) (lf 3506545)) (node (lf 10537361555) (lf 35738221977629) (lf 129207851638955) (lf 10603487262)) (node (lf 123705863938193) (lf 15638077641) (lf 136904768684216) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 1417385) (lf 15906513101) (lf 3350935)) (node (lf 122891) (lf 166029477363750) (lf 118761685926038) (lf 3244363)) (node (lf 118207768879251) (lf 1515577) (lf 860261) (lf 86871082516496)) (node (lf 18144022454287) (lf 105565600006302) (lf 1657386792259289136) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 62128917192721) (lf 3522845)) (node (lf 97316511015053) (lf 132503030833297) (lf 66526963769369) (lf 3293529)) (node (lf 84626873552489231146975240) (lf 106115288719513) (lf 127558852591782) (lf 86871619387416)) (node (lf 35736342749213) (lf 696397) (lf 134156727894194) (lf 1335420))) (node (node (node (lf 1006739467) (lf 15704490090) (lf 1006739467) (lf 1006739467)) (lf 11879653513) (lf 12470512450370236071954) (lf 3309867)) (node (lf 5570224147) (lf 133603213631667) (lf 136904298930329) (lf 3539303)) (node (lf 7969822190145161560200) (lf 3959840811) (lf 136905372803273) (lf 10940022812)) (node (lf 53330676293657) (lf 117661167575174) (lf 2039929) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 4094009387) (lf 1745107) (lf 3277117)) (node (lf 954862087519248530) (lf 16443154611) (lf 15101173917) (lf 3342709)) (node (lf 10671579283) (lf 68723839311901) (lf 1062978719843958954) (lf 105563719991326)) (node (lf 123708011454609) (lf 15638012041) (lf 1024059) (lf 128655746220096)))) (node (node (node (node (lf 89070240874630) (lf 133055269191766) (lf 89070240874630) (lf 89070240874630)) (lf 1876141) (lf 15906480269) (lf 3547567)) (node (lf 253967) (lf 1450033) (lf 53332287348821) (lf 3457359)) (node (lf 100615582834823) (lf 35737953558569) (lf 1908965) (lf 105562780467216)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 132506990543024) (lf 14362632278))) (node (node (node (lf 1122313) (lf 16241279077) (lf 1122313) (lf 1122313)) (lf 3288670247) (lf 132506252353737) (lf 3473695)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 119311441764505) (lf 3473761)) (node (lf 101715094462613) (lf 136902151184565) (lf 62129454243881) (lf 105563317338136)) (node (lf 53328528793625) (lf 1876169) (lf 2007157) (lf 117659958689846))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 14295916691) (lf 3457327)) (node (lf 10134659219) (lf 8929043885775664726162) (lf 9150593986187708924056) (lf 3309929)) (node (lf 32437673631771) (lf 12550824107) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 88521357598865) (lf 5973352521) (lf 1693419988130267192) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 3288702989) (lf 16443449557) (lf 3440961)) (node (lf 30238650343447) (lf 12685058197) (lf 193520556769360) (lf 3449251)) (node (lf 12550627467) (lf 106115557187741) (lf 68727060930605) (lf 10604027934)) (node (lf 352291) (lf 15772262603) (lf 8389566573) (lf 12885917760)))) (node (node (node (node (lf 1543626759) (lf 15369764960) (lf 1543626759) (lf 1543626759)) (lf 3691323431) (lf 183623408467982) (lf 3490065)) (node (lf 86871083442310) (lf 7583703081) (lf 66526963769431) (lf 3277139)) (node (lf 118209782145171) (lf 66524279136297) (lf 57731273252903) (lf 15369109520)) (node (lf 88521357615255) (lf 12953526433) (lf 64329148424243) (lf 15436374118))) (node (node (node (lf 110510650499207) (lf 128658296356966) (lf 110510650499207) (lf 110510650499207)) (lf 7046832169) (lf 1008921229187940496) (lf 3195173)) (node (lf 7674638256168252850312) (lf 1466419) (lf 136903762043081) (lf 3162467)) (node (lf 119307817394325) (lf 136902151184537) (lf 108807456308923179341512744) (lf 15369175064)) (node (lf 18143888220177) (lf 1630279) (lf 112434676543674628493180980) (lf 126456051843126))) (node (node (lf 11476770955) (lf 102815948431499) (lf 16309182611) (lf 3277107)) (node (lf 12013756563) (lf 4094074931) (lf 14161633435) (lf 3375473)) (node (lf 87421711769747) (lf 1548349) (lf 7315742763) (lf 128653330300956)) (node (lf 88521223381137) (lf 14564270279) (lf 136905641238713) (lf 136351925076026))) (node (node (lf 95118293082253) (lf 15906218155) (lf 48934106587159) (lf 3547567)) (node (lf 30238650327059) (lf 1396146674501828646) (lf 123709555343520) (lf 3187075)) (node (lf 10478020867438799962124) (lf 106115557073053) (lf 130307900154029) (lf 131951999451166)) (node (lf 1400995) (lf 5436448843) (lf 1711436585663037500) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1015875) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 1679563) (lf 3285391)) (node (lf 139279) (lf 15906218125) (lf 118211661586583) (lf 3342661)) (node (lf 47832447049751) (lf 101717107957911) (lf 1089997568963535010) (lf 3383707)) (node (lf 12684861589) (lf 1532087) (lf 1657386792527921232) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 7584096337) (lf 3244315)) (node (lf 82209907429036952849072140) (lf 62126769446929) (lf 53332287332377) (lf 3473751)) (node (lf 7896026205551422750854) (lf 94300641405253634983526424) (lf 128108608643271) (lf 136349106503696)) (node (lf 1318945) (lf 680003) (lf 134706483585203) (lf 16241279011))) (node (node (node (lf 900812294115631238) (lf 131957099724906) (lf 900812294115631238) (lf 900812294115631238)) (lf 11342766217) (lf 63227757764691) (lf 3162407)) (node (lf 5570207763) (lf 133602945179827) (lf 136903762026649) (lf 3424615)) (node (lf 7969822190145161576596) (lf 4094124083) (lf 132506789404841) (lf 136349643374616)) (node (lf 53330676293661) (lf 118210990497927) (lf 1117027414004498644) (lf 12214829110))) (node (node (lf 11476885643) (lf 1053936882281627786) (lf 7852466261) (lf 3506487)) (node (lf 99516339658901) (lf 4094074901) (lf 1745053) (lf 3539313)) (node (lf 102814874558603) (lf 68723839311925) (lf 129758144512202) (lf 10940039198)) (node (lf 106113677861009) (lf 14027399305) (lf 1121530463204868280) (lf 12885729344)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 14027432077) (lf 3449251)) (node (lf 2080497671) (lf 166029477363726) (lf 118761685827734) (lf 3342667)) (node (lf 87421443301511) (lf 35737953558581) (lf 893029) (lf 10939924496)) (node (lf 18144022421519) (lf 1581121) (lf 132507057856689) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 132506252353741) (lf 3359007)) (node (lf 97316511015049) (lf 106114751733905) (lf 103972048137830297449857048) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 136901614297257) (lf 127008761233574) (lf 10939990040)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 134156727763122) (lf 102266795671606))) (node (node (node (lf 1812045835) (lf 133057014022256) (lf 1812045835) (lf 1812045835)) (lf 15637815465) (lf 14430150867) (lf 3326251)) (node (lf 3422773267) (lf 133602945163411) (lf 136903761928345) (lf 3178857)) (node (lf 1269787) (lf 3959840795) (lf 136905372803241) (lf 100066027552796)) (node (lf 53330676293649) (lf 126457260597382) (lf 66528305946681) (lf 123157785346106))) (node (node (lf 1155085) (lf 3020251149) (lf 16443416787) (lf 3350935)) (node (lf 1237015) (lf 12685090997) (lf 123159531061404) (lf 3252619)) (node (lf 10671579275) (lf 95509714816837451367415836) (lf 129207784521898) (lf 10603749406)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 942187) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 183623811153990) (lf 3211529)) (node (lf 87420906365067) (lf 4362477613) (lf 66526426882133) (lf 3490127)) (node (lf 118207768879239) (lf 35737953558553) (lf 1941733) (lf 9664225296)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 132506722107568) (lf 15033172003))) (node (node (node (lf 9740205152083120300038) (lf 16242221170) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541159) (lf 123709085524113) (lf 3490079)) (node (lf 7674566190327676371080) (lf 864788446778294416) (lf 123709622509769) (lf 3490145)) (node (lf 101715631349911) (lf 136901614280857) (lf 66527500755017) (lf 10201096216)) (node (lf 35736342749201) (lf 1745101) (lf 68727597867061) (lf 123157516910646))) (node (node (node (lf 2885902347) (lf 16241361010) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 16309215443) (lf 3506479)) (node (lf 10403111059) (lf 8929061901273685835922) (lf 1728715) (lf 3342697)) (node (lf 32437673615379) (lf 12550824091) (lf 9150634525732254580904) (lf 123155772080156)) (node (lf 123705863954585) (lf 7047094345) (lf 1693419988130136120) (lf 128655343566906))) (node (node (lf 95117487743115) (lf 4094009357) (lf 2007253) (lf 3473729)) (node (lf 47830836387863) (lf 16443220149) (lf 193520556769312) (lf 3473785)) (node (lf 6862900449933387776138) (lf 103916399665309) (lf 110016824868412175078228012) (lf 15369224222)) (node (lf 417827) (lf 15772246155) (lf 8389566525) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 6912548903) (lf 1712209) (lf 3522833)) (node (lf 86871016292486) (lf 4362477585) (lf 53332287348761) (lf 3293523)) (node (lf 118208171532423) (lf 66524279136281) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 10805829783) (lf 12953460897) (lf 7718330419) (lf 15704342563))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 3825541129) (lf 1080978823225868432) (lf 3227941)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 119311441666201) (lf 3260771)) (node (lf 101715094446217) (lf 136901614182553) (lf 108807751456828358694338600) (lf 126454038577176)) (node (lf 35736342732825) (lf 5839069255) (lf 136905641320661) (lf 128655075131446))) (node (node (lf 13624254603) (lf 129205167038635) (lf 1089988771796639890) (lf 3309875)) (node (lf 14161240211) (lf 7852171315) (lf 14094516378) (lf 3441009)) (node (lf 87421711769739) (lf 35738222026781) (lf 130307900334283) (lf 131951865233436)) (node (lf 106113677893785) (lf 15638012103) (lf 136905574121688) (lf 12483264570))) (node (node (lf 112710479126669) (lf 12685025453) (lf 1540279456911474758) (lf 3178821)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 1859683) (lf 3219847)) (node (lf 86322065875085) (lf 864795044787683500) (lf 132507057627309) (lf 133051511095326)) (node (lf 1466531) (lf 7315497035) (lf 3162371) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15da42dc4570911 0xa8438a485d8a1e 0x109c20b485f8546 0xe8c1d4851e90c3) (w 0x7cc0fc852090c7 0x219e1f183ba90cb 0x1b12434c083051d 0x21ae33886c58e0e)) (q (w 0x19c4317c7070c5d 0x194a437c19510db 0x21ce36388718dea 0x1bda43ac7070ce1) (w 0x1bde36485d50c22 0xe6433dc6150cf5 0x1b1c37a863290ef 0xe64309867890f3))) (q (q (w 0x1bd4379487b8c6e 0x175443fc67510fb 0x1bcc37a86de9103 0x221628185289107) (w 0x1942443c4bf0775 0x18bc37848898e0e 0x1bd4359488b8332 0x6ec27d488d8de6)) (q (w 0x224629985d2911f 0x664449c62f0d61 0x225e38386f0912b 0x1bce30786f30bad) (w 0x1bc244cc7070d61 0x1844364489b8d8a 0x194643a8650913b 0x219a43ac8970cc1)))) (q (q (q (w 0x1c1c36e4897880a 0x18e630a8638913f 0x15dc31f86ef0db1 0x187635c861c8aef) (w 0x1b72450c2230519 0xa841cc48a39112 0x19543718634914b 0x22a608b848e914f)) (q (w 0x22ae0dd81b70e35 0xe6427d85d10b19 0x22b633886b10dba 0x22be0ff82d10029) (w 0xbf232dc6fd0cb5 0x14ec2c448b18632 0xf8c247453b853a 0xf6c1e748b387b6))) (q (q (w 0x22de4538196916b 0x22e60da80f50331 0x179245dc2eb05a5 0x13342f248bd8982) (w 0xe5c4368198917f 0x230e26584fc9183 0x1ada462c7950029 0x232633c88c78d72)) (q (w 0x23361cb88cb89f2 0x13f234ac6e30d29 0x1ae434b48cf886a 0x198a468c6570d2f) (w 0x224c27c460f8c1e 0x5940b4801491a7 0x520b2c16b0f16 0x1e3c00a48d58f5a))))) (q (q (q (q (w 0x1e663cc80148f1f 0x1a1a3c5c78b0029 0x235e32283af0c1a 0xe5a443c4b5110d) (w 0x184432a48d99192 0x236e33b82910cab 0x175a46ec7070cc1 0x237433848df90fe)) (q (w 0x199a471c30111c3 0x18dc18088e58c26 0x1a9637a86a491cf 0x23ae24188e98c66) (w 0x1bc4351c7070d45 0x23be307863291db 0x23c62c686150dcd 0x23ce31b88e50605))) (q (q (w 0x19623c3c7870029 0x1a9434946158c2a 0x1ed418c881691eb 0x12743e248f78fc6) (w 0x1ac247cc7b70f6a 0x1c1438148fb8d46 0x23f630986368e07 0x1edc3f28319104d)) (q (w 0x19ac37f863c91ff 0x184c32b466b840a 0x1972309c6370522 0x181e32082c50c0e) (w 0x18de40687950431 0x86233fc67f075d 0x19123cac83b0f5a 0x1a1c306c2050c1a)))) (q (q (q (w 0x16b2171c3af05c6 0x1ac2322c5130a32 0x116424647ad9112 0x15de2bb82049203) (w 0xe5a481c5030ad1 0x1c1c348490591b6 0x64a483c6b10e0f 0x150c429419391de)) (q (w 0x1a5431a4909908a 0x203a486c41b1217 0x1a9a487c8130a86 0x21c43314911913a) (w 0x11e40c380ec8cc7 0x23ac0cc42f585ea 0x244e37a869290e3 0x17b43bf82cd0ed5))) (q (q (w 0x1d8a48ac7830bd2 0x21321b0c36106be 0x148a48bc75d06da 0x21ec0cc49198a66) (w 0xc9e335832690f7 0x19ae28985190b55 0x246e14888a70331 0x165a48ec8b50b2d)) (q (w 0x155a48fc2430492 0x24862ca859307ca 0x1f543bc81550eb5 0xf8c1f485969247) (w 0x249e30886e0924b 0x24a613d82850ad5 0x24ae28b840d0b05 0x137a496c29f0731)))))) (q (q (q (q (q (w 0x24c61f8892f888a 0xd0a499c8a30b11 0x122a49ac20d0426 0x113c1dd4937910e) (w 0x24ee28b85809273 0x17fa49ec6630525 0x814003863b0dfa 0x250629885d4927f)) (q (w 0x250e42583190fd9 0x25161478651072d 0x17fe30085ff000d 0x1762300c16d0f31) (w 0x13ba43ac30110ea 0xc643a3494788da 0xc7c2eb4949862e 0x253611185249297))) (q (q (w 0x141e10085130a0d 0x15ba4a7c6110cc9 0xe624a8c06300ca 0x227c34849538632) (w 0x1b8430886768d23 0x1b8618c876c8c23 0x227e0b9845909bd 0xe544aac8e105fd)) (q (w 0x3d40c982fe92af 0x253c3644193863e 0x253e2a285908d93 0x165a451c8a3051d) (w 0x1bf434d4959852a 0x256e2da85d68d37 0x1c8a345c6fd0d15 0x1fca4aec2a1053e)))) (q (q (q (w 0x115c26f495f863e 0x258e37a86c692c3 0xeea499c9330521 0xd8c3a9496589c6) (w 0x259e23983ba86c7 0x155a4b4c3dd0919 0x155e2c88595049e 0x12c625884b70775)) (q (w 0xeea4b5c4dd0919 0xbcc2e4496d8992 0x25924b7c5df0bca 0x128c2eb497189c2) (w 0x148c364830092e7 0x178c12885548d93 0x228c2c549758bbe 0x196647886589147))) (q (q (w 0xbfa397c72f0029 0xb0c49f48f18c1e 0xbdc2e542bf857e 0x1e41be81888587) (w 0x25e6236848c92ef 0xeea103c2070029 0x14644b7497b886a 0xf941dd497d8bbe)) (q (w 0x260627f85ac92ff 0x134c4c1c40b09f9 0x812269c3b1076e 0x144c28248d791ae) (w 0x84402183ba8a0b 0x236646c84f68087 0x1232372c6b90dc9 0x221c454498588ae))))) (q (q (q (q (w 0x114c23b85aa9153 0x262624f84f6930f 0x262e2ef82510bc5 0xe624b4c9690921) (w 0x20c388498d91c2 0x181e3038204931f 0x13da4c8c2df0b36 0x101c26f49939126)) (q (w 0xf941ed852c932b 0x266628185aa932f 0x266e17f88ef0331 0xe524cec36d0729) (w 0x10442c048df91be 0x267e15885928b03 0x1224d0c90709e9 0x165a4d1c02507c2))) (q (q (w 0x23ec27d49a58a86 0x13141dd49a78906 0x14c42cb44c58996 0xc941cc85d9052a) (w 0x25b6261896c9353 0x13ea217c42f12f5 0x26ae0cb897b9126 0x1caa4d6c1550329)) (q (w 0x1ada4d7c7090356 0x109c27c46b78dca 0x26c648384168dcb 0xbfa472c8e50d51) (w 0x26d60ca89b391de 0x26de24088e90331 0x14aa475c8eb0329 0x109427d49b98a8e)))) (q (q (q (w 0x1a1e34383ae9377 0x26e24dec03b0285 0x8b610c8583045a 0x19824dcc4ff0add) (w 0x1ae435446619132 0x1ae613188ae8d53 0x122244cc1e909f9 0x19ec4ce49bf879e)) (q (w 0x19f433449c18d76 0x1224017848c8cd3 0x271635b84f49387 0x270c4df49c78b0e) (w 0x272619785e4937f 0x11fa4e5c4110775 0x41c0ca49cd8782 0x274622983ba939f))) (q (q (w 0x12024e9c5330a3d 0x17924eac6b30d4a 0x275e2a5852b048a 0x14aa4ecc3050b59) (w 0xeba4edc54b0456 0xc41e646838d06 0x277e29489dd8a56 0x15aa4f0c5430bbd)) (q (w 0x26fa4f1c25707e2 0x13fc28f49e58972 0x120c47d84f493cf 0x1a1634283ae91f7) (w 0x16ac2d982ed0b95 0x106448384f893d3 0x178a4f6c08513d7 0x5d426f49ef898e))))))) (q (q (q (q (q (q (w 0x27ce298851e93e3 0x13da4fac10705fd 0x244c36349c19382 0x244e1fa83ba8d8f) (w 0x65a4fbc5430b21 0xc5c1cc49f9810a 0x214486819693f7 0x14161008504921b)) (q (w 0x171a118c1fb0461 0x14642e445c78a32 0x142610085088b93 0x99216ac1ff05a9) (w 0x7f4133426583fa 0xb5e0ff82d684cf 0x172a169c1ff05a5 0x14542aa45cb8a32))) (q (q (w 0x156628a85588aab 0x22ea2c1c5170b05 0x11dc16148bb83fe 0x14f6286853c8587) (w 0xf0a2dec5110b79 0xe941f943c38746 0x96e0fa825a87e7 0x150229fc50d0a7d)) (q (w 0x14442dd45418a1a 0xb160fb82c48b77 0x8a2226c3a70899 0x7e4280422983e6) (w 0x144628889908a03 0x1a116c00d0459 0x182c00346098c12 0x180e30180068c17)))) (q (q (q (w 0x812003c605000d 0x18f410246058c76 0x18f631f82048c77 0x81231fc6410409) (w 0x1a041d742058c86 0x18ae382862a875f 0x186a310c6f50c41 0x19f430f461b8dc6)) (q (w 0x188e33e86228c3f 0x1af2316c67d0c59 0x1bf431246418dfa 0x190e37e86468c4b) (w 0x180a323c6fd0c91 0x1bfc31d46038dfe 0xebe37f83ae8c77 0x1a324c6ef0da5))) (q (q (w 0x1bbc31e40078dde 0x19f637786828c7b 0x18fa340c6db0d7d 0x1abc30c463f8db6) (w 0x1a0e357869e8c33 0x182234fc6af0d59 0x1abc34246098d5e 0x18a633786288d0b)) (q (w 0x182a327c66f0c9d 0x7ec00a460b8cde 0x82e105801483f7 0x52100c2010029) (w 0x7fc00a41fd83fa 0x826104801483ff 0x52337c7670029 0x1ea400a46ad8f3a))))) (q (q (q (q (w 0x1af63d280148d5f 0x5235fc74d0029 0x1c3c00a46d38f42 0x360068218802b) (w 0x862008c0110431 0xea428040138026 0x144c28442198a16 0xb0e28c82c28a03)) (q (w 0x8b2284c1f70a21 0x244428f422d8a2e 0x8be11782d28a23 0x7fa183c3071175) (w 0xe5236dc011001a 0x10442ca46e386be 0x14dc29c88d68ddf 0xe5c308858a8a6f))) (q (q (w 0x1bd6304865e8c23 0x1bf62d6846f0b65 0x107437fc90b032d 0x165c140893a8e0b) (w 0xdac306470f8b22 0x1d9e2df89e08e9b 0x1e761cc887f0bb1 0x10ac37fc6ff0831)) (q (w 0xaf44c047a1810a 0xe7e1cf85968f4b 0x160a261c4c30ecd 0x21fe2b787a984fa) (w 0x1b5246bc0ef091d 0x1b4429e46d58d0a 0x19c44d449118c76 0x2606319862f10fa)))) (q (q (q (w 0x14a24c8c1130919 0x14a24fec3c50a8a 0xf1424749ff878a 0x27f628189fc9403) (w 0x280e1ef83db0b21 0x28162ca83e50b25 0x165a503c6830d81 0x140c4f44a09856a)) (q (w 0x283628185669417 0x174c2ec82e50b79 0x15400e860a85cb 0x1132507c41b082e) (w 0x284623f8483019a 0x3342268a0f0d41 0xfe2066c47f0906 0xef444244098812))) (q (q (w 0x28561fa85669427 0xdec0084a178af2 0x105c02a83f29433 0x183436b4a1b8836) (w 0x287e46484f6943b 0x5a44b04a21872a 0x289608c89849447 0x1062507ca0f0d1d)) (q (w 0x17dc1ca4a2787e2 0x14bc1ef852a9453 0x27564ea84f69457 0xef4516c0ef0921) (w 0x28c61e5848e945f 0xbfa519c8d30329 0x3940714a358b36 0x159c12f8582946f)))))) (q (q (q (q (q (w 0x139c1dd4a398ade 0x10443d444e789d2 0x28c23d4c5670ade 0x1a2c33f4a3b823e) (w 0xc41184a3d9436 0xc2451fc52b0a52 0xc2629589d70bca 0xeea520c54d0775)) (q (w 0x27fa521c4bd0966 0x48451849ff8a92 0x14a41ee89de948b 0x133c26383ba948f) (w 0x292e23b896e9493 0x219a526c54313c2 0x25ba433c4730816 0x1792527c3b30a9a))) (q (q (w 0x182c3474a51867a 0x2956271896c94a7 0x295e19f803f0295 0x172252cc279056d) (w 0x165a2aac555041e 0x275c51f4a5b883e 0x297e22e85b294bb 0x13e2184c5030611)) (q (w 0x3d40ca46b78d6e 0x298e20583ba94c3 0x29962e082cb0b5d 0xeb42248a5307e5) (w 0x33423f8055003a 0x1c1c35188610836 0x109c27a88fb0d62 0x294e03e80b480ab)))) (q (q (q (w 0x27fa533c30d0bc9 0x190430249ff8a06 0x9f41324a698432 0x223644684f694d7) (w 0x259a536c1070331 0x4742464a6f880e 0x16fc2d54a7188b6 0x11740b984de94e7)) (q (w 0x29de2a1830894eb 0x17fa53cc4530b55 0x165a53dc605019e 0xedc2684a7d8496) (w 0xcfc2f24a7f8762 0xe742f24a818a96 0x2a0e07a899a873b 0x1792542c4110b21))) (q (q (w 0x140c2d64a878676 0x249c213858c9513 0xb406d81fa9517 0x1814323825a81b7) (w 0x100c23482e2951b 0x5f40bd823904ea 0xb8e0ae878684eb 0x1f12547c36d11b1)) (q (w 0x140c2b74a91864a 0xb8e0af82e29527 0x288254ac5ed0f5d 0xa3a510c4ad064a) (w 0x5643054a978ca2 0xd9c1ca4a9982ae 0xa6c3024a9b8646 0x13ac1dd4a9d852e))))) (q (q (q (q (w 0xa6c1024a9f89da 0x443c34aa1852e 0x2a8e00687bb0026 0x2a9623a846b0b55) (w 0x11cc4b24aa78a06 0x21c607b887092cb 0x2a8a554c9070831 0x9344d14aa38f76)) (q (w 0x2a8a4d1c0b70176 0x1e72555c37d06f6 0x148a3cec2a10a66 0x224244dc5d91136) (w 0x271c35985f510fa 0x21fa2fac53309ea 0xeea43fca0d0a06 0x2a9c52389c787d2))) (q (q (w 0x22bc52f4aad8a06 0x17042d64aaf8f0e 0xce45514ab18596 0xffc2c34ab38666) (w 0x1b2c34b8423082e 0x1cea1ffc6c50dba 0x2ad618b88ff0982 0x25d2525ca4b0bbd)) (q (w 0x123a2aac96f0aaa 0xa424b7c48901b6 0x238c1cc46598cb2 0x2ade06c81fe91c7) (w 0x298e26f846d14c5 0x16cc2d582ed05a5 0x12341ee83ce9573 0x2aee22c83cf8922)))) (q (q (q (w 0x16ca55ec4570b65 0xbb622b85ab05da 0x16ca55fc26d127d 0x2b0622b82ed05a6) (w 0x238a561c99512cd 0x92411848e3862e 0xe5a562c5290a5e 0x1eda563c35f0386)) (q (w 0x5bc3004ab5956a 0x12344b48ac28c03 0x15bc53585669593 0x2b2e1e283ba94d7) (w 0x1812566c2a30e25 0xa844fd4acf8c8e 0x1946328828c93f7 0x2b4633888dd05f9))) (q (q (w 0x2b4e1fa84110ad9 0xa6014802b0a5d 0x124424683c51585 0x117e236845e95ab) (w 0x496004800f0249 0x177a56bc223103d 0x15342c849f393e6 0x85c4e385e095b3)) (q (w 0x160a4e3c2d31176 0xd04106824b0b2e 0xeec44b83e90bc2 0x15a42b785171492) (w 0x271c1aa8ab10702 0x2a942d685ab01c2 0x1f642f68852912f 0x2436215890c938f)))))))) (q (q (q (q (q (q (q (w 0x1ca256dc5ed0fe9 0x104450a4add8bda 0x2543864897912e 0x10ac2c64a15810e) (w 0x2b5e56b87b695bf 0x13ea570c42b0e35 0x1202554c4271552 0xf044384ae3820e)) (q (w 0x1db40dc871495cb 0x3d443d4ae78fca 0x2bae2bd856895d3 0x16aa576c1071335) (w 0x22ec12f856f09ae 0x262c2f182eb0db6 0x38444b85df0a2a 0x106244bc5ad0b56))) (q (q (w 0x2543b6498b884e 0x4400686ae95df 0x343c54af1906e 0x2bce00987d30022) (w 0x19ba57ac3c10ef1 0x4c3bb800d0022 0x4c3c74af78eee 0x2be63f4800d0022)) (q (w 0x165c49dc40d1275 0x22342eb4afb8b26 0x2bf651583cc911b 0x1f8a57fc5030a5d) (w 0x14aa580c7eb0782 0x1b142904b038a06 0x137c4ca83f8960b 0x2c1e21384fa87f3)))) (q (q (q (w 0xf3a584c42f0b2d 0x127c47d4b0b88b6 0x12344e1812291f7 0x10c421b83ba961b) (w 0x2c4613e8af6961f 0x110622083b10885 0x16b2221c77712e1 0x1622589c2f305d6)) (q (w 0x2c5e1508b158a66 0x14ac29483db123d 0xacc57b4b198aa2 0x1040a24b1b855a) (w 0x150c2c94b1d83ce 0x2c8621c83ba963f 0x225a43bc29510ed 0x1e0a4ecc50313b2))) (q (q (w 0x17b43b54b238bda 0xfa41ee8884964b 0xb4c0078a6a964f 0x1ae457b822b8456) (w 0x140c2d585b30b82 0x151c115852a9653 0x21fc13e86b915ee 0x8ae2818a0d0ade)) (q (w 0x992595cad50799 0xf7c5954b2d80d6 0x364596820d147e 0x2c07082cf01ba) (w 0xb4a596c5030eee 0x114c2d585c3122a 0x19bc1e483f50776 0x1ac2818777165a))))) (q (q (q (q (w 0x116c337491586aa 0x11743374b2d8796 0x16cc37e89130792 0x140c3bb806b122a) (w 0x11741fb866e922b 0x2cc64688290965f 0xecc1e48b2f13d1 0x2caa599c5030eee)) (q (w 0x2cae00580dd01b2 0x277c1068aeb0ab1 0x2cac33783cb045a 0xfdc22985ab0b86) (w 0x2ccc1dd86fd0ad2 0x140c3bb891515a6 0x16ac2e1822a922b 0x140c1db86fd08a2))) (q (q (w 0x1ddc1e58b2d13d2 0x8b2115c9150a06 0xedc22985ab0b86 0x125c250867c845b) (w 0x1a8c50d847f0d1a 0x10ac2c386dd0e0e 0x93c22280b90e1a 0x10343be855913d2)) (q (w 0xeec1fd8a17082a 0x14c40148025045a 0x1ddc3b889df079a 0xef42ad87750ede) (w 0x283413e85710f02 0x8b628189150ade 0x8b44b080670455 0x8ae28189150ade)))) (q (q (q (w 0xa3450a82950171 0x165c3be422d8526 0x1c3450a841b0856 0x2c8c3b543cd8172) (w 0x24542b78263082b 0x11744f445878a06 0xecc1e485870cde 0x8ae28187770456)) (q (w 0x15bc13e89d715ed 0xf741e48b2f141a 0x161e11585c10a06 0x2b4c506854b1621) (w 0x161c1dd891313be 0x16fc2818777165a 0x2ca22c3c22b0b82 0x2bdc2a5852b0062))) (q (q (w 0x8ac2818a0d04fa 0x1ddc1dd8ad307ea 0x140c11585c10b7e 0xf244578b248063) (w 0x140c2c385b30062 0xb1c44b40318f06 0x19f628185878b5a 0x178c5358aa71225)) (q (w 0x16b407082d3060a 0x225a48ac5030b56 0xf2433e8915059a 0x16ac2d680e10cde) (w 0x8ac28187770062 0x9841fb856e8063 0x276c57b85030062 0x19f6281822b058e)))))) (q (q (q (q (q (w 0xeec1ee854914b9 0x170416986b915a6 0x2428187770b7e 0x19f41158031001e) (w 0x8ac281867d112e 0xf34468822c8cfb 0x2bdc4958243048e 0x86c12b827d00ba)) (q (w 0x24597856e80bb 0x140c33e85b30062 0x25441de805c845b 0x152c295806b141a) (w 0xc4116826115ee 0x8ac33e85ad0b82 0x24944eb405d8a06 0x90c02e85790776))) (q (q (w 0x283457b854b0a56 0x1704116806b04c2 0xc433e85ad0dfa 0xc628187770456) (w 0x1762bc85450775 0x1742ac83b110fd 0x16b437e85c10457 0x28345628af7058e)) (q (w 0x1ddc004806b04c2 0x2214281852f0492 0x2ac4132422d8062 0x16b4165826484c3) (w 0xb1c2e1822a858f 0x9f42b18af704c2 0x140c29782490eee 0x8ae1168031110a)))) (q (q (q (w 0xa321e6c38704c9 0x32c162865b153a 0x1854334830105fa 0x1db418c85d50df6) (w 0xd143ba87650702 0x2214298859904ca 0x16d416c82570436 0xb1c1e687690f02)) (q (w 0x14bc116821304c2 0x19ba130c5030062 0xb1e070822f845e 0x1bf42e585491225) (w 0x8b43bb82c70b5a 0x2bdc12f822b141a 0x140c297824904c2 0x2b12115c031110a))) (q (q (w 0x14bc117800b059e 0x8bc11585b2845f 0x8b41308af704be 0x2214281852f0492) (w 0xa8c499422b8062 0x254405c870d142a 0x86c4428531045e 0x15a42b880310a5e)) (q (w 0x2b3a116c5030456 0x14c12d8313063a 0x19a4146829105fa 0xa8c2c486e70c2a) (w 0x2b1401480b90e1a 0x8b41a282cd0ed2 0xfb42e585ad057a 0x1e042ac83b307ca))))) (q (q (q (q (w 0x14c42ad87750eca 0x221429782490436 0x84c3be85710062 0x160c143828104d2) (w 0x140c115856915a6 0xeec2df8a788053 0x22143bb80290a92 0x140c1158ad30062)) (q (w 0xa44c3805c8053 0x15a401888850eee 0x1cca014c5030456 0x1cea018c7dd0946) (w 0x209a02ec49d0946 0x17602e8747093e 0x8ae40484ad0e71 0x205a116c3c10a45))) (q (q (w 0x26fa02ec05d0456 0x233a115c48907be 0x1dfa117c3b1098a 0x153c57d42498052) (w 0xa1e0d48a6084c3 0xb1e24483df0bc9 0xfcc12d864f0d1d 0x185414785ed00b6)) (q (w 0x15cc2ba84f50d76 0x231c27a42cd8b16 0x10644e282cc879b 0x1daa166c4271342) (w 0x1dca2bac3870716 0x193e455870d039e 0x163233ec4270f81 0x2a2c31a46b78d6e)))) (q (q (q (w 0x22ae04a819a8d73 0x244e15482af1545 0x53248ac4b109f9 0x2540cc492b81ce) (w 0x254604a8aa89267 0xd7e1af81c71199 0x233652483371255 0x51417781a10311)) (q (w 0x25920d0c0e71256 0x43c3c34965896e 0x145c2c049a18216 0xcb61968ab28b03) (w 0x2682327c64f15cd 0x4c36d41118222 0x26861da8a4e8db7 0xb1a4e2c38f1569))) (q (q (w 0x19ac4f442c7897a 0x27a60e38a8e93b7 0x2332130c20d04c1 0x7440d048cd842e) (w 0x14de28685368343 0x26e04d80090139 0x1d8a04ec1cd1441 0x2bca510c829035e)) (q (w 0x172c2d64a4f8fa6 0x2c0bb4a5d8dfa 0x140c4ee41778012 0x10a439449dd910a) (w 0x145428b859294c3 0x2a2e1e0884494f3 0x1562547c1c10ea5 0x2162559c52b1456))))))) (q (q (q (q (q (q (w 0x14fa55ac8450a66 0x2b4c2c14a1d943a 0x2bf42974ae78ad2 0x14042d484de95e7) (w 0x4400982008a03 0x7ea57ec513001a 0x11bc2e44b118026 0x172631f866c88df)) (q (w 0x17522aac4770aa9 0x115c2d5466d8a66 0x2c9622b89c29647 0x2ca60a981510c15) (w 0x5f2595c8c70dc9 0x27c2038c05900e2 0xf744b34b2d87ee 0x17924b3c48d0922))) (q (q (w 0x1482597c3e507c6 0xf040664b338a66 0x1dfc014877a819b 0x21d2014c5e90bd6) (w 0x21d618f84a301f6 0xcbe195832f15f9 0x2cd6033806b12c1 0x1cba59bc8db0725)) (q (w 0x3439e80110026 0x340fe4b398e7a 0x17cc3c54b3b8026 0x21ce4398290967b) (w 0x150259fc543147d 0x3d439c46d58daa 0x88c3644b41820e 0x4c00687988d93)))) (q (q (q (w 0x3dc3e64b438022 0x1ed25a2c7330ed6 0x2d1e5a0873101ee 0x2d260d881b50e35) (w 0x2d0a00ac0110029 0x34356481d903a 0x2d0e41680110026 0x246a578c01315e1)) (q (w 0x234420c4b4b8446 0x88c42148d1851e 0x115c5644b4d8f8a 0xf7c1f4885a969f) (w 0xf6c1f1885a87bf 0x216c293822a87c7 0xf7c1dd8a6f130e 0x8ae22b899512c2))) (q (q (w 0x225637280951129 0xf045a8c0950839 0x2d56083830096a7 0xa441468053157d) (w 0x14842da87a496af 0x183c4b185d51162 0x2543b947a590fa 0x2d6e150839696b3)) (q (w 0x2d7618b81b30729 0x2d7e086811703f9 0x21ea5b0c0951235 0x177a5b1c29f0106) (w 0x1fba5b2c5190a2a 0xae25b3c95d10be 0x3642464b698496 0x2db61e0841a96d7))))) (q (q (q (q (w 0x1dc2461c1d71185 0x16dc5344b6f8106 0x1d361b3874c94d3 0xa34148805304b5) (w 0x12a625489ba96e3 0x14a629483db13bd 0x23124ddc0950ee1 0x17ec2c4416382c6)) (q (w 0x28ac1dd45fb8baa 0x2dce1f8886093bf 0x17820acc1590bfd 0x13342f14b758a86) (w 0x2de62db85d496ef 0x2dee2bc83f50ad5 0x13f45bec4eb161d 0x1d545bfc4ed098a))) (q (q (w 0x2c3c44c4b818e32 0x6b45c088089707 0x20340d381bb036e 0x2b7a5c0c1b30e72) (w 0x130c2174b85854e 0x130e35886e4885f 0x2c3c27e4b878c5e 0x2e2e08185fe9713)) (q (w 0x2502216c42d09f1 0x2a2440749418b6a 0x2e3607281269513 0x23c2026c04d02f9) (w 0x23c60ca8633068e 0x179e19f854f0bcd 0x20625c7c54d1611 0x15025c8c7cd0bda)))) (q (q (q (w 0x1506290852507a6 0x24962ca89251395 0x2e2a0abc15702b1 0x8642a0415981fa) (w 0x272e4b684fc8a83 0x2e2e27e84ed12d9 0x24925c9cb470ee1 0xcf45bb492588e6)) (q (w 0x2e56453828e96ef 0x15aa5cbc50315e5 0x29025ccc2790502 0x15fe2ca85970afe) (w 0x15fc520c4331641 0xacc15686369643 0x296e14a8a5a9737 0x10625cec3e90bc5))) (q (q (w 0x10e44a74b9f810e 0x1ade21386b6929f 0x17542ec84670b79 0x16f6043871888cf) (w 0x2e862a284390b2d 0xb1252fc2cf14bd 0xa7c4a946f58dea 0x1c313815a92a7)) (q (w 0x17f42f485ba8c4f 0x183434286ed0802 0xa5c18a830f1542 0x1bb645382928b77) (w 0x107c05c48a78332 0x56c31486a09747 0x1212314c0d1089a 0x1bd25d2c3a3074e)))))) (q (q (q (q (q (w 0x273a37ac1f7019e 0xdba5d3c1071366 0x20c460436f8b92 0x15f62be856a8b93) (w 0x21225d4c30f1541 0x2532424c5eb0bd2 0x2443134bab8782 0x16a444b408b8116)) (q (w 0x154c2f245a78b4e 0x126c21289a6975b 0x97c2be43bf877e 0x172614f85c88afb) (w 0x1c8a5d7c3ed008d 0x20825d8c429084e 0x198417f4bb38bd6 0x2ed62f587c68cc3))) (q (q (w 0xeea5dbc2b30b2d 0x2543b44bb980fe 0x252454887309777 0x25244af87349523) (w 0x2d1c07d872c92bf 0x97c5754bbd88f6 0x2f0607b8932977f 0x178a59dc0111675)) (q (w 0x41c3e04bc3866e 0xab415986da978b 0xb7e16f86f4978f 0x1c92578c83715e1) (w 0x21c4a24bc9810e 0x158c2044bcb853e 0x109c3f7440980d6 0x1d7c1b688528ac7)))) (q (q (q (w 0x1b9446488a4979b 0x2f462f48814979f 0x198e14986631161 0x2db2439c8730a45) (w 0x2672598c2231662 0x34c2844bd390da 0x2f5e2a185e497ab 0x8fe2ff823f0c09)) (q (w 0x2f320b1c16702c5 0x189a0b3c395114a 0x4c00a4bd980ae 0x39c0a14013801a) (w 0x2ea65d48394802b 0xc0a0a3c0e7028d 0x1d405b493d927a 0x97c2bd828897b7))) (q (q (w 0x73c3854bdd80fa 0x17042f14bdf838e 0x1a8c0664be1866e 0x88c11640cd8e0e) (w 0x214c2f58846845b 0xc6424e85d8908f 0x2f963208a9c97c7 0x5321bbc3770c6d)) (q (w 0xf043ea4be781d2 0xcdc19f8af697d3 0xf0424e805497d7 0x164c1428afa80ab) (w 0x2fbe123814a97db 0x17825f8c90b14d9 0x6bc3a94bf38b82 0x2fde2f687c897eb))))) (q (q (q (q (w 0x1d425fcc2791675 0x17bc4264bfb835e 0x1f6433687dc97fb 0x17cc3b5466d8faa) (w 0x17b43eb4bff8ef6 0x17cc2f587de8faf 0x300e51087829803 0x30163bd85eb0f05)) (q (w 0x1f62603c0950ed5 0x17b43ca4acd959a 0x17b442b4a4f949e 0x1f6a605c5f11813) (w 0x303660587df0bd2 0x228e12b85711145 0x1fba607c507142d 0x1cd2608c743039a))) (q (q (w 0x1cb2609c1bb036a 0x1caa60ac1bb039a 0x1d2a60bc1b5035e 0x305e60b872d0382) (w 0x1f7260cc3c1107d 0x1c740094c1b895a 0x1d2425688588027 0x306e60d87328e3b)) (q (w 0x30763a48bc10f05 0x17b43b58bc10e65 0x307635d8639183a 0x307e0dc81cb0e59) (w 0x307c38681b50e11 0x62423c80ea983f 0x78c15483a081d7 0x1f5e60087d69843)))) (q (q (q (w 0x215a572c09515c9 0x2132424c84917fa 0x276a5fecc010fae 0xdf46104aa5954a) (w 0x28661be8a189843 0xe82611c4290e49 0x15ba0f1c37503c6 0x345884c2584c6)) (q (w 0xf7426a4b118022 0x1df21eec48d0922 0x28641d044d5884e 0x1544224c2783be) (w 0x1eac403885310b2 0x285414740558bda 0x30ae2f487949853 0x206245bc8b7051d))) (q (q (w 0x127c3e64c2d8bd2 0x19ac5a74c2f8e66 0x122618c45702de 0x30ce05a80bb07ce) (w 0x2ef2115c5150455 0xab45ee4bbd85f6 0x248653c892097bb 0x2e3a50ec50d1439)) (q (w 0x7745bf4b8f8766 0x17260db85c896ff 0xafa5b1c1b716c5 0x8542bf42bf83ee) (w 0x2c8610a8b208aff 0x8ba2ddc3190b75 0xde45ee422f876a 0x249653c892497bb))))))))) (q (q (q (q (q (q (q (q (w 0x2702590c2ad1641 0x9f459d49c1838e 0x30d61de83ee84fb 0x1f3261bc69516d9) (w 0x6c43854c398062 0x26be4d7872c9877 0x30f63c181a90ec5 0x30fe3be81a90ebd)) (q (w 0x13f2620c1a91359 0x6a461d4c43898a 0x107c5b64c3b935e 0x2e965d287f6988b) (w 0x224658a88831121 0x1f363e6849d0f9d 0x2c56414849d1031 0x214a61fcc3f0e85))) (q (q (w 0x17a442c4c478bd2 0x312e0d487569893 0x1ca2626c3bd11ad 0x13f2627c783010a) (w 0x26fa628c4b707c6 0x314e22b84e30962 0x10c458784b112f1 0x115c4c389da8863)) (q (w 0x1d2c0de870c98ab 0x1f724d7cc3b135e 0x7f45734c3b8f9a 0x16bc23a83dc98af) (w 0x116c53882cf023a 0x11d608e890087bb 0x1e72538c42716d9 0x1e3c35e872f064a)))) (q (q (q (w 0x30543b646ad8d5a 0x72c38a479d9826 0x2f40c080b88397 0x31661c38c0c8303) (w 0x316e3e481cd0e65 0x2e4427b838b1839 0x3076278805d070e 0xe0c60e838b0f39)) (q (w 0x317623b85ae983b 0x10444b384ef0616 0x19ac4b0856b02d2 0x2ff422b83f7166a) (w 0xe2c1ee879d0d5a 0x307460684f10706 0x17b438e430b870e 0xc2e1c3830b1836))) (q (q (w 0x1fd21eec5f711b1 0x115c1e746ad97ee 0x22442fc88d897ef 0xf762f683dd0faa) (w 0x46402ac0551721 0x152448c7df1802 0x22445fb8c010b32 0xa842cc83dd0fbe)) (q (w 0xc2c62c83830d5a 0xe2c3c14055870e 0x1540dd85750bda 0x271c1c183870d5a) (w 0x28945c84055870e 0x316402a8493093a 0xe5a02ac30b070e 0x11144ea430b8ca2))))) (q (q (q (q (w 0x72c39a43dd89be 0x3940ee81428397 0x12742468b908ca3 0x2fd43b648918926) (w 0x28964c9819693ab 0x7740c44bf5812a 0x71c0dd874a97ef 0x6ec3bc49d593aa)) (q (w 0x6ec3374c1d8fd6 0x17b442c4c5f8f1e 0xe1c631c7dd18c3 0x7fc52e405580aa) (w 0x1cba632c2010416 0x224426f811907ee 0x12745c88475095a 0x2f4440c472f8926))) (q (q (w 0x31a61c38bfc98cf 0xfba635c4390b21 0xada021c5510086 0x84c298892118d6) (w 0x172c2e983bb041e 0x16bc2af85b508ee 0x1acc167887d0b66 0x1cbc1fb84f718ca)) (q (w 0xe0c4ca866b09be 0x31641c3805518d2 0x2a2c2f68be8859f 0x1ac4351847f0ba7) (w 0x115c5c8849d09ee 0x31641c382cf088a 0x19ae43b86ba859f 0x1cbe06e80df0b65)))) (q (q (q (w 0x53c0b78bf517fd 0x21dc59e86d290ef 0xb3c1c38b91093a 0x3164282872f18aa) (w 0x25420a4877859e 0x289620a8a251243 0x26fa59ecb91093a 0x115c27783b308e6)) (q (w 0x5a42b58579167a 0x3194034806702de 0xb3c0a784f1070e 0x15662c887700aa) (w 0x5cc0b688911449 0x53c02a80d701be 0x7343844055859e 0x71c35f4069839e))) (q (q (w 0x1ab40dd841481bf 0xe0c02a838b070e 0x1d4c0e2871480ab 0x17ec1c942cf97be) (w 0x1b1433d86dd0de2 0x47455d48778d9a 0x22462388144823b 0x236a512c5810b29)) (q (w 0x162246dc8a50542 0x2ef45c94abb8542 0x247c0118230967b 0x8e2a2852d07de) (w 0x1c222aac55512e9 0x724385491f8386 0x247c3954b93837e 0x2ef61048c56923f)))))) (q (q (q (q (q (w 0x2f7e0fd82071565 0x216a5dec2011779 0x150c5234acb9596 0x16441278a5897d3) (w 0x9825fac5950ad2 0x2cfc2a1852b0486 0x2cfe1c48b9084c3 0x5140a582f101d9)) (q (w 0x247e5c9891e97ff 0x1ec25c9c95f0f61 0x1db457787eb1696 0x6dc0d6870a98ab) (w 0x1cec5a487728e17 0x6ec3f64b49983e 0x1dee3bd8c1f9042 0x1d4c39a81a90ed9))) (q (q (w 0x31660d9872a98af 0x31ae5ae80f510dd 0x1a439d81c90e35 0x29845cf872880d3) (w 0x153c2bd8af6973f 0x1bba636c5970b2a 0x10442ab46ef8816 0x2e6437745578816)) (q (w 0x153c4e44c6f880e 0x31c621b84fc9393 0x31ce18e82210601 0x25d2183c0d9060d) (w 0x149c2d5497596ca 0x3d444a45278bbe 0x6b462c45ab836a 0x226621b889898b3)))) (q (q (q (w 0x164263ac3c71151 0x6b43b94c778816 0x27564ea87e50eae 0x123455c80d90b65) (w 0x31ee473819498f3 0x1f9263ec0951181 0x31c20e5c0690396 0x22ec4954c7183da)) (q (w 0x2a441cc4c7f85a6 0x13d42138c109903 0x6fc3a54c1189ee 0x315e62b8c590e5a) (w 0x31663b181ad0fe9 0x320e3a183170f81 0x321638f82230e21 0x2c324f6c42913d9))) (q (q (w 0x11b462e4b6b96d6 0x3f4081862698bb 0xd7412b835a990f 0x27b60dc89ec9913) (w 0x1e0a3d2c3190f49 0x323604a8c8b8712 0x323e41f82230f81 0x1b92648c47712e9)) (q (w 0x2b3c5b847ad8f5a 0x239e47389329927 0x10de21b81d909f9 0x2d9c21580870cb1) (w 0x239a64ac7ef0e2a 0x70c3864c9781ea 0x6ec3c04c998e96 0x6ec3b44827904e))))) (q (q (q (q (w 0x88c64b4c9b8f6e 0x327e2a78590993b 0x3262650c86d16b5 0x92c5784c998e16) (w 0x2fc65f88b6c9947 0x1da2543c54f150d 0x11fa59ecb47167a 0xc1445d45118a22)) (q (w 0x3296111893c9177 0x15fa653c38b0f8d 0x7643944ca98556 0x32b647484849957) (w 0xeea657c3c10909 0x88c5b04cb18dde 0x1ed45a5880e9967 0x2dbc38c4cb58ee2))) (q (q (w 0x32de042819896df 0x11ba65cc6391265 0x11be4f08bd705e6 0x1a1a65dc6e5109d) (w 0xd0265ec4a70956 0x232427d42f385e6 0x32fe10d89049193 0x2b1c660c86d032d)) (q (w 0x249427e4ac782aa 0x331604a841a9987 0x65a663c09510f5 0x9e46514cc982aa) (w 0x2e565ca81989947 0x109c4bd4ccb8106 0x6c11f4ccd9266 0x65c064804f04ee)))) (q (q (q (w 0x20c0cc80a70152 0x8dc55f401b85c2 0xa3c06480570042 0x18540cc81970522) (w 0x182a027c2e10c72 0xa3c064802100ae 0x222449981970522 0x269211fc0950c5e)) (q (w 0x287213bc9f70502 0x13c1cb49f78482 0x652027c67b0732 0x30e078812f0186) (w 0x1dfc078c3891819 0x2da55fc1bb143b 0x5840d24ccf9482 0x4cc0748cce99a3))) (q (q (w 0x334e433814c999f 0x1fc466ac3811819 0x219c05f4abf957e 0x13943b04cd7828a) (w 0x2afc41281c319b3 0x336e3928cd50fe2 0x2dfc3b081ad1439 0x1fc455f8825106e)) (q (w 0x336266dccdb19aa 0x1fc466d8745037e 0x2afe55f882519aa 0x1f0a464c4271191) (w 0x23244524cd5870e 0x241e483841a99b3 0x2d6a66dc42709f6 0x183c5aa4cdd86da))))))) (q (q (q (q (q (q (w 0xa8c4344cdf8c66 0xe5411a874c90d3 0x5545d34ce18732 0x9fc14180be99c7) (w 0xcfc19b8b3a8507 0x2e4e5488b929677 0x2e32672c1b31781 0x9540a6814b005a)) (q (w 0xacc19f803f117a 0x238a159c54f1392 0x6524e4c0f50366 0x2e360d6808902b2) (w 0x1202635c1b318d5 0x15da673c4a301ee 0xb841b4823700e6 0xe5c14880a70b16))) (q (q (w 0x187c36e8cdd114a 0x1a64383867b0c2a 0xe243b840738386 0x8de4068970814f) (w 0x10640a783f114c5 0x1ac431c8707032e 0x2540dd84f90d76 0x107c40683890ee2)) (q (w 0x1dc45b781968aef 0x2e040538b9099d3 0x2e061c08b90814f 0x2a7a053c0a70fc6) (w 0x5ac5c84ceb845e 0x204c5cd80be99db 0xdde1bc837699df 0xb12678c80d16fd)))) (q (q (q (w 0xdbc302865b0bd2 0x19c41ca82dd04e6 0x21ec093862f0182 0x3bc01381991336) (w 0x202c0a68145061a 0xd143da80a70f26 0xe043f1823302f2 0x33ce04087711722)) (q (w 0x2fc5208bcf1025 0x52c03a830d0496 0x29c4068127040e 0x3a45c883810fc6) (w 0x202401f8cf301ca 0x2ee267ac1dd19e2 0x2f625dcc0bf07de 0x18bc499819701fa))) (q (q (w 0xa844568889051e 0x2ee420f8a411026 0xcfc1258251102e 0x5c013802b0296) (w 0x1e4c67980e919ea 0x1ed4053880d0fee 0x20240ee8179068a 0xe043f1803f19e2)) (q (w 0x3f604087711722 0x22b602786bb09ed 0x29c3fb87931016 0xe043f18cf11012) (w 0x13425dcc4931722 0x9441f4814301d2 0x1fc21980be89a3 0x1764077888a8867))))) (q (q (q (q (w 0x219c2cb853109a2 0x10cc524881711ee 0x33c40ee80a7101a 0x2045c88381007e) (w 0x13463b880fd0926 0x1e4c40582a11159 0x33c440480a70fee 0x2045c883810fc6)) (q (w 0x204c3b880fd0926 0xa545dc44d189a2 0x1dc404080fd09a2 0x20240538b0681fb) (w 0x25402744d199e2 0x202c26886bb1117 0x1f8c05387f70f26 0xa543b88b910702))) (q (q (w 0x22942f288f689a3 0x14c4456c7e3014e 0xa84452858d061a 0x1aec33d87e3014e) (w 0x107c44786b5124e 0x219c5c883810fc6 0x77440684d1017a 0x1dc401f8cf11012)) (q (w 0x203443344d181fa 0x51407789328d6b 0x3a435d86390d6a 0x2f420f8a41111e) (w 0x203426888131736 0x33c440481dd014e 0xe043f1803f041e 0x134607e87711722)))) (q (q (q (w 0x7c02882dd14f5 0x19a40cc82ff0602 0x13e451986bb0c72 0x1ad61cc839504e6) (w 0x7c02880cf0c4d 0x6640ca82ff0602 0x1ad4338862f11ba 0x92c07780bd083e)) (q (w 0x202c0a68145061a 0x1ed405387f70f26 0x20240ee8179068a 0x1f8c01f823319e2) (w 0x3f43b88b910702 0xca447c4d10926 0x1fc10383bb07b6 0x92c12280b500ea))) (q (q (w 0x3a401f81dd026a 0x1fc4bf403381ca 0x24ca4bfc0b504aa 0x93c45686710c5e) (w 0x3bc093802d12fe 0x290440980330296 0xe040ee80a7101a 0x3f43b8803f1722)) (q (w 0x39407484d10926 0xbc1f74033911e 0x1fc0a582070776 0x2dc125824f00ea) (w 0x3a40728033017a 0x3f42688493111e 0x2cfc01f81dd101a 0xce1868bce805f)))))) (q (q (q (q (q (w 0x290443388130296 0x101c1dd8041016e 0x9741c0806d0fc6 0x3a407288c5024e) (w 0x29c406807d0312 0xbc1bb8b3f1012 0x7746788ced1722 0x13dc33580bc81fb)) (q (w 0x65212ec49310ce 0x224047862f0c4e 0xfbe1cc887b0ce2 0x2f440984390aed) (w 0x3bc1f782950542 0x233447b825d028a 0x29c40687f70f26 0x1dc44048179068a))) (q (q (w 0x1f8c0608413167e 0x62403a88c50702 0x33c4676863701ce 0x2e44017837703ba) (w 0x4e407143ef81fa 0xeec23b846d05f2 0x231416483ef0082 0x39c0c4841300ea)) (q (w 0xddc40680fd0c6e 0x7746768b91005e 0xe6414d86b481c7 0x3f627c86bb0cf6) (w 0x107c05e8295198d 0xc3419987e301fa 0x29c3fb87931016 0x3bc59f87710f6a)))) (q (q (q (w 0x38c01d807d0c6e 0xddc0ee8ced0312 0x33c44048b91005e 0x1f8c47b825c81fb) (w 0x233407e892b0702 0x624209807d0c6e 0xddc40480a7101a 0x33c46768b91005e)) (q (w 0x3f6071803b03ba 0x1f466788951025 0x3bc07e80e70c6e 0x1dc440480a7101a) (w 0x774678802f167e 0x204c01987e281fb 0x219c52082a90296 0x18dc03e80b7016a))) (q (q (w 0x29c40680e901ce 0x9743f142c983ba 0x1f418686370666 0xb240c48143028a) (w 0x2034071803b01fa 0xbc1bb8809014e 0x7746788ced1722 0x196c61682c481c7)) (q (w 0xc0413982350c0a 0x23dc1cc839505fe 0xe0416c88cd0fc6 0x104c03e80ab0c6e) (w 0x39430786710312 0x49c319862f0182 0x3bc013819902c6 0x1ed405387931016))))) (q (q (q (q (w 0x2cfc3b881dd068a 0x2045c8802f06ee 0x17dc1b740fd81c6 0xe542ec8273047a) (w 0x1acc33d887d0732 0x1f8c27b888d0d76 0xccc249830d102e 0x5140a182d9119a)) (q (w 0x104c03e80ab0c6e 0x29c3c9880b0312 0x20240ee8179068a 0x2e44017837719e2) (w 0x33ba055c0fd01c6 0x204a07ec41f084e 0xa5415080bf1482 0x3f427c86bb009e))) (q (q (w 0x1fdc3c9880b0076 0x58e04080a7101a 0x18e40cc8c87032d 0x1fdc3c984f90d76) (w 0x2e441a287b5014e 0x2bc0208cb084bb 0x97421380fd1026 0x1f8c0b188c50096)) (q (w 0x39c31b807d0702 0x33b405580e901ca 0x2cfc3b880e30102 0x7746788809005e) (w 0xbe5c8880d02f2 0x18bc3388ba91181 0x2c9c4ee404b8332 0xbc39c40ab8612)))) (q (q (q (w 0x38e0178754815f 0x3f610782130571 0xc5c2f284cd0e71 0xcd45f94163861a) (w 0xdc41b9863684bb 0x177c17985e48573 0xbce2f588188593 0xa844528095152d)) (q (w 0xdce15089c886e3 0x26ea1f7cb3f1375 0x54c0ac44d18712 0x1e4c3b88cb5032e) (w 0xe243da80a70fee 0xbc3aa83690c0a 0xc3c32b873911fa 0xa444828317062a))) (q (q (w 0x2e443f182a111b6 0x146c05387931016 0x2e441c087b50446 0x10ac00d415987de) (w 0xe043f188db120a 0x1e4c4058b910ee2 0x23f430e80a70fee 0x1c6415182910cae)) (q (w 0xfbc3da822302b2 0x2ba00dcb910712 0x331a057c755062e 0x29c39c8b3d062e) (w 0xa8459f87710f6a 0x277a0accb810fc6 0x86c12b898715a6 0x140c04a8291051e)))))))) (q (q (q (q (q (q (q (w 0x19c42f588891022 0x564017875519ba 0x203c40680a717a2 0xa8459f87710036) (w 0x21ea0accb810fc6 0x56440c43ef862e 0x38607082d482b3 0x1d54515836d197d)) (q (w 0x20444b884e50a06 0x202463388190bd6 0x6c407880d085a 0x2dbc02786bb0e32) (w 0x2cfc3b8880b02b2 0x1f8c15087930fee 0xa4200dcb81014e 0x132c44c41598b7a))) (q (q (w 0x10b659e88e685ab 0x1dc2265c3810fc5 0x10b63da80a7085a 0x1bc42908a690ba9) (w 0x15de33288dd113a 0x244230ec2dd0c0d 0x22044ce423d847a 0x173405387e311ee)) (q (w 0x7860f08cea8c4f 0xe5c1cc836d015d 0x165a057c7b5014e 0x219c492466b9482) (w 0x285c4e885b08d6b 0x148440882bd09fe 0x237436285eb05fa 0x203c1ca82230ce2)))) (q (q (q (w 0x153c2a3855111ee 0x319c40687b5014e 0x14c400d88131032 0x1a0432e48818fc6) (w 0x148406582c50432 0x1a0611182fd0602 0x16642f588111512 0x2742447c6c511ba)) (q (w 0x15142818999142e 0x18dc13d8aea9133 0x1a0429082d909fe 0x203444c880f0446) (w 0x1b1446e85310b32 0x267433885eb1022 0x1f8c40c8345014e 0x204213dc3770eaa))) (q (q (w 0x29242f5835316f6 0x23dc18b85e30e72 0x1f8c440827b061a 0x2064633880d0f6a) (w 0xd745c8801b1026 0x17542db868084f7 0x220643e860f12c6 0x9ee5c8838104f5)) (q (w 0xae41bb86270ea9 0x203c4878547102e 0x206400d88131722 0xae613d85b50a62) (w 0x23dc1ca88810ce9 0xd143da80a70fc6 0x2e4440c8c670b32 0x14c45c08377902e))))) (q (q (q (q (w 0x15fa15cc2b906ba 0xeec13f8929080a 0x153c2a685bf0c6e 0x204c40688110572) (w 0x9ec17b8c670036 0x223c338427b85e6 0x29c313899d0b6e 0x206463383450f6a)) (q (w 0xae63f185311722 0x19d4447887d16f1 0xbc38c89530ce2 0x1ed405382b90eaa) (w 0x2e4440c8c67068a 0x1c6215cc7e30a62 0x1d5433d802f12a6 0x29c2ea86270df6))) (q (q (w 0x1f8c29888190f6a 0x203c2818aea85ef 0x19d42f588811022 0x38c38c44058b32) (w 0x18dc2028953133a 0x16d415c83550596 0xd143da80a705ee 0x6c409881918ce)) (q (w 0x38e5c887e30a62 0xbfc02880cf02b5 0x18e433481950332 0x18942fb85d50df6) (w 0x2a6c640899d153a 0x16dc37a415b872a 0xc042ea8051003e 0x21f40ca819905fe)))) (q (q (q (w 0x19c433a862f11ba 0x1dc40718b3d02b6 0x1fdc3c9880b0712 0x16641a287b5014e) (w 0x14c45c8881918ce 0x2e0447b87e3102e 0x15dc37b868081c7 0xddc1b583670bee)) (q (w 0x1f8c47b85eb0446 0x8cc2a3880f0702 0x1e4c405881701c6 0x319c2cc83450f6a) (w 0x2e4400d88131032 0x2a741cc40e38a62 0xb14366865b0cf6 0xc0417e80cb0d02))) (q (q (w 0x13fc582415b8446 0xe5412f8aeb0ce2 0x29c16c83670c6e 0xe645f282188573) (w 0x237444e86710a42 0x202c15c815b0cca 0x88c1a280a70f26 0x1bbc524415b8ab6)) (q (w 0x6c409880d0bc6 0x56c18683170e72 0x14c4071854f121e 0x204c63385991032) (w 0xae65c887b50036 0x15ec2bf840f0511 0x16fc31b83bb04be 0x132a144c80d0b82)))))) (q (q (q (q (q (w 0x2e4463382890572 0x204c2a6854f04f6 0x2dba144c01b01c6 0x17ac40842b98712) (w 0xa2640c828905ef 0x95c2b584dd06b5 0x14843668615051a 0x2ac453284ff0a0a)) (q (w 0x185464943778596 0x56c3668315061e 0x13fc28285210ab6 0x88c1a287931016) (w 0x56c57582f682b7 0x2fe413482ab0fc6 0x243c11183770c6e 0x166440687b50a86))) (q (q (w 0x14c45c8881918ce 0x163c127829504f6 0x38c00d88130512 0x56e179881081c7) (w 0x319c4078503147d 0xa4213dc15b01c6 0x222413d822309a2 0x84c15b80af0ce2)) (q (w 0x2e4440c87b5041e 0x2be5c087e3052a 0x53c5b7861319d1 0xa26053835b0712) (w 0x1b0c36b89530a81 0x22243a689630ce2 0x228418582330ca6 0x88c144825717f2)))) (q (q (q (w 0x203405387931016 0x204c5cd8719052a 0x140c121852a8467 0x38c633880f04f6) (w 0xae4482427b82b6 0x29c5cd823306ba 0x1f8c14a88131032 0x319c2cc80af0446)) (q (w 0x56c2ad8b910036 0x2be3da827b1702 0x1794404849309ed 0xbf440b830d02c6) (w 0x195c30788c71162 0x2f1c2de82910ca6 0x88c05782bd0596 0xa545c087e304f6))) (q (q (w 0x319c40687b5014e 0x38c5c8801b1026 0x1ce418b842c815f 0x13e2017c02f0712) (w 0x29c35d8597083e 0x2bc071801b1026 0x1ed40178b9082b7 0x1c6414f8158805f)) (q (w 0x18543da8223005e 0x1c642df866a805f 0xc3447b829f0bc2 0x1d541b6899d072e) (w 0x203405387e3005e 0x6c409881918ce 0x56c33d80af01c6 0x8da017cb910702))))) (q (q (q (q (w 0xbc4048597086a 0x2bc071801b1026 0x20642bd82f6805f 0x38c00d88130b26) (w 0x140c2944159815e 0x203c2cb815915f6 0x319c07180af005e 0x26a200dc01b1026)) (q (w 0x286a017c6710de2 0x11fc1d68449141e 0x17cc38386a3019a 0x2be1e084fb0d62) (w 0x6413982e7127d 0xe64061812f0476 0x25c200cc1990262 0x313420e40c3886a))) (q (q (w 0x6600c8394819b 0x1f22071c86f0729 0x29b2098c7dd0632 0x5663e1877f157e) (w 0x16020adcc130fc9 0xa841464163850a 0x1214231844c8467 0x30243ed42378906)) (q (w 0x9ee35d86e48477 0x2512142c8cd15e1 0xe5a144c8b70696 0xd241a882b79982) (w 0xa84144c0950512 0xb9e1c0823a8573 0x2342179c3b118e9 0x13c35d42f784ae)))) (q (q (q (w 0xc2e04a82a10dca 0x22c21a4c31715d1 0x2a0a1bbc319131a 0x232a1d6c3170366) (w 0x16c1f944058852 0x2d4421183710d1e 0xc5c180423f847e 0x8fc662437181ea)) (q (w 0xa841cc86710e0e 0x41c6568a6c847f 0x10b64a384de8847 0x56a224cb671851) (w 0x1e7439d87730366 0x132e2f4882882b7 0x13463a485e90e89 0x1d6c38f836d0b91))) (q (q (w 0xe5a294c7eb108a 0x16242a0c7ef179a 0x18d431789270ce2 0x214c15087f48aef) (w 0x24cc4858b508aff 0x2ec457088228b03 0x2403b8c328b1f 0x1d8c664878280ef)) (q (w 0x17b441445938fbe 0x1f542f688448b7b 0x189650a891a8c27 0xd02313cb651711) (w 0x16fc3b38b75098e 0x131e10682131642 0x9de10a842f04ed 0x27da217c42b0835))))))) (q (q (q (q (q (q (w 0xcc445f43d787ae 0x19ae07d84828c6f 0x3740fe4681893e 0x1bde56888a48d1f) (w 0x1aec38cc49d09ed 0x1d9e07a89328eab 0x24da3c9c87d12e5 0x41c3a0801b078e)) (q (w 0x1e763df80ef01ea 0x9f23dac3810fd9 0x2574482427d8a2e 0x32e435547db8e16) (w 0xce41d047e38902 0x6ac38a42af855e 0x202664c87530eda 0x2352405c38117f9))) (q (q (w 0x1fb2369c6d30bd6 0x6ec414480d8bd6 0x204660f85eb0fea 0x2e3a0f3c1e7055d) (w 0x2c08e42af876a 0xd260d98348823b 0x1da35aca790d69 0x2d945254077841a)) (q (w 0x155e1d885569027 0x8f240bc1ad158d 0xecc021423d8a1a 0xace0ee82b28087) (w 0x33822aacb650aa9 0x20c43ce486f83e6 0xc2e0dd830a8f3b 0x1521c8c3910b75)))) (q (q (q (w 0xed417940558b9a 0xee61dc855685e7 0x1e72021c4390085 0x71420245578762) (w 0x101640687f4838b 0x25c462b82d50e16 0x2044424864509ca 0x202c5fe8389180a)) (q (w 0xb542e487208b77 0x20c426c89710aae 0x53c3df8c6b0e82 0x155e25d8b2489b3) (w 0xade041829f056d 0x18bc59289cf0035 0xe5c46c86710926 0x2040378ba28f3b))) (q (q (w 0x231c0cb817d09f2 0x19cc33c862f0c56 0x2e340cb406f8ce2 0xf542018684901b) (w 0x5f427b84f908d2 0x18bc31586b102f6 0x81454e880d0c62 0xa6c0378395061e)) (q (w 0xec3ce8295052e 0x136441082b70e42 0x1d043ff882f0f3e 0x5ac3ae836d18d6) (w 0x1412037c14f0f7e 0x115c55e84910796 0x273c0ca801b01de 0x5f62dd8c691092))))) (q (q (q (q (w 0x2132102c4c11649 0x31a442487ed00de 0x5d40b986d30b76 0x2a2c242406f97fa) (w 0x212428285b3088a 0x1b4c0be86330d4a 0x53c5fe817502e6 0x17ac201c7c7020e)) (q (w 0x2bea234cc6900de 0x15fc4848729098e 0x11a428d82a1053e 0x17ac3fa8c69052a) (w 0x22da234c84900de 0x13662bb855d012a 0xeac1e983d91421 0x146c5eb84d90a7e))) (q (q (w 0x1a940a788490b32 0x1a7418685cd0c66 0xd9431d86d10c7e 0x5ac3b1839706d2) (w 0xc543d5883917fa 0x1fd431786710732 0x31a420143698bd6 0x133427b88288757)) (q (w 0x11a41d583690926 0x1ac42dd82050036 0x17ac3e3817d0c5e 0x5cc3698c6900de) (w 0x21240a78bfd02ea 0x124c062812e86d3 0x6c32e8b25058a 0xd9411a84690c7e)))) (q (q (q (w 0x3d417f839904e6 0x1d2418b8b5d06e2 0x16ec424859906d2 0x5ac3b187f5068a) (w 0x183c31088390f56 0x5f431786710c66 0x31a403785eb0f8e 0x2ff40ba81730da6)) (q (w 0x124c4ad40c5829e 0x4be22b8b250b5e 0x128428e82a10479 0x119c0698ae3090a) (w 0x18fc32e86eb058a 0x41c5aa8ba7046a 0x9cc1b2812f0036 0x216418c8399072a))) (q (q (w 0x183c3528671018a 0x5f4319862f10fa 0x1d8c3e387ab1072 0x31a403785eb0fea) (w 0xd142dd88490b32 0x5cc369816b029e 0x175a037cbfd02ea 0x1ba062c48117aa)) (q (w 0x1efa097cbfd0702 0x84c133417d976a 0x137c23b806b0b96 0x21242d782c306b6) (w 0x2e0c394423597fa 0x1fd418c883b16c6 0x9ce1c0810704cf 0x2c541398ce70e91)))))) (q (q (q (q (q (w 0x9ce23d8ae30926 0x128c3a4838104cd 0x41c23d8493162a 0x175c00f82de84cf) (w 0xb0e0288b5513ea 0xc6416fc3810fe9 0x273c53682670586 0x1a8c31c86690de2)) (q (w 0x111422982730d56 0x21242cc8859046a 0x4bc5fe83450b76 0x8d64038c6902fa) (w 0x229a133c0951729 0x1ac1fc4273812a 0x31f2035c12f09be 0x1724394894f0afe))) (q (q (w 0x1ac1ad835d02c6 0x265428285bf0776 0x4bc2dd85b30b5e 0x20ec634817d020e) (w 0xe043fa8849046a 0x29044d2406b97fa 0x230454582950afe 0x20ec08380950846)) (q (w 0x41c2e487290fea 0x58e5fe83810fea 0x2892161c29f1995 0xa542bf8b211482) (w 0xb0c39482671076 0x58c1ae835b04ae 0x1fd4035844508a6 0x16ec42482350702)))) (q (q (q (w 0x5f4083812f17fa 0x32245ca406b98d2 0x2ff42dd80951182 0x31a40be8107025e) (w 0x2694263893a82c7 0x128429e4235963e 0x17dc06286d70baa 0xe545aa89f510de)) (q (w 0x146c11a884b0632 0x41c5fe83451092 0x17ac3f6882f02fa 0x1a94307887d108e) (w 0x8d631786710c66 0x16cc22283c10845 0x66411a8505107a 0x5f408385bb1092))) (q (q (w 0xa5c14d829518d2 0x17ac3f681630542 0x2ff41c0809500d6 0x2ff416187b482c7) (w 0x1ac2f581630e42 0x16ec634817d020e 0xe042e487ec846b 0x8d412b835b06ba)) (q (w 0x4bc5fe81630e42 0x17ac634817d020e 0x2234410406b80d6 0x290c258884b12be) (w 0x11dc5658493110e 0x16ec405806f132a 0x2af4282864502fa 0x6c22b85af0b6a))))) (q (q (q (q (w 0x4be4248c6900d6 0x21644af888d1051 0x124c4438a430962 0x1bc4ca84771596) (w 0x1414322817d0b76 0x115c2d785b5157a 0x2124634806b0036 0x2ff41c0812f0bd6)) (q (w 0x1be5d9882880d7 0x4be42585eb10b1 0x2ff403583891809 0x58e24e8a1e80d7) (w 0x1da211ac49d1119 0xa5c11e42678dc2 0x1dcc0b183948587 0x41c65743698eda))) (q (q (w 0x14400f86f48757 0x273c5aa89f506ca 0x18e4334839514da 0xc7c446401f8cf6) (w 0x1de457a891886cb 0xf4e3b887810efa 0x100e41485ed0f9d 0x147a233c3c10b01)) (q (w 0x1f3a234c6c50ba6 0x16fc29344c798b6 0x305c625873a89b3 0x1ccc19287dc8a3b) (w 0x116c16885b28a4f 0x157616d86f488b7 0x2ae22bbc8270fe5 0x99c3c045bb8182)))) (q (q (q (w 0x4c609887ae84cf 0x1f043f7831910a1 0x18fe08686508c77 0x1f7a328c0950ef9) (w 0xd861b0875106da 0x197622e82d10b5d 0x15ba22fc45f09bd 0x246213ec56704fa)) (q (w 0x121234ec41b0d8e 0x1de2368c30311ca 0x23ea36bc7bd020e 0x1a545a846e181f6) (w 0x1c862bd8a4e8dd7 0xabc2f28ad90496 0xed41d8896d0186 0x13e2157cbfd0a9a))) (q (q (w 0x2a543e3475d9362 0x1a4c4b18bab0ee3 0x1d74327838b082e 0xf8c5c885d30806) (w 0x16441f88613083e 0xa045cc890309fe 0x293c5fc82ad15d6 0x15341da8c0d0496)) (q (w 0x2b6c263475d97fa 0x284c309406980d2 0x1c1c0438b6d0836 0x298420dc4f90d62) (w 0x1e763948bfd181a 0xb1c244875d1239 0x115c52189c313fe 0x15341da83b1181a)))))))))) (q (q (q (w 0x2edc527479f97fa 0x15341d98b210872 0x1c4c214841a8f6b 0x2ff4606879d0bda) (w 0xcfc3908a048837 0x1a452485e50eba 0xec43cf8b910836 0x100c5fe854d076a)) (q (w 0x292452840698f6a 0x2a1c6548afc8e43 0x115c52183e318f2 0x1c845a4841b0036) (w 0x1ed40348383070a 0xecc1d882af0806 0x1a6606854d076a 0x131c2f68bab0f8d))) (q (w 0x1a8c44e86b109ee 0x174c222847f0d4e 0x100c5c885af09fe 0xcac1758b130c26) (w 0x124c26784c9097a 0x9742ef85e113b2 0x15345fe80690b82 0x69981a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,810742502202146832),(10,55617266144289887205113992),(12,239478555724302879372056982676053456799775627191435274),(13,14362787926),(15,589388002770738417019819339684221330645021),(17,72846304000435343800713398),(20,127004197232670),(23,1020135437826175646525613670425),(24,9150422813659485626426),(25,833228059980603424),(33,72845750544066088493457553),(37,67128042189048957772373294533440618510),(38,85835946946058649289744395),(39,8782530966338704686186579215245326),(42,1035928528602734689),(46,1117015867252736089),(52,136905372541114),(53,1917106),(55,15705309280),(56,85836500474483299611451403),(57,455997149169681033153475566440325817966606),(59,53199119357152700186869899),(69,163425615864572832405390508047),(77,10604380303),(78,544988885588344857),(83,14362001441),(85,9187573052624995147990),(87,155185875094005305429377068496044394020887),(97,132506453811409),(98,511841506800300719987525046715560516452374),(102,12323397936959958736910),(109,116009685147786),(111,47153494035810483368894497),(112,1089987120515678387),(113,19647258430245742634549270),(117,465519862336850895076083253388),(120,1982623),(126,131954281717937),(136,716156463526002742),(142,126458267099283),(146,963870386017198219),(151,16644915320),(152,9150449853955188408377),(163,65288783476248604570755222),(171,117570471193471488694116358),(172,86447125146319662665621518),(173,1008911880251703329),(177,1445722007349682208),(178,86322065752122),(179,11806997156850951454752),(187,837756402579759239),(190,15704965174),(192,62871116281940435107168392),(201,299598114081900267279946555406),(208,65288672696703320975310984),(226,176478126055441),(229,1008911879848984609),(240,1085492869622636697),(241,7121285486749087408273),(243,869298093518168209),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,1121529912307687559),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,194621209395299),(276,10847144912192706764806),(277,133606300901530),(278,1612345848116207671),(279,1085491218744606873),(280,100066833784966),(281,1360149214235279398),(282,4464634536726639345696),(283,103375628089502813068115986),(285,16241868914),(286,277330306866150144393750085666),(287,2292174749659604364762822614450207),(292,1058472916629209118),(301,10994736881380184383498),(304,9187564044875917443254),(306,102266125508746),(307,9150449851754554531870),(313,189172077218226198),(314,25942769221037435847080815516898551768567796441114),(315,9187573055923462873261),(317,237502095695904),(318,1058470170803470504),(321,7674696810111240904840),(322,41377130217061116285878842228112162930),(323,10551785325185745502233),(324,292766414593589279),(345,616566985314505793359047762065),(347,2398346963154150572049),(348,508942495980453919),(351,2028404386284037923462673126735878),(353,277330306866150151540777033762),(354,11289920815357093109778),(355,1121514518809747640),(356,75264192533143952200892568),(358,37783101304552712789426190),(359,864776900026572833),(361,837769598330101906),(362,123708548259985),(363,1089973376620322962),(367,12550373440),(369,6715331001493094449206),(370,931043344219167655751412547668),(371,16241926258),(374,133605831139509),(377,118210990121095),(378,12684796050),(379,770159521711915022),(387,102266997989527),(388,9187573052624995147992),(389,34155844189813468196782111),(403,2434136757675242939008448914014232),(406,869296444452053046),(407,1121521114201645228),(420,2398324453952106733582),(431,3579028674007930372125),(432,102265050898493),(433,7084252354570109820987),(434,36574286124865179208646681),(436,4543735167950094139679592352579614),(439,2515266397298923014271456770277404),(440,11437274089914821238809),(441,4169256924873257902105),(443,36572404367797585294180384),(456,4237311745521332736409722774967755296869851170),(462,1121523865061171361),(463,1085495067505336481),(469,12618036865013211652127),(470,2398324455051618361358),(471,14499591248083033849922),(476,136355616964813),(479,436896997509955606),(481,12027736550504451858438),(486,235851754438736),(487,1035946125889290374),(489,886440030384621484789832400926),(491,297137347494756763937762803746),(494,61056435924611024069853206),(495,133606300901577),(497,133605092892873),(503,160948829608150700196339302414),(505,1486246156249423882),(508,128656954572938),(511,1616854395612930118),(513,15033909344),(514,15705047104),(516,15906463915),(522,12483543070),(529,26297162157928485549760526),(534,1008918480274292890),(535,1504264402646474766),(536,8412728725739240865937),(537,72845344589573134576918664),(539,1013428676904345745),(544,131956429430928),(545,123708481191966),(548,11142914389994858741802),(550,1522279351851835410),(557,1094498968694907027),(559,1089988771125084306),(563,3800421133035826831382),(564,124830077215211080890728535),(567,9187568552323835429075),(570,118761685704851),(596,1585333595798052896),(600,1026944424662982860),(609,226506979418144),(610,1026944424662892697),(611,8265006138415116664865),(613,15033327712),(616,16241590296),(617,9150598488137598763160),(618,1080950778497736734),(620,75264598429080764441837767),(627,15302459549),(640,1053967120931905690),(642,15705358563),(643,16242229475),(644,4316799350066922192914),(648,31435871780660690543067206),(654,8264852999535111446559),(659,9150422813657874776121),(660,69520318880206195565781014),(667,2454431560583041301546289728946210),(669,1657391190910009385),(670,13282160193960348811304),(671,13282196222757367775272),(672,96722920871102612439957536),(682,9187568551774012506312),(683,1094498418938814599),(684,1117024664621220008),(686,282270278373169389826809610246),(689,1080969470195408960),(698,12281397278),(699,9150593972440189042721),(702,1058458625931436205),(703,131954281250865),(704,333304857480126486),(705,131957301805228),(707,9187577560622870315189),(711,131956428898385),(713,86445059002895917297958926),(723,9187573052623585460403),(725,508960087898054681),(733,8966135548799832473619),(734,15033172027),(739,136355885498580),(740,292766963208470545),(741,136355885252788),(745,126456320155719),(755,9187577559522083152025),(762,37783396483986388673036368),(765,7627097172625338603273428251639856),(767,14351864145614343323654),(768,1008893738108371040),(769,14499438098204019736582),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(776,34156139261156903793066016),(777,15436562534),(778,3547439),(780,3318025),(781,3481873),(782,2312442301262406305528384630046738),(783,3547409),(784,3449113),(785,3547417),(786,47757882753264755734208534),(787,9187491977384999256209),(788,34457485285851971472023562),(789,3416349),(790,3547421),(791,3383583),(795,1121523865665069209),(796,3547423),(797,9150666030035837517881),(798,14647165183078376472610),(799,64986551913254707258335368),(800,3187043),(801,3186983),(802,16309330098),(803,3186987),(804,3252585),(807,1008911880251637793),(808,131951999451151),(810,3481903),(812,4169432579003291844622),(813,3186995),(814,134156727574675),(816,1589801458478759958),(817,36572404367797584891527182),(820,3547447),(821,12617969311017995788313),(822,931005871798895159290219675704),(823,711649014735487006),(829,3547457),(830,1080963972637270070),(831,14315123807345938333762),(832,12618009843414642122777),(833,3318099),(834,14942313105852063088706),(835,15052993570294320398402),(837,3187019),(839,806238351946498182),(840,3023183),(842,3481935),(843,3514703),(845,3187027),(846,36574175471417937675730958),(847,3318105),(849,3383639),(850,3449175),(852,3514711),(854,12886425664),(855,1089951383434608754),(858,16175014064),(859,508963939007463456),(860,1292595222442418224),(862,1080944184179867760),(863,702641815480746012),(866,3383655),(867,2941263),(868,3837386676579871416342),(872,26297162157928486757777430),(873,128652659474566),(874,2434166482744992868098160277864488),(875,8486322015906839584791),(877,1026919683100868776),(880,3579060207452397428761),(881,11806208973589243494429),(882,193521630584864),(885,233651187531807),(886,157782737469454),(887,16174915760),(889,1896081971361808440),(890,282270278373146871828672757766),(891,34154552733074675485425696),(894,133605831123122),(895,2951812335760220307470),(897,3416445),(898,2730433392477196206094),(899,3383631),(901,702640711069343775),(903,1085496168627699916),(908,1585333595798167584),(910,1116976278793887833),(919,133605830647955),(934,123617277192009961460531234),(938,1945621565987807264),(947,1288059732145463321),(952,12483739702),(957,8634085138376321482785),(963,819735405792378934),(965,837749804301860922),(967,864771402066083904),(969,15532703509395867631641),(970,98967590600828),(972,1008886590141939808),(976,4169297444625050714129),(978,1042418959786412277015595376678),(980,131957167767754),(982,166583595704352),(998,8265105217604838694970),(1003,15704998013),(1005,594258372276902562681422340110),(1009,3247018815222586794006),(1028,864778000343892001),(1029,1917121),(1032,1053965470992179231),(1033,136905439903960),(1035,19647221500728248306376718),(1038,1008905284121591904),(1059,16108044400),(1060,1982698),(1069,133605160050886),(1070,13429788191944845393964),(1071,105562780868657),(1072,1504264404458881094),(1073,196819561537603),(1074,196819561537571),(1075,15302598865),(1076,1360149212691685393),(1077,2941249),(1078,2629919),(1080,26599578080260235488075790),(1081,3837386676579334406158),(1082,4464580488031405129753),(1083,888878731603387024313852297264),(1084,2941215),(1085,19647110820264355939139598),(1086,3449209),(1087,8966198612941531087050),(1089,3088753),(1090,1094503917638443206),(1091,1026940026482163865),(1092,3383599),(1093,1072086299601892661888010158111),(1094,4464634536726706454560),(1096,65289853522512868277403784),(1097,2892063),(1098,508960086354550806),(1099,9187577560622870315190),(1101,36573843430029008950460454),(1102,3481959),(1103,118211057508499),(1104,1360143716006101034),(1105,8744526868602383892494),(1106,1441214007528063008),(1107,1549697656571709014030),(1108,8412683683694915035271),(1109,157232243359766),(1111,1094477525801844870),(1112,11437526296992653131814),(1113,118211527385238),(1114,126457864577158),(1116,10551974489564368805902),(1117,102266997989522),(1118,1121523864993988761),(1120,19647258394216945615552526),(1121,1013424278857834649),(1123,3514721),(1124,1445717609303179296),(1125,176478126473248),(1127,1085491219751575712),(1129,157786428801056),(1130,80273610948732),(1131,118761685827607),(1132,3579064702805016444960),(1133,4169256925423013724174),(1134,3383607),(1135,36574286084320138514333728),(1136,2629943),(1137,19647073926779507122053142),(1138,2810167),(1139,2066283055127843823638),(1140,2810143),(1141,26599578080260235488083990),(1142,3088727),(1143,2547999),(1144,151046518514938761147261861910),(1145,1292563332980850710),(1146,2810191),(1148,9150593984536427307062),(1150,3514655),(1151,9150593972441799458873),(1152,118761685434515),(1153,1094504467595583658),(1154,2398346971950713405454),(1155,194069171585038),(1156,1121524408642306150),(1158,4169279430226541232145),(1161,7121262966551994310710),(1162,8412728725739174199456),(1163,1053928081825734717),(1165,1771058585456223633422),(1167,702645114417717281),(1168,12483543055),(1169,8486340030308973068315),(1171,3481969),(1172,129206173802669),(1173,65288783476248604570755208),(1174,1441187618644819985),(1175,13557252179),(1176,10335445067),(1177,157232310509590),(1178,1116998273120780461),(1179,68916704763853643288092822),(1180,1026938926702100680),(1182,2029367051181713702926),(1184,1693488165703065656),(1185,9150639008432972570679),(1186,2398346971950981840910),(1188,1116976274834137143),(1189,13872496542762075086873),(1190,1612345298024710199),(1192,4169401058205691543583),(1194,1445686270402904086),(1195,19647258430258388293386262),(1196,132506722107441),(1198,131951059542065),(1200,133605092835482),(1201,3449191),(1202,125359426838743),(1203,1026938926634991766),(1204,118211594494102),(1205,972895730636382358),(1206,1121521666642092236),(1207,972895730300936330),(1208,15302664392),(1210,9187577558973267247304),(1211,58337054090517623562469515),(1212,118761685950614),(1213,1292586425275514912),(1214,1121529363693240532),(1216,710650428004830577800832614425),(1217,123709555318944),(1218,133605160050838),(1219,16309305557),(1220,1585320400987095065),(1221,1504264404458881038),(1223,819734300642762767),(1224,972895731106177177),(1225,157786428866592),(1226,14094540954),(1227,127007620407462),(1228,1099011915513651410),(1229,16926990841650492131688462),(1230,11806479192865420607517),(1231,1085497268139204777),(1232,1121529364297220297),(1233,62871485144761566481203340),(1235,29319698144468883111936022),(1237,29319698112917294823981070),(1238,10551803340134145040406),(1239,711654513233231905),(1241,1292563883072307222),(1242,16926990841650492131721238),(1243,26599578134303431016497166),(1244,129206173646947),(1246,55616491349509745386070151),(1247,1035946675981140168),(1248,4612122915974116999197),(1249,118761685926023),(1250,67707852753721205614714937),(1251,16107651184),(1253,9187505493131415617696),(1254,1540287703315832914),(1255,10551929453568162258970),(1257,13208413754460270772294),(1258,1008911880251736097),(1259,1121523315976634537),(1261,1117026313418997970),(1262,8966176093294126874824),(1264,1121530463808970968),(1265,129758143275051),(1266,9187514500331140169928),(1267,1612413468148555846),(1268,4612122915974116933661),(1269,436893149286367246),(1270,53331280257041),(1271,1121530461929537689),(1272,115462278439051),(1273,108208048433055081740124230),(1274,11437373169657520209951),(1275,297137347494716231541116469282),(1276,1288047087694594065),(1277,11806425149669825052697),(1278,8966203116541158547657),(1280,1040450275608436886),(1281,132506990485703),(1283,2908499),(1284,1085495067505336465),(1285,74962366992199753001500882),(1286,1094504467595583690),(1290,10604380175),(1291,132506923581645),(1292,8412584596254762442891),(1294,16241279006),(1296,1008892086759727135),(1297,1094492920508293259),(1299,183632065593358),(1300,11806479221453327106080),(1301,127008761258150),(1302,118211594469399),(1303,118211593429015),(1304,1040450275608019079),(1305,3579028655864109285398),(1306,11437508310082001494038),(1307,63475173277808086433841299),(1308,8855495625551522644155),(1309,1040450275608092807),(1310,6774587281134231325916529580097602),(1311,1044962122311057576),(1312,1085492868750647441),(1313,1121521666105204940),(1314,1040450275608289415),(1315,1044962122311344342),(1316,1121521666105114777),(1318,9187568552323835527384),(1319,102266662387880),(1320,1121523865061171353),(1321,53199119357155448965939336),(1322,136904500322521),(1323,75263602025646816876478609),(1324,864788446711185552),(1325,132506721067057),(1326,1117026313418735794),(1327,133605830877331),(1329,1026935627563204762),(1331,136904768684089),(1333,1058470170803519626),(1334,10551929453568162258958),(1335,125358889853128),(1336,12322934004627232448526),(1337,1121529913046376658),(1338,133604220297363),(1339,9187573055923731357912),(1342,1085495067505270953),(1343,1117015867454570701),(1344,1121523315305160857),(1346,132506722107597),(1349,126452159406151),(1350,2150183023526277184971203076702218),(1351,7084252339176946802713),(1352,1116992773347090489),(1353,1094503917571096746),(1356,123615100291544634567647238),(1357,11806479223652350337056),(1358,14315123796898967068706),(1359,125359426699421),(1360,14905419607257672720418),(1361,819754099772031030),(1362,1117026313419038930),(1363,1094503917571219669),(1364,4169401058205691543566),(1365,7121294492848293650486),(1366,73450914551760238665187532),(1367,73450582312183234219262006),(1369,9150666051479267508390),(1370,1117019159747502185),(1371,98416425255046),(1372,8966135548799832473746),(1373,1657386792527921217),(1374,133605831139506),(1375,16241279009),(1376,8966135551548611543186),(1377,1026940026146586778),(1378,1040455772025569414),(1380,1026938926634582166),(1381,73450766964290252902662348),(1382,1080966174814453809),(1383,11031603344631304355874),(1385,129207784546474),(1386,8523422700980447428758),(1387,1035951071812124711),(1388,1121528814205796553),(1389,12885426235),(1390,9664159760),(1391,1657386792259026961),(1393,12617969311018801094687),(1394,3800425643782279782425),(1395,1080993118353195178),(1398,26296202859679909463449614),(1399,105563719991311),(1400,1089970077414260850),(1401,1040455773099180166),(1402,1035914781552861214),(1403,810742502202261534),(1404,864790096045736000),(1406,124806650757288),(1407,1094503917571063974),(1408,1035945574924869696),(1409,1094503917638443174),(1411,1585329197751664672),(1412,8892375604000980631728),(1413,8966153565944704819334),(1414,65289927304997658451706002),(1415,1026944424327389329),(1416,1026919682631073959),(1418,1008923972597653593),(1419,13577348635934797389889),(1420,1085494518957547689),(1421,8892141388778314014750),(1422,65289410719586457463455889),(1424,1121528812594897041),(1425,134156727894231),(1426,133605160050823),(1427,1094503917571219657),(1428,123615100178952994481725446),(1429,235852828254240),(1430,129206710657163),(1431,136903225057464),(1432,3800421136335905357838),(1433,13208413754460270772262),(1434,133605092581515),(1435,2398346976349431054350),(1436,810742502202212376),(1437,9187505471138766872729),(1438,963870386419859479),(1440,963853886832238615),(1441,1035926881885814886),(1442,7896044219949998620695),(1443,963870386016215063),(1444,1008893188151312417),(1445,31131869213115185679745038),(1446,1117019163639873575),(1447,1094500068206264470),(1448,183623408467999),(1449,1504258906229653535),(1450,11437373169657520111647),(1451,411077715929231053555777610326019267510278),(1452,123155906297871),(1453,1441214007528095776),(1454,11806208974138932191257),(1455,968367938397724810),(1456,216193674982449174),(1457,292764764185214993),(1458,16711983320),(1459,131954281414705),(1460,1080969476101775532),(1461,65289927304997659861041304),(1462,1504258906229702670),(1464,91284894117785883143143462),(1465,1504313883556061254),(1467,1121530462734917785),(1469,132506923409578),(1470,1026944424125636753),(1471,1026944420635943057),(1474,1657386792259166225),(1475,157787502682144),(1477,9187505493131415257245),(1480,14362820694),(1481,1116998272919207993),(1482,1771076599854733115406),(1483,8966176092743229816966),(1484,129206173704365),(1486,1121530463271854264),(1487,1504281448701239370),(1488,1085494517279621265),(1490,188030850195478),(1491,26296202859679909463449626),(1493,1612345298024849463),(1494,1121515067961442473),(1495,1049431081818857606),(1501,100066161770511),(1502,1080993112984207494),(1503,1085496717980688557),(1504,1288077324331507737),(1505,1121530462130839705),(1506,8855256872091256086551),(1507,8892357563211104788625),(1508,133050571571215),(1509,292766963946749969),(1511,508960088569348128),(1513,10588994084000590200861),(1515,1121528813870317752),(1517,62870046285209169762017416),(1518,8892389092256384262289),(1519,74962256293718157952106630),(1520,1121529912375025817),(1521,113643491624268673533354039),(1522,13097638688034136662050),(1523,65289853400915678606860424),(1524,9187564043226314383574),(1525,9187311809207024689182),(1526,1085496168627544240),(1527,65288783422209257534333078),(1528,31133049948863735617806350),(1530,72846488553454369890631824),(1531,56825306493165181198278796),(1532,1026919682966642856),(1533,6862891410292029530143),(1534,1917114),(1535,534854175943384603354314457224),(1536,1523819),(1537,1008893188419584033),(1538,15704768542),(1539,102265185058831),(1541,1982523),(1542,1982650),(1543,1090003616747274445),(1544,12987588797365410865240),(1546,711652310518341665),(1547,711654513232846881),(1548,1080990361923018823),(1549,9150422813660022513722),(1550,8486367051903113371681),(1552,869295894763380881),(1553,1089950282312065105),(1554,1058470170803527819),(1555,564558995374124356240726499467),(1557,98967590600819),(1558,14362239062),(1559,7896044216647773003834),(1560,1094492917622554763),(1561,435805674616520401644369838214),(1562,8560262142083443261511),(1563,1914086472320417806),(1564,9150548933144977547322),(1565,9150593984536695742522),(1566,711654511353274393),(1567,8855148809893817745441),(1568,10551803339584254976022),(1569,8412728721890614706329),(1570,1504317181419773966),(1571,16107069552),(1572,16643981427),(1575,86871083286543),(1576,1094498418939207840),(1577,8966153573096564121800),(1578,569510453225942875412977942550),(1579,864778000343957537),(1580,864776898683871263),(1582,16309199026),(1583,58034269170230913495998497),(1584,16643981371),(1585,16644522104),(1586,1117026308049682566),(1589,2398346975798534291481),(1590,616566986015657720641381187614),(1591,132506923409581),(1592,1013428676904624273),(1593,11437526317883373985814),(1595,132506990739661),(1597,16926990787607296603275286),(1599,4381461043096104420541146531512456),(1601,8855256894083166642233),(1602,1035927979517337616),(1605,12550373406),(1606,12550373391),(1607,1080990366620844071),(1608,9187559539076260077768),(1610,8855301925680856956966),(1611,2066283055127843823641),(1613,8264961087019841667105),(1614,3800281511002017882137),(1615,1121528814205796521),(1616,1292595219824869408),(1617,8929057396574412693618),(1618,3800277004654282457102),(1619,10671325238),(1621,1013398437515722768),(1625,3800277003554099814422),(1627,1288047087694561297),(1629,12987597830950394535968),(1630,123314123386405014953541657),(1633,1085491219214500000),(1634,183623811121183),(1635,2398328957551801262102),(1637,1771076599854733115409),(1638,4169401058202872963094),(1640,720663362091008142),(1641,68916483285806976186089608),(1642,133053457252406),(1643,4624825192889087474409777593942152),(1644,4169401058205087760416),(1645,4169401058205423108110),(1646,11806479219254303653917),(1647,10588822942266880737311),(1649,215419400557778545337688121373),(1650,1288077326546100249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569788,get4 s2569788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c2398a8509dd 0x177c12ec97109ce 0x2e62157c2170b82 0x92c527821514de) (w 0x2ff415785e10d6a 0x146412e42af981a 0x104463b42af855e 0x25c427385bf09de)) (q (w 0x30341578b650bbe 0xeec6378a4e855f 0x2ff460685bf0b82 0xcae157854f0a2a) (w 0x1ac41cc89890e69 0x69423481a70ce2 0x49403380631722 0x99459d838d166a))) (q (q (w 0xa541cd84ff065e 0x1bbc6378a1716f6 0x100c2a186130a62 0x2ff4157851512e2) (w 0x18e1868069181a 0x69c3e4892d0e25 0x11c5cf81450bda 0xc341cd8bc70682)) (q (w 0x2c18282eb060e 0x105c20f85951176 0x147c33886cb0d2e 0x10b42e9846907e2) (w 0x123406e857b0036 0xbac18288bb0db6 0x29cc2d784ff060e 0x18c1dd845308f2)))) (q (q (q (w 0x139c2a785310bc6 0x25c420185430c26 0x2ff419582af0a2a 0x1442031c069181a) (w 0x11145c886130ba6 0x99459a8067132a 0x2e6450b8b7b09fe 0x11cc35a8a6f0776)) (q (w 0x14542a180630926 0x30345fe82af0a62 0x115c4b3406380d2 0x1f940e1871a80cf) (w 0x30ba034c2cf0eae 0x163c0ee87490bda 0x69c27c898909ee 0x17b439941259722))) (q (q (w 0x308460842658e92 0x127c27884f50b1e 0xfc443087c0855f 0x10540b084df0716) (w 0x120c23f80f7088a 0x1ac438386a30d02 0x13c424f84ef055e 0x174c1d983b100c6)) (q (w 0x293c2a483df1722 0x154c6068b9d0b82 0x11142dd42af84ca 0x30342cc8485046e) (w 0xb3c1ff89e6859f 0x1052167c6830d0a 0x8dc21b80d1139e 0x19fc215869b0e26))))) (q (q (q (q (w 0xffc31c8697147a 0x86428f86cd0d96 0x1f443ec82cf0d82 0xf446008c0d0b32) (w 0x1052175c4850ee2 0x28f4620842b1956 0x1b2c1ff86390d2e 0x1b0410c851f0d9a)) (q (w 0x20e44298763059e 0x120c24c82eb0bda 0x30046068599174a 0x1dc407d81a707a2) (w 0x135c2d942cf9722 0xc4417f87a9057a 0x86411086c30c1a 0x147c29184ff0a16))) (q (q (w 0x1a9c334889d10ca 0x1dc407d82cf0d56 0x2ff40318c0d0b32 0xb3e2728b911802) (w 0x24cc175c38b0829 0xcae35583058c72 0xc84170817b0ea5 0xdc3158621025a)) (q (w 0x24cc05086310c66 0x31c1c5841503de 0x1864341823701a2 0x89436086c30c1a) (w 0x148c2858219043e 0x30342cc88650a3e 0x69c13283d11802 0x1b3201bc4850706)))) (q (q (q (w 0x14c41958037060a 0xf7c5c885d30c26 0x170452782690a92 0xfa427e81a70aa6) (w 0xbaa01bcc0d07ca 0xb3c01b80c781ee 0xabc20184e509fa 0x184c1f4853104ca)) (q (w 0xf7c5c883e50ba6 0x170452782690a92 0xde2a98c0d173a 0x65c21783510e25) (w 0x18e434b85410892 0x1b34365867b0c2a 0x3de50a841516ce 0x120c096c463095d))) (q (q (w 0x524077832b090a 0x297c36080ed0d3e 0x3dc28f84ff0432 0x13f416a81d7034e) (w 0x16642e684f109ca 0xf441d98c0100c6 0x184c1f683e90a62 0xf7c5c883e50ba6)) (q (w 0xdc09485c10a92 0x3b66068b9d0706 0x187c02780a90e29 0x193c5b384f90d76) (w 0xfdc2b640f78b1e 0x4541408bf90412 0x77403e814b017e 0x1b0430c803901ee)))))) (q (q (q (q (q (w 0x86410f822514be 0x147c29184ff0a16 0xed42cc886310ca 0x3de1c1812907a2) (w 0x66424184f316d9 0x231c092814b01de 0x1b2c31c86970d52 0x105449080f70d9a)) (q (w 0x293c5c88c0117fa 0x3b4277838b0806 0x14c41d983b100c6 0x184c2a983ed07d2) (w 0xf7c5c883e50ba6 0x2e7460685c10a92 0x24bc24240ed806e 0x82435483f701ef))) (q (q (w 0x354077810f0d96 0x88c0a6814b0a46 0x230c27781d102c2 0x181a06ac3b30762) (w 0xd4406882db0fa2 0x66c181848503ea 0x18e433486a90526 0x1b3436582390c2a)) (q (w 0x2484364852310e6 0x34620a81070446 0x49641c85ed0fa1 0x3b43b880d501a1) (w 0x17045278269006e 0x184c5c885d3173a 0xf941f6855307be 0x166429883e90a92)))) (q (q (q (w 0x2b6a01bcbfd181a 0x34613284c7039a 0x174c5c884bd10b5 0x2ff460683bd110a) (w 0x3b61fb8a2281ab 0x271a0a4c0370bc9 0x100c5c886e1084e 0x133c26484bd04ca)) (q (w 0xdc06a80630292 0x1a8c06384828293 0x30441328b910d62 0xe0c24984cf097a) (w 0x35403184030bca 0x31e0a48771006e 0x31c0a4c96d0bc9 0xde1d883b5006e))) (q (q (w 0xd7a063c4731921 0x164a0bdc7f50afe 0xe144908c03170e 0x100c4e3842702f6) (w 0x20ec27385ed0ec6 0x5ee03180370bda 0x74629a829d0d6d 0x1f7c66e83850f91)) (q (w 0x1b9435d867b0ea2 0x2d3c5c84225938e 0x65c53680ef029e 0xe0c3b88c07112a) (w 0x1aec31c87d3181a 0xa0620a84030dca 0x494140830b0f91 0x105420187cb0f12))))) (q (q (q (q (w 0x100c4e382250503 0xa761c28414844b 0x8940e381af0f92 0x5ec3e984e70ea2) (w 0x5ee01b80630806 0x11cc23b899912e9 0x2ff460684ef08a6 0x20ec4b884e700c6)) (q (w 0xafc0268292844b 0x3e41a6834f068e 0x744134830105fa 0x1dc413287950446) (w 0xe0c19a833d0676 0x18b433486e30fea 0x1b9435d867b0c2a 0xc342f68807024a))) (q (q (w 0x74619e8264809b 0x1340e381c10fea 0xfd42088a0d0c26 0x1d8c201817b044a) (w 0x2ff460684e712e2 0x17b441d8063138e 0x9940da829c809b 0x25c5de4225867a)) (q (w 0x4d407281a50132 0x20452942af82c2 0x6241ae827f166e 0x1f41508223055e) (w 0x1e543b881610082 0xcc419b84150e52 0x3440dd81cf067e 0x2ff40d382250fea)))) (q (q (q (w 0x896201830d138e 0x1dc413285ab0539 0xcc3fa8383067a 0x100c2f689c7044a) (w 0x19a417e8770844b 0x16cc34c8a5f057a 0xf2410d886103f6 0x2c0c1f883f709ae)) (q (w 0x140c43f80d5110a 0x13bc11286130a92 0x271c5fe8c0d0806 0xc341d983b100c6) (w 0xc220fdc04d006e 0x13245fe8c0d0a92 0x2cc2112c1fb009a 0x1ca442f80870856))) (q (q (w 0x1ca214ec437070a 0xafe0d381ab0c4e 0x2e4414e841519c6 0x20ec03189c712ce) (w 0xdc18683b30762 0x13943b1804d0992 0x89430985ed03f6 0x26b420a429d89ae)) (q (w 0x107c27e81a7033e 0x1a5447e80d5082e 0x16bc33286670bba 0xa74077830705fe) (w 0x132401b830d181a 0x7ec2728763009a 0xa7626b83f10bda 0x1ca407a82d504c9))))))) (q (q (q (q (q (q (w 0x17b415f87a10b02 0xb3e1a784c90766 0x1ca43fa81c31795 0xb3c20a8437070a) (w 0xd1c2d785dd01aa 0x135c14e82bd069a 0x18c4e38c0d07e2 0x1d8c02684c9006e)) (q (w 0xa762f681fb09ca 0x259c628819d12c1 0x10ac5988b9108ae 0x10dc39482a3010e) (w 0x20ec03189c7181a 0x7ec26483b10bda 0xa741128613009a 0x174c42d8b90833b))) (q (q (w 0xd84635429d877a 0x31c416a87f504ca 0x55415f890d0e52 0x18c4e3819d082a) (w 0x17b427287630766 0x7ec2648225053a 0x10ba0cecc0d009a 0x10dc3838729010e)) (q (w 0xae40b384150ce2 0xcc43fa8265037e 0xa740ce87710706 0x13942648763044a) (w 0x18c4e38c0d03f6 0x13401b830d0bda 0xe145e787c8809b 0x100c0268063138e)))) (q (q (q (w 0x1f220cec17b061a 0x71c0e081d183a2 0x1e2c04b8a528383 0x624087810b04fe) (w 0x104157807d028a 0xcfc19b8713149e 0x1f2406881cf099e 0x1d442738161070a)) (q (w 0x18c0ce81a70382 0x100c02687d317fa 0x6d40e840d182f6 0x3bc033410b8376) (w 0x19e53681991722 0x2d3c3b883311689 0x10540858280833b 0x271c201817b01a2))) (q (q (w 0x672068c04d00c6 0x664033814f01de 0x248420a8c0d032e 0x1f4c4b884e3006e) (w 0x352033c04d01a2 0x42e2178adf0a62 0x1f246388713159a 0x249c34a8671133a)) (q (w 0x248403386350c5e 0x25b43ef8063138e 0xc34272875109c6 0x1f4c0688971006e) (w 0xe0c3e44067809a 0x10bc59880730ee2 0x2e4405580d50c26 0x303427e8c5107ca))))) (q (q (q (q (w 0x1e240928c0117fa 0x2ae21582a30ea2 0x1cc33b89270215 0x2ac0ed87c9133a) (w 0x1f7c3c481251802 0x1c4c21582a30ea2 0x10dc3898087086e 0x139403189c700ce)) (q (w 0xdc18684e312da 0x1343e980d112e2 0x70c0de81d080c7 0x18c0d386270e26) (w 0x25c44b68751006e 0x34427284e309c2 0x1f6201bc04d0fa6 0x854527404d884e))) (q (q (w 0x161a031c2170422 0x6d457240678b82 0x34656e87128157 0x3563a885ed0ec5) (w 0x42e01d81d50289 0x1b5a033c06704f9 0x5ee240847f0782 0x2e420cec3d504e9)) (q (w 0x706249849d164a 0x25c20e8cb7d1715 0x2df448a41d585aa 0x97452641db89da) (w 0x1a442c641fb8a86 0x1b22112c53316da 0x2cc213ac3c1020e 0x30d213ec0870546)))) (q (q (q (w 0x2a42178531006a 0x249c30d8695170a 0x51201ac2a70856 0x2f5a054c14b05e2) (w 0x128c0174281899a 0xa760f5822e805f 0x2682153c00b1615 0xb2c03542af8b32)) (q (w 0x6fc3ab42bf9092 0x21461b8634859f 0xda042ccb70852 0x11f427b42eb870e) (w 0x1c1c31c86b10332 0x137c1f8841d0d32 0x31c58742f1888a 0x70c39f871f05aa))) (q (q (w 0x31e2c2882d037e 0x163434686490a7d 0x18ac493807107e6 0x1cc20c821d0ae6) (w 0x241430886730cee 0xdb466e85eb010e 0x2c3c42283d10e3e 0x107c06384e112e2)) (q (w 0x1ef43cd882d1056 0x1c7a038c5cd0542 0x2540438779086e 0x1cfc1a4877880e7) (w 0xd438f81e903b2 0x1ef40d382a100e6 0xc16416896d09fa 0x1de40cb83871245)))))) (q (q (q (q (q (w 0xd4182871f03b2 0x337433886770c5e 0x1d6c42284fd034e 0xd6416896d00e6) (w 0x203c5e085ed0ae9 0x19c439f83e30c5e 0xf9466e863712fa 0x138401a80c700e2)) (q (w 0x25b4272875b108a 0xd6416897109c6 0x1c0c2fe857115b1 0xc342da83950ce6) (w 0x15340d385e50bbe 0xd441f80c3119e 0x21143ad896d06da 0x20b427284e312e2))) (q (q (w 0x159c451856e806b 0x1ce1298bae80e3 0x31e5538b270775 0xc1604c810f0349) (w 0xc1e14f8083009d 0x1d6a184c46b0289 0xdfa195c84506da 0x22400c42838506)) (q (w 0x5619480148113 0x1d62184c4710611 0xca63f48777035a 0x2aca197caa51385) (w 0x1562128c52b04a2 0x28a2198c3ed04a6 0x13dc44686bb0cf6 0x57c04b81a4866b)))) (q (q (q (w 0x2b142438ab88677 0x153c53e85e48683 0x12cc22889be86bf 0x74c19d439b8766) (w 0xeec26c84888677 0x7940ed43b59486 0xfa618f8c9687cb 0x26ca1f6c0c31229)) (q (w 0xffe07a8287063e 0x2bc220bc1ab13f1 0x8bc4b8441b85b2 0x10de2fb8856885f) (w 0xc94256888d013a 0xb9c3f88745039a 0x3d404488b8864b 0xbac3e183890efe))) (q (q (w 0x73441a88030f4e 0x22617387f1006e 0x1fc4044831719a9 0x18e4311803705ce) (w 0x73427b86bb0cf6 0xe62044c2e70fe2 0xc5c45c83710516 0xe1c07887c30efe)) (q (w 0x73433d86390cd2 0xa2e01b82e70fe2 0x3d4420822311cd 0xb243bf83170a86) (w 0xe1c1af80f10f86 0x32ec3a282e70fe2 0xa2c35d84f9083e 0x73401b80890926))))) (q (q (q (q (w 0x215417387f10e8a 0xe1c11d4089864a 0xc5c11dc7c301e3 0xa7c1a48a1c8517) (w 0x8ec39282e70fe2 0x2872164c7451792 0x18bc07887c30ece 0xb9c3f883990ce2)) (q (w 0x2092175cabf0e8a 0x1f0a192c0891986 0x19c431780f10ece 0x7943bf8761133a) (w 0xa5442b832503b2 0x209455f843b05d6 0xb9c3f887450112 0x259446b41d98592))) (q (q (w 0x24cc11f8815077a 0x20dc40187a719ca 0x2294338862f0ab6 0x209455f81d9109e) (w 0xb9c3f887450112 0x1fc43a2828b143a 0x292044c84905ce 0x96c101826f0072)) (q (w 0x1c301864b0c2e 0x3240a9861b0073 0xadc48286770042 0xdb41cb88c1128a) (w 0x205c4b883d110ae 0x1dfc3928083053e 0x7840eb81e90ec2 0x20dc40187a7085e)))) (q (q (q (w 0x22409482e70fe2 0x29655f88490ab6 0x8406481530071 0x21a446082b70fb6) (w 0x186c50e82a10106 0xdb433886771112 0xb543b0872519ba 0x1e9c4b884e507a2)) (q (w 0x22409488371006 0x213c55f88490ab6 0x215c17387f1014a 0x1e9c18540219816) (w 0x8441288351006 0x53201cc2e70fe2 0x10c57840a5830a 0x2fc1dd802b00fa))) (q (q (w 0x20dc01d8433017a 0x41c453402b83ba 0x1f0c22c8223102a 0x2c0b9805509be) (w 0x21040108abf104a 0x2124283856f04ae 0x2a4651802a82a7 0x11b40ee88870296)) (q (w 0x20dc26f842d08be 0xae044803b0042 0x17f41ca85cf09ed 0xdb438186710d62) (w 0x65c3b086310c5e 0x1abc015814f02d6 0x15bc2b3857102a6 0x8455f8825184a)))))))) (q (q (q (q (q (q (q (w 0x285c04a82e70fe2 0xe442788490a0e 0x2052015cc0d10ae 0x1c141de83c1126e) (w 0x2afc41b814f09ba 0x285c42080950112 0xe442788490a0e 0x22a4357415387e2)) (q (w 0x26fa0c2c089106e 0x221c0c283c71272 0x6163578089106e 0xbc45a988f51399) (w 0x76604a83c1093a 0x129421085370a3d 0x190427b84f90432 0x1ac454d8297153a))) (q (q (w 0x1a64383867b1116 0x20d440187a7083a 0x1fc40108abf104a 0x254424855b05ce) (w 0x61622c81848407 0xef420e86c70405 0x205444381850916 0xfc41fb815303b2)) (q (w 0x209441b88570056 0x2540448021157e 0x21242838a171082 0x120a015c039109e) (w 0x30920a9c3c1093a 0x434357818587ee 0x30340a98815022e 0x3bc49986330d4a)))) (q (q (q (w 0x22442085070056 0x21240108abf104a 0xa5c11e85d48057 0xe541cc843705ba) (w 0xe43d383191336 0x21f4015851b012a 0x1ac425486710c66 0x2afc41289330c5e)) (q (w 0x8ec17387f10042 0xcd2101c0ef03b3 0x98c5bd423b8632 0x113c1e286af0776) (w 0x12342478a3108b2 0x215c606823b0926 0x8455f8825106e 0x205417387f11092))) (q (q (w 0x80c07887c3020e 0xac0ec8039109e 0x1c1c513845e8057 0x13ec4d586b1029e) (w 0x113c22a8815093a 0x107c0108abf104a 0xac04a88371482 0x27aa078c039109e)) (q (w 0x65a0ecc4df07e2 0x80e0ec814f11a6 0xac20f809501e2 0xae0108abf104a) (w 0xdb44ce819d072d 0x18ac33886b109ee 0x65c3b086310c5e 0x200c3d3814f02d6))))) (q (q (q (q (w 0x8455f8825106a 0xdc42b82e70fe2 0x2a82078c02b10aa 0x241434285e70836) (w 0x13bc1b6846108ee 0x20d440187a70ec2 0xb9c3f88021157e 0x20dc0448a4910ae)) (q (w 0xacc0208284833b 0x2efc0ce81dd09ce 0x293442085070446 0x109407889951492) (w 0x20dc04a82030842 0x1f0c0c58abf104a 0x844248037070e 0x213c01588550112))) (q (q (w 0x303c1dd40f18072 0x130422789a108de 0x67642a8837102a 0x2104571849308dd) (w 0x108c31983c10d4a 0x62c55f819d02b2 0x212401b83870f86 0x213c01588550112)) (q (w 0x25407884450072 0xc1c35d84f88057 0x209441a88030f4e 0xb9c3f88021157e) (w 0x2094611802b0e4a 0x1b52010c02b0042 0xae12083d90ba2 0xc02010c0211439)))) (q (q (q (w 0x128c3354039863e 0x3c619b82f88113 0x25c20acc1eb1885 0x1d020cec4b70e7a) (w 0x29d211dc7490bd6 0x280c58689db0abe 0x216c4b8845709c2 0x1cf41c485e90042)) (q (w 0x8ec1c38749033a 0x67c396423f84ca 0x2841ce81ee833f 0x7be0c584e5033a) (w 0x7b439a8bd31265 0x3bc0d381ef0e12 0x1394395819d130a 0x5241868985033e))) (q (q (w 0xec42a689a1119e 0x1d240ce873d12e2 0xe241324149847e 0x7b61f18970833f) (w 0x3bc62b8ca10329 0x1d0c0ce898509ca 0x67c39687350292 0xfc42c0414989a2)) (q (w 0x25841de80ef03df 0x1cb462b885b130a 0x13940ce814f033e 0x1caa0a4c14909a2) (w 0x1d240a4836d09ca 0x9940a4c3810e6a 0x8fe57f8020833b 0x67e39d819f1829)))))) (q (q (q (q (q (w 0x82120c38104c9 0x90439a426f957a 0x8e41484241833e 0x18cc307821d16aa) (w 0x52211cc6350caa 0x2d2a0a4cb3d01ea 0x20c42988450546 0xe8c1d28b50850b)) (q (w 0xb2607a819c8517 0x8216ac09515d9 0x13fc2d182dd8b66 0xe143b442e7888a) (w 0xbc61ef897085d7 0x159c2b483f105ed 0xb261648b4085ef 0x32da13ec42b04f9))) (q (q (w 0x22bc424432591e6 0xcd6007800b00d6 0x752153c2a70041 0x2024194cc570652) (w 0x8bc221434993aa 0xdc62f5883c845f 0x1c221cec19f0e69 0x1cb21ecc70d0366)) (q (w 0x7261ec81c9036e 0x7d40fb81f31279 0x282c2e1899883ef 0xf7e481802087b3) (w 0x8220dc4570041 0x16b401042cb8596 0x10ce2d78020885b 0x8221bc5b10041)))) (q (q (q (w 0x16642e344438a06 0x115645780208893 0x8222bc5a50041 0x1144010445f8b52) (w 0x114e229802088a3 0xb5a22ec45d0041 0x16fc01042d78b32 0xb46168802088c3)) (q (w 0x141a231c9610041 0x261c01044698b32 0x11b64ed802088d7 0x82239ca0b0041) (w 0x2214010447d93fa 0x126637e80208917 0x82251c5991499 0x216c01044ad94ee))) (q (q (w 0x12ce53a8020895f 0x82264cac10041 0x225c01042ed85da 0x13ce557802089b3) (w 0x8227ac5991025 0x29740104503955a 0x142e4ee80208a0f 0x82288cb250041)) (q (w 0x2cd401045159646 0x8ae11580208a33 0x821f1c3e30041 0x2a4c0104523969e) (w 0x14de4cc80208a6b 0x8229fc5991819 0x3144010454398a6 0x156661880208aa7))))) (q (q (q (q (w 0x822afcc650041 0x2b2c01045678e5e 0x15ce3d280208adb 0x822aac5990aa9) (w 0x166423745758b4e 0x15ee581802088df 0x212213bc2770041 0x81401045878b32)) (q (w 0x13462cc84d0840b 0x822c9c6450041 0x70401045a394e6 0x3b607680208383) (w 0x8222dc45b0041 0x19c01045a58cba 0x7ee2cc81fa80cf 0x82063c0c70041))) (q (q (w 0xd0401043b5876a 0x155e2ab80208683 0x3822d3c9850041 0xcbc01040e18b32) (w 0xe6e1cd8020865f 0x822cccb970041 0x7b401045a998ba 0xbc6178802083db)) (q (w 0x822d6cbe10041 0x217c148402187b2 0x16be38e882887b3 0xb222d8c8f30335) (w 0xf5c2c445b383d6 0xe143d843d78b16 0x17a43e345bb8ed2 0x17060d782ea8b7f)))) (q (q (q (w 0x170e5e0849f12f5 0x16ee0da81cd0b75 0x69405b80750221 0x173e27287b68b8f) (w 0x17063a785c10f6d 0x6ac38887bb03a9 0xe143b481a90e62 0x1cc22e0c5c10e9e)) (q (w 0x70c38881bf03aa 0x17043d881c70f6e 0x2922e0c7bb0e9e 0x17ac16640a5898a) (w 0x1ec415a87c11776 0x50c24981111936 0xa543e381a7029a 0x326c3d842cd8f6e))) (q (q (w 0x39c0bf89130b8e 0x1fc03a80a5059a 0x69c3dd80b7017a 0xc1464d42cd8b82) (w 0x3941d087870f62 0x1d40d3818302fe 0x1eec66981838b82 0x2c3a059c0b3034e)) (q (w 0x103c05984c517ce 0x2ce2e081a70f76 0x334a207c37b1225 0x1dc22e3c1a70f76) (w 0x1ec42e8cc9b0712 0x2dfc2e380e71226 0x1eec16680b3016a 0x1e1a059c5c1034e))))))) (q (q (q (q (q (q (w 0xe82166c0970132 0xb3464d87b1030e 0x2dfc05980b101ca 0x2c63dd81a70b82) (w 0x18406b80270f0d 0x1eec0588cd28b8f 0x13b426240b1834e 0x2fc2078bf68bbb)) (q (w 0x1dc2207c5c1034e 0x1ec420780ad03c6 0x1e1c06b85dd1936 0x2c42e087bb0222) (w 0x69c0a18027029a 0x16fc23140ad8166 0x25c0328061024e 0x50c01380ad001e))) (q (q (w 0x326a056c0b3034e 0x244c3d881e396fe 0x60a207c5c10f76 0x1eec05f807f014a) (w 0x2b405885c1034e 0x1704073840e814b 0x2b407282cd014a 0x335a052c5c10166)) (q (w 0x69c3dd83331226 0x2da2056c1410276 0x2c605a80b71482 0x2fdc43382ef0505) (w 0x78c0a0838902ba 0x2942e081a70f76 0xbbc55140b38f62 0x13b42e0413b8496)))) (q (q (q (w 0xb3443380b68283 0x1eec05981411936 0x1742059c7b1034e 0x1eec0598141898a) (w 0x1fc0a040b38f62 0x17043dd87b10166 0xcb403e80ac80ff 0x1fe05285c100fe)) (q (w 0x3940bf83050f0d 0x1fc0d38111028a 0x1ec40f185c100ea 0x17043dd807d065a) (w 0x13ac2e040ad814a 0x50613f837e8167 0x2d41c481a117ee 0x326c088809702be))) (q (q (w 0x17040d3838f0166 0x29409a80ad00fe 0x2d42e381888167 0xccc19c89131556) (w 0x57609a85c1034e 0x2fdc49a813b017d 0x326c06b81d1161e 0x69c3dd81110f0e)) (q (w 0x1ec405981350b82 0x44605280ad02ba 0x18409385e908c5 0x444007809700ca) (w 0x2c2013c7c7004e 0x43c1718bf704fe 0x2d405b8b0f1936 0x5743d880b3004e))))) (q (q (q (q (w 0x17040d387bb026a 0x326a013c0ad014a 0x1eec05b8b0f19a2 0x9c0a280e9015a) (w 0x1862e0807f034e 0x2c3c1a1824b017d 0x1841668c9b03a2 0x2b405287bb071e)) (q (w 0x51407280e90152 0x170403f81a7004e 0x1ec41c08770804f 0x1eec2734027804e) (w 0x9e01380410b82 0x17043d881cf0b9d 0x1102030c0270e22 0x1fe01385c109ca))) (q (q (w 0x2963db81b905d5 0x1c442e0807f03c2 0x1fe3dd8061004e 0x1fc05284ed02b1) (w 0x1c442e087bb00c2 0x13942e04027804e 0x9c2dd873080c3 0x62013c0610f6e)) (q (w 0x28e2030c7b11726 0x13d4157854908d2 0x29614f8b3080ff 0x2b6156807d017d) (w 0x2ce19983390021 0x122205ac1170f31 0x44605b89a307d6 0x1f9209dc1cd059d)))) (q (q (q (w 0x4ee1ce813b151e 0x148a0aecc170ee5 0x1324137856701b2 0x1e1c596817c81b3) (w 0x106c4ca8a430a22 0x1eec06c826f05a2 0x2e448981f08307 0x1244012898f016e)) (q (w 0x6540cb80ef0102 0x5c43178769004e 0x81424984f70d62 0x13cc20584130a22) (w 0x53c0b5817509de 0x106c013846d0306 0x13c43dd80d905da 0x14444b287b708d6))) (q (q (w 0x1eec06c817509e6 0x11ac0c1846c804b 0x336a012c0250836 0x28b401383bd1776) (w 0x1dc40b887691466 0x106c5378463029e 0x1eec4b287b7084e 0x1ef205cc0270926)) (q (w 0x17ac3df80c70bea 0x25943db84270f8e 0x1f143dd83b10926 0x2e63e080b9097a) (w 0x1443888a0900c1 0x1cc40ca89ed0332 0x148c521888701de 0xfc426d84070456)))))) (q (q (q (q (q (w 0x219c3d987850f72 0x1aec31186390cf6 0x1eec4b287b709ee 0xe243b48493004e) (w 0x65a030c0b90ee2 0x184231814f1776 0x18e43b883890ed2 0x25943db84f70d76)) (q (w 0x18624980270f76 0x35c3c38b2d0ee1 0x106c03085a70a22 0x46c2c087688173) (w 0x118c1f883f70402 0x144401280270172 0x169c07784af077a 0x27ca012c17d00c2))) (q (q (w 0x37c3c7406189fe 0x35e18c83948173 0x37e0b6816f0f15 0x60e1b083630fe9) (w 0x96a0b1c16301ad 0xd542b441a184e2 0x164c41885170a26 0x1e5461580630bd6)) (q (w 0x18e10a82170422 0x88c1e085331135 0x7c662f879883c7 0x2162108c1bb0fdd) (w 0xd843e44215962a 0xa7c1f741838306 0x1f1c39487f50106 0x6d439940838e92)))) (q (q (q (w 0x121400d42178ed6 0x111407783bd090e 0x172c63f84328497 0x62423c813301ce) (w 0x18c27488868267 0xe0c0048123024e 0x48c02284e684ff 0xa0e03183830012)) (q (w 0xbe2156c0631431 0xb3625782d70892 0x62403c80750575 0x4e41418c27055a) (w 0xe0c004812303be 0x25dc059413980c6 0x48c0ef8139029a 0x18c13f83830012))) (q (q (w 0x1b41fb880a8273 0x1e413c8c210136 0x4ca036c1df0742 0x118c1c0805f14a2) (w 0x17e0ef83830836 0x17c04dc3810a7d 0xe840738011049e 0x1b403181df026a)) (q (w 0x4e409a827f024e 0x61c1c180090246 0x18c1f2405f8272 0x17e0b4805e80db) (w 0x10f2099c54f1179 0x532022c045007e 0x15e44438045030e 0x7844cf8bed0b2e))))) (q (q (q (q (w 0x77c19c82b10742 0x11c40a6404580c6 0x18c44383bb137e 0x151c2a882530772) (w 0x77c19c8133008a 0x4ce0b48188808b 0x1cc495888700f6 0x1ce03180e70012)) (q (w 0x24023825d1255 0xf84166404780c6 0x11c1d984bf029a 0x440738073117a) (w 0x309c1c082b50556 0x18c15681df0706 0x2cc03c81328023 0x1141568011026a))) (q (q (w 0x49c09181df00be 0x4603183830012 0x1160318a431619 0xeea023ca170b0d) (w 0x18c443405f80c6 0x1e603188a880e7 0x24e203dc0630961 0x18c23940b380c6)) (q (w 0x36031800c824f 0x290a09ac0630945 0x18c433413980c6 0x61e03184e6829b) (w 0x29520efc0631491 0x18c564425380c6 0x9e60318a6284bb 0x2b0a13fc0630db5)))) (q (q (q (w 0x18c56a428380c6 0xab603185028557 0x2c22158c063161d 0x18c4b342bb80c6) (w 0xb3e0318522859b 0x150a168c0630861 0x18c2b642d780c6 0xbae031897085c7)) (q (w 0x2902177c063153d 0x18c0f042f980c6 0x30e03180c283c3 0x742196c0631621) (w 0x18c0ed41d180c6 0x7ee03181fa83b7 0xed2063c063018d 0x18c217434380c6))) (q (q (w 0xd8e03183ec86c3 0xbc20eac06303a9 0x18c4e542f180c6 0x7b603181ec876b) (w 0x562010c0630041 0x18c058415980c6 0x36603180d88163 0xe2031c06312c9)) (q (w 0x1d341ca403981f6 0xee61c4876e81f7 0x17ac40343bb96a2 0xf962f687ca87c3) (w 0x17a1f5c5ed100d 0x11f450b851508ee 0x17a440343ed8886 0xf843ff83ed07df))))))))) (q (q (q (q (q (q (q (q (w 0x2e9437586a6881f 0xe8c20787f7020e 0x285c02f440f874a 0xfac1c487ca885f) (w 0x1f2a207c40f0ede 0xe8c1dd43eb87d6 0xfac3658697074a 0x88c1d183a90a4a)) (q (w 0x25321ddc40f0ffa 0xee2207c3a90746 0xa841488301031e 0x63e18c83bb1002) (w 0x6ec38b81d10ff1 0x1f843b78349036e 0x1c1c1454431834e 0x14d2145c6710772))) (q (q (w 0xd5c1ac82dd09ba 0xb3c3fb43b98886 0x2542c0842301de 0xe9c1d283a30772) (w 0xf843ff876f0862 0x2a321d2c38907de 0xe5c187831504da 0x185445084310732)) (q (w 0x1ff420786cd0cf6 0x1e443fd8389074a 0x1f8415083450006 0xe961f083bb1002) (w 0x1854334818f1149 0x88c4e986cd0cf6 0xeec40083a90746 0x220c2ea43a38632)))) (q (q (q (w 0x181429882e90b12 0x1fec10d821d0af6 0x8761dd88010f22 0x28fc12182470179) (w 0x28c29887170af6 0x249c2c58589083e 0x63c14886650102 0xeec40082a105f6)) (q (w 0xf7c2b881a70886 0x18720c7c3a30ffa 0x183c36e82fd0a76 0x8740c786531112) (w 0xf7c12d85710c8e 0x1e443fd825704da 0xa841a280050006 0x1ff418c83bb1002))) (q (q (w 0x2fba001c7ff0746 0x15ec51f8737048a 0x175c29884930256 0xaf421685b50baa) (w 0xbec18082fd01de 0x183c43e81a70886 0x14c42fd8806800b 0x1b74002821b0af6)) (q (w 0x2004329888910fa 0x4ac39b418f8776 0x92c15e814b05fe 0x16d42498537085a) (w 0x183c35285d50bb2 0x69c22182fb10fa 0x28c05e87168257 0x4ac36f858d083e))))) (q (q (q (q (w 0x9442988331049e 0x20411f857b1566 0x63c146828f0436 0xeec40082a10006) (w 0xe8c3fe84430632 0xe0d387ff100a 0x94429883310255 0x1410d823f0af6)) (q (w 0xa8400183930cea 0x110c18c83bb1002 0x1ffc40283a30ffa 0xc14583988007) (w 0xa841d288050632 0xf841dd88010fc2 0x2b4a001c38107de 0xc1f5400584ae))) (q (q (w 0x28e1fa8a6a8007 0x1ecc403838707c9 0x114c2d140038006 0x1394194870a817b) (w 0x1652095c18b071e 0x171402f418f85f2 0x2efc50b8795043b 0x178c2f284690a9e)) (q (w 0x14fc2c38bd7055e 0x151429642438bd2 0xf2c51880db0166 0xbac2d7424b9386) (w 0xaac244810d078a 0x93e249817308b2 0xa2e2f484e30b5d 0x1a2434a83c31479)))) (q (q (q (w 0x129c45c83af0c6a 0x138c41484270956 0x17bc1fd828b1212 0x1e0c28d883908f6) (w 0xa2e00184d10bd2 0x21f43078a350ba9 0xca62728c3c851b 0xc7c14686330332)) (q (w 0x17c2a48c490b5e 0x134429880950516 0x1f1c07781170a5a 0x28c422780db0f06) (w 0x270c1e58a3b148a 0x17a424988d5002e 0x24a4070835a8517 0x14fc1c385830426))) (q (q (w 0x3862c3856b0822 0x1e0c21a864f11cd 0x8c41c480230086 0x14fc00487c70632) (w 0x14b410d85e90fea 0x11bc62480438a8a 0x3bc0708381070e 0x104402f83c5091e)) (q (w 0xfdc596856b089e 0x14fc145826302ea 0x20a2118c4930b0e 0x13443c182eb0b56) (w 0x43408d83c5188e 0xaac24487c7026a 0x5cc22c8475049e 0x124c2f4853f0462)))))) (q (q (q (q (q (w 0x1e0c2d584d08463 0x138c08f81171052 0x113c22c805f11aa 0xdcc16f424f8bd2) (w 0x47c08b878309a2 0x17a43e3853f11aa 0xca42c0428b988e 0x16ac1de83f11052)) (q (w 0x122426f84d10f06 0xa2c22c810d0236 0x88c623849301de 0x17a43e38231108a) (w 0xaae249848c8517 0xa4a1b9c3890a7d 0x95c4148c030f5a 0x17c56984e3030e))) (q (q (w 0x1e0c04a848f078e 0x113c623849306e6 0x161c23482230556 0x17a43e38231108a) (w 0xa2c155845911aa 0xec5ff428b8bd2 0x105c3a481a70e52 0xaae3b18287032e)) (q (w 0x18d432a80050525 0x124c2c383b70556 0x8c4422822308d2 0x11a404a8a390bd2) (w 0x25ac29f85870462 0x5cc0b5814f0926 0x17a429f81710f06 0x14c45338ab4800b)))) (q (q (q (w 0x30f44b1852111ce 0x16c426886330b3e 0x1407781170336 0x5c446a8783012a) (w 0xa2c0a7816b02e6 0x124c29f8c470446 0x17a43e38231108a 0x31241868242800b)) (q (w 0x69c1b18a208487 0xaae249848e8517 0xaac1e3897900bd 0x124c1188469142e) (w 0xc5c47342ab8b0e 0x13443c182df0366 0x3bc08b811f06c7 0x14fc46a82230556))) (q (q (w 0x142f487c7108a 0x46c1b142ab8462 0x17a429f80ef021a 0x17a44228223059a) (w 0x8c42348587142e 0x1f1c00282ab08b2 0x14fc2c381850bd2 0x14fc1c3823108d2)) (q (w 0x61614d860c800b 0x14fa118c3f500bd 0x21b45ae42ab870e 0x24ca1b1c1b30ece) (w 0x2543178707019a 0xe5406b8242819b 0x1cc1f880cd0ce2 0xaac3e383630e92))))) (q (q (q (q (w 0x90e2f4858707ea 0x6ec1c9c4e51051 0x1fd43c182430516 0x17a429f83810712) (w 0x20a2121c58707ea 0xb7c2f481bb0256 0xb7a095c53f0bd2 0x1ec066867116b6)) (q (w 0x2540958aa91052 0xfd41f880050a7e 0xd741218c470bd2 0x14fc2f48c8b0b0e) (w 0x166c43e894a819b 0x1d9c0c9812b8c66 0x300c2688c49012a 0x270c03d80730272))) (q (q (w 0x5ac0b984dd11aa 0xaac3e38005029e 0x1e0c2c383f707ea 0x64e2f4853f0712) (w 0x2ce4e182f30165 0x2adc121c45904b9 0x1d2403980b311aa 0x1fd415e8095075a)) (q (w 0x1e0c0c9838106b6 0xfd41fb80cd0712 0xaac3e3853f0b0e 0x235c02140b38bd2) (w 0xabc2348c49078a 0x113c02f856f01c2 0x161c0ba8b2d0702 0x10e29f80b30556)))) (q (q (q (w 0x20c62484391301 0x6cc03f80e10332 0x17a42c383810fea 0x59a041c4d10a7e) (w 0x11a418b89970046 0x161c1c0856f0fea 0x19c42f487c70a7e 0x5ac4558c3d0c5e)) (q (w 0x1e0c04a8083029e 0x25bc26880ef023e 0x17c1e382f3091e 0x10c46a89c3089e) (w 0x227c2f482ab000a 0xffa011c53f0166 0x1d8c3c182870256 0x17a40a7816b02e2))) (q (q (w 0x26043b340438a7e 0xe240e680e10f06 0x137c1c0814d0fea 0x20a42688c490086) (w 0x8c03d80730272 0x17a415587c7000a 0x15aa011c53f0166 0x8c05985870822)) (q (w 0x13dc2cd86608047 0xc7c07a81b5111a 0x1d9c095899a8087 0x20a42728c3d012a) (w 0x3d4002831f0086 0x113c02f82f309a2 0x98c44f81fd09be 0x1f1c01185870a7e))))))) (q (q (q (q (q (q (w 0x17a41b987830556 0x312425e807e8087 0x137c227805f0086 0x14fc1ac85870a7e) (w 0x28c42aa40438046 0xaac3e38c47049e 0x227c0fe89c30762 0x161c29f82630bd2)) (q (w 0x11a203dc0430046 0x270c03d8a1708de 0x14fc131889f03fa 0x1ee02180230b0e) (w 0x161c50b81fb08d1 0x23244fd407f8762 0x141c087f5039a 0x20a429f82ab0f8e))) (q (q (w 0x130426885e904a6 0x10c03f8c4700f6 0x194c2cd86f280f7 0x323418c82930cc6) (w 0x95c15587c7000a 0x1ec624853f0046 0x1fe2f4809b0fea 0x15fc14f818f0e51)) (q (w 0x1854646828f052a 0x14c42b085d90df6 0x21141e5852d0a5e 0x1403f821b0446) (w 0x98c44f81fd04ae 0xedc01185870a7e 0x26c3fa83190086 0x31242f482ab0f8e)))) (q (q (q (w 0x2fd4623404380f6 0xa7c17b841f0856 0x25420485650fea 0x1ca42c380430046) (w 0x1ee29f83810bd2 0x1d2442280730495 0x18e414987670446 0x211203fc0950c2a)) (q (w 0x20e10d82230a5e 0x229c07a80790e91 0x1a6420e83bd0106 0x144a88c4700fe) (w 0x98c12b82ab0f8e 0x2542b283f507e2 0x161c021853f0046 0x6ec16f40058bd2))) (q (q (w 0x162f4853f000a 0x20a03cc18b0651 0x1fe4538581077a 0x754268814900f2) (w 0x1f1c03d80051052 0x15941f882570556 0x14fc01180950316 0x162f485870086)) (q (w 0x20a203dc09500fd 0x3d403d81b500f2 0x1d245af82cc80f3 0x1446a845900f2) (w 0x98c12b82ab0f8e 0x15941fa83f10a7e 0x17a42c380430046 0x162f4853f1916))))) (q (q (q (q (w 0xc0c5aa80510ab9 0x18e433489cf14da 0x291c4eb40238006 0x1c540d8876c8087) (w 0x141a03cc1c90e6a 0xe4c3b1407b8886 0xe4a03fc1bf039a 0x1fd41c28783036a)) (q (w 0xe1461e408380fe 0x1fe03f87f50106 0x6c4414806d0e51 0x20e3c18c3d036a) (w 0x110c2bd89410859 0xc0415e821b00d6 0x26e307887d05fe 0xf2c0ff817517f9))) (q (q (w 0x106c167849101ba 0x31c50040b380d6 0x106c24840cd80be 0x1232070c3cb01bb) (w 0x33606380cd08a2 0x1464167868f04dd 0x110c07080cd15a6 0x4ae1c4877c819b)) (q (w 0x59e08684c11201 0x38401683cb047d 0x386174823c805b 0x5d435e4193852e) (w 0x5cc4e341b182e6 0x208c0ea872282e7 0x1df461f81af0356 0x139441141c98ebe)))) (q (q (q (w 0x8f6449871883f7 0xd240fdc1bb03f5 0x60211fc7ef0efa 0x208c2778203083e) (w 0xa544ae81d50082 0xd8c3a1823f120a 0x17c1c0835d0fde 0x1df4647835b0ca2)) (q (w 0x110c2b2809f08ee 0x1f044ca85a50712 0x2c22a82dd070e 0x5cc22e84df138e) (w 0x5cc00783f9001e 0x7ec0e4409f88ba 0x311c04f41738efa 0x60608682cc813f))) (q (q (w 0x29b20fdc11b0199 0x10fa125c0d710da 0x260c59784610562 0x133419e8b7709fa) (w 0x434246424f83d6 0x1e00180068517 0x182a155c0030c11 0xc33f42df8006)) (q (w 0xbde001868685d3 0x2a62194c0030bfd 0xc594435d8006 0xe8e0018b5686c7) (w 0xe420abc00302ad 0xc37a43918006 0x22e001808a874b 0x32f2027c003009d)))))) (q (q (q (q (q (w 0xc00c43a78006 0xc2e001830a8033 0x7a057c003015d 0xc445401f8006) (w 0xae001802a8753 0xb3a001c003060d 0x7b427e43078362 0x1440ca43af8976)) (q (w 0x18e431180191172 0x13dc4a486bb0cf6 0x45c02287c10e86 0xb3c4ca80ef0242) (w 0x27c20d87a31066 0x6ec0c585110926 0x6ec4c982868033 0x18ec4e08852808b))) (q (q (w 0x1d7c0228743040a 0x1fbc00c814f02d6 0x144424988230702 0x6609583870f82) (w 0x1224022c3bd0b01 0x5cc09180730257 0xfc41c383890efa 0xc1c26f899501de)) (q (w 0xe043f780190362 0x4aa00cc09f0836 0x6b426f83f100c6 0x106c00c84e50ebe) (w 0x1442095c3810fde 0x6409581b100c6 0x2cb4423412b81de 0x4ac3be811f0d7a)))) (q (q (q (w 0x169a04fc09f0836 0x6404f812b80c6 0x27e0c5851c8033 0x572008c00f0021) (w 0x1434015409f813e 0x5260c581488057 0x2aa0aec1b50b85 0xda43c040ab893e)) (q (w 0x33743a5417384ce 0x100a0d6c76d0f06 0x6c606884150372 0x300a143c45b01b1) (w 0x169c4b484bb030e 0x1404187490836 0x9ce12b82728107 0x852043c0870149))) (q (q (w 0x1c1c35884fb006e 0x21c3fa40a589e2 0x21e40c83850852 0x21c3c181070109) (w 0xe1c05240859032 0x10a40508c4f16da 0x21e04287c71032 0x329a050c3870f8d)) (q (w 0xbfa042c087010a 0x21e18c85d70b3a 0x11141418171006d 0x333448440a5899e) (w 0x6ec54583c10a5a 0x133441480a50f06 0xbfc10d83170e92 0x2961de84930606))))) (q (q (q (q (w 0x22a0b8c1bb1325 0x654048815706c6 0xbdc17481710332 0x20a41fd81bb077e) (w 0x1eac41c84cd03be 0x22e22584470926 0x168430780a50141 0x21c44db86330a7e)) (q (w 0x6cc24980950332 0x6ec3f140a18e92 0x284266808b1052 0x75c1b0408b8926) (w 0x296108877c8143 0x5c63e481bb0ed5 0x75e3c181bb0fe9 0x254108c4270405))) (q (q (w 0x306c1b287328507 0x15e402f42ff8fba 0x2d608680b4860f 0x10521b2cbfb0ed5) (w 0x9041c281b50702 0x6f43b141b589e2 0xe043e742418e52 0x6d603681b50b7a)) (q (w 0x31c21b4c443147d 0x27c17583b1896e 0x26ba04fc385036a 0xe1404f8b4909ca) (w 0x27c00283ae813f 0x4410341b5834e 0xbd40a143af822e 0xfc19c863f075e)))) (q (q (q (w 0xfe0d3809f03ce 0x50e1bd837d0f29 0x2bf40f3c53f01b1 0x17a406c42f58706) (w 0xdec1be814315fa 0xbd20a1c03f0706 0x50c1d08333007e 0x61a19cc09f034e)) (q (w 0xebe104837d85e6 0x61c09f88b3017d 0xebc00881690312 0xe8404f833900fa) (w 0x2c72008c1a70286 0x4340728187097e 0x461c0809f0022 0x61a03ec1171379))) (q (q (w 0x4ca05fc63f0082 0x1f405f820b00ea 0xe0417a833301ce 0xaa401f81a7013e) (w 0xdec527407d8022 0x44154807d06ea 0x22442464011807e 0x17b4601403f97fe)) (q (w 0x6bc1c087cf00fb 0x1d4204fc1b50022 0x27c00883810bda 0x27e04f80110ec6) (w 0x441c0807d06c9 0x460da809f0ee6 0x6d400883810361 0x1f61de80dc8023)))))))) (q (q (q (q (q (q (w 0x141a04fc0730b4d 0x4205fc20103fe 0x14fc1674011870a 0x37608f81a30712) (w 0x694008816100d1 0x1a60d3811f01ba 0x24d2072c2f305d5 0xc240bf80b1006e)) (q (w 0x2644085814b007e 0xec0d2800b0022 0xe2c1c480e500d2 0x2c60d3811f01ba) (w 0x1cc2058413016d 0x394034803b0162 0x2ca034c1a701ba 0x18c27e40b1819a))) (q (q (w 0x4ea06ec2d10167 0x2640d280dd02c2 0x1a408f8011034e 0x37409581ca81bb) (w 0x4408f8069000a 0x56c1be89d480d3 0x69c05980690022 0x39660e881e81bb)) (q (w 0x1e2073c1710f9d 0x315c0ad807980da 0x193c17788088217 0x3741f380690022) (w 0x56c0368c568257 0x1a4008812b0076 0x4403c8c5680db 0x139401f407980d2)))) (q (q (q (w 0x69c03c81170976 0x17a005c06d0016 0x51407482f309d2 0x56c03681a7022e) (w 0x44034800b13aa 0x20a005c0dd029a 0xfe008815b021a 0x90a034c1d71051)) (q (w 0x902036c11b02da 0x13840f682b10bd2 0x18c0ce81a709fa 0x1e612e811309ca) (w 0x37c10085f101b1 0x2c03c816f0716 0x17c406f407980da 0x20e03c841b0016))) (q (q (w 0x6fc59c81d50025 0x82c10482070386 0x4e036800b0d7e 0x123c27e83db04f1) (w 0x44c25d81a500ca 0x2ce15880b281bb 0x69c00980dd123e 0x6f405987148027)) (q (w 0x1d4c3c780dd033a 0x1b400580110026 0x113c04184e5034e 0x2e4300401380f2) (w 0x934024407982c2 0x17a024c0b70176 0x31643c1408392d2 0x2e60d381da8167))))) (q (q (q (q (w 0x42a052c0a51045 0x43415340bb8022 0x2ee00980ba81bb 0xe7426385ed00fd) (w 0x1e205dc0110176 0x4403682cf0ab2 0x14fc05d81130016 0x13941a440138026)) (q (w 0x2ee009801100f3 0xfc3bd80ed03e1 0x2ec07385ed0be6 0x44009853f0692) (w 0x1945ed40138016 0x61c0f8804107c6 0x106c23189950302 0x56c00581a702d6))) (q (q (w 0x4c008864f13aa 0xd2405c800b800a 0x1394404403f8022 0xe24008800b007e) (w 0x8040f3400b8026 0x4e1c4838b0023 0x4c04c811f19a1 0x122009c06d03a6)) (q (w 0xdcc20d403f8222 0xfc21c81868093 0x25c00481d30092 0x4c19d811300ea) (w 0x57c0a080ea807f 0x74c19d8113001e 0x1dc1bf404980ea 0x57c03a80eb0092)))) (q (q (q (w 0x44c0e9800f012e 0x3f4619400f8676 0x44c01f800f041e 0x2404b833b00ea) (w 0x74c1c483850026 0x1c34683f2801f 0xd0c1d982e2800f 0xaf417340138272)) (q (w 0xfe1118bab0606 0x8d2024c0af134d 0x23a404440658bee 0x1a94043848080db) (w 0x26da03ac87d0c1e 0xcdc0a34077888a 0x7d40f98292810f 0x2663598718812f))) (q (q (w 0x29b2057c1070ee1 0xb7c36140b999be 0x108427c40bb8432 0x3a61d384f681bf) (w 0x3ae06f83210c1a 0xca411480570525 0x2a7408280ff0c86 0x2a6c49981970536)) (q (w 0x19ec30a86390752 0x62c17d8c070eaa 0x1f743c487d10a36 0x26c04c40fd8fbe) (w 0x3f43d78131015e 0x1f7429f83ed1722 0x1a644c540998f9e 0xa84038804f07e2)))))) (q (q (q (w 0x1e243e8818b180e 0x1f3c04c87d9084e 0x49a038c53f0886 0x55c235810500ee) (w 0x8f40cb40778886 0xc8c54e80770133 0xb9207ec49d012a 0x16e41e8887d0a7a)) (q (w 0x1ba4302805f0cea 0x11ac1ca88df0d9e 0x110c28d834b00ee 0xe5203bc5ed0f56) (w 0x19c42eb85d901c2 0x18cc317842510fa 0x3f403b81971356 0xa243d5829b052e))) (w 0x25424e81250bda 0x1614038851b18c2 0xfb45c88443142e 0x778a7e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,130869909614851019696758801),(2,1761395),(3,32039338462675541940060166),(5,1761313),(6,98967590600839),(7,118208171581585),(8,7932937721291155259526),(9,9187518998432873807986),(10,55315034689386229911437448),(12,1080982120619196528),(13,14362787926),(15,71946777681974601931646337049015083037),(16,9150643533480057020530),(17,71946777681972486200700469567958466566),(18,118209714733110),(19,12214255649),(20,127004197232670),(21,4132543599405718667321),(22,1058472920454586482),(23,1020135437826175645975857856537),(24,9150422813659485626426),(25,833228059980603424),(26,1121522766152777793),(27,2039994),(28,11437526309087280939033),(31,108210298300753607003660310),(33,9187523510829668024489),(34,896257009924694038),(35,132506319429747),(36,18943588268311194510422007630669299744),(37,67128042189048957772373294533440618510),(38,1080966171660525626),(39,1072086299564922604850210136078),(42,1035928528602734689),(46,1117015867252736089),(47,14228750536),(48,108208048433061136637419590),(49,15101272279),(50,37783396411919996125904928),(51,9187537018878160076914),(52,1008911880251473953),(53,1917106),(54,10588976081697648336921),(55,15705309280),(56,41210834807585255282699182283101044767),(57,119311441690777),(58,1042382087327481035551121268758),(59,337600155745882229209561518941012077314079),(60,123707944321057),(61,9150643533478043730034),(62,118207567249479),(63,8321769497),(65,968390482211733654),(66,7895764966532840685585),(67,75263602079690012673384598),(68,12618117929805699014681),(69,616559728365143962602726219798),(75,20267163662),(76,36573585103523594035740686),(77,127247965455200005283831830),(78,544988885588344857),(79,968386080339574898),(80,132506251944089),(81,1058470171004846218),(82,8855446067260836151329),(83,14362001441),(84,7969808679346279465096),(85,463924093771833369),(86,72845455256526777952116872),(87,837769592087765015),(88,127008022642802),(89,864778000343728161),(90,8265109703064537874528),(92,26296202859673312393682958),(93,34458297014635613919461382),(94,136904366006386),(95,9150395788766475239538),(97,16175079633),(98,511841506800300719987525046715560516452374),(99,1058472920589369458),(102,1058472920454709362),(104,12483428368),(106,12483526684),(107,11806461178467179749408),(108,1017931725769457778),(109,116009685147786),(110,1035946122064060530),(111,193520556679200),(113,19647258430245742634549270),(114,8486511185786645037089),(115,8265006138415519318049),(116,123323420558933361495900185),(117,58488060295676678343869421210990542873),(118,1058464120469282930),(120,75264635128894884081246356),(123,12618482758210296528918),(125,8296297847301297351307029624668192),(142,126458267099283),(146,1523813),(147,9150643533480191475826),(150,103972048137830297382748184),(151,16644915320),(152,9150449853955188408377),(154,1121528813870317683),(164,68008977255345157205909527),(169,12618117938603604238358),(172,1013424279059439769),(173,1008911880251703329),(174,436896997979709465),(177,36573585103541737923993632),(178,86322065752122),(179,136903627317395),(185,5030592236878368783463677696409630),(187,837756402579759239),(189,103371643899066700337438802),(190,15704965174),(193,105565599793213),(194,123616354697173141394128930),(195,1638557),(199,1085497266796888209),(201,2373319253934111589753369781477410),(206,123709487775768),(207,1008889883777048600),(208,10994750418568285085706),(214,96721149830549149059383326),(224,6862796847897752903769),(226,176478126055441),(228,1080950782457413665),(232,1121520013012082833),(234,15100747921),(236,7748326118632309653518),(239,136903761952921),(240,132506251927705),(241,36574175471422336863240247),(246,123709488242802),(247,914269209410920470),(251,30238918754318),(253,8671010164365583343730),(254,94018043199622),(255,98416089710726),(256,124804368777350),(257,7748069404104479465486),(258,1121514514984001650),(264,7748141471044366229518),(266,1117015867252506713),(267,6862900447730471485473),(268,194621209395299),(270,1121531011081502901),(274,36574175471421786637598734),(277,128107534303346),(278,1612345848116207671),(279,8892344041415696916510),(280,129206845006024),(281,1360149214235279398),(283,103375628089502813068115986),(284,10588822941716185341966),(285,15704719384),(287,1080969474289303585),(292,1058472916629209118),(293,299607786041985620508739362830),(295,9187559536325937012850),(296,9150666051479267647654),(297,16711950553),(301,10994736881380184383498),(304,9187564044875917443254),(306,12483493912),(307,9150449851754554531870),(311,124259243802738),(313,770136429149020182),(314,3837386685925720252447),(315,9187564043226246914162),(316,114912522731674),(317,237502095695904),(318,508963388580618257),(319,98968060395688),(320,9187564043226247004313),(321,945818050664595487),(322,594280736666650618982866010129),(323,1017931725500735602),(324,292766414593589279),(325,972895731106128019),(326,127243907144476693860114454),(334,1085491218744877209),(341,1823976541990764550),(342,8671010165468786425970),(343,1121528812863561843),(345,616566985314505793359047762065),(347,2398346963154150572049),(348,508942495980453919),(349,1085495068646342832),(351,15705006261),(353,277330306866150151540777033762),(354,11289920815357093109778),(355,1121514518809747640),(356,1013393482733314071),(357,102816485367922),(358,118211594518678),(359,118207835979890),(361,837769598330101906),(362,3209985700644520198175),(363,1035951623783383154),(366,124258908258418),(367,1841990940500246534),(369,8523368657785053610098),(372,1747451636638908488),(373,1843400),(374,124259243827314),(376,128108205891698),(379,1837523629186318408),(380,132505379938449),(383,614074480144493365901274832928),(386,5903674260600472608903),(387,1085497818096500936),(389,4169414573951772016671),(402,16624574865262902214049809),(403,2434136757675242939008448914014232),(405,1035913683047817277),(406,98967590600871),(407,9150602992287317287026),(408,136355549880457),(410,15705006227),(413,716158662482206859),(416,4685796232327918672635962653196402),(420,105563720744993),(430,15089702383366206349318),(431,1121528812863619241),(432,132506251952281),(433,15089589791726120427526),(436,8671014676762847412338),(439,2515266397298923014271456770277404),(440,128658296512614),(443,36572404367797585294180384),(456,517249968935709562550014982670683258363938),(457,10537107552),(461,1121522765482598514),(462,1008911879848075288),(463,1085495067505336481),(465,50180385232885341968700090921890496518),(466,34456525915544701768908806),(469,12618036865013211652127),(470,2398324455051618361358),(472,1013428127148810385),(474,1121520016233693344),(479,436896997509955606),(486,235851754438736),(487,1035946125889290374),(489,886440030384621484789832400926),(491,61146921975065661993044060364001869858),(492,11142698190821445124110),(494,61056435924611024069853206),(495,1062978720179241074),(500,4464359784710085533721),(502,1085496718316462194),(505,1486246156249423882),(513,15033909344),(514,15705047104),(522,12483543070),(525,14430134386),(529,26297162157928485549760526),(535,1085496717980893384),(539,1099002567986659442),(545,129208120270962),(550,1522279351851835410),(554,842271545871089778),(555,134705409581170),(557,1017931725836279922),(558,14161174642),(559,124808731189362),(560,136905641074802),(561,118211057238130),(563,3800421133035826831382),(564,15436898419),(565,15168348274),(566,1117016966630621298),(581,1058473471284658290),(588,124259109585010),(596,1585333595798052896),(598,9187564045425673175154),(599,118761685827698),(601,111063224967282),(609,226506979418144),(613,15033327712),(616,10201489432),(617,9150598488137598763160),(618,1080950778497736734),(620,9187577556224219463794),(640,1053967120931905690),(642,15705358563),(643,1117016964482875506),(644,4316799350066922192914),(645,8671014676764995158130),(648,118761685311602),(650,134155586953330),(659,9150422813657874776121),(660,69520318880206195565781014),(671,1523827),(672,96722920871102612439957536),(681,1013428127148540018),(683,1013428123927109746),(687,1116972981198831730),(689,1080969470195408960),(697,1042382087290659613793833115686),(698,9187537010630480781426),(699,9150593972440189042721),(701,1058473471284396146),(702,1058458625931436205),(703,131954281250865),(707,1917043),(711,131956428898385),(716,8671010163816297185394),(723,118761685434482),(724,14295646322),(725,508960087898054681),(726,1121515066619011186),(728,16624574865262352122691598),(729,8301904116411758010391),(735,12214755382),(740,292766963208470545),(741,136355885252788),(745,126456320155719),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(774,15089887040847405711394),(775,3449143),(777,15436562534),(778,3547439),(786,47757882753264755734208534),(788,34457485285851971472023562),(791,3383583),(796,3547423),(797,9150666030035837517881),(798,14647165183078376472610),(803,3186987),(807,1008911880251637793),(808,131951999451151),(810,3481903),(812,4169432579003291844622),(813,3186995),(820,3547447),(822,931005871798895159290219675704),(823,711649014735487006),(829,3547457),(830,1080963972637270070),(837,3187019),(842,3481935),(845,3187027),(846,36574175471417937675730958),(847,3318105),(849,3383639),(850,3449175),(852,3514711),(854,12886425664),(860,1292595222442418224),(866,3383655),(872,26297162157928486757777430),(873,128652659474566),(875,8486322015906839584791),(881,11806208973589243494429),(882,193521630584864),(886,157782737469454),(891,34154552733074675485425696),(895,2951812335760220307470),(898,2730433392477196206094),(899,3383631),(903,1085496168627699916),(908,1585333595798167584),(947,1288059732145463321),(952,12483739702),(965,837749804301860922),(969,15532703509395867631641),(970,98967590600828),(980,131957167767754),(998,8265105217604838694970),(1003,15704998013),(1009,3247018815222586794006),(1029,1917121),(1032,1053965470992179231),(1038,1008905284121591904),(1059,16108044400),(1070,13429788191944845393964),(1077,2941249),(1082,4464580488031405129753),(1083,888878731603387024313852297264),(1084,2941215),(1085,19647110820264355939139598),(1086,3449209),(1092,3383599),(1094,4464634536726706454560),(1098,508960086354550806),(1101,36573843430029008950460454),(1102,3481959),(1104,1360143716006101034),(1106,1441214007528063008),(1107,1549697656571709014030),(1109,157232243359766),(1112,11437526296992653131814),(1114,126457864577158),(1116,10551974489564368805902),(1120,19647258394216945615552526),(1123,3514721),(1125,176478126473248),(1130,80273610948732),(1132,3579064702805016444960),(1133,4169256925423013724174),(1134,3383607),(1136,2629943),(1137,19647073926779507122053142),(1138,2810167),(1139,2066283055127843823638),(1140,2810143),(1141,26599578080260235488083990),(1142,3088727),(1143,2547999),(1144,151046518514938761147261861910),(1145,1292563332980850710),(1148,9150593984536427307062),(1150,3514655),(1151,9150593972441799458873),(1154,2398346971950713405454),(1155,194069171585038),(1158,4169279430226541232145),(1163,1053928081825734717),(1165,1771058585456223633422),(1168,12483543055),(1169,8486340030308973068315),(1171,3481969),(1173,65288783476248604570755208),(1174,1441187618644819985),(1176,10335445067),(1177,157232310509590),(1178,1116998273120780461),(1185,9150639008432972570679),(1186,2398346971950981840910),(1190,1612345298024710199),(1194,1445686270402904086),(1195,19647258430258388293386262),(1196,132506722107441),(1201,3449191),(1204,118211594494102),(1223,819734300642762767),(1226,14094540954),(1229,16926990841650492131688462),(1230,11806479192865420607517),(1239,711654513233231905),(1242,16926990841650492131721238),(1243,26599578134303431016497166),(1244,129206173646947),(1248,4612122915974116999197),(1250,67707852753721205614714937),(1251,16107651184),(1254,1540287703315832914),(1255,10551929453568162258970),(1264,1121530463808970968),(1265,129758143275051),(1266,9187514500331140169928),(1268,4612122915974116933661),(1271,1121530461929537689),(1272,115462278439051),(1274,11437373169657520209951),(1275,297137347494716231541116469282),(1283,2908499),(1290,10604380175),(1291,132506923581645),(1301,127008761258150),(1303,118211593429015),(1307,63475173277808086433841299),(1311,1044962122311057576),(1323,75263602025646816876478609),(1324,864788446711185552),(1325,132506721067057),(1334,10551929453568162258958),(1336,12322934004627232448526),(1343,1117015867454570701),(1344,1121523315305160857),(1349,126452159406151),(1352,1116992773347090489),(1357,11806479223652350337056),(1361,819754099772031030),(1369,9150666051479267508390),(1370,1117019159747502185),(1373,1657386792527921217),(1378,1040455772025569414),(1382,1080966174814453809),(1383,11031603344631304355874),(1387,1035951071812124711),(1391,1657386792259026961),(1393,12617969311018801094687),(1394,3800425643782279782425),(1395,1080993118353195178),(1398,26296202859679909463449614),(1399,105563719991311),(1401,1040455773099180166),(1402,1035914781552861214),(1403,810742502202261534),(1404,864790096045736000),(1406,124806650757288),(1408,1035945574924869696),(1411,1585329197751664672),(1419,13577348635934797389889),(1420,1085494518957547689),(1421,8892141388778314014750),(1424,1121528812594897041),(1429,235852828254240),(1430,129206710657163),(1432,3800421136335905357838),(1433,13208413754460270772262),(1438,963870386419859479),(1441,1035926881885814886),(1442,7896044219949998620695),(1443,963870386016215063),(1446,1117019163639873575),(1448,183623408467999),(1449,1504258906229653535),(1450,11437373169657520111647),(1452,123155906297871),(1453,1441214007528095776),(1456,216193674982449174),(1457,292764764185214993),(1459,131954281414705),(1461,65289927304997659861041304),(1462,1504258906229702670),(1464,91284894117785883143143462),(1465,1504313883556061254),(1469,132506923409578),(1480,14362820694),(1481,1116998272919207993),(1482,1771076599854733115406),(1488,1085494517279621265),(1491,26296202859679909463449626),(1493,1612345298024849463),(1494,1121515067961442473),(1501,100066161770511),(1503,1085496717980688557),(1505,1121530462130839705),(1506,8855256872091256086551),(1518,8892389092256384262289),(1519,74962256293718157952106630),(1521,113643491624268673533354039),(1522,13097638688034136662050),(1524,9187564043226314383574),(1525,9187311809207024689182),(1528,31133049948863735617806350),(1534,1917114),(1538,15704768542),(1539,102265185058831),(1548,1080990361923018823),(1554,1058470170803527819),(1558,14362239062),(1564,9150548933144977547322),(1565,9150593984536695742522),(1570,1504317181419773966),(1571,16107069552),(1572,16643981427),(1575,86871083286543),(1578,569510453225942875412977942550),(1585,16644522104),(1590,616566986015657720641381187614),(1592,1013428676904624273),(1593,11437526317883373985814),(1597,16926990787607296603275286),(1601,8855256894083166642233),(1602,1035927979517337616),(1607,1080990366620844071),(1610,8855301925680856956966),(1614,3800281511002017882137),(1615,1121528814205796521),(1618,3800277004654282457102),(1625,3800277003554099814422),(1633,1085491219214500000),(1634,183623811121183),(1635,2398328957551801262102),(1637,1771076599854733115409),(1638,4169401058202872963094),(1644,4169401058205087760416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc03882b9138d 0x41c03a40718806 0x1c603886ac80eb 0xaec10d82951209) (w 0x13942a28a2b0306 0x110c04a82eb09c2 0x49a03bc0710a7e 0x110c27087a909ae)) (q (w 0x14fc038807701c3 0x1de221846a80e3 0x1a2038c0710d59 0x1c40c580e70bda) (w 0x1c60c5807100f2 0x39e3ee87190f9d 0x12a417b84a509ed 0x10a410140fd81be))) (q (q (w 0x42e35880e681ff 0x9ba027c2a1009d 0x662086c1ff0402 0xb3c5c841038206) (w 0x7cc11987a28223 0x138c03182e28227 0x1c45fe411b89c2 0x4ae0908054823f)) (q (w 0x9543ca4133859e 0x5418685310436 0xe5428f8525015a 0x19ec362811503ba) (w 0x1aec35882950e92 0x236404e8439007a 0x1b0c10c81870e32 0x2141ae85d301a2)))) (q (q (q (w 0x4cc00b81c11722 0xd2c2f9814f00aa 0x5543b187ab108a 0x55442c87630726) (w 0x5e15c8852802b 0x1f7c29f811f002a 0x3bc0838110802b 0x21643b8831912ae)) (q (w 0x1f7c1a7834b002a 0x38a00ac53f029e 0x25a40c3403d91e2 0x154099812b02ee) (w 0xa2202ac41b0316 0x20a406182f112b2 0x1ca2042c7df00aa 0x1d2414481d5053e))) (q (q (w 0x107c38c8829005e 0x1ac40428b9116da 0x65c31a862f0d2a 0x62c49088450fbe) (w 0x47c3ef8859002e 0x54a00bc0150a7e 0x2bc5c8402f820e 0x1aec33d86e2810b)) (q (w 0x20a427484f701aa 0x169c24984bb00e6 0x41c07a8b910e92 0x1f1c18c803d01de) (w 0x5400b87df10b2 0xfdc3c540158a7e 0xb3c231811d0242 0xfc434a8b52802f))))) (q (q (q (q (w 0xf60a983dd0d4e 0x1a8c20e89311399 0xf40c8810b0e0e 0x1f543ee84031876) (w 0x53c00b8b910ba6 0x1a9407b403d8fae 0x24cc233863307e2 0x5c5c885d30faa)) (q (w 0x1a056c7d7029e 0x2db420e83fd00b2 0x1660ea80d0800f 0x41400386990006) (w 0x2b40648191168a 0x5c5c885d3007a 0x1e243e8818b029e 0x5e2f587d70faa))) (q (q (w 0x38a01ec0550fb9 0x3bc08c81830a4e 0x100c27182cd09ca 0x5400b841b007a) (w 0x26201ec11f0a7e 0x1f740c584031242 0x411b40559722 0xba4345869b07e6)) (q (w 0x1a943828b6d07fa 0x65431a86950c66 0x23ac25084971242 0x17ac3ea87d10316) (w 0xadc38940998ba6 0xd840f081e90306 0x2d6c2fc8b16815b 0x249c33880ad138e)))) (q (q (q (w 0x2b63ea86350c5e 0x2d140568921032d 0xf45c880550132 0x5408f87dd002e) (w 0x1a00bc18b0a7e 0x17b400b4007820a 0x3740084017802a 0x17dc04e4011822e)) (q (w 0x1f3c008826505fe 0x12ba008c7af0fba 0xfdc0088063008a 0x118c28280ef07e2) (w 0x5408f80d9059e 0x460a780170a7e 0xf644685f702c5 0x2e443ee87cf1876))) (q (q (w 0x8dc1b186a0808b 0x23745aa85d3044e 0x54400f86710d56 0x13940c1875101ae) (w 0x445c88107008a 0x1f743c4853f002a 0x4c43d7811f0faa 0x14442af4011802e)) (q (w 0x181c2eb80c10926 0x17dc110887d01da 0x18cc0c1836706d6 0x6540718c7b136a) (w 0x1f743c487d1002a 0x4409887af0faa 0x5c29f80d90a0a 0x13a43a8401f823e)))))) (q (q (q (q (q (w 0x12ec03987cf1382 0x3d42d387330926 0x5429f801f01de 0x7e00b81310f5e) (w 0x31433681e10061 0x17dc110887d0d4a 0x31ec319818306d6 0x41c4e78ba701c6)) (q (w 0x4400f8b91008a 0x1f743ea87af0262 0x17b408f8017002a 0xb5a008c6ad002a) (w 0x100a00ac41b12d2 0x62c03c80110376 0xe62008c6ad0022 0x40a00bc315054a))) (q (q (w 0xdc008401f8122 0x1161f88b508063 0xbaa02ac54900bd 0x110c5fe406398e2) (w 0x14fc048c38301b2 0x1d2414e80e08133 0x318c5fe809b063e 0x41c499863305d6)) (q (w 0xd84070409d9722 0x26c18f873303d6 0x18cc2f687d718c6 0x2e440838933013a) (w 0xe0c3b8853f0132 0x106c27180128133 0x26601b80988027 0x41c5c8853f0161)))) (q (q (q (w 0xd34181409d81de 0x2405140ad8526 0x86c5158af300be 0x110c03b80d9015a) (w 0x2e42004c3831016 0x1ac4004809101ce 0x18d4317860f0caa 0x26449980950c66)) (q (w 0x1dc401b809d0a7e 0x11844f740918706 0xcf4140824e8133 0x28e0f58360813b) (w 0x266c319859d0f25 0xc7c0838a6d136e 0x151458c8368815b 0x31653f80c68183))) (q (q (w 0x18a063ca2b030d 0x13943a840e384a6 0x39e05187330352 0xc3416e80db0295) (w 0x86c1818301057a 0xab402f8a2b0082 0x3b622183f707ea 0x1aac30a86690011)) (q (w 0x854236844515c6 0x9c083818b1242 0x24400580a70706 0x262f680370a7e) (w 0x16c40cd834d0dd9 0x22081c09501ef 0x14fc405844300ee 0x30622180c08013))))) (q (q (q (q (w 0x4162218077085d 0x2394571410b8182 0x49c3d4844501da 0xdc61d8443020e) (w 0x2c05381a700ee 0x6e43898383004e 0x2440c587cf042e 0x3b6004853f17fa)) (q (w 0x3b415a8ba10209 0x6e4389853f17fa 0x2600480910f9e 0xab204ec09d01c1) (w 0x26bc071806309a6 0x62c5fe809d09ca 0x14fc048800b034e 0x42c5fe40098012))) (q (q (w 0x2629f83830012 0xdc309815318c5 0x2760fc80ba8123 0x25a40c38177079d) (w 0x329430940bb8836 0x2430940e38012 0x3b4111810281db 0x9c00580a7020e)) (q (w 0x40e2a6830681db 0x214088c14f059d 0x329208ac0ef0706 0xe0c30987711242) (w 0xd4408a80090316 0xb3a08ac5f1069e 0x3bc004818b0176 0x2161c180850be2)))) (q (q (q (w 0x184c490822301ed 0x241c180250316 0x2445c840bb8be2 0x18cc35280090176) (w 0x21608a8085032a 0x6341a7835101c5 0x9c00580a7020e 0x2461c18403010a)) (q (w 0xe0c20180ed0109 0xb6c1d240858122 0x88c04783030602 0x1f434e405180a2) (w 0x2e4429f804d180e 0x1f3c0c580ef020e 0x88c3ec80370fba 0x2143ea83830f5e))) (q (q (w 0x1440cc407d8012 0x24631c8669032a 0x1f643e7807d1129 0x1a54662407d810a) (w 0x1340a983c10d4e 0xdc3ee80090faa 0x1ebc00580a7020e 0x2143e7807d0706)) (q (w 0x95c5bd809e809b 0x65c31a86550526 0x14fc0888223180e 0x41c07a8b910e66) (w 0x243ea818b01de 0x21402683830f5e 0x96c00082c4809b 0x183c323865b0606))))))) (q (q (q (q (q (q (w 0xc4c18e86330c0a 0x239c49988a704d6 0x14fc1118c0716c2 0x1e243e8818b009a) (w 0xe0c3d780090faa 0x156c04280370fba 0x33c16d8606809b 0x31cc181830104d6)) (q (w 0x19a414982911156 0x54c35586150c72 0x41c29f8223180e 0x62c026800b014e) (w 0x243ea87890fa2 0x1f743e783830f5e 0x1365fe8085006e 0x12ec27e853f03d9))) (q (q (w 0x41c16485b31722 0x1f61c187af009a 0xfa456681d50e65 0x1f7403e822316c2) (w 0xe0c3ea87af006e 0x2e4203ec04d0012 0xe0c07780af002a 0x342042c04d0012)) (q (w 0x2416b83b1050a 0x1f42f880850bda 0x1394026409f809a 0x184c6278c44815f) (w 0x240ea84e302b2 0x1a540c5804d0bda 0x2e4408a81950c6a 0x1f42f88085013e)))) (q (q (q (w 0x174c04482648177 0x18cc35280bb18c6 0x27c5c88115032a 0x17c404280370012) (w 0x18c388408980fa 0xf04475890d0926 0x943a78b9102aa 0x2243de87c109ca)) (q (w 0x21402680090706 0x154a03ec07d0be2 0xb5c06182f1073e 0x1ccc61c8ae48113) (w 0x2e4401b80090faa 0x4540368194813f 0x9943b88b91013e 0x2245c88c630ba6))) (q (q (w 0x241c180850146 0x14fc01b807d009a 0x3540d4826480db 0x1c4a03ec06d015e) (w 0x248a042c7d504fa 0x2261a78351194a 0x321411181ab0eb5 0x724042808901ee)) (q (w 0x1f40ea8a15015e 0x41c004804d0316 0x1b4013800b014e 0x1fc13240098706) (w 0x13405180e70bda 0xa2a004c00900da 0xf04024404d88b2 0x1b61008bde8093))))) (q (q (q (q (w 0x17a03ec00b014d 0x2420a40858a9a 0xf3437c4009870a 0xe32044c5330bb2) (w 0x19d204fc00905f6 0x4c43e488a50ae6 0x1f74299800905f6 0xd3437b40a38446)) (q (w 0xa8411180a31142 0x28e45286711112 0x29e24e831903c5 0x184a057c0090d59) (w 0xc6429f89c70146 0x29c30940a3815e 0x1f40578403138e 0xf2051cc630146))) (q (q (w 0xc6417d801b0f9a 0xc04517894c807b 0x29e11188dd0d8a 0x2a6c07e836b0309) (w 0x19c435880d70732 0x36420d84ff014e 0xbec3c487df007a 0x49429f80af0632)) (q (w 0x3c068403d8c26 0x19c406b892d0306 0x36420d84ff014e 0x14fc18c82fb0012) (w 0xd1c4ac8376801f 0x226c20f853102c6 0x6c10a8a8b0092 0x17b43d58223001e)))) (q (q (q (w 0xbec29f8613007a 0x2bc18c80a3013e 0x117451b400f8806 0x3bc19d88d5007b) (w 0xc644588301057a 0x281c226404982c2 0x175c10c810108ca 0x1bc45d5848308fe)) (q (w 0x199c46e889d0d52 0xf43c540a38cca 0xaf407785ed0676 0x28c45883010092) (w 0x88c0b083050ba6 0x14fc30980d501a2 0x71c0e781cd033e 0x156c24e80af0632))) (q (q (w 0x3c03e81a7013e 0x1052007cc630806 0x2cca008c0090022 0x14c06587d9013a) (w 0xa44180834d003a 0x222411188a106ee 0xe6433886c511ba 0x14fc4e382a10632)) (q (w 0x3bc00a401d815e 0x237401c83010036 0x9940c180d70ce2 0x88c00e80a109ca) (w 0x14fc30980af0632 0x3c2ad82fb0012 0x9f402c401d8022 0x88c299887504ca)))))) (q (q (q (q (q (w 0x1f40078613138e 0x10ec38f4039803a 0xf614a829f1986 0x139413281bf01a9) (w 0x7401c80af0142 0x3e631800f0022 0x460438a5715ed 0x278a00ec06109b1)) (q (w 0x2142f240398ae2 0x27d2024c1df0132 0xaa029c39511c2 0x40c2cb402b892a) (w 0x3a02cc2f9031e 0xe4427c400f806e 0x3340fd834080c3 0x2b12042c443005a))) (q (q (w 0x3bc0878483077a 0x127466c89c6810f 0xc6420182fb0036 0x92417d8085015e) (w 0x2400780710a7e 0xb4c03d408598c6 0x151422e8a3f041e 0x110c03b8105024e)) (q (w 0x1c04030839680ef 0x212030c6710d62 0xbec007853f00ee 0x21603b80e080f7) (w 0x14fc17d800f00f6 0x86c298857a80f7 0x15ec1238a3e813f 0xcb2050c4430662)))) (q (q (q (w 0x52c0548935048a 0x21c47283008153 0xbec10d80a901de 0x2f8c47680868177) (w 0x15ec12885310296 0x73424e839d0176 0x28403e81a70886 0x314201831905f6)) (q (w 0x924057807b0016 0x3c29f800900e2 0x3c29f807718c6 0xbec29f808505f6) (w 0x152c021400f801e 0x3e01b800e8087 0xf5a01bc1df1785 0x74439440718ae2))) (q (q (w 0x69c3c180b3036e 0x1dc40078bfc80ef 0x240188414801f 0x241c5800e8013) (w 0x3e0f4822e8013 0x22018c0df01d1 0xe04004407b868a 0x21e1658008810b)) (q (w 0x22057c25f0011 0x115400440bb84c6 0x33e0ba80088187 0x22068c16b0011) (w 0x1ec12d40d586b6 0x36603d82c481af 0x2206fc3870011 0xd5400440e18712))))) (q (q (q (q (w 0x39e1ab800881c7 0x22074c3590011 0xde400440ed86a6 0x3f603d816481ef) (w 0x22081c07b0a11 0x27c400441058966 0x4465968008821f 0xdba08ac07b16e1)) (q (w 0x15f4004411980f6 0x47e03d8628823b 0x22090cbdd0011 0x1ec3034125984a) (w 0x4c65df80088257 0x22099c2bf0011 0x524004413988b6 0x4fe19a80088277))) (q (q (w 0x8a0a0c07b0341 0x64004402380f6 0x6603d80508013 0x1fd2028c07b0121) (w 0x2fa03dc5eb0632 0x106c14382ed065e 0x99c24e80888123 0x1df43bc878109aa)) (q (w 0x145423585ca8113 0xeac42140bf85da 0x5ec47c849d0f02 0xbc3f541438036) (w 0xe5a017c7f30f62 0x13943a787c706da 0x7c01141458f62 0x14cc43b401f820e)))) (q (q (q (w 0x1ee03d89428047 0x51e20d82c713c9 0x3bc59e84b90b4d 0xed409b8b6a8293) (w 0xb3c137814703da 0x4de25c84e30836 0x15020a3c3190171 0x18bc49386710b1a)) (q (w 0x108c3d8414b8c6a 0x6c5778b010eda 0x2ad418c8274829b 0x1f1c3c188450fea) (w 0x312461685e9188e 0x15c37f4155800a 0x2140aa405780b6 0x9b4567811482ab))) (q (q (w 0x9c4567814082af 0x21140838cb28283 0x17a43e3857f0f06 0x5660428005185a) (w 0x17a43fa807700d1 0x1de042815502b2 0x30b43fa81471891 0x55604a85e9000a)) (q (w 0x2fc42a78a5b1235 0x146168795020e 0x88c2c381310bd2 0x88c0428155012a) (w 0x1e0c2f4884508d2 0x55603b85e90b7e 0x1a405981e109a1 0x1fe04285e900fe)))))))) (q (q (q (q (q (q (q (w 0x2b9a059c07702aa 0xabc10e41558426 0x216426881df006e 0x17a405c8147062e) (w 0x1fd404a8005185a 0xde02380850bd2 0x30b40aa810704e5 0x88c01b8587000a)) (q (w 0x11a405985e9108a 0x17a43e385e90f06 0x121201bc07700fe 0x55c5ad403f807e) (w 0x5e15080170466 0x11e0fa81130f19 0x175c2ea84a10585 0x22942cd82c110a2))) (q (q (w 0x21f40838aed10f6 0x29b431786710c66 0x17a404287f480ef 0x2174200805680ff) (w 0x18f41eb86d90282 0x2d6c147830f04da 0x19c441c857f114a 0x17a462389270caa)) (q (w 0x7dc31a862f0472 0x15e1c7810714da 0x1fc02b80050035 0x15e2ad851b0b9a) (w 0x2ce2658215160d 0x332c20c80390b15 0x1d2201cc2a30856 0x18c0ea8493015a)))) (q (q (q (w 0x1fd405980390e52 0x312449386950d62 0x18d431785e9188e 0x1400d810714da) (w 0x1da01cc03700ae 0x31243d588190632 0x15c01c85e9000a 0x1e0a01cc0370a36)) (q (w 0xdc01c80298052 0x15e2f487f48073 0x41c2f4808b0269 0x21402b80050036) (w 0x128416082c280af 0x1d4576887b051a 0x7dc3198c490632 0x1400d810714da))) (q (q (w 0x1fc02b85850a36 0xdc0148039006e 0x161c01b8029012a 0xa624a8060800b) (w 0x1606f80050b7d 0xa5c14d80eb01f5 0x19c435880378062 0x24cc47481528073)) (q (w 0x3241e0800680af 0x143c55d8832800f 0x75439440618a1a 0x75439340638e92) (w 0x18c03440758e8e 0x6dc1c780050bd2 0x16002807f0366 0x1de05780f701a9))))) (q (q (q (q (w 0x1600285e90f05 0x1203fc3c1007d 0x4e4091400581c2 0x662045c443019a) (w 0x1aac31c801f1776 0x2b1410d83bd0906 0x1422182490b32 0xb4045401f8036)) (q (w 0x1ec464e87ea8117 0x331a056c7350eda 0x158c0ae40af8542 0x2ba059c7e50e6a) (w 0x18bc01c40c9967a 0x214c3e08a6d10f6 0x208c3a188330f46 0x2cf400d80c90ca2))) (q (q (w 0x249c03883de8193 0x7cc12b826d05c2 0x2d845ca88c10c6a 0x146c00280951266) (w 0x32464180718542 0x2cf400d82490166 0x3360ad80050116 0x17340668be90959)) (q (w 0x336002808b0886 0x56c00d80c90165 0x24cc04d86328167 0x1412487b10fe6) (w 0x342a3850a8193 0x4c423680210766 0x11143f1400d8886 0x17400f80b3001a)))) (q (q (q (w 0x9240ad80cd1726 0x140458b3d0036 0x19c2a48230801b 0x2f400fc04306d2) (w 0x1f02010c0050886 0x18cc15088510136 0x1404a893310f6 0x10e00282490192)) (q (w 0x151c24c808704fd 0x285c060850b00be 0x2e4c03c80430262 0x22c59e800d0042) (w 0x2b5a006c0050886 0x19ec04a88db04f6 0x1b943b94021914a 0x229433c88c70042))) (q (q (w 0x240ad800d015a 0x16ac39a4021800a 0x243b687e50f62 0x130c56b405d800a) (w 0x19e4998b610c5e 0x106c2d382111389 0xa84002806701de 0x19e0028009012a)) (q (w 0x21e39683170ed1 0x34010805d00ce 0x1834018402182b6 0x315445386b104d6) (w 0xc4407a82230c5e 0x1fac05688b90636 0x1f943d8873515de 0x56c3b6878d0fce)))))) (q (q (q (q (q (w 0x20ac01b884480bb 0x239c56b82230e7e 0x1ac4338809510f6 0x1f1a033c9330c5e) (w 0x1ee43db8731006e 0x19c4358809700ce 0x24cc31a862f0caa 0x1caa01bc09510f6)) (q (w 0xb3c24980d11382 0x3d439d87490b4e 0x1401280ef000a 0x1643884067806e) (w 0xe202cc295053e 0x22e471830111ba 0xaf405384ff04dd 0xe446e82fd0836))) (q (q (w 0x1e0c3ba8765000a 0x23416f40398446 0x222446382910062 0xe41cc86710cf2) (w 0x88c04580f301f2 0x1dcc3b487790f06 0x19c3b287750e5a 0x95c5bd805e8063)) (q (w 0x88c20d88a7058e 0xc3400283170e7e 0x2545488005004a 0x20c0748b7a8073) (w 0x3bc033c41b059e 0xe6c04380050072 0x1401080311522 0x86006805d02b6)))) (q (q (q (w 0x1de43c182230115 0x1dd439687730ed2 0x1cfa018c0370eca 0x1a94307831700fe) (w 0x2ac3de403792c6 0x18cc01b87b70e62 0x2cf401880871266 0x56c02e80210036)) (q (w 0x406b4021801a 0x18f4181864b0256 0x18cc453826b0c1e 0xc443b3822318aa) (w 0x1fac056831b0276 0x1f9c3d8873515de 0x6002876d0f1a 0x1f1c272899d0e9d))) (q (q (w 0xcac0f2803c8063 0x239c6478223190a 0x18bc33883950062 0x24cc0578b6310f6) (w 0x945a34031812a 0x400280310276 0xc62ad800d0042 0x19c44ce84e50e95)) (q (w 0xe63c1830111ba 0xe407780151679 0xc43b487790446 0x340108001000a) (w 0x67439c40158ab6 0x162018c317006e 0x51415087c109c2 0x18cc31786710062))))) (q (q (q (q (w 0x140a48a911266 0x3400080151522 0x5404380210ab6 0x84006855b0002) (w 0x606f802100f2 0x1012006c08d0139 0xaf41d640158002 0x2540be806b0476)) (q (w 0x460280150002 0x46a000c0e101be 0x118402a4015800a 0x8600285e30bca) (w 0xc63bc8283103d 0x2112000c0850001 0x101c3d4403786e2 0x426083ed05c6))) (q (q (w 0x7c0028443017a 0x1422180df017a 0xb408880c2803f 0x14221841b04de) (w 0x18ec44a88fe805b 0xe600282490086 0x23e43e082a113d1 0x1ec43a787b70f8e)) (q (w 0x141248039020e 0x42a01cc02d0036 0x19645e2403d800a 0x28545b3858f1236) (w 0x36c29880a903ba 0xf24515848b0436 0xfdc1fa806d00be 0xe4093845d0f52)))) (q (q (q (w 0x314235803d0142 0x110c00f802d0036 0x400280df0492 0x2d444a866e8073) (w 0x24088805581de 0x130420d85a702ce 0x1760028001040a 0x1df40d6886b1299)) (q (w 0x1b608386d715ea 0x2d6441182a11235 0x20e3b987e515ae 0x20fc53688791299) (w 0x21e3be86511832 0x22540d684d51195 0x8641878be48117 0x21c04bc0b91236))) (q (q (w 0x19443d18c8f1066 0x20c045877d0fde 0x234598408b800a 0x1df426a809d0542) (w 0x424036876d0ee6 0x1408386d70202 0x17400d855b0116 0xc2c3e0406d8072)) (q (w 0x1e143dc87b10f6e 0x842036c06d0ed2 0x22e577814d088a 0x179429886b91265) (w 0x22c1508cc7061a 0x2cac365409b8072 0x14c401985e4814f 0x1db43bc80a7045a))))))) (q (q (q (q (q (q (w 0x17400d80830136 0x345d540338072 0x135415080a71662 0x404084876d0ee6) (w 0x1401981070dae 0x17400d80390ab6 0x21c0838096801b 0x19443d18c8f1066)) (q (w 0xce002877d0fde 0x17400d855b001a 0x1b427481df0072 0x13c13d400d8002) (w 0x1ec43db87c11776 0x343b487850f72 0x9e4074856a801b 0x40ef84cf081a))) (q (q (w 0x59c088810c809f 0x1400082050836 0x1b34307803e80bb 0x29b402886330d56) (w 0x1457787eb1602 0xa44ce406d820e 0x21143ad832b09ee 0x19c4358807f1056)) (q (w 0x18bc30786a512c6 0xefc49981f70c66 0x17400d8107012a 0x32140908b428053) (w 0xcfc5b188e70446 0x142748049061a 0x17400d81070002 0x1a7c1ea812c810f)))) (q (q (q (w 0x1aac2118483198a 0x1441e0804b0d32 0x20a440f8b5906da 0xa440d87970eae) (w 0x14083806d010e 0x6c2e680010252 0x241c27c402980ba 0x241414a8c6d083e)) (q (w 0x1ac4362801c8097 0x107c17c84f908c2 0x12c50a8b1b18da 0x1400085ad06da) (w 0x1c3421481d88097 0x1dc0908575142a 0x13a4024833f15ee 0x88c025874b01a2))) (q (q (w 0x2bd43c187730ef2 0x142d680290eda 0x17400d800d0002 0xa3a014c03901be) (w 0x1aac05b86150102 0xec078817b027a 0x29642ed84450826 0x16444ca8afd052a)) (q (w 0x3b40fe8c9f0b2a 0x95c05d80e301d2 0x2dec08e8105009e 0x77c50b857907ea) (w 0x6c00280010926 0x267201dc0df00ba 0x1184186801d10d6 0x7600280010132))))) (q (q (q (q (w 0x2c8417c835f1545 0x12c0e287108097 0xdb400e8059072e 0x7600280010b5a) (w 0x4842ba80ff0e21 0x12419f8aa300ee 0x743a780d109d2 0x1ef43e38bbb0782)) (q (w 0xa43b487b10f6e 0x17400d803b0b5a 0x400280df001a 0x144402a400d8072) (w 0x106c08880010b4e 0x13dc5ac401d800a 0x18e446381ad032e 0x253436686cb0cf6))) (q (q (w 0x13fc08b8491077a 0x26540a780910abe 0x74249807309d2 0x2406e81110062) (w 0x3400080050836 0x2d345b0401d8072 0xa61508cc70632 0x6c08380830116)) (q (w 0xc404487728063 0x156c00e801b0066 0x6a00ec00d0072 0x2eec150867d044a) (w 0x943e287c10f7a 0x1400e87b10f6e 0x19a00ec00d0072 0x157c2888117096a)))) (q (q (q (w 0x1420d80dd0222 0x15c3f540258002 0x64c2eb40318fe6 0x12741258be3198e) (w 0x7dc1df88430632 0x24cc319887d012a 0xac241404b820e 0x88c1e0822d11ce)) (q (w 0x111410184210096 0x18cc35289630286 0x6c08380951266 0x6c08385850062) (w 0xe4006801d004a 0x23fc56b88e68057 0x9400d81070056 0xae01c800d003a))) (q (q (w 0x1e043c1806502e5 0x6c01582670ee6 0xe4006801d004a 0x1c1c00381968057) (w 0x1c6435d86b10c72 0x1f143de8bbb00ae 0xac3b487850f6e 0xe42ad80250036)) (q (w 0x3606f801d001a 0x273a00ec26d13ed 0x18bc46e80198032 0x492015c107000a) (w 0x23f400c403187ee 0x1432986570c1e 0xdac1934019820e 0x230443d821f06ce)))))) (q (q (q (q (q (w 0xe600081291236 0x1ec2025c3bd03dd 0x7c02e801b00da 0x7545b38624809f) (w 0x12202ac00d0002 0x229c186825716f6 0x88c02a8a150172 0x7c0028107006a)) (q (w 0xd6006800103aa 0x1e34c8007056d 0xa7c001836d0072 0x1ef4388898f0e9e) (w 0x1e143dc87c709ca 0x17342ad804f006a 0x3400081d5003e 0x1fa01ac05d0036))) (q (q (w 0x1b34355893311de 0xe6002810700a2 0xa401940498036 0x27c56f4029820e) (w 0x1438a8b6707b2 0x195400081d50fde 0x2bbc4998635124e 0xb400d87b1020e)) (q (w 0x18ea027c00d007a 0x41c021831900e2 0x8345734043806a 0x251410d82571566) (w 0x1d3c150836d120a 0x1f1c27287c11776 0x6c01e804f0086 0x340028443005a)))) (q (q (q (w 0x75464a402d806a 0x88c00087ef0a66 0x4aa021c7b10fd6 0x8e4189829901a6) (w 0x29b405c8c55064a 0x6c0a68715020e 0x2bbc021802503aa 0x1e340068001000a)) (q (w 0x88c01a87f30fce 0x963d8802d0fd6 0x106c02681110abd 0x400285570976) (w 0x246c14f80748087 0x28542948223028e 0x41c01481e103aa 0x1722014c0010252))) (q (q (w 0x7543888003000e 0x1ef45dd874f06da 0x1e143dc87c709ca 0x10c00d80010052) (w 0x342ad802d004a 0xc645a64003806a 0xdb40f0874a800f 0x285413e89050efa)) (q (w 0x1c3414f82230002 0x1740ea801b004b 0x9243bc87690002 0xa840114029800a) (w 0x94007803307a6 0x99c3c080430036 0x156c00087830052 0x1de4111876d001a))))) (q (q (q (q (w 0xc3b480050492 0x36c054400381be 0xc423580c7024e 0x28406284430002) (w 0xd2400581a7000a 0x3601e8003003e 0x3e3528963007d 0x29c434c86930cd2)) (q (w 0x1f40058aef1602 0x1f408380e50fca 0x2e0018027001a 0x1415985ad15f1) (w 0x294090803b0002 0xc32783490016 0xfc44dc400b801a 0xa4c5a98bab04ae))) (q (q (w 0x1a9c30a8695113a 0x1f40178aef0d56 0x2c00180270446 0xc3f2800d01ca) (w 0x194c307800e8017 0x1f45ac83c10522 0x9c03e81070542 0x39400581bb15ae)) (q (w 0x2072007c003001a 0x400282b30b5a 0x3c05281210076 0x2c0dd864f0692) (w 0x47a007c003001a 0x120c242805b092e 0xf045a988ab0526 0x1a5447e86a916b2)))) (q (q (q (w 0x2d5433286670caa 0x2b5c007857711fe 0x2c0dd800d01ca 0x141a48179020e) (w 0x2e001807d004e 0x1044958bad15ed 0x3442d4807700be 0x1400084e903be)) (q (w 0x1a545b984de801b 0xc0c3688665088a 0x1dc5f5800c801f 0x88c000800f057a) (w 0x92457a80d10ef2 0x185408a400d800a 0x9a45d5864d0d9a 0x404008809d0556))) (q (q (w 0x234049800d01de 0x8fc26a82a11662 0x1d9403e81a70ab6 0x9243bc82230eda) (w 0xd2427481df004e 0x3600080050006 0x48415985ad15ed 0x427481df001a)) (q (w 0xc32780050692 0x2eaa006c00b0ee6 0x141c37884ff0d8a 0x4ac08182d90bae) (w 0x88c0028291052e 0x13fc21b400f857a 0x5ec5d585b5088a 0x21f435289630bae))))))))) (q (q (q (q (q (w 0x16dc2eb4011800a 0x197c36280d90de2 0x1404e82ab1756 0x7c046800e803f) (w 0x32c08480110ca6 0x14e44588301057a 0x156c57a889b0146 0x1db43ba876500d2)) (q (w 0x1412487790446 0x15dc24e8267004e 0x1dcc001807d001a 0xd2406f84e50016) (w 0x2e20280038006 0x3bc08382cf0035 0x106c1418008801b 0xc3c00e4009800a))) (q (q (w 0x2bb44608b950296 0x254213893303ee 0xaf40838ccd0936 0x3e42382a100d6) (w 0x3a008c9550731 0x2400d851b0b9a 0x26540ef400980de 0x115c22f80e713c2)) (q (w 0x98403580050002 0x211a004c009001f 0x344006806f112a 0x260078009000a) (w 0x1b4c087840709dd 0x2f400082050836 0x462007c13f000a 0x9642f589cf02a2)))) (q (q (q (w 0x5c47e8b5b0746 0x18433880471142 0x23c01580190cce 0x14448d83030dce) (w 0xc3c007801b020e 0x88c15086f7062a 0x1ac01b8847057a 0x760048505000a)) (q (w 0x1304257804b08c5 0x46200fc0050002 0x5c5ad82590bd6 0x18433880471142) (w 0xc54187802b0032 0xa8437b891b0dce 0x211c15e822300a2 0x6c002806b006e))) (q (q (w 0x5e4068800d003e 0x360048005003a 0x265445a822b0e1d 0x106c257800f01fa) (w 0x141400082050982 0xe401b400f800a 0x24006800f0036 0x5f2004c0030016)) (q (w 0x3012004c0090006 0x26004800b8006 0xc6415e82a10021 0x36097806b108e) (w 0x14ac1de80450a01 0x1a54181821b0a5a 0x24cc31986350c1e 0x1b4c067822b057a))))) (q (q (q (q (w 0x405880ef022e 0x3e09f806b000a 0xb5400bc07b025d 0x1ac15e800f0036) (w 0xc0be80030012 0x664798932801f 0x25400c80071335 0x1bc02b8036800f)) (q (w 0x6c0be8107025e 0xc2828005017e 0x37c0058009001e 0x2400188108013) (w 0x1a004c003180a 0x138c0104007820e 0x9dc5b38011061a 0x75400d827f020e))) (q (q (w 0x426680131502 0x245a005c005057a 0x2d8c0f080630bd6 0x6c0838053001a) (w 0x4a40058017002a 0xaf409980090002 0xc202817d00d6 0x1b4c06781368017)) (q (w 0x141409f8001040a 0xdc0048049000a 0x6001817d0016 0x405f80070035) (w 0x5f4202800b0a0a 0xc03582bd000a 0x2403c8003180a 0x4280e101be)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569788 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4095,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z3318⟩,⟨Z300,(R u82 Z1115 82),(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨Z528,(R (R Z1366 u31 31) u59 59),Z2513,Z3873⟩,⟨Z711,(R u127 (R u95 Z1583 95) 127),(R Z2804 u126 126),Z3979⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R u39 Z2013 39),Z3434⟩,⟨Z353,(R u23 Z1191 23),Z2231,Z3706⟩,⟨Z558,Z1406,(R (R Z2616 u55 55) u59 59),Z3913⟩,⟨(R u95 Z762 95),(R Z1658 u128 128),(R u61 Z2931 61),Z4008⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,(R u18 Z985 18),(R Z2061 u103 103),Z3493⟩,⟨Z406,Z1239,Z2259,Z3773⟩,⟨Z607,Z1441,Z2673,Z3935⟩,⟨Z790,(R u39 Z1763 39),Z2995,Z4046⟩⟩,⟨⟨(R u65 Z231 65),Z1059,Z2117,Z3572⟩,⟨(R u65 Z452 65),(R u18 Z1299 18),(R u110 (R u109 Z2356 109) 110),Z3829⟩,⟨(R u109 Z648 109),Z1504,Z2733,Z3958⟩,⟨Z816,(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z902 82),(R u98 Z1937 98),Z3325⟩,⟨(R u23 Z314 23),Z1126,(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨Z532,(R u95 Z1372 95),(R Z2539 u97 97),Z3895⟩,⟨Z718,(R u127 (R u95 Z1595 95) 127),(R (R Z2881 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z941,(R u39 Z2020 39),Z3449⟩,⟨Z378,Z1222,Z2240,Z3722⟩,⟨Z565,Z1423,(R (R Z2641 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),Z2958,Z4012⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4159,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),Z2068,Z3517⟩,⟨(R u1 Z417 1),Z1267,Z2266,Z3789⟩,⟨Z615,(R u61 Z1456 61),Z2681,(R Z3939 u126 126)⟩,⟨Z794,Z1782,(R Z3016 u126 126),Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1076,(R u34 Z2132 34),Z3579⟩,⟨Z498,(R u18 Z1306 18),(R u110 (R u109 Z2364 109) 110),Z3842⟩,⟨(R u109 Z653 109),Z1514,(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨Z821,(R u98 Z1839 98),(R u63 (R u61 Z3125 61) 63),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4119,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z909 82),(R u110 (R u98 Z1948 98) 110),Z3335⟩,⟨(R u39 Z318 39),(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z544,Z1397,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z735,Z1617,(R (R Z2906 u119 119) u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z964 u87 87),Z2052,Z3462⟩,⟨Z389,Z1226,Z2250,Z3758⟩,⟨Z590,Z1430,Z2647,Z3923⟩,⟨Z782,(R u98 Z1735 98),(R Z2963 u125 125),Z4035⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4163,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),Z2093,Z3536⟩,⟨(R u1 Z424 1),Z1280,Z2270,Z3794⟩,⟨Z619,(R u61 Z1467 61),Z2692,Z3945⟩,⟨Z804,Z1799,Z3091,Z4057⟩⟩,⟨⟨Z249,(R u18 Z1083 18),(R u98 Z2152 98),Z3614⟩,⟨Z513,(R u82 Z1328 82),Z2435,Z3858⟩,⟨(R u109 Z660 109),Z1527,Z2753,Z3970⟩,⟨Z826,Z1852,(R u63 (R u61 Z3137 61) 63),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4123 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3357⟩,⟨Z331,(R u23 Z1185 23),Z2227,Z3688⟩,⟨Z548,Z1401,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2912,Z4000⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4151 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z981 18),Z2056,Z3467⟩,⟨Z402,(R Z1230 u87 87),Z2255,Z3763⟩,⟨Z599,Z1437,Z2656,Z3929⟩,⟨Z786,(R u98 Z1740 98),Z2981,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4167 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1027 23),(R u109 Z2103 109),Z3543⟩,⟨(R u65 Z446 65),Z1288,(R u110 (R u109 Z2309 109) 110),Z3813⟩,⟨Z632,(R u95 Z1487 95),Z2699,Z3954⟩,⟨Z812,(R u34 Z1813 34),(R (R Z3096 u59 59) u64 64),Z4061⟩⟩,⟨⟨Z281,(R u82 Z1103 82),(R u110 (R u98 Z2161 98) 110),Z3618⟩,⟨Z520,Z1337,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3863⟩,⟨Z671,Z1534,Z2782,Z3975⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u97 97) u103 103),(R u61 Z3186 61),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4097,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z890 18),(R u34 Z1918 34),Z3319⟩,⟨(R u23 Z308 23),(R u82 Z1119 82),(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨Z529,(R (R Z1367 u31 31) u59 59),Z2525,Z3874⟩,⟨Z714,(R u127 (R u95 Z1586 95) 127),(R Z2805 u126 126),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z935 23),(R u39 Z2014 39),Z3439⟩,⟨Z362,(R u23 Z1192 23),Z2233,Z3716⟩,⟨Z559,Z1407,(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1663 1) 34),Z2932,Z4009⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,(R u82 Z997 82),(R Z2062 u103 103),Z3495⟩,⟨(R u1 Z411 1),Z1247,Z2261,Z3774⟩,⟨Z612,Z1442,Z2678,Z3936⟩,⟨Z791,Z1770,Z3001,Z4047⟩⟩,⟨⟨(R u65 Z232 65),Z1069,(R u34 Z2119 34),Z3575⟩,⟨Z455,(R u18 Z1302 18),(R u110 (R u109 Z2357 109) 110),Z3830⟩,⟨Z650,Z1510,Z2736,(R Z3960 u126 126)⟩,⟨Z817,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z903 82),(R u110 (R u98 Z1942 98) 110),Z3327⟩,⟨(R u39 Z315 39),(R u23 Z1135 23),(R Z2218 u111 111),Z3661⟩,⟨Z539,(R u95 Z1379 95),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z724,(R u127 (R u95 Z1598 95) 127),(R (R Z2883 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z952,(R u39 Z2021 39),Z3452⟩,⟨Z380,Z1223,Z2241,Z3724⟩,⟨Z572,Z1424,(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨Z779,(R u34 Z1720 34),(R (R Z2959 u123 123) u125 125),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R u82 Z1007 82),Z2080,Z3521⟩,⟨(R u1 Z420 1),Z1268,Z2267,Z3791⟩,⟨Z616,(R u61 Z1457 61),Z2682,Z3940⟩,⟨Z795,Z1792,(R Z3017 u126 126),Z4051⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1077 18),(R u98 Z2145 98),Z3582⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),(R u110 Z2368 110),Z3847⟩,⟨(R u109 Z654 109),Z1515,(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨Z822,(R u98 Z1840 98),(R u63 (R u61 Z3126 61) 63),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),(R u110 (R u98 Z1949 98) 110),Z3337⟩,⟨(R u39 (R u23 Z319 23) 39),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2223,Z3683⟩,⟨Z545,Z1398,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R Z745 u31 31),(R (R Z1628 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,Z970,Z2053,Z3463⟩,⟨Z395,Z1227,Z2252,Z3760⟩,⟨Z593,Z1432,Z2652,Z3924⟩,⟨Z783,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4036⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4164 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),(R u109 Z2096 109),Z3539⟩,⟨(R u1 Z426 1),Z1282,Z2273,Z3795⟩,⟨Z620,(R u95 Z1475 95),Z2693,Z3946⟩,⟨Z805,(R u34 Z1802 34),(R (R Z3092 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z262,(R u18 Z1087 18),(R u110 (R u98 Z2154 98) 110),Z3615⟩,⟨Z515,(R u82 Z1329 82),Z2453,Z3860⟩,⟨(R u109 Z663 109),Z1528,Z2767,Z3972⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1877 u45 45),(R u63 (R u61 Z3139 61) 63),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3395⟩,⟨(R (R Z350 u87 87) u103 103),(R u23 Z1187 23),Z2228,Z3697⟩,⟨Z551,Z1402,Z2594,Z3909⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1637 95),(R u61 Z2919 61),Z4005⟩⟩,⟨⟨⟨Z172,(R Z4152 u126 126),Z172,Z172⟩,(R u18 Z982 18),Z2057,Z3488⟩,⟨Z403,(R Z1231 u87 87),Z2256,Z3764⟩,⟨Z601,Z1438,Z2665,Z3931⟩,⟨Z787,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4043⟩⟩,⟨⟨(R u1 Z213 1),Z1048,Z2106,Z3553⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R u110 (R u109 Z2311 109) 110),Z3823⟩,⟨(R Z643 u45 45),(R Z1498 u125 125),Z2700,Z3955⟩,⟨Z813,(R u98 Z1826 98),Z3111,Z4062⟩⟩,⟨⟨Z282,(R u82 Z1107 82),Z2170,Z3619⟩,⟨Z522,Z1341,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨(R Z694 u46 46),Z1538,Z2783,Z3976⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3195,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3321⟩,⟨(R u39 Z309 39),(R u82 Z1120 82),(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨Z530,(R u95 Z1368 95),(R Z2537 u97 97),Z3875⟩,⟨(R u110 Z715 110),(R u127 (R u95 Z1589 95) 127),Z2859,Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z936 23),(R u39 Z2016 39),Z3441⟩,⟨Z374,Z1200,Z2235,Z3719⟩,⟨Z562,Z1413,(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),Z2947,Z4010⟩⟩,⟨⟨⟨Z187,(R Z4157 u126 126),Z187,Z187⟩,(R u82 Z998 82),Z2064,Z3496⟩,⟨(R u1 Z414 1),Z1260,Z2262,Z3784⟩,⟨Z613,Z1447,Z2679,Z3937⟩,⟨Z792,Z1780,Z3007,Z4048⟩⟩,⟨⟨(R u65 Z233 65),(R Z1070 u87 87),(R u34 Z2125 34),Z3577⟩,⟨Z486,(R u18 Z1303 18),(R u110 (R u109 Z2359 109) 110),Z3831⟩,⟨(R u109 Z651 109),Z1512,Z2745,Z3961⟩,⟨Z818,(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z906 82),(R u98 Z1943 98),Z3328⟩,⟨(R u39 (R u23 Z316 23) 39),(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3665⟩,⟨Z542,Z1394,(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨Z726,(R u95 (R Z1600 u87 87) 95),(R (R Z2884 u55 55) u64 64),Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z953,Z2031,Z3458⟩,⟨Z382,Z1224,Z2242,Z3730⟩,⟨Z586,Z1426,(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨Z780,(R u34 Z1723 34),(R (R Z2960 u123 123) u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4161 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1008 82),(R Z2089 u45 45),Z3524⟩,⟨(R u1 Z421 1),Z1274,Z2268,Z3792⟩,⟨Z617,(R u61 Z1465 61),Z2690,Z3942⟩,⟨Z796,(R (R Z1794 u97 97) u103 103),Z3071,Z4054⟩⟩,⟨⟨Z244,(R u18 Z1081 18),(R u110 (R u98 Z2148 98) 110),Z3602⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u110 Z2370 110),Z3849⟩,⟨(R u109 Z657 109),Z1516,(R Z2751 u125 125),Z3966⟩,⟨Z823,(R u98 Z1841 98),(R u63 (R u61 Z3128 61) 63),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4121,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z912 82),(R u98 Z1950 98),Z3339⟩,⟨(R u39 (R u23 Z320 23) 39),Z1182,Z2224,Z3684⟩,⟨Z546,Z1399,(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R u18 Z971 18),Z2054,Z3464⟩,⟨Z400,Z1228,Z2253,Z3761⟩,⟨Z594,Z1433,Z2654,Z3925⟩,⟨Z784,(R u98 Z1737 98),Z2965,Z4039⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,(R u109 Z2097 109),Z3540⟩,⟨(R u65 Z434 65),Z1285,Z2275,Z3799⟩,⟨Z621,(R u95 Z1484 95),Z2696,Z3950⟩,⟨Z808,(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z275,(R u18 Z1088 18),(R u98 Z2157 98),Z3616⟩,⟨Z518,(R u82 Z1331 82),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3861⟩,⟨(R u109 Z664 109),Z1529,Z2768,Z3973⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1886 109),(R u61 Z3182 61),(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z922 23),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3397⟩,⟨(R (R Z351 u87 87) u103 103),(R u23 Z1189 23),Z2229,Z3703⟩,⟨Z554,Z1403,Z2604,Z3911⟩,⟨Z751,(R u95 Z1638 95),Z2922,Z4006⟩⟩,⟨⟨⟨Z174,Z4153,Z174,Z174⟩,(R u18 Z983 18),(R Z2059 u103 103),Z3489⟩,⟨Z404,Z1235,Z2257,Z3765⟩,⟨Z604,Z1439,Z2670,Z3933⟩,⟨Z788,Z1746,Z2990,Z4044⟩⟩,⟨⟨(R u65 Z226 65),Z1057,(R u109 Z2109 109),Z3559⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),(R u109 Z2320 109),Z3826⟩,⟨Z645,Z1500,(R u61 Z2709 61),Z3956⟩,⟨Z814,(R u98 Z1827 98),Z3112,Z4063⟩⟩,⟨⟨Z287,(R u82 Z1109 82),Z2174,Z3620⟩,⟨Z524,(R (R Z1363 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3866⟩,⟨(R Z695 u46 46),Z1540,Z2789,Z3977⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),(R (R Z3203 u46 46) u64 64),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4101 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),(R u110 (R u98 Z1936 98) 110),Z3324⟩,⟨(R u39 (R u23 Z310 23) 39),(R u82 Z1121 82),Z2211,Z3641⟩,⟨Z531,Z1370,(R Z2538 u97 97),Z3881⟩,⟨(R u110 Z716 110),(R u127 (R u95 Z1592 95) 127),(R (R Z2880 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,Z937,(R u39 Z2019 39),Z3445⟩,⟨Z377,Z1202,Z2236,Z3721⟩,⟨Z564,Z1418,Z2623,Z3916⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),Z2948,Z4011⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4158,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z999 82),Z2067,Z3498⟩,⟨(R u1 Z415 1),Z1265,Z2265,Z3787⟩,⟨Z614,(R u61 Z1454 61),Z2680,Z3938⟩,⟨Z793,Z1781,(R Z3012 u126 126),(R Z4049 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1072 u87 87),(R u34 Z2131 34),Z3578⟩,⟨Z497,(R u18 Z1305 18),(R u110 (R u109 Z2362 109) 110),Z3832⟩,⟨Z652,Z1513,(R (R Z2747 u119 119) u125 125),Z3962⟩,⟨Z820,(R u98 Z1838 98),(R Z3123 u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),(R u98 Z1944 98),Z3333⟩,⟨(R u23 Z317 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z543,Z1395,(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨Z729,Z1606,Z2898,Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,Z963,Z2051,Z3460⟩,⟨Z385,Z1225,Z2249,Z3756⟩,⟨Z588,Z1429,(R (R Z2646 u119 119) u123 123),Z3921⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4162,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1009 82),(R u109 Z2091 109),Z3525⟩,⟨(R u1 Z423 1),Z1277,Z2269,Z3793⟩,⟨Z618,(R u61 Z1466 61),Z2691,Z3944⟩,⟨Z797,(R (R Z1795 u97 97) u103 103),Z3087,Z4056⟩⟩,⟨⟨Z247,(R u18 Z1082 18),(R u98 Z2151 98),Z3613⟩,⟨Z512,(R u82 Z1325 82),(R (R u110 Z2381 110) u126 126),Z3854⟩,⟨(R u109 Z659 109),Z1525,(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨Z824,Z1850,(R u63 (R u61 Z3135 61) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R u82 Z914 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3352⟩,⟨Z328,(R u23 Z1184 23),Z2226,Z3686⟩,⟨Z547,Z1400,(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4148,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z972 18),Z2055,Z3465⟩,⟨Z401,(R Z1229 u87 87),Z2254,Z3762⟩,⟨Z597,Z1436,Z2655,Z3926⟩,⟨Z785,(R u98 Z1739 98),Z2978,Z4041⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4166 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,(R u109 Z2102 109),Z3542⟩,⟨(R u65 Z443 65),Z1287,(R u110 (R u109 Z2307 109) 110),Z3800⟩,⟨Z630,(R u95 Z1485 95),Z2697,Z3952⟩,⟨Z810,(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),Z4060⟩⟩,⟨⟨Z276,(R u18 Z1093 18),(R u110 (R u98 Z2160 98) 110),Z3617⟩,⟨Z519,(R u82 Z1332 82),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3862⟩,⟨Z665,Z1532,Z2778,Z3974⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1898 109),(R u61 Z3184 61),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z924 23),Z2011,Z3399⟩,⟨(R (R Z352 u87 87) u103 103),(R u23 Z1190 23),Z2230,Z3704⟩,⟨Z556,Z1404,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨(R u95 Z756 95),(R u95 Z1640 95),(R u61 Z2930 61),Z4007⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,(R u18 Z984 18),(R Z2060 u103 103),Z3491⟩,⟨Z405,Z1236,Z2258,Z3771⟩,⟨Z605,Z1440,Z2671,Z3934⟩,⟨Z789,(R u39 Z1751 39),Z2994,Z4045⟩⟩,⟨⟨(R u65 Z227 65),Z1058,(R Z2114 u97 97),Z3560⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3828⟩,⟨Z646,Z1503,Z2732,Z3957⟩,⟨Z815,(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R Z4064 u126 126)⟩⟩,⟨⟨Z288,(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),Z2488,Z3868⟩,⟨Z702,(R Z1548 u126 126),Z2795,Z3978⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3317,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
