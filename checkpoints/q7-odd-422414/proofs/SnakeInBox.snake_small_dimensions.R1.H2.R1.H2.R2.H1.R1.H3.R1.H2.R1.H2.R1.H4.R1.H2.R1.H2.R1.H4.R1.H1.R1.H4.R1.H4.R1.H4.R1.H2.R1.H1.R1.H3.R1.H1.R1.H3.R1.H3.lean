import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 63225610002451) (lf 127558852821190) (lf 17314234374)) (node (lf 17044108140563) (lf 4094124085) (lf 3490077) (lf 17044108140563)) (node (lf 8117288054694580748428) (lf 15772377291) (lf 3309929) (lf 8117288054694580748428)) (node (lf 7046897705) (lf 1777753) (lf 1425454) (lf 7046897705))) (node (node (lf 1663119) (lf 12416622771) (lf 129758144512170) (lf 1663119)) (node (lf 100066162573463) (lf 1548473) (lf 3309867) (lf 100066162573463)) (node (lf 720663361889681550) (lf 13893189774) (lf 3359103) (lf 720663361889681550)) (node (lf 129204361732267) (lf 12765570287955624935450) (lf 119860592590926) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 101717107957927) (lf 133605831098546) (lf 25840603750407)) (node (lf 6789122479188201341064) (lf 47834057990151) (lf 3350935) (lf 6789122479188201341064)) (node (lf 88521357598865) (lf 133605361377491) (lf 133050571571216) (lf 88521357598865)) (node (lf 15906218155) (lf 121510733389981) (lf 15906218155) (lf 15906218155))) (node (node (lf 6493974569610265067656) (lf 101717107875993) (lf 778303) (lf 6493974569610265067656)) (node (lf 12550643867) (lf 13490512009) (lf 3359067) (lf 12550643867)) (node (lf 56628540203047) (lf 16443482325) (lf 119857237147676) (lf 56628540203047)) (node (lf 96768768655502) (lf 1585318752055656480) (lf 96768768655502) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 133602945179827) (lf 1908841) (lf 4764852231)) (node (lf 47830433718279) (lf 12685107373) (lf 3522847) (lf 47830433718279)) (node (lf 8117414157133615890572) (lf 761933) (lf 3482023) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 729175) (lf 119858981978166) (lf 15637749927))) (node (node (lf 909820593553129612) (lf 12685090997) (lf 15906717900) (lf 909820593553129612)) (node (lf 1253401) (lf 1515681) (lf 3178801) (lf 1253401)) (node (lf 87421510402190) (lf 647241) (lf 3473791) (lf 87421510402190)) (node (lf 129205167055019) (lf 120960977551514) (lf 133054732320846) (lf 129205167055019))) (node (node (lf 11745239183) (lf 101167352135830) (lf 958549) (lf 11745239183)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 3342661) (lf 7969822190145161576584)) (node (lf 10805813401) (lf 5973385299) (lf 100065759117336) (lf 10805813401)) (node (lf 8707709976289488486540) (lf 121510263619740) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 792721505079378056) (lf 1531963) (lf 3195139) (lf 792721505079378056)) (node (lf 14698143899) (lf 50033081294923) (lf 3318163) (lf 14698143899)) (node (lf 127005338443943) (lf 12617996333166656897094) (lf 133051376877596) (lf 127005338443943)) (node (lf 11879702701) (lf 194621209362531) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 109962438246537) (lf 133053122248883) (lf 15638249672) (lf 109962438246537)) (node (lf 47832446984211) (lf 12684992669) (lf 3260709) (lf 47832446984211)) (node (lf 17044242358287) (lf 13758980237) (lf 3252619) (lf 17044242358287)) (node (lf 32438747504683) (lf 729173) (lf 113262180548666) (lf 32438747504683))) (node (node (lf 13758603405) (lf 9002857885867424759956) (lf 1666395641519816786) (lf 13758603405)) (node (lf 101715094462613) (lf 1679561) (lf 3522871) (lf 101715094462613)) (node (lf 2214846489) (lf 63228026216531) (lf 85771570872336) (lf 2214846489)) (node (lf 3288703019) (lf 6241869901) (lf 1785946) (lf 3288703019))) (node (node (lf 113811198713999) (lf 3825655861) (lf 206715971502168) (lf 113811198713999)) (node (lf 50029859676187) (lf 598087) (lf 3342667) (lf 50029859676187)) (node (lf 1417385) (lf 7852433429) (lf 119856968712216) (lf 1417385)) (node (lf 11142112670088899674150) (lf 778271) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 1812127763) (lf 11584834534455804051482) (lf 3326211) (lf 1812127763)) (node (lf 1286173) (lf 1486246157188956235) (lf 3490145) (lf 1286173)) (node (lf 126455515512999) (lf 119311441748167) (lf 113260301500446) (lf 126455515512999)) (node (lf 11879686289) (lf 16242229475) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1400973) (lf 3825639475) (lf 1630362445917470762) (lf 1400973)) (node (lf 100615985504407) (lf 4228341791) (lf 3211559) (lf 100615985504407)) (node (lf 86441664369572064459407374) (lf 5302181903) (lf 3219847) (lf 86441664369572064459407374)) (node (lf 1342130966160048171) (lf 119311240331416) (lf 128655343566906) (lf 1342130966160048171))) (node (node (lf 17043571204103) (lf 11437260579666835947558) (lf 133605898215603) (lf 17043571204103)) (node (lf 119307817394325) (lf 1630279) (lf 3359035) (lf 119307817394325)) (node (lf 2214797329) (lf 12470512451469814947858) (lf 117657408552976) (lf 2214797329)) (node (lf 7315267629) (lf 761941) (lf 1917034) (lf 7315267629))) (node (node (lf 113811198828687) (lf 12416639157) (lf 208914994790492) (lf 113811198828687)) (node (lf 50031738740763) (lf 598025) (lf 3342675) (lf 50031738740763)) (node (lf 1368103) (lf 14295916693) (lf 86871887822876) (lf 1368103)) (node (lf 97318524510375) (lf 6376054815) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 3514795) (lf 117108525703317)) (node (lf 103914386137229) (lf 14698520779) (lf 3342691) (lf 103914386137229)) (node (lf 3825541159) (lf 118761685926086) (lf 128653464518686) (lf 3825541159)) (node (lf 32439284441139) (lf 1612345848116297766) (lf 32439284441139) (lf 32439284441139))))) (node (node (node (node (lf 1006706695) (lf 11289668611578937106450) (lf 127558852821158) (lf 1006706695)) (node (lf 17044108140551) (lf 4094124077) (lf 3359007) (lf 17044108140551)) (node (lf 8117414157133615939732) (lf 1053962173398221003) (lf 3391851) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 5973401685) (lf 102266795671606) (lf 11879653543))) (node (node (lf 1400987) (lf 12685058227) (lf 129758144315562) (lf 1400987)) (node (lf 117658348617879) (lf 1548465) (lf 3457327) (lf 117658348617879)) (node (lf 87971601793174) (lf 13893157006) (lf 3383707) (lf 87971601793174)) (node (lf 12550774955) (lf 12765570287405265141786) (lf 126457662455886) (lf 12550774955))) (node (node (lf 43432789794823) (lf 101717107957911) (lf 2007157) (lf 43432789794823)) (node (lf 7969714099905612644488) (lf 12027664488512367419398) (lf 3547567) (lf 7969714099905612644488)) (node (lf 10805829785) (lf 119861130461395) (lf 85772107743256) (lf 10805829785)) (node (lf 15906250925) (lf 121510666338508) (lf 15906250925) (lf 15906250925))) (node (node (lf 720655664502898824) (lf 12416622745) (lf 25636356158) (lf 720655664502898824)) (node (lf 14698127515) (lf 15638143177) (lf 3391835) (lf 14698127515)) (node (lf 10847144907794660253702) (lf 14832803989) (lf 126454307012636) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 1859683) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 133603213615283) (lf 7047274569) (lf 2617434119)) (node (lf 47832447000599) (lf 12685107357) (lf 3244321) (lf 47832447000599)) (node (lf 1302559) (lf 630797) (lf 3359091) (lf 1302559)) (node (lf 15637815465) (lf 5973401625) (lf 126456051843126) (lf 15637815465))) (node (node (lf 10537279629) (lf 16443187381) (lf 15906472108) (lf 10537279629)) (node (lf 84628054252200188107210772) (lf 1450145) (lf 3309875) (lf 84628054252200188107210772)) (node (lf 1318945) (lf 647185) (lf 3506559) (lf 1318945)) (node (lf 15772016811) (lf 120410617757850) (lf 119861129461846) (lf 15772016811))) (node (node (lf 13892722831) (lf 101167352037526) (lf 958517) (lf 13892722831)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 3211591) (lf 7969822190145161560200)) (node (lf 10805813393) (lf 6241820755) (lf 102264782405656) (lf 10805813393)) (node (lf 1433647) (lf 778331) (lf 1433647) (lf 1433647))) (node (node (lf 792721505079361672) (lf 33539064422427) (lf 3227907) (lf 792721505079361672)) (node (lf 120409073901723) (lf 58829174317131) (lf 3375457) (lf 120409073901723)) (node (lf 127005875314855) (lf 12617996333166656897046) (lf 95668115193886) (lf 127005875314855)) (node (lf 97318524526737) (lf 194621209395299) (lf 97318524526737) (lf 97318524526737)))) (node (node (node (lf 109962438312073) (lf 133053390684339) (lf 15638003880) (lf 109962438312073)) (node (lf 30238650327047) (lf 851282596235411612) (lf 3309861) (lf 30238650327047)) (node (lf 86441664369572614550798358) (lf 15906611405) (lf 3375481) (lf 86441664369572614550798358)) (node (lf 58827026571307) (lf 729113) (lf 117660227125306) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 1499191) (lf 1666395641519816754) (lf 95118293082253)) (node (lf 119307280507029) (lf 1745097) (lf 3178809) (lf 119307280507029)) (node (lf 2214846481) (lf 50033618214931) (lf 86871082516496) (lf 2214846481)) (node (lf 4094009387) (lf 761947) (lf 128658296356966) (lf 4094009387))) (node (node (lf 11745353871) (lf 3825655849) (lf 206715971502136) (lf 11745353871)) (node (lf 50031738724379) (lf 7047028807) (lf 3490127) (lf 50031738724379)) (node (lf 1482921) (lf 14564368595) (lf 126454038577176) (lf 1482921)) (node (lf 11142112670088899674126) (lf 6376087639) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 3422773267) (lf 11584834534455803985946) (lf 3350935) (lf 3422773267)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 126456052383911) (lf 119311441748119) (lf 117658348077086) (lf 126456052383911)) (node (lf 11879653521) (lf 16242262243) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1663117) (lf 7852171315) (lf 1630361895557480490) (lf 1663117)) (node (lf 118208171548823) (lf 4228309039) (lf 3309863) (lf 118208171548823)) (node (lf 88521357615255) (lf 43435743043599) (lf 3375485) (lf 88521357615255)) (node (lf 1342130966965354539) (lf 1794139) (lf 1523770) (lf 1342130966965354539))) (node (node (lf 25840603766799) (lf 11437260579666835947542) (lf 134156727894226) (lf 25840603766799)) (node (lf 101715094446217) (lf 47834058006599) (lf 3391803) (lf 101715094446217)) (node (lf 10625473221738958618640) (lf 12470512453668838203410) (lf 119856431841296) (lf 10625473221738958618640)) (node (lf 7315365933) (lf 761933) (lf 1982578) (lf 7315365933))) (node (node (lf 927837191354318991) (lf 101717107974297) (lf 208914994790460) (lf 927837191354318991)) (node (lf 10671595675) (lf 7047159881) (lf 3359063) (lf 10671595675)) (node (lf 30239724216359) (lf 14832836821) (lf 102265050841116) (lf 30239724216359)) (node (lf 97318524477583) (lf 6375989279) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 116560313385109) (lf 103366643761306) (lf 3547567) (lf 116560313385109)) (node (lf 121506572181645) (lf 129207314800843) (lf 3424615) (lf 121506572181645)) (node (lf 7046766631) (lf 118761685926038) (lf 1294366) (lf 7046766631)) (node (lf 63225610018867) (lf 1612345298024710182) (lf 63225610018867) (lf 63225610018867))))) (node (node (node (node (lf 1543626759) (lf 11289920815357093109778) (lf 127558852591782) (lf 1543626759)) (node (lf 30238650343447) (lf 4094124061) (lf 3440927) (lf 30238650343447)) (node (lf 8117414157133615939724) (lf 630859) (lf 3457387) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 5973401685) (lf 113261912113206) (lf 12416524455))) (node (node (lf 1663131) (lf 12148170901) (lf 129207784521898) (lf 1663131)) (node (lf 117659959230615) (lf 1548449) (lf 3506479) (lf 117659959230615)) (node (lf 87971601793166) (lf 113813011087502) (lf 3408255) (lf 87971601793166)) (node (lf 129205167038635) (lf 120960977617098) (lf 128656685744206) (lf 129205167038635))) (node (node (lf 43433863667727) (lf 100617327796375) (lf 958579) (lf 43433863667727)) (node (lf 7969822190145161576596) (lf 12027736550504451858438) (lf 3178821) (lf 7969822190145161576596)) (node (lf 10805829777) (lf 133055269994707) (lf 86871619387416) (lf 10805829777)) (node (lf 12684992653) (lf 121510666338460) (lf 12684992653) (lf 12684992653))) (node (node (lf 792713258540826760) (lf 12416524441) (lf 3162371) (lf 792713258540826760)) (node (lf 120409073885339) (lf 14564270217) (lf 3490139) (lf 120409073885339)) (node (lf 10847144912192706764806) (lf 1761367) (lf 128653330300956) (lf 10847144912192706764806)) (node (lf 1450033) (lf 63229100089443) (lf 1450033) (lf 1450033)))) (node (node (node (lf 92919001391241) (lf 133603213631667) (lf 7047274537) (lf 92919001391241)) (node (lf 30238650327059) (lf 103916399599773) (lf 3178789) (lf 30238650327059)) (node (lf 18144022454287) (lf 14832738507) (lf 3391859) (lf 18144022454287)) (node (lf 8560118009301034123400) (lf 5973401673) (lf 128655075131446) (lf 8560118009301034123400))) (node (node (lf 11611021453) (lf 12685058197) (lf 1990771) (lf 11611021453)) (node (lf 84628054252200188107210760) (lf 103366442483872) (lf 3359031) (lf 84628054252200188107210760)) (node (lf 18144022470681) (lf 1728595) (lf 3539327) (lf 18144022470681)) (node (lf 15772115115) (lf 1810525) (lf 1753174) (lf 15772115115))) (node (node (lf 96217938927759) (lf 100617260679318) (lf 16443654356) (lf 96217938927759)) (node (lf 1269787) (lf 117661570236615) (lf 3342663) (lf 1269787)) (node (lf 10805780625) (lf 7852433491) (lf 113259898847256) (lf 10805780625)) (node (lf 26941189349415) (lf 778327) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 1543675923) (lf 32439015923739) (lf 3260675) (lf 1543675923)) (node (lf 14698373275) (lf 58829979639883) (lf 3408225) (lf 14698373275)) (node (lf 127005875364007) (lf 12617996333166656798742) (lf 100066161770526) (lf 127005875364007)) (node (lf 11879702697) (lf 133606435250403) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 1171597) (lf 133053390700723) (lf 1925227) (lf 1171597)) (node (lf 47830836371463) (lf 4228341815) (lf 3326245) (lf 47830836371463)) (node (lf 86441664369572614550798350) (lf 1695823) (lf 3449251) (lf 86441664369572614550798350)) (node (lf 58827831877675) (lf 119311441764505) (lf 119859250413626) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 1666395641519685682) (lf 112710479126669)) (node (lf 101715094462601) (lf 1745101) (lf 3277113) (lf 101715094462601)) (node (lf 2214830105) (lf 63228026183699) (lf 102264245534736) (lf 2214830105)) (node (lf 7315234859) (lf 6241869853) (lf 1884262) (lf 7315234859))) (node (node (lf 13892837519) (lf 3825655833) (lf 206715971371064) (lf 13892837519)) (node (lf 32437673615379) (lf 729161) (lf 3162451) (lf 32437673615379)) (node (lf 1482925) (lf 14832804051) (lf 128653061865496) (lf 1482925)) (node (lf 11142112670088899641358) (lf 6376087631) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 5570256915) (lf 11584834533905444192282) (lf 3449251) (lf 5570256915)) (node (lf 85837127663781805736280076) (lf 13893214411) (lf 3539297) (lf 85837127663781805736280076)) (node (lf 126456052433063) (lf 119311441649815) (lf 119857371365406) (lf 126456052433063)) (node (lf 797232803100295312) (lf 1892455) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 1269903) (lf 4094107701) (lf 129207851638955) (lf 1269903)) (node (lf 118209782161559) (lf 4228309023) (lf 3326247) (lf 118209782161559)) (node (lf 88521357615247) (lf 12322848423038629232654) (lf 3391869) (lf 88521357615247)) (node (lf 102816082665643) (lf 12765570287955625001034) (lf 133053390143546) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 11437260579666835849238) (lf 134156727894194) (lf 43432789811215)) (node (lf 119307280490633) (lf 56630687899719) (lf 3506491) (lf 119307280490633)) (node (lf 88521357631641) (lf 133605092925651) (lf 126453501706256) (lf 88521357631641)) (node (lf 11879686315) (lf 761885) (lf 11879686315) (lf 11879686315))) (node (node (lf 3288473615) (lf 12416639145) (lf 208914994659388) (lf 3288473615)) (node (lf 102815008792731) (lf 14564270279) (lf 3424599) (lf 102815008792731)) (node (lf 56628540153895) (lf 16443449557) (lf 113260167282716) (lf 56628540153895)) (node (lf 96768768688294) (lf 6241853473) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 116560313417877) (lf 102816283967642) (lf 3383707) (lf 116560313417877)) (node (lf 121508719730837) (lf 14698537163) (lf 3457383) (lf 121508719730837)) (node (lf 3825606697) (lf 118761685827734) (lf 100067235512366) (lf 3825606697)) (node (lf 32439284424723) (lf 128108608643271) (lf 32439284424723) (lf 32439284424723))))) (node (node (node (node (lf 2617368583) (lf 102816619602099) (lf 127008761233574) (lf 2617368583)) (node (lf 47830836387863) (lf 12685107381) (lf 3490079) (lf 47830836387863)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 3285391) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 5973401673) (lf 117659958689846) (lf 11342766217))) (node (node (lf 1663147) (lf 16443154611) (lf 7315742765) (lf 1663147)) (node (lf 117659959279767) (lf 1515697) (lf 3522863) (lf 117659959279767)) (node (lf 87971601760398) (lf 647245) (lf 3441023) (lf 87971601760398)) (node (lf 12550791339) (lf 120960977617050) (lf 1687630) (lf 12550791339))) (node (node (lf 10671497359) (lf 101167352135846) (lf 7852679253) (lf 10671497359)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 3293509) (lf 7969822186296669536392)) (node (lf 88521223381137) (lf 133055538430163) (lf 95667712540696) (lf 88521223381137)) (node (lf 15906349229) (lf 121510666272924) (lf 15906349229) (lf 15906349229))) (node (node (lf 792721505079378060) (lf 833265998702641304) (lf 3187075) (lf 792721505079378060)) (node (lf 12550660251) (lf 1663051) (lf 3539291) (lf 12550660251)) (node (lf 100617059377319) (lf 48934106587159) (lf 1277980) (lf 100617059377319)) (node (lf 1369121227708629008) (lf 194620672491619) (lf 1369121227708629008) (lf 1369121227708629008)))) (node (node (node (lf 110511187435657) (lf 102266796671155) (lf 1621353597059530792) (lf 110511187435657)) (node (lf 47830836371475) (lf 12685058205) (lf 3227941) (lf 47830836371475)) (node (lf 18144022421519) (lf 15906480331) (lf 3424627) (lf 18144022421519)) (node (lf 1400875) (lf 5973401625) (lf 1490998) (lf 1400875))) (node (node (lf 11611119757) (lf 16443220149) (lf 63228563054643) (lf 11611119757)) (node (lf 84122774184073) (lf 178126521466952) (lf 3424567) (lf 84122774184073)) (node (lf 2214846493) (lf 50033618231379) (lf 83572547584016) (lf 2214846493)) (node (lf 1053944579064430763) (lf 6241869909) (lf 126458467762266) (lf 1053944579064430763))) (node (node (lf 113810124972175) (lf 1515577) (lf 16443408564) (lf 113810124972175)) (node (lf 32437673631771) (lf 126457663258823) (lf 3244363) (lf 32437673631771)) (node (lf 160532187676712) (lf 6241820693) (lf 117657945423896) (lf 160532187676712)) (node (lf 25841409253391) (lf 778319) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 1812111379) (lf 11584834534455804051498) (lf 3293443) (lf 1812111379)) (node (lf 981886983952629915) (lf 1486237360290627659) (lf 3440993) (lf 981886983952629915)) (node (lf 100067236446375) (lf 12617996332616565440534) (lf 102265185058846) (lf 100067236446375)) (node (lf 11879702673) (lf 15705358563) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 1269901) (lf 1482805) (lf 59930564976683) (lf 1269901)) (node (lf 47832447049751) (lf 4228341807) (lf 3162407) (lf 47832447049751)) (node (lf 86441664369572614550765582) (lf 5302214671) (lf 3187075) (lf 86441664369572614550765582)) (node (lf 58827831894059) (lf 119311441666201) (lf 126456320278586) (lf 58827831894059))) (node (node (lf 1171471) (lf 30239992635415) (lf 1666395090623021106) (lf 1171471)) (node (lf 119307280507017) (lf 14228750536) (lf 3309881) (lf 119307280507017)) (node (lf 2214830097) (lf 12470404365078758055954) (lf 113259361976336) (lf 2214830097)) (node (lf 4094042157) (lf 6241869853) (lf 133056342933606) (lf 4094042157))) (node (node (lf 13892968591) (lf 11511025036863824265240) (lf 206715166064696) (lf 13892968591)) (node (lf 50029859659795) (lf 860233) (lf 3277139) (lf 50029859659795)) (node (lf 12081004712) (lf 16443416787) (lf 1245208) (lf 12081004712)) (node (lf 11142112669538808283150) (lf 6376087583) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 3482023) (lf 99516339658901)) (node (lf 103914386186389) (lf 129207314784459) (lf 3162467) (lf 103914386186389)) (node (lf 1384489) (lf 118211661586583) (lf 126454441230366) (lf 1384489)) (node (lf 1466419) (lf 1612345848116297798) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1400975) (lf 7852204085) (lf 129758144512202) (lf 1400975)) (node (lf 118209782210711) (lf 4228243487) (lf 3244331) (lf 118209782210711)) (node (lf 88521357582479) (lf 13893189830) (lf 3416479) (lf 88521357582479)) (node (lf 11745468587) (lf 12765570287955625000986) (lf 117661569302606) (lf 11745468587))) (node (node (lf 43433863553039) (lf 11437260579116744491030) (lf 134156727763122) (lf 43433863553039)) (node (lf 119309428007049) (lf 56630687948871) (lf 3522875) (lf 119309428007049)) (node (lf 10805829789) (lf 133605361361107) (lf 1179664) (lf 10805829789)) (node (lf 12684992683) (lf 121510733455517) (lf 12684992683) (lf 12684992683))) (node (node (lf 97316510998665) (lf 12416639129) (lf 208914457788476) (lf 97316510998665)) (node (lf 120407194837147) (lf 15638012103) (lf 3490135) (lf 120407194837147)) (node (lf 30239724199943) (lf 14564368533) (lf 117658213859356) (lf 30239724199943)) (node (lf 96768768688270) (lf 761889) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1237015) (lf 1548349) (lf 3490073) (lf 1237015)) (node (lf 6936696433977169445004) (lf 15772278987) (lf 3178857) (lf 6936696433977169445004)) (node (lf 7046832169) (lf 118211594469526) (lf 102266258800686) (lf 7046832169)) (node (lf 63225878470707) (lf 127008828350631) (lf 63225878470707) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a2dec34106f1 0x7c19044838a46 0x17061c985528b7f 0xada2e1c3930aad) (w 0x120c27545c5872e 0x171e29584628907 0x45c2e4c48708f2 0x11f429084628b97)) (q (w 0x144a2e6c51308fb 0x148c29045cf8a46 0x12e2290c46309d6 0x13a424944b98a46) (w 0x1746157814f098e 0x13f22e6c5cd08a9 0x174e1fd84fd88ee 0xe92256c5cf0959))) (q (q (w 0xb2c18f45cf85f6 0x175e0c484128bab 0xada2ecc0210645 0x7419042f585ea) (w 0xbce17983208bb7 0x78a244c47b0911 0x5840e845dd8352 0x178610682768bbf)) (q (w 0x178e2d883b50acd 0x1442f2c2b90645 0x179601b85e480a3 0x74a2f3c0d90229) (w 0x27c09445e9832e 0xdec1ae843a8bd7 0x8ac22745ed867a 0x4c404281168457)))) (q (q (q (w 0x88410745ef853a 0x17ce0b684028be3 0x4922fac09b024d 0x13cc27845f780b2) (w 0x134e27984d289e3 0x11d425744a5894a 0x12be29184e088eb 0x147c25d44e189d6)) (q (w 0x149e29384628bf3 0x128a2e2c3950b89 0x7dc138447788ee 0x137628a84dc8bf7) (w 0x148c26d4485890a 0x128c284852889b7 0x17f60ea84a388c6 0x77a253c47b094d))) (q (q (w 0xe242c3419f833e 0xdb426d84ea8bff 0x180e28f851c8c03 0x55a23cc479090d) (w 0x1314157448783d2 0x53c23984948c0b 0x125602b81e288e7 0x492303c2fd0751)) (q (w 0xddc192460980a6 0x8c13b460b8756 0x14c094460d84f2 0xfb4210460f81ce) (w 0x138e28f84e28c23 0xc8a309c2cb0645 0x3f403e4615858e 0xc7a07ec22d06c6))))) (q (q (q (q (w 0xe92116c3230042 0xcc42d7461785fa 0x89403e45b78b6e 0x14ae279852a8c33) (w 0x6fe0df81c70845 0x99e0a8815504cd 0x182287c5150a1d 0x142a30dc019003e)) (q (w 0x4f4091450b8a46 0x144c22b413d8136 0x148e28b846488af 0x18760a78001091a) (w 0xe4c22a41938326 0x143628f850c88ab 0x1f230fc19703ad 0x1194000407d86be))) (q (q (w 0xbf4190446588ce 0x188609f812488cf 0x12fa311c4450869 0x95422a447b88f6) (w 0x12fe0b083fa88ab 0x109222cc3bd08b1 0xc82312c023004a 0x84212462785f6)) (q (w 0x63c0f14629803e 0x7c092462b82b2 0x1424282462d8046 0x14260c181de8a0b) (w 0x9ba281c51f0a05 0x145c26a462f88f6 0xeaa318c4c509ab 0x145427d46338682)))) (q (q (q (w 0x1456165832489f7 0x18d60ef80230249 0xc8231bc35b056d 0xb9415b463980b2) (w 0x148c26242e586ba 0x1872262c2af0002 0x113a291c1f903fa 0xa4407f463b845e)) (q (w 0x11c092463d805e 0x1906106827c8c7f 0xf1a321c28904f5 0xdea1e2c3c5056a) (w 0xd8421d43c78682 0x191e19f83a70c8b 0xf82324c2fb063d 0x1936089864b8906))) (q (q (w 0x193e1d5830d074d 0x1732328c3ff07e1 0x14841f04653888a 0x195e27185248cab) (w 0xecc32cc463073a 0xba4262465b8796 0xe9c01283a48cbb 0x4e17080128cbf)) (q (w 0x198606c82990225 0xcbe199832f0989 0x198e17680d10741 0x8be113822f04ed) (w 0xe82332c2cb06fd 0x14240f146678766 0x176e01285da8a13 0x19a61cf84e107c1)))))) (q (q (q (q (q (w 0x10f2335c141024d 0x37c092466d841a 0x19060d686408cdf 0x482338c39307c1) (w 0x137a090c047028a 0xdb4295c4630a56 0x19862e486608ce7 0x195233ac52508c5)) (q (w 0xecc32a4677877a 0x147428f85248cf3 0x1324157451d88c6 0x149614e857c8993) (w 0x4a233dc0550641 0x14a4231467d80aa 0x137e27984de8a53 0x19ce04b829d0ce5))) (q (q (w 0x118c13a847b0a59 0x12c626184b08cff 0x130e231823b0a5a 0x1a0e045868184aa) (w 0xde2342c4b1047d 0x89c2274687859e 0x91a344c43b0882 0x54c0b8468b82e2)) (q (w 0xfb4344468d848e 0x1a4604b81128d1f 0x1a4e27784dd06d5 0x100234ac25d048d) (w 0x175c2034697859a 0x147c33a45d78802 0x147e13984bb8976 0xaba34cc0d90741)))) (q (q (q (w 0xbdc1d244c7898e 0xabe31882ae8d37 0xeaa272c4f309c9 0x25c11d463181da) (w 0x15fe14a857e8d3b 0x1a7e2108027083d 0x15aa25dc4bb04e1 0x195c1cf45258a4a)) (q (w 0xa2c13c456b88c6 0x1a8616583788caf 0xfb420f80270c21 0x48c00e81268c23) (w 0x18ee1b0863a8d47 0x199a2f7c3d10bdd 0xa7434846678796 0x19e61e586788d23))) (q (q (w 0x2334c3cb0cd1 0x11c4000446f88de 0x11a6234800088e3 0x2235c46b0001) (w 0x12340a7400188da 0x1236247814e88db 0x53a247c491029d 0x14b4231414f8926)) (q (w 0x11fe279847e88c7 0x13da240c4f30901 0x145c24b44918a2e 0x11a628c84688927) (w 0x1232235c51108d5 0x141c000448d8a22 0x123e283848e8003 0x131a237c4e908dd))))) (q (q (q (q (w 0x130424e449789d2 0x11c62608470893b 0x19ca260c3d90d21 0x10342e844c787b2) (w 0x11bc255440b8816 0x13a61aa86448957 0xd5e21e83570881 0x1312279c2e70641)) (q (w 0x198a160c2c10576 0xcb421f44f7876e 0x33419683a68a0f 0x11e4089451186d6) (w 0x70421545178b8e 0xdb2296c4250a33 0xcb41bd45e58bca 0x3441db839e8c8b))) (q (q (w 0x3340fb82788cc7 0xb1626582c48ce7 0x1962157c2af0671 0x26c1bd433985da) (w 0x1a461a383788cb3 0x1a96066832d073d 0x55a353c3ed083d 0x340c646a9851e)) (q (w 0x1ab630c80c68d57 0x1abe20382df0805 0x1a32349c69307c1 0x842346c44f0456) (w 0x1ac613e827b0446 0x6b4359c0e104f5 0x1ade15f83688d6b 0x1ae614481a504f5)))) (q (q (q (w 0x1a4615982c90d21 0x91a35dc07f0c89 0xefc15b46bd841a 0xc4c28c46bf8782) (w 0x49220fc41f084a 0x8841094519806e 0x9da126c24d0496 0x3406446c18422)) (q (w 0xf8427083a08d87 0x14ac19886b689c3 0x8340d282768a57 0x1ade0428112834b) (w 0x492362c20d0d15 0xbf418f46c7809e 0xb2c2ec85d48d93 0x1b2e35f83a88bb3))) (q (q (w 0xbfc2dfc5bf0849 0x1b3e17e85d48d9b 0x175a368c44508b9 0x5741fc46d385c6) (w 0x25c08b415d881a 0x13ce02584f2881b 0x18da36ac0370645 0x102420246d7861a)) (q (w 0x1b6e17f83208db3 0xc9436ec0250249 0x1b86163822c8dbf 0x492371c223041d) (w 0xb9c19246e58bb6 0x1ba61a983468dcf 0xdaa369c6d30801 0xcc41b446eb8662))))))) (q (q (q (q (q (q (w 0x1bbe16383788ddb 0x1952378c04f024d 0x182c09446f3875a 0x6a413e460b85fa) (w 0x1bde1c986788deb 0x195237cc3ed0849 0x15c19046fb8726 0x1bfe06a84708dfb)) (q (w 0x9f2380c0d708dd 0x9ea381c27b0446 0xd4c21d470581ca 0x5cc0f1470786ba) (w 0x10b432841e38a12 0x1c2610582768a13 0x14b2354c2910d51 0x772296c6a707da))) (q (q (w 0x9940ab416982d2 0xf5c08a470b84c6 0x4dc2ac470d81a2 0x133e24684ce8e1f) (w 0x185a388c3d10af5 0x91413e461789d2 0x1ba6374837c8e27 0x83a38ac0e70249)) (q (w 0x1c5e220843b044e 0x188222dc42708b5 0x3a4092462181b6 0xdec16e82ce8e33) (w 0xd04220471b86fe 0x10ec11384408e3b 0x6cc30e42278682 0x89c10784408e3f)))) (q (q (q (w 0x9c0f147218682 0x1c8e19183210596 0x5ba36fc0550dbd 0x5be20084070312) (w 0xfea0c4c3e30835 0xb2415b43fb8572 0x1c96165816e8803 0x614393c2130491)) (q (w 0x616126817102a6 0x742126c50d0869 0x7fc11c4729894e 0xdc61b883228e57) (w 0xc8a396c3cb0b61 0x182c396472f86ea 0x169a305c7110bb6 0x182e30583cf879e))) (q (q (w 0x10aa396c41f0751 0xe641bd4731838e 0x1cd615282788e67 0x1c443058055079d) (w 0xd141aa83a8879f 0xd541a2460b8c62 0xf3c1e685ac868b 0x7e4140826e879f)) (q (w 0x36c0924711852a 0x1ce61f284328e6f 0xc3e210830f0849 0x169c39dc32b0a7d) (w 0xfc02285328e7b 0x15c401d8536807f 0xa6c2b6403f807e 0x1142e5473f853e))))) (q (q (q (q (w 0x1d0e04b836a8e83 0x15723a2c03500d5 0x1d1e2c88571019e 0x166c2bd80cf0acd) (w 0x1d2e1de83e08e93 0xc3c210873104f5 0x18be31784628e63 0x15fa243c1ed090d)) (q (w 0xe24334457f8536 0x1d3e00e81de8e9b 0x48a292c73f0a49 0x69c13d473f81ce) (w 0x1d4e3a7827a8ea3 0x1d5621e83570455 0x9da166c6af0599 0xcc43a642298452))) (q (q (w 0x88611082288e9b 0x150a114c32b0b4d 0xe4c2a847578726 0x1d6e27c83e88eb3) (w 0xac415a83470e65 0x1d7619585a08e67 0x15023afc4450b51 0x7c13d4541888a)) (q (w 0x1d8e0738761824a 0x163c3b2c29b0b01 0x1a4e23086928ecf 0x163a174c2e9065d) (w 0x1d9a3b4c57b053a 0x1c563b4871500a6 0x14e2221c4430a0d 0x1d32283c59f0656)))) (q (q (q (w 0xa742bd459f826a 0x1dae050837a8e9b 0x1db60d3804903bd 0xe82007c00f0185) (w 0x65c20c40c385da 0x10f41ab844e8edf 0xf942e98528887b 0x1dc614a858e8ba7)) (q (w 0x15123b9c3930a9d 0xe243b947758726 0xde416f86868ee7 0x1de602985ea8eef) (w 0x91a3bdc01f03b9 0xaac3a7477d8426 0x1de40298023024e 0xa643ba8773013e))) (q (q (w 0xe4c2a347718ee2 0x1a8a2a3c2970ee2 0x15f43b8c1430132 0x50c02981268afb) (w 0x151c2be858f0132 0xa642bd8297052a 0x151e02b8722852b 0x17aa2bec77b03c1)) (q (w 0x4b435b472381ce 0xeb41d385e2825b 0x32417080108d6f 0xc44082477586fa) (w 0x7c40f981568623 0x1dee03b80ca8ef3 0x1dfe1af80770731 0x1d0a34cc3d70d31)))))) (q (q (q (q (q (w 0xf4c375474387b2 0x198e1eb86628dd7 0x179a27bc3d509ed 0xf6420643d787ae) (w 0x10361ea852a87b3 0x1bb21ebc29907ad 0xa741ec43d387a6 0xce61ea833887b3)) (q (w 0x22410d84ab0405 0x10dc218839f00e2 0x11841f283310dd6 0x2261d683a680e3) (w 0x80e298832b0ab9 0x86e12e825902ad 0x922218c4f907d5 0x9c190452b8446))) (q (q (w 0x1bb6011874e8bcf 0x1e0620186af0825 0x15ea3c1c1450e79 0x14c31a47858532) (w 0x77a3c2c7850c6b 0x16431c8787804e 0x1e140a2853f0452 0x1b6a114c2990af6)) (q (w 0xa5c2c04785809e 0x1b92114c229052f 0x1543724789809e 0x16436e86388dcb) (w 0x13861da84e08c73 0xc3e210830f0855 0x106a166c2cd080d 0x1184270478b85da)))) (q (q (q (w 0xbf42d880d308c3 0x4fc190856705ce 0x1642ed81250256 0x7bc39e8297052a) (w 0xa642bd82970452 0xa2414381568453 0xa5e143860c852b 0xfba14cc09d0491)) (q (w 0x1af4270c43d02d6 0x60c35e478d841a 0x81c0ab478f8d8a 0x1e4e22285ba8f23) (w 0x1d4a3cac02504f5 0xd0421d47978352 0x9ec14687908f33 0x7cc3c8428d84fa))) (q (q (w 0xb7431b479b83e2 0x108216ec37b06fe 0x1e0231bc30f0386 0xcb4044479d8316) (w 0x1e7e00f85e68113 0x924125816b0f21 0x147628e86d08f43 0x110e1cf844308b9)) (q (w 0x171c23e84e50a36 0x5a60f681688f47 0x18ca3d2c1ff0475 0xeaa3d3c023004e) (w 0x5842c247a98042 0x2142a745a38b46 0x1bec2a5454f812e 0x4d429746fb879e))))) (q (q (q (q (w 0x8a439547ab826e 0x152404385868e57 0x1ca423145498a9e 0x193c16e83a68a9f) (w 0xc2426245878682 0xb7c17185bc8e53 0xff417e877685bf 0xadc36b84e90b7a)) (q (w 0xe9c327863305be 0x1c7c0e842df8682 0xff612782ac85c7 0x8fa25dc2290975) (w 0x87c0a741fd83fa 0xd74226414f82f2 0x3fc01a83c28daf 0xa7c2bd471f8206))) (q (q (w 0x16340b085b28eef 0x7723d6c1d50bd2 0x1782120c2770482 0x4522f0c2890346) (w 0xf3c23e47af8076 0x125e1dc84968f63 0xc3c31b81c70ea5 0xc8a210c1a90842)) (q (w 0xee426447b38096 0x6b411747b58776 0x8be336820d087a 0x15f21ddc3bb092d) (w 0x5b43ce449782da 0x5922f9c4970be6 0x5960e881d3000e 0x11ca005c00b02c5)))) (q (q (q (w 0x12520e8c25304a2 0x13409244738356 0x18a40d581de809b 0x67e024819e8f3b) (w 0x1a5a3dbc27f0559 0x36c31f44138826 0x1bf617e86fc8d2f 0x1ee615282ab0ea5)) (q (w 0x1eee145813f0ec5 0x157a3dec07f0b95 0xd5c1a1455f819e 0x105c1d043438882) (w 0x138c221435788be 0x24c23244178c06 0x1416a84c48887 0x1174185835100da))) (q (q (w 0x3cc08a811307c2 0x11e4278851b01ea 0x9c425e84b90902 0x8a414280cf077a) (w 0xbec2df406d87a2 0x24c129861c81e7 0x56c11c40f5811a 0x44411f430b84a6)) (q (w 0x354232435183ae 0x57c0ad846d07a3 0x9bc38883510506 0x11ec25884a70cfe) (w 0x110a22fc22908c6 0x65c3174443811a 0x53415644818452 0x12f62a485728973)))))))) (q (q (q (q (q (q (q (w 0x105e1d980d9082d 0x105a2dfc7550491 0x105e11480d90bf6 0x9ba2fdc2ed0d31) (w 0x8a423e462f832e 0x56403f824a8eab 0x15a23dfc1d7022e 0x12ac10247c1888a)) (q (w 0x12ae0d386b2840b 0x812359c38907c1 0xafc25f407380e6 0x1acc1de8202840b) (w 0x1ace19886628407 0x172a326c0d10c99 0xecc3ae47c3807a 0x22c2a2475d87c2))) (q (q (w 0xe7a3e2c3650a92 0x17f21b3c4e506ce 0x10426245fd82c2 0x1c3419a8349060a) (w 0xb54244839f0742 0x19d4231865509c6 0x145a16ac0d1076a 0xcd632a85c706ce)) (q (w 0x16c21b3c3b50c99 0xecc29d43b58766 0x159c06885b08c9b 0x1c36244870c8f8f) (w 0x12ea19ac0d90669 0x5ac3be47c983ee 0x16ac04b85888f97 0x1f360d1827a8b57)))) (q (q (q (w 0x1aa3e7c00d00c1 0x2ec03547d18056 0x1f5606c85828fa7 0x1b0a3ebc1870495) (w 0x82414c426184c2 0xca43da425b84b6 0x12ee0ff84ba8d87 0x153a3ecc00d0181)) (q (w 0x82c13c47db82b2 0x1f5e3eb80c88fbb 0x13dc097870d09cd 0x62c0c1840289cf) (w 0x4bc09985308e1b 0x1f8609985348fbf 0x1f8e2cd81970b71 0x1ab604e86ad0531))) (q (q (w 0x5560a9815503e9 0x1c3e3ef870f0a65 0x1f962c880450add 0x55a2afc55f0b25) (w 0x4bc2a147e783e2 0x4d42ac47e98262 0x15323f4c7e90a8a 0xe4c29747eb8726)) (q (w 0x1fae1f087eb0656 0x1eac2a181390a61 0x1be40e086a68a87 0x1a9e1de85668383) (w 0x15ca3d5c3b30fd5 0xf823d7c5390f5e 0x4e42a247ed8b86 0x4c429747ef8266))))) (q (q (q (q (w 0x159a299c7ef0a66 0x1ea3f8c557026a 0x1fce07f810506c6 0x52c3fac1f10559) (w 0x145c26e85108fef 0x1792288c0870a4e 0x179629385cb09ba 0x145a0b2c19102c9)) (q (w 0x1fe63bb87410e8e 0x4c432a83ad0a21 0xfb411745118716 0x69614481a4845f) (w 0x1682288c7770a21 0xe2c09886790e82 0x1ddc28885e5010e 0x21e043838b0262))) (q (q (w 0xea41d58439083d 0x17b4122871c8717 0xd041f687810d1e 0x44c24187ec883f) (w 0x120e1d280cd075a 0x1c6c03f83010716 0x16b41a0841f0d16 0x2a409880870eee)) (q (w 0x120c1d5441f8396 0x52c1ad83c88907 0xb9439e80630e7a 0xbe4010801b0cbe) (w 0x1fc1ff84830b7a 0x9241238441087e 0x1d1a172c3410eee 0x122408b8113008a)))) (q (q (q (w 0x1fb416484f50d7e 0xb7c1d68245080a 0x120c012865f0b0e 0x1a2216fc3410eee) (w 0xf1c1bf83ff0e0e 0xb9416f807f0496 0xd7434342df8682 0xfbc3cc86890566)) (q (w 0x107c2d6834105be 0xb960548131010e 0x8ae11583610cbd 0xe940e4831305b9) (w 0x161c3d38025002e 0x8ac21f81570486 0x16b415382a10682 0x8ae04382e504b2))) (q (q (w 0x1fc32380250905 0x21c2d642dd8d12 0xfb43d3830e85cb 0xc04241435d82a2) (w 0xd041ae871b00fe 0xfbc16e871a86bb 0xb941a0835d05be 0x2a43bb822b04ba)) (q (w 0x176c319422b8262 0x185c34442dd85f6 0xd0416e86cf07de 0x8ae043822b0b5a) (w 0x1eac32687590eb9 0x1aa415642dd8fd6 0xb9614887f685bf 0xd7612583ff06fd)))))) (q (q (q (q (q (w 0xdf21d2c3b507c1 0xe4c1d243b58da6 0x4c43bb852107ff 0x36429a422b8456) (w 0x45c089803b0a76 0x54c2708694880b 0x120e36d873c883f 0xa9400b801d00c2)) (q (w 0x1e3c3068641030e 0x86c35e822f0d16 0x55a0d2c20d034a 0x138610682970bc2) (w 0xa5c270825d0f19 0x8ac10681a509c3 0xf5c2d841a58396 0xf84326803b0b36))) (q (q (w 0xf5e32985ba8457 0x169a1dac2cb0769 0x1a4227ac7770e82 0xb2c36985d70d9e) (w 0xddc1d383fe8a23 0xdc06684f10646 0x172c28b85c7075a 0x1fc1c984f50caa)) (q (w 0x21c3bb85ad0262 0x1194194860487ff 0xf8418485a70772 0x20404185210773) (w 0xe4c040c13109ea 0x19241a340838eee 0x1994165837d06a6 0x21c2d681a50106)))) (q (q (q (w 0x1ddc040408387fe 0xfcc1da85c30103 0x16b40d280a90106 0x612041c3ff010e) (w 0x20c1ff81a50396 0xd4e0a987ca8107 0x192a14bc207052d 0x33407681130bc6)) (q (w 0x1fc0ab82e50d72 0xa2430643ff852e 0xa5c3c0824502ae 0x1cf43bb83ff07e6) (w 0xa84121860c87ff 0x1ae40ab424387fe 0x1944374835c87ff 0xffc0768025084a))) (q (q (w 0x9241258207035a 0x3b4399842886bb 0x68c01686430392 0x1cf40ab828903e2) (w 0x726124820706ba 0x7241aec24f07ad 0x20c3bb85ad0486 0x2a40988087034a)) (q (w 0x145400e83fe8153 0x14441f9829705fe 0x69404380a90b5a 0x33428b40a98106) (w 0x5c412541c98f9a 0xa2403f81c88487 0xd7434587910486 0x4c43bb81cb0152))))) (q (q (q (q (w 0x178a054c083034a 0x52c15641a58c0e 0x7cc35b81c98516 0xec191853f06ee) (w 0x145c2e580cd006e 0xd7612e807f0caa 0xc8429f801b00c9 0x692214c0370076)) (q (w 0x75c0c7827b0516 0xeb425385db0852 0x61c0c1865508c6 0x2041ae824b02b2) (w 0x1ddc054825d0b5a 0xe4c04180870262 0x20e23e84568103 0x1143f280d90b41))) (q (q (w 0x21e3bb81170226 0x155c040c0810af5 0x6960a482de8153 0x1b34158825b0825) (w 0xb7e1f6842b02ae 0xbfc39e81f10971 0x1a7c16f81c70382 0x179439e435d87da)) (q (w 0x10a63f1854e8827 0xec3de824b02b2 0x10ae0d281e50a7e 0x166c036c06d0acd) (w 0x1ef4124845783ee 0x148629f84b98076 0x2a41ae87770856 0xac379810886bb)))) (q (q (q (w 0x55c0a68077051e 0x1ddc2f287f88857 0x16b4124807f0baf 0x10ac0ab825b0412) (w 0x10ae1ae80a90eee 0x254033804b0771 0x171c2eb84f1011e 0x7dc03643b98eee)) (q (w 0xb941dc85ad0532 0x53421581f1005a 0xb62cd80a906ba 0xb7c0e381c30559) (w 0x14fa036c3ed0d3e 0x1f6c12341c38266 0x55c0d2820903ca 0x159c172806d0fc6))) (q (q (w 0xb4095812f0386 0x104a016c0a90eee 0x5243e8406d8eee 0x71e14982ac834b) (w 0x340f981a5029a 0x1fc0a8815300da 0xa4a036c09d0b5a 0x7cc156806b0056)) (q (w 0x4ac099853f001a 0x5440b5824b00da 0xb6054802d02a6 0x1b63bb855f0f5d) (w 0x8aa0d2c3df0a39 0x13ac23c873d0c92 0x18dc328847d0b8e 0x7d40aa81bd0efa))))))) (q (q (q (q (q (q (w 0x1fc28b41558396 0x40c02f80cd0182 0x1dc0ab405f8212 0xb9432a83ad00be) (w 0x5241a982ad02aa 0xb42ab83530d52 0x123a02fc7770102 0x12cc25a849302ca)) (q (w 0x1e4c228818104ae 0x118c253859b07ae 0x55610b847d0a26 0x52435482ad03ca) (w 0x1ddc04083f50aae 0x55c01683530466 0xb41a9853f05ca 0x148202fc05f0266))) (q (q (w 0x5520b2c7770e1e 0x1ddc1fa80810466 0x7c40f2835302ae 0x17c0b2814d055a) (w 0x55601680810aae 0x16b210bc12f0acd 0x14ac14c807f0bae 0xc042f142df8446)) (q (w 0xb7c14981bf0caa 0x6942b4435d8eee 0x55413f835d025e 0x1ddc040802d0aae) (w 0x794214405f80be 0xfcc3c08159055a 0xd4c354814906a6 0x1ddc040802d0aae)))) (q (q (q (w 0x1ef4393415580be 0xa4c0e28067006e 0x10a40f282ad05be 0xd4c1f9878102b2) (w 0x17c0aa8165029a 0x1ddc040802d0aae 0x1dd2016c155042e 0xec3df405f813a)) (q (w 0xe242d641558266 0x31403b8212834b 0xa4e0d2809d0532 0x84c0088225018d) (w 0x27414c837d0592 0x186216fc3890b5a 0xa641bd80c506b2 0x1ab21aec1a5013a))) (q (q (w 0x17c16481490022 0x92c1be833d02d6 0x155c2d6809d06f6 0x55a02fc3810712) (w 0xb941c485ad04b6 0xb2604e81a484b7 0x5341c0825b04c2 0x17c054814d06ba)) (q (w 0x17e01683810102 0xd4c1c082df0aad 0x5341c0829284b7 0x96c2ab814d06ba) (w 0x204016838100be 0x17e04e8184805b 0x8aa0c2c09d0485 0x11f439e84eb05f6))))) (q (q (q (q (w 0xea411542438b92 0x1cf427583ad0bb6 0x1724121847d0caa 0x692115c7770386) (w 0x96e0e58243830a 0xe0412d82c90fad 0xb405481490456 0x19541de85308457)) (q (w 0x1ddc387825b8972 0x61c35642618456 0x2741bd824b067a 0xe0412181a50527) (w 0x2a40e5822b04c2 0x6f431b422b805a 0x98635482ad03ea 0x75c36d80450a6d))) (q (q (w 0x5640c7801f02aa 0x54c0a8877d061e 0x2a40b2814904c2 0x129c2e3847907e2) (w 0xb4115877708c6 0xe2403641658396 0x17c0d2406d8e1e 0x8ae104815680bf)) (q (w 0x7cc3e842618d16 0x53413082c9801a 0xee216fc1cb05ca 0x7140c285ad042e) (w 0xb7c13081f1055a 0x72c0168165029a 0x7cc0e341c58152 0x7120e3c15302a2)))) (q (q (q (w 0x71c0c285ad0712 0x53401681cb05be 0x1df20e2c1650152 0x8c07f42df82e2) (w 0xa3c03b830f0032 0x7cc30d830e85f7 0xb9417d82df001a 0x9d217dc3f1029a)) (q (w 0x1b6c02287e50e8e 0x7c253847b03a6 0x79431b8463031e 0xb7c0fb8223055a) (w 0xfc417d81c70d16 0x72c054814d038a 0x5960b2802d0eee 0x129c29f87e302a9))) (q (q (w 0x5562e3846308f2 0x92c099803b0f79 0x9820e2c1830a7e 0xb9416482238396) (w 0xb43bb814902aa 0x96a130c0a902ca 0xb43bb81cb0486 0x90e130870f0152)) (q (w 0x11e41c0829300d9 0x1c3c12185c704b6 0x1b613080a90eee 0x71c0e584570d15) (w 0x984054806d029a 0x12042ad4243805a 0x9fc121812f0aca 0x7dc11181f1055a)))))) (q (q (q (q (q (w 0x1b40a681c70d16 0x59401681cb04c2 0x1e4c39c406d8152 0x16d4111c5bb0b72) (w 0x72c34581f70487 0x95a12dc6750a1a 0x1b441dd8219096e 0xaf42dd83d70446)) (q (w 0xa6403f85ad06da 0x137c28d82330492 0x11f433a850d0b8e 0x9fc02f85b50426) (w 0x5dc3be8183055a 0x72c0a4825b02a6 0xb40b280810eee 0x55202fc06d0152))) (q (q (w 0x88a0a9c1650eee 0x5562da86750a1a 0x5340e3868b03ee 0x2a4036805f02a6) (w 0xb40b287770396 0x97c2ab402d8af6 0x1952016c081005a 0xb542d8405f8d4e)) (q (w 0x1832036c5bb0ace 0x8bc2704081841a 0x3843214153841a 0x100a0bbc1a302cb) (w 0x5920c5c16b0316 0xa2c1568157037a 0x1ad41f9818b052e 0x97c1458149055a)))) (q (q (q (w 0xffc076806c82cb 0x2a40a98165052e 0x14e2036c777005a 0xe9401f8389076a) (w 0x84e0f880668317 0x45401d818b029a 0x33400b801d01da 0x68c3068643048a)) (q (w 0x13ac23c81570512 0xfcc23e85c70f02 0x2a40a9806d052e 0x13d2036c777005a) (w 0x2742d683890bca 0x1b40a887a100fe 0x2a412f802d0eee 0x45401d853e80db))) (q (q (w 0x69402f418b819a 0xa2c0a482ac8447 0x6160c28222845f 0x7d40de818b0519) (w 0x6140e5825f045e 0x1b42e3847904be 0x72c3bb802d0152 0x97c0e2822e830b)) (q (w 0x2a40c28777005a 0x1ab41ac80c68317 0xe04125837b030e 0x62c111805f013a) (w 0x1ddc054825f030a 0x61614586b4818f 0x55c3cd82890559 0x97c0c5c68b040e))))) (q (q (q (q (w 0xe041ae41c5829a 0x7140f9822f00be 0x2a412f80c7029a 0x1b40e58777005a) (w 0x31e14487f480db 0x1f7c00b801d00c1 0xfbc0c3822f0c82 0x54c21e86c50f1e)) (q (w 0x97c10686bd052e 0x70c03640618256 0x10241c48450830f 0x3404e818d0b5a) (w 0x55c3d0816b03e6 0x1f0423e82970a26 0x184097877702ca 0x4ac0c380c70396))) (q (q (w 0xb4054825f00da 0xb4095818a80c3 0x8bc2b3409d8396 0x61c030809d03e6) (w 0x2a412f806d025e 0x1952016c57b005a 0x19ea030c5e30ee6 0x8a42cd406d85fa)) (q (w 0x2a6191873c813b 0x48a0b2c5c300bd 0x15439e418781b6 0x55c01281c08317) (w 0x8240b586290bd6 0xfb404f82490496 0x70602a86da82d7 0x61a036c06d0e79)))) (q (q (q (w 0x1b41d241c3813e 0x4e42ab406d805a 0x70c3b9806d0a7e 0x11f4275802d027e) (w 0x1b42a1816480db 0x51434b406d813a 0x1863f8806082cb 0x49412280e90685)) (q (w 0x5ac3c08047024e 0x11c38c40e987da 0xdb415c86de82d7 0x13ac17684db0b22) (w 0x165409a83e108c2 0x8a42a5855b0b32 0x3342d6877300c2 0x4942f1807f013e))) (q (q (w 0x3a4023816b024e 0xb40a28165038e 0x11c36e40e980da 0x7163f886548387) (w 0x92c04f809d00c1 0x71c074817102d6 0x1b40a281cb02ca 0x59403640e9805a)) (q (w 0x167c2ca4171805a 0x8a42a5859d0ab6 0x4942f180cd00c2 0x5142d6804702d6) (w 0x11c04f812680c3 0x5140b880e900c2 0xb43b8806d005a 0x1fcc148821a80c3))))))))) (q (q (q (q (q (q (q (q (w 0x96406d8125002a 0x184016813f04be 0x3a602a861280db 0x17a0b8c2a900c1) (w 0x150c3b9859b0452 0x1b6030825f00da 0x1b40e3c09f0d45 0x86a036c171005a)) (q (w 0x11c09280170426 0xb4036814500c2 0x153403885a080c3 0x16dc15f85a50b52) (w 0x136c283869306da 0xf84275850b095e 0x1c60f5819e80db 0x9c20b8c2330f89))) (q (q (w 0x8a4139419f8452 0x7d6114826e83d7 0x4b2103c2290bd1 0xa6c2fe412d853a) (w 0x95e114867e8427 0xd9a12dc2290f59 0xf6c3a0425f8796 0x9be114851e84c3)) (q (w 0xd42101c3cd0405 0xf2c20b4271853e 0x9d60a185f484e7 0x1e92146c13f0cdd) (w 0xa6c18542938452 0xa7614e869c852f 0x18ba061c3d50185 0x4bc12f42c98452)))) (q (q (q (w 0x98614f826084bf 0x1cd216ac0210c15 0xaa410682490236 0xaa617e860a8237) (w 0xe9216fc7830059 0x101c15482b90c02 0xfcc03f8245059a 0xbee00f8128848b)) (q (w 0x9e413d81ad048a 0x1dcc09585ad054a 0xb4030811b0286 0xc2e3c9845c848b) (w 0x1b2154c2a905bd 0x1fc11985e30bce 0x17c134811f0552 0x514152827b035a))) (q (q (w 0x50c3b9812b027e 0xb4030811b048a 0xb4152827b05f6 0xcc42dd405f80c2) (w 0x16b43b985b10cd2 0x46c06681430256 0x18402f80eb0bc6 0xc2a02fc02d027e)) (q (w 0x13b43b1860304fe 0x48c04c8773074a 0x18401680e70bc6 0xa2c3b0406d80be) (w 0xb54092411b81ba 0x26439f40eb81d6 0x46c075806d0a86 0x1b602f8061005a))))) (q (q (q (q (w 0xb403680e70c7d 0x107a02fc05f00c2 0x54c36280e70c82 0xb40e5805f041a) (w 0x178410d406d80c2 0x17e030806d00be 0x1b60a2818b0bd5 0xb4036811d0e45)) (q (w 0x18439f805f00c2 0xb6016805f013e 0x17e0668519040d 0x156a030c0e50cad) (w 0x1c12036c595076e 0x7a43c840998516 0x46e1c4859281d7 0x1b6a08ec1a704ed))) (q (q (w 0x1334161411f80ae 0xe437f83f905a6 0x166c1f285d30f86 0x16ec2dc85b50a7e) (w 0x145c2e5852709f6 0xe8437385908073 0x156c03680d109ee 0x33c0cf406d8b2a)) (q (w 0xe043224153850a 0x9fc0c781f48317 0xb60168580848b 0x47213bc1a70f71) (w 0x47615681ed01d6 0x69c2be874f0e25 0xb413b811d0546 0xaa60f7876c823b)))) (q (q (q (w 0x59c07582950559 0x9dc08e824b0492 0x6740ab40eb805a 0xa9c12e82a10482) (w 0x3ae01680eb04b2 0x3ac08ec09d02a9 0x4c43f7852e8483 0x9660d586368497)) (q (w 0x7dc1f8802d0482 0xdb415c80a88483 0x2742e384df0712 0x924123807f03b6) (w 0xb40f785ad0482 0x96408e424181d6 0xe208ec3f103ee 0x5640ec830f013a))) (q (q (w 0x91c03f857b0496 0x71c08e82490532 0x3ac1f8824106ca 0xb40f781e90556) (w 0x137c04e85c6823b 0x1fc196838906d6 0x121c10485bf0882 0x47401680eb0b5a)) (q (w 0x76c05441c787de 0x924220824706ee 0xfbc0e384870412 0x2a608e802d03de) (w 0x71e0f681e90455 0x71c12381db0905 0xb40f7811d0152 0x1e7411481548153)))))) (q (q (q (q (q (w 0x2a40fb859b07e2 0x15ea08ec0eb005a 0x88c39e813f0bca 0x16b404e83890256) (w 0xd94095803882ab 0x166c11480eb02aa 0x55404f857b0f3a 0x3ac05482ad005a)) (q (w 0x564124807f07e2 0x145a01cc11d048e 0x5142bd809d0e92 0x92403f80390296) (w 0xab409580eb023a 0x1e1c19040398152 0x2a404fc73d00ae 0x1c40ab411d805a))) (q (q (w 0x53405141558412 0x15f40b381550492 0xab401c811d028a 0x1662051c02d0152) (w 0x11f4114857b00da 0xddc3f684eb095e 0x1e9c1f785e30882 0x28c02481df0356)) (q (w 0x15f40b381550492 0x4740a58145029a 0x2a4156812b0072 0x19a01cc0eb005a) (w 0xa9402481df0032 0xb401c811d0546 0x7bc239873c8073 0x125c243820907e6)))) (q (q (q (w 0xb40b685f3048e 0x1c404f40398072 0xe4153802d0436 0xe60a380fe805b) (w 0x77a024c2b90459 0x1b60d586290c6e 0x102a038c4e90785 0x112c2248667060a)) (q (w 0x19d42e6808309c6 0x28e076860a813f 0x15c42ae81530b21 0x3ae0b884bc8153) (w 0x16f208ec4ad0525 0x69c0f141538802 0x59e314812482ab 0x15e20b6c30d0605))) (q (q (w 0x5c62ba85710672 0x71e1e780d9073d 0x15ea0ecc1650e79 0x1e8a0edc5b10bf6) (w 0x8261e782290f92 0xcb428181890e2d 0xacc1e141898cea 0x62432d421b8562)) (q (w 0x6261e782690452 0xf3c0b084a303ad 0xfb418980708447 0x34c10440718c22) (w 0x1fc3404209850a 0x19641bd826d0aae 0x30c2c7832d0312 0x19d427182ed0672))))) (q (q (q (q (w 0xb42dc83cf0452 0x76c2dc4189879e 0x138c2d3818903b7 0xeb41e782290cea) (w 0x18b421141898b62 0xcb41ce82e7027e 0x8a433a84e30d0e 0xf0c189857b079e)) (q (w 0x1a1c1968355038e 0x138c10d83c5075a 0x8a40c480710cea 0x61a0c4c5b1079e) (w 0x76a0c3c1490136 0xf3c114867509c6 0xd6c1cc81870b4e 0xeb40c483c50436))) (q (q (w 0x1c6c3528122830f 0x138c2d883cf0136 0x4620e3c3cf0cea 0xa0c18b809f01ea) (w 0x36413986990502 0x169c2bd85b50b1e 0x11e433a84e30bf2 0x16c41e782290b8e)) (q (w 0xe640168149038e 0x1c41e783810452 0xeb41e2821b030e 0x1552038c18906b6) (w 0x171c19c84f10ce2 0x17c43bd409f879e 0x83434640f5841e 0x11411141878cda)))) (q (q (q (w 0x71e1c882ae8313 0x16e206ec0dd0279 0x4f61e7831d05da 0x4f609e84a503a5) (w 0x166c0edc28b0955 0x7cc01f813c841b 0x99415c822f03ca 0x9ec0c7876b06f2)) (q (w 0x83e29285810516 0xdfc01f82b90279 0x8bc05981e503e6 0xe640a4826501fe) (w 0x10e42d3820f06b6 0xa2c13d818f04f2 0x27a09ec5250b02 0x8ba04fc12b0292))) (q (q (w 0x643f982650e1a 0x38413c820b04f6 0xcb42d3809f0516 0xeb409e84e90d12) (w 0x1494070827b0032 0x55c14580810f76 0x9e4105827b0346 0x8342cd828b01c2)) (q (w 0x16c41e280710436 0x168c13885848103 0x16cc111858c813f 0x7dc04f8339008a) (w 0x33413d8279031e 0x138c23a8477073e 0x160433a85270a52 0x76c0c3876902e2))))))) (q (q (q (q (q (q (w 0xeb42cd828b0f76 0x1a2419683c500e2 0xf3c04083ef09d2 0xd6c34340818b62) (w 0x1c42cd409f86aa 0x1c40c2808080e3 0x5842c74071878a 0x6242bd40818b6a)) (q (w 0x19aa09ec5b50b1e 0xf3c2b541718136 0xb61e7802c830b 0x45a089c3cf0225) (w 0xf3c1b44117879e 0x6261e783e0830f 0x46208ac3cf0229 0xf3c1ce4119879e))) (q (q (w 0x83e1e7836c841b 0xdaa115c3cf06dd 0xf3c1d14241879e 0x9261e7831c848f) (w 0x1952125c3cf0b95 0xf3c3294259879e 0x9c61e784c284bb 0x1732139c3cf0d05)) (q (w 0xf3c2314277879e 0xa661e785268503 0x171a152c3cf0ce9 0xf3c29442ab879e) (w 0x95e1e78256855f 0x1d5216ac3cf0a2d 0xf3c09642df879e 0xbee1e78356825b)))) (q (q (q (w 0x117a181c3cf0901 0xf3c2a74305879e 0xc4e1e783348617 0x9ba109c3cf0425) (w 0xf3c3f6426f879e 0xcd61e784ba863b 0x1d2a1a1c3cf0809 0xf3c16e4351879e)) (q (w 0x20e1e7808285bb 0x19da043c3cf010d 0xf3c0e24353879e 0xd5e1e78660838b) (w 0x83a1acc4e50555 0x3ac2b6435b89be 0x121411540eb8a92 0x6a43ca842486bb))) (q (q (w 0xd2c03a84c486cf 0xd3c03784c480eb 0xd2e23c82aa80df 0x1f4c07f434f8232) (w 0x40405e806a86d3 0x89405c807a86d7 0x64083810506be 0x1ee070827b04f2)) (q (w 0x48a05cc19704ad 0xcc40c241078286 0x88611086c086bf 0x7aa051c0270145) (w 0x8fa0dac1bb036a 0x28c0d7436d83fe 0x165c10985828147 0xcc411541af84b6))))) (q (q (q (q (w 0x8261db820884b7 0xa921b7c4df0455 0x11408c424d849a 0x46418d822a8733) (w 0x3440964119848e 0xc6e1d98188825b 0x9ea07dc0fb00d5 0x7a43a9439d8516)) (q (w 0xaba0cec19d0512 0x5cc0ee42898a0a 0x6be25381ae82e7 0xe7e11487150b05) (w 0x13221d0c7e303ad 0xaaa1c3c383070e 0xe8e15f835b86b6 0x106a1d2c4df0555))) (q (q (w 0x16ac2ba42898512 0xa021dac3d3041e 0x3642cd41af835e 0x1a1414043b98b62) (w 0xef622284328777 0xcea12bc1ff04ad 0x8ae107822b0692 0x1772007c147001d)) (q (w 0x60e0d481df0306 0x1aa19dc0450491 0xd741ec43c3829a 0x224120435d812e) (w 0x22614c84dd04b2 0x16b212dc2bf04b5 0x1e7c13d43c58596 0xf360f7873c8797)))) (q (q (q (w 0xd3a189c3b30625 0x83a1a7c10b0e9a 0x151c05243cf8116 0x183c11987150286) (w 0x1d942d3857b013a 0x17da119c02d0b1e 0xf4e0a281ef0dda 0x42c1eac02d0ed1)) (q (w 0x51437842338466 0xf6e1c4818887af 0xab203ec07d0191 0xf7e0a681f304ca) (w 0xd0a1f0c29b0bbd 0x42c043429f853e 0xd0e1148356810f 0xed204fc2b3013d))) (q (q (w 0xa6c111435786ca 0x4f63bb813c8447 0x10fa1b2c4c10b59 0xa0c22d43b58c76) (w 0x91c217878a8507 0x100e198862287ff 0x10162a286f70ae9 0x10262a880850b11)) (q (w 0x3be07780170211 0x164213bc25504ed 0x102e2b885a101b2 0x169a0b9c1a102e5) (w 0x40a0d0c57b008a 0xecc2d040ef81de 0x105e15f81868827 0xd161d483450755)))))) (q (q (q (q (q (w 0x19c03281470025 0x19636181888027 0x9ea1acc3590185 0x65c137441f803a) (w 0x10963ea85888847 0xcc41af86730499 0x10ae31980708853 0x832048c09103f9)) (q (w 0x5e41fc41fd865a 0xe541bd41798302 0x1640f14181867a 0xf860cb83e0885f) (w 0x922037c2d900dd 0x12840cd42d989a6 0xd2e1a581148337 0x1c2221cc2870fb9))) (q (q (w 0x133c177443d850e 0x14ea0ddc3070376 0xec2bd42ef8806 0x15c0aa43078a7e) (w 0xc8e1e2832282ab 0x41a1dac6e30769 0x15fc1cf41078136 0xfb4312439f8e2a)) (q (w 0x51439d8232878b 0xf54016809d0e2a 0x13c0a28124813b 0x11060a2863e8807) (w 0xdaa224c2a30d55 0xe241074147828e 0x36c304436b857e 0x112e12a823c81b7)))) (q (q (q (w 0x4621c7c38f079d 0x1812047c333011e 0xc1208cc3af0762 0x5ac2a14305832e) (w 0xd2e022834a875f 0xeea047c0d7011d 0xa6c12b81ff039e 0xd061a085ba8537)) (q (w 0x16ea105c20b0b75 0x10fc2dd43b18876 0xf3e1f685ba8777 0xfca1f6c42d0899) (w 0x10b410843f3885a 0xd1e21683468423 0x16ea19ec33d0b75 0x10b410a433f867e))) (q (q (w 0x10ee31985ba842b 0x16ea1f8c42d07e1 0x13a42dd443f8d12 0x11462168690889b) (w 0x16ea22bc5bd0b75 0x89c2dd445b8e42 0x117e29685ba844f 0x1502230c42d0d61)) (q (w 0x1e642dd4463885a 0x11f6216879288e7 0x16ea240c7170b75 0xf1c2dd44858f4e) (w 0x123e2c385ba878f 0x1442249c6f90b75 0xe2c2dd4497885a 0x90e21682428717))))) (q (q (q (q (w 0x16ea038c0710b75 0x8242dd415382a6 0x128e216875e8413 0x882051c42d0145) (w 0x10b436b4221885a 0xd162168344894b 0x16ea215c42b0b75 0x10f42dd442d8872)) (q (w 0xf161e285ba8873 0x16ea1dac3b50b75 0xbb41ff41818302 0x1e0c026873c87ff) (w 0x1643098154809b 0xd62026c02d009a 0x13202cc09d076e 0xbec0f5404d81ce))) (q (q (w 0x34e06983b7050a 0x14e02981ab03c5 0xd4a05cc1ff0171 0x39c08342fb826a) (w 0xd661d286ea86a7 0x8e2035c77900d5 0x5ba005c23b0016 0xa6c1a7423b8802)) (q (w 0xe9609785608537 0x53e1f3814f0865 0xaf616b82bd07ed 0x84216bc09d0cf1) (w 0x84613c8103044a 0x18221b7c36f0555 0x183c07380a50286 0x88415643f7805a)))) (q (q (q (w 0xb42304221805a 0x1b8417a831e8803 0x8cc36a824a85eb 0xb4053443d862a) (w 0x12be099853a895b 0x12b4116c3770459 0x4060a4810086ef 0x14f4099803b0495)) (q (w 0x8b401680a48077 0x8cc024836e845b 0x16b403f832d062a 0x1261bb822d0136) (w 0x8b614580e10795 0x78a1bbc0550c41 0x15c39786a10bce 0xeaa02bc049005a))) (q (q (w 0x1bba0f1c2fd01c6 0xed407f43cb8092 0x4060a4802d0202 0x58411f81ff0fc1) (w 0x11e401d829f0b1e 0xee14c84750556 0x15b42b7816106d9 0xa6423a803b0aee)) (q (w 0x165c06c829a8077 0xa7e2bb858b0b5e 0x58411f81ff0b35 0xa6423a829f0b1e) (w 0x160403f822d005a 0x1a8402b83150466 0xb4053804903c6 0x10fc1b0810483c7)))))))) (q (q (q (q (q (q (q (w 0x9ec1f780190762 0x8b614580e10d6a 0x1dc22780f50775 0x41407f8363015e) (w 0x5600a86da81eb 0xa8c057818d02ad 0x40414781bf0542 0xfbc00a85db01ea)) (q (w 0x524208822d0902 0xf2c02b86a102ea 0x2840f18049005a 0x120200ac02d014e) (w 0x9c012839d03c6 0x1a8400a82ff07de 0x5601680a70092 0x541ba839505e9))) (q (q (w 0x5601680a1014e 0x1cf400e803100c5 0xf0a02bc5c50292 0x55c39e80f583e6) (w 0x15c07f828f0522 0x2cc05b85c50062 0xb40508149014e 0x3439e4031802a)) (q (w 0xb4050801500af 0x8541f682308167 0xd1c03840b788ae 0xb423080b68203) (w 0xb8400d842b0436 0x40c07f80110566 0x640ab802b0292 0x2cc35480ff005e)))) (q (q (q (w 0x2840a480a7016a 0x460188015005a 0x44065863d0e15 0xc401680a10292) (w 0x1ae4228803a8023 0xee016807102da 0x16041f9823b035d 0x116c0a983ee8167)) (q (w 0xec180839d0166 0xfc014830d056e 0xe7c2c0805b020a 0x7a401781bd05ca) (w 0x52415681e5005a 0xbe1ef873c8053 0x29c03f802902ae 0x1dc0588031002a))) (q (q (w 0xb4050801100f2 0xee00a873c8053 0xa435480f901ea 0xb40508011015e) (w 0x1c2c02b80ca8023 0x52414886a901ee 0x8c41b083ec8053 0x55c0778071042a)) (q (w 0x18c0f882a7015e 0x5c00e814900ce 0x38c0708029005e 0x28400a80310022) (w 0x5601d802d014e 0x5e15a83c10201 0x2b2014c08b0895 0xbe18480ab00de))))) (q (q (q (q (w 0x902018c15102e5 0xc64107403b80ea 0xb2c26385ac807f 0x80c2d640578572) (w 0x1340958145027e 0xf5401687670e2a 0x8a4119859b062a 0x83202dc4ef0532)) (q (w 0xe341c2865d0e52 0x110c08c40638662 0x19e04e82590652 0x92423483290589) (w 0xaac12584d30126 0x2f4035406f813a 0x38401c406b8efe 0x159c145803500d6))) (q (q (w 0xe5c1a9857b025e 0x159a01cc12b0b8a 0x4cc09b857b01ba 0xb5c01c853f00d7) (w 0x16c201cc3810b62 0x14fc03583810cf2 0xc44365406b813a 0x52403580e50d7e)) (q (w 0x1ae2e283970516 0x16d431181530201 0xcb41aa8321002e 0x41418382230a1e) (w 0x9c2c0805b06f6 0x69c00f80150032 0x195c1ce81f7031e 0x163c145814901ba)))) (q (q (q (w 0x5e070806b005a 0x124c1e780250e61 0x4bc2bd4019835a 0x27415240258ace) (w 0x1d61f285b880d7 0xab203cc27f03e9 0x1ec2045c1dd048a 0x27412c40ab813a)) (q (w 0x2c604e835e815f 0x2ce04e81610051 0x2d62bd81a1069d 0x74a05bc09d03a9) (w 0x2740eb40bd813a 0x37604e81128197 0x45207ac09d022d 0x27411e4103813a))) (q (q (w 0x45604e82388227 0x92a08bc09d047d 0x27412e4145813a 0x5b604e827082a3) (w 0xa020b9c09d04e5 0x274155418d813a 0x6f604e82ae835f 0xb520dfc09d0671)) (q (w 0x27420641d3813a 0x75e04e82e283ab 0x97a0f1c09d0615 0x2742734203813a) (w 0x20e04e8082841b 0x6120e2c09d0389 0x2741d04185813a 0x86e04e83a2841f)))))) (q (q (q (q (q (w 0x222114c09d0511 0x2741ad4089813a 0x8ce04e8312845b 0x9da11cc09d0499) (w 0x274048423b813a 0x8f604e84048123 0x10a211fc09d0df5 0x2741a54241813a)) (q (w 0x23e04e808e848b 0xdba125c09d05f5 0x2741ac424d813a 0x97604e839884b3) (w 0x2a12fc09d0c3d 0x274014400b813a 0x63425881128053 0x2762c785810102))) (q (q (w 0x5b403f81210e79 0x163c12a85d901ce 0x76c2c04121805a 0x134c123833b0f8e) (w 0x1ac0d782ed09c6 0xf1c1bd85b1065a 0xb2c2dc85a70572 0x69c24381dc83b7)) (q (w 0x1604012826083bb 0x12c408b815903ba 0x7dc016858f031a 0x4403f857b0b4e) (w 0xb2c10580ed091e 0x14fc243876c8023 0x92419d803d0b02 0x134c00885b105da)))) (q (q (q (w 0x169c15c820b035e 0x4616585b90af6 0x155a0eec2f90c61 0x4860738121020e) (w 0x460fb80190022 0x16c2090c1f70241 0x17141b9820303ba 0x9f20eec07f0702)) (q (w 0xde407684850022 0x4bc0e942038682 0x77410182498f8e 0xb400a80a10ace) (w 0x159a050c07f0af6 0x1fc08580150492 0x163c12a809c83bb 0x14543c1409d805a))) (q (q (w 0x9f400f8027024a 0x272013c0e70242 0x26c2ab8027009a 0x27c1e4402780fe) (w 0x18c41d3864f05fa 0x77400a834101da 0x9e013857b0142 0x61204ec0ed091d)) (q (w 0x27e2d887c70bc6 0x5c1ce87790c35 0xb3c170809f0292 0x1c6c01c832d06fa) (w 0x5e013842d013a 0x2ba050c79f0739 0x178c04f812f0316 0x5c050809f8ace))))) (q (q (q (q (w 0x45a00bc027013a 0x1d440fb85810102 0x4b42b3828b0cae 0x163c00b8557010a) (w 0x12c40d784790b62 0xb4013809d031a 0x5c070809e802f 0x40200bc027013a)) (q (w 0xdfc309807b067a 0xe74008801f06fa 0x27400b828b0cae 0x138c035407b804e) (w 0x441bf832d0cc6 0x9c04e80170b62 0x832008c07b0ace 0x160430985a70342))) (q (q (w 0x4413e81a7003e 0x642dc807b0ace 0x2742d8810b002e 0x170c0e24011804e) (w 0x15ec3dd81070bc6 0x46013809d0022 0x155c3f4808503a5 0x1ee2bd802d0b1e)) (q (w 0x1ec01c81db06f9 0x39c2bd80170032 0x27400880cd01c2 0x1341fb4011804e) (w 0x6600e8466802f 0x83a013c26b0179 0x4cc2bd4039806e 0x61c26f81ae809b)))) (q (q (q (w 0xcb415c85ad0712 0x1ee36482fd0756 0x1c3c1d486e10d7d 0x1ec23380550096) (w 0x20401c404b85fa 0x129c233801f0802 0x16041f886cd031a 0xb417e843b0dfa)) (q (w 0x2ba00fc2fd0baa 0xc7c15c835d0bfe 0x16b40258467006e 0xeb4196801f005a) (w 0x15ec17e83ab0752 0x6600c846700aa 0xba00fc341074d 0x3742f781890006))) (q (q (w 0x11fc23c84f1015a 0x1532001c0850262 0x13429f402f84aa 0x12e1e784808073) (w 0x2c2026c4b10319 0x43c08686eb07ba 0x276193838680f7 0x27e15f82d9035d)) (q (w 0x2ba050c3cd0b01 0x1812056c6050722 0x19e22180670722 0x712080c1310af5) (w 0x4d40ec87570bc6 0x1ea414641218202 0x4ac1d7834101be 0x8ea06fc1010242))))))) (q (q (q (q (q (q (w 0x163c0b284630726 0x37c0808139005a 0x1d5c12a81508243 0x163c09a80df0242) (w 0x58408940df805a 0x14540c685630962 0x1fc1e981c30b02 0x150c02783d704aa)) (q (w 0x163c09a812b0fd2 0x402090c0df005a 0x37e06f812106ee 0x406016826705c9) (w 0x187206fc0df0aad 0x64429141218322 0x63423d819f04de 0x3fc112860c825b))) (q (q (w 0x4c6070828f0056 0xd3a09ac4690995 0x51a09cc29b0fca 0x3dc06480fd01f2) (w 0x3413280150182 0x4ac06f81f307be 0x3bc05d80688183 0xcc082801d055a)) (q (w 0xac082406982ae 0x3de06086a88193 0xab413180c102ad 0x3e606f812b01ee) (w 0x3e401980e306d1 0x4ac07b82ad01be 0x1c7c00e80128067 0x3c1aa82b7006a)))) (q (q (q (w 0x3e077837b06fa 0x3c2e280bf0e89 0x2ec07d8068801f 0x541568263001e) (w 0xcc060812b01be 0x55a007c0c10d52 0x3c117826302ee 0x1f9a007c0c101be)) (q (w 0x3c060812b0262 0xce2ed80708027 0xcc10a84a50461 0x31407f810901c6) (w 0x98c03b80150056 0x37c0098157005a 0x3c0f880c10256 0x4bc2b380c10d52))) (q (q (w 0xbe4365400f8af6 0x3e00780388027 0x17d4015c01d020d 0x3e06f800f0256) (w 0xce1be837106fd 0xd60e986bb0309 0x222034c389015d 0x10c37f4077819a)) (q (w 0x2ee06b81d28113 0x160205fc1ff022d 0x60c2c040c1833a 0x51426f803e818b) (w 0x10c415e403f835e 0xea06fc2e908e2 0x137c16880090612 0x8b40e98145015e))))) (q (q (q (q (w 0x7a40184009835e 0x11bc24d4031805a 0xa4c08b825302c6 0xee0c684b103fe) (w 0xb5a05fc097017d 0xb5a077c5950236 0x25c0e940f78712 0x3ee04b858e81f3)) (q (w 0x13e2004c3890011 0x3fe1f580fd88e2 0x19a082c1df0b01 0x19e19385830652) (w 0xf6c19481c7037d 0xc9c1d9831b0b32 0x16b206bc0d901ae 0x46c18d41078bb2))) (q (q (w 0x4c601b825e8213 0x51e02b86d5069d 0x12820bbc5d90235 0x2720c1c19908de) (w 0xfc0e980430dfe 0xcfc025409d828a 0x13241c88064830f 0x2a032c3270652)) (q (w 0x744229872b02f6 0xa0c1828065093a 0x101a005c1ff088a 0x7a0bdc0bf02b2) (w 0x2bc0e983ad019a 0x62e04980f48313 0x74a0cec48f0b59 0x67e1c4807780ee)))) (q (q (q (w 0x2260a2808903a5 0x224049808d08e1 0x6540dc8418837f 0x1fc04b819c832b) (w 0x60430a82b6833b 0x162c04282f30aa6 0xe0401a418180fe 0x18a01ac3b305ae)) (q (w 0x754047825b012a 0x6bc27284df08f2 0x86c1c6832e80c7 0x91c04f810f0086) (w 0xc24047c00f0b5a 0x37a04fc0c305da 0x139404f821b012a 0xccc02d84fb035e))) (q (q (w 0x105c047800f0b5a 0x16b41c48063064e 0x6bc27284df001e 0x23e021818a80c7) (w 0x16c2009c0e30025 0x13ac03240958636 0xd0c2d080ab0112 0x74c27580d68113)) (q (w 0xc5c0fe409f8156 0x5141d9848109ca 0x27c1e78595035e 0xb404485950b22) (w 0x13ac0df80648113 0x102c01a409f8156 0x30e085809f0b42 0x30c2ca80670b21)))))) (q (q (q (q (q (w 0x1682044c02d0112 0x164204ec343013a 0x25c04e811b007e 0x163a044c0890b5a) (w 0x226044809d805a 0x45c06a80070075 0x11e40a281d3010e 0x7fc02d8475035e)) (q (w 0x30e06c8034810f 0x16b4061809f0b41 0x2241fa8087012e 0x119408c80ac810f) (w 0xc9c04780670176 0x21c2ca85910652 0x163c01681af08f2 0x2c0cc4067805a))) (q (q (w 0xcd40d9846b093e 0x13ac049808d04ae 0x11d416f851b0a26 0x111c302400b80b6) (w 0xcb421a83d10652 0x21e02d850f06f6 0x2bc19486ff0f69 0x2c19380870702)) (q (w 0x7fc049807f07ea 0x56c0db81e68017 0xbc4181825f040e 0xf4426884a900de) (w 0x11412283270dfe 0x63419584a70016 0x25c1cd83f503fe 0x16b42cd8093011a)))) (q (q (q (w 0xea005c067012e 0x74c130804301aa 0x19201dc3f5028a 0x56408b820108e2) (w 0x160429a81ef03c2 0x11d401b803d0086 0x16c0a2826109d6 0x2e005803b0156)) (q (w 0xdec2e280e30c9d 0x7fc0548623065a 0x11ec02d850f0b22 0x3f41f3403b831a) (w 0x7fc25183050866 0x153201ec05b0a1e 0x25c04285ad0076 0x2c033810b00fe))) (q (q (w 0x126401e81628077 0x354129800708d2 0x5140e9816d022e 0x7fc02d84750076) (w 0x1e1fa800b0b22 0xe0405783ad0cbd 0x19c03f8341078e 0x2e04b85ad000e)) (q (w 0xfa01dc015091d 0x159c01d85ad0712 0x42c0e980cd019e 0x2c003859b00ce) (w 0xe041df81528077 0xd040c4801f0c9e 0x3343a3819f0b5a 0x2c01d810b03a6))))) (q (q (q (q (w 0x1e04e8067000e 0xdc30980090b59 0x15c21e400b828a 0x25c00383890077) (w 0x1b64041403d813a 0xf42d6403f82b2 0x1d6a003c0070bb2 0xf60cb822908e2)) (q (w 0x1152009c2b10025 0x15442228255023a 0x19610385b88087 0x96202bc38900ad) (w 0x5ea033c59502ee 0x3c2d6805b08ea 0x1be01680070b1e 0x1bc041c3e30779))) (q (q (w 0x15c287806703fe 0xb42c7809700b6 0x64003800f0b5a 0x129c09080bc80af) (w 0x1e41564067831a 0x10ca037c1e5039a 0x81c03383e7043e 0x56c37f84f900de)) (q (w 0x11ec12780bf02be 0x35423a850f094e 0x16c0c6816d021a 0xfd408581ff0272) (w 0xb42c780970256 0x15c003800f0b5a 0x20c3c040578b36 0x2fc0ac808b03da)))) (q (q (q (w 0x11d4287847b049e 0x7fc02d818d02da 0xb42c780970256 0x1c2cd800f0b5a) (w 0x53a02bc0570b02 0x1bfc0c8846f09f2 0xcd416481f501aa 0x11ec02d850f03fe)) (q (w 0x9a033c15f031a 0x1bc033829b021a 0x63423d84a70256 0x7fc04b816d049e) (w 0x16b402d8475017e 0x9e016858f001e 0x12ba033c24f0539 0xe240a3407981b2))) (q (q (w 0xb42c783b9012e 0x64003800f0b5a 0x1b61e7806c8107 0x1d0c17583830c09) (w 0x8ac19685a70576 0x1bfc17384d90756 0x97c0af803d07a2 0x25c066810d01aa)) (q (w 0x129c0d784df0b72 0xe6c00785ad031a 0x16b404b810b016a 0x20c02b83f5001e) (w 0xb4003858f0b02 0x42c1dc80b4807b 0xf400785ad012e 0x20c003802d0b1e)))))))))) (q (q (w 0x9b4065403d8b02 0xadc3578159022e 0x334086872d05ee 0x129c02d8475012e) (w 0x21e00785ad031a 0x1574180801308bd 0x25c043825d025e 0x6bc23c83cf0b02)) (w 0x61c2c7800f0b5a 0x15c01e8083000e 0x13805a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(1,15827702762800020709401),(3,127006075519007),(4,47830903545878),(5,1040445315523797014),(7,1761313),(8,14429937778),(9,8523382152638465794079),(10,10604486807),(11,12550791327),(12,1794255),(15,990912328974418034),(18,10604478497),(19,4243210536553936068639),(20,1396163716931960857),(21,118208171548815),(22,183),(23,927825091356991543),(24,129208052736173),(25,968387732626915470),(26,968323949811458074),(28,10604380193),(29,69823103431138356519755798),(30,8634116660276251549727),(31,1040440371479773223),(33,65892065497159136855908374),(36,14161666199),(37,8671010161618616500338),(38,311),(40,113811198713927),(41,1058472368484507807),(43,127006076198943),(44,481935193209544730),(45,420),(47,747764146627700804244639965211),(48,120409074057373),(49,3800439150183182491674),(50,11142887295272188502030),(51,11437814539463432749087),(52,6174728224),(53,416),(54,129208119844978),(55,777481961162144929034837286951),(56,995415378846400626),(57,4206118886174890352646),(58,128650578813027),(59,8080070268882895757334),(60,8043428966921513721883),(61,103367400738063144695619599),(62,455616342022563348727372882056),(64,126456051392551),(65,127007486066719),(69,777481961752963220729441509426),(72,11437373171306787553299),(74,193528676941856),(76,120409073991837),(78,54),(79,355816809846538271),(80,13825876014),(81,70730241085226080816947315),(85,413),(87,6174736416),(88,517964540790104090),(89,11437445244293988343833),(90,7600770157349183897622),(91,1360113478899384334),(92,4243233054552609906714),(94,1360113478899417102),(95,93695994163116321102151711),(96,12550774830),(98,1058448728111824942),(99,842274296999182481),(100,8117414157133615939729),(101,1360112928808026126),(105,114860719424477891580616733),(109,96218006151325),(110,1288047087694594070),(116,127008023109791),(117,963870386419859479),(119,981902378993664032),(121,129207784661199),(122,1288047087694561294),(123,6107619360),(124,391843406298734618),(125,100061396852759),(127,513468638280433670),(128,95118293139601),(129,1288047087694594062),(130,96768432914478),(131,15503843414),(132,12987471700472470388768),(137,1396146674501730326),(138,1396146674501828646),(139,1396146124410372118),(143,15772278959),(144,17833574512392270791196678),(150,18136064257743956060880902),(152,11142477494095115051046),(154,21944745990),(158,8486322015905295753258),(162,17594266599438),(168,7718240312),(170,1035941726299537583),(174,1612345298024587305),(178,10671595665),(179,1058470167984726170),(180,127005338452137),(181,120407261962385),(182,30790016974870),(183,1040455772025569454),(184,968361341327909006),(185,47832447205401),(188,1612345298024603689),(192,39050737862767529169879832186316906519),(193,3910916933401425625094),(194,50583642456090),(198,432),(201,32340684347767820887670790),(202,13355924648405873598509),(205,1819512527466627115),(206,8080367521303252688919),(207,986336149297684502),(208,113260301246479),(210,1753177),(215,428),(218,1414190210337841178),(221,32946549349753919445041192),(222,424),(224,15772278943),(228,842274297200484497),(233,17594266632214),(235,6125438744705404038538038238920710),(241,26391433527334),(245,1414163272302936090),(258,108202661326189092844003375),(260,62678270173213),(261,102816485367922),(264,544750443698991235197847158899),(265,463901001410535438),(267,10469253151),(269,463919145969901590),(272,6936818041613542752371),(273,463901001343385614),(275,1017933926738862194),(276,58830449360938),(281,409875398806208543),(284,63779392602162),(286,981871590386171934),(287,837753099749113888),(288,56826413126651923451830359),(289,1666460520423514162),(290,355810211233259546),(293,5905817625),(294,47834259308566),(299,517946396431958042),(302,10551893420373029634070),(303,11142315338119445266446),(304,355810211233259542),(311,32989308600346),(314,118208171548814),(330,12685107368),(331,1396146124410445865),(340,12550791313),(352,3210111814629971255314),(358,1040455773099507878),(363,6107627552),(366,12987489725870190493728),(367,3383355),(375,111833681743350910123655184),(385,481918149437308975),(386,3947868974391784497183),(391,129207784276138),(398,193524247789600),(401,127007485706326),(410,517946946456313882),(416,120410953375858),(418,986405979695562867),(423,247715023680618510),(424,193519952330781),(427,846816880043695580120248672326),(434,10552501410720838311962),(435,1058470169864003759),(437,1540287703248658454),(443,13892837533),(453,8670956114024571551858),(455,1540278906014588953),(462,102815746990234),(466,981870486713802783),(476,119859249930267),(478,203417369460786),(482,129208119681138),(483,986407080079573106),(486,13825876143),(487,129208120270962),(491,113810125013137),(492,10551929453568162258958),(493,193520221216800),(495,103365435662481),(496,91277847448039477437923375),(504,15436898419),(505,15705333875),(509,1612398074918617126),(510,103365905481785),(511,7343088965789655503642497999257626),(512,102815746965619),(513,113810125045905),(516,8043600154838469697559),(521,119860592615502),(527,103366643761295),(528,129207784399023),(529,481918149437284378),(530,8043618185727237677083),(534,102816485163122),(535,8486434619096563007647),(540,102816485294194),(544,10671571089),(545,213858702843927),(548,70124671235663605653512337),(550,124259646742642),(556,208914994790429),(557,8338914727845095194738),(560,842273197286178931),(561,79172689879056),(566,213308745809960),(567,27179237382),(569,1099002568590942322),(570,3449143),(571,3481903),(572,3514655),(573,3547451),(574,958579),(576,1017928976990388338),(577,15771762830),(578,120410953048178),(579,12081045679),(580,3547423),(582,218256548134952),(583,986406526230118514),(584,3187043),(586,113811198918822),(587,1040455773166624883),(593,113257550340174),(595,3547439),(597,103366643802269),(600,3547447),(607,13208332681418425950255),(608,10551929453568162258970),(611,396364600662482975),(618,3187027),(623,3514711),(625,3416411),(626,3514715),(632,3514721),(633,13892722763),(637,3449191),(638,3481959),(641,3416427),(642,3481963),(644,124807925784691),(647,3449203),(650,1040449725315760270),(657,2176963526717732093958),(665,86871620321313),(676,963870386016215063),(721,8486430115490425069607),(736,126454038577241),(737,1245273),(738,119311441690777),(743,1058466873409683663),(744,3099395317540793450536),(748,15503909071),(749,1695899),(753,14631010397),(763,932341340871843994),(774,12617998514),(782,234211372563578886),(786,15772434587),(787,129207314800782),(789,96216797241383),(792,120410617757883),(794,96768768606367),(796,113811198836895),(801,102815948423322),(811,102816283861146),(815,14765744338),(819,190221619118106),(830,113810125045910),(845,1058466873409683661),(849,10738720918),(851,1278045),(855,127008761258150),(857,12765664862997775114269),(858,129205234262173),(863,121510733349021),(867,932333094467485841),(882,13892845727),(890,1058448728716075162),(895,1842004685268148230),(896,1824007878944710662),(897,102816485294234),(901,12416549017),(903,86871888756769),(904,1414162722278776874),(909,1035946125889749142),(914,8523413693780991590574),(917,11437499272096421175334),(923,87971601817742),(926,1687696),(929,12617969311018801094687),(935,96768768688283),(950,102816149790865),(951,13355929156955920621615),(953,14362542169),(962,129206509101201),(964,113810192195729),(965,13355924648408021327914),(970,111613048217770),(971,1058449279075877039),(975,1695915),(985,13893157009),(987,101166882226237),(989,12550660253),(999,53198971783200660266270860),(1004,55616823422429918951276689),(1012,86871888822305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x12a043c0d90b61 0x16842098185065a 0x6bc23c808704ba 0x16b4016858f012e) (w 0x16040418007001e 0x4e0098057007a 0x120419681a50e85 0xf600785ad0b1e)) (q (w 0x45c12781590115 0x11ec02d847502da 0xe0c160404b831a 0xeac196824d0e86) (w 0x9b420d82e705d6 0x140c0d784df012e 0x169c06a80cd00d6 0x137c2dc803d07c6))) (q (q (w 0x163c00785ad035e 0x21e12787b6807b 0x5640c7811303d6 0xd3c01b81e103be) (w 0x16c23a80970256 0x3c2d6818d08f6 0x12a044c02d0b1e 0x2240958097007a)) (q (w 0x163c00785ad079a 0x4c0418057005a 0xf3404483b9000e 0x1b40098083000e) (w 0x1e2cd80570026 0xc12009c24f02d9 0x16e4016858f03fe 0x9c0b080be807b)))) (q (q (q (w 0xb400785ad0b1e 0x15e04b819e804f 0xf422d85ad013a 0x1c01683ef0b02) (w 0x65c11185b480db 0x7941fe81128107 0x16d4045c3e102c2 0x20c086842304fe)) (q (w 0x634253805b08ea 0x25c016858f0256 0x16b403680838b1e 0x1c1f7802d08b6) (w 0xf62c0803d0b72 0x162411980350b59 0x1b6016803d084a 0x16b4047c0350b61))) (q (q (w 0x6bc23c83b90982 0x16b201ec03d00da 0x160401e800f0106 0xf62dc8007005a) (w 0x10dc219834d066d 0x143c0ff824280db 0x16b2041c00700b6 0xb4041845b00ae)) (q (w 0xee4003809d07de 0x1b41f285b480af 0x116c0ff800109ae 0x16c287802d0736) (w 0xd42d740018b5a 0x24c000808e8107 0x13040e985ad011a 0x11e42dc83ef00ae))))) (q (q (q (q (w 0x6003809d035e 0x169a02bc0070b69 0x6941b584c700a2 0x25c01e810b0072) (w 0x6bc26f858f0b5a 0x15c0168001001e 0x95c31580be8003 0xd3c01b805b08ea)) (q (w 0x7bc29f403d812e 0xc3a028c1330112 0xfc400080310356 0x542b34031800e) (w 0x2200ac10b091e 0x542d68009812e 0xc406780cd0772 0x60a00ac02d0b1e))) (q (q (w 0xcd412b808d0366 0x11e4081858f000a 0x105401681af03a6 0x1600a80010396) (w 0x2bc1d685cf0e35 0xc61a083c70702 0x1fc01880fb0b59 0x1c016800503a6)) (q (w 0x1682002c001002a 0x16b404f8035023e 0x40e98005012e 0x16016858f002a) (w 0x5613085a3022d 0x6440be82510c39 0x58411182130e56 0x13e426c806d07ce)))) (q (q (q (w 0x105406a81110dfe 0x25c049839b0a1e 0x41f880f3002a 0x160402d847503fe) (w 0xc60168007000a 0x1cac10e829708d9 0x95c2d181910886 0x540188245066a)) (q (w 0x1604000802d01e6 0xfc4002805b08ea 0x48200ac1ff000e 0x73c395821d052e) (w 0xcd412b808d0126 0x541dc81d30206 0x6bc23c858103fe 0x56002805b08ea))) (q (q (w 0x98401b86270b4d 0xc6066819d028a 0x173c34d85c50a99 0xd041c080af075a) (w 0x1fc04285ad078e 0xc412281d30982 0x169a018c1af08f2 0x5841fd4057848a)) (q (w 0x3fc02b81810066 0x23404980370b5a 0x74c08184c100fe 0xb400a80310772) (w 0x11e42c08001082a 0x1402d84fb035e 0x169a002c09d000e 0x25c2da81a50436)))))) (q (q (q (q (q (w 0xb4007858f0b5a 0x5600380050032 0xc604b810b0169 0xf402581ef00f1) (w 0x4ac0ff80270b02 0x542c785ad012e 0x14007805b08ea 0x541dc4027805a)) (q (w 0x9bc0438112802b 0x77c0f0818f02b2 0x75a019c05b08ea 0x5e40968523036e) (w 0x44c04881f901fe 0x1042da8161022e 0x541a780510b02 0x11d427d84a7004e))) (q (q (w 0x420a805b031a 0x3c2d68097000e 0x6002802d0b1e 0x24c04681350585) (w 0x8640394005812e 0x1e08b81130082 0x1a000c0010b35 0x11bc0cd400782c2)) (q (w 0x44411182130362 0x3d200ac08d0126 0x122425880dd000e 0x5b4127806e800f) (w 0x15ea013c18d08f6 0xf600080cd0d8e 0x1062ba84f30ccd 0xf40d784e50002)))) (q (q (q (w 0x9d411f404b8032 0x1462ca83b30212 0x12a019c1ef0065 0x1394020404b8f0a) (w 0x13c40284041835e 0x178c1ed4051835e 0xb9c28a83770b5a 0x12041f183ef0452)) (q (w 0xcc2c080b9032e 0x13c03f804900a2 0x16e400c804107ae 0x4016803d0096) (w 0xb5a019c1af09e2 0x10ba01ec5b1034a 0x120a011c5f70046 0x106000857b00aa))) (q (q (w 0x33409280810261 0x1a8a025c0b90bb2 0x3a41f784810092 0x16e431c85810096) (w 0x166c2bd803d0082 0x6342538001005a 0x6d2019c0190066 0x163a020c19500be)) (q (w 0x15ea019c02d0066 0x5ac39e40498002 0x13e31281668097 0x146019804b0091) (w 0x26c02183b30639 0x6bc27886a300fe 0x144000857b0b36 0x1561c480948087))))) (q (q (q (q (w 0x3bc02a82df09d5 0x10e02880430b5a 0x159a028c1ff0779 0x16c4104873d02ca) (w 0x10c019804b0b36 0x14c2c040338092 0xb4019858e8087 0x14e2ec85c08067)) (q (w 0x155c2b385c30495 0xcc0248143027e 0x14c4069853a8067 0x14e029877280ab) (w 0x5d202bc1ef0b01 0x6a42c0405f8396 0x1be0d3858080db 0x5ba039c1ed0b01))) (q (q (w 0x72c39240798396 0x2262438580810f 0x1602047c6350b01 0x1db42c040918e9e) (w 0x26e2558580812b 0x160204fc1cb0145 0x1bd42c040a386ce 0x2b63cb85808153)) (q (w 0x160205ac2a90b01 0x5542c040b9892a 0x2fe06d85808177 0x1602061c4210b01) (w 0x5a42c04017802e 0x8e0118580819f 0x10a06ac00f0b59 0x7040244043805a)))) (q (q (q (w 0x8141f1804e81af 0x13ec024812b0086 0x35c2d380d500b6 0x23a021c5b50066) (w 0xb4011873d00ae 0x8e02480330256 0x1fc211827f0115 0xdc0928127019a)) (q (w 0x63425884a70446 0x8c2cd85b5032e 0x4ac02480430b72 0xcac0dd40238066) (w 0x4ec1f4876f0836 0x1234236848b0922 0x12c41818173052e 0x11ec388806b0a06))) (q (q (w 0x10e0cb80d5031a 0x3c09580a50245 0x1e2c291804280af 0x4ac3b785a70082) (w 0x140c0c6847b094e 0x12a020c19700d6 0xcc02480190256 0x12e1bb80488087)) (q (w 0x22e29d84630411 0x1b1c06683350789 0x4dc142845d0116 0x146c02585670bc6) (w 0x8c019812b0156 0x16e4021859b0092 0x4dc3c480548097 0x12409583770ace))))))) (q (q (q (q (q (q (w 0x2ac28d804b0b36 0x1ac271818d08f6 0xf3a025c0330086 0x143c02783e300a2) (w 0x8c019812b00b6 0x13e2dc859b0092 0xb340ff83e30081 0x5640af815b004e)) (q (w 0x1fc01b806504be 0x3c435180bf0e6e 0xfd4007812b0002 0x10542cd80490046) (w 0x12c027818d094e 0x34c2d840018066 0x146c2cd80010ace 0x138c0c6847b0156))) (q (q (w 0x274021804f00d6 0x8e15c803e8003 0x16d2013c1410149 0x8c1c7403380ea) (w 0x63425882550052 0x1742011c1af09be 0x9a40004029884e 0x41f880c2807f)) (q (w 0x2a4180838a8083 0x10e40ab80730122 0x104000806d0182 0x10e03780008083) (w 0x2024c0b50e1d 0x124000404b8132 0x11641c880288093 0xca41a8815d03f6)))) (q (q (q (w 0xcc121847d064e 0x13ac2c785a70b6a 0x6f427e80ab0a36 0x124014c05b0a1e) (w 0x16e400c804b0ace 0x2027c0410086 0xa1c00040518416 0x1960d6800080ab)) (q (w 0x2035c06d0001 0x394000406d81da 0x1ce073800080df 0x203ac0e10001) (w 0x9ec000407f8516 0x23e13c80008117 0x2048c27d0001 0x183400040998346))) (q (q (w 0x2a635a8000813b 0x205ac6310001 0x190c00040bf8802 0x34e3ca80008187) (w 0x206bc2950001 0x7240004095812a 0x31e063800081b3 0x204dc09b0001)) (q (w 0x28c00040db8f76 0x3761ce80008147 0x206fc6570001 0x31400040ad815a) (w 0x3060608000818b 0x2070c4610001 0x90400040e3883e 0x39e216800081cb))))) (q (q (q (q (w 0x2074c4390001 0x18400040bb8176 0x3b6381800080c3 0x2077c2210001) (w 0x5c00040f38422 0x60088000802f 0x1a008c03f0029 0x1fc04d4007807e)) (q (w 0x113c226865e802b 0xfe11384730682 0x106027804107de 0x16b42c780090af5) (w 0x5402440098082 0x90a004c02d0012 0xb7200ac05b0a1e 0x159a020c1490296))) (q (q (w 0x25439e404f81ba 0x10c07680bb0112 0x163c00083648113 0xffc2d840958af6) (w 0x3342dc85a7002a 0x14140d784e50112 0x63c05d8009037a 0x284077401580d6)) (q (w 0xa42b3807f0082 0x542dc80ab09d6 0x22405d83f10c4a 0x122404a40158012) (w 0x2240668015031a 0x16c403185a6802b 0x5406685b50af6 0xb404480090176)))) (q (q (q (w 0x2403980888013 0x30c0ab4009805a 0x16b41c48356802b 0x242014c1af09be) (w 0x10c07040418086 0x1ae02180c280c7 0x14403580cf02ad 0x2402180630082)) (q (w 0x18e06780d68083 0x1ae2ba83b70161 0xc92044c6a707b5 0x38c06980b90a12) (w 0x10c00480630146 0x246036804080c7 0x55a00ec01d0189 0x10400e80c100aa))) (q (q (w 0x7405080ac803b 0x3e42c7401d80c6 0x16b403a856700d6 0x1040668009092e) (w 0x156048801d07e6 0x40c01b80a10209 0x11e40218041019a 0x1562031c055035e)) (q (w 0x15d42b8805900ea 0x24402a80630af2 0x7602080cd003a 0x10400e80750091) (w 0x3a40608156803b 0x10c00e8009019e 0x169a004c017005a 0x1e7c0c78009027a)))))) (q (q (q (q (q (w 0x9940a687d8802f 0x5e00b80e0803b 0x1060fd82510229 0x140426a8701066d) (w 0xd2416d840f09fe 0x8dc0a884530472 0x2ac289815b046a 0x114a021c093088a)) (q (w 0x32c0c9825302fe 0x1060218041016e 0x2f2002c2d30009 0x1892021c1bd08ee) (w 0x20a024c01707e2 0x11e426085ad00da 0xfe202ac0cd035e 0x13f401984bf000a))) (q (q (w 0x74c1228161037a 0x5c0248055019a 0x162c7857b0012 0x63424484c10645) (w 0x12603280be8067 0x6342448103019a 0x68400440558af6 0x11f4020405580aa)) (q (w 0x2ac28984b10b72 0x2340c684a707ea 0x40c1ec81450126 0x68400481af08f2) (w 0x15ec0048055000a 0x11e41ec81068083 0x4440054055835e 0x10402a80370066)))) (q (q (q (w 0x64020400b800a 0xcc07b85748067 0x1402085d90ae6 0x16016858f0016) (w 0x564357841d0689 0x7dc07981170d7e 0x1bc030804b00fe 0x85c2c7800f0256)) (q (w 0x634258858f012e 0x159a005c00501aa 0xce06a83a50d66 0xbbc0f2824f01b1) (w 0x63c0fb804302da 0x974066804f01be 0x6bc23c8097008a 0x3c406a805b0a1e))) (q (q (w 0x104c07240378266 0x35401b84a30b42 0x13942c7803300fe 0x140058033835e) (w 0x26404f400b8012 0x2c00782170096 0x140198009000a 0xc42c7400b8012)) (q (w 0x334004800501aa 0x2e016800b002e 0x2a018c3f300f1 0x344058400b8032) (w 0x3541d285e30ace 0xc403f80a88067 0xcc01680290572 0x24002800b001e))))) (q (q (q (q (w 0x137c03d85b08053 0x163c04b834f035e 0x5c06680d5005a 0x140058029005a) (w 0x9c09240058af6 0x1cf2005c0470252 0x1403980050882 0x78c02e853e802f)) (q (w 0x3840c780810196 0xb4004818d094e 0x21c00b80050806 0x124016800907e6) (w 0x1cc0024027802e 0x50c0524027804e 0x9c016867d0dca 0x140398005002e))) (q (q (w 0xeb4037801e800b 0x154c0088034802f 0x2ca008c409010a 0x14000401f809a) (w 0x9c0758260804f 0xa014c02d0012 0x153401781af0726 0x15ec016858f0052)) (q (w 0xec2ec85488007 0xc1fa8053005a 0x15cc00b85588053 0x8f4011824b015e) (w 0xfd402980290a8a 0xb42c780050006 0x8e00c8002802f 0xa602982d70b5d)))) (q (q (q (w 0x6340148011000d 0xc00280090032 0x4620a802d002e 0x240c680070051) (w 0x3ac00b8003000a 0x460088023005a 0x16b4075877300ed 0x441f78005007e)) (q (w 0x1522008c02d002e 0x4401480070002 0xc0028009031a 0x15ca001c02d002e) (w 0x15142bb801f0002 0x5c00280090006 0x30a000c02d0b1e 0x13ac04440038132))) (q (q (w 0x16b400080db0156 0x4c06c4001804e 0x7dc028815703e6 0x3ac2c78005013a) (w 0x40403f802d001e 0x1e00087e90a66 0xb4000807300ad 0xd42d04001800e)) (q (w 0x55c15187ce800f 0x22c06180210036 0x1b424280b501ce 0x40a680050682) (w 0x1b40738156801f 0x1fc03e4011800a 0x1c2c1ef800d003a 0x1b407380030022)))))))) (q (q (q (q (w 0x5340168005014e 0xe39e800f0002 0x9c006c0690b59 0x322007c0030bc6) (w 0x4603f8001029a 0x440668245000d 0xf4002800900e2 0xe00780030af6)) (q (w 0x19c0634007804a 0x39c047815703ee 0x41ef814d000a 0x33412e85a6801f) (w 0x163c06a8097001e 0x63425881af08f2 0x1fc004802d0006 0xe39e857b000e))) (q (q (w 0x1e000802b02e1 0xb400380730015 0x64001c73d0006 0x17642f1800c800f) (w 0x55a005c0070006 0x1d407380dd0132 0x2c03f83df001f 0x1122005c001000a)) (q (w 0x22c00a84110e16 0x176c07482c70186 0x17c002879f0f66 0xc01680090002) (w 0x1400740098016 0x32002c07f07be 0x1400385e30012 0x400280250002)))) (q (w 0x1c013803c800b 0x1c0028038800f 0x140a186e4800b 0x10006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h40 h55 h56 h59 h61 h67 h69 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1251,(R (R Z2641 u119 119) u123 123),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z513,(R u62 Z1507 62),Z3456,Z513⟩,⟨Z719,(R u69 Z1898 69),Z3799,Z719⟩,⟨(R u18 Z985 18),Z2223,(R (R Z4030 u56 56) u120 120),(R u18 Z985 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z559 u67 67) u73 73),(R u128 (R u96 Z1645 96) 128),Z3524,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z771 u95 95),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3880,(R Z771 u95 95)⟩,⟨Z1053,(R Z2300 u61 61),Z4104,Z1053⟩⟩,⟨⟨Z317,Z1369,(R (R Z2964 u123 123) u125 125),Z317⟩,⟨Z612,Z1764,Z3613,Z612⟩,⟨Z808,Z2102,Z3915,Z808⟩,⟨(R u82 Z1109 82),Z2364,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z400,Z1428,(R u63 Z3246 63),Z400⟩,⟨(R u69 Z652 69),(R u98 Z1829 98),Z3733,(R u69 Z652 69)⟩,⟨Z935,(R u98 Z2160 98),Z3951,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u48 Z2458 48) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1265,Z2647,(R u1 Z101 1)⟩,⟨Z521,(R u96 Z1528 96),Z3467,Z521⟩,⟨Z723,(R u40 (R u34 Z1916 34) 40),Z3830,Z723⟩,⟨(R u82 Z1000 82),(R u60 (R u48 Z2229 48) 60),Z4040,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1325 82),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u69 Z244 69)⟩,⟨Z565,(R u128 (R u96 Z1651 96) 128),Z3545,Z565⟩,⟨(R (R Z776 u95 95) u111 111),(R u48 (R u40 Z2016 40) 48),Z3884,(R (R Z776 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2326 u111 111) u125 125),Z4111,Z1064⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1390 u95 95) u123 123),(R u62 (R u60 Z2977 60) 62),(R u69 Z329 69)⟩,⟨Z616,Z1780,Z3641,Z616⟩,⟨(R u96 Z815 96),(R u34 Z2119 34),Z3923,(R u96 Z815 96)⟩,⟨Z1126,(R (R Z2381 u112 112) u126 126),Z1126,Z1126⟩⟩,⟨⟨(R Z404 u104 104),Z1447,Z3319,(R Z404 u104 104)⟩,⟨(R u69 Z659 69),Z1854,Z3756,(R u69 Z659 69)⟩,⟨Z950,(R Z2191 u59 59),Z3958,Z950⟩,⟨(R u96 Z1210 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1285 u73 73) u81 81),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z190 u66 66) u67 67)⟩,⟨Z528,(R u96 Z1540 96),Z3493,Z528⟩,⟨Z735,(R u98 Z1938 98),Z3854,Z735⟩,⟨Z1025,(R u60 (R u48 Z2235 48) 60),Z4053,Z1025⟩⟩,⟨⟨(R u69 Z282 69),Z1337,(R (R Z2933 u59 59) u61 61),(R u69 Z282 69)⟩,⟨Z594,(R u98 Z1735 98),Z3579,Z594⟩,⟨(R u48 Z784 48),Z2076,Z3896,(R u48 Z784 48)⟩,⟨(R u18 Z1077 18),(R u48 Z2331 48),(R (R Z4129 u56 56) u120 120),(R u18 Z1077 18)⟩⟩,⟨⟨Z336,(R u60 Z1398 60),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z336⟩,⟨Z622,(R u40 (R u34 Z1800 34) 40),Z3670,Z622⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3930,(R u82 Z906 82)⟩,⟨(R Z1151 u55 55),(R u63 (R u48 Z2392 48) 63),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1470 u61 61),Z3327,(R u1 Z417 1)⟩,⟨Z671,(R (R Z1877 u5 5) u33 33),Z3762,Z671⟩,⟨(R (R Z966 u67 67) u81 81),Z2198,Z3969,(R (R Z966 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1290 18),(R (R Z2722 u55 55) u61 61),(R u69 (R u65 Z226 65) 69)⟩,⟨Z544,(R u63 Z1569 63),Z3500,Z544⟩,⟨Z750,(R u40 Z1965 40),Z3868,Z750⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2275 u112 112) u124 124),Z4060,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨Z305,(R Z1363 u59 59),Z2958,Z305⟩,⟨Z604,Z1746,Z3589,Z604⟩,⟨(R u48 Z795 48),(R Z2088 u33 33),Z3907,(R u48 Z795 48)⟩,⟨(R u18 Z1089 18),(R u62 (R u48 Z2341 48) 62),(R (R Z4158 u56 56) u120 120),(R u18 Z1089 18)⟩⟩,⟨⟨Z346,(R u96 Z1421 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z346⟩,⟨Z634,(R u40 (R u34 Z1812 34) 40),Z3706,Z634⟩,⟨Z917,(R u98 Z2152 98),Z3940,Z917⟩,⟨Z1156,(R u63 Z2401 63),Z1156,Z1156⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),Z3337,Z498⟩,⟨Z714,(R u69 Z1887 69),Z3774,Z714⟩,⟨(R u18 Z972 18),(R (R Z2217 u111 111) u123 123),Z3976,(R u18 Z972 18)⟩,⟨Z1236,(R (R Z2616 u55 55) u59 59),Z1236,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1256 u17 17),(R (R Z2642 u119 119) u123 123),(R u1 Z89 1)⟩,⟨Z517,(R u62 Z1509 62),Z3460,Z517⟩,⟨Z720,(R Z1899 u97 97),Z3803,Z720⟩,⟨(R u82 Z997 82),(R u48 Z2224 48),Z4034,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R Z560 u67 67) u73 73),(R u128 (R u96 Z1647 96) 128),Z3540,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3881,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1057 69),(R Z2302 u61 61),Z4108,(R u69 Z1057 69)⟩⟩,⟨⟨Z318,Z1370,Z2965,Z318⟩,⟨Z613,(R Z1768 u33 33),Z3620,Z613⟩,⟨(R u96 Z809 96),(R (R Z2112 u73 73) u97 97),Z3918,(R u96 Z809 96)⟩,⟨(R u82 Z1115 82),(R (R Z2376 u112 112) u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z401 u104 104),(R u96 Z1432 96),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z401 u104 104)⟩,⟨(R u69 Z653 69),(R u98 Z1839 98),Z3735,(R u69 Z653 69)⟩,⟨(R Z940 u17 17),(R u98 Z2161 98),Z3955,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2488,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1268,(R u60 Z2655 60),(R u1 Z102 1)⟩,⟨Z522,(R u96 Z1529 96),Z3471,Z522⟩,⟨Z724,(R u40 (R u34 Z1918 34) 40),Z3833,Z724⟩,⟨(R u82 Z1009 82),(R u48 Z2230 48),Z4044,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1329 82),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u69 Z275 69)⟩,⟨Z588,(R u128 (R u96 Z1652 96) 128),Z3560,Z588⟩,⟨Z777,(R u48 (R u40 Z2020 40) 48),Z3885,Z777⟩,⟨(R u69 Z1065 69),(R (R Z2328 u111 111) u125 125),Z4114,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1392 u95 95) u123 123),(R u62 (R u60 Z2978 60) 62),(R u69 Z330 69)⟩,⟨Z617,Z1789,Z3644,Z617⟩,⟨(R u96 Z817 96),(R u34 Z2122 34),Z3924,(R u96 Z817 96)⟩,⟨Z1129,(R u63 (R u48 Z2385 48) 63),Z1129,Z1129⟩⟩,⟨⟨(R Z405 u104 104),Z1455,Z3321,(R Z405 u104 104)⟩,⟨Z660,Z1855,Z3758,Z660⟩,⟨Z952,(R Z2193 u59 59),Z3963,Z952⟩,⟨Z1211,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1211,Z1211⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1286 u73 73) u81 81),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z191 u66 66) u67 67)⟩,⟨Z529,(R Z1551 u126 126),Z3495,Z529⟩,⟨Z747,(R u98 Z1948 98),Z3858,Z747⟩,⟨Z1027,(R u60 (R u48 Z2242 48) 60),Z4054,Z1027⟩⟩,⟨⟨Z287,Z1341,(R (R Z2934 u59 59) u61 61),Z287⟩,⟨Z595,(R u98 Z1736 98),Z3581,Z595⟩,⟨(R u48 Z786 48),Z2077,Z3897,(R u48 Z786 48)⟩,⟨(R u18 Z1081 18),(R u62 (R u48 Z2332 48) 62),Z4153,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z340 69),(R u60 Z1403 60),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u69 Z340 69)⟩,⟨Z628,(R u34 Z1802 34),Z3686,Z628⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3934,(R u82 Z907 82)⟩,⟨(R Z1153 u55 55),(R u63 Z2394 63),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1471 u61 61),Z3328,(R u1 Z423 1)⟩,⟨Z694,Z1881,Z3763,Z694⟩,⟨(R (R Z967 u67 67) u81 81),Z2200,Z3970,(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1225 96),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),(R u69 (R u65 Z227 65) 69)⟩,⟨Z545,(R u63 Z1571 63),Z3505,Z545⟩,⟨Z751,Z1971,Z3873,Z751⟩,⟨(R (R Z1048 u5 5) u17 17),Z2276,(R (R Z4061 u56 56) u120 120),(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z308,(R Z1364 u59 59),(R (R Z2959 u123 123) u125 125),Z308⟩,⟨Z605,Z1751,Z3591,Z605⟩,⟨(R Z798 u32 32),(R Z2089 u33 33),Z3908,(R Z798 u32 32)⟩,⟨(R u18 Z1094 18),(R u62 (R u48 Z2343 48) 62),(R (R Z4162 u56 56) u120 120),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z351 u67 67),Z1423,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z351 u67 67)⟩,⟨(R u69 Z646 69),(R u34 Z1813 34),Z3716,(R u69 Z646 69)⟩,⟨Z922,(R u98 Z2154 98),Z3945,Z922⟩,⟨Z1161,(R u63 Z2402 63),Z1161,Z1161⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1497 u95 95) u125 125),Z3339,(R (R Z509 u66 66) u73 73)⟩,⟨Z715,Z1892,Z3787,Z715⟩,⟨(R u18 Z974 18),(R (R Z2219 u111 111) u123 123),(R (R Z3977 u56 56) u120 120),(R u18 Z974 18)⟩,⟨Z1239,(R (R Z2620 u55 55) u59 59),Z1239,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1260 u17 17),(R (R Z2645 u119 119) u123 123),(R u1 Z99 1)⟩,⟨Z518,(R u62 Z1510 62),Z3463,Z518⟩,⟨Z721,(R u40 (R u34 Z1906 34) 40),Z3806,Z721⟩,⟨(R u82 Z998 82),(R u60 Z2226 60),Z4038,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1322 82),(R (R Z2752 u119 119) u125 125),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z562 u67 67) u73 73),(R u128 (R u96 Z1648 96) 128),Z3542,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3882,(R (R Z774 u95 95) u111 111)⟩,⟨Z1058,(R (R Z2323 u111 111) u125 125),Z4109,Z1058⟩⟩,⟨⟨Z320,Z1381,(R u62 (R u60 Z2966 60) 62),Z320⟩,⟨Z614,(R Z1770 u33 33),Z3632,Z614⟩,⟨(R u96 Z811 96),(R (R Z2114 u73 73) u97 97),Z3919,(R u96 Z811 96)⟩,⟨(R u82 Z1119 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z402 u104 104),(R u96 Z1437 96),Z3317,(R Z402 u104 104)⟩,⟨Z654,(R u98 Z1840 98),Z3739,Z654⟩,⟨(R Z941 u17 17),Z2170,Z3956,(R Z941 u17 17)⟩,⟨Z1182,Z2499,Z1182,Z1182⟩⟩⟩,⟨⟨⟨Z184,Z1274,(R u60 Z2656 60),Z184⟩,⟨Z524,Z1534,Z3488,Z524⟩,⟨Z726,(R u98 Z1936 98),Z3835,Z726⟩,⟨Z1021,(R u60 Z2231 60),Z4045,Z1021⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1331 82),Z2912,(R u69 Z276 69)⟩,⟨Z590,(R u96 (R Z1653 u95 95) 96),Z3572,Z590⟩,⟨Z778,Z2064,Z3886,Z778⟩,⟨(R u69 Z1069 69),Z2329,(R (R Z4120 u56 56) u120 120),(R u69 Z1069 69)⟩⟩,⟨⟨Z334,(R (R Z1393 u95 95) u123 123),(R (R (R Z3012 u114 114) u124 124) u126 126),Z334⟩,⟨Z618,(R (R Z1794 u67 67) u97 97),Z3651,Z618⟩,⟨(R u96 Z820 96),(R u34 Z2125 34),Z3928,(R u96 Z820 96)⟩,⟨Z1130,(R u63 (R u48 Z2388 48) 63),Z1130,Z1130⟩⟩,⟨⟨(R u1 Z408 1),Z1464,Z3323,(R u1 Z408 1)⟩,⟨(R u69 Z664 69),Z1866,Z3759,(R u69 Z664 69)⟩,⟨Z961,(R Z2195 u59 59),Z3964,Z961⟩,⟨(R u96 Z1213 96),Z2525,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1287 u73 73) u81 81),Z2700,(R u69 (R u65 Z221 65) 69)⟩,⟨Z530,(R u63 Z1566 63),Z3496,Z530⟩,⟨Z748,Z1958,Z3861,Z748⟩,⟨Z1032,Z2253,Z4055,Z1032⟩⟩,⟨⟨Z288,Z1349,(R (R Z2935 u59 59) u61 61),Z288⟩,⟨Z599,(R u98 Z1739 98),Z3585,Z599⟩,⟨(R u48 Z790 48),Z2083,Z3902,(R u48 Z790 48)⟩,⟨(R u18 Z1083 18),(R u48 Z2333 48),(R (R Z4154 u56 56) u120 120),(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 Z341 69),(R u60 Z1404 60),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u69 Z341 69)⟩,⟨Z630,(R u40 (R u34 Z1810 34) 40),Z3697,Z630⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3935,(R u82 Z910 82)⟩,⟨(R Z1154 u55 55),(R u63 Z2396 63),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1473 u61 61),Z3333,(R u1 Z424 1)⟩,⟨Z695,(R u69 Z1882 69),Z3764,Z695⟩,⟨(R (R Z969 u67 67) u81 81),Z2205,Z3971,(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1231 u120 120),Z2594,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1299 18),Z2745,(R u69 (R u65 Z231 65) 69)⟩,⟨Z548,(R u63 Z1572 63),Z3506,Z548⟩,⟨Z752,(R Z1984 u55 55),Z3874,Z752⟩,⟨Z1051,(R Z2297 u61 61),Z4062,Z1051⟩⟩,⟨⟨Z309,(R Z1366 u59 59),(R (R Z2960 u123 123) u125 125),Z309⟩,⟨Z606,Z1754,Z3595,Z606⟩,⟨Z804,Z2093,Z3912,Z804⟩,⟨(R u82 Z1103 82),(R u62 (R u48 Z2345 48) 62),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u40 Z363 40),(R u96 Z1425 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u40 Z363 40)⟩,⟨Z647,(R u98 Z1827 98),Z3719,Z647⟩,⟨Z926,(R u98 Z2157 98),Z3949,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2448 48),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1499 u95 95) u125 125),Z3341,(R (R Z510 u66 66) u73 73)⟩,⟨Z716,(R u69 Z1893 69),Z3789,Z716⟩,⟨(R u18 Z981 18),(R (R Z2221 u111 111) u123 123),Z4017,(R u18 Z981 18)⟩,⟨Z1247,Z2623,Z1247,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1262,(R (R Z2646 u119 119) u123 123),(R u1 Z100 1)⟩,⟨Z519,(R u96 Z1527 96),Z3465,Z519⟩,⟨Z722,(R u34 Z1911 34),Z3823,Z722⟩,⟨(R u82 Z999 82),(R u48 Z2228 48),Z4039,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1323 82),(R u62 Z2762 62),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R Z564 u67 67) u73 73),(R u128 (R u96 Z1650 96) 128),Z3543,(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R u48 (R u40 Z2013 40) 48),Z3883,(R (R Z775 u95 95) u111 111)⟩,⟨(R u69 Z1063 69),(R (R Z2325 u111 111) u125 125),(R (R Z4110 u56 56) u120 120),(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z1389 u95 95) u123 123),(R u60 Z2968 60),(R u69 Z328 69)⟩,⟨Z615,Z1777,Z3639,Z615⟩,⟨Z814,(R (R Z2115 u73 73) u97 97),Z3922,Z814⟩,⟨(R u82 Z1120 82),(R (R Z2379 u112 112) u126 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z403 u104 104),(R Z1444 u124 124),Z3318,(R Z403 u104 104)⟩,⟨(R u69 Z658 69),Z1852,Z3741,(R u69 Z658 69)⟩,⟨Z948,Z2174,(R (R Z3957 u56 56) u120 120),Z948⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1282 u73 73) u81 81),(R (R Z2670 u50 50) u56 56),Z185⟩,⟨Z525,(R u96 Z1538 96),Z3491,Z525⟩,⟨Z729,(R u98 Z1937 98),Z3837,Z729⟩,⟨Z1023,(R u60 Z2233 60),(R (R Z4046 u56 56) u120 120),Z1023⟩⟩,⟨⟨(R u69 Z281 69),(R u82 Z1332 82),Z2932,(R u69 Z281 69)⟩,⟨Z593,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3575,Z593⟩,⟨(R u48 Z781 48),Z2065,Z3895,(R u48 Z781 48)⟩,⟨(R Z1071 u81 81),(R u48 Z2330 48),Z4127,(R Z1071 u81 81)⟩⟩,⟨⟨Z335,Z1394,(R (R (R Z3017 u114 114) u124 124) u126 126),Z335⟩,⟨Z621,(R (R Z1795 u67 67) u97 97),Z3665,Z621⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2135 34),Z3929,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1141,(R u63 (R u48 Z2390 48) 63),Z1141,Z1141⟩⟩,⟨⟨(R u1 Z411 1),(R Z1469 u61 61),Z3325,(R u1 Z411 1)⟩,⟨(R Z667 u73 73),(R (R Z1874 u5 5) u33 33),Z3760,(R Z667 u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2196 u59 59),Z3965,(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1288,Z2710,(R u69 (R u65 Z225 65) 69)⟩,⟨Z531,(R u63 Z1568 63),Z3498,Z531⟩,⟨Z749,(R u40 Z1962 40),Z3866,Z749⟩,⟨Z1038,Z2258,Z4059,Z1038⟩⟩,⟨⟨Z300,Z1355,(R (R Z2938 u59 59) u61 61),Z300⟩,⟨Z600,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3586,Z600⟩,⟨(R u48 Z792 48),(R Z2086 u33 33),Z3906,(R u48 Z792 48)⟩,⟨(R u18 Z1087 18),(R u62 Z2339 62),Z4155,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z342 69),(R Z1415 u32 32),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u69 Z342 69)⟩,⟨Z631,(R u40 (R u34 Z1811 34) 40),Z3703,Z631⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2151 98),(R (R Z3936 u56 56) u120 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u55 55),(R u63 Z2398 63),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z497,(R (R Z1495 u95 95) u125 125),Z3335,Z497⟩,⟨Z703,Z1886,Z3765,Z703⟩,⟨Z970,Z2211,Z3975,Z970⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1303 18),(R (R Z2747 u119 119) u125 125),(R u69 (R u65 Z232 65) 69)⟩,⟨Z557,(R u63 Z1573 63),Z3521,Z557⟩,⟨Z755,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3875,Z755⟩,⟨(R u69 Z1052 69),(R Z2299 u61 61),Z4103,(R u69 Z1052 69)⟩⟩,⟨⟨Z310,(R Z1367 u59 59),(R (R Z2961 u123 123) u125 125),Z310⟩,⟨Z611,Z1763,Z3596,Z611⟩,⟨(R u96 Z806 96),Z2096,(R (R Z3914 u56 56) u120 120),(R u96 Z806 96)⟩,⟨(R u82 Z1107 82),Z2362,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z391,(R u96 Z1426 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z391⟩,⟨Z648,(R u98 Z1828 98),Z3722,Z648⟩,⟨Z934,(R u98 Z2158 98),Z3950,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 (R u40 Z2450 40) 48),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z512,Z1500,Z3437,Z512⟩,⟨Z718,(R u69 Z1894 69),Z3793,Z718⟩,⟨(R u18 Z983 18),(R (R Z2222 u111 111) u123 123),Z4018,(R u18 Z983 18)⟩,⟨Z1248,Z2636,Z1248,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
