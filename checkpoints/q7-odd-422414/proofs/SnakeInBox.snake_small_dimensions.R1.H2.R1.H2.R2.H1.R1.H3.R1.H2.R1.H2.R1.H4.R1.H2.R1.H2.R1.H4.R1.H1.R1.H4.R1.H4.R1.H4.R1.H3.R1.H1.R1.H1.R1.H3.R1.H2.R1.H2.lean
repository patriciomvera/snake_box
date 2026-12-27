import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (lf 1368103) (lf 56630687948871) (lf 136904835915977)) (node (node (lf 918820095555379338) (lf 12214255651) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 8707854109071898132620) (lf 66528306159701)) (node (node (lf 954862087250813074) (lf 133053390143546) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 6241853525) (lf 3211543)) (node (node (lf 102814874558611) (lf 16241279077) (lf 102814874558611) (lf 102814874558611)) (lf 846779546229620890) (lf 6107586587) (lf 3457359))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 130307900334283)) (node (node (lf 96216999387271) (lf 15704342563) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 1712209) (lf 1693419987324829752)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 12416639155) (lf 1761367) (lf 3227941)) (node (lf 17044242358287) (lf 12685058205) (lf 14832803997) (lf 3440993))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 14564335817) (lf 16175177933)) (node (node (lf 9731956877) (lf 123156980039726) (lf 9731956877) (lf 9731956877)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 16443613405)) (node (node (lf 7896026205551489900678) (lf 117661569302606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953542169) (lf 66526426882133) (lf 3162419)) (node (lf 15101075615) (lf 1441187618913452080) (lf 1053968771877191842) (lf 3309929))) (node (node (node (lf 2885804043) (lf 102265185058846) (lf 2885804043) (lf 2885804043)) (lf 6862972516324592599178) (lf 1053954476615417994) (lf 132506722107568)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 1728595) (lf 3293443)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 136903762043033) (lf 3506497)) (node (lf 352291) (lf 1630403) (lf 127558852821158) (lf 3342709)))) (node (node (node (node (lf 9518817198302440800262) (lf 105562780467216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 98531217821732469624815622) (lf 136905372803241)) (node (node (lf 25839664226311) (lf 12885426211) (lf 25839664226311) (lf 25839664226311)) (lf 15906218125) (lf 1504246261309063238) (lf 136905641320629)) (node (node (lf 17044108140563) (lf 113262583201856) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 6241820693) (lf 3522841)) (node (node (lf 837756402579759242) (lf 133056342933606) (lf 837756402579759242) (lf 837756402579759242)) (lf 35738222026781) (lf 53332555817045) (lf 3342675))) (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 5973286983) (lf 129758144512202)) (node (node (lf 113810124955787) (lf 16241279011) (lf 113810124955787) (lf 113810124955787)) (lf 792729753094504590) (lf 62127843434569) (lf 136905574121688)) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (lf 12282388647) (lf 1540279456911376406) (lf 3211559)) (node (lf 157232243326990) (lf 1581239) (lf 53332555800657) (lf 3539297))) (node (node (node (lf 9740205152083120300038) (lf 105563585773596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1400875) (lf 15638012041) (lf 1974385)) (node (node (lf 14026940557) (lf 131953073193006) (lf 14026940557) (lf 14026940557)) (lf 132504104607917) (lf 132505178595473) (lf 16376496348)) (node (node (lf 48929945346057) (lf 126457662455886) (lf 48929945346057) (lf 48929945346057)) (lf 66524816023577) (lf 66526426882073) (lf 3359031)) (node (lf 12953297041) (lf 12953559225) (lf 860261) (lf 3309933))) (node (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 7315529805) (lf 7718330419)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 50033618214931) (lf 3482023)) (node (node (lf 50029859676187) (lf 15704342618) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 136904298930377) (lf 3227973)) (node (lf 1400995) (lf 696393) (lf 1908841) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 1080992019110232232)) (node (node (lf 25840603750411) (lf 1597603) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 114912858300615) (lf 16712114357)) (node (node (lf 47830836387863) (lf 12885729344) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 16443416787) (lf 3359007)) (node (node (lf 10478164998020038606868) (lf 136355146301546) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 11658617006051033448476) (lf 53332555767837) (lf 3490135))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 5436416009) (lf 129207784521898)) (node (node (lf 113811198828687) (lf 100067235512366) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 62127843434513) (lf 1121530463204868280)) (node (node (lf 118209782161559) (lf 15704342595) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 119311441649815) (lf 3244331)) (node (lf 10671546511) (lf 1532079) (lf 193520556769360) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 58829979639883) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 132506252353737) (lf 134156258083004)) (node (node (lf 10330573028832560988168) (lf 136353267253326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136901614297257) (lf 123709622509781) (lf 3522871)) (node (lf 15100747921) (lf 1581233) (lf 57731273252903) (lf 3441009))) (node (node (node (lf 11476787339) (lf 10604027934) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 14832738507) (lf 134706483585203)) (node (node (lf 14161240211) (lf 113262180548666) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 133604958691475) (lf 3178761)) (node (node (lf 50029725442059) (lf 126458870415456) (lf 50029725442059) (lf 50029725442059)) (lf 3959840811) (lf 8265118743802991411352) (lf 3211591)) (node (lf 10773348927599370633250) (lf 1679555) (lf 66527500755017) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 128652524994576) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 118211393151111) (lf 7315742819)) (node (node (lf 43432789794823) (lf 737315) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 114363102478534) (lf 66527500640313)) (node (node (lf 47830836371475) (lf 133053792796736) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828646) (lf 16443482325) (lf 3490079)) (node (lf 14832345229) (lf 12685107357) (lf 123709890928797) (lf 3539291))) (node (node (node (lf 10134610055) (lf 128653061865496) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 14027399367) (lf 132507057873101)) (node (node (lf 7600842271574514024582) (lf 13087653934) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446957) (lf 123709085573325) (lf 876635)) (node (node (lf 118209782210711) (lf 16241279043) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 118761685827734) (lf 3457327)) (node (lf 10671562897) (lf 1433759) (lf 123709823844560) (lf 3506535))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 113813212455051) (lf 132506789224625)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497287824) (lf 8855446076609906966728) (lf 3195139)) (node (node (lf 14563877013) (lf 126458199326806) (lf 14563877013) (lf 14563877013)) (lf 136901614280857) (lf 136904298930391) (lf 3375425)) (node (lf 1008911880251736216) (lf 581699) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 13624500363) (lf 133051511095326) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 15906513101) (lf 134156727763122)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 7852171315) (lf 1744981) (lf 3457297)) (node (node (lf 32437673615371) (lf 136354475212896) (lf 32437673615371) (lf 32437673615371)) (lf 12685107371) (lf 6241869899) (lf 3244363)) (node (lf 1417385) (lf 1745101) (lf 108807751488355205353373736) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 95667175669776) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 56630151012359) (lf 136904835915945)) (node (node (lf 918828892453707914) (lf 12215148598) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 1695823) (lf 13724904574675183108148)) (node (node (lf 954862087519248530) (lf 136351925076026) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171285) (lf 7852466261) (lf 3375385)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 1548349) (lf 6107521051) (lf 3490127))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 1543577607) (lf 1543577607)) (lf 8486322021408760414342) (lf 8486466154191170060422) (lf 130307900334251)) (node (node (lf 113809185431687) (lf 15704809578) (lf 113809185431687) (lf 113809185431687)) (lf 11745452199) (lf 53331750412365) (lf 13872496542763149099064)) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107957927) (lf 48934106587159) (lf 3260709)) (node (lf 1288046537603203086) (lf 12684992669) (lf 14832738461) (lf 3473761))) (node (node (node (lf 13356032135) (lf 95667980976156) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 15638077641) (lf 16175177901)) (node (node (lf 9731956873) (lf 11677769774) (lf 9731956873) (lf 9731956873)) (lf 132503030849709) (lf 114912858284177) (lf 16443613373)) (node (node (lf 7896026205551422750854) (lf 13825163342) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023605) (lf 66526963769431) (lf 3277107)) (node (lf 10537345169) (lf 175926223011896) (lf 1089997568896155810) (lf 3342697))) (node (node (node (lf 5033287691) (lf 105563719991326) (lf 5033287691) (lf 5033287691)) (lf 8633859947400709554314) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 50033618231379) (lf 3326211)) (node (node (lf 17044376608787) (lf 15033172058) (lf 17044376608787) (lf 17044376608787)) (lf 9150449853405433594024) (lf 136904298930389) (lf 3522881)) (node (lf 417827) (lf 1663171) (lf 1044962122311188646) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 118211393167559) (lf 132506789159081)) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 1504246261309063182) (lf 16443662549)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 16443154611) (lf 7852433429) (lf 3244315)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 53332555817037) (lf 3359063))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 7047028807) (lf 129758144512170)) (node (node (lf 113811198697611) (lf 16241680498) (lf 113811198697611) (lf 113811198697611)) (lf 1450033) (lf 44535523123217) (lf 136905574121656)) (node (node (lf 118208171548823) (lf 827459) (lf 118208171548823) (lf 118208171548823)) (lf 12282388631) (lf 1540278906820018198) (lf 3326247)) (node (lf 1288046537603203086) (lf 1581231) (lf 1585320401323098192) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 117658213859356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747504683) (lf 8560262142083443769480) (lf 62129454063665)) (node (node (lf 14026940553) (lf 133052584837166) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 132506252353741) (lf 16376496316)) (node (node (lf 48932092846103) (lf 128656685744206) (lf 48932092846103) (lf 48932092846103)) (lf 136901614297269) (lf 66526963769429) (lf 3424567)) (node (lf 15100780689) (lf 12953559217) (lf 893029) (lf 3342701))) (node (node (node (lf 11476770955) (lf 117658348077086) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 5436448781) (lf 7718199347)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 102158438020455122562727954) (lf 3514795)) (node (node (lf 32437539397651) (lf 16107044954) (lf 32437539397651) (lf 32437539397651)) (lf 4094124083) (lf 123709622395033) (lf 3293509)) (node (lf 1466531) (lf 696397) (lf 66528037642343) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 9664413712) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 118210990497927) (lf 1117020816129196200)) (node (node (lf 43432789794827) (lf 13825761358) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 114912858300559) (lf 16443416757)) (node (node (lf 47830433718279) (lf 126456722931776) (lf 47830433718279) (lf 47830433718279)) (lf 16443154581) (lf 14295916693) (lf 3408159)) (node (node (lf 10478164998020038606860) (lf 133057014022256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953559227) (lf 53332555702301) (lf 3539287))) (node (node (node (lf 10134560903) (lf 10201284632) (lf 10134560903) (lf 10134560903)) (lf 3825541129) (lf 7047159881) (lf 1941613)) (node (node (lf 6420178585566483398790) (lf 102266258800686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622097) (lf 62128917192781) (lf 942187)) (node (node (lf 118208171532435) (lf 15705071722) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 118211661586583) (lf 3309867)) (node (lf 10671595673) (lf 1532063) (lf 15101305049) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 50033081278475) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 123709085524113) (lf 134156258083004)) (node (node (lf 10268893333) (lf 14362034262) (lf 10268893333) (lf 10268893333)) (lf 136901614297241) (lf 136903762043093) (lf 3244349)) (node (lf 15101075609) (lf 12953559225) (lf 1612345848116297798) (lf 3457393))) (node (node (node (lf 13624270987) (lf 126454441230366) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 15906480331) (lf 133605898215603)) (node (node (lf 14161436819) (lf 117660227125306) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 133605092909203) (lf 3211529)) (node (node (lf 50031738724379) (lf 128657893703776) (lf 50031738724379) (lf 50031738724379)) (lf 3959840795) (lf 9150562459341049888920) (lf 3293511)) (node (lf 1384611) (lf 1745091) (lf 66528037642313) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 127007486173319) (lf 7315742795)) (node (node (lf 43433863536647) (lf 1335386) (lf 43433863536647) (lf 43433863536647)) (lf 11879702699) (lf 114363102478478) (lf 1693419988130267224)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828630) (lf 14832803989) (lf 3522847)) (node (lf 14832607389) (lf 12953559221) (lf 15101305037) (lf 3244381))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 14564270279) (lf 132507057873069)) (node (node (lf 10035244958226898321416) (lf 113261375242286) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 35737416572945) (lf 132505178595533) (lf 876603)) (node (node (lf 118209782145159) (lf 16241942642) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023607) (lf 118211594469526) (lf 3506479)) (node (lf 15100797081) (lf 864793395251757214) (lf 1859683) (lf 3539303))) (node (node (node (lf 1812045835) (lf 10940039198) (lf 1812045835) (lf 1812045835)) (lf 129205167055019) (lf 129206375243915) (lf 132506990739664)) (node (node (lf 3422740499) (lf 12214550582) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 8265082710607389065360) (lf 3227907)) (node (node (lf 14563877001) (lf 128657222615126) (lf 14563877001) (lf 14563877001)) (lf 106115288604825) (lf 123709622509721) (lf 3408193)) (node (lf 1008911880251736208) (lf 614467) (lf 128108608643271) (lf 3178869))) (node (node (node (lf 7453250302387237781643) (lf 136350046027806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 15906611405) (lf 1099011914909499570)) (node (node (lf 10182981059645284720658) (lf 126456320278586) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094107701) (lf 5973385299) (lf 3490065)) (node (node (lf 50029859659787) (lf 15435874405) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648939) (lf 51133398212635) (lf 3342667)) (node (lf 1482921) (lf 116561924391106) (lf 136905372803303) (lf 83572547584016))))) (node (node (node (node (node (lf 155659) (lf 100065222246416) (lf 155659) (lf 155659)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 1171471) (lf 12482723875) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 44535523139655) (lf 16712114419)) (node (node (lf 954862087519273109) (lf 12885450816) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416622771) (lf 5973385237) (lf 3424537)) (node (node (lf 711654513434574986) (lf 128658296356966) (lf 711654513434574986) (lf 711654513434574986)) (lf 35738222026805) (lf 12765561280206010400794) (lf 3539279))) (node (node (node (lf 2617319431) (lf 95667712540696) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 1646665) (lf 130307900137643)) (node (node (lf 113810124972175) (lf 16107044899) (lf 113810124972175) (lf 113810124972175)) (lf 11745452175) (lf 62127843434573) (lf 136905641238745)) (node (node (lf 100615582834835) (lf 737347) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 1540279456911474758) (lf 3309861)) (node (lf 157232243359766) (lf 7084401006900703232156) (lf 1008927826794610844) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 14027399305) (lf 132507057627309)) (node (node (lf 11879456911) (lf 126455514972206) (lf 11879456911) (lf 11879456911)) (lf 132503030849705) (lf 132506252353743) (lf 16443482301)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 53332287348761) (lf 3309875)) (node (lf 12953297049) (lf 175926223011888) (lf 1089999767919411362) (lf 3178861))) (node (node (node (lf 2885902347) (lf 10603749406) (lf 2885902347) (lf 2885902347)) (lf 8633913990596238000266) (lf 6241755211) (lf 1990771)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 47834460741651) (lf 3350935)) (node (node (lf 17044376608779) (lf 827482) (lf 17044376608779) (lf 17044376608779)) (lf 9150449853405433594008) (lf 123709622493337) (lf 3547567)) (node (lf 811043) (lf 1728707) (lf 127558852591782) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 127007486189767) (lf 136904835670185)) (node (node (lf 43432789811215) (lf 548899) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 1504246261309030414) (lf 16443662517)) (node (node (lf 17044108140551) (lf 12885639232) (lf 17044108140551) (lf 17044108140551)) (lf 12685090997) (lf 14564368595) (lf 3391773)) (node (node (lf 51131384569877) (lf 131957099724906) (lf 51131384569877) (lf 51131384569877)) (lf 35738221912093) (lf 53332555816989) (lf 3424599))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 2751782921) (lf 5973352521) (lf 129758144315562)) (node (node (lf 113810124955783) (lf 16643981347) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 62128917192783) (lf 136905573990584)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 12282290327) (lf 119311441748167) (lf 3162411)) (node (lf 1302679) (lf 1581215) (lf 193520556802136) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 10469720092) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 1663051) (lf 1657386792527921232)) (node (node (lf 14027202705) (lf 136351119769646) (lf 14027202705) (lf 14027202705)) (lf 132504104607913) (lf 123709085556881) (lf 16376365244)) (node (node (lf 10330428896601853558792) (lf 131955220676686) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136902151184567) (lf 66526963769417) (lf 3473719)) (node (lf 15101075613) (lf 1581245) (lf 958565) (lf 3285391))) (node (node (node (lf 13624254603) (lf 10603937822) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 7315628109) (lf 134706483716307)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 133605092925651) (lf 3547567)) (node (node (lf 50029725442067) (lf 16241279066) (lf 50029725442067) (lf 50029725442067)) (lf 4094124075) (lf 136904298930329) (lf 3342661)) (node (lf 1859747) (lf 11953940565911115726914) (lf 62129454243913) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 123154966773776) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 127007083520135) (lf 1117024664621220008)) (node (node (lf 43433863536651) (lf 14362001443) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 114912858267791) (lf 1117027414004367540)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 14832836821) (lf 3440927)) (node (node (lf 14832345243) (lf 136355548954736) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 12839352759550854397980) (lf 3359067))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 5973286921) (lf 13429720636300764741676)) (node (node (lf 7600842271574581174410) (lf 105564793733166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446959) (lf 62128917192777) (lf 942171)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 118761685926086) (lf 3359023)) (node (lf 12953313437) (lf 1499311) (lf 15101305041) (lf 3424615))) (node (node (node (lf 110512261177481) (lf 133051376877596) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431499) (lf 99740291233316286277107722) (lf 132507057856721)) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320616) (lf 132505178546321) (lf 3162371)) (node (node (lf 12416393367) (lf 123159664394326) (lf 12416393367) (lf 12416393367)) (lf 106115288703129) (lf 119311441764505) (lf 3277117)) (node (lf 15101075601) (lf 12953559217) (lf 1612345848116297766) (lf 3482023))) (node (node (node (lf 11476885643) (lf 128653464518686) (lf 11476885643) (lf 11476885643)) (lf 7315267629) (lf 13758980237) (lf 134156727894226)) (node (node (lf 7748434236364146507923) (lf 12482986042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 963886882651390098) (lf 3293449)) (node (node (lf 32437673615379) (lf 131956428636256) (lf 32437673615379) (lf 32437673615379)) (lf 3959775259) (lf 9150593986187708924056) (lf 3342663)) (node (lf 1417379) (lf 1679561) (lf 108807456308923179341512744) (lf 3342715)))) (node (node (node (node (lf 873787397950750854) (lf 133050571571216) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875298439) (lf 127008023044231) (lf 7315742763)) (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 114363102445710) (lf 1693419988130267192)) (node (node (lf 30238650327047) (lf 13825065027) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501730326) (lf 16443416725) (lf 3178789)) (node (lf 8117414155484147122316) (lf 12953559213) (lf 123709890863261) (lf 3318163))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 15638012103) (lf 15906726093)) (node (node (lf 10035389090457605750796) (lf 117659421818926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62126769446953) (lf 114912858316945) (lf 745531)) (node (node (lf 6715326495144419672198) (lf 16643981379) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136297) (lf 1777753) (lf 3522863)) (node (lf 12953313425) (lf 1581121) (lf 106994141370980030466244642) (lf 3211625))) (node (node (node (lf 2885787659) (lf 95668115193886) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 8855378520966094717072) (lf 3260675)) (node (node (lf 14564139161) (lf 131955757547606) (lf 14564139161) (lf 14564139161)) (lf 136902151184553) (lf 136903762043081) (lf 3440961)) (node (lf 1335331) (lf 680003) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 15944059559947) (lf 11677319203) (lf 15944059559947) (lf 15944059559947)) (lf 11879686315) (lf 14832738445) (lf 133605831098546)) (node (node (lf 10182981059645553156114) (lf 128655343566906) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639445) (lf 7852433491) (lf 3522833)) (node (node (lf 50031738740763) (lf 15704342629) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 6241869851) (lf 3359055)) (node (lf 1482925) (lf 1630279) (lf 132506789404873) (lf 85771570872336))))) (node (node (node (node (node (lf 548875) (lf 102264245534736) (lf 548875) (lf 548875)) (lf 30239724199943) (lf 98531217785703672605851654) (lf 136905372803273)) (node (node (lf 25839664226315) (lf 12483584058) (lf 25839664226315) (lf 25839664226315)) (lf 15906349229) (lf 44535523106831) (lf 136905641320661)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 7852499029) (lf 3490073)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026797) (lf 1810525) (lf 3293523))) (node (node (node (lf 1543626759) (lf 100065759117336) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 5436416071) (lf 129207851638955)) (node (node (lf 113811198713999) (lf 16107462768) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 53331750412361) (lf 136905641238713)) (node (node (lf 118207768879251) (lf 1597530) (lf 118207768879251) (lf 118207768879251)) (lf 12416639143) (lf 1540279456911474710) (lf 3326245)) (node (lf 157232243359758) (lf 1581243) (lf 1843297) (lf 3514795))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 15638143177) (lf 1080994218401956012)) (node (node (lf 14026940559) (lf 128654538260526) (lf 14026940559) (lf 14026940559)) (lf 132503030849681) (lf 123709085573265) (lf 15906611389)) (node (node (lf 48929945346069) (lf 13825253454) (lf 48929945346069) (lf 48929945346069)) (lf 66524816023593) (lf 66526426882121) (lf 3326259)) (node (lf 15100780697) (lf 175926222979120) (lf 827491) (lf 3244397))) (node (node (node (lf 5033517067) (lf 13087522846) (lf 5033517067) (lf 5033517067)) (lf 8633913991695749628042) (lf 6241787981) (lf 7852679219)) (node (node (lf 14161191059) (lf 133053121708086) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 63228026216531) (lf 3449251)) (node (node (lf 32437673631771) (lf 15435874394) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433495704) (lf 136903762026649) (lf 3178821)) (node (lf 1368227) (lf 1859779) (lf 127008761233574) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 113259361976336) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 113812943986823) (lf 1117024664621465768)) (node (node (lf 43433863553039) (lf 1597475) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 1504245711217672206) (lf 16712114389)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 14832804051) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 133056611369066) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 11658630518499585720364) (lf 51133398229021) (lf 3473751))) (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 7047094345) (lf 1062978719843958954)) (node (node (lf 113811198697607) (lf 16644333688) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688749) (lf 53331750412305) (lf 136904768684216)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 828762948696850582) (lf 119311441748119) (lf 3195179)) (node (lf 1302671) (lf 1532087) (lf 193520556802128) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 126454307012636) (lf 110511187370119) (lf 110511187370119)) (lf 90068884532266470469812234) (lf 50033081294923) (lf 1657386792527921200)) (node (node (lf 7674638247921714299016) (lf 102266795671606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 132505178579089) (lf 15839494332)) (node (node (lf 10330573028832560988180) (lf 133054732320846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101717107875993) (lf 66526963769369) (lf 3506487)) (node (lf 12953264273) (lf 12953526449) (lf 1892455) (lf 3375473))) (node (node (node (lf 10403045515) (lf 123155906297886) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 14027432139) (lf 134706483716275)) (node (node (lf 12013756563) (lf 13087752250) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 118211795902611) (lf 3383707)) (node (node (lf 32437539397643) (lf 16643981402) (lf 32437539397643) (lf 32437539397643)) (lf 4094124059) (lf 136903761928345) (lf 3162439)) (node (lf 434221) (lf 1646787) (lf 62129454243881) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 126453501706256) (lf 1597579) (lf 1597579)) (lf 127004935774343) (lf 127008023109831) (lf 1925227)) (node (node (lf 25840603750407) (lf 14362632278) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 113813078204559) (lf 2039929)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 16443449557) (lf 3473695)) (node (node (lf 12684861581) (lf 136355683172466) (lf 12684861581) (lf 12684861581)) (lf 12685107373) (lf 15101305045) (lf 3391835))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 7046766601) (lf 7047028745) (lf 16175177963)) (node (node (lf 7600842271574581174406) (lf 11677491246) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688721) (lf 62128917192721) (lf 942139)) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558569) (lf 118761685926038) (lf 3440943)) (node (lf 15100797085) (lf 1499295) (lf 15101272273) (lf 3457383))) (node (node (node (lf 900803498022609030) (lf 136349911810076) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167038635) (lf 129206509478091) (lf 132507057856689)) (node (node (lf 5570207763) (lf 113261912113206) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 132506252353681) (lf 3187075)) (node (node (lf 12416393365) (lf 14362124374) (lf 12416393365) (lf 12416393365)) (lf 136902151184565) (lf 123709622509769) (lf 3350935)) (node (lf 864778000343957648) (lf 1597507) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 13624369291) (lf 131951999451166) (lf 13624369291) (lf 13624369291)) (lf 4094009357) (lf 14832771277) (lf 134156727894194)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 3557187605) (lf 1089987672217763986) (lf 3326217)) (node (node (lf 50029859659795) (lf 133055940280416) (lf 50029859659795) (lf 50029859659795)) (lf 12685107379) (lf 6241869907) (lf 3162443)) (node (lf 1482915) (lf 1745097) (lf 108807751456828358694338600) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 7181262891)) (node (node (lf 113809185431691) (lf 15436374118) (lf 113809185431691) (lf 113809185431691)) (lf 11879702695) (lf 113813011087502) (lf 1693419988130136120)) (node (node (lf 47830836371463) (lf 13826023502) (lf 47830836371463) (lf 47830836371463)) (lf 1396146124410372118) (lf 9003002018649834406036) (lf 3195173)) (node (lf 1302559) (lf 12953559197) (lf 15101304989) (lf 3375457))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 13490512009) (lf 15906726061)) (node (node (lf 10035389090457605750792) (lf 11677679662) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446929) (lf 123709085573321) (lf 1702423338423107642)) (node (node (lf 7896026205551489900690) (lf 16644595832) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524279136281) (lf 53332287348821) (lf 3244337)) (node (lf 15100797073) (lf 35738222010417) (lf 133606435250403) (lf 3228009))) (node (node (node (lf 1812062219) (lf 100066161770526) (lf 1812062219) (lf 1812062219)) (lf 129205167022219) (lf 927853687049044106) (lf 132506990543024)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 8855446076609772716176) (lf 3285391)) (node (node (lf 7969822186296669536392) (lf 133055269191766) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 119311441666201) (lf 3473729)) (node (lf 319523) (lf 811075) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 11678277678) (lf 42333143965709) (lf 42333143965709)) (lf 12684992683) (lf 15906480269) (lf 2007157)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 5704933397) (lf 3293461)) (node (node (lf 85232590957988797898440714) (lf 16107044965) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12550824107) (lf 6107586635) (lf 3440975)) (node (lf 98967590600866) (lf 56630151028807) (lf 132506789404841) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d24ccc5cb0c69 0x20224cdc2b7057e 0x26764cd8803056a 0xfea4cfc4ad0911) (w 0x10e424d49a18882 0x267432949a3893e 0x269e0458294934b 0x1c424d4c7f90f65)) (q (w 0x26b63ac89ab8ff2 0x1fa439b49af834a 0x25e24d9c7b51363 0x20da4dac9710bd6) (w 0x26e62f589b78a9e 0x20ea4ddc7f90eb1 0x26f64ca89750a9e 0x2ca4dfc17d0349))) (q (q (w 0x12f424d49c180e2 0x1faa4e2c0a71387 0x271e3db869d0dd2 0xf1c4e4c6ed0ec5) (w 0x1c524e6c7bb1397 0x25c24e7c7b50fd2 0x1d824dbc98b136e 0x274638c83c70dd6)) (q (w 0x1d744e9c7e90fcd 0xf1c4ebc69d13ab 0x1f9c3f487d093b3 0x27760be88f693b7) (w 0xfea4efc5bf0bbd 0x1fe439a49e18abe 0x1f9c3f487a093c7 0x1a7c4f3c5b113cb)))) (q (q (q (w 0x27ae2f5869a93d3 0x6a44f6c9ab0f3d 0x240a4f8c5b113df 0x21824f9c96f0d7a) (w 0x27de43689f58d7a 0x1e7a4fcc7f90fc9 0x27b42d849fb8ff2 0x27fe4d487e493fb)) (q (w 0x28062f589eb0ba6 0x280e4b586bd11fd 0x28164b386bd11f5 0x7c43b5879d0e49) (w 0xf1a504c3ed140f 0x1eda505c69f13aa 0x27f40d24a0d8dd2 0x1cd64dd8734941f))) (q (q (w 0x17524fcc9f90e91 0xf9c31449c7938e 0x2140d44a1187c6 0x285611e86149427) (w 0x268250bc0390939 0x286e24e8a1988de 0xfea50ec7f90f9d 0x20e250fc4bd0986)) (q (w 0x11641fd4a218386 0x288e3cf85b088b3 0x1e2c25086ef8dde 0x1bb438d4a258936) (w 0x28a63f187c6944f 0x28ae0f886350e42 0xfb431a8a290ed1 0x1bee3d386fa9453))))) (q (q (q (q (w 0x18a2516c2090525 0x278c3e74a2f8cda 0x28ce15a83c69463 0x28d64b5858d10a5) (w 0x1c5a51bc6bd12dd 0x127251cc7390faa 0x1af447b4a3b87fa 0x28fe35e896a947b)) (q (w 0x69a520c6bd12c5 0x1af44754a438afa 0x291e25b85b0948b 0x23d2524c12f0a71) (w 0x69a525c6b90d76 0x286c24f4a4d82fa 0x26962f589a49437 0xf1c2d886990ca5))) (q (q (w 0x293e3ac879f0f9e 0x29460f582eb0039 0x294e4a9841712cd 0x1d0252ac4c70939) (w 0xcec18c47418fe2 0x10e4220853894af 0x296e50e87b294b3 0x12ec1fd4a5d8c9a)) (q (w 0x69a52fc4390842 0x43c0d44a619472 0x299618282ec94c7 0x299e13f82810d95) (w 0x18b2534c6370cb5 0x1ce414b4a6b8c6e 0x29be38b8a6d8dd2 0x15843574a718352)))) (q (q (q (w 0x29d6342867894e7 0x6a253bc6370c51 0x1aa253cc3c5135a 0xeac42e4a7b8c0e) (w 0x225c00e4a7d875a 0x1e9c3d24a7f9246 0x16bc541c7611503 0x1e02543c3c5150b)) (q (w 0x1e9c3c14a898faa 0x1d2a545c73b0f07 0x27b42d74a8d8dce 0x1e563fc8794951f) (w 0x226e493889b0039 0x2a4647a81810306 0x222e483888b0039 0x227644e89290039))) (q (q (w 0x221e47788870039 0x166c2cb84bf07f5 0x2a4e20b84989253 0x2a562cd859707f5) (w 0xf124f0c55513c1 0x1ba439c4a979506 0x29b6536875e8e73 0x61e0c48013030d)) (q (w 0x1d220c4c4b907f5 0x27e418e4a998ff2 0x2a764ea869e9537 0x1d6254fc9c90789) (w 0x2a8e18e8aa19532 0xc74552c6eb0e9d 0x1fa43c64aa78e32 0x14a4555c7151553)))))) (q (q (q (q (q (w 0x2abe3fc878a955b 0x28743884ab18fca 0x2ace54687148e23 0x2ad632986ed0fb1) (w 0x2a9418f47638ec6 0x220c00e4aa58e32 0x1bb439e488391aa 0x14a4554877e8ddb)) (q (w 0xcec4b04ab7891a 0x23a255cc90b11b2 0x2aee46e88d90a86 0x14a455ecaaf0f3d) (w 0x1bac38c4abf8b5e 0x26ee4dd878a9583 0x2374487833b12f1 0x1bac3d285ae9587))) (q (q (w 0xb8436f87428dd7 0x225c0ff46df8e46 0x2b163b383ec912f 0x1b960f886e50e4d) (w 0xbf61f682fd140d 0x1e7a393c6850d59 0x222a503c29713c6 0x14ea563c9090152)) (q (w 0x18b2564c3e107ca 0x1a1433b4acb84b6 0x2b3e2df862a959b 0x1df2568ca6d0789) (w 0x2b563cf8ad38ff2 0x1e5a56bc4d11529 0x102c24e47978fee 0x235456b88e495b3)))) (q (q (q (w 0x2b6e34286a895af 0x123456eca890e2d 0x2b86320865e95bf 0x2b8e10985ff0bc9) (w 0x1d2a572ca0d0f1d 0x26c614b874b9362 0x217445d8adf0351 0x126403980b295bf)) (q (w 0xf842114ae7893a 0x2bae55681a895d3 0x292c47e86bd12d1 0x217457588bc95db) (w 0x2bc63f4877e95df 0x2ade4358ab710d1 0x2bce1f083e70bcd 0x6a257ac5eb0bad))) (q (q (w 0x12344a04af793a2 0x1ba43c687810a52 0x6a438a87170dce 0x22e400e46e7956e) (w 0x224c00e478d90fe 0x297c3304893923e 0x15542778536956f 0x8860f3822095f3)) (q (w 0x2bee11c823d0cc1 0x197c32e84430c25 0x1104223866095fb 0x2c0637487d295ff) (w 0x5c03b862d0b89 0x22f42a188cc9607 0x9fc143862c960b 0x19344ed86a0960f))))) (q (q (q (q (w 0x2c2e20d849c9613 0xd961b381fb06c9 0x12721b3c2b3078d 0x8244b34b0d8832) (w 0x1272588c8db161f 0x1d2c14c4b138942 0x2c563f886d48e97 0x2c5e0f880090e3a)) (q (w 0x1a7a58cc5e90d39 0x153c34f46818d02 0xa5439a83c49637 0x1b5c36a8008963b) (w 0x1b5e21c8ae88dab 0x1a8258fc0410939 0x126a590c31d13f2 0x20fa36bc49f0dae))) (q (q (w 0x22d2591c3390676 0xfea592c8b10676 0xcfc34f4b278982 0x2c6e19f8b1a9653) (w 0x170a595c2090bb1 0x1ba43a645c383da 0x1c40398630965b 0x2cc65188296965f)) (q (w 0x2cce1e38aa114ad 0x194a59ac33b078d 0x1a8259bc4b7056e 0x18dc3154b398bd6) (w 0x287650e877c9677 0x1b22374c6e90ebd 0x1ba43e94b3d8cfe 0x1b3259fc3c70dd3)))) (q (q (q (w 0x2d0e33f8b418706 0x218a5a2c6370d91 0xcec49f4b478676 0x2a8418d4b49920e) (w 0x1b325a6c3c31697 0x18cc59e4b4f8616 0x1b3c18886c8967b 0x2cb659687b696a3)) (q (w 0x18cc5a9c67f0d95 0x2d5e260849c96ab 0x196a5acc6330d9d 0x14643674b5b8bfa) (w 0x2d7e33f869e96bb 0x1dda5b0c5e90ba5 0x13142dc47778fe2 0x2b4058878c96c7))) (q (q (w 0x2d9e1c986cc96cb 0x91a5b4c68f0d99 0x206a5b5c43f087a 0xad45b6c8c90566) (w 0x26745b64b6f851a 0x2dc655787ce96db 0x12725b9c33f1235 0x15441fd4b75881a)) (q (w 0x2dde29d85370816 0x155c5bcc40b0a71 0x16e4248853896f7 0x2ddc1fd850d0a1e) (w 0x1fa43da4b7d96f6 0x2e0620b849e96ff 0x14ea54dca9b0d39 0xfea5c1c03f0086))))))) (q (q (q (q (q (q (w 0x296429b8b858a2a 0x2c424d4b8788ee 0x2e2620584988163 0x2b1e48480ad158d) (w 0x196c32f82410c25 0x2e2e28b83fa8c27 0x2e362a8855707f5 0x14ea5c7c2830749)) (q (w 0x15a41fd4b918832 0x2e5621d83fa9727 0xfea5cbc62d1229 0x152434f4b998a1e) (w 0xb640fc82d69737 0xb6654c87ce85af 0x2e762eb8b2d0639 0x2e7e19885e90d5d))) (q (q (w 0x18425d0c30506c1 0x2e8e35486ad0486 0x12620c4c4bf0311 0x2ad439e4ba5898a) (w 0x20b4411801c8e7b 0x2ad6546831a9047 0x1d9a5d3c7d10ca5 0x2c561f68009162a)) (q (w 0xfea0f9c1f30039 0x16ec33b4ba989a2 0x2eb628b86c89757 0x2ebe45883391049) (w 0x16b202ac05507f5 0x1e9c3eb4a97952e 0x29264f08a489763 0x16b25d9c5190ce9)))) (q (q (q (w 0x15743544bb58a8a 0xfec27a8bb78c1a 0x90c3564bb98a1e 0x10ec29b4bbb8d52) (w 0x22c4024bbd8a76 0x1b325e0c8b1177f 0x7c25e1c5870cfe 0xbe433386df8dbe)) (q (w 0x11dc23e80ce978b 0x2f1e1bc86ca88fb 0x2f260d28aab0a4d 0x16b25e5c27b1411) (w 0x2f360d289ed93da 0x19f25e7c1110349 0x114c58a4bd185ce 0x10e42f24bd3889e))) (q (q (w 0x16fc33a4bd58886 0xc6c55981a897af 0xc3414381fe97b3 0x2f6e3568bbb0d92) (w 0x2f7618586710d29 0x137254eca9d0785 0xfe41fb85b90396 0x17a433f869a97bf)) (q (w 0x19825f0c5df0cea 0x2af42d84be38bf6 0x2c525f2c529157b 0xfea5f3c4e909c6) (w 0x19825f4c56b0aca 0xf1c35082ab0bd2 0x158c5c94beb8692 0x2ea62658ba89727))))) (q (q (q (q (w 0x12bc4fec9fd034d 0x59c0d24bed811a 0x153c4f386a097df 0x105c29d49e78bd6) (w 0x127401d8ae697e3 0x115c31e862897e7 0x2ec65d887a497eb 0x12225fbc6bd1165)) (q (w 0xc6a5fcc5b115aa 0x2ff60d28bfb9566 0x1bbe2e986ef0f65 0xc145ffc63b03fd) (w 0x30063568bbb1746 0x149a601c6371191 0x1e2c602c1a50b02 0x1e7c3b287f90e36))) (q (q (w 0x301e090871b8f52 0x30262938aab0351 0x17ac605c4ad0c99 0x2ab655681a4981b) (w 0x17ac6014c0f8242 0x1782608c7b90ba6 0x16c2609c2150bfe 0xb9c5fb4c15894e)) (q (w 0x306611c8220982f 0x306e3d785bd0ba5 0x188460ec68b0ce9 0x30861cc8842983f) (w 0x161c3668c238b1a 0x309460385ac984b 0x16b45d8864c980f 0x1db63b683ec984f)))) (q (q (q (w 0x2fdc173868b0cf1 0x30ae0e888029853 0x22d2616c3af17ed 0x4c44124c2f8692) (w 0x2eec5ff8ba29863 0x30ce43f8bff85ca 0x3ac5ff8a650d59 0x1a1c2a986790a6e)) (q (w 0x174c4ff86a097ff 0x27fe46288c90bd6 0x27fa3a4c9fb0e91 0x14ec1fe89fb8c6e) (w 0x2a424f4c35867e 0x3ac298801d027a 0x14f42aa8825186a 0x19e445888b910fe))) (q (q (w 0x14c634586750b76 0x18dc4ff83a71649 0x30d629a83fd17ee 0x19342508a130935) (w 0x1ecc38c87f90f9e 0x17ac60885d30f4e 0x1c6646286331192 0x1c62509c4a10b5d)) (q (w 0x2094095885d0c6e 0xff40838c350a9e 0x16ec29885350a6e 0x2ffc466868b0cea) (w 0x14c645f8c2d10fe 0x1d3418d81d31649 0x17ac2e987b70faa 0x1c6646288b11192)))))) (q (q (q (q (q (w 0x74c0428b2517b1 0x4f438c84c50936 0x1c6608388b110ba 0x17ac3dbca5d0ba5) (w 0x128426288c914bb 0x7438c80a90936 0x2ddc29a80eb07fa 0xb6c29888c1171a)) (q (w 0x1a2c33a86790b76 0x21fc6168bff119a 0x23141fc86331172 0x301c5fb4531917e) (w 0xecc5fb471990ba 0x1a1c29e871917ff 0x301e32a86a88e33 0x1a1c45e87191746))) (q (q (w 0x2e945d147199162 0xc843554c2d8ac6 0x7404f84df0caa 0x30b4460871905d2) (w 0xfe443f86870cf2 0x22e42118499093e 0x18dc06384de8e33 0x126424f83f90b4e)) (q (w 0x6a2063c8b90846 0x21442e8c2d8242 0x305c45e8bff1162 0x1f5438b868b0cf2) (w 0x23242f5864d0fa6 0x233406388c1174a 0x127c24c84a10e32 0x18cc45c85310846)))) (q (q (q (w 0x2c22063c8bf118a 0x300c298c5eb095a 0x209431988b1067e 0x230433c88cd182e) (w 0x2e3428b85550aa6 0xfe445c85350a7a 0x14f45d14719918a 0x30d608a8be49613)) (q (w 0x20942b38c3317ed 0x23242568401186a 0x2c2446286871162 0x2c2660b86370d0e) (w 0x2c2446085631801 0x2c2643f86870cf2 0x30062f584ad0f6d 0x30443c8c7a70f21))) (q (q (w 0x300a608c1210a52 0x18cc2008c339802 0x19d42dd8c32986f 0x30ce31984010d16) (w 0x22f261cc25f14a1 0x27ea619c8cd1866 0x16ec6088a7d164a 0x1004458868b0cea)) (q (w 0x233461488c51176 0x108438c88bd1612 0x22fc06388bb1172 0x19342588c2a93f7) (w 0x174c3d987f90f9e 0x19d42dd8c030bd6 0x27ec2a488250d16 0x230446684010c66))))) (q (q (q (q (w 0x1c6445e8b091866 0x31c45d88b90842 0x31e60f88c5117e 0x17ac4f589db0c99) (w 0x2fe238cc8c51192 0x1d943a849fb895a 0x14d402085368ea3 0xff425084989613)) (q (w 0x126c01e84989807 0x106401c849e9823 0x4ec29d4c299722 0x300419f83fd1162) (w 0x230441288cd0a62 0x2e342aa85531176 0x22e45848c290a7a 0x30d4412453187f2))) (q (q (w 0x30ae31b8ba30ace 0xff46158a5d1199 0x128426f80a3093e 0x23141fc86331822) (w 0x297646086371192 0x30dc2568c2b1199 0x22c452e88bb0802 0x230431b88c9118a)) (q (w 0x14c445e8679182e 0x232434586750b76 0x18cc46280c70c6e 0x305e1bb8bf694bb) (w 0x30ae45c8a950d9a 0x297429e8ba31609 0x14c433c8c2b1182 0x232434586750b76)))) (q (q (q (w 0x231431980c70c6e 0x1c62063cc1f117e 0xc7a298c8c9095a 0x16fc60e4a5d8ea2) (w 0x14d2063c0c7183f 0x16ba619cb090842 0x30442114c35895a 0x14f42d644238932)) (q (w 0x30ee2568650986f 0x31c61ec63d07f5 0x30e413040c79172 0x15645d14c3f80e2) (w 0x310e2ac85b89883 0x16ba622cb250d39 0x14445d14c47896e 0x18f41fd8c498a1a))) (q (q (w 0x16ba625c0c71172 0x31363e987d50f46 0x2dc42924c4f8c9a 0x314625684010c9a) (w 0x1f4c3ea87a30b61 0x108c2508c538c9a 0x22f45828c511176 0x17ac31e83fb09da)) (q (w 0x22e44648c4b119a 0x231406384e10c66 0x31a62ac6371182 0xbfc3414c499892) (w 0xff42de8a0113fe 0x1e7424e87af0fbe 0xfb4401876b0146 0x128425a84b70966)))))))) (q (q (q (q (q (q (q (w 0x2314461887d116e 0x117400e8c531192 0x2c142f58c511176 0x21fc4648c49119a) (w 0x138431986170cca 0x13b445e84f109f2 0x31c45c847307f6 0x230462a8637118a)) (q (w 0x315609081a49893 0x315e23d84790b71 0x14442878c070b71 0x312c31c83fb1726) (w 0x312e62480c71172 0xfb43d587f10ecd 0x143428785b88ecf 0x312431e88b907f6))) (q (q (w 0xf345924c59818e 0x1af445986cd075e 0x26741e24c5b8d42 0x1b340e98383116a) (w 0x131c62d8549104a 0x1f4c3ea87eb0ebe 0x23242f584a10c9a 0x151c3b347eb8c66)) (q (w 0x1edc292844f0b7a 0x1fac45d84010912 0x1f543fc878f0efa 0x128432687d30f9e) (w 0x143c45f88bd18b2 0xfec27c84ed0a22 0x22dc46485eb0c7a 0x199445c88c310fa)))) (q (q (q (w 0x31c27086330c2e 0x231462588cd1892 0x1e743ef47eb8c6e 0x31261f686830ed6) (w 0x1aba625c5eb0ba5 0x316630185e10476 0x178262dc3210ced 0x317e3018c5d842a)) (q (w 0x318634482e30ced 0x14342878bdb0d99 0x31c31e868507f6 0xfb25edc87f1172) (w 0x1e7c2d647698ed2 0x30e41764c638ff2 0x22e461e4c65842a 0x7422e841e98cf))) (q (q (w 0x18c42ef85e10086 0x31a60fc82810c2a 0x1784171841b043d 0x31ae30a81ff0bbe) (w 0x177c2f0841b18c9 0x107a632c1fb0b7e 0x31b62ef85e10086 0x7410b841b0bcd)) (q (w 0x30fc5124c6f88ba 0x179c1fe841b0a4a 0x16fc3188c65047a 0x28962df8c6b18de) (w 0xff43ea878f0a49 0x8f432685e70fa6 0x12b463685e90c2a 0x19dc6348a251176))))) (q (q (q (q (w 0x13b428888bd160a 0x22e443f8c6709e2 0x16fc06384e10c66 0x1f4e5ed88c90fd6) (w 0x28562ef8a150bcd 0x319c2888c2b0ced 0x16fc3e988c1018e 0x1aa2063c8bf0fd6)) (q (w 0x18dc06347d38bf6 0xcfc0e98824818f 0x1b223f5c8b1164a 0x97c5fb4a258d0a) (w 0x305c33c4bdb8c5a 0x22fc06386850d96 0x30fe22b84229857 0x306a632c3fb0312))) (q (q (w 0x2f9c37085ed0f3a 0x114c27480270012 0x267c24685250a52 0x1fe43dc877d0f16) (w 0x16ac3d2879f0f4e 0x209260dc4ad0802 0x15d2633c5290222 0x31a629a853b0262)) (q (w 0x31121f6c76b07d9 0x19e41d7867f074e 0x1f945fb88b91872 0x2ca3b5c7b30ff2) (w 0x15d425e80710256 0x14d429d8499093e 0x16ec3b585d307fa 0x115c614862d0c52)))) (q (q (q (w 0x233445c83fb018e 0x16ac2bc899e8ed7 0x1fe43f4879f0efe 0x30a625687b30f6a) (w 0x1fa45d3c275174d 0x14c43e287e70c6a 0x1eac33f87f10d36 0x22dc2dd85bd0cea)) (q (w 0x185c33288c310fa 0x232425688c50bd6 0x23142f586ee8a63 0x2f6a31ac8c9095a) (w 0x4bc093801d08b6 0x14c431a83fd0a76 0x22ec619853d0aea 0x31c43f88c10ed6))) (q (q (w 0x17ac45c83fb08c6 0x23144648c2b119a 0xde403482608ddf 0x18b458384810936) (w 0xf0a034c4570972 0x22cc1c988b50692 0x1f9c3f4875d0d7a 0x14f42ad869b104a)) (q (w 0x19fc1c180691866 0x1bbc54a86c90d9e 0x22e41fd80c710fe 0x232461588cd0bd6) (w 0xde45fb4069918a 0x18b423b86ef8d9e 0x22e422b84230ed7 0x1004298863497b7)))))) (q (q (q (q (q (w 0x31c5828bdb1176 0x22fc4668463118a 0x2c941e14531917a 0x16ec3f48bd10eba) (w 0x17ac34d8a010fce 0xf1231ac8b50706 0x13344ce89a50dd2 0x18d429e85b90942)) (q (w 0x1af44598393116a 0x1b3c200867f0706 0x319454a88bb0d92 0x1a445e85311182) (w 0xfec46280c7117e 0x232461588cd1172 0x14c613a8a2880d3 0x1934329854d0a96))) (q (q (w 0x230c45b87cf1446 0x49c41246358bd6 0x1f9e29e854f0a6e 0x2c1c32d860903fd) (w 0x1b2c2388477060e 0x288e3428a250cf2 0x288c309846f0ed5 0x22e41fd80c710fe)) (q (w 0x2b542d7406980d2 0x1dae257808d0916 0x5f40b48c211165 0x28a62bc848a9447) (w 0x138c5e94bdb8b5e 0x14942f8802d09d2 0x1e2c2e985d90912 0x1e9c3fc87b90efa)))) (q (q (q (w 0x16ac55f87a50f3e 0x1c5c0d3477d8802 0x12343c0c7810faa 0x1a445f478b811a) (w 0x22cc1d788b080d3 0x1fe660b86ca8f4b 0xc6a5e9c3b310b9 0x1a2c0344bf78242)) (q (w 0x3fe07f851e80d3 0x1a433c80c70ff1 0x318c3d94069917e 0x1fe61a489e68f67) (w 0x18ac314807908bd 0x231462588c8982f 0x2c941a48c309843 0x27541e14c2b916a))) (q (q (w 0x2bc43da4c318d42 0x2324610899f0f6b 0x31162cb86c895e3 0x161c3644c638d16) (w 0x230c43e88b70efa 0x31ae09088b098cb 0x1972637c401181d 0x2a543644c718bd2)) (q (w 0x31d6200899e98e7 0x31de1bd827f04c1 0x31e61fd84710d9d 0x1a263dc4170a69) (w 0x31dc45c8c79183e 0x16fc33e862900f2 0x21fc0638069159e 0x21fe2fd865a80d3))))) (q (q (q (q (w 0x149260fc1d31349 0x2340d34c799562 0x31fe1fe848c98fb 0x1ab2640c339078d) (w 0xf9c2e1434d869a 0x17060f685c08b87 0x89210fc1e7043d 0xf9427a422583ce)) (q (w 0x17160f685c489eb 0xbba20fc3e1083d 0xf9427b42ef83d6 0x9860f4826089ef) (w 0x98a132c1e904c9 0xf8c22f426383d2 0x88e0f3822288bf 0xbb2210c3e10841))) (q (q (w 0x7a413342ed83d6 0x11861f1846084cf 0x299250cc3e31431 0xef45b64a6583d6) (w 0x2d960548b6496db 0x17d263bc1eb18ed 0x173434145f58b92 0x10261ec84088d07)) (q (w 0x93a22ac3db08a9 0x17242fb424f83c2 0x17e62e485f88bef 0x83a170c1e305c1) (w 0xf74275420f83be 0x8460ef821089d7 0x1012203c3d9080d 0x7942de440587b2)))) (q (q (q (w 0x2be60938af88b7b 0x297a5e1c3831785 0x2b245c34a5f87c2 0x2f7e2cc8bde970f) (w 0x2c0a5e2c5cd1789 0x2b245bb4b0383da 0x2f9e1ee8be696ef 0x2df255bc3e1156d)) (q (w 0x150c3be4b7d9592 0x1b8637080088efb 0x22371c6e30011 0x1b6c00446d98db2) (w 0x2636e80088db7 0x7c236ec71d03e1 0x1c840f8471d8e3e 0x1c8639181f08e3f))) (q (q (w 0x1afa0f8c72503e1 0x1fdc38646bf8fea 0x1c163f487048e1b 0x1c1a37cc7d50df1) (w 0x1d9437e47078f4e 0x1c263b287088dfb 0x1eaa387c7650e1d 0x1fc43b747238fe2)) (q (w 0x1cb63f8872c8e4b 0x1b62397c7f30e5d 0x1fcc38e46d98fe6 0x1d963f187ac8e3b) (w 0x1b6a3b7c7e30f7d 0x1f8c38f46db8fc6 0x1da63f187688e3f 0x1c82004c7cd0011))))))) (q (q (q (q (q (q (w 0x1e7437a47218f9a 0x1bfe3ce86fe8deb 0x1e1a3b9c79d0ee5 0x1e7437047878f3a) (w 0xfb63ce83ec8dc3 0x1caa37bc7570ded 0x1d5c3a3472b8eae 0x1b8e3ab86e28e8f)) (q (w 0x720f3c1e70039 0x7b400e41f783ee 0x7760ee801c83db 0x720f4c1e90039) (w 0x7d400e41eb83d6 0x1d5e42d801c83eb 0x723cec89f0039 0x229c00e47a79156))) (q (q (w 0x1eb6457801c8f57 0x723dfc8a30039 0x3c0ff401d9002 0x5600a81fe801f) (w 0x7fa00cc01903fd 0xf7c2de41ff9122 0xf9c2e045bd8b8e 0x1f562888bdc8f9b)) (q (w 0x7720f6c3e703d9 0x219c3ab41dd911e 0x1e76497879c8eaf 0x1eaa3d3c93b0f4d) (w 0x24fc3d647ab926e 0x1efe49987be8f5b 0x2f1200ec80d0039 0x1d458147e383c6)))) (q (q (q (w 0x1fa61f28bb880eb 0x22e41fd851118e5 0x31ca3f8c069018e 0x1b3a3f9c0c71172) (w 0x11c437747f586f2 0x1fcc33686290c56 0x1bbe03487f1018e 0x1fc62a3854107d9)) (q (w 0x1e32377c6ef117d 0x27aa3f9c49b00e2 0x1ebc2de47f798f2 0x7f410e82ec9003) (w 0x13d420e82610bce 0x203607981eb06fe 0x22fa42dc32514c9 0x1bbc447c8c70d72))) (q (q (w 0x5400781ea8ddf 0x13d407986769123 0x228e23d865e913f 0x229e1e286e90ca1) (w 0x1272455c3b710b9 0x1b843a248af96ca 0x1a7c5588526925f 0x2c0e35d88b29563)) (q (w 0x31525dcc7510635 0x19043094bc582d2 0x2ece2878bb297bb 0x31e633b85110cf9) (w 0x21723c0c781091d 0x1cc2304c83834e 0x321e24e8499190b 0x191a644c6b9118d))))) (q (q (q (q (w 0x3114645c6cd050e 0x323e1fe8a14991b 0x1942648c6870fa5 0x1c41314c939602) (w 0xf1c4ea86a0992b 0x196c15585e913ab 0x3c3c64c978cbe 0x2eaa64cc0150032)) (q (w 0xe4c3674bab85b6 0x29f41d48c6a9937 0x327620e878c98d7 0x2f2264fc3831539) (w 0x158c6484ca18222 0x328e4e483c29923 0x329646586b5117d 0x4545584ca78dde))) (q (q (w 0x2c574849c9563 0x26b41e14ca980e6 0x193450e84889957 0x32b60d2885c943b) (w 0x14e2657c3990d99 0x18cc3264cb1820e 0x2ac619f8ab09967 0x32d61e18b430d3d)) (q (w 0x2abc4e48cb78fca 0x1ef42fa4cb98f26 0x1cc3c647bd8e3a 0x14a40428a3a9977) (w 0x322e64586c89477 0x1d8c1e34cbd8d1e 0x32fe18886ce8ec7 0x14ea660c3110d29)))) (q (q (q (w 0x33043674cc3807a 0x11c43144cc18d92 0x184c2508c64998b 0x16ec2df866d118a) (w 0x319603480c7119a 0x331e3b08a810b61 0xe6c664ca971169 0x17fc15582831932)) (q (w 0x11dc1c1865b0cbe 0x332e32086c90d96 0x2d12666c2831931 0x16fc336861308ee) (w 0x161c61186ce999f 0x97c64e8a1499a3 0x13cc0638acf0b7e 0x1a3464c4c9d80d2))) (q (q (w 0x184c32d8b450bfe 0x18ac237847104ae 0x31c45c8c170c52 0x3356015840899a7) (w 0xb442f48b250d41 0x33661e188b499af 0xfea66dc12b0a6d 0x1b3c66ec5a10b46)) (q (w 0x22e40b48a231086 0x1a2c27680fe9447 0xbfc1178a2a81ff 0x309c350865304ea) (w 0x2eb266fc9eb0bd6 0x33866608bad8a2a 0x14e429a80ed09ed 0x10442fe85de99c7)))))) (q (q (q (q (q (w 0x339e20885de99cb 0x3392674c3f5182d 0x10e432d4ceb8b7e 0x110c32e4ced887a) (w 0x4ac29c4cef8cbe 0x122c66a848899e3 0x33ce15583c699ab 0x267a67ac5bf0c51)) (q (w 0x305c22683f5191e 0x267e24185bf0c52 0x323e35082ff0d05 0x33de34584ed0ce9) (w 0x19da647cc8f0d35 0x9c3714cf98d1a 0x33ee246848900c6 0x14a406e84eb0f12))) (q (q (w 0x1e6c2ca40dd8a4a 0x18c22a45958ed2 0x16c2031c48d0912 0x4ac656479b895a) (w 0x11b42984cad820e 0x14c62f5864d0ca6 0x1f0a67ec3fd0a71 0x22ac5924cff8dca)) (q (w 0x340654185ac9157 0x328c3d44d038786 0x277c22385349a0b 0x1dea683c0690822) (w 0x122a67dc06319f6 0x17a44ef4d09889a 0x2af655e85269a17 0x149432683fd1a15)))) (q (q (q (w 0x1e7c3d18aaf1602 0xff42708be09a1b 0x1e84294852713a6 0x21742d88cb90242) (w 0x22c41d988b5164a 0x2f862df83af074e 0x343e2f3843d0bc1 0x33bc346860b1999)) (q (w 0x18dc5a28a690d9e 0x333625084ad1192 0x3446140807904c5 0x2d12689c389152d) (w 0x2c52517c637145e 0x1df44624d158126 0x333460b8be10b76 0x230c45c863719a2))) (q (q (w 0x22fc241887d116e 0x27946474ccd87ea 0x1ad42bb84e30b56 0x1b4461185aa9a2f) (w 0x2aa433f86330f42 0x345c29287f718a2 0x174c2de87230fb6 0x231420085eb1852)) (q (w 0x333446484ad17c2 0x232c35e88b300d2 0x22fc35c88c70d6a 0x33346328cd28fef) (w 0x2c1445e88cd0906 0x1ad446586bd1166 0x308e45f86b9118e 0x1e8424485790b55))))) (q (q (q (q (w 0x14943c78aa91512 0x1af45f088b29853 0x1ae446386b51196 0x233461188c9095a) (w 0x2f8645e8b05117e 0x30a45f084011189 0x138461188c9095a 0x2c1445e88cd0fee)) (q (w 0x33a466947f7917e 0x22e431b8b450cda 0x308e2508c9697c3 0x231445a8b250efa) (w 0x305c2dd85bf074e 0x230c45c8637075e 0x22fc241887d116e 0x267c360867498a3))) (q (q (w 0x113c63a499f8b7e 0x2b4c4cf88c51836 0x232425685ab0f3e 0x22e403483f518a2) (w 0x233443e88b71186 0x1af44598b05117a 0x1ae446386b51196 0x267e3fb8587117e)) (q (w 0x16fc67a8471182d 0x200c3f28cd69837 0x12bc5578a690cbe 0x100461485250942) (w 0x18dc1d78c1b118a 0x1af445984831172 0x1ae446386b51196 0x18cc6864c51917e)))) (q (q (q (w 0x30a420088c51836 0x314446484ad0b56 0x120c45c899f09c2 0x232c58288bd119a) (w 0x22fc35c88c70d6a 0x14e23fbc7f70b0e 0xc1c177499f883a 0x3196209853898a3)) (q (w 0x31d6524841307f5 0x323a666cced0a69 0x1f2c3f0899907d6 0x9d411782ff0dca) (w 0x274c32989eb0d42 0x309c3d187a11602 0x69217fc5eb0b56 0x111c53447cb951e))) (q (q (w 0x18dc6668cd78882 0x22c419f831a999b 0x186c30c8af09a1b 0x21f446182ff184e) (w 0x232446285eb095a 0x1f7c4e98c8e95e3 0x162429883ed0fa2 0x345e2f582ff0b16)) (q (w 0x28742de844f0ecd 0x1d9e25685eb1802 0x2c9450ec9d70785 0x19fc1c18393116a) (w 0x18cc600c6c90d9e 0x20941fe81310ece 0x152c2a785350a6e 0x17ac2568d170a7a))))))))) (q (q (q (q (q (q (q (q (w 0x109466688c51192 0x22dc46180691a0e 0x232c46388bf10fa 0x15e41ff8bf89a33) (w 0x22dc46182ff1a2e 0x12b435c86b510fa 0x346e0988c0097f3 0x30844cc8b7f174d)) (q (w 0x14e41fe8767174f 0x1ebc3e485bd1a36 0x152c2a783ed104a 0x17ac5fc853d0a9a) (w 0x31c1fd88c508c6 0x22dc46188b9193a 0x2f8446484ad09da 0x231c46687f71a32))) (q (q (w 0x22cc35a88cb0d72 0x2fe624188bf0d7a 0x1a3468dc2e50ced 0x181431f8c991a3b) (w 0x16fc20889df182e 0x16ba68fc3f51172 0x30ac1e1869d1786 0x1f644e483a7116a)) (q (w 0x1f444e987d71502 0x16bc2be8cac9787 0x1f643eb8a271502 0x4c460086330c9a) (w 0x22fc35e88b30a72 0x30062a788250a7a 0x18cc364866d182d 0x152c60083fd0ece)))) (q (q (q (w 0x347c46285eb1a2e 0x12b45fc83f5084a 0x22e468c8be11192 0x120c43e88b71186) (w 0x1af445987f7119a 0x1ae446386b51196 0x333c1fd4be1917e 0x22e40348cd309da)) (q (w 0x19b43654bf98c6e 0x169460b83991803 0x2fe41fa83f7199a 0x32b25fcc8b90c6e) (w 0x217431a81691356 0x210c29c88250256 0x118c2d1853d0a9e 0x13b446283fb05fe))) (q (q (w 0x230c45c8069193a 0x232c46388cd10fa 0x32ca31ac8c90b0e 0xe043398c171786) (w 0x29243c6825f0306 0x14d429c882509e6 0x17ac17f853d0a9e 0x347c2d288c50732)) (q (w 0x22e431a83f507ee 0x22fc466887d1186 0x231c5fc88c90b0e 0x2e9a17fc5a71196) (w 0xfb43d787c90b7a 0x15342a584630ece 0x231457883fb0bd6 0x22e40348c9d09da))))) (q (q (q (q (w 0x22cc46688b71186 0x232c35c88c70d7a 0x18d646484ad0d6a 0xe04365866f182d) (w 0x2e9e1cc825f0306 0x2e9c3c684f30fcd 0x2bc42a587670c66 0x347c20985a5118a)) (q (w 0x18d41fa83f7084a 0x232425682ff07fa 0x22dc46188b917f2 0x22cc2d388cd0906) (w 0x232c35c88c70d7a 0x161c3fb88bf0d6a 0x1d641e342ff97c2 0x4bc093878c8c6b))) (q (q (w 0x1f9e6008c168ecf 0x1fde29e856b18cd 0x2bc622f801309e9 0x338a5d3c4010a49) (w 0x170a5e1c3f70822 0x29a460b8be18bfa 0x44c1074bf98c6e 0x175c39582bd022a)) (q (w 0x26a43d883c70a52 0x1f942de89c9155e 0xd2435089ff0fde 0x44e46488c50bd6) (w 0x19d433b82eb09e9 0x83e60d85bf0d82 0x3262089c5490225 0x182c346872b872e)))) (q (q (q (w 0x18dc5348b450d9e 0x1af435c88b3118e 0x329437784d1117e 0xf0a4ffc2ff1182) (w 0x44c45a4b439686 0x44e0dd81c1104a 0x2b4c41287cf183d 0x23456f848d0222)) (q (w 0x2314200811310ba 0x2334241861713be 0x12844ff88c90cca 0x134c40184390886) (w 0xbfc4608ca50dde 0x231468586528227 0x1c5c1fe84011602 0x5a42588c7d0f16))) (q (q (w 0x7444ce88431006 0xbfc46081d3038e 0x44c2dc4adf994a 0x230445f86b9118e) (w 0xe4c5ac411385fe 0x1c5c58089a50c9a 0x2ffc42e808d0352 0x22cc4ef88c50bd6)) (q (w 0x1af44018107118e 0x134c21c8a590d72 0x16e445f84a10886 0x1bbc4668113117a) (w 0x232465282ff1182 0x2cf4328411393fe 0x1d7c4e98b010d3e 0x12c41a483c70eba)))))) (q (q (q (q (q (w 0x70440188b5133a 0x7546174b3d837e 0x2343f288030d42 0x10043fb8aef155e) (w 0x2cf442e81110bd6 0x23344ff88c90a7a 0x15ac4128557117a 0x230465286ef0226)) (q (w 0x277c44747f785fe 0x10ec22387f7118a 0x230465286ef0226 0x18dc64b411385fe) (w 0x27fe5ff88be8fef 0x1d6415587eb078d 0x18dc4d5865f075e 0x22d440188c918fa))) (q (q (w 0x23340e981d115be 0x22cc35c88c70b6a 0x27fc42e81690d7a 0x44c45f859f1086) (w 0x231256fc2ff1182 0x2aa42948401041e 0x15240888bcf0e2a 0x22e42908adf104a)) (q (w 0x1bbc1fb88cd0906 0x22cc35c88c7194a 0x27fc42e81690d7a 0x44c45f859f1086) (w 0xb4a107c2ff1182 0x182c3f3865f072e 0xfd431b8a69199a 0x232425889a495bf)))) (q (q (q (w 0x31f438b8b0115be 0x22e40e981d11006 0x120c3778d1f118a 0x1f9c1ca872a95bf) (w 0x18dc5348ccd0c16 0x1f82577c3f51172 0x1a0c1388b3d8dca 0xf1c10282f50a06)) (q (w 0xc6c34e86a10786 0x2a344e98759063a 0x43c0d287151356 0x24c58b4bff8692) (w 0xe2c15e8109021a 0xf1c0d281a704e2 0x4364e48a270786 0x19343e482751331))) (q (q (w 0x113c24283ed0ca6 0x13842dd85851842 0x19fc28186790cee 0x1f643f7869d0d42) (w 0xb9c08687990f76 0x230c1a48bff1162 0x1094332887d116e 0x5a456f88250b0e)) (q (w 0x27fc42e859f1086 0x16d457788c90bd6 0x83c45e8d1f118a 0x22cc37786b9118e) (w 0x230408988bf0d7a 0x23342418ca505fe 0x4341d388b4821b 0x43645f86bd1166))))) (q (q (q (q (w 0x2b12089c137133d 0x87a107c0630eee 0x190436442ff8086 0x178417f85de890b) (w 0x1f2629e85b085ff 0x18a24ffc50d1431 0x181c1fd4adf8c72 0x128e2518d1495df)) (q (w 0x154e2ae855307f5 0x339a5ffc6010bbd 0x10ec6364c018c02 0x159c1fd4c178bbe) (w 0x11dc4d04c1f8ade 0x2e6461949a18a2a 0x30ae31c865a9843 0x3262617c23f1931))) (q (q (w 0x2c1c3674c67861a 0xe5c3674c9d8c7e 0xe543664cad8c7e 0x1ca41084ccf8d22) (w 0x181c32688c899a7 0x17a42eb4ce78bd2 0x34561a586ac9a17 0x18fc68bc3a30d9d)) (q (w 0x347e1a886ae9a33 0x182432e823f0d5d 0x9f41694d218c6e 0x34961fb8ca69a47) (w 0x3262693c1151161 0x329e31f8ca70c1a 0x1baa694cba914d1 0xe8c64c4d2b8942)))) (q (q (q (w 0x288c42e4d2d8742 0x163468c88429447 0x29a44644d198b0e 0x30aa697c4a1095a) (w 0x14b40344c2b9752 0x277c2df843b182e 0x1a2468a4c179172 0x34c662c82fe9a2b)) (q (w 0x18040638c1b1449 0x34b44214d339172 0x34d62c3858d0d9a 0x69269bc2870d99) (w 0xb9433c4d39821e 0xebc5d74d3b8d12 0x22cc1c988b50786 0x16b43d489c90d7a))) (q (q (w 0x1b2c45f85870706 0x154c2b0863d144a 0x1a1429e88c11172 0x174a5d7cca5021a) (w 0x19dc3c785bb141a 0x13d420080f30a4a 0x1a446284e10a1a 0x120c2f484471a66)) (q (w 0x34f645e86850a7a 0x15bc41282e71a4d 0x2afc27080690cf2 0x1af461488b30aee) (w 0x34bc46284010a7a 0x23042418d3d182e 0x22f4652810d0d0a 0x22fc64488bf175e))))))) (q (q (q (q (q (q (w 0x198431d8c2e957f 0xe642d24baf8cb6 0x305e3428a250d96 0xfdc60b8633189d) (w 0x22cc6998ba307ea 0x22fc35c86bd118e 0x1a1435485e91182 0x230424184ad0c92)) (q (w 0x30a60868ca5157e 0x1caa617c6430d95 0x18dc365872b861a 0x1ae435e88c71166) (w 0x1a143568bbb117e 0x23240868ca5157e 0xa1c6334c299852 0x30a42c38a250d9a))) (q (q (w 0x2afc3428bbb0d5a 0x19d255fc10d194a 0x174c2dd889f913e 0x16fc6004c298802) (w 0x313e39186dc9803 0x61429c800b0279 0xe041d980f109ea 0x19dc1ac86790c46)) (q (w 0x1b2c6538d15060a 0x349435e88b30e56 0x167c21e8bbb0d5a 0x1aa422185b9117e) (w 0x329437785690d0a 0x22fc6448abf021a 0x126421d8422821b 0x319e1bc8260957f)))) (q (q (q (w 0x320e0428b651905 0x982653c45707f5 0x285c29c4d278502 0x1a3c5d14a178832) (w 0x27c3c64d2f87ee 0x12443144d338146 0x34fe31f86ca9a7b 0x127265eccbd07f5)) (q (w 0x105c5498a171976 0x35060d4885c9977 0x14e26a1cbb10ca1 0x31ec20b8cbb01da) (w 0x41c0d88d409977 0x18f466041b1810a 0x102c6714cc187f6 0x1c424d4d4187ee))) (q (q (w 0x351e22e86311a8b 0x153c29c87671049 0x115c56f47678a7a 0x351c50b878c95bf) (w 0x27964f285ac9a93 0x1b926a5c3f70b49 0x1a26a6c2b9057a 0x115c67a4d4f8816)) (q (w 0x300467b80c707f6 0x1aa26a8c5bf1172 0x18cc063855d19ce 0x115c27987e899cf) (w 0xddc3168c990cf2 0x1b2c5e38395072e 0x12723f4c685144a 0x102c25085390362))))) (q (q (q (q (w 0x1fa40638ce70aba 0x1a1445f86bd1166 0x30123f4c10d1176 0xecc458885d0242) (w 0x2f1e35e88b3075e 0x2c043f488bd117e 0x1e7c3d18a27155e 0x286a3f4c5ad0f52)) (q (w 0x1fa44474c058362 0x1fa64608ca5119a 0x3522673c4711709 0x28542798443088e) (w 0x105c2df8d0713be 0x1a5c6a4c88f1a0f 0x43445d8ca50fd2 0x289c5578bc69aa7))) (q (q (w 0x16b445e87a90f3e 0x23046a98bc7917e 0xe9c1d78b249aa7 0x274c35e86a11166) (w 0x23142f585ad0f42 0x1fa46a988bf1192 0x21424d47e99182 0x355621e84989aa7)) (q (w 0x1e346abc45d0935 0x4d429b4d599a66 0x35644014d5b89e6 0x357625084b7142e) (w 0x14d26afc6870ce9 0x103c6ac4d4f9a9e 0x358669984c3093a 0x31c44f850f1449)))) (q (q (q (w 0x18042df8d5117ae 0x346c64c4d638d0a 0x22cc60b863f0c42 0x110c24c88bf0d7a) (w 0x34bc5d183f5087a 0x2eec08688bb1ac6 0x14f465286850d52 0x346e44788cd0fd2)) (q (w 0x22ec34b8d491609 0x115c4e14d49821a 0x358469983fb1387 0x31344d24d619172) (w 0x1af445983a71ac2 0x13b427988bf1aba 0x269608688bb1a9e 0xbe2ea802f0809))) (q (q (w 0x352446289a5111d 0x14f468d8697160a 0x329446088c90fd2 0x2a4c239865a8fd3) (w 0x12624d2c4bb0bf6 0x12ec5934c4d88ae 0x12ec50b87f2964f 0x22e406383fb0c5a)) (q (w 0x1fce6a784f309da 0x14da5c4c4c11711 0xfd461f4d1b89e6 0x1abc3448bae987f) (w 0x11743f94baf8d52 0x285c5d7878d0c0e 0x13b45938d4f09e6 0x33223c6c8b91a9e)))))) (q (q (q (q (q (w 0x1b2c15583830796 0x154c25d86410cbe 0x227a3f9c53d1172 0xfe46658c3f0b82) (w 0x2eb41fd4baf9172 0x1ea2664c63719ae 0x2ed445a89cb9396 0xaac4128331079e)) (q (w 0x181c57f856f0d56 0x2ed611f8660879f 0x170464c85fb0d56 0x19e433a8643060e) (w 0x14542868bad0d9a 0x22e45d78cc907f6 0x332e34287f30a7a 0x1aac19883c919b1))) (q (q (w 0x1ea432a83831392 0x26842d58a250d9a 0x22f41e78ccb0942 0x1a1445c853d0fe6) (w 0x223a1e4c10d1176 0x43445d83cf8f1a 0x2d1428780688f1b 0xfec65484610fe7)) (q (w 0x1a1445c8baf0846 0x1fcc2e08bb28847 0x12ec60383fb144a 0x1aa430387d31172) (w 0x1e3421147f38d0a 0x1a1435486070fa6 0x43445d83c90fe6 0x197c14186ca8847)))) (q (q (q (w 0x20941ac8c990c86 0x108c1e788bd0a8a 0xf243568bbb0fe6 0x329446088cd0d0a) (w 0xf2608688bb0fd2 0x105c5498c850939 0xfec2768068879f 0x13b459344239172)) (q (w 0x1e3645c8c7b1976 0xfd43f9c40b190d 0x2ebe18382ec911f 0x6a2642c67f0cf1) (w 0x28ee53e8c6b1476 0x22fc0be81210f49 0x127404281a70352 0x320c3208a228f4b))) (q (q (w 0x13cc1fd88bf16ca 0x289c0d8853b09da 0x1cc3b385ad0f52 0x22ec45c849d0932) (w 0x33dc1fd4a23821a 0x184c06386410b82 0x22ec45c8a23082e 0x2092511c697021a)) (q (w 0x2784083832b1a1a 0x170416d8c7b17e2 0x13b467b87510cf2 0xfec21187a90d16) (w 0x288c25084bb0b5e 0x108e08688bb1172 0x1a5c2118b05178d 0x14e46648c868847))))) (q (q (q (q (w 0x16b43d48a270362 0x127424c80730ece 0x13041fa88b90816 0x6c608688bb0846) (w 0x22ec3fb87a51155 0x2c0a3b3c8b5021a 0x1d9c64347a5875e 0x1e7c5578a3b07ea)) (q (w 0x13042d687a9144e 0x22f434b8b050846 0x1d9e08688bb0362 0xaac1e387a51649) (w 0x103c5348ab7118e 0x22d43b3840d087a 0x27245138aaf1476 0x2c142d687a90f3e))) (q (q (w 0xfdc34b81b1117a 0x43445d84230982 0x329446087e90792 0xf262388b988363) (w 0x1f7a211c9e50d41 0x150c2d8476787da 0x1fa61fe8b128f4b 0x1fde10e841b0bc9)) (q (w 0x31ea455c50d09ed 0x231e20b853901da 0x288e6ac8d331619 0x18a4315845d04c1) (w 0x28ee31b8d1919a2 0x29f62d4854d0a61 0x2c0e2ef84471429 0x2c36301835f0d5d)))) (q (q (q (w 0xfea589c40d17fd 0xbc2e94b2588f2 0x2d966a88d06805f 0x22c442e81211791) (w 0x1af445983af0766 0x31a5e3c5770afa 0x2ffe2df8a251626 0x28ec5b28bc71179)) (q (w 0x6c408688bb0b7e 0x31ae65288c1117e 0xfdc2058c051779 0x301645c80691a9e) (w 0x232451d866d1689 0x13cc5118803096e 0x289c2508587180a 0x23244f587190fde))) (q (q (w 0x1a143198637119a 0x22f46128cd10cfe 0x22ec35e8bc71166 0x32940d888c1021a) (w 0x13045344719918a 0x19b469680690c16 0x28ec31b8b450d9e 0x1a62c688430b0e)) (q (w 0x1c6645f8c6b0e31 0xfec3208a250c25 0x17062e08cf7111e 0x1c6645f87191911) (w 0x32245ff8b651609 0x6c42c38ca50e32 0x22fc08688bb1182 0x1a145dd8d349007)))))))) (q (q (q (q (q (q (q (w 0x2c143c68802911f 0x329445f853d111e 0x22ec46087190362 0x26a4017478d821a) (w 0x150c53e85bd0f9e 0x232435c85eb0a9a 0x23146528665021a 0x153456287250e46)) (q (w 0x162c2c488c3116e 0x1702401c1b11182 0x3fc4018069164e 0x2c142a7878d104a) (w 0x22ec45c888f119a 0x210c6528587021a 0x23040d888bf0b1a 0x194a034c7190a7a))) (q (q (w 0x12dc52381b19762 0x1c66207849c8b83 0x14923c6c9e119e1 0x13cc29a44e789ce) (w 0x285c57348038816 0x102c40188af0816 0x22be54a8cc0911f 0x321a460c43b190d)) (q (w 0x28ee1fa843b19ae 0xcfc45a83a91161 0x20942b488cd0692 0x2f4a53ec6ef0ad6) (w 0x45429385810356 0x1af445983af1162 0x1fbc3f28a27155e 0x23142f58a7d0d42)))) (q (q (q (w 0x1274643808513be 0x43445d8d250312 0x23241fa88bf1172 0x233421d84470a7a) (w 0x20942b48557117a 0x1a465286ef0ad6 0x200c511888e904b 0x126431086ca911f)) (q (w 0x2eec44f843d0e56 0x223c34286ad0d52 0x3443a082e08e57 0xaf41c58d610dba) (w 0xf1c1e18271133a 0x26ac54687590636 0x21745e281210e2a 0x230c1d383b3116a))) (q (q (w 0x1fac4598d2510fa 0xebc458872b119a 0x223c45e86bd1166 0x32943778665117e) (w 0x16e42cf88431192 0x22e46928189104a 0x3224034810d1176 0x3324460472b917e)) (q (w 0x19bc1c047eb87ea 0x22cc365862b030a 0x1af4141827d001a 0xf440d782d315ce) (w 0x2e9424e80c508ba 0x18dc305843d0cbe 0x16e42cf88bf1a52 0x3294377872b0fd6))))) (q (q (q (q (w 0x22ec45c8d250312 0x22fc6448069021a 0x43634886ac80d3 0x1aaa395c47b0d95) (w 0x43c5ec47eb8d22 0x210e34686ca904b 0x21f61fd847b0cb5 0x190432d86a50d91)) (q (w 0x12dc6a18a46911f 0x22d60d885b09167 0x285245cc5bb0ba9 0x2b0c34e48c18b7e) (w 0xfc07681e69187 0x233620c8538918b 0x285636e872d049d 0x288e46786bd11b5))) (q (q (w 0x9cc235850505f9 0x9ce0c98191045e 0x233a17ec55b0a71 0xd24474446b8d7a) (w 0x2c161c483c494fb 0x2d965698c7f0a71 0x286a5e3c5bf0c61 0x2e4420c85390a1a)) (q (w 0x238c35c88da9723 0x153c1a48d0297a7 0x301639a829497ff 0x30960ba81790dc5) (w 0x31ae0bb817b0dc1 0x16662ce859907f5 0x133c570459d8b72 0xab415881f095c3)))) (q (q (q (w 0x271622b89c498ff 0x320e00c80151105 0x320a644c5970d9d 0x143433a4c83801e) (w 0x32962df8c998a2e 0x13d2654c0ab093d 0x11e43164cbb8a1a 0xe843664cc187f6)) (q (w 0x2bae0888aea9997 0x1a0a668c2130bc1 0x2b542454b3d967a 0x1d9e3b38c8e95ab) (w 0x275615a85eb13a9 0x336614182850d9d 0x19da111c23d0445 0x197a678c2e50d12))) (q (q (w 0x5a40d34d038506 0xbe43ef86829a0f 0x1064051849c9a1b 0x349626084989a33) (w 0x14e2696c30b05dd 0x2c82699c535118a 0x177c2f385e90402 0x2cb659685d89a6b)) (q (w 0x350e0fc82c315f9 0x136a39ec73d052d 0xce45a644db88de 0x2a8e55183c69a93) (w 0x7aa455c8ab0a71 0xc2c1764d4f81d6 0x356633e86751aa3 0x27fe24e89ff0a71)))))) (q (q (q (q (q (w 0x14dc6aec43b0841 0x274c34e4d618a76 0x35961368b169ac7 0x87a551c3391545) (w 0x359e2ef85e7047a 0x349c3144d698822 0x111c2f24d278c62 0x35b620b85e69ad7)) (q (w 0x359a6b7c41107f5 0x1cac3664d71882e 0x1b2c23d85a48e57 0xadc4034d738d9a) (w 0x35de39686dc9aeb 0x2fc2640c2b51901 0x27fe20b8b8113fe 0x35e6286852d1435))) (q (q (w 0x2c5a39ac7350525 0x17922e3c3df0b8e 0x10f429c4d7b94a6 0x2a6418c4d7d888e) (w 0x23c14b4d7f8eb2 0xc341e983609b03 0x35721e9c6ad1776 0x357629d8537007a)) (q (w 0x179a67ec53d19f9 0x14e26c1c03b007a 0x29643f94d858822 0x8244b84d8787ea) (w 0x2d5e2078b569b13 0x1aaa6c5c5fb0bc1 0x34c411d8d8d8a2e 0x2c2a6c7c5e105fe)))) (q (q (q (w 0x10346b54d91815a 0x364e2068a949ad7 0x642574c43b15d1 0x196a07bc16d01ee) (w 0x154c44f416d8c0e 0x18bc1bd82ec9b2b 0x1b243658471060e 0xf946ca462f8c7a)) (q (w 0x19dc33a80f30c5e 0x1b2a317cc990d0a 0xc14448863f072e 0x18bc3568bbb14ca) (w 0x19dc33a83e501e6 0x11cc318462f8d0a 0x12c43c54d958c56 0x365e478880710c2))) (q (q (w 0x3666047809d0ffd 0x3664434808b101d 0x3676200848c9b37 0x314a6cfc4b10ca5) (w 0x362446e4c53895a 0x12b456a85b09b13 0x368615a8af695ab 0x149a575c40115d5)) (q (w 0x4845ec4da38242 0x369e256848a9b4b 0x36a6484809d10c5 0x36ae00a800f0f4d) (w 0x36b600a800f110d 0x36b25b2cb650f3d 0x543ab4dad8032 0x1a526d7c019001e))))) (q (q (q (q (w 0x1b3c6d8c6cb0a32 0x5400c888a9b67 0x279434f4db5801e 0x36de687841e93cb) (w 0x242a6dcc5bf0bcd 0x17826ddc9130802 0x36c46564dbd8b7e 0x17526d8c3970c7e)) (q (w 0x143c27a4dbf9352 0x2d765ae86949b83 0x350a69bcd370d91 0x18fc3154d438c86) (w 0x2bf2129c2531b87 0x153c4194dc58c76 0x2ea43304dc792de 0x372e25b89e69b93))) (q (q (w 0x373647b858d108d 0x19726e7cad30915 0x13cc6b04dd18c6e 0xd5c1ae800e9ba7) (w 0x13be27783fa9bab 0x235a6ebc6850d95 0x113c5f34dd98802 0x11ec3234be788a6)) (q (w 0x22ca6edc6cb0d9a 0x2c2409e4ddd8a9e 0x134c1fd4ddf8a6e 0x195426c44cd899a) (w 0x169226cc4790886 0x146466e8477152a 0x10d4012804a9bc3 0x10d611f865c804b)))) (q (q (q (w 0x378e64c8bb30b71 0xad46f2c5eb0c9d 0x177c21c8afa9bcf 0x36ba6f4c60b0bc2) (w 0x170a6f5c2cb059e 0x1ad44364ded8cde 0x31e41fd4def90f2 0x18dc65f8b449be3)) (q (w 0x1b2c6f086ce997f 0x37ce2fd865c9bc3 0x1b2a6fac6b910e9 0x21b26fbc691072a) (w 0x37dc31b8df59bea 0x1a1435988789bf3 0x34845dd88751bf7 0x37fe3048bb49bfb))) (q (q (w 0x1aaa700c8671342 0x29a443a8e011bf6 0x18244338dfd1342 0x380635988749bf7) (w 0xe640eb4e0394d2 0x381e5d485b89c0b 0x2a042d6858d10d9 0x218c42083c30ec2)) (q (w 0xcc41ae83830732 0x14f430486ab0d9a 0x21e431b8e009c13 0x16c42508e029c03) (w 0x1972701c7611502 0x1b3c1c183c50556 0x21e429e8e011c06 0x18246fd8e090d0a))))))) (q (q (q (q (q (q (w 0x38041d388629c03 0x326c6f58e049c03 0x132c32086630d9e 0x38044378b930ada) (w 0x37f46fd860910ce 0x1b2a331cdf91b5e 0x198c4fb4deb8c6e 0x37e61ae86aa8cc7)) (q (w 0x10826fdc4d507f5 0x13de27b8ce3001a 0x18ba6fec5531975 0x277a62dc5bf18b6) (w 0x33d2700c4470876 0x27d2701c4570c7a 0x1d5c22e86311872 0x31e443384f110da))) (q (q (w 0x380c1fd8c1d0b7e 0x16fc433841b081a 0xdec60d86ce93eb 0x18944fa886713ee) (w 0x107c00684f4983b 0x107427987569873 0x380c6748c389c07 0x1e460e867d18f2)) (q (w 0x27d42df88670c4a 0x123c5458296983b 0x33c1d38d99133a 0x4c597806d05da) (w 0x84c42e845f089a 0x21dc6d78239042a 0x19f418586370c7e 0x343c1008af10cea)))) (q (q (q (w 0xfdc21c8411087e 0x18ac4fa886907fa 0x2bc62df8c1d1b2a 0x117c0058cf7083d) (w 0x30746ca8af107f6 0x2bc64fa85bf10ce 0x219c61e85bf19ed 0x1d9a60ecaf119ea)) (q (w 0x1f9432684a9094a 0x14943c78aaf1602 0x144c0af88210a92 0x185433a824309c2) (w 0x329431b868b10ee 0xdc0208c3d09f2 0x21ac636841f0bd2 0x21c44328867183a))) (q (q (w 0x21a41fe85bf0cca 0x33d4319887b13ea 0xaac067441f95e2 0x12a614c82931b36) (w 0x1234258866110ed 0x21c606787ff1b32 0xbfc60ec2e319f1 0x1e0c43882391b5e)) (q (w 0x1ac42e84a90e76 0x21a41fe8b2f04ba 0x18c41248cf50502 0x10fc21e843915e2) (w 0x107c687820113ea 0x152455844a98b7e 0x2314073815f1042 0x349c175867d09c2))))) (q (q (q (q (w 0x8ec10a821310be 0xa04433868d1b5e 0x19fc2df863119ea 0x21ac2548757113e) (w 0x104420a843f1a1e 0x2bc420f83f70876 0x2b3a109c5bf10f6 0x317c6d7863f14ce)) (q (w 0x1a14317867705c6 0xfea109c2130b7e 0x36ba20ac6390bfa 0x97412c8d67183a) (w 0x16fc2f3823d0016 0x98212cc21313be 0x3cc17287570436 0x7f434686750cee))) (q (q (w 0x16fc10985e704b2 0x107e2c386ce84b3 0x9646d7825713ed 0x277c2df85e7047a) (w 0xb944fb42598426 0x18fc6d7868d0cee 0x84c4ef85e7047a 0x84e2df82590c56)) (q (w 0x1b4a12cc32d0a71 0x20a2196ccdd0746 0x209a254c9030a92 0x1852369c8e90a92) (w 0x152441a485d8886 0x15144bc48718a86 0x20c2438c871107e 0x21c44b089550a9e)))) (q (q (q (w 0x20bc2a2894090e3 0x14d421e8c32918b 0x2ac650685d493eb 0x2bc641e854512ed) (w 0x354262fc4a10b71 0x14dc33a80eb0656 0x31b663c8c9909da 0x268a109c21310f1)) (q (w 0x1efa674c3f508c2 0xd5c6ea80150032 0x289c0d44d5186ba 0xebc1db88609b33) (w 0x36be31e86ce9b37 0x375647284ad11ad 0x2745e084bd11ad 0x27446b44bd9162))) (q (q (w 0x1b3434983fa9c07 0x11e45c54e0988f2 0x11044d08de10d9a 0xfd41fc85709c17) (w 0x17161f385c49c1b 0x92673c3e319cd 0xf941e44025845a 0xf2600c8890845b)) (q (w 0x5b2333c6671a19 0x155407f48918982 0x28ee2208a3a81ff 0x37f22e3c1e50b8d) (w 0x7f46d84d0d87ca 0x29260088a489b63 0x37126bcc3e51af1 0xfbc5fc4dc583f2)))))) (q (q (q (q (q (w 0x2e460088b9097f3 0x2d605a800b016d 0x2de09f800d0281 0x18a4315807908bd) (w 0x5060ff83c8827f 0x350207fc5a101fd 0xfd45fc43c98aba 0x1f9e1f287e697f3)) (q (w 0x2da323c2810c8d 0x330a0e7c1bd039e 0x17741114cc38072 0xa0413242238086) (w 0x175a2eec62500f2 0x11bc22f4dfd8802 0x178468786149c1f 0x384e076867c9c23))) (q (q (w 0x18ac314807904c1 0x1e413e82609c2b 0x17da70bcacf19ea 0xc443554cff99fe) (w 0x26242f589968623 0x5400c87ac9c33 0x36dc2f347ad801e 0x11342288b969b6f)) (q (w 0x2c22e86d6972f 0x20e23f80828daf 0x11fe3218b5d185d 0x7b25aec5eb1b3d) (w 0x386e00780150032 0x253a70ec01903cd 0x1d5270fc81d0962 0x110c30847558e42)))) (q (q (q (w 0x388e36988d89c43 0x355630884431aa9 0x2afe55f83e10931 0x1b8a712c5eb0d39) (w 0x2e12713c16502c6 0x14dc29d8ac90876 0x1a3c28a86ac970b 0x38ae200852a9c53)) (q (w 0x1752716c2b70ffd 0x10044344e2f8bd6 0x37620080dc9c63 0xcfc2a481151641) (w 0x38ce1ab8e1a9643 0x386a6fcc6ab1bf2 0x2e5271ac34b06a2 0x34c62fd8d311b1e))) (q (q (w 0x6400a800f0f7d 0x6400781e89b1f 0x5400788929c6f 0x82446b4e398032) (w 0x32c02b4e3b9292 0x359c112824702b6 0x382c2e2801107c2 0x1aac3308aff0d0a)) (q (w 0x18246e883a90d5e 0x382a02bc3ab059a 0x1984348864303fe 0x32e35786ab0cba) (w 0xa2c0cc80c90101 0x190c133865f0d9e 0xf8c1f881ff1a4e 0x378432f40c9802e))))) (q (w 0x3241fd864102b7 0x1a14348868f0b86 0x24cc35d88868193 0xfec00880170036) (w 0x1b3431b86411c52 0x181c2fd80c90d96 0x15c1d583a70196 0x193)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(10,98967590600843),(12,98967590600851),(14,657604719695413264),(18,1188999232510689289),(23,886463599420017561080559157320),(42,7822338328240803946633),(43,9187564022333043048617),(49,827043686533867342118183862342),(52,1425454),(58,1090000867430719627),(65,1067447680156934282),(88,936862535503962271),(90,927837191354318991),(91,963870386419859607),(99,8966185102140568354862),(100,9187564022333043048624),(110,3813882065134531181969828853543102339344777250),(123,85837127803408787347546131),(127,1094492921246490777),(134,136903694680245),(137,1040450275608092807),(159,1062978719843991756),(160,98968060395688),(173,8892393603004246753456),(182,1121528814205796553),(195,102265185861787),(196,1013426478418354370),(216,1589832797848731696),(231,963876435344416913),(238,80273610948643),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,107214464712872),(263,454634856505781752285016908601761049657410),(264,10847144907794660253702),(265,1058472916629209118),(271,819750800968704134),(272,1035923583082487942),(273,128106460790951),(274,1035927981531652230),(278,121510196502728),(295,10994736881380184383498),(297,129207784300717),(300,972895730301067431),(304,837765199746654346),(305,1053937981860438154),(306,1053944578930204810),(307,1053944579064422538),(313,25942769225122153660684405521167855167062856146970),(363,1080969475564880016),(364,3023159),(368,11289920815357093109778),(374,837769598330101906),(375,1089971177462849682),(382,1013428126947156118),(383,8560329705972183711912),(392,1121523863249158325),(406,9003074067446503940253),(422,1121530462130938039),(434,1116998273120780440),(435,1441187618644942865),(484,1121529362552316105),(487,8634116676221453066444),(489,9187577545776375971992),(502,14942313105852063088706),(514,12027664488512367419398),(515,12027736546106405347334),(516,12027736550504451858438),(522,72846525446946367144100034),(527,15839232093),(528,1035941177416278150),(529,4464580493531446706232),(538,1085497268139139241),(554,12175328519691929477130),(556,7822351843989569159307),(559,113263389532298),(560,128656552321162),(565,102266795941942),(574,8154384215269987958920),(575,9150675064173530349741),(578,134156593627341),(593,1115169303443433507736411460740919381498912774),(596,9150422813659485626426),(606,63173938059685388611739663),(614,1013426478418247825),(620,1067481219825541326),(621,8265082710607321956496),(627,12618090910408166268998),(629,12470512453668838203410),(631,7933050323380091764883),(634,117661972979858),(635,599232500218713724553526886600),(664,500915750973232424705161973518060919259202),(681,1121515618656944322),(714,247616118703174372530829410332),(716,1013431425616593053),(718,8302007725051442905245),(734,194621209395299),(736,4169432588351825117201),(737,16242229475),(738,16242262243),(739,29922832695026112912244742),(750,130305752514731),(762,13282160193960348811304),(763,13282196222757367775272),(764,13282196226605859799080),(777,9150670557827942711496),(791,1121529913650462902),(794,226503757856816),(803,1080994218401956011),(817,1121528809910419486),(819,222109201236019),(832,13872496542212319518776),(833,1675403390463148084),(863,1837531327244222522),(873,9150404799260976144438),(874,14351864145614343323654),(875,8671005660219421343883),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,529900602323420399103912361998),(884,3023169),(885,235851754471504),(886,3547439),(887,1094498417932353582),(890,3318025),(891,3350793),(892,3481873),(893,3514641),(894,3547409),(895,3318037),(898,3449113),(899,3514649),(900,3547417),(902,3416349),(903,3547421),(904,3023135),(908,936862535436583047),(909,13023811191989384503318),(910,14499591230488700059682),(911,14647165183078376472610),(912,14794739135668052885538),(913,3187043),(914,3187015),(915,136905506881720),(917,16376242364),(918,3186987),(919,3219755),(922,1445681871819456550),(924,3481903),(926,34155991687194967395319822),(928,3186995),(931,3350835),(932,2892087),(933,1400645325454360590),(936,3547447),(938,11695686131284848214050),(939,711649014735487006),(945,4169432579004432842800),(946,3252579),(947,62476170255734852596722090179832643650),(948,14647165200672710262850),(949,3579082724901046706193),(950,15052993570294320398402),(951,3252585),(953,3318087),(955,3187019),(958,1349335297463611990350640413746811213680492578),(960,2914918868503522131982),(961,3514703),(963,3318099),(965,2951834874649078087697),(966,7933018794883762348185),(968,3514711),(970,3383643),(971,3416411),(973,1585329197751664719),(974,1035908187906162790),(978,1585333595798167632),(979,1089951383434608754),(981,1080944184179867760),(982,1116991675178483832),(985,197368847499352),(986,2941263),(987,34156139369264188121284678),(990,2271889873848535090615370251567138),(991,1053922586415644778),(996,193528609906768),(997,3579082725447916797974),(998,15705358563),(1001,1121530463808970968),(1002,136355885244595),(1009,4316799350066922192914),(1011,73450951463253438006657212),(1012,113808983597127),(1013,136904768422069),(1016,122408203798455938494070850),(1017,8634044614779057307849),(1018,129757137559723),(1019,1044962121035997319),(1020,36574175471427284195876889),(1024,222109000089699),(1025,8966090515553747280019),(1030,4685796231422146699187266820333706),(1041,684627416971264024),(1042,2066283061724846432270),(1057,133606502006965),(1069,837771247530205330),(1070,1117024664621293736),(1080,1117015867252736089),(1086,72846340916443688849703106),(1087,1121528814205984976),(1089,819735405792378934),(1091,837749804301860922),(1093,864771402066083904),(1095,9187564037178396377293),(1096,1121528814205788361),(1097,927821796849270862),(1099,963869287847886934),(1101,80273610948698),(1102,1008886590141939808),(1103,1099011914909532372),(1105,1085489020191482032),(1107,4169450593402942357552),(1109,8929192521607073153170),(1111,74962330098708305973674178),(1113,4169450602750334599185),(1114,4169432588351825379376),(1116,1612413468148555814),(1120,74962367014719950362837190),(1121,7626800096939443895885715120914528),(1122,7896134288640320413774),(1123,1040450275608486035),(1126,972895730904776839),(1172,1013431426220679362),(1175,11326598117525976858630),(1228,1639370194860736556),(1229,864786793550454801),(1230,864786795631353905),(1231,1040450275608019079),(1232,121510599205058),(1233,113813011112078),(1234,9187564043225576104141),(1235,11142049619144025038865),(1236,3383655),(1237,3383583),(1238,2629919),(1239,176473696845846),(1240,1400645875545718798),(1241,2941231),(1242,9150621011627119288416),(1243,9150621011629736509529),(1244,69518842983037269615321177),(1245,2810177),(1246,9150666047626010296409),(1247,1288079525166702614),(1248,6420237140058287759494),(1249,1058459725644046478),(1250,1058459725644292241),(1251,36574286156398625823326246),(1252,3547457),(1253,194068164837424),(1254,197366699720752),(1255,2941215),(1256,157784281120816),(1257,3449209),(1258,36574175471422335386845231),(1259,1445722008624889912),(1260,4464634540573453647920),(1261,3088753),(1262,8264979067335235330075),(1263,1094503917638443206),(1264,977399330331181209),(1265,3383599),(1266,4464634536726975152184),(1267,36574175471427284195803161),(1268,4464634536726706651192),(1269,13872496542763753201752),(1270,157786428899416),(1271,194065882857486),(1272,3579064711049407283214),(1273,16644522104),(1274,70428415467721786926940354),(1275,12483543070),(1276,3088695),(1277,4169401058206027432006),(1278,3579064711049407315982),(1279,1040449725315334286),(1280,36574286196931022469922886),(1281,16107651184),(1282,15436562534),(1283,1589797059895279630),(1284,2028448957264014187371642338213922),(1285,4464634531777360625712),(1286,3481959),(1287,3579064711049407315990),(1288,15839617219),(1289,193528073035868),(1290,2150183023526277184971203076702218),(1291,972895730972352647),(1292,119311240405195),(1293,8006841804923690565774),(1294,4464634540573453680696),(1295,954878033860771985),(1296,1053928634199130136),(1297,12483739702),(1298,136905507045596),(1299,3547423),(1300,12322843926036474355726),(1301,269902968788123804504984715298),(1302,11142297321521979711530),(1303,8966203116540420317386),(1304,3023151),(1305,1441214007528063023),(1306,1080949679992873053),(1307,16643981371),(1308,2482463),(1309,132505715466441),(1310,123157785346139),(1311,16107044923),(1312,15033172027),(1313,1288080626825814030),(1314,105565599260736),(1315,1585329197751664657),(1316,968386083359498375),(1317,1523819),(1318,1288079525166702606),(1319,124523824041332732282282032),(1320,8965991420966902775942),(1321,932354531118497878),(1322,1013423728900579470),(1323,11437526296992653131814),(1324,118211527385238),(1325,3023207),(1326,1950088878576943126),(1327,8892366588004559020166),(1328,166578092195854),(1329,1288059732078305294),(1330,837771247731761298),(1331,16375980203),(1332,132506923630800),(1333,132506923385002),(1334,1445681871819423758),(1335,1292559484488826894),(1336,1771099121151404851214),(1337,1121523864993988761),(1338,136905506832562),(1339,132506923581642),(1340,2398346971950243561486),(1341,1121530463808848073),(1342,9150404751430072582169),(1343,963850593868234838),(1344,3514721),(1345,2892097),(1346,176478126571600),(1347,3579082725450198777904),(1348,3481935),(1349,2744623),(1350,3449143),(1351,157786428899408),(1352,707150362641645626),(1353,1040449725382910154),(1354,123709890822338),(1355,3579082729848245289008),(1356,3383607),(1357,36574286156372784414244886),(1358,4464634531777360658488),(1359,238048629981232),(1360,2629943),(1361,2398324453952576495638),(1362,1292563332980850710),(1363,1292563883072208918),(1364,3449175),(1365,2810143),(1366,3247018808625449877526),(1367,3383639),(1368,1914087023150120998),(1369,2547999),(1370,1896046233139953686),(1371,72846340956976084891861126),(1372,9150548936445525671993),(1373,9150593984536427307062),(1374,3579064714901121007638),(1375,8486479672687237652682),(1376,3514655),(1377,9150593972441799458873),(1378,14315123807345938333762),(1379,7084265876919165763648),(1380,14430003350),(1381,1062978718233223343),(1382,136905506963634),(1383,1094504467595583658),(1384,2398346971951317434382),(1385,3383631),(1386,4169401058206027431950),(1387,8302030243598126940214),(1388,968388282987126926),(1389,136905507012824),(1390,2744607),(1391,1085496717980852429),(1392,132504909906065),(1393,1085494517078286505),(1394,2941271),(1395,62871780463815627174445190),(1396,1035947225669755014),(1397,31133086873890274500878350),(1398,1917114),(1399,9187564044324886380738),(1400,8929233021562488823895),(1401,15503745190),(1402,13208413754460270542886),(1403,2398328957551734079502),(1404,118211795427475),(1405,132505111175335),(1406,9150670557827942449320),(1407,132505715417264),(1408,3481969),(1409,9150666051479267909830),(1410,1441187618846277661),(1411,129206173802669),(1412,118761685926023),(1413,1040445877024571527),(1414,1121523315305160857),(1415,1035877396009836583),(1416,1035927975893524519),(1417,1121523315976560841),(1418,2028448957264014187361744988487686),(1419,2028404384168011861222355525255174),(1420,1693481561117065272),(1421,13872496542762679066649),(1422,2398346971951317467150),(1423,936862532081139847),(1424,4464580488031405129753),(1425,1116976274834137143),(1426,1067469673946742978),(1427,1085484072456282306),(1428,13872496542762075086873),(1429,13208332681418425950255),(1430,1400676115538296870),(1431,129207784038539),(1432,1661854653933207566),(1433,36572404372303933834919974),(1434,1441218405574565936),(1435,13577312602189237444625),(1436,13872496541113814548536),(1437,132506923581610),(1438,289712427268365146958739079202),(1439,202864257859632),(1440,16376365117),(1441,1441272834889883704),(1442,134156593750236),(1443,7084261359569871495198),(1444,1116999922856960055),(1445,1445686270402904086),(1446,2398346976349900914710),(1447,120958897004723),(1448,15839494325),(1449,15839232117),(1450,12617425005),(1451,1085481323139809415),(1452,14765490285),(1453,1085497268072218825),(1454,111225640025575109828149265),(1455,1693488158186602552),(1456,1612416766616289350),(1457,1085491220020134095),(1458,106695673542787255820214286),(1459,134155184119995),(1460,136903963353276),(1461,7416487435123968778406),(1462,1080959577744744497),(1463,1080943079768596527),(1464,3023191),(1465,9150449786876590481433),(1466,1040445877025054862),(1467,8302003222551797006486),(1468,972895730905194646),(1469,1013428127551529110),(1470,8302003220902328230038),(1471,3449191),(1472,1040449725315760270),(1473,118211594215559),(1474,995413729243398294),(1475,995413729243439254),(1476,1085485721589465289),(1477,1103501219409232066),(1478,1013429227600052418),(1479,7084401006900703273116),(1480,968387729405624455),(1481,1121520016837673154),(1482,977397681063780546),(1483,71333707672649395509747776),(1484,995411529817456834),(1485,13872496542762007986201),(1486,31435871654542306642804758),(1487,136903694032953),(1488,7084382990303103352984),(1489,9187577558973267247304),(1490,1085491219147604166),(1491,12618036865563303231567),(1492,1085491219483205826),(1493,134156726853683),(1494,15839469781),(1495,851282596369686674),(1496,3023201),(1497,133605831188693),(1498,1085495067505270953),(1499,1121530462063894697),(1500,1950089428668399638),(1501,136905573990569),(1502,118211594494102),(1503,6715263390866586460175),(1504,6715398548333900587023),(1505,1089998117913944265),(1506,10551947485560401289245),(1507,1094503917571096746),(1508,3247018815222519644182),(1509,18112759891526742782501742838389424141),(1510,3579082729845963309078),(1511,1288077324264357913),(1512,1094498968359362743),(1513,15704965174),(1514,127007620407462),(1515,1099011915513651410),(1516,2066283061724846407694),(1517,106397794988027802357981198),(1518,9150670554527931408584),(1519,8855450584058294812829),(1520,1090003616613032137),(1521,1121528813870252208),(1522,3579064714900986707990),(1523,2028466291749516073564784185065478),(1524,1013429226861772953),(1525,931027632500442595834974445593),(1526,3579064710499651502097),(1527,1288061931101593622),(1528,1040449725517127830),(1529,62871780463815627778539664),(1530,129207784562893),(1531,11437373169657520209951),(1532,8929309628392195866825),(1533,1292563883072307222),(1534,2066283061724846440470),(1535,4464548965583463874585),(1536,9187573052624927908041),(1537,113813010128967),(1538,1445681871819456526),(1539,9187577559523492823249),(1540,3247018815222519611406),(1541,13577312604388730871887),(1542,111225640025577860218232911),(1543,3247018808627060531226),(1544,114363102478471),(1545,1085494518957400233),(1546,1585320401054589001),(1547,75264598451603160558043323),(1548,1035925232752582790),(1549,73450951463264434129584322),(1550,133605830877365),(1551,1121515617918664857),(1552,569519219192770461741300121794),(1553,72846488039968137544212536),(1554,123615100291544634567647238),(1555,34156139369260889183813712),(1556,7261706826296608980219839304622159),(1557,72846451646454874102145218),(1558,1288077325875011598),(1559,134156593365165),(1560,4464580488581832212536),(1561,69521204589670402503540930),(1562,1585329197751697487),(1563,193528609906780),(1564,7896161342680993431751),(1565,13577312604388260962352),(1566,1067482318531788994),(1567,71032878368518053767520450),(1568,75264635363109005894017224),(1569,1121520017039089872),(1570,134156258123989),(1571,1585329197751697425),(1572,289712427268365160154757873716),(1573,13208413754460270772294),(1574,1058460275534569670),(1575,13097638680886774136866),(1576,1089975025887764626),(1577,4169450606599229603919),(1578,1288077325875011610),(1579,130307229155533),(1580,1121523315976634537),(1581,9187577560622870356153),(1582,1044962122311065769),(1583,123709823844433),(1584,1121529913046130869),(1585,133606502310101),(1586,972895730502123655),(1587,851275998628765834),(1588,614085967264501865862003212471),(1589,122407096840658888262115334),(1590,1094498968695120058),(1591,31133086873890276111540250),(1592,132506990280809),(1593,1099008066551611586),(1594,7933054826979316146311),(1595,851278747542053002),(1596,133605831123122),(1597,1040450275608510671),(1598,1288072926217846801),(1599,122105197422654854925770786),(1600,11806425149669825175577),(1601,819754099772031030),(1602,133604757094517),(1603,1053956675907190982),(1604,129757473317052),(1605,1099010266179010764),(1606,73753330487613782870368460),(1607,113652751966364216383438932),(1608,9187573055923462873301),(1609,1914091971287842864),(1610,1053937981860438159),(1611,72846488431799447537066040),(1612,133605831155925),(1613,129757137608891),(1614,129207381868717),(1615,6973414259194702864440),(1616,3247018815222519644185),(1617,238048629981240),(1618,1094503917571219669),(1619,8670924591577570017474),(1620,932356186829086859),(1621,157784281153592),(1622,129207381745837),(1623,134155184070813),(1624,118761685827607),(1625,1657454962584387664),(1626,113650833950840760916516920),(1627,124531166327372423488872504),(1628,12655457293009133510712),(1629,119311374639250),(1630,75264487762129319485833410),(1631,132506923532469),(1632,71032214263210103082074282),(1633,118211594018951),(1634,1062978719844114637),(1635,176478126538832),(1636,1085496717376848066),(1637,134155184021661),(1638,1085496717242679497),(1639,136903963140277),(1640,1044962122311000233),(1641,14462706746241732370438),(1642,827042477460455760500823244872),(1643,132506923507913),(1644,14765400237),(1645,972895731106177177),(1646,121509458231453),(1647,34349391979108191297809778255867320902750264983586),(1648,1117025764334338265),(1649,1089989871509602502),(1650,1085494518957662409),(1651,121510599155912),(1652,1053956125748215946),(1653,8966203116541158547657),(1654,132506990485703),(1655,132506990485680),(1656,1121529913046163637),(1657,175933739245624),(1658,1094504467595583690),(1659,133605831139541),(1660,133605830860978),(1661,454634856302932895936409607748017654521874),(1662,118207567044679),(1663,2434149150677748454006948261855266),(1664,176478126571608),(1665,1085497266528559277),(1666,194068164870200),(1667,1288079523287638030),(1668,1504313881341321230),(1669,1612416766616059942),(1670,1121515618388508818),(1671,127008761258150),(1672,1067481768171782315),(1673,29319845722916825340444701),(1674,1121529912375042229),(1675,129757137445021),(1676,968388282986668167),(1677,1094493471136465043),(1678,133605830910133),(1679,1121523865061089449),(1680,1121528814138753193),(1681,7084346957107501006992),(1682,1085481323207401670),(1683,8670987639222433071242),(1684,8892389116998885998786),(1685,235859270705244),(1686,1103514961828012178),(1687,1121528264047395029),(1688,5050916748232006418765256915861678),(1689,7969961822627082592394),(1690,571996609764109550677930729494),(1691,16376365229),(1692,1288059732078313497),(1693,1121529911972421813),(1694,8707921672962181816519),(1695,134156190711981),(1696,1089989871509561545),(1697,1117025214175502509),(1698,936862535503929483),(1699,1058470171206344843),(1700,2398346975799809351702),(1701,1008927826257715356),(1702,123616834470152191827386402),(1703,873796744135131270),(1704,9187532497135450030186),(1705,114363102478351),(1706,8855486620551492485288),(1707,1058460275534053515),(1708,8966135548799832473746),(1709,1094493471136735379),(1710,8486470663288824971407),(1711,1121529913046376658),(1712,8486470663288824971398),(1713,1896081971361939512),(1714,16616688737389691836617105506075492358),(1715,8523413684433464967302),(1716,69823804979450584575099014),(1717,1040450824827379878),(1718,1040455773166624934),(1719,8523364152535621886146),(1720,69823804979453883109982342),(1721,1099001468609331356),(1722,6862837375892594237487),(1723,11031603344631304355874),(1724,977399330801049742),(1725,70126220865746935122444374),(1726,128107534688406),(1727,1445686270402904102),(1728,11142189231282564939793),(1729,127008760782983),(1730,1040450275608436886),(1731,1053960524197863574),(1732,8486511180284925698087),(1733,1121528813870399654),(1734,1121523865128444088),(1735,1053941280395296874),(1736,1040445877024710791),(1737,8523409193479899242690),(1738,129207784546474),(1739,510087517066008461280727744538),(1740,238046347968526),(1741,12281397278),(1742,12322888959833724805134),(1743,13577312602188029493265),(1744,34154552733070276163715086),(1745,12617969311018801094687),(1746,3209985700644520189966),(1747,12322934001327489499150),(1748,7600923336362504347663),(1749,8929034874177625145458),(1750,837768498281513018),(1751,129207381893308),(1752,1117025764266959021),(1753,1117025764334076084),(1754,864790096045736000),(1755,8523413693231168536710),(1756,1094503917571063974),(1757,8486466149785069477952),(1758,1094503917638443174),(1759,1860043827621675046),(1760,121510397894802),(1761,129207784284330),(1762,9150670557278186635437),(1763,1116976276981891161),(1764,8892375602350840627376),(1765,36574175471427282584936465),(1766,8264979100320718872634),(1767,1860030631871332366),(1768,132506923630768),(1769,73450730012249808406995078),(1770,8855364996965891448886),(1771,136905507045564),(1772,7600878270131204579382),(1773,1099010266178748588),(1774,36574175493945280184918033),(1775,65289927304997658451706002),(1776,1062964424447901884),(1777,1094498969366208720),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1780,1085494518957547689),(1781,134156593750204),(1782,134705611301043),(1783,16241639454),(1784,8966135545502237212850),(1785,1121528814205984944),(1786,15704768542),(1787,136905036882101),(1788,9187577554575019221164),(1789,8892285521561663324305),(1790,13208337187767973437478),(1791,1121528812326559913),(1792,1094503917571219657),(1793,7600878243190485016591),(1794,7084401007448982487184),(1795,8892344074404938547394),(1796,71636972320921497107923125),(1797,119311038955708),(1798,1008925627905581208),(1799,114912791191690),(1800,9150666051479267508390),(1801,1094498966211584147),(1802,8707921672960638042284),(1803,73450951463264431780536494),(1804,9150675058121249792105),(1805,124806650757288),(1806,58639543853887556504600710),(1807,8929151952371149840465),(1808,1080992019110305960),(1809,9150548930945954291766),(1810,13872496542763753201720),(1811,123615100178952994481725446),(1813,12618036865013211848726),(1814,5829819707764255350814),(1815,13208413754460270772262),(1816,7600770183740147687454),(1817,9187500971938058436776),(1818,1121521114201645228),(1819,7158147443101709697162),(1820,927840490828922958),(1821,8486430115490425069607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e36586570d55 0x213232bc9b3052d 0x69c5268e2982ce 0x38fe35989009c7b) (w 0x363a065c0cb0191 0x7a459d8e418d66 0x6400a800f1b56 0x1a143488e1b03fe)) (q (w 0x32416480570196 0xe4c35b8dac80af 0x386c0a08acd1b56 0x15c1cd839d0032) (w 0x32e34286aa8193 0x390e35d86b7131d 0x38fe7218e3f11f9 0x18240658dd10726))) (q (q (w 0x15e06482cd00ae 0x3902064c17d1c51 0x6400787a70c6e 0x386c0a08acd002a) (w 0xd5c1ae8e298c86 0x2cec6a84e4180ae 0x7a45668dab0d66 0xd740ff8e1b03d6)) (q (w 0x1b2a6a8c05706ae 0x3c6a84e438726 0x5402b835d06ae 0x6402b835706ba) (w 0x354602b835d06ae 0x2e660088b991611 0x15c32e86a7185d 0x39046a8839d0592)))) (q (q (q (w 0x3546047894e80af 0x3906090810f1061 0x22725cec2091739 0x391600a8019001e) (w 0x5ce0b9817d1081 0x2362420c169108d 0x391e72088270222 0x29c26d5c0191b55)) (q (w 0x43c0458e498412 0x20a440388fb10c2 0xa54545848a9c97 0x29be5378d069517) (w 0x393647482091315 0x27ba727c4c90cc1 0x123a4f7cc35013a 0x394e2008e51813a))) (q (q (w 0x379a72ac1210639 0x2eaa72bc2b5167e 0x1a7452b85d50cfe 0x2eae4e98a8d16fe) (w 0x39664b986b912c5 0x275259fcb3f1b3d 0x1ad44b14e5b8692 0x95c6e14e5d92ee)) (q (w 0x397e20087809b87 0xf0a730c2b50789 0x4bc0f44e638672 0xd2c09e4e65824e) (w 0x399e009800b06b2 0x29c2734c09d1289 0x18cc5674e6b813a 0x39be04e81a89cdb))))) (q (q (q (q (w 0x39c6159808b15ed 0x245a3a3c7470fc1 0xb524cecb6f133a 0xd7c71c4b6f847e) (w 0x2d2c6404e7386b2 0x3ac29b4b4b8672 0x39de28b85729ceb 0x69a73cc6bd12a5)) (q (w 0x22c4354e7b8116 0x257c35a89529cfb 0x3a060e888309cff 0x1a0c6a6cd4d0fc1) (w 0xa5c030824e9d07 0x153460a4e858526 0x39e673c88f2982b 0x386a743cd0f07f5))) (q (q (w 0x28c5854e89869e 0x3a360e389549d17 0x1aaa747c1790da9 0x189424d4e918bf6) (w 0x3a5626b865e9d27 0x18e474bc4570c59 0x184c21e865a9d33 0x3a7615f8d9e9d37)) (q (w 0x3a7e33e8c7909e9 0x2ea2750c1d312a9 0x47436a4ea39922 0x3a9e2ff8dd09d4b) (w 0x190c3678cef19b9 0x16bc319841e9d53 0x1d845808a810ca2 0x19fc58c4eab8ebe)))) (q (q (q (w 0x3ab628785a49633 0x3abe4d583730349 0x69438a836b1569 0x26ac3ac8e62956b) (w 0x6242dc4eb19a72 0x3ad660f86ae9d67 0x37225a7c307169d 0x19fc5a24eb78c0e)) (q (w 0x3aee34286cc9d73 0x32ca75ec4ad13cd 0x19fc2dc86c90942 0x2b7c6984cb38a7a) (w 0x17e2698c5bf13be 0x10ae2ea85d90856 0x2bfc2fcc47b07f5 0xb447274ebf8cbe))) (q (q (w 0x3a3e0ba8e8e85a3 0x3b0604581d51021 0x16aa752c1171d49 0x8246c04ec38a9a) (w 0x3b1632083fa9b03 0x18ba763c68f164d 0x256c4af8ec98b7e 0x379c16c8a569d97)) (q (w 0xaac14b42d98412 0x25c04886e09d9b 0x3b4634586cc9d9f 0x3a1a769c6370cbd) (w 0x21aa76ac5bf0d16 0x3b044354ed79c8e 0x145475f4ec18382 0x3b6626286609d7f)))))) (q (q (q (q (q (w 0x36da76dca390529 0xa143164db78b7e 0x19145774edd84fa 0x37ea322c65f0cc2) (w 0x19163228aef899e 0x37ee16782cb112d 0x3b7e187830d0d95 0x3372770c12514fd)) (q (w 0x1c9c0658ebb088e 0x31761218c5c9dc7 0x3b52772c5bf1839 0x140c3414ed58c7a) (w 0x1982773c69d0d42 0x3412774c5fd09aa 0x33745b44d058662 0x3bae3488dda96d3))) (q (q (w 0xa52776c60b07f5 0xf0a777c2b3011e 0xcec4224ef18676 0x24be49782e09de7) (w 0x395259ac2b31669 0x17fc7274ab39566 0x1b6c385817e9deb 0x1c2e51c829882ff)) (q (w 0x22c5384ef78352 0x26b64d681a69df3 0x3bee641860911c9 0xf761ec83dd0a55) (w 0x24ba77ec0df02fd 0xf1a0f1c1e301be 0x24be19b82bb8576 0x2fee0908bfb18a9)))) (q (q (q (w 0xe4277fc53d152d 0x15dc5e443918eaa 0x3c060458a788eab 0x57a781c4011655) (w 0x19cc3174f0580a2 0x3c2660f86ac9e0f 0x3c2e14382831be5 0x2392780c2b31e01)) (q (w 0x2f32786c8e10bf6 0x25c6354f0f82d2 0x3c4e2a1896e9e23 0x3c5619c81151699) (w 0x1aac28a84470ae1 0x4545a54f178d5a 0x380e701885e9e33 0x29f65918a7d104d))) (q (q (w 0x2dce5918b731055 0x148472381151041 0x3c760888e6e9e37 0x38da698c5fb1a61) (w 0x1ab271bc1ff002a 0x25b278fc69106b2 0x2462790c9690d66 0x3b244714f238d6a)) (q (w 0x18f474b4f2591ce 0x3c9e15a89929d2f 0x27b65e2858d13d9 0x3ca635a86b9131d) (w 0x3cae31483e3194d 0x18b2796c2b5152d 0x3ca47904f2f8c7a 0xe5c1ca8e449e43))))) (q (q (q (q (w 0x3ca67528ac49c8b 0x1ba43274f318122 0x3cd635c895a9e67 0x3cde16582cf0281) (w 0x325a791cf231219 0x16347874f398992 0x3cee35c88509e1f 0x1e9a79ec6b912e5)) (q (w 0x5c00d89330d66 0x1acc4a74f3f8022 0x1acc6d54f419296 0x253a7a2cd8f1e87) (w 0x3c827a3c9430d6a 0x1ae44a54f499bae 0x1ae448a494b9286 0x2c727a6c90d1e97))) (q (q (w 0x3b4a7a7c2b3011e 0xcec4024f518942 0xf0c1598f53903e 0x324c38b4f55878a) (w 0x12b47558a329eaf 0xad461d4f59856a 0x242404788089877 0x30ec5d88c349eb7)) (q (w 0x30d45d88c0a9ebb 0x12b40d88c349763 0x218a7b0c2b51ebf 0x5a44b54f63834e) (w 0x2a0c5194f6590a6 0x1e145144f67986a 0x9b411583909453 0x9b41c84f6985f6)))) (q (q (q (w 0x69c2c1848a9ed7 0x290a7b6ca2715a6 0x3d5a521ca29144e 0x1ae44c64f6f8c66) (w 0x16443b64f7192d6 0x3cec4264f738b26 0x3dde1c583c29eeb 0x3de649286b91261)) (q (w 0xf0c3b6838b0dc9 0x28f651e89629ef7 0x175a7bec6bd1025 0x3843f14f7f8cae) (w 0x23ac35e890c9f03 0x17342e4869a9f07 0x3e1e11c865c9f0b 0x236a7c4c5fb0d5d))) (q (q (w 0x1b727c5c9530242 0x177a119c6d50466 0x39522efc3e707c2 0x15f43aa4aa19542) (w 0x1ae435a8f248eab 0x3e3655083c69e4b 0x3e3e19983371ed5 0x1c6e38d87550b59)) (q (w 0x3bf23aac4c91da5 0x1f2a77ec0970122 0x163442a4f918942 0x2c00681849f27) (w 0x3e5e18581409f2b 0x1ab27ccc17d119d 0x109c2044f9b8d1e 0x26ce4d982989f3b))))))) (q (q (q (q (q (q (w 0x48a7cfc0ff07f5 0xe8c6eb41238e02 0x1d6467947018c7e 0x3bd61678ef49f43) (w 0x29e23a5c74b063d 0x16ec2ec4fa3820e 0x129e2538ec29f4b 0x3765698aaf01b9)) (q (w 0x1a826fec2091bf9 0x254a761c33b0a86 0x3bcc42b4f359e6a 0x3e9e19d896e9de7) (w 0x3ea646b833b12a1 0x1eb6641833b0f59 0x2a7433f8b4515d9 0xd7c30186aa9f57))) (q (q (w 0xe8c1d08dac9f5b 0x22644928a089f5f 0x24d45044fb192ca 0x22e2504c8a512fe) (w 0xf8c69348b98bd2 0x359a7d9c3e7002e 0x18f47954fb587fa 0xe5c0a04f2b87f6)) (q (w 0x3ee634486aa9f6f 0x38da647c5f1191d 0x3ef61208fbb84fa 0x38f27dfc09d1a0d) (w 0x23d44a1886d013a 0x23fc71289029f83 0xe6c70d4fc391f6 0x2a3c6834fc5873a)))) (q (q (q (w 0x1ae44b74fc78b1a 0x1ae44b34fc99322 0x38b443b4fcb930a 0x1bb45138297034e) (w 0x3f360a08e9e9c5b 0x3f3e478809d10c1 0x3f1a6bacd7511fd 0x4844734fd1895a)) (q (w 0x3f5678b86cc9fa7 0x240635a86bd1201 0x3f5e41986bd1051 0x240447a86b712d9) (w 0x20cc35a883c9fb3 0x4442a2871a9fb7 0x6470d8fcc8e37 0x54007889a9f9b))) (q (q (w 0x1ae441c4fdd8032 0x10044c34fdf9066 0x20bc2a789509fc3 0x3f9651a85ac9fc7) (w 0x3f727e8c09d1fa1 0x240a7f3cdad0d7a 0xd2c0864fe98a9e 0x2f1c1408cf4821b)) (q (w 0x3fa67f488289fd7 0x21aa7f6c08b0351 0x204a7f7c8111cf6 0xa5a7f8c943011e) (w 0x25ac4098ff1056e 0x3fd638d890c9fe7 0x15c27fbc1411599 0x32c3938c990c1a))))) (q (q (q (q (w 0x3fee31b8e149ff3 0x250a575c09d15d5 0x5f44034ffd8d7a 0x6a40d2808b1026) (w 0x253c257881c9fff 0x2b5604e8ad4a003 0x27c604e84ad13e1 0x373e3cf84af1b9d)) (q (w 0x105c63d851119c5 0x401620b8538a007 0x3782803c25f0c61 0x3c70e500994b2) (w 0x250a70ec01503fe 0x69404e8fcf02fa 0xe7469f500b8352 0x3ff67fe88f09a7f))) (q (q (w 0x26544b78fd110ad 0x10ec2ba4fd192a2 0x286a2bac5370a76 0x105c5c0900d87c6) (w 0x37366e688f4a01f 0x321a808c44b07f5 0x105c549865f08e6 0x4036806849ea027)) (q (w 0x211c80ac16911e9 0x2cde2f58b36a02f 0x170280cc1c51fad 0x26fc42645c1856e) (w 0x1ecc2ea501b97de 0x298653082948f67 0x407641d854512b9 0x407e7f486bd1b8d)))) (q (q (q (w 0x408640f808f12a1 0x20a6a8cd511039 0xa344ce40838512 0x267618a8f1a8513) (w 0x30fa78dc3991f5d 0x165c6464c3f87e2 0x33fe2e48cfe991b 0x3ada23fc1fd08fd)) (q (w 0xf944064eb787ee 0x1d9e7c28766901b 0x3232615c3f11855 0xfbc75b4c8d8d16) (w 0x191616586449d6f 0x22aa754c3a31d51 0x25ba455ccc3007a 0x38da7d7c96b1bca))) (q (q (w 0x12dc40950238502 0x409e1fe844aa04b 0x204c4b78b3712d5 0x38c4439502992ce) (w 0x3df67be88069c63 0x341a815c3e50ce9 0x20744b688550116 0xf74490502d90f2)) (q (w 0x256c2a4883887bb 0x37944ed89eaa05f 0x23cc2a188f6a063 0x25642a4883691e7) (w 0x240c21188f6a067 0x32c61fe8cb08847 0xa76316829d0935 0x19da81ac08b14c1)))))) (q (q (q (q (q (w 0x40de69f8e1b0282 0x25ac4a182b716b9 0x2c0435e8f7d12de 0x31f25aece3d0e2e) (w 0x150c4ba47118e22 0x240a81cc99512ba 0xff4625503b91e6 0x4c42948e78a07b)) (q (w 0x27c36b503f820e 0x410e0e18848a083 0x6a21a7c34f1e09 0x12b404e8a4f1356) (w 0x2b4c5274f05856a 0x4116256809d091a 0xf12770c1311dc1 0xd247eb47358e6a))) (q (q (w 0x281480f89d5208f 0xebc03483a91f06 0x3df48208aeca03f 0x27dc7828ffd2093) (w 0x150c50285eb0b82 0x4a40988e791f06 0x1a41d48107203e 0x27245194129875e)) (q (w 0x407e04f8d569e0b 0x22d425084ad1ffa 0xad42e08f7d15da 0x407c7be504b8bd6) (w 0x413657684a1096e 0x312c2dd8c3d0c51 0x102c8268a4f1352 0x2bb41fe801708ba)))) (q (q (q (w 0x293c8228ffc949f 0xff47ec89f709da 0x150c73c85370a72 0x281415a904b0a7a) (w 0xedc03483a91f06 0x3e0a094c3af0252 0x226a527c3af0752 0xa5a61ec8870d7a)) (q (w 0x1ea40f886ed1d9e 0x211c2d68a97071a 0x23b447c85a71b9a 0x92c7d85045910a) (w 0xe2468987350b22 0x70c82286bd109a 0xba4092832f0402 0x3df47eb8c3d01a2))) (q (q (w 0x12d403489f71fb2 0xd241a383430966 0x27542e088b50662 0x1a41db85eb056a) (w 0x3f646ad8c3c8497 0x92c29e85431cf2 0x293c09483af140a 0x150c29b8e788253)) (q (w 0xebc501424b8a7a 0x3ff2094c1290b23 0x14a404284010dae 0x1e7c5138aaf0352) (w 0x17065028aed0f52 0x19e2094c3b50251 0x16ec4e34d5b89da 0x1af41d78902938f))))) (q (q (q (q (w 0x3512094c12912de 0x288440c4d4580f2 0x41160e1883c9443 0xaea825c051019d) (w 0x323c56242bb868e 0x47c08c86d50fb6 0x3e1447688851b36 0x3e161a18c7e991f)) (q (w 0x11fa826cbdd07f5 0x413e7fd8b3b04fe 0x41460f681e91675 0x12641fa84730c25) (w 0x70c4095053990e 0x415e1d78900a0ab 0x1284593877d1ff9 0x17a43d78a690b7a))) (q (q (w 0x47c08c869b0dc2 0x16b43d085c113a6 0x1b3c33f868b0b0e 0x281435c86b50d96) (w 0x221447688f911de 0x16457686370d7a 0xf0c3708f848efb 0x17044e4811f0232)) (q (w 0x1642d68a970f52 0x1fbc63f8a9e8b83 0x47c08c8c8f0dc2 0x162c7d58bc90686) (w 0x161c2bb85890afa 0x1643be83830b82 0x23b447c8a050d6a 0x1a435e8d9b110a)))) (q (q (q (w 0x30646e8477d876a 0x1a6c19885e9065e 0x16b43d089d30d3e 0x1b2c367867f0b0e) (w 0x90c1974a9f8c6e 0x374457e8bc9847a 0x3b7c7444c7f8c6e 0x3064141832f1ff6)) (q (w 0xba40928a9f18fe 0x1c6c7eb877d187a 0x18dc1d48f831cf2 0x4a45768d9b076a) (w 0x4c4804477d8d7a 0xd242f48fd714d2 0x1e844e9869f0d36 0x1b3c33f85870b5a))) (q (q (w 0x2a7e57686370d96 0x7e42678f9f0749 0x2bf46778f7d03f6 0x3f5c15582b30cbe) (w 0x18dc7c18bff152e 0x31fa647c38315da 0x4c460cc32f1832 0x3fec7eb8ded18ff)) (q (w 0x3eac1d183310692 0x323c2c38dcd168a 0x169c3be8a9f0706 0x1af447783a91f06) (w 0x4a457683b500d2 0x13b452f8e9a8efb 0x92e098824b0a72 0x1df429e903b1fd2)))))))) (q (q (q (q (q (q (q (w 0x415c1d78aed0c6e 0x1df609485a70d7a 0x2c5a6e6c3af1fb1 0xd1c04b80910232) (w 0x289c1e38a61034a 0x33bc3d482ab1392 0x21342c38cdd0b5a 0xe241c383850d9e)) (q (w 0x249c1c1836d06de 0x3a2644c8965124a 0xd245ff85871f55 0xba40928bc89d37) (w 0xaac61e8dd115fa 0x1a431b8a970b82 0x2bb41db89f7076a 0x4a474d8fd71cf2))) (q (q (w 0x1c54554903e8b83 0x41247fe900b0802 0x39e44fb81071e02 0x2cec13f8ffa9793) (w 0x4945e48c3c9f0b 0xcc47c28ded1832 0x161c5a286cf1f56 0x3a2474d8fd70b82)) (q (w 0x24941d4890d1cf2 0x23d44b3889912ca 0x27dc1da80690c6e 0x17060948aed076e) (w 0x3f5c6f6833118fd 0x161c74d8b451f56 0x2a7c64783831f0a 0x249c1d4890d0b82)))) (q (q (q (w 0x4a457683b500d2 0x371c1258e788b83 0x18dc2e0853d0a86 0x1df46e683af15da) (w 0x10fc0af424b8252 0x36ec484443f8876 0x182c02a844a8b83 0x2a7e59384988efb)) (q (w 0x2f2607780f10cf9 0x29a260cc49308bd 0xfea63fd04d1afa 0x2d646f24ded8a1a) (w 0x22ae00688aa96b3 0x3a261fa863d18e5 0x12726adc68b1ab5 0x1a1c6204e9b80e6))) (q (q (w 0x6242768b769883 0x13cc33e4f9f8972 0x13bc5bb4fab85d2 0x1262277cb7b0036) (w 0x14d25bbc3e107c6 0xb4a804c3e507c2 0xad4536500b84b6 0x2a46ab503f9466)) (q (w 0x34cc0f68d6c9aaf 0x193a824c417118e 0x13b463d5057856a 0x416e124862ca0b3) (w 0x2e3282ec2bf0ec5 0x2e3282fc3e308ae 0x2e9430983e10c72 0x2d8c2ab905f1526))))) (q (q (q (q (w 0x417e2398ce0974b 0x3b5a830c557115d 0x32340c4499d933a 0x412225cc4c50972) (w 0x3b5e50b8a9308ba 0x87a831c6331cad 0x112c57d829f006a 0xd62fe86610bca)) (q (w 0xa7e5498471079d 0x982832c40b1529 0x55439350679a8a 0x41ae1048a56a0d3) (w 0x5ae0b5816f0da9 0x261a0b7c549105d 0x346a835c8e520d6 0x7cc7084d1b8266))) (q (q (w 0x7b46c88e1183ce 0x6b46be506d9b22 0x41c62a48c96a0df 0x19da464d06b1191) (w 0x41ce3568bbb1742 0x201c4788e9d11fd 0x201474e88e4a0eb 0x9f4805507791ae)) (q (w 0x197c315865b0482 0x143c28c867aa017 0x41e621c85348cf7 0xf0283dc93707f5) (w 0x6c6ac43c18dd2 0x7a283ec3e707ca 0x18dc09f507f84be 0x420e5b988d0a103)))) (q (q (q (w 0x421601e80390a71 0x16ba69ac33f1a69 0x373e257808f1b9e 0x31f2843c6890fa5) (w 0x3f72844c4af151e 0x228a167c2cf0596 0x11ec30948a388ee 0x3b74451508b88ee)) (q (w 0x182468f508d88e2 0x423e27982ec9a3f 0x424635485db0ce9 0x423a849c10f13dd) (w 0x1ab433a867706ae 0x424429a434d869a 0x4246130862ca11f 0x25aa84ac08f0039))) (q (q (w 0xd284bc943095a 0x17f420885e504b2 0x426e2098a48a133 0x2bb284ecc3512d5) (w 0x2a9c0d2509f86d2 0xfec1db8d68a143 0x44c23d8cf70772 0x34a2089cc1b0b7e)) (q (w 0x18dc6774d69a0de 0x428e3f08ee6a0df 0x16fc23d8cf70b49 0x6fc7be50a59836) (w 0xad41a487630962 0x25ac03488330bd6 0x35a41dc81bb12ce 0x2a544a183690226)))))) (q (q (q (q (q (w 0xcec85050a78b2e 0x80412c810711b6 0x16fc2088d0f0a72 0x31f47be50a992de) (w 0x3f5c3ac81d11356 0xda419d8eb10786 0x41c04e8a78a157 0x41bc6be80690556)) (q (w 0x3f5a856cd29076a 0x1a847be814703a2 0x274c63e901b0322 0x1d6c3ae89ab0e1a) (w 0xe241b483c30eb2 0xff43c541478192 0x4c47be85390962 0x51c1a48fd703a2))) (q (q (w 0x236c856896b0bd6 0x32485489672156 0x21341c490a710da 0x258c54a85970b3e) (w 0x1af44a1896f121a 0x4c684f83690b0e 0x42720a3c3f51a95 0x1d840958a8118fe)) (q (w 0xcec5ff83c31066 0x243442688db0712 0xedc35e894312de 0x143c2d284770b0e) (w 0x427c85281471866 0x11f23c5c1310b4e 0x38f42108085009a 0xaac0838a270a72)))) (q (q (q (w 0x17ac7af87cb0f52 0x41344b584ad186a 0x42245ff8f7d1066 0x259c43683890192) (w 0x250c4b7890d109a 0x169423b878b0d7a 0x42940a38c330a1e 0x169c84f83690b0e)) (q (w 0x371c647478b8262 0x33b43f380690f1a 0x25bc31b83b9199a 0x279c0d9883297ff) (w 0xcec5ff896b095a 0x1af47fe8a2312de 0x33741db8a051f06 0x427c1b485870226))) (q (q (w 0x44e3c585a30262 0x1ea40838a5d11b5 0xb6c29c820104b2 0x19dc2088d0f186a) (w 0x1b044a18cdd12d6 0x306c2df86bd0c6e 0x2347be41b38b0e 0xe8408382cf14f2)) (q (w 0x1f9c15585390706 0x18dc666906f19da 0xd0c36e4bff9286 0x1f2c1b78e8f0786) (w 0xff42018539020e 0x18cc09f85bb1896 0x2c0415e82b90c9a 0x1e8c7af89c91352))))) (q (q (q (q (w 0x30d42f587a90f3e 0x21b45ff896b095a 0x250c4b7890d12ce 0x1af449289651132) (w 0x168c1b4858719ba 0x4c43c581130366 0x4ec6324113a13e 0x6ce0fd83a48263)) (q (w 0x2a54619908b1d59 0x19dc19290728f17 0x18046be87cd20d2 0x1a143548727152a) (w 0xc340958360864b 0x356c2ed8d730a72 0x1c9c1db8a65159a 0x346c3428bbb0d52))) (q (q (w 0xedc532867697ff 0x1a1468d8bff0f9a 0x55429c4bff8e4e 0xd4c5328acd0bb6) (w 0x1c9c84784f303b2 0xc945ff86850d52 0x762632c3690226 0x19dc2798a6506a6)) (q (w 0x1c9c63287cd1866 0xc940a38bff0d0a 0x216a5ffc3690226 0x1f344fa867709e6) (w 0x2ffc66e86011afa 0x1a14354872706d2 0x1a1462d485b8226 0xe246558bee97ff)))) (q (q (q (w 0x2434426886d17df 0x35f408381ad0d7a 0xcc434286a9152a 0x2c1c1d24c5b8e4e) (w 0x51c6b9822d061a 0x1c9c342836918b6 0xdbc1e14c5b8a1e 0x30d43e587a91392)) (q (w 0x24344b5886d095a 0xcc452086bd1286 0x181c6be81ad020e 0x27d462d859f19ba) (w 0x1c9c2c3885b17fe 0x44e08986850d52 0x306c3c583d120dd 0x704089478b8c6e))) (q (q (w 0x14e401f8d6690b7 0x29062df84111a1e 0x250c04e836916b9 0x75435e886d12ce) (w 0x1a454a885b1482 0x44c84f878b0756 0x40a45188ff290b7 0x6f45478fc09463)) (q (w 0x259c25682091462 0x250c4b1896b11b6 0x1e2c42d90a50d7a 0x427c1d580690b0e) (w 0xfea42dc3690226 0x1f9e31b87e7199a 0x236c84981c51065 0x250c4b1896b10da))))))) (q (q (q (q (q (q (w 0xe7c3f381b50d7a 0x216c2cf85a30b42 0x427c1d580690b0e 0x216e08983a90226) (w 0x2ee2518c10f2141 0x143c29a4a8f9d5e 0x11ec30085db07f6 0x3f1469f8dd70f9a)) (q (w 0x2eec1a683571c36 0x216c34287270d52 0x2a52089c3690226 0x4294845434d8aae) (w 0x1694576885b828e 0x44c28a8369069a 0x2ee66648aec96bb 0x44c1b48b5d0b46))) (q (q (w 0x316e1da88da96bb 0x1a44e483c30676 0x344c2d682b50f52 0x258c426896b0712) (w 0xd3435e896f121a 0x2d74089853d0b0e 0x259c7008aec8713 0x12b4419834913ce)) (q (w 0x258c4b58cdd13c2 0x1af44a1896f121a 0x2d741c4859f0b46 0xf1a1c4c11306d2) (w 0x168c42d4b5d94fa 0x118c66f4c659992 0x259485285a512ce 0x1e8c58086171132)))) (q (q (q (w 0x12b42d587a113a6 0x323e4b185871286 0x17ac4f58b55184d 0xe7c66e8e0112ce) (w 0x16ac3d089d3191e 0x427c632896b095a 0x250c4b7834d12c6 0x14f42c383890d7a)) (q (w 0x3afa1c4c1130a2a 0x2a5c15585a508ee 0xe0c4b185870a7a 0x156434285151ae6) (w 0x27ae48681130712 0x1a41e1833918b5 0x25ac3d482b51392 0x24344f585ad152e))) (q (q (w 0x158441983830a7a 0x14546b986bd12c6 0xe242ac85870d0a 0x5ac0c849eb8226) (w 0x1c7c03180f90806 0x26643e287c70eee 0x17a46058f5f04ea 0x32c3878ad31602)) (q (w 0xd743d4879f0f46 0x3f742568c35044e 0x15c69f839b12d6 0x20cc426896713d6) (w 0x259444c894312c6 0x118c1c186bd124a 0x161c85285a51ae6 0x158434285590a2a))))) (q (q (q (q (w 0x427c30b81130712 0x44c1c4855d19ba 0x5c00d8c3c80c7 0x18e1b480630022) (w 0x44e8458b8d1841 0x23a40b5c1691a71 0xe2641f885710f6 0x2b42201c16914c1)) (q (w 0x82440249eb8412 0x39d46ef4b55902e 0xfec2878b849843 0x316e0c081ec984f) (w 0x235c4178d011901 0x323e4a28909129a 0x179262dc18318b5 0x43c7374cdf8476))) (q (q (w 0x344e2f48bb09a03 0x346e402810f0ff5 0x28ca5d5c33b1755 0x30ca6a5cbab0eba) (w 0x28ca73ac50f0a2a 0x8244724e8f8eb2 0x3abe15a8ead930e 0x2e8a7e0c10f1545)) (q (w 0x26cc2ea4ff38a32 0x80408390a09367 0x16fc2088d0f0a72 0x29e40468806a053) (w 0xe0c15582c7020e 0x2ea43f3906f18fe 0x31fe1dc886111e2 0x274c10286e52145)))) (q (q (q (w 0x1c54850838d0716 0x34e40878eb1040b 0x1c4483a509d8676 0x427441481d1100e) (w 0x23ec63f88ff0bd6 0xee443081692052 0x23c447a88850cca 0x1c46481833b11f2)) (q (w 0x352a63fcd690775 0x31fc47f90298bd6 0x1a452088fb0412 0x233c481833b0e22) (w 0x3e82388c8eb108e 0x34e404180cf1356 0x375c733908502d2 0xd8409e81d710c2))) (q (q (w 0x41a441481ad07a6 0x112422189f509e6 0x2edc35483311afa 0x1c443428c010e4e) (w 0x166c46788f511d6 0x211c1a68a950b2e 0x20e0318aed0b3e 0x35d42f58b311b3d)) (q (w 0x23c481878b11fe 0x1a403188f1100e 0x34fc71947118756 0x1a143178727176e) (w 0x290447d82090e22 0x20c1d581d500d2 0x167c54a834d15da 0x328a041c063119e)))))) (q (q (q (q (q (w 0x1ea41c187118672 0x15842d68d731052 0x23dc2c3853d0a2a 0x15344e48f7a8f17) (w 0x1ea415c82bd0a96 0x17ac61a8f5f0846 0x161c231885b11fe 0x23b447c88f1110a)) (q (w 0x23ec47b88471206 0x1692598c063214a 0x51c8528b311cea 0x23ac19d8aed0106) (w 0x2cc60318903119e 0x18cc4ef8d1311fd 0x161c60d841119d6 0x30060318cdd11e2))) (q (q (w 0xaac3c68fe9152d 0x1f9c8378ced0706 0x168c47585870c6e 0x1e360318cdd0b42) (w 0xad43298bab0fa1 0x1e3447f84ad0bd6 0x23c41dc80690412 0x300447d88eb1206)) (q (w 0xb1478d478d80c6 0x1f463f3906f0776 0xf0c7e183010721 0xae415e89c913a6) (w 0x30d47af87a90f42 0x22143e888ff0bd6 0x23ac19d88f911e2 0x23ec0c58903119e)))) (q (q (q (w 0x168446785870f1a 0x2cc460085a319ba 0x18c04188f715da 0x3d7c0de8d748f1b) (w 0x3f3c7e347d191fe 0x12b42f587d110c2 0x1694034885b11fe 0x23d42c38e750756)) (q (w 0x51c47b890311e2 0x18c85288fb108e 0x1f463c6808315da 0x2d92520ce011481) (w 0x12b44f78c35020e 0x424c0e288289663 0x1a447f81b510c2 0x23c42c383ab0fce))) (q (q (w 0x20c47b8aed119e 0xe7c03185a10b46 0x3b4a0dac78d0fa2 0xf0c14187611a56) (w 0x375c76f8383074a 0x1c9c5d183310c6e 0x23dc2c381470f16 0x23fa3c5c8eb0d0a)) (q (w 0x17a430386331762 0x386c39386a91dbe 0x33743808553176e 0x233c2c3878b0b46) (w 0x3b24317868511ee 0x5c407c81908f17 0x1f143e386d50e3e 0x175413a8999041a))))) (q (q (q (q (w 0x32c2f48f5f18a6 0x26a407b822706ba 0x1e7c1c18fc50e1e 0x35cc41484630f52) (w 0x14542b085530b56 0x51c4238ba30a7a 0x23e447a88850b0e 0x23ec2dd868511da)) (q (w 0x23dc02b88ff095a 0x3b8c1ab903681ef 0x3dc66e839f176e 0x1a143178ec90f16) (w 0x20c5768617036a 0x20e03188f1119e 0x2a541a68ba92131 0x1ae44c240f78b2e))) (q (q (w 0x2cd435c881882e3 0x29b459a41b58eba 0x5a4518420d8566 0x1ae442888751072) (w 0x33b213ac1710412 0x41c33b82fd0d82 0x2a3452b831d05b6 0x7440b881b50412)) (q (w 0x1f341d8806904ea 0x2a9c73741b58676 0x744106881284eb 0x82413a810f1066) (w 0x6d44368967013a 0x3f241d880690676 0x2a544a583b31e9a 0x3de5e9808301ee)))) (q (q (q (w 0x25aa0dacda11319 0x2740da86b91b42 0xecc7a68df50676 0x14e408383b100d2) (w 0x2a541a68fc90822 0x2f4c04180f71296 0x12c40df8818836b 0x263440c85eb20ba)) (q (w 0xafc59f420d930a 0x25ac40985eb0b57 0x3d3410686b912ce 0x6ec5b981bf1f92) (w 0x7442d58818841b 0x5a42f5909d1072 0x214443a8985131a 0xcec35c88a112fa))) (q (q (w 0x1c3e7e48f4b0cca 0x1e2e04682bf15ed 0x2c0462586191bc9 0x1d643af84871352) (w 0xcec5ae876315ee 0x358c38a44878bd6 0x43c41281a90fc6 0x1e36382875c8c33)) (q (w 0xe2c07c83c3029a 0x1b5437886dd0092 0xae415e86190132 0x58c0b2878b090e) (w 0x2594419810f213a 0x25bc2f5833b1132 0x7442d588128093 0x25ac19d85eb0092))))))))) (q (q (q (q (q (q (q (q (w 0x25bc486886d12ce 0x834387884d12d2 0x3dc7bc80630cca 0x6d454a84251296) (w 0x45c371404997a6 0x6943b680930132 0x5a42a5854d1a0e 0x25f443a89731356)) (q (w 0xf1c35c87591142 0x11ec4518c970556 0x3de19d846308ee 0x16bc08e81170945) (w 0x2a040d28d07094e 0x5a43ac87611356 0xb0404e8fc681f3 0x1c7c330873f0942))) (q (q (w 0x30bc6c782270bfe 0xf0c1c1838d0716 0x206479b80f9078e 0x21d44b981692112) (w 0xb9435c88a112fa 0x169427c85191ab6 0x3de41d9864901ee 0x3f2479d833b0b0e)) (q (w 0x252c02480831e96 0x12bc167881281ef 0x2a0477385af05e2 0x1d743b087df13a6) (w 0x15342a583c707da 0x196c64b82ab0bd2 0x118c23b847b1146 0x3e64b289250b0e)))) (q (q (q (w 0xc6c0a6c1070a6d 0x25bc19d87591532 0x17d477341b585b6 0x27a43d0854d13a6) (w 0x1f8425086830b5e 0x17fc37286610f86 0xe2c6178fdd044e 0xf0c1558383071a)) (q (w 0x145417281b5078e 0x13e428785191ab6 0x258c19d80f90b4a 0x2264426896f121a) (w 0x19244a580f712ca 0x12404186650b0e 0xecc04140f78b9e 0xaf41c586dc81f3))) (q (q (w 0x3a941e383c30572 0x3f1c3d480931392 0x5a42568c350f96 0x25f44288875131a) (w 0xcec79e86b91142 0x6d67bc8f4b1f92 0xcec7b383b1117d 0x25bc486896b12c6)) (q (w 0x3dc07c894b036a 0x2f4c02480830b0e 0x36c2a58b1481ef 0x17c42d6809b012a) (w 0x2a0414b8a57063a 0x1d844f18a991756 0x8241e387590eba 0x51c826420d8676))))) (q (q (q (q (w 0x1f3467b85a508ee 0x2062113c04901ee 0x279c15f88390372 0x17ac19d84ad1ebe) (w 0x264448a8985131a 0x6d60da8f3d0d72 0xe2c2a6854b1f61 0x27244e983c30d42)) (q (w 0x1ea43d082b9057a 0x17ac19d8c351ebe 0x24344b3896b12c6 0x118c0da884d12de) (w 0x252c3e68cf70b4a 0x161c02480f7044e 0x29041fd404997a6 0x429467b859b0762))) (q (q (w 0x386a07bc0830b7e 0xe541cb8d290c16 0x18dc08987e7027e 0x352a089c5970b36) (w 0x25242f588d71c76 0x6d64a88fa9129a 0x360440d42279212 0x1cbc3b842b9930e)) (q (w 0x81c2298409049e 0x122c246829504de 0x12c40478651052e 0x17ac5d542c1902e) (w 0xbc4810829685e3 0x2c0415c82c10412 0x1d743af89e315a6 0x2dcc5b683c70eb2)))) (q (q (q (w 0x1a429081bb037e 0x2db415c42c1884a 0x1c5c41d873903a2 0x27413a8d07021e) (w 0x261c43b833b0412 0xae6034899510a6 0x114e4278fbf10e5 0x26ac229820905e1)) (q (w 0xcec51987590eba 0x393404e8a6e85e3 0xad4178885710f6 0xae603482c10572) (w 0x25ac19d82092051 0x2a5415c896f12ce 0x1a4113861700c6 0x3dc04181130762))) (q (q (w 0x23c39e42b98092 0x202414482c18962 0x43c13a42f1922e 0x2dcc415886308a7) (w 0x17ac17881d1037e 0x244c48d89170412 0xec403482270572 0x12407b80830226)) (q (w 0x29f459f88048573 0x2d72243c1bb037e 0x2c043ac907703a2 0x27468387171356) (w 0x17ac15a848710be 0x211447088d111ca 0x89c15c88db11d2 0x20c08983b100d2)))))) (q (q (q (q (q (w 0x2822089c04901ee 0x16b4253838b0a96 0x89e3ae87a10786 0x108401b908508f9) (w 0x1f8c34f42b98a72 0x41c06d82b90a7a 0x274c546906b063a 0xa2415882ad044e)) (q (w 0xcec104820d0556 0x24d4429898712ea 0x161c4ca897f114a 0x2eaa106c1b508c6) (w 0x26d43ae82278412 0xcec7b38a3312e2 0x6e47e8887a8573 0x1ea437682972042))) (q (q (w 0x39347b38c3516e6 0x83415a82b912f2 0x6d40a380630b0e 0x11f62f58f60841b) (w 0x121e46e88e111ca 0x216c0da820d11d2 0x39d41d885a500d2 0x12407b80830b0e)) (q (w 0x1f1a106c113028e 0x302c2de89990eca 0xabc4d48b010baa 0x30d47af879f0f46) (w 0x216c10489170bd6 0xec42d2806908c6 0x185c33285871cea 0x246c4898909028e)))) (q (q (q (w 0x20c10688d1121e 0x126089804901ee 0x278c14b809d1be9 0x44e19d83c70eb2) (w 0x1ffc29c810704e9 0xaac1598ee915fe 0x1794100833b0226 0xecc7e484110bfa)) (q (w 0x8361d880691296 0x3f2419d8f671ee1 0x161c4a5820d1cb2 0x1a40248cdd0b3e) (w 0x8365e980830762 0x9d4159810f1441 0x21d44c282090226 0xabe19d83b100d2))) (q (q (w 0x43c40981c31065 0x82408982750566 0xabc35c896710da 0xec4034833b0766) (w 0x834024894b1f92 0x41aa089cbd30106 0x1ebc16d85bd165a 0x97c0c186e10702)) (q (w 0x14e43d583fd00b2 0x20ec279855f2136 0x43c08e8117170a 0x21dc1048275020e) (w 0xae44528935130e 0x185c33285870676 0x30d404e8a06841b 0x25e4726887b056a))))) (q (q (q (q (w 0x83424342af932a 0x29040da83b3055e 0x44c3f383b100d2 0x167c2d085a30b0e) (w 0x124041839919ba 0x2cc42af882a8227 0x245c4318da92126 0x168c2c387e70766)) (q (w 0x243c48483990b42 0xec40348cdd0b3e 0x234448680831e96 0x114a024c0490226) (w 0xe9c02441138412 0x378430940498106 0x156419241b58c6e 0x3e607c81d8841b))) (q (q (w 0x35ca157c049041a 0x1f3473a8acd1f6e 0x51c02486850106 0xc9670d8ff68573) (w 0x423c2878d73072e 0x1c9c5dd83590572 0x20c10682af0ac2 0xe02106c0490d0a)) (q (w 0x375c09e86231f2a 0x3c1c83483d3035a 0x1aa44fa8d7d09e6 0x1a140418559152a) (w 0x124106862f01ee 0xae6304865a855f 0x386c5dd856101f1 0x39d46b98395072e)))) (q (q (q (w 0x1a1404182af028e 0x124106862f01ee 0x35f207bc083074e 0x3b8c3e6907302aa) (w 0xe642a986a90c02 0x6541c040f98d0a 0x18fc3118e1b05ca 0x168c5db80f90c5e)) (q (w 0xe9c1cc8cdd0d0a 0x168c2d0859f182e 0x126041804901ee 0x179a041caed075e) (w 0x3de20885bf04b2 0x35f47e783831f45 0x35a43f382ab1b36 0xed4034906f1a52))) (q (q (w 0x7441a4882881f3 0x2c043ac9075078e 0x5a40d387171356 0x17ac1db88611f9e) (w 0x23ec07c88ff056a 0x165c1a68a9501ee 0x240c47588f50b36 0x20c1da8069108e)) (q (w 0x23fa07bc0630092 0x39d42d2885b08fa 0x23dc0a390a511f6 0x161c1da806901ee) (w 0x240c47880830092 0x108a07bc06311d6 0x20a447f83490bd6 0x4c484d853d18ca))))))) (q (q (q (q (q (q (w 0x23dc600824b11f6 0x3dc2d1859f19ba 0x23ac04180490b0e 0x1241d780631206) (w 0x2bda041c0490752 0x4e415a88611f9e 0x181c6be88ff020e 0x2a5439386a90662)) (q (w 0x3de4758685069a 0xaac7e782491639 0x11c445183b70c5a 0x2e8c15a8efe81f3) (w 0xe0c36380f911fe 0x429473a8d730b4a 0x161c07b88f7028e 0x1a403188eb0d0a))) (q (q (w 0x20c0248aed076a 0x2edc68a8dac81ef 0x168c3808cdd0aa6 0x18c57680f70d0a) (w 0xebc1d480830092 0x18a449940498092 0x1b041f383e30d72 0xf9c1f289270cea)) (q (w 0x39d427b40498092 0xaa2031c0491866 0xc7415580850402 0x289c3a883c70352) (w 0x223c5c940839392 0x3e660386c881ef 0xfec098c3e72055 0x4e651286850c82)))) (q (q (q (w 0x217a0aaca5d0f75 0x29920cace47133a 0x392c467420d8642 0xc861f38ba8855f) (w 0x4e2211c2090e95 0x3f32231c68514f6 0x1aa43578689047e 0x3adc0b68607050a)) (q (w 0x18ec76e865e82db 0x1ab45d0867888fb 0x14aa243c6870a1e 0x2e4c0b644a39556) (w 0x166c44f8321152a 0x5b634281310b2e 0x156435486071529 0x5b6342813102da))) (q (q (w 0x250446b8da510d1 0x21cc6d288e0894f 0x195409f44f792b2 0x26fc42045ab8996) (w 0x39244ac45f1834a 0x20422fac86b11b2 0x2340d446199cfa 0x194413c8cfe8e03)) (q (w 0x4214824470f8ca6 0x1cfe658848c8e5f 0x2c12187c30f06c1 0x12720b3c167135a) (w 0x11b4328474b813e 0x12cc3cf87cf0b5e 0x1f1609d88cc8f87 0x2fa3e3c09d0919))))) (q (q (q (q (w 0x2b746d347d1896e 0x1f9e6be86108fbf 0x6a2420ceab078d 0x216e045884f9db6) (w 0x142628480d31629 0x1e36519878d029d 0x16c13b80230465 0x2f405f81a701b2)) (q (w 0x16e17d808b0352 0x194016822b1ac9 0x69c14b829501b2 0xbec51386ed0352) (w 0xb403286e28467 0x69c14b829501b2 0x2744d589e31cde 0x21d63218d0284ef))) (q (q (w 0x2f8a451c68f0fa5 0x33fa45fc87f050a 0x8cc1e248cd846a 0x692119c9c9078e) (w 0x34e084814f01a6 0x78a084c5e91d85 0x113482d491582f6 0xadc6a8848b052a)) (q (w 0x239a4b9c94f103a 0x3a2c70c49858676 0x12d4259894f0ece 0x16c440e84a1095a) (w 0x26ac4e9879f148e 0x26364cb89390e2a 0x266628b8caf1fb1 0x3f624cec4ad198d)))) (q (q (q (w 0xc2c1c049bf8766 0x338436686250d2a 0x138c2c4858493cf 0x1e9c389898d0f2e) (w 0x279c0b08181034e 0x20f44c98085183e 0x117c38d8cc9093a 0x113429e896d1e42)) (q (w 0x21e47ec83991432 0x26641fd843b137e 0xe647908daf1276 0x138e4bb895f1fb2) (w 0x264c5f580f7132d 0x2a243ac848b1c3e 0x1c5438b89ab13a6 0x24ec4a7808d0e02))) (q (q (w 0x3de088881d0a7a 0x2e6a3cbc4571e41 0x26ac4e987591686 0x25b24c6c3490e2a) (w 0x32e45e785270b02 0x2e4c4cb8349131a 0x20f408880f70f2e 0x72c0e681c71232)) (q (w 0x14f449d895f09c6 0x286422689bf10f2 0x156482f40f79332 0x117a271c93b171a) (w 0x28640d48085093a 0x24ec23983fb0876 0x274c3ac8cb48f2f 0x32da4f3c7151356)))))) (q (q (q (q (q (w 0x3c9c46549f58eb2 0xf1c15583b515fe 0x16541cc8900940f 0x19fc23385070d9a) (w 0x2a0434f85b10b5a 0x281c3ae876113a6 0x279c3cb810f11ce 0x62c49c89810692)) (q (w 0x25dc4df88790a7a 0xfec212899709c6 0x11cc4f0883d1332 0x165607b893b19c2) (w 0x544010805f0a11 0x1c2453181a5029e 0x27943f78467144e 0xcfc087869f13d2))) (q (q (w 0xea436688e70cfe 0x20f42ca8919073e 0x11cc1fd89e1084a 0x260449d899719c2) (w 0x266429e88a91272 0x138c4bb89bf10f2 0xe647ec44e381ee 0x138c2a984730d9e)) (q (w 0x253a07bc0f71276 0x2a0454985b1095a 0x28cc72d87611312 0x110441e89930692) (w 0x24ec1fd89e11992 0xe9c48c44e38a7a 0x154c4bb899709c6 0xec4465893b171a)))) (q (q (q (w 0x3e3c42744e39b5e 0x48404e8af714f2 0xebc24c88e7129e 0x257c1d38919056a) (w 0x110421d899309c6 0x232c6d783fb1992 0x22a44c0893b0762 0x3da41e244e386d2)) (q (w 0x1ce43ac8297078e 0x69c53087171356 0x1a22cac2b5013a 0x138c79047978762) (w 0x62c4df88790732 0x3de7ec899901ee 0xe041d78d2d0d99 0x3f640c1839904be))) (q (q (w 0x3dc79084e38026 0xc0c2598c4881ef 0x16c42d685f30a0e 0x274c54086a10d3e) (w 0x28cc3c6875d0ec2 0x160c4b643038692 0x263c316824914c2 0x141e319844d0c36)) (q (w 0x187c2c183750d7d 0x289c13b8295034e 0x19443ec87cf0dda 0x122c45489390a0e) (w 0x24ec2ac90608a0f 0x186e1d982608be7 0xb822f9c5510be5 0x35c35fc6830e8e))))) (q (q (q (q (w 0x3c54293878d05ee 0x1af41d788e7022a 0xd2454e8cb91fb2 0x257c4cb883d0706) (w 0x2e342b185650d9a 0x264c28b84f90a7a 0x25b449d83f91992 0x3dc7c940d78a2a)) (q (w 0x1b341c1853d152e 0x25b428b8515056a 0x15960df887885ef 0xbdc4bb80d71915) (w 0x145c28a83f90c92 0x264c5a28f2081af 0x35e28a851701ae 0xbde39c8a8912e5))) (q (q (w 0x306229fc53f12bd 0x3a9c2e1474788de 0xe541cb813f1b56 0x41bc2678de10992) (w 0x20744c986371da6 0x24ec15582b3056a 0x21523c6cfd91e42 0x37842c689018732)) (q (w 0x24ec25084d50b5e 0x150c586899692e7 0x24ec76b895f15e2 0x16924ccc53d0b4e) (w 0x1b2c656868f0332 0x257a503c63f072e 0x24ec29e85431dae 0x169c5038db09413)))) (q (q (q (w 0x3f6412b862d08ea 0x1272503cf210c7e 0x2a54040840d0182 0x281c4bb86cf0b3e) (w 0x11d422f862b0b86 0x18fc316828b00da 0x3f6449d8257072e 0x26fc43c40819e42)) (q (w 0xa2e4b6871b0183 0x2c4c11d8d8d07f5 0xf0a503c6030bc2 0xff408a85291376) (w 0xd4448c85e511ce 0x1aac6fc83310476 0x20f429e8603140e 0x24ec2a9895f183e))) (q (q (w 0x1ea438888e69377 0x163446585ad076a 0xe8448c885501ae 0xe0c4dd8dab0736) (w 0x14543668c9d12da 0xfec4bb883d0a2e 0x24ec29e8b93183e 0x26ee6fb8fd88e23)) (q (w 0x21e46ab80b10c35 0x2a4c42a895f13da 0x14f44d08cdd12da 0x2c674b83f51276) (w 0x2154465858d1e59 0x326c1cc8acb1232 0x126230dc6cf0706 0x2c43888a078876)))))))) (q (q (q (q (q (q (w 0x18b412b861b1342 0x2c6473893b0a7a 0x18f43888441140d 0x29a425d8cc88c37) (w 0x95c6d589930c06 0x186c3168df70162 0x25da058cfd91276 0x307c41e8b930516)) (q (w 0xa2e49d855312be 0xa2c22b8dcd0161 0x65c1d240b192da 0x120464e8379079a) (w 0x25dc0c48a951b5e 0x18f474b89bb0162 0xa2c1fa83f908ae 0x35c46540b19276))) (q (q (w 0x145c5b3825b1232 0x268422083fb1fb2 0x154c55f81979276 0x24ec31886290c7a) (w 0x269a058c0b10b86 0x2bc4294428b856e 0xebc4af81c3032a 0x12060cf83fd0816)) (q (w 0xa5415a81c91231 0x2abc240849d010a 0xa2c40e84c30f3e 0x96c46587a90dda) (w 0x343c4c441c98492 0xad414982010412 0xebc1d388e71232 0x1274051881c8903)))) (q (q (q (w 0x7242d784a1096e 0x390230dc40f12ee 0x41c6a088e702be 0x1124042884f075e) (w 0x29a424e8edf0626 0x33b436582ab1b66 0x33bc4488cc9164e 0x30b2189c93b0c6e)) (q (w 0x350439d895f1582 0xe6418989930902 0x14fc56244819196 0x25c24e86d50816) (w 0x239c24080850122 0xebc25084b301a2 0x30dc2d685af03d2 0xc4c4c981c90c36))) (q (q (w 0x161c45489391302 0x25dc2d085a30492 0x24ec66e84250b3e 0x96c465825f0732) (w 0x1ea4376828a81a3 0x128426185af103a 0x103469284991326 0x161c06885c30c4e)) (q (w 0x25dc49d8cdd0492 0x34612d88cb0b3e 0x7262708aaf0a4d 0x6aa189c2190bcd) (w 0x17fc82644818946 0xfd41fc84cb1856 0x130e7768d288947 0x14da29fc47108bd))))) (q (q (q (q (w 0x9fc71b461b81ce 0x1c46356830d1776 0x269e5bb8d93190d 0x26ee1af83591c6d) (w 0x2c9c1fd887f187d 0x19546f048919122 0xecc7024a078d62 0x33b4062849c9433)) (q (w 0x17ec2ef4a218cbe 0x20ac08a88d09463 0x297653e90829483 0x248a3c0c1690f01) (w 0x1a3c3584a65a012 0x29ee3478c4494df 0x21fa53eca111265 0x2d6c54a4aa79752))) (q (q (w 0x2fe2555c5b90d82 0x345a565ca950b6a 0x34842e24add8c86 0x17163048adb18b2) (w 0x16ba553c8a3154d 0xd9c3b08a81083e 0x203c4a282c31176 0x3c2c5538df30942)) (q (w 0x38e432188bf0c8a 0x17ec2ef88a31212 0xcc43e986910b8a 0x2c4c1fd441f9f12) (w 0x22fc43f8e1b0c82 0x1714348841f164e 0x1f4c45185fb0bbe 0x37fc3488f44883f)))) (q (q (q (w 0x196c35786a90c86 0x3d0a2e2cadb14d2 0x18247144645959a 0x19143df47d38b8a) (w 0x3c0a08e371676 0x191670d8019002a 0x3d22407c5c50c12 0x9f46eb85c31676)) (q (w 0x1f4c40788750cbe 0x170c59d8e3e8fa7 0x1f3433d8f20901f 0x337454a86371ae6) (w 0x17143038ccf1bee 0x1a44356830d060a 0x18dc71f467b8fa6 0x1a443568edf0cf6))) (q (q (w 0x2a546b9467b8fa6 0x19ec75d848719ba 0x3c7c356830d0696 0x181c30487d30d22) (w 0x121e5bb841f0b8a 0x171653e86b9124d 0x24cc56d86b31275 0x19ee2e286370caa)) (q (w 0x1ace6da83971f05 0x2a042d78e451479 0xe0c35983c30ec2 0x1ace24384c50942) (w 0xcc433d8f9b164d 0x1aa2359c4870d66 0x378459386550d1e 0x21fe33d84c10fa7)))))) (q (q (q (q (q (w 0x195656d86551bad 0x228e2608b69164d 0x1ace24386b310fd 0x8fc6e88adb1e41) (w 0x2c9c34786090d62 0x1ace24386b30cf6 0x76a43fc5f111e9 0x22ee26484c50742)) (q (w 0x37da43fd01b10fd 0x289c348887f180e 0x2a9e25085af0f52 0x2c160838b870329) (w 0xd2c5828aa71cb9 0x1b34503850f06b2 0x2c9c45d86551146 0x1acc0fe86910cc6))) (q (q (w 0x121c33d84c50982 0x3e676380f88cc7 0x198c33dc5870cf6 0x10d43584663890e) (w 0x1c9c7ec44358c12 0x10d4322830d072a 0x3e0a21ac6c70d8a 0x16bc3d489c90786)) (q (w 0xe5c51e87270662 0x13142508383086a 0x10d41cb827f101e 0x18dc5088de0886b) (w 0x191479f87d28c8b 0x10d626084350caa 0x3e41f981391e7d 0x2d1207cc4350982)))) (q (q (q (w 0x3e431b8a111d8e 0x107c243867b086a 0x18a4237813e81f3 0x16b403188c4886b) (w 0x25141e187611502 0x1b241c18587152a 0x181c1988353185e 0x190c48f86a90d5a)) (q (w 0x18e68f810d1c72 0x23c47a082571675 0x1a142e1894f0d6e 0x347c0868e3900c6) (w 0x423413f86ce80c7 0x2422086c6431676 0x18e20f80f900c6 0x3cc617839705d9))) (q (q (w 0x19d433b8f1f1ce6 0x18c393868520e6 0x18bc7a3435381f2 0x386c1cb8ffc890f) (w 0x34843938dd71dbe 0x18c31b84870b86 0x3d02031c41f01f2 0x3e403187cd06a6)) (q (w 0x19ac2954353883e 0x24475281a4883f 0x19567d48908890f 0x19ee2a481110a4d) (w 0x32aa359c2bf0ca1 0x242c0658d071572 0x1fc51547d38706 0x194417d838d0456))))) (q (q (q (q (w 0x28cc1e28297017a 0x272437686fd0f9e 0x28aa03fc78515a6 0x9ee13d83c705f6) (w 0x69a37ec4c90cbd 0x17fc330480f93a2 0xf1c32585b09147 0x274c3ac879f0d42)) (q (w 0x40a325c7151356 0xc3418848bb8a36 0x23166a282628623 0xb524e8c5db0d51) (w 0x3ee2503c1fb03fa 0xc3c357435786ae 0x1874145430f8d52 0x28cc04e8c04954f))) (q (q (w 0x3e742454b05856a 0x187c3ba811d091e 0x27458282771cde 0x187e56989ab056a) (w 0x3f02589c0f109e9 0xecc73c4b15856a 0x2cc61d38e78965b 0x3a1418c81ef05c1)) (q (w 0x28cc3ac89e31532 0x307c3934b3f856a 0x1d8c2348f289687 0x395c2a6854b2142) (w 0x258455c89d50bd6 0x257c4ad89c31686 0x212c0b486b50d72 0xad458a88310386)))) (q (q (w 0x22544ab8b311216 0x236410489211246 0x25040488619010a 0x22f4596886b013a) (w 0x3b0445e4b6592a6 0x1ccc3a28b3e96d3 0x1ad435c86e1170b 0x20c419c8aa30216)) (w 0x21c04489530376 0x248444a88110c32 0x42e48582b506d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(10,98967590600843),(12,98967590600851),(14,657604719695413264),(18,1188999232510689289),(23,886463599420017561080559157320),(26,72846304000435343800713398),(36,133605495595214),(42,7822338328240803946633),(43,16712081601),(45,3189376807222061793794119817057447900182994961),(49,9187564045424666345550),(52,1425454),(58,1090000867430719627),(63,3735528645998027023593271840337698645522653198),(64,1089985470845526130),(65,1072108970797933207916078424086),(88,75264561553607564885311602),(90,927837191354318991),(91,963870386419859607),(96,16241279006),(99,8966185102140568354862),(100,85765866643483),(101,136905507012792),(104,4908925022702957699346364155969567),(105,86448526675474818955157523),(107,8929201529900201680943),(110,562165413741641321675455296180960576946210),(123,1089992070666625138),(124,9187564034978701901902),(127,1094492921246490777),(132,113647623771502378138214455),(133,306289690972417540617949634775254735044623),(134,1085496717980836013),(137,31132754692872166214721561),(145,118477903405421912725274630),(148,9150666050926625734753),(152,16376553667),(156,9187573055922724569288),(159,1062978719843991756),(160,98968060395688),(163,123160135016604),(166,118761685925911),(170,1616822506151526422),(173,8892393603004246753456),(179,2398342468350616248334),(181,10551947467966604615705),(182,1121529914053107933),(183,7600743172038122463310),(184,128658296324187),(185,711654509138894875),(191,1825580289944514897476308764278790),(195,102265185861787),(196,1013426478418354370),(202,963870386419859479),(203,73148683033795740355092594),(216,1589832797848731696),(217,7084401006900166336668),(218,74962293205222906528284860),(228,1860102650487037974),(231,963876435344416913),(238,80273610948643),(241,282270278373146871828672757766),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,107214464712872),(258,1759395434277835278438929666337553916877439859045746032662),(262,102266997989522),(263,454634856505781752285016908601761049657410),(264,10847144907794660253702),(265,1058472916629209118),(271,819750800968704134),(272,1035923583082487942),(273,128106460790951),(274,1035927981531652230),(275,1042418959786412277015595376687),(278,121510196502728),(281,8782530966338704686193726175043598),(293,9150620989088540336225),(295,10994736881380184383498),(297,129207784300717),(300,972895730301067431),(304,837765199746654346),(305,1053937981860438154),(306,1053944578930204810),(307,1053944579064422538),(313,25942769225122153660684405521167855167062856146970),(314,23878351220449002249248790),(315,1022662088029662530512739385375),(317,435579542540426831678810877030752885948429),(324,1080969473349263407),(325,11142342353119804121105),(334,71335294263840300300902575),(335,8634116679520457720015),(343,4665414777546453007189362027659311),(348,1121528814205796521),(349,1441218405574451217),(352,34155991682691367767949329),(359,1085466478122246234),(360,1085495067438227601),(363,1080969475564880016),(364,299615645646426766220475121711),(368,11289920815357093109778),(374,837769598330101906),(375,1089971177462849682),(376,594269252609454745176567570470),(379,70620146203576469987566333923028500527),(382,1013428126947156118),(383,8560329705972183711912),(385,164715609380834053907656073093647085805590),(391,75264192533143952200892568),(392,136904768463029),(393,1040455772025577647),(400,1085492319867273425),(402,1121529909959033000),(406,9003074067446503940253),(422,1013431426757615810),(423,65288746528713412862705809),(425,1121528812863488078),(427,1121529913448865973),(434,1116998273120780440),(435,1441187618644942865),(452,708176662587380121594640662619),(456,247606446115881701997610811420),(480,1661864000654606384),(484,1121529362552316105),(487,8634116676221453066444),(489,9187577545776375971992),(494,188030850195478),(502,14942313105852063088706),(513,27504833495356164152729614),(514,12027664488512367419398),(515,12027736546106405347334),(516,12027736550504451858438),(522,72846525446946367144100034),(527,12618090908207934758934),(528,1035941177416278150),(529,31131869222130632009891854),(533,891425031574052344718489354278),(538,1062978719844016334),(543,7416487435122425118868),(553,23878351220449002249248793),(554,12175328519691929477130),(556,7822351843989569159307),(559,113263389532298),(560,128656552321162),(561,9187573055922724602068),(565,102266795941942),(574,1085496716772851885),(575,1117025764669620397),(576,26297162157915291007500302),(578,134156593627341),(579,7890565457472276409610088747319311),(593,74962293205220158084759721),(595,529900603209179365515435851790),(596,9150422813659485626426),(604,8966171585844732354754),(606,63173938059685388611739663),(609,72846451614922529348010153),(614,1013426478418247825),(620,1067481219825541326),(621,8265082710607321956496),(625,1090000317205160075),(627,12618090910408166268998),(629,12470512453668838203410),(631,8302003220902327795859),(634,117661972979858),(635,569517102317950776764696772622),(643,55500177449428805461282218508225339406),(644,16617236399593237087901235419493253126),(664,500915750973232424705161973518060919259202),(671,121509860958346),(681,1121515618656944322),(690,1089994814613504030),(698,74961665925842512922214550),(712,16107626608),(714,18777373877036475263501491036311748634),(716,1013431425616593053),(718,8302007725051442905245),(725,72846451650959024357777614),(734,194621209395299),(736,8486466157489234174016),(737,16242229475),(738,1933507),(739,29922832695026112912244742),(750,130305752514731),(751,15571148995),(760,10552375365460568563734),(761,8929282601297477558386),(762,4665484102188652691194403675619342),(763,13282196222757367775272),(764,1067474621950394562),(777,9150670557827942711496),(780,7895918111459421577231),(781,972895727079563411),(783,37726271151365450999930871942200414743789369049119),(791,1121529913650462902),(794,226503757856816),(802,1085496716839944380),(803,1080994218401956011),(805,86744892178375571109584952),(810,9150512907648506642489),(811,1616818657659502606),(817,75264524574545525981036622),(819,222109201236019),(829,12618117929806504124441),(832,13872496542212319518776),(833,1675403390463148084),(857,13577312604387119996945),(863,35365286459710967164330002),(873,9150404799260976144438),(874,14351864145614343323654),(875,8671005660219421343883),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,529900602323420399103912361998),(884,3023169),(885,235851754471504),(886,3547439),(887,1094498417932353582),(890,3318025),(891,3350793),(892,3481873),(893,3514641),(894,1085497266461343889),(895,3318037),(896,1288072926217814033),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(902,3416349),(903,500915584819723041118006952914951292125218),(904,1121530462130905259),(908,936862535436583047),(909,436899197472727065),(910,14499591230488700059682),(911,14647165183078376472610),(912,14794739135668052885538),(913,3187043),(914,3187015),(915,136905506881720),(917,16376242364),(918,3186987),(919,69823436044572409724002442),(922,2398346971951317467174),(924,3481903),(926,34155991687194967395319822),(927,100953275899579284265820174),(928,3186995),(931,114912589373578),(932,2892087),(933,936862535235281035),(936,3547447),(938,1085496716705530001),(939,711649014735487006),(945,4169432579004432842800),(946,3252579),(947,7626485626920758319577906935300162),(948,14647165200672710262850),(949,3579082724901046706193),(950,15052993570294320398402),(951,3252585),(953,3318087),(955,3187019),(958,40047374898444427758836872034806734993),(960,27505977315101317246722062),(961,3514703),(963,3318099),(965,34155069282441684479819793),(966,1089933786348920879),(968,3514711),(970,3383643),(971,1531950),(973,1585329197751664719),(974,1035908187906162790),(978,1585333595798167632),(979,1089951383434608754),(981,1080944184179867760),(982,74960116241692341310070841),(985,31435871780665638680985638),(986,2941263),(987,34156139369264188121284678),(990,2271889873848535090615370251567138),(991,1053922586415644778),(993,1855545175393804336),(994,972895730905047175),(995,12322785372643577421855),(996,193528609906768),(997,3579082725447916797974),(998,15705358563),(1000,82211125134830995513655304),(1001,2709856359218716920478036655261443869976535054),(1002,136355885244595),(1007,10588940058398791647246),(1009,4316799350066922192914),(1011,8855486620552029077654),(1012,113808983597127),(1013,136904768422069),(1016,122408203798455938494070850),(1017,8634044614779057307849),(1018,129757137559723),(1019,1044962121035997319),(1020,36574175471427284195876889),(1024,222109000089699),(1025,8966090515553747280019),(1030,571996610281023758743960379530),(1031,2398328957551734112270),(1041,684627416971264024),(1042,2066283061724846432270),(1056,56823682922941378252439600),(1057,133606502006965),(1063,1771099123350428106766),(1069,1771099123350428106769),(1070,1117024664621293736),(1080,1117015867252736089),(1082,132505111339181),(1086,72846340916443688849703106),(1087,1288131758478581782),(1089,819735405792378934),(1091,837749804301860922),(1093,864771402066083904),(1095,9187564037178396377293),(1096,616566986052672824672853287106),(1097,927821796849270862),(1099,963869287847886934),(1101,80273610948698),(1102,1008886590141939808),(1103,1099011914909532372),(1105,1085494517749383337),(1107,4169450593402942357552),(1109,1089989317391147143),(1111,74962330098708305973674178),(1113,4169450602750334599185),(1114,4169432588351825379376),(1116,1612416774937829414),(1117,995394484165582994),(1119,1121528813870252205),(1120,74962367014719950362837190),(1121,7626800096939443895885715120914528),(1122,8634013089029695045803),(1123,1040450275608486035),(1124,6288141257870824840332470433357874),(1126,297137347494716231541116469282),(1145,8265105217604838694970),(1152,1089975026222776348),(1162,2312420019852856447709170228224006),(1172,1013431426220679362),(1175,1441187618577784849),(1189,15705161806),(1209,58490940754418815382501937172986994779),(1218,8929043853335708835897),(1222,10589421956753596620825),(1228,4908925025725309231941974661800025),(1229,864786793550454801),(1230,1445717609303179343),(1231,1040450275608019079),(1232,121510599205058),(1233,113813011112078),(1234,9187564043225576104141),(1235,70730683856649286686728396),(1236,3383655),(1237,3383583),(1238,176473696845838),(1239,176473696845846),(1240,1400645875545718798),(1241,31435871780638147534438414),(1242,9150621011627119288416),(1243,9150621011629736509529),(1244,69518842983037269615321177),(1245,1121498023584948377),(1246,9150666047626010296409),(1247,1982623),(1248,6420237140058287759494),(1249,1058459725644046478),(1250,1058459725644292241),(1251,68611004897670781668360230),(1252,3547457),(1253,194068164837424),(1254,197366699720752),(1255,2941215),(1256,9187577554025263595719),(1257,3449209),(1258,36574175471422335386845231),(1259,1445722008624889912),(1260,4464634540573453647920),(1261,3088753),(1262,8264979067335235330075),(1263,1094503917638443206),(1264,977399330331181209),(1265,3383599),(1266,4464634536726975152184),(1267,10589421956753663729720),(1268,4464634536726706651192),(1269,31132238202052500923998222),(1270,29319808829440772280672285),(1271,34155733486838173420216342),(1272,34155733468823774910734358),(1273,16644522104),(1274,15201107975181051633720),(1275,12483543070),(1276,3088695),(1277,4169401058206027432006),(1278,3579064711049407315982),(1279,1040449725315334286),(1280,36574286196931022469922886),(1281,16107651184),(1282,15436562534),(1283,1080969475833340078),(1284,4908925025725309231915586382733401),(1285,4464634531777360625712),(1286,3481959),(1287,3579064711049407315990),(1288,15839617219),(1289,193528073035868),(1290,2150183023526277184971203076702218),(1291,972895730972352647),(1292,864795044854562960),(1293,8006841804923690565774),(1294,4464634540573453680696),(1295,954878033860771985),(1296,8892393607403165786257),(1297,12483739702),(1298,136905507045596),(1299,3547423),(1300,15938405764483546472462),(1301,269902968788123804504984715298),(1302,11142297321521979711530),(1303,8966203116540420317386),(1304,136905372786883),(1305,1441214007528063023),(1306,1080949679992873053),(1307,16643981371),(1308,2482463),(1309,132505715466441),(1310,15033909344),(1311,16107044923),(1312,7084369463005371957271),(1313,3431504269261834280974),(1314,105565599260736),(1315,1585329197751664657),(1316,968386083359498375),(1317,1523819),(1318,1288079525166702606),(1319,1499200),(1320,8965991420966902775942),(1321,932354531118497878),(1322,1013423728900579470),(1323,11437526296992653131814),(1324,118211527385238),(1325,3023207),(1326,1116998272919207993),(1327,8892366588004559020166),(1328,1771099123350428139534),(1329,1288059732078305294),(1330,14497112150),(1331,16375980203),(1332,132506923630800),(1333,132506923385002),(1334,1445681871819423758),(1335,1121523865061335224),(1336,1771099121151404851214),(1337,1121523864993988761),(1338,136905506832562),(1339,132506923581642),(1340,2398346971950243561486),(1341,136905037193429),(1342,15839289450),(1343,963850593868234838),(1344,3514721),(1345,2892097),(1346,176478126571600),(1347,3579082725450198777904),(1348,3481935),(1349,24181431311148993462222862),(1350,3449143),(1351,130881457249631660283256854),(1352,707150362641645626),(1353,1040449725382910154),(1354,123709890822338),(1355,3579082729848245289008),(1356,3383607),(1357,36574286156372784414244886),(1358,4464634531777360658488),(1359,8892285520462017511618),(1360,11843201539279130247199),(1361,2398324453952576495638),(1362,1292563332980850710),(1363,91278068836016347458822161),(1364,3449175),(1365,74055598822494788432560322),(1366,3247018808625449877526),(1367,3383639),(1368,1914087023150120998),(1369,10588822942266880737311),(1370,18438295717155610424459286),(1371,72846340956976084891861126),(1372,9150548936445525671993),(1373,9150593984536427307062),(1374,3579064714901121007638),(1375,8486479672687237652682),(1376,3514655),(1377,9150593972441799458873),(1378,14315123807345938333762),(1379,7084265876919165763648),(1380,14430003350),(1381,73148904475798215396540610),(1382,136905506963634),(1383,1094504467595583658),(1384,2398346971951317434382),(1385,3383631),(1386,34155733468823776722804767),(1387,8302030243598126940214),(1388,968388282987126926),(1389,136905507012824),(1390,132505916514461),(1391,1085496717980852429),(1392,132504909906065),(1393,1085494517078286505),(1394,2941271),(1395,62871780463815627174445190),(1396,1035947225669755014),(1397,31133086873890275574669337),(1398,1917114),(1399,1085484072456175761),(1400,8929233021562488823895),(1401,15503745190),(1402,13208413754460270542886),(1403,2398328957551734079502),(1404,118211795427475),(1405,132505111175335),(1406,9150670557827942449320),(1407,132505715417264),(1408,3481969),(1409,9150666051479267909830),(1410,34155069282441685553725471),(1411,129206173802669),(1412,118761685926023),(1413,1040445877024571527),(1414,1121523315305160857),(1415,1035877396009836583),(1416,1035927975893524519),(1417,117661972979867),(1418,34154552728566677006180377),(1419,2028404384168011861222355525255174),(1420,1693488165703065656),(1421,13872496542762679066649),(1422,2398346971951317467150),(1423,936862532081139847),(1424,4464580488031405129753),(1425,1116976274834137143),(1426,1067469673946742978),(1427,1085484072456282306),(1428,13872496542762075086873),(1429,13208332681418425950255),(1430,14362599510),(1431,129207784038539),(1432,14362878038),(1433,36572404372303933834919974),(1434,11806461178466844139537),(1435,111225640025575111036100625),(1436,13872496541113814548536),(1437,132506923581610),(1438,289712427268365146958739079202),(1439,3412419650900346213986612579028314998381527058),(1440,16376365117),(1441,9187573035580014395545),(1442,134156593750236),(1443,7084261359569871495198),(1444,1116999922856960055),(1445,34154552728568326877552662),(1446,2398346976349900914710),(1447,14765433011),(1448,15839494325),(1449,15839232117),(1450,8486322008206566809616),(1451,1085481323139809415),(1452,111229292818681574258958384),(1453,1085497268072218825),(1454,11807033199947460124720),(1455,1693488158186602552),(1456,1612416766616289350),(1457,1085491220020134095),(1458,4340891272128459259032542277976079),(1459,134155184119995),(1460,8301998709604105240591),(1461,7416487435123968778406),(1462,1080959577744744497),(1463,8855301948225745174700),(1464,3023191),(1465,1116998270905163831),(1466,1040445877025054862),(1467,13960339651),(1468,972895730905194646),(1469,1013428127551529110),(1470,8302003220902328230038),(1471,3449191),(1472,1040449725315760270),(1473,118211594215559),(1474,549915248735351240156154146666757688180754),(1475,995413729243439254),(1476,1085485721589465289),(1477,1103501219409232066),(1478,1013429227600052418),(1479,7084401006900703273116),(1480,968387729405624455),(1481,1121520016837673154),(1482,977397681063780546),(1483,71333707672649395509747776),(1484,8154433776310325674119),(1485,13872496542762007986201),(1486,31435871654542306642878486),(1487,136903694032953),(1489,9187577558973267247304),(1490,614091105937163543278098448591),(1491,12618036865563303231567),(1492,1085491219483205826),(1493,1042418959786412277015595376678),(1494,15839469781),(1495,851282596369686674),(1497,133605831188693),(1498,1085495067505270953),(1500,1085486820899700922),(1501,136905573990569),(1502,118211594494102),(1503,6715263390866586460175),(1504,6715398548333900587023),(1505,1089998117913944265),(1506,10551947485560401289245),(1507,1094503917571096746),(1508,133605830647955),(1509,18112759891526742782501742838389424141),(1510,3579082729845963309078),(1511,1288077324264357913),(1512,1094498968359362743),(1513,15704965174),(1514,127007620407462),(1515,1099011915513651410),(1516,2066283061724846407694),(1517,106397794988027802357981198),(1518,9150670554527931408584),(1519,8855450584058294812829),(1520,1090003616613032137),(1522,3579064714900986707990),(1523,2028466291749516073564784185065478),(1524,1013429226861772953),(1526,3579064710499651502097),(1527,2398342472748662759446),(1528,1040449725517127830),(1529,62871780463815627778539664),(1530,129207784562893),(1531,11437373169657520209951),(1532,8929309628392195866825),(1533,3209985700644520189978),(1534,2066283061724846440470),(1535,1121529913650503865),(1537,113813010128967),(1540,3247018815222519611406),(1541,13577312604388730871887),(1542,111225640025577860218232911),(1543,3247018808627060531226),(1544,114363102478471),(1545,1085494518957400233),(1546,1585333595798102089),(1549,73450951463264434129584322),(1550,133605830877365),(1551,1121515617918664857),(1552,65289927304997659861041304),(1553,72846488039968137544212536),(1554,123615100291544634567647238),(1555,8154429266663115866262),(1556,7261706826296608980219839304622159),(1558,1288077325875011598),(1559,134156593365165),(1560,4464580488581832212536),(1561,69521204589670402503540930),(1562,1585329197751697487),(1563,193528609906780),(1564,7896161342680993431751),(1565,111225344855148633803726895),(1566,102264380407942),(1567,8671005660219488985293),(1568,616567590663134072626495529160),(1569,1121520017039089872),(1571,1585329197751697425),(1572,289712427268365160154757873716),(1573,13208413754460270772294),(1574,1058460275534569670),(1575,13097638680886774136866),(1576,1089975025887764626),(1578,1288077325875011610),(1579,130307229155533),(1581,1022419930287661190),(1582,1040455771153162409),(1583,123709823844433),(1584,1121529913046130869),(1585,133606502310101),(1587,851275998628765834),(1588,614085967264501865862003212471),(1589,122407096840658888262115334),(1590,1094498968695120058),(1591,31133086873890276111540250),(1592,132506990280809),(1593,1099008066551611586),(1594,7933054826979316146311),(1595,851278747542053002),(1596,133605831123122),(1597,1040450275608510671),(1598,1288072926217846801),(1600,11806425149669825175577),(1601,819754099772031030),(1602,133604757094517),(1603,1053956675907190982),(1604,129757473317052),(1605,1099010266179010764),(1606,8966198612391372693708),(1607,39881383643388025501506792008601681967),(1608,9187573055923462873301),(1609,1914091971287842864),(1610,1053937981860438159),(1611,72846488431799447537066040),(1612,133605831155925),(1613,129757137608891),(1614,129207381868717),(1615,6973414259194702864440),(1616,3247018815222519644185),(1618,1094503917571219669),(1619,8670924591577570017474),(1620,932356186829086859),(1621,157784281153592),(1622,129207381745837),(1623,134155184070813),(1625,111229477430235300407083097),(1628,12655457293009133510712),(1629,119311374639250),(1630,75264487762129319485833410),(1631,132506923532469),(1632,71032214263210103082074282),(1633,118211594018951),(1634,1062978719844114637),(1636,1085496717376848066),(1637,134155184021661),(1638,1085496717242679497),(1639,136903963140277),(1640,1044962122311000233),(1641,14462706746241732370438),(1642,827042477460455760500823244872),(1643,132506923507913),(1644,14765400237),(1645,972895731106177177),(1646,121509458231453),(1647,1044962120432033961),(1649,1089989871509602502),(1650,1085494518957662409),(1651,121510599155912),(1652,1053956125748215946),(1654,132506990485703),(1655,132506990485680),(1656,1121529913046163637),(1657,175933739245624),(1658,1094504467595583690),(1659,133605831139541),(1660,133605830860978),(1661,454634856302932895936409607748017654521874),(1662,118207567044679),(1664,10551893424772149927961),(1666,194076217974844),(1667,1288079523287638030),(1668,1504313881341321230),(1669,1612416766616059942),(1670,1121515618388508818),(1671,127008761258150),(1672,1067481768171782315),(1676,968388282986668167),(1677,6715299469140554866704),(1678,133605830910133),(1681,7084346957107501006992),(1683,8670987639222433071242),(1684,8892389116998885998786),(1685,235859270705244),(1686,1103514961828012178),(1687,1121528264047395029),(1688,5050921703014810272317844206567598),(1689,7969961822627082592394),(1690,571996609764109550677863374870),(1691,16376365229),(1692,1288059732078313497),(1693,1121529911972421813),(1694,8707921672962181816519),(1695,134156190752941),(1697,1117025214175502509),(1698,114363102224523),(1699,1058470171206344843),(1700,2398346975799809351702),(1702,112736502093620529255030818),(1703,873796744135131270),(1704,8929151952371149299727),(1705,114363102478351),(1706,8855486620551492485288),(1707,1058460275534192779),(1708,8966135548799832473746),(1709,133605092925618),(1710,8486470663288824971407),(1711,1121529913046376658),(1712,8486470663288824971398),(1715,8523413684433464967302),(1717,1040450824827379878),(1718,1040455773166624934),(1719,8523364152535621886146),(1720,69823804979453883109982342),(1721,1099001468609331356),(1722,8855274904080005603375),(1723,11031603344631304355874),(1724,977399330801049742),(1725,70126220865746935122444374),(1726,128107534688406),(1727,1445686270402904102),(1729,127008760782983),(1730,1040450275608436886),(1731,1053960524197863574),(1732,8486511180284925698087),(1733,1121528813870399654),(1736,1040445877024710791),(1738,129207784546474),(1739,510087517066008461280727744538),(1740,238046347968526),(1741,12281397278),(1742,12322888959833724805134),(1745,12617969311018801094687),(1746,3209985700644520189966),(1747,12322934001327489499150),(1748,7600923336362504347663),(1749,1089970077414260850),(1750,837768498281513018),(1751,129207381893308),(1752,1117025764266959021),(1753,1117025764334076084),(1755,73450914551752541345202310),(1756,1094503917571063974),(1757,8486466149785069477952),(1758,1094503917638443174),(1759,1860043827621675046),(1760,121510397894802),(1761,129207784399021),(1762,9150670557278186635437),(1763,1116976276981891161),(1764,8892375602350840627376),(1765,36574175471427282584936465),(1766,1982647),(1767,3579082724901046837265),(1768,132506923630768),(1769,73450730012249808406995078),(1770,8855364996965891448886),(1771,136905507045564),(1772,7600878270131204579382),(1773,1099010266178748588),(1774,36574175493945280184918033),(1775,65289927304997658451706002),(1776,1062964424447901884),(1777,1094498969366208720),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1780,1085494518957547689),(1781,134156593750204),(1782,977397131307974850),(1783,16241639454),(1784,8966135545502237212850),(1786,15704768542),(1787,136905036882101),(1789,8892294512816187121750),(1790,108202698242195238399959087),(1791,1121528812326559913),(1792,1094503917571219657),(1793,7600878300365559554063),(1795,8892344074404938547394),(1796,71636972320921497107923125),(1797,119311038955708),(1798,1008925627905581208),(1799,114912791191690),(1800,614090803558139176332473483398),(1801,1094498966211584147),(1802,8707921672960638042284),(1803,73450951463264431780536494),(1804,9150675058121249792105),(1805,124806650757288),(1806,98967590600871),(1807,8929151952371149840465),(1808,1080992019110305960),(1809,9150548930945954291766),(1810,13872496542763753201720),(1811,123615100178952994481725446),(1813,12618036865013211848726),(1814,1072128615400135867292757213198),(1815,13208413754460270772262),(1816,8486430102296889712670),(1818,1121521114201645228),(1819,98967590625448),(1821,8486430115490425069607),(1822,1288115259294605326),(1824,963853886832238615),(1825,134156257861819),(1830,9150620988537844391975),(1831,1085495067438088337),(1832,12322780866295170981919),(1833,100949106358957323512569887),(1834,11437373169657520111647),(1835,36574175493948579860906031),(1836,15705309280),(1837,36574175471422335386771481),(1839,31133049944370581283749902),(1840,1441214007528095791),(1841,1441187618913443865),(1842,7932973744041330139274),(1844,8265069139324829949967),(1845,2914801762269296582678),(1846,1094503917570834541),(1847,1288072927291629590),(1848,2398328957001978265617),(1851,9150688561780017922200),(1852,14362820694),(1853,1288055334031802385),(1855,16242098262),(1856,1013427573634023448),(1857,2373324208112046637570627813646370),(1858,747805852612901954708832616486),(1859,8523413692131522920614),(1860,1099007516795838658),(1861,1040445877024596103),(1862,963856642188509270),(1863,1855545173246148655),(1864,1121530463808970936),(1865,8744815151213861757070),(1866,1085497267669303441),(1867,129206509478058),(1868,1085496716705767594),(1869,936862535571259531),(1870,13577312602188029632529),(1871,1094498968627724434),(1872,963876433397809238),(1873,75264598474125007858049218),(1874,117570471175457090184601610),(1875,1085496718316142761),(1876,1085474174636761245),(1877,11843656434180394975280),(1878,8855473083357954695207),(1879,72544035498842526474166311),(1880,2398346975798534291481),(1881,8302025743848804311234),(1882,9187523495984113320089),(1884,132506923532405),(1885,136905506914492),(1886,36574175471427284128694297),(1887,8892326058356624605360),(1889,113643491624268673533354039),(1890,1085497816552898754),(1892,1121529913650503862),(1893,75264155630643103404998742),(1894,1360184397399375886),(1895,122406174417886809864421391),(1896,133605428469948),(1897,132506923434160),(1898,74055672636498179599646886),(1899,71032915271017248799187138),(1900,1085495068646301872),(1902,129206173704365),(1903,15839207605),(1904,6752197464743073595478),(1905,9187573030082053603485),(1906,1094503917570941109),(1907,113652751966364216383176756),(1909,9187559541273404022956),(1911,11142189240628413808657),(1912,1441218405574606903),(1913,9150404801458388541468),(1914,1085494517682217105),(1915,1734183115005848895502),(1916,1771099121151404851217),(1917,75264229273503114548084790),(1918,14955153735230604675867090717352615951),(1920,2398346971400487747601),(1921,108202661326189092844003375),(1922,1950120765420929071),(1923,9187573052623585460403),(1924,9187577539179641766041),(1926,9187527987483609186358),(1927,3579078226246335963158),(1928,1002758937318736161087940681743),(1929,1116946039942357079),(1930,3210026235790281293849),(1931,75264635291046463315312792),(1932,34155364430346315352104985),(1934,10551929466763308425241),(1935,136903694655641),(1936,1982698),(1937,16241918016),(1938,1121523313022820406),(1941,8670987644721400709314),(1943,129206375235754),(1944,136126905203972540194504757103782497804303),(1945,1445717610041507888),(1946,15705227350),(1948,596758433196515690610768224312),(1955,16242032718),(1958,15705047104),(1959,2914878330610391531537),(1960,132506923171921),(1961,9150404794861318774800),(1962,96723215973965195295293487),(1963,1292595222710714416),(1964,56823682922940828496625711),(1965,7600923328665922953231),(1966,34156139337732942140547119),(1969,10552402388156032434190),(1970,1080949679992332315),(1973,247606446115881701447854997532),(1974,130881457393760044109258766),(1975,1292663392767180848),(1976,16108044400),(1977,123314123386407213708361757),(1978,15704752156),(1979,1441187618644992029),(1980,1916995),(1982,12483428368),(1983,31435871654537908059422734),(1984,4316911943906366947368),(1985,12886425664),(1986,8892389113697934983342),(1987,1085497268139008167),(1989,963870381855465495),(1990,26296534905579585715617823),(1991,2028401911008532970001525452849180),(1992,7711175922554062979094),(1994,86871888846983),(1995,134702188298408),(1996,6863008500583537827867),(1999,73450545544810724404510870),(2002,1612413468081176614),(2003,1116942189973676087),(2005,1094498968694874259),(2006,1121530463137374361),(2007,111230326070529735120338992),(2009,129205704016046),(2010,8523413675636834746439),(2013,98967926169768),(2014,128105185681579),(2016,2398324453952576544793),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,3579078221848289452046),(2020,16644915320),(2021,15705358438),(2022,1094492369276207272),(2023,7600896314764337471503),(2025,8929043849485605920791),(2026,75264635291042613279785112),(2027,12483493912),(2028,1982650),(2029,16241590296),(2030,98967590600794),(2031,15704719384),(2032,8855473044873370263623),(2033,9150512885652569923662),(2034,12987588777571517210712),(2035,102266662387880),(2036,9150422813660022513722),(2037,1094503917571096749),(2038,1288055334031769617),(2039,86446092020557445413068826),(2040,927820694115704847),(2041,75264487744115471537578184),(2042,7083986621301373788185),(2044,616567590146598210915469172888),(2045,8892389113697733558444),(2046,13825949774),(2047,10552375358860546007062),(2048,8929151952371149709393),(2049,9039994594235594236111),(2050,1040450275608486038),(2051,1058470170803527819),(2052,14497276099),(2053,596758434229898198144056254608),(2054,977397681265098894),(2055,8523373161384681005198),(2056,574469468045031985667445899400),(2057,72846414748457629229113520),(2058,837701418608730139),(2059,837755296490446875),(2060,106115355615256),(2061,1288115259294605334),(2062,8855401009271242760281),(2063,1058460275534078091),(2064,9150512881256066572303),(2065,130304208887976),(2066,648580475258617937),(2067,8560262142083443261511),(2070,86447125038232174110588975),(2071,8634040080387332194393),(2072,36574286196933771584536624),(2073,8486466127797655748697),(2074,1771099123350428139537),(2076,9150666047630171045977),(2077,9150593984536695742522),(2078,13208765039629923311714),(2079,4169256925423617753102),(2080,8671005660219421368459),(2081,864775250825969692),(2082,1089957431218159640),(2083,837753101695328313),(2084,69823436044572409723961478),(2085,62870636635067122243977356),(2086,74962293182695013323702466),(2087,74962330125735402235445422),(2088,8892389096102862864518),(2089,74962293200719307437891782),(2090,86321931173904),(2091,13577312604388730609711),(2092,8966158070098450620623),(2094,4169432579004432842769),(2097,71633319433196003417063471),(2098,8302030246898340257986),(2099,7674777882052298899627),(2100,1121529912374796439),(2102,5030631862747612108302154076405898),(2103,132506923376816),(2104,596758433233301073673889185817),(2107,911196412064095052748571549750),(2108,972895731106586825),(2109,1080980472493310064),(2110,133603750527158),(2111,8670843515787013144710),(2112,1085496717980844236),(2114,118761685377159),(2115,9187573055923462799541),(2117,9150670554528803823816),(2118,1085496717645291693),(2120,71335294236807155785498762),(2122,44131105699797614385815567),(2123,1080977166776877137),(2125,968386083560824967),(2127,1916987),(2128,2066283055127776673814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc4358b151d01 0x25545b4890b0216 0x23641048e7916ca 0x594752410b917a) (w 0x225443585f5034e 0x6e45b2c8d91242 0x70c425838d0dba 0xccc39d88311582)) (q (w 0xa5c5688339066e 0x255c48582b5207e 0x236410485cf112a 0x42c59881b9917a) (w 0x2e8621b804a96d3 0x12dc3e8873d046e 0xadc14b873b0df6 0x7c4199903e9763))) (q (q (w 0x242c568892f071a 0x278c3ac889512ae 0x2ec475082b7052e 0x2d940b286f10dc2) (w 0x3fbc06c8921112a 0x82414b873b1582 0x17d4087811d032a 0x2da440882b70216)) (q (w 0x21ac46c85cf117a 0x16c25b8e8c96cb 0x714485903f15a2 0x17d40ca8b651096) (w 0x248444a895710d6 0x1cec56086fb0b9e 0x2da440882b7052e 0x42c45e88d90412)))) (q (q (q (w 0x32040e0890a80b7 0x22f40e0c1bb1062 0x2ec437b876c8beb 0x8c21b81490a02) (w 0x1f44523873d0b5e 0x17d44aa84b70f86 0x2a0437d892112ae 0xa5c4f187590e76)) (q (w 0x22f41048811056e 0x10dc2808bca8047 0x19442d780bd046e 0x1f0c3e88a470e7a) (w 0x1cec54086fb096e 0xadc14b89e30f9e 0x5240e089548293 0x8c18e831f05e6))) (q (q (w 0x278c546875900b6 0x204415b82970e6e 0x255c104810b16d2 0x22f446c8921112a) (w 0xce45a188308047 0x242c46c89231572 0x42e683884a80b7 0x1d640ca89ab0386)) (q (w 0x3b2455c8a3315ee 0x25644a986b912b6 0xad4596886b0046 0x52645e8b311216) (w 0x13e421684691589 0xfec3b186a10c9e 0x8042f08d0f0bd2 0x3b3c3998745167e))))) (q (q (q (q (w 0x5a40d28487022e 0x1d744e987591356 0x1ae4519875f1602 0x343c6f841c1856a) (w 0x2c545a5820105b6 0x212c0e18831032a 0x3b244e189610382 0x255c35c895b0b7e)) (q (w 0x23644908923112a 0x39e4011895906d2 0x2744a080850cca 0x22f4596886b0292) (w 0x227a11bcb311216 0x32c1fc8a1b0bb6 0x2ae402d87270d0a 0x2744a08953046e))) (q (q (w 0x22f44918149010a 0x2cb4435802312b2 0x2bda02dce7f1662 0x236441881950672) (w 0x39b4327414990d6 0x178414585e90492 0x40fc3ac820113c6 0x3b244b08ab9166a)) (q (w 0x254c35c895b0b7e 0x2044011895911b2 0x16c30c82330fb2 0x2484596886b12ae) (w 0x22f448582b5112a 0x1f42011ce7f1662 0x2fa02dca47004a 0x9629e802518be)))) (q (q (q (w 0x576250815d0b71 0x8de3298ba1017d 0x5742cf810b12a5 0x1bc402d8955046e) (w 0x47408782031d4a 0xa2c0a4903f00ca 0x21ac30c8fef1ce2 0xad446c8921112a)) (q (w 0x2c043ac89e31356 0x1d84540875f0df2 0x22f401183311466 0x16e73c83b31022) (w 0x72c425816b12a5 0x74443588d91062 0xcc451987591356 0x2cb402d88bd0046))) (q (q (w 0x1ad435c8b848217 0xc7408b89531d9e 0x248444a82090372 0xef473c836911b2) (w 0xcc451987591532 0x25820a4c8bd0046 0x16fc76489c30382 0x30d44ad80851282)) (q (w 0x163435c8d0712be 0x248c44a89570d6a 0x26ac1b488d91242 0x28cc3b08a810eb2) (w 0x256445e80230662 0x2cb443589550292 0x70c425810b1cf2 0x3b2a085c95300b6)))))) (q (q (q (q (q (w 0xd944a986b50d72 0x21ac0a489590216 0x8c1de805b165a 0x8c1d3890a8047) (w 0x8e73c83b11cf2 0x372202dc1fd1dd5 0x42e54a85970bfa 0x1ac20a4c2310f79)) (q (w 0x14542b8415d983e 0xaac2f489d88373 0x3cd20e0c65f0cb6 0x18dc79a42379ba2) (w 0x389a2fac6cb086f 0x17f60d381a9023a 0x20444aa8a851669 0x161c2508aef1752))) (q (q (w 0x1bc649186cf0382 0x18240654437886e 0x8c4ae83311572 0x1bc237bcb311cfe) (w 0x19fc34589611572 0xe5c3218c2f1bae 0x39fc011895d11b2 0xec445e8b311216)) (q (w 0x2ae421b46f19cf2 0x19fc342868b12c2 0x39fc011895d11b2 0xec445e8b311216) (w 0x143c58944379cf2 0x257421b85f48e8b 0x2bfc76244378046 0x19e411f850d0cba)))) (q (q (q (w 0x1a1430480cb15b6 0x1db611f82368beb 0x37ec30c87d312a5 0x8c4ae876d046e) (w 0x22f41d9886b1cfe 0x225c1cc884b0762 0x10dc3788e79072a 0x89c4ac42379662)) (q (w 0x258411b85e90bfe 0x1bdc1e1875d0bea 0xe0c1ca8377112e 0xec445e86f1086e) (w 0x23644918b311216 0x39e473f802312ba 0x1d642dd8dbe8047 0x16fc21c8df0844f))) (q (q (w 0x41dc468423793be 0x186631b86ce886f 0x3a1419b81e11aed 0x1bc610483c7145a) (w 0x1bde4748b3911c1 0x14941f584e519f5 0x1aec5698aaf01ba 0x10042d8879f0d7a)) (q (w 0x29740ca8af681bb 0x127421d8ce687d7 0x60c3d544e58936 0x26bc1e1476d8302) (w 0x14a47c5886c8f7b 0xcec47544e789ce 0x5f447f47c39206 0xcec51947d192d6))))) (q (q (q (q (w 0x1f4e4738919132e 0x20460fc864315f9 0x18a418c2b50525 0x110426f40639992) (w 0x262470c802e9097 0x150c4c785bd1412 0x152c56287250e46 0x12cc21689811272)) (q (w 0x12844cb84ad129e 0xa043128264805f 0x13aa132c2a91a8a 0x13ae294852b09f6) (w 0x239a27dc6391121 0x26fc43c81211b9a 0x6a4060472392be 0x14a41fe8a1b010a))) (q (q (w 0x24ec4d58aaf0e46 0x2822391c95f0a7a 0x21ae2d785ad0942 0x1792374c6e91875) (w 0x34243164891843e 0x3d3c3ac824915a6 0x1b3c1c18e61112b 0x1b3c13f862a912f)) (q (w 0x23664ff895e917b 0x992491c1c315e1 0x1bf424d849d0446 0xed416380a71c9e) (w 0x48446c42238992 0x9743184265820e 0x24ec565425d88ba 0x29841b78b1c91b3)))) (q (q (q (w 0x25564d683c49283 0x2744a0836d06ea 0x12dc7ab81a692af 0xad44ab49598116) (w 0x1ba63748e6092af 0x2b9a4aecd2d0701 0x170c04f8bd5081a 0x253c22e90071346)) (q (w 0x18cc31b89931eba 0x34b40fd86cb043e 0x167c1c0897705de 0x138c12f858719ba) (w 0x26fc1d789191e42 0x60c1d888cb074e 0x4c005893b0732 0x13c0af44e39fb2))) (q (q (w 0x3b4c1208a689233 0x2c0415a8652929f 0x36ac35a8fdc92c3 0x21b47c5885a931f) (w 0x40045ed49af9026 0x1ea24ecc6b51e8e 0x27415a8c350466 0xebc4c281c09437)) (q (w 0x37dc36589970cfe 0x3b4c1658dab072a 0x1ea44ec8973129e 0x3f643c682330f0a) (w 0x1ad44c089391152 0x3c8431b8f47013a 0x26161d38f2292e7 0x369a4b9cfd912e6))))))) (q (q (q (q (q (q (w 0x289c56981a70b06 0x264c61a87a90f3e 0x3d1c04e86b512e6 0x27661d788e692e7) (w 0x13fc07d8ab99902 0x19c02e8585031e 0x1cb437f824f000a 0x9b411586dd03e2)) (q (w 0x1d641e283c70716 0x1c4c4d587990e1a 0xda46838233052e 0x22a479086171fb2) (w 0x5a43c689811272 0x276207dc6b510aa 0x20740e88fdb1f82 0x1e347ec808b0522))) (q (q (w 0x341c51c80fa831f 0x21542c38993031e 0x2cea07dc6b50b3e 0x2a542cb8d2917c2) (w 0x2dd44c4418f9276 0x13fe14a8a2d010a 0x43c58a82910351 0x62427f89bf1bde)) (q (w 0x1d644f189ab0f1a 0x34a44c988e71902 0xa46790893b07ee 0x13fe04e85651aa1) (w 0x2b2e19c810f15ed 0x3ec245858314c1 0x2fa40e885b91c3e 0x8cc3c28acb107a)))) (q (q (q (w 0x264c27f89bf1bde 0x22a479083f517f2 0x1e3449d89811272 0x37ba27fc6b51e8e) (w 0x1d644df89ab02d6 0x15b44c98fdb1902 0x21541fd88af111e 0x2a542dc80f701ae)) (q (w 0x1ad449d8f2109fe 0xfec1c18dae82d7 0x3c843c680d7078a 0x18f45c544ff9276) (w 0xbda447cc9b16ce 0x21e44c981bf1c3e 0x263c7ed8f1d129e 0x18f4667856d1356))) (q (q (w 0xfec45787590ebe 0x223c79180d709fe 0x32b42dc85f312be 0x24ec7908fd9152a) (w 0xa440b542f79e8e 0x25b47ec83af11ce 0x5ae2b58fdb088e 0x5ac27fc3b11195)) (q (w 0x100c42a416b9fb2 0x21540b490348807 0x3c8c0e38def0f1a 0x96c03481d30376) (w 0x25b47908fd90492 0x9ea2b5c1d1103a 0x2a2c05e8651089e 0x3d3c4c088a91c3e))))) (q (q (q (q (w 0x1d6439d86fb103a 0x354414a89e30f9e 0x354403f848a817b 0x387c40e89811152) (w 0x3f64316844d09fe 0x9ee7a38f210c2e 0x40b22f9c3b11fb1 0x17cc03486fb8376)) (q (w 0x18cc32887d9144e 0x167c42a8f2304f6 0x223e0e889931c3e 0x2c2465c0fb2069) (w 0xbdc1fd88af08ae 0x24ec790816b01ae 0x5a407d8a608163 0x278c1a2863481f7))) (q (q (w 0x21e205ec295017a 0x348c769416b8766 0xa420c7c18f129e 0x12747ed843d075e) (w 0x27440e8f4703a2 0x5a407d88cb010a 0x2a543c6896d1fb2 0x16e42cf88551276)) (q (w 0x3ee79180c10162 0xcc41a486af132d 0x19443ec89c91466 0x2f4124827b0c66) (w 0x1e344b68f210c2e 0x223a05ecd511e8e 0x110c05e883d0ad6 0x268442a84cd0312)))) (q (q (q (w 0x24ec2cf8597152a 0x12844c98f230f1a 0x289c37d427b81f6 0x18cc32887d9038e) (w 0x74440e8d51112e 0x12844c9878d1e42 0x2b2c47342919e8e 0x21540db83af1bde)) (q (w 0x110c2698d51017a 0x12843c68fd90882 0x137431e8896817b 0x264c790881d1aa2) (w 0x141a17bcf470942 0x22a404e82330f0a 0xbdc2b289811272 0x3d1c1488fdb017a))) (q (q (w 0x2f625089930f1a 0xebc7808fd31cfd 0x1b2470c83832006 0x19443198a7b1912) (w 0x22c11987d90ca6 0x35c40e89bf1bde 0x9ec05e8189098e 0x3f644c980fb0942)) (q (w 0x24ec4c089391152 0xf1205ecf230f1a 0x20746a88383112a 0x131426b86451e8e) (w 0x18dc3c684a109a2 0x28840c740d79e42 0x2c42dc8a9511b2 0x3c8c05e863701ae)))))) (q (q (q (q (q (w 0x2c6146893b1e42 0x2c405ec3a71fb1 0x2762058cfd909fe 0xcec59940d78672) (w 0x12842c68a8681f7 0xe0c1cc894f10aa 0x18dc65686cf1b56 0x25dc4b68f211fb2)) (q (w 0x17cc034878d0162 0x18dc3288992831f 0xe0c367827b8c66 0x1e8c4e48b01078a) (w 0x1e3479085af0f52 0x25b42f980690b1a 0x20f2148c0b112ee 0x32043e983311d6a))) (q (q (w 0x239c1de893b078e 0x1b742f7898885ef 0x694042848704ca 0xbdc3ac89ab1a0e) (w 0x260449c88a90bd2 0xe341c588e702d2 0x214132898885ef 0x289c11986f1034a)) (q (w 0x193c3ec89c90dda 0xda41c5838d05ee 0x260449c88a90c2e 0x16344b981690f1a) (w 0x239c058897712da 0x264c3198fd9075e 0x2b12132cf210c6e 0x341c0c884870a0a)))) (q (q (q (w 0x1d643ad89ab0e1a 0x12d41328e61152e 0x3c8431b89930966 0x1e344c089391152) (w 0x5a405889770b1a 0x3f641d788e712da 0x170c4cc8a968323 0x2d4431583831b56)) (q (w 0x3f6465681910d9e 0x16344b98e970f1a 0x2c44bb80c112da 0x128479085f300d2) (w 0x10644af41918522 0x16140428523093a 0x26ac3ca81a7034a 0x257a132cc11089a))) (q (q (w 0x127440e84191246 0xa5a148c0850116 0x1c5c1c887390456 0xa4453081a704da) (w 0x9943ac83c705f6 0x26044548fd906d2 0x25b44b988550f1a 0xff455680b112ee)) (q (w 0x257c24e81610242 0x34b450b80a30702 0x25b44b983990f4e 0x215427180b112ee) (w 0x8ae7ec83af11ce 0x257c0e1871b1fb5 0xe046a780f30a6e 0x2074115800d0302))))) (q (q (q (q (w 0x1b3431b8993096e 0x24ec79084a10d9e 0x3dc2718fd90732 0x3044b685f300d2) (w 0x64442a80b112ee 0x60613d8f2081ef 0x16bc3d18b010d9e 0x17cc034878d01ee)) (q (w 0x21541cc80b112ee 0x411207bcfd90322 0x20740d285b10296 0x21044ac8a271502) (w 0x6044c987d90fae 0x3c8436786330c6e 0x3042f980690f1a 0x21541cc80b112ee))) (q (q (w 0x1b520a5cfd90322 0x69c0698091012e 0x1d643ae89ab0e0a 0x70c7ed80d71572) (w 0x12dc25a881d158a 0x3c8436786371326 0x1a44c089391152 0x2c44bb80c10be6)) (q (w 0x16a406bcfd90732 0x15f42c585890296 0x2154058897712da 0xf244af414b8322) (w 0x1a3c0e183fb15e2 0x264c25b802f103a 0x16bc36786cd0c6e 0x1d643b089a91502)))) (q (q (q (w 0x3dc74b83c5152e 0x21541cc814b12e6 0x3c8430b8fd90322 0x1a43c6896d1276) (w 0x2c44bb80c10be6 0x8940628b6a81ef 0x304424d849907f6 0x1b3431e86250d1e)) (q (w 0x20f41c189bb0d9e 0x26241048b150e6a 0xebc6d588e71332 0x1a43c6893b199e) (w 0x3f6407b82570492 0x3042f98f211326 0x1f4a0a5c0b112ee 0x257c4e48d190252))) (q (q (w 0xbc2a18a090f76 0xef430b814b132e 0x12dc40e84a100d2 0x264c2568f471e42) (w 0x4a605889770be6 0x8cc36780851d25 0x16b454b87a90706 0x163406b88548297)) (q (w 0x4a40a5857d0b12 0x264c25984ad1e8e 0x260449c88a91e42 0x17cc034878d12da) (w 0x3dc05889770182 0x32fc0c740d78942 0x35e06b81299e42 0x6042c689010d9d)))))))) (q (q (q (q (q (q (q (w 0x3f643d487d90b5e 0x17cc034878d12da 0x52e06b80b112ee 0xd3c2a1812d1dc1) (w 0x16c46d589970fa6 0x2a04349868f0a3a 0x1f5c41e8197143e 0x18940c08ab90936)) (q (w 0x3d1c36786cd0c7a 0x21404e8383103a 0x1bb411983c50516 0x264c06b814b1392) (w 0x92412f82570252 0x1a43c680c101ee 0x3c847ec83bd0be6 0x24ec4c089391152))) (q (q (w 0x3f644c280b112ee 0x3c8c3c684fe8183 0x60206bcfd9017a 0x25dc2d787a31602) (w 0x35c06085870162 0x37bc068840281ef 0x207424d8085014a 0x3d1c07b84a1096e)) (q (w 0x18dc31289931eba 0x25b47908fd90c66 0x3042c380b112ee 0x296124806901ae) (w 0x37842388d5314c1 0x21540a385a502d2 0x3c847ec897301a2 0x2c44bb896d1276)))) (q (q (q (w 0x92403480d70b0e 0x5ac06086cb0a32 0x3c8c052c0a51fb2 0x3f641d880d1817a) (w 0x4b61d787d28253 0x3b4c4c98bbb005d 0x26a454085af0942 0x2a5c3ac87610a7a)) (q (w 0x3c8c0a5cdab078a 0xe0c1c983950d8a 0x25dc30b82570252 0x30406b85870162) (w 0x52a094cfd91e42 0x3f641c183970d8a 0x2c44bb8f210c2e 0x52e06b80c10b0e))) (q (q (w 0x154c61b87230f3d 0x6062c3893b0a2a 0x170c20686050895 0x146431583fb00aa) (w 0x24ec0c08bbb0d82 0x3a5c06080b112ee 0xbc2d640559e42 0x1d643b089a91502)) (q (w 0x3d1c02a812d005f 0x36ac25b84ad103a 0x128476980811326 0x161c05889770c2e) (w 0x3c8406083b100d2 0x2061de81291fb2 0x194c13c82350721 0x62c83789930ca2))))) (q (q (q (q (w 0xf1c2d283fb05f6 0x2c042388519078a 0x1e8c31686cb1392 0x2042d780f70f52) (w 0x3f641b48f210296 0x25dc49d89811152 0x35c06085870162 0x37dc09640818252)) (q (w 0x25dc07b8eab0297 0xec403480d70162 0x3c2207bcfd9072a 0x1f4c198883d0d82) (w 0x24ec1e38ab90296 0xec41d7806901ae 0x3d1c74b8fd90182 0xef404080f7095a))) (q (q (w 0x4a479080b112ee 0x193c2f486a88253 0x1a446fb8c370c66 0x1d840178b011502) (w 0x185c07b81290ebe 0x161c05889771e42 0x2041de80d70182 0x41bc32240f79fb2)) (q (w 0x3dc4c981299da6 0x3c847ec8081072a 0x3f62040cfd9130a 0x34ac4a740f7930a) (w 0xe541e28e370ec2 0x25dc7ec80d10706 0x35c06085870162 0x272a068cf2101ee)))) (q (q (q (w 0x265c473886b0676 0x25cc24180f9075e 0x2c44bb896d1fb2 0x3dc1de80d70b0e) (w 0x332459d85c300d2 0x30431b862d08e2 0x3440b58f211276 0x11346e740d19fb2)) (q (w 0x423476e881d00c6 0x3441cb82cb08fe 0x25dc49d8f211fb2 0x20406085870162) (w 0x34603480f7077a 0x18042068e8b1121 0x287c1d7862b0b86 0xfec1d98def12e6))) (q (q (w 0x1b2c316851908e2 0xe5c12b8db10c7e 0x24ec7908fd903f2 0x161c058897712da) (w 0x34416b80690182 0x52e04080f7077a 0x25cc02a89a10d5d 0x2c44bb896d1276)) (q (w 0xb5c03480c10b0e 0xb54052824116de 0x2041de80d10296 0x1567ec816b01ee) (w 0x1b1454b853d0d61 0x2c44bb80550706 0x2dbc06b80c10b0e 0x3440a582d50482)))))) (q (q (q (q (q (w 0x15604080f7077a 0x4b43b0802f0dd5 0x1a4068899300aa 0x25dc79086171fb2) (w 0xef406085870162 0xbe7ec83b101ee 0x156361815d1f5d 0x3f641ca8397131d)) (q (w 0x8ec191821e8103 0x17942e140a58076 0x1a9c29f84970c56 0x18fc36786cb0c5a) (w 0x2044c7836304ae 0x2c605e8f211fb2 0xb646d28d7b12cd 0xd7c4b78db30c66))) (q (q (w 0x37bc05c88251fb6 0x1a47ec83b306ee 0xb6c05e8f23010a 0x25ac00688db0662) (w 0x2c411f82431ba2 0x17cc05282ef0026 0xbc35a8f21060a 0x3e2c5f88966814b)) (q (w 0x236c81f8bd90412 0x17cc0348def0172 0x1ad405e8f23010a 0x37444b540b1805e) (w 0x3f641d780a48183 0x29e418b8ad0814b 0x204c523896281a3 0x35ca06bc1c3038e)))) (q (q (q (w 0x35c5a785150b66 0x3f6c3d4815f0a7a 0x24944b28acb0466 0x236c05280851132) (w 0x31446f7802f0d6a 0x373417783091a5a 0x3c8c15a80310072 0xc62f98069017a)) (q (w 0x254a06bc3391049 0x17946d2843f184e 0x2cbc4b785c30676 0x1f6432785e90d56) (w 0xc4119889b043e 0x22644928965124e 0x37bc06b8fdb014a 0x7ec04282db11b6))) (q (q (w 0x37ac4b582b50612 0x2f4791802f0d6a 0xbbc5a785f300d2 0x34b4365863d0c66) (w 0xc67908dcd18a2 0x1ab44b7833b17b1 0x41c01c814313c2 0x3c84365863d0062)) (q (w 0x35c7ed80a5124e 0xbc35a88db1bde 0x21405e8f2305b6 0xc66e68d2d18a2) (w 0x2c2061c0c302bd 0x307c4b5896f0676 0x2e474b80c31992 0x3cc07580e50166))))) (q (q (q (q (w 0x3f6c018800d0026 0x249c7908def01ae 0x2f479180850be6 0x373446d80a505b6) (w 0x3f641d9802f0d6a 0x41fa018cfd906fe 0x41c7c583811156 0x3c84530884f02c2)) (q (w 0xebc01786b5124e 0x17cc03480850062 0x3e3c53c40a59fb2 0xe44558f8b15ee) (w 0x22644b2818b1522 0x1bc0c288db010a 0xebc05282490702 0x1ad47ec8369014b))) (q (q (w 0xad46f78031005e 0x17cc03480bd1e46 0x39625284548163 0x2a4c2048f47091e) (w 0x193c03984a1085e 0x9bc4b3889b0ca2 0x93c09082091156 0xebc39988db1f16)) (q (w 0x389c37087750ef6 0x26ac0d380d900ca 0x21343ac8107005a 0x398453c8ad1163a) (w 0x1f6405883830732 0xda415a82330f0a 0x259479086171fb2 0xbc35a8899124a)))) (q (q (q (w 0x3c8c04285f300d2 0x1d1a016cdef017a 0xaac75340b180e6 0x18a412485c3163a) (w 0x2044a780b10c5a 0x2142f980690706 0x3c8431b80bd1e46 0x2bbc59380b481b3)) (q (w 0x3b4c15580a481ef 0x1b3c6f5851901ee 0x249c7ec836901b2 0xc405e8f230be6) (w 0xb44b586371bde 0xb6790802f0d6a 0x2cc31b80c50df9 0xb400680130172))) (q (q (w 0x3a5a052cf210be6 0x231c14a89e10492 0x8243ac896713c6 0x2bdc81f8a331f16) (w 0x4c05c89271e42 0x2b2c7ed802d001a 0x25ac15a8def11b6 0x1a401786b5014a)) (q (w 0x2f479180850be6 0x3e2c2b080c281b3 0x158430d40f7820e 0x3de0838f8b01ee) (w 0x38c0748c1f0185 0x213c12483811d2e 0x25bc068838301ee 0x2b2c198833b1fb6))))))) (q (q (q (q (q (q (w 0x3f641d788db01b2 0xc404289271e42 0x4c05c80b31bde 0x25ac15a802d001a) (w 0x3c8c01786b5014a 0xecc2f98069017a 0x19444b5402d9fb2 0x113431686330c6e)) (q (w 0xbc35a8f210916 0x2966e38bcc8063 0x702061c5eb1739 0x37dc4b780d98676) (w 0x3de0e88fda81c7 0x189c2068de10935 0x3d1c2f085e50c46 0xa54516809d12ce))) (q (q (w 0xbc35a89271e42 0x37bc01685f300d2 0x36ba096c249137e 0x14f460f85ad0b0e) (w 0x25bc0e886af12c6 0xf1c640833b1fb6 0xbc35a89271e42 0x2f479185f300d2)) (q (w 0x278c3ac873b1502 0x1a3c5ca86ae8297 0x17844b3416b8d56 0xcec31986211cae) (w 0x12740b5896f1b66 0x5ae4938e970936 0x8cc3c287d90061 0x24944b2809d095a)))) (q (q (q (w 0x1a401786b51132 0x3c8c4df8def0be6 0x3340b54181817a 0x1a479081811e8e) (w 0x4b45038f23005a 0x25ac16b8b6f0296 0x90411c802f0d6a 0xaac05e85f305aa)) (q (w 0x3d1c263816a819b 0x7447ed8acb013a 0x52c09680cd12c6 0x2dbc16a82410472) (w 0x37bc01680691e42 0x25ac4df82ab1e46 0xb5c503802f0d6a 0x2dd2066c5f3017a))) (q (q (w 0x1d44ae412d943e 0xfec096853f0026 0x18ac28c84710b86 0x18fc66c8edd0d96) (w 0x3f6416b80cd04ae 0xb42f989271e42 0xbc35a88db017a 0xb3c57780e280eb)) (q (w 0x42341fd40cd924e 0x38e4a78bf905a6 0x12845d485af12c5 0x27411987a901c6) (w 0x25944938f211e8e 0xbc35a8899124a 0x26fc6f785f300d2 0x161c15580bd1e46))))) (q (q (q (q (w 0x12742ed85c281c7 0x38c5938a692016 0x37ac28c867f019a 0x3f6403a86370d9e) (w 0x3c8c01689271e42 0xbc35a88db017a 0x122c2488f4680eb 0x170c226808b0bca)) (q (w 0x2cec31688130942 0x3c8431b82cf129e 0x17cc034802f0d6a 0x8e412089bf1bde) (w 0x1dec0338454819b 0x9dc72884a5160a 0x25ac0728e5081c7 0xc42f280cd07fa))) (q (q (w 0x824124806512ce 0x2b4458e81a70ef6 0x3c8430b809d04ee 0x17cc0348899124a) (w 0x9041ca88db1bde 0x2b4c4d580810472 0xf143af8b010eb2 0x26fc01786b51fb2)) (q (w 0x3c8c03a83830556 0x29cc7c540cd817a 0x19a4319831f1f5e 0x92459d862b1fb6) (w 0x28b42e18fc10bb2 0x17cc03485cf0412 0x90411f88db1bde 0x26a454c89e30102)))) (q (q (q (w 0xf143af8b010eb2 0xaac4df802f0d6a 0x2f479180750706 0x2c344b740e59e42) (w 0x3c545fb8fdb0676 0x139c295853d0cd6 0x259c52984170242 0x236c6f783fd01ca)) (q (w 0x1d645578a990102 0x26fc01786b5078a 0x3c8c03a83830556 0x3960668f47017a) (w 0x2cec315863300a9 0x3f041248fdb1d2e 0x170c4b38209145a 0x3347a380e50bca))) (q (q (w 0x1d643af89e31602 0x8fc1208239078a 0xaac03a83830102 0x17cc03489271e42) (w 0x2f479189bf1bde 0x15601786b511b6 0x1447c58ef91025 0x1461af824714e6)) (q (w 0x7c413487eb1fb9 0xccc19b82df1d9e 0x3e2c72a8a71063e 0x24944b28a7312a6) (w 0xd6435a88db1132 0x1d66e186b51fba 0x37dc348863d02b9 0x170c03a40cd86b2)))))) (q (q (q (q (q (w 0x2c547ed82b50b9e 0x37bc02a8dd112d6 0x17cc0348209137e 0x1ad446d80bd1e46) (w 0x1d67ec8f21005e 0x82404e86571e05 0x287c60f8a6e81cb 0x204c0a5c49d1386)) (q (w 0x3947a38a710116 0x254c7c5831f0cd2 0x3f6c03a835f14e6 0x37444b582b5162a) (w 0x37bc01689271e42 0x15405e8f23137e 0x236c2f980690412 0xfea03ac02f0d6a))) (q (q (w 0x110c0318c1f1a5e 0x249c24f849d08ae 0xc72072c4830b9e 0x5ae087815d8672) (w 0x19a42ea8d990f75 0x14e20c0c209063e 0x41c7c5818f8ac2 0x3947a3809d0302)) (q (w 0x1d42f4816b1fb6 0x26fc6f7802d1e42 0x1a410480bd1e46 0xbc35a88db0be6) (w 0x43c0c78fda80eb 0x26fc6f781071f16 0x5ae01786b511b6 0x3340a5835f1fb9)))) (q (q (q (w 0x22c07288131b86 0x3f6473781a91e8e 0xbc35a89271e42 0x37bc01685f300d2) (w 0x173c2e180bd137e 0x5ac03a874f1582 0x25ac3aa8f4681cb 0x3f6c58a8e6f0303)) (q (w 0x5ac7f6881301ca 0x3c8403a874f1582 0x2f479189bf1bde 0x17cc034820900aa) (w 0x1d601786b511b6 0x3c847378a330301 0x17cc0348e711026 0x2f479189bf1bde))) (q (q (w 0x2b043ac802f0d6a 0x15418e874f1532 0xcec2f980690412 0x1ad446d80bd1e46) (w 0x29b41b340e5805e 0x3020b5c2b30116 0x4fa060c5e90bd6 0x18dc76984cf0dfa)) (q (w 0x152c2348f308303 0x395c81f87630a9a 0x6044b582b513aa 0x24944b282fd12c6) (w 0x5ac40981071132 0x3f6c06082090676 0x25bc0728f8b021e 0x3c842e785c300ea))))) (q (q (q (q (w 0x26fc6f785f300d2 0x1ad446d80bd1e46 0x121a03ac055005e 0x164c04b8ac51c4e) (w 0x26ac4268f730bfa 0x1d8c3ac83990866 0x24944b28a331082 0x39628082b51132)) (q (w 0x25bc5868ccf131d 0x39419c833b1fb6 0x3c847ec8587195a 0x3c8c6f785f300d2) (w 0xbc35a80bd137e 0x10cc38740e58a7a 0x194c199833b066e 0x272458083c71cc2))) (q (q (w 0x3942d787a90f46 0x3c8c15a89671132 0x1ad405e85f300d2 0x12747a340e5805e) (w 0xb425084ad0303 0x3d1c0a5896e831f 0xcc419d8fdb1026 0xf1c640808b013a)) (q (w 0x1ea42f489c90466 0x63c07285b1116a 0x24944b289271e42 0x26fc6f7802d1132) (w 0x1a405e8f23056a 0x1ad446d80750be6 0x34454e40e5805e 0x1b241c1896f0cfe)))) (q (q (q (w 0x6242da8c8914f6 0x744409808b093a 0x157c5e1414b924e 0x225c1248a95135e) (w 0x18cc0a58f470062 0x8cc3c287d90ca2 0x249c0e888130116 0xb444c892512ca)) (q (w 0xad479089bf1bde 0x17cc03480bd1e46 0x258c46d807512ce 0xc601786b501ca) (w 0x2744098a551e8d 0x43c19c8acb1ce2 0x37bc01680311fb6 0x3c8c15a88db137e))) (q (q (w 0x258c2f98069017a 0xc601786b501ca 0x204a0a5c02d0301 0x2742588acb01ee) (w 0x37bc01884a10296 0x2f479182b5137e 0x258c46d85f300d2 0xc601786b501ca)) (q (w 0x18043798a950049 0x1be42f2871d1026 0x80c199826d03a2 0x213c7ed87170402) (w 0x30b45388af714f2 0x22644b289271596 0x26fc6f7802f0d6a 0x1a405e8f23056a))))))))) (q (q (q (q (q (q (q (w 0x131c0a540258be6 0x22c04e88131e8e 0x17cc034802f0d6a 0x3e9a07bc9bf1bde) (w 0x254c7c58af7004a 0xc446d89bf1bde 0x1a405e8f23056a 0x3944b180f70be6)) (q (w 0xbc35a807512ce 0x14445a08f00804b 0x338c4098107152a 0x74429c8bc30a6a) (w 0x3dc5658fdb004a 0x3944b180310a7a 0x17cc0348927056a 0x2f479189bf1bde))) (q (q (w 0x1ad403a896711b6 0x2046f04025805e 0x18dc769906f1d4e 0x1d44b3802512d6) (w 0xbc35a89271e42 0x34f421a402580aa 0x37840408ea70b86 0x3c8431b8ed320de)) (q (w 0x15401786b5124e 0xd7c3584031804a 0x25bc60f83fb0d1e 0x175c57a8e970bd2) (w 0x27412489a91e8e 0x398456887350eb2 0x249c79083830102 0x3f6c15a802507fa)))) (q (q (q (w 0x17cc0348209162a 0xc44b589bf1bde 0x1ad446d80bd1e46 0xcec8314075805e) (w 0x34ba040c96f1b66 0x249c0408f2b0ace 0x7ec4b385c312d6 0x1443dd8d0a81cb)) (q (w 0x27402182330102 0x7ec0728f470842 0x226449289651e42 0xad401283fd00aa) (w 0x1a41048b151fb6 0x25ac4df8def0be6 0x236c05e8f230062 0xbc35a896700ea))) (q (q (w 0x2066e18fdc80eb 0xff419d89cd15e9 0x1a410482b5004a 0x3c8c018896b0be6) (w 0xbc35a88db017a 0xd7c3068a7281cb 0x158478f808100ea 0x3f6c2e18f211fb2)) (q (w 0x17cc0348209162a 0xc44b589bf1bde 0x25bc46d80bd1e46 0xbc35a896701ca) (w 0x894028808081ef 0x3f6421e840f019a 0x9402a89271e42 0x25bc58a8fdb0b86))))) (q (q (q (q (w 0x3e2c7358f4701ca 0x236c4b3820901ee 0x1ad4018896b056a 0x1a405e8f23005e) (w 0x1464df8def0be6 0x1d430880cd0101 0x170c4938f211fb2 0x1a41048b151fb6)) (q (w 0x25ac4df8def0be6 0x236c05e8f230062 0x1ad44b380e512de 0x1f1a028c051005e) (w 0xf1c3ac8ad301c6 0x107c5fb4055856a 0x3d1c20b8a531f16 0x1d6454c8aaf00aa))) (q (q (w 0x24947908617078e 0x236c4df8def1132 0x25ac15a802507fa 0x3c8c01786b50062) (w 0x173c2f98069017a 0x744409405580a2 0x12b4258896300eb 0x27411987850f8e)) (q (w 0x37bc44c892512ca 0xad401283fd137e 0x17cc034803112d6 0x3c8c02a83391fb6) (w 0xbc35a88db017a 0x2c34656898e819b 0x3f642b68a951e3e 0xce47ed89271e42)))) (q (q (q (w 0x3c8c02a833b12de 0xbc35a88db017a 0x1440668f47081a 0x176c04040e3804a) (w 0x20678f8b0d0d5e 0x307c5f289c32049 0x38c4b180810a7a 0x3d1c20b8a531f16)) (q (w 0xcec7ed896f019a 0x173c02a83310672 0xff4018896b00a2 0x3c847ec88db004a) (w 0xb401786b5124e 0x2f479189bf1bde 0xb63ec8652804b 0x967ec83af0049))) (q (q (w 0x25d2017c9a11d7d 0x2744394031a03a 0x15616581d680a3 0x22fa040cb77123d) (w 0x12c424640bd9d46 0x38e21788cc819b 0x14a2072ca31126d 0x52e2a280f7822a)) (q (w 0x6061f083e3093d 0x63e24f846f0939 0x105c27981350a75 0x7b41f28bd08323) (w 0x275c519419783d2 0x8fe6bf8a328457 0x9561cb82550701 0xad46f3861d1459)))))) (q (q (q (q (q (w 0x9962a185ac84af 0x27411942778b0e 0xacc04589ea84f7 0xb3e32581a48523) (w 0x3e6241855301f1 0x136067804d03b1 0x33e15f8f5718f9 0x344216ac0a316ad)) (q (w 0x149a16cc3810762 0x2432177c95b205e 0x8aa17bc86d0f7a 0x1d2c57343178bd6) (w 0xd3e1d78aec8647 0xd4a1b1c6850ce9 0xfe4646435380ae 0x2f651880bc8793))) (q (q (w 0x426a201d0091a65 0xe9c50c441f87ea 0x10fe8048c328843 0x3b5a23fc3f71881) (w 0x13145d244a5a012 0x135e1fa908a899f 0x18a0a4c5c90291 0xfdc096406380ae)) (q (w 0xc8e0058322825b 0x1df2271ca311a61 0x15b483444e787ee 0x14162648a2089ff) (w 0x292067c4b1019d 0xadc4ac40a5828a 0x148e4ab85948a0f 0x92a181c54f0605)))) (q (q (q (w 0xfc4744424b8d2e 0x128e1f884a28acb 0x16aa26ac4d509cd 0xacc4aa44e7898a) (w 0x121c0d345678116 0x149c7c0869e8ad7 0x13846428b9a8b2b 0x148479082ef1072)) (q (w 0x11bc2dc42ef9322 0x16ae159885a8b53 0xbe428580d50d7d 0xcfc594814f0636) (w 0x1d443848549022a 0x175e55787e50f26 0x149a2edc6030f99 0xecc57645ef9972))) (q (q (w 0x8242f58b208be7 0x186e2a189e48c1b 0x187649386b91265 0x2bb231ac9e51cb1) (w 0xe5470d4657874e 0x191c1c04669872e 0x1b346eb874508f6 0x2eec3e685fb0cd2)) (q (w 0x3c84566868515b6 0x3f24335caed0a42 0x11ec6eb46918a7a 0x19a41fd86938d9a) (w 0x1a9e34286030c02 0x17d42f2800b043d 0x299c323843b04c6 0x11ec1c083fb0762))))) (q (q (q (q (w 0xd3c3668dd70e8a 0x143435386850a42 0xf9456687cd0cd6 0x3d32323cf2115da) (w 0x149c3c989c90786 0xe0c334835f032a 0x1a9c06583310c8e 0x2b3433587cd0a1a)) (q (w 0xf9427086911f92 0x17cc290834f1e42 0x6a2323caed0cae 0x29d47e4466b8fbe) (w 0x217a323cf210c8e 0xbd40a44691968e 0x1a7434f83c30866 0xab415a89d30eb2))) (q (q (w 0x369438a89ab03be 0x274737827515ee 0x48471546b18242 0x1afe33486cc8d6b) (w 0x14aa203c5d1080d 0x78a203c40701c2 0x2fdc1c5805f0052 0xf0c6168c551caa)) (q (w 0x17464e48a270ea2 0x3b9c1708003080d 0x1b743b987e10e82 0xbd41c681f10dca) (w 0x2fdc1e183c70452 0x26ac54687591caa 0x101e19d81210e2a 0xe34375c2290b29)))) (q (q (q (w 0x101c1e183c70a8e 0x26ac3c987ef0eb2 0x2f142e88bfb2142 0x1bc6090833b02d2) (w 0xbd413882290721 0x1d641e18271878e 0x2fec8508c551356 0x132446246f38242)) (q (w 0x28cc1558f711d52 0x396237dc069078e 0x2a04177826503a2 0x1d743b08aaf13a6) (w 0x24cc34b86fb0eb2 0x4840348e711032 0x2f4c19d85f31bea 0x191c32b8f4d069e))) (q (q (w 0x5842be83810762 0x1bc442883990de6 0xda479086651296 0xd3c5e9833b15da) (w 0x37d432386571e9a 0x24c44be88a10be6 0x1f8c35842ef8d72 0x36941048203055a)) (q (w 0x1a404e827515ee 0xda437981770762 0x195c7a6833b15da 0x17cc6fa81210c8e) (w 0x25f4450834f17a6 0x1612378c2ef0d72 0xb842c7844f09d2 0x7c42ca87430fe2))))))) (q (q (q (q (q (q (w 0xe2c1c682290e42 0x1fbc3ac83c3078e 0x42844d587930f32 0x5a45e285d117f6) (w 0x25f449882ef0de2 0x3c8433286b91142 0x3d3419d8aed06d2 0x37d409086470cae)) (q (w 0xbbe1a78bd30be6 0x14ac20086b10421 0x1a0c170800301c2 0x1f843a187290a82) (w 0x1b94390871d0b2a 0x26ac3ac83c70452 0x428462a838b071a 0x226409082f717f6))) (q (q (w 0x17443f7879312ca 0x1d2070c33b124a 0xf0c3ac89ab0e02 0x20cc72c86df0716) (w 0x1f8c2ca8b9b0a86 0x1e4c4b288990242 0xcec49285d10fde 0x1d6790866506d2)) (q (w 0x2d3404c838b162d 0x48419d807517b2 0x1d64b289251132 0x113e57682b10f2d) (w 0x30b22a0c6571e9a 0x1d640f189ab0132 0x7bc1c683c3169a 0x1e5a2c2c1650242)))) (q (q (q (w 0x48457b858f813a 0x150403a46f18676 0x58c0b285850de2 0xda4790866501c2) (w 0xd3c5e9833b15da 0x37d432386571e9a 0x1d617789250be6 0x1ac415680df0fc5)) (q (w 0x8241018af71b4a 0xec4034809d04ea 0x2bb41b480750de6 0x191c32b8f4d0676) (w 0x2f4c2f98df50242 0xbbc4b28899069e 0x30b477e8bf680eb 0x1bec3ac89ab1532))) (q (q (w 0xec40348e711026 0x1bcc1cc81610702 0xcec5768369109a 0x48432386571e9a) (w 0xd3c5e985f31bea 0x249c4b289251132 0x38603a894b05de 0x128426387a51cb1)) (q (w 0x1e2427583fd093a 0x39c404b88131c4e 0x1d44a588990242 0x24942e887a90f26) (w 0x2f4c323833b05de 0xda432b8f4d069e 0x58c790866515da 0x2142f98df501c2))))) (q (q (q (q (w 0x16520b2caed0f2e 0x1d642a383c3071a 0x36944d584070a82 0x4840b28c2d15ee) (w 0x1e4c03a89651132 0x249407085d10fde 0x2f4c323833b05de 0x37d432b8f4d069e)) (q (w 0x199457683690be6 0x1bac1e341659e42 0x26ac20387590a8e 0x2fec8508c55071a) (w 0x1e4c3f7816505ee 0x259403a80e10ba2 0x4841778899124a 0x2f4c7a6833b1bea))) (q (q (w 0x195c57683690c8e 0x3c84332834f0be6 0x524519879680eb 0x1a0c57685cf07d2) (w 0x1b9433b87e10f9a 0x1a8434f82310cfe 0xf1c79086650fca 0x5961d88aec81c3)) (q (w 0xc6414782ef80d2 0xbde79086650dbe 0x6940d38117089e 0xe3407089ab1532) (w 0x3861e183c70716 0x27fc1f4c58f1295 0x19dc3e68aed080f 0x1a7c08380850cfe)))) (q (q (q (w 0x26ac4e981a5034e 0x8c07087590eba 0x386790834f00ea 0x3844be86b912c9) (w 0x3861a7909f17a6 0x1ca451980030421 0xe3438e81490dbe 0x172421982310716)) (q (w 0x1a7418d83c3078e 0x26ac4e98a8d0eb2 0xe0d290a10e2a 0x19fc3e685cf029a) (w 0x8c33286790cfa 0xd3c5e98f2100ea 0x38429e8aed06d2 0x41c0428406829b))) (q (q (w 0x8c57681a5034e 0xc62108c34f00ea 0x1b7c38e8a3319a6 0x172421982310292) (w 0xc34e8117023a 0xf0c1c6838b078e 0x295c08b82e08007 0x1d0439082292142)) (q (w 0x140c34187db0fba 0xe2c1c680030b9a 0x2a343ac83c3078e 0x84438a89ab13a6) (w 0x2f4c79086650b9e 0x3845768369069e 0x38610487968007 0xd9c4a58e4f1015)))))) (q (q (q (q (q (w 0x69c177809d090e 0x38452b874f1582 0x17ac36e86df1ee2 0xaac2e485e90462) (w 0xf1c34e838b071a 0x19943ac87e50786 0x3f2c576836917a6 0xc3e686770cfe)) (q (w 0x17520a4cf21069e 0x24417b85c70b92 0xe343cb828f0562 0xda41a78bd30716) (w 0x2c9c330421195da 0xec4034809d1296 0x1a742f485eb1ee2 0x8441e1875d13a6))) (q (q (w 0x3f2c5768d5b0556 0x8c3e686770cfe 0x846790834f00ea 0xfa45938d872099) (w 0x274c34e85eb1ee2 0x69c10883c70eba 0x5244d58a991352 0x356c0838117023a)) (q (w 0xf945e98aed0d2e 0x19dc33f8fcb029a 0x1d401180030f9a 0x42820a4cf21069e) (w 0xc7e5814901c2 0xe1a78aed17a6 0xc45086b91131 0xd3c19d8bd28007)))) (q (q (q (w 0x5261d98df481c3 0xe070800315da 0x4040a981590a6d 0x1c45c08049033a) (w 0x5360f6807900d6 0x12466e8d6b18f5 0x7e4140821f0d9e 0xe040a6801304c6)) (q (w 0x19f434687cd18b6 0x1d40118d5b0cf2 0x3c841cc83b1069e 0x124366414d95da) (w 0x54e3e6866d1702 0x56602489a319b9 0x2064108c2b32069 0x5640ce81010386))) (q (q (w 0x1e4035815319f2 0x9541c08c950492 0x53427987bf0306 0x8c6ad83b100d2) (w 0xe64790834f00ea 0x2062035c93315da 0xfec1b3841309aa 0x19043ac853d001e)) (q (w 0x3dc44d589e715ba 0x228404e8523034e 0x1a34367893312fa 0x2bb47ba83990d9a) (w 0x287c68c41019e42 0x2cd404589ac829b 0x4044a5814d1032 0x8c6ad83b100d2))))) (q (q (q (q (w 0x2f4c0708f2100ea 0x1ac4998aed069e 0x17cc6fa8f750d72 0xb3c7b841018006) (w 0x3f7c54f810f0a9e 0x106420f8e5908c2 0x12466e859f0b46 0x24cc035800b0202)) (q (w 0x1d40118d5b0d72 0xd3c5e980e11e42 0xc7ba85f31bea 0x3f7c08780a480d7) (w 0x33742cf841f1cb2 0xc6a052c9270b0e 0x26ac546875904e2 0x3ac40d290a10e2a))) (q (q (w 0x2145c84101821e 0x14f44f381a702a7 0x1a5c20c80a50a72 0x4047ef812f1eea) (w 0xda4035889912ca 0x2f4c2f98df515da 0x1d401180e10006 0x31f482a40a5869e)) (q (w 0x204c5708c748307 0x1a429183671ee2 0x1d641e382ab02ca 0x2944a581831356) (w 0x3c8403a80231ab6 0x4047ef89271eea 0xda4035889912ca 0x2f4c2f98df515da)))) (w 0x2960708003069e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8633877933754557898778),(4,14794586003383372562438),(7,98967590600839),(10,98967590600843),(12,98967590600851),(14,657604719695413264),(17,14362787926),(18,242),(22,1945617168411000880),(23,1085489020795371696),(24,8855446079355061403737),(26,72846304000435343800713398),(36,133605495595214),(38,37222603098597377640277616519279640711),(40,8486213898727913283599),(42,72844864978737964648726680),(43,16712081601),(45,1121528264315601077),(49,9187564045423861055566),(52,1425454),(53,8633877933756303024154),(58,15704932439),(63,3735528645998027023593271840337698645522653198),(64,13960241230),(65,1072108970797933207916078424086),(82,8633877941454897684506),(88,14027415695),(90,927837191354318991),(91,963870386419859607),(94,9187573055923462873261),(96,8670762414705407221850),(97,299615645461810701747874029590),(99,8966185102140568354862),(100,85765866643483),(101,136905507012792),(102,12322933991431280402446),(103,34156139256653302219358225),(104,160950341097570203948334440462),(105,86448526675474818955157523),(107,2398324455051618361358),(108,72846488431799449416114231),(110,155185875094005305429377127046689518272535),(112,128650981154873),(113,297137347494756763937762803746),(114,136904701403248),(123,12617969311017995788313),(124,75264524570041927159267520),(125,4464404830053416173606),(127,1094492921246490777),(128,16616668447553657317748849061272961049),(132,113647623771502378138214455),(133,8892371098751817236656),(134,1085496717980836013),(137,31132754692872166214721561),(145,118477903405421912725274630),(148,132506923270320),(150,8523328117690617438350),(152,16376553667),(156,9187573055922724569288),(159,1062978719843991756),(160,98968060395688),(163,123160135016604),(164,15705006110),(165,12618009843414642122777),(166,7933054828628583522439),(169,968387729405566991),(170,1616822506151526422),(172,73450397970854285564682382),(173,8892393603004246753456),(174,11437274089914821189654),(179,2398342468350616248334),(181,2398328957002448101393),(182,1121529914053107933),(183,7600743172038122463310),(184,128658296324187),(185,711654509138894875),(191,1825580289944514897476308764278790),(192,13893132430),(195,102265185861787),(196,1013426478418354370),(199,113813212414094),(200,8966158069548157690003),(202,963870386419859479),(203,73449143448125039587704966),(216,1589832797848731696),(217,7084401006900166336668),(218,74962293205222906528284860),(220,8265136759850902552728),(224,72846488431799449416114232),(228,1860102650487037974),(231,963876435344416913),(238,80273610948643),(241,282270278373146871828672757766),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,107214464712872),(258,1759395434277835278438929666337553916877439859045746032662),(262,102266997989522),(263,454634856505781752285016908601761049657410),(264,2398288421856552894481),(265,1058472916629209118),(271,819750800968704134),(272,1035923583082487942),(273,1085481322133446801),(274,1035927981531652230),(275,1445780281935847462),(277,36574286196931570010882095),(278,121510196502728),(281,8782530966338704686193726175043598),(283,601709892044926869692799795378),(287,34154552733074675485499430),(293,1035928528602734689),(295,10994736881380184383498),(297,129207784300717),(299,7464674486501718575143607777812527),(300,972895730301067431),(302,1058470171138973835),(304,837765199746654346),(305,1053937981860438154),(306,1585333595798208599),(307,1053944579064422538),(313,25942769225122153660684405521167855167062856146970),(314,23878351220449002249248790),(315,1585388572990251095),(317,8782530970267750569991162705494047),(324,1080969473349263407),(325,11142342353119804121105),(328,31132238202052500856758289),(334,71335294263840300300902575),(335,8634116679520457720015),(343,4665414777546453007189362027659311),(348,1121528814205796521),(349,1441218405574451217),(352,34155991682691367767949329),(360,1085495067438227601),(362,1085481323139833991),(363,1080969475564880016),(364,71637488802727365671534746),(368,11289920815357093109778),(374,837769598330101906),(376,594269252609454745176567570470),(382,1013428126947156118),(383,8560329705972183711912),(385,20106885910746344471050343242298236950),(391,75264192533143952200892568),(392,136904768463029),(393,1040455772025577647),(395,36574286196931020255068207),(400,1085492319867273425),(401,7674777888649368551563),(402,1121529909959033000),(406,9003074067446503940253),(422,1013431426757615810),(423,1917111),(425,136905372663886),(427,1121529913448865973),(433,136905506963666),(434,1116998273120780440),(435,1441187618644942865),(452,708176662587380121594640662619),(456,247606446115881701997610811420),(480,1661864000654606384),(484,1094506666551681237),(487,8634116676221453066444),(489,9187577545776375971992),(494,188030850195478),(501,41210408780411560557722944942106730510),(502,14942313105852063088706),(513,972895730300936330),(514,12027664488512367419398),(516,12027736550504451858438),(522,72846525446946367144100034),(527,118210990121095),(528,103916399427728),(529,31131869222130632009891854),(533,891425031574052344718489354278),(538,1062978719844016334),(539,911196412064140109638250856502),(543,8486475169637500305608),(553,23878351220449002249248793),(554,12175328519691929477130),(556,7822351843989569159307),(559,113263389532298),(560,128656552321162),(561,9187573055922724602068),(565,102266795941942),(574,1085496716772851885),(575,75264598469620858474914005),(576,26297162157915291007500302),(578,134156593627341),(593,9150670557277851328681),(594,8671010164919097753807),(595,529900603209179365515435851790),(596,9150422813659485626426),(604,8966171585844732354754),(606,63173938059685388611739663),(609,72846451614922529348010153),(614,1013426478418247825),(615,74962293205220159091564751),(619,1117025214175879373),(620,1067481219825541326),(621,8265082710607321956496),(625,616567590700050082070049243310),(626,995414828620832910),(627,8892389117548709028049),(629,846853145309220564801958363154),(631,8302003220902327795859),(634,117661972979858),(635,569517102317950776764696772622),(637,616566986015684759833412214978),(639,1121529912978776215),(642,1085497266461548689),(643,34156139337708199907377169),(644,16617236399593237087901235419493253126),(664,500915750973232424705161973518060919259202),(671,121509860958346),(681,1121515618656944322),(690,134156191015117),(691,2398346971400487780369),(693,963203791195346241407481536538),(698,74961665925842512922214550),(712,16107626608),(716,1013431425616593053),(718,8302007725051442905245),(724,1013430876934611147),(725,2398288421856552861713),(734,194621209395299),(736,8486466157489234174016),(737,16242229475),(738,1933507),(747,103669853657478479611355161),(749,1121524965713928361),(750,130305752514731),(751,15571148995),(759,544730190538629478712951111702),(760,10552375365460568563734),(761,1917087),(762,9187573055920979460265),(763,13282196222757367775272),(764,1067474621950394562),(766,1012721392766761445256419581966),(774,36574175471421784959868953),(777,9150670557827942711496),(780,132506923532476),(781,4464634536726975143992),(782,1917123),(783,37726271151365450999930871942200414743789369049119),(791,1121529913650462902),(794,70730425133800161360412728),(802,1085496716839944380),(803,128654806810711),(805,86744892178375571109584952),(810,9150512907648506642489),(811,1917121),(817,75264524574545525981036622),(819,222109201236019),(820,124807254859944),(821,34155733428288628411514894),(829,12618117929806504124441),(832,13872496542212319518776),(840,7084369466306188484638),(841,1121530463942975676),(851,616567590404884160293499322555),(857,13577312604387119996945),(858,103366957998188231465033759),(863,1099003118413635752),(873,9150404799260976144438),(874,14351864145614343323654),(875,8671005660219421343883),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(879,2312442300355490579888528234397714),(880,14942159955973048975366),(881,15089733908562725388294),(883,529900602323420399103912361998),(884,34156139337725794375401519),(886,3547439),(887,1094498417932353582),(890,3318025),(891,931005871429744064899861381174),(892,3481873),(894,1085497266461343889),(895,3318037),(896,1288072926217814033),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(902,3416349),(904,1121530462130905259),(908,936862535436583047),(909,436899197472727065),(911,14647165183078376472610),(914,3187015),(915,136905506881720),(917,16376242364),(918,3186987),(919,69823436044572409724002442),(922,2398346971951317467174),(924,3481903),(926,34155991687194967395319822),(927,100953275899579284265820174),(928,3186995),(930,121510397894811),(932,2892087),(933,936862535235281035),(936,3547447),(939,711649014735487006),(945,4169432579004432842800),(946,3252579),(947,7626485626920758319577906935300162),(948,14647165200672710262850),(949,3579082724901046706193),(950,8855279414832968810608),(951,3252585),(955,3187019),(960,27505977315101317246722062),(961,3514703),(963,3318099),(965,34155069282441684479819793),(968,3514711),(971,1531950),(973,1585329197751664719),(974,1035908187906162790),(978,1585333595798167632),(981,1080944184179867760),(982,74960116241692341310070841),(985,31435871780665638680985638),(986,2941263),(987,34156139369264188121284678),(990,2398346976348290105366),(993,9150449853946866901047),(994,972895730905047175),(995,12322785372643577421855),(996,193528609906768),(997,3579082725447916797974),(998,15705358563),(1000,1080966172666748955),(1002,136355885244595),(1011,8855486620552029077654),(1012,113808983597127),(1017,8634044614779057307849),(1018,129757137559723),(1019,1044962121035997319),(1020,36574175471427284195876889),(1024,222109000089699),(1025,8966090515553747280019),(1030,571996610281023758743960379530),(1031,2398328957551734112270),(1032,1117025214175510701),(1041,684627416971264024),(1042,2066283061724846432270),(1048,11142342363015744405542),(1057,133606502006965),(1061,8855446081008154804368),(1063,1771099123350428106766),(1070,1117024664621293736),(1080,1117015867252736089),(1082,132505111339181),(1086,72846340916443688849703106),(1087,1288131758478581782),(1089,819735405792378934),(1091,837749804301860922),(1093,864771402066083904),(1097,927821796849270862),(1101,80273610948698),(1102,1008886590141939808),(1103,1099011914909532372),(1105,1085494517749383337),(1107,4169450593402942357552),(1111,74962330098708305973674178),(1113,4169450602750334599185),(1114,4169432588351825379376),(1116,1612416774937829414),(1117,995394484165582994),(1118,1062978719844106413),(1119,1121528813870252205),(1120,74962367014719950362837190),(1121,7626800096939443895885715120914528),(1124,6288141257870824840332470433357874),(1145,8265105217604838694970),(1162,2312420019852856447709170228224006),(1164,65289410679054060817121415),(1172,1013431426220679362),(1175,1441187618577784849),(1184,19647221500737045271928846),(1189,15705161806),(1191,132506923434153),(1195,4169319980767008645151),(1200,15680241426590985625647),(1222,10589421956753596620825),(1229,864786793550454801),(1230,1445717609303179343),(1231,1040450275608019079),(1232,121510599205058),(1233,113813011112078),(1234,9187564043225576104141),(1235,70730683856649286686728396),(1236,3383655),(1237,3383583),(1240,1400645875545718798),(1241,31435871780638147534438414),(1242,9150621011627119288416),(1243,9150621011629736509529),(1244,69518842983037269615321177),(1246,9150666047626010296409),(1248,6420237140058287759494),(1249,1058459725644046478),(1250,1058459725644292241),(1251,68611004897670781668360230),(1252,3547457),(1253,194068164837424),(1255,2941215),(1256,9187577554025263595719),(1257,3449209),(1258,36574175471422335386845231),(1261,3088753),(1262,8264979067335235330075),(1263,1094503917638443206),(1264,977399330331181209),(1265,3383599),(1266,4464634536726975152184),(1268,4464634536726706651192),(1270,29319808829440772280672285),(1271,34155733486838173420216342),(1272,34155733468823774910734358),(1273,16644522104),(1274,15201107975181051633720),(1275,12483543070),(1276,3088695),(1277,4169401058206027432006),(1278,3579064711049407315982),(1280,36574286196931022469922886),(1281,16107651184),(1282,15436562534),(1285,4464634531777360625712),(1286,3481959),(1287,3579064711049407315990),(1288,15839617219),(1289,193528073035868),(1290,2150183023526277184971203076702218),(1291,972895730972352647),(1293,18777373921610477701906416211834716191),(1294,4464634540573453680696),(1295,954878033860771985),(1297,12483739702),(1298,136905507045596),(1299,3547423),(1300,15938405764483546472462),(1301,269902968788123804504984715298),(1302,11142297321521979711530),(1303,8966203116540420317386),(1304,136905372786883),(1305,1441214007528063023),(1306,1080949679992873053),(1307,16643981371),(1308,2482463),(1309,132505715466441),(1310,15033909344),(1311,16107044923),(1312,7084369463005371957271),(1313,3431504269261834280974),(1314,105565599260736),(1316,968386083359498375),(1317,1523819),(1318,1288079525166702606),(1319,1499200),(1320,8965991420966902775942),(1321,932354531118497878),(1322,1013423728900579470),(1323,11437526296992653131814),(1324,118211527385238),(1325,3023207),(1326,1116998272919207993),(1327,8892366588004559020166),(1328,1771099123350428139534),(1329,1288059732078305294),(1330,14497112150),(1331,16375980203),(1332,132506923630800),(1333,132506923385002),(1336,1771099121151404851214),(1338,136905506832562),(1339,132506923581642),(1340,2398346971950243561486),(1342,15839289450),(1343,963850593868234838),(1344,3514721),(1345,2892097),(1346,176478126571600),(1348,3481935),(1350,3449143),(1351,130881457249631660283256854),(1352,707150362641645626),(1353,1040449725382910154),(1354,123709890822338),(1355,3579082729848245289008),(1356,3383607),(1357,36574286156372784414244886),(1358,4464634531777360658488),(1359,8892285520462017511618),(1360,11843201539279130247199),(1361,2398324453952576495638),(1362,1292563332980850710),(1363,91278068836016347458822161),(1364,3449175),(1365,74055598822494788432560322),(1366,3247018808625449877526),(1367,3383639),(1368,1914087023150120998),(1369,10588822942266880737311),(1370,18438295717155610424459286),(1371,72846340956976084891861126),(1373,9150593984536427307062),(1374,3579064714901121007638),(1375,8486479672687237652682),(1376,3514655),(1377,9150593972441799458873),(1378,14315123807345938333762),(1379,7084265876919165763648),(1380,14430003350),(1381,2398324453952106733582),(1382,136905506963634),(1383,1094504467595583658),(1384,2398346971951317434382),(1385,3383631),(1386,34155733468823776722804767),(1387,8302030243598126940214),(1388,968388282987126926),(1389,136905507012824),(1390,132505916514461),(1391,1085496717980852429),(1393,1085494517078286505),(1394,2941271),(1395,62871780463815627174445190),(1396,1035947225669755014),(1397,31133086873890275574669337),(1398,1917114),(1399,1085484072456175761),(1401,15503745190),(1402,13208413754460270542886),(1403,2398328957551734079502),(1404,118211795427475),(1405,132505111175335),(1406,9150670557827942449320),(1407,132505715417264),(1408,3481969),(1409,9150666051479267909830),(1410,34155069282441685553725471),(1411,129206173802669),(1412,118761685926023),(1413,1040445877024571527),(1415,1035877396009836583),(1416,1035927975893524519),(1418,34154552728566677006180377),(1420,1693488165703065656),(1421,13872496542762679066649),(1423,936862532081139847),(1424,4464580488031405129753),(1425,1116976274834137143),(1426,1067469673946742978),(1427,1085484072456282306),(1428,13872496542762075086873),(1429,13208332681418425950255),(1431,129207784038539),(1434,11806461178466844139537),(1435,111225640025575111036100625),(1436,13872496541113814548536),(1437,132506923581610),(1438,289712427268365146958739079202),(1441,9187573035580014395545),(1442,134156593750236),(1444,1116999922856960055),(1446,2398346976349900914710),(1447,14765433011),(1448,15839494325),(1449,15839232117),(1450,8486322008206566809616),(1451,1085481323139809415),(1452,111229292818681574258958384),(1453,1085497268072218825),(1454,11807033199947460124720),(1455,1693488158186602552),(1456,1612416766616289350),(1457,1085491220020134095),(1459,134155184119995),(1462,1080959577744744497),(1464,3023191),(1465,1116998270905163831),(1468,972895730905194646),(1469,1013428127551529110),(1470,8302003220902328230038),(1471,3449191),(1472,1040449725315760270),(1473,118211594215559),(1475,995413729243439254),(1476,1085485721589465289),(1478,1013429227600052418),(1479,7084401006900703273116),(1480,968387729405624455),(1481,1121520016837673154),(1483,71333707672649395509747776),(1484,8154433776310325674119),(1487,136903694032953),(1489,9187577558973267247304),(1491,12618036865563303231567),(1492,1085491219483205826),(1493,1042418959786412277015595376678),(1494,15839469781),(1495,851282596369686674),(1497,133605831188693),(1498,1085495067505270953),(1500,1085486820899700922),(1501,136905573990569),(1502,118211594494102),(1503,6715263390866586460175),(1504,6715398548333900587023),(1507,1094503917571096746),(1508,133605830647955),(1511,1288077324264357913),(1513,15704965174),(1515,1099011915513651410),(1516,2066283061724846407694),(1517,106397794988027802357981198),(1518,9150670554527931408584),(1519,8855450584058294812829),(1522,3579064714900986707990),(1523,2028466291749516073564784185065478),(1524,1013429226861772953),(1526,3579064710499651502097),(1527,2398342472748662759446),(1529,62871780463815627778539664),(1530,129207784562893),(1531,11437373169657520209951),(1533,3209985700644520189978),(1534,2066283061724846440470),(1535,1121529913650503865),(1537,113813010128967),(1540,3247018815222519611406),(1541,13577312604388730871887),(1542,111225640025577860218232911),(1543,3247018808627060531226),(1544,114363102478471),(1545,1085494518957400233),(1546,1585333595798102089),(1549,73450951463264434129584322),(1550,133605830877365),(1551,1121515617918664857),(1552,65289927304997659861041304),(1553,72846488039968137544212536),(1554,123615100291544634567647238),(1556,7261706826296608980219839304622159),(1558,1288077325875011598),(1559,134156593365165),(1560,4464580488581832212536),(1562,1585329197751697487),(1564,7896161342680993431751),(1565,111225344855148633803726895),(1566,102264380407942),(1567,8671005660219488985293),(1569,1121520017039089872),(1571,1585329197751697425),(1572,289712427268365160154757873716),(1573,13208413754460270772294),(1574,1058460275534569670),(1575,13097638680886774136866),(1578,1288077325875011610),(1579,130307229155533),(1581,1022419930287661190),(1582,1040455771153162409),(1583,123709823844433),(1584,1121529913046130869),(1585,133606502310101),(1587,851275998628765834),(1588,614085967264501865862003212471),(1589,122407096840658888262115334),(1590,1094498968695120058),(1591,31133086873890276111540250),(1592,132506990280809),(1593,1099008066551611586),(1595,851278747542053002),(1596,133605831123122),(1597,1040450275608510671),(1598,1288072926217846801),(1601,819754099772031030),(1603,1053956675907190982),(1605,1099010266179010764),(1607,39881383643388025501506792008601681967),(1608,9187573055923462873301),(1609,1914091971287842864),(1610,1053937981860438159),(1611,72846488431799447537066040),(1612,133605831155925),(1613,129757137608891),(1614,129207381868717),(1615,6973414259194702864440),(1616,3247018815222519644185),(1618,1094503917571219669),(1619,8670924591577570017474),(1620,932356186829086859),(1621,157784281153592),(1623,134155184070813),(1625,111229477430235300407083097),(1629,119311374639250),(1630,75264487762129319485833410),(1631,132506923532469),(1632,71032214263210103082074282),(1633,118211594018951),(1634,1062978719844114637),(1636,1085496717376848066),(1637,134155184021661),(1638,1085496717242679497),(1640,1044962122311000233),(1642,827042477460455760500823244872),(1643,132506923507913),(1644,14765400237),(1645,972895731106177177),(1646,121509458231453),(1647,1044962120432033961),(1650,1085494518957662409),(1651,121510599155912),(1652,1053956125748215946),(1654,132506990485703),(1655,132506990485680),(1656,1121529913046163637),(1657,175933739245624),(1658,1094504467595583690),(1659,133605831139541),(1660,133605830860978),(1662,118207567044679),(1664,10551893424772149927961),(1666,194076217974844),(1667,1288079523287638030),(1670,1121515618388508818),(1671,127008761258150),(1676,968388282986668167),(1677,6715299469140554866704),(1678,133605830910133),(1681,7084346957107501006992),(1683,8670987639222433071242),(1684,8892389116998885998786),(1687,1121528264047395029),(1690,571996609764109550677863374870),(1691,16376365229),(1692,1288059732078313497),(1693,1121529911972421813),(1695,134156190752941),(1697,1117025214175502509),(1698,114363102224523),(1699,1058470171206344843),(1700,2398346975799809351702),(1702,112736502093620529255030818),(1703,873796744135131270),(1706,8855486620551492485288),(1707,1058460275534192779),(1708,8966135548799832473746),(1709,133605092925618),(1710,8486470663288824971407),(1711,1121529913046376658),(1712,8486470663288824971398),(1715,8523413684433464967302),(1717,1040450824827379878),(1718,1040455773166624934),(1719,8523364152535621886146),(1720,69823804979453883109982342),(1721,1099001468609331356),(1722,8855274904080005603375),(1723,11031603344631304355874),(1724,977399330801049742),(1726,128107534688406),(1729,127008760782983),(1730,1040450275608436886),(1731,1053960524197863574),(1732,8486511180284925698087),(1733,1121528813870399654),(1736,1040445877024710791),(1738,129207784546474),(1739,510087517066008461280727744538),(1741,12281397278),(1742,12322888959833724805134),(1745,12617969311018801094687),(1748,7600923336362504347663),(1750,837768498281513018),(1751,129207381893308),(1755,73450914551752541345202310),(1756,1094503917571063974),(1757,8486466149785069477952),(1758,1094503917638443174),(1760,121510397894802),(1761,129207784399021),(1762,9150670557278186635437),(1763,1116976276981891161),(1764,8892375602350840627376),(1765,36574175471427282584936465),(1767,3579082724901046837265),(1768,132506923630768),(1769,73450730012249808406995078),(1770,8855364996965891448886),(1771,136905507045564),(1772,7600878270131204579382),(1773,1099010266178748588),(1774,36574175493945280184918033),(1775,65289927304997658451706002),(1776,1062964424447901884),(1777,1094498969366208720),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1780,1085494518957547689),(1781,134156593750204),(1782,977397131307974850),(1784,8966135545502237212850),(1786,15704768542),(1790,108202698242195238399959087),(1791,1121528812326559913),(1792,1094503917571219657),(1793,7600878300365559554063),(1795,8892344074404938547394),(1796,71636972320921497107923125),(1797,119311038955708),(1798,1008925627905581208),(1799,114912791191690),(1800,614090803558139176332473483398),(1801,1094498966211584147),(1802,8707921672960638042284),(1803,73450951463264431780536494),(1805,124806650757288),(1806,98967590600871),(1808,1080992019110305960),(1809,9150548930945954291766),(1810,13872496542763753201720),(1814,1072128615400135867292757213198),(1815,13208413754460270772262),(1816,8486430102296889712670),(1818,1121521114201645228),(1819,98967590625448),(1821,8486430115490425069607),(1822,1288115259294605326),(1824,963853886832238615),(1825,134156257861819),(1830,9150620988537844391975),(1832,12322780866295170981919),(1833,100949106358957323512569887),(1834,11437373169657520111647),(1836,15705309280),(1837,36574175471422335386771481),(1839,31133049944370581283749902),(1840,1441214007528095791),(1841,1441187618913443865),(1842,7932973744041330139274),(1844,8265069139324829949967),(1845,2914801762269296582678),(1847,1288072927291629590),(1848,2398328957001978265617),(1851,9150688561780017922200),(1852,14362820694),(1853,1288055334031802385),(1857,2373324208112046637570627813646370),(1858,747805852612901954708832616486),(1859,8523413692131522920614),(1861,1040445877024596103),(1863,1855545173246148655),(1864,1121530463808970936),(1866,1085497267669303441),(1867,129206509478058),(1868,1085496716705767594),(1869,936862535571259531),(1870,13577312602188029632529),(1871,1094498968627724434),(1874,117570471175457090184601610),(1878,8855473083357954695207),(1879,72544035498842526474166311),(1880,2398346975798534291481),(1881,8302025743848804311234),(1884,132506923532405),(1885,136905506914492),(1886,36574175471427284128694297),(1889,113643491624268673533354039),(1892,1121529913650503862),(1894,1360184397399375886),(1895,122406174417886809864421391),(1896,133605428469948),(1897,132506923434160),(1898,74055672636498179599646886),(1900,1085495068646301872),(1902,129206173704365),(1903,15839207605),(1905,9187573030082053603485),(1906,1094503917570941109),(1907,113652751966364216383176756),(1911,11142189240628413808657),(1912,1441218405574606903),(1913,9150404801458388541468),(1914,1085494517682217105),(1915,1734183115005848895502),(1916,1771099121151404851217),(1917,75264229273503114548084790),(1920,2398346971400487747601),(1921,108202661326189092844003375),(1922,1950120765420929071),(1923,9187573052623585460403),(1926,9187527987483609186358),(1927,3579078226246335963158),(1928,1002758937318736161087940681743),(1929,1116946039942357079),(1930,3210026235790281293849),(1931,75264635291046463315312792),(1932,34155364430346315352104985),(1935,136903694655641),(1936,1982698),(1938,1121523313022820406),(1941,8670987644721400709314),(1943,129206375235754),(1945,1445717610041507888),(1948,596758433196515690610768224312),(1958,15705047104),(1959,2914878330610391531537),(1960,132506923171921),(1961,9150404794861318774800),(1962,96723215973965195295293487),(1964,56823682922940828496625711),(1965,7600923328665922953231),(1966,34156139337732942140547119),(1969,10552402388156032434190),(1970,1080949679992332315),(1973,247606446115881701447854997532),(1974,130881457393760044109258766),(1975,1292663392767180848),(1976,16108044400),(1978,15704752156),(1979,1441187618644992029),(1980,1916995),(1982,12483428368),(1983,31435871654537908059422734),(1985,12886425664),(1986,8892389113697934983342),(1987,1085497268139008167),(1989,963870381855465495),(1990,26296534905579585715617823),(1992,7711175922554062979094),(1994,86871888846983),(1995,134702188298408),(1996,6863008500583537827867),(1999,73450545544810724404510870),(2002,1612413468081176614),(2005,1094498968694874259),(2006,1121530463137374361),(2009,129205704016046),(2010,8523413675636834746439),(2013,98967926169768),(2014,128105185681579),(2016,2398324453952576544793),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,3579078221848289452046),(2020,16644915320),(2021,15705358438),(2022,1094492369276207272),(2023,7600896314764337471503),(2026,75264635291042613279785112),(2027,12483493912),(2030,98967590600794),(2031,15704719384),(2032,8855473044873370263623),(2033,9150512885652569923662),(2034,12987588777571517210712),(2035,102266662387880),(2036,9150422813660022513722),(2037,1094503917571096749),(2038,1288055334031769617),(2040,927820694115704847),(2041,75264487744115471537578184),(2042,7083986621301373788185),(2044,616567590146598210915469172888),(2045,8892389113697733558444),(2046,13825949774),(2047,10552375358860546007062),(2050,1040450275608486038),(2051,1058470170803527819),(2052,14497276099),(2054,977397681265098894),(2055,8523373161384681005198),(2056,574469468045031985667445899400),(2057,72846414748457629229113520),(2058,837701418608730139),(2059,837755296490446875),(2060,106115355615256),(2061,1288115259294605334),(2063,1058460275534078091),(2064,9150512881256066572303),(2065,130304208887976),(2067,8560262142083443261511),(2072,36574286196933771584536624),(2073,8486466127797655748697),(2076,9150666047630171045977),(2077,9150593984536695742522),(2078,13208765039629923311714),(2079,4169256925423617753102),(2080,8671005660219421368459),(2081,864775250825969692),(2083,837753101695328313),(2084,69823436044572409723961478),(2085,62870636635067122243977356),(2086,74962293182695013323702466),(2087,74962330125735402235445422),(2088,8892389096102862864518),(2089,74962293200719307437891782),(2091,13577312604388730609711),(2092,8966158070098450620623),(2094,4169432579004432842769),(2097,71633319433196003417063471),(2098,8302030246898340257986),(2099,7674777882052298899627),(2102,5030631862747612108302154076405898),(2103,132506923376816),(2104,596758433233301073673889185817),(2108,972895731106586825),(2109,1080980472493310064),(2110,133603750527158),(2112,1085496717980844236),(2114,118761685377159),(2115,9187573055923462799541),(2118,1085496717645291693),(2120,71335294236807155785498762),(2122,44131105699797614385815567),(2123,1080977166776877137),(2128,2066283055127776673814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9240e182111025 0xec454880690702 0x25940808fdf014a 0x3dd41cc806b1132) (w 0x2bb45e98df506d2 0xd3c07080030be6 0x1ae33f8b668007 0x2bb4052c3a71e99)) (q (w 0x19a2001c0030203 0x5963e68aed19be 0x59475d85a31ae5 0x32c29685530ab2) (w 0xf9c3e686a715b6 0x3f24566868514ea 0x8c6ad800315da 0xe790834f00ea))) (q (q (w 0x12423d80f91bb5 0x3aec6eb83e714ce 0x1d40118acd0d0a 0xe9c1c08f21069e) (w 0x596576800302c2 0x12416c8c951701 0x1b343658a670f9a 0xd3c03a80230cee)) (q (w 0x5841d883811e42 0x18d20c1caed0006 0x31ec0cec53d069a 0x19fc1f387cd0cda) (w 0x84679080490b0e 0x105c005900f0805 0x8a66b88d6d1b06 0x7d20cec5870339)))) (q (q (q (w 0x8c664a8071210a 0x1e46a289a31bc1 0x33a46f08a1684ab 0x674118825503d2) (w 0x84433e83e509e6 0x1d401180490d82 0xec41c08f21069e 0x3d340b28fc901c2)) (q (w 0x2bb40018161074e 0x126a0cec1830cfe 0x2ada108c9a3164a 0x278c29c875919e6) (w 0x82413a8299020e 0x1d40118d5b1f96 0x8c604e8f21069e 0x37a4208866d0a69))) (q (q (w 0xd3c03a80230462 0x3f7a118c60b1e42 0x2bfc4f082ab1596 0x3dc432083fb0462) (w 0x8444a5809d160a 0x3254131800b002e 0x1b3c16c82812046 0x3840c1868d033a)) (q (w 0x3d346fa81651f92 0xe9c1d9824900d2 0x8c6ad83810762 0xc0b08f2100ea) (w 0x5961a78bd315da 0x14f46b8866d18f5 0x38412b869f1f96 0x3c8433f86851f92))))) (q (q (q (q (w 0xd3c5e980750046 0x1d744e9875913c6 0x3d34730875f1602 0xe0c0348aed0726) (w 0x2a9c409418382ca 0xc8c2508a1f0ca2 0x60c33b87cd082e 0x1d643af89e31602)) (q (w 0x8c6ad82b51cc2 0xe0c790834f00ea 0x2c03483931e9a 0x37d40b48969002e) (w 0x5941cc8f750766 0x41320c1c00315da 0xc8c20b819d8816 0x60c7b885f5164e))) (q (q (w 0x8c00a80171ab6 0xe54790834f00ea 0x2bb41d98165072e 0x204c57781c08307) (w 0x19dc148867f0d86 0x8c6ad87cd1f96 0xd3c5e98f2100ea 0xe647ba81690706)) (q (w 0xe4c7a680e10006 0x1022118caed02ca 0x2ea43e38e59182a 0x19046b742558942) (w 0x95457d865b0bca 0x1dd411885cf0bfe 0x2a0473785fd023a 0x1d643b089ab15a6)))) (q (q (q (w 0x17d47e480e10786 0x3c8403a80231ab6 0x3d341c1834f17a6 0x5a449288990726) (w 0xc0b283991eea 0x2bb41d98df5013a 0x1d64104861e81c3 0xad473080d115a2)) (q (w 0x252c04e80e11ee2 0x226449289690306 0x541d98df502d2 0x2f4c0018075002e) (w 0xe541cb8383069e 0xe4c7a683991eea 0x60e0348aed02ca 0xad404e80d10c3d))) (q (q (w 0x32a068ce610eb2 0xcc419d8fc90d4e 0x32a12acaed1e42 0x403a131c6a719be) (w 0x804201903f010a 0x14f4397818e84e3 0x17a430286a107f6 0x98c7e482710bca)) (q (w 0x252c529822904aa 0x8c6ad8fcb01a2 0xd3c5e98f2100ea 0x249c4b489251132) (w 0xecc6fa81691fba 0xc1cc8f750306 0x1d744e98395072e 0x2bb41c98f4d1cc2)))))) (q (q (q (q (q (w 0x3460b2838300d2 0x95c3e68acd1f91 0x278c58080d10b9e 0x3c8473087590ebe) (w 0x3d341c1834f17a6 0x5a44b480690726 0xe647ba83b31bea 0x3460018aed02ca)) (q (w 0x2c9c2ff8afb0bc9 0x3f244a58231082e 0x3447b885f501c2 0x37d40b489271fba) (w 0x1d40118d5b0766 0xe5c0018f21069e 0x5941cc8f75072a 0x298a001c06915da))) (q (q (w 0x34604e83391956 0xe57683b10005 0x4052070c2151da9 0x3ef432d41658192) (w 0x365431c84350cbe 0x20cc08788da8307 0x17fc7c385e08463 0x1ae0358f4c84ab)) (q (w 0x21a44a1817d11e1 0x38f480b81a684af 0x13cc175867c84c7 0xa060b4884484e3) (w 0x502147c2f303c5 0x2b3475d8a25050e 0x25e44da88c2859f 0x1a4443d42d992ea)))) (q (q (q (w 0xbde3e188ce85df 0x239448b833b1329 0x21cc712887a87d3 0x60e0c19080880f) (w 0x246c4158ebd122d 0x113e48789091226 0x21dc3ff833f1b95 0x21cc42f887b1042)) (q (w 0xa1c512448790de 0xafc3ff44d59d76 0x21ba291c86310ee 0x3f8c72d45419cd2) (w 0x25244a6882f12a2 0x21dc04e894c8a8f 0x163e3468cca8b0b 0x165670384851719))) (q (q (w 0x17a42f585e31f95 0x274c18c86a10402 0xf0c4fa875d1532 0x14b42ad8a5d1f92) (w 0x315c1c1853d0ab2 0x322c36486cd1e9a 0x2f4c00182db16ce 0x35b47e545c79ee2)) (q (w 0x14d22e6c2010412 0x17462908a6520ca 0x1f944fa806b1651 0xc1738bd3067e) (w 0x171a035caed004a 0xb9c30e86710b2a 0x16560128aed0006 0x2a6418d810f0291))))) (q (q (q (q (w 0xcfc29e82db00d6 0xb9c5e9855b1fbe 0x3f2457680250006 0x1ae30e834d0ab2) (w 0x165c54a81890fe5 0x9430e80490b36 0xcec0838b4c8293 0x3d347e483830a6e)) (q (w 0x326c51286cf0ce2 0xb9c5e982db0d92 0x9457680030292 0xddc366434d80d6) (w 0x10e42e3c3fb0d16 0x16522f0c5b90a6a 0x11e42f084ed0ce6 0x1ac0a485b9069a))) (q (q (w 0x9457680030c3a 0x8240b88b1080d7 0x1d6454c83190293 0x1a47e4833b0786) (w 0x3d341c183b108c6 0x2d9c3668c8b19ca 0x13b4338867307f6 0xb9c5e982db0c3a)) (q (w 0x5c657680250006 0x37d41a6ce6f0f2d 0x1f9458d8fdf19b6 0x2f4c3a78a991582) (w 0x19fc205894b05ce 0x3f2420887cd0cea 0x41c29a843d15b6 0x9457680030a6e)))) (q (q (q (w 0x292231c06b1cb2 0xb9c5e985958676 0x178e57680250006 0x3f242f184630635) (w 0x2f4c16d843d15b6 0x14d429b810705ce 0x94576800302e2 0x2bb4001861d0b8e)) (q (w 0xddc0014171804a 0x2bd47e5446395da 0x173418f874d141a 0xb6c21f83b100d2) (w 0x14dc08382e717a6 0x2bb4001853507fa 0x30ec05245c7804a 0x18cc576874d1602))) (q (q (w 0x165418d40a58d9e 0x2a4c034894b014a 0x3dc408385c70762 0x11cc23c86410a6e) (w 0x1b3c7e486710cde 0xfd42318ebb0d9a 0xb9c5e982db02e2 0x396457680250006)) (q (w 0x19cc63d40a580d6 0x11dc5cc41718f9a 0x2c8428a1719d2 0x118e01280a50092) (w 0x128418f87490b5d 0x102c6c38c87020e 0x2f4c16d861d07f6 0x5c467b858705ce))))))) (q (q (q (q (q (q (w 0x1ac72c80a50092 0x11ce0128aed0006 0x126c054809f03b5 0x11cc23b84710b46) (w 0x18741d3846303d6 0x1ac576800305d6 0x2a605280250092 0x5c405485cd0f2d)) (q (w 0xb9c5e980a50092 0x29657680250006 0x1f34337872b079d 0xec470580690b9a) (w 0xb9c5e9861d06ee 0x29457680250006 0x27843208f708153 0x35c19d8fdf1eb2))) (q (q (w 0x1b3c034809d1f92 0xddc1d88df51d76 0x2f4c16d861d0766 0x2bb4012800305ce) (w 0x124052806b1cb2 0x3d3405481719296 0x2a65768025074e 0xc173814917a5)) (q (w 0x3f7a0a4caed004a 0xcec19c8fc90ac2 0x2f4c16d8f4d047e 0x2bb4012800305ce) (w 0x27d20edc0a9014a 0xf3e52b833b1532 0x2bb41d381711e99 0x3aec7e44171804a)))) (q (q (q (w 0xb9c5e982db079e 0xb9e57680250006 0x2a4c6b986852099 0xb9c28a8ce719ba) (w 0x76c7b881711476 0xddc1d88e0b00d2 0x2a4052853d0c3a 0xc03583a71e9a)) (q (w 0x18b2052c02515da 0x1c44cd81a91ede 0x222c43188091952 0x421456384a1143e) (w 0x241c24f8499010a 0x14d427984ed122e 0x2a64848539020e 0x5c631490230c61))) (q (q (w 0x76e30985570b71 0xb9e24687b515e9 0x21ca231cfe11299 0x2b6a239c8e10242) (w 0xfd41f780251772 0x268443e45958c0e 0xa7483345a38a2a 0x3e467389a11d32)) (q (w 0x37ac141863700ae 0x1a140988049005e 0x124576848306a6 0x29d22e3c0250b2a) (w 0x14fc1168013041a 0x1c9c38884830c5a 0x1a146f5863706a6 0x9840098cba841b))))) (q (q (q (q (w 0x18b4183829b0cf2 0xa0c66e8ce7171e 0x18dc6f5820d005e 0x4c402b859515da) (w 0xbe2e380250d0a 0x32c106c5e90f65 0x16ec104835d0a7a 0x1a470d8ba3140a)) (q (w 0xe6c764862f1446 0xbc2c383a90756 0x4c454a896315da 0x3b221cdc0250d0a) (w 0x7ec18886111dca 0x33741cd83a48b2b 0x2bb42ca86850262 0x2c1a1cdc025005e))) (q (q (w 0x299c5678ba319ce 0x2bb401786bd0736 0xe6e36380250d0a 0x14f40658d050b59) (w 0x2b3c7c18ba30c22 0x1a140fc8a671a7e 0x8322e3caed004a 0x14f450285bb0412)) (q (w 0x18bc51180690196 0xeac1ae8bbb1d92 0x171c1d28dad0752 0x1b1c2ca839b11ee) (w 0x2bb401785870706 0x1a140988a9519ba 0x2f5c697420d804a 0x8346b985150a1e)))) (q (q (q (w 0xbc5768cdd152a 0x83601286850262 0xd8c53a83051c35 0x174c572852a860b) (w 0x3ff473c8401022a 0x16ec3108d550092 0xd643178a231fae 0x28142f4802f0696)) (q (w 0xc14270820d0c02 0xc940128aed0c7e 0x2b6c393802f9776 0x2bb40a3863f1726) (w 0xfd401286850262 0xc160128dd7041a 0x15bc78f835f0649 0x3b8c0178ada8697))) (q (q (w 0x2bb431f86850262 0xbe0128dd7060a 0xeac4fb80831f05 0x283478180690772) (w 0x100429487930f1e 0x12645118ffd022a 0x16ec31086231c6a 0x10ec2ae8e79113e)) (q (w 0x3f5c017853d0882 0x2ffc31f8a050696 0xc147718aed0662 0x9434281311bae) (w 0xe92017c20d07ee 0x94192835d0336 0x1692041c6c71dbe 0xfd42b480830746)))))) (q (q (q (q (q (w 0x20e017820d07ee 0xbf443f81211cf1 0x288c0dd84ff13ee 0x66e0a3802507a6) (w 0x1247fe8c291cf1 0x98c4fb4305804a 0xc1424e83b7010a 0x1d644d589a90336)) (q (w 0xe747c18a050786 0x110c21e83250746 0x2b6c5dd85e90c02 0x1a141988edf0106) (w 0xe0c10683f7004a 0x1c9a017c02f0d8e 0xbc0658083888e 0x2422017c025041a))) (q (q (w 0x3fca0cdc917095a 0x12b447f420d8a2a 0x5c4630862e860b 0x8240aa85d48697) (w 0x3f5c5028a23022a 0x3bc53a415585b6 0x72453a435f81e2 0x3c541e182db0eb2)) (q (w 0x3f5c5118f83022a 0xe0c198835d06a2 0x39e460f853d1d76 0x2bb431e8bbb0aa6) (w 0x943428131144a 0x35247c141c9805e 0x288c03481150756 0x39e475d838302aa)))) (q (q (q (w 0xb6c2dd86030bd2 0xfec2868fd714ea 0x7247fc80cb088e 0x2eec60f85531726) (w 0x4c45128aed0c7a 0x55601780250d0a 0xff43db87d11559 0x41040f680a3008a)) (q (w 0x3c0455f8f7d0942 0x27dc57581111ffa 0xedc1958f8300d2 0x5541d483b505d2) (w 0x143453a8fd7140a 0x9142dd862107f6 0x17a42238603047a 0x39e40e480cb1ff2))) (q (q (w 0x14f460f85531726 0x3aec1c186331776 0x18f431b86850262 0xbc0128a2515da) (w 0xc440418594808b 0x18dc0228325061a 0x13545128ebb15da 0x19e2017c025005e)) (q (w 0x1a345a781311bda 0x386c0ff8df0808b 0x11ca022c0450282 0x149c2928da31bb2) (w 0x2542041c5251c62 0x194425689491bca 0x55601789f28223 0x7266f28a5b1895))))) (q (q (q (q (w 0x2e220ffc42d04e5 0x9ce2058b271d36 0xfec188c6410d9d 0x388c37b435199ba) (w 0xe6e6eb802486bb 0x1fea1e9c283050a 0x1a54365442d899a 0xa0c66c859707a6)) (q (w 0x1fca21dc1fd050a 0x6242e8866d0c56 0x2a5421d80490d96 0x9f414182852012) (w 0x10ee66c859b0b2e 0xcc47c181c102a9 0xe445d83811232 0x75c573800d1f2a))) (q (q (w 0x127459d81af0cde 0x196c309843d20a6 0x120c26280811556 0x6be365867f0b3e) (w 0x2dfc1d78dfd11a1 0x123c35e877f11d6 0x24247ad85c1172e 0x11ce486890b1226)) (q (w 0x13fe4c580d911c1 0x6ec047878105dd 0x3dfa047ca5d1ea6 0x23c0e08e4d2042) (w 0x17a401184ff0802 0x5a472f408f8cb6 0xedc73c88fb1f9e 0x23e04783af1b36)))) (q (q (q (w 0xebc0e0833b11c5 0x114431688fd1322 0xebc7794451889a 0x23c42b88470382) (w 0x1a4365867f08a2 0x59c436408f8d7a 0x20cc1d781bb11ea 0x70419d834911b6)) (q (w 0x59e4b7884d1fe2 0x7047fe83af0ca9 0x11cc0b3808f12a2 0x19fc2cf865b0bd2) (w 0x359a047c0690d96 0xf84579867d0652 0x2aac1f3801107ca 0x7f40d786cb011e))) (q (q (w 0x23c2e28ba8811f 0xa1415582c30596 0x33642cb827d0506 0x409a047c43b07a6) (w 0x2fc06685e9008e 0x2c0437c8a891d3a 0x211a023c2bf0962 0x32447a816902e6)) (q (w 0x3263008a94817f 0xa066c6851775 0x1524650416785b6 0x199401241739fae) (w 0x246c731883e835f 0x18dc63184c2850b 0x26342c08bce87a7 0x379c501443b8bde)))))))) (q (q (q (q (q (q (q (w 0x11467c18155140a 0x11ce40f85eb102d 0xc92261cf9911b5 0x193483d44ff819a) (w 0x157631984a108f2 0x69a27fc4ff0049 0xf0432842818502 0x14ac2c081aa8783)) (q (w 0x1e143bf8a271552 0x165625886b28adf 0x20822e3c2b50ca1 0x41222e6c87b0a92) (w 0x285c549849d00e6 0x178e2058ca68ba3 0x129424e849b1a5e 0x16b21a9c48306a6))) (q (q (w 0x346e941ff83fe 0xf9c1f18630894b 0xb9400145ef84b6 0x18fc45e45f39e42) (w 0x13ee1fc84fa8beb 0x1c9c066830d0649 0x155429b430d9d76 0x100c687455589da)) (q (w 0x100e2df84111c02 0x245a2fec5a11da1 0x10c4284460394d2 0x49c097888a8c0b) (w 0x18462dd8b2a8c17 0xa9415c80c51a45 0x131431186130cbe 0x1314549849b14ee)))) (q (q (q (w 0x184446842b994d6 0x1cdc1d7862916fe 0xaac13e829504c2 0x184603482490cbe) (w 0x187e769894f05a5 0x3b4a31ac3b31f05 0x93a058ca2f0162 0x1b7436f872d000a)) (q (w 0xa5c179822f04d6 0x2a3439c831f063a 0x19060d587150e2e 0xc740d582f31229) (w 0x1cdc39d8a8d1582 0x19c610482990846 0x1ccc127826b14e1 0x2224482817b18d6))) (q (q (w 0x82433886410d07 0x1af41d788d10242 0x185c33280851f06 0x7c44489051222) (w 0x242c486863510c6 0xec01e8db91226 0x23441d78a448c83 0x190632080688d23)) (q (w 0x2f9c240c5830901 0x15bc6ce848f0956 0x17041da88d10242 0x28405788091212) (w 0x2444042890b0c82 0x36e4489801f1112 0x18d4431803b007a 0xec47c144ab921a))))) (q (q (q (q (w 0x19c434181aa8c83 0xc743a786bd1582 0x24141048b73021e 0x1a4348882b121a) (w 0x185c33280850c82 0x18d44318913003e 0x14e42ac82fd121a 0xf46dc84ab0072)) (q (w 0xec447546718076 0x20244848bed02fa 0x18d443180a1015e 0xe429c853d121a) (w 0xf4338890f0956 0x5a41cc88488143 0x2c42274683921a 0x3aec0e180c514ba))) (q (q (w 0x218c0b488490d06 0x2d43388cc3121a 0x12ac02480a10c6a 0xec01e8db9075e) (w 0x1ce476680b0816b 0x69c4fe87170336 0x330c31a8863010a 0x243c01c85390a7a)) (q (w 0x82425580490ce2 0x36e448983af11a2 0x284034803b007a 0x245a058cf83016a) (w 0x128425b8c4d1992 0x9ac12740b5920e 0x1ccc3768299052e 0x16c40bd8c6b0f52)))) (q (q (q (w 0x234410480b513fa 0x202435e88eb075e 0x28403480b10146 0x14e429e8671121e) (w 0x185c042890d0956 0xe400f8889120a 0x36e431a88631226 0x180a01ec03b007a)) (q (w 0x2a6c050c5e90bd6 0x82450f891b14ba 0x2cc05c868b0d0a 0x241c7c183b100d2) (w 0x19e433f88d1007a 0x4d427989071a9e 0xf444581330c16 0x3cba058c913020e))) (q (q (w 0x1eec37682990492 0x82428e85d907f6 0x1a407a86790b76 0xec4528827111a2) (w 0x102c24b8f83075e 0x2c429d8d5d07fa 0x241c042888b09e6 0xa22058c913007a)) (q (w 0x1cc038809f14d6 0x160c1d98f62816b 0xa5c05a8909091e 0x1ee43768a270f06) (w 0x2142dd85d90f76 0x2cbc48980b1121a 0x244c46880b10412 0x18f45c640b98f2e)))))) (q (q (q (q (q (w 0x8342fc44ab920e 0x12540e4891b1886 0x245c14480a907fa 0x120c48989070572) (w 0x190403484ab0c66 0x2e2420580a8841b 0x83624184ab041a 0x2a41d783fd0171)) (q (w 0x22cc0be853d11d6 0x243448b82890a0e 0x18dc404864100d2 0x16ec319820d121e) (w 0x1cc0378b2f0c5a 0x190401e80b31382 0x1842037c48310c6 0xff44898e990c72))) (q (q (w 0x19e429b851707f6 0x14ec205890701de 0x1ce44580f101d2 0x245c500835f1235) (w 0xff424a849700e6 0x14ec2dd867f0a7a 0x3a45e486790a6e 0x222c05880ef01e2)) (q (w 0xf4042806f013e 0xc32037c9130c82 0x3314840407389aa 0x131414440a98c6e) (w 0x2e4c78b40b1898e 0x2e63428b430e4e 0x10346438bf31b71 0x117465440ef8312)))) (q (q (q (w 0x5f6824841701e3 0x8366528e0107f5 0x8ca15cc64514d1 0x21da186c2b30116) (w 0x9224bc81b0116 0x1a1434944ab9b72 0x14761d7802e8a2f 0x8ca2fcc039163d)) (q (w 0xdbc0f088f911da 0x69c3768a97052a 0x180e2d687a9144e 0x182e1ba836d0acd) (w 0x2c9c82946119282 0x240c4a0887a8c6b 0xa5439d8a8104ca 0x240c305887a8c83))) (q (q (w 0xdb4430460b903e 0x182c2a18a970c06 0xacc7be436d8c82 0x205430888f68c07) (w 0x115c1a7460b90de 0x190658390908c23 0x304426086450c6e 0x191600583af076a)) (q (w 0x2d142b385a1017d 0xfec264868b1efa 0x9428e80110c26 0xedc4fb83a91f06) (w 0x184431b83b500d2 0x187a338c3af0c8a 0x19c230fc4c105aa 0x2b3c30f81b50706))))) (q (q (q (q (w 0x4400583a904c2 0x18dc1da80250a3a 0x2b3c338461f875e 0x1a2c6f58a670706) (w 0x18dc012801107f6 0x19c630f86450c22 0x3364305858706d9 0x41bc3018085011e)) (q (w 0x187c33882d516ae 0x184466487c51cf2 0xed47c180690c8a 0x441d483b7075e) (w 0x23e1a780250a3a 0xb563508f050fdd 0xdb6207804f0895 0x1a2301c2b51169))) (q (q (w 0x187e301860b876a 0x17a42f587f71409 0x55451e861f0c8b 0x14f42db8a4f1406) (w 0x280a2dbc4a1011e 0x19160aa808f0c8a 0x28f432285430c3d 0x293c0478a0302aa)) (q (w 0x1f1425086719cf2 0x229c50145b78b6e 0x318c36686330706 0xed45b685b50d16) (w 0x293c2db84c70312 0x94250808f0022 0x187c29e87c48b6f 0x23c5018671147a)))) (q (q (q (w 0x187e32283a91f06 0x744131808b1ef9 0x1d8c1a48fd7038e 0x289c131c2b502aa) (w 0x27dc15a86530fb2 0x187c1da83b700d2 0xea47c1808f1406 0x152416a461f8c8a)) (q (w 0x7ec08142d58692 0x13c307824302be 0x165c54a80ef06da 0x2fa40e381d10b72) (w 0xedc03482d51fae 0x345be83b51cf2 0x23c501851d0022 0x19141d48f8302aa))) (q (q (w 0x304430885f9004a 0x34dc1d2404f8b6e 0x146c0af40ef8d9a 0xcbc17180ef19ce) (w 0x1a44ea81c30662 0x40e1da868b0752 0x40c7eb82d50c15 0x10c01b854307f6)) (q (w 0x12745028e79081e 0x3df40518e8b1a32 0x187c0278a3d096e 0x442fc8c110c22) (w 0x5540478a03004a 0x16dc32283a91f06 0x19ec7eb4037875e 0x112439b815f1552))))))) (q (q (q (q (q (q (w 0x277c10083271062 0x41bc2068d0f1406 0xfec10684e101ce 0x644308867d1cf2) (w 0xc00d8feb0b7e 0xea47c1815505d2 0x13e1d783b713ee 0xcbc5018331062d)) (q (w 0x13c50282211022 0x9f4533867f0d16 0xed4034826103f2 0xea417481551f06) (w 0x9241d7802f006e 0xebc01b8c3d004a 0x62455f85b8809f 0xfec1258a3d177a))) (q (q (w 0xdc34586c10cda 0x18f42df81550036 0x23e1748003075e 0x28f40e882d51fad) (w 0x92c10880b300d2 0x13cc73c83b7076a 0x17ac047867909e2 0x6c31686371406)) (q (w 0x28141d48f8302aa 0x30f417480030b7e 0x23e1d78037009e 0x159c7be81d102e5) (w 0x138433686cb0706 0x1eec2ec40a382aa 0xff467682011c5a 0x3df4573832f0116)))) (q (q (q (w 0x1a3408281d102ae 0x39e4051867901ea 0x13bc25f8187017e 0x28f454a8c630b3e) (w 0xed412589f700d2 0x55400d8037076e 0x28142dd83a91f06 0xebc17480030b7e)) (q (w 0xba400186210c22 0x2fa48238a9c8147 0x1a2c0c485b90a7a 0x1b2451e83830cfe) (w 0x1884051824b0d9e 0x6c2df808f0c22 0xdc61e82e90006 0xebc1d48f8302aa))) (q (q (w 0x8348188a04811f 0x92a051c1550a7a 0x28c7598a3d01c2 0x641da8069056a) (w 0x1b04319863f1406 0x365460e8b3b0cfe 0x23c33b8c790c56 0xba400181551f06)) (q (w 0x13c61e801b0752 0x660128037075e 0x9142a4815f1fad 0x31745578dbd0a4a) (w 0x1f3c2708513042a 0x194433a8e790dae 0xff43458cf71932 0x351c24f82110942))))) (q (q (q (q (w 0x18cc31b8a03056a 0x2cbc314817100d2 0x55400b8c1d04ba 0x941d783a91f06) (w 0x13e00c834f08ba 0x7245138c0304c5 0x114450187d90bd6 0x2d431686330c6e)) (q (w 0x3e0c0aa86d700e2 0x280a047ca0508ba 0x133c0aa8b6d0392 0x2a5431683fd0c66) (w 0x2dec80f8d450646 0x1a44fb808f1f3e 0x92c51e83b5076e 0x55400b802f006e))) (q (q (w 0x6422e83a91f06 0x13c2df8a050b76 0x661d7834f004a 0x13843278b710a55) (w 0x39e40348675056a 0xed41fe8ed50bd2 0x36e45798dbd1ada 0x16fc7728fe7042a)) (q (w 0xea47c18019020e 0x280c31f8633004a 0x13e1d7834f0c6e 0x3f5c09a82d51cf1) (w 0x131c80f81d1187a 0x1f645138fed1efa 0xedc03489f71bce 0x92c2f58a3d076a)))) (q (q (q (w 0x18dc501804f140a 0x6408380370c66 0xebc1d48f8302aa 0x16ec047404f869e) (w 0x3f5c0928c3d1d3e 0xea47c18e7905aa 0xed403480190656 0x92c51e83b713ee)) (q (w 0x17ac012834f006e 0x23e1d78155140a 0x28e22e8d450c59 0x3f5c501834920e1) (w 0x4d40928e79011e 0x318c0c480a3187a 0x6401b824b147a 0xebc1d48f8302aa))) (q (q (w 0xd3c0278a11004a 0x30f46a78e12811f 0x23c2df8cf508ba 0x941a7804f1422) (w 0x6600c83af006e 0x9201bc9b11ca9 0x13242fc404f85ca 0x2d64ce8a32811f)) (q (w 0x3866b385331ab1 0x39e70e8e1b1b15 0x174414f8e0119cd 0x3d602484170932) (w 0x3d459389a120b1 0xa7413040f58092 0x115c31c847d0cbe 0x1aba081c4bb1d32)))))) (q (q (q (q (q (w 0x10fa082c609176a 0x274429a4125a0f2 0x20d45908978826b 0x6c42d7415791ba) (w 0x5ce2008e7882bf 0x61e1cb86430d9d 0x1b52025c04b0175 0xcdc36e856b02c6)) (q (w 0x58e2348a2a8177 0x3da0c8c33f0639 0x33bc0ad40f78a92 0x3354000845482b7) (w 0x83c39287770812 0x152c2c98531158a 0x2a042d885af182a 0x1d7c3b08ad31602))) (q (q (w 0x16c2000c4ad0eb2 0x2aa43cf85290fd2 0x2f720d8c7151356 0xa94633420f87ea) (w 0x1b3c64e862d0146 0x115c24d8a950c7a 0x20bc4168b8d0aae 0x20b44178189014a)) (q (w 0xec47eb42118aa2 0x1a6c33f8564842b 0xe0c36742218fde 0xad411089c9078a) (w 0x14f431e821500d2 0x20fc2f5882d171a 0x84424180490ab2 0xadc16042159056)))) (q (q (q (w 0x209c37787fb0412 0x8541d483ab03aa 0x20fc2f582110aae 0x22ba108c8370ab2) (w 0x15442ab8211105a 0x18e40ed42118ab2 0x84441d8ba909ae 0x15444168b8d0ab2)) (q (w 0x20ac52e8a9c83b7 0xde413083b50756 0x2b3c1c185f508b6 0x1b3c2df867f0c52) (w 0x14f445785650c7a 0x20fc0ed85b30aa2 0x155c4168b8d0ab2 0x13b409241db814a))) (q (q (w 0x8465b185b91c0e 0x85640182731045 0x1742110c3f704e5 0x9162628243882e) (w 0x1784075832b05d9 0x356c2768b4f0a6e 0x3d42dc8e070996 0x12450b821481d7)) (q (w 0x84454a85970b6a 0x940ed882d01d6 0x8561d98fd681d7 0x32603980c915b5) (w 0xebc09e90850e31 0x12425f880316f6 0x76c4168a95004a 0x308212ecfd7042a))))) (q (q (q (q (w 0x6241d78d5b09da 0x16e47eb8215105a 0x10b2131c1db04ba 0x30840838d5b0f16) (w 0x3ac41d882d0a6e 0x16e410a88211056 0x1cc52e8263105e 0x20da131c1db04ba)) (q (w 0x17a42f5863d046e 0x1d8c36787d50006 0x75c15f8399195e 0x98c27684cd0ff6) (w 0x3f5c415882d14ba 0x20ec2dc84a1042a 0x974039883f01d6 0x947eb83af03b6))) (q (q (w 0x1c020edc3a701d7 0x3f5a10ac08d0e7e 0x2eb42b941db83b6 0x2b1211bc63719ae) (w 0x9212ec5890b16 0x18bc01242638a2e 0x201404688d684e7 0x207c0468950853b)) (q (w 0x25d42f58156853f 0x55e4bc8d8912e2 0xa5a152cdbd0049 0x2a341018e55045e) (w 0x80e38b87390e2a 0x42820edc10f03b5 0x19f4012422f82d2 0xb5627085bb0583)))) (q (q (q (w 0xaba171ca391cf5 0x306c01242af9aea 0x1c7c3a9838e85cb 0xc9e1d38e14862f) (w 0x2892195ca750049 0x76c720432f8092 0xc5288f2083b7 0x921a4c013001a)) (q (w 0x166c4d3436d894a 0x22fc84380e6871f 0x102684a889281cf 0x247a207cacf0049) (w 0x92216c867013a 0x1a34012443f8d12 0x114633b80248893 0x9222dc6750049))) (q (q (w 0x16fc01244698cf2 0x1296528802488fb 0x9225fc66f0049 0x19b401244cf8ce6) (w 0x13be342802489af 0x92289c68b0049 0x13c401244ed89da 0x13ce279802489e3)) (q (w 0x9228bc6870049 0xba401242eb85d6 0x146e33285c285d3 0x92063c0c70049) (w 0x318c012451d944a 0xf261e480248a4b 0x922abcc910049 0x277c012456b99ee))))))))) (q (q (q (q (q (q (q (q (w 0x3fe07f80248b27 0x922cdcbb30049 0x33d401245b798f2 0x170e44f80248b7f) (w 0x922e8c8c10049 0x200c01245e19932 0x184667880248c13 0x9230fcde30049)) (q (w 0x2b34012462f9c02 0x19b663680248c8b 0x92337ccf90049 0x34ec01240cb8196) (w 0x19ce6ac80248ce3 0x9233acd1d0049 0x1c9c01246779d76 0x19ee70b80248cf3))) (q (q (w 0x9233ecee50049 0x3b240124683983a 0x138e27180248d0b 0x92343cbc70049) (w 0x2f5c01246899fd6 0x1a367fc80248d17 0x9223fc47f0049 0x356c01246919f56)) (q (w 0x1996332904e8d27 0x9234acf9f0049 0x2eac01240498092 0x1a9e83e80248d37) (w 0x92358cf070049 0xd8c01246c79f9a 0x4c6098802486c7 0x9236bcadb0049)))) (q (q (q (w 0x4e4012416d82da 0xd5e1ab80248273 0x9205ec0bd0049 0x5640124197832e) (w 0x1b966af802482b3 0x9226ac4d50049 0xc94012435f86be 0xf4e1e98024864b)) (q (w 0x922c7c58f0049 0x33401242cf859e 0x9c61388024819b 0x92022c0450049) (w 0x3d4012434b8696 0x17f62fe802481eb 0x92201c4030049 0x83401240b98172))) (q (q (w 0xf601e8024841b 0x92070c0e10049 0x1554012407380e6 0x12e625c80248aab) (w 0x92037c06f0049 0x84401246eb9b6e 0x32606480248423 0x92377c8430049)) (q (w 0x39c012432f865e 0x39e7a98808804b 0x1bc6511833b02a9 0xaac15a906f1329) (w 0x9e405d83908de7 0x289c58083c50b8e 0xcdc3d487a31392 0x260c49e88ad0666))))) (q (q (q (q (w 0x28b237dc2b50676 0x1f040f885f704de 0x194c236843307da 0x22b458087390b8e) (w 0xfb615a8983127a 0x70c42b838d0175 0xfb43af8717078a 0xad437d85b10b5e)) (q (w 0x132456184f907d2 0xcdc25084c7143e 0x22b45a48b230666 0xbbc19d8983127a) (w 0x258a05dc315077a 0x2a940d543ed9e26 0x10ce0e981da8357 0x38e32880e30c9d))) (q (q (w 0x2342236cd9d11c1 0x220446f830d074e 0x2f0414044f991a6 0x235426084c919ba) (w 0x18cc72188d08503 0x17ac0af864d056a 0x144c287868b11c2 0x239427c8805143e)) (q (w 0x1e8c5138b010502 0x128446a85af0f52 0x3db20afc587051a 0x1ea43cf88d71c06) (w 0x288c5e985af02be 0x217c25088e911b6 0x1364196415f8b0e 0x209c1ac84431df6)))) (q (q (q (w 0x2e436b84ef108a 0x57c7e3871b1436 0x234c44088df0b4e 0x26842c3885f0942) (w 0x380c46b847711aa 0x1241d388d10046 0x11b205cca2311b6 0x10e4402807f0b26)) (q (w 0xad426688450886 0x2b5c2cb859f152a 0xe9c46880b911ba 0x235c70180490046) (w 0x128446a888111be 0x236c35c8bd31446 0x18c0668e2080ff 0x23740af8f250dae))) (q (q (w 0x2f4c03f84831252 0x11dc46a89a111b6 0x234452e843a80ff 0x1af4467859f074e) (w 0x209c474885f032a 0x236c0db8e230046 0x1ac2108dae8173 0x23820afc8d5171a)) (q (w 0x1d8c2f584ed18f6 0x3acc25088e5057e 0x23540af85b916c6 0x2974511859f100a) (w 0x72c05c81cd11a2 0x13b40c440b991d2 0x1af41d888ce82bf 0xcb61d3846a8503)))))) (q (q (q (q (q (w 0x274c2cf8b5f195d 0x22c41b38a230eba 0xcb414088d114ba 0x201429e88e911b6) (w 0x17a43b142818396 0x1ab435482bf0662 0x914759851111ca 0x310c25088d518f6)) (q (w 0x26ac5698214848b 0x23441988af6842b 0x10fc1ab81951d22 0x8e40128c830ada) (w 0x17945d48dc90556 0x23847868557017a 0x217c46a83fd0802 0x842012c0230c92))) (q (q (w 0x15640248e070aae 0x414303830e817b 0x2e2082c1c70b3a 0xc3e01780b9838e) (w 0xaac15f812911c9 0x1d641e18b5d0706 0x293435c89ab11c6 0x20144678a5d11b6)) (q (w 0x217c18781cb053a 0xbc0e688d1036e 0x8543ac430f838e 0x22c42508367065b) (w 0x22c21abc3b10b72 0xd5c0ca8e710762 0xa0452e88d70b3e 0xc3c0db885f0172)))) (q (q (q (w 0x73446881cb100a 0x15fc46d4357838e 0x2aa4544848f0a56 0x65438087150e2e) (w 0xa7405e80250046 0x6dc42f88d511ae 0xd5c0e381cb100a 0x158c2d98138804b)) (q (w 0x9426281050ad2 0x960e688d506ae 0x1564122847f1d65 0xd047b540bd91aa) (w 0x39c42d58f01068a 0x22c42cf80bd032a 0x220446f80b90762 0xda40db885f0316))) (q (q (w 0x23440e58805061e 0x940e38827039a 0x2d7419683ea8173 0xc3c65784ef0502) (w 0x73446882bf038e 0x12c40db885f053a 0x9447280b911ae 0x2d7205ec1cb100a)) (q (w 0x6dc42f8281065a 0x73446882bf038e 0x239405c88d70962 0x4160e58805004a) (w 0x1f3c1e38b9f086d 0x4142ac82150eb2 0x234415f81b710be 0x2e446b84b1039a))))) (q (q (q (q (w 0x72c402802511ca 0x16cc2da8046820b 0x1c0405e87170b32 0x235c14e8105032a) (w 0x234401288e50172 0x72c40281cd038e 0x960db885f11aa 0x61c13f8b3b15d9)) (q (w 0xec46b340478d9e 0x2e600883e10d4e 0x2f67a680d91f91 0x2c9c1648fbb1676) (w 0x1124289867f02b6 0x41627786c504aa 0x2a417f86590179 0x56c08282c90586))) (q (q (w 0x11c362867f0172 0x13bc22482550282 0x1a9c0ad40478582 0xe8c321839a8173) (w 0x8c19d861a820b 0xc540528e591e9a 0x1b3c2cf85870273 0x190c1d186cb0cfe)) (q (w 0x28f20dbc1051f92 0x2a042d780770702 0x1d842508b271c1e 0x85619d83c70382) (w 0x316c484803d16ad 0x243c40483811b9e 0xf622682151f06 0xf1c35e83330721)))) (q (q (q (w 0x1eec4e48f55125e 0x2c9c32d85e90baa 0x207c7268dcf12a2 0x246c4b7898b12f2) (w 0x12fc01e8983115a 0x1a459d840f0b76 0xb0c7dd8351089a 0x29f476e82ab0596)) (q (w 0xc540db86170252 0x62c13481f903fa 0x167c2c385fd020a 0xe8c365867f0d9e) (w 0xe9c05c403d8c86 0xc541d1803d0592 0x16d42d2403d8c86 0x14640ad83f10cbe))) (q (q (w 0xb2432186cf0d96 0x27b443040b9873a 0x211c47a88f711e6 0x2e2082c3150046) (w 0xcec50e40b9807a 0x3e0c6e885e9036f 0xda405c815515da 0x16948468aec842b)) (q (w 0xa0c36786cb0a32 0xf43218369042a 0x4e609c8fc8842b 0x240c1418c71036d) (w 0x91632181870d9e 0x14642d284770179 0x190c57683970d96 0x85412280b9007a))))))) (q (q (q (q (q (q (w 0x1a2c141881084ab 0x1694289850f1bd6 0xf41228255211a 0x42347a64245842a) (w 0x1b3c36585190b4a 0x190c12288eb072e 0x85610a80b9007a 0xe6c122c397005d)) (q (w 0x2bb210ac643042a 0xe5c5338811081e 0x19fc61786430506 0x9146174255842a) (w 0x85610a867f04aa 0x2bb2122c16d09a9 0xc54353810b1b8a 0x42e1b48215048a))) (q (q (w 0x5547c186f10381 0x19fc1b480b9062a 0x190c08582830d96 0x2ea415c861c84ab) (w 0xa0c12a865909a2 0x85432185250216 0x1a9c5d4865e8217 0xda408586cf0506)) (q (w 0x8543218525062a 0x381c29e8a9c8217 0x240c17b88eb0cfe 0x14940c386c911de) (w 0x70212ac2450c86 0xbdc475887516a6 0x271a13fc6431206 0x8247a68dc30142)))) (q (q (q (w 0x19fc06c80a19226 0x1a413f83970d96 0x95454a8b5b1a86 0x190c2928ba90216) (w 0x2e418a8215048a 0x1ae403e824e8503 0x1c3439c81930532 0x22c73d87130e2e)) (q (w 0x2024177872d02d2 0xcd40e881bb0dba 0x8241408b73067a 0x222448688491226) (w 0xf413480d91222 0x19fc6a180690b0e 0x2d6c13f83970d96 0x14945d48255152a))) (q (q (w 0x2e410a82450216 0xbba03ec643062a 0x7440dd80e70522 0x29a206cc31516e6) (w 0x3f244d48dc31172 0x393406c83c30eb2 0x9fc03e891b1316 0x2ea45ad8d4300d2)) (q (w 0x9143218525152a 0x2e410a810b04aa 0x1f632185c5062a 0x3e0a06cc6430b89) (w 0x1a433f891b0142 0x2ea454a8b5b1a86 0x1b3c365851901b2 0x190c03e83830736))))) (q (q (q (q (w 0x89c59d40a18172 0x17a44c58e4d078e 0x29a40e082ab1f76 0x190c0fc81fd1b8a) (w 0x1a433f80a1017a 0x2ea454a8b5b1a86 0x1b3c365851901b2 0x190c03e83830736)) (q (w 0xb8a050c0b9062a 0x25bc726829702d2 0xc5419d83bf1de6 0xcf418b40bd8116) (w 0x2224486891b0d7a 0x39c17780bd1222 0xbec5b981d10376 0x2d6c6a180690142))) (q (q (w 0xc5406c8a951752 0xe6c05c803d04d2 0xe0c36786cb0a32 0x4e2050c64300fa) (w 0x146405085a5211a 0x1b2c1cd85870cfe 0x2e403e83830d9e 0x1b7a01ec643007a)) (q (w 0xc6418e80db05f2 0x25e454283c680fb 0xd6c00a40a19236 0x35bc6b340b986aa) (w 0x3cca05ec00b002e 0x127a06cce61056a 0x2be05782a90bba 0x9e411a82fb0721)))) (q (q (q (w 0x30ec5198e610c06 0x2c043d489c9095a 0x23a2085c79b0f46 0x274c546869d063a) (w 0x64e137824e8273 0x1aca0ddc5871869 0xeac19341c1896e 0x88422c8a9e83f3)) (q (w 0x8562a18abc83fb 0xf02110c2b71df1 0x2e8c319838305de 0x218c2918c730d9a) (w 0x2122113c3e510ee 0x1a442b87fd166a 0x6a41d881691782 0x2e8c0e385f1034a))) (q (q (w 0x10401f84ab020e 0x1bc211aca271392 0x204c1e3830d0f2e 0x8d444c8965121a) (w 0x1f3c4e48aaf07ba 0x8d608386510fb2 0x22c4c38209006d 0xec45d180c707d2)) (q (w 0x239440d8a0318e6 0xde020803f0956 0xdc11a863318e5 0x2bc63940378046) (w 0xaac14480690762 0x74c020803f006e 0x128411385f90942 0xfc25581d30bf2)))))) (q (q (q (q (q (w 0x2c24f83f908c2 0x50c020803907ca 0x370427a83f70a22 0x6405b80ed1976) (w 0xdc26f85f8806f 0xfe41fb80190286 0x127a01bc0ed09ea 0xe4020800b08c2)) (q (w 0x640a18037168a 0x13d428883f91b82 0x2584431403781da 0xec41d3878f00d2) (w 0x150c2f589f70a4e 0x21dc437807310f6 0xfc255810710e6 0x24405d40af8082))) (q (q (w 0xad41048a711f1a 0x8c55e90391576 0x27b482140bb8942 0x2ec468891b0a86) (w 0x262a05dc6bd0046 0xe9c03480bb042a 0x2dc01181070762 0x41200fc4a1003e)) (q (w 0x7c0aa8a230386 0x74404784e10d7a 0xfc25580b7006e 0x1cc00c81430082) (w 0x2bc0768cbb1b82 0x2c27a83f908c2 0x128401c8041093e 0xdc0e8808f0bf2)))) (q (q (q (w 0x640a18023016e 0x3b465d8dc109c2 0x25bc10a8962803f 0x1b248318068815f) (w 0x12ac4b88a3d0762 0x25d44878041007e 0x2bc00f8ac312f2 0x14440838073039e)) (q (w 0x2c27a83f908c2 0x128401c8041093e 0xdc0e8808f0bf2 0x8c65d8dc1016e) (w 0x138400c80ed0286 0x2cec192860e803f 0x7dc1fd80530896 0x7a40f981ed03ea))) (q (q (w 0x90c3a58c4d027a 0x3b41f28a1f029a 0x13b4299852f0032 0x124c8084037803e) (w 0x41443188d950c1e 0x1060f481f303da 0x882029c63f0c59 0x21b4409896b1622)) (q (w 0x1c5c6498eac811f 0x2be04281a914e2 0x21ec10485eb0e79 0x2bc42f887310ee) (w 0x2e412340af810a 0x5405782ab0512 0x11e41fd844300a6 0x1a411284a10c66))))) (q (q (q (q (w 0x2ac03884990c5a 0xf94020845d03fa 0x11f46b3404189da 0x1114660405382fa) (w 0x2cc57389c108ba 0xec435e8886816f 0x2e607680ab1136 0x41c05c80b70081)) (q (w 0x14c01b84ed01da 0x7c2978533025e 0x1b5a020c3e50032 0x18b423c83fb0886) (w 0x2cc57389c108ba 0xc9205bc3e509da 0x2dc05581f303ea 0x14bc07683e50082))) (q (q (w 0x7c09780370a66 0x3f140e28d728083 0x2e414480ae8173 0x1a405b84a10c66) (w 0x1c424c862d09ae 0x117459781fd0156 0x41c02081fb03ee 0x14c01b84ed01da)) (q (w 0x7c2978533025e 0x141a020c3e50032 0xec41c0806902c2 0x1b0c31986bd110e) (w 0x743d5862b08a2 0x7b46a7889d1136 0x1174593875703d2 0x4bc020849f093a)))) (q (q (q (w 0x13b429980ed07ca 0x23a00ec037003e 0x3a020c2af0d7a 0xb5c1b282471b86) (w 0x9cc02083a70cea 0x91c33486ca80a7 0x18841d382d706ca 0x1b5c029804109ae)) (q (w 0xcc01b810700d2 0x2c9c24f803f0956 0xe40c783fb0886 0x285c1f284ed0a66) (w 0x3b400c801d027a 0x2812020c01f0a5e 0x3f5c7be8a031b96 0xaac36485870142))) (q (q (w 0x189c26b86210552 0x5546ee8a0280a7 0x18cc1558fd71efa 0x1bba038c62b0552) (w 0x91c71b866f060e 0x94c03885dd0536 0xeac52e836500a6 0x285c59384a10dae)) (q (w 0xdc51e84ed07ca 0x127c01f84ab0066 0xe40c783fb0886 0x285c1f284ed0a66) (w 0x1041d8801f0a5e 0x3b400c801d027a 0x74052801e803b 0x2cc1d88886803b)))))))) (q (q (q (q (w 0x4f444d81d10d7a 0x3b400e80390032 0xcc0af849c8067 0x7400f853307ca) (w 0xc8c1f2815e8067 0x7c00e80330a66 0xdc078806a806f 0x7c299801d0066)) (q (w 0x2ebc704401d835a 0x16dc6a3900705da 0x1a1c23e85bf03d2 0x4540c8401f87ee) (w 0xde0908bee8067 0x542020c33908a5 0x14e233814f0c0a 0x2492038c52d15d1))) (q (q (w 0x4841ee408f8d72 0x7480240a19242 0x26942a980ab98f6 0x2ce1c18ef0815f) (w 0x2de47686bd1249 0xe0c09440b98762 0xf1c77880bb8556 0x3ae40db40c78676)) (q (w 0x41bc2f4838319ba 0x3b631b865d0252 0x3c623e8adf0419 0x24c423e803d1ff5) (w 0x4561b480b9011e 0x60a0a1c0f10155 0xf5c0a1847d0cea 0x23c498811511da)))) (q (q (q (w 0x8042db8e8682bf 0xcec5fb8e5505b6 0x138c4828adf127a 0x394448e83a708fa) (w 0x1e4c3c787511512 0x57c490812107ba 0x2e445b811511da 0xc541eb83db07b2)) (q (w 0x219208ac08f1262 0x2dc08a815f8766 0x2e1c08387ca822b 0x18c063893c82fb) (w 0x27241eb84831d32 0x1eec05b83a7120a 0x8241ec83df0bb2 0x45449680b9116e))) (q (q (w 0x2474728815e835b 0x1ee43c183db035a 0xf7c10485d9016e 0x24b405c88b707b2) (w 0x1bf440541ad822a 0x1224482891d0566 0x3b4c09484a10726 0x6b412482930556)) (q (w 0x1bb43c180b70c6e 0x8242ec87bb0f72 0xf6c1ec80b9116e 0x3de408a892d07be) (w 0xf7c1ec8b2a822b 0x35b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,436942665992095992667242488635774919524381),(1,1917106),(4,14794586003383372562438),(7,98967590600839),(10,98967590600843),(12,1695927),(14,14161666199),(15,39050758157558347525740944475276066950),(17,14362787926),(18,123707273224246),(22,1945617168411000880),(23,2039994),(24,8855446079355061403737),(25,11437526309087280939033),(26,72846304000435343800713398),(27,26296534919090934823247901),(30,16174653495),(32,23878683261842329021177881),(34,8117544785714951323816),(35,606663465738371774672086155319),(36,14832820430),(37,45199106591100377962499118894051065862),(38,37222603098597377640277616519279640711),(39,12550840499),(40,8486213898727913283599),(41,25577393817150391245302906748612830453105021763590),(42,72844864978737964648726680),(43,16712081601),(45,1121528264315601077),(49,9187564045423861055566),(52,1425454),(53,15705317591),(55,581901339631788872761827516480),(56,1035947225468428422),(57,16711909592),(58,15704932439),(62,421969577253844349444863903249165602570274),(63,8154402232967904018479),(64,13960241230),(65,846820507706706249576388157522),(71,876611),(80,1540348724801626143),(81,1062978718636040331),(82,1917143),(84,1085496717980967118),(85,127008090284239),(87,9187564043225576104130),(88,8301976199303757439023),(89,1441255792728088631),(90,34155733468823776118898735),(91,1523779),(92,1433667),(93,132506922229809),(94,571996610391708740530277302411),(95,837756402578743323),(96,8670762414705407221850),(97,299615645461810701747874029590),(99,11807001703885046292535),(100,1121523315909525698),(101,16712007864),(102,16711876777),(103,34156139256653302219358225),(104,23878683284364725808521241),(105,86448526675474818955157523),(107,2398324455051618361358),(108,4169450606597081890863),(110,155185875094005305429377127046689518272535),(112,4685796232327918672648607372558470),(113,61146921975065661993044060364001869858),(114,136904701403248),(115,9150449851753615007760),(117,1013428126544494616),(118,596758130485585072418898583607),(119,9003002005453882687644),(120,8892389116448593273026),(122,1085494518622118082),(123,12618117929805699014681),(124,75264524570041927159267520),(125,4464404830053416173606),(127,118211795460249),(128,1916992),(129,8892389103253648261258),(130,554661821994100195746759786551),(132,113647623771502378138214455),(133,18777373921609268776082294134741942300),(134,1085496717980836013),(136,911198830801286066893874798640),(137,31132754692872166214721561),(138,16173785143),(145,118477903405421912725274630),(146,8486475169637500330190),(148,132506923270320),(150,8523328117690617438350),(152,1999043),(154,75264635322574959376261330),(156,1042420473194243616039309197334),(159,1062978719843991756),(160,98968060395688),(161,8892389116448459055298),(163,123160135016604),(164,128658295873575),(165,12618009843414642122777),(166,7933054828628583522439),(169,968387729405566991),(170,1523832),(171,5030631862445970836595770831593519),(172,8154429265563201282190),(173,1085497265589026992),(174,11437274089914821189654),(175,12549906462),(177,269902968788146322503121567778),(178,837755294678491163),(179,1916979),(181,2398328957002448101393),(182,136905372737757),(183,7600743172038122463310),(184,1058470170803470504),(185,963872581751529543),(190,4482944900100228582901138181054490),(191,1825580289944514897476308764278790),(192,13893132430),(193,1085496717980844212),(195,132505916629165),(196,1013426478418354370),(199,113813212414094),(200,11437526291493953937430),(201,10994750418568285085706),(202,963870386419859479),(203,6899906536317224304774),(205,8855365002463449587776),(206,5030634338325717501101776454607042),(213,16624574865262352122691598),(214,1612345295944212527),(215,115),(216,86748065148960638346387478),(217,7084401006900166336668),(218,74962293205222906528284860),(220,8265136759850902552728),(221,1585388572453380175),(224,13577312604388260847633),(228,36574175493948582075613232),(237,1013393482733314071),(238,80273610948643),(241,282270278373146871828672757766),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(248,14905419600110310195234),(249,873791246241448070),(252,1062978719843885228),(255,32156202863227121072973691653869544403103931146266),(257,86743637538542289527496718),(258,1759395434277835278438929666337553916877439859045746032662),(262,1058472920589369538),(263,1117025214175772877),(264,72846267147486191104483522),(265,1058472916629209118),(271,819750800968704134),(273,1085481322133446801),(274,1035927981531652230),(276,69823804979456633566838958),(277,36574286196931570010882095),(278,121510196502728),(279,27505128679287941501263894),(280,819738701105192983),(281,8782530966338704686193726175043598),(283,9150670557277314531480),(287,34154552733074675485499430),(293,1035928528602734689),(295,10994736881380184383498),(299,927843788423544859),(300,972895730301067431),(302,117269494288334069109948482),(304,837765199746654346),(305,16711786684),(306,1585333595798208599),(307,1053944579064422538),(312,124259243876499),(313,136904970092726),(314,23878351220449002249248790),(315,1585388572990251095),(317,8782530970267750569991162705494047),(322,96723216019005593306497079),(324,1080969473349263407),(325,11142342353119804121105),(327,282270278373169389826809610246),(328,31132238202052500856758289),(335,9150512881256066441231),(338,129208187412646),(349,1441218405574451217),(352,15168323762),(359,1121520566794617000),(360,1085495067438227601),(362,11946188883),(364,7626800101776549316084055187292256),(368,11289920815357093109778),(370,8707921675711766184130),(371,299615645461855750389538013198),(372,12282388627),(373,12550824083),(374,837769598330101906),(375,9150449851754554531870),(376,594269252609454745176567570470),(379,9150449853955188408377),(382,1013428126947156118),(383,8560329705972183711912),(385,20106885910746344471050343242298236950),(386,8855274878243026100282),(390,1072086299601892661338254336017),(391,1013412182954844214),(392,132505916776636),(393,1040455772025577647),(400,1085492319867273425),(402,136901278662824),(405,16711827634),(407,136905037111502),(420,128655881101459),(421,1121525514999775400),(422,1288132303067013142),(423,1917111),(425,616565171925983564489291219086),(430,7626800098753644282063944331755574),(431,16711377043),(433,16711958738),(435,1441187618644942865),(438,1035946125620854931),(452,708176662587380121594640662619),(455,8634116681719883628751),(456,247606446115881701997610811420),(461,16712040636),(484,131957100650709),(487,66495384587222947348234278),(489,8892389113149185867945),(500,9150666030035837517881),(502,1117015858930720855),(513,1058472920455127178),(514,12027664488512367419398),(515,931005871429635980159749652510),(516,62265066808017147323080719),(519,129758144553130),(522,72846525446946367144100034),(527,118210990121095),(529,31131869222130632009891854),(533,891425031574052344718489354278),(534,927848736225615887),(537,1013416022721683479),(538,1062978719844016334),(543,16712114357),(548,2007221),(551,5030631862445970944704155878948920),(552,16376414386),(554,12175328519691929477130),(557,16376414418),(559,113263389532298),(561,8855473096552094556231),(564,16376283314),(569,9150620967646654177296),(574,15772475619),(576,225331384312119664761597247502),(578,134156593627341),(579,5030631862445970836599073125040158),(587,8855148803294063091727),(593,9150670557277851328681),(594,873801144060690566),(595,529900603209179365515435851790),(596,9150422813659485626426),(597,129208120033446),(604,1053966021890269378),(606,63173938059685388611739663),(607,16443531443),(609,837769589873172507),(614,1013426478418247825),(615,15235440819),(618,16711909549),(619,16443531475),(621,8265082710607321956496),(626,995414828620832910),(627,8892389117548709028049),(629,846853145309220564801958363154),(630,14430150867),(631,2040053),(632,14295916691),(633,14430134419),(634,117661972979858),(635,569517102317950776764696772622),(637,75264524660117768198791362),(639,136903694647468),(642,1085497266461548689),(644,16617236399593237087901235419493253126),(649,2007253),(651,16712114389),(653,15436898419),(654,16712040668),(658,15839535317),(664,500915750973232424705161973518060919259202),(671,121509860958346),(672,8265069173412978876431),(675,5030631862445306618670890688716847),(681,1121515618656944322),(682,118211795427478),(686,111230030909170938604486760),(690,134156191015117),(691,2398346971400487780369),(693,15168364757),(695,101250895091998261088796686),(698,74961665925842512922214550),(706,8855364983772758269967),(711,14765432989),(712,16107626608),(713,129208187412678),(714,13577312604387052888081),(717,15168413909),(721,8892375600152152965314),(724,1013430876934611147),(731,15168348338),(734,194621209395299),(735,129758144553162),(736,8486466157489234174016),(737,134155586945236),(739,13577312604387119996975),(742,9150296712869919252510),(744,9150666053678626570438),(747,103669853657478479611355161),(749,1121524965713928361),(751,15571148995),(752,15168381141),(753,71032324957188093201932482),(759,129205704024239),(761,15705006261),(762,129207784669357),(764,114363102060679),(766,14295728285),(769,34155991763778153507987503),(772,972895730905194643),(773,1499182),(774,36574175471421784959868953),(776,136904365793461),(777,9150670557827942711496),(780,132506923532476),(782,1917123),(783,124259915178192),(791,129208120189129),(794,614091105900292568730232733890),(800,71335294236808805858263178),(802,16711958706),(803,128654806810711),(805,86744892178375571109584952),(810,9150512907648506642489),(811,1917121),(817,75264524574545525981036622),(818,74962293205220706565341299),(819,222109201236019),(820,124807254859944),(821,34155733428288628411514894),(822,124259244089530),(823,15168086194),(824,136903292051637),(825,1017928976990388370),(826,15168135349),(827,16711909564),(828,16711876792),(829,8707921675709417136302),(830,129208119910581),(832,13872496542212319518776),(833,15168102581),(834,136904970133686),(835,129208120066218),(836,129208120066221),(837,134156191064274),(838,75263971208255959467368600),(840,124259243843731),(841,14430150834),(842,8302003222002041110678),(845,127243907094936548807204902),(851,13087752374),(856,1121525513992978611),(858,103366957998188231465033759),(863,1099003118413635752),(867,117659825176744),(873,9150404799260976144438),(874,14351864145614343323654),(875,16712007896),(876,14499438098204019736582),(877,14647012050793696149510),(878,14315123789751604543522),(880,14942159955973048975366),(881,15089733908562725388294),(882,136904366006482),(883,529900602323420399103912361998),(884,34156139337725794375401519),(885,8671010163818981802118),(886,3547439),(887,15839232181),(888,102266795728953),(889,74962071691111152482656303),(890,3318025),(891,931005871429744064899861381174),(892,3481873),(894,1085497266461343889),(895,3318037),(898,3449113),(899,3514649),(900,3547417),(901,1292558934397468686),(902,3416349),(909,436899197472727065),(911,14647165183078376472610),(918,3186987),(922,2398346971951317467174),(924,3481903),(928,3186995),(930,121510397894811),(936,3547447),(939,711649014735487006),(945,4169432579004432842800),(946,3252579),(947,7626485626920758319577906935300162),(948,14647165200672710262850),(949,3579082724901046706193),(950,8855279414832968810608),(951,3252585),(963,3318099),(968,3514711),(971,1531950),(973,1585329197751664719),(974,1035908187906162790),(978,1585333595798167632),(981,1080944184179867760),(982,74960116241692341310070841),(990,2398346976348290105366),(996,193528609906768),(998,15705358563),(1000,1080966172666748955),(1011,8855486620552029077654),(1018,129757137559723),(1020,36574175471427284195876889),(1024,222109000089699),(1030,571996610281023758743960379530),(1031,2398328957551734112270),(1042,2066283061724846432270),(1048,11142342363015744405542),(1061,8855446081008154804368),(1063,1771099123350428106766),(1070,1117024664621293736),(1080,1117015867252736089),(1089,819735405792378934),(1101,80273610948698),(1102,1008886590141939808),(1105,1085494517749383337),(1124,6288141257870824840332470433357874),(1184,19647221500737045271928846),(1189,15705161806),(1191,132506923434153),(1195,4169319980767008645151),(1231,1040450275608019079),(1232,121510599205058),(1236,3383655),(1237,3383583),(1241,31435871780638147534438414),(1242,9150621011627119288416),(1243,9150621011629736509529),(1244,69518842983037269615321177),(1246,9150666047626010296409),(1249,1058459725644046478),(1250,1058459725644292241),(1252,3547457),(1253,194068164837424),(1255,2941215),(1257,3449209),(1258,36574175471422335386845231),(1261,3088753),(1262,8264979067335235330075),(1264,977399330331181209),(1265,3383599),(1266,4464634536726975152184),(1268,4464634536726706651192),(1271,34155733486838173420216342),(1272,34155733468823774910734358),(1274,15201107975181051633720),(1275,12483543070),(1276,3088695),(1277,4169401058206027432006),(1278,3579064711049407315982),(1281,16107651184),(1282,15436562534),(1285,4464634531777360625712),(1286,3481959),(1287,3579064711049407315990),(1289,193528073035868),(1290,2150183023526277184971203076702218),(1293,18777373921610477701906416211834716191),(1295,954878033860771985),(1297,12483739702),(1299,3547423),(1300,15938405764483546472462),(1302,11142297321521979711530),(1304,136905372786883),(1305,1441214007528063023),(1306,1080949679992873053),(1307,16643981371),(1309,132505715466441),(1310,15033909344),(1311,16107044923),(1312,7084369463005371957271),(1313,3431504269261834280974),(1316,968386083359498375),(1317,1523819),(1322,1013423728900579470),(1324,118211527385238),(1326,1116998272919207993),(1327,8892366588004559020166),(1328,1771099123350428139534),(1329,1288059732078305294),(1332,132506923630800),(1336,1771099121151404851214),(1339,132506923581642),(1340,2398346971950243561486),(1343,963850593868234838),(1344,3514721),(1345,2892097),(1348,3481935),(1350,3449143),(1351,130881457249631660283256854),(1354,123709890822338),(1355,3579082729848245289008),(1356,3383607),(1358,4464634531777360658488),(1360,11843201539279130247199),(1361,2398324453952576495638),(1364,3449175),(1366,3247018808625449877526),(1367,3383639),(1368,1914087023150120998),(1369,10588822942266880737311),(1370,18438295717155610424459286),(1373,9150593984536427307062),(1375,8486479672687237652682),(1376,3514655),(1378,14315123807345938333762),(1380,14430003350),(1381,2398324453952106733582),(1384,2398346971951317434382),(1385,3383631),(1386,34155733468823776722804767),(1388,968388282987126926),(1390,132505916514461),(1393,1085494517078286505),(1397,31133086873890275574669337),(1398,1917114),(1399,1085484072456175761),(1403,2398328957551734079502),(1404,118211795427475),(1406,9150670557827942449320),(1407,132505715417264),(1408,3481969),(1409,9150666051479267909830),(1412,118761685926023),(1413,1040445877024571527),(1415,1035877396009836583),(1416,1035927975893524519),(1418,34154552728566677006180377),(1420,1693488165703065656),(1421,13872496542762679066649),(1424,4464580488031405129753),(1427,1085484072456282306),(1429,13208332681418425950255),(1431,129207784038539),(1435,111225640025575111036100625),(1436,13872496541113814548536),(1437,132506923581610),(1438,289712427268365146958739079202),(1442,134156593750236),(1446,2398346976349900914710),(1447,14765433011),(1448,15839494325),(1450,8486322008206566809616),(1452,111229292818681574258958384),(1454,11807033199947460124720),(1456,1612416766616289350),(1457,1085491220020134095),(1462,1080959577744744497),(1468,972895730905194646),(1469,1013428127551529110),(1470,8302003220902328230038),(1471,3449191),(1473,118211594215559),(1478,1013429227600052418),(1480,968387729405624455),(1481,1121520016837673154),(1484,8154433776310325674119),(1491,12618036865563303231567),(1494,15839469781),(1502,118211594494102),(1503,6715263390866586460175),(1513,15704965174),(1516,2066283061724846407694),(1517,106397794988027802357981198),(1519,8855450584058294812829),(1522,3579064714900986707990),(1524,1013429226861772953),(1530,129207784562893),(1531,11437373169657520209951),(1533,3209985700644520189978),(1534,2066283061724846440470),(1540,3247018815222519611406),(1541,13577312604388730871887),(1542,111225640025577860218232911),(1543,3247018808627060531226),(1545,1085494518957400233),(1551,1121515617918664857),(1552,65289927304997659861041304),(1553,72846488039968137544212536),(1554,123615100291544634567647238),(1558,1288077325875011598),(1560,4464580488581832212536),(1562,1585329197751697487),(1564,7896161342680993431751),(1566,102264380407942),(1567,8671005660219488985293),(1571,1585329197751697425),(1572,289712427268365160154757873716),(1573,13208413754460270772294),(1574,1058460275534569670),(1575,13097638680886774136866),(1578,1288077325875011610),(1579,130307229155533),(1581,1022419930287661190),(1583,123709823844433),(1588,614085967264501865862003212471),(1591,31133086873890276111540250),(1595,851278747542053002),(1598,1288072926217846801),(1603,1053956675907190982),(1607,39881383643388025501506792008601681967),(1611,72846488431799447537066040),(1615,6973414259194702864440),(1619,8670924591577570017474),(1623,134155184070813),(1625,111229477430235300407083097),(1629,119311374639250),(1630,75264487762129319485833410),(1631,132506923532469),(1633,118211594018951),(1636,1085496717376848066),(1638,1085496717242679497),(1640,1044962122311000233),(1643,132506923507913),(1646,121509458231453),(1662,118207567044679),(1664,10551893424772149927961),(1667,1288079523287638030),(1670,1121515618388508818),(1671,127008761258150),(1676,968388282986668167),(1677,6715299469140554866704),(1683,8670987639222433071242),(1684,8892389116998885998786),(1690,571996609764109550677863374870),(1692,1288059732078313497),(1702,112736502093620529255030818),(1707,1058460275534192779),(1712,8486470663288824971398),(1715,8523413684433464967302),(1717,1040450824827379878),(1719,8523364152535621886146),(1721,1099001468609331356),(1722,8855274904080005603375),(1723,11031603344631304355874),(1724,977399330801049742),(1726,128107534688406),(1729,127008760782983),(1730,1040450275608436886),(1732,8486511180284925698087),(1736,1040445877024710791),(1738,129207784546474),(1739,510087517066008461280727744538),(1742,12322888959833724805134),(1745,12617969311018801094687),(1748,7600923336362504347663),(1750,837768498281513018),(1751,129207381893308),(1757,8486466149785069477952),(1760,121510397894802),(1761,129207784399021),(1763,1116976276981891161),(1770,8855364996965891448886),(1775,65289927304997658451706002),(1778,13577348635934797389872),(1781,134156593750204),(1786,15704768542),(1791,1121528812326559913),(1793,7600878300365559554063),(1795,8892344074404938547394),(1797,119311038955708),(1798,1008925627905581208),(1799,114912791191690),(1800,614090803558139176332473483398),(1805,124806650757288),(1806,98967590600871),(1810,13872496542763753201720),(1815,13208413754460270772262),(1816,8486430102296889712670),(1821,8486430115490425069607),(1830,9150620988537844391975),(1832,12322780866295170981919),(1833,100949106358957323512569887),(1834,11437373169657520111647),(1836,15705309280),(1840,1441214007528095791),(1842,7932973744041330139274),(1845,2914801762269296582678),(1847,1288072927291629590),(1848,2398328957001978265617),(1851,9150688561780017922200),(1852,14362820694),(1853,1288055334031802385),(1857,2373324208112046637570627813646370),(1858,747805852612901954708832616486),(1863,1855545173246148655),(1866,1085497267669303441),(1867,129206509478058),(1868,1085496716705767594),(1870,13577312602188029632529),(1874,117570471175457090184601610),(1878,8855473083357954695207),(1879,72544035498842526474166311),(1880,2398346975798534291481),(1881,8302025743848804311234),(1889,113643491624268673533354039),(1895,122406174417886809864421391),(1897,132506923434160),(1900,1085495068646301872),(1907,113652751966364216383176756),(1911,11142189240628413808657),(1912,1441218405574606903),(1914,1085494517682217105),(1915,1734183115005848895502),(1916,1771099121151404851217),(1921,108202661326189092844003375),(1922,1950120765420929071),(1927,3579078226246335963158),(1928,1002758937318736161087940681743),(1931,75264635291046463315312792),(1932,34155364430346315352104985),(1935,136903694655641),(1941,8670987644721400709314),(1948,596758433196515690610768224312),(1959,2914878330610391531537),(1960,132506923171921),(1962,96723215973965195295293487),(1966,34156139337732942140547119),(1970,1080949679992332315),(1976,16108044400),(1978,15704752156),(1979,1441187618644992029),(1982,12483428368),(1985,12886425664),(1986,8892389113697934983342),(1989,963870381855465495),(1990,26296534905579585715617823),(1992,7711175922554062979094),(1995,134702188298408),(2002,1612413468081176614),(2006,1121530463137374361),(2009,129205704016046),(2010,8523413675636834746439),(2013,98967926169768),(2016,2398324453952576544793),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,3579078221848289452046),(2020,16644915320),(2021,15705358438),(2023,7600896314764337471503),(2026,75264635291042613279785112),(2027,12483493912),(2030,98967590600794),(2031,15704719384),(2034,12987588777571517210712),(2035,102266662387880),(2036,9150422813660022513722),(2042,7083986621301373788185),(2045,8892389113697733558444),(2046,13825949774),(2047,10552375358860546007062),(2051,1058470170803527819),(2052,14497276099),(2054,977397681265098894),(2057,72846414748457629229113520),(2060,106115355615256),(2061,1288115259294605334),(2063,1058460275534078091),(2073,8486466127797655748697),(2076,9150666047630171045977),(2077,9150593984536695742522),(2078,13208765039629923311714),(2079,4169256925423617753102),(2085,62870636635067122243977356),(2086,74962293182695013323702466),(2089,74962293200719307437891782),(2091,13577312604388730609711),(2094,4169432579004432842769),(2102,5030631862747612108302154076405898),(2120,71335294236807155785498762),(2123,1080977166776877137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394405080ab1239 0x2abc56983db07b2 0x2864d481ad125a 0x23c49883150d09) (w 0xcdc1368a14836f 0x28b41e383c50666 0x6b43dd89c90dda 0x223449581b7125a)) (q (w 0x241415a8369000e 0x22dc0478115126a 0x312c78287ba800f 0x45449a83df07b2) (w 0x41b429f41ad8676 0xdec368886504be 0x28420785bf01e6 0x18cc250868b08a2))) (q (q (w 0x193c329867f0a7a 0x24d41eb869d0d42 0x6de23e893d022a 0x365410680a102bd) (w 0xa9410088310492 0x274c58081b70bd2 0x1d643ae875f13c6 0x6b4496847d078e)) (q (w 0xf5c003893d0676 0x45449a8905056a 0x1e45b808f1262 0x1a047c2170955) (w 0x8a2003c0b7074e 0x28623e80ab0bc2 0x5f2003c0b9000d 0x16e205bc5870942)))) (q (q (q (w 0x3eec76940b9871e 0x11f4609867d1676 0x1af41d788ec822b 0x1e492800711a6) (w 0x13bc03984850aa5 0x2ac2a8900c82bf 0x145c42e417d882e 0x18ec22f8b0b0312)) (q (w 0x5040b8840f1b2a 0xb04339830b06fe 0x2c2c9823d08b6 0x11f46c18011001a) (w 0x17420d6c4ab043a 0x16dc30f86b109ce 0x6de2c9847d07ee 0x2b0434f83890461))) (q (q (w 0x1cdc39d89d30272 0x72c33f82130526 0xb4c2288a5d0766 0x9f415583d10cf6) (w 0x105432f8249101a 0x174429e8d950996 0xbf4201899f07f6 0x8040d681b709ea)) (q (w 0x442c9823d0bd2 0x2c006803f08fa 0x12ac10e821b00d2 0x12ac10e847d04e6) (w 0x6b665f8e1c8273 0xfec02484430b71 0x1a9c6ca817d041a 0xec415182a70cda))))) (q (q (q (q (w 0x11f46b385930956 0x13c4372417d8272 0x12740c484e710ba 0x71611e81e708be) (w 0x4c33981b709e9 0x1a9c3438d95038a 0x12ac1d882a3054e 0x4e423e8d670b26)) (q (w 0xca4160417d82fa 0x16da0dbc4ab08fa 0x5f4255847d0652 0x71412c84f4838b) (w 0x11f46ca820d036e 0x4c00b817d0956 0x1e434181708027 0x164c11e847d0026))) (q (q (w 0x117a009c17d0956 0xfd41d78d270032 0x164c11e847d0c2a 0x4c255817d0432) (w 0x1a9411685a882e3 0xf8c22882c107f6 0x11f4300834b0652 0x139c08a41b7847a)) (q (w 0x12ac23e81b702e2 0x79a08ac17d0b26 0x4541f985b705d2 0x12ac09c817d0026) (w 0x1b042dc401388fa 0x10e420885c3022b 0x3654106840f07f6 0x4e600983e108fa)))) (q (q (q (w 0xddc2488bdf0749 0x1b345a785b9079a 0x166c59d863f0a26 0x365410681390b6e) (w 0xf8423e840f0d0e 0x144c07741398026 0x13741fd81cb03aa 0xf842dc8b4f0872)) (q (w 0x1b0402485c281df 0x7a077c0ef0b36 0x144c34584f10032 0x106c20683fb152a) (w 0x189423e837f01de 0x18f410686370272 0xfea00fc01307c2 0x11442db81150872))) (q (q (w 0x11f431e820d003e 0x10d200fc01307c2 0x14b461c40ef8312 0x4fc17283f50b72) (w 0xf8400f852501de 0x329a08ac47d0026 0x3e0a0b8c3e1081a 0x5f60d4829f153a)) (q (w 0x274c3ac86a30509 0x76c0be87151356 0x72c52e85e90426 0x33441dc830f038e) (w 0x31dc29e83a5076a 0x3e5c1c18379079a 0x17d45a882c10cfe 0x1594367851d0b72)))))) (q (q (q (q (q (w 0x5c409f82e5022a 0x14942df807901de 0x4c1f0847d003e 0x5ec0d340138272) (w 0x57a077c093003f 0x2bbc32f41158092 0x4fe19c82748273 0x762028c0511c75)) (q (w 0x15ac1fd415f9492 0x7a20b8c63d0c46 0x14f41b685390826 0x1f418e869f020e) (w 0x25fc49b88e507d2 0x1cdc4e98a8d114a 0x161419786f30532 0x3ab40d783bd0492))) (q (q (w 0x126203ec2ad0562 0xa2403e840b143e 0xfdc49b85bf077a 0x5f627981e880fb) (w 0x2784732841f0a6e 0x102c1b641b787ea 0x3f020e2c4f30a76 0x714099887700fa)) (q (w 0x239475683a7122e 0x9c41d786270c46 0x100c12d806906d2 0x97c49b81b71076) (w 0x9242c28ef680fb 0x40346ef41c590ee 0xe475681c5003a 0x1a4083813b026e)))) (q (q (q (w 0x6dc20183f704b6 0x97c03e81e90826 0x54c77b4039926e 0x92443b810f038a) (w 0x7a401c81b71076 0x3ab4472893700fa 0x97c201825b00d2 0x1f60568b908073)) (q (w 0xe61d783b30071 0xe40b880490fe9 0x399429b40ad926e 0x3cac29e89bd09ae) (w 0x97c33f851313ca 0x1b2c4ba8995126e 0xfa43678587152a 0x5c41d380190736))) (q (q (w 0xe40568379126e 0x14dc28a85748073 0x395402f828e815b 0x1d4462a8c2d063e) (w 0x235209bc007144e 0x32a09dc867185a 0x311a0a9c68d0bb6 0x162462441719396)) (q (w 0x12020dbc0070b16 0x2742b7848f0afe 0xa9458c8450838b 0xb6c100800308fa) (w 0x2a344e9831b063a 0xfec1068d84839f 0x267c0be41d59592 0x280a0becac90a6e))))) (q (q (q (q (w 0x288c1fe804713f6 0x14ec3458a3d1ffa 0x113427982710d22 0x365403c817d0a7a) (w 0x4c31e85bf08ae 0x29423e856b03aa 0x17fc08681ac808f 0x10742c985d10956)) (q (w 0x11c4197804703d2 0x36542df807908ae 0x15ac0ea83f50c7a 0x11e052847d1592) (w 0x69203cc4ed0a6d 0x43600381a91e22 0x32fa0bec57d0b59 0x32ba054c1830152))) (q (q (w 0x2e340af863109ae 0x2c1d383b308be 0x135c364415f8092 0x1240af863d1b2a) (w 0xec29c8b910072 0x24dc01f8b830086 0x164c29982c08077 0x8f40d7804708fa)) (q (w 0xec401d8225043e 0x287c80f403b8b22 0xf140ff83c28087 0x26ac38687590f3e) (w 0x16146838fc70e26 0x7444ba8a350086 0x3ac42b3883b1036 0xe0c1cc88531eca)))) (q (q (q (w 0x22941d8838100d2 0x21dc4b5893712fe 0x1c1d389170766 0x10ac1c58ef082bf) (w 0x1d943b7871f0b7a 0xac4156824f0e62 0x1ce43ac82970532 0x1c5438b89ab16fe)) (q (w 0x10c24b41839a0e 0x261c75681830b0a 0x214c1d8868700d2 0x245c0af876d00ee) (w 0x1641d983a710ee 0x13b43d5896b0072 0x24dc4bf88a509e6 0xda430b859111ca))) (q (q (w 0x206c021858480ef 0x1a4756816b0306 0x245c3b688530762 0xcac1d3815f07d2) (w 0x97c43b896b0d26 0x25fc45280590766 0x185c2c888e5126e 0x57e4c3807706d2)) (q (w 0x3a429e8c9f0701 0x3a5c1fd8bbd0c12 0xe9c4ca83e9122e 0x24dc01c86930656) (w 0x1eac234867f0b22 0x1dc160847d02be 0xe9c48b40e9835e 0x20ec0348ead027e))))))) (q (q (q (q (q (q (w 0x4cc09388770762 0x3a44a6836d020e 0xb0423e815f0f56 0x164447281af00ee) (w 0x2b44155804c80ef 0x7443168e0f08ea 0x261c75682911036 0x34441d85850016)) (q (w 0x253443b88e5122e 0x135c66180470c7a 0x18f46ca83990d92 0x107c2aa83fb0092) (w 0x245c068883b025e 0xecc1d3838310ee 0xec403480390702 0x1dc2c888e5126e))) (q (q (w 0x1074255404d929a 0x3ab4020883a81a3 0xec46d780691492 0x239443b81850732) (w 0x1dc006800b0b22 0x3441d983a7122e 0x1344a6803b00ee 0xe646d740418092)) (q (w 0x104c1fd83b3030a 0x24dc02486930082 0x13403b800d0016 0x21dc083807c8083) (w 0x3ab441d8fc11546 0x3a5c0348b6d1492 0x3441d88419029a 0x24dc01d80770d26)))) (q (q (q (w 0xe9c48b859111ca 0x2c243e489748077 0x346427684a1098e 0x1d641b3881b029a) (w 0xc643a78a991502 0x3a5c524883b0672 0x106403480a11d5a 0x245c47289370762)) (q (w 0x212a026c2db074e 0x126429a809f171a 0x154c33c4077893e 0x1d4418c833107d2) (w 0x1dc1fe85d90f76 0x16ec26780691d5a 0x401c4c38e970762 0x1340f5845d0d0e))) (q (q (w 0xe9c01d82db05d6 0xe42c888e5126e 0x15ac05e403b9ee2 0xec4207847d0c7a) (w 0x20ec250904a809b 0x35c245881b0556 0x21dc2c2816b052e 0x1ce454483b3129a)) (q (w 0x113403688c90e9a 0x401c00a899507d2 0x23946e18273165e 0x1340348ead122e) (w 0x16145ec40158b22 0x239408383b310ee 0xcc406583e880db 0x28342ea85e900da))))) (q (q (q (q (w 0x3584083831f0e9a 0x3ab400a85bb099e 0x13c16d88e500d2 0x24dc0f5804d130e) (w 0xe9c2c8804105d6 0x6bc01c803b0762 0x36bc1fd40159ee2 0x20ec097841f0aaa)) (q (w 0x24dc034858501ae 0x10416d859111ca 0x1241d3891710ee 0x6bc01d80150762) (w 0x1041bb83b31ee2 0x567b881af0076 0xe6023803f01a1 0x1a7a01dc4171605))) (q (q (w 0x4cc023403f93f2 0x25d40188fe48083 0x28fc00a88fe8063 0x16b417c81b6802b) (w 0x109c4e9879f0d3e 0x283c5fd87151356 0x1360908c55181e 0x2654472897f07d2)) (q (w 0xbe421781b680db 0x1e7c34f86a10b5a 0x2ff438a89ab13a6 0x1b6a03bc1a5141e) (w 0x1c004407d800e 0x27e00386e08013 0x14c205ec0070dc5 0x1c3b440d1800e)))) (q (q (q (w 0x49e0038ac481d3 0x1b62097c0070da9 0x1c6124133800e 0x57e0038766827f) (w 0x3a920b5c0071d9d 0x1c0bf4183800e 0x61600381e282ff 0x14220d6c0070465)) (q (w 0x1c18141b7800e 0x78e0038a1a83ab 0x9ea06ec00701b9 0x1c18641e7800e) (w 0x6003800083eb 0x14a0fbc00704b9 0x6342d64007800e 0x26ac382879f029e))) (q (q (w 0x43c7588d390e2a 0xff47d240538672 0x7ee1d88222831b 0x2fa0b2c18b02c9) (w 0x15c07c40bf833e 0x3e62a28aea80af 0x1a0416f812f024d 0x28c08141278636)) (q (w 0x6da051c4bb0c72 0x16c421880210b16 0x2a040a8814f0b5a 0x2ff402f874f0e0e) (w 0x40e08788250636 0x16c4010817b000d 0x5440d28a630b5a 0x43c3838ac11502)))))) (q (q (q (q (q (w 0x3f437f8666800f 0xbe40a780d50a16 0x10bc09381848043 0x16c40bd80290b16) (w 0x1ea40d28a630b5a 0x8438187091356 0x2c6c350831d05f2 0x40c00387ed0e9e)) (q (w 0x1f9a003c54f021e 0xd2010c6d7019a 0x11f43394029881a 0x35612d8d66806b) (w 0x98207ec6a703d1 0x3f418982670d12 0x7a41f183e103da 0x3872081c19701fb))) (q (q (w 0x177c2f38251047a 0x3542f983e11ace 0x3f40f483e103da 0x156c09e40d58206) (w 0x187207ecac92012 0x6f448341038bde 0x53e6938266824f 0x14aa0a8c61d03d1)) (q (w 0x27c44d811b09d2 0x2560ee80950136 0x108c0d180df09d5 0xecc3ab8121038a) (w 0x1e445608787012a 0x17ac3d540958802 0x6fc204409b8aba 0x1eec3768299085a)))) (q (q (q (w 0x25440040df8412 0xecc07e8a7f1e06 0x120c0a880df0c2e 0xf8c0a781971106) (w 0x1e7403481af03da 0x25612481e901aa 0x1cec14c83b30859 0x220c1048249012a)) (q (w 0x1a406a879d032e 0xf8c0f6814f0906 0xb6c211409583d2 0x29fc56482c1020e) (w 0xa6439d8ac10276 0x8241f281ed085a 0x37e24180691106 0x29dc49f8c0d0f55))) (q (q (w 0x3f64f187cf06c6 0xf8c1f281ed0532 0x7b407e411b8412 0x49a07ec3e307ca) (w 0x7b453b87ab1062 0x46c20480fd07c6 0x18cc04a889d01be 0x92424181510c52)) (q (w 0x53c0cb88830412 0x1e740f681e907c6 0x24fa04ac06901aa 0x7b41b18a770136) (w 0xf8c1f983e507de 0x5444f186290f9e 0x2040c080850532 0x65c44182090492))))) (q (q (q (q (w 0x1e740f683e3029e 0x25448f806901aa 0x40c61e408183d2 0x1a040c08103d2) (w 0x4bc0fb40959e1e 0x1224245802b0852 0xae07781770af6 0x1dc204dc1330245)) (q (w 0x11f40fc40d58266 0x98c2a940df8c7a 0x3f650f849a81df 0x14d2081c4ed0a69) (w 0x2dec205811b803a 0x49e20583fa8247 0x122097c63d0a39 0x35e429d4133943e))) (q (q (w 0x9042f2413b8a72 0x34461a414f8472 0x272405986cc81a3 0x16c44f487a90cfe) (w 0x5462dd8b608167 0xb520cbc549146d 0x824781831f05b6 0x1fbc54787e4836f)) (q (w 0x77623e80a8837b 0x258a0f4c9f100d1 0x20431841f793ba 0xda00dc01b07c6) (w 0x236c426896f0676 0x233c0828902806f 0x11241d08dea8103 0x7f6163813883f3)))) (q (q (q (w 0x1ec20ffcab31859 0x2bb205ec5bd017a 0x856241820d83ba 0x155210cc01315d9) (w 0x11c73c421b820e 0x386a10ec1070242 0x36b210fcadd0b1e 0x2bb2110cadd0b1e)) (q (w 0x83447780ab01e2 0x2c9c51d80288447 0x2ca014c5a119ba 0x198447b903b0942) (w 0x8842ff82c51db2 0x233c48188ef0052 0x75c1888be88167 0x131405c8383071e))) (q (q (w 0x2fc08287bd0026 0xbdc0fd81210166 0x39e400c83bb119e 0x23bc47589030446) (w 0x2ce10681af033e 0x382c02282871759 0x2ca022c4bb164e 0xa8480940b38d7a)) (q (w 0x3c45718045093a 0x2ac20b80f51476 0x85400c8942808b 0xfb45f240f18166) (w 0x3b641fe84a112c6 0x17fc57182c51146 0xdc014858f1fba 0xeec0228e791f16)))))))) (q (q (q (q (q (q (q (w 0x250c493819f007a 0x236c48688f5042a 0x1b72014c0b301e2 0x2ac81d40378306) (w 0xa450140458a7a 0x3f3c52181e28167 0x23dc25683b500d2 0x1af40cf88f9110a)) (q (w 0x255c30540f19ffa 0x3c44a188f501eb 0x30d4015879a81e3 0x1c543d0877f034a) (w 0x23dc256821d039e 0x221448188cf05ee 0x3c435e81af11f2 0x692015cffd0166))) (q (q (w 0x1d7438a8ef106de 0x236c19d821d039e 0x3c401588f512de 0x6bc10c80b3035e) (w 0xee01d80aa8057 0x5f2059c0190055 0x8740e780770f42 0x233c17b88f7008a)) (q (w 0x2cc01588f91206 0x2bb435e81af0026 0x1d741b78ef0808b 0xfb432581cf034a) (w 0x8744b1803b1cf2 0x25ac47a801308fa 0x236c576896f0676 0xa401580b3008a)))) (q (q (q (w 0x1e92014cf83035e 0x12b43b080011502 0xae0e7875c8003 0xee481826511ed) (w 0x1162e485cb1815 0x229203bc11d0351 0xbb2059c1df1062 0x5c2078c51f0612)) (q (w 0x9e40b14105857e 0xd1c1df8de50ca6 0x1a820b1c5eb0686 0x274c5808e251966) (w 0x17ac1e1875d0ebe 0x5f625183d282e3 0x3df44a7851315dd 0x1dac10f8183968a))) (q (q (w 0x23bc47880a90092 0xb147f341fb95da 0x8361dd803d01da 0x67c0fd8019119e) (w 0x2bb40fc88ef02aa 0x233c00c88f083f7 0x272455780c7174e 0x40ec13287a90f3e)) (q (w 0x2bb42d381fb1cf2 0x7ee0148a0502aa 0x23dc2cf817d0441 0x7ee4778aed03f6) (w 0x70e7be81c31051 0x23c4256876b0ff2 0x85650281550032 0x10c2af86091879))))) (q (q (q (q (w 0x12466e81331a32 0x70a021c0ff15da 0x233c17b8007020a 0x221447c8165042a) (w 0x16042c181fb0fa2 0x55405f88f50afa 0x7d43ec41058052 0xed447880691d3a)) (q (w 0x4ce44288f90032 0x1d7c1c18b0116b1 0x4cc17b83c702e2 0x17ac0e58807057e) (w 0x167c0148a0502aa 0x1f4408288f70267 0x15f42c0858303f6 0x60a082c0bf11ea))) (q (q (w 0x124034821f1e9e 0x641da80a904ae 0x834261416595da 0x2bb40cf81f902ca) (w 0x95a0b2c155017e 0x25ac0cf801901ea 0xdbc1ba892702ca 0x40f429c41838d7a)) (q (w 0x1a843d8853d0b7a 0x4744d489d3027e 0x2d343ac875d020e 0x60c26186f11de2) (w 0x6bc0b2896b0bd6 0xa450281551496 0x249c1ba836f06e6 0x1b9a09fc6bd1132)))) (q (q (q (w 0x7dc1f684a101ba 0x3df41558e951da6 0x10047a7809d1282 0x641da825700d2) (w 0x22641ba836f033e 0x2bb431b8e790d7a 0x3e2c3788b4c81bb 0x3d44b541658986)) (q (w 0x59400c80dd04ae 0x1af41b9836f027e 0xa40cf8a05020a 0x1e7c13240dd835e) (w 0x1b3c26b8f84820b 0x424209fc637168a 0x197c7be845f0596 0x2c25084af041e))) (q (q (w 0x18dc00c824b17b6 0x1240b9416595da 0x335c2f48e070ba6 0x1494190904d1a52) (w 0x2a243cf816511ee 0x1c5438b89ab16fe 0x16ec0348fcf034e 0x67c31b80a9076a)) (q (w 0x23d447d890311de 0x59600c88f115da 0x1f643ac81630789 0x69c0d6880f1356) (w 0xed40348fcf056a 0x67c00c816511fe 0x23ec481888511f2 0x49c09d41659496)))))) (q (q (q (q (q (w 0x201c63e88f10146 0x20a42aa83bb03fa 0x41c08780851cf2 0x26ac0d281a718aa) (w 0x67c31b80c70eb2 0x302a093c8cf11de 0x19fc3198fc313b6 0x23fc2f586cd0d9e)) (q (w 0x3420b9c8fb1206 0x152c2a68b011502 0x3bc4618875f0ec2 0x5ca068c4ad0bd6) (w 0x1320b9c8f10092 0x5cc026ce792076 0x23e42d380d10706 0x5944678a4b11ea))) (q (q (w 0x23c447d890311fe 0x3df426985b882e7 0x144c0678b8d07f6 0x1b3c36686330c7a) (w 0x2bb402481710706 0x365c0e884a8819f 0x39e40908401155a 0x23c40b988f7019e)) (q (w 0x23ec48188ef033e 0x5c647f8165119e 0x20a47f48053000d 0x1e481888511f2) (w 0x7b2029c4b720b9 0x2be45cc80b7203e 0x16940a3856b09da 0x27842d38aed0086)))) (q (q (q (w 0x287c56c83fa8087 0x1a4c57c80f0816f 0x10c05b84ed0a26 0x2bb44e280a713c2) (w 0x29e34d875c8087 0x1a410480f19466 0x17ac0298f7d0086 0x169c003804d0087)) (q (w 0x23d448188f911de 0x81469c4007919e 0x23e441481db1d62 0x317c3b1404d910a) (w 0x201c09182bf152a 0x211c02681d10ab6 0x17ac46788ef0266 0x23fc0b8800711ee))) (q (q (w 0xbdc4818aed024e 0x6bc06e88fb02ca 0x35341e340078052 0x274c3ac82f51dce) (w 0x48438a89ab0f7a 0x1c73c8c5517f6 0xbdc09388ff0bd6 0x23ec5768165119e)) (q (w 0xa447c88851206 0x18d2003c0dd035e 0x1f342b58b27033a 0x19040058a5e809b) (w 0xfec190846f18d2 0x1b3c66685130c26 0x2a47d9813f168a 0x2e02483b50c6e))))) (q (q (q (q (w 0x25c441b81d1102d 0x49e21e861280a7 0x102c664807907f5 0x604026813b0146) (w 0x18dc0938a68809b 0x2c07a859080f3 0x2e00c8ffd15da 0x49e054815114d1)) (q (w 0x128409380f51405 0x1c5c5bf8a891b3a 0x100457681a70e2a 0x3d650280191ffa) (w 0x39e407a809d0c15 0x2e00c8ffd0016 0x140c1c28e831405 0x1a8477880c70d3a))) (q (q (w 0xaac4e987590182 0x69c40787151356 0x259444c815515da 0x3b40d940198d7a) (w 0x18dc163812915fa 0xdc5fe40ed807a 0xdac1c28387057a 0x226484b80d10ec6)) (q (w 0xde2f586bd12ca 0x3f5c73c819718dd 0xdc51e81d1019e 0x1a47be80ed1406) (w 0x3ff404e808d0126 0x249c0aa8a4b15da 0x288c37880190d7a 0x1c0148a050016)))) (q (q (q (w 0x3e2a01bc1af01ba 0x26ac0d28107009a 0x1a82046c0c70eb2 0x8c46e38093837a) (w 0x288c35e89270086 0x10e0aa85eb0de2 0x3aca067cab50f79 0x15545bd855b152a)) (q (w 0x249c5028043147a 0x1bc40678231020e 0x3e2c00586bd1446 0xdc0468a03019e) (w 0x288c3788019010a 0x55450286bd0016 0x6bc014800715da 0x3334309400781ba))) (q (q (w 0x2de41fd400b8c6e 0x115c5be401993c2 0x3e0a01bc6950936 0xd643554007800e) (w 0x1a3c1fd4043887e 0x33e15e83c6811b 0x33a068c30511e1 0x26403b40cf866e)) (q (w 0x4bc2a9807280ef 0x12341ff80e88133 0x1c5c22a8a890ef2 0x1a06ec1a90cd6) (w 0x9f409440e9805e 0x3b67c28b3b1ff6 0x6bc07ac0130cad 0x17d406f8d6e824f))))))) (q (q (q (q (q (q (w 0x11f41d5856b1ace 0x249c06fc6570072 0x4a602483a90d7a 0xea409488ef01bd) (w 0x7a44b540df8092 0x250c32b81dd0756 0x4a635e896307da 0x7741d581e911fd)) (q (w 0x40ec47b88f10cae 0x37c73c81210252 0xea45118127005e 0x85c70e40df835e) (w 0x4a61d48a22824f 0xe7c09685fd07f5 0x30b480d8fff010a 0x11f45fa81290242))) (q (q (w 0x195c1d5806901be 0x360c7da8528825b 0x4b438a81b11552 0x150c32b847d0756) (w 0x1af449380df0752 0x258a094c1290242 0x1af44b7812901ea 0x202094ce79035e)) (q (w 0x67c2d3871b2032 0x4a447a8e790752 0x20407a88f68103 0x1742040c1af0252) (w 0x195c35381430c5e 0x20420b80ab0752 0x2542040c02f01be 0x28c405740df82de)))) (q (q (q (w 0x68c1b8870a815f 0x79405e40f58356 0x2de4e180b6817b 0x55458885eb1365) (w 0x68405e8a051406 0x2f45584129823a 0x17ac18f80970e9a 0x280c0aa8b110846)) (q (w 0xdcc1ba8129140a 0x1adc30b817902ea 0x33f44fe41298d7a 0x250c84b809d05ce) (w 0xa6412680bc825b 0x1c5c5bf87390baa 0x3df2099c1a70e2a 0x4cc042808b016e))) (q (q (w 0x2c442f58555025a 0x280c51e81550462 0x47473c8ac9140a 0x185c0838121022e) (w 0x1a409486bd0d6e 0xea404086570756 0x24416e80bc816f 0x3d418f85d5012e)) (q (w 0x280c0aa8b110bd6 0x1c545468b7f140a 0xea409480b7034a 0xeac03486570c2e) (w 0x288c35e86b70102 0x125403c40b78752 0x1862026c04d0a72 0x4a605f8049073e))))) (q (q (q (q (w 0x4b60178cc90099 0x7e40ad82cd1fcd 0x2fc01e8637073e 0x50e7d983a91446) (w 0x1b3c09983cb0181 0x47408b8637013a 0x5547fe80491622 0x2041d48a051446)) (q (w 0x3e2c35b86bb0d7a 0x4b2099c6bd0752 0x4cc7c5812d8146 0x1af404083a9020e) (w 0x2c4404e80f48267 0x54635e8a231ffa 0x3ecc09980810752 0x195c1d5814300d2))) (q (q (w 0x63429a415b816e 0x2c4400e80ed1992 0x3ecc034812d140a 0x2140d841658146) (w 0x288c58883ed01ea 0x2dfc0ad81651cf2 0x50c09981a50e2a 0xea41d580691f66)) (q (w 0x195c35e802f0102 0x101205bca3d016e 0x48408e811701aa 0xc74179818481ab) (w 0x17c1048097063e 0x21407e8d7480bf 0x1eec3768299145a 0x2fd412485bb0baa)))) (q (q (q (w 0x23bc00c84571d2e 0xbc48188ff0bd6 0x23ec1d580690412 0x43c41485550102) (w 0x2dc46781211cf2 0x23d207ac1070752 0x14f456a89fd0b06 0x3f3c17383fd0a72)) (q (w 0x39e407a88f101a2 0x23dc0cf81070242 0x82447f802f1206 0xea446783ab00d2) (w 0x3d604080b711f6 0x102c4f0811b0031 0xcfc04a401987f6 0x221447c88291fd2))) (q (q (w 0x15ac00c40959206 0x17c0d4411b97ea 0x4765138751034a 0x40ec29385770075) (w 0x17542dd811b1cf2 0x4743c987a90f76 0x23bc0d788f5012a 0x1a4104802f11ee)) (q (w 0x15e406e403b91f6 0x19ac280846500ce 0x3f3c4f789f11dee 0x3d401d88f101a2) (w 0x23dc47c819f0c2e 0xbc48188ff0bd6 0x233c1d580690412 0x20405b88fb0752)))))) (q (q (q (q (q (w 0x4b473c40678cae 0x233c47781070242 0x20403380b70752 0xc7434c85b0812b) (w 0x1c543308a8d0942 0x22c77c81a90556 0x17a43d482d1100e 0x82404a803b023a)) (q (w 0x23ec1d58069035e 0x23dc1d488cf0102 0x19c05b802f1206 0x23d47a88bda8077) (w 0x2a243cf82970556 0x69c38b89ab0e72 0xeac03482091f9e 0x67c0908e790252))) (q (q (w 0xea4467808111f6 0xec478806711ee 0xeac3324095816e 0xb82068c02f0a36) (w 0x1d0418f824f000a 0x1c5436e8a8d0e5a 0x3bdc1358335067a 0x3f3c73582751cde)) (q (w 0x3441d580690412 0x67c01d88f1012a 0x20447d888511f2 0xbc48183a9119e) (w 0x195c30b8067016e 0xea44678433000b 0x20a454681908077 0x23d408681d30e2a)))) (q (q (q (w 0x1eec2ea85bd0f5e 0xeac0348209023a 0x221430b8005035e 0x240c2f583a9119e) (w 0x23fc01d88fb005e 0x10cc511403b8102 0x24a033c0050752 0x2a543664093867e)) (q (w 0x19fc73c83cd0246 0x6f4712853d0a92 0x74c7eb833f0126 0xea45118067000a) (w 0x17ac01d86bd124e 0x280c0408a0502aa 0x73405f81508127 0x2041d483ab00d2))) (q (q (w 0xec0498067000a 0x4400b801a8077 0x3f9c1ea86ee8023 0x18dc01e817d1da6) (w 0x141d484c51446 0x3f9a00bc02f0076 0x2a40be8fc50dde 0x5c5118637007a)) (q (w 0xbc01d80050752 0xf9c1f18a76800b 0x27dc576803b000a 0x14f405589b6800b) (w 0x161d68004802f 0xb4a00dc1ed1c21 0xee4034403b851a 0x1a614682fe80cf))))) (q (q (q (q (w 0x12f2040c28d1acd 0xa340764093851a 0x2ae14680e0812b 0x4fa050c28d0141) (w 0xf9c00840b7851a 0x180404686ac8023 0x1400389f6811b 0xbdc07888ea800f)) (q (w 0x240c2f58005062a 0x147c140bf8412 0x376033800681a3 0x2fc5168371047d) (w 0x1d644f182b50412 0x280c06e8a051466 0x2fe0aa80d10676 0x3862a18c230f49))) (q (q (w 0x2c16d8693164d 0x134083801d0636 0x13600880a31992 0x13401180e11479) (w 0x2a6419d8637062a 0x31c3b08a810eb2 0x14ea026c0bf01a2 0x2dc18e83fd020e)) (q (w 0x281402482091656 0x37405f80950b76 0x25c478189448147 0x134051802301c2) (w 0x1d8454c89a91502 0xc54063833b0eb2 0x37404a85bb0c6e 0x1360aa80d1017e)))) (q (q (q (w 0x6203cc0790939 0x2f471740a38aaa 0x9c03080db11fe 0x3ec14b831d06e2) (w 0x2a644f18209145a 0xcec1e387591352 0x6bc0df8289140a 0x3740688617000a)) (q (w 0x19a013c04d000e 0x5f457e81bf0076 0x9c01e86370022 0x554003804d000a) (w 0x9e0248098800f 0x13661f8477025d 0x2922003c02f000d 0x2a0c07040618832))) (q (q (w 0x2a0407040b7818e 0x20a42998d34817f 0x41c09580351fd2 0x84c18a80470082) (w 0x6bc23e80050052 0x84a01ac903000e 0x1c002802900ce 0x3cc0f94067835e)) (q (w 0x1a2c2288d911aae 0x17a433f84a100d2 0x3b0c34f85b111e2 0x40ec4e98a81016a) (w 0xd43ae87610046 0xbdc47f88f71466 0x14014821311d6 0x19c04a83150d4e))))))))) (q (q (q (q (q (q (q (q (w 0xd600381af08fa 0xe402380410155 0xdc439a404188fa 0x1a615a823f06d6) (w 0x8044e981090549 0x28f451980690eba 0x254068833b1406 0x19c020802308fa)) (q (w 0x6bc00280290426 0x55401a8315000e 0x1e0d780070026 0xa660f808d0d5d) (w 0x38a003c02f000d 0x1c576402f8c66 0x2a040dd851c800f 0x398437487610c66))) (q (q (w 0x161c3198f5c806b 0xd41c186770736 0x21bc43b8869006b 0x2bc08a404190c6) (w 0xd4a033c64901ca 0x1c511406989ca 0x2363108abe800f 0x25665d8dc100e5)) (q (w 0x4c40f681eb08a1 0x120c27d80628157 0x2be062803a80c7 0xedc00280e913ed) (w 0x2541b14005800e 0x3161b48004800f 0x12068c3a70009 0xe54002404f809e)))) (q (q (q (w 0x38e12f800481bb 0x12072c4a50009 0xe0400240e986fa 0x3c61cc800481db) (w 0xb82079c0c5049d 0xebc00240f5818a 0x4563cb80048213 0x12094c3b30009)) (q (w 0xddc002412b86fe 0x4c61bc8004825b 0x12099c2eb0009 0x1844002413f872e) (w 0x5460628e848287 0x120aac6710009 0x3141c8415b8cea 0x5be062817e82cb))) (q (q (w 0x120b8cc5b0009 0x19a40024173a00e 0x5e66e1800482eb 0x120bfc0c50bad) (w 0x1afc00241818be6 0x61613880048307 0x120c6ccaf0009 0xd240024187830e)) (q (w 0x42e062810a8323 0x4da0c9c0c50325 0xd340024137818a 0x17e062805e800b) (w 0x2542062c0c50239 0x150c43d898b0d6a 0x20e01180831576 0x8a022c045128d))))) (q (q (q (q (w 0x29416d833b17f6 0xc0808bd31bea 0x644003411d9f92 0x5fc07b4007814a) (w 0x6463e6800681ef 0x395409b80770ca9 0x239203bc1210ea2 0x2a841e1413786ba)) (q (w 0x14f41fe8534832f 0x67e19d81fe833b 0x1420d0c38912dd 0xad44188295145a) (w 0x68e3ec816280a3 0x1ccc02981930b29 0x2c044bd809f0002 0x81c08b806502de))) (q (q (w 0x203c3af8e3b0412 0xcec519903f15ee 0x45415a8acb03c2 0x9b46bb81508003) (w 0x1960db852a80a7 0x33c41880531cc1 0x2cc4444053856a 0x2ec1e1409f83c2)) (q (w 0x1ccc07940b395ee 0x152419f803e8177 0xd0c7bb40338066 0x16e06e805a807f) (w 0x2f92067c45d02e5 0x20ac520819b0a8a 0x376290890f0b82 0x54671d815d105d)))) (q (q (q (w 0x129c46e803511c9 0x39403d808517b2 0x188431180ed05b6 0x3f5436581990662) (w 0x13bc0ec80f1031a 0x65413981150082 0x1a14013802301ba 0x3a41988fd4806b)) (q (w 0x254018832b1466 0x6944d587590f3e 0xd40b0835f02e2 0x9cc08a804109de) (w 0x9c0ca802301ba 0x3c40ec40318d0a 0x237407c8826806b 0x323c04e8bd909ee))) (q (q (w 0xd842c380cd0a7a 0x13bc7ea86cd0662 0x8c0ca81150082 0xd419582db02aa) (w 0x3404a8685004e 0x3b2018c0270062 0x13c0aa86230e8a 0x1cc0ba83610d96)) (q (w 0x9cc2778679019a 0xc47068cc8806b 0xc60848027006a 0xc4027c5651725) (w 0x13bc0848027006a 0x11f42088080804f 0x44416c4031822a 0x1d7c4e98b0100f7)))))) (q (q (q (q (q (w 0x113c15a8a330eba 0x18cc31e83fb0062 0x1b34367867f0a26 0x37600a8a5d022a) (w 0x11f402381850279 0x36408889b481d3 0x26e450540d9856a 0x1b2433f82d90456)) (q (w 0x3c40d080d90c66 0x12406e80d98706 0x274c3ac89ab056a 0x28cc3af8b010eba) (w 0x6bc00a80e9089e 0x37608a802714ba 0x1b3c33f863300f5 0x26ac15a80d90d9a))) (q (q (w 0x2c043ae89d30eb2 0x29742278a330ebe 0x37401c8049022a 0x1ee0d78015004e) (w 0x289c03b8e030351 0x8041fe85290f26 0x11f410986eb0102 0x1de01181af022a)) (q (w 0x16144728ead03fd 0x55c2a380b510ee 0x254205aca5d089e 0x289c3f28e6f0d42) (w 0xff42948793155e 0x85c15284ab0bd2 0x1dc0ad8179001e 0x21c405a847d0426)))) (q (q (q (w 0x45403d8023032a 0x3e0138a5d035e 0x33343168aef09b5 0x144c26b8131129e) (w 0x61c5a286cf1c36 0x18dc0548049197e 0x20ac07c891280ef 0x1ee431890f1212)) (q (w 0x2744d587590165 0x1c6c4a240b39cde 0x2d6059882f1286 0x38c443d817f0295) (w 0x2d4410886f10be 0x8c0ca81dd00f6 0x6bc08a800f00ee 0x4a007c02714ba))) (q (q (w 0x44c489407b835e 0x2d643188d11212 0x101c6808e3b1629 0x2e3437b85650cfe) (w 0x1d644d5807b0a7a 0x454519875d13a6 0x1b3c07881d681b3 0x171c2768633099a)) (q (w 0x3642dc84a1024a 0x124519875f1602 0x3c03d80eb016a 0x36608a802714ba) (w 0x5f405481750d9d 0x12406c80150c6e 0x20aa06cc00f004e 0x3abc57b40b5816a))))) (q (q (q (q (w 0x37c369809d04ea 0x2740a840dd8b9a 0x1d6457b8a991c06 0x67a06fca33056a) (w 0x16144ca88e51d5a 0x275443d40df81be 0x37406f887710e6 0x386a05aca5d016a)) (q (w 0x381c377859f00aa 0x8dc292817515fa 0x2d431b817d0152 0x1ec06c8023032a) (w 0x4240138115001e 0x2c04017840e801f 0x77c124826d05f6 0x39ac4278a790e2e))) (q (q (w 0xad42e7809d1cde 0x73c38a4027822a 0x2344484891b000a 0x2392002c1af0426) (w 0x1c5415a8995039e 0x45404e8e6f15ee 0x25440158a32805f 0x14017894d11ae)) (q (w 0x160d78213022a 0x54c78b8183059d 0x59c06b402b89de 0x3c080402f813a) (w 0x4540178fde80ab 0x3c02a894b17a6 0x3c1a7800f1bea 0x2e4c039400f8252)))) (q (q (q (w 0xbe277816d090a 0x25c44bc89b50d35 0x15608a88dd1b12 0x13e277804f0069) (w 0x3dc47ef82db1e31 0x284c034407380ea 0x2ce2034c0990b0e 0x1a452e891b0a9e)) (q (w 0x43c06287a90fde 0x1bc4688913121e 0x42405088631056 0x1a60078115035e) (w 0x26842968c4d1a19 0x28400e84f30042 0x8604c81150212 0xcac09680ef1841))) (q (q (w 0x5a010c1090042 0x126200bc69f1c4a 0x1b2452c840b0c42 0x4c474b85a507f6) (w 0x19fc2348d73003a 0x1a4c08481a1002e 0x1b3c04281588133 0x9243118627052a)) (q (w 0x45404c80f101da 0x20fc53188e88153 0x4ec2038017010a 0xb04205867f003a) (w 0x4540508f2b08a2 0x69200bc6930212 0x5342438e7b1a36 0x264054816102e2))))))) (q (q (q (q (q (q (w 0x28400a8693002e 0x5e01081150212 0x377c09e89a10bf1 0x12fc26786cd015a) (w 0x415a04cc1330212 0x18cc0a681c108e6 0x15ac067862b01ca 0x5c096812b0132)) (q (w 0x274c3ac89e31356 0x2c04050875d00aa 0x4240108b5d0ebe 0x1a408a8015056a) (w 0x4240108a5d002a 0x6743504017801e 0x17ac061801d0fde 0x246c0878037018a))) (q (q (w 0x218c03788d11226 0x6bc08481150142 0x126c2f1849c806f 0x2e3409183fa80d3) (w 0x21414a82491d2e 0x26608a818900d2 0x13b434985511841 0x28cc3ac89e30132)) (q (w 0x5c0758037056a 0x45400a802114ba 0x243a00bc00f0212 0x86431882b1fea) (w 0x21da01bc1090046 0x2141988c091466 0x111c4e4849d0196 0x15c43c980710882)))) (q (q (q (w 0x2542868527001a 0x654011811509c2 0x232006c53d0212 0xcac096839b1c16) (w 0x1a141398035001a 0x5c01b800f0212 0x343c0938080801b 0x16dc0bc8f2b081a)) (q (w 0x42408a847d0cde 0xc742bb8b0e806b 0x2a0429381370b5a 0x1d8454c8aaf13a6) (w 0x1c601187590eba 0x3ab438d80c11641 0x239441d8995130e 0x2d7451982ab10ee))) (q (q (w 0x654011815700e2 0x106c047407190e2 0x33c0bc80e50282 0xd623e803502b6) (w 0xdc0068a5d00e1 0x3c01a8109022a 0x183448d400d802e 0x20ac46889171226)) (q (w 0x34c0b5866680e3 0x20dc29384fd15ee 0x8248198a0b10e6 0x4dc18d831d1c9a) (w 0x2abc4e98705013e 0x1d744d589e31532 0x65415a8a330eb2 0x2060118a5d00e2))))) (q (q (q (q (w 0x206c1fe808514a9 0x3ab473880f7033e 0x21dc472883b132a 0x13c52e80710102) (w 0x5c0118195001a 0xd40d78109022a 0x4c474c400d801e 0x5e31b80570736)) (q (w 0x29a4005801d1af9 0x1a4a005c6370c26 0x130459381b5025a 0x2e01a80170016) (w 0xaac4748e4d1f81 0x5e31b8ed3192e 0x217c43780b710f5 0x1c6c409401d8c6e))) (q (q (w 0x5e00b84c9102a 0x5c41f8f390ff5 0x21c4010801d1ce2 0x29740ca80230c6e) (w 0x14142cf81d6802f 0x5c2628b630c26 0x18dc0058063046e 0x42408a8035001a)) (q (w 0x5e052800d801e 0x32f2027c12d04c5 0x3346b58e0d0372 0x42401583610476) (w 0x191a02bc05b001e 0x15c0648b93009e 0x42400b80230d2e 0x754474404f801a)))) (q (q (q (w 0x237c41388e511ba 0x8403981af022a 0x3408a81950046 0x15e0848017009e) (w 0x15cc1fa840d190d 0x15c25c83c90172 0x5c006800f009e 0xd8c0998094809f)) (q (w 0x13c00687cd0c8a 0xc0459e4057802e 0xab41588da309fa 0x65c2a4817f0066) (w 0x22944ca8ead1f82 0x21dc472883b12fe 0x15c52e80710102 0x5c0118115009e))) (q (q (w 0xcaa019c1af0212 0x168c2868677025a 0xbc2fd8a3b0ae2 0xcc24180170cc6) (w 0x5c01b404f801e 0x1c6c77a8812806f 0x6047ef8e590282 0x454738803d00ea)) (q (w 0x236c38d88dc80af 0x42402b8063904e 0x8c00680371bea 0x13c52e8033032a) (w 0xde0078109002e 0x2bfc806814f015d 0x11a202bc3f7081a 0x39dc28686cd025a)))))) (q (q (q (q (q (w 0x2e40c380570ae6 0x13c01b84b9071e 0x3c00b800d022a 0x2c9c6ff40378066) (w 0x50c2f0802b06c2 0x120c0848663005e 0x1f340198017001e 0x9da015c00d006e)) (q (w 0xb6c06283cf0f52 0x3f2c0a48fc91cb2 0x18c08a81af00ea 0x8c43880211bea) (w 0x5c01b800d032a 0x3f22010c1090056 0x2f4c0d78fdf01ee 0x8425c905307fa))) (q (q (w 0x8c01980370056 0x3c084800d002e 0x160c4fe400d8252 0x344006400f95aa) (w 0x5d431f839a801b 0x3478f80cd09fe 0x25d415a8a70802f 0x21bc4878d890a82)) (q (w 0x30b44e78b2a8043 0x21dc2c28463130e 0x9ac1998c4e8057 0x3bdc73582750b7a) (w 0xac0908c2d0406 0x22944a68ead12fe 0x6bc43b89170b0a 0x2a34032402b822a)))) (q (q (q (w 0x31438a87930f76 0x242448985c1185a 0x4840d781151b52 0x1d641998052805f) (w 0xacc09c88048067 0x315201bc1150556 0x26ac54c804f80be 0x14e09081af022a)) (q (w 0x48415a8a970041 0x8c08a802b005e 0x235c0f188e48043 0x220446f88d111ba) (w 0x161c1cd83830042 0x134097863d0082 0x5c29e8561183e 0x185c006811504e6))) (q (q (w 0x2b0402740218d0a 0x45439b873b151a 0x19aa017c121035e 0x41c020c9ef0af2) (w 0x11e0d78115008e 0x8c090854313e1 0x4546d48909008e 0xd446881af0426)) (q (w 0x243c48b891b121a 0x38c6ca40478042 0x15ac018801b07f6 0x6bc23e8039030a) (w 0x195419d80268037 0x6bc1098121000a 0x9e00d8023006a 0x2aec6ea8fc70215))))) (q (q (q (q (w 0x237446b88db1c06 0x454013888111be 0xd402381af0426 0x12013c0210036) (w 0x9c47283e90242 0x8401a801b0046 0x3a002c1af0426 0x10408385390a7a)) (q (w 0x24240cd82e707fa 0x270c404400f9b52 0x1f3c0838b370146 0x17543dd89a9018a) (w 0x3c08d806f0b76 0x244c10485eb001a 0x992007c115035e 0x1e4c3d48da30aee))) (q (q (w 0x8c0908543018a 0x244c486800f0037 0x6bc468890f1236 0x3e0108005022a) (w 0x9e7268e6b12a1 0x27454c8e3b0639 0xcec5198af70eb2 0x62013c2b5004e)) (q (w 0x270c1fe89e10206 0x1eec40f80850bb2 0x39340628ef914e2 0x6bc00681151316) (w 0x270c34980188063 0xc7418d8b5505b6 0x2bdc3ac80851532 0xc419d8a331ce2)))) (q (q (q (w 0x34013811b0b76 0x78a018c115056a 0x27425681e71452 0x22b44bc896f12a2) (w 0x201cc2b51306 0x608a8943013a 0x203c71d857d03c5 0x2c0402282b5207e)) (q (w 0x2ea020ca330ebe 0x4020809102d6 0x27c028811104de 0x1d7c4f180551602) (w 0xcec51987590eba 0x608a82b50072 0x63c06a8085003d 0x17642ea83fd0bda))) (q (q (w 0x1cdc39d8b7f1582 0x22b4726896f145a 0x2d5200fc4831316 0xa54145808501fa) (w 0x28cc3ac89e31062 0x115c124801f0676 0x46c05185bb1d2e 0x41c08b85550002)) (q (w 0x8430b800d0062 0x45400782b5000a 0x14c01780328003 0x22b47268a711f1a) (w 0x45415a89831316 0x15f4132401f8242 0x2a0462a897112ce 0x1d643b089ab00a6)))))))) (q (q (q (q (q (w 0x7c19d8a3315ee 0x185c00080230242 0x3c15a8021000a 0x79c0164001822a) (w 0x220415a88d71baa 0x68c53c401f91be 0xb615a81ad15ee 0x407c0b4858d1f21)) (q (w 0x3fc57c80ab108a 0x3403080190a26 0xbe13c81c88033 0x7c41fe8a97017a) (w 0x43424e857d02ee 0xd1c1a184a1034a 0x2aec4ea86030362 0x2444e180190046))) (q (q (w 0xb40428097177e 0x45415a8617035e 0x17ac46e88df1102 0x82c04d401991d2) (w 0x1eec0bd81770baa 0x51408a81ad14c2 0x24c034402d801a 0x3a5c124802d010a)) (q (w 0x46c2aa80a30b76 0x220400681150a42 0xb608388e111be 0x1fbc132858902bd) (w 0xff401740338f52 0x5ac24e80bd03e2 0x6b473080850122 0x12d425980331392)))) (q (q (q (w 0x180c1a383430942 0x2aec08c811f13aa 0x7c00c802d0046 0x236c47088e90bd6) (w 0x444088df11ba 0x185c0d7800f056a 0x60108005022a 0x28cc10485eb014d)) (q (w 0x217c177887310f6 0x14010800110c6 0x14c0824001822a 0x8c03681ff0afa) (w 0x25d41f489871d5a 0x23944ca903912d6 0x4540d78877002a 0x42401080050002))) (q (q (w 0x5d44d0894e8003 0x9cc1cd851d002e 0xd40ee40058c6e 0x36ec09081c4801f) (w 0x234448480770046 0x454000800f121a 0x64005801a8033 0x243c48d8913121a)) (q (w 0x3c0d7811511a2 0x71200cc001000a 0x25bc4a881210802 0x8c08a88e91316) (w 0x6e007800500ee 0x2cc3b080bf1289 0x18dc090833b018e 0x144c03f8b44803f))))) (w 0x45415580371da6 0x218c6e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8855495624451339845790),(1,1917106),(2,1121528814138572982),(3,136904902983874),(4,1805962143481282566),(5,1085496717242654914),(6,1589400),(7,132506923622594),(8,1925315),(9,129208120254578),(10,16107888752),(11,1121525515066998978),(12,581899525468228640230294945823),(13,596758131592524845175352000543),(14,41210956511946397137943797997142212638),(15,40047760293936850557841246595414614047),(16,596758130485612094562660433969),(17,14362787926),(18,123707273224246),(19,41210733333627538423841590496236658710),(20,9187518992384485949593),(21,39881505337845647411556368286197932087),(24,337599158723433719355828446025625182134294),(29,7084346956007787855919),(30,16174653495),(31,1441218405574549533),(33,136904768397465),(36,14832820430),(37,45199106591100377962499118894051065862),(45,136905305702581),(51,136905372786903),(53,15705317591),(59,8892389112600168349890),(60,74962293205222907065262222),(61,15772475617),(62,1787947744971800582),(65,56829527426906984994210541569772888146),(82,1917143),(88,8301976199303757439023),(99,11807001703885046292535),(100,1121523315909525698),(104,193),(112,871582634144947686614732644408),(115,9150449851753615007760),(120,1548445),(121,1342130966025822218),(122,1378164161628233746),(125,4464404830053416173606),(128,1916992),(132,183),(138,46),(142,1117021362663440410),(145,1013428677844263113),(146,8486475169637500330190),(148,159),(154,75264635322574959376261330),(159,1548461),(163,123160135016604),(164,128658295873575),(177,61146942257474661218891827075759939618),(178,30225396227354094496661532),(190,9150670557277851238569),(200,136904903016642),(207,36573216069575572896079886),(214,1072086299564922611997169934350),(215,115),(218,74962293205222906528284860),(248,14905419600110310195234),(250,130869909614858166656557073),(252,132506923212957),(264,72846267147486191104483522),(265,1058472916629209118),(269,118211795427351),(279,27505128679287941501263894),(313,136904970092726),(315,1585388572990251095),(324,1080969473349263407),(349,1441218405574451217),(375,9150449851754554531870),(376,594269252609454745176567570470),(402,136901278662824),(405,16711827634),(423,1917111),(435,1441187618644942865),(461,16712040636),(538,1062978719844016334),(618,16711909549),(619,16443531475),(631,2040053),(671,121509860958346),(690,134156191015117),(691,2398346971400487780369),(717,15168413909),(766,14295728285),(782,1917123),(867,117659825176744),(875,16712007896),(878,14315123789751604543522),(890,3318025),(892,3481873),(894,1085497266461343889),(918,3186987),(924,3481903),(982,74960116241692341310070841),(998,15705358563),(1031,2398328957551734112270),(1191,132506923434153),(1237,3383583),(1265,3383599),(1274,15201107975181051633720),(1302,11142297321521979711530),(1324,118211527385238),(1328,1771099123350428139534),(1336,1771099121151404851214),(1344,3514721),(1354,123709890822338),(1355,3579082729848245289008),(1356,3383607),(1373,9150593984536427307062),(1403,2398328957551734079502),(1406,9150670557827942449320),(1408,3481969),(1427,1085484072456282306),(1450,8486322008206566809616),(1503,6715263390866586460175),(1513,15704965174),(1531,11437373169657520209951),(1533,3209985700644520189978),(1551,1121515617918664857),(1579,130307229155533),(1611,72846488431799447537066040),(1646,121509458231453),(1667,1288079523287638030),(1732,8486511180284925698087),(1786,15704768542),(1793,7600878300365559554063),(1830,9150620988537844391975),(1833,100949106358957323512569887),(1834,11437373169657520111647),(1836,15705309280),(1848,2398328957001978265617),(1863,1855545173246148655),(1881,8302025743848804311234),(1897,132506923434160),(1911,11142189240628413808657),(1916,1771099121151404851217),(1962,96723215973965195295293487),(1970,1080949679992332315),(1978,15704752156),(2006,1121530463137374361),(2020,16644915320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576215 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1e4c729857f0105 0x8c01081ad0f0a 0x237c440800500ee 0x380c46b88e111ba) (w 0x6c00f88db022a 0x3c08a80770046 0xacc37e881e8037 0x132403c401f8556)) (q (w 0x3be4538881f010a 0x23a47268121003e 0x3846c4401f8c6e 0x1d8454c8a811caa) (w 0x18dc19d80c70eb2 0x1eb413481648043 0x253c54b83470686 0x1b3c5938587192e))) (q (q (w 0x21140fc80f10bfa 0x237c44080050c6e 0x6d40a386ce805b 0x62c2c68a970706) (w 0x23740078637005a 0x140058abb11b6 0xacc37e8804805b 0x7c010802d0556)) (q (w 0x6400d800b0046 0x140078637022a 0x2c03b400f8002 0x218c177801d0046) (w 0x4240008005001e 0x15b400b82728003 0x3e0008005801a 0x18dc0be803b15f9)))) (q (q (q (w 0x1ec00681d1022a 0x454013802a802f 0x17ac17840198242 0xf400b401b922e) (w 0x24240e8801b002f 0x824007891b001a 0x40d780131226 0x3b4a00dc11511a2)) (q (w 0xa5c15582890162 0x212468387170e72 0x74440481c70116 0x82400d800d022a) (w 0x4544688913121a 0x6e00081af0026 0x315c2b284d70869 0x9c0838a5909ba))) (q (q (w 0x8442dc8015024a 0x4c08a855b0092 0x7600681d1035e 0x7401180170031) (w 0x40d780130c2e 0x14fa00bc01b001e 0x3cc367862d00b2 0x1b74472872d0c6e)) (q (w 0xd9c15d824902c6 0x20141c1838d1dde 0x1d640e88f55007e 0x1c5c4d58b010e72) (w 0x380c46b88451a0e 0x236c474802511c2 0x45400b888111be 0x6bc0098617001a))))) (q (q (q (q (w 0x5e00d800f0002 0x2a54018821b1d65 0x156c0058123002a 0xcec726400b801a) (w 0x1ff200acaf714e2 0x204c5aa80e7045e 0x22c15980148033 0x2c01181210032)) (q (w 0x3408a81d1038e 0x6c00b81af0026 0x12a005c001001e 0x82c079842500ba) (w 0xa5c37a872d036a 0x1ce40f886dd11ca 0xe2c1a381630df2 0x1f6438b8383071a))) (q (q (w 0x341c2b3880f14c2 0x20145df82b303ea 0x185c006814503a2 0x238447488df1102) (w 0x944228169022a 0x4c00d800b11b6 0x2e00081af001e 0x1cc407a81ef01e5)) (q (w 0x36c004807d0e86 0x28b418e8089010e 0x1d644f18a99052e 0xbbc43d836701f6) (w 0x7443ff82b3000a 0x21640008617001a 0x84c439820910c6 0x454005885f035e)))) (q (q (q (w 0x3a3c08040018212 0x2fdc5fd8a991eca 0x4d4195802305b6 0x33741fd859b0a1e) (w 0xa436b83310c02 0x4fc1cd847b183e 0x13bc7d6832509aa 0x408a800d00b6)) (q (w 0xf47d686c6800b 0x17ec02184ef00ce 0x40c88005001a 0x37d2002c00117a6) (w 0x402002c0050002 0x9dc4fa40098002 0x150c3a78a991502 0xcec01182db17ee))) (q (q (w 0x3f2405280031cb2 0x2f4c00280010012 0xe0008df50002 0xe0018001069d) (w 0x16006856d0191 0x4840b48e711025 0x2f4c7ba80230676 0x240358fc9023a)) (q (w 0x340e88001022a 0x32002c003000a 0x22c0cf400b838e 0x8c0908fc90032) (w 0x1ac0a48bd3000e 0x2c00287cd0012 0x4006811503a2 0xd3c0008df50006)))))) (w 0x606881290002 0x861d0022 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h114 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3899,(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,Z1763,Z2681⟩,⟨⟨(R Z295 u66 66),Z3983,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),Z1955,Z2968⟩,⟨⟨(R Z509 u66 66),Z4062,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),(R u34 Z2128 34),Z3424⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,(R Z1498 u125 125),(R u61 Z2295 61),Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3919,(R u1 Z89 1),(R u1 Z89 1)⟩,Z966,Z1795,Z2732⟩,⟨⟨Z332,Z4007,Z332,Z332⟩,(R u95 Z1163 95),Z2011,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z531,Z4081,Z531,Z531⟩,(R u95 Z1368 95),Z2170,Z3491⟩,⟨Z735,(R u126 Z1545 126),(R u126 Z2374 126),Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u98 Z1836 98),(R u126 Z2793 126)⟩,⟨⟨(R u80 Z381 80),Z4025,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1205,Z2043,(R u126 Z3220 126)⟩,⟨⟨Z563,Z4103,Z563,Z563⟩,Z1406,Z2226,Z3553⟩,⟨(R u80 Z813 80),(R (R Z1628 u31 31) u64 64),(R Z2537 u114 114),Z3799⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3965,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1070,(R Z1903 u109 109),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2064,Z3325⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,Z1441,Z2259,Z3618⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3903,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,Z1770,Z2691⟩,⟨⟨Z306,Z3987,Z306,Z306⟩,(R u82 Z1121 82),(R (R Z1979 u47 47) u55 55),Z2995⟩,⟨⟨Z513,Z4067,Z513,Z513⟩,(R u82 Z1322 82),(R u34 Z2135 34),Z3439⟩,⟨⟨(R Z668 u109 109),Z4155,(R Z668 u109 109),(R Z668 u109 109)⟩,Z1503,Z2330,Z3706⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z341,Z4011,Z341,Z341⟩,(R Z1178 u119 119),Z2017,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,(R u95 Z1378 95),(R (R Z2195 u47 47) u59 59),Z3500⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u127 (R u95 Z1586 95) 127),Z2446,Z3764⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3946,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1023,(R u98 Z1841 98),Z2859⟩,⟨⟨(R u80 Z394 80),Z4030,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1223,Z2047,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,Z1413,Z2233,Z3572⟩,⟨(R u80 Z817 80),(R u95 Z1633 95),(R u34 (R u18 Z2557 18) 34),Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3969,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,(R u34 Z1917 34),(R u61 Z2930 61)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2077,Z3335⟩,⟨⟨Z622,(R Z4128 u109 109),Z622,Z622⟩,Z1447,Z2266,Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1720 34),Z2647,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,Z940,Z1780,(R Z2696 u114 114)⟩,⟨⟨Z314,Z3992,Z314,Z314⟩,Z1141,Z1985,(R u126 Z3004 126)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,(R u82 Z1332 82),(R u98 Z2151 98),Z3460⟩,⟨⟨(R Z694 u16 16),Z4160,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1525 u62 62),Z2342,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),(R u34 Z1812 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,Z1187,Z2021,(R Z3123 u128 128)⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1394,Z2205,Z3521⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1594 95) 127),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,Z1051,Z1866,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,Z1228,Z2054,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R Z590 u16 16),Z4112,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1429,Z2250,Z3579⟩,⟨(R u80 Z821 80),(R u95 (R u80 Z1640 80) 95),Z2604,Z3828⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3973,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2948⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2100,Z3351⟩,⟨⟨Z627,Z4135,Z627,Z627⟩,(R u61 Z1465 61),Z2271,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),Z2655,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z1790,(R u61 Z2705 61)⟩,⟨⟨Z318,(R Z3997 u109 109),Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z3091⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2160 98),Z3465⟩,⟨(R u80 Z712 80),(R u126 Z1536 126),Z2368,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u98 Z1826 98),Z2782⟩,⟨⟨Z352,Z4021,Z352,Z352⟩,Z1197,Z2039,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z557,Z4097,Z557,Z557⟩,Z1400,(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨(R u80 Z808 80),(R u127 (R u95 Z1599 95) 127),(R (R Z2482 u111 111) u128 128),Z3791⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,Z1059,Z1882,Z2904⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1233,Z2058,Z3319⟩,⟨⟨(R u80 Z604 80),Z4118,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1436,Z2255,Z3614⟩,⟨(R u80 Z826 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3978,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u18 Z1297 18),Z2117,Z3395⟩,⟨⟨Z632,Z4139,Z632,Z632⟩,(R u95 Z1475 95),(R u61 Z2284 61),Z3665⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),Z2673,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1765,Z2682⟩,⟨⟨(R Z298 u66 66),Z3984,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z1958,(R Z2990 u62 62)⟩,⟨⟨(R Z510 u66 66),Z4063,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1308 18),(R u34 Z2131 34),Z3432⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,Z1500,(R u61 Z2296 61),Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3921,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,Z1796,Z2733⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,(R u95 Z1166 95),Z2013,(R Z3097 u64 64)⟩,⟨⟨Z536,Z4082,Z536,Z536⟩,Z1369,Z2174,Z3493⟩,⟨(R (R Z746 u16 16) u47 47),(R u126 Z1546 126),(R u126 Z2375 126),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R u98 Z1837 98),(R u126 Z2794 126)⟩,⟨⟨(R u80 Z384 80),Z4026,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1212,Z2044,(R u126 Z3221 126)⟩,⟨⟨Z564,(R Z4104 u109 109),Z564,Z564⟩,Z1407,Z2229,Z3559⟩,⟨(R u80 Z814 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2538 u114 114),Z3800⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3966,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1072,Z1905,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2065,Z3327⟩,⟨⟨Z619,(R Z4124 u109 109),Z619,Z619⟩,Z1442,Z2261,Z3619⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),(R Z2644 u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3904,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z1777,Z2692⟩,⟨⟨Z308,Z3988,Z308,Z308⟩,Z1126,(R (R Z1982 u47 47) u55 55),(R u126 Z2997 126)⟩,⟨⟨Z515,Z4068,Z515,Z515⟩,(R u82 Z1323 82),(R u34 Z2137 34),Z3445⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,Z1512,Z2331,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3925,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z342,Z4012,Z342,Z342⟩,Z1182,Z2018,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,(R u95 Z1379 95),(R (R Z2196 u47 47) u59 59),Z3506⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R (R Z2456 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3950,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1025,Z1850,Z2878⟩,⟨⟨(R u80 Z397 80),Z4031,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1224,Z2051,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z575,Z4109,Z575,Z575⟩,Z1424,Z2235,Z3575⟩,⟨(R u80 Z818 80),(R u95 Z1634 95),(R u34 (R u18 Z2560 18) 34),Z3817⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3970,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),(R u34 Z1918 34),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,Z2089,Z3337⟩,⟨⟨Z624,(R Z4129 u109 109),Z624,Z624⟩,(R u61 Z1454 61),Z2267,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1723 34),Z2652,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3908 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,Z1781,(R Z2697 u114 114)⟩,⟨⟨Z315,Z3994,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z1988,(R u126 Z3010 126)⟩,⟨⟨Z521,Z4073,Z521,Z521⟩,(R u82 Z1334 82),(R u98 Z2152 98),Z3462⟩,⟨⟨(R Z695 u16 16),Z4162,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u126 Z1530 126),Z2344,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3930 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z984 18),(R u34 Z1813 34),Z2753⟩,⟨⟨Z347,Z4018,Z347,Z347⟩,Z1190,Z2025,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,Z1395,Z2211,Z3524⟩,⟨(R u80 Z804 80),(R u127 (R u95 Z1595 95) 127),(R u80 Z2474 80),Z3784⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,Z1053,Z1867,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1229,Z2055,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u80 Z592 80),(R Z4114 u109 109),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1430,Z2252,Z3601⟩,⟨(R u80 Z822 80),(R u80 Z1644 80),(R (R Z2615 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3975,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z2958⟩,⟨⟨(R u65 Z452 65),Z4054,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),Z2106,Z3352⟩,⟨⟨Z628,Z4136,Z628,Z628⟩,(R u61 Z1466 61),Z2273,Z3649⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),Z2664,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z1791,(R u61 Z2708 61)⟩,⟨⟨Z319,(R Z3998 u109 109),Z319,Z319⟩,(R u95 Z1157 95),(R (R Z2008 u111 111) u119 119),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2161 98),Z3467⟩,⟨(R u80 Z713 80),(R u126 Z1539 126),(R u126 Z2369 126),Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u98 Z1827 98),Z2783⟩,⟨⟨(R Z374 u16 16),Z4022,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1199,Z2040,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,Z1401,(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨(R u80 Z810 80),(R u95 Z1600 95),Z2488,Z3792⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3962,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1064,Z1888,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4040 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2059,Z3321⟩,⟨⟨(R u80 Z609 80),Z4119,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1437,Z2256,Z3615⟩,⟨(R u80 Z827 80),(R u34 (R u1 Z1666 1) 34),Z2623,Z3842⟩⟩,⟨⟨⟨Z244,Z3979,Z244,Z244⟩,(R u18 Z1095 18),(R u98 Z1948 98),(R Z2962 u123 123)⟩,⟨⟨(R Z483 u2 2),Z4059,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1299 18),(R u34 Z2119 34),Z3397⟩,⟨⟨Z633,Z4141,Z633,Z633⟩,Z1478,Z2285,Z3670⟩,⟨(R u82 Z907 82),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2678,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3901,(R u1 Z12 1),(R u1 Z12 1)⟩,Z926,Z1768,Z2683⟩,⟨⟨Z300,Z3985,Z300,Z300⟩,(R u82 Z1115 82),Z1959,(R u126 Z2992 126)⟩,⟨⟨(R Z511 u66 66),Z4065,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1316 82),(R u34 Z2132 34),Z3434⟩,⟨⟨(R Z666 u109 109),Z4153,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1501,(R Z2298 u47 47),Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,Z1799,Z2736⟩,⟨⟨Z335,Z4009,Z335,Z335⟩,(R u95 Z1169 95),Z2014,Z3111⟩,⟨⟨Z541,(R Z4083 u109 109),Z541,Z541⟩,Z1370,(R (R Z2191 u47 47) u59 59),Z3495⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1547,(R Z2377 u109 109),Z3762⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,(R u82 Z1012 82),(R u98 Z1838 98),Z2795⟩,⟨⟨(R u80 Z387 80),Z4028,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1215,Z2045,(R u126 Z3222 126)⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,Z1411,Z2230,Z3560⟩,⟨(R u80 Z815 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2539 u114 114),Z3810⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3967,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1074,(R u34 Z1910 34),Z2912⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,Z2068,Z3328⟩,⟨⟨Z620,(R Z4125 u109 109),Z620,Z620⟩,Z1443,Z2262,Z3620⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2645 u119 119) u123 123),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1778,Z2693⟩,⟨⟨Z309,Z3989,Z309,Z309⟩,Z1129,(R (R Z1983 u47 47) u55 55),(R u126 Z2998 126)⟩,⟨⟨Z517,(R Z4069 u109 109),Z517,Z517⟩,(R u82 Z1325 82),(R u98 Z2145 98),Z3452⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,Z1514,Z2333,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z973 18),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,Z1184,Z2019,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R u95 Z1384 95),Z2198,Z3517⟩,⟨(R u95 (R u80 Z756 80) 95),(R u127 (R u95 Z1589 95) 127),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3769⟩⟩,⟨⟨⟨Z172,(R Z3951 u109 109),Z172,Z172⟩,Z1037,Z1852,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4032,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1226,Z2052,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R Z586 u16 16),Z4110,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1427,Z2240,Z3577⟩,⟨(R u80 Z819 80),(R u95 (R u80 Z1635 80) 95),(R u34 (R u18 Z2561 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3971 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),(R u34 Z1922 34),Z2946⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,Z2093,Z3339⟩,⟨⟨Z625,(R Z4130 u109 109),Z625,Z625⟩,(R u61 Z1456 61),Z2268,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2653,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3909,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,Z1782,(R Z2699 u114 114)⟩,⟨⟨Z316,Z3995,Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),Z1991,(R Z3015 u114 114)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1341,(R u98 Z2154 98),Z3463⟩,⟨⟨(R u80 Z701 80),Z4163,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u126 Z1533 126),(R Z2354 u62 62),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u34 Z1814 34),(R Z2778 u62 62)⟩,⟨⟨Z350,Z4019,Z350,Z350⟩,Z1191,Z2028,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,Z1398,(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨(R u80 Z806 80),(R u127 (R u95 Z1597 95) 127),(R u80 Z2476 80),Z3787⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,Z1057,Z1877,Z2897⟩,⟨⟨(R u1 Z414 1),Z4037,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1230,Z2056,Z3317⟩,⟨⟨(R u80 Z597 80),Z4115,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1432,Z2253,Z3602⟩,⟨(R u80 Z823 80),(R u80 Z1646 80),(R (R Z2616 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3976,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z455,(R Z4055 u109 109),Z455,Z455⟩,(R u18 Z1293 18),(R Z2112 u109 109),Z3357⟩,⟨⟨Z630,Z4137,Z630,Z630⟩,(R u61 Z1467 61),Z2275,Z3651⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),Z2670,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3915,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z963,Z1792,(R u61 Z2709 61)⟩,⟨⟨Z320,Z4000,Z320,Z320⟩,Z1158,(R (R Z2009 u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2163 98),Z3488⟩,⟨Z722,(R u126 Z1541 126),Z2370,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R u126 Z2787 126)⟩,⟨⟨(R Z377 u16 16),Z4023,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1200,Z2041,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z559,Z4099,Z559,Z559⟩,Z1403,Z2223,Z3543⟩,⟨(R u80 Z811 80),Z1606,Z2513,Z3794⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3963,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,Z2060,Z3323⟩,⟨⟨(R u80 Z610 80),Z4120,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1438,Z2257,Z3616⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2630,Z3847⟩⟩,⟨⟨⟨Z249,Z3981,Z249,Z249⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z484 u2 2),Z4060,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1302 18),(R u34 Z2125 34),Z3399⟩,⟨⟨Z634,Z4143,Z634,Z634⟩,Z1479,(R u61 Z2286 61),Z3680⟩,⟨(R u82 Z910 82),Z1746,Z2679,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3902,(R u1 Z14 1),(R u1 Z14 1)⟩,Z934,Z1769,Z2690⟩,⟨⟨Z303,Z3986,Z303,Z303⟩,(R u82 Z1120 82),Z1965,Z2994⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u82 Z1319 82),(R u34 Z2134 34),Z3437⟩,⟨⟨(R Z667 u109 109),Z4154,(R Z667 u109 109),(R Z667 u109 109)⟩,Z1502,Z2329,Z3704⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u34 Z1800 34),Z2745⟩,⟨⟨Z336,Z4010,Z336,Z336⟩,(R u95 Z1172 95),Z2016,Z3112⟩,⟨⟨Z542,(R Z4084 u109 109),Z542,Z542⟩,(R u95 Z1372 95),(R (R Z2193 u47 47) u59 59),Z3496⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2435,Z3763⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1021,(R u98 Z1839 98),(R Z2802 u114 114)⟩,⟨⟨(R u80 Z388 80),Z4029,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1218,Z2046,(R u126 Z3223 126)⟩,⟨⟨Z569,Z4106,Z569,Z569⟩,Z1412,Z2231,Z3561⟩,⟨(R u80 Z816 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3968,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1075,(R u34 Z1916 34),(R u61 Z2919 61)⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,Z2076,Z3333⟩,⟨⟨Z621,(R Z4127 u109 109),Z621,Z621⟩,Z1445,Z2265,Z3632⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2646 u119 119) u123 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z1779,(R Z2695 u114 114)⟩,⟨⟨Z310,Z3990,Z310,Z310⟩,Z1135,(R (R Z1984 u47 47) u55 55),(R u126 Z3003 126)⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,(R u82 Z1329 82),(R u98 Z2148 98),Z3458⟩,⟨⟨(R Z693 u16 16),Z4159,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1522 u62 62),Z2338,Z3721⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u34 Z1811 34),(R Z2751 u125 125)⟩,⟨⟨Z345,Z4014,Z345,Z345⟩,Z1186,Z2020,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,(R Z1391 u123 123),Z2200,Z3519⟩,⟨(R u95 (R u80 Z758 80) 95),(R u127 (R u95 Z1592 95) 127),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3773⟩⟩,⟨⟨⟨Z176,Z3955,Z176,Z176⟩,Z1048,Z1854,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,Z1227,Z2053,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4111,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1428,Z2242,Z3578⟩,⟨(R u80 Z820 80),(R u95 Z1637 95),Z2594,Z3826⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3972,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R u98 Z1932 98),Z2947⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,Z2094,Z3341⟩,⟨⟨Z626,(R Z4131 u109 109),Z626,Z626⟩,(R u61 Z1457 61),Z2269,Z3642⟩,⟨(R u18 Z894 18),(R u98 Z1730 98),Z2654,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3912,(R u65 Z30 65),(R u65 Z30 65)⟩,Z953,Z1789,Z2700⟩,⟨⟨Z317,Z3996,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),Z1997,Z3071⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,Z1349,(R u98 Z2157 98),Z3464⟩,⟨⟨(R u80 Z711 80),Z4165,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u126 Z1535 126),(R u126 Z2367 126),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z986 18),(R u34 Z1815 34),(R u126 Z2781 126)⟩,⟨⟨Z351,Z4020,Z351,Z351⟩,Z1192,Z2031,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z556,Z4096,Z556,Z556⟩,Z1399,(R (R Z2219 u111 111) u123 123),Z3539⟩,⟨(R u80 Z807 80),(R u127 (R u95 Z1598 95) 127),(R u80 Z2479 80),Z3789⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3959,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1058,Z1881,Z2898⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1232,Z2057,Z3318⟩,⟨⟨(R u80 Z603 80),Z4116,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1433,Z2254,Z3613⟩,⟨(R u80 Z824 80),Z1659,(R (R Z2619 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3977,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1093 18),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,(R u18 Z1296 18),(R Z2115 u109 109),Z3359⟩,⟨⟨Z631,Z4138,Z631,Z631⟩,(R u95 Z1474 95),(R u61 Z2282 61),Z3661⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2671,Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z964,Z1794,(R u61 Z2720 61)⟩,⟨⟨Z330,Z4006,Z330,Z330⟩,(R u95 Z1160 95),(R (R Z2010 u111 111) u119 119),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z530,Z4080,Z530,Z530⟩,(R (R Z1367 u31 31) u59 59),Z2166,Z3489⟩,⟨Z724,(R u126 Z1542 126),(R u126 Z2371 126),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1829 98),(R u126 Z2788 126)⟩,⟨⟨(R Z378 u16 16),(R Z4024 u109 109),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1202,Z2042,(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z561,Z4100,Z561,Z561⟩,Z1404,Z2224,Z3547⟩,⟨(R u80 Z812 80),Z1617,Z2525,Z3795⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3964,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1069,(R Z1900 u109 109),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2063,Z3324⟩,⟨⟨Z615,Z4121,Z615,Z615⟩,Z1440,Z2258,Z3617⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨Z262,Z3982,Z262,Z262⟩,(R u82 Z1107 82),(R u98 Z1950 98),Z2965⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,(R u18 Z1303 18),(R u34 Z2126 34),Z3418⟩,⟨⟨Z643,Z4145,Z643,Z643⟩,(R u95 Z1484 95),(R u61 Z2293 61),Z3683⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1752,Z2680,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
