import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1867673 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023577) (lf 15772442827) (lf 141838208024582)) (node (lf 10403111059) (lf 963883583378350214) (lf 136905641074869) (lf 10403111059)) (node (lf 10671595673) (lf 1080978823360086160) (lf 3178821) (lf 10671595673)) (node (lf 96218744414351) (lf 1024093) (lf 3416479) (lf 96218744414351))) (node (node (lf 40133852274697) (lf 9150418326558640242840) (lf 139104127639725) (lf 40133852274697)) (node (lf 30238247673863) (lf 1663051) (lf 1990891) (lf 30238247673863)) (node (lf 1368103) (lf 7852433429) (lf 3473751) (lf 1368103)) (node (lf 97318524493969) (lf 63229100089443) (lf 117657945423896) (lf 97318524493969))) (node (node (lf 13624500363) (lf 450607) (lf 1990771) (lf 13624500363)) (node (lf 7896026202252887867526) (lf 14832738507) (lf 3350935) (lf 7896026202252887867526)) (node (lf 15637749927) (lf 119311441649815) (lf 3342691) (lf 15637749927)) (node (lf 133053122240658) (lf 127558852821190) (lf 1884262) (lf 133053122240658))) (node (node (lf 113811198697611) (lf 14228750536) (lf 1099011914909499570) (lf 113811198697611)) (node (lf 2080595979) (lf 1712209) (lf 3195173) (lf 2080595979)) (node (lf 1417261) (lf 136903762043081) (lf 3506545) (lf 1417261)) (node (lf 3825655847) (lf 136904835915977) (lf 133056342933606) (lf 3825655847)))) (node (node (node (lf 9799024774) (lf 101717107974297) (lf 1941613) (lf 9799024774)) (node (lf 14161240211) (lf 7047028807) (lf 1693419988130267192) (lf 14161240211)) (node (lf 12953313433) (lf 7718215763) (lf 3342663) (lf 12953313433)) (node (lf 96768768655502) (lf 139103053717661) (lf 3383707) (lf 96768768655502))) (node (node (lf 5033271307) (lf 68723570810909) (lf 1974385) (lf 5033271307)) (node (lf 100615985504407) (lf 7181295691) (lf 1711436585663037532) (lf 100615985504407)) (node (lf 127005338443943) (lf 16443416787) (lf 3391835) (lf 127005338443943)) (node (lf 132503030849681) (lf 15705358563) (lf 1277980) (lf 132503030849681))) (node (node (lf 774704907479523466) (lf 1581121) (lf 1666395641519816786) (lf 774704907479523466)) (node (lf 10330573028832560988168) (lf 8707854109071898132620) (lf 3547567) (lf 10330573028832560988168)) (node (lf 15637881001) (lf 118211594469526) (lf 3506535) (lf 15637881001)) (node (lf 7852171285) (lf 1908841) (lf 2031736) (lf 7852171285))) (node (node (lf 113811198828687) (lf 56630687899719) (lf 66528306159669) (lf 113811198828687)) (node (lf 85772310036618) (lf 5436465169) (lf 3162411) (lf 85772310036618)) (node (lf 12684992683) (lf 136903761928345) (lf 3506547) (lf 12684992683)) (node (lf 11437233557518980268054) (lf 1080992019110232232) (lf 136355548954736) (lf 11437233557518980268054)))) (node (node (node (lf 10134610055) (lf 136902151184567) (lf 68726792478797) (lf 10134610055)) (node (lf 15944596496403) (lf 14027399367) (lf 136905641238713) (lf 15944596496403)) (node (lf 12953264273) (lf 7718199315) (lf 3408207) (lf 12953264273)) (node (lf 35737416605713) (lf 138553297830044) (lf 113259361976336) (lf 35737416605713))) (node (node (lf 9597722763) (lf 106115557073053) (lf 1657386792259289136) (lf 9597722763)) (node (lf 100615985488019) (lf 113813212455051) (lf 16980484285) (lf 100615985488019)) (node (lf 127005338427527) (lf 14564368533) (lf 3318163) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 57731273482311) (lf 138548935098396) (lf 8855234388183685070992))) (node (node (lf 43431850270727) (lf 12953559217) (lf 16443662563) (lf 43431850270727)) (node (lf 14563877013) (lf 1504246261309030414) (lf 3244315) (lf 14563877013)) (node (lf 1342097980676988938) (lf 5973401625) (lf 3457387) (lf 1342097980676988938)) (node (lf 16443154611) (lf 66527500755017) (lf 136352327729216) (lf 16443154611))) (node (node (lf 10035389090457605750796) (lf 56630687883271) (lf 68727597867061) (lf 10035389090457605750796)) (node (lf 10478164998020038606860) (lf 7583965201) (lf 3309875) (lf 10478164998020038606860)) (node (lf 15906250925) (lf 1117012018828214424) (lf 3375481) (lf 15906250925)) (node (lf 101167352135846) (lf 59930564976683) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355901063) (lf 106115288703129) (lf 13429734148749316948012) (lf 13355901063)) (node (lf 810733705035423890) (lf 14564335817) (lf 136905573990584) (lf 810733705035423890)) (node (lf 1417385) (lf 133605092909203) (lf 3391829) (lf 1417385)) (node (lf 106114751783085) (lf 23623073872) (lf 138548129792016) (lf 106114751783085))) (node (node (lf 11476787339) (lf 1135011022027194524) (lf 132506990739664) (lf 11476787339)) (node (lf 118208171532423) (lf 1679437) (lf 3227907) (lf 118208171532423)) (node (lf 7046897705) (lf 1540279456911376406) (lf 3473761) (lf 7046897705)) (node (lf 100617462112403) (lf 1612345298024710182) (lf 1490998) (lf 100617462112403))) (node (node (lf 96217938927759) (lf 178126521466952) (lf 16309313747) (lf 96217938927759)) (node (lf 1269787) (lf 114363102478534) (lf 3359007) (lf 1269787)) (node (lf 95669055742090) (lf 5973286937) (lf 3285391) (lf 95669055742090)) (node (lf 16443220149) (lf 13282160193960348811304) (lf 138552290541646) (lf 16443220149))) (node (node (lf 1204243) (lf 127007486189767) (lf 136905641320629) (lf 1204243)) (node (lf 10671579287) (lf 132505178595473) (lf 3309887) (lf 10671579287)) (node (lf 1433647) (lf 190221015138330) (lf 3187075) (lf 1433647)) (node (lf 1515577) (lf 1630361895557480490) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 66524279021593) (lf 15772442795) (lf 1138823)) (node (lf 12013723795) (lf 1035941177416278150) (lf 1135041812513849524) (lf 12013723795)) (node (lf 10671595665) (lf 1080978823225868432) (lf 3293509) (lf 10671595665)) (node (lf 792729753094504590) (lf 761885) (lf 3441021) (lf 792729753094504590))) (node (node (lf 900812294115631238) (lf 9150449853405299277976) (lf 139104396091565) (lf 900812294115631238)) (node (lf 47830433718279) (lf 5302231115) (lf 16913416426) (lf 47830433718279)) (node (lf 56628540153895) (lf 102762974726248130400632852) (lf 3490135) (lf 56628540153895)) (node (lf 132503030849705) (lf 194620672491619) (lf 128653061865496) (lf 132503030849705))) (node (node (lf 7453250302387237781643) (lf 450591) (lf 64329148555347) (lf 7453250302387237781643)) (node (lf 1253401) (lf 13758980237) (lf 3449251) (lf 1253401)) (node (lf 12416589993) (lf 118761685926086) (lf 3359079) (lf 12416589993)) (node (lf 1482805) (lf 127558852821158) (lf 1917034) (lf 1482805))) (node (node (lf 96217938911367) (lf 1630279) (lf 2007157) (lf 96217938911367)) (node (lf 10404098780955983101962) (lf 62127843434573) (lf 3227941) (lf 10404098780955983101962)) (node (lf 4094009387) (lf 119311441666201) (lf 3359091) (lf 4094009387)) (node (lf 3825655831) (lf 136904835915945) (lf 138553901154406) (lf 3825655831)))) (node (node (node (lf 4764803079) (lf 136901614297269) (lf 68727060930667) (lf 4764803079)) (node (lf 14161436819) (lf 7047094345) (lf 1693419988130136120) (lf 14161436819)) (node (lf 12953313425) (lf 63227623530515) (lf 3424585) (lf 12953313425)) (node (lf 96218677297294) (lf 139103053652125) (lf 83572547584016) (lf 96218677297294))) (node (node (lf 1812062219) (lf 68723570745373) (lf 62129722695729) (lf 1812062219)) (node (lf 118208171548823) (lf 5302214667) (lf 1711436585662906428) (lf 118208171548823)) (node (lf 127005875314855) (lf 14295916693) (lf 3473755) (lf 127005875314855)) (node (lf 132504104607917) (lf 16242229475) (lf 113260167282716) (lf 132504104607917))) (node (node (lf 918820095555379338) (lf 4362575929) (lf 1666395641519816754) (lf 918820095555379338)) (node (lf 10330573028832560971784) (lf 1695823) (lf 3383707) (lf 10330573028832560971784)) (node (lf 1400875) (lf 1777753) (lf 3342697) (lf 1400875)) (node (lf 12416622771) (lf 66528037642343) (lf 2064508) (lf 12416622771))) (node (node (lf 7600770206283894702214) (lf 56630687948871) (lf 68727329415253) (lf 7600770206283894702214)) (node (lf 1286173) (lf 62127843434513) (lf 3522863) (lf 1286173)) (node (lf 11611234445) (lf 977398781112287384) (lf 3539315) (lf 11611234445)) (node (lf 101717107957927) (lf 1117020816129196200) (lf 138554572243056) (lf 101717107957927)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 59930564993069) (lf 11208351879)) (node (lf 29139004497941) (lf 14564270279) (lf 136904835801273) (lf 29139004497941)) (node (lf 86871888822416) (lf 133605092925651) (lf 3440975) (lf 86871888822416)) (node (lf 62125695672337) (lf 193520221225040) (lf 131951059927056) (lf 62125695672337))) (node (node (lf 10403029131) (lf 139101174472877) (lf 132507057856689) (lf 10403029131)) (node (lf 118208171532435) (lf 129206509461643) (lf 1139544861982818492) (lf 118208171532435)) (node (lf 127005875298439) (lf 9003002018649834406036) (lf 3375457) (lf 127005875298439)) (node (lf 1466419) (lf 1612345848116297798) (lf 1294366) (lf 1466419))) (node (node (lf 43432789811215) (lf 12953526449) (lf 16443662547) (lf 43432789811215)) (node (lf 119309428007061) (lf 1504245711217672206) (lf 3277083) (lf 119309428007061)) (node (lf 96218878664843) (lf 48934106505241) (lf 3506539) (lf 96218878664843)) (node (lf 12685090997) (lf 66527500754985) (lf 128656685744206) (lf 12685090997))) (node (node (lf 14026940559) (lf 12027736546106405347334) (lf 13724918087124272185396) (lf 14026940559)) (node (lf 8117414155484147122316) (lf 132505178595533) (lf 3522871) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 190221686292554) (lf 3424633) (lf 15906349229)) (node (lf 101167352135830) (lf 1630362445917470794) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13356032135) (lf 136902151184565) (lf 139104396091627) (lf 13356032135)) (node (lf 954848893111279762) (lf 15638077641) (lf 136904768684216) (lf 954848893111279762)) (node (lf 1482921) (lf 117661972979858) (lf 3359063) (lf 1482921)) (node (lf 97318524526737) (lf 23623041104) (lf 1245208) (lf 97318524526737))) (node (node (lf 13624270987) (lf 532535) (lf 132506990739632) (lf 13624270987)) (node (lf 118209782210711) (lf 7315497035) (lf 3260675) (lf 118209782210711)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3490145) (lf 11879653543)) (node (lf 133602945179827) (lf 128108608643239) (lf 1572928) (lf 133602945179827))) (node (node (lf 113811198713999) (lf 1679561) (lf 16309313715) (lf 113811198713999)) (node (lf 2080612379) (lf 114363102478478) (lf 3440927) (lf 2080612379)) (node (lf 128654538801323) (lf 8120901657) (lf 3375473) (lf 128654538801323)) (node (lf 9002857885867424759956) (lf 136905372803303) (lf 128657222615126) (lf 9002857885867424759956))) (node (node (lf 1812127763) (lf 127008023109831) (lf 134706483601589) (lf 1812127763)) (node (lf 10671579279) (lf 132505178579089) (lf 3350935) (lf 10671579279)) (node (lf 11142049619144025096206) (lf 1810525) (lf 3219847) (lf 11142049619144025096206)) (node (lf 31339772715033) (lf 15906726115) (lf 31339772715033) (lf 31339772715033))))) (node (node (node (node (lf 1204359) (lf 94300641405253634983526424) (lf 15772246187) (lf 1204359)) (node (lf 14161207443) (lf 1035945575462789254) (lf 1135043461982617780) (lf 14161207443)) (node (lf 12953313437) (lf 1728595) (lf 3342661) (lf 12953313437)) (node (lf 96768768688294) (lf 8389369885) (lf 3506557) (lf 96768768688294))) (node (node (lf 900812294652502150) (lf 1548349) (lf 132507057627309) (lf 900812294652502150)) (node (lf 47832447000599) (lf 58829174317131) (lf 2072701) (lf 47832447000599)) (node (lf 56628540137479) (lf 14564368595) (lf 3539287) (lf 56628540137479)) (node (lf 106114751783057) (lf 194621209362531) (lf 136349643374616) (lf 106114751783057))) (node (node (lf 15944059559947) (lf 385055) (lf 64329148424243) (lf 15944059559947)) (node (lf 10330573011789929414664) (lf 14832771277) (lf 3482023) (lf 10330573011789929414664)) (node (lf 15637815465) (lf 118761685926038) (lf 3424615) (lf 15637815465)) (node (lf 7852171315) (lf 127558852591782) (lf 1966192) (lf 7852171315))) (node (node (lf 113810124955783) (lf 56630151028807) (lf 68727597867123) (lf 113810124955783)) (node (lf 87421711769747) (lf 62127843434569) (lf 3309861) (lf 87421711769747)) (node (lf 7315234829) (lf 136903762043033) (lf 3424627) (lf 7315234829)) (node (lf 3691405335) (lf 136905372803273) (lf 136355146301546) (lf 3691405335)))) (node (node (node (lf 4764852231) (lf 106115288719529) (lf 62129722712141) (lf 4764852231)) (node (lf 7748434236364146507923) (lf 7047028745) (lf 1693419987324829752) (lf 7748434236364146507923)) (node (lf 12953297049) (lf 7718232147) (lf 3342667) (lf 12953297049)) (node (lf 1450033) (lf 121510263619740) (lf 85771570872336) (lf 1450033))) (node (node (lf 5033287691) (lf 106115557138589) (lf 1657386792527921232) (lf 5033287691)) (node (lf 100615582834823) (lf 12175328513094859710474) (lf 1711436585126035516) (lf 100615582834823)) (node (lf 100617059360903) (lf 14832836821) (lf 3490139) (lf 100617059360903)) (node (lf 132504104607913) (lf 16242262243) (lf 117658213859356) (lf 132504104607913))) (node (node (lf 918828892453707914) (lf 1441187618913452080) (lf 1666395641519685682) (lf 918828892453707914)) (node (lf 12416393367) (lf 1504246261309063238) (lf 3457297) (lf 12416393367)) (node (lf 58827026571307) (lf 48934106603545) (lf 3359083) (lf 58827026571307)) (node (lf 12685058227) (lf 62129454243913) (lf 126456722931776) (lf 12685058227))) (node (node (lf 7600842263877932630150) (lf 47834057990151) (lf 68727329415221) (lf 7600842263877932630150)) (node (lf 33537051025429) (lf 7583965257) (lf 3162419) (lf 33537051025429)) (node (lf 15906218155) (lf 1117012018962530456) (lf 3309941) (lf 15906218155)) (node (lf 101717107859607) (lf 1117024664621220008) (lf 136355683172466) (lf 101717107859607)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 68727060930637) (lf 13355835527)) (node (lf 46731190542357) (lf 15638012103) (lf 136905574121688) (lf 46731190542357)) (node (lf 105563586494608) (lf 118211795902611) (lf 3457359) (lf 105563586494608)) (node (lf 62125695639569) (lf 193520221225040) (lf 133050571571216) (lf 62125695639569))) (node (node (lf 11476770955) (lf 139101174472861) (lf 132507057660081) (lf 11476770955)) (node (lf 118209782145171) (lf 113263389532298) (lf 3162371) (lf 118209782145171)) (node (lf 1035923583082487942) (lf 1540279456911474758) (lf 3408225) (lf 1035923583082487942)) (node (lf 1378131176279400466) (lf 1612345848116297766) (lf 136350046027806) (lf 1378131176279400466))) (node (node (lf 43433863553039) (lf 106115490054320) (lf 16443662515) (lf 43433863553039)) (node (lf 14564139161) (lf 114912858300615) (lf 3326235) (lf 14564139161)) (node (lf 129204361732267) (lf 66526426882073) (lf 3539307) (lf 129204361732267)) (node (lf 12416622741) (lf 66528037642313) (lf 131955220676686) (lf 12416622741))) (node (node (lf 14027202705) (lf 12027736550504451858438) (lf 139104933028083) (lf 14027202705)) (node (lf 1302559) (lf 114912858316945) (lf 3211577) (lf 1302559)) (node (lf 15906218125) (lf 190221686292506) (lf 3449251) (lf 15906218125)) (node (lf 101167352037526) (lf 1630362445917470762) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 13745036271623) (lf 136902151184553) (lf 132507057873101) (lf 13745036271623)) (node (lf 1237015) (lf 15638143177) (lf 2072819) (lf 1237015)) (node (lf 1482925) (lf 133055135768722) (lf 3408215) (lf 1482925)) (node (lf 132503030849709) (lf 193520221225040) (lf 105563317338136) (lf 132503030849709))) (node (node (lf 11476885643) (lf 532527) (lf 132506990543024) (lf 11476885643)) (node (lf 118209782145159) (lf 7315496973) (lf 3293443) (lf 118209782145159)) (node (lf 12416524455) (lf 119311441748167) (lf 3514795) (lf 12416524455)) (node (lf 133602945163411) (lf 128108608413863) (lf 1687630) (lf 133602945163411))) (node (node (lf 96217938911371) (lf 1745097) (lf 16309182643) (lf 96217938911371)) (node (lf 1946378259) (lf 114363102445710) (lf 3522847) (lf 1946378259)) (node (lf 128654404575370) (lf 136903762043093) (lf 3457393) (lf 128654404575370)) (node (lf 1499191) (lf 132506789404873) (lf 136353804124246) (lf 1499191))) (node (node (lf 10134659219) (lf 118211393151111) (lf 139104933028053) (lf 10134659219)) (node (lf 10671546511) (lf 941365585509941392) (lf 3522881) (lf 10671546511)) (node (lf 97318524510375) (lf 761941) (lf 3375485) (lf 97318524510375)) (node (lf 66524279136281) (lf 15906726059) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1204363) (lf 106115288719541) (lf 1062978719843958954) (lf 1204363)) (node (lf 12013756563) (lf 1646665) (lf 1693419988130267224) (lf 12013756563)) (node (lf 10671562897) (lf 5839167571) (lf 3260743) (lf 10671562897)) (node (lf 96768768688270) (lf 8389369885) (lf 3539325) (lf 96768768688270))) (node (node (lf 1138699) (lf 68723839311901) (lf 1135037413930401964) (lf 1138699)) (node (lf 100615582834835) (lf 7181279307) (lf 68727329366077) (lf 100615582834835)) (node (lf 100617059377319) (lf 14832804051) (lf 3359067) (lf 100617059377319)) (node (lf 132504104607919) (lf 133606435250403) (lf 138548666662936) (lf 132504104607919))) (node (node (lf 24740957921293) (lf 1432179869500162078) (lf 63228563054643) (lf 24740957921293)) (node (lf 10330573028832560988180) (lf 15906513101) (lf 3514795) (lf 10330573028832560988180)) (node (lf 12416524425) (lf 118761685827734) (lf 3457383) (lf 12416524425)) (node (lf 7852204085) (lf 127008761233574) (lf 1982578) (lf 7852204085))) (node (node (lf 113811198697607) (lf 43435608825863) (lf 66528306159701) (lf 113811198697607)) (node (lf 87421711769739) (lf 7583965263) (lf 3326245) (lf 87421711769739)) (node (lf 11879686315) (lf 136903762026649) (lf 3473779) (lf 11879686315)) (node (lf 3691307031) (lf 136905372803241) (lf 133057014022256) (lf 3691307031)))) (node (node (node (lf 13355786375) (lf 106115288719513) (lf 62129722712109) (lf 13355786375)) (node (lf 1220629) (lf 99135754527527676485877768) (lf 136905641238745) (lf 1220629)) (node (lf 12953297041) (lf 5839151123) (lf 3359055) (lf 12953297041)) (node (lf 62125695688721) (lf 138553297895580) (lf 1179664) (lf 62125695688721))) (node (node (lf 5033385995) (lf 139101174472885) (lf 1657386792527724592) (lf 5033385995)) (node (lf 118209782161559) (lf 129206509478091) (lf 16980549821) (lf 118209782161559)) (node (lf 127005875364007) (lf 16443449557) (lf 3539291) (lf 127005875364007)) (node (lf 132504104607889) (lf 1892455) (lf 136349911810076) (lf 132504104607889))) (node (node (lf 1171471) (lf 12953559225) (lf 1666395090623021106) (lf 1171471)) (node (lf 14563877015) (lf 1504246261309063182) (lf 3522841) (lf 14563877015)) (node (lf 58827026554891) (lf 8120901719) (lf 3441003) (lf 58827026554891)) (node (lf 12148170901) (lf 62129454243881) (lf 131954281152576) (lf 12148170901))) (node (node (lf 1187857) (lf 56630151012359) (lf 68727597867093) (lf 1187857)) (node (lf 10478164998020038606868) (lf 5436416017) (lf 3277107) (lf 10478164998020038606868)) (node (lf 12685025453) (lf 1117012018962432152) (lf 3252619) (lf 12685025453)) (node (lf 100617327796375) (lf 1925227) (lf 138555109113976) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 68727060930605) (lf 11208417415)) (node (lf 117108525670547) (lf 13490512009) (lf 136905574121656) (lf 117108525670547)) (node (lf 160532187676712) (lf 133604958691475) (lf 3490127) (lf 160532187676712)) (node (lf 62126769446929) (lf 23623073880) (lf 136349106503696) (lf 62126769446929))) (node (node (lf 10403045515) (lf 139100905906333) (lf 132506789224625) (lf 10403045515)) (node (lf 100615985488007) (lf 128656552321162) (lf 3187075) (lf 100615985488007)) (node (lf 1035927981128999046) (lf 1540279456911474710) (lf 3440993) (lf 1035927981128999046)) (node (lf 1378164161628233746) (lf 1612345848116068390) (lf 1425454) (lf 1378164161628233746))) (node (node (lf 96216999387275) (lf 630857) (lf 134706483585203) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 114912858267791) (lf 3522845) (lf 7969822186296669536392)) (node (lf 129204361715851) (lf 5973385241) (lf 3244397) (lf 129204361715851)) (node (lf 16443187381) (lf 66528037642281) (lf 136353267253326) (lf 16443187381))) (node (node (lf 7674638247921714299016) (lf 118211393167559) (lf 136905641320661) (lf 7674638247921714299016)) (node (lf 1288046537603203086) (lf 132505178595529) (lf 3162431) (lf 1288046537603203086)) (node (lf 8707709976289488486540) (lf 190221686226970) (lf 3506553) (lf 8707709976289488486540)) (node (lf 100617260679318) (lf 1630362445917274154) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 22541666230281) (lf 136902151184537) (lf 132507057873069) (lf 22541666230281)) (node (lf 47830836387863) (lf 15638012041) (lf 2072811) (lf 47830836387863)) (node (lf 12081004712) (lf 7852433491) (lf 3424599) (lf 12081004712)) (node (lf 106114751783081) (lf 1859683) (lf 113259898847256) (lf 106114751783081))) (node (node (lf 13624369291) (lf 532511) (lf 132506722107568) (lf 13624369291)) (node (lf 7895918115861830975622) (lf 14027432139) (lf 3326211) (lf 7895918115861830975622)) (node (lf 11342766217) (lf 119311441748119) (lf 3539297) (lf 11342766217)) (node (lf 133052988022930) (lf 127008828350631) (lf 1753174) (lf 133052988022930))) (node (node (lf 113810124955787) (lf 1745101) (lf 133605898215603) (lf 113810124955787)) (node (lf 1946378251) (lf 113813011087502) (lf 3178789) (lf 1946378251)) (node (lf 128654538793098) (lf 119311441764505) (lf 3482023) (lf 128654538793098)) (node (lf 3825655859) (lf 132506789404841) (lf 128658296356966) (lf 3825655859))) (node (node (lf 12013707411) (lf 127008023044231) (lf 139104933028021) (lf 12013707411)) (node (lf 87421510402190) (lf 1080978823360118928) (lf 3547567) (lf 87421510402190)) (node (lf 97318524477583) (lf 761933) (lf 3391869) (lf 97318524477583)) (node (lf 66524279119897) (lf 130307900137643) (lf 66524279119897) (lf 66524279119897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a2f8c29904c1 0x150a2f9c2df0522 0xbd416d45438b12 0x132427e45f580b6) (w 0x17de2ba857289fb 0x14da1b1c36304c1 0xe6c2fcc5730aea 0x121a2fec48b0bf7)) (q (w 0x150c2b845ff8796 0x140c29884e48c03 0x151a301c259022e 0xafc2f84547898a) (w 0x1372302c2dd0be3 0x2740f944dd8992 0x1826178839a8c0f 0x16ca305c23b0b71))) (q (q (w 0x8f411f85b700d2 0x181630282de8c1b 0x16b2307c23d0b6d 0xd6c2d083830202) (w 0x16b61cd8399069e 0x3fa276c57909d9 0xef41f546118176 0xac416c4613852a)) (q (w 0x75c242461585e6 0x10fc163843a890b 0xa4414c83468c2f 0x15fc2c085348c33) (w 0x1876265857c8c37 0x145230fc53d0a75 0x14f428b45158abe 0x136630e84d88a2f)))) (q (q (q (w 0x14cc293c5890a4d 0x188607380088c3b 0x6121afc35f06c5 0x15d428f4363825e) (w 0x146e2c4851a8a3f 0x132427546238ae2 0x13ae28f85128993 0x7da312c153030d)) (q (w 0x146c2994627825e 0x18ae1cc83390c53 0x1262316c5810afd 0x50408f462f86ca) (w 0x13d42bd84e08c63 0x14ec1cc44e1822e 0x1a40c344c7898e 0x15ee280825889eb))) (q (q (w 0x130608b84c109cd 0x18c2273c4750931 0x18c624c849b08f2 0x3fa319c05d01fd) (w 0x69c12a463580d2 0x143e2c4850e8c6f 0x18ee16886398a66 0x1474294c5810a51)) (q (w 0xedc2a385208a3b 0x9142d9463d8672 0xf1231fc5b7048b 0x4bc0c54641825e) (w 0x81627082048c87 0x10f421d829b07d5 0x74422a81be89c3 0x49c0cf81888c8b))))) (q (q (q (q (w 0xa6414e843e8c8f 0xa6415f83028c93 0x1572325c2dd05be 0x97c18144c5898a) (w 0x16242a6464d84ba 0x46408e82208c9f 0x15962ba85648ca3 0x10ea2b1c5890ac5)) (q (w 0x17e41ce45898812 0x19562b8848c8ca7 0x15cc25584c30b05 0x15ce2bc84b48987) (w 0x195e08b800109be 0x122a0a6c14d029e 0xd6c245465988ce 0x12dc25a80008cb7))) (q (q (w 0x12de1488284896b 0x132e265854d07e9 0xb6a226c4650899 0x57225bc2df096e) (w 0x8e412a454d82ce 0x46c32fc1ad0cbb 0xbdc13046618232 0x196e0fe865a8cc7)) (q (w 0x3fa329c35b0ca6 0x17e42464665813a 0x157c2a8439d873a 0x5a40b781868ccf) (w 0x19a609d818682df 0xe72335c3dd0871 0x122a336c2f10796 0x102c256466f88c6)))) (q (q (q (w 0x19400b80fe8ce3 0x19d6205842e8ce7 0x7ca2a2c5750a89 0xb7a33bc135027a) (w 0xdc16d467984f6 0x5c00d83488cf7 0x19fe19682608cfb 0xfaa340c06905b5)) (q (w 0x1a0e21c843d028a 0x982342c27d0691 0x75c2414327864e 0x122a0ebc4950936) (w 0x1a26232868786aa 0x125424c814907d1 0x1a360ab818a8d17 0x7da347c06905bd))) (q (q (w 0x15cc28046778cee 0x74280c2590002 0x32404a80910042 0xa4c1404573818e) (w 0xe3c12f83908d23 0xe4629e8560871f 0x322349c1b903e5 0x140234ac01f0406)) (q (w 0xf1234bc2a30556 0xe4a34cc29b0522 0x1a76167869b8c72 0x9234fc40b07e5) (w 0x3e0a3800f052e 0x51e19c86290735 0xa5e18783070a01 0xdcc2a8855f0a55)))))) (q (q (q (q (q (w 0x9822a8c2a907f2 0x1a86324843b084a 0x17ee1ad85fb0919 0x9ec1a446a38796) (w 0x19a6334818a8d4b 0xe5a33dc03f0cf5 0x1432353c3750c3a 0x415684bf09f6)) (q (w 0xe461c8853a855b 0x14361cd86390599 0xf0a29dc2e70859 0xe5a354c12b07be) (w 0x14d41cb46ab86b6 0x10b22bfc57f0b02 0x962356c3970722 0x7f424645058a0a))) (q (q (w 0x148e29e85228d5f 0xd12279c4ff09e5 0xb62358c3430032 0xe62359c2db002a) (w 0x5c09a46b585ce 0xe6235bc1f103e6 0x18741cc46b985e2 0x157c29c83988d77)) (q (w 0x14e41cd46bd8aba 0x10b6216855d0abe 0xcda2aec14303e9 0xf0a35fc5370a3e) (w 0x8440fa46c18256 0x1b160a083e88d87 0x962363c4630951 0x17e424342598a06)))) (q (q (q (w 0x1b2631c83988a07 0x1b2e1748053059e 0x14b231dc63b0735 0x9ac166452d8a7a) (w 0x1b3613182d08a7b 0x1a32367c2110931 0x12f400046d180ba 0x12fe25f8000897b)) (q (w 0x225cc4b90001 0x137c08b40018976 0x137e27181168977 0x91a08bc4e5022d) (w 0x13dc12344e389f2 0xa3e285828e848f 0xc8e2c085190645 0x1332147c575051d))) (q (q (w 0x13fc26744cd8abe 0x135e27f84d6899f 0x91a272c57909d1 0x15bc25c42478af2) (w 0x137e2b784de8973 0x2274c5590a0d 0x14c425e40018ab2 0x9662988258897b)) (q (w 0x12fa26ac4fb09a9 0x50430944bf89f6 0x13e613182d889ef 0x144227dc2a90a79) (w 0xfac21f44ff8a52 0x1a0c21381710232 0xf441e986028a0f 0x142e19f81f287a3))))) (q (q (q (q (w 0xcda278c4bd09e1 0xb4a28cc48b0c46 0xec15b44eb89d6 0x109a16cc2dd05b2) (w 0x5c621c843f02e2 0x2dc294c0b10011 0xc6e042831a8a63 0x7ca29ec00501d1)) (q (w 0xd222acc1bd0162 0x9bc168455f84fe 0xc4434b456f80a2 0x13fe27f83728aeb) (w 0x152228cc0a50a31 0x9ac1d983730a5a 0x87408f43b38552 0x29419b45498436))) (q (q (w 0x160600980088af3 0x122a28cc1fd0a31 0xe1411384c38986 0x1054301461388ca) (w 0x84424d4623882e 0x36c1c283748d07 0x1b4e1318348870b 0xd1209cc13907b1)) (q (w 0xe2c13040ab8156 0x102c25443898712 0xd0c042831c8717 0x155c20c43d9868e) (w 0x10f414d843a8833 0x1b5630f83968aaf 0x4e624381390915 0x4e22afc0bd0abd)))) (q (q (q (w 0x15fc255413984ae 0xe2e232838a84af 0x15fe1e382950785 0x7ca35fc6bf072d) (w 0x9ac19a46d7810e 0x96c1ee81708db3 0x1b7610882548db7 0x6fa30dc61b0959)) (q (w 0x1b7e0fb81f50396 0x1b32370c0b70266 0x1b3607f8347009e 0x9822f8c3250be1) (w 0xf02371c36106ba 0xd9c13043e187c2 0x82c24b436986d2 0x13940a846e588fe))) (q (q (w 0x82c24c46e78976 0xfa408d84828dd3 0x15d618485748dd7 0x18761cb861d06ed) (w 0x1ba2376c30d0db1 0x102c35646e988f2 0xa6436d46ad85ce 0xdcc15084f88db7)) (q (w 0x13e628d8527066a 0x982377c14507d1 0x9ec1e0441d883a 0xf9c1ed81348de3) (w 0x15e61a885788de7 0xf62217c391085d 0xcd21ecc25d04ee 0x2ec08946f58a36))))))) (q (q (q (q (q (q (w 0x1be605a86a48def 0xe5a37dc4650955 0xc3427c45f98bf2 0x1bf618b826089f3) (w 0x96612c856d08e5 0xd12160c2c10cfd 0x198a239c319016a 0x2a40f9456d85e6)) (q (w 0xb6414a81708cc7 0x5c617b825b0942 0xe6a16cc5f90919 0xc9418e42f7869e) (w 0x22404086a48cff 0x140e281839a8dff 0xf82380c5230ad1 0xe44218427984f2))) (q (q (w 0x1c0e178860907c3 0xcd2382c30d066d 0xc3428c4707861a 0x147419d451988ca) (w 0x11fc24c451d86e6 0x1c2e1ed83c08e13 0xe5a386c21d0935 0x120a387c3870c36)) (q (w 0x1c4e24b8711865e 0x10be178842f0c11 0x95a38ac1d9092d 0x77c0da4717870e) (w 0xe8c224844b0616 0x130425d854109da 0x11bc311430b8c46 0xf5418543a388e2)))) (q (q (q (w 0x17fc115822907ae 0xe2c254848b090e 0x14cc2b184650956 0x14dc2fb85350c5a) (w 0xf5c101848c8617 0xbb41ea84308717 0x5c042800885db 0x13b628782d0810b)) (q (w 0x9f41a383250c09 0xabc2fa47198d0a 0x17d61c186a6855f 0x61a38dc39f0781) (w 0x10d40c3471d8352 0x1c7e21b8188886b 0xb7a390c19d030d 0x4dc0c5472380c2))) (q (q (w 0x15340c547258cd2 0x5740c247278312 0x1cae0d481888e53 0xb72396c3fd0879) (w 0xc9418d472f80d2 0x195628d86548637 0x1bb2398c2bf056d 0xdba275c26b09d6)) (q (w 0x14da1b6c36d04ba 0xa3e010839b051e 0xf2c2468601076d 0x4da300c20106df) (w 0x1bac34547338282 0x2141a341d783ae 0x67427040858686 0x10dc0c3468b8232))))) (q (q (q (q (w 0x1cd615f82fc8dd7 0x57239bc0830011 0x1c9c39281370232 0x1cee392803d0e73) (w 0x1cc6347873105b9 0x45239ec2110229 0x17c41a3473f84a6 0xa4c14145f185ba)) (q (w 0x1d0e1a483450e83 0x1cf23a2c12f03e9 0x354007837100ee 0x15340f9825f0586) (w 0xb542028739056e 0x35439f427784ee 0x4dc13d868e8587 0x6240c3813d0082))) (q (q (w 0x10439242d580d2 0x1ce616e82db04f6 0x7dc0fa8207037d 0x1cfe13183b88e7b) (w 0x46c09e81bf03e5 0x101a3a3c6df026a 0x12ea3a4c4a10756 0x17c435244e589ca)) (q (w 0xd1a2f8c27b0cf2 0x10a3a5c29d052a 0x1d02021c16d02ea 0x5d61a48345002a) (w 0x1d063a380130dbd 0x119e23384690c05 0x1d360098015078d 0x3fa3a7c3710689)))) (q (q (q (w 0x2dc39b47518a62 0x19723a9c1f503e2 0x4d408d81190276 0x19760f981f1016e) (w 0x10723aac3a107e9 0xa54142441d8c92 0xa161498284852b 0x11602280470cad)) (q (w 0x11e06e809101dd 0x10c23abc26b05a1 0xb9c216475985d6 0xe0c35d8376885b) (w 0x67c0cc811e8d77 0x1d760b4815c8eb7 0x1a9a3afc2410b6d 0xdc2c04761869e))) (q (q (w 0x16e22c0c187030a 0x4242d947638486 0x16ca3b2c20f0ec6 0x6742c047678ec6) (w 0x16cc11f85ba8ed3 0x109a3b6c7650ed7 0xb1e21d843f058e 0x143c3b7c2a9059d)) (q (w 0x1aea3b8c3990a66 0x16ea3b9c2a905d2 0x21c0fb47658eca 0x54c03180088eeb) (w 0x1dde0ce81850312 0x2aa3bcc2e90731 0x17e4245477b81aa 0x4c03481348bf3)))))) (q (q (q (q (q (w 0x1dc617487708efb 0x6123bfc57f0501 0x1af23c0c143027a 0xc343b047838706) (w 0xf2432085c08ec3 0xb44246826304d6 0x14cc29b850f0bee 0xba42df834f0736)) (q (w 0x1a42c780ab0b7a 0x3fc08380d5009e 0x85c2e4876d03f2 0x1c9a055c7650c1e) (w 0x2aa3c2c18b02aa 0x1d923c3c1f70116 0xe0c3b847898c1e 0x16fc1a786d88f17))) (q (q (w 0x18b437d85c70632 0xe6429985350a36 0x1b661828227070e 0x14cc1a7826b0de9) (w 0xc1418c85ad0b7e 0x1e36211868a8deb 0xed41d0849f0b85 0x65c218855b0a86)) (q (w 0x171c3c685c50796 0xba436c85cb0dea 0x3fa2adc5c10b92 0x3fc3b6460d8c1a) (w 0x18ee174863a8db3 0x2ac080855b0b51 0x16f436c80590b1e 0x1e24097811f0c1a)))) (q (q (q (w 0x1d943b687870242 0x2ae10982170412 0x222adc06301fd 0x3fc306c06300ba) (w 0x2ae3c480ab0eda 0x2ac36cc60b0ec9 0xbc42ea40ab819a 0xe0c2d840cd85d2)) (q (w 0x4b40c545b18702 0x16a237ac6d90bab 0x170c2de858f0ee6 0x1af4218478781b2) (w 0x16a41e582f10706 0x17242e285c10b1e 0x1e0c2d446bd81ca 0xf2c17880e70862))) (q (q (w 0x17142e0858f0012 0x4bc35ec6bd0b92 0x62c0c6819d0336 0x85c05586f5030e) (w 0x2ac07d876d0db2 0x47c3b2860f0eda 0x1bd636c82130412 0x4b43c1c0630311)) (q (w 0x84c08f81670c1e 0x1db43b286d90412 0x19bc23047898dea 0xea429b85c70bee) (w 0xe0c09783970ec2 0x3640fc8785069e 0x183c0aa85bf0b92 0x82410b8213023e))))) (q (q (q (q (w 0x16a404480870db2 0xf43c4800901ca 0x1d94055876d0dea 0x84c0c081f68427) (w 0x2a43078009010e 0x1d9405586d9007a 0x84e3c486f50eda 0x19be002810101d1)) (q (w 0x19bc00480890ef5 0x2ac37a803d0426 0xe1c18540ab8eda 0x171c2c782138c12) (w 0x17242d485cb0b8a 0x42c21d84a1093e 0x5b42dd83bd0422 0x5640af867702ce))) (q (q (w 0xd141a5834901ca 0x2404381f70112 0x193434041598176 0x844270837104ee) (w 0x4bc141817d027a 0x5b414980bb03ee 0xbd4371415f822a 0x57c08580770446)) (q (w 0x3c09e811d02d6 0x7dc097828302fa 0x173a0afc2930176 0x174417082f90d46) (w 0x173402686e300ee 0x13608582af0b3a 0x45413bc207023d 0xa0c0af815d009a)))) (q (q (q (w 0x7e40ac812f02fa 0x3c1a2829301ca 0x4f407d80890692 0x2ac004808703ee) (w 0x12842e3404d8176 0x127c2e5861302b3 0x47c0ae820b0b92 0x13430785a902be)) (q (w 0x39405581f901f6 0xd2c04381f7027a 0x240448349068a 0x6a4161404d8176) (w 0x172430085c502bf 0x166c2e0811f0416 0x4f409080e50156 0x7dc09782630696))) (q (q (w 0x2241a48345010e 0x57c1a242af8176 0x57c1b785ce82bf 0x173408f820b0ba2) (w 0x48407281f9055e 0x98c1a2834b027a 0x7dc09780890692 0x57e05d8253010e)) (q (w 0x94c0af819b0229 0x2407280ab030e 0x63c217415f809a 0x16dc2c785c5055f) (w 0x5dc21f84090587 0x97c08f82fd0096 0x94c085824f06e2 0x1bfc1de8211040e)))))))) (q (q (q (q (q (q (q (w 0x57c30786770b76 0x7dc09e80e50156 0xd14149834b010e 0x2ec00480890692) (w 0x16ea025c0fb009a 0x82c08f404d8c1e 0xd6c03b85c90336 0x2ac2cd85f5022a)) (q (w 0x3c14182910b52 0x39c06c80ab068e 0xc1409e80370066 0x2ec026812f0e86) (w 0xd2c2fa400f8096 0x1d0c18285a9001e 0x2ec02580e701b2 0x452007c04d025e))) (q (q (w 0x3c33d858100ea 0xf400380ab009a 0x19da007c04b01ce 0x47c17e876904f6) (w 0xf4003825f0c9a 0xbd6192837082bf 0x17d2185c4a10f0d 0x166c2d485c906b6)) (q (w 0x39c055830501b2 0xdbe025800f0422 0x2ec09786810e85 0x167421f82c28b3b) (w 0x57c08f81770812 0xd2c14984f706e2 0x93c1b783450692 0x84410382530216)))) (q (q (q (w 0x2ac09e81eb001e 0x12c019803f007a 0x39c185400f8176 0x42c003800f0dbe) (w 0x57e05d804b009a 0xa9c237847107a1 0xddc245848d0b96 0x171429385f70846)) (q (w 0xe5c33685330a6e 0xd6c1c1816102ee 0x163c2e4811f0b86 0x7e42cd85a90b82) (w 0x57c33c84a10156 0x834129810b049e 0xf406c804d0422 0xdc01980e7007e))) (q (q (w 0x72c02580070dbe 0x62c05d800f03ee 0x12c01b803d001e 0x12e17586a2801f) (w 0x1dc4270841f0b85 0x172402583830b8a 0x7e408f81150422 0x16f4055859b009e)) (q (w 0x17042d480590b1e 0x22c0fb817f027a 0x174004806902ea 0x12e00786110176) (w 0x4520afc74b07d5 0x164055804b040e 0x18ea025c00f0c22 0xd141a4834b04c6))))) (q (q (q (q (w 0x4bc0fb808b0587 0x1a42de80bb009e 0xc2e30880590b1e 0xdf426980e30d4d) (w 0xb3c15586970002 0x14cc13782650a1e 0x6174839b0c76 0x170c2e58421080d)) (q (w 0xee41cc83a10702 0x1514299811f056a 0x144c287820b04b6 0x1b342e482630506) (w 0x41a5835b068e 0x48409e818105d2 0x3ac1d585c703ee 0x12c18283190116))) (q (q (w 0x163c18581750b82 0x3d4055859b0b7a 0x1e40348059009e 0x3c308805d0012) (w 0xd6c31d40018176 0x166c2de858f0b92 0x22c004805f0097 0x9ec0254175809e)) (q (w 0xd1c13181750cee 0x5d602780bb068a 0xd22137c2f10d45 0x2421f808b05ae) (w 0x170a185c0bb00be 0x47c0bb841f0f16 0x1b42de80310072 0x170413785c50616)))) (q (q (q (w 0x13c05d867702be 0x12a0bbc5c90b1e 0xc2e1a486a504c6 0xe8c2e5838d0965) (w 0x17dc245838b08c6 0x182415785370812 0x96c14386490b8a 0x5dc185832506e2)) (q (w 0x16dc2c785a90b92 0x93c0ba834b0b36 0x81c10682530216 0x402681050422) (w 0x7e40078611009e 0xf1a000c0bb0156 0x157c13f81f708be 0x1405d86e10266))) (q (q (w 0x4b40e581f6801f 0x5d6055804d0446 0x19f404283250d41 0x18ea042c0030036) (w 0xd242de826300aa 0x1ddc2db845d0d0a 0x171404281f70e7a 0x47c2c7835b04de)) (q (w 0x5d410382530216 0x1405d81f902be 0x17042e480ab0b36 0x132007c001001e) (w 0x8340a1813d0f06 0x3e000800f010b 0x4b40318785023d 0x3c108820b009a)))))) (q (q (q (q (q (w 0x60008003010a 0x14ca007c60b0b75 0x94c0c440858996 0x5d6000860d001e) (w 0x163a0bbc0070f09 0x9fe2de85c30ee2 0x9fc185c3830b51 0x42c0bb804f00d2)) (q (w 0x40078155020a 0x47c0cc818502ea 0x4007821b043a 0x5de07480fe82eb) (w 0x1e1a1b7c009002e 0x61c07f85f102aa 0x14059811f026e 0x61c0a9836e8843))) (q (q (w 0x86c0858421023e 0x94c0ba8105043a 0x113a1b7c001001e 0xf042b9839f03ca) (w 0x124c19e82ab0546 0x158c36682cf0696 0x14fc29984cf0a1e 0xc642e383830732)) (q (w 0x16f417482c3060a 0x183407e80fb026e 0xdbc027806300d2 0x41408585a90b1e) (w 0x5d4007821d03f2 0x42dc80ab0b36 0x5d63af85b881f7 0xb3a07dc00101f6)))) (q (q (q (w 0x106c21d41e58a1e 0x61c02782c2867b 0xf2419e85ca8587 0x17dc32d848d08ca) (w 0x574174839b0a6e 0x1d7c034805d0b7a 0xff40ae436f86b6 0x4f409b84e10006)) (q (w 0xdbc0ac815c8843 0x1714210818900ba 0x19440fc85c104de 0x1d7c2e480ab0b36) (w 0x100c1e341598b72 0x604025815d04c6 0x606027806900ba 0x11942de82e90ca5))) (q (q (w 0x172c2e386790706 0x16e424f84a1080a 0xfdc209865686df 0x3241528091003a) (w 0x193c2b980c70d2a 0xe6c29f8533099e 0x3fc2de809d05d2 0x574013803d05aa)) (q (w 0x4142d4836f0b86 0x4f409882210386 0x52c0ac81810312 0x1d7c328800f03f2) (w 0xd6c03780010b72 0x2ac2cd80fb0b92 0x1a5c05085728263 0xdcc2d482ab0546))))) (q (q (q (q (w 0x17dc14386590616 0x171c08284cf0a4e 0x14fc299853706e2 0xe6c18283150632) (w 0x98c17482c3068e 0x12c2de80790166 0x61c02780690c1a 0x1d7c00781f90262)) (q (w 0xd6c03780010b72 0x2ac2cd80fb0b92 0x103c32c86028097 0x12742e185c7081a) (w 0xe2c1d185cb093e 0x13142fb82ed0cb6 0x182421785390a6e 0x69c11085c50386))) (q (q (w 0x7e4025818d0286 0x42dc875f001e 0x166c07d85c906b6 0x15041d2404b8156) (w 0xaa4166406f8982 0x4c618c874281f7 0x3c025810b0b1d 0x2e42ad40018002)) (q (w 0x566174839a8097 0x3fa0c0c01501fd 0x602036c73700da 0xc743a741818172) (w 0xb4a151c25b04be 0x11942ca42a589fe 0xcb41c642c38b32 0xbb61aa851885ab)))) (q (q (q (w 0x62218ac35b085d 0x1b121b7c011002e 0x125c24c838d853a 0x974362849a8747) (w 0xe961d18483065e 0xbfe17f825b0601 0x1ad2180c25f05f9 0x572207c5850c3e)) (q (w 0x4643c081890072 0xdda209c143027a 0x19c39b44218552 0x6240f881f500c2) (w 0x120e1f183c288bf 0x7e010801f0c05 0x861c482370965 0x147211bc21103e1))) (q (q (w 0xd542cd44cb861a 0xa6c1f644d38b92 0x144e0b984e089ff 0x6fa28cc35b0b41) (w 0x74422b85418116 0xa6c37583e888af 0x134c28c85dc8a8b 0x156e0e881f08a33)) (q (w 0xed62b385470769 0x222b3c3510b45 0xd140f9805d0116 0x12e05d86110096) (w 0x16560cc823304a9 0x6fa2cec0390309 0x16860fa81f10106 0x6222d1c0610e71))))))) (q (q (q (q (q (q (w 0xcbc20e459d8b3a 0x107624d82c7092e 0xc343828701089d 0x5140a081888b9b) (w 0xa542a282dc828b 0x173e1f382c6852b 0x14622e8c26b028d 0xc6a2f8c34b0936)) (q (w 0x18343b3431b867e 0x180e00286e0867f 0x173a2d1c0030b45 0xbbc14745cf8232) (w 0xbbe1b083d8851f 0xa3a1b0c0690e61 0x19a414a428f86b2 0xba402a82d0852b))) (q (q (w 0xbc278435984d6 0x1ec05181c5036a 0x113c224837506e6 0xbe1d0830d0e0a) (w 0x1d9c03dc12d0dbd 0xf663ae8182836b 0x1992224c30d0be9 0xc29e44f1809e)) (q (w 0x6c1de87328beb 0x10f40b9811e8c1b 0x15dc1c386d48c27 0x81c11782548c93) (w 0x176417485988cb3 0x163417485aa8bb3 0x16ae0b6815c8b1b 0x16aa1ffc3ff0082)))) (q (q (q (w 0x952332c1850b3a 0x83413b4669840e 0x96e12d84268cdf 0x1a4a33cc26b076d) (w 0xaa427546858162 0x9540e681f289d7 0x1382350c66f023e 0x61c0b6816f0dba)) (q (w 0x1b160c4812f0c8e 0x7cc004808b0e85 0x1409a46cd8002 0x12c421d46d5837e) (w 0xeb416b83c68963 0x5540b681bd087a 0x1b66097818503ee 0x1d32370c283068d))) (q (q (w 0xd8c34546eb88b6 0x13821b1c17302d2 0x7d237ac12f024e 0x96c1f546ff8022) (w 0x1c0609783a284b7 0x2c4398c1bd03ed 0xc141cf84608e73 0x1d3e02084b68e7b)) (q (w 0xada3aec70103e9 0xf42c042b7880a 0x1d9620183ac8b03 0xfb61e1857f07d9) (w 0x15fe1e482630c81 0x9ac1e586550671 0x1956342811e8c83 0x1db62f183cb0bdd))))) (q (q (q (q (w 0x1ba3b8c4650e2d 0x193c2fb83f50716 0xf12037c5330a6e 0xf6c24b43c584c6) (w 0x1d4c09680088ef7 0x18761c1861c8f03 0x7ca3c1c1b903e1 0x188a3c4c49703a2)) (q (w 0xf2c2f6478f879a 0x7fc13747918bc2 0x1dfe3bf83c68f27 0x12da36bc0b10dad) (w 0x18d23cac0030566 0x1b5e3c085310dae 0xfe2326c64d06d5 0xba42e847978552))) (q (q (w 0x141e17085068f33 0x11823cdc00103e5 0x1024387479d88c6 0x1e861ad85f88f3f) (w 0x8c40f88127023d 0x1e9612787a3845a 0xf24170837b0739 0x5ac21d843d01e6)) (q (w 0x19bc0f681850cca 0x1b7431b85c903f2 0x20c04081a70f4a 0x2d42df835100fa) (w 0x6121cec0a70b36 0x69c33781ed02aa 0x1e943d186368f4b 0x172a1cec083073a)))) (q (q (q (w 0x106e204841b0e1e 0x16f409785d10b81 0xb8403982f90312 0x1c3c11785ca8f47) (w 0x7b431b82250c26 0x69c21e8409024e 0x106c11286368f4f 0x10f43d386650f4a)) (q (w 0xe742d481130f46 0x166c2df81a706a2 0x1d9c053809d016a 0x106e2ce8008873b) (w 0x1e8e0d3836f03da 0x16fc299826b09d9 0x44c1c380af0732 0x4bc2de85c10b52))) (q (q (w 0x614170807300c2 0x184c004804f0b96 0x1b142ca81690462 0x69c1b7811d0232) (w 0x13b61ce87a30c6e 0x1b3a012c29f0049 0xfac130835d86ba 0x9403b829b05f6)) (q (w 0x61c0ab8035058e 0xdbc05f811300ae 0x69c2ce812f024e 0x1bd41a7879e804b) (w 0x33c2df84990b92 0x16a42e58025015e 0x47c0ec822d045e 0xdbc004859d024e)))))) (q (q (q (q (q (w 0x1e8c31b8225034e 0x963b384ed073a 0x21201ac2e90bf5 0xba431d839b0762) (w 0x21617c811280ef 0x1a8202dc05b0225 0x1d9c0938025034e 0x9ac2b685bc85f3)) (q (w 0x1b3c1b383650b7e 0x18b41db84ab08c6 0xe6429985350a86 0x4bc2e08121070e) (w 0x1cc1e4811305c2 0x184c2e5843b0b52 0x16541b181730462 0x89417c811d0d8a))) (q (q (w 0x1d9c09381a70c6e 0x134c04f863c85f3 0x16fa1b1c59b04d6 0x17041e4836302be) (w 0x10fc039811286c7 0x48402d85bd06c6 0x11c4272405b8156 0xf4c03b85fd02a2)) (q (w 0x1ac01a82e9004e 0xd6c2c7804f0b7a 0x11840b886fc80ef 0x172c23184650b8e) (w 0x5441c085f882a3 0xd6c03b80610012 0x170c1d4805b021e 0x172c204841f084a)))) (q (q (q (w 0x1b143c6868b0b92 0x8440f5859b02c2 0xbe40fc80ab0cde 0x49c096812f0b82) (w 0x942d981a702f2 0x5b4345405b8ece 0x7d40d3866f0db2 0x6240c280670012)) (q (w 0x7d2033c1a70b3a 0x1de012876700b6 0x1ac00286eb0369 0x7dc21e84e100e6) (w 0x1dc337820d02da 0x6143b3802500ce 0x69c02d859d0312 0x943b3805b0d86))) (q (q (w 0x16e06d8760804b 0x7ca012c0250c7d 0x3643534067815e 0xe1c2fc4077860a) (w 0x4bc1f6415186b6 0x17ac23285e6836b 0x58e0b186e685f3 0x8741b1c19f04a9)) (q (w 0xe7600d82dc86cf 0x1121d8c40f0ce1 0x3c407780910126 0x24600c81f4808b) (w 0xe641f5c3910ce9 0xd0405f447185e2 0xd6c17885fc89a7 0x11f4196849889cb))))) (q (q (q (q (w 0x13b600986fe865b 0x179e14d82990935 0xb1a1d9c30d0765 0x2d40f9425b84b6) (w 0x184e09781f08bf7 0xe601c804105b5 0xf9c31ec7130d05 0x125c388849a8d43)) (q (w 0x1b0e05d87448d4f 0x8561058215023d 0x125a362c1ad04a9 0xaa434e46d98866) (w 0x9042dc469d80aa 0x76c068809a8dcf 0x47c379878281a3 0x2b408946f3800a))) (q (q (w 0xeca056c75303ea 0x17042de85bf0742 0x2b433e85c30b8e 0xc7400481af0d66) (w 0x127c24e81750de6 0xf6c21b83c906f6 0x125c1f283890582 0x126436281ab065a)) (q (w 0x2b631b82550966 0x1d1c06786f706d5 0xb040e080d08583 0x2b40018007023e) (w 0x12641f283db0712 0x1274259832d092e 0x1b1412a81af0356 0x2b612a86d90c6e)))) (q (q (q (w 0x1b14056847f023d 0x47a056c2550356 0x346056822f0466 0x125a160c56509b5) (w 0x34405683e7095e 0x34623a8496815b 0x171c2e084eb0b7d 0xe0c34e432d8b86)) (q (w 0x170c2d4858f0b7a 0xe26129843a8707 0x86c10e8423023d 0x152405643b3815a) (w 0xbf4034811288eb 0x4dc010818900e6 0x18a41ca4021800a 0xe5605283510e0a))) (q (q (w 0x106a193c3270d61 0xe542df8327026e 0x842e3859b0b72 0x12cc2db837b058a) (w 0x12441ed849305c2 0x84421d8557087a 0x6ac056821d043e 0xecc23a8233093a)) (q (w 0x2b410886e68043 0x9dc0ba40218042 0x87e0828024815b 0x9de2cd835b0b91) (w 0x16dc056820d0dcd 0x16fc1858394815b 0x16e43b38001020a 0x47c10c85c70b36))))))))) (q (q (q (q (q (q (q (q (w 0x2b6056866f0826 0x166c2d9809f0b7d 0x10fc17080ac8433 0x127c1c4842304a6) (w 0x12c412a40ad893a 0xba41c142c5815a 0x16fa193c58f0b7a 0xf0437882630e0e)) (q (w 0x1d0438c87468707 0x170401785bf0176 0x149c2b183270706 0x1b9c29986850a36) (w 0x166c1ad86ab0482 0x1724185811f0212 0xeb401085c30b8e 0x6bc0d6849d093e))) (q (q (w 0xb140d385b70356 0x2b601280ad020a 0x177a0d7c32f0909 0xb44167826b0552) (w 0xb1602c871c8483 0x852005c00b0cad 0x55c0c3421582aa 0xe561c083988713)) (q (w 0x9d625f850904e9 0x198a1d9c57f05a1 0x4a4241441b8156 0x106626f84188253) (w 0x126223ac0d901fd 0xe52241c4790436 0x72c31b439585e2 0xdbc39b4491839a)))) (q (q (q (w 0x4bc3a281f10b3a 0xe8c0e883a48927 0x12fe2ce87288963 0x139c068829d0ddd) (w 0xfa414e849889b7 0x1b0226fc6e508fe 0x74c0f841498292 0x49c2d044e7839a)) (q (w 0x107620e843a89d7 0x175a226c30d0899 0xe5c1cc834f05d2 0xe5c1a785968a13) (w 0x163417b45098a12 0x176417b45498b5e 0x14242a483870bde 0x1644173859285ef))) (q (q (w 0xd3c2f440cd819a 0x14261cc839705e2 0x6220cdc19b030d 0x14ea0d0c1a1024e) (w 0x1ad229dc6b50722 0x17aa2a4c2e707c2 0xe042cc45578702 0x4ae09585a08acb)) (q (w 0x19a2bfc1410b41 0x38a2c6c2090376 0xdd225cc4b909a2 0xb1a1bbc3770aea) (w 0x125a268c43b02e6 0x5cc21d459188f2 0x59e0b3811e8b27 0x16662e083590b1d))))) (q (q (q (q (w 0x6c608d811d0361 0x175a2d7c1ab04a9 0x162a2cfc59f06b6 0x167c174859706b6) (w 0x1c222c5c3970732 0xd6c2f7459f8416 0xe042ec45a78b4e 0x169a2ebc39b072e)) (q (w 0x162e2eb858b0702 0x8e2042c0850879 0xcbc1a245a7820a 0xd2400d87428baf) (w 0x142c36745d983ea 0x1182229c45308ba 0xf02285c4970776 0x1a0a247c343091e))) (q (q (w 0x11442478341077a 0x114c0f982370a16 0x7bc1a083c6891f 0xef61de83488a17) (w 0x1b3c24b850b03ea 0x114c247845b08aa 0x6ac2c9825488a7 0x142e1978460891f)) (q (w 0x164e05a80bd0011 0x163a2f5c22d0cd1 0x1e2431e465785d2 0xe743a346638422) (w 0x4aa1cec6df0e82 0x19be106812b8236 0x19f6106811b0d41 0x79629982e903c9)))) (q (q (q (w 0x2b22d7c2330b5d 0x19a40e884b30866 0xa4c1b84433845e 0x163a1b8c3450692) (w 0x17242e085c504de 0x115c1ae831c8967 0x12bc36e435d8116 0x16841d184af8276)) (q (w 0x114e10884528d3b 0x4640d683df058d 0xf7e217858e835b 0x1a4600c83410d21) (w 0x1a4a350c3870b51 0xf6c34140a7814e 0x1ac61a785be8d27 0x76436e46b38b92))) (q (q (w 0xe942d046c18362 0x1adc36a85a08d8b 0x1b660c787028dab 0x114c36d847706d5) (w 0x114e25086930ef6 0x7cc23bc1bb023d 0x11741de46db8176 0x1b6c0f981f5091e)) (q (w 0x41412243bd8176 0x31400e814c8db7 0xccc1cf808f07f2 0x984150847b08c2) (w 0x98c02f861505be 0xce40048305061e 0x27405b86bf0d2a 0x15640e181bb03e6)))))) (q (q (q (q (q (w 0x193c28d853f099e 0x1afa062c6ab0a66 0xccc182845d0c0e 0x5cc231843d0ada) (w 0x6ac1e48255090e 0x31404c811f091e 0x4141c7832702e2 0xe0435585370bee)) (q (w 0x163c2e185bf0b92 0x14641b6859b0b96 0x15640d68453077a 0x1d42062c4a1048a) (w 0x53600184ed01d2 0xa5a0b8c1190cbd 0x241388269004e 0x27405b86bf0672))) (q (q (w 0x3fc00180e8835b 0x6b40fa877d026a 0x104428d86e30b7e 0xc9c387853305e6) (w 0x1b3c170834b0732 0x17042e18455087a 0x8942d485cb070e 0x47c0d5825502e6)) (q (w 0x19740dd81710ab2 0x9140bc84a1020a 0x6ac12a817309c2 0x19740dd8171023e) (w 0x9140bc80c5020a 0x19ac1fd870a818b 0x2ec1b585e70526 0xf6c3bd8663065e)))) (q (q (q (w 0x152c09c41738d26 0x8ac25484c10832 0x18b42fb820303fe 0x14d429b81510e2e) (w 0x172413b86ab08ca 0x166c2e585a90b8e 0xfbc08285b102e6 0x31412283af0852)) (q (w 0x176209cc0c50946 0x5ce05d835d073a 0x16fc1ac84f90b79 0x5cc2c785c10b8e) (w 0x10dc1cb85330a1e 0x95436784970696 0x4140e686450b62 0x19f436a86b70d0a))) (q (q (w 0x4e4062824502f2 0x4d4342814c82e7 0x53605d81f50daa 0x17242df85630899) (w 0xe5c29985cb0b8e 0x6cc330814d0a32 0x5cc082865d0b62 0x4e4062824502f2)) (q (w 0x4e62b385da818b 0x17140c7838708e1 0x172c2c785c30b52 0x3140a6c4a10db6) (w 0x16fc2cc85bc82e7 0x166c1a885be8357 0x18f43608496835b 0x172413b821283ff))))) (q (q (q (q (w 0x131421883c903fe 0xbc40c786b90a72 0x16a42e385c5070e 0x1b6c0bc85cb0b1e) (w 0x16a2062c0c502e6 0x102c3874173820a 0x91408580c483ff 0x166a062c2450212)) (q (w 0xccc13042038966 0x185c21f84590d32 0x122c1e484630786 0x14dc2fb85c9091a) (w 0x7e42d8838f072e 0xdb428c82530db6 0x84e062820f0422 0x31c25680ed0c39))) (q (q (w 0x172c2d484cf0c5a 0xa8429f85350b36 0x47c2048043072e 0x7e410984e10b62) (w 0x94c36d820d040e 0x314108820f0a32 0x3e404c8529029a 0x2ec05881ed01fa)) (q (w 0x1b6c1038245013a 0x1402021c0c5041e 0x53c15380a3051a 0xfd41f980c70196) (w 0x1184199839f011e 0x1e40de856d062e 0x172c004832708de 0x10242e185bf0b36)))) (q (q (q (w 0xf24231843f0876 0x17dc2e4848d0916 0x14cc29b84cf0c9e 0x14641b683970a7e) (w 0x142a047c38f0b62 0x7dc1a48371077e 0x240de831908e6 0x84410781f9011e)) (q (w 0x10c06282530db6 0x6f4004408f8942 0x5e4047813503ee 0x53402180c5041a) (w 0x3fc03b8332811f 0x10fc193805f0ada 0x123424583c908c6 0xe5c29b85f70b92))) (q (q (w 0x7e412285b1071e 0x1c04c804304a6 0x128410386db011e 0x83c108836d0a32) (w 0x3141228001018a 0x11742af4043829a 0x1b6c00280990426 0x7dc0628207041e)) (q (w 0x91402180b70266 0x1940bb405f829a 0xbda032c0050006 0x1de2df81ab0c72) (w 0x6041a3834b064d 0x1284032807701d2 0x2dc02f80050006 0x31410882450086))))))) (q (q (q (q (q (q (w 0x10e122810b0db6 0x17242d4846502a1 0x17e2cd85cb0b8e 0x7e41228065820a) (w 0x10c0628211041e 0x1de05d879a8087 0x1b32047c20b0f11 0x97418040998176)) (q (w 0x3b60b6811e8197 0x16fc2e384f9064d 0x171a099c3970a66 0xbfc27f851b0706) (w 0xeb41cb81330a66 0x168409d86d50616 0x4ca09ac1790362 0x4d405684370616))) (q (q (w 0x42428c810b020a 0x4ce0218255048a 0x4ca09ac3df0b89 0x1c0a099c043093e) (w 0x163c0c7814d8796 0x53e2e285c10b92 0xba0a8c11f0256 0x14cc28d85270ac6)) (q (w 0x17242cd830b0d56 0x170c2df85c10b8e 0x5de0ee802f8a32 0x8cc0a883ad0d52) (w 0x42428c8133045e 0x10c12281050216 0x4cc119822f023e 0x127c02141338086)))) (q (q (q (w 0xf541eb846682a3 0x1c0c2728161081a 0x166c08f818f055e 0x17142e385c90b1e) (w 0xf2416c41818b86 0x63e2e480ad0616 0x6020d5c4230879 0x7e41068207031e)) (q (w 0x41402181510266 0x91408485190216 0x46c095869c8267 0x5ea095c0210422) (w 0x16f402a82cf07e2 0x126c23e836b04f2 0xf24264850f092e 0xbc436c853f0a66))) (q (q (w 0x17142c781350c12 0xeb4084810b0b86 0x6342d081210042 0x1b5408f823304aa) (w 0x84412281790256 0x4240d680430266 0x6c43344055848a 0x127c02a412b845e)) (q (w 0x9140bc810b0256 0x127402181330042 0x42c0a740558086 0x1a940364133848a) (w 0x6fc00380870116 0x4cc301807700db 0x154085812b0176 0x9dc0bc82450086))))) (q (q (q (q (w 0x10c24e82450212 0x46c106857e8267 0x15042ec414f82be 0x53c056415183e6) (w 0x91405d8133093a 0xd1a0bdc04300aa 0x10cc27b82a305aa 0x16bc0fa8655023e)) (q (w 0x42408280bb03e6 0x606056849d0cde 0x13dc1a382f50691 0x604103806d03ee) (w 0x127405686030e96 0x10c0bc813302f6 0x42408580550176 0x12bc36a4133848a))) (q (q (w 0x6fc002806d0746 0x2ec10881f503e6 0x127408580210256 0x15402181790266) (w 0x13ac2db4043848a 0x15610680430236 0x1b6084810502ed 0x165c28482f107d5)) (q (w 0x17742f785e90bca 0x16fc02d85c68257 0x16c409585b30b52 0x171202dc18d034a) (w 0x4d42e185cb0816 0x16c0868519031a 0x83c0bb405b834a 0x178c23285e08257)))) (q (q (q (w 0x17e416182f90cda 0x1db423287908267 0x14dc2fe85f7091a 0x15942ab860905e2) (w 0xe0435f41338266 0x16d42d2830d013e 0x4cc2f685dd0bde 0x83c28c812b021e)) (q (w 0x1b402d825503f2 0xeb40da80430b6e 0x16e02185b700aa 0x17142e0814d0b1d) (w 0x63404fc6b100db 0x9540d285c904aa 0x4cc087805e8257 0x83c28c820f03f2))) (q (q (w 0x172402185b70256 0x171c1a785cc8257 0x2740d985c90b7e 0x614129874503e2) (w 0x4bc1f6839f0806 0x10c2db805b0256 0x146c382405580aa 0xd5423285ff0ae2)) (q (w 0x171c2e285c10432 0x17242cd85bf0b96 0x16a41a781fe80b7 0x170c2df85cb0b8a) (w 0x16a41a787708257 0x8942df85cb0b8e 0x434082805a8267 0x168202dc5c90266)))))) (q (q (q (q (q (w 0x16c099c12f09ce 0x15412780430b6e 0x83c31b85b680ab 0x7e4032802480b7) (w 0x15402d85b70c6e 0x96c270405b8086 0x172c38785a880cb 0x8942708409026b)) (q (w 0x93c330851904a2 0x47a0a6c05500b6 0x534116823109d6 0x93c02185b70266) (w 0x424012405b80b6 0x1e5202ac05500b6 0x694036405b80c2 0x16dc0d2809e8267))) (q (q (w 0x5362e48043031a 0x6d4097845b03e1 0x16dc129819f029a 0x16a20a6c04300aa) (w 0xf2c087848d0c92 0x172c2e285c10406 0x83c28c81778b92 0x5ee0a6825503f2)) (q (w 0x47c2de812708bd 0x4ac1168231085a 0x17142e5840b044a 0x170428c83cb0b86) (w 0x12840a685c90b8a 0x93c02a80430b6e 0x4ac2e4418182f6 0x5ec1128181021a)))) (q (q (q (w 0x2a095c0550942 0x1a1c19c80e10392 0x3dc06380c90716 0x137426785f70a3e) (w 0x102c1fa85550a9e 0x17142cd85190b86 0x16cc2e485bf0b96 0xdbc29880bf00f2)) (q (w 0xe7c22d81f7013a 0x83c1068161036a 0x124c0a5815d03f2 0x6240c2859d009e) (w 0x12840a6812b025e 0x2e02a80430b6e 0x18dc330851300c9 0x1e2c2de40e1834e))) (q (q (w 0x16a408580690b1e 0x61c02780250b86 0x83408f84e102da 0x4ae0d380e1040e) (w 0x1940a0c141097d 0x87c0954065858e 0x2c25080430b6e 0x1cc43bb412b80aa)) (q (w 0x1bac0fb414d8a62 0x69c097818906de 0x5ee16c85c882c3 0x25c04080f306f6) (w 0x2142b681f70a32 0x584004806b037a 0x5a40b58073029a 0x124c0ae83c903f2))))) (q (q (q (q (w 0x16740c4843b087a 0x69c0978665030a 0x1284021812b0b6e 0x192042c0550016) (w 0x69c31b80e10462 0x124a04bc4a10b6e 0x83c04b85b7034e 0x10c02a800b010a)) (q (w 0x15602185b68017 0x7bc04586d3076d 0x7342d081bf0242 0x2f42ce8736810b) (w 0x2f609381f103ea 0x4ae2cd835b0269 0x4aa09ac6a10959 0x89405e811f0462))) (q (q (w 0x170c205875b04aa 0x2f600580550b96 0x6340d283150b1d 0x149c1c2412b8816) (w 0x4d4230857d060a 0x89411681d90b52 0x1dc2d9812b04aa 0xea42cd80bd0376)) (q (w 0x172c2e1840b0946 0x131a05ec00b00aa 0x163c2c2838705e2 0x44411285a9026a) (w 0x16343ad8255021a 0x170c2058055017a 0x1714251800b0b96 0x7e413b8176817b)))) (q (q (q (w 0x172405e812b841e 0xbc41f08394817b 0x4d60c681a50b1e 0x9dc2a1808500cd) (w 0x89437d87170afa 0xe1c2db813504aa 0x171c232800b018a 0x17042e285a90796)) (q (w 0x4ac2e580bd0942 0xd6c1788502810b 0x166c2c784650796 0x13aa062c5c70b82) (w 0x66412a412b8236 0x43406241358462 0x43c10140c5821e 0x1714062808482d7))) (q (q (w 0x172405e84a10b96 0x112c16080f6810b 0x171c2d4846501b6 0x2740d985b30b96) (w 0x94c361874503e2 0x100c3218185009e 0x4bc0da839f075a 0x214337800b00aa)) (q (w 0x116c0cf83ec817b 0x31609781f10926 0x167422d859303ed 0x3141068253036a) (w 0x2c05e8055025e 0x67c24940bd810a 0x143c1d94177841a 0x3342de85330a92)))))))) (q (q (q (q (q (q (q (w 0x3cc1bd85c50b16 0x73c03080370062 0x1d140f885a10b26 0x94c12881a5021a) (w 0x190c0c2804f031a 0x6d405e83ad0806 0x214005812f02ee 0x16742c940bd80aa)) (q (w 0x116c06281f704a6 0x4bc0bb81b5017a 0x1724042800b00aa 0x46c1068170810b) (w 0xf41fe85aa817b 0xbf431a8069030e 0x53c21f86170c32 0x3160d380bb0216))) (q (q (w 0x44c0a78073087d 0x5b410781ed030e 0x31403280e10cca 0x3860d380bd09c2) (w 0x19c08980570011 0x1244103812d0bf6 0xff408f8185030e 0x138406280e1083e)) (q (w 0x2c02a81a7017a 0x83409540bd810a 0x107c2f5811e818b 0x31427080bd0946) (w 0x2f60428055034e 0x98418985d708c1 0x7ac0af843f0c32 0x1a2c212866503da)))) (q (q (q (w 0x25c1d48065041a 0x5e400580bd0942 0x1960428055034e 0x2403583190df1) (w 0x1cc2518161029a 0x47c0768155087a 0x16740bb8493040e 0x19409781850312)) (q (w 0x2c0428055034e 0x19604f85c88017 0x19408f818d0cb1 0x2c2ca810b00d7) (w 0x12ea042c055018a 0x163c0c981950f26 0x17242e285c10b36 0x212032c24700ca))) (q (q (w 0x192042c00b093a 0x3d4042820f0216 0x774124805502f2 0x1ac11a836280cb) (w 0x80c0fc85950226 0x214087802e810b 0x4ac035402f83ba 0xbc10781110b2a)) (q (w 0x127c03280550016 0x18ec2c7402f8016 0x2c24e802e80cb 0x1ae0c68132805f) (w 0x7e40b5830b02f5 0x17041e5811f0b2a 0x83c2ca40858b92 0x1ac32c811f010a))))) (q (q (q (q (w 0x154062800b0b92 0x1ae005849d0b8a 0xc1409083b5089d 0x19c1a281f50366) (w 0xe841e580af041e 0x171c2e085c30b36 0x127c035834b06b6 0x12742e4800b005e)) (q (w 0x47a017c5c50016 0x1964033c49d018a 0xbc02a81a70f1a 0x3140da402f8016) (w 0x127c02a849d075a 0xdc2035c00b005e 0x2d40fb808b0196 0x83c03982d70502))) (q (q (w 0x16840d580150012 0x47c1e3859d0312 0x1540d3812f0cb2 0x2b433783ad07ba) (w 0xbc24f806b093a 0x49c2ce400b8016 0x1ae0de85fa805f 0x132039c0570711)) (q (w 0xe0412b40858016 0x163c0cb806c812f 0x394185406d820e 0x10400485310c6a) (w 0x98c30081210316 0xb9c2de872f0d02 0x5ec351805905c2 0xf2c2cd82010406)))) (q (q (q (w 0x1b411f85b30b82 0x16ec11f85b3009a 0x65c35e406d8016 0x2ac02581070b1e) (w 0x16cc1a582770d66 0x1342dd806d047e 0x16fa036c5c50016 0x27e1a5834f068a)) (q (w 0x1842057c0810011 0xa4414140bd80ba 0x3b6058863481c3 0x49c0ea80d30445) (w 0x1ac23981f7011a 0x1ae05a81bd0632 0x236230849d035d 0x1b82036c06d0b91))) (q (q (w 0x34e18e825d064a 0x1d52079c0570e39 0x9342e1840902c6 0xb840c8849f0872) (w 0x11a41e483d307a2 0x122c24685ad0b1e 0x14cc2b881030b96 0xe0410084fd0cce)) (q (w 0x146c1be830b06fe 0x1afc2cd85250a42 0xc3404e80a9066e 0x1742df86b301fe) (w 0x5e411f85b3017a 0x1342dd85c10b8e 0x1d0a086c0270016 0x82408f40d381a6)))))) (q (q (q (q (q (w 0x61c011819d01ae 0x10d4203411181e6 0x55c159806105b6 0x436086806c8227) (w 0x6243bb81a3023d 0x118c23081bb03de 0x1afc10087a1060a 0x16fc359809d0b36)) (q (w 0x2f402e86330152 0x16ec003823f0b66 0xea400585cb0702 0x4340368085093a) (w 0xba086c10d0942 0x92c2fc402f8346 0x172c2328381012e 0xcb204bc5bb0b8e))) (q (q (w 0x2c407f85bd009e 0x2411f85b301da 0x2142df834f0b76 0x25a095c00b021a) (w 0x16fc095834f093e 0x3b404c412b8016 0x242dd823f0b66 0x434042812b0016)) (q (w 0x16413580648257 0x2c407f85bd009e 0x16fc11f85b301da 0x16ec2e0800900d6) (w 0x434042812b0016 0x1ae035800880cb 0x1ac2df834f00c9 0x2c08680850256)))) (q (q (q (w 0x163c04e879880cb 0x25e005809680d7 0x1dac08980bb01a5 0x16fc00383ab009a) (w 0x1b42518097069e 0x22400440b18016 0x2c404b80af013e 0x150c39f409780ca)) (q (w 0x1e1c09085330e46 0x3cc0c583a1072e 0x17042e385c30616 0xf401b803f009a) (w 0x2c036806501d2 0x2c3b580650c42 0xcac0888114815f 0xc7409385f301e6))) (q (q (w 0xfc01b803d01ce 0x27c36f80d30e8e 0x16fc1a580bb0012 0x194057876b069e) (w 0x16a2057c00b00da 0x2c62df85c70892 0x3540ae871d0229 0x19dc1a2878d00d2)) (q (w 0x21c00385fb0e86 0x2c407280890102 0x25c06c806d01ca 0x2bc0408089013e) (w 0x2c3b5800b00ca 0x12da04bc097093e 0x1e1c01bc03f006e 0x24073803d01e6))))) (q (q (q (q (w 0x97c283403f8ed6 0x7e424285fd04ba 0x22423081f308c6 0x127401f80870102) (w 0x2c2df834f009a 0xea404b806500da 0x47c0dd8076807f 0xf401787690ed6)) (q (w 0x21401f80650012 0x206005806d012e 0x224239808d0bf5 0x19401f8081010e) (w 0x25c25083a9012e 0xeb41e3403f8b92 0x1d6c312811e80cb 0xce01980488103))) (q (q (w 0x7a024c2270ce1 0x7e06380c90126 0xe62042c1030b1d 0x50c26d408d83ca) (w 0x25e18d81f28127 0x1c32008c0110ba9 0xf9c10e871307ce 0x118204fc0210236)) (q (w 0x6c0484097812e 0x4e00981368123 0x2be15482410bb5 0x2c6105855b0931) (w 0x31e105855b0ef5 0x2a06ac31f0c45 0x17439040ed8d06 0x436003858081e7)))) (q (q (q (w 0x44613182e1028d 0xf1a046c2e90119 0x13c3904113825e 0xc030874e8257) (w 0xde2030c15b02ba 0x28c34b41338622 0x53626585c68287 0xb3a0a7c1550335)) (q (w 0xaa436540af815e 0x57e0e9871482b7 0x6120b0c21b0b21 0x1ae2009c1870026) (w 0xb8c282416b8722 0x18a4382417185ca 0x13ea0bdc3510736 0x133429c41818d36))) (q (q (w 0x1b2038c0710736 0x1b63a281f5025a 0x15120c7c74d0c85 0x646034867b007a) (w 0x184402d80610529 0x82c36b80030322 0x16e08e811b00d2 0xc01c87330e3d)) (q (w 0x10140ae406180d2 0xb7a0c8c06905b6 0x10dc0c4860d056e 0x1a4030819105e6) (w 0x171c052817a80c3 0xa6418141918b36 0x68e14e83e88337 0x6ae36284970236))))))) (q (q (q (q (w 0x2fa0d7c2e70d45 0x16ea05fc6e306d2 0xc720d8c043047a 0x6d633f84990652) (w 0x24e09d80930b41 0x6ec23c80970dd1 0x1d343c240978416 0x736097877f0006)) (q (w 0x17c40e7c0a50671 0x1c9430686a50b7e 0x43401e82530316 0x166c131806903ba) (w 0x3e411d85bb0212 0x73e1a881ce807b 0xaec0fd878f0831 0x12a40f482290456))) (q (q (w 0xedc22184470e2e 0xae400f41d38772 0x17c02286e30456 0x74c0f08123024a) (w 0x166c2d485c70612 0x1c200fc5cb0696 0x17142158029005a 0xae417984a9055a)) (q (w 0xee41db86e30886 0x78c05081e700be 0x172c25085c7003e 0x163c1a2834b093e) (w 0x14fc27984d7099e 0x16fc29a862d0a86 0x1aec2cd851b039e 0x149c1ba83050b52)))) (q (q (w 0xfbc17083990a66 0xf407480790e76 0x3e42fa8375060a 0x149c085806901b2) (w 0x73c2df827b0b82 0xc2c1cc85330a36 0x166c34082e1020a 0x98c11d85bb0212)) (w 0x15ca00fc68f03ba 0x166c2e4827703fa 0x53 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429921439),(5,16644579511),(7,1573046),(8,824254950485975175),(9,8486322025807343861928),(15,62569364437880194816655415),(16,139104932995265),(18,16174817438),(20,5679688753223938565490616716894218),(23,1085468127255666827),(25,774704908217745549),(26,4464580483633425621009),(27,8486466158036507517062),(28,114363102224523),(31,136354878382214),(33,12953509935),(34,5760432126539666074735619711574022),(35,10478164998020038598675),(36,114852565058373786924490781),(37,65289927187904619036795034),(38,1573038),(42,12953510062),(45,616564567979546548695912013983),(48,4888637664059231959018434844778655),(50,1089999768187879590),(51,9334921796642510594220),(53,5571565285237381062735),(54,9150666025637858631830),(55,3936246243150035838345025390918556532856930329),(57,1058442681200550027),(59,118209782366367),(61,8929048386624566739079),(64,7121253956603356496011),(66,10671595536),(70,414374601393577998),(71,1121523862846480534),(72,109413756493959),(73,5132066196407472244550160046497961),(75,1121529913046130869),(76,69521167655635011876503686),(79,1121529364297031849),(83,828762948898070675),(85,1515673),(86,139104396050625),(87,100953940049993599566864398),(88,1121515066753458342),(94,7932924206644854997131),(95,75263639076759851607670918),(98,1089977224978096297),(99,9187564043223428407462),(101,117112015798416),(102,131955220938833),(104,1139547611231748280),(105,73148498557346151113310342),(106,309520375071023895280448077864),(112,1035942827086372998),(118,127557845917879),(121,8892118868581959327883),(125,1504261104783188038),(134,96768768565387),(136,941361729433690134),(137,1040455772025577647),(139,222104838832168),(148,1121523315976298665),(149,1085463729074946063),(152,73450730012249808406995078),(153,1558308697955057683),(154,869295894897729693),(156,1053959970750283865),(160,8634125661978016186537),(161,215426957192791448247374897170),(162,128104850071694),(163,396364601333694486),(164,1040455771153162409),(166,8928638510674863505430),(167,1058442131310518414),(168,599232500181779688614419398806),(172,193519952715793),(173,481935742965374993),(175,136904768463029),(176,1121529913448865973),(177,2250736989464842010634),(179,98967926169768),(181,202867479379985),(183,103915594293390),(184,1837530776011939919),(185,12953313308),(186,1491118),(187,1040437629077020841),(189,517961791272329238),(192,32342566118350064659857487),(199,8523413676186657964167),(200,1089954678546497591),(205,1080983221607956624),(208,824254950418817166),(209,1080992019110371496),(213,5111783788013189367826031138242743),(214,14362542169),(215,4464621029225755246617),(216,1499183),(218,1121529362283692178),(230,69823804974949733793915053),(231,1540278906014588953),(235,623997044361407791259610415304),(258,36269877760486248263516184),(266,9187536996336896696491),(283,1121502422369714342),(300,36272091640008665385730100),(311,4464621029224211488785),(314,30830781564451929039388678),(315,16644243545),(316,1121523315976560841),(319,1053955572166787086),(322,1035947225669755014),(327,468414498118770705),(330,576949579437753854169768378502),(338,3394570248167677804558),(354,1085463728873529489),(355,9298244509318241452204),(374,4612231017210057252889),(375,1121529362552316105),(383,131955422773392),(389,1278045),(401,126034796753829742013726740),(414,1139543212648366256),(415,100067303374991),(431,119311441690777),(432,8634008580482332352650),(435,1121502422705234089),(439,96768768532615),(443,104576326562176978068389894),(454,1080992019110371495),(455,16913244316),(458,193522436022289),(465,9187577558973266985127),(466,623997044361407791257462669479),(472,4612194984015327518780),(482,127558852329543),(488,36573880323514957748928556),(492,70729134109445421756694666),(511,15906463915),(519,209464549146703),(521,128655277023401),(525,100617260621977),(526,76171514199765411257778348),(528,1558304301116940314),(535,508966137426739217),(555,16443400371),(559,7637780809464317075622),(570,87421241901083),(571,1094475326778867880),(577,1121529912375124149),(584,1085473625216540847),(585,1040432681274704047),(600,623997044361407791257462661287),(602,213856219643910),(603,8486466158039661658246),(604,1106930760056754487302),(606,222652312666118),(607,1053939081573400742),(609,37783396497491139636985912),(610,3481969),(615,3547417),(616,9298244509318241558704),(617,65591568229887283272237190),(618,3350811),(619,3547421),(620,3121439),(621,76473745663680668939780273),(623,626472924366146514227314466984),(625,1819489437454024734),(627,103916131229862),(628,3285319),(630,101167351849095),(632,87421509361679),(633,3547447),(634,932341891634380959),(637,12322906983028797079631),(638,3547457),(646,396360752975921222),(647,3383631),(650,3481935),(651,3514703),(652,136353804386393),(653,3383639),(654,3394592767815082098710),(657,3514711),(659,3383643),(662,3514715),(664,100615985488010),(669,508966138500841551),(670,85772309971079),(673,3383655),(675,3481959),(676,508963938672173104),(678,128654740119690),(680,3948044635120364806186),(686,824256049930616982),(689,3383667),(695,12322888955985366491143),(697,5679292589441038684265956960772106),(698,4243124979158011674630),(700,1540278906819895321),(701,213310893555784),(708,132506721845357),(714,1139516820946280621),(718,96768768655499),(719,1139547609419407541),(721,7933036814229268979851),(723,9298028311793626349727),(727,1139543209829400749),(728,16912711773),(743,9298280541963685331113),(744,3800425643785501401110),(748,69521167673662056447795350),(755,136903225057464),(761,113813011112078),(762,10470252679),(763,3449209),(765,968375087236792467),(769,1089998115698892935),(770,977397681265098894),(773,1491009),(774,128106460790951),(775,1425473),(777,1040432681274720431),(781,1589839395187032124),(782,48383477915674),(783,3514721),(785,37783101318056363772248104),(787,1040432131183337622),(788,2892119),(789,3394597274163891191830),(790,3416445),(791,1121530462063755417),(792,9187573042176412975271),(793,788217356300238987),(794,932341340804694166),(795,1085473625686343855),(799,1425566),(800,299615645461891783585207615510),(801,1040432130981970062),(802,16443138194),(803,869295345141883022),(805,8855414550312466382990),(806,72543556027690973073178768),(807,3383659),(808,1116994424628682904),(809,4464634533977390506009),(810,6789226072426199376019),(811,9664340047),(812,1139516820879220912),(813,1693419988129865753),(816,9298244486775031799964),(823,1089998116370178217),(825,932336942758183047),(826,13577366650333239574576),(828,13208337187767973437478),(829,114363102093451),(832,936862535503962271),(835,13872496542762007986201),(836,113643639274792352479641625),(838,1058442130840731787),(839,932356186829086879),(840,119310837670039),(843,3099408829990284967942),(847,13356005721448725102666),(848,10470006877),(849,4464621029225822355481),(851,9298280542513306992820),(854,37783101309060160976257103),(855,13872496536165005320217),(857,16644751449),(858,193521630543951),(860,193521630543889),(861,43985431404570),(863,414379550068850710),(865,8523364137141049614495),(866,623997044361407791257462694068),(867,1711502556964683868),(868,22482223184),(871,1121530462130938039),(872,1058442130840871051),(874,73148498417721920294600872),(875,7637780809464249835658),(878,1121502422705299632),(879,1089971726278901906),(881,136903762043084),(886,12618090917005236035663),(896,75264635363083714307678375),(897,508963938403483665),(898,1540294300385599510),(899,1540294300385599558),(900,1139547609419415733),(903,563009332955283485),(909,127558852591715),(912,1085463729074946190),(914,8486322025257252274310),(915,1053938531213361290),(917,1085463728604979342),(918,1085496716772638891),(919,936862535235526815),(921,1049465169229701254),(922,941365585442832528),(923,98416425255046),(924,1094475325906346131),(926,1099011911687364691),(929,8486470663288824971398),(930,1040432681274695830),(932,1062978720112394410),(936,824246153319137418),(937,828762947891486858),(939,12322888959833724805134),(940,13577312602188029493265),(941,106114953126063),(942,75264635363083714307678358),(943,1425463),(945,1490975),(946,16242204843),(947,1491102),(949,1573022),(951,1504261104783187982),(953,481928592784310289),(954,824250001677009043),(956,193520221151249),(957,1121530463808970936),(959,8523413693231168536710),(960,6789226074074862731402),(963,1053955572972609680),(971,1630361895557521450),(974,1094498968359288949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1867673,get4 s1867673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1867673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x126c030814507d1 0x42c2c785f30052 0x429f84cf0b52 0x9ec13e80690e4a) (w 0x14cc28d81cf0b7e 0xb84082830b0732 0x16ec084859b0d02 0x1a3c0ee82630476)) (q (w 0x1842c440298b66 0xa9c18183f7034e 0x55c2e180290572 0xd04004802702a6) (w 0x18d40a5809d0166 0x9ec00f827d0e4a 0x146c32781cf0b7e 0xc2c2cd83990a66))) (q (q (w 0x77408581050212 0x1a42f9823b0b76 0x1a04170868f04c6 0x4142fa401f8b66) (w 0xacc00486730053 0xc140cd8342805b 0xdcc15885a304f6 0x149c00480c1026e)) (q (w 0x36429986350ce6 0xa8418586bb0732 0x163c2e282f10b52 0x67c0ee81050212) (w 0x8ec2dd81a5034e 0x104202854c807b 0xf6034803d0316 0x172202fc0d90d75)))) (q (q (q (w 0x192c2fb865b0936 0x1c0c13185370792 0x6b423181470736 0x2cc03e81db0b7e) (w 0x17c31a809d0106 0x42412982510b36 0xf408285a905e2 0x1a43ad818d0542)) (q (w 0x6942c781a70b8a 0xd8201ec23b0b76 0x16ec01680090036 0x61c02081890476) (w 0x10fa00dc069007a 0xbc416e85c50c1a 0x1abc2e4402d85c2 0x10ec1e4873307b6))) (q (q (w 0x13a4139406183ba 0x7140db801d09de 0x7a413780c9088a 0x1d9200ec1fd0cb6) (w 0x1c613c849508a2 0x46409e86310321 0x17240ee8071026e 0xc0c143829b003a)) (q (w 0xffc03085c50c96 0x146c2fb82bf0af2 0x14dc39784cf09e6 0xe6c131853f0a66) (w 0x2cc2df81ad028e 0xb402f8635013a 0x4242c785a90b36 0x1403c810b020a))))) (q (q (q (q (w 0x6240c381210036 0x1a400f82a1007a 0x8ec2dd81dd0b66 0x16e200dc75f0b7a) (w 0x7600d85b70362 0x181200dc01b0b71 0x7e24b8285065e 0xa540f6803f0936)) (q (w 0x2dc020818b0c86 0xb603485310176 0xb434781110d01 0x2ec05485bf035a) (w 0x742d9801b013a 0x1b5c0018036805b 0xde31a80ab0e8a 0x4b439384a10dbd))) (q (q (w 0x45407380e50012 0xde0348635006e 0xd7c1b282f300d9 0x149c1ba8305068a) (w 0x45417083990a66 0x1b5c073867b0616 0x18d406c80370002 0x742d9801b005a)) (q (w 0x23c3a2805a805b 0x16c00f80ec806f 0x84436b800300d2 0x17cc326401f8016) (w 0x10401c80b1018e 0x2a400f8643025e 0x1b5c04080370176 0xb4323800b0422)))) (q (q (q (w 0x742d980690036 0xe403a8188803f 0xfa016c643025e 0x7b439782850936) (w 0x13d40c5829500ea 0x14c401684b70082 0xb603480b70176 0xde08680750cf5)) (q (w 0x21c30e80770359 0x36409680090b52 0x14f43ba80088073 0x1a0431a82a10072) (w 0xdc081810700ea 0x12da01ec02d0c6a 0xe404382a100ee 0x624097812d0012))) (q (q (w 0x41c0818037007a 0x1a400f802d0c6a 0x16f400d801d0b66 0x33c269864a8037) (w 0x75c1778294803b 0x5fc0d2801d01da 0x760058017025e 0x3d43b582370015)) (q (w 0xf24381401f8036 0x2c424b858f0696 0x1d6c322818d034a 0x171400f845f0106) (w 0x84431f85bd004a 0x6c07a876b0016 0x11e423f801c803f 0x76436e817d0902)))))) (q (q (q (q (q (w 0x2c01282110e02 0x3b200ec63f0ed6 0x7405a8295050a 0x5f4097801705ba) (w 0x1c040ec86dd02fe 0x1dac00580250422 0xd04142401d8c7e 0x742f381d70c96)) (q (w 0x76436e817f034a 0x5c23f84790902 0x2c1088701025e 0x5e3b580250c7e) (w 0x36c25484d901ed 0x13c2e186a10816 0x1b142d4816f0942 0x165409a82550b96))) (q (q (w 0x118c00b811f0332 0x7c09781270e02 0x171404e800b0422 0x1dac31f85bd004a) (w 0x90c2dc801b01ea 0x1d8c00d40178036 0x47c2ca86c4803b 0x7cc0e8812708aa)) (q (w 0x8443ae874503ea 0x5c00e863f0016 0x6c07a876b004a 0x47c09384be802f) (w 0xcc403e809a8037 0x11fc117870903b6 0x5841c68236803b 0x1daa00fc1bb0906)))) (q (q (q (w 0x8240534025804a 0xde0a980f2805b 0x5a01cc773002d 0xd400b403d854a) (w 0x1060468016806b 0x7202dc641002d 0xeec203401d8436 0x1c8401d87490876)) (q (w 0x6740aa8185083e 0x17e10584de8077 0x174c2ef81390ba1 0x1a624e85c680c3) (w 0x46c00582110125 0xf8c068866e80db 0x1b6036800b0422 0x2c108859500cd))) (q (q (w 0x6ec348806480cf 0xb2c08d870900be 0x8440fa8237002e 0x100c39340658016) (w 0x1b52008c011078e 0x1b402f811f0b2a 0x17e005821109b6 0x4bc08f849f00c9)) (q (w 0x19c02a40658b2a 0x84403240678cb2 0x19c02f806d0016 0x64008405f80aa) (w 0x184c3a2873709da 0x460058211025e 0x1d6c32281ab0161 0x4402f84a106de))))) (q (q (q (q (w 0x8dc0fa808300aa 0x125a032c00b0422 0x3140e880b10346 0x4402f82110d8a) (w 0x19e005823700aa 0x1943ad83d90db9 0x19c00f821109da 0x2400580550022)) (q (w 0x84411b81f50106 0x143c05740658016 0x2d435a82e70a66 0x16c40f980090b8a) (w 0x6c1d2813508aa 0x13c0bf86dd03b2 0xe8c096801700be 0x154008821100ca))) (q (q (w 0x5bc36e401b8016 0x2c00f811f0332 0x1540088065024e 0x6b4217401b8036) (w 0x176a00fc40b0b1e 0x7c2e5406180c2 0x171416580cd00c2 0x69400485fb005a)) (q (w 0x7cc12a809d031a 0x6c1d284b103b2 0x8441d1801700be 0x194096800b0022) (w 0x5ec2df401b80aa 0x17ec016859b0b8e 0x12c40f980cd013a 0x1b140ec8255034a)))) (q (q (q (w 0xe8c00d84a100be 0x2c108801100ca 0x2400b82cb00aa 0x4602a8065025a) (w 0x12f418880dd06e9 0x171c28785270ade 0x138c29985a90b1e 0x77402180cd0732)) (q (w 0x9c00b82cb0492 0x170402f85b10022 0xe8a00dc0f5020a 0x7cc0fa874308ae) (w 0x84400b82cb0176 0x7e00880030016 0x6b42e181810b81 0x42406684a10b7e))) (q (q (w 0x6c00f81050b62 0x6e00b82cb00be 0xd0c20486c70355 0x16fc13181b50e92) (w 0x1d5c16884a102ae 0x143c31682a10b86 0x14cc29a804102b6 0x2c10883950702)) (q (w 0x10c2db8011000e 0x170402f85cb0b8a 0x163c2d9801700a6 0x6c00b82cb019a) (w 0x49c0ec80808037 0x1b7400880570746 0x6c0058211034a 0x60c0a98238803f))))))) (q (q (q (q (q (q (w 0x1b74087801f09ce 0x17c00581a500ae 0x6e02a801b0022 0xb241bd85490b89) (w 0x1b4434680bf0062 0xf1c1d683fb0802 0x2c424b86910792 0x1d6c322847705fe)) (q (w 0x5dc0c68199034a 0x8dc0fa80550926 0x2c10880170596 0x6c00880070006) (w 0x1c0978054800f 0xbec39a40078036 0xec21e8407056a 0x47c1f2841f02aa))) (q (q (w 0x8400b82cb0d4e 0x124c25083ab013e 0x10c2db8007034e 0x128a008c00b0422) (w 0x1a00dc009037a 0x109c21e401f804a 0xdac12f80cb0e5a 0x7cc1f286cf0176)) (q (w 0x47c248815f03b2 0x5c165818702de 0x1984084810b0c6e 0x16dc0d3801f020a) (w 0x2c10880210086 0x4400d402d800e 0x3f402e81f30922 0x16dc00f802d09da)))) (q (q (q (w 0x1c01082110086 0x1dac3b380078016 0x166c10085c88017 0x6e09d855c8023) (w 0x6ba00fc2010d45 0x89c2e5402d83fa 0x6cc31340318b52 0x11041cf83ab089e)) (q (w 0x10636487568077 0x702021c29f01ad 0x118c3bd40538106 0x15e000876a80ab) (w 0x9d202fc0050261 0x34015830d0622 0x1dbc166842106e6 0x186154850f0a4e))) (q (q (w 0x1672032c00500f5 0x57420e80030e66 0x69c2e7801302d2 0x180c3bf40038c6e) (w 0x1542e24013825e 0x12425581f90022 0x193c27e857d049a 0x16a435087970aaa)) (q (w 0x634321814b0b86 0x242ce805d0062 0xe7c00b80b70152 0x2c09783ad0e72) (w 0x116c3134049894a 0x1262dd83ad0092 0x3c02483a70b8d 0x6ec3134049809a))))) (q (q (q (q (w 0x24400c8149023e 0x5c165877f039a 0x1b0a02ac113025e 0x72c0b3406780ae) (w 0x5240c4862700db 0x2440c780150032 0x4bc08980670efe 0x2c0078049009a)) (q (w 0x4a00ac0170596 0x4e00b82cb00ce 0x54220800b009a 0x172410a81848033) (w 0x15c41268689031a 0xec2b5856309fa 0xc42df859b061a 0x1b4429880ab03f2))) (q (q (w 0x12940058441075a 0x4bc03386d10ea6 0x2c00c83ad009a 0x3c00a84410b76) (w 0x661d68012802b 0x12600480630e4d 0x1442e2872b0b1d 0x9b416682d302e2)) (q (w 0x108407184b909aa 0xc3c2a985170a5a 0x52c2a88797060e 0x124013805d0c86) (w 0xaa439c8055073e 0x3d400b85c30032 0x12603385bf025e 0xcea028c3a700a9)))) (q (q (q (w 0xaac25c826d0146 0x148c296837306ea 0x2401d80790ad2 0x4c301830d0a62) (w 0x2ac2cd80510b8e 0x16fc02486d10ea6 0x3d400b812f00ce 0x54005804d01d6)) (q (w 0x1b2007c381001e 0x6243c081f70036 0x2dc031812d0316 0x2c07280e70012) (w 0x4c3a8800a8027 0xe041748040802b 0x163c04c85bf002e 0x54027805900c6))) (q (q (w 0x170400b82cb0016 0x562dd860b001e 0x18cc08181ad00d5 0x2f42df80170202) (w 0x17043058013002a 0x4e00785bb0016 0x5601e84f10a39 0x4423084630985)) (q (w 0x6ec18285190b92 0x47c00a814d012e 0x16fc017803704d6 0x2ec05480f90a62) (w 0x182c0058017013a 0x4340d48786802b 0x5c165800b0c66 0xf4412c401b87de)))))) (q (q (q (q (q (w 0xaf40b2828b0742 0x12b425583210392 0x3c427d83b9076e 0x14542a3857d01de) (w 0x14bc295852709ae 0x11d400b826b0842 0x48409680990b7e 0x1704165800b0e4e)) (q (w 0x1e72017c3ef002e 0x18b42e384ab037a 0xf42888305061a 0x242df826b05a6) (w 0xbc02780630132 0xb2c00580150036 0x1a842d4860b0b82 0x16ec00984a50062))) (q (q (w 0xfbc1d480170552 0xec42e24015801e 0xc43508017002a 0x562dd8013094a) (w 0x81200dc40f002d 0x9341e583cf038e 0x4540cb87590186 0x16ec11d80170b1e)) (q (w 0xf3c06a8372805f 0x1d242a482a1079a 0x1e040398157031a 0x7c2e4820b0caa) (w 0x68408f859b0386 0xbc02c814f020e 0x14e427e8527098a 0x1ad4173853f0a66)))) (q (q (q (w 0x12b42558409082e 0x170400580170036 0xc4350860b001e 0x170c2dd8013094a) (w 0x1cf42e3401b802a 0x150c38383350772 0x9ac1cb85330a36 0x242df81ad0372)) (q (w 0x55c090812d0132 0x1cac08381a1023e 0xb2c02c814f058a 0x19e200fc5c1002e) (w 0x18bc24b85bf0792 0x4b401f80ab002e 0x118c2e081f50242 0x150c00580a90156))) (q (q (w 0x45417483990a66 0x5c231801f0b1e 0x16ec305800f0016 0x542e180130d42) (w 0x163a00fc01b0b8a 0x382017c1070ef2 0x12c1a3843f0bea 0xd2c1e480570176)) (q (w 0x130c244818d0b7e 0x1724008824d0d0e 0x182c00b82cb0016 0x16ec25280310d42) (w 0x22c0da40118b36 0x15c05d80770bb2 0xdca01bc0170596 0xd341a9833b0286))))) (q (q (q (q (w 0x16fc13586ed061a 0x5c25085c7006e 0x442dd860b0b82 0x17dc017859b008e) (w 0x135c28d85270c3e 0x15f42c2858309fa 0x171400f84ab0b0e 0x5c00a85c30036)) (q (w 0x1a842d4800f0016 0x16ec00984a50062 0x11ac191400f809a 0x37434b8357012a) (w 0x15bc13283770aea 0x1c0ba401185d2 0x4242cd4013801e 0xd4405286be802b))) (q (q (w 0x16e42e3830d002a 0xe0400780070016 0x194c2cd401b8942 0x195c00385b90212) (w 0x5c2e484650216 0xb4200fc5c70016 0xbe027817f078a 0xcc35d82a10591)) (q (w 0x112a018c0eb01b2 0x9c1cf857303be 0x2e434880090782 0xc407f809d0166) (w 0x126c1a586e3005e 0xbfc2a484150792 0x18dc0c681990b8a 0x12a4112840904aa)))) (q (q (q (w 0x3ac1c782cb0956 0x171c00385b90002 0x4242cd8013003e 0x158c287853f099e) (w 0xe6429a862d0a66 0x2c085858f05d2 0xe0400b800f094a 0x12f406f8044804f)) (q (w 0x188c023828f04ce 0x64c0ca84a7022e 0x17141e487590a76 0x11b4235877b092e) (w 0x135c262802708c6 0xba41cc853f0a72 0x42c084858f0b36 0x171c0058001002e))) (q (q (w 0x12840078381003e 0x6e00d85bf0b82 0x6c00781730015 0x2e401480fe8037) (w 0x1c940ab8008803f 0x26003833f003e 0xb2c07f80890e85 0x2c0598005002e)) (q (w 0xb440088014803f 0x14cc29a850f0a4e 0x3c005808d0732 0x5cc00b82e90702) (w 0x1642c7805f0b8e 0x24059801f009e 0x3c00b82cb0016 0x2600d83af0026)))))))) (q (q (q (q (q (q (w 0x166c0d680a50c55 0x42c2c782e90212 0x9ac2dc83810016 0x3c00380090b7e) (w 0x602004c0170036 0xf6c2e0810b0cae 0x5c1e486ad0b8a 0x3c2df80090b86)) (q (w 0x405581ad0702 0x4ac13f40118016 0xb2c21d810b02da 0x1a7a00ac199002e) (w 0x14cc2e0864f0e36 0x18ac1c9818104c6 0x4400a85c505ce 0x47c0528381035a))) (q (q (w 0x2ac10d85bf0b36 0x4c005821d0002 0x170c15480070b72 0x4600780170012) (w 0x163c112861b0d71 0x664350810b04aa 0x3c009800b026a 0x242e1840b0022)) (q (w 0x47c2d38366802b 0x57c12a401b8016 0x19d40b5858e803f 0xb9c00f818d034a) (w 0x6c00485c3002e 0x12940098011002a 0x2c08286a1001e 0x134431b4015801e)))) (q (q (q (w 0x129400a85c5034e 0x4400780090026 0x1c1ed8002802b 0x414350853a8007) (w 0xf2400185c50816 0x2c00b8011002a 0x170c009800f094a 0x9dc38740038012)) (q (w 0x41408482250b52 0x3c008c00b04aa 0x242e1840b0006 0x41435086b8802b) (w 0xbac33a85610c3e 0x540c681a50b1e 0x170c009800f0016 0xd200ac0170012))) (q (q (w 0x10ec00dc1fd0792 0x4242c784090b36 0x17140d3810b0022 0x16e4009800b002a) (w 0xc2e4800f000e 0x163c30f87788023 0x41408585770d42 0x69c16383c9091a)) (q (w 0x58a00ac1f9094a 0x64c0ca806f0056 0x1ae401c827f0e1e 0x16a4350858f085e) (w 0x5e416581050216 0x70c17685c30816 0x171402d84130442 0x7e400b8651002a))))) (q (q (q (q (w 0x16e42cd80a50a32 0x172400580010b7e 0x1c05580130012 0xe0088003001e) (w 0x5c15580df0d75 0x2b408c81408013 0xe00185ca801f 0xeb2008c441037d)) (q (w 0x11040a840138882 0x7e22080d2802b 0x14a013c4410321 0x110400c40298882) (w 0xae22080648033 0x4fc01181070ed5 0x20c03f800501ae 0x10a002c1eb000e))) (q (q (w 0x126c008800500fe 0x16ea002c2170b3e 0x1a400140118476 0x6000800a8047) (w 0x171415482e70a19 0x16ca017c0170b86 0x16bc11081090486 0x46408e81dd0042)) (q (w 0xce06e81328063 0xd62c78159002d 0x8419e801b0b91 0x16fc05287048037) (w 0x42413b85b90b36 0x3a01bc021004a 0x8bc2c7811f0036 0xdc00086370216)))) (q (q (q (w 0x16e4018859b034e 0x3e01180250212 0x9dc00786290069 0x1c08580210212) (w 0x1c0ba8003004a 0x170c1448060801f 0xb424f802f091a 0x16e42e4827703fa)) (q (w 0x166c165810b019a 0x14dc2fb85330212 0x5c082830b0d6a 0x1d9c001800f0b8a) (w 0x9942e0401b800e 0x47c15c81290af6 0xa41a1801d0dc6 0x3fc1828309096a))) (q (q (w 0x341b9803304c6 0x1dbc15480fb009e 0x127c2e180130f0e 0x14cc28785270036) (w 0x33418580090d6a 0x16542d4810b0212 0x1d9c0008003020a 0x5c16581750b8a)) (q (w 0x9a000c00f000e 0x5c165810b019a 0x1c2dc85bf001e 0x2c08480010016) (w 0x62000c00300d2 0x16e43b58069093e 0x42dd860f0022 0xba4042830a800f)))))) (q (q (w 0x146c299839b072e 0x43b580170dda 0x6e400f40098b82 0x1dc02b802b002a) (w 0x1dac00b82cb0176 0x16ec30780110b72 0x140fa400b8002 0x6b420d82170152)) (q (w 0x241a586b30006 0x16e43b5800b0b7e 0x601180010022 0x80070005) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h48 h55 h59 h80 h93 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have good : Claims4 f s1867673 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1413,(R u125 Z2743 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R Z1794 u97 97),Z3007,(R u65 Z443 65)⟩,⟨(R u80 Z804 80),(R Z2062 u112 112),Z3632,(R u80 Z804 80)⟩,⟨Z1167,(R u48 (R u45 Z2332 45) 48),Z3875,Z1167⟩⟩,⟨⟨Z159,Z1444,Z2788,Z159⟩,⟨Z520,Z1852,(R u127 (R u125 Z3161 125) 127),Z520⟩,⟨Z917,(R u34 Z2137 34),Z3721,Z917⟩,⟨Z1214,Z2499,Z3929,Z1214⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u31 Z1571 31) 63),Z2912,(R u65 Z239 65)⟩,⟨Z562,(R u98 Z1936 98),Z3328,Z562⟩,⟨(R u82 Z1000 82),Z2205,Z3774,(R u82 Z1000 82)⟩,⟨(R (R Z1287 u81 81) u93 93),(R (R Z2641 u119 119) u123 123),(R (R Z4059 u29 29) u93 93),(R (R Z1287 u81 81) u93 93)⟩⟩,⟨⟨Z342,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2962 u123 123),Z342⟩,⟨(R u45 Z633 45),Z2011,Z3489,(R u45 Z633 45)⟩,⟨Z1076,Z2257,Z3831,Z1076⟩,⟨(R u31 Z1346 31),Z2681,Z4155,(R u31 Z1346 31)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1423,Z2753,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),(R u65 Z450 65)⟩,⟨(R u80 Z809 80),(R u45 Z2070 45),Z3651,(R u80 Z809 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2374,Z3881,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z201 1),Z1519,Z2859,(R u1 Z201 1)⟩,⟨Z544,(R u45 Z1866 45),(R (R Z3198 u61 61) u64 64),Z544⟩,⟨Z950,(R u98 Z2151 98),Z3735,Z950⟩,⟨Z1218,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3945 u29 29) u93 93),Z1218⟩⟩,⟨⟨(R Z294 u66 66),Z1606,(R (R Z2933 u59 59) u61 61),(R Z294 u66 66)⟩,⟨(R Z590 u16 16),Z1955,Z3339,(R Z590 u16 16)⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3791,(R u82 Z1011 82)⟩,⟨(R u18 Z1308 18),Z2647,(R (R Z4063 u29 29) u93 93),(R u18 Z1308 18)⟩⟩,⟨⟨Z346,Z1754,Z2969,Z346⟩,⟨(R (R Z669 u93 93) u109 109),(R u48 Z2020 48),Z3517,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1107 82),Z2269,Z3840,(R u82 Z1107 82)⟩,⟨(R Z1365 u59 59),(R Z2696 u114 114),Z4163,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1427,Z2761,(R u65 Z125 65)⟩,⟨Z460,(R u98 Z1826 98),Z3112,Z460⟩,⟨(R u80 Z820 80),(R u45 Z2083 45),Z3682,(R u80 Z820 80)⟩,⟨Z1196,(R (R Z2379 u109 109) u112 112),Z3906,Z1196⟩⟩,⟨⟨(R u65 Z221 65),Z1540,(R (R Z2884 u55 55) u64 64),(R u65 Z221 65)⟩,⟨Z550,Z1882,(R u125 Z3212 125),Z550⟩,⟨Z962,(R u98 Z2158 98),Z3756,Z962⟩,⟨Z1231,Z2597,Z3960,Z1231⟩⟩,⟨⟨Z307,(R u80 Z1646 80),(R u125 Z2943 125),Z307⟩,⟨(R u80 Z604 80),(R (R Z1983 u47 47) u55 55),Z3445,(R u80 Z604 80)⟩,⟨(R (R Z1044 u17 17) u29 29),(R u48 Z2230 48),Z3806,(R (R Z1044 u17 17) u29 29)⟩,⟨(R u82 Z1323 82),Z2655,Z4077,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z377 u16 16),Z1766,Z2978,(R Z377 u16 16)⟩,⟨(R Z695 u16 16),(R u48 Z2031 48),Z3560,(R Z695 u16 16)⟩,⟨(R u82 Z1115 82),(R Z2275 u112 112),Z3858,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2710,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1432,(R Z2776 u50 50),(R u65 Z129 65)⟩,⟨(R Z506 u66 66),(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),(R Z506 u66 66)⟩,⟨(R u82 Z906 82),Z2106,Z3708,(R u82 Z906 82)⟩,⟨Z1210,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3917,Z1210⟩⟩,⟨⟨(R u65 Z232 65),(R Z1551 u93 93),(R (R Z2906 u119 119) u128 128),(R u65 Z232 65)⟩,⟨Z556,Z1905,Z3321,Z556⟩,⟨(R u18 Z985 18),(R (R Z2195 u47 47) u59 59),Z3761,(R u18 Z985 18)⟩,⟨Z1264,(R (R Z2620 u55 55) u59 59),(R (R Z4034 u29 29) u93 93),Z1264⟩⟩,⟨⟨Z334,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u125 Z2955 125),Z334⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3460,Z618⟩,⟨(R (R Z1070 u81 81) u93 93),(R u48 Z2241 48),Z3823,(R (R Z1070 u81 81) u93 93)⟩,⟨(R u82 Z1332 82),(R Z2670 u50 50),Z4113,(R u82 Z1332 82)⟩⟩,⟨⟨Z406,Z1778,Z2995,Z406⟩,⟨(R u80 Z751 80),Z2047,Z3611,(R u80 Z751 80)⟩,⟨Z1129,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3866,Z1129⟩,⟨Z1394,(R (R Z2726 u55 55) u61 61),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1414,(R u125 Z2744 125),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R Z1795 u97 97),(R Z3016 u114 114),(R u65 Z446 65)⟩,⟨(R u80 Z805 80),(R Z2063 u112 112),Z3639,(R u80 Z805 80)⟩,⟨(R Z1176 u95 95),(R u48 (R u45 Z2333 45) 48),Z3876,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),Z1446,Z2794,(R Z190 u66 66)⟩,⟨Z521,(R u45 Z1854 45),(R u125 (R (R Z3175 u93 93) u109 109) 125),Z521⟩,⟨Z926,Z2140,Z3722,Z926⟩,⟨Z1215,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3935,Z1215⟩⟩,⟨⟨Z244,(R u63 (R u31 Z1572 31) 63),Z2920,Z244⟩,⟨Z565,(R u98 Z1938 98),Z3333,Z565⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3784,(R u82 Z1007 82)⟩,⟨Z1288,(R (R Z2642 u119 119) u123 123),(R (R Z4060 u29 29) u93 93),Z1288⟩⟩,⟨⟨Z343,Z1746,Z2965,Z343⟩,⟨(R Z639 u29 29),Z2014,Z3491,(R Z639 u29 29)⟩,⟨(R u18 Z1081 18),Z2258,Z3833,(R u18 Z1081 18)⟩,⟨(R u31 Z1347 31),Z2682,Z4157,(R u31 Z1347 31)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1424,Z2755,(R u1 Z92 1)⟩,⟨(R u65 Z452 65),(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),(R u65 Z452 65)⟩,⟨(R u80 Z811 80),Z2074,Z3654,(R u80 Z811 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2375,Z3895,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1520,Z2872,(R u1 Z205 1)⟩,⟨Z545,(R u45 Z1867 45),(R (R Z3200 u61 61) u64 64),Z545⟩,⟨Z952,(R u98 Z2152 98),Z3738,Z952⟩,⟨Z1223,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3949,Z1223⟩⟩,⟨⟨(R Z295 u66 66),(R u31 Z1607 31),(R (R Z2934 u59 59) u61 61),(R Z295 u66 66)⟩,⟨(R Z591 u16 16),Z1958,Z3341,(R Z591 u16 16)⟩,⟨Z1023,Z2223,Z3800,Z1023⟩,⟨(R u82 Z1316 82),Z2652,(R (R Z4064 u29 29) u93 93),(R u82 Z1316 82)⟩⟩,⟨⟨Z348,Z1763,Z2971,Z348⟩,⟨Z671,Z2021,Z3543,Z671⟩,⟨(R u82 Z1108 82),(R Z2271 u112 112),Z3841,(R u82 Z1108 82)⟩,⟨Z1369,(R Z2697 u114 114),Z4164,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,Z2763,(R u65 Z126 65)⟩,⟨Z471,(R u98 Z1827 98),Z3117,Z471⟩,⟨(R (R u80 Z825 80) u112 112),Z2093,Z3683,(R (R u80 Z825 80) u112 112)⟩,⟨Z1198,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3914,Z1198⟩⟩,⟨⟨(R u65 Z225 65),Z1541,Z2898,(R u65 Z225 65)⟩,⟨Z551,Z1894,(R Z3229 u128 128),Z551⟩,⟨Z963,Z2166,Z3758,Z963⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),(R (R Z3965 u29 29) u93 93),Z1235⟩⟩,⟨⟨Z309,(R u80 Z1649 80),(R u125 Z2944 125),Z309⟩,⟨Z607,(R (R Z1984 u47 47) u55 55),Z3446,Z607⟩,⟨Z1052,Z2232,Z3808,Z1052⟩,⟨(R u82 Z1325 82),Z2656,Z4109,(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z388 80),(R Z1769 u33 33),(R Z2989 u50 50),(R u80 Z388 80)⟩,⟨Z722,Z2040,Z3579,Z722⟩,⟨(R u82 Z1120 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3860,(R u82 Z1120 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1433,Z2781,(R u65 Z130 65)⟩,⟨(R Z507 u66 66),(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),(R Z507 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2112 u97 97) u109 109),Z3716,(R u82 Z907 82)⟩,⟨Z1211,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R (R Z3924 u29 29) u93 93),Z1211⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u31 Z1560 31) 63),(R (R Z2907 u119 119) u128 128),(R u65 Z233 65)⟩,⟨Z557,(R u34 Z1911 34),Z3323,Z557⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3762,(R u82 Z997 82)⟩,⟨Z1265,Z2624,(R (R Z4050 u29 29) u93 93),Z1265⟩⟩,⟨⟨Z336,(R u98 Z1735 98),(R u125 Z2956 125),Z336⟩,⟨(R u45 Z622 45),(R (R Z2008 u111 111) u119 119),Z3463,(R u45 Z622 45)⟩,⟨(R (R Z1071 u81 81) u93 93),(R u48 Z2242 48),Z3826,(R (R Z1071 u81 81) u93 93)⟩,⟨Z1337,Z2678,Z4119,Z1337⟩⟩,⟨⟨(R u1 Z417 1),Z1789,Z3001,(R u1 Z417 1)⟩,⟨(R u80 Z752 80),Z2053,Z3613,(R u80 Z752 80)⟩,⟨(R Z1152 u55 55),Z2329,Z3868,(R Z1152 u55 55)⟩,⟨Z1402,(R u125 Z2731 125),Z1402,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1418,(R u125 Z2746 125),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),(R Z3017 u114 114),(R u65 Z447 65)⟩,⟨(R u80 Z806 80),Z2064,Z3641,(R u80 Z806 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2339 45),Z3878,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1500,Z2795,(R Z191 u66 66)⟩,⟨Z522,Z1855,Z3177,Z522⟩,⟨Z937,(R u98 Z2145 98),Z3724,Z937⟩,⟨Z1216,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3938,Z1216⟩⟩,⟨⟨Z249,(R u63 (R u31 Z1573 31) 63),Z2922,Z249⟩,⟨(R Z587 u16 16),(R u98 Z1942 98),Z3335,(R Z587 u16 16)⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3787,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),(R (R Z4061 u29 29) u93 93),(R u18 Z1297 18)⟩⟩,⟨⟨Z344,Z1752,Z2966,Z344⟩,⟨Z645,Z2017,Z3495,Z645⟩,⟨(R u18 Z1095 18),Z2259,Z3837,(R u18 Z1095 18)⟩,⟨(R u31 Z1353 31),Z2690,Z4160,(R u31 Z1353 31)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1425,Z2756,(R u1 Z101 1)⟩,⟨Z455,(R u34 Z1815 34),(R (R Z3096 u59 59) u64 64),Z455⟩,⟨(R u80 Z815 80),(R u45 Z2076 45),Z3670,(R u80 Z815 80)⟩,⟨Z1182,(R (R Z2377 u109 109) u112 112),Z3896,Z1182⟩⟩,⟨⟨(R u1 Z207 1),Z1538,(R (R Z2880 u55 55) u64 64),(R u1 Z207 1)⟩,⟨Z546,(R Z1875 u33 33),(R (R Z3201 u61 61) u64 64),Z546⟩,⟨Z960,(R u98 Z2154 98),Z3739,Z960⟩,⟨Z1226,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3950,Z1226⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1632 u16 16) u64 64),(R (R Z2935 u59 59) u61 61),(R Z298 u66 66)⟩,⟨(R u80 Z597 80),(R (R Z1979 u47 47) u55 55),Z3395,(R u80 Z597 80)⟩,⟨Z1027,Z2227,Z3801,Z1027⟩,⟨(R u82 Z1319 82),Z2653,Z4073,(R u82 Z1319 82)⟩⟩,⟨⟨Z349,Z1764,Z2972,Z349⟩,⟨Z677,(R u48 Z2028 48),Z3553,Z677⟩,⟨(R u82 Z1109 82),(R Z2272 u112 112),Z3848,(R u82 Z1109 82)⟩,⟨Z1375,(R Z2699 u114 114),Z4165,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,Z2767,(R u65 Z127 65)⟩,⟨Z472,(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z472⟩,⟨(R (R u80 Z829 80) u112 112),Z2094,Z3684,(R (R u80 Z829 80) u112 112)⟩,⟨Z1201,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3915,Z1201⟩⟩,⟨⟨(R u65 Z226 65),Z1542,Z2901,(R u65 Z226 65)⟩,⟨Z554,(R (R Z1900 u97 97) u109 109),Z3317,Z554⟩,⟨(R Z966 u81 81),(R (R Z2191 u47 47) u59 59),Z3759,(R Z966 u81 81)⟩,⟨(R (R Z1256 u17 17) u29 29),(R (R Z2616 u55 55) u59 59),Z3979,(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z310,(R (R Z1654 u95 95) u128 128),(R u125 Z2945 125),Z310⟩,⟨(R u80 Z610 80),Z1985,Z3449,(R u80 Z610 80)⟩,⟨Z1053,Z2233,Z3809,Z1053⟩,⟨(R u82 Z1328 82),Z2664,Z4110,(R u82 Z1328 82)⟩⟩,⟨⟨(R u80 Z399 80),(R Z1770 u33 33),Z2992,(R u80 Z399 80)⟩,⟨Z724,Z2041,Z3582,Z724⟩,⟨(R u82 Z1121 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3861,(R u82 Z1121 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z146,Z1438,Z2782,Z146⟩,⟨Z512,(R u98 Z1839 98),(R u127 (R u125 Z3151 125) 127),Z512⟩,⟨(R u82 Z910 82),(R (R Z2115 u97 97) u109 109),Z3718,(R u82 Z910 82)⟩,⟨Z1212,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3925,Z1212⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u31 Z1562 31) 63),(R (R Z2909 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z558,(R u34 Z1924 34),Z3325,Z558⟩,⟨(R u82 Z998 82),Z2198,Z3763,(R u82 Z998 82)⟩,⟨Z1277,Z2630,(R (R Z4053 u29 29) u93 93),Z1277⟩⟩,⟨⟨Z340,(R u98 Z1736 98),(R u125 Z2957 125),Z340⟩,⟨(R u45 Z625 45),(R (R Z2009 u111 111) u119 119),Z3467,(R u45 Z625 45)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2252,Z3829,(R (R Z1074 u81 81) u93 93)⟩,⟨Z1341,Z2679,Z4122,Z1341⟩⟩,⟨⟨(R u65 Z434 65),Z1790,Z3003,(R u65 Z434 65)⟩,⟨(R u80 Z755 80),(R Z2059 u112 112),Z3619,(R u80 Z755 80)⟩,⟨Z1156,(R u48 (R u45 Z2330 45) 48),Z3873,Z1156⟩,⟨Z1404,(R u125 Z2735 125),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1421,(R Z2749 u119 119),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z1799,(R (R Z3092 u59 59) u64 64),(R u65 Z449 65)⟩,⟨(R u80 Z808 80),(R u45 Z2065 45),Z3647,(R u80 Z808 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2345 48),Z3879,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1516,(R Z2804 u114 114),Z194⟩,⟨Z541,(R u45 Z1860 45),Z3195,Z541⟩,⟨Z948,(R u98 Z2148 98),Z3733,Z948⟩,⟨Z1217,Z2525,Z3939,Z1217⟩⟩,⟨⟨Z261,(R u31 (R Z1574 u29 29) 31),Z2932,Z261⟩,⟨(R Z588 u16 16),(R u98 Z1943 98),Z3337,(R Z588 u16 16)⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3789,(R u82 Z1010 82)⟩,⟨(R u18 Z1303 18),(R (R Z2646 u119 119) u123 123),(R (R Z4062 u29 29) u93 93),(R u18 Z1303 18)⟩⟩,⟨⟨Z345,Z1753,Z2968,Z345⟩,⟨Z646,(R u48 Z2019 48),Z3496,Z646⟩,⟨(R u82 Z1103 82),Z2265,Z3839,(R u82 Z1103 82)⟩,⟨(R u31 Z1358 31),Z2691,Z4162,(R u31 Z1358 31)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1426,Z2757,(R u65 Z118 65)⟩,⟨Z459,Z1824,Z3111,Z459⟩,⟨(R u80 Z817 80),(R u45 Z2077 45),Z3680,(R u80 Z817 80)⟩,⟨Z1192,(R (R Z2378 u109 109) u112 112),(R (R Z3902 u29 29) u93 93),Z1192⟩⟩,⟨⟨(R u1 Z212 1),Z1539,(R (R Z2883 u55 55) u64 64),(R u1 Z212 1)⟩,⟨Z548,Z1881,(R u125 Z3210 125),Z548⟩,⟨Z961,(R u98 Z2157 98),Z3741,Z961⟩,⟨Z1228,Z2594,Z3959,Z1228⟩⟩,⟨⟨Z300,(R u80 Z1644 80),(R (R Z2938 u59 59) u61 61),Z300⟩,⟨(R u80 Z598 80),(R (R Z1982 u47 47) u55 55),Z3439,(R u80 Z598 80)⟩,⟨Z1039,(R u48 Z2229 48),Z3805,Z1039⟩,⟨(R u82 Z1322 82),Z2654,Z4075,(R u82 Z1322 82)⟩⟩,⟨⟨Z353,Z1765,Z2977,Z353⟩,⟨(R Z694 u16 16),(R u48 Z2029 48),Z3559,(R Z694 u16 16)⟩,⟨(R u82 Z1113 82),(R Z2274 u112 112),Z3854,(R u82 Z1113 82)⟩,⟨Z1381,Z2700,Z4167,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,Z2768,(R u65 Z128 65)⟩,⟨Z492,(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),Z492⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2100,Z3686,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3916,Z1202⟩⟩,⟨⟨(R u65 Z231 65),Z1546,Z2904,(R u65 Z231 65)⟩,⟨Z555,(R (R Z1903 u97 97) u109 109),Z3318,Z555⟩,⟨(R Z967 u81 81),(R (R Z2193 u47 47) u59 59),Z3760,(R Z967 u81 81)⟩,⟨(R (R Z1260 u17 17) u29 29),(R (R Z2619 u55 55) u59 59),(R (R Z4018 u29 29) u93 93),(R (R Z1260 u17 17) u29 29)⟩⟩,⟨⟨Z329,(R u34 Z1719 34),Z2948,Z329⟩,⟨Z615,Z1991,Z3458,Z615⟩,⟨Z1065,(R u48 Z2236 48),Z3813,Z1065⟩,⟨(R u82 Z1329 82),Z2665,Z4112,(R u82 Z1329 82)⟩⟩,⟨⟨Z402,Z1777,Z2994,Z402⟩,⟨(R (R Z746 u16 16) u47 47),Z2043,Z3606,(R (R Z746 u16 16) u47 47)⟩,⟨Z1126,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3863,Z1126⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z158,Z1439,Z2783,Z158⟩,⟨Z519,(R u98 Z1841 98),(R u127 (R u125 Z3152 125) 127),Z519⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2125 34),Z3719,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,Z2488,Z3928,Z1213⟩⟩,⟨⟨(R u65 Z238 65),(R u63 (R u31 Z1563 31) 63),(R (R Z2910 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z560,(R u98 Z1932 98),Z3327,Z560⟩,⟨(R u82 Z999 82),Z2200,Z3764,(R u82 Z999 82)⟩,⟨(R (R Z1286 u81 81) u93 93),Z2636,(R (R Z4054 u29 29) u93 93),(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨Z341,(R u98 Z1739 98),Z2958,Z341⟩,⟨(R u45 Z627 45),(R (R Z2010 u111 111) u119 119),Z3488,(R u45 Z627 45)⟩,⟨(R (R Z1075 u81 81) u93 93),Z2253,Z3830,(R (R Z1075 u81 81) u93 93)⟩,⟨(R u31 Z1342 31),Z2680,Z4153,(R u31 Z1342 31)⟩⟩,⟨⟨(R u65 Z440 65),Z1792,Z3004,(R u65 Z440 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2061 u112 112),Z3620,(R (R Z776 u95 95) u111 111)⟩,⟨Z1161,(R u48 (R u45 Z2331 45) 48),Z3874,Z1161⟩,⟨Z1410,Z2736,Z1410,Z1410⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
