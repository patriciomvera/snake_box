import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107875993) (lf 778303) (lf 90119)) (node (lf 44533509398543) (lf 14832738507) (lf 3490135) (lf 44533509398543)) (node (lf 10671579279) (lf 118761685926086) (lf 126454307012636) (lf 10671579279)) (node (lf 11142112670088899641358) (lf 136904835915977) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 13355901063) (lf 516143) (lf 3522833) (lf 13355901063)) (node (lf 15944596496403) (lf 113813011087502) (lf 3506539) (lf 15944596496403)) (node (lf 1368103) (lf 136903762026649) (lf 136351119769646) (lf 1368103)) (node (lf 7583703081) (lf 16175177933) (lf 7583703081) (lf 7583703081))) (node (node (lf 11476787339) (lf 56630151012359) (lf 3391789) (lf 11476787339)) (node (lf 100615985488019) (lf 14027399313) (lf 3375481) (lf 100615985488019)) (node (lf 7046897705) (lf 14832738461) (lf 136355548954736) (lf 7046897705)) (node (lf 3691405331) (lf 132506990739632) (lf 3691405331) (lf 3691405331))) (node (node (lf 25840603750407) (lf 14027399367) (lf 3522881) (lf 25840603750407)) (node (lf 1269787) (lf 14832804051) (lf 100065222246416) (lf 1269787)) (node (lf 7315234859) (lf 1612345298024710182) (lf 7315234859) (lf 7315234859)) (node (lf 11437260579666835849238) (lf 13872528070710125068344) (lf 11437260579666835849238) (lf 11437260579666835849238)))) (node (node (node (lf 1204363) (lf 136901614182553) (lf 1056881) (lf 1204363)) (node (lf 14027202705) (lf 15906611405) (lf 3490139) (lf 14027202705)) (node (lf 10671562897) (lf 1777753) (lf 100066161770526) (lf 10671562897)) (node (lf 96768768688294) (lf 1080992019110232232) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 40133852274697) (lf 4228243487) (lf 3473695) (lf 40133852274697)) (node (lf 17044108140563) (lf 44535523123217) (lf 3285391) (lf 17044108140563)) (node (lf 100617059377319) (lf 136903761928345) (lf 1687630) (lf 100617059377319)) (node (lf 132503030849709) (lf 1974385) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13624500363) (lf 127008023060679) (lf 3522863) (lf 13624500363)) (node (lf 118208171532423) (lf 5704933395) (lf 3219847) (lf 118208171532423)) (node (lf 12416589993) (lf 6376054863) (lf 12416589993) (lf 12416589993)) (node (lf 1482805) (lf 203417436569682) (lf 1482805) (lf 1482805))) (node (node (lf 113809185431691) (lf 15638077641) (lf 3293509) (lf 113809185431691)) (node (lf 2080595987) (lf 16443449557) (lf 126453501706256) (lf 2080595987)) (node (lf 90673421238059478307651596) (lf 15503769766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101167352037526) (lf 136904835801273) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 3260675) (lf 2617434119)) (node (lf 10134659219) (lf 12322848423588720623630) (lf 3408231) (lf 10134659219)) (node (lf 1286289) (lf 136903762043093) (lf 126454441230366) (lf 1286289)) (node (lf 1450033) (lf 199018853187658) (lf 1450033) (lf 1450033))) (node (node (lf 1812062219) (lf 1441222253663944752) (lf 3195173) (lf 1812062219)) (node (lf 30238247673863) (lf 14027448521) (lf 3482023) (lf 30238247673863)) (node (lf 127005338427527) (lf 1558297153620230170) (lf 2031736) (lf 127005338427527)) (node (lf 132503030800529) (lf 13577380161132188991536) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1171471) (lf 127008023044231) (lf 3424567) (lf 1171471)) (node (lf 7895918115861830975622) (lf 14363033811) (lf 3408255) (lf 7895918115861830975622)) (node (lf 1400875) (lf 1810641) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 8121131093) (lf 16443154611) (lf 16443154611))) (node (node (lf 113810124955787) (lf 1663051) (lf 3408207) (lf 113810124955787)) (node (lf 1286173) (lf 12617996333166656897094) (lf 100065759117336) (lf 1286173)) (node (lf 11879686285) (lf 62129454243881) (lf 11879686285) (lf 11879686285)) (node (lf 3825655849) (lf 136904768684216) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 10134610055) (lf 12685058205) (lf 3482023) (lf 10134610055)) (node (lf 14161207443) (lf 113813078204559) (lf 3342697) (lf 14161207443)) (node (lf 1417385) (lf 136903762043081) (lf 1425454) (lf 1417385)) (node (lf 7583703087) (lf 1941613) (lf 7583703087) (lf 7583703087))) (node (node (lf 5033385995) (lf 1745101) (lf 3211559) (lf 5033385995)) (node (lf 47832447049751) (lf 132505178595473) (lf 3506547) (lf 47832447049751)) (node (lf 1035927981128999046) (lf 1810645) (lf 136353267253326) (lf 1035927981128999046)) (node (lf 1080961228892078224) (lf 132507057856689) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 43432789811215) (lf 1035945575865442438) (lf 3408193) (lf 43432789811215)) (node (lf 10330573028832560988180) (lf 1744981) (lf 3539327) (lf 10330573028832560988180)) (node (lf 96218878664843) (lf 1892455) (lf 96218878664843) (lf 96218878664843)) (node (lf 31339772796967) (lf 16712114357) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 113811198697607) (lf 13691871370) (lf 3359063) (lf 113811198697607)) (node (lf 10551960965571011592206) (lf 119311441748167) (lf 126454038577176) (lf 10551960965571011592206)) (node (lf 26941189349415) (lf 13282196226605859799080) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120639541) (lf 16443613405) (lf 8120639541) (lf 8120639541))))) (node (node (node (node (lf 141838208024582) (lf 136901614297257) (lf 210015311609918) (lf 141838208024582)) (node (lf 10035389090457605750796) (lf 15906480331) (lf 3539287) (lf 10035389090457605750796)) (node (lf 10671546511) (lf 118761685926038) (lf 131951865233436) (lf 10671546511)) (node (lf 11142112669538808283150) (lf 136904835915945) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 13356032135) (lf 516127) (lf 3424537) (lf 13356032135)) (node (lf 46731190542357) (lf 1712209) (lf 3178861) (lf 46731190542357)) (node (lf 56628540153895) (lf 16711885001) (lf 1490998) (lf 56628540153895)) (node (lf 7583703057) (lf 16175177901) (lf 7583703057) (lf 7583703057))) (node (node (lf 13624270987) (lf 12027736546106405347334) (lf 3359023) (lf 13624270987)) (node (lf 118208171532435) (lf 16174948497) (lf 3424633) (lf 118208171532435)) (node (lf 11879653543) (lf 778327) (lf 11879653543) (lf 11879653543)) (node (lf 1378131176279400466) (lf 132506990543024) (lf 1378131176279400466) (lf 1378131176279400466))) (node (node (lf 43432789794823) (lf 14564270279) (lf 3547567) (lf 43432789794823)) (node (lf 2080612379) (lf 16443416787) (lf 1179664) (lf 2080612379)) (node (lf 4094042157) (lf 15571148998) (lf 4094042157) (lf 4094042157)) (node (lf 101717107859607) (lf 13872528070709319761976) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 9799024774) (lf 833265998702641304) (lf 3162371) (lf 9799024774)) (node (lf 1204243) (lf 8707854109071898132620) (lf 3318163) (lf 1204243)) (node (lf 1302681) (lf 48934106505241) (lf 1294366) (lf 1302681)) (node (lf 96768768688270) (lf 1117020816129196200) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 756688309946753158) (lf 4094107697) (lf 3490079) (lf 756688309946753158)) (node (lf 30238247673875) (lf 62127843434513) (lf 3375473) (lf 30238247673875)) (node (lf 127005875314855) (lf 1558297154291384394) (lf 1753174) (lf 127005875314855)) (node (lf 132503030849705) (lf 62129722695761) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 15944059559947) (lf 127008023109831) (lf 3211569) (lf 15944059559947)) (node (lf 118209782210711) (lf 712787) (lf 3416479) (lf 118209782210711)) (node (lf 15637815465) (lf 6376054815) (lf 15637815465) (lf 15637815465)) (node (lf 4094074931) (lf 203417436569650) (lf 4094074931) (lf 4094074931))) (node (node (lf 96217938927759) (lf 15638143177) (lf 3342661) (lf 96217938927759)) (node (lf 2080595979) (lf 16443416725) (lf 131951059927056) (lf 2080595979)) (node (lf 11879686315) (lf 1908841) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 136905574121688) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 4764917767) (lf 4094074909) (lf 3293443) (lf 4764917767)) (node (lf 14161191059) (lf 12322848423588720590862) (lf 3424615) (lf 14161191059)) (node (lf 1253521) (lf 14564384969) (lf 131951999451166) (lf 1253521)) (node (lf 3288719405) (lf 199018853187626) (lf 3288719405) (lf 3288719405))) (node (node (lf 2885804043) (lf 178126521466952) (lf 3260709) (lf 2885804043)) (node (lf 47832447000599) (lf 132505178595529) (lf 3539313) (lf 47832447000599)) (node (lf 127005875298439) (lf 1810525) (lf 117661569302606) (lf 127005875298439)) (node (lf 797232803100295312) (lf 13577380161132188794928) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 43431850270731) (lf 963883583378350214) (lf 3522871) (lf 43431850270731)) (node (lf 7896026202252887867526) (lf 117661972979858) (lf 3441023) (lf 7896026202252887867526)) (node (lf 3154485291) (lf 1777873) (lf 3154485291) (lf 3154485291)) (node (lf 12685090997) (lf 8121131061) (lf 12685090997) (lf 12685090997))) (node (node (lf 113811198697611) (lf 647243) (lf 3440975) (lf 113811198697611)) (node (lf 8117414155484147122316) (lf 12617996333166656897046) (lf 1245208) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 66527500754985) (lf 15906250925) (lf 15906250925)) (node (lf 3825655833) (lf 2007277) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 11208351879) (lf 12684992669) (lf 3514795) (lf 11208351879)) (node (lf 12013756563) (lf 114363102478534) (lf 3391851) (lf 12013756563)) (node (lf 1482921) (lf 136903762043033) (lf 113261375242286) (lf 1482921)) (node (lf 3288702993) (lf 7584194637) (lf 3288702993) (lf 3288702993))) (node (node (lf 5033517067) (lf 14228750536) (lf 3162411) (lf 5033517067)) (node (lf 100615985504407) (lf 16174948557) (lf 3277173) (lf 100615985504407)) (node (lf 1384489) (lf 1810637) (lf 131955757547606) (lf 1384489)) (node (lf 1466419) (lf 132507057660081) (lf 1466419) (lf 1466419))) (node (node (lf 43433863553039) (lf 5973286983) (lf 3440961) (lf 43433863553039)) (node (lf 10330573028832560988168) (lf 6241820755) (lf 83572547584016) (lf 10330573028832560988168)) (node (lf 11544125578) (lf 1612345848116297798) (lf 11544125578) (lf 11544125578)) (node (lf 30239992635415) (lf 136355885252788) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 113811198828687) (lf 1679437) (lf 3408215) (lf 113811198828687)) (node (lf 10551960982613777399830) (lf 119311441748119) (lf 131951596797976) (lf 10551960982613777399830)) (node (lf 26941189316623) (lf 136905372803303) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120639529) (lf 134156258083004) (lf 8120639529) (lf 8120639529))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 8658034801) (lf 1138823)) (node (lf 10035389090457605750792) (lf 14832771277) (lf 3391835) (lf 10035389090457605750792)) (node (lf 87421510402190) (lf 118761685827734) (lf 136349911810076) (lf 87421510402190)) (node (lf 97318524477583) (lf 136905372803273) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 13745036271623) (lf 4228309039) (lf 3408159) (lf 13745036271623)) (node (lf 810733705035423890) (lf 62127843434573) (lf 3244397) (lf 810733705035423890)) (node (lf 56628540203047) (lf 14564270233) (lf 117659958689846) (lf 56628540203047)) (node (lf 91882494582086001678942224) (lf 132507057627309) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 11476885643) (lf 118211393167559) (lf 3457327) (lf 11476885643)) (node (lf 118209782145171) (lf 8855378520966094717072) (lf 3449251) (lf 118209782145171)) (node (lf 12416524455) (lf 778319) (lf 12416524455) (lf 12416524455)) (node (lf 100617462112403) (lf 132506722107568) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 43433863667727) (lf 15638012103) (lf 3178821) (lf 43433863667727)) (node (lf 1946378259) (lf 14295916693) (lf 113259361976336) (lf 1946378259)) (node (lf 7315267629) (lf 15571148966) (lf 7315267629) (lf 7315267629)) (node (lf 101167352135846) (lf 136905641238745) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 2617368583) (lf 1116994424628740264) (lf 3187075) (lf 2617368583)) (node (lf 1812127763) (lf 1695823) (lf 3514795) (lf 1812127763)) (node (lf 1302673) (lf 66526426882073) (lf 113260301500446) (lf 1302673)) (node (lf 96768768655502) (lf 1117024664621220008) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 900812294115631238) (lf 1441222253663977528) (lf 3522847) (lf 900812294115631238)) (node (lf 30238650343447) (lf 14027448525) (lf 3441009) (lf 30238650343447)) (node (lf 100617059360903) (lf 1558297154291384346) (lf 1884262) (lf 100617059360903)) (node (lf 132503030849681) (lf 62129722695729) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 24740957921293) (lf 118211393151111) (lf 3277107) (lf 24740957921293)) (node (lf 118209782145159) (lf 679955) (lf 3359103) (lf 118209782145159)) (node (lf 15637881001) (lf 6375989279) (lf 15637881001) (lf 15637881001)) (node (lf 4094107701) (lf 203416228479026) (lf 4094107701) (lf 4094107701))) (node (node (lf 113811198713999) (lf 15638012041) (lf 3211591) (lf 113811198713999)) (node (lf 85772310036618) (lf 9003002018649834406036) (lf 136349106503696) (lf 85772310036618)) (node (lf 15906218155) (lf 66528037642343) (lf 15906218155) (lf 15906218155)) (node (lf 1515577) (lf 136905574121656) (lf 1515577) (lf 1515577)))) (node (node (node (lf 4765048839) (lf 4094009373) (lf 3350935) (lf 4765048839)) (node (lf 10403111059) (lf 12322848423038629232654) (lf 3457383) (lf 10403111059)) (node (lf 86871888822416) (lf 16711885015) (lf 136350046027806) (lf 86871888822416)) (node (lf 3288719401) (lf 199018852991018) (lf 3288719401) (lf 3288719401))) (node (node (lf 5033287691) (lf 1679561) (lf 3309861) (lf 5033287691)) (node (lf 47832446984211) (lf 16174948559) (lf 3391859) (lf 47832446984211)) (node (lf 819750800968704134) (lf 6241820701) (lf 126457662455886) (lf 819750800968704134)) (node (lf 1080961229026328720) (lf 13577380161131920359472) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 43431850270727) (lf 1035941177416278150) (lf 3277117) (lf 43431850270727)) (node (lf 7896026205551422750854) (lf 14228807826) (lf 3473791) (lf 7896026205551422750854)) (node (lf 3154468875) (lf 14765719760) (lf 3154468875) (lf 3154468875)) (node (lf 16443187381) (lf 1675405039931916340) (lf 16443187381) (lf 16443187381))) (node (node (lf 96217938911367) (lf 5302214667) (lf 3457359) (lf 96217938911367)) (node (lf 1302559) (lf 12617996333166656798742) (lf 113259898847256) (lf 1302559)) (node (lf 15906349229) (lf 66528037642313) (lf 15906349229) (lf 15906349229)) (node (lf 8120639543) (lf 2007261) (lf 8120639543) (lf 8120639543)))) (node (node (node (lf 13355835527) (lf 103915929829532) (lf 3547567) (lf 13355835527)) (node (lf 14161240211) (lf 114363102478478) (lf 3441003) (lf 14161240211)) (node (lf 1482925) (lf 16711885013) (lf 126455514972206) (lf 1482925)) (node (lf 7583703085) (lf 7584194605) (lf 7583703085) (lf 7583703085))) (node (node (lf 13624254603) (lf 1630279) (lf 3244331) (lf 13624254603)) (node (lf 118208171548823) (lf 14027432081) (lf 3309941) (lf 118208171548823)) (node (lf 3825541159) (lf 1810589) (lf 131956831289446) (lf 3825541159)) (node (lf 3691421747) (lf 132506789224625) (lf 3691421747) (lf 3691421747))) (node (node (lf 25840603750411) (lf 7047028807) (lf 3473729) (lf 25840603750411)) (node (lf 12416393367) (lf 7852433491) (lf 86871082516496) (lf 12416393367)) (node (lf 1417261) (lf 1612345848116297766) (lf 1417261) (lf 1417261)) (node (lf 11437260579666835947558) (lf 2039929) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 6420178585566483398790) (lf 7315497035) (lf 3424599) (lf 6420178585566483398790)) (node (lf 10551960982613777399822) (lf 119311441649815) (lf 136349643374616) (lf 10551960982613777399822)) (node (lf 11142112670088899674150) (lf 132506789404873) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8120639513) (lf 1056863) (lf 8120639513) (lf 8120639513))))) (node (node (node (node (lf 1204359) (lf 136901614280857) (lf 1056889) (lf 1204359)) (node (lf 11879456911) (lf 15906513101) (lf 3473755) (lf 11879456911)) (node (lf 1302685) (lf 118211594469526) (lf 95668115193886) (lf 1302685)) (node (lf 792729753094504590) (lf 136905372803241) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 22541666230281) (lf 4228309023) (lf 3440927) (lf 22541666230281)) (node (lf 1237015) (lf 62127843434569) (lf 3342701) (lf 1237015)) (node (lf 10846928735012546469894) (lf 16711884953) (lf 136351656640566) (lf 10846928735012546469894)) (node (lf 97318524526737) (lf 131957301805228) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13624369291) (lf 127007486189767) (lf 3506479) (lf 13624369291)) (node (lf 100615985488007) (lf 1728595) (lf 3187075) (lf 100615985488007)) (node (lf 15637749927) (lf 778271) (lf 15637749927) (lf 15637749927)) (node (lf 12081062034) (lf 1085497268139327664) (lf 12081062034) (lf 12081062034))) (node (node (lf 96216999387275) (lf 14564335817) (lf 3227973) (lf 96216999387275)) (node (lf 1946378251) (lf 14832836821) (lf 117657408552976) (lf 1946378251)) (node (lf 7315365933) (lf 127558852591782) (lf 7315365933) (lf 7315365933)) (node (lf 101167352135830) (lf 136905641238713) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 4764852231) (lf 1116994424494424216) (lf 3195139) (lf 4764852231)) (node (lf 3422740499) (lf 12322848423588720623686) (lf 3359079) (lf 3422740499)) (node (lf 1286297) (lf 14564384981) (lf 117658348077086) (lf 1286297)) (node (lf 96218677297294) (lf 7315480619) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1138699) (lf 1441222253663977520) (lf 3178789) (lf 1138699)) (node (lf 47830836387863) (lf 132505178595533) (lf 3457393) (lf 47830836387863)) (node (lf 127005875364007) (lf 1558297154291318810) (lf 1966192) (lf 127005875364007)) (node (lf 132503030833297) (lf 62129722499121) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112711552966797) (lf 127007486173319) (lf 3359031) (lf 112711552966797)) (node (lf 6715326495144419672198) (lf 118211795902611) (lf 3383707) (lf 6715326495144419672198)) (node (lf 15637749897) (lf 1810649) (lf 15637749897) (lf 15637749897)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771))) (node (node (lf 96217938911371) (lf 8560262142083443769480) (lf 3359055) (lf 96217938911371)) (node (lf 86871821664394) (lf 1761367) (lf 86871619387416) (lf 86871821664394)) (node (lf 12685025453) (lf 62129454243913) (lf 12685025453) (lf 12685025453)) (node (lf 3825655861) (lf 136905573990584) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 13355786375) (lf 1423171020843745308) (lf 3449251) (lf 13355786375)) (node (lf 12013723795) (lf 114912858267791) (lf 3506535) (lf 12013723795)) (node (lf 160532187676712) (lf 14564384921) (lf 100067235512366) (lf 160532187676712)) (node (lf 3288719377) (lf 199018181902378) (lf 3288719377) (lf 3288719377))) (node (node (lf 2885902347) (lf 1745097) (lf 3326245) (lf 2885902347)) (node (lf 30238650327047) (lf 14027448465) (lf 3424627) (lf 30238650327047)) (node (lf 1035923583082487942) (lf 6241755165) (lf 131955220676686) (lf 1035923583082487942)) (node (lf 1080961229026295952) (lf 132507057856721) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 25840603766799) (lf 1035945575462789254) (lf 3375425) (lf 25840603766799)) (node (lf 48932092846103) (lf 14363025554) (lf 3506559) (lf 48932092846103)) (node (lf 1342097980676988938) (lf 843875) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1499191) (lf 16712114389) (lf 1499191) (lf 1499191))) (node (node (lf 113810124955783) (lf 113813212455051) (lf 3490127) (lf 113810124955783)) (node (lf 17044242358287) (lf 12617996332616565440534) (lf 117657945423896) (lf 17044242358287)) (node (lf 1433647) (lf 66528037642281) (lf 1433647) (lf 1433647)) (node (lf 66524279136281) (lf 1941725) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208417415) (lf 516151) (lf 3383707) (lf 11208417415)) (node (lf 14161436819) (lf 114363102445710) (lf 3457387) (lf 14161436819)) (node (lf 12081004712) (lf 14564368537) (lf 131953073193006) (lf 12081004712)) (node (lf 3288670225) (lf 1639371844329504812) (lf 3288670225) (lf 3288670225))) (node (node (lf 10403045515) (lf 56630687948871) (lf 3309867) (lf 10403045515)) (node (lf 100615582834823) (lf 16174948553) (lf 3252619) (lf 100615582834823)) (node (lf 7046832169) (lf 14832803997) (lf 136354877866086) (lf 7046832169)) (node (lf 3557187603) (lf 132506990739664) (lf 3557187603) (lf 3557187603))) (node (node (lf 43432789794827) (lf 7047094345) (lf 3506497) (lf 43432789794827)) (node (lf 7969822186296669536392) (lf 14564368595) (lf 95667175669776) (lf 7969822186296669536392)) (node (lf 4094009387) (lf 1612345848116068390) (lf 4094009387) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 13872528070710125199416) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 7600842263877932630150) (lf 14027432139) (lf 3473751) (lf 7600842263877932630150)) (node (lf 10551960982613777367054) (lf 118211661586583) (lf 1277980) (lf 10551960982613777367054)) (node (lf 11142112670088899674126) (lf 132506789404841) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 136901614297269) (lf 1056831) (lf 136901614297269) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137e0d1819909bd 0xa722a1c2670475 0x123a2a2c2a104c2 0x133c22b448f899e) (w 0x118620e84608a8f 0x10ac118841b08bd 0x152626284c288bf 0x8c41ef854b88b6)) (q (w 0x130c26284ac8a9b 0x130e0d18230895b 0x145a221c4cf0885 0x100a28bc221043e) (w 0x130220fc41f099a 0x122c21a454f891e 0x1546119811708d2 0xd8424ac4190929))) (q (q (w 0x15560a3838c8aa7 0x150a2abc019053d 0x156e14f855984fe 0x5f22aec41d0859) (w 0x664118455f824a 0x158e26b84028ac3 0x10b4201841d09b1 0x11142588428885b)) (q (w 0x159e11e829e8acb 0xa822b4c21f0a45 0x88428c455b8ab6 0x15b615b829e8ad7) (w 0x8ea2b7c0cb0209 0x15c61308255055e 0xd922b9c37b0781 0x12c423a4575825e)))) (q (q (q (w 0x15de246847688eb 0xa6a20bc41708a1 0x134c20144518496 0xcec19c823a89a7) (w 0x15ee20c84448af3 0x8ea2bec45d0302 0x133c227457f855a 0x16060f08457089f)) (q (w 0x109c23ec4c508f9 0x11e22c2c2f50b07 0x161e2608479899e 0x100c22284b109a9) (w 0x107422445898302 0x112623e8472883b 0x10aa2c5c12f03d5 0xc6c1f7442b8836))) (q (q (w 0x163603d818a8637 0x105608b8415086d 0x41221bc06f0209 0x133c237458f80f6) (w 0x133e265848488df 0xaec1aa459188f6 0xf5c1c285790476 0x16561f783f10b27)) (q (w 0x10a22cbc2930a19 0x125423f459988ea 0x11dc07f85968b37 0x111c20c841b0852) (w 0x10c03e441b888a 0x11ca222c29f0536 0xd0c2874447898a 0x4bc1b34477868e))))) (q (q (q (q (w 0x165e097818e86cf 0xa7c14e82570092 0x151c266459d80e6 0x141a266c403045e) (w 0x3fa283c2230442 0x3fa22fc22308be 0x151e11481810aca 0x15961a0821b01e5)) (q (w 0xe2a2cfc2cf0605 0x16861e183c104d2 0x135a2d1c1d1038d 0x10b407f44d7891a) (w 0x169e20c84ae8b4b 0x8c22d4c1970461 0x10041fe81970afa 0x16ae26284b68afb))) (q (q (w 0x102a2d6c4c107c5 0xc21785af898e 0x54c0aa85b1822e 0xf461e883e082ab) (w 0xa25ac4cb0969 0x95a205c40d0816 0x8414f440d84c2 0xa84206829c8b67)) (q (w 0x16d60b5815a881b 0x16de0f981f509f9 0x4122dcc2b30475 0xdb41f145bb814e) (w 0x12bc20c845c8b7b 0xba617483da8833 0x62a22ec4b1093d 0x132c24d449f8286)))) (q (q (q (w 0xeee1dd83a68937 0xe4425b84c50939 0xdf41df44af8792 0x12de15a83548963) (w 0x130e20083fd0985 0x13ae28f819709d5 0x13aa28fc1770332 0xff42de44df89be)) (q (w 0x914187823a89d7 0xc122dec3070606 0x124a2dfc313048a 0x5140f345c1898a) (w 0x92c15045c3826e 0x171e01f829c8b8b 0xa722e4c2e70475 0x4740dc45cb80f6))) (q (q (w 0xf0c0a5838a8b9b 0xc4c11d45cf877e 0x93418345d1861e 0xc8e191823a8ba7) (w 0xc122eac119041d 0x4640da45d78ba2 0x52410541b5836e 0x17661e783ea836f)) (q (w 0x176e0f6836b07e1 0xfac1f7814d0711 0xe5622e83948bbb 0xa822efc2b10afd) (w 0x170c0f545e180f6 0xc2d784648b87 0x28401480250466 0x9606c80db0146)))))) (q (q (q (q (q (w 0x8ea014c3450a71 0xd1427a40a1857e 0xd141a185328147 0x36e1a1852a81b3) (w 0xfba232c26304a5 0x3ea27ac3eb029a 0x1092299c34b015e 0xc5418144258996)) (q (w 0x16be1bd83c48a73 0x8ea212c4250909 0xf1218fc325063e 0x8c41f1819106d6) (w 0xc74191432583fa 0x28615d80a08647 0x63a242c24b060d 0x6c222449f893e))) (q (q (w 0x11c2e345e3853e 0xbcc2c180fe8b8f 0x16162c280fa8bcb 0x179e095837f06c9) (w 0x12022f4c143026d 0xbd426bc40309ae 0x134626884028bd7 0xfaa235c46b0465)) (q (w 0x123424045ed876e 0x2e411385ea8903 0x17be08580d28bd7 0x1364229c46308a5) (w 0x1f22f8c40303be 0x84181407d8226 0x7414d45f38602 0x95418045f5853a)))) (q (q (q (w 0x17d412b45f78be6 0xc542ee45f58536 0x17ee18a83548bf3 0x7940f3801f026d) (w 0x17fe05c80fa8bfb 0xd52300c2e30bb9 0xdb41ad46038bda 0x181e04c81e68c0b)) (q (w 0xe0c1b2814507e1 0x182e09583648c13 0x119c119460d8706 0xd94011825288cf) (w 0x93c1b4460f86c6 0xd8c2aa83688c23 0x184e1bd83ea8aab 0x17da119c4690465))) (q (q (w 0x12342444469862a 0x77e05c81de8913 0x124a246c30f0bed 0x8fc1474447888e) (w 0x185612583008927 0x3f230bc37b077d 0x8f4149461980b2 0x18760f982308c37)) (q (w 0x17fa027c04f0ac9 0x104c0014565844e 0x103e20780028827 0x45a001c4110005) (w 0x10c408b4411885e 0x10c62198116885f 0x5a208bc435022d 0x136420141698882))))) (q (q (q (q (w 0x100e26a84028867 0x108a0b4c4cb02d1 0x118c2104423898a 0x10d6263843a8843) (w 0x10ba207c4c9081d 0x12fc233442f8992 0xe25480028877 0x104a218c4a90861)) (q (w 0x122c11944138916 0xa1e14383ba8467 0x16721ddc34b0ac9 0xd2c2f54441800a) (w 0x119e139849288c7 0x170a245c4cf08e1 0x115a249c0070132 0x161c17944a9883e))) (q (q (w 0x112414a44bf87c2 0x131e1d085ce898b 0xa6c264c04304f1 0x43428344cb853e) (w 0x13660d183b289ab 0xf8a283c4a90461 0xdac2a5c2310a96 0x15961e183bf0322)) (q (w 0x3b2216c42d01f5 0x16ac2394587800e 0xa4a2f5c3c90b3b 0xcaa2ffc0550482) (w 0x2cc25f448b8916 0xcac2448496897f 0x187e139823f06b6 0x10c0028257053d)))) (q (q (q (w 0x17d4311c2790c43 0x189e05383048c4b 0x12fa314c01b0015 0x117423f41f783ee) (w 0x8fc1ab82f10722 0xed225fc2cb04e6 0x146a20cc2310832 0x27c249451b868a)) (q (w 0x18ae00e83068927 0x8ea316c36b077d 0x129a19fc33f0682 0x26416a4341882a) (w 0xd8a253c3050602 0x9241b1437d86fa 0x99413083be8c5f 0xf0c13483c08c63))) (q (q (w 0x18d611e83048c67 0xd9231bc4150931 0xd6a31cc36904ca 0x944182462d8c5a) (w 0x18f622b82308c77 0xbc231fc09b03cd 0x9842534641847e 0x9242534643846e)) (q (w 0x16641484249846e 0x19161e783ec8b33 0x4d2323c0c90609 0x19261b283630046) (w 0x7ac0f481cf038d 0x193606381330c97 0x41418280510c35 0x156616f85588c37))))))) (q (q (q (q (q (q (w 0x8ea327c3850475 0xd8a328c3190622 0xe0431746538702 0xd8c131860e8c5f) (w 0xca4190823a8cab 0xb9c14285428643 0xf640ff83ec850b 0x104421a81568653)) (q (w 0x134c2d583c8886b 0x117e02c845e8a87 0x17ea32bc20307e1 0x190232cc27f0502) (w 0x135e26b86418596 0xd6a32dc0ad01f5 0x92c1b1465d892a 0xa6c13185f48cbf))) (q (q (w 0x198e1ab835a8cc3 0x6960d2842f0895 0x112e12685570609 0x155e11b83d70bb9) (w 0x37a332c3d70475 0x5e12b8021002e 0x199e11b8245094d 0x48e1b9812306b9)) (q (w 0x1722334c0b901fd 0x31418145c98502 0x16e615785b88cd7 0xa7a336c1490789) (w 0x132612584510992 0x70a337c2450995 0x97c1ad41c3889a 0x1136099861084bf)))) (q (q (q (w 0x1852308c2df05a9 0x19c612583050132 0x19ce1b1826b0aa9 0xe0e1c1820907e1) (w 0x4d2329c2470ca5 0xb2c17941438286 0x19de16582f08ceb 0x179605782cb0bc9)) (q (w 0x19e6195859105ed 0x19ee11a82630995 0xefa33ec3d907dd 0xc8a144c23b0512) (w 0xf941df467f855a 0x7c04c800a8d03 0x1a1612683048d07 0xd52343c1fd0a4d))) (q (q (w 0x6140a14689867e 0x6a40c541438036 0x1a3603982a08d17 0x1a3e24f8139031d) (w 0x16d60c685b5031d 0xa7a348c15b0311 0x11e42d6469380f6 0x16b613f827888f3)) (q (w 0x131611f84c50c81 0x1646198859105e1 0x152e0cc836d0a95 0xdb41f1854f06bd) (w 0x5bc1e1454f83fa 0x1a5e1a380fc8d2b 0x1254316469981c6 0xc0434183048c5b))))) (q (q (q (q (w 0x4640d485a08d07 0x1a761de818a8d37 0xc122c0c5810461 0x25c005469f8c22) (w 0x4e408c815a8d43 0x1a3c02285b50d1e 0x16b62d6829e8d47 0x156418246a58bc2)) (q (w 0x98c12a4559853e 0x1aa618383030d4f 0x7a2355c15f0b61 0x92c2f046ad825e) (w 0x62c0a280490272 0x1a3a357c07b031a 0xa7c14e824b0092 0x16060f985808d63))) (q (q (w 0xd8c1b481470269 0x173c141829c826b 0xb7c18245718ae2 0xda2359c24d0ba6) (w 0x92c09a46b58496 0x5140e381e6826b 0x1ade32581370236 0x187235cc41d02f9)) (q (w 0x1564242461d8332 0x156a242c24b0b8a 0xc1217cc2df05f2 0x15661df863104d6) (w 0x1aee13582650609 0xd841cb849b0921 0x13d40e9820a8923 0x7435346bd87de)))) (q (q (q (w 0x18d2353c3070606 0x741b446bf8612 0x30400546c18036 0x1b1608286c3818e) (w 0x7a40f280c70d41 0x1b261bd83648d8f 0x9e2123c2470af1 0xe740b446cb8502)) (q (w 0x5a610a8153009a 0x95a366c26504ad 0x1342d846cf84c6 0xe141df404b8096) (w 0x16c03284dc809b 0x143402b84e48da3 0x8fc14946d18da2 0x1b5615583b48da7))) (q (q (w 0xbca36bc0650b49 0x104c21f46d98172 0xfc31446db82ae 0x148a314c18b0312) (w 0xb5236ec50b044e 0x88c28546df85c2 0x94a371c10b0dc3 0x8f41b442538c72)) (q (w 0x1b9e2a984868dcb 0x83a374c3a30d35 0xc3c2b846eb862a 0x14c42a7852f0b7a) (w 0x13cc296811f03fe 0x51409086e307fe 0x4bc12a823d0612 0xc0c131809b03d6)))))) (q (q (q (q (q (w 0x98e065809d060e 0x1b8c131811d0dd5 0xc0c04d81eb028a 0x15ac065800b013a) (w 0x153e097807e84c7 0xb52080c10104c5 0x241828255046e 0x32c2b5812f0d52)) (q (w 0x2435486110202 0x15ac09780cb0202 0x83c30085de84c7 0xad418181b9023a) (w 0x1514314808906a6 0x15ac09782630b8e 0x11c02280090dc6 0x5140658101007e))) (q (q (w 0x98c0c7856a84c7 0xfe080803f008a 0xd54080c3f507d5 0xc1412a86430d76) (w 0x1b8c10786eb04c7 0x1a9c04f81eb028a 0x32c037800b00f6 0xe2a2b8c03f0ade)) (q (w 0x2841e245bd8d76 0x17fc013804a8c03 0x10842378083010a 0xdb41da84b30956) (w 0x180429782ab0346 0x7240ff85310b7a 0x14420083ff0ae2 0x14a437184f30116)))) (q (q (q (w 0x14b427f806b09c6 0x7ac0c28145059e 0x2c03d86a7013e 0xfc2b780cb00de) (w 0xf8c1b58364804f 0xaac14984730a92 0x138c294840107fe 0x1802025c5310612)) (q (w 0xc3c1078149029a 0x20c025852e8107 0xc0c183823d062a 0x4bc0f581cf013e) (w 0x32c02886e303da 0x12e2b7806b00f6 0x2c0258107004d 0x15ac01f856f00de))) (q (q (w 0x4b403a85b4804f 0x9e01380050ad6 0xa3a012c0b10049 0x9c2b4403f84e6) (w 0x12e27a820a804f 0x412041c12d03d5 0x122c14a407f80fe 0x4c40c640858802)) (q (w 0xb0411d408b8d82 0x7c0c64145857a 0xdb41d8401f8032 0xbc4224828e857b) (w 0xb060508354851f 0xd6a167c273065d 0x1c12a432f888e 0xe321d8c2d5094e))))) (q (q (q (q (w 0x10861f4814d04d6 0x132a0fbc30d03ed 0x11262fa82570502 0x11be1ab85530805) (w 0x13ca239c2cb0cf1 0xe32245c531061a 0x27c0e344b384d2 0x9a434e83888aa7)) (q (w 0x8dc11c82c48ae3 0xb2c2f584668b7b 0x7922f5c3570802 0x31400545ff83a2) (w 0xc0413285f68c03 0x1a9e02081888d3b 0x7a40f28097038d 0xce41d383fa812f))) (q (q (w 0x1cc35843a78472 0x1a9e353818c8d63 0x1aee15a82c30da1 0x6322cdc59b06b9) (w 0xa7a371c14b028e 0x15122b8c6cd0ae2 0xcc2375c23504f2 0x100413983570dce)) (q (w 0xa1e0b982868dcf 0x13236fc09d0dbd 0xd2c36c404d8566 0x19d61a186748567) (w 0x119a041c0cd0105 0xd3430c4467868a 0x190e13386428c33 0x19ea320c3450c81)))) (q (q (q (w 0xd2c334426784ce 0x1936003864c8697 0x1aba26bc34509ad 0x143584669800a) (w 0x187610f861c8cf7 0x19e22c8c3430b21 0xd1c2f246798686 0x160610f85808bcb)) (q (w 0x152a147c349051d 0xd2430f454b8442 0x159620385648c3f 0x19da192c4070649) (w 0xc6433346778686 0xd2e113834a8633 0x131230ec4090c39 0x1ec35244c58692))) (q (q (w 0x11ce1a184728d4b 0x152a25fc349097d 0x127c2b8454b8812 0x18ae00c862a8ae3) (w 0x16ea357c12d0c95 0xd5c1ae45bb80a2 0x161e00285868d63 0x56a2a8c39b0aa1)) (q (w 0x5b60c486a702da 0x1b6602881210319 0x4da262c2730989 0xc12376c1c7000e) (w 0x4a42d046ef84aa 0x1bac12b46f1825e 0x18a2379c6a50dd7 0x18e41c646f5808a)))))))) (q (q (q (q (q (q (q (w 0x11e417a438d86ca 0x10041ff823f06da 0xb84162835488f3 0x49a162c2370472) (w 0x1cc00546f78872 0x7140f246f980f2 0x94e12983688df7 0x6e231fc0c10c7d)) (q (w 0x30408246fd8c1a 0x94c1de85ca8dff 0x9cc1cb470186ca 0x1c1601381e68e07) (w 0xf0a383c2e30605 0x9cc2cc416d82da 0x4bc1c640f981f2 0x115621884548b33))) (q (q (w 0x7a21efc36d07bd 0xc3433a47098042 0x20e04186008e17 0x187a300c42f0ded) (w 0x3140f3461f8596 0x104024829c8def 0x1c3606586ac8083 0x6342da80490e01)) (q (w 0x4bc129807b0b2e 0x15dc14a47018c9a 0x40c182470f8ac6 0x1c461228313053e) (w 0x187a389c05b0a51 0xdec324461f86ae 0x14b4262852a8e2b 0x2e405684f6898b)))) (q (q (q (w 0x1c5e0ad818a89ef 0x143200dc0050036 0x13fa286c345068e 0x2bc295471981c6) (w 0x149238dc4f30a16 0x13de27b84f1015e 0x2b402b81250a8d 0x13cc271852d0a16)) (q (w 0x151e35c84328a4b 0x1ae629381250a7d 0x152a38ec0b903c1 0x664117454b83fa) (w 0x1c8603280fe8e3f 0x1502391c2290a15 0x141a2a0c409080e 0x4742ea450783ea))) (q (q (w 0x1c9602b850e8bab 0xe32393c37508d5 0xe4a371c3650dc6 0x1cc0c5439388ba) (w 0x1cae36082528e53 0xfba03cc0790b69 0xb0c1e1472d864e 0x1cc619984b68e5f)) (q (w 0x1b52399c0e10b1d 0x1440c647358346 0x14409081868e6f 0xf5616e83d48e73) (w 0xd741b0825d06f1 0x1cee1eb85b886c3 0xf561e583d50799 0x104e030805d0825))))) (q (q (q (q (w 0xf12287c4f70a1d 0xe94327473d856a 0x1a821d2c3c3078a 0x1ab40f286a7003e) (w 0xd5c1e6401f825e 0x193e353869083cb 0xf641c4826b07dd 0x53430546918652)) (q (w 0x182e090835e829b 0xd821a0c341073d 0x25a39fc4150932 0x63428c47418252) (w 0x144090817b0e87 0x67c118417b8322 0x85e22a82168e8b 0x5d60ba816f0ae5))) (q (q (w 0x1692136c26d0059 0x1a1c278445580b2 0x2cc27744f18b6e 0x1c82277c2ef09ee) (w 0x66426645b7815e 0x162609285888d0f 0x1382121c46d0485 0x25a236c4ed03ea)) (q (w 0x7b40f4412b8256 0x13860c082310242 0x1a62390c37b07e1 0x12a42b047478856) (w 0x1400380ee8ac3 0x1d261eb83ee81df 0x141a3a5c00504a9 0x85a3a6c4070332)))) (q (q (q (w 0x1024343416782ce 0x86610c811e8d0f 0x484372474f8436 0x1d461d086168dcb) (w 0x1ac23a9c16b023d 0xf7c2984755824a 0x142a3abc52d0a5e 0x13fa3acc52900ca)) (q (w 0x7fc33e475b8d32 0x1d7602b84e28cfb 0x1d7e39186d70a51 0x7a418380230d51) (w 0x78c17f83688ec3 0x1d763ae80fe8ec7 0x132422882830785 0x19cc12485548ecb))) (q (q (w 0x4cc00546738496 0x46c09541338c96 0x185417184a68257 0x92c18247678496) (w 0x1dae125855a8ed3 0x1c1e174870707b5 0x11922f1c5e30d69 0x4da232c02105fa)) (q (w 0x1bb404b41378046 0xb9406f46ed8bfa 0x121603884848edb 0x4cc338809d00fd) (w 0x1fe06583030c9a 0x1c12099c0710209 0x75c27746718196 0x1b4e1a486d289df)))))) (q (q (q (q (q (w 0x1cd201fc345007d 0x89c32d47058812 0xaf620282bc8cb7 0xb12202c2210b51) (w 0xd242db42c585be 0x162611285888693 0x141a2d4c2250e99 0xd3436b4507843e)) (q (w 0x16de1a2870e869b 0x77a36bc2270e39 0xd1416741df844e 0xb3e1148348844f) (w 0xd321a4c4070a0d 0x7434f434d8452 0x154c3b045078c56 0xc3426d455383ce))) (q (q (w 0x122c295430d89da 0x136e02b86988917 0x70a315c2ab0da5 0x51c32740038006) (w 0x3e607180f88387 0x10d2313c23d0c4d 0x46c3a0403b8076 0x13fc07c85288d33)) (q (w 0x92c15a85e281f3 0x13fc26d84e28bc7 0x1240c544db8a16 0x1b4e09486a68d3f) (w 0x1c3e0f5809f0c95 0x101238ec0c10b1d 0x1bba254c2210952 0x1bbe16a823705be)))) (q (q (q (w 0x1aa20f2c2cb03c9 0x7ec3a246ef8dde 0x1d06263823a8e6b 0x173a369c1ab0da5) (w 0x132c14d82350506 0x8e415787408b9f 0x6ac09481888e8b 0x181e04f86068e9b)) (q (w 0x1c0a3b0c3570a59 0x41c076476f86ae 0x16b62d682a08ee3 0x14076810701dd) (w 0x1dc36240ef800e 0x3bc002847701b2 0x1e609680788d8b 0x1acc00382d50ba5))) (q (q (w 0x4b636280cd0a1a 0x3be36280ef0add 0x141a29ac3450a69 0x1b1406680ef000e) (w 0xd1429b40ef825a 0xd1e1a3850a825b 0x138a283c57906a9 0xd4c18245378986)) (q (w 0xae015826e8ba7 0x141a137c3130ccd 0x1ace18a85570bbe 0x14bc28c854b09e5) (w 0xc0c18485310a5a 0x32c38e84930216 0x1c5a2a5c34701b6 0x43409485d50372))))) (q (q (q (q (w 0x170c0f5831700f6 0x27404d863f0606 0x32c077800b0a96 0x9bc359834701b6) (w 0xb8c1fd426f81b6 0x6e40b782d502e6 0xd4c1a886290606 0x1adc08685cb093e)) (q (w 0x1c42b78047008a 0x36c065826f0012 0x13aa137c34701de 0x123c1b6835f0d7e) (w 0xd4622d854908ae 0xd44014831504c5 0x48429a80d90a6e 0x181c0f5810d03da))) (q (q (w 0x32c35486ef013e 0xd1c13780d9025a 0xc4c3a0426381de 0xad418a826f861e) (w 0xd44333850686a3 0xd7e23b8263056a 0x14de15a83510a0d 0x36c1af80cb0b7e)) (q (w 0x152e06c835f84c6 0x14a22dfc35f0a19 0x9bc1aa45c3868a 0x9be2a582630bf6) (w 0x15662bc83f70ab1 0x98c2df80cb04de 0x32c2e9426f8a96 0x9bc15f82550b7e)))) (q (q (q (w 0x3bc131835f0a96 0x92c34186b484c7 0x6cc2ea860684df 0x2c2f180c1060e) (w 0x179c0978765010e 0xc5c18985550d6a 0xa7c021826f062a 0x98c07784510496)) (q (w 0x54c08b435f81b6 0x5f41e883d30466 0xdd41bb83e10802 0x146c09683fd07c6) (w 0x15d41b284df0242 0x110c2a483e306d6 0x98c1fe845708b6 0xd161a284e48a37))) (q (q (w 0x7f41a2851b0985 0x174408680a304f6 0x4b41aa8309062e 0x36c2fd80290a1a) (w 0x153c0f544e586be 0xb542b78009013e 0xd3c18186df05c2 0x32c13180ef021a)) (q (w 0x139406d835f0a1a 0x7f41d08564813f 0xd7c20080290146 0x1744184810b0bf6) (w 0x156404f80db06aa 0x27e04f80db0196 0x27e04f835f0a19 0x3be04f82b50a19))))))) (q (q (q (q (q (q (w 0x1854339876307dd 0x17443b3830506bf 0xab413180ef0496 0x3be23b809f0a1a) (w 0x15f223bc353013d 0x184c29881fd0e26 0xb5416282e30a32 0x484097807f0012)) (q (w 0xd1408580a30e1e 0x98c23b8303021a 0x175a03fc0ef0196 0x32c03f82ad0496) (w 0x1fe077809f04c6 0x36a04fc14d0255 0x50c1e1407f80fe 0x1ad43b584c90506))) (q (q (w 0x143a051c67308a2 0x9dc13740ef89de 0x15e2095c4510992 0x4012414d848a) (w 0x1fc08584f08003 0x5a408b4025868e 0xddc1e883d30466 0x1404274851d06ea)) (q (w 0x15241f084eb07c6 0x137c118845908b6 0x163a0b4c40107fa 0x1a4c12682fd0d46) (w 0x98e1a3807f00f6 0x2ac0de837102a9 0x16040be81dd06ba 0x14fc35c800106ae)))) (q (q (q (w 0x149c27e850509da 0x110c227848f0846 0x115c22d81690a42 0x14bc13184df0462) (w 0x28c13d853709e2 0xc3c2e88107021a 0xff42838309062e 0x170c1a3807f0802)) (q (w 0x1413c400181b6 0x115c24786628147 0x18c409684c306da 0x9242538535047a) (w 0x364189823707ee 0xd1c1aa810d068a 0x3641898029004a 0x41a387110002))) (q (q (w 0x934323400181b6 0x9940804025868e 0x36419c8579094e 0x1952014c001069e) (w 0x17ec06c40ab86f6 0x141a014c0010052 0x41a780290632 0x36a014c3430a56)) (q (w 0x600080290bf6 0xd1a014c1f309e5 0x17b41fd40d98216 0x170c15a852e825b) (w 0xdb429841698002 0x138a126c52d02d2 0xff412684190346 0x170c15b82a30802))))) (q (q (q (q (w 0xad433981690002 0x1fc06c84f10b86 0x106206cc0db0002 0x19a41b581ed0322) (w 0x1d9c09a836307de 0x10041fe824b04de 0x94151834700fe 0x36418a85c30002)) (q (w 0xc542ef855702d2 0x36400085c3056a 0x9613c82a08003 0x61a180010a55) (w 0x41203fc2610601 0x64182407780ee 0x7cc22f401d803a 0x13cc27181a3015a))) (q (q (w 0x366000810f0222 0x15bc182801d04a9 0x1094113401d8196 0x5a61c3865681b7) (w 0xc12126c36d0e09 0x7406580ed0e96 0x3b62788230803b 0x123212ac0010999)) (q (w 0x88438f426185c2 0x406d80fc84c7 0x944098836881b7 0x4c6000856081fb) (w 0xec2128c05909c5 0x1ce2130c5f704c2 0x8c407f81e10322 0x4230855d08a6)))) (q (q (q (w 0x3ee00080fa84df 0xbc207fc00101fd 0x4196427b8002 0xbc6000832a85c3) (w 0xbda17ac00105e9 0x417942f78002 0xcae000833085e7 0xa4a148c0010521)) (q (w 0x414a42938002 0xcb6000841a852b 0x17c2198c0010b49 0x420f43438002) (w 0xd1e0008432868b 0x13421a7c00109a5 0x42b143758002 0xf46000840286ef))) (q (q (w 0x10b20fbc00103ed 0x430d43e18002 0x1006000846e87fb 0x196a201c0010a85) (w 0x429244198002 0xd2600083488837 0x162220fc0010a8d 0x422a44238002)) (q (w 0x10b600085a8884b 0x3e2219c0010d0d 0x43ae40f98002 0x113e000875e8887) (w 0x1612228c0010951 0x1d1c1bb40018002 0x17d4141862288ab 0x222cc2b50786)))))) (q (q (q (q (q (w 0x1422000c3ff015e 0x148a077c4f701de 0x8c384441b8836 0x8fc197829488b7) (w 0x14a412880f8865f 0x6dc1e340f98a16 0x17d400286ca836f 0x160c17b44498892)) (q (w 0x31c12c802a88bf 0x1c6407d402b8196 0x96639284e681f7 0xa4a237c05901fd) (w 0x75410544778c4e 0x123615d875083ab 0x7b40c8801f0a31 0x123e1178263045a))) (q (q (w 0xfba254c16b0df9 0x165a261c1ff0bfe 0x12a609786a70952 0x1bda264c069053d) (w 0x3142cf44cd838a 0x134e066868489a3 0x1a62149c0650525 0x2406844df8292)) (q (w 0x4f435544e5800a 0x5fc04680370022 0x107407f86970302 0x1a52008c1cd0aba) (w 0xf5c309408d8746 0x185c0b985ae827b 0x1c24986a889cf 0x8c4008822e89d7)))) (q (q (q (w 0x1074270401188c2 0x2437a422f88c2 0x13b6230834689c3 0xda2219c2210865) (w 0xad427344ef825e 0xcec337857889ef 0x2a27ec2b5096e 0xa7c14d80438086)) (q (w 0xc0418280990896 0x177c1aa814d0bbe 0x1af408e83a6829b 0x37427a835f0416) (w 0x155c3b483d707de 0x5360a684fd0a82 0x5321afc08d0365 0x6141b443a7862a))) (q (q (w 0x23417483fa89fb 0xdfc27e81b3023a 0x1dac1d083c3077e 0x1d042bc823b0496) (w 0x150415a830f0626 0x14c20a6c14d074e 0x12c42e74313880e 0x12dc15a85790c62)) (q (w 0x150425b83f70a82 0x12c61eb83ea874f 0x1892123c2470995 0x16bc1e283a1070a) (w 0x11241fd45018786 0xe141bd83b907ce 0xfdc02643b98a02 0x1361d384b70af2))))) (q (q (q (q (w 0xe9e1f582650995 0x134282c4090a5d 0x8ea286c267009b 0xad418e85f5091a) (w 0xc4c0a6804d0a1a 0xd7c1fd450f8a0a 0x14041df83e5070e 0x1340a682af0742)) (q (w 0x1644010873286bf 0xc24349823d0d9e 0xad43a286228a37 0x143c286814d0a82) (w 0x148602885e48a3b 0xb2c28d82190229 0x6a40d5852b04e2 0x1474026850f0a02))) (q (q (w 0xefc1f283fb029a 0x14342e4832706be 0x147402683230506 0x15fc204852f0a1e) (w 0x1474286804d063a 0x13418e8312829b 0x86620485028357 0x1412141c4090a25)) (q (w 0x5340268323091a 0x14342bf414d8626 0x102427d41ab8356 0xf96204853a86bf) (w 0x411e85210ab5 0xa0c1af80e307ca 0xc74191848d0432 0xd5418483ff062a)))) (q (q (q (w 0x5340898111021a 0x109c23e86748003 0x86407183ff0a66 0x44c1af80af0222) (w 0xf940a6810d0506 0x8662a08309062a 0xfd419d83a70af1 0x6ac2a0821906aa)) (q (w 0x1b3c05186608433 0x3ea051c4cb0ca2 0x3bc17a84830aba 0x1c010864b0a16) (w 0xa7c11e86cf026e 0x11640d881ad010e 0xc241ff83510a56 0x434089804d04ce))) (q (q (w 0x5340d581110432 0x4dc0008312826f 0x13413385790356 0xe64316847e8003) (w 0xd5c11f84bf0c82 0x4de166832a809b 0x484148844706b9 0x5360c5818900a2)) (q (w 0x15dc1ae86d90521 0x1c0c24e84a10b82 0x5320c4c27306ae 0x9cc1ab818902a2) (w 0x40268528829b 0xc5429580ab0a5a 0xd4c18480010626 0xfcc1f5404d8a0a))))))))) (q (q (q (q (q (q (q (q (w 0x5461f380968157 0xfaa0c4c3f9036d 0xb020d5c6130d3a 0x40d583d707ea) (w 0x14142958313009a 0x6220d5c2cb058e 0x165405082c107ce 0x12c1eb83d9009a)) (q (w 0x402025c04d0b2a 0xb420c4c579070a 0x6de1eb81b18762 0x9cc1ab85d9095d) (w 0xa0e1f986128433 0xb461c283b70a0d 0xe6410c82830a59 0x13428281ab05a2))) (q (q (w 0xfd425882c08357 0x1341f5804d0a0a 0xa0e05086168433 0x7405282d705d9) (w 0x125c2bb8466803b 0x14b41ab823f06b6 0x12c00e84d10a56 0xfec08582a303a6)) (q (w 0xfbc2bc83550582 0xe141b581070002 0x6ac10c859306f6 0x76189804d0a0a) (w 0x13a41b583bd0299 0x2841eb813d07d6 0x1aec28c850b00b2 0x6241aa82a30586)))) (q (q (q (w 0xc4c00e8505009a 0x13d41eb82c08097 0x296189804d0a0a 0x9841f886430cd9) (w 0xa420a6c609070e 0x10a423a818984e6 0xf1c07782a301fe 0xfc41fc81490412)) (q (w 0xe1c02583ff09ea 0x53400e850b02d2 0x1342828313014a 0xe141f540a58002) (w 0xe84160823b07f2 0xf5c19c860281df 0x3bc02685050626 0x3be02685050626))) (q (q (w 0x11c425a85d90791 0x8fc197829506d6 0x536165827306ae 0x14b40d5c13d0505) (w 0x134282831301de 0xd5415182908413 0x36c214833308ea 0x11a206dc2730d2e)) (q (w 0x6ac1aa852b057e 0x40778209029a 0x134189804b0a0a 0xfec15f81b6829b) (w 0xcf43a78355029a 0x6ac06d80e309fe 0x41ff850b01de 0x294025801d009a))))) (q (q (q (q (w 0x41200ec5050626 0x4294404b8136 0x194c11d4001803a 0x14a42dc86170742) (w 0xd1431e401d827a 0x29605583be809b 0xe1c055c3a3023d 0xe1c08f40db814a)) (q (w 0x7b402640ef814a 0xa2a0a6c001027b 0xf5c11d827707ea 0x5c40c8814d07de) (w 0x3bc1e181a90ad6 0x2c052838501b6 0x124c33583b8836f 0x8261e185e9012e))) (q (q (w 0x41e181910279 0x41406f841a8433 0xc0c14c809d0126 0x108c2914093894e) (w 0x13c26d41058a5a 0x24c06180950122 0x8ec145829f0d9a 0x8641f783d707ea)) (q (w 0xe141c3802d02e2 0x41402883770856 0x6dc10485170a32 0x23405281af0352) (w 0x36c1e1819101de 0x112425b404f8002 0x13c22580a5070a 0x23616582e0809f)))) (q (q (q (w 0x132048c3f7096d 0x6442b480938002 0x7fc0f680910786 0x13e02783d907de) (w 0x13a04ac2cb05ed 0x8b200ec2b5003a 0x142d6404f89da 0x960028024814b)) (q (w 0x36e00380c70c95 0xbda077c01d0a51 0x10ac34b41058902 0x10620b8c06506ee) (w 0xae41e141af81c6 0x8261ca83d0836f 0xfc210cc37f0789 0xf420eac3eb03aa))) (q (q (w 0x41a2422d88ba 0x7660ec836084c3 0x1532141c57706ed 0xf0c1df819106d6) (w 0xa661a284c08517 0xa6a104c2730411 0x130419242818502 0xa94235429b88ae)) (q (w 0x64402642a5854e 0x314066800a854f 0x437083748573 0x8b6116839685a3) (w 0x24a170c1f50a61 0xef434f42ed8dc2 0x32c33d865f0b8a 0xe8c2d0406f80de)))))) (q (q (q (q (q (w 0x6640be42f58232 0xc4e26782d082fb 0x155a192c23f0129 0xdda197c5df0cfe) (w 0xb521a8c0010442 0xd6e30883ef05c6 0x16d21aec31d0e91 0x4bc12980050d82)) (q (w 0x162c04d800a86bf 0x1bca1b0c58f089a 0x163c005809b0ce2 0x163a04dc07b0d86) (w 0xd8404d81070b0e 0x19c408e81c68137 0x165c15a82570372 0x171c2f08545093e))) (q (q (w 0x2402384e1008a 0x1ec2c7809b000a 0x27c254838c808b 0x166c385409b825e) (w 0xc8c1f841c786da 0x78c0e3853106c3 0x9dc0c785710242 0x14b420683570092)) (q (w 0x31c053852f0136 0x2ec279807b0d86 0x11ca04dc0cb0a56 0x9c411e82670e62) (w 0xad42e586930882 0x32c053852b0136 0x142c2b480450d86 0x14a4285810d0ad6)))) (q (q (q (w 0x26e17e86ce808b 0x11602280f50dc1 0x71e08f81290c9d 0x78e150827f053d) (w 0xd1425583b50a5d 0x15c186825884ff 0xa34328801c84b3 0xc36264844485fb)) (q (w 0x98a1a2c1990a5d 0x8942af42638812 0x2160428044844b 0x5f21c3c31d0961) (w 0x101c39a417d8442 0xe5631085f4871b 0x1121cbc5eb0089 0x8a422143a788f2))) (q (q (w 0x96607a82588453 0x112186c0050619 0x1c8c26d43b18dce 0xee6204848e876f) (w 0x9ba015c0bb0055 0x88c008426f843e 0x88e110822e8023 0x26a117c4070515)) (q (w 0x7fc348409b8042 0xf1e06284ea8517 0x1cda1ecc1f50a11 0xcd411943e58322) (w 0x6242944233866e 0x14c219ac5770da2 0x9520fec4f303fa 0xf6428a43378dc2))))) (q (q (q (q (w 0xb86170852287b3 0xa6428883df0a29 0xa6636e851307b2 0xf7e28981a309b9) (w 0x10213dc23f04f5 0xa1414443eb856a 0xdac305428585ce 0xb9e34083fa8513)) (q (w 0xbda0fbc2cb03ed 0xbde165867701ae 0xfce13483bd0711 0x74c0dc81110439) (w 0x74e0a583e707f6 0xd540a581450371 0xdec2bc81d306ba 0x9443ad41458702))) (q (q (w 0x1b8400083470aba 0x2240e9c50b0a52 0xfcc09e83f0843b 0x4f637080010322) (w 0x4f409781510ae9 0x47411c83db0232 0xdac13f413d836a 0x874087813d03aa)) (q (w 0xa8c08c81910dc2 0xab408e823907b6 0x9fa09ec0890002 0x15a40ea836b0002) (w 0xf9c386835e82a3 0x14b210ec11907e6 0x136295804d072e 0x15d40f681b108d2)))) (q (q (q (w 0x42c0a8821d07e2 0x64400081b5027a 0x22415183cf0232 0xfec11c83db046a) (w 0x5cc1aa82ad023a 0x1994259413d82de 0x3b20a8c11904d2 0x29c07d41b18002)) (q (w 0x6c408780df0a16 0x11408580ec81bf 0x37c0d8c001051a 0x8341a384610aba) (w 0x1554127802d0002 0x8dc08c811d0322 0x4f40a8838705d6 0x16f4146804507f6))) (q (q (w 0x5bc0b983550112 0x144052868e805b 0x11408780170eb6 0x11414c80ed051a) (w 0x1a3a00bc001051a 0x5c18085f3052e 0xd1c230855d0362 0x4740c88001041a)) (q (w 0x8dc1e7816b0232 0x5441c382eb05c6 0xa3402283fb027a 0x5cc1aa80890b7a) (w 0x2240da802d02de 0x42c0e9401786aa 0x177c1b0820b021e 0x46408e801707b6))))))) (q (q (q (q (q (q (w 0xd5409e81510112 0x5e0b7817307f6 0xd8432181ed0099 0xf3c08e83db0476) (w 0x1542016c0010546 0xed41d9837106de 0x10541cd8726809b 0xecc02681410a7e)) (q (w 0x9540e6852f076a 0x1141e885a70126 0xb642de8387051a 0x40da8575005a) (w 0x64409e8151002e 0x22415183fb02ba 0x5e0b7817306aa 0x83c016c6ed01d9))) (q (q (w 0xd4423083350216 0x15ac08c811d068e 0x602026c5190002 0x29c06586d1065a) (w 0x192411e81210e0e 0x1341b183650c1e 0xad41c3856b0a32 0xb041de81a9057e)) (q (w 0x46408e8191002e 0xd5404482a307f6 0x15e400bc16f02e6 0x132c294404d8702) (w 0x1352052c0170676 0xdd436a84e9034e 0x169c29e80010322 0x187c1788487099e)))) (q (q (q (w 0xfcc1b580a504e6 0x1342bc8265070a 0xb2c00b81190666 0x134253852a809b) (w 0x5c19c857904ca 0x9e01386e0809b 0x13600b804d0201 0xb2052c1910299)) (q (w 0x6440e981a70226 0x199c052833d0232 0x15e4124834708c2 0x47400b804d0002) (w 0x3b40158552805b 0x1184016810d0216 0x9243338265068e 0x4640c884a70c86))) (q (q (w 0x1340008579014a 0x5e08e80170672 0x1362015c11109c5 0x79429e402d8556) (w 0x171c09940a58a76 0xadc15a851e81bf 0x4060a7826c81db 0x4203bc0c700ed)) (q (w 0x1442063c19700ae 0x31c1a3413383ca 0x81405f81e6827b 0x1c102872d0b46) (w 0x53600386ae8283 0x10ac38c81110451 0x53e000835107c2 0x142a03cc00500f1))))) (q (q (q (q (w 0x14640a0871b029e 0x506146804500f2 0x1da0a7c31509a5 0x1c00281410ee2) (w 0x642d94007829e 0x5062dc85ce80ef 0x17da0a7c11b0b99 0x1934129407f80fe)) (q (w 0x9c3864151825e 0x546022828d02a2 0xa341b4845b04a5 0x16ec33c416b808a) (w 0x4342714085810a 0x5ce085848a82df 0x162a0d3c1190385 0xa1c0a241b1839e))) (q (q (w 0x13f418a829f009a 0x516125865f0ce6 0x131a0dac07b04a5 0xb241e641c3846a) (w 0x1294205843b037e 0xeb41cf83410946 0xd40078165027e 0x1ac40c1841f04ba)) (q (w 0xf4424a8347083a 0x8b413e8375096a 0xad4095403586ae 0xfe141803e8257) (w 0x4fe02c847708dd 0xa72056c0ad09e5 0x15741db4165856a 0x8dc13281408307)))) (q (q (q (w 0x16431541418716 0x73e023868c837f 0x90421d825f007d 0x8b40ab86db087a) (w 0x41a785c104e6 0x79e000833083a7 0x82e1ec83df05d9 0x5c210ec33b048d)) (q (w 0x181429641718002 0x411842298a5e 0x8de00083e28463 0x118a120c0010685) (w 0x41a342478002 0x93e000834e8493 0xdda12fc00106e9 0x41e842658002))) (q (q (w 0x9b600083e084d3 0x100213ec00109ad 0x4201427f8002 0xa1e00086d48507) (w 0x95214cc0010b6d 0x420242558002 0xafe000834c855b 0x1d5a164c0010849)) (q (w 0x422742d98002 0xbb6000845085d7 0x362137c00104dd 0x400840d98002) (w 0x88e00082228023 0x8b2196c00108a9 0x4104422d8002 0x13e000804e8413)))))) (q (q (q (q (q (w 0xcda016c0010059 0x40fb43318002 0xa9e00082a683ef 0x4c209ec0010279) (w 0x406341318002 0xd60008034818f 0x7aa000c001007d 0x24a01fc0c10096)) (q (w 0x105c127404b8346 0xb1616282d4866b 0x171400580490b19 0xa9c353433780f6) (w 0x29c19a81e08677 0x24c0c884e1086e 0x5121a0c121043e 0x14242833700de))) (q (q (w 0xd0419d406f8012 0x13c40494145843e 0xa605e8028866f 0x3f401481450015) (w 0xd5c1c940298186 0x82429440bd84d2 0x3f613f852c8187 0x1ac20a2c3eb02b5)) (q (w 0x52c0d3420986da 0x69e08d828a8297 0x19dc240816b04c9 0x14ac1848369047a) (w 0x5ac2b4826482d7 0xda411e86770902 0xe220b5c52b0612 0x19020a5c26b0296)))) (q (q (q (w 0xf2402284b90902 0xb2c29687610506 0x1d54291428b879e 0x93c2e0833b8a5a) (w 0x46c04b85170683 0x9ac0a583890a32 0x5ac14583ed06d6 0x146208dc52b0612)) (q (w 0xd405e414b8682 0xdc405a81bd02aa 0x14b429181e5024a 0x16ac28c814b0a5e) (w 0xbcc33b8013049e 0xc2416582650902 0x73c35240358a56 0xacc294850b0b1e))) (q (q (w 0x8f4296852304fa 0xb2c17980a70cee 0xc241328481006a 0x68c11840358a56) (w 0x2bc099806b09d2 0x16d40f581bb09f2 0xd5c053864b0012 0x29c0f581bb079a)) (q (w 0x1462004c2cb05e6 0x6ec05280090262 0x29c01a820503d6 0x12042d5846105e6) (w 0xc24132824f0492 0xd940f6852b0596 0x1972004c11b0842 0x8fc147847f0756))))) (q (q (q (q (w 0x1d8425f827304f6 0x24022852f0a5a 0xb2c08d842106ca 0xf52004c3090a56) (w 0xc5400440358976 0x19d423e824e8013 0x2d602881e6814b 0xf5c05082e70581)) (q (w 0x86c1d1833d07f6 0x15cc0d487148237 0xcf41fd41338232 0x86c1d1811d05d2) (w 0x18c41be414b8236 0x20b5c3a3067e 0xb84294822f0546 0x73e30a821f03ae))) (q (q (w 0xf3c0fb810f09e5 0xe8c10d816b07f6 0xc0411e81ce83ef 0xf3c0a581f70a56) (w 0x46c08e83db05c6 0xe8c10d816b07f6 0x14c20a5c11b0a62 0x52c17a81910692)) (q (w 0x1db4181411b8236 0x3e2080c63b0202 0xa8c0508101014e 0xbd41e183c10256) (w 0xe8c18b80170e5e 0x474106821f0236 0x5e085811903ae 0x87c08d81830491)))) (q (q (q (w 0x3e608581130a32 0x48419a86d70a15 0x87c08582b504a6 0x1a6c04583c30a56) (w 0x3e400b83a30352 0xcda00bc1d705c2 0x22e10f81d70322 0x2cc04a86e503c1)) (q (w 0x11f404582f509e6 0x14ac124824f08a6 0x75c00b84f1043e 0x24c0bd8188812b) (w 0x11d4124845303c2 0x18d207cc21f04d2 0x3e4053800106a6 0xa8c10f81d709e2))) (q (q (w 0x3e415a852881f3 0x5c1d1808b0786 0x5643944017812a 0xe8c15d83c28117) (w 0x12640ec83d4812b 0x7c421884150976 0xc8c09640f983de 0x25411d83d70672)) (q (w 0x13c31983c30422 0x17042d580f9054e 0x4cc2968761049e 0x75c1d4801707ba) (w 0x5e10f83a302ba 0x4da04ac1950e7d 0x18240ea40e581ca 0x46e0da86e28203)))))))) (q (q (q (q (q (q (q (w 0x532082c10504c9 0x2d415040cd819a 0x142c053828d008a 0x11402b81e6816b) (w 0x29c28584e3051a 0x3cc17285de823b 0xcac17887190666 0xcc41088313058e)) (q (w 0x62c0c8829f007a 0x134c0058049008e 0x47428c809905f6 0x10c28580b504e2) (w 0x2d417d84d30132 0x10e098852e807b 0xae401e80690ad9 0x11e38c826c807b))) (q (q (w 0x11f417982b704b1 0x1e428c81e7049e 0x34400380770a56 0xb1c053828d008a) (w 0x1a601e850b0132 0x26403480bf0015 0x114087804680d3 0x142c27280a7051a)) (q (w 0x166201ec069007a 0x4142954047813e 0xb1c053828d008a 0xf601e82ff047a) (w 0x3b402b846d0125 0x15e1468045056e 0x35400c80210049 0x2641698239007a)))) (q (q (q (w 0xb8413782488043 0x26437c40258a46 0x1a601082ff0b5a 0x16b400c807d019d) (w 0xbfc01e809900d2 0x15c0f340198042 0xa3402285190416 0x29c18682b5056e)) (q (w 0x8401e801905fe 0x15c06e835a80af 0xf400c8005019e 0x9410540578132) (w 0xad417180dd0636 0xa7c02482b70bbe 0x33c02b80730d1a 0x8417f8019000a))) (q (q (w 0x29c1468045007a 0x1bc34740058132 0xbfc00585e10092 0x1403d80990192) (w 0xcda00cc09905ae 0x11406981350bba 0xb5a010c099051a 0x8400280c90132)) (q (w 0xb8c15a82b10216 0x142ef82df01da 0x17ba00cc0190a32 0x40c14f40218132) (w 0x9600c800505fe 0x1401280770041 0x32c16b40198032 0x1da400280990032))))) (q (q (q (q (w 0x6618a80058c2a 0x3fa010c21d06a9 0x11842ae823107ca 0xf62bb8350804b) (w 0x92c002830f0ab5 0x17c0758696800b 0x92c123852a80af 0x58436d405f847a)) (q (w 0x12fc38180e500d3 0x131402a805304e6 0x43427f84e30ec2 0xbbc11086e1020e) (w 0x11ec267847f08ba 0x14e29680450c82 0xdb411b84ad0e09 0x156022853103fa))) (q (q (w 0x5342a981c50ddd 0xa340658671004e 0x87c29186e1008a 0x5cc370406f8ad6) (w 0x2c0ac818680ef 0x148c37080c10206 0xa5203ec56b043e 0x6ec02881e50b3a)) (q (w 0x1f432581eb007e 0x148c11f86e101b6 0xfe0228273043e 0x55c0428233087d) (w 0xec424880e1006e 0x13cc185803f0242 0x41c085804d09fe 0xc2411f82210dc2)))) (q (q (q (w 0x114139815d0596 0x1dc33e811f0ec2 0x1bc29580530612 0xfe296821f0a46) (w 0x148c01f81510dc1 0x148a01fc56b043e 0x15ac370821f02a2 0x14e1018698808b)) (q (w 0x15ac10f8523007e 0x122c1d3852e80df 0x32c36981fd0a56 0x7a436380a70176) (w 0x148c01f81290dc2 0x1de298856b043e 0x138c02a811b0a59 0x122c0c6807500d6))) (q (q (w 0x80c10080270292 0x15ac01f81290dc2 0x9e10f85230a5e 0x114296806f00ed) (w 0x1b4c0ad4027804e 0x87c29180270e9a 0x9e01f81190ad6 0x414a80810461)) (q (w 0x1184134847504e6 0x992000c0270492 0x9c124403f804e 0x15637d8096808b) (w 0x97a01ec03d0525 0x9c130406f804e 0x1de013826c80eb 0x5fa03ec0270301)))))) (q (q (q (q (q (w 0x9c1184081804e 0x26601380fe810b 0x78204fc0270d2d 0x9c0ee40b5804e) (w 0x32601381e6817f 0x93a067c0270481 0x9c13440d1804e 0x356013861881a7)) (q (w 0x9fa06dc02704f9 0x9c14140dd804e 0x396013829881c3 0xb22075c02704a9) (w 0x9c07d40ed804e 0x3ee013846e81e7 0x24a07fc0270771 0x9c14d4093804e))) (q (q (w 0x466013838c820f 0x8b208dc0270659 0x9c027411d804e 0x4a6013875a809f) (w 0x4c2095c0270279 0x9c0b8412d804e 0x4ce01381d28263 0x41209ac027027d)) (q (w 0x9c0524105804e 0x2f601380bc814b 0x30a07ec02701f9 0x9c02140c3804e) (w 0x9601380248087 0x12a02bc02700ad 0x6c3274027804e 0x12e15a832e8037)))) (q (q (q (w 0x6e209bc0f505d5 0x48407e413d89be 0x2e422f83ba827f 0x1c0c03483908297) (w 0x16c040406984e6 0x12540694081832e 0x44022414d8d62 0x142c16784f282a3)) (q (w 0x1ab428c41578a52 0x5860d886ac82bb 0xc1a0b5c3670a31 0x14620b8c3050c22) (w 0x5243a941738b6a 0x14620a4c18d031e 0x6b428c417b80da 0x5460cc815082ff))) (q (q (w 0x60618282f9060d 0x3720c1c0e900ed 0x472006c00d001e 0x146201bc0370072) (w 0x1a2c28c40398352 0x96c2078242823b 0x3e0528105001e 0x1462052c1490d59)) (q (w 0xd1403e41058316 0x4bc0b080a480fb 0x1dc04f80a700a2 0x392052c03f0856) (w 0x9cc0e481550026 0xe641d1811f0186 0x4e14683c30432 0x3940fe80f70049))))) (q (q (q (q (w 0x13bc38c823d021e 0x96022812f014a 0x43c05680ed0055 0x39608984e28187) (w 0x1c6407980d5015a 0x9cc01285230186 0x4a012c03f0856 0x3a427181910586)) (q (w 0xafc0958011032a 0x9428c80650262 0x4e2948011808a 0x19dc19f8309096d) (w 0xfc05284810e32 0x18e435a823d0a56 0x13ca012c12f09de 0x41c09580c381ca))) (q (q (w 0xd54184853100ea 0x9428c82b5043a 0x50c1b440138026 0x132c14f83a10786) (w 0x84184852300be 0x440098529056a 0x4e14084ca8023 0x8609880a50a31)) (q (w 0x46401681f902cd 0xac03a84ab004e 0x84297871901c6 0x14bc022846101fe) (w 0x8600885290a62 0x44c056811101e5 0x9c21584e3004b 0x148c170852f007e)))) (q (q (q (w 0x25a010c0110042 0x7b4097801f029e 0x138c09580270a32 0x44c0fe401f8a5e) (w 0x7c0238519025a 0x14ba015c0110a5e 0x44438c40118022 0x8f429582cb0296)) (q (w 0xadc036829f000a 0x10b428c802709c6 0x44298852305c2 0x1462002c0210056) (w 0x39438d4011808e 0xae27785188043 0x2a023c2ff0e1d 0x17e097805580aa))) (q (q (w 0x542036c0b70131 0x26607a852f0eb2 0x16608780590251 0x1c6404682450a55) (w 0x12dc19985790026 0x14a415a81c3063e 0x43c08984e300b2 0x4e01f84890856)) (q (w 0xdcc05e803b0721 0x48437886b10732 0x14a201dc1770c9e 0x694076826f028a) (w 0xec2918123015a 0x1141d484ff0426 0x58c0c880d10b82 0x1660bb81fd0126))))))) (q (q (q (q (q (q (w 0xee0e381c90075 0x2b410b81cb019d 0x3c401d85230246 0x3442e086e900b2) (w 0x58c0c887610a5a 0x16600981fd0126 0x23607a87590251 0xe640a681790179)) (q (w 0x64439e81b706d6 0x294088808c814b 0x16428c812b09c6 0x10ac00981fd0126) (w 0xea009c52d007e 0x4ac0cd85190dd2 0x7f40c8811309c6 0x4c02780eb05c2))) (q (q (w 0x1704298852d0ec2 0x3d4168849b01a2 0x68c0724013800a 0x16602780eb03fa) (w 0x138c1ce812b0c01 0x7ec1158113057a 0x12ac0fe81f503f2 0x49a02cc05900ea)) (q (w 0x138c2178439004a 0x9c0ce81a107a6 0x164021809305b2 0x1d841048229002a) (w 0x4c298852d0a5e 0xfc21580750982 0x4e00280d10b82 0x25a00ac0790a31)))) (q (q (q (w 0x19f4097872b0292 0x7c40d08084804b 0x1b6031806c80b3 0xda203cc1ff0999) (w 0x8f40c04047808e 0xc94294408581fa 0x5dc0d9408d8a5a 0x2b60978518814b)) (q (w 0x1462035c06b0a31 0x1cc28c40b7830a 0x1ee03d851880e7 0x1462033c0670a31) (w 0x5dc22240bd82b2 0x3562208518819f 0x1462071c1770d6d 0x1a9c28c40e58dd2))) (q (q (w 0x3b6349851881d3 0x1462078c5970a31 0x1c0428c40f58ae2 0x3fe2ba851881ef) (w 0x1462083c70d0a31 0x5dc2fe401b8036 0x20e04185188227 0x146208cc1770dd9)) (q (w 0x5b428c41238da6 0x4be0bb83c6824f 0x1462098c58d0a31 0xa428c4143838e) (w 0x22e04585188053 0x14620a2c64f0a31 0x52428c413d827a 0x52e0b085188293))))) (q (q (q (q (w 0x1462029c0530a31 0xec28c4025804a 0x17e02f85188077 0x142a066c0cd0a31) (w 0x844075414d8026 0x5660d1816e829f 0x2d4059810909e5 0x68c3a184e30242)) (q (w 0x11422980930322 0x68c03584e28167 0x13ca035c0930166 0x1ac059c1f30216) (w 0x7cc013406b8a16 0x44408784e309e6 0x5860ac83488213 0xb2c0f6864501c1))) (q (q (w 0x47a070c52f025a 0xc843908383040e 0x2cc0ac809282cf 0x76c02880848167) (w 0x1dc04f852b014e 0x1de022855d0776 0xf3c29583190bf1 0x1c62042c3cb03ca)) (q (w 0x4c04280770212 0x1d8429680d10b56 0x2cc28540778a5e 0xfea03bc52f00ee) (w 0xa4419983af029e 0x4cc01b8033044e 0xf2c16e82cd079e 0xfc2448577079a)))) (q (q (q (w 0xe643b780d10b56 0x9cc1c8839b073a 0xa92042c06f0936 0x89c195829105b6) (w 0x10d420a80370066 0xe441ce8085037a 0x1dc294876f04e6 0x126c01f84890aee)) (q (w 0x1643b0852d00de 0xce03a84570a5e 0x55421881c10069 0x1f40be815f001a) (w 0xdb41b8826303de 0xcec2978043024a 0x115c0eb852d0ec2 0x1704022841d00ea))) (q (q (w 0x3601980d10b56 0x1429881610a15 0x13fa002c52f001a 0x4d406c80c3035e) (w 0xc54294852f0a16 0xce2bc85fb0546 0x14e41fe809d0589 0xa8c0198029021a)) (q (w 0xc542bc85290bf6 0x1142ae862f0032 0x14006803f0aee 0xb2c0c1800e800b) (w 0x16c2007c359051a 0x24c0e081bd033a 0x3ec06181f303be 0xc4007852900da)))))) (q (q (q (q (q (w 0x3405c834b0776 0x16402284530aba 0x14ac03a84570a5e 0x14bc002852b00d6) (w 0x36059852e800b 0x142c063861d0185 0x1d422b80450a5e 0xa42002c00d000a)) (q (w 0xb402d82ab071e 0x8cc113400d8102 0x9d414880e70552 0x41409880510a52) (w 0x2c4205802f02b6 0x104408b810b09e6 0x434271819f042e 0x2fc05a81c1037a))) (q (q (w 0x6440b181450242 0x13c22985770912 0x5c022803f0692 0x75c1708531000a) (w 0x532007c0130a16 0x3c0fa82ed02de 0x6f410b400f8a62 0x4e405f813b0027)) (q (w 0x58c0a2801b0242 0x75c02780930322 0x1142298005002e 0x97431b83788053) (w 0x4e407e86b10276 0x6440a2801b0242 0x13c04982150426 0x14b41ee80170752)))) (q (q (q (w 0x1400780d10b82 0x654009401b83ae 0x13c04980bf02c6 0x892009c04508a6) (w 0x252016c1530326 0x13c04980130426 0x141d4876101f2 0x16ac2e0812507ba)) (q (w 0x11420e802d01a2 0xa2009c52d001e 0x13fa009c0130036 0x66c08780eb042a) (w 0x7cc07c80c309e6 0xea43b0852d0026 0x16ac2e083dd000a 0x402009c00f01a2))) (q (q (w 0xdec246832302ce 0x1400b81d70026 0xe41d24005801e 0x4e0028522801f) (w 0x4f200bc08b0285 0x1d0c05e80410112 0x2b400dc0f102e6 0x138c0fe80268053)) (q (w 0x5a013c10d0a5e 0x5e1918279009a 0x5c11a865904ad 0x12c08f829f053a) (w 0x5e0298015034e 0x43c19e85fb0e35 0x12c08d80c909fe 0x12c283402d8a16))))) (q (q (q (q (w 0xb2017c3150632 0x4c0a6801700a2 0x1ec00b8026805b 0x5e016810b0026) (w 0x452013c6eb0b59 0x17c10283e90d12 0x3fc0bd8073052e 0x4c00a80290056)) (q (w 0xa600b814d0ca6 0x2b4014807b0035 0x47a00bc0170026 0x12408e80f50652) (w 0x5c00a840d004e 0x9dc03c800a8037 0xabc007829d023e 0x5c00d82fd0622))) (q (q (w 0xfa402a401b802a 0xe541d083bf016e 0xbc051801b0a02 0xa3400e8267056a) (w 0x5340298017002a 0x1c6c06440158026 0x2441df40278a16 0x48c06f81410136)) (q (w 0x59407681c304f2 0x1ec0098017056a 0x6c0774029802a 0x5403d802900a6) (w 0x560098017051a 0x6e07483bd01a9 0x6c0b9807b0299 0x5c07f86b50c72)))) (q (q (q (w 0x1b240098015015a 0x4c00a80ad002e 0x5e05d8222802b 0x4340fe82ed09c5) (w 0x6e0a680150216 0x10ac08880af01e5 0x4ac01f801f0186 0x14ac00980150a16)) (q (w 0xf5200fc01b0032 0x1742098003097a 0x23c1e6400380c2 0x7340018183059a) (w 0xb442198151096a 0x14bc28587610086 0x5400d83dd000a 0x1cec1fd4003803e))) (q (q (w 0x47c1d184e702ea 0xca413382850c1a 0x7e1bd828d003a 0x1b3c0f18087019d) (w 0x7401785010646 0x1c00182b5051a 0x7c00a801b0026 0xe001801b0026)) (q (w 0x7b4028863f0dfd 0x304022812d0446 0x384295401d8332 0x46407181470196) (w 0x1d840f6801d012e 0xc00a852f0086 0x69c00d8013000e 0xfc01b0026))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,43435407376401),(1,1695902),(2,55),(3,136903090692231),(4,136905305563302),(6,111233499189736337228292113),(7,9187564032779745599534),(8,1117024664486862894),(9,182),(10,1695790),(11,130872972197771042470879246),(12,136904701567183),(13,2031823),(14,824246152849137711),(15,16108011727),(16,117658347560976),(18,75264155639667901020430382),(19,117658348617742),(23,136904634458319),(29,4036922206494429955683770133114563720101871660),(30,360331405596942367),(31,428),(34,432),(35,1040449725584040102),(41,136901479964718),(43,157235464626187),(51,79724190720046),(52,109411402592772047920775174),(58,413),(60,1121514516997644435),(63,8486475169637500330190),(65,7932924208293585436718),(70,1540357530223042582),(73,458800),(75,101167352152230),(76,131955220144159),(80,16174973137),(82,797231703320035375),(85,132507057422504),(86,127005875298350),(102,118209782013998),(105,424),(109,56630755123279),(110,6912786470),(114,1117025214175485998),(119,136905372663886),(121,157240632008726),(123,8892371092701952860206),(127,127558852468782),(131,8523364137141049483310),(137,8486331036855090610223),(140,8486331036855224827951),(147,1085481871218098222),(148,157240632008718),(150,7583760431),(151,8486470661088258187311),(154,827030392408698227366784393233),(155,113252852031510),(159,15436406854),(164,833264898251276334),(165,1040432131384459310),(166,2031774),(171,10552465438556721700911),(174,1040432681274490926),(180,1121528812863414441),(181,1044962120432017454),(184,118210788769938),(191,132503030603822),(213,1121528814205984984),(223,100949475365900790123454481),(254,16644243513),(273,15975704609030874193934),(294,13577348635934461648913),(296,79170139054095),(323,13577312602188029493265),(324,1612416770911297606),(342,175925618925585),(360,3408030),(379,1540278906014605337),(401,16711885004),(404,136904768413877),(424,3506223),(430,16711852216),(533,3514655),(558,3481963),(562,119310837670039),(570,3481935),(576,3514711),(582,136905372786893),(586,3481959),(589,3416427),(609,1121515066753458342),(616,972895731307700371),(635,1121528813870244013),(640,9187564033879257505968),(668,136903627784342),(683,1121528264047395029),(685,977397681265098894),(686,3547423),(691,114363101986887),(699,3514703),(701,3481903),(714,136905372663992),(723,3481969),(727,1121528813870252208),(749,136903694032953),(751,14228791503),(765,136903963369680),(774,136904701305001),(805,100616455241874),(848,98416425255046),(871,1035947225669755014),(887,8486470661086043586694),(898,1657386792259280913),(903,116010759012502),(944,1884259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x14408181910445 0xc74367855b0a02 0x5402280ef005e 0xc1468007056a) (w 0x7e00f801b0026 0x1c417b85df0acd 0x7b400584f306ba 0x14bc096801d0216)) (q (w 0x12040018013000e 0x64295801506a2 0x292003c01b003e 0x14291860d021a) (w 0x16bc27b8003002a 0x1c00d801f056a 0xc0c35080828007 0x1605680cd008e))) (q (q (w 0x1bba003c0030a51 0x334065864b015a 0x934271400b8006 0xc29885290a5a) (w 0x53406985a7021a 0x8f409f40158a5e 0xc5429c83050e1e 0x142a00cc0150026)) (q (w 0x1fc2fd833d01e6 0x29c062855705aa 0x4c022855d0032 0x6600a83150006) (w 0x14a404681bf0041 0x34c23a852b0a16 0x64001803f0902 0x43400cc52f0a5a)))) (q (q (q (w 0x8f409080dc8037 0x32c29c83050e1e 0x176c049401d862a 0x36c0d187050612) (w 0x12ac001852909c6 0x6c00e852b00ea 0x14b400c80150026 0x26428540158a5e)) (q (w 0x8c32540198006 0x32c09781710dde 0x4400a401b8006 0x19c0a440118026) (w 0x130c0128097000a 0x5405680030012 0xfc4232815c800b 0x24c1b581ed02d6))) (q (q (w 0x14a427181a3050e 0x1406985a70006 0x14bc00a80130022 0x138a004c019000b) (w 0x240868007001a 0x15ec2d383510aee 0x16297800501a6 0x1400982050b29)) (q (w 0x17ea004c14d064e 0x4d4271400d867a 0xc54088800d0546 0x34c23a80450aba) (w 0x18c05480688023 0x1d8409480f300ae 0x1142ae800909e6 0x1c00882d10936))))) (q (q (q (q (w 0x9440134011829a 0x8fc1448126802b 0x5fc29682c3078a 0x1c0698495002a) (w 0x4400480050a56 0x4a4151800c8023 0x10ac0038065007a 0x29c182823d06a2)) (q (w 0xc540088003026e 0x10ac0ab400d829a 0xc008800906a2 0x26285800d0a56) (w 0x141bd80ff0025 0x5a405581aa801b 0xdec194848d0646 0x53400480130023))) (q (q (w 0x560868009800a 0xea00cc10b0011 0x1d8404981910336 0x1427181fd0a5a) (w 0x394069845d092a 0x4c00280150032 0x41c0a5820e803b 0x3fc07b837f0196)) (q (w 0x4c002801d0032 0xab200ec5310012 0x5a00fc4e303fa 0x138c00f805b032e) (w 0x11422b80030a52 0x4c00e801500ea 0x28400740158012 0xc5403c84d1023e)))) (q (q (q (w 0x4c02980050016 0x2005c0150012 0x13cc06d823f01ae 0xc271852d011a) (w 0x434000c03f0902 0x14ac00c80090007 0x54006800b000e 0x44c0e881188017)) (q (w 0x36002816907de 0x6c29583270005 0x2c00380130012 0x8140004003802a) (w 0x1c001800d021a 0x4c004801b0a56 0x12000c0150016 0x5400080130022))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h32 h55 h59 h80 h96 h112 h117 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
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
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1428,(R u63 Z3246 63),(R u1 Z8 1)⟩,⟨Z363,(R u98 Z1936 98),Z3722,Z363⟩,⟨(R u80 Z752 80),(R (R Z2217 u111 111) u123 123),Z3955,(R u80 Z752 80)⟩,⟨(R Z1154 u55 55),Z2681,(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 (R u32 Z1562 32) 63),Z3399,(R u65 Z129 65)⟩,⟨Z460,(R (R Z2010 u111 111) u119 119),Z3808,Z460⟩,⟨Z917,Z2265,Z4032,Z917⟩,⟨(R u32 Z1200 32),(R u126 Z2793 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1765,Z3528,(R u65 Z232 65)⟩,⟨Z550,(R u112 Z2055 112),Z3858,Z550⟩,⟨(R u18 Z985 18),(R u126 Z2375 126),Z4163,(R u18 Z985 18)⟩,⟨(R u57 Z1251 57),(R (R Z2907 u119 119) u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z317,(R u98 Z1826 98),Z3619,Z317⟩,⟨Z618,(R u98 Z2148 98),Z3901,Z618⟩,⟨(R u18 Z1083 18),(R (R Z2620 u55 55) u59 59),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1366 u59 59),(R Z3094 u59 59),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1440,(R u63 (R u32 Z3273 32) 63),(R u65 Z28 65)⟩,⟨(R u80 Z399 80),(R u98 Z1948 98),Z3739,(R u80 Z399 80)⟩,⟨(R u80 Z808 80),Z2223,Z3964,(R u80 Z808 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2696 u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u63 Z1573 63),Z3464,Z159⟩,⟨Z513,Z2018,Z3823,Z513⟩,⟨Z948,Z2269,(R (R Z4053 u29 29) u93 93),Z948⟩,⟨Z1212,Z2859,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z239 65),Z1780,Z3543,(R u65 Z239 65)⟩,⟨Z556,(R u57 Z2074 57),Z3868,Z556⟩,⟨(R u82 Z1007 82),(R u63 Z2399 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1288,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1288,Z1288⟩⟩,⟨⟨Z330,(R u98 Z1837 98),Z3639,Z330⟩,⟨(R u45 Z631 45),(R u98 Z2157 98),Z3912,(R u45 Z631 45)⟩,⟨Z1100,(R (R (R Z2646 u113 113) u119 119) u123 123),Z1100,Z1100⟩,⟨(R (R Z1392 u95 95) u123 123),Z3117,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,Z3323,(R u1 Z102 1)⟩,⟨(R u65 Z434 65),(R Z1982 u55 55),Z3786,(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z818 80) 112),Z2252,Z3975,(R u112 (R u80 Z818 80) 112)⟩,⟨Z1182,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z205 1),(R u32 (R Z1631 u16 16) 32),Z3489,(R u1 Z205 1)⟩,⟨Z520,(R u112 Z2042 112),Z3830,Z520⟩,⟨Z962,(R (R u45 Z2302 45) u61 61),(R (R Z4063 u29 29) u93 93),Z962⟩,⟨Z1227,(R Z2881 u55 55),Z1227,Z1227⟩⟩,⟨⟨Z300,Z1792,Z3575,Z300⟩,⟨Z560,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3882,Z560⟩,⟨Z1023,(R u112 (R u80 Z2476 80) 112),Z1023,Z1023⟩,⟨(R u82 Z1323 82),(R u57 Z2968 57),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z341,Z1852,Z3682,Z341⟩,⟨Z671,(R Z2191 u59 59),Z3923,Z671⟩,⟨(R u82 Z1114 82),Z2654,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u32 Z1399 32),(R (R Z3122 u123 123) u128 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z1545 126),Z3335,(R u65 Z125 65)⟩,⟨(R u65 Z447 65),Z1997,Z3800,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),Z2257,(R (R Z4018 u29 29) u93 93),(R u82 Z906 82)⟩,⟨(R u32 Z1191 32),Z2753,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1739 98),Z3500,(R u1 Z212 1)⟩,⟨Z531,Z2047,Z3840,Z531⟩,⟨(R Z967 u81 81),(R u126 (R u112 Z2367 112) 126),Z4112,(R Z967 u81 81)⟩,⟨(R Z1234 u96 96),Z2898,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z309,(R Z1798 u97 97),Z3615,Z309⟩,⟨(R Z588 u16 16),Z2117,Z3886,(R Z588 u16 16)⟩,⟨Z1052,Z2594,Z1052,Z1052⟩,⟨Z1343,(R u126 Z3004 126),Z1343,Z1343⟩⟩,⟨⟨Z345,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3716,Z345⟩,⟨(R Z746 u16 16),Z2198,Z3934,(R Z746 u16 16)⟩,⟨Z1130,(R Z2673 u50 50),Z1130,Z1130⟩,⟨(R u32 Z1407 32),(R u126 Z3220 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1429,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z377 u16 16),(R u98 Z1937 98),Z3724,(R Z377 u16 16)⟩,⟨(R u80 Z755 80),(R (R Z2219 u111 111) u123 123),Z3957,(R u80 Z755 80)⟩,⟨(R Z1155 u55 55),Z2682,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 (R u32 Z1563 32) 63),Z3434,(R u65 Z130 65)⟩,⟨Z472,Z2011,Z3810,Z472⟩,⟨Z926,(R u112 Z2266 112),(R (R Z4034 u29 29) u93 93),Z926⟩,⟨(R u32 Z1202 32),(R u126 Z2794 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1769 u33 33),Z3536,(R u65 Z233 65)⟩,⟨Z551,(R u112 Z2057 112),Z3860,Z551⟩,⟨(R u82 Z997 82),(R u63 (R u45 Z2394 45) 63),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1256 u17 17) u29 29),(R (R Z2909 u119 119) u128 128),(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z318,(R u98 Z1827 98),Z3620,Z318⟩,⟨(R u45 Z622 45),(R u98 Z2151 98),(R (R Z3902 u29 29) u93 93),(R u45 Z622 45)⟩,⟨(R u18 Z1087 18),(R (R (R Z2641 u113 113) u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1375,(R Z3096 u59 59),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1441 u96 96),Z3317,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z406,Z1955,Z3756,Z406⟩,⟨(R u112 (R u80 Z810 80) 112),Z2232,(R (R Z3965 u29 29) u93 93),(R u112 (R u80 Z810 80) 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2697 u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1617 32),Z3465,(R Z188 u66 66)⟩,⟨Z515,Z2021,Z3826,Z515⟩,⟨Z952,(R (R u45 Z2297 45) u61 61),(R (R Z4054 u29 29) u93 93),Z952⟩,⟨Z1215,Z2871,Z1215,Z1215⟩⟩,⟨⟨Z249,Z1789,Z3546,Z249⟩,⟨Z557,(R u57 (R u45 Z2076 45) 57),Z3875,Z557⟩,⟨(R u82 Z1009 82),(R u63 Z2401 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1293 18),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z334,(R u98 Z1839 98),Z3641,Z334⟩,⟨(R u45 Z633 45),(R u98 Z2163 98),Z3914,(R u45 Z633 45)⟩,⟨(R u82 Z1103 82),Z2647,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1512 32),Z3325,(R u1 Z103 1)⟩,⟨(R u65 Z441 65),(R Z1983 u55 55),Z3787,(R u65 Z441 65)⟩,⟨(R u112 (R u80 Z821 80) 112),(R u112 Z2254 112),Z3977,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u32 Z1184 32),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3493,(R u1 Z206 1)⟩,⟨Z522,Z2043,Z3832,Z522⟩,⟨Z963,Z2329,Z4103,Z963⟩,⟨(R Z1229 u96 96),(R Z2883 u55 55),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z304,(R Z1794 u97 97),Z3579,Z304⟩,⟨Z562,(R (R Z2112 u97 97) u109 109),Z3883,Z562⟩,⟨(R u53 Z1027 53),(R u112 (R u80 Z2479 80) 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u82 Z1325 82),(R u57 Z2969 57),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z342,(R u53 (R u45 Z1866 45) 53),Z3683,Z342⟩,⟨Z722,(R Z2193 u59 59),(R (R Z3924 u29 29) u93 93),Z722⟩,⟨(R u82 Z1115 82),Z2656,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R u126 (R u125 Z3208 125) 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z1546 126),Z3337,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R (R Z2005 u111 111) u119 119),Z3803,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),Z2259,Z4022,(R u82 Z907 82)⟩,⟨(R u32 Z1196 32),(R u53 Z2756 53),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3517,(R u1 Z213 1)⟩,⟨Z544,(R u112 Z2051 112),Z3847,Z544⟩,⟨Z970,(R u126 (R u112 Z2369 112) 126),Z4120,Z970⟩,⟨Z1235,Z2901,Z1235,Z1235⟩⟩,⟨⟨Z310,(R u34 Z1801 34),Z3616,Z310⟩,⟨(R Z590 u16 16),(R u34 Z2122 34),Z3895,(R Z590 u16 16)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2615 u55 55) u59 59),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨Z1355,(R (R Z3015 u114 114) u121 121),Z1355,Z1355⟩⟩,⟨⟨Z346,Z1905,Z3718,Z346⟩,⟨(R Z747 u16 16),Z2200,Z3936,(R Z747 u16 16)⟩,⟨Z1135,Z2678,Z1135,Z1135⟩,⟨(R u32 Z1412 32),(R (R u126 Z3229 126) u128 128),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R u63 Z3269 63),(R u65 Z24 65)⟩,⟨(R Z378 u16 16),(R u98 Z1942 98),Z3735,(R Z378 u16 16)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3959,(R (R Z776 u95 95) u111 111)⟩,⟨Z1161,Z2690,Z1161,Z1161⟩⟩,⟨⟨Z146,(R u63 Z1571 63),Z3462,Z146⟩,⟨(R Z506 u66 66),Z2014,Z3813,(R Z506 u66 66)⟩,⟨Z935,(R u112 Z2267 112),Z4039,Z935⟩,⟨Z1205,Z2795,Z1205,Z1205⟩⟩,⟨⟨(R u65 Z237 65),Z1777,Z3540,(R u65 Z237 65)⟩,⟨Z554,Z2060,Z3861,Z554⟩,⟨(R u82 Z998 82),(R u63 (R u45 Z2396 45) 63),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1264,(R (R Z2910 u119 119) u128 128),Z1264,Z1264⟩⟩,⟨⟨Z320,(R u98 Z1828 98),Z3632,Z320⟩,⟨(R u45 Z625 45),(R u98 Z2152 98),Z3906,(R u45 Z625 45)⟩,⟨(R u18 Z1089 18),(R (R (R Z2642 u113 113) u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3111,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1442 u96 96),Z3318,(R u1 Z100 1)⟩,⟨(R u1 Z417 1),Z1958,Z3763,(R u1 Z417 1)⟩,⟨(R u112 (R u80 Z812 80) 112),Z2233,Z3969,(R u112 (R u80 Z812 80) 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2699 u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 (R Z1629 u16 16) 32),Z3467,(R Z190 u66 66)⟩,⟨Z518,(R u112 Z2039 112),Z3828,Z518⟩,⟨Z960,(R (R u45 Z2299 45) u61 61),(R (R Z4059 u29 29) u93 93),Z960⟩,⟨Z1218,Z2872,Z1218,Z1218⟩⟩,⟨⟨Z261,Z1790,Z3559,Z261⟩,⟨Z558,(R u57 (R u45 Z2083 45) 57),Z3880,Z558⟩,⟨(R u82 Z1011 82),(R u63 Z2402 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z336,(R u98 Z1841 98),Z3644,Z336⟩,⟨(R (R Z669 u93 93) u109 109),Z2166,Z3916,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1109 82),Z2652,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1394,(R (R Z3119 u123 123) u128 128),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1514 32),Z3328,(R u1 Z104 1)⟩,⟨(R u65 Z443 65),(R Z1984 u55 55),Z3789,(R u65 Z443 65)⟩,⟨(R (R u80 Z824 80) u96 96),(R u112 Z2255 112),Z3979,(R (R u80 Z824 80) u96 96)⟩,⟨(R u32 Z1187 32),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),Z3495,(R u1 Z207 1)⟩,⟨Z528,(R u112 Z2045 112),Z3835,Z528⟩,⟨(R Z964 u81 81),(R u45 Z2336 45),Z4108,(R Z964 u81 81)⟩,⟨(R Z1232 u96 96),(R Z2884 u55 55),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z307,(R Z1795 u97 97),Z3602,Z307⟩,⟨Z564,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3884,Z564⟩,⟨(R u53 Z1039 53),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u82 Z1329 82),(R (R Z2991 u50 50) u62 62),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z343,(R u53 Z1868 53),Z3684,Z343⟩,⟨Z724,(R Z2195 u59 59),Z3928,Z724⟩,⟨(R u82 Z1120 82),Z2664,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),(R u126 (R u125 Z3209 125) 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1547 u93 93) u96 96),Z3339,(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R (R Z2008 u111 111) u119 119),Z3805,(R u65 Z450 65)⟩,⟨(R u82 Z910 82),(R u112 Z2261 112),Z4028,(R u82 Z910 82)⟩,⟨(R u32 Z1197 32),(R u53 Z2757 53),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z227 65),Z1746,Z3521,(R u65 Z227 65)⟩,⟨Z545,(R u112 Z2052 112),Z3848,Z545⟩,⟨(R u18 Z972 18),(R u126 (R u112 Z2371 112) 126),Z4154,(R u18 Z972 18)⟩,⟨(R u57 Z1239 57),Z2904,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z314,(R u34 Z1802 34),Z3617,Z314⟩,⟨(R u80 Z597 80),(R u34 Z2125 34),Z3897,(R u80 Z597 80)⟩,⟨Z1076,(R (R Z2616 u55 55) u59 59),Z1076,Z1076⟩,⟨(R Z1363 u59 59),Z3071,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z347,(R u34 Z1911 34),Z3719,Z347⟩,⟨(R Z748 u16 16),Z2205,Z3938,(R Z748 u16 16)⟩,⟨(R Z1151 u55 55),Z2679,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u32 Z1413 32),(R u63 Z3235 63),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1436,(R u63 (R u32 Z3271 32) 63),(R u65 Z25 65)⟩,⟨(R u80 Z387 80),(R u98 Z1943 98),Z3738,(R u80 Z387 80)⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z2222 u111 111) u123 123),Z3963,(R u112 (R u80 Z807 80) 112)⟩,⟨(R Z1176 u95 95),Z2691,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z158,(R u63 Z1572 63),Z3463,Z158⟩,⟨Z512,Z2017,Z3817,Z512⟩,⟨(R Z938 u17 17),(R u112 Z2268 112),Z4048,(R Z938 u17 17)⟩,⟨Z1211,(R (R Z2802 u114 114) u117 117),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z238 65),Z1778,Z3542,(R u65 Z238 65)⟩,⟨Z555,Z2064,Z3866,Z555⟩,⟨(R u82 Z1000 82),(R u63 (R u45 Z2398 45) 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R Z2911 u128 128),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z329,(R u98 Z1836 98),Z3635,Z329⟩,⟨(R u45 Z627 45),(R u98 Z2154 98),Z3907,(R u45 Z627 45)⟩,⟨(R u18 Z1094 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3112,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1446 u96 96),Z3319,(R u1 Z101 1)⟩,⟨(R u1 Z420 1),(R Z1979 u55 55),Z3784,(R u1 Z420 1)⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2250 112),Z3970,(R u112 (R u80 Z816 80) 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u53 Z2710 53),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u32 (R Z1630 u16 16) 32),Z3488,Z194⟩,⟨Z519,Z2040,Z3829,Z519⟩,⟨Z961,(R (R u45 Z2300 45) u61 61),(R (R Z4061 u29 29) u93 93),Z961⟩,⟨Z1224,Z2875,Z1224,Z1224⟩⟩,⟨⟨Z293,Z1791,Z3572,Z293⟩,⟨Z559,Z2094,Z3881,Z559⟩,⟨(R u82 Z1012 82),(R u112 (R u80 Z2474 80) 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z340,Z1850,Z3680,Z340⟩,⟨(R (R Z670 u93 93) u109 109),Z2170,Z3919,(R (R Z670 u93 93) u109 109)⟩,⟨(R u82 Z1113 82),Z2653,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1395 32),(R (R Z3120 u123 123) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1525 u29 29) u62 62),Z3333,(R u65 Z118 65)⟩,⟨(R u65 Z446 65),Z1991,Z3791,(R u65 Z446 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2256 112),Z4017,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1190 32),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),Z3496,(R u1 Z211 1)⟩,⟨Z529,(R u112 Z2046 112),Z3837,Z529⟩,⟨(R Z966 u81 81),(R u45 Z2338 45),Z4110,(R Z966 u81 81)⟩,⟨(R Z1233 u96 96),Z2897,(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z308,(R Z1796 u97 97),Z3614,Z308⟩,⟨Z575,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3885,Z575⟩,⟨(R (R Z1044 u17 17) u29 29),(R u57 (R u53 Z2499 53) 57),(R (R Z1044 u17 17) u29 29),(R (R Z1044 u17 17) u29 29)⟩,⟨Z1341,(R u126 Z3003 126),Z1341,Z1341⟩⟩,⟨⟨Z344,Z1882,Z3686,Z344⟩,⟨Z735,(R Z2196 u59 59),Z3929,Z735⟩,⟨Z1129,Z2665,Z1129,Z1129⟩,⟨Z1404,(R u126 (R u125 Z3211 125) 126),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 (R u32 Z1560 32) 63),Z3341,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R (R Z2009 u111 111) u119 119),Z3806,(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u112 Z2262 112),Z4030,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1199 32),(R (R Z2779 u50 50) u62 62),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1763,Z3524,(R u65 Z231 65)⟩,⟨Z546,(R u112 Z2054 112),Z3854,Z546⟩,⟨(R u18 Z983 18),(R u126 Z2374 126),Z4156,(R u18 Z983 18)⟩,⟨(R u57 Z1245 57),(R (R Z2906 u119 119) u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z315,(R u34 Z1811 34),Z3618,Z315⟩,⟨Z615,(R u98 Z2145 98),Z3900,Z615⟩,⟨(R u18 Z1081 18),(R (R Z2619 u55 55) u59 59),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),(R Z3093 u59 59),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z349,(R u98 Z1932 98),Z3721,Z349⟩,⟨(R Z749 u16 16),Z2211,(R (R Z3945 u29 29) u93 93),(R Z749 u16 16)⟩,⟨(R Z1153 u55 55),Z2680,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1424,(R u63 Z3236 63),Z1424,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
