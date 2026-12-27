import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117661569302606) (lf 155655) (lf 155655)) (lf 1417379) (lf 120410953375891) (lf 3424531)) (node (lf 43431850270727) (lf 62126769446953) (lf 120960977617050) (lf 3293523)) (node (lf 14228299922) (lf 1441187618913386528) (lf 1941733) (lf 15369109520)) (node (lf 121508719763613) (lf 1053955576194228362) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 14832804051) (lf 3195173)) (node (lf 113810124972175) (lf 7852171315) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 48929945346057) (lf 1630279) (lf 59930565173291) (lf 15033171992)) (node (lf 87421577519247) (lf 15906480269) (lf 68727329415221) (lf 102266258800686))) (node (node (node (lf 13422952585) (lf 138553498501216) (lf 13422952585) (lf 13422952585)) (lf 7315365933) (lf 118211661586583) (lf 3326259)) (node (lf 44533509398541) (lf 102816351084699) (lf 139103053717661) (lf 3375473)) (node (lf 85232590957988797898440714) (lf 5973352521) (lf 68727060930637) (lf 123155772080156)) (node (lf 53330676293663) (lf 62128917192783) (lf 2072701) (lf 113262180548666))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 14564384969) (lf 3178821)) (node (lf 5570453523) (lf 68723839311925) (lf 123709823844560) (lf 3473789)) (node (lf 120409073868939) (lf 50033081294923) (lf 9298240007367613317292) (lf 123155906297886)) (node (lf 123156108132508) (lf 132506252353737) (lf 3227907) (lf 827456)))) (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 981902380739747986) (lf 3522841)) (node (lf 25840603750411) (lf 132503030833297) (lf 53332555817045) (lf 3211609)) (node (lf 47830836387863) (lf 811075) (lf 7047274535) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 7718330451) (lf 14631067738))) (node (node (node (lf 10134610055) (lf 14630559834) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 16443482325) (lf 3162407)) (node (lf 113811198697611) (lf 1466535) (lf 139103322218715) (lf 3359079)) (node (lf 17044376608787) (lf 56630151012359) (lf 1630362445917274154) (lf 16107044888)) (node (lf 87971601760398) (lf 1504246261309063182) (lf 139104664576213) (lf 117659421818926))) (node (node (node (lf 5033287691) (lf 16107044965) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 118211594469526) (lf 3506491)) (node (lf 7674566190327676371080) (lf 103366643761306) (lf 9298167940976811344028) (lf 3506545)) (node (lf 120407194837147) (lf 14027399367) (lf 139104396091627) (lf 131951865233436)) (node (lf 35736342732817) (lf 62128917192777) (lf 1711436585662906428) (lf 12483076154))) (node (node (lf 9887797121271134789642) (lf 11745419407) (lf 1794139) (lf 3342661)) (node (lf 12013707411) (lf 103916399599773) (lf 1013430876934635680) (lf 9663873040)) (node (lf 8043618172539944263818) (lf 99739700883462732043010058) (lf 1925327) (lf 128653464518686)) (node (lf 352291) (lf 8855446076609906966728) (lf 3350935) (lf 16107044928)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 95668720124038) (lf 5973385299) (lf 3522845)) (node (lf 43433863667727) (lf 63225878437907) (lf 68725718605909) (lf 3490139)) (node (lf 118208171532435) (lf 11953940565911115726914) (lf 13208337187768711561254) (lf 1335320)) (node (lf 17044242358287) (lf 14027432139) (lf 134706483585203) (lf 835619))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 5973401671) (lf 3244331)) (node (lf 113811198828687) (lf 1531963) (lf 139103053766861) (lf 3391851)) (node (lf 50029725442067) (lf 118210990497927) (lf 15772442827) (lf 10940022812)) (node (lf 18144022470673) (lf 14027448519) (lf 942167) (lf 15369355310))) (node (node (node (lf 9597722763) (lf 16912449637) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 53332287348761) (lf 3350935)) (node (lf 7674638256168252833928) (lf 35738222026797) (lf 1843297) (lf 3252619)) (node (lf 120407060603019) (lf 14564335817) (lf 139104127639725) (lf 10940039198)) (node (lf 53328528744465) (lf 114912858316945) (lf 139104597409980) (lf 131953878499386))) (node (node (lf 95118293049483) (lf 35737416622121) (lf 1558296054712647706) (lf 3342667)) (node (lf 14161207443) (lf 103916332482716) (lf 128658163130530) (lf 95667175669776)) (node (lf 51129237069837) (lf 113813212455051) (lf 1974385) (lf 11677319203)) (node (lf 1400995) (lf 50033483997203) (lf 3383707) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 7852499029) (lf 3473695)) (node (lf 87420906365063) (lf 16308920467) (lf 68725987057741) (lf 3375457)) (node (lf 14429708439) (lf 1745101) (lf 13282128667113555558440) (lf 548888)) (node (lf 1288046537603203086) (lf 15906513101) (lf 134156727763122) (lf 16241279011))) (node (node (node (lf 9740205152083120300038) (lf 15033221216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 12617969311018801217558) (lf 3506479)) (node (lf 7600842271574581174406) (lf 1414163272302936090) (lf 123709890928797) (lf 3244397)) (node (lf 32437673615371) (lf 117661570228358) (lf 68727060930667) (lf 10469531676)) (node (lf 35736342749209) (lf 1712209) (lf 2007273) (lf 133052584837166))) (node (node (node (lf 10403045515) (lf 16241279078) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 123709622509781) (lf 3473729)) (node (lf 3422740499) (lf 68723570860085) (lf 1585320401323032608) (lf 3219847)) (node (lf 102815008776331) (lf 14564270217) (lf 132507057627309) (lf 10603749406)) (node (lf 123705863954589) (lf 123709085573265) (lf 1139544861982818492) (lf 13825065024))) (node (node (lf 112711552966797) (lf 62125695688721) (lf 121510733439131) (lf 3490127)) (node (lf 15944596496403) (lf 175926223011888) (lf 893029) (lf 113259361976336)) (node (lf 103914654638235) (lf 120410416439435) (lf 1657386792259289136) (lf 524323)) (node (lf 434211) (lf 133605092925651) (lf 3326221) (lf 15704342595))))) (node (node (node (node (node (lf 548871) (lf 119860592590926) (lf 548871) (lf 548871)) (lf 1876141) (lf 133605092909203) (lf 3211543)) (node (lf 25840603766799) (lf 62126769446929) (lf 120960977551514) (lf 3342675)) (node (lf 1237015) (lf 581699) (lf 2007269) (lf 9664512016)) (node (lf 6936696433977169445004) (lf 1053962173263995018) (lf 1990771) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 133055269191766) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 16443416787) (lf 3260709)) (node (lf 113811198713999) (lf 4094074901) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 10330573015638421454868) (lf 47834058006599) (lf 59930564976683) (lf 1875992)) (node (lf 720663361889681550) (lf 1695823) (lf 13724904574675183108148) (lf 11677466670))) (node (node (node (lf 1138699) (lf 835685) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 118761685926086) (lf 3473717)) (node (lf 82209907429036952849072140) (lf 846779546229620890) (lf 139103053652125) (lf 3408241)) (node (lf 87421711769747) (lf 7047094345) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 18143888220177) (lf 53331750412305) (lf 68726792364093) (lf 117660227125306))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 11879702695) (lf 15101272277) (lf 3195205)) (node (lf 82814444134824463330082835) (lf 68723839311917) (lf 123709823844512) (lf 3506557)) (node (lf 6862900449933387776138) (lf 58829979623499) (lf 1974507) (lf 10604027934)) (node (lf 123156108132496) (lf 123709085524113) (lf 3260675) (lf 1876032)))) (node (node (node (node (lf 1335431) (lf 13825261646) (lf 1335431) (lf 1335431)) (lf 56628003266567) (lf 1089988771796639890) (lf 3244315)) (node (lf 43432789794827) (lf 131953275027600) (lf 53332555817037) (lf 3359067)) (node (lf 47830836371463) (lf 598083) (lf 6913024071) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 7718330419) (lf 15033172003))) (node (node (node (lf 11208351879) (lf 15369715802) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 14832803989) (lf 3211559)) (node (lf 96217938911367) (lf 1466519) (lf 123709890977949) (lf 3178857)) (node (lf 17044376608779) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 16241279000)) (node (lf 87421510402190) (lf 1504246261309030414) (lf 16980549845) (lf 119858445107246))) (node (node (node (lf 2885902347) (lf 16108003440) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 1777753) (lf 3522875)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 9298167940976811278492) (lf 3539313)) (node (lf 102814874558611) (lf 14564270279) (lf 132507057873101) (lf 133051376877596)) (node (lf 53328528777233) (lf 62128917192721) (lf 1711436585126035516) (lf 15369453626))) (node (node (lf 86321394720907) (lf 792729753094504590) (lf 51133398212635) (lf 3162439)) (node (lf 14161191059) (lf 139100906021037) (lf 1859683) (lf 85771570872336)) (node (lf 8043618171440365453450) (lf 99740291179273090748661770) (lf 1925295) (lf 131951999451166)) (node (lf 417827) (lf 8855378520966094717072) (lf 3482023) (lf 16241279040)))) (node (node (node (node (lf 89070240874630) (lf 138552290541646) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 7852433491) (lf 3359007)) (node (lf 87420906365067) (lf 11289920812058490978322) (lf 68725718605853) (lf 3539291)) (node (lf 14429642899) (lf 1679561) (lf 1908841) (lf 11677319192)) (node (lf 1288047087694594070) (lf 14832738507) (lf 133605898215603) (lf 1335398))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 5973401623) (lf 3359023)) (node (lf 7600770206283894702214) (lf 33539064422427) (lf 121510733389981) (lf 3457387)) (node (lf 50031738724379) (lf 118211393151111) (lf 15772442795) (lf 95667980976156)) (node (lf 35736342749213) (lf 13893198023) (lf 843863) (lf 11677777966))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 53332287332377) (lf 3375425)) (node (lf 1204243) (lf 35738222026781) (lf 53332555800657) (lf 3342711)) (node (lf 120409073885339) (lf 15638077641) (lf 130307900154029) (lf 95668115193886)) (node (lf 53330676293657) (lf 123709085573321) (lf 139104597278908) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 62125695688745) (lf 1558296054712582170) (lf 3359055)) (node (lf 12013756563) (lf 138551150198956) (lf 133056209641634) (lf 102264245534736)) (node (lf 51131384569883) (lf 129207314784459) (lf 1657386792527921232) (lf 11678277678)) (node (lf 1466531) (lf 63228026183699) (lf 3178761) (lf 14630469699)))) (node (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 32438747504683) (lf 6241820693) (lf 3490079)) (node (lf 96216999387271) (lf 133603213598867) (lf 53332555702301) (lf 3408225)) (node (lf 14429642887) (lf 1876173) (lf 16175145161) (lf 13825064984)) (node (lf 88521357615255) (lf 14027432077) (lf 1099011914909499570) (lf 16241680498))) (node (node (node (lf 9740205152083657170950) (lf 128657893703776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315234859) (lf 119311441748167) (lf 3522863)) (node (lf 7600842271574514024582) (lf 1414162721943142426) (lf 139103322218701) (lf 3309933)) (node (lf 50029859659787) (lf 1646665) (lf 62129722712141) (lf 113260167282716)) (node (lf 53328528793625) (lf 53331750412365) (lf 2007257) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 16912449638) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 14564384981) (lf 3506497)) (node (lf 5570224147) (lf 68723570860077) (lf 1585320401054597152) (lf 3375485)) (node (lf 120407194820747) (lf 15638012041) (lf 139104127393965) (lf 113260301500446)) (node (lf 123705863954577) (lf 132506252353741) (lf 3162371) (lf 14362001472))) (node (node (lf 918820095555379338) (lf 35737416605713) (lf 121510733373595) (lf 3539279)) (node (lf 29138736029715) (lf 175926223011872) (lf 958565) (lf 117657408552976)) (node (lf 121506840682651) (lf 129206509461643) (lf 16175177961) (lf 1335360)) (node (lf 368681) (lf 118211795902611) (lf 3457297) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15302230178) (lf 133605361344659) (lf 3277079)) (node (lf 43432789811215) (lf 97318524526737) (lf 120410617757850) (lf 3359063)) (node (lf 17044108140563) (lf 614467) (lf 7047274595) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 1679437) (lf 7852679219) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 14832836821) (lf 3309861)) (node (lf 96217938911371) (lf 7852236853) (lf 123709890978005) (lf 3309923)) (node (lf 10330573015638421438472) (lf 56630151028807) (lf 1630362445917470794) (lf 835608)) (node (lf 87971601793174) (lf 44535523139599) (lf 16980549875) (lf 11677491246))) (node (node (node (lf 1812062219) (lf 1876070) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 118761685926038) (lf 3359035)) (node (lf 82209907429036952849072136) (lf 103366643826858) (lf 9298167940976811344076) (lf 3457393)) (node (lf 87421711769739) (lf 7047159881) (lf 110016824868412175078228012) (lf 10469818396)) (node (lf 35736342732825) (lf 62127843434513) (lf 1711436585663037532) (lf 119859250413626))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702671) (lf 15101272265) (lf 3227973)) (node (lf 10134659219) (lf 68723839311901) (lf 123709823778976) (lf 3539325)) (node (lf 8043492070650799079562) (lf 58829979639883) (lf 1974479) (lf 15369224222)) (node (lf 123156108116112) (lf 132505178546321) (lf 3293443) (lf 835648)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 1089990970819895442) (lf 3277083)) (node (lf 25840603750407) (lf 1466419) (lf 68725987057755) (lf 3391835)) (node (lf 10256777027746147745798) (lf 630851) (lf 6913024039) (lf 10469212184)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 7718199347) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 14630568026) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 1761367) (lf 3309863)) (node (lf 113810124955783) (lf 1368215) (lf 139103053766869) (lf 3211625)) (node (lf 32437673631771) (lf 98531217821732469624815622) (lf 15906726115) (lf 16912449560)) (node (lf 1318945) (lf 1504245711217672206) (lf 1135041812513980628) (lf 123156980039726))) (node (node (node (lf 5033385995) (lf 16241279077) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 53332287348821) (lf 3277117)) (node (lf 7674638256168252850316) (lf 1548349) (lf 9298154428528259072156) (lf 3309941)) (node (lf 120407060603027) (lf 15638012103) (lf 132507057873069) (lf 138548935098396)) (node (lf 53330676293661) (lf 101553901283135817486237712) (lf 139104664395965) (lf 12483084346))) (node (node (lf 95117487743115) (lf 1450033) (lf 50033349713947) (lf 3211591)) (node (lf 10403111059) (lf 139100906021021) (lf 63229100089443) (lf 86871082516496)) (node (lf 8043618172539877081226) (lf 99740291233316286277107722) (lf 1695919) (lf 133051511095326)) (node (lf 811043) (lf 1728595) (lf 3514795) (lf 16912449600)))) (node (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (lf 2751782921) (lf 6241853525) (lf 3408159)) (node (lf 96216999387275) (lf 12550824083) (lf 68725987057749) (lf 3244381)) (node (lf 10671546503) (lf 1745097) (lf 62129454243913) (lf 12482723864)) (node (lf 1288047087694594062) (lf 15906480331) (lf 134156727894226) (lf 15704809578))) (node (node (node (lf 7305658333200028598407) (lf 138553095848026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 5839151127) (lf 3408175)) (node (lf 7600842263877932630150) (lf 1414163272303001642) (lf 139103053766813) (lf 3506539)) (node (lf 32437673615379) (lf 113263121064070) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 53328528793629) (lf 13893165199) (lf 205616325640278) (lf 128654538260526))) (node (node (node (lf 11476770955) (lf 15704342630) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 53332287234073) (lf 3408193)) (node (lf 1812111379) (lf 68723839311931) (lf 1585320401323098192) (lf 3449251)) (node (lf 102815008776339) (lf 14027399305) (lf 139104396091597) (lf 102265185058846)) (node (lf 53330676293649) (lf 114912858284177) (lf 139104060407996) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 35737416622097) (lf 1558295504352788506) (lf 3408207)) (node (lf 14161240211) (lf 138551150084252) (lf 827491) (lf 9664200720)) (node (lf 85837127663781805736280084) (lf 120410282221707) (lf 1657386792527921200) (lf 12482723875)) (node (lf 1859747) (lf 102158438002440724053245970) (lf 3211529) (lf 15033172035)))) (node (node (node (node (lf 2617434119) (lf 14362132566) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 7852433429) (lf 3522847)) (node (lf 113809185431687) (lf 1089973376418857106) (lf 68725987057693) (lf 3473761)) (node (lf 963857191810515078) (lf 1876181) (lf 131957033566408) (lf 14362001432)) (node (lf 88521357615247) (lf 15906611405) (lf 133605831098546) (lf 16912449571))) (node (node (node (lf 9664798854) (lf 131956428636256) (lf 9664798854) (lf 9664798854)) (lf 4094042157) (lf 119311441748119) (lf 3162419)) (node (lf 1187857) (lf 103916399648923) (lf 123709890863261) (lf 3342701)) (node (lf 50031738740763) (lf 7047028807) (lf 62129722712109) (lf 117658213859356)) (node (lf 35736342749201) (lf 62127843434573) (lf 1908953) (lf 12482773050))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 123709622509769) (lf 3522881)) (node (lf 3422773267) (lf 68723570860061) (lf 123709890961569) (lf 3391869)) (node (lf 120409073901723) (lf 8560262142083443769480) (lf 9298240007368016167116) (lf 117658348077086)) (node (lf 123705863938193) (lf 123709085556881) (lf 3187075) (lf 14630469696))) (node (node (lf 918828891648401546) (lf 62126769446957) (lf 120410684874907) (lf 3211601)) (node (lf 29139004497941) (lf 1441187618913386528) (lf 1876195) (lf 119856431841296)) (node (lf 121508719730843) (lf 129207314768011) (lf 16175145169) (lf 1335363)) (node (lf 434221) (lf 133605361361107) (lf 3490065) (lf 16241279043))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 1089990970954121427) (lf 3424537)) (node (lf 43433863553039) (lf 132503030849709) (lf 1810525) (lf 3539287)) (node (lf 17044108140551) (lf 680003) (lf 7047274567) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 64329148424243) (lf 14630469667))) (node (node (node (lf 13355786375) (lf 123159932829786) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 16443449557) (lf 3326245)) (node (lf 113810124955787) (lf 11363716799950764785684) (lf 123709890977997) (lf 3342691)) (node (lf 1269787) (lf 47834057990151) (lf 1630362445917470762) (lf 15704342552)) (node (lf 87971601793166) (lf 1504246261309063238) (lf 16443662549) (lf 113261375242286))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 118761685827734) (lf 3391803)) (node (lf 6493974569610265067656) (lf 103366643826842) (lf 8265136760400524181660) (lf 3482023)) (node (lf 102815008792731) (lf 5973286921) (lf 110016824881924623227781164) (lf 128653330300956)) (node (lf 53328528777241) (lf 62128917192781) (lf 1711436585663037500) (lf 123157785346106))) (node (node (node (lf 9887797121270329483274) (lf 138554706460786) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11745452199) (lf 1008925627905638600) (lf 3293509)) (node (lf 10403094675) (lf 95509714816837451367415836) (lf 123709555343520) (lf 3383707)) (node (lf 8043618172539944263826) (lf 50033081278475) (lf 1974447) (lf 10604036126)) (node (lf 319523) (lf 132506252353681) (lf 3326211) (lf 15704342592)))) (node (node (node (node (lf 1335435) (lf 131955220676686) (lf 1335435) (lf 1335435)) (lf 11745419399) (lf 1089990970954113170) (lf 3391773)) (node (lf 43432789794823) (lf 63225878454323) (lf 53332555816989) (lf 3473755)) (node (lf 10671546515) (lf 696387) (lf 6912794663) (lf 10603446296)) (node (lf 1302559) (lf 7315628109) (lf 134706483716307) (lf 1335397))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 5973401683) (lf 3326247)) (node (lf 113811198697607) (lf 11946737814) (lf 121510733455517) (lf 3359083)) (node (lf 50029859676187) (lf 118211393167559) (lf 130307900137643) (lf 86871887822876)) (node (lf 18144022470681) (lf 14027448523) (lf 942183) (lf 11677769774))) (node (node (node (lf 5033517067) (lf 16242221170) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 53332287348809) (lf 3326269)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 9298167940976408625308) (lf 3342709)) (node (lf 102814874558603) (lf 13490512009) (lf 139104127639757) (lf 10603487262)) (node (lf 35736342700049) (lf 123709085573325) (lf 139104597410012) (lf 128655343566906))) (node (node (lf 112709673787531) (lf 35737416622125) (lf 1558296054712647754) (lf 3162443)) (node (lf 12013723795) (lf 139100905906333) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 1286173) (lf 120410416455883) (lf 131957100495022) (lf 138549069316126)) (node (lf 1368227) (lf 63228026200147) (lf 3547567) (lf 13825065027)))) (node (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 7046766631) (lf 7852466261) (lf 3440927)) (node (lf 113809185431691) (lf 16308986035) (lf 53332555767837) (lf 3318163)) (node (lf 118208171532423) (lf 1876169) (lf 62129454243881) (lf 524312)) (node (lf 1288047087694561294) (lf 14832771277) (lf 134156727894194) (lf 16107462768))) (node (node (node (lf 1122313) (lf 15369764960) (lf 1122313) (lf 1122313)) (lf 8633913991695749628042) (lf 5839052823) (lf 3457327)) (node (lf 7600842271574581174410) (lf 1414163272303001626) (lf 139103322218709) (lf 3539307)) (node (lf 50029859659795) (lf 117661167575174) (lf 1941613) (lf 10469507100)) (node (lf 18144022437905) (lf 936862535504150670) (lf 16443580633) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 16107044966) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 12691760790363645214744) (lf 3440961)) (node (lf 1812127763) (lf 33539064504349) (lf 1585320401323098144) (lf 3187075)) (node (lf 120407194820755) (lf 15638143177) (lf 139104396091565) (lf 10603724830)) (node (lf 88521357631633) (lf 132506252353743) (lf 1139544861982818492) (lf 548928))) (node (node (lf 112711552868493) (lf 62126769446959) (lf 121510733439179) (lf 3457359)) (node (lf 14161436819) (lf 35738221944865) (lf 860261) (lf 9664225296)) (node (lf 85837127663781805736230924) (lf 129207314800843) (lf 1657386792527724592) (lf 12483584058)) (node (lf 368675) (lf 120410953392339) (lf 3195149) (lf 835651)))) (node (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 14564368595) (lf 3178789)) (node (lf 96217938927759) (lf 4094074931) (lf 68725718556701) (lf 3490145)) (node (lf 48929945346069) (lf 125358554317000) (lf 1925227) (lf 14630469656)) (node (lf 88521357582479) (lf 14832738445) (lf 2007157) (lf 16912769148))) (node (node (node (lf 13422895238) (lf 133055940280416) (lf 13422895238) (lf 13422895238)) (lf 7315267629) (lf 119311441649815) (lf 3277107)) (node (lf 44531361898509) (lf 103916399583387) (lf 139103322218653) (lf 3285391)) (node (lf 85231410240267290920763402) (lf 4899528713) (lf 68726792478797) (lf 119857237147676)) (node (lf 53328528793617) (lf 53331750412361) (lf 16376463576) (lf 12482797626))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 15101272279) (lf 3547567)) (node (lf 5570256915) (lf 35738221977629) (lf 123709890896033) (lf 3416479)) (node (lf 120409073868947) (lf 1663051) (lf 8855504637150434525356) (lf 119857371365406)) (node (lf 88521290514576) (lf 132505178579089) (lf 3195139) (lf 15033172032))) (node (node (lf 1171471) (lf 35737416572945) (lf 120960977617098) (lf 3162451)) (node (lf 46732801155093) (lf 175926222913568) (lf 1908965) (lf 123154966773776)) (node (lf 103914654638221) (lf 981897982156300426) (lf 132507057856721) (lf 13825064995)) (node (lf 10773348927599370633250) (lf 133605361377491) (lf 3522833) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8a434c3ff0885 0x1bd2435c2790506 0x21ae43586f104ee 0xc7a436c3c1074d) (w 0x1b9c354486f86a2 0x21c637386128d53 0x1b9c32948738ca6 0x21de43982fc90eb)) (q (w 0x197243cc13d0325 0x21ee17f865d8bde 0x186c17f85ed0cb5 0x21fe09382c690fb) (w 0x18ca440c13d0f8d 0x4f43e648838dce 0x21c434c4885905a 0x1912444c197110f))) (q (q (w 0xf2c38146458dce 0xf2c376488b90ae 0x21d4319488d8ed6 0x22461c8886e911f) (w 0xc7a449c6e70d81 0x187244ac3d107aa 0x1b4435c461d8bde 0x151618885450cca)) (q (w 0x1b242fec6a10bf9 0x226644186c0912f 0x1d2244dc27705fd 0x186244ec831091e) (w 0x1d2244fc6370d8e 0x81c15748a185a6 0x22962d987cc9147 0x136a453c1d10e2d)))) (q (q (q (w 0x652454c3cb03a2 0x22b60e088ab827a 0x25c028828b04a9 0x3c102805b0152) (w 0x22be110825c8517 0x1bfa458c7530eaa 0x4a459c1c1037a 0x6a214dc1f30536)) (q (w 0x1b5c31e48b583b6 0x7fc149861f0c7b 0x22e608c81aa916f 0xfa45dc2d505f1) (w 0xd4422348bd804a 0x227c0ca48bf8692 0x654166887e9183 0x17ac329861905f6))) (q (q (w 0x18ce31986370be2 0x21fe12282490ba1 0xad4461c6450ca5 0x70416a88c585f6) (w 0x17ac31b825e918f 0x232e0cb86191193 0x138c272841f1121 0x1992448c4830902)) (q (w 0x128418886950da2 0x23362d285988943 0x233e17e8873032d 0x234636e86df0d35) (w 0x4a469c3d709cd 0x17c436d48d58f0a 0x2366350869e91af 0x237626c88db8cb6))))) (q (q (q (q (w 0x1b1c33b48df85fa 0x23861f084e68cef 0x18e433cc6a10cf1 0x239612f83ab11c7) (w 0x1952473c88709b1 0x4a474c6dd0dbe 0x1a2a475c14d02a2 0x23be34c88ed8dce)) (q (w 0x191a478c5ed0c91 0x23ce30a86478dbe 0x4a478c8f10d21 0x23b436d47898f12) (w 0x23de3cf801291eb 0x4a3bdc77b0025 0x1ddc009478d8f1a 0x12ec25b831e8eef))) (q (q (w 0x12c41b7848291f3 0x23f646d82fc91f7 0x196231bc5eb0c6d 0xbc42e848c99192) (w 0x23fe10185010a06 0x59e0b4800d02cd 0x5a63ec856d0f45 0xada480c3cf063d)) (q (w 0x1b9c3424903851a 0x184e44986128d0b 0xc7a31dc5ef0c75 0x1a1434c49058962) (w 0x241e36f86dc8d0b 0x69a2f6c5ed0c35 0x1e14102461b814e 0x198418847859036)))) (q (q (q (w 0x140428185d09213 0x214c3cf82049217 0x7fc2f486268f3f 0x189e28185968bd3) (w 0x16c165490d89fa 0x97c4418698921f 0x244e0ae81aa9223 0x1dea48ac4010889)) (q (w 0x7cc1574917814e 0x5543c4491983de 0x6aa48dc15d02b2 0x247e0ac891d814a) (w 0x6aa48bc9170fb1 0x16942cb49218162 0x235e46b86729247 0x692492c8c905f9))) (q (q (w 0x24a6087892782ae 0x1a64495c6e70ce5 0x1a32497c3ab125b 0x16942df49318dbe) (w 0x24d633b86189267 0x24e60cb89378756 0x1d3249dc37908fd 0x1d1249ec2d505a6)) (q (w 0x1f4a49fc7cd05a6 0x1eea4a0c74b05a6 0x65a4a1c73305ca 0x1dcc009494590fa) (w 0x246648c8012928f 0x16523c0c7810025 0x62a4a4c4fd0a06 0x11124a5c4c305de)))))) (q (q (q (q (q (w 0x7bc108494d87f6 0x16cc2d78822929f 0x1d9c096874492a3 0x17ac36249538f9a) (w 0x209a4abc57912ab 0x25663a088410926 0x256e28083990ac1 0xae2373c6e70d5d)) (q (w 0xbfa4aec2dd0442 0x232417f495f84ea 0x15d444986ae92c3 0x21d435749638a4e) (w 0x12141c983808d5f 0x23a417d49658902 0x45c088801292cf 0x25ae46182b692d3))) (q (q (w 0x74c38e496d85f6 0x25c636b85da92df 0x25ce0ff80050c3e 0x9824bac21d0446) (w 0x223c17e49778442 0x176c002497984ba 0x241c36145db8bba 0x25ee21084ce8bbb)) (q (w 0x192a461c8c30571 0x13f427945ef8bde 0x191436d44f383ea 0x6a24bec2b70c97) (w 0x224c339497f815a 0x1b142f586588ce7 0x1b162a485ce8bd7 0x11fc449c4ad1209)))) (q (q (q (w 0x260604186fe920b 0x1ac24c1c6c70d65 0x226412e46b18dbe 0x198436b867e9133) (w 0x19be36b866e8cff 0xda618883690cc2 0x251a4c2c3d709c1 0x1c1a4c3c0ad0162)) (q (w 0x9dc4c4c7b704ea 0x21ac4c4498b84ae 0x263629c85ca9313 0xc7a4c7c5130b7d) (w 0x1124222832f08b2 0x264e1a583349323 0x111a4cac449088a 0x12124cbc45d065e))) (q (q (w 0x14e42bb499987fe 0x2676253831e9337 0x267e22c84a509c1 0x11224d0c2dd0e6d) (w 0xc7a4d1c02f0066 0x2b448b49a5884a 0x117418f49178fb2 0x92c17849a788b2)) (q (w 0x26ae19984489353 0xc7a4d6c1d909c9 0x8843de49af88ca 0x26ce27985349363) (w 0x16fa4dac421063d 0x12944ce49b78b5a 0x144c2cf85be933b 0x26ee28e85be9373))))) (q (q (q (q (w 0xaba480c3d31201 0x69407989bd929e 0x1c4400949bf821e 0xec61d884428e23) (w 0x17c62f886db0b95 0xc4400289710cc1 0x25c62b584f08cc3 0x26da4e0c3e1063d)) (q (w 0x69a4e1c5bf0a06 0xa5c15749c58126 0x139c1cb84e2938f 0x272e14b82ca9393) (w 0x2736272835109c5 0x273e40a81330e79 0x159437c82750f4d 0x76c0d349d19312))) (q (q (w 0x13f427849d38126 0x23f647e84d689e3 0x132626483190995 0x1b22265c3cb09b5) (w 0xffc22249d58d42 0x12c41b9848293af 0x276e214859493b3 0x11124eec4a90ba5)) (q (w 0x32a4efc4490696 0x4a4f0c397073e 0x12024f1c1130236 0x64a4f2c4850726) (w 0xa5c2ce49e78212 0x27ae36f861493d3 0xd9e1b083670cc1 0x279c4f6c8f30571)))) (q (q (q (w 0x117c22249ef825a 0x27ce12885ce93e3 0x120423f80610701 0x27de17282fa93eb) (w 0x138427181dd07d5 0x1a2a4fcc319062a 0x13522f8c46f0be2 0x27ee1e083a9125a)) (q (w 0xfa4fec5390a49 0x1a324ffc027069e 0x11cc43c868d93d6 0x118c4d749eb827a) (w 0x27061ed89c0935f 0x28061b2812f08e5 0x11bc35986c70d1d 0x136a359c3650a56))) (q (q (w 0x28160ca8a03910e 0xfa503c12d0325 0x8e06880cd0046 0x135a504c48d08e5) (w 0xbfa505c47111de 0x275434f4a0d90d6 0x283e14b859693ab 0x284628a83c90ae5)) (q (w 0x1eaa509c149034d 0x6ec3894a1587fe 0x136c49683a6942f 0x26ec2a682049433) (w 0x280e50181928a9b 0x15362d3845b0a99 0x1cca50dc3c10ae5 0x6ec0e38753028a))))))) (q (q (q (q (q (q (w 0x287e11989ca943b 0x135a510c5b30f51 0x15345104a238d36 0x15363d987b10ee6) (w 0xc4250bca170ea5 0x74c38946698cd2 0x289e05381aa944b 0x16fa514c8e90b95)) (q (w 0x16cc3d9457f8afe 0x28b622887129457 0x172a517c3b9074d 0x1e8416e82b70c96) (w 0xa34079801302c2 0x1dcc4758733024e 0x221e443819291d7 0x1a8c518c65d13ed))) (q (q (w 0x28d616e87329467 0x28de22180310889 0x135a51cc2d50f45 0xb7415b4a339466) (w 0x28ae51587a89477 0xb7451ec2c50f41 0xcd42214a3f859a 0x13542258a41946e)) (q (w 0x28842b487a70782 0x171436e86df0d36 0x1ecc3dd85950b3e 0x6ec09e8a028dbb) (w 0x40c08c87130ea6 0x1e8422184490896 0x14dc29686dc9487 0x1eec246854b0f6e)))) (q (q (q (w 0x1ec42a6831f0a9e 0x152e1e085768a5b 0x138236ec45f1375 0x291e5108a4588be) (w 0x14b43d68a498f66 0x1ec418f839d0732 0x11fc3d5452d8a9a 0xc7c1ce83950a5a)) (q (w 0x812296c7b10a9a 0x13622a6c7b10ee6 0x7042388a4b91de 0xb5451e4a4d827a) (w 0x154c2a64a3d859a 0x29461fc8a20949f 0x14b43d88a4f063e 0xb243d0452d8f66))) (q (q (w 0x294e1ff8a20949f 0x29561ce839909c1 0x1712332c6650621 0x16fa52bc5730bba) (w 0x28e43d04a598846 0x1b8c2e48a5b852e 0x167c2ce869f0d42 0x16542d287bb091a)) (q (w 0xf04520844b09aa 0x12343db85690f4e 0x29762ca85a50f76 0x49c50e8a030ea5) (w 0x112450f81030232 0x1dcc19a80131486 0x290e52087130896 0x1a8432d8a5b05f5))))) (q (q (q (q (w 0x112c24684d50d3e 0x296e520871303a6 0xb3452fc65b05f5 0x1eec34f85d10d42) (w 0x1e8c0e98a5b09b6 0x268c08d82af0b76 0x1c4c225852d1486 0x1edc3d383c11482)) (q (w 0x4f43d04a438ad2 0x1d4c16581bb1406 0x40c077811101da 0x290c00483350892) (w 0x29041e0844b0e26 0x1edc2b485330f4e 0x16942e74a4394ba 0x297634c84d894b7))) (q (q (w 0x25a63b98969142d 0x71c50bc9f70f45 0x1a7c350865b0e26 0x29041e0844b09aa) (w 0x1ccc3dd85690f4e 0x11fc24384b31126 0xc7c52187ab06e6 0x290234fc7b70f62)) (q (w 0x1eb422f8a438ad2 0x4f415d469f8d3e 0x298e4a187a294c3 0x298a532c4e1097a) (w 0x29941cb84e303b2 0xdcc253847e94c7 0x1ecc34f8a2094cb 0x299e0ee86f08d3f)))) (q (q (q (w 0x13a2534c13d08e5 0x299e1dc83c514ce 0x11fa333c6670621 0x117c5204a6b86e6) (w 0x1a7e2b1869e94db 0x29be1d4892d09b1 0x136a33fc67f0621 0x116c521492f925e)) (q (w 0x1a4635086909487 0x1a7e34f8a431455 0x1a2a350c1610909 0x21d617d868b90ea) (w 0x173a521c4591481 0x173c3dd4a71896e 0xad2539c487091a 0x1640d44a75851a))) (q (q (w 0x1b745104a77834a 0x1ecc34f87b10b1e 0x8441574a798ac6 0x29ee0d587528423) (w 0x14d41c983911489 0xfe418f8a790a5a 0x29e63d8869f1456 0x29f63d885910db9)) (q (w 0x111c15780330421 0x29fe04281948423 0x812540c3210755 0x1dcc10889e3045e) (w 0x29e453e845f0f62 0x8462b1869f1456 0x1dce04289370329 0x13c249bc1031145)))))) (q (q (q (q (q (w 0x7cc14e44f183ea 0x16b628185ac853b 0x8da11ac1f10469 0x14042af423783e2) (w 0x147627f851c8abf 0x15722b0c5010ac1 0x29c4c3455d8a02 0x25c60fa8970930f)) (q (w 0xdb2196c3030659 0xc141b5436d860a 0x8960f4822486d7 0x168a28cc4f70a31) (w 0x7ac14945a389f6 0x151e27c85468527 0xfd22a1c4f90a85 0x79c10643f5860e))) (q (q (w 0xcae181832a841b 0x252a277c1ed09dd 0x7ac45b407980f2 0x252e25c89f8916f) (w 0xd9a0f4c1e912e9 0x17940024367860a 0x179e2f380048bcb 0x122efc5df0009)) (q (w 0x178c00245e18bc2 0x38e30080e2800b 0x7fa2f1c61f03fd 0x188c0ff46018c42) (w 0x7fe31281fe8c3f 0xc42153c643054d 0x1b4c2da43118cc6 0x183e36f860e8b6b)))) (q (q (q (w 0x38a303c6d50c0d 0x1b1c2fd40e38daa 0x17fe32f85fe8bf7 0x1842304c65f0c11) (w 0x1b5c33546118cbe 0x188e36b86288c43 0x177a2fbc6d90bed 0x1b6430045df8db2)) (q (w 0xc4636c83108c03 0x19922f0c6d10bc1 0x1afc00246258da2 0x187e35f861e800b) (w 0x1792314c6970d01 0x1a5c33345e58d2e 0x17e632885f88c87 0x1902317c6510c5d))) (q (q (w 0x194432746418ca2 0x179e32885e68c9f 0x4a0f7c1ef0025 0x7c400941f583ea) (w 0x7ce0f9801283e3 0x4a100c2010025 0x1e3c00946518efa 0x198e3a880128cbf)) (q (w 0x4a332c7930025 0x1e5c00946678f36 0x1a0639880128cd7 0x4a34bc7950025) (w 0x2c10240138dde 0x3e00782048017 0x13ba008c0110409 0x25c2102c4f50612))))) (q (q (q (q (w 0x6bc4f744ef89fa 0x1b1e49886748d7f 0x1112368c1331475 0xc7c51584590556) (w 0x844278859b0f62 0x29443d8831f0b4e 0x1b4e3d8831f0f66 0x1b5615b864b0b8d)) (q (w 0xaba36bc025129d 0x2c0f946d98056 0xb4c17d46df801e 0x1cc609987328ddf) (w 0x1d4624384bd08e2 0x16523bec45f1441 0x1e4e108878f89e2 0x11bc349865d142d))) (q (q (w 0x6b42b287a706ca 0x12f439984871392 0x1eec1f683db09c2 0x26ec1ed84e111f2) (w 0x8443da86d30f62 0x1eac3d987930efa 0xf6c1e7856e8f27 0x1e5e14b87a08f2b)) (q (w 0x1eac37285ef0da2 0x167414685a50f76 0x1e6e108879309e2 0x1e6c2e482dd0f2d) (w 0x167c24384bd0e66 0x16743c985a50f76 0x1e5e369821109e2 0x13841e78a411441)))) (q (q (q (w 0x1df436987b30f2e 0x28d42e447978f66 0x8d23cdc487097a 0x3c44de497180be) (w 0x91417a49758012 0x49c4e582c713c7 0xb1c02f816493df 0x17241668a63147e)) (q (w 0x27bc23888ed0db6 0xb1c122823493df 0x3407a89f98596 0xfb43d589ef142f) (w 0x12f439984870f76 0x1b6c476875093df 0x1eac4f787a10f36 0x14a23a8c7bb07da))) (q (q (w 0x17ac2bb42b38566 0x1e54270479b85fa 0x84436985a50ea2 0x1e4c3cb85910b3e) (w 0x291a108c7b30efa 0x129c3d9847f0722 0x1df61ba84828ea3 0x8443d98a530ea1)) (q (w 0x10844ed42118da6 0x165c211859c8da7 0x1e4e49a81948ea3 0x49c0d34795875a) (w 0x276e34684748f2f 0x27be2e982510abd 0xb8c2f44a3594e2 0x172c47a84729477)))))))) (q (q (q (q (q (q (q (w 0x28fe16e84930266 0x291e19383230cc1 0x5140d380510309 0x45408781f494a3) (w 0xb542f582fc94a7 0x29e62498a0094c7 0x1cca53ec9550aed 0x3c42044a6794ce)) (q (w 0x2a1607b84089507 0x402543c4eb0b39 0x3960d2818501ca 0x1a9e10285e70d4d) (w 0x12f41ee81dd09c9 0x2a2e02d82349513 0xa34546c3ed0b31 0x1e4e3c983a8951f))) (q (q (w 0x240b54a91810a 0x2141e287929527 0xa341f68a86952b 0x2a560db8a94950f) (w 0x2a5e089811b128d 0x29141ff839108fd 0x241c2e44a99894e 0xd9e1f983669537)) (q (w 0x11c254ec65d05f5 0x235c1d34a9f91ea 0x235e29c83650b8a 0x17c2550c8e90b91) (w 0x11c22f8c53906ca 0x16bc3d94aa38d1a 0x2a9e1088aa58f72 0xeb254fca9f0b91)))) (q (q (q (w 0x19741804aa98cee 0x21cc17d43018dca 0x21aa556c1931557 0x40c2234aaf83ba) (w 0x150c32186ba9563 0x2ad604c81a89567 0x12040768061128d 0x2ade2228a3708fe)) (q (w 0x296255cc9070b8d 0x29664fa857d8afa 0x173a55dc1270325 0x2af62d589ef93de) (w 0x173a55fc1270901 0xd7c23f4ac18b56 0x2b161f684449587 0x2b1e17f85eb0af1))) (q (q (w 0x2b26097849308e1 0x11224bac0f712e9 0x8ec2a34acb805a 0x19fc1fa4acd8a4a) (w 0x2b3e1b2846e8cff 0xc7a568c8d909a9 0xbea260c4c10986 0x14e42e24ad383a6)) (q (w 0x110c078840c95ab 0xfb42384ad7888e 0x1e8a56dc12715b3 0x18a43524add83a6) (w 0x149406f820507ea 0x23b43738a0908de 0x1a9a102c5c50db6 0x1494022801b01be))))) (q (q (q (q (w 0x6e1d4847308de 0x18a62d483f90b29 0x128a352c3950701 0xdb2251c6250d2a) (w 0x1261d583a70092 0x2ada34ac321088d 0x54426746a787fe 0x234426b4ab79332)) (q (w 0x1a8a570c5c915bf 0x2b9616a8ae3953a 0xdf41898315156d 0x266255bc3ff0d3e) (w 0xdf42414ae782a2 0x167c2cb4ae982c2 0x2bb6473819295d7 0x8cc577c14f0591))) (q (q (w 0x2bce4e084e495e3 0x15ca50bc0f7142d 0x138a1dec3bd0a82 0x2a9a22ccaf308b2) (w 0x2b5a57ac4e107c2 0x120a57bc3150692 0x3407a83818702 0x2baa57cc9f50816)) (q (w 0x2a8c0c94aeb89d6 0x41c04589729547 0x8f416f8281020a 0xbec17f8193032a) (w 0xc7a57dc65d0c3a 0x26da257c4b3095e 0x7443784afd869a 0x69c4b487130126)))) (q (q (q (w 0x6b43d48753034a 0x124337890895ff 0x2c0619884468093 0x2c0e1d486730aed) (w 0xb7426c88d10b95 0x15542e74b05893a 0x2c2614e82ae960f 0x2a02585c44b09b5)) (q (w 0x2a060d5844700fe 0x2c36230845b063d 0x2c3e24a844d09a9 0x26da588c67106d9) (w 0xe5c4374b138852 0x146c4db486f884a 0x4840cb4b15862a 0xb5417d4b17818a))) (q (q (w 0x2c6e0a684809633 0x286258ec2d505f9 0x112c190843b1586 0x154417585d49587) (w 0x175415f8534963f 0x27661b989d90a9e 0x2c8618a8353136d 0x2c8e43580851289)) (q (w 0x4642228adb1501 0x110c190886c95b7 0x11b61f6846d164b 0x15ca593c295055d) (w 0x1a744aa85c51372 0x2b6a4dcc69b120e 0x175256dc92b11da 0xc545534b2985de)))))) (q (q (q (q (q (w 0x298e5318578954f 0x1532506ca0d0f45 0x124c5334b2b85de 0x21ec33d4a67890e) (w 0xd9e1f78366965b 0x11ca1f7c2d511f9 0x16ec2cb4b2f91de 0x1e8451c82b49663)) (q (w 0x864598828d052e 0x28e6230852d0a6a 0x253c09e802b14f5 0x164c4e582af0f42) (w 0xd7c0938a390a66 0x17bc476846f08e2 0xf0426a86a30d32 0xfb422585630f6e))) (q (q (w 0x1ea4230869f087a 0x123455287b30b66 0x1ea4230869f142a 0x285655287b30b66) (w 0x28e634f834d0885 0x1364512ca250f45 0x153253dc9310d36 0x2972599c9cb045a)) (q (w 0x4f43a98aff15b6 0x11c40938b330f42 0xf0451c83ed14f6 0x285421685630f6e) (w 0x288455287bb091a 0x259c2e44a5d8f66 0xa5c11682c492cf 0xb3416a87a114f7)))) (q (q (q (w 0x153438981d312ce 0x29742df859f0f46 0x1eec50a8aa5091a 0x28ac1ff8a3894bb) (w 0x2adc54b844495b7 0x1eac51586a707fe 0x1eb43dd8a1514ba 0x1cc45054a15954a)) (q (w 0xbac0e984c30f42 0x296c2e88a7307da 0x1a7c389854d0f46 0x1ea458684610a9e) (w 0x1ec422587b30b66 0xc4c263469f8b4a 0xbbc51c89bb07f2 0x154452d85d10ac6))) (q (q (w 0x16fc23487b10a9a 0x1ea42d287ad0d3e 0x296a34fc7b30b66 0x14b63d8852d1126) (w 0x16fa398c4611455 0x1eac296873115b6 0x2a9450a85a50d3e 0x74c16a88748a5b)) (q (w 0x1a7e3d1846f0f42 0x16542cb83ed052e 0x1602398c48d154a 0x15662ac8a158512) (w 0xd9438985bb0e61 0x14b43dd87b509e2 0x2cac39947318f5a 0x2976243848f0ba6))))) (q (q (q (q (w 0x11bc4988add1445 0x15ba55bc3ed0896 0x165455b8a730aaa 0x1ed41b283a309e2) (w 0x2ade46d84da94e7 0x1ec45868a730e25 0x1cc45158aa50b4a 0x1c4a398c7ad0a5a)) (q (w 0x165c1f682970d3e 0x1a7e2468aa50b2a 0x23b4237846d08e5 0x14e42b986c11256) (w 0x11b624683650782 0xd9427885b90d3d 0x275426c469f8f6a 0x23b4208846e94e7))) (q (q (w 0x141c26a86db040a 0x11b446b89b90b8a 0x12341b283c10a72 0x142c5174205885a) (w 0x1a3c35985810cee 0x11bc10c82490486 0x27a414b83ed147a 0x74c4b382d50f42)) (q (w 0x13c42a687130f46 0x167c10287b70f66 0xd9455285830b7e 0x1eec34f848d0f6a) (w 0x14dc2e842059456 0x255417d8573059a 0x1364351869d0cba 0xf0438987a303a6)))) (q (q (q (w 0x2a942d285bf0a26 0x2b741668a9c88db 0x1c4c3d185d10d26 0xc7c1f6855508de) (w 0x146c27886290b2a 0xd943d8846d0f6e 0x8142d285bf0f6a 0x169452e8a2b154a)) (q (w 0x1eb45528731040a 0x16dc3c742058a5a 0x17142cf878e88db 0x14e426a869b120e) (w 0x54454b469f8782 0xb7419087330892 0x17bc49582b7074e 0xffc26a86a30d32))) (q (q (w 0x11fa398c127154a 0x1532517c39d072a 0xee41e186f10ab2 0xaec29185c495b7) (w 0x1a8c34d85ef120e 0x1e8456d84d50e62 0x13c42ce828d052e 0x1a7c3db878f0b3e)) (q (w 0x49c22587b508da 0xffc3d88b0d13ca 0x12c452d469f954a 0x28bc34f87bb0e63) (w 0x2a943d883ff161a 0x1eac29687ad1456 0x40c224469f840a 0x49c2258ac31406))))))) (q (q (q (q (q (q (w 0x2b6c3db478f8902 0x6ec236878f0782 0x120438981490ea6 0x11b63d883ff161a) (w 0x119a3c7c8d90d69 0x28aa561c3130632 0x1eec24e873308da 0x1eac29687ad154a)) (q (w 0x11b634f8487040a 0x28be1ff8a2f1619 0x28aa56dc8d909b5 0x121c2368a5b145e) (w 0x8143d587b10d3e 0xd34520446d954a 0x2b761cb831e8d3f 0x13c4595c2ab0b39))) (q (q (w 0xb1a599c3ff088a 0x2ccc5154b35852e 0x8143d5846d154a 0x28bc39842058a5a) (w 0x155c2e8446d961a 0x1d4c59186f08a5b 0x4643d181ad03ba 0x111c27384cd0206)) (q (w 0x2a9c2d987a9148a 0x139c55784cc8e63 0x2a142cb4a2f948a 0x11a43984a858b2a) (w 0x1ecc1a9834d0626 0x2a94102821108ca 0x1eac4348a20955f 0x11943d9834d155e)))) (q (q (q (w 0x2abe55282050422 0x291427381dd0999 0x6e404288ce9647 0x1d4c378886b147a) (w 0x2a5c08c83e3045e 0x111c39885910206 0x1eec23283130886 0x1ecc2a687a30e26)) (q (w 0x19ec1d5454d8422 0xbfc3a9865d010a 0x133437881ad03b2 0x29145178b2309ce) (w 0x1e8c2a683210692 0x8442328313154e 0x16fc5158205154a 0x2a94102821108ca))) (q (q (w 0x23b4373801a8a9b 0x171428386db1256 0x14e41b288d714ae 0x1dc43d2854d0f6a) (w 0x16fc2cf87bb0b06 0x2a941088465155e 0x259a00dc7ab040a 0x6b4398c7a31286)) (q (w 0x21a4255834909ce 0x16fc2cf87bb0d4e 0x235e515821108ca 0x235a4a1c1ad12cd) (w 0x81400d8aa5155e 0x6b40ee87308037 0xee41e286f109ce 0x16fc2cf87bb0036))))) (q (q (q (q (w 0x8141088465155e 0x6b4506401b954a 0xb5459a87a08e63 0x5ec0c087a312ce) (w 0x111246bc1ad154a 0x28be1ff8a0d9656 0x814552821108ca 0x238446b84cd1442)) (q (w 0x158c3d984f115ea 0x1edc28d85bf0b3e 0x11941898aa70036 0x1eec1028aa50422) (w 0x8441a98a488037 0x1cc246bc205154a 0x1cc627084e307c6 0x1eac46b8a670a99))) (q (q (w 0x119400d84870f76 0x153655282050422 0xf8c32c886b14f9 0x1ed429c84e10e62) (w 0x121c2328a670a9a 0x1eac55282050422 0x2bd22a6c01b0f76 0x28aa398c21108ca)) (q (w 0x1cc43db854d0d4e 0x844232801b090e 0x1a4a00dc205154a 0x1d4c097847115f6) (w 0x1e943d781190f46 0x6b428d87b70ee2 0x12a43d584bf0e66 0xd34223871309c2)))) (q (q (q (w 0x16942df835309ce 0x81410884650036 0x16fc51c83ed154a 0x2a9410884650b4a) (w 0x1ecc510801b040a 0x16fc28d83a30ade 0x844232801b0b4a 0x13842438aa5040a)) (q (w 0x6c2d285bf06a6 0x2a94102821108ca 0x2840eb81a68037 0x4cc3a98733040b) (w 0x6a22a6c127027a 0x1bc450e80a112d2 0x6ec0e8875315fe 0x1e9a398c42d035a))) (q (q (w 0x1c4a399c01b0ad2 0x16ac4dd47318e62 0x25c4a34771862a 0x19bc1b547a3813a) (w 0x15442e8436b9212 0x235e55e831e8cdf 0x251e4498ac1063d 0x120a4b4c0ef058d)) (q (w 0x1cc43d44a1d895e 0xc541978ad69473 0x295e18a84c6947b 0x17a2533c73109ad) (w 0x6aa53ec27d0502 0x4f43a98119130e 0x1e845058127130f 0xffc20182970f56)))))) (q (q (q (q (q (w 0x13c42ca859707da 0x1a6c48385c50b3e 0x1e9c51587b50a72 0x28e2557c7bb0036) (w 0x1e9c55787b30b66 0x1b342d14a398036 0x289426b46cd8c86 0x2a943d687331472)) (q (w 0x261c3d04a258f6e 0x1eac2388127052e 0x165c1f683ff0806 0x1a6447684f10b2a) (w 0x1ccc2d2801b0f4e 0x1e9c5338aa5144a 0x26924c3c7ad0036 0x261c5154a258726))) (q (q (w 0x1b9430e8878930f 0xa9420b86cc9473 0x172c2e283c7054b 0x1ed429c89b91422) (w 0x112c3d287af0ad2 0x1a6c483869d12aa 0x1edc2c1801b0f4e 0x2a944c387b30f76)) (q (w 0x58450f4a678f5a 0x100c0898444955f 0x2b062d38594957b 0x1e843a98a390b89) (w 0x27a408181190b3e 0x171251cc4450b2a 0x271a152c5cb054a 0xccc2208af5929e)))) (q (q (q (w 0xd7c2a683b70f42 0x28e41f6846f08e2 0x26622a6cabd0f46 0xccc1d9859d11d6) (w 0x15343d5886907fe 0x1bc415286db11da 0xee41a083cb078e 0x13c429c873109b2)) (q (w 0x16cc3d485690f6a 0x1edc2c187a50f5e 0x1eec53387b30896 0x2a943d6801b0f4e) (w 0xaac22343b3930e 0x26ec278834d0b2e 0x1eb43d88a2d0f52 0x2a941d985a50b7e))) (q (q (w 0xece39989870896 0xecc00d85650f4d 0x153620184448767 0x9ee13d827f116d) (w 0x165a13fc3931369 0xdbc58646f1851a 0x1ec435383ff08fe 0x2a9400d87a7090e)) (q (w 0xecc3dd848d0f56 0x101458d47318f5a 0x1cc63988a2a8e67 0x1cc23d0c41f0819) (w 0x1eb63d683b314ba 0x1eb455285a50e61 0x11b435347ad8f56 0x2a941d984870f62))))) (q (q (q (q (w 0x15e21d9c7ad0e62 0xf2c26586a793aa 0xece1d98a2a8e63 0x1ea23d6c29b058d) (w 0x1ebe1d985b108be 0x1ebc3dc84650421 0x43c0d247b58766 0x24044d784e68f6f)) (q (w 0x16c451e87a88f77 0x23c415c48eb8b06 0xa2e3d8828a930f 0xd7c03189eb149d) (w 0x40c54b828b076e 0x16cc3d4832f132e 0x121c27381ad0f56 0x2404108846509c2))) (q (q (w 0x6043a987b1154e 0x138426681d902f6 0xc4c232855d09ce 0x2a9c4808aa50422) (w 0x15943d987b10766 0xa2e00d87a70ad2 0x1d4e1ff832f0885 0x2a9410887b51442)) (q (w 0x1e9c1d987b30516 0x1ebc3dc428b8036 0x138447588f88f57 0x2a9c48087b90f56) (w 0xa2c3d8801b0f4e 0xaac4cb47ab8766 0x2a9c2d28a850b2e 0xecc3d582110516)))) (q (q (q (w 0x6c3d3856909e2 0x1eac2548a488f57 0xecc55389010516 0x6e3d8801b0f4e) (w 0x139c272846511f1 0xece33c86b48517 0x16b21e7c3cf135d 0x1a9c26d47a7884e)) (q (w 0x1eae05081a88d4f 0x7ba3d7c13308e1 0x6aa017c02f01e2 0xccc22347b1822e) (w 0xfbe24683ee8f67 0x9723dac4870b91 0x127451948eb8432 0xb9424e88fc936b))) (q (q (w 0x288649583aa93d7 0x28ae24688dd1639 0x2c72516c2dd0b95 0x8cc1654a299452) (w 0x28e62f5899a9467 0x292609a81390bcd 0x178a527c2e105f5 0x2c7252ec26f04e2)) (q (w 0x1792533c2d51186 0xc7a54bc1370276 0x1384552c4bd0972 0x151e1c68546954f) (w 0x7fa57dc2cf05f5 0xb2257fc26f04e2 0x107c2ca4b1b82a6 0xbb42ea4427884e))))))))) (q (q (q (q (q (q (q (q (w 0x2cae17682c89647 0x2cce0ea82751455 0x2cbe09e8b2f09a9 0x69a59bc41f0811) (w 0x107c5414b3983b2 0x2cee477846e9507 0x24b41d44b3d89ae 0x2d061ec84e4967f)) (q (w 0x6325a1c9ff0191 0x8a073c18901ce 0x111a068c0d106b6 0xb125a2c1a9005a) (w 0x1f25a3c2c901e6 0x1f60c28187049e 0x6525a4c13312b9 0x192c4c64b4b825e))) (q (q (w 0xeda325c2dd12ba 0x12025a6c333013a 0x2c4c2df4b4f9126 0x26de28e89b69627) (w 0xbe221802f088d 0x22664cd82211131 0x111a5a8c8c305f9 0x3bc0f94b538f42)) (q (w 0x120c2108adc81df 0x4444934add890a 0x2d562008994924f 0x2c725abc3ff0b39) (w 0x1e225acc2831472 0x1c7a5adc1170222 0x72417e4b5d83a6 0x107c2234b5f85a6)))) (q (q (q (w 0x15825b0c3331356 0x4440d24b63873a 0x1c74088871096cb 0x2da60ad81a696cf) (w 0x25ca5b5c94f1611 0x131a5b6c20b0412 0x2dbe2e985d1073a 0x16fa5b8c49d0c95)) (q (w 0x223c12d4b738896 0xc2427a8972911f 0xd5c1a6844692e7 0x2dde2e685ac96eb) (w 0x2de6124825300c9 0x1124222802d1325 0x2dee2de85809327 0xdcc241839d0a69))) (q (q (w 0x1586128856096fb 0x2dfe5b5802b1611 0x11125c0c05b046d 0x10942224b8381ee) (w 0x9d458e4b8587f6 0x45408788d4970f 0x102c21084829713 0x10842054b8b8d42)) (q (w 0x2e3e2788596971b 0x2d3a5c8c4af03c9 0x24025c9c31f07fa 0x13925cac4e70972) (w 0x156c2ea4b97944a 0x16945388a848ab7 0x2e661a6833694e3 0xcda5cdc5390b8d))))) (q (q (q (q (w 0x5140d34b9d8696 0x4c407c8174973f 0x4c62d28a0e81f3 0x1f6c5d0c5b30fc9) (w 0x21c04886ec9747 0x1d6c04186f8974b 0xf142bc4ba5974a 0x2cfe59f84da974f)) (q (w 0x1bd25d4c2e50e81 0x2eae3ef8757037e 0x1cea5d6c1470349 0x2ebe3e0875b025a) (w 0x1f443b5812d0e91 0x2ece24e84d69763 0x13325dac5b310ad 0x2ede27084e702f6))) (q (q (w 0x205a5dcc3c10751 0x2ed44104bbb8b66 0x1f640488756976b 0x3c0058666977b) (w 0x2c3bb4bbf909e 0xb2a5e0c7cb001e 0x2ac0d44bc382ba 0x2f1e36383a8978b)) (q (w 0xb225e0c0111781 0x10842064bc982b2 0x3c3314bcb88f2 0xea25e6c7650016) (w 0x19ce1b2899b0ce6 0x2f363b280111799 0x72424983011319 0x443bd430185ca)))) (q (q (q (w 0x2f3e3f1800b001e 0x2f4605280ab0ef5 0x2f4e0aa81590ef5 0xaba5eac4210811) (w 0xf2c4074bd781e6 0x123c3a64bd98786 0x29cc2bc4bdb891a 0x2f7622f81e494e7)) (q (w 0x16fa5efc4ef0b2d 0x11840204be196ea 0x165201ac447006a 0x1cd2020c4450b76) (w 0xea25f1c7c7091e 0xd941d34be59256 0x2fa61b283a897cf 0x6325f5c14316c9))) (q (q (w 0x63625e84e50736 0x2d925f6c4031329 0x2940094b6582aa 0x2d4a5f7c0ab013e) (w 0x6aa5f8c9a30066 0x1a3a5f9c1170156 0x2aa623783211552 0xaba5fac1191231)) (q (w 0x12345054bf7841e 0x2fee1fd831e97f3 0x46404980991231 0x2ffe0ae82c897fb) (w 0x6aa600c02d0355 0x45c6004c03816a 0x1cfc24e88349803 0x158c2784bdb97b6)))))) (q (q (q (q (q (w 0x138c4e484cc980b 0x301e2d285d09393 0x834604c6230d55 0x30361ce855e9817) (w 0x1332546c59f1519 0x2562607c313062a 0x303c4e6495997b6 0x304629c876897b7)) (q (w 0x30362e88c0d0ba5 0x1c3a609c09b04d5 0xf8c18f4c15839e 0x224c2634c1787ba) (w 0x10a4260839711f2 0xd1c00b803a9833 0x25c04e8662802f 0x306e1e084d88077))) (q (q (w 0x160258dc2ed1635 0x30642ea4c1d8a36 0x16bc3b34c198ba2 0x30860308162983f) (w 0x1382611c1d30e1d 0x307c3b64c259382 0x30a61b2875e984f 0xc7a615c36508e5)) (q (w 0x2419a4c2d87ca 0x2cda617c40d15ae 0x11415c4c31961a 0x884441864504ba) (w 0x30d611085269867 0x175261bc48d0ebd 0xbbc2ec4c39890e 0xcc01745d98982)))) (q (q (q (w 0x3dc14e4c3b800e 0xc641f54c3d8b22 0xd944304c3f862a 0x310e08986629883) (w 0x20fa34fc69f0885 0x2462622c72b08a2 0x46445c815902aa 0x31262438a5a988f)) (q (w 0xc7427f84670b7d 0x832233c3170a06 0x1ab431183110006 0x13dc10b85190d56) (w 0x1bb40ea87608007 0x12ac44844f79166 0x312e4d384e69167 0x237a626c3c109b5))) (q (q (w 0x175246fc2d3039a 0x313e1d0807505e2 0x2dda541c43d1505 0x3d45e54b778852) (w 0x1e8e05187a29797 0x2eaa5c4c1191711 0x85400b44f789ee 0xee050803a802f)) (q (w 0x1b7a2acc3df0ab1 0x46c5fb46df8022 0x2bde1a88af69757 0x25ca58ac3171629) (w 0xc1c33f41ed83da 0x1dc618e87708cff 0xdaa366c4fb0d99 0x7344f5436b860a))))) (q (q (q (q (w 0x176610185d892e7 0x313a4f5c1e716d9 0x1c05c4b6d80ee 0x118451e40b7816e) (w 0x2fde2b689948173 0xc02258c4b113b1 0xe7c5b643018506 0x18423d838293b3)) (q (w 0x2f063e58bc096db 0x2c22565c0291595 0x240b14c4f841e 0x22943e14163800e) (w 0x259a629c32f18a3 0x167c3ea8c5585ca 0x29142df84870952 0xd341a4834b0672))) (q (q (w 0x59c39a81ad18a6 0x59e3de81db03ba 0x135a549c0071525 0xf0c3854c5391b2) (w 0xd9451f4c579026 0xe461c8837e98b3 0x111a62dc3ed1329 0x241c4c64c5d866a)) (q (w 0x50c3db4c5f8d36 0x318e0a487dc98c3 0x1cda632c3ed0b39 0x2945cf4c67838e) (w 0x2e4c449877c98d3 0x10841f584e08efb 0x20125c9c3150632 0x22d2635c6ff078a)))) (q (q (q (w 0x2a433148b5813e 0x2f5c0d54c6d815e 0x98e087826504c6 0x14aa132c36508e9) (w 0x5140f24bd786ca 0x2b2447a85c898df 0xd6e1ad803e9593 0x472638c4bd134d)) (q (w 0xaa41624c738062 0x225c0624c7584d6 0x3c00881f4912f 0x7ba63bc4fd0016) (w 0x31ee0078c798022 0x204263ec4230b59 0x193263fc709078a 0x1840b2461f8c3e))) (q (q (w 0x26da326cb470592 0xffc2ca4c818852 0x32161ff8a369907 0x4a609581290bcd) (w 0x127462fcc5f1835 0x322608385e6990f 0x266a645c1530905 0x266a2eec98d0bba)) (q (w 0xba436f4c8d92aa 0xb12647c2cb0592 0x52c1614c91852e 0x11241a589a48587) (w 0x2eac62149a5888a 0x324e23c84089887 0x1bb223dc47b0c99 0x2a342e4464d84f2))))))) (q (q (q (q (q (q (w 0x108c51b4a8d88e2 0x26622d6c7a70b5a 0x2d9a3d3c05f00c6 0x1c425b3c42d022e) (w 0xbe264ac10f022a 0x443884c979192 0x1c8c0058723001e 0x326e21b81969933)) (q (w 0x1a5a4f9c9f30ba5 0x211c008800f0016 0x25542838ba6993b 0x22ac09e86190ee6) (w 0x2d1a3b9c085078a 0x2c0f84c9f844e 0x2c3c04ca18022 0x328e4048011001e))) (q (q (w 0x20b2652c5af0cc9 0x32a64198ca78b5e 0x22ac655c12d0e7d 0x16bc3e64cad832a) (w 0x8840968746995f 0x185432382b5056e 0xd944134cb1995a 0x143c1d54cb3900a)) (q (w 0x32de2d78854996b 0x4f46554cb990be 0x32ee2b3801a9957 0x32f62d885b310b1) (w 0x1e3265fc0871021 0x330600780110016 0x330e0e581c70dd1 0x3316099813d0e5d)))) (q (q (q (w 0x22aa663c12f0e69 0x3302664c25d113e 0x2c3324cc1906e 0x332e422800f0022) (w 0xea25dfc011177d 0x3322471c25d11c6 0x26942404ccd8106 0x21a2667c3ff13ca)) (q (w 0x21a21abc34d06ae 0x2222668c34906a2 0xeb2444cc1b0122 0x9dc17e4cd38122) (w 0x335e0dc872099ab 0x336628482170a31 0x251266dc0911009 0x1b3a66ec2750106))) (q (q (w 0xa8414985a30c82 0x140c27f85be8c83 0x262c43587e889ff 0x338629c8c3499bf) (w 0x2b2617284931591 0x8d2671c2970b31 0x11ca672c4ef0a66 0x20c0ca4ce7930e)) (q (w 0x8846664ce9827a 0x33ae041875c999b 0x28ea676c65d15a5 0x11c1124a3b85c2) (w 0x126424a8668844b 0x1bc62cf86f099df 0x89612d822504bd 0xf242b9834509b5))))) (q (q (q (q (w 0x33c6048875c8ae7 0x126424a83c106d1 0x26344cd8573091a 0x196c483895511b2) (w 0x14e417e86550cb2 0x33ce0dc871c86d3 0x69a67ac96f102d 0xe3c2a24cf7813e)) (q (w 0x33e624684d88a8b 0x1d7267dc5e719dd 0x2ae432a4cfd827a 0x27160a289c49573) (w 0x139a67fc1390bb5 0x1b3c2d14d0187b2 0x49c59c89ce8b47 0x2ce609389208d9f))) (q (q (w 0x1c72681c283174d 0x341e37d8d05839e 0x1c725cdc59f1735 0x1d442044d09838a) (w 0x148c2394d0b8b3a 0x167c54f4d0d8b96 0x24c45464a9f87da 0x2e6c40f4a8d920e)) (q (w 0x159c2b58bdf1042 0x2f7e1e58cf89737 0x1e12687cc1709cd 0x14dc61c4d1185de) (w 0x255446c857709b2 0x280261cc6590cb6 0x120c40a4d138d1a 0x138268ac127027a)))) (q (q (q (w 0x123c3d74d179202 0x346e12882f09a33 0x3476579846309c5 0x174a68dcd1b14b5) (w 0x3442c04d1f8b4a 0x13944d7839d073e 0x1bec0ed83e709ce 0x9b413b82751042)) (q (w 0x2bac2e34d219036 0x4d467f4aeb986a 0x348e25389ae99ff 0x2382692c48d0b91) (w 0x12f43dd4d27935e 0x12f44d747bb8972 0x1ad2694c4e509ce 0x2ee44004c5398a6))) (q (q (w 0x235a1bbc35f06ee 0x34ae18a83190da6 0x34b604680890bc9 0x34be13b85631041) (w 0x208437d81dd15e5 0x2bce40d827704ea 0x34c60ed83e709c9 0xb4c68f84bf0e79)) (q (w 0x39c0804d33859a 0x26bc231818d0736 0x12fc0ec8d2909c6 0x206c16682d30e7a) (w 0x63647c84e281cf 0x2a3269ac89f04b9 0x339a69bc48d027a 0x240c69b4d3986ca)))))) (q (q (q (q (q (w 0x343415c4d37827a 0x191447689071a1b 0x29a269dc6530caa 0x144c5b94d3d86ca) (w 0x171c50d84db0b3e 0x196c483895511b2 0x2dce1e086550cb2 0x34fe40f853905f6)) (q (w 0xb542b3856b1042 0x205c0e087c3104a 0x1226a0c56d1002 0x115a6a1c5150a0e) (w 0x1d7222bc3110d12 0xda429446899a82 0x1b9c11085391866 0xb5413b82fd0ca6))) (q (q (w 0xda42b4881e86d3 0x20643f885651042 0x1d740e087c3104a 0x30ce34487a9102e) (w 0x172420980e10c81 0x24c448382b708e2 0x4f445586150c8e 0xf7c6164d41891a)) (q (w 0x65c49b82609a8b 0x194c14688711106 0x70416a82fb118e 0x2442b1881f0442) (w 0x1a243d48c331002 0x1f0c40b88250eba 0x306c2438d14926f 0x24ac46c819506ee)))) (q (q (q (w 0x194c32d881f10e2 0x9dc1e082fd1132 0x350440a89371042 0x1ea461988010122) (w 0x160c3ae81c10d12 0x1f0c40b882505aa 0x1a2611082b486ef 0x1b340fe82a11566)) (q (w 0x172c2e4838d082e 0x19541a08645120e 0xbf451583ef0ca6 0x1e120fec48d05aa) (w 0x25e404386fb0512 0xe9446f434184da 0x143439e852b093a 0x1bec0d3825b03ae))) (q (q (w 0x21c09388830dce 0x25e4533865300fe 0x88416a881705fa 0x15646168580874b) (w 0x165c57585b90a6e 0x241c15a828d0ea2 0x194c32a86450dce 0xb5440d878505f6)) (q (w 0x9d437d87c30442 0x207c1108341074a 0x158c3d48801103a 0xb542b38565180a) (w 0x25bc1bb87c3104a 0x34fc4004341902e 0xb5440b856d0ad6 0xd0441087c3104a))))) (q (q (q (q (w 0x150424a8d4286ef 0x2dcc60d8a2b14c6 0x15a4400881d0782 0x196c40f892b11b2) (w 0x9dc17e83690ca6 0x20643f883770f52 0x1f0c41282d5102e 0x205c4b783411042)) (q (w 0x208c2d7881c8683 0xd063ed834106ef 0x248a1d2c36511c5 0x194c4a8864514ea) (w 0x237e40e84f105fa 0x12d454248e3859a 0x24de2d28d2b1a3e 0x237c169873d12a2))) (q (q (w 0x9dc40d881d09e2 0x237e40f82211042 0x306a53ac6b10a55 0x23642a888231892) (w 0xbf432d87850b5e 0x2dce61c82fe95d7 0x9dc1e08aeb059a 0x1ea44108801103a)) (q (w 0x2bae2b585630ad2 0x121c616cae31835 0xb3468889511a36 0xd042b68801103a) (w 0x159c41087db102e 0x24de40d89369867 0x1cf460d82d315c5 0xddc68f8937090e)))) (q (q (q (w 0x15b441088011866 0x2bac3e1856709de 0x24de3ed8341102e 0x2312619c65305f5) (w 0x25441668923051a 0x1ea4110881d09e2 0x2bac40f87c3126e 0x23163ed88170682)) (q (w 0x25442d2852d0f09 0x23143e1881d11be 0x205c57589370f52 0x205c4b783410fb6) (w 0x223c58e43418fb6 0x24de04888aa918b 0x25be1ec81dd1a51 0x33a404886fb1002))) (q (q (w 0x2bae40d813d032a 0xa3461cc4931519 0x4f457582b70e7a 0x163424987ae9893) (w 0x312415b873d1046 0x266a575c13d15d6 0xf7441086fb0506 0x138c1dc89af07b6)) (q (w 0x124c39e81d91a52 0x196469d8955090e 0x22ba1edc2d51036 0xff437d8af30106) (w 0x12ac448848103ba 0xae4093812d0e7a 0x88440d88830c8a 0x172420e864095e7)))))))) (q (q (q (q (q (q (q (w 0x241c15b80f902ea 0x194c32a86450c1e 0x155c3c2441d8926 0x158c2788a709893) (w 0x206c6958a8494e3 0x76c37d4d118b4a 0x49c03f8087034e 0x345616a8a6712f2)) (q (w 0x33f668a8cfd14cd 0x24415c88f31155 0x33f4690875d027a 0x1ea4400881f0442) (w 0xb542b385650ac6 0x346e282857499fb 0x1964373895513fa 0x34ae29c8b1d0ca6))) (q (q (w 0x34a44d7894b182d 0xa0c37d81dd1512 0x14e451f873d1a56 0x2074400881f06ca) (w 0x208440d856d0ad6 0x11ac1ed4d3b99fa 0x207440f8d2b131a 0x2bac3ae89070ad2)) (q (w 0x21c432a82d511da 0x9dc58e86530c8a 0x33f44108d3b0f52 0x1cf44e7841c87b7) (w 0x13940ec841d8e3a 0x138a4e7c8150f86 0x34fe1ee8d2b935e 0x97c04386fb03b6)))) (q (q (q (w 0x273c1dc8a630a12 0x194c44182d51036 0x9dc40e85af163a 0x209440a8cfd1042) (w 0x273e3e187db0682 0x139c4dd81d9181d 0x26bc25e841c9a83 0x107640a87c31036)) (q (w 0x16fc4dd83531a81 0x121c2e4859f083a 0x200440e85af139e 0x241c575875d07b6) (w 0x1954438864511da 0x1ea413b8b1d0ca6 0x205467e88211a76 0x209416a83411036))) (q (q (w 0x33821edc7db0f86 0x2314329850d0dce 0x207c13b8221163a 0x15a43d48821103a) (w 0x25e220ec56d0aca 0x231616a8d1519e2 0x30cc16a8af312a1 0x8844628d210eba)) (q (w 0x158c3d4881d103e 0xf6c16a83410ace 0x1f6c412841d1002 0x2c441d649cf8f86) (w 0x142428785e7077a 0x65412f80d70416 0xef613b8091119e 0x340c575c50904bd))))) (q (q (q (q (w 0x139a579c277010e 0x138a588c4e51a46 0xf7460b89af094a 0x1bec0ed8b119622) (w 0x25541de875d15e6 0x87c43888831256 0x2c7446286530cb2 0x15ac3d4881d04ee)) (q (w 0x1e0c40d87f10a3e 0x1074400846905aa 0x3642c28640877b 0x1d740968a07056e) (w 0x139425086fb03b6 0xe2c1dc8343078a 0x266c2ba84870832 0x241c4aa898d0b8e))) (q (q (w 0x195432c88710c8a 0x20643f88b1d0ca6 0x200423482d509a2 0xef440f8539083a) (w 0x1f0c3ed834107b6 0x10764e78821104a 0x4b444881dd0e79 0xa3424382b7024e)) (q (w 0x25444838b9b131a 0x206c32986550c8a 0x18f414944a1903a 0x281c2f182b701b2) (w 0x77439e8afb025a 0xb541a087831032 0x191443887db0f86 0x178e69f84e48b0b)))) (q (q (q (w 0x171c53e84190b45 0x161436d8afb131a 0x1e0c40c84a10b5e 0xef440f853905aa) (w 0x9f414088250f86 0x2c4413b87a9103a 0xa0c37d881b07b6 0x273c41087db083a)) (q (w 0x76c3ae43bd8682 0xa0c37d8b11077a 0xf6c4e78821083a 0xef61a087db1036) (w 0x13bc2b58d1106ed 0x1b3c15c43778ace 0x1fc048875d01ce 0x1adc31d85ef115e))) (q (q (w 0x88441184ed0a56 0x207440f8a7106ca 0x15942b18c491002 0x20541de83410fb6) (w 0xf8c47c40e78f86 0x1d740ed828b0bc6 0x255457986fb126e 0x194c32c88711106)) (q (w 0x25421edc81b05fa 0x200440e83db1a66 0x238c46f43db8ad2 0x20841ed881f0442) (w 0x1f0c1bb87a901ce 0x20541de83410fb6 0x18542768a7481cf 0x29c41b289371046)))))) (q (q (q (q (q (w 0x31241108801103a 0x208440f875d0aca 0x1ea413b8d2f1a42 0x1f0c40a80e706ee) (w 0x39e1de83410fb6 0x25442d289f30f09 0xef407384a9103a 0x270469440e78682)) (q (w 0x33cc3ae43778972 0x206c2f18d06877b 0x34143ed43db835a 0x107660b8d288833) (w 0x39c3ed83db0681 0x1cf425c841c87b7 0x1c740e781c50df6 0x6b41a0881b07b6))) (q (q (w 0x1b7a073c0e70fb6 0x8c45774341844e 0x1076123818a87b7 0x128616389e30595) (w 0x13b62f0860b0281 0x16160cb889f04c1 0x221a2d1ca8d0c29 0x10d650584d7086a)) (q (w 0x10d421784331545 0x178e22588fc886b 0x18744958c9b0755 0x24e231ec6a30d32) (w 0x18f426d84330862 0x187e30f82e68c7b 0x2a6a35bc083119d 0x9d435b46cf8b3e)))) (q (q (q (w 0x1be41e087068d6f 0x23454b471d97b2 0xe9604383a48f07 0x4243d4c091032d) (w 0x20662d888588f87 0x2a12443c00f1941 0x17ac2ba48918b4a 0x231614486de913f)) (q (w 0x2efa46fc949109d 0x21c4bc48e3909e 0x14bc352493984ea 0x9dc2a5452f80c6) (w 0x1f6404386f48a97 0x152c4ea8c1a8d4b 0x306c4ea8a1a939f 0x29c613b8bbc93c7))) (q (q (w 0x1dba53ac3651411 0xb944324aa3986e 0x1640b24aef8e92 0x306c46d889a95e7) (w 0x2e6e6898b4a9623 0x126e24d84970cd1 0x10d25dfc48709b1 0xf0c5994435827a)) (q (w 0x2f6643989f69667 0x30de40181330e75 0x192417e82590571 0x7d468542598cb6) (w 0x1c00481649893 0xbec44d8aee9943 0x5840af878099e3 0x1c004816c99e7))))) (q (q (q (q (w 0x33f6166825482db 0x10d2682c2751999 0x1c19a4d07891a 0x180e301810c9a23) (w 0x34562a882ef180d 0x37c2f0860b027d 0x4fe1b2874681bf 0xd9e239836708e1)) (q (w 0x182e4068539101d 0x3c00580110d01 0x254440c881c9a43 0x2c008866a9033) (w 0x73439d4d23801e 0x2184246882e9a5f 0xbcc12781849a67 0x34ee603881885e7))) (q (q (w 0x298269fc1b50e6d 0x123c39b4a618442 0x350e2478a009a83 0x17126a3c3b313f9) (w 0x90c4434d4991ea 0x353609681949a97 0x353e24788e71695 0x97c0ca864d0ed5)) (q (w 0x342a326c63b0c3a 0x88442e4d518dbe 0x1b2c4cd4d538fa2 0x1f0404887549aab) (w 0x35664cd876e9aaf 0x1fa26adc1b5140d 0x1c5a6aec72903a6 0x308a0ddc1c10376)))) (q (q (q (w 0x31dc6a84c238382 0x2c3c44d518022 0x1d9a6afc011001e 0x358e3ae8d618b66) (w 0x2042691c84b1a45 0x357a6b2c80b0b5e 0x17fc58b4d5f9056 0x16bc3f24b178c3a)) (q (w 0x1baa6b4c7eb1acf 0x330e661870d03a2 0x35ae39d849d1025 0x20b26b6c5b30e05) (w 0x1d2240ac8150b66 0x2d2a6b7c865093a 0x35c63a688130122 0x35ce41285b310b5))) (q (q (w 0x1d226bac4510e49 0xb226bbc729038e 0x182c2e54d79828e 0x1a346154d7b9026) (w 0x10ac0804d7d832a 0x248a0c1c1830312 0xa44e341898dbe 0x35fe12b856e8857)) (q (w 0x65c0c98091175d 0x1f5409e88349b03 0x27fc1ac84469b07 0x4f43794d85807e) (w 0x65c0c980830dfa 0x20441e187089b0f 0x1f5411088609b13 0x2c240198b6a9b17))))))) (q (q (q (q (q (q (w 0x11142238d8d92ea 0x36462d788569b1f 0xf0c5f24d9390c6 0x16bc42d4be58d32) (w 0x1b7c00589bc9b2b 0x3c0058c789b2f 0x355c09e880298f3 0x36660cb81930122)) (q (w 0xeaa5f1cbe30f89 0x4bc3e24d9b8a0e 0x32d412f4d9d8e6a 0x1b2c360863b1256) (w 0x368613c8ba71b3f 0x1c926d1c033129d 0x1cc26d2c72b0b5e 0x21e439f473184f2))) (q (q (w 0x230412e4da7940e 0x1d0e3a18d209183 0x207e42a85b3103d 0x2082690c2211a71) (w 0x20c269cc72908a2 0x51430d4da9931a 0x1d142d9873c8c37 0x36b629c8b049b57)) (q (w 0x2ad25b4c09316d1 0x4640d44daf822a 0x2b2a6d9cbfd1b63 0xd5401f4db587fe) (w 0x1c221aac0c7019a 0xe4c5b64cbf997e 0x31b60588c6c96db 0x271266fc25719bd)))) (q (q (q (w 0x46462149c583ae 0x28d625b8a349887 0x2e4a18bc3171641 0x13e45594b21883e) (w 0x151627c85449567 0x337235bc1bd0d6d 0x11ec1644b93837a 0x2c5e0db8b1688f7)) (q (w 0xc5a2d4c5a91469 0x7344da431786a2 0x28d60da8d4e936b 0x2e2a3c2c5b10f09) (w 0xc641c04cdd80ba 0xe064b2840b0842 0x6740ae8bf1188d 0xa544de419d8232))) (q (q (w 0x2d4a6a7c00917e3 0x221a565cacb005a 0xc841ae4b538492 0x36e62f782b69b6f) (w 0x33726ddc5391075 0x4245034cdd801a 0x36fe4e2878c9b7b 0x37064d9856906fd)) (q (w 0x1d326e1c11512fd 0x124c39a4dc58266 0x6c45a54dc78f8a 0x1c24419874b0106) (w 0x6bc50341b18eda 0x372e1e288989b93 0x20b2325c1330c95 0x13926e6c7450266))))) (q (q (q (q (w 0xa540f94dcf8952 0x1d146de87669ba3 0x36f640e87cd0e4a 0x10326e9c48d09ad) (w 0x9e43814dd59642 0xc845584dd790ae 0xadc54787ae9563 0x2902547c64511da)) (q (w 0x269c5204dd987f2 0x372a6edc3ff14ca 0xffc23f4dcb84f2 0x377e09682b69bbb) (w 0x1cbc3af84930c95 0x192e3b587550ed2 0x8326f0c3ed1481 0x180445b862b0002))) (q (q (w 0x13e461a400183d6 0xa7c109800109ea 0x298415c8261047a 0x1ac431b8221115e) (w 0x4f430a86190c8e 0x7ae45887688003 0x123c60d88ef1855 0x449b42138266)) (q (w 0x44c48a40018122 0x6ec6118756847b 0x32c03581e0853f 0x74437a44f5819e) (w 0x33c0bf80ca8c03 0x96c538826082ff 0x1ef40e987148c57 0x1ede0eb87b69163)))) (q (q (q (w 0x22de14a81131379 0x349248ac8d91899 0x2c22538c48d15be 0x287256fc2af01ee) (w 0x17342414c3582a2 0x13c40318a0f1a16 0x173650f82c70596 0x378e16482eb001d)) (q (w 0x17326f2c09f03c9 0xf541db45cd852e 0x120c22088931bcf 0x37a604b8379090a) (w 0x378e6f1822b001d 0x175a2e6c00d0b99 0x2cac0f245d78a6e 0x6ac0d2809300b6))) (q (q (w 0xcbc47d831e9657 0xb1c14a81f09bd7 0x53c3974ded8592 0x51c3404def82b2) (w 0x223c17e4df182aa 0x37ce2f5889a911f 0x1d5a300c6010e2d 0x2e2448c4d3f9a7e)) (q (w 0x5143864df582ae 0x11c4209836a9bef 0x424392436b88e6 0x35066a087dc9bf3) (w 0x34fc0e681c10e5d 0x1f640e0875a9a7f 0x37f625a84809bf7 0x37fe3f281c10ecd)))))) (q (q (q (q (q (w 0x1f9c3ee82650fb1 0x141c28488e49c03 0x22e2701cda111cb 0x43c4904e05814a) (w 0xa64202859c9c0f 0x1b1e3638be69c13 0x103418a841f18b9 0x6946f281aa98bb)) (q (w 0x317662e89949bcb 0x382e3ab89171171 0x1672706c0a71171 0x2e2a707c29912ea) (w 0x2ffc6f68063001a 0x384e0c081e49c23 0x26f270ac97516d5 0x56c6fa4e178ace))) (q (q (w 0x3d42ce4df5885a 0x74c3744e1981e6 0x16c45c4e1b83aa 0x34da5ffce1117fe) (w 0x333a708c64705aa 0xa343444e1d8226 0x38861b789ae9c3f 0x230e11088c316bd)) (q (w 0x26ca711c033088d 0x26aa2a9c22d0aa6 0x38960048b61081a 0x289a565c0091595) (w 0x8c41654e2782b6 0x38ae2d386dc9c53 0x38b614c84030b39 0x2e2a606c2f11819)))) (q (q (q (w 0x26425c5c00d02c2 0xd724c8c99717f6 0x117c27f403d807a 0x2fee1ba847e86bb) (w 0x2462717c45d1479 0x6ac241840100ba 0x38c608c8df5132a 0x120a5aac11316a9)) (q (w 0xcd2719c37502c2 0x17bc15c4e35869a 0x226c13b88c89c6f 0x2fee5fd89f49193) (w 0x243a71cc2770ae9 0x243e623829702b2 0x96a5c5c3791715 0x1d4c18f45218a42))) (q (q (w 0x38ee1ff8949134e 0x23e223bc477076d 0x32044dd4e3d865e 0x38fe1e28b589903) (w 0x1ba26e5c0871b95 0x45c55a4e418392 0x7140e786ea956b 0x1536088854c9c87)) (q (w 0x1ca2720ce410e19 0x1772722c707039e 0xb944c645dd8506 0x1c440e780129c8f) (w 0x16fc2cf89669c93 0x11de23b84429c97 0x1f3c3e88e470fa9 0xfe45364e478e6a))))) (q (q (q (q (w 0x5540ac866a9c9b 0x13fc21486dc9c9f 0xd242214e5188be 0x395617285dc9ca7) (w 0xbe272bc84b063d 0x3ac0804e598bd6 0x39760ac89d29cb7 0x6aa72fc23303e1)) (q (w 0x34440b54e61815a 0x399616a8ce69cc7 0x1cd2720ce431c81 0xe92733c715038a) (w 0x1c2c40988351b16 0x1b1c61543a590c2 0x204c61588348d8f 0x371441a4e6990c2))) (q (q (w 0x1cd418087d09b8b 0x1f143e786f30faa 0x36a66d4882e8603 0x241c4988e6908e2) (w 0x39b604888129cd7 0x39be0168029088d 0x21c441789371019 0xbf453386530442)) (q (w 0x1fb429c8c589ce3 0x1cdc3ee87e70fb2 0x30ec1574c598fd2 0x4f42384c3b8236) (w 0x39d643c868d1ce7 0xd940428bc71855 0x1d944238701027a 0x27041f3882b1012)))) (q (q (q (w 0x39bc19a47018772 0x2f1e08c88b9088e 0x1f9a6fdcdfb1009 0x1f7273bc83b0382) (w 0x4f43634e798382 0xb5463585dc8d8f 0x1f7c41e883b0dfe 0x29a447a898c8bbb)) (q (w 0x20ec659876105aa 0x39ee3ef883d104e 0x1da273cce790ebd 0x4640d24e7d9cee) (w 0x3a063458c2a9cff 0x3a0e1b28cc519cd 0x1cdc38b81af0ead 0x3a160dc870c835f))) (q (q (w 0x3a1e09982dd19cd 0x74c38d4e8986ca 0x2d765ae87dc9d17 0x1a8a746c1d30e4d) (w 0x3a4626b8e8f90f6 0x3a2c26b4e938896 0xb546bd86e311b2 0x14e41594e958fb2)) (q (w 0xd9458c87e9131a 0x23b4351865d1856 0x1a6c48386990dce 0xb546d442b389ae) (w 0x2b443714da98fba 0x20c46d483c115a3 0x1f9c69e87569d2f 0x19744768b1d0fba)))))))))) (q (q (q (q (q (w 0x3a6626b86a30d32 0x19741598b190fcd 0x263274dc4d70d46 0x7043b583c115a2) (w 0xf045974ad185aa 0xd9456887e90eae 0x134474b8e9b1cfa 0x20c469e876a89a3)) (q (w 0x391c47a8a7895a3 0x2cbe3ea87cf0e6a 0x2bec07c827b0da1 0x197430885ef16be) (w 0x1be41f687af0d26 0x6b40ed8a410e36 0x303c39d8e4d1392 0x200c4038583090e))) (q (q (w 0x238207cc81305aa 0x1f6213dcaa503b2 0x3e6404827b01f2 0x88474389390dd5) (w 0x2e1a308c2d506ca 0x1d1c38287af0d16 0x88474446118c22 0x18443f387371a7b)) (q (w 0x391e16a89388c23 0x1f7437e8e7d8442 0xfb43088e9b905e 0x27240d681db1482) (w 0x6c07c84871c9a 0x339a308cc0f0ace 0x37146c58365127a 0x184443088350fda)))) (q (q (q (w 0x159c00d80f9090e 0x13fc13d40f98562 0x1eba07cc56301f2 0x257432486911bc2) (w 0x30dc40685670036 0x184640988030e76 0x168a61bc2211d05 0x6cc6588937051a)) (q (w 0x30dc3b487470122 0x184465d82d5198a 0x168e07c8487181e 0xb743a3cc371975) (w 0x18442d187e70e6e 0x168e24380f9181e 0x2444ae88f31959 0x1cfc0d98cbb1956))) (q (q (w 0x168c3af882f0fba 0x121c07c8c0f0c22 0x218449e87468b47 0x168c41a87ed090e) (w 0x303c07c84870c22 0x274453345a38ac6 0x20343ec813d0442 0x6c40988030eb6)) (q (w 0x24e409e86ec8c23 0x8841b282d519ce 0x22ac3468a688e8f 0x1a361b287470eae) (w 0x4f416a82751ce1 0x1a343b487e70e0a 0x3322346ce9b174a 0x1fb46c5870b04ea))))) (q (q (q (q (w 0x184434688350ede 0x6c0d681dd174a 0x121c380856709ce 0x2a32308c4b90562) (w 0x158c308468d9206 0x7f207cc5a301f2 0x201c0eb86f904ea 0x39bc3c045a38fde)) (q (w 0xe7c4e889c5019a 0x301436984c5072e 0x336136854d0992 0x184618983150989) (w 0x160c2d180cd03f9 0x3e440284c90ae2 0x6c40187ef100e 0x3e44028e8b0ace))) (q (q (w 0x88449c40cd8fb2 0x13240bd8bc68b47 0x11ba380c0f90c22 0x884344852b150e) (w 0x1b9c476864506ca 0x20ec3fc81fc8e8f 0x241c2e484fb0e8e 0x160c58e86530caa)) (q (w 0x39bc05a41fd85aa 0x34408c81a914ee 0x15c40fe826d0b02 0x1e22481c5670036) (w 0x1bf44e28b5b168a 0x240c41782211272 0x13141cb839d073e 0x121c3808c050da6)))) (w 0x33407c854d0992 0x1c0616a85670036 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(2,14794586003383372562438),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(11,1188999232510689289),(13,1425454),(17,7674746351356409421964),(23,972895730300936330),(26,64987068462619518303322247),(29,932325396946477086),(30,70125667467947571359645830),(32,1094498968695095446),(36,454634856505781752285016908601761049657410),(60,9334975834338937225364),(62,544755278406032920444406988938),(91,927837191354318991),(92,1089990971021189321),(102,2810224689522981993370131648575767731296124987),(104,8597119583838905966732),(111,1683603422718953213516427619811334),(113,127242468005662085500534803),(114,66498742218955219549765772),(115,14362820694),(119,98416425255046),(124,41875611089513646519732341033422929979),(148,123615100178952994481725446),(152,139104530219195),(159,8633778838071021232156),(177,837756402579759239),(179,4564039872868341008046624271810618),(180,5235015726),(182,981886983952621703),(191,62871116281940435107168392),(193,6936696433977169428620),(196,1139544311690182828),(198,9335079445721628868768),(206,599227965676762812595817373842),(215,86871888101409),(216,708174850526816272957429399599),(221,6509830175),(244,2170465435547780508135207559380998),(245,747786512751789650465547075598),(246,29922832695026112912244742),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(254,22199165609065088373578709731807090479049883377696),(255,14905419600110310195234),(256,95117554827398),(258,932332544577454225),(262,1324114368224616454),(264,1094498417932353582),(265,279806791223248854758038175773),(274,747805852612901954708832616486),(282,1053937981860438154),(283,1053944579064422538),(286,120411020517523),(300,1059696320886729280101571313679),(305,97318524412051),(306,12765628834200420999194),(317,72846193360510446021632157),(319,1026942225236975816),(325,1139536065151500448),(329,1378164161628233746),(333,1094477525801844870),(334,133053390676114),(335,10603995169),(338,63140865383266934065693321275441217602),(339,15643361425051380760596),(345,39879375439696420898725024313182216224),(353,6936818042713054355603),(377,623988277693617480518136447124),(384,5111761502069281994993905250607162),(392,14499591248083033849922),(395,138554707157193),(405,12027664488512367419398),(406,12027736550504451858438),(416,1026923531391590571),(426,6493974569610265067654),(427,1094502817254269129),(429,15637487750),(430,15369773271),(435,57491443542417847953778846112267059206),(436,20771479611373918284407259527203119136),(437,470970237928200221631537325737655631298570),(438,12175328519691929477130),(443,8892357587952934846621),(448,599233709255209296722970951818),(456,981899631557959818),(466,41875428490876228158322461255531888687),(472,972895731106586831),(473,2974031),(478,963857187447775265),(487,1026944424662933711),(493,846779546028187787),(503,309514329630174497402702397472),(506,12470512451469814947858),(524,117653515804689),(526,66497856833793073716871316),(531,133605831155925),(533,1094477524929470599),(538,29319845736439718850330655),(555,247614909629780805311978291224),(556,8892357587952868188320),(563,15369765078),(566,9335147001365508333783),(571,547235694022723810578241470606),(573,66800641758581733673123996),(589,123314123386407213708361757),(592,1135009922381217946),(593,2515266406971510306941989988876316),(599,1026942225773822109),(600,9335110971468977643707),(608,1139536064882999453),(612,1135030266232520860),(613,12987016787981636993041),(616,39881586497184344988416911348314267707),(630,1825580289944514897476308764278790),(631,1859759),(632,1917155),(633,1982691),(634,554660008236435886282902691976),(635,123155906691105),(639,1876184),(652,1621353597059530792),(654,16108036296),(656,91277921253052160548397094),(662,1139544862318100653),(663,130305953980587),(673,13429734148749316948012),(674,307042076882487431396084695084),(675,13429788193594314203180),(677,111225344855148633803726895),(678,1094493471136538771),(681,8929282590301354418349),(684,1085495067303846033),(685,1139531665762648237),(686,1135039063399416012),(687,1080994218401956012),(688,1135039063399170237),(697,111234162421339913628229664),(702,1085486271748006097),(703,1099010816136118481),(706,14206428078128464511811598),(721,264943047090355745753244368913),(724,76473524289237686672859340),(726,1135041812513874055),(730,224308023312470),(742,9335146993666778939531),(747,1139544860908814445),(748,9335151509361906786461),(749,14351864145614343323654),(750,4868357728522233065280667478884411),(751,14499438098204019736582),(752,14647012050793696149510),(753,65587804796810836253736992),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3023169),(758,3514655),(759,3547451),(760,309519165923766794971811274812),(763,3219725),(764,3350797),(765,3481873),(766,3514641),(767,3547409),(768,79171347284001),(769,14462634676551925514246),(771,3449113),(772,3547417),(773,8855491110951476633678),(775,3416349),(776,1135030266232520905),(777,3023135),(781,932333094467510411),(782,3547423),(783,2515266397298923014271456770277404),(784,3187015),(785,3186983),(786,14647165200672710262850),(787,133606032556210),(788,1139544311555875029),(789,91281500151093737711550502),(791,3350823),(793,91583030719768197303885838),(795,3481903),(797,3547439),(798,29319661219454985995280398),(800,526983834202693650),(801,14942313105852063088706),(802,3383611),(803,3416379),(805,4868357726708106529163214493966366),(806,8782877617357913024862267493269518),(807,3350845),(808,80273610948675),(814,3547457),(815,80273610948709),(816,2028448957264014187361744988487686),(817,711649014735487006),(818,80273610948710),(819,1089951383434608754),(820,15052993570294320398402),(821,1080944184179867760),(823,1139544861915447469),(825,309519165923762285324668370958),(827,3481935),(828,3514703),(831,282280555275775397087943393298),(832,702641815480746012),(834,2892119),(836,11585037196439035723823),(837,2842945),(838,8458542304514273427586987711750170),(840,3514715),(842,118761685434439),(843,1053922586415644778),(847,1049457474863251662),(848,986403780672577675),(850,927820692370874383),(851,34155991763778153507848224),(852,3383655),(855,2974017),(856,3416427),(857,32342381650910976496230442),(859,2398346971400487747601),(863,26296350451642499535708185),(866,1139544862318485724),(867,264946977058590268120166260767),(870,35365286459720864111280180),(871,1878135743177261116),(872,11585118278274758623261),(873,133605831188693),(874,37783211994004011390222362),(875,11678310537),(876,97866602373255),(878,9003092097240256929992),(879,15302287532),(883,3383659),(887,1441187618846146589),(888,133605830336563),(896,188590986498657718649106020983619737346486809930457120),(904,80273610948632),(910,1080977169931051089),(920,34155991763778151293124625),(921,1094495670428213395),(929,11544002588),(931,8377236837509392865375709563412527),(936,133605831123122),(937,8966104026902922125513),(952,139104328810709),(953,2292167328366708793777896890294289),(955,837749804301860922),(957,80273610948672),(958,76473524235186243129000075),(960,927821796849270862),(961,1002758937318736161087940681743),(962,14362706035),(964,981864992377716826),(966,1008886590141939808),(967,2974049),(969,24181431311140196295327758),(970,23879015370781403396653070),(971,87971601694747),(973,34156139261156903793066016),(975,16912842876),(976,1089990971155439762),(977,932325396946477102),(979,1094495120404078731),(980,10551893420373096783894),(981,932333094467453073),(982,8965964399367460831366),(983,12765561280206010277917),(984,968361341394993287),(985,972895730904776839),(986,1711489362825216060),(987,716158662750658705),(989,8412728729037641613469),(993,86441406191725022686732313),(1034,14631485530),(1036,1982678),(1039,15705227370),(1076,1094495120471548102),(1077,95667176218673),(1078,12322934001327489499206),(1079,125359158403281),(1080,3383583),(1081,2629919),(1082,190769629986848),(1083,1292568831210160160),(1084,10551947470165694996502),(1085,238048629882912),(1086,157784281055264),(1087,139104596893867),(1088,8264979067335235330075),(1089,3383599),(1090,981886980193509403),(1091,15302230187),(1092,279803768724178316658479456278),(1093,1080943082252017745),(1094,8855148803293056737310),(1095,19647258394225192691089440),(1096,9335147000265929572564),(1097,1139536064883155144),(1098,1026937277300465809),(1099,111526358554691710335696904),(1100,309519165923712734181814820878),(1101,1441214007527989280),(1102,8855419025868775497821),(1103,1445717610041507888),(1104,8855139778499468304443),(1105,11946606631),(1106,12482961466),(1107,53330609184785),(1108,12987016787981636935697),(1109,10551947470165694996494),(1110,86441775180659589822799886),(1111,11142315338119512449038),(1112,102261091418145),(1113,8412728727934975844506),(1114,1013406134097330321),(1115,968376735900000390),(1116,118208171557006),(1117,1441220604597854256),(1118,13423141001),(1119,118211527385238),(1120,14508844018487257410519054),(1121,2170378777931900061016850704842769),(1122,1085492866535792785),(1123,37782510824073876090470431),(1124,4169256920475211399182),(1125,14508844000472858901004302),(1126,139104530088114),(1127,19647258394216945615552526),(1128,3121505),(1129,1085491219751624864),(1130,963850593868234838),(1131,76473413581748347780825288),(1132,3514721),(1133,2892097),(1134,1445708812874547232),(1135,15369650290),(1136,1085491219751575712),(1137,16241754226),(1138,31738103154494604124217358),(1139,1292586425543950368),(1140,3121473),(1141,1360181098931675150),(1142,3383643),(1143,2892123),(1144,2842939),(1145,2580767),(1146,3121499),(1147,1134987379708313724),(1148,1139536065151606984),(1149,1139531116141191322),(1150,29319845722916825407553568),(1151,139103590367388),(1152,1026944424327389391),(1154,9335079442422691348680),(1155,3416445),(1156,14315123807345938333762),(1157,16980418748),(1158,16309330098),(1159,8966085996557735387270),(1160,1589797059895279630),(1161,986391133402873998),(1162,15827815375332908326944),(1163,716152614697943104),(1164,82473171107974),(1165,842260551895662682),(1166,788217356300238987),(1167,842269348257251467),(1168,932341340804694166),(1169,139104530219186),(1170,19647258394225192422604814),(1171,986406526632845459),(1172,120407261962387),(1173,3383631),(1174,2892111),(1175,29319698112943135964528654),(1176,3416411),(1177,139104530268376),(1178,2744607),(1179,86441553765684210439553055),(1180,23878683284360327426474001),(1181,990912328639307915),(1182,1134992872366907451),(1183,837755299443515453),(1184,8929061886975671803965),(1185,5940414605465745891388),(1186,2398292919958622093326),(1187,9335115476168116633800),(1188,16309330130),(1189,8855450584058294812829),(1190,972895731307430035),(1191,11678310534),(1192,16242098279),(1193,837756402579324955),(1194,3481969),(1195,1914091971019407408),(1196,1135030266030686301),(1197,1135039063399211180),(1198,94905289007684416478355482),(1199,1441187618040840209),(1200,2398292928205429145614),(1201,34156139382775536758947882),(1202,8634062630277010899082),(1203,4612208486566060326944),(1204,846779544618852499),(1205,1445688469694595098),(1206,2398346977998832664602),(1207,1026944423991419025),(1208,1053937981860438171),(1209,4612122915974116933661),(1210,14161395859),(1211,11142315338119445266446),(1212,19647258394225192691040270),(1213,9298167940976341516444),(1214,1715904447336824858),(1215,932333094467453063),(1216,8264789916147932979215),(1217,3481963),(1218,1085491220020134095),(1219,1562782060006162458),(1220,1080959577744744497),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,16376332393),(1224,68917073721254765286047891),(1225,968389382431228047),(1226,968389382431228038),(1227,1013428127551529110),(1228,1094495120404332698),(1229,13577366650333239574576),(1230,1026944424931451080),(1231,1013430327111753936),(1232,702630265642000443),(1233,118211594215559),(1234,8412710711340798935190),(1235,1026944424662982860),(1236,103916332523676),(1237,968389382498336903),(1238,1013430876397363357),(1239,125359426838732),(1240,837728358858350635),(1241,1090000867967975594),(1242,563003285641371677),(1243,76171255940842582821208264),(1244,106695673137442950270910544),(1245,1099010265776324808),(1246,97868213043334),(1247,783714306764202118),(1248,1085492869623087313),(1249,1135040162575352020),(1250,87421711687819),(1251,133603213492374),(1252,76170628652458287555674268),(1253,133603213525146),(1254,123709823721632),(1255,279807093454708262015361998880),(1257,1013397337668722827),(1258,3023201),(1259,1094495120471548054),(1260,1139523418150019213),(1261,1292583126337929242),(1262,1139544861244612796),(1263,118211594494102),(1264,8154384215269987958920),(1265,34156139369260889183739936),(1266,120410617782426),(1267,10551929440923711389721),(1268,133605831098555),(1269,2089335797133173826439968242941962),(1270,1292566082363932698),(1271,9335151511563212128460),(1272,123709488251030),(1273,139104597278893),(1274,8634067138824709456076),(1275,1441220604597633053),(1276,8633918497494601515146),(1277,34155733486843123370377230),(1278,13356005721448725102666),(1279,1630345),(1280,104576031414278396255133725),(1281,29319698112917294823981078),(1282,29319698112917294823981070),(1283,10551803340134145040406),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1286,1094498968762245330),(1287,134156727894203),(1288,13577312604388663763017),(1289,986376289995956366),(1290,8892393620597372199057),(1291,1053958323832209555),(1292,29319698112943136233275424),(1293,13577312604388730871887),(1294,8412701696994047139994),(1295,1094503914617913483),(1296,1860030631871299598),(1297,1873550777474809888),(1298,1026942225639629000),(1299,932332544376094859),(1300,309517654212968340240143351840),(1301,309514329630138468605683433504),(1302,14020088505352482938909),(1303,1094498968963580119),(1304,1950127362490499101),(1305,1058448728715903115),(1306,3579078221848289452046),(1307,118761685926023),(1308,11843372707404541722672),(1309,123617277192009961460531234),(1310,8929206035155875651785),(1311,4612172457219889520669),(1312,972895731106562248),(1313,8302003224201265791176),(1314,123709823836368),(1315,16617114724944771795730637837180223498),(1316,123615100291544634567647238),(1317,1562802403186180128),(1318,240188176272891670370858786847),(1319,1441220604597805088),(1320,8117288055794293702795),(1321,124805241299082),(1322,130307229155533),(1323,8265136760399987286172),(1324,4888640136917438855743461270339788),(1325,139104530301148),(1326,117269494144196338226946082),(1327,235299850911776),(1328,94904624852840169098043423),(1329,309519165813032273038830600224),(1330,1058469622188753101),(1331,37781330205425513064038426),(1332,12765561280205473407007),(1333,1058466873409683661),(1334,1013428127752896712),(1335,29319845686895725909377038),(1336,37783211944481459865616416),(1337,34155991763780352531103776),(1338,104576695564622343550132250),(1339,87971601760395),(1340,104576695564619044209549341),(1341,1094503914685292717),(1342,123616834470152191827386402),(1343,10551893412126692425745),(1344,827009236169709322316370542671),(1345,119861331779735),(1346,9003105606939157643476),(1348,123708816728209),(1349,1053937981860438159),(1350,1032515441575152628765896966170),(1351,8377239354492949303023205873852442),(1352,24181431311140196295327761),(1353,981886983818403975),(1354,34155069322960336895287313),(1355,122407096840658888262115334),(1356,1094498419207758029),(1357,1878069771875614780),(1358,238048629981216),(1359,74054491540395679445123098),(1360,1445724207648047164),(1361,9298140884736309698590),(1362,1026944424931295389),(1363,8412728726288929980573),(1364,60147454136610015368790030),(1365,157784281153568),(1366,2398346963154150572054),(1367,1094503916765667467),(1368,118761684787223),(1369,277331515939597768003812868140),(1370,968361891486376071),(1371,1445708812606111776),(1372,1445724207648178236),(1373,1288114707726852118),(1374,133605160050835),(1375,120960977616923),(1376,133605831123154),(1377,123159866687693),(1378,118761685434451),(1379,4169432579004432777248),(1380,37783211917454912755327005),(1381,8929206034601757237383),(1382,7383693401798483610300883088785451),(1383,12765628834750780817487),(1384,7018307999974621793804271076630587),(1385,1441205211435073561),(1386,14020088509751939129436),(1387,8929206035155875692742),(1388,1558361475721682970),(1389,1932097572362125344),(1390,8412701700842472407194),(1391,1089987120783999126),(1392,37783211944482009621430304),(1393,194068164870176),(1394,1589839392301080608),(1395,8966104026352293486731),(1396,1058466873409495179),(1397,11142306355109513519118),(1398,29319845686869884500394006),(1399,9298239962829606625341),(1400,1058449279075721355),(1401,8043492070650799079567),(1402,1094477525466398854),(1403,1089990971021205705),(1404,599233709292125307270466224332),(1405,1441187618846318624),(1406,76171255886792789954470087),(1407,122105197422654854925770786),(1408,972895730502123655),(1409,34156139261164601313984526),(1410,37782916796570231252451357),(1411,1139544862318362829),(1412,1089973375546343570),(1413,1585386372356243488),(1414,125358889951436),(1415,12987070831177098764368),(1416,34155733486838174628306976),(1417,9298249011818089128152),(1418,1135040163179331785),(1419,1072082975572320985181528924174),(1420,1441220604597854240),(1421,1139531114798727325),(1422,11806479192865622065184),(1423,1139539913106481325),(1424,8855450582408893153424),(1425,1139540462862295197),(1426,827009236169938983353821290570),(1427,102815478497427),(1428,1139540462862180509),(1429,76472823074230869007974539),(1430,184172560121888),(1431,343044507442723926747875334920051576225823),(1432,133605831155890),(1433,309514329630133965006056054801),(1434,133603280773274),(1435,981904030141407378),(1436,932341340804661275),(1437,1589821252104241226),(1438,29319845736440270149992480),(1439,29319698112943136232964110),(1440,1013430876330262673),(1441,7674741838959682371724),(1442,7969961801734012715143),(1443,103366643761299),(1444,94905289007702009469853725),(1445,10551947455322220896270),(1446,7933036814230610911367),(1447,9335079442422691332250),(1448,19647258443765338347929626),(1449,15906668715),(1450,986406529719754886),(1451,1094498968963571890),(1452,309519165923712737481087778833),(1454,119853277724705),(1455,11806208973588706598929),(1456,968391031765778567),(1457,1135039063399309484),(1458,968376734960574611),(1459,968361341193633816),(1460,986376289995858059),(1461,8929061896873693036678),(1462,128657693171867),(1463,76473561110659443088392348),(1464,309519165923789295375412863002),(1465,626454483561325360477209231392),(1466,128107534688406),(1467,134706416558269),(1468,8744666513181148037259),(1469,1085497267132694704),(1470,8670987648569556943002),(1471,8929061896873693036687),(1472,1053944579064422543),(1473,972895729025728659),(1474,995413729444282515),(1475,96718677547955175890878481),(1476,87421308977238),(1477,8929210537655454359691),(1478,1089992620221554834),(1479,134156727959730),(1480,68917036854794812432588944),(1481,292759816382890001),(1482,68917073748281311054004381),(1483,68917073730262514229903520),(1484,128107467563142),(1485,264946977058585738679398146062),(1486,119311374540934),(1487,720663362090942603),(1488,712768),(1489,1753152),(1490,927828394320977935),(1491,13577312602188029493265),(1492,8264843975289668640829),(1493,118209446797447),(1494,842261101920100502),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1498,16107880560),(1499,623989789920938291659305222299),(1500,12322934001327489499150),(1501,123159664451680),(1502,927828388952268815),(1503,1585388571379499040),(1504,12483657786),(1505,986391134678106271),(1506,788217906391597191),(1507,7969961827025531691162),(1508,846779545692659851),(1509,133055739748507),(1510,11544018974),(1511,1409088),(1512,788217355763310656),(1513,842260551895662656),(1514,995415378779332754),(1515,13355924648408021327914),(1516,1292601816894406685),(1517,9298172442926029996188),(1518,977399327445188752),(1519,106390084321065885076029457),(1520,1098997070764253334),(1521,8265123232005697019962),(1522,13023838208638473871374),(1523,12322906976431257542726),(1524,12322906976431257542670),(1525,968361891486474387),(1526,8966086007002491936902),(1527,788217355763310608),(1528,842268797897433222),(1529,968370137823658119),(1530,968361340858089606),(1531,968389380350853254),(1532,37782510941183411468107802),(1533,8634067138824709456011),(1534,968361340858146959),(1535,599229174639565986265111289990),(1536,968383331963191431),(1537,510083890325488161882828259462),(1538,1974499),(1539,139104530301116),(1540,2957607),(1541,1625855543258439686),(1542,76473561182725831474380956),(1543,1135028616763613340),(1544,8633787863964255625246),(1545,6494042137350181625991),(1546,711604477467279377),(1547,1026944424327389329),(1548,9335115476167445512380),(1549,12987016787981905813536),(1550,1085497266528657584),(1551,10604142622),(1552,7490215850328657715346),(1553,86867928686625),(1554,8892357587952868196564),(1555,16241639454),(1556,8043492043707663343646),(1557,12765628834750780792858),(1558,34155733486838174628413472),(1559,599228873441254880666002768072),(1560,8412697201641495560338),(1561,226503757889568),(1562,8412701696994047139979),(1563,3205006987011381251101328037863471),(1564,1032515441575152628214060523546),(1565,118761685663879),(1566,134704335896755),(1567,1080981022584717456),(1568,9298212923638247186507),(1569,7932901688646181142558),(1570,1089994262777110615),(1571,968376734893326470),(1572,73450287285873046319087750),(1573,8412728725739174199456),(1574,12987016787981637378080),(1575,8929061897423448850567),(1576,14362820666),(1577,1634859997224173600),(1578,4612208486566060097565),(1579,9298086833846011830353),(1580,623994323983066660774645071931),(1581,968387179649744979),(1582,73148055835488382084071558),(1583,309519165923789313519502458912),(1584,87971601817747),(1585,716158662817300544),(1586,133605830836307),(1587,702614872478982169),(1588,788217906391654539),(1589,8265069165717538734161),(1590,932341339932188702),(1591,8264866511983463235723),(1592,8412728729038313152669),(1593,963879732268687506),(1594,6936818041613878378638),(1595,1859756),(1596,15302230183),(1597,125355869659270),(1598,138554908754131),(1599,8929151952371149840465),(1600,76171255940842583156785352),(1601,1099011914909573335),(1602,1094495120471548039),(1603,309519165923789306371401580573),(1604,1012654900665982928595003260938),(1605,990912328102273181),(1606,15680295474736128458800),(1607,1026923530787463322),(1608,133603280773290),(1609,8154424767462272884882),(1610,87421308977176),(1611,2398346971951317434382),(1612,1409048),(1613,10551929462364255281166),(1614,15704883306),(1615,846779546028318867),(1616,981871590655615111),(1617,13825835086),(1618,80273610948723),(1619,14630674522),(1620,16242131034),(1621,981870484633411611),(1622,86446239585456102966550542),(1623,12483190842),(1624,38884340828257813667862648739894386702),(1625,8265123242997524987979),(1626,12322888955985366671374),(1627,15704416362),(1628,16242262122),(1629,1974318),(1630,1982551),(1631,8929151952371149299727),(1632,15033794656),(1633,85771571437601),(1634,711654509138894875),(1635,6862891406993494630427),(1636,225322920576877649162462814222),(1637,1409126),(1638,264946673646399610962649014289),(1639,8966144560948835467414),(1640,1094495120404390089),(1641,12322780866295170981919),(1642,11806425149670160719904),(1643,1008859097451470879),(1644,197919140020263),(1645,8265069139324829949967),(1646,73148092724462484783751307),(1647,131951059410991),(1648,109412398870107956040917039),(1649,134156727763131),(1650,124806113878154),(1651,27808651491857247890653210),(1652,86441553675605619815735313),(1653,7895918079570966880271),(1654,1950111969327939609),(1655,123315045737123898500644930),(1656,96723363809133160428855328),(1657,8080601748622762098766),(1658,1008923970047057953),(1659,788217906391629969),(1660,12987070831177367158816),(1661,20771215915288153484462596383238602758),(1662,8707655931444491026493),(1663,117570471193471488694116358),(1664,1013428677307007121),(1665,13577312602188029632529),(1666,264946673867810079443064709137),(1667,37782510941182860168790047),(1668,963817603619627037),(1669,8966135553199758000274),(1670,63145348290970494991996903881989120026),(1671,8412728726289198088337),(1672,113263121064075),(1673,86744375574962615928217629),(1674,1139544312159510685),(1675,8412728728488490205391),(1676,12765583798204147130397),(1677,13577312604388663779376),(1678,1085492869623152800),(1679,139104530170044),(1680,264946977058585754074440130586),(1681,16107536496),(1682,14020088509750865256508),(1683,8892357587951794331808),(1684,1026944424058552477),(1685,1026944424864219296),(1686,122406174417886809864421391),(1687,7600761173241754034209),(1688,1085491220019667089),(1689,9298212975316300472413),(1690,1292559484488859662),(1691,8458542304514273450104985848602655),(1692,1080981565830078553),(1693,139104060358844),(1694,309517351981630540618521763869),(1695,86871888371745),(1696,981870487184056384),(1697,104576031436796394391986205),(1698,1085492868750647441),(1699,12359881541468409315402),(1700,1562817797959811164),(1701,15302271147),(1702,10551803340134145040398),(1703,102816015368339),(1704,1094500068408082604),(1705,8855491099955487432747),(1706,15938549891768062181424),(1707,7600896314764337471503),(1708,911200037070355696843114283038),(1709,10551974491763392094230),(1710,131948912320545),(1711,14631141466),(1712,10603913246),(1713,14362591262),(1714,16242032718),(1715,942144),(1716,1982528),(1717,9298086840441269624910),(1718,9664389136),(1719,9298239962829606887517),(1720,5801393130689613225708247631265823),(1721,16913186940),(1722,56081603305559),(1723,1080949679992872993),(1724,846779545692659869),(1725,940910601039015841510602686524),(1726,264946977058585738679398121486),(1727,131957100494895),(1728,5801279234161443803717103689916438),(1729,9298140900131283918875),(1730,118207567437958),(1731,708167595791243854139286085654),(1732,8929151952371149709393),(1733,9298212957725321977899),(1734,8929174500610688794774),(1735,8929197027404918669462),(1736,16107069552),(1737,16242311280),(1738,16912449651),(1739,125356003917974),(1740,5801308950768048777592174132060182),(1741,12322897975829072568334),(1742,8043618171433854951451),(1743,111527207249060129654824974),(1744,279805884750195533073965260814),(1745,13356089511),(1746,1982488),(1747,86446239585456102966550550),(1748,940906974040123966614305194043),(1749,14362574876),(1750,309519165923789306921090285597),(1751,87971601719431),(1752,118208238706830),(1753,968361891486384273),(1754,1094495120403849351),(1755,8560262142083443261511),(1756,1950091627960090650),(1757,8634085101539662078048),(1758,86446092146665936258908192),(1759,67705712670180088998838368),(1760,73148720008353628869181578),(1761,113810192195719),(1762,9298140883638609731611),(1763,8043618171438351753274),(1764,10551803339584254976022),(1765,37783101309046414865981457),(1766,981870487519322139),(1767,1139534415481405600),(1768,102816350814342),(1769,12987070831177367224352),(1770,599235522865317664702025842832),(1771,1080943082251624495),(1772,8966090515554149974216),(1773,601709891897325901003655594184),(1774,1094495670428688586),(1775,11584825526706189361181),(1777,1139536062600921227),(1778,8264929562378313613462),(1779,7637861884154690543758),(1780,5132014196578408406846446394024075),(1781,626466576730762747728709083290),(1782,846779544618745990),(1783,842258351797813276),(1784,6899798441129537486876),(1785,1661890389269143584),(1786,986406526565703814),(1787,716157562231423000),(1788,56080931741719),(1789,1008919576832491553),(1790,1139531116342124698),(1791,86868264493089),(1792,104580717454789893650120730),(1793,279805581670185881383974608910),(1794,968370137823658123),(1795,932341340804694163),(1796,133605831172243),(1797,7932793586307306094622),(1798,968387730009702539),(1799,133605830803603),(1800,1032515439619671655611617468447),(1801,1008927825250754704),(1802,8929174493463057711238),(1803,132503097753734),(1804,133605830647955),(1805,79171347292193),(1806,8966144560948835467411),(1807,11585361481450796834863),(1808,8412728727938801459403),(1809,972895728220422279),(1810,8929206034605582499975),(1811,986402128519151755),(1812,842270998598467723),(1813,73451099005688527476924616),(1814,133605831139475),(1815,8929237561452778873033),(1816,8117553798961922564230),(1817,990912328303599755),(1818,128106930692230),(1819,1950091627960025114),(1820,13577312604388730609711),(1821,73450545562828421784527052),(1822,76472970819354333479035079),(1823,309519165923708233881460408337),(1824,85771571175457),(1825,702640711069343769),(1826,1080943082922844193),(1827,309508888504624925452580159505),(1828,5387097863744825860129),(1829,70125667094088869978013728),(1830,8966131047950796308680),(1831,8855279415932480438384),(1832,8855450586807208157384),(1833,972895731106586825),(1834,309519165923766788923356061713),(1835,1080980472493310064),(1836,202864257892400),(1837,14228807829),(1838,1013412731167056011),(1839,1058448728246075526),(1840,932332544376094855),(1841,539804124187729901333234540690),(1842,309512818472836928721450778650),(1843,837755296960430113),(1844,856730678146176996341057290266),(1845,69291121041790809157195973726378098714),(1846,9298086822845727629327),(1847,118761685377159),(1849,12765561280206010277919),(1850,27808651527885493341773846),(1851,1053965465220816927),(1852,981871586695659553),(1853,39881586512057762335782971745420148795),(1854,309517351501898090115840081937),(1855,118208238706842),(1856,11843291631065303212058),(1858,702597278212546588),(1859,37782326473734976247775261),(1860,309517351981630540618521722909),(1862,1053900593431060513),(1863,194068164771872),(1864,3579082729848245190688),(1865,8006323827735697686560),(1866,41875550224947929074762709969110941755),(1867,39881586497174370317364903432239571003),(1868,318540520105813772465886256275440091398176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1a481ce8d1075 0xd941108ce7024e 0x3e430884871206 0xb542b3801b019a) (w 0x2d7441349038e02 0x1c0607c87011206 0xf0c0438be509b1 0x27460eb8db29207)) (q (w 0x132424389030dea 0x1f7c2b3801b0a9a 0x2a1e3ee87e706ca 0x229c5adcdb30de9) (w 0x1c043ef8a87035a 0x33606680f90a9a 0x386c39081cf0dfd 0x3362b180cc8e03))) (q (q (w 0x315c38582750749 0x13244e883a58562 0x1fb407c88410a9a 0x158c06685670036) (w 0x187412c88aa819b 0x4f473986930d22 0x27463298b18914f 0x229c3ad87690e8e)) (q (w 0x159c520801b07da 0x3e40668611090e 0xa844634a8785aa 0x17241df84170d9a) (w 0x1a8c37284d909ae 0x197458c4be585aa 0x6c1108be518af 0x1b4c26283850ace)))) (q (q (q (w 0x1d7c417880309e2 0x121c54388270fe6 0x2a1e07c80cd0b06 0x1a4c30e89371975) (w 0x1f9c5f2c13d1856 0x2a1c3ee87d90eae 0x1d82543c0cd090e 0x4f46904de1853e)) (q (w 0x159c00d8de11cee 0x2a1c6fd848705aa 0x1f7a690c0f9019a 0x348407c80cd053e) (w 0x39e44134d21950e 0x33407c8a871a42 0x1954322868c950f 0x24c4739468d8ca6))) (q (q (w 0x24dc520861507da 0x357a690c5670036 0x158c5434de18512 0x4f44c38e72950f) (w 0x1fb40e08d20930f 0x3e44208611090e 0x20d4066876f1026 0xb546bd40cd950e)) (q (w 0x6e437440f98fb2 0x303c7318bc6950f 0x1722690c119088e 0x20f2378c2b70de2) (w 0x5ec5a24e1b9aba 0x4642238bc7066a 0x398e34d8c1a968b 0x2c64738c1ad1a51))))) (q (q (q (q (w 0xefc33f4e7786a6 0x236423784d91d07 0x2c64329865b11da 0x14fc1b282b3082e) (w 0x3a0a20bc5cb0b92 0x136429fc4110776 0x1b8c47688d908de 0xd9415984170db6)) (q (w 0x17bc06c82b6882f 0x1a4c30a8879082e 0x2b4409e8e110382 0x105e2c188490ed6) (w 0x704424c68d05f5 0x3a0e3f38769027a 0x2a940ec834909cd 0x3a2e08c8d21088e))) (q (q (w 0x3a3627f82b10a9a 0xadc739828d18c9 0x1b6c09e85ef11da 0x3e607c875b0dca) (w 0x23b42f786db0de1 0x2b4409e86f18d26 0x39ca632c5f10ed6 0x31943b4813d0de2)) (q (w 0x13c407c8a0d07da 0x3e674680cd090e 0x26ec1f6859f1591 0x13fc607873b14da) (w 0x13fc73b85be8de3 0xd24738887898cb 0xfb422284430206 0x1b6c30e88ed1ce6)))) (q (q (q (w 0x39c62cf85c90dca 0x1a343788aa518ca 0x121c3ec875b027a 0x1bc674684ff019a) (w 0x33145368a9f1375 0x2a7e27f8487181e 0x7743b58d030dd9 0x1a346948955027a)) (q (w 0x319428983530cb2 0x34a2632c4ff0b7e 0x13fc22183491286 0x3a6e13b82f89cef) (w 0x39cc3b5856b0036 0x19744768e7707da 0x167c2e486e50db6 0x13fc552848718ca))) (q (q (w 0x34a40d68e7498cb 0x1a7c1a9810307da 0x16fa73bc4ff16ea 0x31943ab8e771ce2) (w 0x3e43788a9f154a 0x3a3427f80cd090e 0x14e46a48c2a81f3 0x40c45f84e68de3)) (q (w 0x2ef449b8199035a 0x1a4c30e856b0036 0x1d5c09e87d908e2 0x77405b80648333) (w 0x2edc11780710a62 0xd243bd856b1a52 0x13fc2218a37141a 0xfb40cc40b7957a)))))) (q (q (q (q (q (w 0x2f3c37887e7016e 0x2a9473b85bf0b3e 0x1cdc09e84b9097a 0xb743ec87e90eae) (w 0x13fc74680f905aa 0x1c0a05bc0cd090e 0x2d1426440f98506 0x21220ccc0b70c22)) (q (w 0x1d6c6fd82d5027a 0x37fa117c4870fb2 0x306c5f385250a16 0x1b6c4dc892b0dce) (w 0x105c4c685390782 0x10b473d8e8306ca 0x9dc2848578882f 0x8641e0801b0c56))) (q (q (w 0x1d9c3b587610ad6 0xfb42c78e730a6a 0xa7c60d4531890e 0x25542988a408c57) (w 0xe741c9863b11da 0x131437286db0dc2 0x18442cf84290b92 0x2dc0cc822f082e)) (q (w 0x26ea20bc487019a 0x184420b853189fe 0x30aa20bc0cd016e 0x18aa370c98d11ea) (w 0x167c2e486e311b2 0x1fa43ef8531090e 0x6641178611082e 0x306a20bc0cd016e)))) (q (q (q (w 0x39cc47686990376 0x1844520848707da 0x1d5c3ef80cd0fd2 0x664117841705aa) (w 0x38dc37240b7816e 0x6ee3238d368333 0x30443b5422f8c2a 0x18ae048801a882f)) (q (w 0x38ac2cf89431391 0x20ac2438c0f0a62 0x2dc3ee82d5019a 0x194c2838a208dc7) (w 0xf1458e8a630de3 0x1d7c37e80850506 0x21260d681d903ba 0xa0c2cf8aa105f1))) (q (q (w 0x305c1a986fd0b7e 0x12e4552884909ce 0x200c41584870dc6 0x1f7416a80cd1062) (w 0x6a371c0b7105a 0x23d613b88498ad6 0x19744838b1d1b52 0x20c426c86a30d36)) (q (w 0xf042438b5d0fba 0x20c440186e3104e 0x39d205bc0cd016e 0x464396876f0372) (w 0x292c53446e38206 0x2eac00d49438382 0x6b419a88a71373 0x34844e484470ede))))) (q (q (q (q (w 0x17bc15b828d0dc6 0x100c21087af0d26 0x371449e8a4107da 0xac42438c0f0e9a) (w 0x1b8e05b87ed106a 0x77438582830ee5 0x6f43b948a7835a 0x139c60b870b0506)) (q (w 0x12e4746876f114e 0x20d440988530dc6 0x216c06688650fda 0x29343b746e3816e) (w 0x29041e083ed168a 0x1b8c26486111082 0x1fb44098835090e 0x2de06680b710ca))) (q (q (w 0x2da066c1b31d09 0x134473d46e388be 0x1dce74a880489a3 0x28aa453cdbb1079) (w 0x3a5c41349bb83a6 0x75c04f87969497 0x20f42ee883b0dc2 0x37ec7088a228bbb)) (q (w 0x17bc70f47978eb6 0x167c351801b0b2e 0x288e57084d70ace 0x1dcc526c2d503a6) (w 0x20143ec871b101a 0x11bc47886888ee7 0x16542cb83ed051a 0x1d1c36d85c90b3e)))) (q (q (q (w 0x1f7c41d82d506ca 0x38b45fe88b894d3 0x1a6409384d70e02 0xd943a3822119ce) (w 0x1c140eb80d08e8f 0x7f413682750b02 0xb543a3872703a6 0x3462788a690ae2)) (q (w 0x2cf40d681d116b5 0x464716804107da 0x34438b87e706ca 0x1dcc2b3801b14d2) (w 0x177400d40d189e2 0x7f63ef8a6905aa 0xacc3518ced0e4d 0x36ca2eec2d509ae))) (q (q (w 0x6b438087479c5a 0x13c422584870bba 0x6b403f8db08bbb 0x1fa41b282b313f6) (w 0x3440fe85dd0fce 0xe7c1ce83970992 0x13c43b98425098a 0x121c05b844b0dc6)) (q (w 0x20bc5268a4a81a3 0x34438f87dd104e 0x1b8c22584870ee6 0x1f62068c4f1016e) (w 0x7f640288030f2e 0x1da2159ca691975 0x165449b83ed159e 0x16042b385b70036))))))) (q (q (q (q (q (q (w 0x1a64136861d11da 0xa7c26b8e990d46 0x121c22581fd0566 0x39e416a8a228567) (w 0xacc3ee8827105e 0x13c406881fd09a2 0xe741cb844b090e 0x2dc3718425098a)) (q (w 0x135c67686a281a3 0x1c6c16a81d30567 0x228a268c8050fb2 0x1fc4c989250b26) (w 0x1a3408c81270356 0x164e16a8277163a 0x24e40d58bfd0dfd 0x86408c8e2d024e))) (q (q (w 0x164c58e85350d1a 0xb542b5801b04ee 0x17766308db28b27 0x164c3b9c1ad0e02) (w 0x13443ef8563107a 0x135a2c9c4870896 0x121c3b9879795ca 0x5ec0d447738896)) (q (w 0x97a451c1191172 0x100c2878bfd10d6 0x228c03f89930756 0x1fa41e0856b0036) (w 0x18ec49581190ac6 0x121c26b86a30d32 0x288e3f280b70896 0x6b40e885dd0de9)))) (q (q (q (w 0x164c3b987171446 0x121c22584d10992 0x13141ce839301a2 0x134605b84250dc6) (w 0x158c00d82771061 0x74c16a88fd0ad6 0x134438f87dd104e 0x2dc371844b090e)) (q (w 0x23d441e44d181a2 0x6e43468b1d0ac6 0x1d8439082d5027a 0x164e24388270fbe) (w 0x1a36243844b0f2d 0x1d5c3b9c9371091 0x1a8c30e868d0fba 0x7f42c9829f09ae))) (q (q (w 0x112c24380d109a2 0x1ab2068c0b70dc6 0x7f666c80690bee 0x134640183c11061) (w 0x27f22c9cad110b9 0x24dc3b045f786ca 0x16dc2c0468d904e 0x3a4c278826d0b2a)) (q (w 0x21841b2846f07da 0x1a6447688351026 0x112c39681d309ae 0x1fc45c45b7890e) (w 0x1dbc2db886513f6 0x39a41b28127027a 0x23b441a881310c2 0x1cb40e984d70d32))))) (q (q (q (q (w 0x15e22dbc4870896 0x6c03f827715d6 0x1dba3cbc56b1146 0x21941e087970ee6) (w 0x18ec26488350ac6 0x1a744aa86a30c3a 0x1cb440981d309ae 0x16dc42d844b090e)) (q (w 0x1094262839d0fda 0x2dc429886f1082 0x174205bc0d10dc6 0x1d6a068c5811352) (w 0x17422dbc8031cea 0x344422346e3849e 0x1dce5e3811902d6 0x339a3cbc2d314bd))) (q (q (w 0x1cea429c13305a6 0x2014437c8031a32 0x1d040d9876091eb 0x1d824d4cd3f0fbe) (w 0x27ee14f87df19ae 0x2c02511c31314ad 0x36e43514a4b8236 0xaac2cb4a4d851a)) (q (w 0x23e452bcb7509e2 0x29a62d285bf09fe 0x1da23b9c54d0ee5 0x32c43af875b186e) (w 0x6c1258023174a 0xb342b382f103c2 0x2dbc1468397073e 0x14c43148597098e)))) (q (q (q (w 0x1dcc2d2848709e2 0xac405b8a691446 0xac451187731352 0x1302011c0b714d2) (w 0x16fc27f802314ae 0x2a72011c0b70b4a 0x1cbc3ab869305a6 0xe7e6628e7508e2)) (q (w 0x1d7c1698aab140d 0x4641cf87dd0e7e 0x2dd41458103035a 0x13fc24388f906a6) (w 0x14c21cfc5a50b7e 0x16941cf8a230ac6 0x18043ef439f87da 0x39d43b046018e02))) (q (q (w 0x2c444244629904e 0x16dc3ab876b0ee7 0x20c22dbc1031cea 0x16dc40187dd0ee6) (w 0x4644fd81030c52 0x12fc260851b16ea 0x8c34f83ed073e 0x16942df84ff090e)) (q (w 0x8843594023816e 0x16de22e88f8873f 0x16da314cd2f0fb1 0x22843f445b791fe) (w 0x1dce27889228d67 0x1a4c2f782b7051a 0x20ec3a081331856 0x342450c45f100a)))))) (q (q (q (q (q (w 0x2dc2d282b10b7a 0x1094263839d072e 0x3572068c02308be 0x135431484c78782) (w 0x4fc47a462989ae 0x16541f687af08de 0x18a434c88ed09e2 0xb34450844b01a2)) (q (w 0x117c2d2842516de 0x34624380b70046 0xaca09fc133151d 0x121c225873f038e) (w 0x10945b782cd104e 0x1c7c22f80b70b4a 0x1f72450c7dd0046 0xb3422584870566))) (q (q (w 0x2dc2d2842516de 0x209c38f873f038e 0x346011845f01a2 0x11bc3f18ced0d25) (w 0x242c1f68365059a 0x20244a488470e46 0x34426088371056 0x118422f80b7090e)) (q (w 0x2a3c61940d18046 0x1d043ef8133038a 0xb342d2845f0e42 0x9dc0e988fc838f) (w 0x1c3439b87490567 0x1a642b5801b027e 0x112c0e385630c52 0x2dbc45082cd0b4a)))) (q (q (q (w 0x2dc06885a5084a 0x4fe011845f090e 0xb3400d82b30fc5 0x1c8c4858e570ad6) (w 0x130c2608563106e 0x117c23080d1027e 0x2dc011844b084a 0x344c6b84023890e)) (q (w 0x204c3a688610ede 0x1c4472e86e8816f 0x390a068c1c50392 0x1c343408def13a6) (w 0x1cba068c18f01a2 0x390209fc70f038a 0x34408b81a90132 0x33409f40d196ca))) (q (q (w 0x108452140cd835e 0x271c7118af4827f 0x1a4a0e3c119035f 0xd9423781c99462) (w 0x1f3c3ea87350f7a 0x1d5a159c7c50f82 0x64c2e48def05ca 0x23b430e86db016e)) (q (w 0x2de09384710d26 0x27841adc35b0b01 0x59402c80b71bc2 0x40c08d819b03be) (w 0x283c250859f035e 0x844266839d052e 0xfb420182b30ace 0x13fc4e084f114da))))) (q (q (q (q (w 0x117c72689c9035a 0x303c26484870046 0x1ef45978754816f 0xf1472a42b38f82) (w 0x1ef43e886f30c53 0x1f043e787d50e6a 0x46448789189143 0x1b3e367865491eb)) (q (w 0xcd247fc8e919a9 0x12840cd84471756 0x9aa450c1db1142 0xb1417a824b055a) (w 0xcd402c805f088e 0xacc2508ca102ca 0x16442b7845f1142 0x29b4201845f0a62))) (q (q (w 0x1cfc62a87dc8567 0x14c42cf82b3106a 0x303c0118487035a 0xace05b84c908be) (w 0x1cfe22f84ff1c55 0x2dc39f82b31391 0x2de264845f181e 0x71c69042b38ac6)) (q (w 0x1dac5508cd4838f 0x128239fcac905ca 0x1f52450c23302ca 0x1f1439a87bd0e7e) (w 0x8c24381c71142 0x303c2648211035a 0x16442c785350ad6 0xe7415985310b3e)))) (q (q (q (w 0x100c13f84cd1392 0x2dc536813f07da 0x303c264845f09fe 0x1f1c1b28902816f) (w 0x1f043e7801b0de6 0x71e1ed87ac827f 0x37a108ca4f14b9 0x11bc61580450102)) (q (w 0x1a6449588ed0752 0x1161b283c309b2 0x135a040c2891781 0x1a6423783a90a7e) (w 0x186443889310cee 0xfb455440df8c2a 0x7c2159c445088e 0x324459a805f0296))) (q (q (w 0x133645887c68993 0x1bcc15981031725 0x9ec0ee87551aae 0x121c22f89c11a52) (w 0x1d1a13dc7c10f96 0x1334278813f03ae 0xfb459e413f890e 0x40c15980410896)) (q (w 0x35f409b80df0f52 0x4fc3aa8d570382 0x6c1b2827b0f8e 0x1f043e787c90f7a) (w 0x8c2c18487085a 0x159c27886d3016e 0x2edc0c08b3481bf 0x13fc55289c111c2)))))))) (q (q (q (q (q (q (q (w 0x27e209fc4bd08be 0x13240be82e9001e 0xa5c59881af0236 0x37c09f84c50636) (w 0x13c436980b70ace 0xb14121858081bf 0x283c6af82e90b72 0x13141cb839d052e)) (q (w 0x1b4c06f87c5027e 0x37e05b802309e2 0x217209fc9c50e21 0xbdc4cd427b8782) (w 0x1b9c46c86c11836 0xb1217bc3c10d6a 0x71c14d814b03e2 0xd9413d41c787b6))) (q (q (w 0x210213dc3ad0756 0x33544324397914e 0x22c44e743db8fda 0x1f443e3801b0a72) (w 0x1f043e787d50f7a 0x53c0a58780899b 0x1cfe47f898c8a7f 0x1ec23a3c2971661)) (q (w 0x51c5f947ad828e 0x16fc1558b748f63 0x1b6c2e2859f0b2e 0x28341f6846f11da) (w 0x2286243845f154a 0x228c458804517dd 0x1dd40b78487031e 0x142c2fb40458f7e)))) (q (q (q (w 0x1a6449586e710da 0x1143aa81c11836 0x121c3de84cd1c5a 0x1f443e087cf06ca) (w 0x14e445087c70faa 0x1f543e887cd06ca 0x13c43e587c10f9e 0x8c611881f0808b)) (q (w 0x2eac264817d0596 0x38b42b784cd852e 0x2dc06f804509e2 0x38b426640458046) (w 0x8c02287c5016e 0x11606f856f09e2 0x109452040df8ac6 0x10a467144258842))) (q (q (w 0x6f44a244298842 0x22861e28e02899b 0x228e13b81dd0de6 0x22fc37981030999) (w 0x133622f84ff182e 0x9dc26688a31a51 0x12e43de85630fa2 0x1d5455287cd0f82)) (q (w 0x1142b5801b1aae 0x2af405b84ff1d16 0x7c225cc02308be 0x13240be89cb143e) (w 0x2a9455e8a4b0972 0x11405b845f09fe 0x29042c785308973 0x163e1668182899b))))) (q (q (q (q (w 0x15ac00d88b11621 0x1f043e887bd090e 0x11401187c701be 0x397c29a40df8972) (w 0x6bc2668abd0236 0x32440be89ca835f 0x2dc0d787470a66 0x15ac1c9839d0c22)) (q (w 0x12e421484c50ac6 0x139a022c0df008a 0x251205bc3e303b6 0x195a06fc0850506) (w 0x6b406841af8c0e 0xe76614876881a3 0x622214c45f14d1 0x17c648418998ee))) (q (q (w 0x21cc66a44b9966a 0x203c308c193099b 0x29ea3a3c7d90eb6 0x21d423748a385d6) (w 0x16545b783ed059a 0x288c0e684f1084a 0x1ef42d284870e6a 0x1f043e287cf06ca)) (q (w 0x8c02284290f8e 0x13c415589228853 0x130458685bf16ea 0x1142d284290986) (w 0x2512214c0230f96 0x46413b87551aae 0x2dd473387d10206 0x16dc47c85bf0a36)))) (q (q (q (w 0x130e3de87cb0b4a 0x1f4429882770bc5 0x10945b782cd0ac6 0x130c3e38a23039a) (w 0x1ef42d284870e6a 0x10a42b5801b0046 0x34545e044c3808a 0x11401184290986)) (q (w 0x13c44518c768047 0x8e02280230262 0x8c5208425185d 0x291457b8a6c808b) (w 0x11d4243883f07da 0xd940978a011a86 0x21644a888331022 0xbec16389408853))) (q (q (w 0x2dd407b85bf16ee 0x10840228bcb081a 0xc845f383b909c2 0x20cc22f8447088a) (w 0x159c43144c39022 0x178e2478c1b0b6f 0x6c2f184c3107d 0x2d2c0c980910206)) (q (w 0x197430e86770d32 0x10a4349868f11da 0x6cc42c816f12a2 0x10a64088833025e) (w 0x112261c55711c5 0x291458a8045933a 0x178e427882308be 0x22c62d584c30b9d)))))) (q (q (q (q (q (w 0xd9411084931d0d 0x25260998ce691ff 0x46408a83390079 0x12a46028a84807b) (w 0x23e219cc5a5096e 0x117c27f85bf0a36 0x1cd219cc5a50672 0x1f143e087cf1736)) (q (w 0x138418c8a5892a3 0x158c2b284ff184a 0x1d9c35f87449353 0x331a503c7250f9a) (w 0x1bea506c19310f2 0x2140cb4a2399d6 0x290e0148aca9463 0x95252bc2e50b91))) (q (q (w 0x2ac41d54a59844e 0x2a3e246883294d3 0x139c47c84a915ed 0x199a54fc84f09c6) (w 0x6a40d280f500b2 0x114c22a86689553 0x20cc0eb8a129563 0x284e24e848d0e96)) (q (w 0xaca565c1110351 0x1ee43b68cbf007a 0x159c1b284290512 0x20cc408885f0b02) (w 0x1d2c2b285630a36 0x121c25f88f90952 0x155c3f5884f148a 0x2b4640c845f11c6)))) (q (q (q (w 0x2b444e084df1161 0x206422f884f153e 0x2a7e4398b189163 0x15f45364ad19156) (w 0x2c5442783d71382 0x2c0640c845f1162 0x22c458085650bc5 0x26da2f1c8590b66)) (q (w 0x26445c280b90976 0x199c522823d0226 0x178c427809707b2 0x291211ec45f1cde) (w 0x8f40ef48b18952 0x1b7421183b0847b 0x178c42783d31202 0x23e464043b188be))) (q (q (w 0x11dc05c4991909e 0x117c5228991065e 0x8f62f1823d0762 0x6a1d8c65305fd) (w 0x65c04184778ada 0x108c222810310fa 0x213c1e989010dba 0x1fac14181ad08be)) (q (w 0x178c43181dd0e12 0x2a9c25580b89603 0x2c0422f884f148a 0x240211ec76d047a) (w 0x138c27383d31ca2 0x178c427845f047a 0x13c460423d9032 0x4a42f383210f2a))))) (q (q (q (q (w 0x40c0838105088e 0x2e0a027c091128a 0x26cc42f4aa78226 0xeb42ba852306be) (w 0x6e4495895512f2 0x194c32c824504a2 0x238c39585090a1e 0x24413b8c9705f2)) (q (w 0x20443b685e310c6 0xb343f58859047a 0x2ddc5f089909603 0xc841d583b9148a) (w 0x178c0cb8103088e 0x206422f823d1022 0xbec329892b10e2 0x1fac3b6872b0372))) (q (q (w 0x32c3844b2f859a 0x111c19a8349010a 0x9ac10782ad1b0a 0x9141278b2f00fe) (w 0x20443b688e30496 0x6c40c845f047a 0x21c46e44b019602 0x1d2c4fb87d30ca6)) (q (w 0x277425588670942 0x2f2c08182ab15ae 0x1a7c2dc8b75069a 0x1cac0dc8b01047a) (w 0x264418a87eb0eda 0x27762f1881908be 0x24444d88731695 0x10a442f856b0f72)))) (q (q (q (w 0x12a425f88330e96 0x218c42789dd1626 0x117c11e88110bc6 0x1db439581b91032) (w 0x40c06f44298fd6 0x27761f188bf0e12 0xa0c17f86f1158d 0x108c60b8709010a)) (q (w 0xee44ee8a6d0dba 0x1cac0dc8429148a 0x204442c88190fd6 0x218c427876d047a) (w 0x574584423d8bc6 0xcd407a8033081a 0x1b742118901178e 0x111c2f1884f117e))) (q (q (w 0x117c11e8119088a 0x2cb454044299032 0x31fc40882830de3 0x76c4cb87eb0e12) (w 0x139c4c88bcb035a 0x4642228429148a 0x178c431881908be 0x21cc0ca423d847a)) (q (w 0x65a214c12d16be 0x21c449585e394d2 0x2776089894c9323 0x20ca536c2770fd5) (w 0xd041354b0196aa 0x46c1078bab1612 0xab46c243418012 0x8a4036826b0196))))))) (q (q (q (q (q (q (w 0xd06427834111c6 0x2cbe065807303c1 0x1046208842f0cfd 0x10bc41181190889) (w 0x218a217c44b07da 0xf2c6c4867f8aca 0x11c4476869909b2 0x2f411e883f085e)) (q (w 0x13641c78576968b 0x2d2e1e386990d82 0x1eca5adc23d1889 0x31f429847b38236) (w 0x123c2384b5d9bc6 0x5840a788330e96 0x2fc43338b5d024e 0x1ecc11e883f04ae))) (q (q (w 0x11141f6884f11da 0x2444088447065e 0x111470a8b6f8eda 0x24440887b304ae) (w 0x37a44334b778eda 0x86412d850914c6 0x1ac1bc83c700ca 0x1d2c41989090b6a)) (q (w 0x372443c8cff1492 0x1e643fe884d109e 0x20c384808d00fe 0x49c41180911022) (w 0x1fac0e081030326 0x149a531c23d107e 0x217c29d88590a1a 0x2e0e10c823304b6)))) (q (q (q (w 0x197466a82cd0591 0x217a5c2c7eb0d96 0x2e142bb853b0ad2 0x8f441f83c71706) (w 0x28742208de69707 0x1d2c41983790d42 0x19a42ed8129026e 0x298c3e98b831212)) (q (w 0x44c0c98667024e 0x220c3738b770206 0x1ff4426884f10e2 0x20fc3f581c10f32) (w 0x1fc3958571047a 0x20c3848089011a 0x1db404888110f66 0x194c44d4a639046))) (q (q (w 0x255a5c1c7eb16ef 0x242432c8cd9078e 0x12c2ed82ff0d56 0x65412e8105020e) (w 0x220c531819704be 0x21343958b8310e2 0x2d6c22587990ffa 0x20fc3b687eb0382)) (q (w 0xe1c26c46ab847a 0x26421c3c48b08de 0xcbc40880910776 0xe1c41983f7063e) (w 0x194c32d88ed11b2 0x704427838505fe 0x111c11e883f0fd6 0xeaa1c3c44507da))))) (q (q (q (q (w 0x159440849578122 0xc84495895714c7 0x208c3558863088e 0x2e0e5ad844b0eda) (w 0x16042b282891b11 0xee42dc8c7d0aae 0x6c444989f2970b 0x1d2c02783cd017a)) (q (w 0x1ff442785570bb2 0xbfc32988710f32 0x20fc3f5876d0382 0x218c2df851b047a) (w 0x41c11185da809f 0x20c5c9825d020a 0xeb4291825c8363 0x150c0d883cd0122))) (q (q (w 0x2e140278867054a 0x241c26988e30472 0x1954441892b1706 0x1aec33e82ff0ca6) (w 0x190c48483110cd2 0x11142238321070e 0x1db43f581c10f32 0x218c395844b107e)) (q (w 0x8f45ad88230d56 0x298a027c84d0ffa 0x1fac0e089450122 0x13c081823d107e) (w 0x13e35588630eda 0x6c61dd848b09b1 0x3121c3c04f1975 0x1cc52c43cd8796)))) (q (q (q (w 0x4a43e9874b05d2 0xe3c484866919fe 0x213426c85770a6e 0x8f441f87990ffa) (w 0x15b44084129850a 0xf3438481290782 0x25542fd88d9032a 0x196c083812110e2)) (q (w 0x238c39586530cb2 0x20fc0e082ff128a 0x6c1c38863047a 0x199a090c76d009e) (w 0x21409041298226 0xe1e3b687eb0506 0x20621e6c9351771 0x46c09445438232))) (q (q (w 0x111233ec8190253 0xaa456f884f161a 0x1db2355c8190556 0x191415b812d1bca) (w 0x1d2c4a08ad30ca6 0x3cc07486ab00f2 0x20fc14682ab053a 0x1cac47187eb047a)) (q (w 0x19f415740798fa6 0x14765ba851c81d3 0x121c2ea82530315 0xd943b6874b1286) (w 0xf0441988b90426 0x2d5407a80eb10be 0x2fdc2b582691022 0x20642b388630ada)))))) (q (q (q (q (q (w 0x3a410782ad03de 0x1cac0e988e300f2 0x1f4c3f5823d107e 0x218c109883280f3) (w 0x15b470b881116aa 0x217c40c823d107e 0xbbc3a581d30ad6 0x8f441f872b11c6)) (q (w 0xab415481ef0fd6 0x1e603c87d3041e 0x2b7c0048bf71031 0x1e407482ab053a) (w 0x31d404d870880f3 0xf045b9826d0506 0x199c431856d1022 0x89c1758c9f0ace))) (q (q (w 0x1cac0e988e300f2 0x1e63f5823d107e 0xaac2b68c5d1031 0xbac6f182c502c2) (w 0x8a40068007109e 0x22fc1f440eb91c6 0x9ac12a8399055a 0x1c2404a806d0682)) (q (w 0xf045b9826d0506 0x1cac0e9856710c6 0x8a43f5823d107e 0x206440888e300f2) (w 0x35343b642538ada 0x1c2233ec07f014a 0x38c40f08387018e 0x136c243849708aa)))) (q (q (q (w 0x204462e83c11836 0x8f441f872b03a6 0x15b440c874b0fd6 0x159c15688631b0a) (w 0x236433e826b1032 0x1d2c329865b10e2 0x92c177824f15a6 0x3ac3e98253059a)) (q (w 0x1e4003800d0452 0x20fc39581d311c6 0x48203cc7eb047a 0x19c06080bf1172) (w 0x3f40ba8177024e 0xe3455886cd0bf2 0x241c46c85cb09b2 0x259c32a865b0c1e))) (q (q (w 0x12744fb845508a6 0x1ff442682e5136a 0x1fac11e883f03a6 0x2f42b68d8880cf) (w 0x1c241428340817b 0x8f441f83b9017a 0x62a05ec8e31032 0xfdc13581010496)) (q (w 0x342238443055a 0x2fe0a880710452 0x2fc19a831515f9 0x20cc0a8806506f2) (w 0x13642258487091a 0x20fc0e9884f09b6 0x1c400387eb047a 0x8a440c80670e96))))) (q (q (q (q (w 0x8e403c88670086 0x19e05e88e30e56 0x9b43e982cd18e9 0x197417f8b1905f6) (w 0x1cac0e980670d46 0x219c3f5823d107e 0x19e471822900f2 0x27dc17d858f0e95)) (q (w 0x8f441f872b03a6 0x115467d40718fd6 0x136c26c8105020e 0x196c43888d91462) (w 0x36243b680710ca6 0x29438481e31022 0x254054805900a2 0x2134006804300ce))) (q (q (w 0x1cac0e987990ffa 0x219c3f5823d107e 0x4142f3406780f2 0x13422a8cef00e3) (w 0x136c26c8195032e 0x20446c4876d0752 0x5405780ab0136 0x74c3cc87fd109a)) (q (w 0x1fc3f5823d107e 0x2364329892b10e2 0xa0c43140958cb6 0x2ce2b680b2815f) (w 0x112c6228a811045 0x43c4088d8909b6 0x1cac0e980b31c0e 0x24ac3f5823d107e)))) (q (q (q (w 0x199c32d88d90ca6 0x33bc02685e6817b 0x16da05fc4d90752 0x213422a80bf0782) (w 0x1cac0e987990ffa 0x219c3f5823d107e 0x123458040bf80f2 0x65c08380bf09ae)) (q (w 0x2064408876d032a 0x20fc0e980a3013e 0x21c403f87eb047a 0x196c46c86531256) (w 0x219c04a866701a6 0x28e033872b00f2 0x362405fc95909b1 0x2f4058814302ae))) (q (q (w 0x25433380a30166 0x1cac0e9865b11b2 0x219c3f5823d107e 0xb0a04ac06700f2) (w 0x2bc38440a3852a 0x28c333809b0ace 0x1d2c3e982cd044e 0xbfc4fb8b1905f6)) (q (w 0x1cac0e988e3012a 0x219c3f5823d107e 0x28e204ac06700f2 0xa1417f88631b12) (w 0x15b442f826d050e 0x238c113856b18ea 0x8f441f872b03a6 0x25403c88670fd6))))))))) (q (q (q (q (q (q (q (q (w 0x83c14e80e88137 0x92c13540a38cce 0x83c05182270136 0x25403388e30cce) (w 0x2d54547898c8137 0x2064431885f120e 0x15b42b3856b0caa 0x8f441f82cd15a6)) (q (w 0x1e4433872b0fd6 0x306a051c09b0012 0x20fc4088b55151e 0x15b440c8009047a) (w 0x8f441f872b03a6 0x26c03c88670fd6 0x1f4a04dc65b11b2 0xbfc58c826d18ea))) (q (q (w 0x74c2b388630136 0x1fac11e883f0e56 0x28c04a807910ce 0xa3413380e8812b) (w 0x2c643298645056a 0x86411387d305aa 0x1e44338067012a 0x20fc39581d311c6)) (q (w 0x323a033c7eb047a 0xa7c4a2407982a6 0x20fc08181190eda 0x65a04ac7eb047a) (w 0x1caa04dc0831a6a 0x8f441f80a383a6 0xd6c06540af8fd6 0x255c29383b90a6e)))) (q (q (q (w 0x216442f850f0a1a 0x29b438488630ac6 0x19dc12e826d04ea 0x185430c86b10c6e) (w 0x1fac04887a90b0a 0x86408180670f72 0x4a402a805b0236 0xec2059c0af1032)) (q (w 0x218c53687eb1106 0x2bc05988110aca 0x2c8a05ec0670f72 0x4f43a587d30982) (w 0x37a441980b9025e 0x213c29b853910ce 0x1594431856910be 0x2d0c26081e08183))) (q (q (w 0xee416683b70baa 0x2554329857905fa 0x37a430c88710172 0x14e406088670326) (w 0x143428489630a6e 0x26c38480bd04b6 0x216442f886314da 0x2cc40885690aca)) (q (w 0x16c02a805f00c6 0x213c0c788190252 0x19c3dc87eb047a 0x15605782190206) (w 0x154059c5430ed9 0x1154229804e80ab 0x19c3dc823d107e 0x2f674784da809f))))) (q (q (q (q (w 0x2bc060c87b0fd5 0x14f468d852681d3 0x35433040eb843a 0x6bc09140fd8836) (w 0x1ff442680fd1136 0x10c08187eb0f32 0x1a8c26b808d0252 0x1ee4536804f01d2)) (q (w 0x63c40c872b00ce 0x2bc11e883f0166 0x3a443e819281d3 0x13c05e83c9078e) (w 0x1fac11e883f14da 0x1cac0c780af0206 0x19fc05980670f72 0x19c3dc80911022))) (q (q (w 0xa8c57f40e98166 0x106c09140fd8246 0x135c30b86070e56 0x3a40cb88710d32) (w 0x8f441f80b30206 0x3f417d4121815e 0x1fac3cc884d012a 0x206439580670f72)) (q (w 0x21c432986170c0e 0x2bc08180e9032e 0x19fc40840958166 0x25432183bf0792) (w 0x136c26b838b0242 0x8f441f87fd109a 0x3a40cb88710d32 0x25605980af0206)))) (q (q (q (w 0x8f441f83bb14c5 0xe241d48a6281fb 0x8f441f80fd09b2 0x21c434c86190cee) (w 0x2bc08180e9032e 0x2540278a6d10c6 0x1ee4059818f0e56 0x1b412a40fd80ce)) (q (w 0x28ec43388e30aae 0xbec16680fd1562 0x9b4536827110c6 0x21c43298095009e) (w 0x4a439580e9032e 0x1e643fe884d1032 0x1ee43f5823d107e 0x154057810300ce))) (q (q (w 0x1faa02ac0b3031e 0x1ee402a87091726 0x156059810300ce 0x1a8a04ac2ff0fd5) (w 0x8f441f84db0182 0x49419f8038815f 0x181408682fb0546 0x176c00285f314ba)) (q (w 0x35c64d801f009a 0x1ea44ab83a9032a 0x9c42b288110122 0x182449580af04ea) (w 0x1a8c34c865d0c3a 0x1e643fe884d09b6 0x1ee43f5823d107e 0x314c294401f80ce)))))) (q (q (q (q (q (w 0x19a41b285470912 0xefc2f384ed0d7a 0x2e146fe40af8776 0x4ec11a883310fe) (w 0x98400e80af0086 0x158c164885f0432 0xb7c3e988670e96 0x1ff442682cf05c2)) (q (w 0x15c411e883f0f32 0x1fac1378091003e 0x1ea406b863b024e 0xb3403387b90c3a) (w 0x135c49683ac815f 0x187c1068cef0a1e 0x12c095804d04c2 0x18ec0488cff0bca))) (q (q (w 0x17a430e87a901ae 0x41c395404d8c46 0x2bc57f8a5d009a 0x1e643fe884d05f6) (w 0x8f441f801f077e 0x1ea43f5826f04e2 0x204403387b90c3a 0x32c03988e2809b)) (q (w 0x19c4a780250056 0x9c01680ca804b 0x238c0398447066a 0xbec0b9874b0b7a) (w 0x206402a87eb0a36 0xb246c7407384da 0x365c2ac8251161a 0x2064033884f16a6)))) (q (q (q (w 0x2ce2c080af80aa 0x135c093826d00e6 0x36241dc804d0d46 0x13611e883f003e) (w 0xd7c1d685bd0d29 0x213c2c0851b143a 0x1ce136881900aa 0x20cc039857b015d)) (q (w 0x135c5d9848d0e96 0x173a039c23d107e 0x2cc057c57b0b72 0x135c243807310ce) (w 0x194c32d892b11b2 0x36241dc8127009a 0x204403387b90122 0x9b411e883f003e))) (q (q (w 0x30651d82fa809b 0x54c58440e999de 0x1d2c419814d004a 0x219c5d9848d00e6) (w 0x135c2438055015e 0x96136823d107e 0x160407484c310cd 0x194c34c84d7004a)) (q (w 0x65430c88710cee 0x21341368271009a 0xee43f587990ffa 0x19c3dc80911b12) (w 0x20fc00f8811077e 0x12240a04025847a 0x179c30686690936 0x12c2f3404d800a))))) (q (q (q (q (w 0x97c12e80d7003a 0x21c444187a9032a 0x158c42f40738122 0x12c24484ed115e) (w 0x19a424d80d7003a 0x1ea40ca825f04ba 0x194c438888300e6 0x1e643fe884d012a)) (q (w 0xefc03387b90122 0x20fc00f88110776 0x947488025047a 0x15943f5823d107e) (w 0x2cbc067401f8eda 0x16428d80b2804b 0x9473780bb066a 0x8f422388e313fe))) (q (q (w 0x9d4384826d00aa 0x208c3f580670f72 0x7c225856516b6 0x12e027872a804b) (w 0x20ca012c01f004a 0x26441fb869919f2 0x15411e883f088a 0x2be03387b90122)) (q (w 0x20cc2ec8a350e95 0x16ac2bf894711c6 0xee411e883f109e 0x2cc05788668167) (w 0x1c241f283df1a8a 0x941dc804b04ea 0x208c2b288110122 0x1db400f844b16b6)))) (q (q (q (w 0x19c3dc87eb109e 0x1d2c0e48470803f 0x36cc0d581d7024e 0x123402a87eb17fa) (w 0x2f1a012c23d107e 0x49c025c8b9076a 0x12340128709168a 0x11144ee83f71066)) (q (w 0x8f441f8819088e 0x7c217844b00aa 0x15945e34025862a 0x36344ba840d02ba) (w 0x206458a8447088a 0x15403385c1004a 0x37b2012c44b003e 0x17545e58c011bc6))) (q (q (w 0xabc36f855705d6 0x111c2228da31b1a 0x154033884f1032 0x112c0128867015f) (w 0x2bc00f4025803e 0x1d2c0a3804a815f 0x111c2228d8d136a 0x2bc4338819162a)) (q (w 0x19c3f5823d107e 0x12e012801f00aa 0x2fc462380a70ccd 0x2be40c805500ce) (w 0x2ce00489751329 0x52446c8bb30e95 0x6ac4d1840d14be 0xb545b58b7f1612))))))) (q (q (q (q (q (q (w 0x1fac11e883f0fa6 0x2cc025845b004a 0x15400f88190aca 0x2adc4af40bb80ce) (w 0x20fc5fe87091b12 0x19c3dc87eb047a 0x1d2a067c025003e 0x20fc06787ad136a)) (q (w 0x7c01287eb047a 0x38cc5fe8b90804b 0x2aa462e8667188e 0x2cc05d8025132a) (w 0x154033823d0aca 0x11844278b0d003e 0x2caa012c8190096 0x8f45b5866702b2))) (q (q (w 0x2dea05dc05500ce 0x7941578d45118a 0x6ac0d487ad033a 0x15411e8565019e) (w 0x213c586855508b6 0x12c01288670176 0x2c1a067c01f1032 0x6ac4d18bcb0b76)) (q (w 0x2ec0678b7f1612 0x2c3400f805500ce 0x219c40c804b109e 0x1594059401f804a) (w 0x1540338819003e 0x170c2ea8866803f 0x9624382cd0a6e 0x1cac02780af1b19)))) (q (q (q (w 0x112c3d98447088a 0x7c4318a6d00aa 0x12e40c80670f72 0x2dbc0ca812716b9) (w 0x25d405786670eda 0x21c4222884f1b1a 0x111c197889b0ca6 0x1ee402a88190f66)) (q (w 0x7c43187eb00ce 0x20c2848910809f 0x252057c8a90e62 0x1ee400f886314da) (w 0x3fc092409580ce 0x7fc2fa86690072 0x23469685df0bce 0x3540c940398112))) (q (q (w 0x15d205dc1050246 0x82419585110a42 0x177c01c866d0a2e 0x3ac26d83c90176) (w 0x1b9c303895511b2 0x196c43888830d52 0x25432986570cb2 0x234044856910be)) (q (w 0x1e643fe884d015e 0x218c536823d107e 0x16cc03387b9003e 0x1cac02583a310b2) (w 0x213c0278b0d070a 0xdbc5a640399032 0x1d2c24788331bea 0x132c1dc870903ae))))) (q (q (q (q (w 0x8f441f84db09ae 0x12c40c801f10c6 0x22e40d48e8f015f 0x1fac03f80390eda) (w 0x7c4318a6d00aa 0x13c58680670f72 0x6a201cc819109e 0x2c3405088b9015e)) (q (w 0x1c2440c884f009e 0x29b443d86a30996 0x1fac03387b900aa 0x20fc00f88630096) (w 0x14242ba40af847a 0x194c12f82fd004a 0x65430c88710c6e 0x7c4318a6d0fd6))) (q (q (w 0x9642c80670f72 0x41c08282230099 0x220c0cb825d115e 0x9404a865310e2) (w 0x1ff4426856910be 0x2c341c2872b0f32 0x1b2c40c884f009e 0x1a8c26d83c909ae)) (q (w 0x1ee4536803910f6 0x218c02587eb00ce 0x1db411e883f003e 0x284c2a24025815e) (w 0x32fc3b6852308a6 0x255c2a584db00fe 0x23644b0825b10da 0x8e4441892b12aa)))) (q (q (q (w 0x196432d85150a12 0x2c4456388e30ca6 0x1ff422383211136 0x21643dc8a6d0fd6) (w 0x20fc01288110782 0x7c40c872b10c6 0xe611e806700aa 0x2f2025c6a309b5)) (q (w 0x20441e080390896 0x7c4318a6d004a 0x1ee43f5823d107e 0x20fc3f580a300ce) (w 0x564519401f847a 0x138c05b8aa4804b 0x1361e0892e8073 0xbf42a582cd0bad))) (q (q (w 0x1a8c34e865d12aa 0x13e1e0827709b6 0x26ca02ac2e519a9 0x7645d6406788f6) (w 0x28e0ae8482812b 0x26f2057c48d08dd 0x3b416540bb8db2 0x60424140cf852a)) (q (w 0x13c42e68d0b05ea 0x2db206acb35052e 0x137c074c3b70ad2 0x3f63c785f681d7) (w 0x1cb207fc0850e0d 0xe4c1bf410d8372 0x48e12f801a8243 0x114612857d09c1)))))) (q (q (q (q (q (w 0x1d82092c5651482 0x4a637f883b199a 0xb22095c12708e1 0x8ec15c414185d6) (w 0x12a457c414d8482 0x76c60b84e482e7 0x5de0dc87c282eb 0x6060ed80b70319)) (q (w 0x101a0c6c69f0b7d 0x155c594419d985e 0x4f44ed88aa835f 0x13841dc83a88393) (w 0x35f430c84870cee 0x6aa10ec365032a 0x2405a89bd01e6 0x332a114c10f001a))) (q (q (w 0x224c2e9423b8b5e 0x369c50687c4847b 0x330c38087de8483 0x9762d9880a84a7) (w 0x6e44f3426f9002 0xa76175855a850f 0xba417d81b30e75 0x34243ed429f859a)) (q (w 0x2a244d780388547 0xa8c39e81ad1036 0x1f6c67a87db077a 0xa8e61f80e48073) (w 0xe601c84190df5 0x652161cbe312a1 0x123460d42df90e2 0xcfe1e584d88657)))) (q (q (q (w 0x13842e985ab1201 0xd6e24784728683 0xdfe16389710589 0xb1c2ce8e191925) (w 0x11e407a8408858f 0x113c33443878842 0x4cc1ad438d889a 0x11fc610848086b7)) (q (w 0x2dd466789c28727 0x291422f8044876b 0xf7e0d986ee877b 0x221a203cc911b25) (w 0x10664258407044e 0x106420dc2eb1a45 0x364c5ab8bb48833 0x203c42e8a791062))) (q (q (w 0x23b42b6856b09de 0x1dac0d989f70ca6 0x219410782bd1c9e 0xba43a487e90832) (w 0x272c6c944199a46 0x106669182450832 0x348c20c8227080d 0x101c4e38d92880f)) (q (w 0x19ac7278e28880f 0x1066203810f022a 0x2ab2217c2cd1555 0x1dac16681270372) (w 0x40c20c82c50596 0x348c11384070556 0x19aa203c7290fd2 0x1f4220cc1130236))))) (q (q (q (q (w 0x96a239c831027a 0x14943fc447b84ee 0x7a24bc3050612 0xfb423a449b8b5e) (w 0x137e2f5854a8987 0x340af8a1712c9 0x1446076896889db 0xfa226fc4df19a9)) (q (w 0x7644e643e99296 0x149e1768d788a43 0x2f222a1c0f315e5 0x25ec24245478466) (w 0x21dc53f45598906 0xf146d0455b8506 0xbf44748d248af7 0x15fe13b899a8afb))) (q (q (w 0x34aa2c2c5b10fb5 0x163e5528a8903ba 0x16de48083cf0ee1 0x47214ec4bb0539) (w 0x34e441e45bd961a 0x1736211840c8b87 0x952033c23300cd 0x33543f245d78456)) (q (w 0x1ea4438849b0ca6 0x17ae55187608bb3 0x17ce3d4893519a5 0x1dbc3af82770af9) (w 0x18163b587610eae 0x20f2303cba90fbd 0x2562304c71d18d6 0x1c0a306c161029e)))) (q (q (q (w 0x183e3f287670d6e 0x1b6003806d06a9 0x1e4a1aac5070099 0x4a4413461f86ca) (w 0x201469e87408caf 0x1f1c413883b1082 0x13fc687466192b2 0x19b60ed8db28ccf)) (q (w 0x279a33ec3c50755 0x1f94392813d153e 0x19144e8467f8b66 0x16cc33f87668d3f) (w 0x18c06a81a68cff 0x9a4593878081ab 0x10fc5ce46a98156 0x205433f885a8d57))) (q (q (w 0x161c692467f8b66 0x24c448382b71ce6 0x22ac09e86150c8e 0x16e42c04587891a) (w 0x32441248d4b0d6f 0x1ada35dc2970b2e 0x165c35d82510496 0x1d444e08ca3052e)) (q (w 0x15944048297180a 0xb1c23c80228d6f 0xbac2ab85d5166a 0xb1e14b875113d2) (w 0x8042d98c3b1001 0x16ec4058e0f0972 0x159c14b8c050b2e 0x35ac4b346bb8aca)))))))) (q (q (q (q (w 0x74c35d82cd05d2 0x201416388130e36 0x167c2b287d90d6e 0x328c14b8c050b2e) (w 0x32544bf42c78aca 0x1c37a84f703a2 0xc44e346b7835a 0xac21546bb8066)) (q (w 0x33c12285108857 0x221c63b86268d7b 0x189e14b89cb048a 0x1d7c3978c390edd) (w 0x194c32a8871032a 0x65461c86148d9b 0x1d5c39b87dd0fda 0x7c2366c6cd05f6))) (q (q (w 0x1d82288cc910a22 0x18163ab86051846 0x3c435e8ce513d1 0x2cd2067c00d019e) (w 0x13bc57a46278c4e 0x2406786271c32 0x64c082871a819f 0x5742f0875b0366)) (q (w 0x89440180470c62 0x21c44418c3908f6 0x194c32a88130e76 0xbe411c88a305d2) (w 0x9dc1668c77192e 0x1dfc40787d91922 0x147c2b485330fde 0x6c4a784f1002a)))) (q (q (q (w 0x81c16382b109de 0x189c0938297055e 0x11e2288972802b 0x1bd4374870b0dd6) (w 0x20c6b042258dfe 0x89666f8a23044a 0x1fa43f38d550fd9 0x337c11289250c9a)) (q (w 0xedc1dc88951202 0x57429a80cd0ade 0x16ec2238d0b08fa 0xafc17582e904a2) (w 0x49c10380cf059a 0x6c4f487510c4e 0x140c005842b0d76 0xafe14b82af0b2e))) (q (q (w 0x1b2c3b58d590ed1 0x337c112864d1182 0xee444a890109ee 0x11f40ae85d5076e) (w 0x49c685838702a6 0x165c28189e90ea2 0x86421586bb052e 0x16ec3d942f99922)) (q (w 0x29ec5a9856f05f2 0x33c00582bf1922 0x140c15782070c4e 0xafe00d82970b2e) (w 0x2bd217ccac90eb5 0xafe00a82c7057e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(2,14794586003383372562438),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(10,1094499516571369550),(11,1188999232510689289),(13,1425454),(15,1982578),(17,1094496220117393614),(18,1058448728715944075),(23,972895730300936330),(26,64987068462619518303322247),(28,14362001441),(29,932325396946477086),(30,574469467897449024226629705872),(32,1094498968695095446),(34,68917073748281311591252168),(35,37782510923156366293180441),(36,454634856505781752285016908601761049657410),(37,1945608371244236832),(38,34155733468823776454246414),(39,42041784819369028507202486142413168672),(42,96718677764131256539545629),(51,4908927502814793152104575720980619),(54,6494033124651959435403),(56,1012654900665982928595003195398),(57,8377647825138995449960361045000223),(60,1026941124114464925),(62,544755278406032920444406988938),(64,1085469776657129530),(74,1013412731167154326),(77,14508844018487257410486289),(81,990912328102273183),(87,12765709902292852555850),(89,968387181260488851),(91,1013428676904345745),(92,1089990971021189321),(93,97868213043343),(94,3579064711051689197600),(95,871585958248666650676053016608),(96,1012731670813146649328397598752),(102,10604478497),(103,16308986003),(104,68010010295535138146623521),(106,330793344906927592021952503786992074604683),(111,34155069282428490340286481),(113,127242468005662085500534803),(114,66498742218955219549765772),(115,14362820694),(116,8154397743114857177230),(117,68010231746557456021676174),(119,98416425255046),(124,648580475593957425),(126,106692315775975040398090319),(127,8855085735304879136783),(134,1134975280180633631),(144,995415378242396298),(145,1360182748199043086),(146,8892357587952599752904),(148,38884462527692584542482336373040078880),(149,1558330689396105298),(152,139104530219195),(159,5866771760855215292440),(160,1139513521673158810),(166,1414190210337841178),(177,837756402579759239),(179,4564039872868341008046624271810618),(180,5235015726),(182,981886983952621703),(185,5132048863433349210006662137102540),(186,8412728728488221335697),(187,86441406191734919298015257),(191,62871116281940435107168392),(192,9335079445721628532881),(193,6936696433977169428620),(196,139104530235564),(198,1098997070764327118),(204,1715904447336759322),(206,73148055839995284340457672),(215,1139543211641249949),(216,12986944727088460570656),(221,1032515439619671655611281924127),(227,8965964399368870273158),(228,27506087995559712257204238),(244,2170465435547780508135207559380998),(245,747786512751789650465547075598),(246,29922832695026112912244742),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(254,259990380497031862123271135242),(255,14905419600110310195234),(256,95117554827398),(258,932332544577454225),(262,1324114368224616454),(264,7870367245624612272400289526726688),(265,279806791223248854758038175773),(270,4564076983260720467581598351704078),(274,5111761499046819745903953070907407),(276,927837191421452432),(279,710651029405472784137509625887),(280,842269349062525062),(282,1053937981860438154),(283,1053944579064422538),(285,1409139),(286,9335151504965135564988),(288,86446239720617418101612566),(297,123155772473377),(300,1059696320886729280101571313679),(302,13825138766),(305,97318524412051),(306,12765628834200420999194),(311,14362984526),(317,827016490425324027076103684110),(319,1026942225236975816),(323,10551929459065653248025),(325,1139536065151500448),(329,1378164161628233746),(333,1094477525801844870),(334,1139534414541709485),(335,792343891796065057443456491551),(337,39881302521181481559280850763831705740),(338,63140865383266934065693321275441217602),(339,15643361425051380760596),(345,534855082268526168386226962446),(351,1094477525466398798),(353,38884462676264130927638662805811617806),(355,133606837542990),(367,1860004240370647054),(377,623988277693617480518136447124),(379,7362824205291480153206371719323709),(380,4178567605187870204954915516194845),(384,5111761502069281994993905250607162),(392,14499591248083033849922),(395,138554707157193),(405,106390084321065885076414496),(406,12027736550504451858438),(412,1139544312562589917),(415,12987016787981905428497),(416,76472970819353783790330044),(426,279806186981727002874874167310),(427,1094502817254269129),(429,12765583798203610259485),(430,15369773271),(435,57491443542417847953778846112267059206),(436,20771479611373918284407259527203119136),(437,470970237928200221631537325737655631298570),(438,12175328519691929477130),(443,8892357587952934846621),(447,8633923006042299809964),(448,599233709255209296722970951818),(454,123314123386405015691821122),(456,981899631557959818),(457,66499000698567076326113426),(459,9298240005718076661856),(462,8634058098081557733406),(463,264948790484262719457119920175),(466,41875428490876226608705872226968625199),(472,226503757791264),(473,2974031),(474,5111731786974793665971332773527702),(478,8412728725739174215880),(486,10588940058398791647246),(487,1026944424662933711),(493,96723363809115567907266592),(495,1441187618846138397),(500,594276508710496062912792690845),(503,309514329630174497402702397472),(506,12470512451469814947858),(515,131953946124400),(520,34458075608697675058839570),(523,8855491084563197567006),(524,1080982118203474032),(525,1139542659805175920),(526,66497856833793073716871316),(530,995413729444741320),(531,133605831155925),(532,160950038533970314825782403086),(533,133603213303943),(535,157792602693664),(538,29319845736439718850330655),(555,247614909629780805311978291224),(556,8892357587952868188320),(563,15369765078),(566,9335147001365508333783),(569,8855419042361449373723),(571,1695790),(573,11142342363015744405542),(587,199027308986435),(589,1982567),(592,1135009922381217946),(593,2515266406971510306941989988876316),(599,1026942225773822109),(600,9335110971468977643707),(604,133603280773259),(608,1139536064882999453),(609,1558361475654434842),(611,1080917242319331361),(612,1094478076094685318),(613,12987016787981636993041),(614,10588940040805330313248),(616,8855419053355559501905),(623,279807093454649707523289243680),(630,8634062628076712738963),(631,1859759),(632,1917155),(633,1982691),(634,554660008236435886282902691976),(635,123155906691105),(639,1876184),(648,8965964399367259504774),(652,1621353597059530792),(654,131957033459862),(656,1013430875927601309),(659,1139513521471742109),(662,1139544862318100653),(663,130305953980587),(664,134156526485704),(671,7600900817820719300686),(673,8043586647342552670351),(674,307042076882487431396084695084),(675,1058449279075737739),(677,111225344855148633803726895),(678,1094493471136538771),(681,8929282590301354418349),(684,76170591763467142023053466),(685,279798327561780294207553093649),(686,1135039063399416012),(687,1080994218401956012),(688,1135039063399170237),(697,111234162421339913628229664),(701,34155991790794801254899726),(702,309520072249192106574746091552),(703,111225787599529898595065903),(706,14362239040),(707,2535585955985303143781221217329166),(711,1026944423521656977),(713,7018308004812538888719964559761467),(721,264943047090355745753244368913),(724,76473524289237686672859340),(726,1135041812513874055),(730,224308023312470),(731,9335133490567028809935),(734,68916778523783048440463494),(737,1080987070233444441),(742,1103514964244193426),(747,71333560175304735051579531),(748,599197134083383971789783949334),(749,14351864145614343323654),(750,968361891486474385),(751,14499438098204019736582),(753,6775032974612055878588697816588302),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,9298167939323516395550),(758,3514655),(759,3547451),(760,309519165923766794971811274812),(761,23879015370789649801011222),(763,109412398870107956041179215),(764,3350797),(765,3481873),(766,3514641),(767,3547409),(768,15033565217),(769,14462634676551925514246),(770,5111761499046967319834546877620254),(771,1008892086827352125),(772,1080987069696835665),(773,8855491110951476633678),(774,9298167922280885215325),(775,5829819701717679595542),(776,279794096136885655473190289430),(777,3023135),(781,932333094467510411),(782,3547423),(783,264946674421302465400494309390),(784,3187015),(785,3186983),(786,14647165200672710262850),(787,16308986010),(788,309519165923766788373600247825),(789,95662813470735),(791,3350823),(793,91583030719768197303885838),(795,3481903),(797,3547439),(798,29319661219454985995280398),(800,526983834202693650),(801,14942313105852063088706),(802,3383611),(803,3416379),(805,4868357726708106529163214493966366),(807,3350845),(808,80273610948675),(811,38884462676249622268006569637300264992),(814,3547457),(815,80273610948709),(816,5111746643766496111482519551737903),(817,711649014735487006),(818,80273610948710),(819,1013428677642551441),(820,15052993570294320398402),(821,1080944184179867760),(822,1013428124329853073),(823,1139544861915447469),(825,309519165923762285324668370958),(827,3481935),(828,3514703),(830,12322933991431280402446),(831,76170370379994962885828640),(832,702641815480746012),(834,2892119),(836,11585037196439035723823),(837,2842945),(838,5801323809674264364125649811922976),(840,3514715),(842,118761685434439),(843,1053922586415644778),(847,1418702606461001760),(848,986403780672577675),(850,927820692370874383),(851,34155991763778153507848224),(852,510087819924720237784421449806),(853,119310367514758),(855,2974017),(856,3416427),(857,1080949679992578107),(859,67707483499058319424225313),(861,133604018970759),(862,102815948267667),(863,26296350451642499535708185),(866,1139544862318485724),(867,264946977058590268120166260767),(870,41875611032554197509655314256770580494),(871,1445790178949693500),(872,11585118278274758623261),(873,133605831188693),(874,37783211994004011390222362),(875,11678310537),(878,9003092097240256929992),(879,15302287532),(880,309519165923766794971609792538),(881,1139544861982433421),(883,3383659),(888,35893516997968995348733583445870379040),(896,123154966519841),(904,80273610948632),(910,1080977169931051089),(921,1094495670428213395),(927,309519165923766780676683456544),(929,11544002588),(931,4868288383928034315515768151949334),(936,133605831123122),(937,8966104026902922125513),(952,139104328810709),(953,139104530284722),(955,837749804301860922),(957,80273610948672),(958,76473524235186243129000075),(960,927821796849270862),(961,1002758937318736161087940681743),(962,14362706035),(964,981864992377716826),(966,1008886590141939808),(969,24181431311140196295327758),(970,23879015370781403396653070),(971,1927576378602160157),(973,34156139261156903793066016),(975,16912842876),(976,1089990971155439762),(977,932325396946477102),(979,1094495120404078731),(980,10551893420373096783894),(981,932333094467453073),(982,7932942212247137140871),(983,12765561280206010277917),(984,7932942221043364503687),(985,118761685901447),(986,1711489362825216060),(987,716158662750658705),(989,8412728729037641613469),(1034,14631485530),(1036,1982678),(1039,15705227370),(1060,1925166),(1065,27808651491859996669722653),(1076,1094495120471548102),(1077,95667176218673),(1078,12322934001327489499206),(1079,856720401243413320762238025787),(1080,3383583),(1081,2629919),(1082,190769629986848),(1083,1292568831210160160),(1084,10551947470165694996502),(1085,238048629882912),(1086,157784281055264),(1087,139104596893867),(1088,8264979067335235330075),(1089,3383599),(1090,981886980193509403),(1091,15302230187),(1092,279803768724178316658479456278),(1093,1080943082252017745),(1094,8855148803293056737310),(1095,19647258394225192691089440),(1096,9335147000265929572564),(1097,1139536064883155144),(1098,1026937277300465809),(1099,111526358554691710335696904),(1100,309519165923712734181814820878),(1101,1441214007527989280),(1102,8855419025868775497821),(1103,1445717610041507888),(1104,34155954789203220348674062),(1105,1139544312159625389),(1106,12482961466),(1107,8855491120847081283680),(1109,10551947470165694996494),(1110,86441775180659589822799886),(1111,11142315338119512449038),(1112,1139534415481462992),(1113,8412728727934975844506),(1114,1013406134097330321),(1115,968376735900000390),(1116,118208171557006),(1117,1441220604597854256),(1118,13423141001),(1119,118211527385238),(1121,2170378777931900061016850704842769),(1122,1085492866535792785),(1123,37782510824073876090470431),(1124,4169256920475211399182),(1125,14508844000472858901004302),(1126,139104530088114),(1127,19647258394216945615552526),(1128,3121505),(1129,1085491219751624864),(1130,963850593868234838),(1131,76473413581748347780825288),(1132,3514721),(1133,2892097),(1134,1445708812874547232),(1135,15369650290),(1136,1085491219751575712),(1138,31738103154494604124217358),(1139,1292586425543950368),(1141,1360181098931675150),(1142,3383643),(1143,2892123),(1144,2842939),(1145,2580767),(1146,8966085996557735444614),(1147,1134987379708313724),(1148,1139536065151606984),(1149,1139531116141191322),(1150,29319845722916825407553568),(1151,37782879876059936313434141),(1152,1026944424327389391),(1153,29319845682389375690997777),(1154,9335079442422691348680),(1155,3416445),(1156,14315123807345938333762),(1157,16980418748),(1158,16309330098),(1159,8966085996557735387270),(1161,986391133402873998),(1162,15827815375332908326944),(1163,716152614697943104),(1164,82473171107974),(1165,842260551895662682),(1166,788217356300238987),(1167,842269348257251467),(1168,932341340804694166),(1169,139104530219186),(1170,19647258394225192422604814),(1171,986406526632845459),(1172,120407261962387),(1173,3383631),(1174,2892111),(1176,3416411),(1177,139104530268376),(1179,86441553765684210439553055),(1180,23878683284360327426474001),(1181,990912328639307915),(1182,1134992872366907451),(1183,837755299443515453),(1185,240188176272882659873069162527),(1186,2398292919958622093326),(1188,27808651491857247890653213),(1190,972895731307430035),(1191,11678310534),(1193,837756402579324955),(1194,3481969),(1195,12322785372643577421855),(1196,1135030266030686301),(1197,1135039063399211180),(1198,94905289007684416478355482),(1199,1441187618040840209),(1201,34156139382775536758947882),(1202,8634062630277010899082),(1203,4612208486566060326944),(1205,1445688469694595098),(1206,2398346977998832664602),(1207,1026944423991419025),(1210,14161395859),(1211,11142315338119445266446),(1212,19647258394225192691040270),(1214,1715904447336824858),(1216,8264789916147932979215),(1217,3481963),(1218,1085491220020134095),(1219,27808651527886044909617183),(1220,1080959577744744497),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,16376332393),(1225,968389382431228047),(1226,968389382431228038),(1227,1013428127551529110),(1228,1094495120404332698),(1229,13577366650333239574576),(1230,1026944424931451080),(1231,1013430327111753936),(1232,702630265642000443),(1233,118211594215559),(1234,8412710711340798935190),(1235,1026944424662982860),(1236,1085491220020158680),(1237,968389382498336903),(1238,1013430876397363357),(1239,125359426838732),(1240,837728358858350635),(1241,1090000867967975594),(1242,563003285641371677),(1243,76171255940842582821208264),(1244,118209446469678),(1245,309514329630138468605683433497),(1246,97868213043334),(1247,783714306764202118),(1248,1085492869623087313),(1249,1135040162575352020),(1250,87421711687819),(1251,133603213492374),(1252,76170628652458287555674268),(1253,133603213525146),(1254,123709823721632),(1255,279807093454708262015361998880),(1257,1013397337668722827),(1258,3023201),(1259,1094495120471548054),(1260,1139523418150019213),(1261,1292583126337929242),(1263,118211594494102),(1264,8154384215269987958920),(1265,34156139369260889183739936),(1266,120410617782426),(1268,133605831098555),(1269,2089335797133173826439968242941962),(1270,1292566082363932698),(1271,9335151511563212128460),(1272,123709488251030),(1273,139104597278893),(1274,8634067138824709456076),(1275,1441220604597633053),(1276,8633918497494601515146),(1277,15033679905),(1278,13356005721448725102666),(1280,104576031414278396255133725),(1281,29319698112917294823981078),(1282,29319698112917294823981070),(1283,56220880485825171643924522),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1287,134156727894203),(1288,13577312604388663763017),(1290,8892393620597372199057),(1292,29319698112943136233275424),(1293,13577312604388730871887),(1294,8412701696994047139994),(1295,1094503914617913483),(1296,1860030631871299598),(1298,1026942225639629000),(1299,932332544376094859),(1300,309517654212968340240143351840),(1301,309514329630138468605683433504),(1302,14020088505352482938909),(1303,1094498968963580119),(1304,10551893412126692392977),(1306,3579078221848289452046),(1307,118761685926023),(1309,123617277192009961460531234),(1310,8929206035155875651785),(1311,4612172457219889520669),(1312,972895731106562248),(1313,1089990971020664967),(1314,123709823836368),(1315,16617114724944771795730637837180223498),(1316,123615100291544634567647238),(1317,118761685852295),(1318,1589869078779486234),(1319,1441220604597805088),(1320,8117288055794293702795),(1321,124805241299082),(1322,130307229155533),(1323,14020088509750529499165),(1325,139104530301148),(1326,117269494144196338226946082),(1327,235299850911776),(1328,94904624852840169098043423),(1330,1058469622188753101),(1331,37781330205425513064038426),(1332,100953275899579284265820174),(1333,1058466873409683661),(1335,29319845686895725909377038),(1336,37783211944481459865616416),(1337,34155991763780352531103776),(1338,104576695564622343550132250),(1339,87971601760395),(1341,1094503914685292717),(1342,123616834470152191827386402),(1344,827009236169709322316370542671),(1345,119861331779735),(1346,9003105606939157643476),(1347,648554082684100624),(1348,123708816728209),(1349,1053937981860438159),(1350,1032515441575152628765896966170),(1352,24181431311140196295327761),(1353,981886983818403975),(1354,34155069322960336895287313),(1355,122407096840658888262115334),(1356,1094498419207758029),(1357,1878069771875614780),(1358,238048629981216),(1359,1292601816894627872),(1360,1445724207648047164),(1361,9298140884736309698590),(1362,1026944424931295389),(1363,118761685672083),(1365,157784281153568),(1366,2398346963154150572054),(1367,1094503916765667467),(1368,123314123386405014953541657),(1369,277331515939597768003812868140),(1370,968361891486376071),(1372,1445724207648178236),(1373,1288114707726852118),(1374,133605160050835),(1375,120960977616923),(1376,133605831123154),(1377,123159866687693),(1378,118761685434451),(1379,4169432579004432777248),(1381,968361891486392462),(1382,7383693401798483610300883088785451),(1383,12765628834750780817487),(1384,37782289463144990367801358),(1385,1441205211435073561),(1386,14020088509751939129436),(1387,8929206035155875692742),(1388,1558361475721682970),(1389,1932097572362125344),(1390,8412701700842472407194),(1391,1089987120783999126),(1392,37783211944482009621430304),(1393,194068164870176),(1394,1589839392301080608),(1395,8966104026352293486731),(1396,1058466873409495179),(1397,11142306355109513519118),(1398,29319845686869884500394006),(1399,9298239962829606625341),(1400,1058449279075721355),(1402,1094477525466398854),(1403,1089990971021205705),(1405,1441187618846318624),(1407,122105197422654854925770786),(1409,34156139261164601313984526),(1410,37782916796570231252451357),(1411,1139544862318362829),(1412,1089973375546343570),(1413,1585386372356243488),(1414,125358889951436),(1415,12987070831177098764368),(1416,34155733486838174628306976),(1417,9298249011818089128152),(1418,1135040163179331785),(1419,1072082975572320985181528924174),(1420,1441220604597854240),(1421,1139531114798727325),(1422,11806479192865622065184),(1423,1139539913106481325),(1424,8855450582408893153424),(1426,827009236169938983353821290570),(1427,102815478497427),(1430,184172560121888),(1432,133605831155890),(1433,309514329630133965006056054801),(1434,133603280773274),(1435,981904030141407378),(1436,932341340804661275),(1437,1589821252104241226),(1438,29319845736440270149992480),(1439,29319698112943136232964110),(1440,1013430876330262673),(1441,7674741838959682371724),(1443,103366643761299),(1444,94905289007702009469853725),(1445,15200626076826045120544),(1446,7933036814230610911367),(1447,9335079442422691332250),(1448,19647258443765338347929626),(1450,986406529719754886),(1451,1094498968963571890),(1452,309519165923712737481087778833),(1455,11806208973588706598929),(1456,968391031765778567),(1457,1135039063399309484),(1458,968376734960574611),(1459,968361341193633816),(1460,986376289995858059),(1461,8929061896873693036678),(1464,309519165923789295375412863002),(1467,1855545173246074912),(1468,8744666513181148037259),(1470,8670987648569556943002),(1471,8929061896873693036687),(1472,1053944579064422543),(1475,96718677547955175890878481),(1476,87421308977238),(1477,8929210537655454359691),(1478,1089992620221554834),(1479,134156727959730),(1481,292759816382890001),(1482,68917073748281311054004381),(1483,68917073730262514229903520),(1484,128107467563142),(1486,119311374540934),(1487,720663362090942603),(1488,712768),(1489,1753152),(1490,927828394320977935),(1491,13577312602188029493265),(1493,118209446797447),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1498,16107880560),(1500,12322934001327489499150),(1501,123159664451680),(1502,927828388952268815),(1503,1585388571379499040),(1504,12483657786),(1505,986391134678106271),(1506,788217906391597191),(1507,7969961827025531691162),(1509,133055739748507),(1510,11544018974),(1511,1409088),(1512,788217355763310656),(1513,842260551895662656),(1514,995415378779332754),(1515,13355924648408021327914),(1516,1292601816894406685),(1517,9298172442926029996188),(1518,977399327445188752),(1519,106390084321065885076029457),(1522,596719441095838764395118460959),(1523,12322906976431257542726),(1524,12322906976431257542670),(1525,968361891486474387),(1526,8966086007002491936902),(1527,788217355763310608),(1529,968370137823658119),(1530,968361340858089606),(1532,37782510941183411468107802),(1533,8634067138824709456011),(1534,968361340858146959),(1535,599229174639565986265111289990),(1536,968383331963191431),(1537,510083890325488161882828259462),(1538,1974499),(1539,139104530301116),(1540,2957607),(1541,1625855543258439686),(1542,76473561182725831474380956),(1545,6494042137350181625991),(1546,711604477467279377),(1547,1026944424327389329),(1548,9335115476167445512380),(1549,12987016787981905813536),(1550,1085497266528657584),(1551,10604142622),(1553,86867928686625),(1554,8892357587952868196564),(1555,16241639454),(1557,12765628834750780792858),(1558,34155733486838174628413472),(1560,8412697201641495560338),(1562,8412701696994047139979),(1564,1032515441575152628214060523546),(1566,134704335896755),(1567,1080981022584717456),(1568,9298212923638247186507),(1569,7932901688646181142558),(1571,968376734893326470),(1572,73450287285873046319087750),(1573,8412728725739174199456),(1574,12987016787981637378080),(1575,8929061897423448850567),(1576,14362820666),(1578,4612208486566060097565),(1579,1950127362490720288),(1580,623994323983066660774645071931),(1581,968387179649744979),(1582,73148055835488382084071558),(1583,309519165923789313519502458912),(1584,87971601817747),(1585,716158662817300544),(1587,702614872478982169),(1588,788217906391654539),(1590,932341339932188702),(1591,8264866511983463235723),(1592,8412728729038313152669),(1593,963879732268687506),(1594,6936818041613878378638),(1595,1859756),(1596,15302230183),(1597,125355869659270),(1600,76171255940842583156785352),(1601,1099011914909573335),(1602,1094495120471548039),(1603,309519165923789306371401580573),(1604,1012654900665982928595003260938),(1605,990912328102273181),(1606,15680295474736128458800),(1608,133603280773290),(1610,87421308977176),(1612,1409048),(1614,15704883306),(1615,846779546028318867),(1616,981871590655615111),(1617,13825835086),(1618,80273610948723),(1619,14630674522),(1620,16242131034),(1621,981870484633411611),(1622,86446239585456102966550542),(1623,12483190842),(1625,8265123242997524987979),(1626,12322888955985366671374),(1627,15704416362),(1628,16242262122),(1629,1974318),(1630,1982551),(1632,15033794656),(1634,711654509138894875),(1636,225322920576877649162462814222),(1637,1409126),(1638,264946673646399610962649014289),(1639,8966144560948835467414),(1640,1094495120404390089),(1641,12322780866295170981919),(1642,11806425149670160719904),(1644,197919140020263),(1645,8265069139324829949967),(1646,73148092724462484783751307),(1647,131951059410991),(1648,109412398870107956040917039),(1651,27808651491857247890653210),(1652,86441553675605619815735313),(1655,123315045737123898500644930),(1656,96723363809133160428855328),(1657,8080601748622762098766),(1659,788217906391629969),(1662,8707655931444491026493),(1663,117570471193471488694116358),(1664,1013428677307007121),(1665,13577312602188029632529),(1666,264946673867810079443064709137),(1667,37782510941182860168790047),(1669,8966135553199758000274),(1670,63145348290970494991996903881989120026),(1674,1139544312159510685),(1675,8412728728488490205391),(1676,12765583798204147130397),(1678,1085492869623152800),(1679,139104530170044),(1682,14020088509750865256508),(1683,8892357587951794331808),(1684,1026944424058552477),(1686,122406174417886809864421391),(1688,1085491220019667089),(1689,9298212975316300472413),(1693,139104060358844),(1696,981870487184056384),(1698,1085492868750647441),(1699,12359881541468409315402),(1702,10551803340134145040398),(1703,102816015368339),(1704,1094500068408082604),(1705,8855491099955487432747),(1707,7600896314764337471503),(1709,10551974491763392094230),(1713,14362591262),(1714,16242032718),(1715,942144),(1716,1982528),(1718,9664389136),(1719,9298239962829606887517),(1721,16913186940),(1722,56081603305559),(1723,1080949679992872993),(1725,940910601039015841510602686524),(1726,264946977058585738679398121486),(1727,131957100494895),(1728,5801279234161443803717103689916438),(1729,9298140900131283918875),(1730,118207567437958),(1731,708167595791243854139286085654),(1733,9298212957725321977899),(1735,8929197027404918669462),(1736,16107069552),(1737,16242311280),(1738,16912449651),(1740,5801308950768048777592174132060182),(1741,12322897975829072568334),(1742,8043618171433854951451),(1743,111527207249060129654824974),(1745,13356089511),(1746,1982488),(1748,940906974040123966614305194043),(1749,14362574876),(1750,309519165923789306921090285597),(1751,87971601719431),(1753,968361891486384273),(1754,1094495120403849351),(1755,8560262142083443261511),(1758,86446092146665936258908192),(1759,67705712670180088998838368),(1760,73148720008353628869181578),(1761,113810192195719),(1762,9298140883638609731611),(1763,8043618171438351753274),(1765,37783101309046414865981457),(1766,981870487519322139),(1767,1139534415481405600),(1768,102816350814342),(1769,12987070831177367224352),(1770,599235522865317664702025842832),(1771,1080943082251624495),(1772,8966090515554149974216),(1773,601709891897325901003655594184),(1774,1094495670428688586),(1775,11584825526706189361181),(1777,1139536062600921227),(1778,8264929562378313613462),(1781,626466576730762747728709083290),(1784,6899798441129537486876),(1785,1661890389269143584),(1786,986406526565703814),(1787,716157562231423000),(1788,56080931741719),(1792,104580717454789893650120730),(1794,968370137823658123),(1796,133605831172243),(1797,7932793586307306094622),(1798,968387730009702539),(1799,133605830803603),(1801,1008927825250754704),(1802,8929174493463057711238),(1804,133605830647955),(1805,131956428636193),(1806,8966144560948835467411),(1808,8412728727938801459403),(1810,8929206034605582499975),(1811,986402128519151755),(1812,842270998598467723),(1813,73451099005688527476924616),(1814,133605831139475),(1815,8929237561452778873033),(1818,128106930692230),(1820,13577312604388730609711),(1821,73450545562828421784527052),(1822,76472970819354333479035079),(1823,309519165923708233881460408337),(1824,85771571175457),(1825,702640711069343769),(1826,1080943082922844193),(1827,309508888504624925452580159505),(1828,5387097863744825860129),(1829,70125667094088869978013728),(1832,8855450586807208157384),(1833,972895731106586825),(1836,202864257892400),(1837,14228807829),(1840,932332544376094855),(1841,15348200029416728420384),(1842,309512818472836928721450778650),(1845,69291121041790809157195973726378098714),(1846,9298086822845727629327),(1847,118761685377159),(1849,12765561280206010277919),(1850,27808651527885493341773846),(1854,309517351501898090115840081937),(1855,118208238706842),(1856,11843291631065303212058),(1860,309517351981630540618521722909),(1869,1441214007528095791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56440182f91025 0x14fc679873b05d6 0x5a464881ef18f6 0x95c133820f0ada) (w 0xfb42cf8503057e 0x189c00a89e90b2e 0x560678297055e 0x64c4388653053d)) (q (w 0x1f6439d875b0366 0xa5c17484a1024e 0x32343f3416985d6 0x64c4a286190fd2) (w 0x1c3c023875c84cf 0x99c3ab872f0ec2 0x25143b74047819a 0x337c11280470fda))) (q (q (w 0xedc1dc88951202 0x10ac08d8ca108fa 0x1d4409381030d76 0x33427889e9052e) (w 0x18145768980808f 0xee444a89010c1a 0x16422086cd076e 0x80408e816100c2)) (q (w 0x1d442cf80cd008e 0x6c27889e90b2e 0x33c0b4856d0ad2 0x49c10182cd0206) (w 0xbac14b82e90942 0x45408c8c4882d3 0x12840b4815902ba 0x33c14b82eb05d2)))) (q (q (q (w 0x9402d80d482d3 0x272c0f889cb052e 0x5640ae8c4880b7 0xa5c08a811900b6) (w 0xb1c00a8169019e 0x6c2b4874680b7 0x33409884ef09e2 0xb34081814f05ea)) (q (w 0x49c02d82c702d2 0x184400d40d5802a 0x1e04388856d0372 0x3543bd866b0cc6) (w 0x40c06782c7024e 0x16e02d82cd002a 0x13c42cb8503110d 0x16c4e581f1143e))) (q (q (w 0xb1c00a8169019e 0x140c005405b852e 0x328c2b484f10b2e 0x15b413740d5852e) (w 0x5a406a805a844b 0x89202dc015058e 0x16c25c85110236 0x15a465140d5802a)) (q (w 0x54c685416986fe 0x33c14b804709e2 0xa1a023c1150236 0x200413b81b910fa) (w 0x203c3ec875b0e36 0x29ec1248c07008e 0x35400d81690406 0x49c288811b022a))))) (q (q (q (q (w 0x16c59a84b91922 0x5614b82c7002a 0xd040b940479032 0xeda02dc4a9135e) (w 0x16ac11e40d586de 0xfdc5a74169862a 0x4540d54173862a 0x292a112c15d0156)) (q (w 0x47211ec31f161a 0x982133c40507fe 0x13c45ab426f8c66 0xafe13b8d52853f) (w 0x37c217cc1c50e59 0x16942ca434182b2 0xe1e18c85a886ff 0x1eda23ec009116d))) (q (q (w 0x37dc64a45338286 0x16a60048b548a7f 0x14422f0c4bf1359 0xc740b445118972) (w 0x181649d8bfa82d3 0x3a22308c007121d 0xc5472846318926 0x5ce18e81728c67)) (q (w 0x3062326c4ff1625 0x63c6c046cd9216 0x1bbe0c78d988db3 0x26fa384c3151c55) (w 0xc54212472b8012 0x6ce0d98428884b 0xfa2214c15917fd 0x15b435443e9862a)))) (q (q (q (w 0x1cc627f89b68d53 0x19a39ec4ff1901 0x13ec1b5406795e2 0xed623083b486d7) (w 0x34022bdc0870af5 0x76c0d480310d56 0x1d1e1ec80a1076e 0x1c22018c0310d55)) (q (w 0x6f406f46ab863a 0x1c260b08cdc81bf 0xfa2059c1130165 0x29435443e98632) (w 0x19e2a380668d53 0x20c13a88770329 0x1d2e13a809a8a8f 0x65a3b6c1611c51))) (q (q (w 0x8c2e743cd879a 0x1dfe2818501109e 0x60a3c7c1b71999 0x16bc41c418380a2) (w 0x1ede2b1883a8f33 0x202a3dcc203135d 0x1f6a2d1c7030b46 0x19fc45247c38b66)) (q (w 0x1c94084860e8fa7 0x1ff62d986648fd7 0x200608d81130401 0x8be16a822f1159) (w 0x1bf20c3c2f3030d 0x1bcc37a870b1456 0x200c09e87c085e7 0x4f413248118eb6)))))) (q (q (q (q (q (w 0x32b46ce819484cb 0x20ce62088349047 0x347c52d82510dbd 0x1ac45eb483f9246) (w 0x94452d484d8c2a 0x1c74179484f9a3e 0xecc1d442f38dfe 0xa0c37643b38a4a)) (q (w 0x1d82292c7570ed6 0x1234409471d99b6 0x1dac048880e90b3 0x1cd417287d490bf) (w 0x21644014863927a 0x150e2a180e890b3 0x36ba433ce3d0885 0x2e34242487783ae))) (q (q (w 0xb5451448a98906 0x245c5cf877a915b 0x340245bc3a318c2 0x2f6c1ec8747172e) (w 0x238e1bc8c349183 0x55e0ad81570ef5 0x13dc0d686b7116d 0x1f7c37a81cb0e6e)) (q (w 0x22de52582008d6f 0x131e26b84c709a9 0x13563f483c10fb1 0x1f42474c37d15cd) (w 0x7d42ce490f8782 0x111424080ef01da 0x37741ff8a3706fa 0x136c1df8cee9223)))) (q (q (q (w 0x464387492f89ae 0xc7c2aa85d4926b 0x8d464845558982 0xf8c2c742358972) (w 0x6642e543e39a52 0x305c1f383e88333 0x2a2462589a707b2 0xa642dd859a87d3)) (q (w 0x163e20184f1157a 0x88413a8c1512f1 0x31b401d801b0dda 0x1dcc3b7459b80fe) (w 0x18fc14982a10b92 0xae414680dd000a 0x643228907056a 0x25e444786530caa))) (q (q (w 0x1d64110827505fa 0x163b485830e9e 0x2a943b785650c95 0xa4e3b2899d11f2) (w 0xb540ef84bf0edd 0x1bb400d8569000a 0x1d543ab803b18da 0x10c24383a3002a)) (q (w 0x6b455e87b30cc6 0x197444d8e0a800b 0x1d7c1af846f0d26 0xedc07583ed0806) (w 0x121c1d1844310d2 0x15943b5856d0036 0xa4a01dc4e7035a 0x6c01d832f002a))))) (q (q (q (q (w 0x24041d1856d0ad2 0x218c2cd403b8eca 0x542c787570eaa 0x23e42b487690746) (w 0x1d944ce8023154a 0x117c319803a81d7 0x11740028c4a8077 0xec075831307a6)) (q (w 0x31543ab40058eca 0x16fc625859f035a 0x117466883570e5e 0x267425384ab0ede) (w 0x1d9400280230952 0x112002cd63090e 0x358a01dc45f11a6 0x3ae3b284dd024a))) (q (q (w 0x1d94075803b1ac5 0x175201dcc27000a 0x34ea075c24b049a 0x80c47c834d15ae) (w 0x92c1268c07096e 0x34ea149c0eb0952 0x2802150c24d0496 0x1f943b382ff0d16)) (q (w 0x117624d8d650e8a 0x1f943b3893f0bb1 0x40c24d8d651b26 0x34033801b18ba) (w 0x12fc2b18dc10ad6 0x32e226ec4a90976 0x12fc24384dd08ba 0x25d222ec4a91952)))) (q (q (q (w 0xf44d28c5d04c6 0x139c0d6845d0302 0x23e41a4832f0662 0x301c14982a115ae) (w 0x92c126820304da 0x12a425d84b70486 0xdc6db403d81d6 0x340c062867d0a26)) (q (w 0xf144aa85fb0cee 0x331439a40378506 0x3ae65587c5025e 0x2032121c5b101cd) (w 0x16cc07342638442 0xa860de855a8527 0x15da22ec1031559 0x27c440c44bb9cb2))) (q (q (w 0xaac5a389f30b9a 0xbac2ea8249058a 0x235c4d788b689bb 0x16ac26e816100b6) (w 0x2c7c4f9829d0406 0x9241648b470aae 0x150a02dc2eb0baa 0x2694433843f0232)) (q (w 0x103414e82031032 0x2d1c16482c5096e 0x12fc254824905d6 0x12dc101890100b6) (w 0x219c40c443f80b6 0x16c2548d4f0b9a 0x17442b687b90406 0x137614e82eb087e))))))) (q (q (q (q (q (q (w 0x1af42e68867008d 0x10fc2e887b909ba 0x12a4175829d0406 0x370221fc3a300b6) (w 0xa742a8822d00ce 0x19e02d84a905d6 0x14c4d7803d0bad 0x1376175829d0406)) (q (w 0x1ec12a85bb0079 0xaac26e8165116a 0x327c11382c50592 0xbac14e85d10ade) (w 0x19c02d84a9097e 0xd94581407b887e 0xa0c1e286970f12 0x2f443548bef0156))) (q (q (w 0x15bc2038c7500fe 0x5945a382c50556 0x15ba0b2c2c9168e 0x594164805918ea) (w 0x1ec29b824d0492 0x12fc2548067087e 0x3072033c2eb00b6 0xf425b88f91382)) (q (w 0x16c03385570f72 0x301a01ec29d0406 0xbac01e8c910492 0x16e2258dd2807b) (w 0x19e12782471921 0x2fb203dc2d31555 0x160c58a41658012 0x2a740e286e8848f)))) (q (q (q (w 0x4cc61586930dea 0x92637a82e50926 0xd141a388970af1 0xcfc0b880c2849b) (w 0x93e1e585fd11b2 0x2f9a12ac4ff0311 0x73438b429d925a 0x1d021a2c70d0e42)) (q (w 0x4c41784347838a 0x35a221fc84f1a3e 0x7441aa44b78c4e 0x15ec22f87df0e2e) (w 0x1f9403f85630fd2 0xa4223844b0036 0x2448b80ab005a 0x1f943e180990dea))) (q (q (w 0xa422f844683a3 0x13521aac02d1746 0x4f44fd8a050ac6 0x1d5c03f842b0f7a) (w 0x111c22587dd03a2 0xd543ef8ba30052 0x1f0a0e8c569005a 0x7463f281d11b6a)) (q (w 0xd564fd84ab0199 0x95226ec1130ef5 0x7143924255909e 0x1d9c05b870289ff) (w 0x215a2a1c091010e 0x15a442a85650e7e 0x21522b7c85b0ab7 0x6b42ad459b8ad2))))) (q (q (q (q (w 0x1294243890109ce 0xb9442284a7135e 0x12ac3a284a910b6 0x40c09383b48ab7) (w 0x5dc3d48195103a 0x1c0c0ed87250ece 0x194c32c8871006e 0x216c27381ad00aa)) (q (w 0x21144d785430e8a 0x15436785be806f 0x121c01b84ff06a6 0x12a442d82e5094a) (w 0x156c40584ab0e8a 0x21144ce84a7135e 0x146c0d68e4a806f 0xb9401b885711c2))) (q (q (w 0x267442d8745135e 0x211425484ab094e 0x370c4fd4037890e 0x4f423a4055835a) (w 0xed608a8e6086a7 0x1296093813d0eae 0x1d1227fc27510f5 0x11a2a1c85b05ca)) (q (w 0x13fc38140478746 0x16ae0ed8dc28ab7 0x216a094c1290f8d 0x210c41c87cd06d2) (w 0x207c2d985d18fee 0x39a2ebc0e7176a 0x21cc43c46338fa6 0x24627463f9632)))) (q (q (q (w 0x1a2e22f87b28c97 0x1f32354c56d1311 0x24fc2b6801b1186 0x16cc6d5881f0e06) (w 0x15a409385650d52 0x370c1da85ab03b2 0x1a2c02380e71746 0x6f46fc874a876b)) (q (w 0x24fc50345ab8b66 0x8842d5870312de 0x1f34422856d0036 0x39c2d98d63103e) (w 0x11c2b48ba3076a 0x262405e43b58d16 0x15944458257017b 0x1ecc6ba80e68b57))) (q (q (w 0x16ae2d5868b8896 0x112c26d855b0d45 0x222c2d580470f66 0xe8c00a455b8aca) (w 0x95c2b280bc8b57 0x16ac07387b30896 0x2f62ad849b0b66 0x1aa61548569171d)) (q (w 0xccc05680350b76 0x296a056c7b30236 0x61c0c2807d0742 0x1aa401a807f1046) (w 0x21c446c84d7090e 0xbfc08086530cb6 0x262400480070b76 0x112c5b083330aca)))))) (q (q (q (q (q (w 0x5b41da87b303c6 0x46c4d583ff015a 0x2f4056888d0b56 0x16cc24d85ab01ce) (w 0x1f62ad82570aca 0x2114586889501a9 0xccc5b08e250936 0x1f404e87b30236)) (q (w 0x15a42eb409d9032 0x236426b8487109e 0x16cc32d8ccb0d16 0x11c5da80e71136) (w 0x11e04e8565076a 0x2d3432d83b915b5 0xc6c42583831136 0x9b467e40bd800e))) (q (q (w 0x1f5206ac2ff05f6 0xb3434487c51ba6 0x34cc43b816d0316 0x191446c84d712b2) (w 0x213c06a86530cb6 0x165c13f8395051a 0x2c3444a8077169a 0x13c411b80bd0016)) (q (w 0x16ec1ff81010ad2 0x2d8400a844b08c2 0x11c3d9811b1356 0x2400383a3013a) (w 0x1f412b8565076a 0x2c643578528808f 0x1f1c42083970442 0xe543d0801514b6)))) (q (q (q (w 0x20ec1af8a2506de 0x2444a8569169a 0x46c5b089ab0aca 0x20dc3d98b0d08c2) (w 0xe8c2b6801b008e 0x2b40944077876a 0x243d088270b56 0xed4023883d04ee)) (q (w 0x1ecc2b6801b0aca 0x1de03b811b1356 0x15a403b83ff0935 0x15b400d80471072) (w 0x2eec08d89ab076a 0x6c1da80471072 0x20fc3f640478ada 0x12945058487091a))) (q (q (w 0x1ef43ee856909e2 0xe8c24d801507fe 0x1f941da87df0fc6 0x26ac1f687b30896) (w 0x1540238ba30236 0x132c3f44047876a 0x26aa02ac7df0dea 0x27cc17840778236)) (q (w 0x3d4313407d8ba6 0x27614b89e91a16 0x1e6a056c1d30a7d 0x16bc3a240bd8a6e) (w 0xb3425c88628253 0xb34164886282db 0x226c46d8c4c830b 0x1dac5ac8756830f))))) (q (q (q (q (w 0x8de74089f683c7 0x9fe1dc8a450c11 0x139a18dccd904bd 0xf846ec438388be) (w 0x37621cac45f1382 0x29021d0c31508b6 0x123441c43b59ca6 0x12965ac86e887c3)) (q (w 0x194434b83690ef5 0x14a647b866b0cbe 0x14fe3048b590dfd 0x92637e82490dd5) (w 0x31822adcd751071 0x76c67b465f83b2 0xfa60ee83e88d17 0x26722fac5df0be9))) (q (q (w 0x129e68e84a71a4e 0x14b2354c4b51915 0x14b62ab85810b72 0x12041af848714dd) (w 0x2efc23f45b9890a 0x1e4c438835f0d32 0x16e62dc8127032a 0xb12297c52f0ba9)) (q (w 0x1c455846af8dbe 0x1af65e984b680e3 0x1372367c4a90905 0x60c0d344dd8236) (w 0x1bae09987368307 0x3094397c3f90769 0x126c3a5c98509c2 0x1dce392845f0e46)))) (q (q (q (w 0x1c4c38b8bd90f51 0x40c0d6871b0ace 0x12ac386845f13ae 0x8c4eb89350046) (w 0x1dcc0228b1511c2 0x1594396845f0e46 0x12a42b28022808b 0x117c39180450e96)) (q (w 0x1aec6ea40459b4a 0x114388856d044a 0x247c22f8445088e 0x126a3b9c119116a) (w 0x117c3928773157a 0x126c35d84468ee7 0x117c0aa87110e4a 0x11f448c47b996ce))) (q (q (w 0x2d9c3dc81ab1cde 0x1c423dcc45f0ee6 0x56473f47c39cde 0x1bc23f1c7b90fa7) (w 0x67c053871b078a 0x6b40ac871704ee 0x274c37487e3188e 0x1c4c3dc800702b2)) (q (w 0x114394845f0ee6 0x1c9c2b589bc8de3 0x13841dc879b0a46 0x11d43d7828d090e) (w 0x2d4432288ed056e 0xa0c5af82d30ca6 0x6b41f6871f0e1a 0x49c0ad81450dd2)))))))) (q (q (q (q (q (q (q (w 0x22e433681a9088a 0x1bc438a87170232 0x1143948007001a 0x6b4596452388be) (w 0xf1408c81a51502 0x164374871b1312 0x148c04980a7014a 0x1c5c022872908be)) (q (w 0x1bc422f8d8e8a47 0x19b612b852316ce 0x2a022a6c54d0f85 0x1c345af86531256) (w 0x1ba438d81d9078a 0x6c3458921034a 0x1ca422f854d0cda 0x1bc438a8717008a))) (q (q (w 0x6ac2a6c52316ce 0x1c5c02287290506 0x1532336c52316ce 0x76c38981a304ee) (w 0x1ca433686e9116a 0x148c5b38717008a 0x1c4407a84448347 0x5ac6428da48a9b)) (q (w 0x76422280f50e22 0x1bc42918b670352 0x1532336c1a308be 0x2d9c0d1866d1cde) (w 0xfa20d1c45f0a46 0x1c3c0de86e90e46 0x148e38b81a3019a 0x1ea438f810313ad)))) (q (q (q (w 0x121c739454d926e 0xf6422283ed148a 0x33a443c86e90206 0x1c540d1870f0e3e) (w 0x23b4438845f0a46 0x267455f81928cdb 0xffc4eb87530206 0x117c39188710cda)) (q (w 0x148c6d281a30e1e 0x148c38b82770762 0x19b623b80450e52 0x1292378ca2f0045) (w 0x129639683b9182e 0x13c4378825509c2 0x153400d856b0e4e 0x21c4355866d0e36))) (q (q (w 0x68c38787170e46 0x11439485230e2a 0x29122a6cda508be 0x1c8c3558255094a) (w 0x1c5c022872908be 0x12962918da50e2a 0x305c16a82a10dd1 0x1aac12a8a450e5a)) (q (w 0x1c9c488871f027a 0x1ca422f8723094a 0x68c3878717008a 0x19b438d8da50e2a) (w 0x12a458c872c8543 0x194c33682a10046 0x1c546d285230a9a 0x212439342a18e2e))))) (q (q (q (q (w 0x241c329898d19aa 0x3340c9861510e2 0x117c4eb84ab0206 0x1c3c38b80450e52) (w 0x8a252c4870346 0xa8425285238b56 0x148a252cda50e5a 0x1c422a6c2a10956)) (q (w 0x321455e82970eda 0xd7c38d85f30036 0x2664190832f0206 0x1c7c43489d7133a) (w 0x1c8c38680cd025e 0x49c15081a30e1e 0x12946d2854d08be 0xb942a6870c825f))) (q (q (w 0x36943968717025e 0x12a42918da4825f 0x1c42097c2a1025e 0x15ac5788a4b08fa) (w 0x175452a855f07d6 0x345c60b81df05da 0x13840d180450e46 0xf4097845f09c6)) (q (w 0x117c02287710542 0xf643978c1685cb 0x4bc22f84e10e46 0x15ec33d8d9a894b) (w 0x15ac389872509fe 0x1c5c25286e9010a 0x11439481a30e1e 0x5427181ad0772)))) (q (q (q (w 0xa8422f812f09c2 0xd94645871e8a47 0xa0c0428b0306be 0x14e425286e903be) (w 0x1ca400a85230e4e 0x68c3878717008a 0xee4271872d0542 0x117c09782e509c2)) (q (w 0x29a451840459b4a 0x1234732412f810a 0x122424589088347 0x36bc630813e8543) (w 0x1c841a28c23035a 0x2d5c00f413f8e02 0x6ee0dd801e85cb 0x7a1a2c9ed1a99))) (q (q (w 0x6dc04d44a58b3a 0xa3c15b409b84f2 0xd5c4ce428f85ae 0x233400f42d78046) (w 0x126e00a849a86af 0x1c5a0b2c165003d 0x31643de4523827e 0x1d540e781e28a9b)) (q (w 0x1c3c3ab876f0dda 0x157e54386ec83c7 0x157c0e781bd0e1d 0x6d60da8dac8abf) (w 0x1f3442b8b710b35 0xfdc482885b0d42 0x166e1bc8315108a 0x166c41c83d9133d)))))) (q (q (q (q (q (w 0x224c46b459b8aca 0x1d9c3e681b510b6 0xf640ad81611072 0x21541db8add0772) (w 0xc642cd8569066e 0x25c0038845062a 0x6c2b2885706f2 0x24cc65e41b58ada)) (q (w 0x5843e6459b903a 0x1d1442d855916e2 0x159442b859b1072 0x15a442a856d0036) (w 0xcdc1898b9d1732 0x6d444a83b7000e 0x25c1bc88450e8a 0x150c2b745599016))) (q (q (w 0x3343f284870952 0x2e742ac87471a2e 0xedc2b6801b000e 0x21143a281b5112a) (w 0x6d6405809706f2 0x7a1ffc3ff003d 0x165400f45438b2e 0x16562cc801e8ab3)) (q (w 0x103214dc29b003d 0x169400f440d8b06 0xfe61fc801e8b2f 0x102a1fec3fd003d) (w 0x160c207440b8b06 0x1016202801e881f 0x7a201c403003d 0xa5c00f45918b22)))) (q (q (q (w 0x16662d3801e852f 0x7a14cc299003d 0x160c279459b9332 0x16762c189c289e7) (w 0x7a2d2c9e9003d 0x296c00f45a7943e 0x19b64e3801e8b57 0x7a1c3c387003d)) (q (w 0x160c56b46e99532 0x1b4e369801e8de3 0x7a380c751003d 0x11b400f470d90d2) (w 0xc5e2c1831688db 0x7a389c58315ed 0x2af400f4721950a 0x1d46598801e8e5f))) (q (q (w 0x7a3a9c5831479 0x160c05c4427884e 0x1cce399801e8173 0x2c223b9c58316d5) (w 0x4c400f47af8b06 0x1cc62c187308263 0x19323dcc58316fd 0x10400f464d8b06)) (q (w 0x1f0e2c18bca8083 0x7a3f1c923003d 0x320c00f4823990a 0x1df63be801e908b) (w 0x7a433ca0f003d 0x301c00f48699922 0x16b62c185ac912f 0x7a3d3c7a7003d))))) (q (q (q (q (w 0x333c00f48b794f6 0x236e2c189b2919b 0x7a470cd1f003d 0x160c40c4921951a) (w 0x248e2c18d649033 0x1c22496cddb003d 0x160c71747098b06 0x24ee57a801e926b)) (q (w 0x7a49ece0f003d 0x38b400f46ab8d56 0x2516704801e9283 0x38524a3ce3b003d) (w 0x160c521494b8b06 0x25862c18ade92a3 0x31724b4c5831c49 0x387400f49718b06))) (q (q (w 0x10a62c1842892e7 0x2e2a308c611003d 0x160c2a949758b06 0x25ee70c801e8aa7) (w 0x7a011c023003d 0x377400f41c7838e 0x12e625c801e92ff 0x7a264c4c9003d)) (q (w 0x228c00f49819a2a 0x23d647a801e9147 0x7a39ec5830e79 0x160c1c049919396) (w 0x26666a8801e8703 0x7a0cec5830339 0xdfc00f48919122 0x24ce499801e86ff)))) (q (q (q (w 0x7a19cc339003d 0x5400f499f966a 0xb1e163801e802b 0x7a4d2cc39003d) (w 0x144400f46278c4e 0x1e862c187a08a23 0x7a14fc29f003d 0x160c2ec40cf819e)) (q (w 0x99e133801e8bb3 0x7a215c42b003d 0x160c2e6490d921a 0x1aee35d801e8b9b) (w 0x22a24d5cac1003d 0x1400f48a98b06 0x213e427801e800b 0x7a0c4c189003d))) (q (q (w 0x20fc00f49119222 0x8d611a801e907f 0x7a474c8e9003d 0x19c00f458f8b1e) (w 0x8be117801e80cf 0x7a0b6c16d003d 0x160c3254395872a 0x95612a801e8b07)) (q (w 0x7a325caaf003d 0x10fc00f49ad93ae 0xe861d0801e887f 0x7a04ec09d003d) (w 0x1d2c00f41d183a2 0x7e16b801e8e97 0x1f42091c86b0245 0x29843f342d78d66))))))) (q (q (q (q (q (q (w 0x1ace3ee87570f7a 0x13bc0d5879912f5 0x59440b486b821e 0x43c41c85b30b5e) (w 0x94a058c86b0162 0x6a40d280a10286 0x242c3574253835a 0x2eac01e82bd0582)) (q (w 0x2f742df46af97e6 0x1ec433685ad0a3a 0x6a40ed820f0ace 0x1abe35780ab022e) (w 0x79240bcb210819 0x2ac08b81a90f62 0xa1411d46af8d5e 0x19b45d582c104d6))) (q (q (w 0x45c5f9820f0d5e 0x165c17a40ab8156 0x7d40a38543058a 0x2ac10081f30462) (w 0x25c2118c15502b2 0x5742b6818f1886 0x5540ac823103e6 0xffc4b242318156)) (q (w 0x6ac1348b268583 0x8c40558bf50222 0x3432055c2311c0a 0x8c6099849305ba) (w 0x2472134c285001d 0x24740f742dd828a 0x18c439b46af97e6 0x4fa318c7e70fb2)))) (q (q (q (w 0x2f3c660813f83a6 0x21ae55a8dbe8f63 0x39248ec3c11431 0x22ca072c31f0736) (w 0x138a1cdc1d90292 0x24ac09748b3972a 0x12ac011412f90e2 0x26de22f874b1367)) (q (w 0x146c1f2c3e51429 0x26fc26081ae937f 0x1f724e1c5570406 0x15a401146eb8dd6) (w 0x271455a877a938f 0xd6422149cb97d6 0xd1a1acc0c91686 0x319c3ef434783a6))) (q (q (w 0x25421a3c523068e 0x19b42c284b702ba 0xa635e80290056 0xae66a8277113d) (w 0x4c3c681d50ef5 0x218c4d087ec83ab 0x170416a8c63096f 0x16cc1ae881a8b0b)) (q (w 0x8ea1aec2031996 0x13f4433889f8406 0x2b4c39149a18a06 0xa3434486450ca6) (w 0xb541ae8837121a 0x16bc3e58203179e 0x6c2b188471996 0x80c3cf89a10ace))))) (q (q (q (q (w 0x1c842b2877e93a3 0x173c48582f1096a 0x140c27e82b1113e 0x2744280831d0406) (w 0x27444d087ca93a3 0x11c7068bf493a3 0x211c11089870eca 0x20ac390877f138e)) (q (w 0xb34178817d096a 0x6c2e7890b090e 0xc74101850309fa 0x243414c87cb0a02) (w 0x1c820bec8df07da 0x242c17884b50efe 0x140c27e856d0b9e 0x5f4280831d0406))) (q (q (w 0xbc608d858282fb 0xc761ae82030f61 0x5f2280c4871835 0x46c4b4417d913e) (w 0x1c8c4dd882a8b07 0x20241e08467108a 0x20dc28184fd0ad2 0x5f43cf87cb06ba)) (q (w 0x80c5e7801b04ee 0x15ac44f89d11096 0x263462b86e488cf 0x20ac246831d0b9f) (w 0x332c2d9881b108a 0xd7441b850309fa 0x1e7c16a89d11096 0x1f2c1018bcf02fa)))) (q (q (q (w 0x268444f8467108e 0x544ba840e82fb 0x11c08e42038746 0x1594002431d81e2) (w 0x5f418e8901148a 0x2b1a1aec7670b5e 0xf642af8525131e 0x26143b584e10772)) (q (w 0x1d5c1ae84230842 0xfe21aec31d087a 0x1362207c31d183e 0xaac3f144679676) (w 0x6c1b4876f09fb 0x1d643b184f10ada 0x1da42b2876b0eae 0x13f627884fc8a07))) (q (q (w 0x140c3aa41e383c6 0x18c030840d1322 0x27ec3b0837906f6 0x1ecc331840f06ba) (w 0x140e18e80f1087a 0x1da4446801503c5 0x1d843b385690b5e 0x78e1d1856506ba)) (q (w 0xd7604b8895076d 0x198c207850303c6 0xc7421e87b30882 0x14c20f1c17d01e2) (w 0x22541ea840f8846 0xf560be8565076e 0x106447b82771639 0x543bb85650312)))))) (q (q (q (q (q (w 0x65c43885af0ca6 0x200438886650372 0x1fc04b87a30ef6 0x3c408183a307aa) (w 0xf560be843d0f66 0x1c5c37a878f0fcd 0x32da281c7dd0f7a 0x16bc3e685690442)) (q (w 0x1dec5c980128a4b 0x99c4388d868dcb 0x1c0c2d78653002a 0xe8c2af8b9305fe) (w 0x10f43d981e30206 0x126c3de472399be 0x1f943f3809b0442 0x1c8c3f487170dea))) (q (q (w 0x15942b685690036 0x78c08183a307aa 0x1f9424d85028137 0x140e09e89da87ab) (w 0x126c37e86f31b0e 0xf542af8b930e06 0x6c66f86e506f2 0xe8c2b685690aca)) (q (w 0x21e21eac35f07da 0x40c1ea449b8a06 0x10f43d981e301e2 0x21e43c443d58136) (w 0x5413388710eee 0x106444d85af0ca6 0x6e42b685650036 0xe8c3bd87110cca)))) (q (q (q (w 0x1ecc0f180f10206 0x14e46994267887a 0xb344b385c7114e 0x11cc4b784c50316) (w 0x241c0c982411b06 0x354329865510e2 0x150c72d855d0b3e 0x3560be83f90fc6)) (q (w 0x3543a985cd0a61 0x13c41658565001e 0x126c3de40d582fa 0xb2c1f680d50fba) (w 0x6b427389fa81ab 0xdc41af83af01aa 0x18402b837b06f2 0x10f40f180f10206))) (q (q (w 0x26c13383d50556 0xc7404d826700c6 0x26e0be835c80c3 0x31ca06ac98905f9) (w 0x18607880610882 0x78e25b88630f79 0x90641a849b0fa9 0x99e00d85b30add)) (q (w 0x15b40f180e71742 0x2f5420584a9002a 0x6b40ec84870842 0x3c41d184e709c2) (w 0x388217ec0610232 0x1cfc3cf431d82fa 0x373c0c28e43090e 0x325410086970cd6))))) (q (q (q (q (w 0x67c5c089170906 0xedc3a381a1014e 0xc42b2801b063a 0x542b4839b0ada) (w 0xbf459b841f0816 0x46408a80f10746 0x2e22018c17d00c2 0x46407880e70406)) (q (w 0x107c207418580c2 0xc41e9890107ae 0x36b43f6403182fa 0x1f7c3f387e90f7a) (w 0x175c3f2419f8e6e 0xc5420741a18b66 0x1ff217eca830812 0x614030811501e2))) (q (q (w 0x136c3428438863b 0xbf607882fc86bb 0x69c0d684fd0341 0xbf41bc815b1152) (w 0x29c00d81850062 0x15a407881190406 0x159418e856d00c2 0x266c4ea8bde8063)) (q (w 0x103401140f18796 0x6860be83e8830b 0x23e2101c17d063d 0x5f4449431d82fa) (w 0xdee0be89a6863f 0x1b721d7c17d1381 0x5f44d743d382fa 0x460be801087ab)))) (q (q (q (w 0x2a007c17d001d 0x5f4586400b82fa 0xfe60be88d687d3 0x11b2204c17d08b1) (w 0x5f4257440b82fa 0xa2e0be828a881f 0x13021e7c17d079d 0x5f456e441f82fa)) (q (w 0x10f60be86de8843 0x305a220c17d1209 0x5f4612445982fa 0x126e0be8c3088db) (w 0x2332257c17d0ef9 0x5f43dd44b782fa 0x13160be8d288983 0x24b227ec17d110d))) (q (q (w 0x5f450e450382fa 0x15be0be8de28abb 0x37aa2e3c17d12e5 0x5f446245cd82fa) (w 0x1b760be899c8d0b 0x2a9236fc17d18e1 0x5f46a246e582fa 0x1d1e0be89988e47)) (q (w 0x5d20c0c17d0301 0x5f4092417582fa 0x1e60be8078824b 0xef23a9c17d1895) (w 0x5f463c43bd82fa 0x16de0be85b68ecb 0x8f22dec17d0b79 0x5f40c4423d82fa))))))))) (q (q (q (q (q (q (q (q (w 0x1df60be883e8313 0x23022aac17d0aa9 0x5f41f1477f82fa 0x1e260be88e287c7) (w 0xe523c7c17d1a2d 0x5f4253439582fa 0x1e8e0be8d1c894f 0x7a3a5c17d0e95)) (q (w 0x5f41bb401f82fa 0x9a60be826886ef 0xe6a072c17d01c9 0x5f4459439b82fa) (w 0x5f60be89b68f63 0xdc61bc83710935 0x1f9a21dc43b1739 0x121c19f86a309fe))) (q (q (w 0x1a20dfc1bf0906 0x17b4061819502e2 0x18e418d40698bfa 0xc442fc86ad00d2) (w 0x13e429e853b0cd2 0x93420a85770af2 0x17d400b406984f2 0x3140f3801d01ae)) (q (w 0x2c5c12f8197032a 0x1b2c31d861d0bfe 0x9e426584d900d2 0x18b4284820c802f) (w 0x7406b82150bca 0x654062857903ce 0x17fc4aa825f032e 0x1a8c34e863b0c3a)))) (q (q (q (w 0xd4a00bc279002e 0x2ba00ec307060a 0x1d62034c307060a 0xc1400e84751672) (w 0xf8c3fa40af860e 0x3340de81c10dee 0x3160d687d70eb2 0x1ce411082d316a1)) (q (w 0x5840a880cd0f7e 0x1fe43eb812702b6 0xb9415589f082e3 0x16cc3f881bd87fe) (w 0x79e2b587f709e2 0x1fbc3ac80cd0be5 0x251c08181190956 0x117c37489f11222))) (q (q (w 0x16cc3f883ff0d56 0x1e9418283030ae2 0x1fea0f3c7f703ce 0x6f20f3c1e70ac6) (w 0x1fc20dec1e709e2 0x1fdc0de81e78b66 0x85625683f8837b 0x1fda126c3fd1355)) (q (w 0x1ce218dc7f10b66 0x23a43ac87bf1ab6 0x194408181190c96 0xffc0de87f5132a) (w 0x74c48e433f8b52 0xc0c411844b0e32 0x6f43fa87d7060a 0x1ffa1a9c7fb0636))))) (q (q (q (q (w 0x1fe427889fd06fe 0xc6c1ff8309067e 0x1ac433d861d0746 0x6f43fa886d0cea) (w 0xd4c18187fb060a 0xd4e2b487ee867f 0x9dc0b843f9867e 0xde42cd856d0f4a)) (q (w 0xfe42c780770ca2 0xc6c1ff833f0fde 0x159403bc7d70ff6 0xcfe2b387a482e3) (w 0xc0c09387950122 0x1d640e08077060a 0xfe60de87f50fae 0x12dc08185f3067d))) (q (q (w 0xc0c3ac81c107f2 0x6f43fa87d7060a 0x5c60b887ef00ee 0x158c18f89d913e9) (w 0x1a143ff83b90196 0x7340f289b51432 0x1ce43f782af0352 0xd2c0198027005a)) (q (w 0x5740a4844b0666 0x12dc4d684491bea 0xc0c1ff81710232 0x6f43fa87d7060a) (w 0x574313407780ee 0x1de03b831a82e3 0x6f6183830508cd 0x165c12a8b0707d1)))) (q (q (q (w 0x7342b28022839b 0x1efa199c31b00ee 0x334c0e082c71632 0x19743eb83050606) (w 0x1a434786770d26 0xba163c0770fe6 0x24ec35d86110ea2 0xe7c3df82970cda)) (q (w 0x159460287f90fde 0xb1c3ac81190ac6 0xc1c18485670f4a 0x1dc3f9848d0636) (w 0xb1e3fa83330ffe 0x234c34981ad18ad 0x1d2c243802308de 0x1f5c183830508be))) (q (q (w 0xb1c18d80770fe6 0xcce3df83330ffe 0x8c19fc3af1489 0x5427883a30e02) (w 0xb1c19982970ac6 0xe9a163c0770636 0x9541dc87ff1a8e 0xc14181845f148a)) (q (w 0x8c16387fb0612 0x1ffa199c0770746 0x6f4225848d04aa 0x1fd41e0813f1432) (w 0xc1418180230666 0xb1c3fd87f30fae 0x1dc3fc80150746 0xb34093899e837b)))))) (q (q (q (q (q (w 0x6f4278809c8667 0x26d43fa41bd80ee 0x1ffc39c844b08be 0x228c45b82e9088e) (w 0x253c0198765055a 0xc6c0de856b0fae 0x1d6406285f2855b 0xab415781030232)) (q (w 0x6f42b587a50636 0xa5c1828303002a 0x1d6406281c8837b 0xc1c182807f014e) (w 0x6f43df80770fe6 0x22e43ac41c98fde 0x1a4423a801d024e 0x194429581c90d6a))) (q (q (w 0xd4c3fc858f0442 0x1efc1838309060a 0xc6c03b87f3037a 0x1ce20e4c7ef008e) (w 0xb740d686910f2e 0x1f5c08c81a9015e 0x1dc3f981bd0f7e 0x1ffa057c31b0fde)) (q (w 0x125c4fe8537112e 0x1fec18483050ff2 0x297c166856b058e 0x7434786911306) (w 0x1f5c0578759018a 0x1dc3f981bd0f7e 0x163a057c1c90f4a 0x2a405740c58ad6)))) (q (q (q (w 0x7243d280c50ca2 0x2be18d87ef008e 0x16cc3f880231489 0xe9c3fa83b90fee) (w 0x74347867710da 0x1dc3f983050606 0x2bc1d181bd0f7e 0x2d7a062c2c70ff6)) (q (w 0x1bdc34982830cba 0x7640ed84750e72 0x46445c81a9024e 0x1fec3eb8307060a) (w 0x1fcc0de87bf058e 0x79c062875900ee 0x49c45c87f08393 0x19d449884750b66))) (q (q (w 0xc0c0e487f510da 0x1dc3f98307060a 0x1d6416387fb015e 0x2e9a062c7f7018a) (w 0x48c37b89890006 0x1fc463489d30b66 0x318408a81190ca2 0xc2c18681d9034a)) (q (w 0x19ec31d87d7061e 0x1ce4093892b0d82 0x1d6418384750266 0xeb433a8931003a) (w 0x1fec05780c500fe 0x1fcc1828303058e 0x760de87bf00ee 0x4fc48e844b04a9))))) (q (q (q (q (w 0x743fa80690ffe 0x19d4498846f090e 0x2bc062807f075a 0x1dc3f982c70ff6) (w 0x1f5c18383050606 0x1a62d787f6803b 0x7203bc2d31bbd 0x4ec0ca401d80d2)) (q (w 0x41464440698116 0x142c5eb40af803a 0x1a3c33b898319a6 0x5f43ef40c586ca) (w 0x1d5c09e86311412 0x48c1bf87ec8247 0x38041f684f10442 0x1d5c09e84690a3e))) (q (q (w 0x6f622c8a448247 0x28246e587df0dea 0x1fa41bf83a10fda 0x3804011812307da) (w 0x1d5c09e80c51746 0x13c43f284690746 0xd941108d670a3e 0x147c1d18d7e818b)) (q (w 0x21dc4e2877a8247 0x73601181cc8393 0xe8c15885b301ce 0x48c6b387e508d2) (w 0x1234300890283cf 0x5f40e487df0dea 0xe8c2d980e70166 0x7220bec7e504ae)))) (q (q (q (w 0x5f431841c98a66 0xac409181e70fda 0x8846b3851f0746 0x1172062c0c506ca) (w 0x1dec38889190372 0x53c0a581270cc6 0xb34174800b028e 0xa14609412390d2)) (q (w 0x5f643e81948297 0x2df416485610a69 0x79e119837d0ac6 0xa161fb84250901) (w 0x6aa156c3f70405 0x75c2ee40998132 0xc0e4f68192858f 0x1c5c37a81b70ead))) (q (q (w 0x71c30341b78abe 0xc0a0e3c2cd1082 0x109c4484303827a 0x242998c02860b) (w 0x50e0878143001a 0xffc4888a6506f5 0x21dc4e288f6860f 0x1e0c0c943098a66)) (q (w 0x2242185c01d032e 0xc361c3877d0952 0x291a187c55b1039 0x251446a431b803a) (w 0x7ca14dc29b05ca 0xa6c07382e51282 0x219214dc5b30b5e 0x228c41e883117f2))))))) (q (q (q (q (q (q (w 0x112c22f83ed07fe 0x111c224800b024e 0x364435d811b0c4e 0x57c0b0866a8697) (w 0xe7e12b89bc86a7 0x6c07980ed0012 0x215c2d7894509de 0x2ed46c885c681db)) (q (w 0x170c26340ed81da 0x23cc03b43a7907a 0x35dc26b40779ab6 0x75c67b43ad913a) (w 0x123446e8b1883af 0x236402d844487f3 0x10962b4858e80b7 0xeb222ecbb51b22))) (q (q (w 0x5921d6c83d0b86 0x2ed422e8d91021e 0xb5426487d088bb 0x119e3f48009059a) (w 0x11d61b28acd17ad 0x125e0c98069015d 0x36445da845f0e5d 0x21942338aee8937)) (q (w 0x190415b44678fd2 0x282c35184130bde 0x119c2468dd314e2 0x33c3e8835710ca) (w 0xa64076883101a6 0x11743b587e90382 0x112c201849b107a 0x31dc3f140d38e5e)))) (q (q (q (w 0x374c2438865109e 0xa1c438869909ae 0x1ca406988210b86 0x20c414c87e90382) (w 0x20f422e876b01da 0x740f440d38936 0x7a600e85e68383 0x1892143c01d0945)) (q (w 0x743214413803a 0x128e00e890888cf 0xc42256c01d0cd1 0x742ed4311803a) (w 0x132600e85de898f 0x122152c01d0549 0x7454b4049803a 0x13e600e8a488997))) (q (q (w 0x2aca27fc01d13d5 0x74677451f803a 0xda600e83688a57 0x33fa29ec01d1a59) (w 0x742a2455b803a 0x157e00e8ab08a8b 0x115a039c01d00e5 0x741c64457803a)) (q (w 0x158600e892e871b 0x1c2150c01d0541 0x7400b4071803a 0x761d18014802f) (w 0x23842348bb50046 0x2aea20dc8650836 0x24ec2d3876b0206 0x11f41a581f511ea))))) (q (q (q (q (w 0xccc692434b89e2 0x219c1f6859f08e2 0x18741a5848d0b4a 0x241c34c88ed0d46) (w 0x2ed420d8dd30d36 0x48c4c84333880e 0x144421787a88247 0x111a1a5c1030236)) (q (w 0x6e41a582af1b46 0x101c14b87e90036 0xb7a1a5c76b101e 0x189c16fc653024e) (w 0x46c157441b85f6 0x10be1ff89a3052e 0x3b433587a71321 0xd2a1a9c42f06a6))) (q (q (w 0x1aec00e834b91ea 0x1ca422f84470936 0x741a58728885f 0x111c35d84450806) (w 0xd2c22583328697 0x386c41e83531062 0x6e420d4333885e 0x1ca43b5885f059a)) (q (w 0x46c08c85110036 0x1fa4199801d080e 0x6e615880e6803b 0x2f52075c18f01d5) (w 0x10a425c4185830a 0xd2e1bb87a28667 0x6e2158c2b10b09 0xf5c2db41b98cfe)))) (q (q (q (w 0x72e0e5824e86a7 0x60a127c3d70729 0xc42424183801a 0xdde1bc815b1c4e) (w 0x24fc38188c310a9 0x1d140da85691bae 0x49c1d187cd0fca 0x6d62b6801b02a2)) (q (w 0x1d5c3ef8083002d 0x6d200bc6f50fce 0x540dac0e70b66 0xe562b283ff0746) (w 0x4b416985471ad9 0x358c0738dab114a 0xf5e07380cd1742 0x2e8407344038036))) (q (q (w 0x541bc859b0837 0x175c00d44298746 0x15942cd85690ada 0x12d41bb842906aa) (w 0xe8c00a83790906 0x16161e586f2885f 0xe8c00a80a90805 0x2de437180648153)) (q (w 0x26f461e8c0d10fe 0x5400385690ada 0xde424280610746 0x2a2030c56506ee) (w 0x10bc2678061012e 0x12141fe859b0626 0x1861bb83790906 0x7ac38281bf1075)))))) (q (q (q (q (q (w 0x354c6c588830e7e 0x262406a89790ca6 0x120c243807f012e 0xeda032c01b06f2) (w 0x78c2b48065066e 0x12bc21087890ada 0xe8c00a800700c2 0x10a41aa85650b36)) (q (w 0x1861bb83790906 0x39c243856d04cd 0xd541d180150b36 0x10a4255816d06ee) (w 0xde424180610952 0x544a381b480c3 0x159418a83130746 0xdfc267406580c2))) (q (q (w 0xc542b484f100ca 0x340a883930626 0xe8c00a8061072a 0x1cfc3e7406586ee) (w 0x25e3de87d10faa 0x194c36d85c907b5 0xa3404b82b70c8a 0x6c2ac84a50b3e)) (q (w 0x15a42b684f10aca 0xe4c24380cd024e 0x11040f18377001a 0x541ca837900ca) (w 0x18603081510746 0x1f3442d827714cd 0x49c2d78d910a4a 0x15b400d856500c2)))) (q (q (q (w 0x56c06680611ace 0x2a6018877280cb 0xde40068007090a 0x15b403280d580c2) (w 0x15b40a880d480cb 0xf2c3ef406580ca 0x365200bc6f5002e 0x364400d80170e7e)) (q (w 0x10f200bc4f7196e 0x5c16682c90456 0x10ec39e40178086 0x121c00b809b065e) (w 0x5e0188007137a 0x5a0b6c9970db9 0x79c1fb83770aca 0x1a84018816d09e6))) (q (q (w 0x25d40b083790906 0x5e2b6806100ca 0xc42e683e9088d 0x58435088fb02e6) (w 0x5c030837912ea 0x110a06ac0d500cb 0xc7c19780e906a2 0x2a423f40e98f86)) (q (w 0xde4006800701d2 0x164032801700c2 0x194030824301aa 0xffc24040178ada) (w 0x6e42d7802280c3 0x2bec2f44065831e 0x2b1c256865d0502 0x122428383250d46))))) (q (q (q (q (w 0xf0459e891d189a 0x14c4420844b03a6 0x21442b3886507a6 0x20d4419885b0f3a) (w 0x164418983850472 0x1cb421e83ed07fe 0x13c41d08041047a 0x204c3ea8bab0fda)) (q (w 0x2a62b5811b0ada 0x3564198d830f29 0x3a66cf88e50af1 0x21020b6c10d0fd9) (w 0x31c1dc81db017e 0x21c49240bf8196 0x81c05f870b04ea 0x15ac336801b0dae))) (q (q (w 0x11c21581151026 0x945e1815511ee 0x48c4c887ed052e 0x15ac3158014817f) (w 0x236405f876f032a 0xbec329865b10e2 0x2644166824b024e 0x19c3f6822d116e)) (q (w 0x6540238e6c80cf 0x194c0818871137a 0x1fb414b82fb155a 0xba425081270036) (w 0x2fe3cf82cd052e 0x1e7c25c88011ae5 0x24400a4173817e 0x5cc336820704de)))) (q (q (q (w 0x6c05f88690432 0x130a05fc7ed052e 0xa7c4ca88351066 0x23b43368825041e) (w 0x2ab432981030212 0x2644166812705f6 0x1cb41138067058a 0x1fb414b83a30f3e)) (q (w 0x111a05fc015017e 0x1aec433809d0b76 0x5640aa88f709e2 0x19c05f876f0c4e) (w 0x56425040678f3e 0x45428888f705d2 0x19a0b9c297021e 0x1dbc3cf817302e2))) (q (q (w 0xbe43a64067817e 0x5b43b78627028e 0x78a033c7ed00ce 0x291205fc159028a) (w 0x216c03281b9049e 0x1f543f6810d0ede 0x1962b280670ede 0x1d340f18dc51185)) (q (w 0x4363f682750faa 0x4340b6c1d90695 0x25241b28812821b 0x121c3a681e30efe) (w 0x1c2c69881db0612 0x6c6c58065021a 0x1f542b188610ace 0x592032c83500ce)))))))) (q (q (q (q (q (q (w 0x172a086c10f084a 0x24ca0a6c2db029a 0x26c43f341718a3a 0x18ec17f825b02e7) (w 0x136c28486a30cba 0xa3449041b58d4e 0x79e1e085b8837f 0x22aa0f5c53913c5)) (q (w 0xa82115c48d11ce 0x7e417342398792 0x122c2af80710c9e 0x128a0fcc107091a) (w 0xea419683610c42 0x136434c892b0756 0xbfc17d827d03f2 0x1a44558197020e))) (q (q (w 0x1154229865d0c3a 0x286a0fcc3c1146a 0xa0413e85190a8a 0x1ab40ca88710762) (w 0x1364188848d08d6 0x1b2c1d48be90362 0x114c0fc867b0d46 0x15da0d8c3c108aa)) (q (w 0x19ec3658be70a8a 0x184c0c941f990f6 0x7a428c81370af2 0x7e40fb81fb015e) (w 0xc4431086ad065a 0x123424582a10abe 0x22c1e0845508a6 0xd9a0fbc1b1011e)))) (q (q (q (w 0x185a0fcc4d911de 0x172a071c0fb01c6 0x28ec0ff88cf047e 0x241c4388653149e) (w 0xeaa07dc1970c2a 0x1ef20fdc27b09a2 0x180a11fc7dd027a 0x2fac43542678992)) (q (w 0xb9e1ba855c84df 0xbe622387a10891 0x390437a81c30e6d 0xc260d68ab48387) (w 0x6a4188c45f1cdd 0xc243008117035a 0x3340d081b6822f 0x45c4fd81170613))) (q (q (w 0xc2618489fa822f 0x112192c1ad1cfd 0x5240ab8681038a 0x249c08b832502b6) (w 0x71464c4157835a 0x4fc3bd43258402 0x6b449381170f1a 0x1802196c30902ae)) (q (w 0x55c19681ad16d2 0x6b413741578612 0x4fc4e5432d868e 0x4fe1968347035a) (w 0x80a01fc03f0191 0x4fc30040c993be 0x8c38986e4827f 0xcb61bd87b109c6))))) (q (q (q (q (w 0xcb419bc1c30089 0x73c3de432d835a 0x6b43a943518de6 0x12f422f84e886ab) (w 0xd5619b8355035a 0x1dec00981cf0089 0x4e0d68beb022e 0xcb2151c4090545)) (q (w 0x2e7c02882a3097a 0x6b400981450c36 0x4fc0ab833706aa 0x117c0d684e68027) (w 0x7141f1874280a3 0x45c0d6877b0402 0x25320e2c1ad1596 0x14d464e42a38222))) (q (q (w 0x19ac13b895b1132 0x7c43bb820111ee 0x6c151877b03ea 0x6040e2807f013e) (w 0xf9c1dc811708b2 0xf741c8837b008a 0x4fc0ab805107b2 0x346d940518026)) (q (w 0x4e0098051035a 0x6dc00981a10199 0xbbc00740518026 0x55e07a840c827f) (w 0x27ea0e2c26b0035 0x110a009c01300a2 0x1464cb832f0062 0x4a135c32f0405)))) (q (q (q (w 0xa8e18481ad0fa6 0xc245b28e490ef5 0xbbe08b81ad0026 0x2d943bd81a101a1) (w 0x45c0d680130612 0xd1c009c2a305de 0x9bc0e989ca81a3 0x4c06885230c02)) (q (w 0x16aa009c1ad0612 0x112c34a40d18a9e 0xfe1ac803e822f 0x6a137c4cb15fd) (w 0x5842b74227844e 0xbbe5728dd28547 0x2102184c881104d 0x19aa196c30914ce))) (q (q (w 0x24dc3ec40ed81da 0xafc12f432f8fba 0x29d43e742bf84c2 0x236412c43378f8e) (w 0xeec24c84d886ab 0xd9e2af856086b3 0xbfa1bac0710ac1 0xa0c0be81cb0cb6)) (q (w 0xb542a341cb810a 0xde637c881306ef 0x54424082e70559 0xb9e1c68560855b) (w 0x134c1c6846701f5 0x353207dc433089a 0xf043a4837b80f6 0x6da1c8c0910b72)))))) (q (q (q (q (q (w 0x214a1c9c1ad1682 0x2ae417d4395891e 0x1421edc5370757 0x3a21eec6e50dbe) (w 0x1a0a1f3c2770122 0x7ca0f4c3f503d2 0x24421fac4a50c0a 0x313460d844b090e)) (q (w 0x46c1be877687fb 0x100e25b859b0b52 0x13c42cf87b5060d 0xadc14682e50b2a) (w 0xc1e1ff8647120e 0x140a03dc07b0329 0x1cda204c3ff13be 0x49c09684810956))) (q (q (w 0x204c04880d48843 0xfcc14880e281ab 0x1c4263849714fa 0x7dc24582a1095a) (w 0x114c045808f03f2 0x1f02071c4550362 0x23446d441b1921e 0x24465d41f789b2)) (q (w 0x9942c4847483f3 0x1c92148c9310d62 0x1ae41488615092e 0x2f942448413095a) (w 0x16bc65b88430f22 0xeec1df813d0ae2 0xd940fc87928523 0x248c148813d196e)))) (q (q (q (w 0xa462e08563195e 0xb542c381f91245 0x7e61488caf1b2a 0x95436284f10609) (w 0x39c4528435090e 0x842148c597039a 0xca432988cb098e 0x1bbc2f988710a1e)) (q (w 0x1124013817e8423 0xfb40c589951326 0xfa459e810100ea 0x40c0b282b30896) (w 0x49c09d81370422 0x6c6ab82c31afa 0x1f3c04083650ace 0xee41e186f30ac6))) (q (q (w 0x1f043e687750f92 0xe8401187d5091a 0x4de0c782910c66 0x21ec0ca832904dd) (w 0x1f240c78d5712ae 0x32ec30e87c10eea 0x1a6432e892b149e 0x1f3409b84d90d46)) (q (w 0x4de14887d5091a 0x35449b850b1099 0x21842b3801b1b16 0xa442b1885b1026) (w 0x112c5628e7281ab 0x21e46e986910206 0x6c30a869b04b2 0x4f42b5822f0376))))) (q (q (q (q (w 0x2b4209dc48d05aa 0x5fe2b3801b0122 0x19241f6810300b5 0x88415c89870606) (w 0x5fc40685670036 0x4ec24682d5027a 0x4dc06a8d0701ce 0x356653805b83f2)) (q (w 0x32d209bc1cd1029 0x24443d89250cf6 0x59608981648277 0x82c13384f906e9) (w 0x6544bb80d90272 0x194c43888830dde 0x1a8c1ac8b19118e 0x6c0488221153a))) (q (q (w 0x1e1c416842d0ace 0x20d416a88031052 0x158c41787c5026e 0x4dc319805b01aa) (w 0x16e0c7805b01aa 0x111c22b833b0669 0x2ddc6c840d580e2 0x212409bc93710e2)) (q (w 0x316a0bfc923195e 0x23b443c82650206 0x1dc437841f990e2 0x38c22b833b066a) (w 0x7e434c8c4d0896 0xd944a184890916 0x32dc42187910782 0x4f421685af1b22)))) (q (q (q (w 0xd94246894281c7 0x32dc071885b0782 0x248c65785af1b22 0x4dc49140e385e2) (w 0x5fc65780e30036 0x38e653881900b6 0x24ac351861d0bc5 0x9dc07441378d32)) (q (w 0x1f443e0818f1aae 0x1f340d8884902ff 0x3441f482548417 0x8bc5bb886501a3) (w 0x84649b809110e2 0xb5458e81bb0ca9 0x203c13b80d11026 0x8c2b5801b0422))) (q (q (w 0x8466838d728377 0x6c225804f1769 0x8442cb856b04aa 0x39c12e8435090e) (w 0x38c02d820b0376 0x136428280fc809f 0x1df43ea848d03d6 0x1f3c2d980e70046)) (w 0x1f343e087d10362 0x19dc59240fd89e2 0x21e4120861907da 0x377))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(2,8855450586803382140958),(5,1409159),(7,1409163),(8,1409171),(9,1761313),(10,12550291534),(11,14698537099),(13,1425454),(14,1080982120619196528),(15,8597196169775274377330),(17,995415378846400626),(18,1058448728715944075),(20,102815008677952),(21,34156139369243294849949728),(23,972895730300936330),(24,14161666199),(26,64987068462619518303322247),(27,8302030249090315984943),(28,14362001441),(29,1013431425616298014),(30,139103321940141),(31,532377693172809476565971861638),(32,1017931727379808370),(34,15101255704),(35,1695879),(36,55497419007053436558229603100800909382),(37,1945608371244236832),(38,34155733468823776454246414),(39,39050616175737245411485944454488260639),(40,1013428677844263113),(42,106394327572128235233214496),(45,4888615377511710487812962091532319),(48,990912328974418034),(50,9298244504369499177074),(51,138551015473266),(52,10551947481160811274251),(54,6494033124651959435403),(56,16617317561419300461217300369379508230),(57,1022662088029581465168818470943),(59,29318849468124207614500886),(60,120409073991837),(61,19647221428670654268522510),(62,1139544860908798108),(64,1085469776657129530),(74,1013412731167154326),(75,5111761502068100979982040536834080),(76,716157013214765191),(77,7822351843439678726283),(78,1017933376915988594),(81,990912328102273183),(84,76170259573439080132739186),(85,118210050777247),(86,48060520500441234064810012),(87,15089589791725851959306),(88,1008902534469935200),(89,118211325837459),(91,1013428676904345745),(92,981902930159935603),(93,97868213043343),(94,71633024136651145304473632),(95,1134994527674785853),(96,1012731670813146649328397598752),(98,3948013102774939508783),(100,968390482211733654),(102,10604478497),(103,12550561906),(104,1139539913106710642),(105,1080944732324888602),(106,10848149899074532789027459472398325220666735218496690999869446),(111,4169319980765129392145),(113,4543799555341645017680150580690975),(114,544757698065646727009542578330),(115,14362820694),(116,34155954793723862473629710),(117,981886983817388059),(118,1080984316354281584),(119,98416425255046),(120,309519165923789312967666040849),(124,648580475593957425),(125,93545240256118402016631196309026825131542653748633614),(126,39881586497198854348831627833621561376),(127,8855085735304879136783),(134,118208171499634),(139,118207567044679),(144,995415378242396298),(145,102815746990194),(146,1085491219751690440),(148,10469924892),(149,1558330689396105298),(151,1022603762376443580140264611857),(152,139103389048946),(155,874050957662197947152369704974),(157,2089286283461090998871428260167711),(159,139100905775243),(160,1139513521673158810),(161,927837191421534355),(165,6457139642003507781767),(166,114859537981668596111482906),(171,981901281160552563),(177,837756402579759239),(178,118211325616242),(179,4564039872868341008046624271810618),(180,139102919499964),(182,132506251944093),(184,9335133483969287471218),(185,1053944571681431595),(186,1013430876665798801),(187,86441406191734919298015257),(190,2398292919958622126094),(191,4868288392391437480103747749535775),(192,1139534415279677585),(193,6936696435076882448523),(194,8154442781860782784658),(195,34155733468823776118824992),(196,16979951730),(198,1098997070764327118),(204,37782916774041237999403034),(206,65894427117316265853124723),(207,5111761502069503355922785470251040),(208,123709487816849),(209,309514329630111447007919161370),(215,1139543211641249949),(216,8855364999164914704442),(217,19647221500728248306376718),(218,38883691684700650790550940580938375200),(219,10604380193),(220,9298140915526728638496),(221,1544918651892237982552049778856616548135495129254490005526),(222,1013430876867559569),(223,1032479775902142136430881038362),(224,264949393471234821048244518918),(225,85771570913305),(226,792727004046802990),(227,623989486545600564960034553917),(228,87421711687744),(229,279803768244499912100843593745),(230,9335137988668426928242),(232,1058424536574083136),(234,8264798949741574537249),(235,788217356501598353),(241,138550948626493),(243,542281209981927381692559122446),(244,282276323961615239049438642182),(245,309519165923820841466545692704),(246,29922832695026112912244742),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,39881586497174370317364903431702536224),(252,68625756510532866196347054256394862623),(253,6774919089568719059797132448415758),(254,259990380497031862123271135242),(255,14905419600110310195234),(256,95117554827398),(257,14228750536),(258,932332544577454225),(262,1324114368224616454),(264,623986460910259266908464611359),(265,279806791223248854758038175773),(266,76473413581743399508738248),(270,4564076983260720467581598351704078),(274,986391134476689543),(275,102815948431406),(276,927837191421452432),(277,309514329630138465305336471566),(280,940939013525403961419945697309),(282,8633923006042031358066),(283,2535566147433517388750227817865242),(284,117269973917192983598030929),(285,1409139),(286,118211728736391),(287,981886977643372571),(289,14362820723),(291,1135039611745673331),(292,539789010548616072404778049552),(294,124259512524914),(295,1085491219684532338),(297,8265073677565986758689),(298,139102986633330),(300,1059696320886729280101571313679),(302,13825138766),(305,8634004010904221769771),(306,104576031409769848825667615),(308,97318524297355),(309,968390482010407111),(317,827016490425324027076103684110),(319,8855428065509931876433),(322,986406530190000282),(323,307039356319764441765379637276),(325,139103322112160),(327,11585073224685896048666),(329,14362820711),(331,12550824050),(332,12013690994),(333,1017933921571094631),(334,13023883251232220504134),(335,1053962723757801586),(337,139102919286923),(338,7707625168855826912316079257256008),(339,15643361425051380760596),(342,8117553798961519894667),(344,5866762742107396874299),(345,534855082268526168386226962446),(351,747788327911460495553596801038),(352,70730241089747271422132338),(355,118208171581585),(363,1080966175620202557),(366,788217356501565579),(367,1445740694684819470),(370,1017933926738837618),(371,8276094665860160089352909041008672),(375,37782510941183410327478304),(376,968376186211197043),(377,41875550200192758055287337251053502480),(379,7362824205291480153206371719323709),(380,8043748798918967836787),(382,1080983771699372183),(384,5111761502069281994993905250607162),(386,9335070434674150654066),(387,8458321943937046274774980425637914),(388,8265123232001669980187),(389,1002817873374779577945752330262),(390,76473413581747248604823666),(391,123159664443481),(392,123709487702151),(395,138552492499059),(397,2028456387322359838346022978994186),(398,139103322218696),(399,139103053766856),(402,5387070839943407607837),(405,106390084321065885076414496),(406,343041848662213785122819237991125008777247),(407,708167596528753335715554918431),(409,8080520683829737906310),(411,7018293146508572174869041974296602),(412,1139543211977187442),(415,1085491220020125908),(416,842260551895662620),(418,148570637919755583192276615182),(419,15033663521),(421,132506251952285),(424,837748699420696601),(425,139103322120399),(426,874005314993922238866702680079),(427,139102315233394),(428,12987070831176561827872),(429,12765583798203610259485),(430,240186967199498103152342990870),(435,8276094665860160089348510792810521),(436,2535581007247792759326507889188896),(437,57491484122092335728539755907505143818),(438,12175328519691929477130),(440,8006837301324398346379),(443,309504657042841293923350167569),(444,41874860400153510006591727773377880090),(445,2398342459554523226126),(447,139103389237362),(448,579422134970316159343226077299),(449,123709488234656),(451,9335133493865563725938),(454,15052993577442018517068),(456,326707464120177820375334196512282076512287),(457,1013430876330246177),(458,29319808766378283138105373),(459,9298240005718076661856),(461,123709756268701),(462,8634058098081557733406),(463,97866602299439),(464,118211795861618),(466,41875428490876226608705872226968625199),(467,106394327572166719751028815),(469,4612208495362153349152),(470,106394327572168925619912816),(471,132506252378321),(472,226503757791264),(473,32644945174223510810738702),(474,972895731106586830),(478,1013428127618678984),(486,279803768244540444497489870862),(487,123709622460623),(489,1099010265574990024),(490,15101272268),(491,7896044219950267760687),(493,8744319704667785756704),(494,1013431426623332509),(495,1441187618846138397),(496,1008875042853593179),(497,123705796829329),(498,8892393620596902437009),(499,34155954793723863614480415),(500,14564384972),(503,309514329630174497402702397472),(506,579424250811919991410277793906),(508,37782510941179012280967200),(510,7139990078500473355283763900833824),(511,120410953375858),(513,581898015085780425633166147642),(514,120410684416114),(515,131953946124400),(516,71032693923599163031994482),(517,1139531116812361842),(518,981901281160478835),(519,121510733349021),(520,34458075608697675058839570),(523,8855491084563197567006),(524,1080982118203474032),(525,14362820672),(526,66497856833793073716871316),(527,139103053611165),(528,68010157973018285940400155),(530,118211392725106),(531,124259378307186),(533,102813934870642),(538,29319845736439718850330655),(541,119311173214342),(542,1466540),(543,1139534965303902322),(544,1139531116342493384),(555,30226429398166602210934808),(556,123709286916241),(558,131952066846832),(566,1085491220020134100),(569,8855419042361449373723),(571,1695790),(573,11142342363015744405542),(574,118210050769043),(589,131956496031856),(592,1135009922381217946),(593,1747451636638908488),(594,124258908258418),(595,132506252435616),(598,1837523629186318408),(600,9335110971468977643707),(603,986406526230118514),(604,103366643507314),(605,4169450593402942357552),(608,1013431426086076573),(610,123709018079389),(611,1751918947952836614),(613,14942272545964605792262),(614,10588940040805330313248),(616,8855419053355559501905),(618,1080977166776803392),(622,118207634554944),(623,279807093454649707523289243680),(630,8634062628076712738963),(631,1859759),(632,1917155),(633,1859699),(634,554660008236435886282902691976),(636,15089702383366206349318),(638,1409195),(639,255045873156951779398740230154),(640,12987503185538090393632),(648,846779544417386610),(654,131957033459862),(655,33853944816845430664527916),(656,1013430875927601309),(657,15032655896),(659,1139513521471742109),(660,41875550224929795667250472380984057888),(661,15053106169082507141192),(662,9335137983169056604333),(663,9335043406478376927403),(664,134156526485704),(665,87421711704209),(670,14942074387581001416719),(671,326708294806515845435940535640251162910752),(673,134155586650226),(675,19647258389713345988214801),(677,111225344855148633803726895),(678,623994323983066660776659091520),(681,8670893063630325391475),(682,9335137985368885264541),(684,134155586912370),(685,14351832620417824284678),(687,15052993577442018426905),(697,111234162421339913628229664),(701,4169432591649756012561),(702,309520072249192106574746091552),(703,111225787599529898595065903),(705,981902930159394931),(706,6862837375895211745338),(711,128657290059890),(712,134704335839346),(713,7018308004812538888719964559761467),(714,134154512908402),(715,16980549746),(716,16443416690),(718,1135034663943438451),(721,4178532937426087400101636972339232),(722,124258908332146),(724,120410953334931),(725,139104060407922),(726,1135041810701279347),(730,224308023312470),(732,542281209391555010140188172302),(734,8006805749185482211462),(737,1080987070233444441),(743,309519165923766780676683554848),(744,5111721873477040855380016698351648),(748,284760364104897381965406396438),(752,1139534414742806685),(756,15089887040847405711394),(757,9298167939323516395550),(758,3514655),(759,3547451),(760,309519165923766794971811274812),(761,23879015370789649801011222),(763,109412398870107956041179215),(765,3481873),(768,15033565217),(770,1053963273782313099),(771,1008892086827352125),(772,1080987069696835665),(773,8855491110951476633678),(774,9298167922280885215325),(775,5829819701717679595542),(776,968376734893301874),(781,932333094467510411),(783,264946674421302465400494309390),(785,3186983),(787,12550619250),(788,309519165923766788373600247825),(791,3350823),(793,9298140915528608497696),(795,3481903),(797,3547439),(798,29319661219454985995280398),(799,37782289463144990367801366),(800,526983834202693650),(802,3383611),(803,3416379),(805,1058466321505804402),(806,1135034664279015539),(811,38884462676249622268006569637300264992),(814,3547457),(815,123705729720467),(816,5111746643766496111482519551737903),(818,80273610948710),(819,1013428677642551441),(821,1080944184179867760),(822,102815478497394),(823,1139544861915447469),(825,309519165923762285324668370958),(827,3481935),(828,3514703),(830,12322933991431280402446),(834,132503165083793),(836,11585037196439035723823),(837,1013406134097363089),(838,5801323809674264364125649811922976),(840,3514715),(843,1053922586415644778),(847,1418702606461001760),(850,927820692370874383),(851,34155991763778153507848224),(852,1139531115805499549),(853,1080987620057194610),(855,64986219916900675764797586),(857,777497074875284440977139712047),(859,1008920125648666657),(861,109413957427314),(862,102815008604224),(863,26296350451642499535708185),(867,264946977058590268120166260767),(870,1139540462124204220),(871,1139534415481356442),(872,11585118278274758623261),(873,124259646742642),(874,37783211994004011390222362),(875,11678310537),(876,708163969013839053447290413078),(878,123709890977992),(880,309519165923766794971609792538),(883,3383659),(885,981870484969185307),(888,8043753311868605218931),(896,124259109585010),(900,8080637777418975797363),(902,986407080079966322),(905,981902930294153331),(910,8265069173412978876431),(912,9003029041347177382002),(913,132505379938449),(917,95668250337427),(920,9298239995821667450995),(921,990912325082046578),(926,9298239998570714955891),(927,309519165923766780676683456544),(931,119861130133618),(933,8892344074404938571890),(950,986391134678147211),(952,139104328810709),(953,6862972504228286742643),(955,837749804301860922),(957,80273610948672),(958,139103389319282),(959,623989789920897730672067838097),(960,927821796849270862),(962,14362706035),(966,1008886590141939808),(967,1013430876934668495),(969,24181431311140196295327758),(970,23879015370781403396653070),(972,15033327712),(973,34156139261156903793066016),(977,132506252443808),(980,10551893420373096783894),(981,932333094467453073),(982,7932942212247137140871),(983,837760800223543411),(984,1013428677307007133),(987,132506184400992),(988,6862972504228286816371),(1009,139103388975218),(1013,47757882996486075526275103),(1022,80273610948695),(1024,118209111056522),(1032,8043708259925788049435),(1034,14631485530),(1035,594279228978066643760893263987),(1036,1753203),(1039,15705227370),(1041,986407080079450226),(1049,9298212975317508284491),(1058,1099002568590942322),(1060,1925166),(1068,9298140911124588765262),(1071,8855364983772758269967),(1075,134155586723954),(1076,103366643761266),(1079,856720401243413320762238025787),(1080,3383583),(1081,2629919),(1082,190769629986848),(1083,87421711687815),(1084,10551947470165694996502),(1085,238048629882912),(1089,3383599),(1090,981886980193509403),(1092,279803768724178316658479456278),(1093,1080943082252017745),(1094,8855148803293056737310),(1095,19647258394225192691089440),(1096,9335070434673949311090),(1099,139104060145778),(1101,1441214007527989280),(1104,34155954789203220348674062),(1105,1139539910891774066),(1106,12482961466),(1108,8080637785666051260531),(1109,10551947470165694996494),(1110,37782916774043986778521632),(1111,11142315338119512449038),(1112,1139534415481462992),(1114,1013406134097330321),(1115,1058449279075852402),(1116,118208171557006),(1117,1441220604597854256),(1118,13423141001),(1119,118211527385238),(1124,4169256920475211399182),(1127,19647258394216945615552526),(1130,963850593868234838),(1132,3514721),(1133,1062978718233084019),(1136,139102986403954),(1140,8670956121169920614514),(1141,1360181098931675150),(1142,3383643),(1144,2842939),(1147,1134987379708313724),(1150,29319845722916825407553568),(1151,37782879876059936313434141),(1153,29319845682389375690997777),(1155,3416445),(1160,8670960626972531286130),(1161,986391133402873998),(1162,15827815375332908326944),(1164,82473171107974),(1165,842260551895662682),(1167,842269348257251467),(1169,13825368142),(1170,19647258394225192422604814),(1172,120407261962387),(1173,3383631),(1176,3416411),(1178,8302016736099458162803),(1179,86441553765684210439553055),(1180,23878683284360327426474001),(1181,842268797897326706),(1182,124256492085362),(1183,837755299443515453),(1184,124259243548786),(1185,240188176272882659873069162527),(1186,124259511984242),(1189,7785363764303700738163),(1192,981902925864427635),(1193,837756402579324955),(1194,3481969),(1196,1135030266030686301),(1198,94905289007684416478355482),(1199,1441187618040840209),(1200,950361787097858163),(1201,34156139382775536758947882),(1202,8634062630277010899082),(1203,4612208486566060326944),(1205,1445688469694595098),(1206,2398346977998832664602),(1208,65894390196772981538078835),(1211,11142315338119445266446),(1212,19647258394225192691040270),(1213,124255217016946),(1214,1715904447336824858),(1215,990912328974811250),(1216,1139539909952118898),(1221,1080943079768596527),(1224,102815746965618),(1225,968389382431228047),(1226,968389382431228038),(1227,1013428127551529110),(1231,103366643630194),(1233,118211594215559),(1234,1032495794575179479080858001434),(1236,1085491220020158680),(1238,986407080079573106),(1241,8302030246898272804978),(1244,118209446469678),(1247,1085497266058666129),(1249,1139543208487002257),(1250,87421711687819),(1252,76170628652458287555674268),(1254,123709823721632),(1255,279807093454708262015361998880),(1264,8154384215269987958920),(1266,120410617782426),(1271,9335151511563212128460),(1272,123709488251030),(1275,1441220604597633053),(1276,8633918497494601515146),(1277,15033679905),(1281,29319698112917294823981078),(1284,12765709902292852490266),(1285,29319845736440270149648410),(1288,13577312604388663763017),(1296,1860030631871299598),(1299,932332544376094859),(1301,309514329630138468605683433504),(1302,14020088505352482938909),(1311,4612172457219889520669),(1312,972895731106562248),(1314,123709823836368),(1317,118761685852295),(1318,1589869078779486234),(1319,1441220604597805088),(1320,8117288055794293702795),(1321,124805241299082),(1323,14020088509750529499165),(1326,117269494144196338226946082),(1327,235299850911776),(1328,94904624852840169098043423),(1333,1058466873409683661),(1337,34155991763780352531103776),(1339,87971601760395),(1342,123616834470152191827386402),(1344,827009236169709322316370542671),(1349,1053937981860438159),(1352,24181431311140196295327761),(1353,981886983818403975),(1354,34155069322960336895287313),(1357,1878069771875614780),(1358,238048629981216),(1359,1292601816894627872),(1360,1445724207648047164),(1361,9298140884736309698590),(1363,118761685672083),(1365,157784281153568),(1366,2398346963154150572054),(1377,123159866687693),(1383,12765628834750780817487),(1386,14020088509751939129436),(1388,1558361475721682970),(1392,37783211944482009621430304),(1393,194068164870176),(1396,1058466873409495179),(1397,11142306355109513519118),(1398,29319845686869884500394006),(1409,34156139261164601313984526),(1410,37782916796570231252451357),(1411,1139544862318362829),(1413,1585386372356243488),(1415,12987070831177098764368),(1416,34155733486838174628306976),(1421,1139531114798727325),(1422,11806479192865622065184),(1423,1139539913106481325),(1433,309514329630133965006056054801),(1435,981904030141407378),(1439,29319698112943136232964110),(1444,94905289007702009469853725),(1445,15200626076826045120544),(1448,19647258443765338347929626),(1452,309519165923712737481087778833),(1457,1135039063399309484),(1458,968376734960574611),(1460,986376289995858059),(1464,309519165923789295375412863002),(1467,1855545173246074912),(1475,96718677547955175890878481),(1488,712768),(1489,1753152),(1490,927828394320977935),(1491,13577312602188029493265),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1498,16107880560),(1500,12322934001327489499150),(1502,927828388952268815),(1504,12483657786),(1505,986391134678106271),(1506,788217906391597191),(1507,7969961827025531691162),(1510,11544018974),(1512,788217355763310656),(1513,842260551895662656),(1514,995415378779332754),(1517,9298172442926029996188),(1519,106390084321065885076029457),(1523,12322906976431257542726),(1529,968370137823658119),(1530,968361340858089606),(1534,968361340858146959),(1536,968383331963191431),(1538,1974499),(1540,2957607),(1541,1625855543258439686),(1549,12987016787981905813536),(1551,10604142622),(1558,34155733486838174628413472),(1567,1080981022584717456),(1571,968376734893326470),(1574,12987016787981637378080),(1576,14362820666),(1583,309519165923789313519502458912),(1584,87971601817747),(1588,788217906391654539),(1591,8264866511983463235723),(1603,309519165923789306371401580573),(1615,846779546028318867),(1618,80273610948723),(1623,12483190842),(1625,8265123242997524987979),(1627,15704416362),(1629,1974318),(1632,15033794656),(1636,225322920576877649162462814222),(1637,1409126),(1641,12322780866295170981919),(1642,11806425149670160719904),(1644,197919140020263),(1647,131951059410991),(1648,109412398870107956040917039),(1651,27808651491857247890653210),(1656,96723363809133160428855328),(1666,264946673867810079443064709137),(1676,12765583798204147130397),(1689,9298212975316300472413),(1696,981870487184056384),(1702,10551803340134145040398),(1705,8855491099955487432747),(1713,14362591262),(1715,942144),(1719,9298239962829606887517),(1721,16913186940),(1725,940910601039015841510602686524),(1727,131957100494895),(1729,9298140900131283918875),(1730,118207567437958),(1731,708167595791243854139286085654),(1733,9298212957725321977899),(1736,16107069552),(1749,14362574876),(1750,309519165923789306921090285597),(1751,87971601719431),(1753,968361891486384273),(1758,86446092146665936258908192),(1761,113810192195719),(1763,8043618171438351753274),(1766,981870487519322139),(1768,102816350814342),(1769,12987070831177367224352),(1778,8264929562378313613462),(1785,1661890389269143584),(1786,986406526565703814),(1794,968370137823658123),(1801,1008927825250754704),(1818,128106930692230),(1820,13577312604388730609711),(1823,309519165923708233881460408337),(1824,85771571175457),(1826,1080943082922844193),(1827,309508888504624925452580159505),(1837,14228807829),(1841,15348200029416728420384),(1845,69291121041790809157195973726378098714),(1849,12765561280206010277919),(1850,27808651527885493341773846),(1854,309517351501898090115840081937),(1869,1441214007528095791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0dd810301a9 0x10b40fc8699189a 0x23c054879d10a2 0x1e4c244848b0116) (w 0x20cc43283c11286 0x164a06ac13d10c2 0x1234616818f10ea 0x13c43be80d505aa)) (q (w 0x215206ac02301fa 0xafc13d850f0002 0x24430c86370cee 0x3f406a801b126e) (w 0x216416a85ce8003 0x1df4406880f1026 0x3f427880230002 0x35618282548003))) (q (q (w 0x39c21a84870422 0x13c27880fd0002 0x2122000c0e300b6 0x1344401883107ce) (w 0x2a7c0cb404f905a 0x284454e86ca81fb 0x115a0ddc55b0946 0x4dc36081070ae6)) (q (w 0x134225892b01fa 0x10b4047832903f6 0x3f616a8aac809b 0x22c62680710e3d) (w 0x2aac52f819511b2 0x125402681bb01fa 0xb540fb85390932 0x1f14011877d106a)))) (q (q (q (w 0x20a426888031062 0x13c4417882d0f0e 0x38c0008815009e 0x1a34424400180b6) (w 0x8c0688841153e 0x63c2d785b301ce 0x440288390f8e 0x6c54f868c809b)) (q (w 0x63c0e688410ace 0x20e414988050f8e 0x99406d81e8809f 0x22ac0348691011e) (w 0x124431f8a9f14be 0x1df442082d50dc2 0x2014011842d0f16 0x13c41e8293104e))) (q (q (w 0x134278883b0f32 0x43e388390612 0x1362a485aa8003 0x63c3a2895300f5) (w 0x16e25a85af009f 0xb3449f81690aa9 0x1ee4e18cca80d3 0x1ec3a289530689)) (q (w 0x63c03489390e06 0x32dc11085af0122 0x1a62b3801b0ac6 0xf9449f89390e05) (w 0x146c6658557035e 0x16bc65b822100d2 0x16c2b385630036 0x159c00d8091195e))))) (q (q (q (q (w 0xfdc22d8a4080b7 0x1ee230824680d3 0x1ee43d786d70195 0x103c15686650236) (w 0x9b410180750e46 0x13c49c89790e06 0x32dc42d822105aa 0x1a42b185a90b5e)) (q (w 0x159c00d809100f6 0x16e000805b195e 0x38e42182e710b5 0x13a02dc05b1031) (w 0x118415640fd896a 0xf0460d804f026e 0x194c1ef416981fa 0xab41bd8744835f))) (q (q (w 0xa9c0f641bb81fa 0xb34140827d0b16 0xecc33b8107023e 0x2ee41e6818b1606) (w 0xa1c1af8057071e 0x4b409a89530906 0x210c234818f024e 0x105402183c10b5e)) (q (w 0xa1c1478a7c80af 0xe2432383b1095a 0x6543c9861510e2 0x167c626841500ae) (w 0xcec23089ef026e 0x3f40b481bb0626 0x16e41fb87251cb6 0x1e4442184690b82)))) (q (q (q (w 0x15ac65b8d910782 0x15e2d782f10cca 0x103c60d8461026d 0xeaa08fc3c1090e) (w 0xcec2958a7d0b42 0x47c62f812d855a 0xb5429c804f0f36 0x1e44421805710b6)) (q (w 0x15ac65b8d910782 0x16a42d782f10cca 0x306c49f8ae2809f 0x62a02bc487096a) (w 0x7840a8806b027e 0x181403683f71cb6 0x364402b8269001e 0x16bc17886650ad6))) (q (q (w 0x1d14243812c801f 0x14e46d68c5f0f36 0x1c0c007885b05aa 0x32dc027807f010a) (w 0x63c17886650ad6 0x210c00085a9195e 0x36441e085af0f22 0xe241b6400f80b6)) (q (w 0x2ee43388c1b0272 0x1cc3518195115e 0x21ec43888831256 0x6c04882770762) (w 0x16bc6c88791001e 0x402d8caf08d2 0xdfa007c9231032 0xd3c27a404f89de)))))) (q (q (q (q (q (w 0x80c38683b504d2 0x279408d85bd0582 0xe840b284b70806 0x208c1fa405b87fe) (w 0x2bb450184870896 0x40c020406b87fe 0x1b62b584f100d6 0x214379805b024e)) (q (w 0xffc0b281e700fe 0x1f440d885b301ce 0x16e2b3818f0f9a 0x79c04784f900d9) (w 0x1e4442b85b50782 0xffc0b2842d0ace 0x47e15582e480db 0x4b625b856b09e2))) (q (q (w 0x1dc03583c10e91 0x265414d810302a2 0xb94146812707fe 0x16ec411406b89e2) (w 0x13c4422806b00ef 0x594036812d0ad6 0x4007805b0ace 0x95456189ee80d7)) (q (w 0x159c2cb856b00ae 0x167c09386d480af 0x12942ac8481051a 0xc6c1c6835c80db) (w 0x23c09a819109f2 0x245452f408b8116 0xfb40458aad0866 0x121c24a849900da)))) (q (q (q (w 0x13c442a853918be 0x15c6b982d50ad6 0xf0442187910c7a 0x1ac0738bb50b66) (w 0x4007856700b6 0x16e15584b680af 0x14dc5e089bf1481 0x1ae26b85c50896)) (q (w 0x1ac243807707e9 0x185443889070d32 0x1f5402d8127032a 0x21141bf84a50b3e) (w 0xf0c379856309e2 0x5940f385b90fa2 0x2443e6829307fe 0x165c205818c80d7))) (q (q (w 0xc84386407787fe 0x40c08d85bd0be6 0x121425b89e506be 0x362a045c3ff031e) (w 0xa3415b82bb05aa 0x1dc2b184f1094a 0xd7c669408f87fe 0x1124259832112fe)) (q (w 0x3b420c8135847a 0x19dc047839102a2 0x65430a86190c8e 0xe840f3808b024e) (w 0x1ac04883ff02ca 0x4de278877c811f 0x3ea07ec56301fa 0x167c4bc8ae104e2))))) (q (q (q (q (w 0x301442a85590442 0x1e4442184870ac6 0x2ab209cc2d50b66 0xd7c0938795086e) (w 0xeec09c847f0902 0xb54048863d077e 0xc9c08584388273 0x1a1c35180e309f2)) (q (w 0x25e413880fb153a 0x210c2b188550442 0x18f41df83bb0f22 0x38e16a85b30122) (w 0xfb40718aab0329 0x3f46b982d50272 0x16cc31e83c1176a 0x23c073806b0122))) (q (q (w 0x400780570036 0x16c60282e480af 0x8842b1880c80b7 0x1f0430a86470572) (w 0xdcc342829e80d7 0x12cc03a897f0196 0x11240648163004e 0x654081807f132a)) (q (w 0x1be4391806b0326 0xb5402d81270a8e 0x159c03b801b1026 0xffc1d087c1031e) (w 0x23a44838d7a80b7 0x121c0cb87810c2a 0x12dc03081030236 0x1860c78127175e)))) (q (q (q (w 0xa3400d84ef05c9 0x191c32982b719aa 0x1840ca861510e2 0x1f0440982d5101e) (w 0xda4474880c80c3 0x4b408d801b0f02 0x201c0938baf096e 0x1dc40981650f82)) (q (w 0x121c4be85c880d7 0x1294036859f051a 0xffc278860b108a 0x165203ac0771026) (w 0x40c14684450b76 0x17b43228193056e 0x6c66a82590ca6 0x18403580750ad6))) (q (q (w 0x203c03b881305aa 0x63c1ff816500b6 0x15c40582930f82 0x1e64007c001001e) (w 0x16e03b829280af 0x191c15c82210f6d 0x22c09381950c2a 0x63c38e880502ca)) (q (w 0x6c02d884105aa 0x402b88390ace 0x20e4149800f0f8e 0x167c1d5405b801e) (w 0x15ac2788397108a 0x1f1c03b884105aa 0x22c16f8cd480c3 0xb54030801b0e3a))))))) (q (q (q (q (q (q (w 0x63c0b280771082 0xa4c41e88050f8e 0x3c02b883900b6 0x374c26840018002) (w 0x3bc252400f89b6 0x27341f540578062 0x2f7c42d405b89ca 0x1ae13c80f080c3)) (q (w 0x15ec13c808715d5 0x14e424e8a2c80eb 0x129c5ed803a811f 0x6a01dc34b0f46) (w 0x95c05a40e3841e 0x296052801a816b 0x6a04fc09f0035 0x95c3b940ef89de))) (q (q (w 0x3ee12b87b881e3 0x6a07ecbd10035 0x327c00d410b916a 0x4fe12b8a8a8273) (w 0x24f20b1c2571275 0x95c23e416984ae 0x64612b894a831f 0x6a0cbc2570e55)) (q (w 0x247c00d41b19c0a 0x7a66f2801a8377 0x2ea0f6c25713f1 0x95c05940bb84ae) (w 0x7de12b82288167 0x13b20fcc4070035 0x1db400d41fb84ae 0x83e112801a8417)))) (q (q (q (w 0x6a108c2570469 0x1a2c00d422598d2 0x8be5f9801a8453 0x6a11ac6af0035) (w 0x2c400d424184d2 0x2ae055801a8163 0x6a12cc2dd0035 0x71c00d414b8296)) (q (w 0x50e12b8142838f 0x6a0ebc1d70035 0x2f1400d40a98152 0x13e027801a84af) (w 0x6a133c2f10035 0x4c01c401b825a 0x4b604380e88073 0x34606880770045))) (q (q (w 0x2e41f487710405 0x7760ee83e284d3 0x6b406683e3036d 0x138c18b873c84df) (w 0xe4a13cc45f0706 0x131213dc1ad0982 0x9f60ec87b1079e 0x390213dc27b0199)) (q (w 0xf8c06642818efe 0xa3e28f82a4850f 0xfa412380690405 0x13619c804c80d3) (w 0x1c52101c31d09c1 0xc5410a424786a2 0x8541358442842b 0xdbc220421587d2))))) (q (q (q (q (w 0x16aa10ac2150626 0x196c29b88d90a02 0x273a135ccd509be 0x238444b84870a6e) (w 0x75a135c26b059a 0x9ac3ad41d78292 0xa463ab87610ed6 0x204c38588331521)) (q (w 0xa7e3b78d830ede 0xa8638581cf0e59 0x178402d83990ba9 0x1dc0e642a7897e) (w 0xab64528038839b 0x73e38281cf0e4d 0x27c215dc0131031 0x80a089c1130802))) (q (q (w 0x80e22f80b906a6 0x44c40c42c19032 0x26443b8a928227 0x3cc07842c3822a) (w 0x3ce08c88b9073e 0xb760878299073d 0x18043c689c50e81 0x1e34087825285bf)) (q (w 0xd1a129c1ad1b86 0xae2173c6b70392 0x64422242f18d3e 0x85420086648323) (w 0x5c02388190b5e 0xda442d42158ad2 0x32dc2d785d08607 0x11dc6b38215060b)))) (q (q (q (w 0x5c02380ed0ad2 0x282c11c84da81db 0x414038858d098e 0x191446c887914c2) (w 0x226c329865b10e2 0x1c941c2808d0112 0x20e441688851992 0x88413487911086)) (q (w 0x32dc40c85af04ee 0x32bc23b85691b22 0x1c660f80ed1ace 0x11dc6b383051b21) (w 0x1dc2038c0710ad2 0xa6c3324089884e 0x3b60238017128a 0x8e6038856909e2))) (q (q (w 0x192404d88d900a9 0x1acc225843b06e2 0x224018828d02e2 0x13c423b837f0fc6) (w 0x15a4038858f0ef6 0x9cc0ff4055808e 0x13fc4bb825b0a7a 0x39cc47886b284b7)) (q (w 0x1f743de80db01b2 0x38432386b281b3 0x3640c98e750c2a 0x3663ee823f0f7a) (w 0x135c50883630821 0x236436084711412 0x18d431c88831262 0xb6c16c80d904b6)))))) (q (q (q (q (q (w 0x1fb429c848d0332 0x163c3bd804300aa 0x8fc3ee85b301ce 0x1f943f381730fbe) (w 0x1ef43bc87e10fd2 0x1c411c8477008e 0x26c2c240558ad2 0x112c21d8371036a)) (q (w 0xdfc044803102e2 0x1ddc3e884f108ee 0x1f342d980e70b1e 0x14344b140d9808e) (w 0x38613b847b0a12 0x241c139c2a509ad 0x1b0c1e483c711b2 0xa6e2ba8a730d92))) (q (q (w 0x23b418580db08e1 0x234265853d10e2 0x1b6c5a58272811b 0x23415f40db8d32) (w 0x14540ff80db1106 0xb8414d85090a2e 0x14e4246809705c6 0x1f1413b80d90faa)) (q (w 0x1f3c3e887cd0f8e 0x23623b87750f92 0x20ec38283cb0369 0x1fc66440d988ee) (w 0xee41e583b70dfa 0x3641108477036a 0x341438140d988ee 0x195c06c882d10aa)))) (q (q (q (w 0x112c21d83710136 0xc414c81f302e2 0xdfc3f180891122 0x8e404684f1008e) (w 0x15413b856900e2 0x23b41b540d988ee 0x194c2be83c9078e 0xb545158043027a)) (q (w 0x1a5c699882f163a 0x39ca06dc83b10c2 0x12b4498848907e2 0x1a9c0c983c90c2a) (w 0x17a4396855f020a 0x96c29d85090412 0x1e7402180e108f6 0x10e13b822110a2))) (q (q (w 0xb44021888316ed 0x360c41a8b51059e 0x10e23b822104ee 0xb5427d857d1051) (w 0x11c294804306d2 0x10e2c7847704ee 0xcb402188430605 0x18cc2c780db0442)) (q (w 0x11dc1d1827701b2 0x8e402a808d008e 0x26a021c56900e2 0xc40b8843b06e2) (w 0x26e023837f0112 0x26c43282d505e1 0x341406987070cd6 0x21744188473176a))))) (q (q (q (q (w 0x15404680431aa6 0x13c402384770472 0x6d2021c0710ad2 0x5c404d844b111a) (w 0xa640f980171122 0xdfc3f180890062 0x1da41b482770ede 0x1d5c3b587610ece)) (q (w 0x1c402187550ec6 0x11dc2b4804709e2 0x1cdc24387328087 0x1b9c36d808f15aa) (w 0x16543f6859f19c2 0x251420284eb06ae 0x11c00b877b0532 0x2cdc5ea825480ab))) (q (q (w 0xa64202835680e3 0x7d40f98542811b 0x165c0238017011a 0x23e294878c811b) (w 0x34e02182150581 0x11c00b81131949 0x2c7442d40d98086 0x36e43886530b5e)) (q (w 0xf644f881031b0d 0x1cc42988a450846 0x11dc22f89350e7a 0x359c13b80db1032) (w 0x10c23b8caf01b2 0xf4a069cd9101a6 0xdfc3908031132e 0x2342cb838709e2)))) (q (q (q (w 0x13c406980ec8063 0x78c0cc40d98ad2 0x1aac3c7848707ba 0x8fc29c863308be) (w 0x1fa43f381730fda 0x34c01884770f7a 0x36e06c85690086 0x2d4432a8a9b1b15)) (q (w 0x78c075809719aa 0x14c424383dd0b3e 0x117c35580510f1e 0xc4319847704ee) (w 0x3642b4804301a6 0x167c52b40e181b6 0x14c424387490db6 0x1443c781a10c8a))) (q (q (w 0x117c35587070572 0x21945da8d0505aa 0x354c42e84731062 0x36406d80e10fa2) (w 0x10c069803108ee 0x36660f80d38ad2 0x14241068c0919b1 0x223c10b83430032)) (q (w 0xb54015879b12f2 0x364018876f082e 0x1dac3b482770442 0x10c06987550eae) (w 0x224200cc4770ad2 0x62021c08d0112 0x159400c827b13f6 0x222c225804a8033)))))))) (q (q (q (q (q (q (q (w 0xe7c0508aa710f6 0x9dc08c80f301e2 0x364440c88390fca 0x11c00c84770b5e) (w 0x29dc04d8c6e8097 0x5a408c8bf5144e 0x11c00c84770086 0x49c5b887368087)) (q (w 0x2fd437a8a270392 0x39c03584250232 0x1fb402a85b30fba 0x1fa43f387df0fca) (w 0x11c00c84770f7a 0x12c2b484f10086 0x2fc246809680ab 0x5c07388b90f8a))) (q (q (w 0x1f543bb85b3014e 0x6423b87cd0f8e 0x15a42788043008e 0x194c678406b8096) (w 0x2fc14682b70c8a 0x22e41cf8127028a 0x6405380550232 0x13c4021806b011e)) (q (w 0x11dc02385690096 0xb541f0873e8113 0x207c6b988150b66 0x5c04480e7176a) (w 0x11c23b806b011e 0x12c2b484f10086 0x12c02382dd00aa 0x10e2b2801908ee)))) (q (q (q (w 0x206422f81190321 0x10c00c8477008e 0xe7c2c883d28097 0x117c08c805113e2) (w 0x127c0014051808e 0x223c3a283430716 0x9dc015879b115a 0x14e416a822104fa)) (q (w 0x16cc6b987cd0fca 0x144073881f176a 0x11dc02585690062 0xae2b280430032) (w 0x94c3d580ad0409 0x5bc630861b03aa 0x6b46e1834705ce 0x6b413e82808087))) (q (q (w 0x14615d802a8097 0x1560158ba10071 0x7bc0f98057055d 0x12c00b892903ea) (w 0xc402a81ad1b86 0x64021856900a2 0x307a00cc5650056 0xae6b380190002)) (q (w 0x79a018c01901a1 0x8ac3ee804387fe 0x18f407380310fda 0x1f643ef84d5177a) (w 0x21243de87e90eae 0xff2025c02b0032 0x28ac32d875f11b2 0xa443b78d63163a))))) (q (q (q (q (w 0x1dac3b083c104ee 0x12c00087550eb6 0x12e00c88490056 0x1f6411f861f0fb9) (w 0x8c3be40518032 0x642d980e700ee 0x137402040558fca 0x41ff801b02a2)) (q (w 0x141c363401b8032 0x6c3ee848d03d6 0x1fb40cf85b301ce 0x13543f284f100aa) (w 0x1fa43ec87df0fce 0x6402580010f7a 0x2114011401b8056 0x165c0778d630efa))) (q (q (w 0xffc278806c80ab 0x121c2f58d6305aa 0x1dbc20b82d518be 0x1dac3b0876900aa) (w 0x6c3aa87570eb6 0x6e01580190096 0x18f4028804301cd 0x1f7c3f384d5177a)) (q (w 0x12c00087e90fb2 0x10e00d802b0032 0x1da41b482910edd 0x1d8c3ab876b0ec2) (w 0xac00d80430eaa 0xec200dc0190096 0x4a449582c701f2 0x2cfa015c21317ce)))) (q (q (q (w 0x22e403f802b022e 0x20b44b8836501ea 0x8d2015c119132a 0x10e08c85a91bea) (w 0x16bc65b802b0f99 0x22e404f86091246 0x2584021897101ea 0x644248d67132a)) (q (w 0x90c00d811904ce 0x1ebc02189708057 0x10e00c82670232 0x6c015845d0486) (w 0x90c05880428057 0xd52015c01b0056 0x52412f8c4d127e 0xbe409388830896))) (q (q (w 0x22e41d88207088e 0x248c3e687af0066 0x6405980f101f6 0x12e13b85af0232) (w 0x15600c82630f81 0x306c1f6886f0f81 0x112c47688d9088a 0x335447e86530cb6)) (q (w 0x9dc00c895903c6 0xac0258d6680af 0x21ea015c2430036 0x3642025cbfd19be) (w 0xa72015c7990056 0xd43f38bdf0642 0x1f7407188490152 0x52437a8bf511c2)))))) (q (q (q (q (q (w 0x72412c817b02f2 0x3f40d488b90fb2 0xd608c801902ca 0xac03b8849033d) (w 0x23b468c406b8032 0x265460d83ed0d32 0x1ac3ee8a931a82 0x3f445c80350e6e)) (q (w 0x1ef400d811902ca 0xac00c84d50fb2 0x4da01ac7e50526 0x3bc020406b9092) (w 0x4ac0d8406d87fe 0x4644ca891907da 0x212409383368113 0x1a644768089045e))) (q (q (w 0x1f543e2848d1836 0x23608680190f82 0x23640448c1b1005 0x2fc4ac8a5f0d22) (w 0x6448c81b104b2 0xb544b640898232 0x26e40548127051a 0x1ac0468089045e)) (q (w 0x64086806d0046 0x6c0158119006a 0x12d423c81e88113 0x3dc03882ab0efa) (w 0x165c02784f10a86 0x75c381408d9092 0xf045828b591b56 0x35cc3e6880b0a72)))) (q (q (q (w 0xd400c85b3103e 0xac044808d01ce 0x317a047c8490036 0x1f3440582d5091a) (w 0x16cc40f8d73102a 0xd400c8849011e 0xac044808d01ce 0x293462640358036)) (q (w 0x112c09382b1055e 0x12dc3f689951346 0x11a403b83ff135a 0x643ec87bd0232) (w 0x78c0df86d08113 0x1bd40e487370dd6 0x1a6c31d85ef00ea 0x1fb42468c1b0d46))) (q (q (w 0x1f7406287e70062 0x1ef43ec87e50112 0xac01a80190036 0x78c24388fc8063) (w 0x112c0a484f114d6 0x26b425b80410192 0xe8408c807707fe 0x3446bf40898032)) (q (w 0x200c5158812811b 0x20b2047c0190f82 0x21ec07486a300c2 0x1824179808f010e) (w 0x2240468057058e 0x6c08c803104ee 0xc600c80350056 0x6412e40578836))))) (q (q (q (q (w 0x113c218804880c3 0x150446c8c4d161e 0x2c7449584df0cb6 0xda451583b105aa) (w 0x16cc6b987cd1086 0x9dc03083c104d6 0xac01880e700ae 0x24c0d54031806a)) (q (w 0x1f6406287bc806b 0x21d41ad40498032 0xfe430482c70e92 0x1ac1b2886505aa) (w 0x46403680231062 0x1f443f48bb5101e 0x217400c802b0036 0x29aa02bc0311092))) (q (q (w 0x9b44c5802713c2 0x11244ca89930192 0x15c3f483ff0112 0xe84018801b0232) (w 0x28aa013c0190056 0x1fa400c860919be 0x18602b80310fa2 0x297c4ca869115b1)) (q (w 0x1d2445c81331526 0x123403082c717fa 0xb5408c845d1062 0x15c00d808d10ca) (w 0x1fa43e880190056 0x13c402040578062 0x46402b83ff004e 0xd2013c01b0056)))) (q (q (q (w 0x9c5da403582b6 0xa4c41c40278062 0xb1c29f4031804e 0xe5c6598a3f0e82) (w 0x1ac42088491076 0x15e41e8023104e 0xc402b811900d9 0x6c00c87df0f8e)) (q (w 0x2a4a018c02b004e 0xabc1cf89a307fe 0x22e409382b7051a 0x1d437f82c717fa) (w 0x2c7432988830c8a 0x234059884105aa 0x6c00c88050f8e 0xc413b88390056))) (q (q (w 0x46401387df107a 0x6c41c85b301ce 0x22c42ce401b804e 0x111c1fb83350692) (w 0x9e22f89f10a3a 0x6844a9893f1559 0xae00d87e50ece 0x202c01580df0e05)) (q (w 0x40c2d787670fca 0x6c00c8267004e 0x39cc49f8874804f 0x16745228487097e) (w 0xfb41fd819d0692 0x27c428e8971088e 0x1f9400d845f0032 0x1c0a018c82d0f9a))))))) (q (q (q (q (q (q (w 0x21541b2802b152a 0xc408180451092 0x1d9c405882d110a 0x6413380270b5e) (w 0x7746de40278036 0x364401388188057 0x139418c80e4804f 0x12ac0a4805b0a42)) (q (w 0x56c332403183b2 0x42c1148115021e 0xf1433c8a80808b 0x24fc38180f514be) (w 0x46432f810b13e2 0x202c40c845f0086 0x6400d85af0fca 0x1b2013cd91004e))) (q (q (w 0x10fa021c0ef023e 0x10c14940578952 0x6bc6d5405b804e 0x1f9401581dd10e2) (w 0x2f2015c7670f9a 0x12ac47085ab059a 0x6cc5ac874510b6 0x1c0c1418085078a)) (q (w 0x10c42488550056 0x1d9c3f287cd1016 0x6c013801900b6 0x16e0218bb48057) (w 0x6f2015c0270056 0x142030c6ab0046 0x1f6437a87e7010a 0x19ca028c0190eae)))) (q (q (q (w 0x1bcc3e78283010a 0x643aa87c10f8a 0x1be45ac880c80d7 0x1c1443a826480db) (w 0x21616a86ed0dfa 0x2c743b4812f0ca5 0x1b4042828316b2 0xed41f6805100d6)) (q (w 0x1df4522827f053e 0x6422f802300c2 0x9c00d884909e2 0xe1c44840518056) (w 0x1b6028829280d7 0x117c03080ff0439 0x11cc5da8831101e 0x2124036876b10ba))) (q (q (w 0xac01380190036 0x13c403581b880db 0x215c3e680511092 0x9c00d802b00da) (w 0x11471f87028057 0x35cc3f287cd1016 0x39c40f80570b66 0x212400c80430736)) (q (w 0x9c00d805b01de 0x45412b40438056 0x14671f8248808b 0x10fc03589410309) (w 0x2124278804f070e 0x31c45e81c4809f 0x76c029805f17b6 0x199202dc0a50452))))) (q (q (q (q (w 0x8940228bf50526 0x1532022c1d90cbe 0x2fd202fc0190602 0x8c46b9406b845e) (w 0x1ac40a881f1b56 0x1914476890700be 0x8a417d86530caa 0x13c2a681e302d6)) (q (w 0x640158043008a 0x17e00d80271092 0x18a407380610de5 0x1cd43ea8dc70b66) (w 0x1f443e087cd0f9e 0x16a035c0190a9a 0x22fc19a405b8482 0x8c08c8a45088e))) (q (q (w 0x1445da406d88be 0x207c6b985b31016 0x1c02d806d01ce 0x64027806b0a9a) (w 0x10c424802b008a 0x202a02dc01b004e 0x35cc08585b300a2 0x43c24d80e7103e)) (q (w 0x1ac02d805f02ca 0x64022804f0a9a 0x9c42480430056 0x4bc5bb40278036) (w 0xee41fb84590e06 0xdc22f8a45076a 0x206449187670fca 0x6400d85af1b22)))) (q (q (q (w 0x78c54d402b804e 0x6540a884870c2a 0x1fb426e859f148a 0x22c0c683b50842) (w 0xffc2d48077135a 0x1f942d980e708be 0x1ef43ab87d9177a 0xf140bf40438032)) (q (w 0x1d543e087cd0de6 0x13e01380190fa2 0x39c16685b30fd5 0x12ac00c807711c2) (w 0xed4522405183ba 0x17e22f83ff00b7 0x183c32984371441 0x1ae2d982d5163a))) (q (q (w 0x1ac6b1805110b5 0x16cc4058703078a 0x13c02f80e7176a 0x12ac0ee8cdf174a) (w 0x64013802b0086 0x59c045406b8036 0x117c2d4870d1046 0xee407383bd0706)) (q (w 0x1f3402783e70b66 0x10c3e887550f82 0x6c00c80270056 0x335443986d8810b) (w 0x1dc4d681e30206 0x36f2044c01908be 0x36ac2d982d3099a 0x2192044c08901ce)))))) (q (q (q (q (q (w 0x353403b8615060e 0xb5c3a48bb51762 0x9c00d801910be 0x224042806b0056) (w 0x6c013802b0086 0x358a035c08500d6 0xac035800500be 0x1d5a015c01b0032)) (q (w 0x1ae00c87bd065e 0x18dc03080750de9 0x16bc2d9861901ce 0x1fa43ec87e500d6) (w 0xac01380190036 0x9dc048817c80ef 0x16bc6c88923110a 0x39a042c0270032))) (q (q (w 0x1f3402785b300c2 0x1dc015801b0032 0x42404888ce809f 0x9dc39282d31016) (w 0x39c5da8dab0b66 0x6c00c806103ba 0x1dc042804f004e 0x20441bc40898056)) (q (w 0xddc42d408d8032 0x23407488850e06 0x117c011827f04aa 0x1dc042804f0036) (w 0x2245d28cdf0056 0x151a046c019004e 0x12fc38185d3059a 0x6e42d9813d0b2e)))) (q (q (q (w 0x4ea047c0e7102a 0x203c42b886505aa 0x8c13f808d04aa 0x13c00c801b08be) (w 0x337c0158077010a 0xf5a046c0270112 0x13c044808d011e 0xac013801b010a)) (q (w 0x2e94074404f80ee 0x9dc011806104fe 0x1d6c3b58d630b5e 0xac03b804f0ece) (w 0xae01380190036 0xbe44b880330f5d 0x13e00c81190166 0xa344d2835710b5))) (q (q (w 0x6a432282b705fa 0x194c32a88151b9a 0x199466a8b690126 0x16cc3f287cd127e) (w 0x39c40c8bb51b56 0x7746d781971b66 0x6c015802703b6 0x1bd435288a080ef)) (q (w 0x1fa43ec87e5010b 0x4b2044ccdf0032 0x1f043e686f3078a 0x764549408d8032) (w 0x8c0368c0109c6 0x117c08c89ad088e 0x642d785b301ce 0x13e027881880db))))) (q (q (q (q (w 0x23e22f89b309c5 0x30c191836103f9 0x17ec33e83a9174e 0x86c10f892b12aa) (w 0x24e449286530cb2 0x24e1e2808719aa 0xb3416a82a710b5 0x13c04780e70126)) (q (w 0x5bc0ec8031105a 0x9c66f808d0112 0x1b440580770e06 0x23600c801b0056) (w 0x8466c82171815 0x255433e8ba7067a 0x249432986591256 0x337c046893f19aa))) (q (q (w 0x1dc38180870112 0x6c015806d1016 0x1b442b80270032 0x78a00dc02b0036) (w 0x138a010c2cd11c2 0x9e0ed80b70dba 0x118c23286dd02e9 0x1243f34027804e)) (q (w 0x27ec00d402b8fba 0x1de15d801a8093 0x6c0d682870091 0x1240db801a8093) (w 0x7240e982de8093 0x148c1a3816f0a66 0x22630081ad1b5e 0x2362cc85bb0ccd)))) (q (q (q (w 0x23e17e82ab0b29 0x6a402c819702d5 0x234047810b034a 0xf8c013801300ee) (w 0x6c0d680490112 0xa2c231845880b3 0x39143f4408d8302 0x3a6c55082a08127)) (q (w 0x23c166859f1742 0x294453b8183090e 0x1d1c4c08201028a 0x197c08080390026) (w 0x1dc02284c5187e 0x16401881ad0126 0x6c02480890032 0xb5429c84ba8073))) (q (q (w 0xac15682a1039e 0xee400984f1061a 0x1dc0228cdf098a 0x6401881ad0126) (w 0x16400d80490112 0xb544b588ba811f 0x2ec0e8828d0542 0x26040d281a9024e)) (q (w 0xe466f8747022a 0x4c03b808f008a 0x22402c8031048e 0x6c00c81ad0092) (w 0x39040e187168063 0x6c02c80310073 0x600c80008037 0x12fc018c51b0c99))))))))) (q (q (q (q (q (q (q (q (w 0x6452283bd1366 0x6a022c45f0036 0x137409a40499976 0x1661ff81510ef6) (w 0x1cdc4ae85630fcd 0x1864323867700b2 0x22c09381950c2a 0xe845de87d90f7a)) (q (w 0x16bc0e687ed02ca 0x124000801b0fca 0x114c14740598032 0x135c0a683bb077e) (w 0x8ac32389070d32 0x185443880c5091a 0x164035823f0fba 0x15c42d781cd0fda))) (q (q (w 0x1f643f087bd0036 0x1f9438b8bbd0fbe 0xa4c00c80490002 0xc2000c0010fca) (w 0xebc23683bd0952 0x117c00d801907ee 0xc401b805a8063 0xc63f2845f0032)) (q (w 0x87402cc56310a9 0x244018882d110a 0x6c00c89230b5e 0x2aac36c405b88be) (w 0x78c4d681030086 0x93c3a580450046 0x6c22f805b039a 0x8e00080190092)))) (q (q (q (w 0x2e1c6b940439032 0x10c0ee80510e06 0x5dc43886530f9a 0x16cc3f2880b0e4a) (w 0x39c02480190002 0x88402c40518046 0x1446d580210d7e 0x1f94021801b006e)) (q (w 0x42d987250f9a 0x8601180e70092 0x13419c84f101a9 0x8c02180210c66) (w 0x6a000c01b0002 0x1a7c15a40218ac6 0x1da41728221051a 0xb54024802109e2))) (q (q (w 0x1d9c2d781cd0ede 0x1d5c3aa801b0032 0x114c32040218002 0xb5417789670047) (w 0x8843448ce701ba 0x1a7c2b18769073a 0xb54010875f1546 0x1d842d781cd0ede)) (q (w 0x643ad87570eaa 0x4024870f0ece 0x167c1ed40218036 0xb540ef85bf137e) (w 0xef4022801f179a 0x93c3a5803b0ede 0x8422f8c1f039a 0x1d5c3aa801b0032))))) (q (q (q (q (w 0x60008d630002 0x27ea00fc35906cd 0x40d680cd0696 0x46407840018036) (w 0x412180190286 0x52402740218092 0x8408a80fb0356 0x400c80490286)) (q (w 0x23645d9885a8043 0xfa42dd8a5f160e 0x22e422384790896 0x1ebc07d80331346) (w 0x24fc3a2883901e2 0x13c08c80b30fca 0x6c00c88190b5e 0x8600080490042))) (q (q (w 0x20642d78031009d 0xaec02480010042 0xc65718bb28043 0x1bcc1b2848d1205) (w 0xde3e287cf0faa 0x210437f8e7d1075 0x362c1ca403b900a 0x10e3a688351066)) (q (w 0x10608c83ff0081 0x6c60287e50526 0xac022c0010042 0xae00d85630092) (w 0x1ff2026c4b50ef9 0x1c0a027c877138a 0x13c0268d731c8e 0x1364058041128a)))) (q (q (q (w 0x146c2c085570311 0x10fc3f1831f0d0a 0xc2028c24d0e46 0x1c0c0288d73061e) (w 0x1346d5893f1272 0x1f3440588390442 0x104073881f0b66 0x158c00c8cbb180a)) (q (w 0x4044801b0042 0xb1c01b40318056 0xc40448563039a 0x1f1c010801b0002) (w 0x13662880190f82 0x2242028c07106fd 0x165c03e8c050da6 0x6c0108019039a))) (q (q (w 0x136026804880b3 0x640e68c0500a1 0x8a028c0210036 0xae41f7857d01ba) (w 0x1c6c34f82750d12 0x200c40680550df2 0x1441d282d50112 0x158c01880490286)) (q (w 0x6400d80210002 0x22e2011c02b009a 0x1a24093828d0176 0x1bf41b2869f0346) (w 0xb5408c89390e0a 0x20bc599870480ab 0x8c02ac0550442 0xac0448563074a)))))) (q (q (q (q (q (w 0x640a18051009a 0x12400082c70062 0x158c163803b0036 0x13401580890036) (w 0x64024814300a2 0x1c0a011c0310002 0xb544058939009e 0x207c6b985b30442)) (q (w 0x6c2b1802301ce 0x144026802b0112 0x400c80490286 0x361406540238062) (w 0x246445c80530077 0xb0c5fe80810e46 0x198404487c1006e 0x158c011803100b2))) (q (q (w 0x8408680190742 0x6c02480010232 0x203434f8b48806f 0x13639d88131006) (w 0x22e402986850075 0x2ff43918919073e 0x13402180550586 0x4641d0810d006e)) (q (w 0x124330802b0112 0x8c01880590032 0x6c01080010ac6 0x202c47f87cc8057) (w 0x207c6b98dab0b66 0x6401580e7102a 0x8c02c801b0ac6 0x1f32011c0490062)))) (q (q (q (w 0xae000802300da 0x11403685a3103d 0x15c02081e30056 0x129c01381ad180a) (w 0x124011816d0ac6 0x8400c801b0002 0x215447f8744804f 0xac036880b105a)) (q (w 0x1242b1801900ca 0x5b401380590042 0x600d80010046 0x8cc0004019845a) (w 0x860b080008037 0x2011c15f0001 0x574000402782a6 0xc60ac80008057))) (q (q (w 0x201bc2bd0001 0x51c000403b829e 0x10e0aa80008083 0x2022c2c50001) (w 0xbb400040498592 0x13e1658000809b 0x2028c2970001 0xa540004053844e)) (q (w 0x15e175800080ab 0x202cc2e90001 0x1694000405b9236 0x1ae336800080cb) (w 0x2036cae90001 0x2c7c00040718962 0x1f6098800080ef 0x2040cbd30001))))) (q (q (q (q (w 0x2d94000408b9636 0x24e6238000811f 0x204bc8670001 0x22dc000409b90d2) (w 0x28609c8000813f 0x2052c7090001 0x63c00040a782c6 0x2b60dd80008153)) (q (w 0x2058c5530001 0x1eb400040b78682 0x2fe25c8000817b 0x2061c4a10001) (w 0x264400040c583da 0x960128000818f 0x203cc0790001 0x149c00040a38146))) (q (q (w 0x32e0fc80008193 0x2066c99f0001 0x5400040d383f6 0x3561058000802b) (w 0x206cc20f0001 0x144400040db8c4e 0x37e306800081bb 0x2067c0cf0001)) (q (w 0x1aec00040e18856 0xf601e800081cb 0x2073c2110001 0x27400040e98c96) (w 0x3ae3088000813b 0x2076c6bd0001 0x2f0c00040ef9146 0x3ce199800081e3)))) (q (q (q (w 0x2055c0ab0001 0xa40004095812a 0x3d66e880008053 0x207bc1230001) (w 0x1aa400040f99226 0x3f60e3800081f7 0x207fc1410001 0x74000406780ce)) (q (w 0x61518000803b 0x13407d84b50a5d 0x41602984fc81f7 0x20642d789b90cc9) (w 0x41402780d50046 0xb34643885a8213 0x1c0a085c04901fe 0x3d4071814b0396))) (q (q (w 0x1d9c3a2810b0042 0x16bc4918cb70fca 0x32c4248109087a 0x426082847700f2) (w 0x1e62085c0e30295 0x3840e241098212 0x38e100824b01c6 0x251404d80d505ea)) (q (w 0x1e4084805100fa 0x27ec42484f1020a 0x1dc40ab41099976 0x107c0c5410d888a) (w 0x4402b80a0821f 0x1c0c08589708023 0x49c0228a910556 0xf041b280ff00ae))))))) (q (q (q (q (q (q (w 0x32dc3b3882d1996 0x32c42485af1246 0x4640c8011020a 0x17dc476858908dd) (w 0x317c60d82f70d32 0x216c3f28365091a 0x16bc4918cb7105a 0x11dc08480cb0022)) (q (w 0xaec3cc8cbb1092 0x25647358e628023 0x26c07b8127059a 0x1941f68105018e) (w 0x42442484f10fc6 0x32c00a83a300a2 0x17c2050c0111976 0x80407e80c701be))) (q (q (w 0x5944dc83ed00a6 0x2740328cc100ce 0x2124278883b0fc6 0x14408480a1104e) (w 0x32ec06580150746 0x22a008c9fb0022 0x16427e405381f6 0x2b407a405980f2)) (q (w 0x36408280f10556 0x13c440c809c8117 0x22e04580ab1092 0x6741da40118022) (w 0x108c1e940a18e26 0x117c38983b50142 0x19341a686f08143 0x2841de8a45062a)))) (q (q (q (w 0x14742ce40a188be 0x712055c45f050a 0x22a41c0805d0552 0x10f401e824b0156) (w 0x12402780550556 0x10f40274055818e 0x28440c40ab807a 0x31c02a80ab015b)) (q (w 0x212423b8011020a 0xf411d40559976 0x8c01086648157 0x8c23b80a08047) (w 0x2ac40c85af1372 0x26a011c0550022 0x77c4e440cb81c6 0x35404e845f00c2))) (q (q (w 0x25ec23b82f50196 0x26c3f1870101ee 0x15442484f10046 0x2062011c1050022) (w 0x3d40a581df04f2 0x15408280270042 0x14421e803d0552 0xf405680230022)) (q (w 0x8c028843d08ee 0x460458cbb0022 0x8e1be801b11b5 0x2d8a02ac1c104c1) (w 0x6c011804904a2 0x3292010c06d0042 0xfa43b8823d0002 0x4405484f300e2))))) (q (q (q (q (w 0x154409088da8003 0x3294005801900ee 0xb342ec40198152 0x40c15580451246) (w 0x64003801b12e2 0x364400880a90002 0xfa41b980b08003 0x46c2d6851d0b7e)) (q (w 0x2a40108ca50016 0x61c41c40198022 0x16fc22589230b5e 0x8e08d85ad0a3a) (w 0x37c49188890f31 0x40c155801b009e 0x640118971194a 0x440008d670152))) (q (q (w 0x16b41e940019b22 0x84652845f1496 0x4405480ab0142 0x35fc60f88190002) (w 0x193452240018022 0x15fc71c83b90a26 0x35fc008401988be 0x14b44df86cc8043)) (q (w 0x1c0c66580570aae 0x359c2d7826d04ea 0x23aa011c0110002 0x49c32980ff1106) (w 0x1260be82ff1996 0x359c04885af0046 0x302011c9230022 0x194c34c801f04e2)))) (q (q (q (w 0x8341118260809f 0x1b6083862f015e 0x2974311820d00a9 0x1a8c32e8a4f04e2) (w 0x41c138806d003e 0x21c40ca87a901ae 0x13c4418091009e 0x7c03983b080ab)) (q (w 0x1c9402a887b0d46 0x1e44421885b1072 0x248c2b18cb70b5e 0x117c092401f9ace) (w 0x8c00f881900f6 0x660f80010022 0xec087401f8ad2 0x8e01f81e1009a))) (q (q (w 0xee42b82770091 0xf1c39284530005 0x38e441c83431ba6 0x14e4464857f0032) (w 0x1a8c365803b10b6 0x199400b882d10f6 0x215c13b80470152 0x40420680228007)) (q (w 0x80c18c806f07a2 0x44054804704d2 0x8e00080170172 0x2b54225859f0a61) (w 0x6441c848d1ba6 0x196c483895511b2 0x216c29c86550cb2 0x8c42b889b10ae)))))) (q (q (q (q (q (w 0xc03f80830e06 0x20b400f8cb71ace 0x2a433280170172 0x402385af0022) (w 0x307c00085651032 0x15c33740018576 0x3e4086800b0b76 0x4645fe88b90126)) (q (w 0x446bf88190152 0x25440f840038002 0x79406480530036 0x7dc08c88b9034a) (w 0x5e0088d7f0002 0x2fd40f289510351 0x5c018802b0082 0xc0fb88190232))) (q (q (w 0x2a02001c0010022 0x12c33d86a31616 0xf0405481191172 0x20646c887e51072) (w 0x400885af1246 0x1f945888838802f 0x25642d789231b22 0xc00b802b0082)) (q (w 0x2fd2001c0010022 0x4408c8a270152 0xc40c8047002f 0x16c446a40198002) (w 0x10c00fcbf50037 0x11c00c80238062 0xe15d80010006 0x6602984b300d1)))) (q (q (q (w 0x28a01dc5630005 0xd402e80f31c26 0x46445c8bf5034a 0xaac078403581a6) (w 0x22a405280630356 0xd606980350702 0x6402c841d00f1 0xfdc0f28e5b0016)) (q (w 0x2644b28381034a 0x34c01a8007022a 0xec00180010022 0x6608c8970800f) (w 0x6ac01682f91031 0x2a400c402d822a 0x206400380010022 0xd4004802c806b))) (q (q (w 0xa003c001000e 0x14b2003c0070aca 0x2600585570d9a 0x2c004828903c9) (w 0x6a419880410006 0xcc157803712a2 0xc45fa802b05f2 0xe00081190086)) (q (w 0x20b43a2823710b5 0x262d78923196e 0x49c00189591ace 0x4003802b0082) (w 0x2fd2001c8190076 0x10c01580310b06 0xb60018001000e 0xc01680470035))))) (q (q (q (q (w 0x400380310086 0x2d40d540038576 0x167461f8a44800f 0x1a00dc45f0c9a) (w 0x34047811103b6 0x1743678018800f 0x22e400381191232 0x6671a801a801b)) (q (w 0x111c00c807b178d 0x22e45fe811908be 0xc40c8007001a 0x2003c0110002) (w 0x1e0038819002e 0x6ac006c3111031 0xc0008007022a 0x7c417a8044800f))) (q (q (w 0x10401881f30402 0x36bc00080070086 0x400181db011a 0x2dc1928080802f) (w 0x1a00cc0430062 0x6a200dc0010046 0x400d8115001a 0x27c440c400d8006)) (q (w 0x340cd8563102e 0x1c01580430006 0x1e12006c0170002 0xc01e800b17ea) (w 0x400380430062 0x23dc24980088037 0x49c02d80b70102 0x6c01580430062)))) (q (q (q (w 0x400380410072 0xaca004c00d002e 0x117c1b280870926 0x20b43a2870310b6) (w 0x16bc40c8923196e 0x5c00d8009022a 0x1c01580410006 0xe008800d0002)) (q (w 0x10c0188047003d 0x600080070006 0x344005811d014d 0x400880ef019e) (w 0x65409380da8007 0x5400880910002 0xcac3ee40078002 0x158c3ed801d07fa))) (q (q (w 0x1c43886990b66 0x543ab87df0fca 0x27ec001800100ce 0x1ac00580dc8013) (w 0x27c10c8261040e 0x194c17d82cd0136 0x1c30c88710c6e 0x4400080150122)) (q (w 0x61c2b1876a8017 0x44000801508a2 0x17ac2258910801b 0x745888187090e) (w 0x44006875d0ac6 0x1d843878001002a 0xc4fd80090016 0x3a426e84088013)))))))) (q (q (q (q (w 0x1f6c37a80610002 0x186431b85b300ea 0x1d5c3f287e9000e 0x242b18011002a) (w 0x774383400b8002 0x194c44d895f19e2 0x36008800710e2 0x14376805f00c1)) (q (w 0x194c4418d6300ea 0x1d9c00880151136 0x3400085630ed6 0x242b180030016) (w 0x152a001c00904de 0x4420b801d1be6 0x13c403e40058002 0x2e44d80108013))) (q (q (w 0x3600080030011 0xfb43ee848d159d 0x54028806505ca 0xc3ef87e709e2) (w 0x24c4000800d00ce 0x5e4fd80070c2a 0x7c440080e5088d 0xb3404d80bf01ce)) (q (w 0x301404b85bb05f6 0x194c0008011019e 0x2c00e800710e2 0x194c0008003002e) (w 0x5e4fd800710e2 0x9c06d401b9746 0x20f41d3800f1ade 0x1a6400680670b86)))) (q (q (q (w 0x194c00d800b002e 0x400a800710e2 0x9c066400b93f6 0x27dc17d8dab059a) (w 0x19c0058c05013a 0x21c43298001001a 0x6c00b89fb000e 0x40028014800f)) (q (w 0x197402782fe800b 0xe74237869311da 0xb941f6875f0bd6 0x1440088c0500ca) (w 0x143b1874f002a 0x1c3c00080670ec2 0x3400387571ac6 0xcfa002c00313f6))) (q (q (w 0x1941728701030a 0x402880cf180a 0x2e0088d7f000f 0x36a006c0050006) (w 0x16ec4d4400f8002 0x19404b809d08f2 0x3c0028021180a 0xe0008003001a)) (q (w 0xce458383d504a9 0x1f72002c0010b2e 0xfb46a0844b1416 0x2f401781270056) (w 0x36c07080e51346 0x3ac08c80ed00d6 0x1f7c00080030026 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1687710),(2,16980517089),(3,132506252402894),(4,16980459634),(5,128657961705678),(6,123159732404288),(8,46),(9,1761313),(10,933966),(12,87421577379873),(14,131955824672880),(16,16108044494),(18,129204562944139),(20,10671480896),(21,14698143899),(23,972895730300936330),(32,10671595675),(33,10671579283),(40,1466482),(51,16912449650),(53,11141300338),(66,510074821684510874763711086639),(68,15033688097),(74,123705729720470),(75,16376414322),(78,124259445424242),(89,118211325616175),(93,97866602373167),(97,138550411755674),(98,1053940179675463727),(99,11409768562),(102,12617728114),(103,1204338),(109,1261682),(112,9597673586),(114,13355769970),(117,118208171434098),(119,139103992914034),(159,1053936882281472047),(182,132506251944093),(196,16979951730),(203,87971601735727),(247,91819019944070),(250,124804368777350),(470,106394327572168925619912816),(632,1917155),(771,1008892086827352125),(957,80273610948672),(1089,3383599),(1132,3514721),(1164,82473171107974),(1196,1135030266030686301),(1234,1032495794575179479080858001434),(1321,124805241299082),(1416,34155733486838174628306976),(1489,1753152),(1538,1974499),(1549,12987016787981905813536),(1647,131951059410991),(1656,96723363809133160428855328),(1727,131957100494895),(1751,87971601719431),(1824,85771571175457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3e00080ef0311 0x5e000802b01b5 0x212006c00d1745 0x4540d481db19be) (w 0x1fa401487e50ef6 0x443ec8563004a 0x6e00080cf00a2 0x6c010400b8016)) (q (w 0x27401580c28037 0x160b68005180a 0x4028800b0036 0xa005c003001a) (w 0x4004400d802e 0x6e278809c8013 0x2692004c00f0011 0x7e3a088270c0e))) (q (q (w 0xbfc4ac86551622 0x36c13b81270082 0x540288011003a 0x7a00ec00100ce) (w 0x196c46c83ad1836 0x1044ac8cf10caa 0x14400880db024e 0x740008067002a)) (q (w 0xc005800d0012 0xba004c0030112 0x13c407280970b76 0x314035804303de) (w 0x14400880eb0232 0x301404e401d8002 0xc2b1801d001a 0x35fa004c0010012)))) (q (q (q (w 0xba006c011001e 0x1ac48c80e508be 0x400881190166 0x1c0c2d986fa801f) (w 0x337c441825f010e 0x6a467881db0ca6 0x1ac04a80bb040e 0x5c007809d14a6)) (q (w 0x4400a8051004a 0x5c00d400f8002 0x4006800f003a 0x36004800b0006) (w 0x14400180070009 0x6a2002c0090002 0x2740fa8a5301c2 0x440128017032e))) (q (q (w 0x4fa003c00100a2 0x31c06681a7048a 0x3902004c0010022 0x2402080191b5e) (w 0x340d68013000e 0xe001800b000a 0x400183a30029 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h91 h92 h95 h97 h111 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4103,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z902 82),Z2103,Z3405⟩,⟨Z307,Z1200,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R Z1632 u28 28) u64 64),(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z713,(R Z1901 u97 97),(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u98 Z2148 98),Z3489⟩,⟨Z335,(R u18 Z1297 18),Z2351,Z3763⟩,⟨Z574,Z1746,Z2707,(R Z3931 u76 76)⟩,⟨Z761,(R u98 Z1950 98),Z2972,Z4018⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4140,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,(R u18 Z1094 18),Z2211,Z3561⟩,⟨Z369,Z1490,Z2374,Z3826⟩,⟨Z643,(R u34 Z1810 34),Z2767,Z3952⟩,⟨Z787,Z2019,Z3177,Z4053⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),(R u124 Z2257 124),Z3632⟩,⟨(R u1 Z426 1),Z1513,(R (R Z2482 u111 111) u128 128),Z3877⟩,⟨Z664,Z1854,Z2805,Z3972⟩,⟨(R (R Z826 u76 76) u96 96),Z2054,Z3321,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R Z2112 u97 97),Z3439⟩,⟨Z314,Z1224,Z2330,Z3726⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R u59 Z2603 59),Z3915⟩,⟨Z721,(R u34 Z1910 34),(R u59 Z2926 59),Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4125,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u98 Z2160 98),Z3498⟩,⟨Z342,(R u92 (R u91 Z1369 91) 92),Z2358,Z3784⟩,⟨Z619,Z1765,(R (R Z2724 u55 55) u61 61),(R Z3936 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1982 u47 47) u55 55),Z2997,Z4023⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4145,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z401,(R (R Z1497 u95 95) u125 125),Z2378,Z3831⟩,⟨Z648,(R u98 Z1826 98),Z2781,Z3957⟩,⟨Z791,Z2028,(R (R Z3200 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R Z272 u2 2),(R u119 Z1174 119),Z2276,Z3641⟩,⟨(R u65 Z440 65),Z1534,(R Z2487 u128 128),(R Z3895 u76 76)⟩,⟨Z668,Z1874,(R u127 (R u119 Z2846 119) 127),Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),Z2058,Z3328,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z966 u84 84) u115 115),(R u34 Z2119 34),Z3458⟩,⟨Z320,Z1254,Z2335,Z3739⟩,⟨Z551,(R u34 (R Z1729 u2 2) 34),(R Z2617 u55 55),(R Z3921 u76 76)⟩,⟨Z735,(R u98 Z1932 98),Z2948,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R u59 Z2178 59),Z3521⟩,⟨Z346,Z1447,Z2363,Z3803⟩,⟨Z625,Z1781,(R u119 Z2738 119),Z3942⟩,⟨Z779,(R u119 Z1990 119),(R u63 (R u59 Z3030 59) 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2230,Z3613⟩,⟨Z405,Z1502,Z2435,Z3854⟩,⟨Z653,(R u98 Z1836 98),Z2788,Z3962⟩,⟨Z795,Z2041,(R (R Z3225 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z281,Z1187,(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨(R u65 Z447 65),(R (R Z1547 u90 90) u96 96),(R (R Z2537 u97 97) u115 115),Z3900⟩,⟨Z680,Z1882,Z2859,Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),Z2071,Z3341,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u34 Z2134 34),Z3464⟩,⟨Z331,(R u91 Z1277 91),Z2343,Z3758⟩,⟨(R u91 Z557 91),(R u98 Z1739 98),(R Z2671 u60 60),(R Z3926 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4135 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1076,(R Z2192 u47 47),Z3542⟩,⟨Z351,(R (R Z1471 u31 31) u61 61),Z2368,Z3813⟩,⟨Z632,(R (R Z1798 u97 97) u115 115),Z2755,Z3947⟩,⟨Z783,Z2011,(R u124 (R u92 Z3112 92) 124),Z4031⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4155 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,Z2250,Z3617⟩,⟨(R u1 Z420 1),Z1507,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z658,(R u98 Z1840 98),Z2795,Z3967⟩,⟨Z807,Z2046,(R Z3229 u128 128),(R Z4067 u96 96)⟩⟩,⟨⟨Z293,Z1192,Z2309,Z3686⟩,⟨Z460,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z700,Z1893,(R (R Z2884 u55 55) u64 64),(R Z3987 u96 96)⟩,⟨(R u18 Z887 18),Z2093,Z3380,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z912 82),Z2106,Z3424⟩,⟨Z308,Z1202,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3912 u115 115)⟩,⟨Z718,(R Z1903 u97 97),Z2912,Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u98 Z2151 98),Z3493⟩,⟨Z336,(R u18 Z1305 18),Z2354,Z3764⟩,⟨(R Z588 u28 28),Z1751,Z2710,(R Z3933 u76 76)⟩,⟨(R Z772 u111 111),Z1958,(R Z2989 u60 60),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z4141 u115 115),Z194,Z194⟩,(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3568⟩,⟨Z377,(R Z1494 u95 95),Z2375,Z3827⟩,⟨Z645,(R u34 Z1811 34),Z2776,Z3954⟩,⟨Z788,Z2020,Z3197,Z4054⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u119 Z1162 119),(R u124 Z2261 124),Z3633⟩,⟨Z429,Z1515,(R (R Z2484 u111 111) u128 128),Z3878⟩,⟨Z665,Z1860,(R u127 (R u119 Z2834 119) 127),Z3973⟩,⟨(R (R Z828 u76 76) u96 96),Z2055,Z3323,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R Z2114 u97 97),Z3445⟩,⟨Z315,(R (R Z1233 u84 84) u96 96),Z2331,Z3733⟩,⟨Z530,(R u34 Z1714 34),(R u59 Z2608 59),Z3917⟩,⟨Z722,(R u34 Z1916 34),(R u59 Z2927 59),Z3999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R u98 Z2161 98),Z3500⟩,⟨Z343,(R u92 (R u91 Z1370 91) 92),Z2359,Z3793⟩,⟨Z620,Z1768,(R (R Z2726 u55 55) u61 61),(R Z3937 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1983 u47 47) u55 55),(R u124 Z3003 124),Z4024⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4146,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2223,Z3596⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),Z2379,Z3832⟩,⟨Z650,(R u98 Z1827 98),Z2782,Z3958⟩,⟨Z792,Z2031,(R (R Z3201 u61 61) u64 64),Z4058⟩⟩,⟨⟨Z275,(R Z1176 u95 95),Z2285,Z3642⟩,⟨(R u65 Z441 65),Z1535,Z2488,Z3896⟩,⟨Z669,Z1875,(R u127 (R u119 Z2847 119) 127),Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z2060,Z3335,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4113,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),(R u34 Z2125 34),Z3460⟩,⟨Z328,(R Z1259 u27 27),Z2339,Z3741⟩,⟨(R u91 Z554 91),(R u98 Z1735 98),Z2647,(R Z3922 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1936 98),Z2958,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,(R u59 Z2180 59),Z3536⟩,⟨Z348,Z1455,Z2364,Z3806⟩,⟨Z628,Z1790,(R u119 Z2739 119),Z3943⟩,⟨Z780,(R u119 Z1996 119),(R u63 (R u59 Z3035 59) 63),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),Z2236,Z3614⟩,⟨Z406,Z1503,Z2446,Z3857⟩,⟨Z654,(R u98 Z1837 98),Z2789,Z3963⟩,⟨Z796,Z2042,(R (R Z3226 u125 125) u128 128),Z4062⟩⟩,⟨⟨Z287,Z1189,(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨(R u65 Z449 65),(R (R Z1548 u90 90) u96 96),(R (R Z2538 u97 97) u115 115),Z3902⟩,⟨Z681,Z1886,(R (R Z2880 u55 55) u64 64),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3351,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1025,(R u34 Z2135 34),Z3465⟩,⟨Z332,Z1280,Z2344,Z3759⟩,⟨(R u91 Z558 91),(R u98 Z1740 98),(R u124 Z2690 124),(R Z3928 u76 76)⟩,⟨Z751,(R u98 Z1944 98),(R Z2962 u123 123),Z4012⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4136,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1083 18),Z2198,Z3543⟩,⟨Z352,(R (R Z1473 u31 31) u61 61),Z2369,Z3816⟩,⟨Z633,Z1799,Z2756,Z3949⟩,⟨Z784,Z2013,(R u124 (R u92 Z3113 92) 124),Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4157 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),(R u124 Z2252 124),Z3618⟩,⟨(R u1 Z421 1),Z1509,(R (R Z2460 u47 47) u64 64),Z3873⟩,⟨Z659,(R u98 Z1841 98),Z2799,Z3969⟩,⟨Z812,Z2051,Z3317,(R Z4068 u96 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1196,Z2311,Z3688⟩,⟨Z462,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z701,Z1894,(R u119 Z2886 119),(R Z3988 u96 96)⟩,⟨(R u18 Z890 18),Z2094,Z3395,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2109,Z3427⟩,⟨Z309,Z1211,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R u59 Z2596 59),Z3913⟩,⟨Z719,Z1905,(R u59 Z2916 59),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u98 Z2154 98),Z3495⟩,⟨Z340,(R u18 Z1306 18),Z2356,Z3773⟩,⟨(R Z591 u28 28),Z1752,(R (R Z2721 u55 55) u61 61),(R (R Z3934 u76 76) u115 115)⟩,⟨(R (R Z773 u95 95) u111 111),Z1962,(R u124 Z2992 124),Z4020⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4142 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z378,(R (R Z1495 u95 95) u125 125),Z2376,Z3829⟩,⟨Z646,(R u34 Z1813 34),Z2778,(R Z3955 u115 115)⟩,⟨Z789,Z2021,(R (R Z3198 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z244,Z4164,Z244,Z244⟩,(R u119 Z1165 119),(R u124 Z2266 124),Z3635⟩,⟨(R u65 Z434 65),Z1516,(R (R Z2485 u111 111) u128 128),Z3879⟩,⟨Z666,Z1866,(R u127 (R u119 Z2840 119) 127),Z3974⟩,⟨(R (R Z829 u76 76) u96 96),Z2056,Z3325,(R (R Z4073 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z941 u27 27),(R Z2115 u97 97),Z3446⟩,⟨Z317,Z1235,Z2332,Z3735⟩,⟨(R Z536 u27 27),(R u34 Z1715 34),(R u59 Z2609 59),(R Z3918 u76 76)⟩,⟨Z723,(R u34 Z1917 34),(R u59 Z2928 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4127 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,Z2170,Z3505⟩,⟨Z344,(R u92 (R u91 Z1375 91) 92),Z2361,Z3794⟩,⟨Z621,Z1770,(R u119 Z2727 119),(R Z3939 u76 76)⟩,⟨Z777,(R (R Z1984 u47 47) u55 55),(R Z3016 u90 90),Z4025⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4147,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2224,Z3602⟩,⟨Z403,Z1500,Z2380,Z3848⟩,⟨Z651,(R u98 Z1828 98),Z2783,Z3960⟩,⟨Z793,Z2034,Z3222,(R Z4059 u115 115)⟩⟩,⟨⟨Z276,Z1182,Z2294,Z3644⟩,⟨(R u65 Z443 65),Z1536,Z2499,Z3897⟩,⟨Z670,Z1877,(R u127 (R u119 Z2852 119) 127),Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3337,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u18 Z973 18),(R u34 Z2128 34),Z3462⟩,⟨Z329,(R u91 Z1273 91),Z2341,Z3745⟩,⟨(R u91 Z555 91),(R u98 Z1736 98),Z2653,(R Z3924 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,Z1072,(R u59 Z2186 59),Z3538⟩,⟨Z349,(R (R Z1469 u31 31) u61 61),Z2365,Z3808⟩,⟨Z630,(R (R Z1795 u97 97) u115 115),(R Z2751 u125 125),Z3945⟩,⟨Z781,(R u119 Z2003 119),(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4029⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4153 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,Z2241,Z3615⟩,⟨(R u1 Z411 1),Z1504,(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z656,(R u98 Z1838 98),Z2793,Z3965⟩,⟨Z797,Z2044,(R (R Z3227 u125 125) u128 128),Z4064⟩⟩,⟨⟨Z288,Z1190,(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨(R u65 Z450 65),(R (R Z1552 u90 90) u96 96),(R u34 (R u18 Z2551 18) 34),(R Z3903 u96 96)⟩,⟨Z694,Z1887,(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),Z2088,Z3352,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4118 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u34 Z2137 34),Z3467⟩,⟨Z333,(R Z1286 u90 90),Z2345,Z3761⟩,⟨(R Z560 u76 76),(R u98 Z1742 98),(R (R Z2696 u84 84) u115 115),(R Z3929 u76 76)⟩,⟨Z752,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4137,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,(R u18 Z1087 18),Z2200,Z3553⟩,⟨Z353,Z1479,Z2370,Z3817⟩,⟨Z634,(R u34 Z1802 34),Z2757,Z3950⟩,⟨Z785,Z2014,(R u124 (R u92 Z3117 92) 124),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),Z2254,Z3619⟩,⟨(R u1 Z423 1),Z1510,Z2474,Z3874⟩,⟨Z660,Z1850,Z2800,Z3970⟩,⟨Z818,Z2052,Z3318,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1197,Z2320,Z3690⟩,⟨Z471,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3908⟩,⟨Z707,Z1898,(R u119 Z2891 119),Z3991⟩,⟨(R u18 Z894 18),Z2096,Z3397,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R Z2111 u97 97),Z3434⟩,⟨Z310,Z1212,Z2329,Z3724⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),(R u59 Z2602 59),Z3914⟩,⟨Z720,(R u34 Z1906 34),Z2922,Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u98 Z2157 98),Z3496⟩,⟨Z341,(R Z1311 u28 28),Z2357,Z3774⟩,⟨Z618,Z1764,(R (R Z2722 u55 55) u61 61),(R Z3935 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1979 u47 47) u55 55),(R u124 Z2994 124),Z4022⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z400,(R (R Z1496 u95 95) u125 125),Z2377,Z3830⟩,⟨Z647,(R u34 Z1814 34),Z2779,Z3956⟩,⟨Z790,Z2025,(R (R Z3199 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4166,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u119 Z1168 119),(R Z2271 u76 76),Z3639⟩,⟨(R u65 Z437 65),Z1525,(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨Z667,Z1867,(R u127 (R u119 Z2841 119) 127),(R Z3975 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2057,Z3327,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z960 91),(R Z2116 u97 97),Z3452⟩,⟨Z318,Z1242,Z2333,Z3738⟩,⟨(R u91 Z550 91),(R u34 Z1716 34),(R u59 Z2614 59),(R Z3919 u76 76)⟩,⟨Z724,(R u34 Z1922 34),Z2946,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,(R u59 Z2173 59),Z3506⟩,⟨Z345,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2362,Z3801⟩,⟨Z622,Z1777,Z2736,Z3940⟩,⟨Z778,(R u119 Z1987 119),(R u63 (R u59 Z3029 59) 63),Z4026⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),Z2228,Z3604⟩,⟨Z404,Z1501,Z2381,Z3849⟩,⟨Z652,(R u98 Z1829 98),Z2787,Z3961⟩,⟨Z794,Z2039,(R (R Z3224 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z277,Z1184,(R (R Z2297 u47 47) u61 61),Z3661⟩,⟨(R u65 Z446 65),Z1546,Z2512,Z3899⟩,⟨Z671,Z1880,(R u119 (R Z2855 u115 115) 119),Z3980⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3339,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4115,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z974 18),(R u34 Z2131 34),Z3463⟩,⟨Z330,(R u91 Z1274 91),Z2342,Z3756⟩,⟨Z556,(R u98 Z1737 98),Z2654,(R (R Z3925 u76 76) u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1075,(R u59 Z2190 59),Z3540⟩,⟨Z350,(R (R Z1470 u31 31) u61 61),Z2367,Z3809⟩,⟨Z631,(R (R Z1796 u97 97) u115 115),Z2753,(R Z3946 u96 96)⟩,⟨Z782,(R Z2006 u111 111),(R u124 Z3111 124),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4154 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R Z2247 u60 60),Z3616⟩,⟨(R u1 Z417 1),Z1506,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z657,(R u98 Z1839 98),Z2794,(R Z3966 u96 96)⟩,⟨Z805,Z2045,(R Z3228 u125 125),(R Z4065 u96 96)⟩⟩,⟨⟨Z289,Z1191,Z2307,Z3684⟩,⟨(R u65 Z452 65),Z1620,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z697,Z1892,(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨(R u18 Z886 18),Z2091,Z3373,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u98 Z2145 98),Z3488⟩,⟨Z334,(R u18 Z1293 18),Z2348,Z3762⟩,⟨Z569,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,(R Z3930 u76 76)⟩,⟨Z755,(R u98 Z1949 98),Z2965,Z4016⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4138,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,(R u18 Z1089 18),Z2205,Z3559⟩,⟨Z357,Z1481,Z2371,Z3823⟩,⟨Z639,(R u34 Z1803 34),Z2761,Z3951⟩,⟨Z786,Z2016,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4051⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),(R u124 Z2255 124),Z3620⟩,⟨(R u1 Z424 1),Z1512,Z2476,Z3875⟩,⟨Z663,Z1852,Z2802,Z3971⟩,⟨(R (R Z824 u76 76) u96 96),Z2053,Z3319,(R Z4070 u96 96)⟩⟩,⟨⟨Z300,Z1199,(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z475,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨Z711,(R Z1900 u97 97),Z2897,Z3993⟩,⟨(R u18 (R Z900 u2 2) 18),Z2102,Z3399,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
