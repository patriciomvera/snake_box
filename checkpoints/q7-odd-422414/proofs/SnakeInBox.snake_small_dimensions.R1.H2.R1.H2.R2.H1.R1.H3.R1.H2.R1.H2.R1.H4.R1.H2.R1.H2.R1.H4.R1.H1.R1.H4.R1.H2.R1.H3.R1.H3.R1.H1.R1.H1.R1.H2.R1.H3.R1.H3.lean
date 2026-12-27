import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614280857) (lf 1711436585662906428) (lf 131955220676686)) (node (lf 12013756563) (lf 120410416439435) (lf 3318163) (lf 12013756563)) (node (lf 2214797329) (lf 1558296054712582170) (lf 10604445720) (lf 2214797329)) (node (lf 4094042157) (lf 1941613) (lf 1876131) (lf 4094042157))) (node (node (lf 13355835527) (lf 8389107741) (lf 3547567) (lf 126458467762266)) (node (lf 100615985488019) (lf 15906513101) (lf 3441003) (lf 100615985488019)) (node (lf 1859747) (lf 68725987057693) (lf 10469269532) (lf 1859747)) (node (lf 3288702993) (lf 1657386792527921232) (lf 1876142) (lf 3288702993))) (node (node (lf 918828892453707914) (lf 811075) (lf 3162419) (lf 16242221170)) (node (lf 120407194837147) (lf 62128917192721) (lf 3375481) (lf 120407194837147)) (node (lf 127005875364007) (lf 1089999767986790562) (lf 138548935098396) (lf 127005875364007)) (node (lf 133603213598867) (lf 16443662547) (lf 15704965226) (lf 133603213598867))) (node (node (lf 113810124955783) (lf 118211393151111) (lf 3440975) (lf 113810124955783)) (node (lf 103914654638235) (lf 14832804051) (lf 10939924496) (lf 103914654638235)) (node (lf 1342096881098178570) (lf 66528037642343) (lf 16241639538) (lf 1342096881098178570)) (node (lf 12416639143) (lf 2039991) (lf 16644522104) (lf 12416639143)))) (node (node (node (lf 1204363) (lf 1116994424628641944) (lf 139104597409980) (lf 119861129461846)) (node (lf 15944596496403) (lf 1053962173263995018) (lf 3473761) (lf 15944596496403)) (node (lf 88521357631641) (lf 120960977617050) (lf 12483493912) (lf 88521357631641)) (node (lf 12685025453) (lf 59930564993069) (lf 16107462768) (lf 12685025453))) (node (node (lf 1122313) (lf 139100906021045) (lf 3326231) (lf 136354072559706)) (node (lf 118209782210711) (lf 1504246261309063182) (lf 3375473) (lf 118209782210711)) (node (lf 1482921) (lf 121510733389981) (lf 12483526684) (lf 1482921)) (node (lf 132503030849709) (lf 132507057660081) (lf 16241770610) (lf 132503030849709))) (node (node (lf 1215980696489771014) (lf 1745101) (lf 3375425) (lf 133056342933606)) (node (lf 120409073885339) (lf 132505178595473) (lf 3506553) (lf 120409073885339)) (node (lf 7046766631) (lf 1908965) (lf 1491102) (lf 7046766631)) (node (lf 3825639475) (lf 66528306159701) (lf 16912924796) (lf 3825639475))) (node (node (lf 1187857) (lf 7047028745) (lf 3359063) (lf 1187857)) (node (lf 88521357582479) (lf 1540279456911474758) (lf 9664225296) (lf 88521357582479)) (node (lf 129205167038635) (lf 66528037642281) (lf 1425571) (lf 129205167038635)) (node (lf 12282388631) (lf 1892567) (lf 14630469699) (lf 12282388631)))) (node (node (node (lf 1105927) (lf 103916399583387) (lf 3195139) (lf 128657222615126)) (node (lf 47830433718291) (lf 7315497035) (lf 3342691) (lf 47830433718291)) (node (lf 1335331) (lf 1810525) (lf 10201333784) (lf 1335331)) (node (lf 97318524510351) (lf 132507057873101) (lf 1491118) (lf 97318524510351))) (node (node (lf 13624254603) (lf 1135011022027194524) (lf 3522845) (lf 15704342624)) (node (lf 101715631349911) (lf 114363102478534) (lf 3482023) (lf 101715631349911)) (node (lf 1876149) (lf 1585320401323032608) (lf 119857237147676) (lf 1876149)) (node (lf 132503030800529) (lf 132506990543024) (lf 1491011) (lf 132503030800529))) (node (node (lf 96216999387271) (lf 1630279) (lf 3178821) (lf 133056611369066)) (node (lf 120407194820747) (lf 63227623530515) (lf 3391869) (lf 120407194820747)) (node (lf 11879653543) (lf 57731273482311) (lf 14362591318) (lf 11879653543)) (node (lf 12685058227) (lf 139104933028083) (lf 14631256154) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 50033081294923) (lf 3490135) (lf 7674638247921714299016)) (node (lf 87971601760398) (lf 53332287348809) (lf 9664462864) (lf 87971601760398)) (node (lf 129205167022219) (lf 1630362445917470794) (lf 1523875) (lf 129205167022219)) (node (lf 8120639541) (lf 2039929) (lf 16107044931) (lf 8120639541)))) (node (node (node (lf 9597689991) (lf 103366643826842) (lf 3326211) (lf 138552827412566)) (node (lf 100615582834835) (lf 14027432139) (lf 3457383) (lf 100615582834835)) (node (lf 811043) (lf 53332555816989) (lf 133051108442136) (lf 811043)) (node (lf 96768768688270) (lf 8855504637150434525356) (lf 14362722390) (lf 96768768688270))) (node (node (lf 11476885643) (lf 1441184869865881632) (lf 3326245) (lf 16912449632)) (node (lf 1270030489893355530) (lf 1712209) (lf 3424627) (lf 1270030489893355530)) (node (lf 100617059377319) (lf 63229100089443) (lf 128653330300956) (lf 100617059377319)) (node (lf 102816619602099) (lf 1666395641519816786) (lf 1491040) (lf 102816619602099))) (node (node (lf 96217938911371) (lf 56630687948871) (lf 3342661) (lf 138554572243056)) (node (lf 8043492070650799079562) (lf 120410953375891) (lf 3383707) (lf 8043492070650799079562)) (node (lf 15637815465) (lf 1612345298024710182) (lf 1876126) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 9298276040562678857908) (lf 15436562534) (lf 9002857885867424759956))) (node (node (lf 10403094675) (lf 50033081278475) (lf 3440987) (lf 10403094675)) (node (lf 53328528777241) (lf 66526963769369) (lf 133050571571216) (lf 53328528777241)) (node (lf 8633913990596238000266) (lf 129758144512202) (lf 14630469667) (lf 8633913990596238000266)) (node (lf 136901614297269) (lf 1693419987324829752) (lf 13825212494) (lf 136901614297269))))) (node (node (node (node (lf 1138823) (lf 136901614182553) (lf 1711436585126035516) (lf 133054732320846)) (node (lf 14161436819) (lf 129207314768011) (lf 3375457) (lf 14161436819)) (node (lf 53328528744465) (lf 1558295504352788506) (lf 10939990040) (lf 53328528744465)) (node (lf 11879686315) (lf 68727060930667) (lf 15435874339) (lf 11879686315))) (node (node (lf 11208417415) (lf 68723570810909) (lf 3383707) (lf 128657491050586)) (node (lf 118208171532435) (lf 15906611405) (lf 3457387) (lf 118208171532435)) (node (lf 10773348927599370633250) (lf 139103053766869) (lf 10940022812) (lf 10773348927599370633250)) (node (lf 3288670225) (lf 1657386792527921200) (lf 15436464230) (lf 3288670225))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 3277107) (lf 16644874360)) (node (lf 102814874558611) (lf 132505178595533) (lf 3424633) (lf 102814874558611)) (node (lf 8486285992611741450374) (lf 827491) (lf 1294371) (lf 8486285992611741450374)) (node (lf 8929043885775664726162) (lf 1099011914909499570) (lf 16107618416) (lf 8929043885775664726162))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 3457359) (lf 113811198697607)) (node (lf 121506840682651) (lf 16443416787) (lf 11678122000) (lf 121506840682651)) (node (lf 102816082665643) (lf 66527500755017) (lf 16644292728) (lf 102816082665643)) (node (lf 12416639127) (lf 1990887) (lf 16912957564) (lf 12416639127)))) (node (node (node (lf 1335435) (lf 1116994424494424216) (lf 139104597278908) (lf 14362083414)) (node (lf 29139004497941) (lf 1053962173398212746) (lf 3490145) (lf 29139004497941)) (node (lf 88521357631633) (lf 120960977551514) (lf 113259898847256) (lf 88521357631633)) (node (lf 15906250925) (lf 68727060930637) (lf 16241680498) (lf 15906250925))) (node (node (lf 1138699) (lf 103916399599773) (lf 3375385) (lf 138553095848026)) (node (lf 1253401) (lf 1504246261309030414) (lf 3408241) (lf 1253401)) (node (lf 1876137) (lf 139103053766813) (lf 10469531676) (lf 1876137)) (node (lf 97318524493969) (lf 132506789224625) (lf 16644423800) (lf 97318524493969))) (node (node (lf 87420906365067) (lf 1876173) (lf 3408193) (lf 136354877866086)) (node (lf 102815008776339) (lf 1728595) (lf 3187075) (lf 102815008776339)) (node (lf 3825606697) (lf 1941733) (lf 1523870) (lf 3825606697)) (node (lf 7852171315) (lf 66528306159669) (lf 1523779) (lf 7852171315))) (node (node (lf 97317584773263) (lf 14027399367) (lf 3408215) (lf 97317584773263)) (node (lf 720663361889681550) (lf 1540279456911474710) (lf 113259361976336) (lf 720663361889681550)) (node (lf 102816082649227) (lf 132506789159081) (lf 1490979) (lf 102816082649227)) (node (lf 12282290327) (lf 1892535) (lf 786499) (lf 12282290327)))) (node (node (node (lf 1543626759) (lf 102816351084699) (lf 3227907) (lf 131955757547606)) (node (lf 47830433718279) (lf 6241787981) (lf 3359079) (lf 47830433718279)) (node (lf 319523) (lf 53332555817045) (lf 126454038577176) (lf 319523)) (node (lf 96218744414351) (lf 139104396091597) (lf 1523886) (lf 96218744414351))) (node (node (lf 10403045515) (lf 499769) (lf 3178789) (lf 16107044960)) (node (lf 101715631349909) (lf 114363102478478) (lf 3506545) (lf 101715631349909)) (node (lf 1026919682631073954) (lf 1585320401054597152) (lf 10469769244) (lf 1026919682631073954)) (node (lf 1080961228892078224) (lf 132506722107568) (lf 13825917006) (lf 1080961228892078224))) (node (node (lf 96217938927759) (lf 47834058006599) (lf 3195205) (lf 136355146301546)) (node (lf 120409073901723) (lf 63228026216531) (lf 3416479) (lf 120409073901723)) (node (lf 12416524455) (lf 1612345848116297798) (lf 14631026778) (lf 12416524455)) (node (lf 12685090997) (lf 139104664330421) (lf 1523808) (lf 12685090997))) (node (node (lf 1204243) (lf 58829174317131) (lf 3539287) (lf 1204243)) (node (lf 87421510402190) (lf 66526963769431) (lf 15369109520) (lf 87421510402190)) (node (lf 6862972516324592599178) (lf 1630362445917470762) (lf 1335363) (lf 6862972516324592599178)) (node (lf 8120639529) (lf 1693419988130267224) (lf 16643981379) (lf 8120639529)))) (node (node (node (lf 11208302727) (lf 103366643761306) (lf 3350935) (lf 14630518874)) (node (lf 87421443301511) (lf 14832738507) (lf 3506535) (lf 87421443301511)) (node (lf 1368227) (lf 68725718605853) (lf 136349643374616) (lf 1368227)) (node (lf 96768768655502) (lf 9298226494919463764140) (lf 14631157850) (lf 96768768655502))) (node (node (lf 13624369291) (lf 581699) (lf 3211559) (lf 15436914790)) (node (lf 87421711769747) (lf 62128917192783) (lf 3473779) (lf 87421711769747)) (node (lf 96218610196615) (lf 106993846205060452603936802) (lf 131951865233436) (lf 96218610196615)) (node (lf 133603213615283) (lf 1666395641519816754) (lf 1491045) (lf 133603213615283))) (node (node (lf 113810124955787) (lf 47834057990151) (lf 3440973) (lf 136355683172466)) (node (lf 8043618171440365453450) (lf 133605361344659) (lf 83572547584016) (lf 8043618171440365453450)) (node (lf 15637881001) (lf 15503777959) (lf 15436333158) (lf 15637881001)) (node (lf 101717107957927) (lf 2040051) (lf 15704997994) (lf 101717107957927))) (node (node (lf 10403111059) (lf 58829174300683) (lf 3473755) (lf 10403111059)) (node (lf 2214830097) (lf 1794139) (lf 136349106503696) (lf 2214830097)) (node (lf 8633913991695749628042) (lf 129758144512170) (lf 14631067738) (lf 8633913991695749628042)) (node (lf 101717107875993) (lf 2072701) (lf 15369617486) (lf 101717107875993))))) (node (node (node (node (lf 1204359) (lf 1116994424628740264) (lf 139104664395965) (lf 136353267253326)) (node (lf 7748434236364146507923) (lf 981897982156300426) (lf 3408225) (lf 7748434236364146507923)) (node (lf 6509830169) (lf 121510733439179) (lf 11678187544) (lf 6509830169)) (node (lf 12684992683) (lf 62129722712109) (lf 15436374118) (lf 12684992683))) (node (node (lf 13355901063) (lf 68723570745373) (lf 3244303) (lf 131956025983066)) (node (lf 100615985488007) (lf 1695823) (lf 3506539) (lf 100615985488007)) (node (lf 1417379) (lf 121510733455517) (lf 11678220316) (lf 1417379)) (node (lf 7583703057) (lf 1657386792527724592) (lf 15704899690) (lf 7583703057))) (node (node (lf 43431850270731) (lf 1679561) (lf 3309875) (lf 128658296356966)) (node (lf 120407060603027) (lf 132505178595529) (lf 3449251) (lf 120407060603027)) (node (lf 8486322021408760414342) (lf 860261) (lf 1335454) (lf 8486322021408760414342)) (node (lf 8929061900174174208146) (lf 2007157) (lf 16241836146) (lf 8929061900174174208146))) (node (node (lf 113811198828687) (lf 1035945575462789254) (lf 3490127) (lf 113811198828687)) (node (lf 121508719763613) (lf 16443482325) (lf 12214992912) (lf 121508719763613)) (node (lf 129204361732267) (lf 66527500754985) (lf 16912728188) (lf 129204361732267)) (node (lf 100617327796375) (lf 1990871) (lf 13825065027) (lf 100617327796375)))) (node (node (node (lf 1335443) (lf 103916399648939) (lf 139104060407996) (lf 15369683030)) (node (lf 46731190542357) (lf 5436448843) (lf 3514795) (lf 46731190542357)) (node (lf 88521357598865) (lf 990912328639266970) (lf 117657945423896) (lf 88521357598865)) (node (lf 15906349229) (lf 68727060930605) (lf 16644333688) (lf 15906349229))) (node (node (lf 2885804043) (lf 139100906021037) (lf 3522841) (lf 1876064)) (node (lf 84628054252200188107210772) (lf 1504245711217672206) (lf 3441009) (lf 84628054252200188107210772)) (node (lf 1482925) (lf 1585320401323098192) (lf 113260167282716) (lf 1482925)) (node (lf 132503030849705) (lf 132506990739664) (lf 16912859260) (lf 132503030849705))) (node (node (lf 96216999387275) (lf 1876181) (lf 3522881) (lf 138553901154406)) (node (lf 120407194820755) (lf 50033618231379) (lf 3219847) (lf 120407194820755)) (node (lf 7046897705) (lf 2007269) (lf 1294403) (lf 7046897705)) (node (lf 4094107701) (lf 68727329415253) (lf 13825949774) (lf 4094107701))) (node (node (lf 114909770817679) (lf 15638077641) (lf 3424599) (lf 114909770817679)) (node (lf 87971601793174) (lf 1540279456911376406) (lf 117657408552976) (lf 87971601793174)) (node (lf 129205167055019) (lf 9150666052579048063144) (lf 1491107) (lf 129205167055019)) (node (lf 828762948696850582) (lf 1761463) (lf 15435874371) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 846779546229620890) (lf 3260675) (lf 133055269191766)) (node (lf 1252013892092182534) (lf 7315529805) (lf 3408231) (lf 1252013892092182534)) (node (lf 352291) (lf 53332555817037) (lf 128653061865496) (lf 352291)) (node (lf 792729753094504590) (lf 139104396091565) (lf 1425475) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 466993) (lf 3195173) (lf 16241279072)) (node (lf 1269787) (lf 114363102445710) (lf 3359091) (lf 1269787)) (node (lf 1368103) (lf 12986944727638820388896) (lf 15369207836) (lf 1368103)) (node (lf 1466419) (lf 1990771) (lf 14362787926) (lf 1466419))) (node (node (lf 113810124972175) (lf 56630151028807) (lf 3260741) (lf 133057014022256)) (node (lf 120409073868947) (lf 50033618214931) (lf 3441021) (lf 120409073868947)) (node (lf 15637749927) (lf 1612345848116297766) (lf 1294432) (lf 15637749927)) (node (lf 16443187381) (lf 9298276040563618513076) (lf 1523813) (lf 16443187381))) (node (node (lf 3422740499) (lf 58829979623499) (lf 3359067) (lf 3422740499)) (node (lf 1318945) (lf 53332287348761) (lf 128652524994576) (lf 1318945)) (node (lf 8633913991695816810658) (lf 1630362445917274154) (lf 13825761358) (lf 8633913991695816810658)) (node (lf 8120639513) (lf 1693419988130267192) (lf 117661569302606) (lf 8120639513)))) (node (node (node (lf 10134610055) (lf 102816283967642) (lf 3449251) (lf 14630559834)) (node (lf 100615985504407) (lf 15906480331) (lf 3359083) (lf 100615985504407)) (node (lf 1400995) (lf 53332555767837) (lf 138548666662936) (lf 1400995)) (node (lf 96218677297294) (lf 9298240007367613317292) (lf 1425504) (lf 96218677297294))) (node (node (lf 13624500363) (lf 614467) (lf 3309863) (lf 15705350250)) (node (lf 87421711769739) (lf 53331750412305) (lf 3506547) (lf 87421711769739)) (node (lf 127005338443943) (lf 1053968771944571042) (lf 133051376877596) (lf 127005338443943)) (node (lf 102816619585683) (lf 1666395641519685682) (lf 1876150) (lf 102816619585683))) (node (node (lf 113811198697611) (lf 56630151012359) (lf 3359055) (lf 138554706460786)) (node (lf 1286173) (lf 1089988771796639890) (lf 85771570872336) (lf 1286173)) (node (lf 8560118009301034123400) (lf 1044962122311188646) (lf 15704768618) (lf 8560118009301034123400)) (node (lf 12416639155) (lf 2040039) (lf 16107651184) (lf 12416639155))) (node (node (lf 12013723795) (lf 58829979607051) (lf 3490139) (lf 12013723795)) (node (lf 53328528777233) (lf 1558296054712647754) (lf 138548129792016) (lf 53328528777233)) (node (lf 4094009387) (lf 129758144315562) (lf 1335392) (lf 4094009387)) (node (lf 136901614297257) (lf 1711436585663037532) (lf 126457662455886) (lf 136901614297257))))) (node (node (node (node (lf 1335431) (lf 1116994424628740248) (lf 139104597410012) (lf 138552290541646)) (node (lf 1220629) (lf 1053955576194228362) (lf 3440993) (lf 1220629)) (node (lf 6509830161) (lf 121510733373595) (lf 12215058456) (lf 6509830161)) (node (lf 15906218155) (lf 68726792478765) (lf 15704809578) (lf 15906218155))) (node (node (lf 13356032135) (lf 103916399665309) (lf 3277079) (lf 133055537627226)) (node (lf 118208171532423) (lf 1504246261309063238) (lf 3285391) (lf 118208171532423)) (node (lf 1417385) (lf 139103053766861) (lf 12215091228) (lf 1417385)) (node (lf 97318524526737) (lf 1657386792259289136) (lf 16107552880) (lf 97318524526737))) (node (node (lf 43431850270727) (lf 1745097) (lf 3350935) (lf 131956831289446)) (node (lf 102814874558603) (lf 114912858284177) (lf 3473785) (lf 102814874558603)) (node (lf 3825541159) (lf 1876195) (lf 1425566) (lf 3825541159)) (node (lf 1482805) (lf 68727597867123) (lf 16644489336) (lf 1482805))) (node (node (lf 7600842263877932630150) (lf 5973352521) (lf 3539279) (lf 7600842263877932630150)) (node (lf 88521357615255) (lf 1761367) (lf 12483428368) (lf 88521357615255)) (node (lf 102815948431499) (lf 66528037642313) (lf 1425443) (lf 102815948431499)) (node (lf 12282388647) (lf 1990839) (lf 14362001475) (lf 12282388647)))) (node (node (node (lf 89070240874630) (lf 103916399648923) (lf 3162371) (lf 126458199326806)) (node (lf 1237015) (lf 6241755211) (lf 3539297) (lf 1237015)) (node (lf 88521156264080) (lf 120410617757850) (lf 119856968712216) (lf 88521156264080)) (node (lf 97318524510375) (lf 139104396091627) (lf 16912769148) (lf 97318524510375))) (node (node (lf 5033287691) (lf 139100906021021) (lf 3244315) (lf 15435874400)) (node (lf 84628054252200188107210760) (lf 114912858300559) (lf 3457393) (lf 84628054252200188107210760)) (node (lf 1876141) (lf 1585320401323098144) (lf 117658213859356) (lf 1876141)) (node (lf 132503030849681) (lf 132506990739632) (lf 1523894) (lf 132503030849681))) (node (node (lf 87420906365063) (lf 125358554317000) (lf 3547567) (lf 131957099724906)) (node (lf 102815008776331) (lf 63227757764691) (lf 3375485) (lf 102815008776331)) (node (lf 7046766601) (lf 1892455) (lf 13825720398) (lf 7046766601)) (node (lf 12416622771) (lf 68727329415221) (lf 14362820694) (lf 12416622771))) (node (node (lf 114910844690577) (lf 1663051) (lf 3473751) (lf 114910844690577)) (node (lf 87971601793166) (lf 1540278906820018198) (lf 119856431841296) (lf 87971601793166)) (node (lf 129204361715851) (lf 9150634525732254580904) (lf 1523747) (lf 129204361715851)) (node (lf 1515577) (lf 1117025763931635894) (lf 15704342595) (lf 1515577)))) (node (node (node (lf 4765048839) (lf 103366643826858) (lf 3293443) (lf 136353804124246)) (node (lf 87421443301523) (lf 100344827939109294114947084) (lf 3424615) (lf 87421443301523)) (node (lf 417827) (lf 68725987057755) (lf 131951596797976) (lf 417827)) (node (lf 96768768688294) (lf 9298240007368016167084) (lf 13825851470) (lf 96768768688294))) (node (node (lf 13624270987) (lf 401441) (lf 3309861) (lf 16643981408)) (node (lf 50029725442067) (lf 113813011087502) (lf 3391859) (lf 50029725442067)) (node (lf 1324080283297005574) (lf 1859683) (lf 126454307012636) (lf 1324080283297005574)) (node (lf 1378130076700524562) (lf 64329148555347) (lf 14631223386) (lf 1378130076700524562))) (node (node (lf 113811198713999) (lf 56630687899719) (lf 3293509) (lf 136355548954736)) (node (lf 120409073868939) (lf 63227757748243) (lf 3506557) (lf 120409073868939)) (node (lf 12416589993) (lf 1612345848116068390) (lf 1294437) (lf 12416589993)) (node (lf 16443220149) (lf 9150688575524852891828) (lf 1876154) (lf 16443220149))) (node (node (lf 5570453523) (lf 58829979639883) (lf 3391835) (lf 5570453523)) (node (lf 2214830105) (lf 66526426882073) (lf 131951059927056) (lf 2214830105)) (node (lf 8633859947400709554314) (lf 1630361895557480490) (lf 14362632278) (lf 8633859947400709554314)) (node (lf 101717107974297) (lf 1693419988130136120) (lf 119860592590926) (lf 101717107974297)))) (node (node (node (lf 11208351879) (lf 1548349) (lf 3482023) (lf 15369715802)) (node (lf 100615582834823) (lf 14832771277) (lf 3391851) (lf 100615582834823)) (node (lf 1466531) (lf 53332555702301) (lf 10604478492) (lf 1466531)) (node (lf 1450033) (lf 1974385) (lf 1425509) (lf 1450033))) (node (node (lf 24740957888523) (lf 680003) (lf 3162411) (lf 16108003440)) (node (lf 102815008792731) (lf 62127843434513) (lf 3252619) (lf 102815008792731)) (node (lf 100617059360903) (lf 1089997568963535010) (lf 136349911810076) (lf 100617059360903)) (node (lf 133603213631667) (lf 1666395090623021106) (lf 15436529766) (lf 133603213631667))) (node (node (lf 96217938911367) (lf 127007486189767) (lf 3408207) (lf 138555109113976)) (node (lf 85837127663781805736280084) (lf 5973385299) (lf 10604380176) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 1908841) (lf 16107421808) (lf 1400875)) (node (lf 101717107859607) (lf 2040023) (lf 16241868914) (lf 101717107859607))) (node (node (lf 14161207443) (lf 129207314800843) (lf 3539291) (lf 14161207443)) (node (lf 6509830173) (lf 1558296054712647706) (lf 85772107743256) (lf 6509830173)) (node (lf 7315234859) (lf 129207784521898) (lf 1335397) (lf 7315234859)) (node (lf 136901614297241) (lf 1711436585663037500) (lf 128656685744206) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca330c1a509c5 0x9ac15946638572 0x13642494665856e 0x1086210844c8927) (w 0x12b2226c4c50985 0x12b61d384c3098a 0x130c333c4c5090d 0xfdc335c3330cd3)) (q (w 0x19be0d283a68cdb 0x1302338c36107e5 0x120421b46738926 0x10de121812308ae) (w 0xd6422bc41f0931 0x19d626c84a88933 0x19c233bc16d0339 0xd840d282c1095a))) (q (q (w 0xc64084852e895b 0xbcc17c86090a1a 0x19e607a83330662 0x3ca220c4cb0881) (w 0x61c204467b8152 0x134c242467d830a 0x8bc10c467f89a2 0x1a0e03280ee8d03)) (q (w 0x16ca342c577001d 0x3a343c59100ca 0x1a262c8856d00b2 0x118a345c48d0915) (w 0x123423244638962 0x1a3626c847488cb 0x15ec007468f8906 0x1a4634684ce8af7)))) (q (q (q (w 0x3a2c7c58f001d 0x15c4007457d8afa 0x1672349c0bd0ae3 0x3a34ac5f900ca) (w 0xd3420345818b02 0x131423646978696 0x1a6e26c84688d33 0x15b4007469d8982)) (q (w 0x1a8634c84608d3f 0x171a193c327049d 0x1a8e2dc85b505e6 0x1342352c69b0905) (w 0x19407944d189a6 0x18342bb81328d4f 0x18360f5819c8aef 0x106e091841b0871))) (q (q (w 0x3b221cc05901dd 0x1aae06586a9812e 0x15b62d7856d001e 0x15ea356c0d301e5) (w 0x1abe06980cf0196 0x3ca358c16d032d 0x1ad606786b380b2 0x120c35bc4d908b9)) (q (w 0x11da35dc2ab0d73 0x1af6235847789a6 0x5040ce46bf85fe 0x1b0e0b5819c8d83) (w 0x1b1629282210b59 0x3a2b4c569001d 0xce42ae45758aea 0xce431846c78ac2))))) (q (q (q (q (w 0x1b2e0b581988d93 0xdba0a1c11b0285 0x1b361d883af04da 0x16aa20fc41f095d) (w 0x186a257c59905e6 0x14ce29986390636 0x81a31cc4d90939 0x12e2103c2090252)) (q (w 0xa641444209898a 0x136425a44b9856e 0xebc150839a896b 0x1b3e095815b0766) (w 0x1b46093812d0409 0xc24187829b050d 0x86236ac0650da7 0x12d425446d7837a))) (q (q (w 0x1b6e26083f88db3 0x130c200841d09a9 0xe6e1a5839a883b 0x130e0e781d30431) (w 0x86410e818502ed 0x103e265840e89ab 0x158a36ec3c907ed 0x134c25b46df878e)) (q (w 0x1b8e25a84c08dc3 0x134c24a46e58776 0x1b7c2b244b7896e 0x16d41f386148dbf) (w 0xfb41f285c48dcf 0x9ac13246e78dce 0x127624e83748dd3 0x1272255c4d10955)))) (q (q (q (w 0x9415a449d8846 0xadc37482b28dd7 0x1bb60c181788dd3 0x672377c19d0336) (w 0x1bbc378c11b023a 0x1bce06983088ddf 0x100237ac2c5049d 0x23c07946f7878e)) (q (w 0x4841a3833e8df3 0xe401d837e8df7 0x1bfe13f82b68dfb 0x1c0601a803706fd) (w 0xcd619a866907f1 0x1172381c38f06f5 0xb041d346758cea 0x1c1e1c784068e0b))) (q (q (w 0x1c261f083df0b69 0x1c2e1ee83db067d 0x1c361f383eb067d 0xc3a193c323064d) (w 0x1fc076470f85b2 0x1c4e06a83088e23 0x66238ac4b10945 0x66238bc1850312)) (q (w 0x8c0a2471982a2 0x5460cc819d02a2 0x1c6e37780390339 0xe6224fc4d3093d) (w 0xb1c19344d38752 0x15408742c7821e 0xb94206471d81da 0xb041b083348e3f)))))) (q (q (q (q (q (w 0x1c861e38606866b 0x1c8e03080650ad1 0x1352392c0cd0ae1 0x3ca26ac21d023a) (w 0x8c2393c0610046 0x131424b4729824e 0x131601982b2892f 0xaca395c33906b1)) (q (w 0x334079472d80ca 0xec40ac836e8e5f 0x1b8c1fb4731875a 0x1cce093820a8dc7) (w 0xf1c39ac2f707ed 0x1ce61af815c8e6f 0xada0b7c16f0339 0x140c007473b80ca))) (q (q (w 0x108c26784028a07 0x420784508807 0x75c1ec440f8486 0x12c07743d9880a) (w 0x108e0df821c880b 0xcca19ec3470679 0x123425944518582 0xc3c14d83088967)) (q (w 0xf941f4833e8e7b 0x9c413c840e867f 0x1cfe069821884e3 0x100e17e840308e9) (w 0x11d617686a50665 0x103e16a82cd081d 0x128e25184b108f5 0xfe2258c37705fa)))) (q (q (q (w 0x19ae1b082f90cd6 0x131238cc7190339 0x1a3c19744c58076 0x434078474185fe) (w 0x12ce259848a8e87 0x3aa3a2c0c101dd 0xa9a025c04b021a 0xcba075c3330d72)) (q (w 0xcba236c46d0cce 0x120421e466785f2 0x40a48137082e 0x14920a4c35906a6) (w 0xc5c18c85ad045e 0x116622c8242887b 0xd841a9867307f1 0x1d2602d80f28e8f))) (q (q (w 0x1672238c48d08e1 0x84158474b895e 0x8615882650566 0xd4a3a6c68f0661) (w 0x1a64175474f86c2 0x34c2c94751890e 0x1a9419647538a8e 0x2ac04a475585da)) (q (w 0x1d6633483f28eaf 0x1d6e15486b90661 0x5416a82cd04e1 0xd6415382e906c6) (w 0x126c22e846906a6 0x122c241848d09b2 0xb3612c832d0eaa 0x11f216ac6bb0665))))) (q (q (q (q (w 0x35c187445d891a 0xde401e828488d3 0x1f4076447d86f6 0x123612c82a68917) (w 0xcf226cc35f07e5 0x47c0e2433d8242 0xf5e1a683d6838b 0x70a1a0c1210681)) (q (w 0x4740b941c3823e 0x5d608e817482e7 0x5da0bcc11d02f1 0x46c0a24177823a) (w 0xf561a683d4828b 0xe620bdc11d02f5 0xd241b643998696 0xe761a5839c86db))) (q (q (w 0xdba1cbc34b072d 0x16c391436f8692 0x1c2e090870a8d77 0x1c32376c11d0dd9) (w 0xb941ec470d8242 0xcfe090833e87b3 0x4da08bc117036d 0x4540b041378226)) (q (w 0x46608c833a82c3 0x5ba0dbc34b09a5 0x1bc40a8416f80b2 0x9c611e827082a3) (w 0xb3219dc23f081d 0x105c00042cd85e6 0x105e20c8000881f 0x2208c4110001)))) (q (q (q (w 0x105400044138826 0x105621981228003 0x90a091c4350245 0x1154121441988a6) (w 0xa5e22d82968487 0x10c2216c44f0859 0x132c21f4431889e 0x104626684108867)) (q (w 0x1062091c4cd0245 0x12fc2094419899a 0x625380008827 0x103a121c4a70485) (w 0x111c214440f8902 0x105e22384168853 0x3a08dc11b001d 0x44400741218242))) (q (q (w 0x47608e800e8223 0x3a08fc11f001d 0x15cc0074125824a 0x10fe2bf800e886b) (w 0x3a223c545001d 0x162c007444f8b0a 0x11562c4800e88a7 0x3a22dc523001d)) (q (w 0x161c00744818b1a 0x3e270800e894f 0x4ca003c0070265 0x34099400b8016) (w 0xd0c1208118801b 0x4ce1a383408233 0x6da1a0c34d07b1 0x9dc24641b78542))))))) (q (q (q (q (q (q (w 0xd3623b845e8687 0x62c093836f0765 0x1c08f43d98736 0x99c21b445f8016) (w 0xd8c1b2843684cf 0x12fe0c28230891b 0xc0a265c6a10559 0x62c1cd44cd8d7a)) (q (w 0x862269c3ad0766 0x28409044e1817e 0x12ac1ff4523814a 0xd3418144ab874a) (w 0x3400385688a8b 0x1406d45738016 0x161616583088aff 0x976023825d0555))) (q (q (w 0xbfa2c3c34d05f9 0x9dc20145898d22 0x99415a458b8706 0x163614480370006) (w 0x1a4605280a10ad1 0x46a378c2e30815 0x10741fb401f803e 0xf1c18d8221083b)) (q (w 0x1d7635082e88e47 0x11ba3afc38f08f9 0xce417483710e2a 0x1d86169827704b2) (w 0xc2a3b1c04f01e1 0x294078476581a6 0x1da61e385ac8ecf 0xe2e1c6838b086d)))) (q (q (q (w 0x10321c6c25906a5 0x75c1eb443783ae 0x1dae104847883af 0x75e20381d70819) (w 0x15ca203c29b06f1 0xe0c1fe45738b42 0xec413683ae8edb 0xa4c14782a684db)) (q (w 0x13c03f8568851f 0xc2418580ed006e 0x19fc197476f81de 0x1db23b9c4010ee3) (w 0xa0c185476d878e 0x8b40bb477581ae 0x1d441974777843a 0x1de60e881c28ea3))) (q (q (w 0x86a3bdc21d0436 0xba23bec171018e 0xa1c185477f84b2 0x1e0e11685728f03) (w 0xc961948325049d 0xca6060810b0edd 0x58620a843302c1 0x10ce197868f0601)) (q (w 0x3b23b7c2d30efd 0x12cc1984785816a 0x1e2634584a48f0f 0x1022127c29f049d) (w 0x74c3c1429f872a 0xb0407e83308f07 0x1e3601a82b28f17 0xcba3c7c69b05d1))))) (q (q (q (q (w 0x35418746698cd2 0xa741d6479185b6 0xb0e16186f48f27 0x134a1ecc29d07b1) (w 0xf6439844d38f26 0x1bd60e0821c87b3 0xcca3c9c443022d 0x11c425e47598eb2)) (q (w 0x9241c981d68f2b 0x1e5e124839883af 0xb0422884b3074d 0x1e6616982ea8967) (w 0x3b23cdc2d305d1 0x1af4177479d8142 0x161c1a1479f85fa 0x119425247a184ee))) (q (q (w 0x1e9604182dc8f47 0x1dca3d3c3210ee5 0x45a3d4c32101fa 0x4641dc83bb05a2) (w 0x106c20a84910882 0xf1c20e41198716 0xda41b3811885a3 0xfcc33882250446)) (q (w 0xf1c200876d07fa 0x12142688483096a 0x166208cc487089a 0x8bc293422385ea) (w 0x89618b83190b92 0xd9e293810b09c9 0x1a7a1b4c16b0435 0x7d42e3438b8176)))) (q (q (q (w 0x12460b6821c8837 0x8721c5c0bd0715 0x42c293467182e2 0x16d23b6c4e50632) (w 0x25c051850705ea 0x13940d785c28f57 0x34c18747ad8576 0x86c0e8821c8f5f)) (q (w 0x34005869e8f63 0xaf427247b38b7a 0x1ede18c87408f6b 0xc323d9c0070f65) (w 0xc842db8527018a 0x5b410d40c5862e 0x1ee637d837e861b 0x1afa3ddc05d056d))) (q (q (w 0xad235fc79b05a6 0x14c27247bd80ca 0xf0c1f747bf81de 0x1a6c36d433d867a) (w 0x12e625c87bc87df 0xbf236dc2bd01d5 0x1dba347c32f0d1e 0x1dba265c2590996)) (q (w 0xba2266c2d3099a 0x1a7a35ec3030d7a 0xa123e0c0cf0196 0x1f0e1bf837b053a) (w 0x1eca3e2c3190b71 0x70410c47b38b7a 0xf741f486a28f8f 0xbd438485c68f93)))))) (q (q (q (q (q (w 0x15c0cd47cb85f2 0xfe4339835680af 0x65a1abc1f506c2 0x20410b413d827a) (w 0x14c3da46738436 0xdea3dac5910d0e 0x6140c686d10e16 0xf0417183d68da3)) (q (w 0xf06193830885c7 0xee2385c38106e5 0x47a25bc359096e 0x1b323e6c07d003a) (w 0x1cba3e7c1270352 0x744118472f8146 0x79410e47d18312 0x47a3eac19d0fa7))) (q (q (w 0xb8412747d780fa 0x1dea127c30f0616 0x46c0ce477b82d6 0x29c07847d9823a) (w 0x1f7612883588fb7 0xadc159826b049d 0x9ae0c6839c849f 0x3ca3efc3b10bb9)) (q (w 0x1a123f0c0cd00fe 0x8623f1c0a50142 0xb8418547778eee 0xb72234c46905ba) (w 0x1bc41e047e585c2 0x992123c2470646 0xbe420e42c5858a 0xce41b94323878e)))) (q (q (q (w 0x1f9e1c183fe8de3 0x3ba3f4c3e10c51 0x22406f47eb817a 0xa741bf40df816e) (w 0x964155437f86f6 0x1fbe15d84ea8fdb 0x86a3f8c2bf074d 0x9ae1bf837b04d6)) (q (w 0x1d3618c874d0601 0x114a3f9c3e70b51 0x1fd6320800b000e 0x175c00580070ae1) (w 0x26c02f80f08fef 0x1aa606686a88ff3 0xd36180834d0551 0x1f7e15c82bf0fbd))) (q (q (w 0x1c08e811b032d 0xbcc3a047fb8016 0x65c019801e8ffb 0xb4c3a0401f8332) (w 0x200600687f68fff 0xc4418d840d0b91 0x2016339801e9007 0x86a3fdc00d0ff5)) (q (w 0x1fec0b18805900a 0x2c22348078ab2 0x15640068559000e 0x102417283d69013) (w 0x77410b42e5881a 0x152c0c181891017 0x7840cb480d9012 0x152c4048163101a))))) (q (q (q (q (w 0x1b9637283f4901b 0x7ec0fb880d0a8d 0x6a400f480d8a92 0xecc150839a901f) (w 0x32c07942a1875e 0xaf43a64811812e 0xb4c25b481384ee 0x19a41fb44b784b2)) (q (w 0x205e07e8812902b 0x1d6e15e82770eb5 0x70a40cc70d0f85 0xf4610b840907a2) (w 0x65a40dc1d3042d 0x1d8a40ec15702a6 0xc643c3481f821a 0x1ff616987fc9043))) (q (q (w 0x1a1a24cc49908f5 0xf5a411c0430eb6 0x594377471f8e3e 0x1d741554825833a) (w 0x17341798259057a 0x173c2ec84e70ba6 0xcd431f475d8bc2 0xbcc34b83af0622)) (q (w 0x190c279862d0c76 0x15dc11883490696 0x8740b18191001a 0xfb4032875d0dae) (w 0x10c07680f507d6 0x61410e44f381e6 0x13cc2c985730dae 0x43405980850596)))) (q (q (q (w 0x7bc0ee80ed0212 0x7ec0ff81f7101a 0x2ce12c878e810b 0x3ca279c3950f9d) (w 0x1c5c10d475d80be 0xfac227471782c6 0x1adc15582590f1f 0xaf417983330906)) (q (w 0xfb407a86850afa 0x15d4240800f01da 0x17c02c80530d76 0x7fc40680f30086) (w 0x96416a4827810a 0x168c1f68599095e 0x167415e80f50086 0x43427186bb0b2e))) (q (q (w 0x20340ff83eb01da 0x20340798827010a 0x1bec0cf813c810b 0x1b443e182390f66) (w 0x86c37a84c3043e 0x1704247816d0842 0xbec18c88230662 0x1642de85af03de)) (q (w 0x17c34480650f6a 0xd7209ec80d0b22 0x4cc3d985bf02b6 0x5b40b1819304b2) (w 0x20c16c821d0b6a 0x944137830f0f22 0x130c02182ab0552 0x58c10187b28da3)))))))) (q (q (q (q (q (q (q (w 0x20c16c821d0d46 0xcc419983110612 0x130c36886b70906 0x1394344813d0b6e) (w 0x17c34387b50a4e 0x3cc07a8109021a 0x16bc2c8880d01da 0x21604285b9010a)) (q (w 0x25c058868901dd 0x2034042809d0136 0x2c60e7881a810b 0xcf435182cb0e81) (w 0x55c3d981d50402 0x9c13182610336 0x170440985b30972 0x2d40b6821302c6))) (q (q (w 0x139407a805f019e 0x16e418c809b103e 0x149c3e085910ff2 0x16bc06985b7017e) (w 0x16ba09ec085101a 0x6520e7c13d0162 0x1722100c15702a6 0x87c110838107a2)) (q (w 0x108420f8239074a 0xb04198848f0912 0x81440785c3034a 0x4f40e782010f66) (w 0x3d427285b90632 0x16dc29387f9103e 0x32c05f809b00be 0x16442d787c101a6)))) (q (q (q (w 0x4f6042880d03de 0x18020e7c71f07a9 0x1502100c2bd0582 0x672101c3170632) (w 0xf4609e8205827e 0x139c29488130ba1 0x3441eac5db0b9a 0xf522a0c0b5019e)) (q (w 0xf5605a80cb019a 0x116c2b888130d5d 0xf5400784a70aea 0x15f21eac0b50a82) (w 0x15062e980cf0196 0x41c18c8787074d 0x14a42e883610582 0x17842ee85d909ce))) (q (q (w 0x1b4606580bb019a 0xe9c29488210ba1 0xb0408380bd01a2 0x1764273857106c2) (w 0x1c7e36885e10bba 0x1b4438f80cf0fb1 0x6a40d381410a82 0xf440cc819d033e)) (q (w 0x203409e81ff010a 0x1b46097881887a3 0x96416985450559 0xfac2e785df0bb2) (w 0x176c13b83ed07ce 0x3342e685d10da2 0x16402180b50196 0x2141e8813d00ca))))) (q (q (q (q (w 0x17c02c8125101a 0x1fca092c80d07a2 0x166c1f6859905a6 0xf46042813d0ea6) (w 0xf443a083ed095d 0x14942ce831901fe 0x1d4c2c9859b017e 0x7fc04280b5024a)) (q (w 0x32092c80d027a 0x1ff22a2c0cb0bae 0x187c320831901fe 0xf9c32185350c5a) (w 0x1a341814535800e 0x129c11c82770892 0x3c2ba87c301f6 0x87c0298065033e))) (q (q (w 0x85c0ce87fb05a6 0x1abc22d83e708a6 0x160408f81210236 0x2fc1f685770a6a) (w 0x15143fb80cf01a6 0x2d40f781250ae6 0x7ec0ff81f7010a 0x14d2090c80d027a)) (q (w 0x4743fb80d3017e 0xe405a85450aee 0x3fc2578740824b 0x2d41e8859d0632) (w 0x2fc29280d30b36 0x7ec090812502c6 0x21409e81f703fe 0x17c38d43d1901a)))) (q (q (q (w 0xf442c98165027e 0x7dc0ff81fb024a 0x4844068085027a 0x164c0f0882487a3) (w 0x7dc0ff81fb024a 0x20340908039027a 0xc6c2f144af810a 0x73c3ef867d069a)) (q (w 0x139c2e6827707ce 0x12bc021805300ca 0x3342ed85290ba2 0x164c2b881650176) (w 0x60c0c28039016a 0x7fc0fd8125030e 0x2034042813d03ee 0x15a20b2c3d10242))) (q (q (w 0xf440b280cb02c6 0x7fc0fb880d024a 0x48401c813d03f6 0x21609e83ed010a) (w 0x48622887ef0665 0x19aa092c2bd05a9 0x169c09ec1030582 0x141427185a30b3a)) (q (w 0xc6429441658b56 0xe3c1d741f78ba6 0xd3613b82a683ff 0x16ba1e8c2770551) (w 0x16400744af87da 0x81a29ac05f00a6 0x81e1f6808507be 0x1d721efc78906ed)))))) (q (q (q (q (q (w 0x1b543974545814e 0x34c2a2811d05b2 0x1a222a2c16d02d6 0x34c10d458180be) (w 0x161e2c382ac8da3 0x80c29883210c55 0x1b5639086028407 0x1c6e27e83c709f1)) (q (w 0x33c07780350435 0x3bc3e682188e3f 0x11b623687988e43 0xe6238fc71f0e41) (w 0x1eb43a647218546 0x141a397c2771026 0x1e1e2a485910ff2 0x3ba2b6c0590ad9))) (q (q (w 0x141c2c8856d0f82 0x1d6a2b6c5490f0e 0x964092475b81fa 0x16442c080ee8f0f) (w 0x1f0a3c8c0bf0f13 0x1cbc2dc47ad82da 0x33c25c819b0b66 0x19dc2e0802501ee)) (q (w 0x34c2db80f10046 0x16443e0856d016a 0x1e442c885810a4e 0xf8c19e45818f12) (w 0x31618880c48e5f 0x1e262c080cb01dd 0x16da062c0c50b71 0x3142dc81031046)))) (q (q (q (w 0x3b403f86d30516 0x15b410e816d0b82 0x1942c080cb0012 0x16443c4805309ca) (w 0x31434085c8818b 0x149a062c5810196 0x1c44369428b8f8a 0x1d6c2dc456d8012)) (q (w 0x17042b685b70516 0x1604065821d02da 0x139434380650086 0x149c2c8878900a6) (w 0x1604065848b018a 0x80e1018532818b 0xa2e20487210815 0x5b4150448b83aa))) (q (q (w 0x3142a44533832e 0x4ec0288194818b 0xdf42ae456d8356 0x74011819a86fb) (w 0x6b40d488088b03 0x49c09688068d03 0x1c32343c18d0316 0xa4c13347118ab2)) (q (w 0xe840c0814b039a 0x52e1d183ff07fa 0xe8a0c0c2bb0661 0x1a8415341cd86c2) (w 0x1d408b426785d2 0x10dc38341c98392 0xf842a44293871e 0xf9c363855a8743))))) (q (q (q (q (w 0x120c31c837307d6 0xc4417b8105065e 0x85c0af85550aba 0xe041c785490372) (w 0x152c114840b0812 0x14041d085630aa2 0xffe13b830087fb 0xff61fe83ed0a91)) (q (w 0x105221bc0c90611 0x9fc15944158882 0x1c86169879e8883 0x1d6e2f082f70a11) (w 0xfb42d582f70b31 0x1e262c8850507c2 0x1e462e382f70a0d 0x1f0e28182f70901))) (q (q (w 0x1f1617982f70a21 0x1f1428d82f50c6d 0x182c17c850c8a37 0x1f161c184aa8a1b) (w 0x1f3606680d10235 0x143628d850d0c2d 0x65a28dc3ed0d09 0x4e440447df806a)) (q (w 0x1f7e3ef819a8fdf 0xb4c3cc8795077d 0x5640aa819a8f2b 0x33c065851a82ab) (w 0xa2433247f78cf6 0x64c10e4665848a 0x2840de80f30ff7 0x1b2e02c86ca900f)))) (q (q (q (w 0x46a406c25908e9 0xc0a08dc0cf0196 0x126613b83390932 0x1f5a08dc11b01e5) (w 0x203e10c821b02d6 0x204e26f81070aa9 0x1a7a40dc3c503b1 0x1c3204bc0970136)) (q (w 0xd1c19f470d868e 0x6de0c581b6867f 0x1f223f1c0a90fc5 0x27404b47c987d6) (w 0x1eae05087aa812f 0x207a22fc00d08bd 0x4bc279481f8136 0x91e126824689e7))) (q (q (w 0x1f3a126c3450919 0x243bd4345825e 0x12e603284b8891b 0x1eda3bdc5d71001) (w 0x96c15547cf85a6 0x10c37c4047808e 0x15fe001857e8df3 0x132a1cdc2450735)) (q (w 0xc5c3fe480184ee 0x1cb4162873a8ffb 0xd241a583ae858b 0x181c12c864c9043) (w 0x4a41f581429047 0x50409c86cc904f 0xe6e1cd836e9053 0x992415c0bb0f39))))))) (q (q (q (q (q (q (w 0x1ba2132c4b90cca 0xe400f482d807a 0x1e1e3c384fa905f 0x9641b083ef05d9) (w 0x20c615d880c87df 0x20ce32683610cbd 0x3b23d4c3c70f51 0xf40b94835813a)) (q (w 0x4da0b9c37b06f2 0xc6421948378876 0x28405287d88867 0x20ee13f86ee9073) (w 0x111a35ec2d30d79 0x1baa41ec06300ba 0xfac2ad46eb80c6 0xe72420c259107f))) (q (q (w 0x196a1cec37b06fe 0x7b2421c64906c2 0x1202422c13f014a 0x190c003800b001a) (w 0x212605080f2908f 0x212e30a83c70c31 0x2032426c27706ed 0xf4306484f857a)) (q (w 0xfe2428c8390c1b 0x1ff42c746698cd2 0xabc1bc47fd88a6 0xb4c1dc48538762) (w 0xe540e7829e90ab 0xa7e33a82aa839f 0x180a1cac1b908bd 0x195242bc4f9057e)))) (q (q (q (w 0xe8a42cc659078e 0xce41b083bb0db2 0x5860be81608747 0x5f62e283c70b8d) (w 0x36236cc6df0ac1 0x8640ec816b00f2 0x1e442da4079842e 0x156c363838c81b3)) (q (w 0x4fc2a341d98aa2 0xf8436c438d888e 0x6bc0cc46d987ce 0x89c0dc82148f23) (w 0x66c0d5839490b7 0x27c09f805103da 0x217608c832e80a3 0xdea42fc1bf042d))) (q (q (w 0x152c0b686870e22 0x1c4634085468d0f 0x1ec430c033088d 0xf841eb4863803a) (w 0xe6412482a30816 0xa8e1f381270252 0xaa413783eb0f71 0xa8c0b686770086)) (q (w 0xafc1d284a90d6e 0x152409c83e7033e 0x151c0d6855f0a96 0x19cc41e43998702) (w 0xa8c2a5816d0cee 0x152409c83990a9e 0xe72151c547035a 0xa8c1cb816d0e1a))))) (q (q (q (q (w 0x6b42a481270a96 0xb7c0a542a38a8e 0x133c1f983f50772 0x18e422682090952) (w 0x1b1c1b083730942 0xe0c2ab85430a9a 0x1b642b185610aba 0x157a0a5c56507c2)) (q (w 0xfe41c08361075e 0x1a6c38a84c106e6 0x157a16fc56308de 0xfe436f836107fa) (w 0x158c04281ef07ee 0x95c121439783aa 0x45c126844306a6 0xee41dd8077059e))) (q (q (w 0x10242b286df070e 0xddc1b983810522 0x13042498639096a 0x71c0ea81d3072e) (w 0x155c2a1854d1012 0x15842ae816302be 0x5b41f5855b0d8e 0xbdc1f385470a96)) (q (w 0x21428083e10ac6 0x1de2a483ed0aa2 0xac426f82b90cdd 0x131c2a7841f00ae) (w 0x1d1c1fc81d904a2 0xe041d7855f06c2 0x18e41bb837304de 0x1ac4363855d0926)))) (q (q (q (w 0xcca121c55b0a96 0x153c02b85551026 0xae41f685511082 0x35441e40578766) (w 0xb2c2a9854f061e 0x15c174879b0556 0x15441f385610a96 0xae40cd804307da)) (q (w 0xabc14340578766 0xdcc252846500ae 0xebc1d983930702 0xfe436c83610abe) (w 0x90c24184c107ee 0x66c2ae86c705be 0x55c2a386b10fbe 0x7840f7854b02b6))) (q (q (w 0xbdc1f383eb0ab6 0x21428083ed0aa2 0x15e0af80770ac6 0x151a03bc12d0915) (w 0x15c058820b103a 0x2142a5854907c2 0x2c617b879880af 0xf5a0f0c22d1011)) (q (w 0x90e14582e50f2e 0x216a12bc681032d 0x162437b4291818e 0x8a40f042b18636) (w 0x158416982b10aca 0x154c1f385510272 0x3541f681ed0a3e 0x87c05a807b0186)))))) (q (q (q (q (q (w 0x158c02b8673043a 0x152c2a481bd0742 0xac616982b083c3 0xe320f0c1e10a8d) (w 0x31e2a4854b018e 0xac42a980d70719 0x87c1d085630aca 0x15441f38561016a)) (q (w 0x31c28f854907da 0x31e0f0854b043a 0x151c114822d0fdd 0x31e2a4854b018e) (w 0x151a167c01d10c1 0x31c0f682cf033a 0x8740f0854900ae 0x13426f40c78a96))) (q (q (w 0xb3e0cf81a5032a 0x1fc412c82bf053d 0x6ac1b0854f09be 0x1544021883d033e) (w 0xfb40ce81970ab6 0x4e412b855f07d6 0x158c2ac822d072a 0x15240dc81e10742)) (q (w 0xdf214fc54b018e 0xafc25583810706 0xb3c01b804d09be 0xb3e0f0883d0a9e) (w 0x69415f87c50ab9 0x15b438684df04d6 0x83c10f82cf088e 0x158414f86df0aca)))) (q (q (q (w 0x95c2af83a1037e 0x152c2a480c70372 0x83e0f0883d0a9e 0x83c1ca8189032d) (w 0x152c2a480c70ab2 0x15741c183a2841f 0x65433b855b033e 0x95c2af820f0d82)) (q (w 0x15940dc81b50ac6 0x6fc2b0829f0dbe 0xe842a58549018e 0xd841a2855e841f) (w 0xeec25d845706aa 0x156c343818d0d8e 0x4d409c8141072a 0x156414f86df041e))) (q (q (w 0x15840da83a10ac6 0x152c2a480c7037e 0x1a0440240c78a8e 0x6362a380c70a96) (w 0x15242a581b9042d 0x157c0c6c18d018e 0x83e1d0856306c2 0x95e2a580c7042d)) (q (w 0x62e121818b05c9 0x7c0d582a309bd 0x1564343839506f6 0x152c10d81e10a92) (w 0x20da135c547018e 0x1d3c1c280170246 0x7cc22b83a306aa 0x1b9425d823503e2))))) (q (q (q (q (w 0x9ac2ae86c70776 0x6342af8257036a 0x150c1a786fb041e 0x15841d085630aae) (w 0x152c2a480c710be 0x6361f58548802f 0x5e2a48017107d 0x1bec135818b003d)) (q (w 0x7841cf8547031a 0x1b7c10b81b90436 0xe8442f8561002e 0x5e2a58549018e) (w 0x157c388801f0a8d 0x85c10d81b9002e 0x15242a581e1018e 0x9bc1878552802f))) (q (q (w 0x157c121814a803f 0x152c0b6816302be 0xfac2ad83e1002e 0x640ae40c78a92) (w 0x111c06387110336 0x6e40de839503ce 0x58c2a480570ab2 0x662a5801702d6)) (q (w 0x66c0aec86303d9 0x15c40487110272 0x152c00b81630a92 0x15c0c9815c8317) (w 0x153a0aec0170a92 0xddc12c826f056e 0x57c34d863905da 0x21c40d418d802e)))) (q (q (q (w 0x10ac26080ad07ee 0x7d417b8101031a 0x27c0d7850109be 0x7b40cd808f004a) (w 0x15742a48057027e 0x5c2a5854702da 0xf4c161854e810f 0xf1415083b3096e)) (q (w 0x154c03c8135031e 0x1ec06180d503da 0x15640c58087088e 0x5ac0b1854900ae) (w 0x8640ae801702da 0x154a0c5c5470a96 0x125406a86e110aa 0x4d409f8355088e))) (q (q (w 0x152c00b816b0a92 0xfdc0c684c083c3 0x9428081f505ee 0x1ec0d9844700a2) (w 0x7840f6819b011e 0xd84094828b078a 0x62c2af80c70296 0x156400c821902ba)) (q (w 0x5ac0b1815f00ae 0xf842b185610aba 0x156c36383ed0aa2 0x151c0b6854907d6) (w 0x78200cc0170a96 0x3540f68079078a 0x21c223807b0186 0x5740aa836d1012))))))))) (q (q (q (q (q (q (q (q (w 0x58c2a480570432 0x152c00b854702d6 0x1461af85630ab6 0xdcc15c83810e61) (w 0x1254232849f0556 0x153c0ec82590936 0x5541b580630086 0x6f41ca80c7088e)) (q (w 0x641af80510372 0xfb42ad85510d8e 0x15242ac83eb07c2 0x15740b5816302be) (w 0x5c2a5854702da 0x8bc28f40198ac2 0x8e41fb80f70dbe 0xbdc0c684490982))) (q (q (w 0x67c28086c703ea 0x9404f855b0ac6 0xf840478581003a 0xfb40f6855107d6) (w 0x15742a48057027e 0x87c2b0854702da 0x152c00b8019041a 0x1124128818c80a3)) (q (w 0x3dc2af82390e8e 0x8bc114851f0e22 0x152c2a3816d0aba 0x7d40cf821f002e) (w 0x15241f0856305ee 0x1a6c058855280f3 0xfdc18884c10e26 0x21e2b286d9083a)))) (q (q (q (w 0x14040fa82f700f2 0x7ac03f80990336 0x6410f8561011e 0x1b1c0b58051088e) (w 0x5c2a5854702da 0x1e62a483e10ac6 0x157c414839b0541 0x63c40482290296)) (q (w 0x58c0af85590272 0xd3c00b854b02da 0x152a04fc54907c2 0xf842b182f7010e) (w 0x7c1bb40878a92 0x57c34d86390162 0xa439c401f802e 0x10ac26080af07f2))) (q (q (w 0x147c40480f7003e 0xbdc043822f0452 0x1e4280819103ea 0x7b4047807f0132) (w 0x15c1f08563013e 0x15842ae81630a92 0x64108820d043e 0x1b1c0b58051088e)) (q (w 0x5c2a5854702da 0x15241f68551107e 0x1bda00bc54907ce 0x86200cc32f0cfe) (w 0x294281401f8452 0x1c08e40518142 0x20042e74057801a 0x176c2ef85d90ba2))))) (q (q (q (q (w 0x17e413b861a80f3 0x15f418c857a810f 0x1c2be409f88b6 0x16ca061c00b001a) (w 0x30a063c5c107a2 0x1c22740c38c5a 0x52e31d800b001a 0x19120aec00d0fe9)) (q (w 0xaac154825904ee 0x63602987908317 0x3b20ecc12d0e65 0x7c605f81e18e3e) (w 0x3ba08bc415022d 0x2f420241f380a6 0x3e607c87a6841f 0x85e04780b50d4d))) (q (q (w 0xec211ac0b501e5 0x74c2044243871e 0xce41df425783aa 0xa7e08480f084d7) (w 0x1eca150c7d10435 0x872113c2270456 0x1002151c219097e 0x18c0ce42c3862e)) (q (w 0x13ac15d84f680c7 0x4643c542018402 0xc5c23642cf8642 0x58c0d3819885bf) (w 0xdae20d850685cb 0xdb60d581390335 0x30a02bc00b00ad 0x5721bec22d0452)))) (q (q (q (w 0xb9c3a5415d8c82 0x16a43b785a2870b 0x18921c3c59b0b2e 0x13ba1c6c659062e) (w 0x11621c9c4fd062e 0x7a18ec31f063a 0x2e218fc00b072a 0x137205cc413085e)) (q (w 0x111a1cac0ff020e 0x3422a40998132 0x10221cbc00b000e 0x15a1ccc3c5043e) (w 0x14020acc1590306 0x1c2bd439b820a 0xe5a003c00d0016 0x187c00343978c7e))) (q (q (w 0xe7617a8512800f 0x15e431281190c4d 0x17a431485310c56 0x185c42584008233) (w 0xe3c0b943a18c32 0x189416f865482e7 0x91c3d243a38cb2 0x32419584370432)) (q (w 0xfb41f086168193 0x177409e84e6848f 0x1742195c5e10bb2 0xe0c0e641f783ee) (w 0x73627e84f509ee 0x192432283c70fcd 0x173a1d2c6470c9a 0x1d8a1ddc50905ea)))))) (q (q (q (q (q (w 0xcac28443d1814a 0x1f8c236857a8657 0xf4e050808f08a6 0x1fda028c09d00a1) (w 0x74c03b43d785ce 0x83e085820e80ef 0x73a1fac8210d99 0x4540b041cf825a)) (q (w 0x5860658806822b 0x462064c22f0191 0x1ea42c741198c3a 0x114c22d800f0902) (w 0xaa615e82a887fb 0x184a20ac03708d1 0x28408e43a38746 0x9243c0441b814a))) (q (q (w 0x92636982dd05c2 0x106c20ec11f0439 0x3b43ce801d082a 0x114a215c0d301de) (w 0x1abc04f86850ffe 0x12ca217c0cf016a 0x21c265444386c2 0x1052043c5f90c36)) (q (w 0xd441dc44658012 0x11e4226820907e6 0xd4616982ff0d7e 0x173a1f9c1b50429) (w 0xc6c294448b8eb6 0x209c0f644958ba2 0x96431041d183a2 0x145224fc2ed0f32)))) (q (q (q (w 0x1922250c61105ee 0x216419a864d078e 0x210a19ac8150e36 0x11341fc8833078e) (w 0x114416084870cda 0xcd41c9838d08a3 0x139c22185d2866b 0x174a1c6c5dd0bb2)) (q (w 0xe34221c5cf05e6 0x12ae00087928953 0x141429283c701f1 0x3e62d485ad0b3a) (w 0x12de2f086690ba5 0x1d6225dc1910565 0xf1c1b082f90582 0x176428485d309ce))) (q (q (w 0xbcc06142f98bbe 0x1782061c577108e 0xc8442e44438886 0x131e0b18056897f) (w 0x7361b087050399 0x17842f182f90bb9 0x137609c87de85f3 0xa86067820f0541)) (q (w 0x59226fc1f50a05 0x3e20b2c50503ea 0x151c0b2820f0d8a 0x13ae28680f98ad2) (w 0x4a4093810b0461 0x7b40a181650432 0x151c05080cb0f3a 0x4a439444f7837a))))) (q (q (q (q (w 0x7b408581430432 0x6f405080cb0f3a 0x13ae27b84ea8287 0x59227bc0cb0f39) (w 0x1e740e982310216 0x151c07c80cb0dae 0x14342c984eb03b2 0x794115821481f3)) (q (w 0x1b2c38c819d0366 0x856067805902d6 0x33c07980ef021e 0x143419a84df00b2) (w 0x7341d2422b81f2 0x12140cf841f09a2 0x79409081950912 0x3cc1408283043e))) (q (q (w 0x16423486d1043a 0x3a090c0d302d6 0x143409084df08a2 0x802090c22b01f2) (w 0x7d4234866d0502 0x48442c851708aa 0x486286822b01a6 0x8cc28e86f70a31)) (q (w 0x1e6442141cd83ea 0x7341fb83f91096 0x46434d84d1089a 0xcbc2418485090e) (w 0x3bc047810b0406 0x10ba115c50d01e6 0x23c1d14335817e 0x143419a80f30456)))) (q (q (q (w 0x79415081948457 0x14c079816b043a 0x8ac06980f31072 0x5c07c812100a6) (w 0x2840b081ec8243 0x114442c4161837a 0x14c100866d0e36 0x32c0f780f30d4e)) (q (w 0x5c09081610142 0x14d2090c0f90a1a 0x4142814201820e 0x80407780cf0457) (w 0xe6c27b839b01ea 0x3e409082a181ea 0x42c415857081f3 0x5c25f8529041e))) (q (q (w 0x172c2b785df05f2 0x14342f185dd0baa 0x414284412181f2 0xf9c07c812105f3) (w 0x486085879c81f3 0x16a207cc3ed01f1 0x159c2ca85a7059e 0x138c29285ad0b3e)) (q (w 0x3b402582cf8212 0xb3a025c547019e 0x12c2b486ab0286 0x12e2a3809d010a) (w 0x12b422d8535053d 0x10d42c783c7097e 0x114c227843f0222 0x21404e81610d6a))))))) (q (q (q (q (q (q (w 0x11520a1c04b002e 0x27414fc1610d6a 0x50c167c085002e 0x3c20a1c0f90096) (w 0x80607a809d0402 0x12c0a1801702c2 0x1d2a025c0f9010a 0x1ad428d414387da)) (q (w 0x50c00b809d02c2 0x3e4042804b05e6 0xe6e08686aa8097 0xe8e07a86ab0401) (w 0x164c025c3e70095 0xbcc1f685ce874b 0x10d60298742885f 0x41c0d283ed0951))) (q (q (w 0x5c04e843509ce 0x1dc416144518bba 0x11441d242c3862e 0xe32025c0f90096) (w 0x166a07cc4e7034a 0x2c417580cf0b0a 0xcd2058c08f0d22 0x2c407987530196)) (q (w 0x15418883d70b32 0x1a6c34585970cce 0x19ac26084c90576 0x4140fa816507f2) (w 0xd842d485470a0a 0x12cc27140b18b46 0x33c41a41658cc2 0x151c1cd810d0ad2)))) (q (q (q (w 0x138c0838164871b 0x168c1b080b1071a 0xc7a058c3e70286 0x11b20b2c21b045a) (w 0x1643ea422d8632 0x5ac35a80cf071b 0x4f429a87d88737 0xe9628184df089e)) (q (w 0x8bc1ebc053021d 0x32c10c80f301da 0xe940de80a108a3 0x694259439b8736) (w 0x10d4227800f06c2 0x21404e81610d6a 0x1a12007c0170736 0x21404e81610d6a))) (q (q (w 0xe6e1f682f30a1a 0xe6c00783a30541 0x3e02580b1002e 0x1a9c22080bb03ed) (w 0xf408e841b02f2 0x4d40cd819d034e 0x1ef4396825106ae 0x14c15c82bb0b9a)) (q (w 0x7d419584b70cd6 0x5c2ec83610a12 0x27421a80f88163 0x3c00b85930162) (w 0x3e61f684428163 0x20d410080bb0a51 0x2c407a82f901fe 0x3c2c9801701f2))))) (q (q (q (q (w 0x43c0d58194801f 0x3bc0b2822f03ca 0x33c02c880f043a 0x18fc050845502d6) (w 0x11540de84508163 0x5c16780b10d6a 0x12c00785dd0b4e 0x5940b3831e801f)) (q (w 0x2c611781f08097 0x86c10c81bd0239 0x26604e809881f3 0x59606580bf08b5) (w 0x140c223809901d9 0x2f404e84fe8133 0x5b40de821c8357 0x47c08e821c8543))) (q (q (w 0x2660828098859f 0x8aa17cc22f01f1 0x1ae43f642018402 0xc7e00785aa8457) (w 0x8b4195c3e70cb5 0x185c047809d0a1a 0x3c2b183ed0d6a 0x20c43024357863e)) (q (w 0x1ad410782148747 0x3c1ab853f0ac6 0x14341d14215863e 0x11a4047809d0502) (w 0x158c1f686b50c2e 0x5ac10e81bf0012 0x195c32582150c52 0x1e1a0dfc31f001e)))) (q (q (q (w 0x1434302804300a6 0x185c04286a701e6 0x158c1f681610142 0x192c0df8481042b) (w 0x3c2f0831f001e 0xc7e02c867a837f 0x158a1abc0a10d4d 0x17840df800f019e)) (q (w 0x32c2b143a3801e 0x6fc00783a30902 0x12020dfc00f0bc2 0x12021d1c0cb019e) (w 0x13ec2b1882b041e 0x3d407f81070a7e 0x1662007c00f037e 0xad434d825105da))) (q (q (w 0x43c19782c90906 0x3cc047809d0a1a 0xe1a0dfc05b01de 0x1d2c2cc832f0d4a) (w 0x27408741bf837e 0x5ac35a8439031a 0x166c18c85248593 0x6fe16483e7037e)) (q (w 0x11b43ca843d07e5 0x16a42d285990672 0x424047850d0b46 0x1ba43f580f3007a) (w 0x9dc36d42c980b6 0x16642cb84e304b2 0xe962d1874b0b4a 0x1f521f9c1091069)))))) (q (q (q (q (q (w 0xb24228c0f3007a 0xf9c0df805b0dd2 0xe3435a42c9801e 0x83c16483a502d6) (w 0x3ca164c00f037e 0x5c4380821d03d2 0xb261f386fb0592 0x1c6414881a9000d)) (q (w 0x166c0b580590d96 0x5c00781bf0592 0x57c38541bf87da 0xb2601e878c8523) (w 0x742026c04d0f21 0xb4c34741d18986 0x9bc2d48599087a 0x8c6118838f06f2))) (q (q (w 0x16a421e83230b59 0xbe41f9850503ea 0x6140bb81d10462 0x50c07c821d043e) (w 0x15a40de80a107da 0x8c637d800f0a8e 0x8c2135c2d304d5 0x8841fe4231837e)) (q (w 0x2140b0858f08b6 0x3b40798053021e 0xc8e101801707a6 0x1b5438d82bd0315) (w 0x14c0e688151096 0x1a9c35b84d10086 0xf4c241848501e6 0x4920c5c017065e)))) (q (q (q (w 0xe4c30388230086 0x284090835701e6 0x62c18b86190b1e 0xe6c00b832307e6) (w 0x1dbc2ba418b802e 0x58422784530d0a 0x1a6c029810f010a 0x120c07986a701da)) (q (w 0xf5a0e6c32f07a6 0x5843ce80f3010a 0xbe40e6809f0142 0x8c40df818b002e) (w 0x62e1cd8016813f 0x27e1f68231013e 0x736150816d0839 0xf9c0df8231013e))) (q (q (w 0x14c09284ee813f 0x17dc07982590086 0xe6c1ab80a10c12 0x188400b859b07da) (w 0x27e04f81bf0af6 0x176c1c081150de1 0x68438383ad0472 0xd7c1b2824d0572)) (q (w 0x19e427383c50796 0x83c2f183f707f2 0x108438a84830982 0x7dc18a831703ea) (w 0x11bc34d83110626 0xbac3a8850908e6 0x3cc169808f013a 0x16421c85cf0886))))) (q (q (q (q (w 0x17642ef8017063e 0x164c2ea85cb0ade 0xf9c04f800f0056 0x4560d684dc8057) (w 0x73a0d0c09f0b25 0x5ce0b98703030a 0xb0c0dfc2331029 0x177c2f183c7062e)) (q (w 0x17340218078839f 0x5c1ab80a101e6 0x6842e782f30ae2 0x132a03cc09f0056) (w 0x28407985cd0086 0xde400b826f06ae 0x17642b885df071e 0x8c617986fb039e))) (q (q (w 0x6b409c88530335 0x75c00682850467 0xe3c1bc82930d2e 0x173c1188078850b) (w 0x3c0d0802b013e 0x65a015c3e707da 0x174203cc1ad0272 0x11a2015c09f0056)) (q (w 0x1b4407c803d0012 0x6861b480f8813f 0x8c613f80670fc1 0xa840e6828308d1) (w 0xb0e0fa86e2839b 0xfcc16585050772 0x1dcc2928311086e 0x168c19c83c70f4e)))) (q (q (q (w 0x5c2d485a50b5a 0x11a401b845085d7 0x3a441c43138012 0x92c14c83d881d3) (w 0x1a9c1858287048a 0x92e215831301d2 0xff4087808502c1 0x3cc029824b01ca)) (q (w 0x87c175831301d2 0x3c00b842b013e 0x8c42b4424b8056 0x1dd4184830b0652) (w 0x1dcc3d383110a4a 0x16b404f83c7043e 0x92c0e685470b52 0x50c0e6c3ed0056))) (q (q (w 0x90a0c5c1cd0316 0x1ab4033806d00d6 0x5c420d842b04fe 0xe3c38183ed06f2) (w 0xa421680ae80cf 0x7d40d8807108e6 0x141408782ed0572 0x23c04e8259101a)) (q (w 0xa0401880f30b2e 0x16640048469082a 0x15a2014c5470856 0xa2018c777037a) (w 0xfb42d0804b0192 0x151c03385a30062 0x62c015800f0df6 0x58416740298286)))))))) (q (q (q (q (q (q (q (w 0x3cc029810f010a 0x5c189842b01d2 0xa40d0822f07da 0x164c014c02b0316) (w 0xf1c0df80188063 0xee4161850880cf 0xc2429482cb07e6 0xce403383110642)) (q (w 0x178c2ed8017078e 0x139a035c5d90bbe 0x173c12c80eb057a 0x15c41f685cd0242) (w 0x14a4137828304fe 0x19c18883210616 0x17642ef85e3002e 0x10bc015802900d6))) (q (q (w 0xe6411c40678052 0x123c21081f50e6a 0xa1a035c487089a 0x274036c6b30d4e) (w 0x9b40cf806b0a12 0x176c19c83710702 0x1ae241863904de 0x9b420d819101e5)) (q (w 0x1ac1c787030506 0xc3c1e08311065e 0x175c17983090e7a 0xdc01e819c80d7) (w 0x1b403f81eb0ae2 0x173201bc30b03ae 0xcbc16284830166 0xb2c2ec8311060a)))) (q (q (q (w 0x1c1c14982e28167 0x5c03580b3006e 0xbcc37d85d90bbe 0xc403383ed0b9e) (w 0xa6014802b001e 0xae273808f109d 0x5a014c3e70051 0xde0148031819e)) (q (w 0x19e2bd87fd0d09 0x19c035c0cb002d 0xa401b83ed016a 0xdc0e785d0806f) (w 0x111a01bc037085e 0x19e06980d501ae 0x5a059c0d1002d 0x2ce05980c98e4a))) (q (q (w 0xde014803700ce 0xa41f68335002d 0x146a090c02900d6 0x48417980290062) (w 0xa4033802900d6 0x1eec24987dc8063 0xcbc1ea81350906 0x7dc026819d0672)) (q (w 0x164c2ec85df0bb6 0x36c01c80330076 0x1a4c018800f0052 0x10bc00b80310052) (w 0x1f3c294404d8062 0xfb42e785df0ba2 0x13421780b50176 0x13600b80310052))))) (q (q (q (q (w 0x63c003825703d9 0x8cc34683f50602 0xa6c197847d0906 0x1ec14282f30622) (w 0xfb408e85cf0102 0x1bf41bc834504de 0x1341c7870302e6 0xdc37d8029016a)) (q (w 0x322003c031001e 0x2cc014403781a2 0x1ba2003c031000e 0x1a014c03b0066) (w 0x414282400787ce 0x3d42a380ed013a 0x41c08284da8063 0x3d404e84050077))) (q (q (w 0x3d43ce80ed0132 0xc60188006809b 0x19e06780ff02c9 0x3c407f81050355) (w 0x164a019c0f50066 0x151c018800700ce 0x1c02680168063 0x3c4029839480cf)) (q (w 0xcc100807b0176 0x1c033801701ea 0xc62d580078062 0xc5c32f804b0bc1) (w 0xcac08a864308da 0x185c047809d0a1a 0x1204018831f0d66 0x1c314804d001e)))) (q (q (q (w 0x192c10a85e08067 0x1340198031000e 0xc7c18985e08067 0x1c240803107ce) (w 0x13410a40338066 0xcc018864b0bc2 0xce0038563000e 0x66c0ce8157098d)) (q (w 0x1360b5821c8097 0x19e00480d708d1 0x1ae1ec834909a5 0x87203dc1f50e45) (w 0xa04033409983d2 0x2ce3b485a880cf 0x32606580cf08a9 0x48628780f70a61))) (q (q (w 0xec288810109e1 0x17dc15d86248077 0x50e0d7819a826b 0x8640dd816308bd) (w 0x5ac08e41738436 0x3b41eb80f28317 0x47c00e819c831f 0x13e200ec1bd03ca)) (q (w 0x42c07641ab834a 0x33c33841b1817e 0x6fe004882e8377 0x3ca0e6c2bb05a9) (w 0x7a40dd41cf8e3a 0x6ee38687ad0d6a 0x35606a807f0da5 0x75e1df876b0605)))))) (q (q (q (q (q (w 0x8720f4c69d0e69 0x1f440ca41dd83ba 0x1c6438b800a832b 0x72c08b41eb82d6) (w 0xaa208bc3bf0772 0x7de15e83310d72 0x8063f686a10edd 0xf2422281c90779)) (q (w 0x9e4138840f0dba 0x85617987b68393 0x6f407c81d10545 0x74609f811a81f3) (w 0xf1415c83630eb1 0x9d4397872d0676 0x10cc165826f04fa 0x85617382f3042a))) (q (q (w 0x7de188826f03ed 0xb72118c2d30605 0x12ec0bb42338fc2 0x90e0c182c90512) (w 0x5e4001805d1059 0x11741ff405d82ea 0x1c343974175894a 0x10c11a424b8786)) (q (w 0x1fb211ac4cb099a 0xbfa136c3730f46 0x16ba13ac3730946 0xb4c177427d87c2) (w 0xde414c847c8503 0xa1616083308507 0x1c0a144c2bb0665 0xc8400c429982da)))) (q (q (q (w 0x17242e385b90d46 0x16ba00cc5270b8a 0xa6c2c640c5818a 0x1b442a440218042) (w 0xcbc1db83de8583 0x15142da82f50ea2 0x9bc07a85b90622 0x5f2161c15f0b8a)) (q (w 0x19f40a285c907ba 0x5e43778581024e 0x141c16183c50dda 0x1b4032808f012e) (w 0xf414385c1060e 0x1274241406d8536 0xec42e182850706 0x3cc02a82af09ca))) (q (q (w 0x19f40e185c900fa 0x135409681870306 0xf14036817b02ee 0x9bc07a85b90622) (w 0xa1c0af85c1060e 0x164202ac29b007a 0x13641ae406d80ca 0x203c160802300aa)) (q (w 0xf8c09985c7060e 0x16e41978487089a 0xfa41ee809701b2 0x6202ac0f50622) (w 0x15410f80e5058e 0xfa41ee85bd056a 0xa6c14380f507c6 0x87c00c4055812e))))) (q (q (q (q (w 0x97c4078327064a 0x16bc2c8805504c6 0xf8c1f483dd0b7a 0x3cc14d828701ea) (w 0x1b418380ef060e 0x164200cc29b050e 0xc1c00c85af091a 0x8c3eb401987c6)) (q (w 0x1a7a02ac6770922 0xf9405380a3091a 0x12341f1815080db 0xd04379412d82d6) (w 0xf8c1ed824b04ca 0x1eac197414580ca 0xc44252868b0b72 0xce4379826f06ee))) (q (q (w 0x3d42df82650dd2 0x171410e815f01de 0x1f5c34f807f028a 0x1542e0806d101e) (w 0x1f043538065025a 0x16f400c824e82a3 0x16dc11685b88033 0x3d407285270032)) (q (w 0x67c11c401981de 0xd6c239819b0842 0x1bcc2db84b90f32 0xf7406c836b0032) (w 0x1fc0a285c502a2 0x25c34f87d7043e 0x203c07a85b500aa 0x3bc047806d025a)))) (q (q (q (w 0x6603287c10d4e 0x3961d581550365 0x4b61f1813306b9 0x1a2c2dc82f50665) (w 0x171419c8377094a 0xae428385b501ea 0x89c0b941458b7e 0x5462de81ad021e)) (q (w 0x5442e1813d0b71 0x5141ed85c706d6 0x1704072812d0b7e 0x9bc28386a700aa) (w 0x3bc03784e5056e 0x1a943cc40e580ca 0x16ba096c2f50666 0x18c0c1815f01ca))) (q (q (w 0x26c01285810dd6 0xc3538727014e 0x9407380c4804b 0x194069883a8137) (w 0x19433b85ae81cb 0x516346830081cf 0x3d405a874d0b71 0xadc2db82b904de)) (q (w 0x9405f85270dfe 0x3c407380270f7a 0x39e2d780650136 0x17141ed82150b8d) (w 0x120c34682ff05a6 0x6dc40185b90662 0x442b585bb0572 0x26c07880f5016a))))))) (q (q (q (q (q (w 0x16d42db80bf0a4e 0x16fc032819b04c2 0x84c10885c104c6 0x34c25c802700c6) (w 0x942d780e70006 0x170c1ed806a8137 0xdd419c83830b8a 0x172423d871506ee)) (q (w 0x9bc20688030602 0x90c1598021053a 0x66c0af82110136 0x98c01385bf00c6) (w 0x12e4332852704c2 0x16bc06980bf0b6e 0x9405a80e70b82 0x16ba010c0650006))) (q (q (w 0x7a200cc0210032 0xdac19e82ed078a 0x16d428385c701b2 0x9616d86d28043) (w 0xccc11682bd06cd 0x9e3cc86a501ea 0xc4420582250b5d 0x172413883c505fa)) (q (w 0x24439b86dd0e6a 0x15ac2dd850706d6 0x722035c5c705a6 0xc643a0868f016e) (w 0x171c03581090a4e 0x16fc129825b07ba 0x12d4226876f0f36 0x120c243869b0d1a)))) (q (q (q (w 0x3d42b585b10b76 0x1db2013c02705a6 0x9c199832f057a 0x1bf4246402781ea) (w 0x1e842d785c10f5a 0x149c2728319057a 0x1bec2838109021a 0x9c3e487cb0b7e)) (q (w 0x642d982fb05a6 0x8ca013c3b50b72 0x34c187830b05c2 0x1fb42d7826f0086) (w 0xb9c1da86b7054e 0x1cac2e0406b84b2 0xbbc04a8491002a 0x1a6424b80730106))) (q (q (w 0x1ab4230805f0d12 0xb2c1378097054e 0x34c3798765091a 0x16cc12c8507076a) (w 0xc7421485af0032 0x1ac24183310622 0x43429384e5057a 0xbc42df85070212)) (q (w 0x16c42dd87c90f96 0x3d42dc80190b66 0x7da00ac0270b6e 0x1ab418783090086) (w 0x12443bc807d0106 0x1d6203ec0d3061a 0x105c1af84590792 0x64c139827b06ba))))) (q (q (q (w 0x874154825104a6 0xb2c041804305d2 0x4cc36980730fc2 0x11c03e85c10492) (w 0x16ec2d780d3091a 0xb9c1da856b0b62 0xf742e3869b0d6e 0xccc241806b0b7e)) (q (w 0x16dc15e80f5002a 0x642d985b9004e 0x15406a8248802b 0x16bc06986ad091a) (w 0x16dc00a84e500a6 0xb9c1da8019004e 0x1fe43448744802b 0x3f428385270d52))) (q (q (w 0x312013c5b90206 0x28c3444015802a 0x16ba023c0ef01da 0x542da80470f82) (w 0x11c02f87da808f 0x1392023c0150b6a 0x205c0af85c3031a 0x1c5424183770302)) (q (w 0xce41ff847b0d1a 0x1eb418c85c104ee 0x16e42d780d30b6e 0x16cc1f485bf067e) (w 0xc02380f50032 0x16d405380f3016a 0x2ac05f002a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,9150620989088540336225),(5,1026919682631073931),(6,1026919682631073939),(7,9150666050926625734753),(10,819751350120112215),(11,158),(12,113811668721823),(14,56524034381555443589898378),(15,1139513522210095258),(16,41210814522696749901973795596864634902),(18,73450877604216796861325450),(19,66195404026961683982589969),(20,8486466158036507517062),(21,3772902087696204856000590937448480),(24,9150620989091224797281),(25,9150620989089882620001),(27,986390583647101062),(29,10201727009),(35,819751350187581555),(37,68915671633582329186009230),(38,842270998598467723),(40,824246153117777944),(42,6715403060185301671965),(43,1026919682631098536),(46,70730646913613845308473515),(49,932341341542989959),(51,8929210537655454359691),(54,64986662706321235633193111),(59,1139542662825058485),(60,1085468127255675049),(61,37783396492986990253547545),(66,1515673),(67,4422075359652815110169665919967246),(76,842273747041992855),(79,4908885406505379406583762569609350),(88,1139513520800653469),(89,1135040158682259573),(92,19948530528354027813552134),(97,9150548929847785488473),(99,100953939941889617062133774),(100,8855279415932480438384),(111,703177750965524787600633831443),(114,542280306608327932596611932298),(116,6752296549433843310730),(117,29319698112943136233275424),(124,41874475130959381266519405330233901190),(136,80273610948643),(138,1085468127255666827),(139,7504776309786915115847247598993426),(140,58657297095320941465881648524662882392),(141,6899834472126385078406),(142,94018043199622),(143,98416089710726),(144,981870490875019297),(145,14499591230488700059682),(146,29319698108434585984573454),(150,284755528844462396549617623062),(154,8855419053355559501905),(155,161630893957126),(158,36574175471427282584936465),(161,1085463728604979342),(162,1860037229746405402),(164,7261357683376656222094747609677830),(165,1035926881885814886),(172,1049464069583937707),(174,1089970077414260850),(176,6899911046515867771027),(178,6899798441129537486876),(183,1058442130840871051),(186,13392818133256905547802),(187,1053937981860438154),(188,1053944578930204810),(190,1117025760709681269),(197,842269349062525062),(198,1085463728873529489),(199,6457076583911337951382),(202,623978908149531051570102501518),(208,6936818045462168944774),(213,1089950282312196145),(216,842260552030011537),(221,71032435610619941236367519),(223,96768768565387),(226,1089973376486105234),(230,34155733468823776454246414),(231,7637668204628749254806),(232,56524034363536646295699598),(235,34760233285631686878838810),(236,136351858401432),(238,842274847426166938),(240,846779545021571226),(245,68915671611061580860604555),(248,846779545021571229),(249,788217906391629969),(255,1139543212648366256),(256,284757342233196325944519417870),(257,138553096110173),(258,824254950485901447),(259,1761465),(260,3449203),(263,87421711687819),(267,932341340803653655),(273,963865984279191577),(274,6973711533054597242971),(277,13023865234634687766542),(280,12765664862997775466522),(282,3225274543752818964565806073634890),(291,12281905238),(292,599233709255209296722970951818),(294,2454431560583041301546289728946210),(299,139104060121269),(302,12322888955985366491143),(307,26599578134329822517215302),(309,111829881547431942942285874),(310,2190765187496243285937433220562958),(312,2028466290842674116885172300431366),(314,267427390867293050354706759706),(318,2039994),(320,12618090910408099020822),(321,8707921672962785812686),(324,12987016787981637378080),(325,9335151511563211866284),(327,1504253408134668358),(328,1630433368712503394),(329,1139543212648267957),(331,126941195970631135958482956),(332,9335137998015013806255),(335,4868241350068433632791428345151600),(336,8670811988390866796691),(337,9298001285247925452954),(340,12322861933837510909966),(344,309521584070549423609386082330),(356,114363102224523),(358,1349335297463611990350640413746811213680492578),(360,37783396492987540009615416),(367,309519770017737215563647942678),(370,842269349196734606),(380,76471457997153916479946886),(399,7932924206644854997131),(415,1859799),(417,100949254004974105169363023),(422,12322906976431257542726),(424,2454458798891384087102366346305562),(437,136351656902713),(438,824254950418817166),(439,1117020816129196200),(446,1139514622124294240),(447,129207784546474),(450,136351119515735),(451,846824135369770964982606528599),(453,819742553893200006),(459,1080962878159519856),(462,8486186877131357364311),(464,940910601334199779885021052988),(465,9150427321111833264248),(477,963872585040011353),(488,824246703410520199),(503,299615645461891783585207615510),(505,824246153520562329),(511,12765628834750780792858),(513,37782916774058281973399612),(515,1062978719844114637),(520,14499438098204019736582),(521,14647012050793696149510),(524,14499591248083033849922),(525,824252750724522122),(527,3481969),(528,3547457),(529,1094477526070542490),(534,3547417),(536,3547421),(537,29319808829433623911571482),(538,788217356233130129),(540,788217906391629963),(542,6973711528656550731867),(543,80273610948709),(544,1058466322915647630),(545,136353804664921),(551,1035908187906162790),(553,1089951383434608754),(554,1080944184179867760),(555,3481959),(557,702641815480746012),(558,3514715),(559,1026919683100868776),(561,3481935),(562,73148092724462484783751307),(566,284755528881373903497283764246),(568,3514711),(570,29319698144468883111936022),(571,3416411),(576,1116972981198831736),(581,1117010367815549017),(582,8929066404873044705419),(584,1058448728716075162),(585,3383655),(586,981886983818158173),(588,2332742054721546701969483549163546),(591,846820508149126327687409426454),(592,8634040080387332194393),(595,1053922586415644778),(597,19949194714727321077628934),(599,1761466),(600,32342381650910976496189482),(609,102816753819802),(610,114363102093451),(614,284757342233196325944452268058),(616,3416445),(624,846779546229530781),(633,9335169526511208620205),(641,684627416971264024),(646,136353804386393),(657,1022417731398590602),(665,623994626140594960057253593254),(672,87421577379936),(692,95667310641286),(696,102264380407942),(697,98967724851368),(698,927821796849270862),(699,963869287847886934),(702,80273610948704),(703,981886983818403975),(707,27808651527896491276943374),(709,309519165923766794971811274812),(774,7490202348875288789131),(796,3383659),(817,113813010628689),(821,299615645461932312132019552281),(822,36574286124865180886564896),(826,3023183),(827,1058448728514674830),(829,968374535870169230),(833,932341340871843994),(834,963850593868234838),(837,3514721),(838,3383643),(839,29319845736440270149992480),(840,824254399991963786),(842,87420771762254),(844,3449175),(845,3383639),(847,100065357152390),(849,136353804632153),(850,2892119),(851,932341340804694166),(854,986391133402873998),(855,842260551895662682),(857,788217356300238987),(858,842269348257251467),(859,3383631),(860,2892111),(861,113810124980367),(862,34759975017706604842237978),(863,34760011924706101771681818),(864,1040432130981970062),(865,842269348726947979),(866,138550143320125),(868,1053905541636317280),(871,76171219020309195453202601),(872,986391685037899935),(873,8634062630277010899082),(875,846779546565034131),(883,933974),(884,8486466158039661658246),(887,8633913992245169733770),(889,990912328639144095),(890,1094477525197996179),(891,14020088512500852293692),(892,87421509361679),(893,16242229475),(900,2039894),(902,1859767),(903,986406529451376787),(906,3481963),(912,34760011924705551143452694),(913,37783396492986990253768733),(918,936862535503962271),(923,113643639274792352479641625),(925,932356186829086879),(927,986391685037965471),(928,29319845736440270149648410),(932,932332544376094859),(933,136353804566617),(935,13208413754460270772294),(938,29319845722928921377816598),(939,1252084810592174086),(942,788217356300238983),(943,76473450479738995181469900),(944,284758853980834210783664201807),(947,824246703410495623),(951,103367400792108542938767439),(956,1089975025887764626),(957,102266662387880),(958,1058449279075721355),(959,12618036865563303231567),(961,9334903784443359903912),(962,87971601760283),(964,11678187609),(967,824239005419749478),(970,34760233285634986286137366),(973,12618090910408166268998),(974,824246703410593939),(975,27808651550416138681237526),(977,2974031),(982,71032730812578761746538634),(983,986403780672577695),(984,102816485294234),(985,100067639132328),(986,819742552953200721),(990,936862535235526815),(991,6715403060736668418064),(992,842273196547989638),(993,74959009283906837427200087),(995,1094478076094660755),(997,100062068416537),(998,986380138286637190),(999,284755528844466903997535723546),(1001,6899906535768877908119),(1004,788210208669253766),(1008,986404327542382734),(1009,824246153117778006),(1010,1089992620221554834),(1012,119859049332826),(1014,12322888959833724805134),(1016,13577312602188029493265),(1017,12282347634),(1021,6899884020519520125071),(1029,846779546699489450),(1032,842260551761551502),(1036,71032804599555056316268682),(1038,101716571013289),(1039,87421443252359),(1042,6862977020473640075402),(1048,279805582297415733729370046486),(1050,824246703410593945),(1052,6752296548333794738314),(1058,6789226075725204021383),(1060,824246153319178382),(1062,13355924648408021327914),(1064,7490202348875825733774),(1067,8929151952371149840465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15429380bf0b5d 0x16d402f80a701e6 0xce41484055802a 0x8bc2e0821b0812) (w 0x18e42e485af0532 0x19b424183c502fa 0x4f415e85c30666 0x141c1b584e50f96)) (q (w 0x16e4084810b0716 0x1c242e3833f076a 0x542da83e90b7e 0x11c07a80190b66) (w 0xb64379406b80aa 0x1ce18883190b6e 0x1c3c2db87ad018d 0x120c35b82a904de))) (q (q (w 0x14c27280730662 0x1a7c07980430f6a 0x16bc3e0848d00da 0x3d402a806b0a4e) (w 0x542da833f008e 0x16e400c85b3076a 0xd0c35c832c802b 0x23c03f8020808f)) (q (w 0x11c3da881101e6 0x170401285b7044a 0x1bd40e087c702da 0x1a8c2dc80090196) (w 0x16fc12c83e507b6 0x642d985c507c6 0x102010c0150dce 0xdbc03881b1048a)))) (q (q (q (w 0x1a7c09d801b0046 0x6bc0b5819b0766 0x13942e182e5031a 0xae43da82bd0576) (w 0xf8c2dc80190b66 0x8400a85c507b6 0xb3419b87ac8037 0x149c13b83190b82)) (q (w 0x3cc07a80bf01d6 0x15ac2d885bb01e2 0xf6c35185c70b72 0xf8c2df825907ca) (w 0x1b9c00c85b30b8a 0x17c2db801b002a 0x149a011c0210d3e 0xc6411280f503e2))) (q (q (w 0x8a012c75508ea 0x16dc012808f0d6a 0xf941ed86a30b72 0x17141f185bf04b2) (w 0x5437380190b66 0x17c34f40238036 0x8c01086b50d5a 0x3d401387be8043)) (q (w 0x34c010808f08ea 0x1a8c2dc801b0046 0x16fc12c83e507b6 0x642d985c507c6) (w 0x562d780150dce 0x157a00cc0c9002d 0x4e41cb81d3053e 0x4fc00c401b827e))))) (q (q (q (q (w 0x840f3821c8043 0x68200dc01b030a 0x4fc00c801b027e 0x6e35a855e8033) (w 0x65c40e8189072d 0x82a010c01903a6 0x8d2011c1d307c2 0x1c319402584ee)) (q (w 0x8410880f300be 0x8c0fe865707d6 0x5a010c085002e 0x83422a819d00be) (w 0x6401081ed037a 0xce40eb40218036 0x191c05a864f04ee 0x1b0407986770c02))) (q (q (w 0x6f422a805f00c6 0x1894169801b036a 0xfb430980210da2 0x8e00c83e70caa) (w 0x64011880b03d9 0x1d7422a40238042 0x6e00d81bd0426 0x12c39180770cb1)) (q (w 0xbdc02f853b0c4a 0x195c06480bf01a6 0x2141f085170432 0x5b400d81ed03de) (w 0x5c1f686130046 0x641f386550c7e 0x32402640198042 0x6405080a508aa)))) (q (q (q (w 0x1642af401b8abe 0x6c0f2819d003a 0x106c2af401b8032 0x6600d801902d6) (w 0x19aa00dc22f09c1 0x94423a401d8576 0x6a422f40218572 0x9e364862e8047)) (q (w 0x18d430587950c35 0x11e12c82808083 0x15628282230b39 0x9e31a80270081) (w 0x11b2020c05b0d85 0x167402a8105087a 0xdea02dc5050b32 0xafc155406b82da))) (q (q (w 0x54c261805680db 0x2fc3e7852480e3 0xe12039c593016a 0x1664039807d87c2) (w 0x166c29280ff07da 0x1ce2c980d3017e 0xf42cd86630259 0x1a442cc809f0a0a)) (q (w 0x19ec04780a5013a 0x3d40de86bb01e6 0x1cc0f0821b0432 0x1fe2cb85a90b26) (w 0x16e02d808f039d 0xfac041c3e10065 0x25e04e80f300c2 0x16a404b83ed00b5)))))) (q (q (q (q (q (w 0x73a02dc593045e 0x164c1f680670d22 0x1841f08030812f 0x25c04e83eb01e6) (w 0x164c117805b0b36 0x16a42cb807f00e6 0xd42018c3e70b3a 0x1d2c2cc85ab0166)) (q (w 0xc6c2d183ed07c2 0x14941f385a90b5a 0x2d4069859b017e 0xfac00b85930b22) (w 0x15416f405b8b22 0xed4033859b0b3a 0x166404785ad0b26 0x3bc07a86910152))) (q (q (w 0x1fcc2c880a10d76 0xfac00340678b22 0x1842ce83e10b56 0x19e2c8806701e6) (w 0x3cc03080f90d75 0x19c1f9809d0e92 0x16442cb803100b6 0x1d02018c0170b26)) (q (w 0xbd4169846d042e 0x18600a801680b7 0x74433b40678062 0x1fe30686e880e7) (w 0x25e067816b0131 0x33c0b587d30081 0x5c03280671072 0x19442840418062)))) (q (q (q (w 0x1cec010872c8137 0x174c2e783bb0136 0x2a404e803b0082 0xc400b8067011e) (w 0xee00180288043 0xde409483a90365 0x209422080e5038a 0x15fc422819b0dde)) (q (w 0x17840038005027e 0xec1f383e10e1a 0x1a9c042810907d6 0x177201dc06501e2) (w 0x7d4206813d071e 0xf8418b85e10bc6 0x17641f385df00b6 0x174409f83eb0dde))) (q (q (w 0x30407180e10fb2 0x43c28480bd0176 0x3d435385cf0076 0x139c2e9806501e2) (w 0x84c422403b87da 0x43c09f8063010a 0x1ad406580bf0fb2 0x8435380f10076)) (q (w 0xc400b806500ce 0xe436080288043 0xb24037819a8053 0x1a0c03f86c10282) (w 0x29405488390052 0x1bc262402980ca 0xfb41dd403b837e 0x150429485d10866))))) (q (q (q (q (w 0x2d409f811b0f9a 0x15041f0800e8083 0x120c0a2811880b7 0x1cc1458203065e) (w 0x82c06d81d503a6 0xf9c1f080e50a1a 0x9bc02080b5108a 0x19435380f101ea)) (q (w 0x9fc06d4063800a 0x143435e405d80ba 0xf84305861b0c6a 0x34c1f3821300c6) (w 0x140ce80b500ba 0x3d4137804100b6 0x98403286a701e2 0xfac353825100b6))) (q (q (w 0x1bc0d7872d0f7a 0x42c21a836d034e 0x1a9c03280f10076 0xfb4374403b8052) (w 0x50409f804104de 0x3d4085803b0336 0xa4353843501e2 0xc400b80650042)) (q (w 0xe0413a402180ce 0x181c20582570622 0xce430282f70e46 0x17f41f0850b03aa) (w 0xb4c0f780850096 0x844301884507d6 0x6741f3815f0426 0x17dc3ec852d027e)))) (q (q (q (w 0x2d406980cb017e 0x17fc1f685f50bf6 0xc403385cd00e6 0x5c0798021002e) (w 0x181400386948053 0xa402f83eb07c2 0x19c01880170042 0x173401880170d6a)) (q (w 0x25c2ba40298042 0x173401480a50142 0x5c01880670042 0xa6179832e8043) (w 0x17c018c0a501e5 0x592020c0d30077 0x1e0c2c9405b819e 0x18e2c3802080bb))) (q (q (w 0x82033c1250041 0x20c4010406f87de 0x25e24c802080ff 0x1a04dc0cf03d5) (w 0x35c232400787e2 0x26e02c809a813f 0xeb2026c0d70099 0xe4414183b102b2)) (q (w 0x7d42f040a386fe 0x28c3af40a78a12 0x21343d182ac8147 0x14a411085e28153) (w 0x8e0d680228167 0xc3a062c10b07a1 0x1dfa063c30b0fca 0x1d3a064c2890d4a))))))) (q (q (q (q (q (q (w 0x13ea06ac2590672 0x1a3426786f707c2 0xf9c27c82d305fa 0x13941f684ed04ee) (w 0xdc206bc2210636 0xd5206cc28d052a 0x176206dc14d028e 0x1d7a070c5db0672)) (q (w 0x82071c38f080e 0x1d425540e5854a 0x712073c1cb00eb 0x116a07cc1ed07ce) (w 0x18ba07ec0a1014a 0x1ec2d54103873a 0x16aa03dc5250a0a 0x542c841198dee))) (q (q (w 0x4b600b83eb024b 0x5bc33b805f023d 0x2e208fc4910542 0x1d04048809304f2) (w 0x24e169846d0d1e 0x16a407a859d00aa 0x37401083e701da 0xfcc28285670b2a)) (q (w 0x1562cc8593017e 0x3bc21c805f0ae1 0x3be02f87668173 0x122c2e7876f0bbd) (w 0x1a6c1f083ed07ce 0xc5c15e83310906 0x139c07a81090ba6 0x17c01080c501e2)))) (q (q (q (w 0x2ec05e8571014a 0xc42b840bb802e 0x2f605d80171092 0xaf4083822b0661) (w 0x173c2e98021062e 0x10c02984e707da 0x4b42ec8017017a 0xeec01540bd8b5e)) (q (w 0xfcc359820f01ea 0xc7c2e780210872 0x16bc05d80bd0ba6 0xae09680170bb2) (w 0x47c2868033004d 0x23c0da81e507c2 0x108c1f986b3043a 0xfb405f800302d6))) (q (q (w 0xce17a8092804f 0x2fc079805f0105 0x20e00b812d0056 0x18d404383e10a19) (w 0x1eb404186310c16 0xf9c07986fb0086 0x9c1f68021054a 0x2fc1f982fb025a)) (q (w 0x15f2041c0170056 0x114c13b8721062e 0x1eb41f38259094e 0x28405285230fc6) (w 0x841528083011e 0x5c096802b004e 0xf9c324402785f6 0x18bc18b81050066))))) (q (q (q (q (w 0x160c2f6860f0042 0x9c1f98513025a 0xac05f806107da 0x9e096801701ba) (w 0xae03186f90f3d 0x45c06d81a30471 0x115c10480d701be 0x11e40c684210862)) (q (w 0x57c0bf847f08f6 0x12c417e84030032 0x88418d80170b16 0x8413b833901ee) (w 0x18612c87208067 0x129c22982d30065 0x44421f87ad07ce 0x113c29187e300a2))) (q (q (w 0x4b401082a505f6 0xce00b80a50142 0x68410e81e50329 0x29402c816b019e) (w 0xcc07e4051802e 0x9c1fd801700a2 0x12f422e82fc8067 0x129c13582d304ee)) (q (w 0x6f4227868508a6 0x64c0794051836a 0x87415184c303da 0xf9c37d87ad00a2) (w 0xfb401082a505f6 0xf842404051802e 0x1a141f384530562 0x4b402880b50196)))) (q (q (q (w 0xfec00b83ed004e 0x146110831b0066 0xbfc1d082d30ca1 0x112c34684d107fe) (w 0x3d40cf82390892 0xf840f780f10336 0xf9c1f6802103da 0x5c02f8073027e)) (q (w 0x84c0ce4063816a 0x4fc110831b00c6 0x5c019805100be 0x14402f80f307f6) (w 0xaa028c033002e 0xfec00b82fb0406 0x8413b82d304b2 0x1bec29e87ad0a72))) (q (q (w 0x1ad415282fb07ce 0x14dc00b83ed0a5e 0xf3c03a402b8042 0xbbc1dc83bf005a) (w 0x1a6410482ad109a 0x11ec23c84630e2a 0xb4c13b83390606 0xf9c039853d0a72)) (q (w 0x2d402d801100be 0x14ac29782590056 0x1ad402885370a42 0x5c01083ed0066) (w 0x5c00a8027025a 0xce1f385de8057 0xf1c028c3e10bc1 0xac2d783e70bbe)))))) (q (q (q (q (q (w 0x173c01485d280b7 0x3d41f083ed0bc2 0x16c20084d70d16 0x2cc17d84950b5e) (w 0x16e01383fb0056 0xca031c3e70b5d 0x178424580a705a2 0x9c05982fb092a)) (q (w 0xfec01585af07da 0x1d63ce80b88067 0xac2d783e10065 0x173c15880508067) (w 0x18c3c285df07da 0x2cc02d8033013a 0x9c01585af0a52 0x16aa013c3fb002e))) (q (q (w 0x166405a82b107c2 0x1b1429283ed106a 0xfec00b83e70b52 0x1662015c0270b22) (w 0x16e169803387da 0x3cc12a80430555 0xbf405a80b704e2 0x10041e6805b05fe)) (q (w 0x1adc34684d104ba 0xaf41988483090a 0x3d4086859d09c6 0x2741f385a90056) (w 0x168c2c880170042 0x1b142b3859f025a 0x9c292831b07f6 0xf843c4807a8057)))) (q (q (q (w 0xae013802b0b22 0xac02dc7f30b21 0xcc2c8402b804e 0x9c18b859c8067) (w 0x87c1f0811880c7 0x9dc26885a50efa 0x1a44177806108d6 0x168c12c8591011e)) (q (w 0x16c01982d30042 0x4b401385930056 0x18c02a8063002e 0x1644015803305ce) (w 0x1fc2013c017004e 0x3c31b402b8cea 0x8e410f81a0801f 0x146423381010842))) (q (q (w 0x18540f780850fda 0xfac1f681610c92 0x13e442b80cb0b8a 0x164029860308a6) (w 0xce021806500be 0xc62e280310341 0x1560fa82f700dd 0xce02981ab0065)) (q (w 0x1342e2841b01e6 0x189c2ef821d0b52 0x16e00b865d004e 0x106c0f680330095) (w 0x16a42e2816b0272 0x16c00f8057002e 0x190410c821d030a 0x16422940338bbe))))) (q (q (q (q (w 0x15428c405b80be 0xf84047809d0cb6 0xfac324805b01e6 0x17141f681bd0c2a) (w 0xcc2ef80170b52 0x114c02d82048067 0x5c06785a90b8a 0x1562ef80810426)) (q (w 0x1dc02540618066 0x4fc422865d00e6 0x114c02d8027014a 0x32c2d485c50c4e) (w 0x190400b80d3019e 0x184019839f0bbe 0x644367815c8067 0x5843f081850986))) (q (q (w 0x1343698249043a 0x197401386270e7e 0x17141f68021054a 0x12440198655002e) (w 0x18d2026c5df0b52 0xf8402f865b000e 0x87404d841b01e6 0x19041f5804d003e)) (q (w 0x16a42ef80170b8a 0x1361888174803f 0x9dc205838106ea 0x57c10881d504ae) (w 0x1cc0ce804b0ca2 0x20e409f88450cba 0x189c02d8453004e 0x2d406980cf0196)))) (q (q (q (w 0x19042d485c5003e 0x7e00b85df0042 0x8340cc405580aa 0x6e402d80230062) (w 0x5c2ef8641037a 0xcc32a8055003e 0x1a00fc5a90b8a 0x1b2011c13f0282)) (q (w 0x6f42e3402b8056 0xce21185c68063 0xcc3bc803b0ac5 0x1202019c21b000a) (w 0x5a018c0330062 0x190c01887b10136 0x14c0794031843a 0x15602f83a28067))) (q (q (w 0x63a007c533001d 0x15c0ad800f05f2 0x6440c986d703a6 0x2141f581d90062) (w 0x12042e381610142 0x5c02f805900aa 0x27c124400f8c86 0x15601385e28063)) (q (w 0x1bea00fc3e7003d 0xed41c34057876a 0x1861da80c680b7 0x63a018c3b50061) (w 0x6c10c837d03f6 0x15f405081bd0196 0x93200dc05f00b2 0x9c2cd406382fe)))))))) (q (q (q (q (q (q (q (w 0x1542e840658b5a 0xa4352879a80ab 0x1dba014c31905e6 0xee401084bd08e2) (w 0x1b616985d901c2 0xfda037c2bb01d5 0x72c2554077878a 0x20608480b080f7)) (q (w 0x8c425382770ae9 0x20e05a80cb0d5e 0x9200ac3eb0029 0x294020861f0186) (w 0x190c2bb863d000e 0xf841f6806b0296 0x15cc00b801f07d6 0x18b401085d70f66))) (q (q (w 0x4bc09583470262 0x3600680418696 0x2062005c0410015 0x104025406b8082) (w 0x1c602080708097 0x17ca020c0410145 0x16c2043c2f307c2 0x21c2d8409387da)) (q (w 0x13a408581f2810f 0x2fc0438267057a 0x3942f285cb0b2a 0x8f411d80930bce) (w 0x17ba049c5eb047e 0x6340af816d06ee 0x11bc2f884e90e2a 0x99c174806f057a)))) (q (q (q (w 0x16541f685e7010e 0x8f411d80210b96 0x3fc2d8823f0482 0x5c2f580930a56) (w 0x6600c85dc810f 0x169a027c04f01e5 0x3bc01b40198032 0x164c2d7801700ea)) (q (w 0x26e00385d28127 0x2942b880390d82 0x1d42f080f10142 0xe600b85930b5e) (w 0xe402f83eb0135 0x178400b85af0b26 0x21341e480628073 0x384036876106a6))) (q (q (w 0x115c12c856f0bb6 0xb4c3bf846f0e2a 0x18e04385d90042 0x322036c0e30525) (w 0xaec1b083a7046e 0x843bf846f083e 0x26e13e803880eb 0x38403180d90699)) (q (w 0x1dec0e3806d0bb6 0x15c2c982a509e6 0x118c17d805504b2 0x843b7846f0e2a) (w 0x174a031c3f10bb2 0x16bc03180190192 0x84169809b01ea 0x18e2d780510bb2))))) (q (q (q (q (w 0x14c0a1802300a1 0x120c19982bd09ce 0x5c2d780210d36 0x4fc01b40238b26) (w 0x5c02981430066 0x43a01bc5930b5e 0x406084270eae 0x114021801301e6)) (q (w 0x23c01b84e700ce 0x8c17482ed05ae 0x96407a856f0ba6 0x21c00b80210bb2) (w 0x67401e80608047 0x8e01185d0806f 0x25403480ab021d 0x109421380c10092))) (q (q (w 0xbc209800101e6 0xb5c021808f0026 0x3240e6807f00de 0x174401180190ba6) (w 0x5c010825900c6 0x26c07a856f0b5e 0x110a000c0870bb2 0x12bc2e7800107c2)) (q (w 0xfac2d7801f0b5e 0xfac2d740018b5e 0x1640688036805f 0x409c80170012) (w 0xaa004c5930b5e 0xcc02184e7034a 0x3a407c80cd01e6 0x8c00c83610012)))) (q (q (q (w 0xb4c22182590ba2 0xfb400f80390b9e 0x4e409480170042 0x17642c985af0002) (w 0x742e940098bc2 0x24c07a80230032 0x176401082d30ba2 0x122c28481ef0bc2)) (q (w 0x173c00085af03f6 0x9f400f8009040e 0x174a004c5af005e 0xfb42e7844300ea) (w 0xbc2ec827d0bc2 0x2600485af0032 0x8c17d804100a9 0xe438685cf0886))) (q (q (w 0xbc00f83ed04fa 0x5e40948021054a 0x2403c8115024e 0x62d780010b26) (w 0x2600086ad002d 0x11bc2cd87151099 0x8e003859c803b 0xf842d583eb0006)) (q (w 0xbe033859c8007 0x3cc27180f50086 0x166412c804f01da 0xfac01085a307da) (w 0xc2b480170d22 0x1dc20540338f12 0x84434d83110982 0x166c035805b0d7e)))))) (q (q (q (q (q (w 0xcc05a80d300ca 0xa94282878903ea 0x166412c8001002e 0x841f585a307da) (w 0xc00f83e10b56 0x3ec014859c8067 0x194040859b0a4a 0xba014c001002e)) (q (w 0x3b402180f50e96 0x138c01480d30d5a 0x9640008033103e 0xfac2d183ed0b32) (w 0x7c1f085ab0042 0xc2b480170d22 0x34c01886ac8053 0x400b8021054a))) (q (q (w 0x166c3a58024805f 0x1a4401485a5005e 0x8400f83e10006 0x168c1f68599002e) (w 0x8c2d5400387d6 0xfac001800507c2 0x3c003857c8007 0x58435a83eb07c2)) (q (w 0xc00b805f0002 0x67410981ec800b 0x1407980030002 0x5c00281d1002e) (w 0x262002c0030002 0x400181610316 0x8e0028017014a 0x6ec2668277094d)))) (q (q (q (w 0x1abc3f1844f0f86 0x8c05a80cf01a6 0x29404e801f07c2 0xfac0018161000a) (w 0x400b8021054a 0xb4048807a8007 0xbbc13583b90026 0x1a6410482ad109a)) (q (w 0x11ec23c84630e2a 0x20c16982770672 0x1abc0888503094e 0x406580cf054a) (w 0x21c0108259002e 0xee401680e6800b 0xce4426826b055a 0xb4c010825904ee))) (q (q (w 0xf843294013810e 0xc04282070942 0x1c5410480128047 0x44c23d847908c6) (w 0x96413b80970462 0x18c2009c2d30042 0x14e401180f70f9e 0x2fc05a80130a2a)) (q (w 0x15c3d680050022 0x5c06980cf069e 0x21401082a50002 0xc6431840138006) (w 0xc0c17f82770a72 0x4c023846b08ee 0x1eb405f80b505a6 0x34c067834f00ae))))) (q (q (q (q (w 0x841528001002e 0x3641c482968027 0x48c01f827b051e 0x4dc21d84110832) (w 0x22c046808904d2 0x2b41ac8353029e 0x118c22b8715015e 0x11cc2378699085a)) (q (w 0x8412c834f093e 0x1fa2011c0870672 0xc042850f05ee 0x96000801701a6) (w 0x120c13d84930291 0x8430d833301d6 0x188c19c85790022 0x50c2774029810e))) (q (q (w 0x8415282bd026a 0x4fc02f80290c36 0x940118091002e 0x14c428781210c46) (w 0x4400985790c3a 0xa9402b87ad000a 0x33c001808503de 0x5c00080bf01a6)) (q (w 0x7c0108259069e 0x3dc3e7859c800b 0xc04285050023 0x166c292801f00fa) (w 0x2fc06980b5000a 0x42002c0170002 0x14142cd852500fa 0x34c05a8003010a)))) (q (q (q (w 0x4600b8001017e 0x9dc07b84330c5d 0x191428986210a6e 0x29402f807307d6) (w 0x2d400180850042 0x5c00080bf01a6 0x32c067878e8027 0x40a011c0170002)) (q (w 0x44011801307d6 0x7c0028003010a 0x102c026884c800b 0x67411481d502be) (w 0xce400080210096 0x7c30c86110c1e 0x4fc013807307d6 0x1a143f1860900be))) (q (q (w 0x34c06580050b32 0x81c00080b5019e 0x5a002c003002e 0x182a008c0050076) (w 0x441a78247000e 0x183c00182070b32 0x4e001820707d6 0x8e01082770151)) (q (w 0xae415f83b30031 0x8427a84a10402 0x4c0018085040e 0x9419c8022804b) (w 0x96010801304b2 0x840d283610055 0xe0415c826c804f 0x9c00c83af0766))))))) (q (q (q (q (q (w 0x96431184ef0672 0x9601280210026 0x400b801b0a65 0x11c43bf401b8006) (w 0x136c06a82f70936 0x6c00c802709ea 0x96401286d30596 0x4c0428021054a)) (q (w 0x3c00380530086 0x56c008801507c2 0x400b84c3001a 0x1c3178003000a) (w 0x5408e83e1001e 0x440af80170322 0x40b6816b02c6 0x130c0004007803e))) (q (q (w 0x1c02580050006 0x72003c0030002 0x7c004805b0672 0x168c0098021054a) (w 0x4c17b83eb03c6 0xc042850502be 0x1c00081710b4a 0x7f40fc800a8013)) (q (w 0x40b380090b56 0x3ca004c0070006 0x1400b80090d22 0xd841fc4009800e) (w 0x7fc34d80190982 0x84152806500b6 0x168c009800303de 0x840e6859c8017)))) (q (q (q (w 0xb2c3d7400d81ea 0x1a6c156877f04de 0x16b439b84c10d6e 0x3b4006801903fe) (w 0x55c0ad85ab0016 0x5c0b4857303fa 0xc042850503de 0x9640028001003e)) (q (w 0x2e01080130b46 0x8c36b80310b35 0x16940bb8339030a 0x57c0018207054a) (w 0x2401a801f0086 0x9640028001000e 0x16aa006c0210026 0x2c2b982f703fa))) (q (q (w 0x42d1800d02d2 0xc04285050026 0x2401a86910086 0xfac2618007002e) (w 0x1e00280030002 0x772004c21d0001 0x140018001000e 0x443fd811a800f)) (q (w 0x1c0ef81db002e 0x2e00280010006 0x14000805d0431 0xc00381db02a6) (w 0x614038400d8016 0x2400680650e7e 0x1400381db0016 0x49400080170006))))) (w 0x2e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h95 h96 h97 h112 h123
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1436,(R (R Z3200 u61 61) u64 64),Z4110⟩,⟨(R u65 Z449 65),Z1893,Z3756,(R u65 Z449 65)⟩,⟨(R u32 Z794 32),(R (R Z2300 u47 47) u61 61),(R Z3919 u15 15),(R u32 Z794 32)⟩,⟨(R u18 Z1087 18),Z2753,Z4004,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1516 32),Z3339,Z4127⟩,⟨Z550,(R u98 Z1943 98),Z3805,Z550⟩,⟨(R u82 (R u65 Z866 65) 82),Z2345,Z3941,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1196 32),(R (R Z2880 u55 55) u64 64),(R Z4027 u23 23),(R u32 Z1196 32)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1669 1) 34),Z3553,Z4148⟩,⟨Z648,Z2031,Z3858,Z648⟩,⟨Z961,(R Z2539 u97 97),Z3960,Z961⟩,⟨Z1280,(R u123 Z2941 123),(R Z4045 u27 27),Z1280⟩⟩,⟨⟨Z344,Z1790,Z3683,Z344⟩,⟨Z700,(R u98 Z2148 98),Z3899,Z700⟩,⟨(R (R Z1044 u23 23) u29 29),Z2652,(R Z3978 u15 15),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u123 Z1376 123),(R u127 (R u123 Z3051 123) 127),(R Z4063 u29 29),(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1445 u96 96),(R (R Z3225 u125 125) u128 128),Z4114⟩,⟨Z460,(R Z1903 u97 97),Z3761,Z460⟩,⟨Z804,(R (R Z2325 u111 111) u125 125),(R Z3924 u29 29),Z804⟩,⟨(R u82 Z1113 82),Z2763,Z4010,(R u82 Z1113 82)⟩⟩,⟨⟨Z141,Z1533,Z3430,Z4131⟩,⟨Z557,(R (R Z1982 u47 47) u55 55),Z3826,Z557⟩,⟨(R u82 Z907 82),Z2364,(R Z3945 u29 29),(R u82 Z907 82)⟩,⟨Z1212,Z2901,(R Z4031 u23 23),Z1212⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u98 Z1739 98),Z3614,Z4155⟩,⟨Z654,Z2047,Z3863,Z654⟩,⟨(R u18 Z974 18),(R u98 (R u82 Z2583 82) 98),(R (R Z3964 u15 15) u27 27),(R u18 Z974 18)⟩,⟨(R u18 Z1290 18),Z2968,(R Z4049 u27 27),(R u18 Z1290 18)⟩⟩,⟨⟨Z353,(R u34 Z1815 34),Z3716,Z353⟩,⟨Z755,(R (R Z2191 u47 47) u59 59),Z3904,Z755⟩,⟨Z1058,Z2665,(R Z3982 u23 23),Z1058⟩,⟨(R u123 Z1383 123),(R u127 (R u123 Z3061 123) 127),Z4083,(R u123 Z1383 123)⟩⟩⟩,⟨⟨⟨Z88,Z1481,Z3319,Z4119⟩,⟨Z516,(R u34 Z1911 34),Z3774,Z516⟩,⟨Z830,Z2329,(R Z3931 u112 112),Z830⟩,⟨Z1158,Z2782,(R (R Z4017 u23 23) u27 27),Z1158⟩⟩,⟨⟨(R u65 Z227 65),(R Z1552 u96 96),Z3458,(R Z4136 u112 112)⟩,⟨Z597,(R (R Z2005 u111 111) u119 119),Z3830,Z597⟩,⟨(R u82 Z914 82),(R (R Z2459 u47 47) u64 64),Z3951,(R u82 Z914 82)⟩,⟨Z1227,(R (R Z2909 u119 119) u128 128),(R Z4036 u27 27),Z1227⟩⟩,⟨⟨Z332,Z1746,Z3632,Z4159⟩,⟨Z659,Z2074,Z3874,Z659⟩,⟨(R u82 Z997 82),Z2597,(R Z3970 u15 15),(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z2992,(R Z4055 u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨Z402,Z1854,Z3722,Z402⟩,⟨(R (R Z775 u95 95) u111 111),Z2228,(R Z3909 u112 112),(R (R Z775 u95 95) u111 111)⟩,⟨Z1069,(R (R Z2721 u55 55) u61 61),(R Z3986 u29 29),Z1069⟩,⟨(R u32 Z1407 32),Z3071,Z4095,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1496 u95 95) u125 125),Z3327,Z4123⟩,⟨Z541,(R u98 Z1932 98),Z3789,Z541⟩,⟨(R u18 (R u1 Z840 1) 18),Z2333,Z3937,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2802,(R Z4023 u23 23),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u32 Z1632 32) u64 64),Z3496,(R Z4140 u112 112)⟩,⟨(R (R Z639 u15 15) u29 29),Z2011,Z3837,(R (R Z639 u15 15) u29 29)⟩,⟨Z948,Z2499,Z3956,Z948⟩,⟨Z1262,(R (R Z2933 u59 59) u61 61),(R (R Z4041 u27 27) u112 112),Z1262⟩⟩,⟨⟨Z340,Z1763,Z3641,Z4164⟩,⟨Z666,Z2103,Z3881,Z666⟩,⟨(R u82 Z1009 82),(R (R Z2620 u55 55) u59 59),(R Z3974 u15 15),(R u82 Z1009 82)⟩,⟨Z1337,Z3017,(R Z4059 u29 29),Z1337⟩⟩,⟨⟨(R u65 Z437 65),Z1867,Z3737,(R u65 Z437 65)⟩,⟨Z790,Z2242,Z3915,Z790⟩,⟨Z1074,(R (R Z2747 u119 119) u125 125),Z3997,Z1074⟩,⟨Z1424,(R (R Z3096 u59 59) u64 64),(R Z4105 u112 112),Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1440,(R (R Z3201 u61 61) u64 64),Z4111⟩,⟨(R u65 Z452 65),Z1898,Z3758,(R u65 Z452 65)⟩,⟨Z795,(R (R Z2302 u47 47) u61 61),Z3921,Z795⟩,⟨(R u82 Z1103 82),Z2755,Z4005,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1519,Z3341,Z4128⟩,⟨Z551,(R u98 Z1948 98),Z3806,Z551⟩,⟨(R u18 (R Z900 u2 2) 18),Z2361,Z3942,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1199 32),(R (R Z2881 u55 55) u64 64),(R Z4028 u23 23),(R u32 Z1199 32)⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),Z3559,Z4150⟩,⟨Z650,Z2040,Z3860,Z650⟩,⟨Z966,(R u34 (R u18 Z2551 18) 34),(R Z3961 u15 15),Z966⟩,⟨Z1285,(R Z2963 u125 125),(R Z4046 u27 27),Z1285⟩⟩,⟨⟨Z345,Z1791,Z3684,Z345⟩,⟨Z701,(R u98 Z2151 98),(R Z3900 u23 23),Z701⟩,⟨Z1051,Z2655,(R Z3979 u15 15),Z1051⟩,⟨(R u123 Z1377 123),(R u127 (R u123 Z3055 123) 127),(R Z4064 u29 29),(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1446 u96 96),(R (R Z3226 u125 125) u128 128),(R Z4115 u112 112)⟩,⟨Z471,(R Z1904 u97 97),Z3762,Z471⟩,⟨Z805,(R (R Z2326 u111 111) u125 125),Z3928,Z805⟩,⟨(R u82 Z1115 82),Z2767,Z4012,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,Z1534,Z3432,Z4132⟩,⟨Z565,(R (R Z1983 u47 47) u55 55),Z3827,Z565⟩,⟨(R u82 Z909 82),Z2365,Z3947,(R u82 Z909 82)⟩,⟨Z1214,Z2904,(R Z4032 u23 23),Z1214⟩⟩,⟨⟨Z328,(R u98 Z1740 98),Z3615,Z4156⟩,⟨Z656,Z2064,Z3866,Z656⟩,⟨(R u18 Z981 18),(R u98 (R u82 Z2586 82) 98),(R (R Z3965 u15 15) u29 29),(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),Z2969,(R Z4051 u29 29),(R u18 Z1297 18)⟩⟩,⟨⟨Z387,(R u98 Z1826 98),Z3718,Z387⟩,⟨(R Z771 u95 95),(R (R Z2193 u47 47) u59 59),Z3906,(R Z771 u95 95)⟩,⟨Z1063,Z2692,(R Z3983 u27 27),Z1063⟩,⟨(R u123 Z1387 123),(R u127 (R u123 Z3062 123) 127),(R Z4085 u112 112),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1490,Z3321,Z4120⟩,⟨Z521,(R u34 Z1916 34),Z3784,Z521⟩,⟨(R u18 (R u1 Z833 1) 18),Z2330,Z3934,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,Z2793,(R (R Z4018 u23 23) u29 29),Z1167⟩⟩,⟨⟨(R u65 Z231 65),(R u32 (R u31 Z1607 31) 32),Z3488,(R Z4137 u112 112)⟩,⟨Z603,(R (R Z2008 u111 111) u119 119),Z3831,Z603⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2460 u47 47) u64 64),(R Z3952 u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1234 u96 96),(R (R Z2910 u119 119) u128 128),(R Z4038 u27 27),(R Z1234 u96 96)⟩⟩,⟨⟨Z334,Z1751,Z3633,Z4160⟩,⟨Z660,Z2076,Z3875,Z660⟩,⟨(R u82 Z998 82),(R (R Z2615 u55 55) u59 59),(R Z3971 u15 15),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z3010,(R (R Z4056 u29 29) u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨Z406,Z1855,Z3724,Z406⟩,⟨(R (R Z776 u95 95) u111 111),Z2229,Z3911,(R (R Z776 u95 95) u111 111)⟩,⟨Z1070,(R (R Z2722 u55 55) u61 61),Z3991,Z1070⟩,⟨(R u32 Z1412 32),(R (R Z3092 u59 59) u64 64),Z4099,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1497 u95 95) u125 125),Z3328,(R Z4124 u112 112)⟩,⟨Z543,(R u98 Z1936 98),Z3791,Z543⟩,⟨(R u82 (R u65 Z859 65) 82),Z2339,Z3938,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2804,(R Z4024 u23 23),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z3500,Z4142⟩,⟨Z645,Z2019,Z3839,Z645⟩,⟨Z949,Z2511,Z3957,Z949⟩,⟨Z1268,(R (R Z2934 u59 59) u61 61),(R Z4042 u27 27),Z1268⟩⟩,⟨⟨Z341,Z1764,Z3674,Z4165⟩,⟨Z669,Z2109,Z3895,Z669⟩,⟨(R u82 Z1011 82),(R u123 Z2640 123),(R Z3975 u15 15),(R u82 Z1011 82)⟩,⟨Z1369,(R u127 (R u123 Z3045 123) 127),(R Z4060 u29 29),Z1369⟩⟩,⟨⟨(R u65 Z443 65),Z1868,Z3738,(R u65 Z443 65)⟩,⟨(R u32 Z791 32),Z2276,Z3916,(R u32 Z791 32)⟩,⟨Z1075,(R (R Z2748 u119 119) u125 125),Z3998,Z1075⟩,⟨Z1428,Z3177,Z4107,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1442 u96 96),Z3222,Z4112⟩,⟨Z455,(R Z1900 u97 97),Z3759,Z455⟩,⟨(R u32 Z796 32),Z2307,(R Z3922 u23 23),(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),Z2757,Z4006,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1520,Z3385,Z4129⟩,⟨Z555,Z1958,Z3808,Z555⟩,⟨(R u82 Z902 82),Z2362,(R Z3943 u23 23),(R u82 Z902 82)⟩,⟨(R u32 Z1202 32),(R (R Z2883 u55 55) u64 64),(R Z4029 u23 23),(R u32 Z1202 32)⟩⟩,⟨⟨Z304,(R u98 Z1735 98),Z3560,Z4153⟩,⟨Z651,Z2043,Z3861,Z651⟩,⟨Z967,(R u34 (R u18 Z2557 18) 34),(R Z3962 u15 15),Z967⟩,⟨Z1286,Z2965,(R Z4047 u27 27),Z1286⟩⟩,⟨⟨Z346,(R Z1796 u97 97),Z3686,Z346⟩,⟨Z713,(R u98 Z2160 98),(R Z3901 u27 27),Z713⟩,⟨Z1053,Z2656,(R Z3980 u15 15),Z1053⟩,⟨Z1381,(R u127 (R u123 Z3056 123) 127),Z4079,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1478,(R (R Z3227 u125 125) u128 128),Z4117⟩,⟨Z472,(R u34 Z1906 34),Z3763,Z472⟩,⟨Z808,(R Z2327 u125 125),Z3929,Z808⟩,⟨(R u82 Z1120 82),Z2768,Z4014,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1535,Z3439,(R Z4134 u112 112)⟩,⟨Z588,(R (R Z1984 u47 47) u55 55),Z3828,Z588⟩,⟨(R u82 Z910 82),(R (R Z2456 u47 47) u64 64),Z3949,(R u82 Z910 82)⟩,⟨Z1215,(R (R Z2906 u119 119) u128 128),(R Z4033 u23 23),Z1215⟩⟩,⟨⟨Z329,(R u98 Z1742 98),Z3619,Z4157⟩,⟨Z657,Z2065,Z3868,Z657⟩,⟨(R u18 Z985 18),(R u98 (R u82 Z2587 82) 98),(R Z3967 u15 15),(R u18 Z985 18)⟩,⟨(R u18 Z1299 18),Z2971,(R Z4053 u29 29),(R u18 Z1299 18)⟩⟩,⟨⟨Z388,(R u98 Z1837 98),Z3719,Z388⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2195 u47 47) u59 59),Z3907,(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,Z2695,(R Z3984 u27 27),Z1064⟩,⟨(R Z1388 u95 95),(R u127 (R u123 Z3063 123) 127),Z4091,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1494 u95 95),Z3323,Z4121⟩,⟨(R (R Z533 u15 15) u27 27),(R u34 Z1917 34),Z3786,(R (R Z533 u15 15) u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2331,Z3935,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),Z2794,(R Z4020 u23 23),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R u31 Z1611 31) 32),Z3489,(R Z4138 u112 112)⟩,⟨Z618,(R (R Z2009 u111 111) u119 119),Z3833,Z618⟩,⟨Z917,(R Z2461 u64 64),Z3954,Z917⟩,⟨Z1235,Z2912,(R Z4039 u27 27),Z1235⟩⟩,⟨⟨Z335,Z1752,Z3637,Z4162⟩,⟨Z663,Z2077,Z3876,Z663⟩,⟨(R u82 Z1000 82),(R (R Z2616 u55 55) u59 59),(R (R Z3972 u15 15) u112 112),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z3013,(R Z4057 u29 29),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1860,Z3733,(R u1 Z420 1)⟩,⟨Z777,Z2230,Z3913,Z777⟩,⟨Z1071,(R (R Z2724 u55 55) u61 61),Z3994,Z1071⟩,⟨(R u32 Z1413 32),(R (R Z3093 u59 59) u64 64),Z4103,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),Z3333,Z4125⟩,⟨Z544,(R u98 Z1937 98),Z3801,Z544⟩,⟨(R u82 (R u65 Z862 65) 82),Z2342,Z3939,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2805,(R (R Z4025 u23 23) u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z3505,Z4144⟩,⟨Z646,Z2020,Z3840,Z646⟩,⟨Z950,(R Z2537 u97 97),Z3958,Z950⟩,⟨Z1273,(R (R Z2935 u59 59) u61 61),(R Z4043 u27 27),Z1273⟩⟩,⟨⟨Z342,Z1765,Z3680,Z4166⟩,⟨Z671,(R Z2114 u97 97),Z3896,Z671⟩,⟨Z1021,(R Z2643 u119 119),(R Z3976 u15 15),Z1021⟩,⟨(R u123 Z1371 123),(R u127 (R u123 Z3049 123) 127),(R Z4061 u29 29),(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1872,Z3739,(R u65 Z446 65)⟩,⟨Z792,(R (R Z2297 u47 47) u61 61),Z3917,Z792⟩,⟨(R u18 Z1081 18),(R (R Z2750 u119 119) u125 125),(R Z4000 u112 112),(R u18 Z1081 18)⟩,⟨Z1429,(R (R Z3198 u61 61) u64 64),Z4108,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1443 u96 96),(R (R Z3224 u125 125) u128 128),Z4113⟩,⟨Z459,(R Z1901 u97 97),Z3760,Z459⟩,⟨(R u32 Z797 32),Z2311,(R Z3923 u27 27),(R u32 Z797 32)⟩,⟨(R u82 Z1109 82),Z2762,Z4008,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z3427,Z4130⟩,⟨Z556,(R (R Z1979 u47 47) u55 55),Z3823,Z556⟩,⟨(R u82 Z906 82),Z2363,(R Z3944 u27 27),(R u82 Z906 82)⟩,⟨Z1211,(R (R Z2884 u55 55) u64 64),(R Z4030 u23 23),Z1211⟩⟩,⟨⟨Z307,(R u98 Z1736 98),Z3613,Z4154⟩,⟨Z652,Z2044,Z3862,Z652⟩,⟨(R u18 Z972 18),(R u98 (R u82 Z2577 82) 98),(R (R Z3963 u15 15) u23 23),(R u18 Z972 18)⟩,⟨Z1288,Z2966,(R Z4048 u27 27),Z1288⟩⟩,⟨⟨Z349,(R u34 Z1810 34),Z3688,Z349⟩,⟨Z751,Z2170,(R Z3902 u29 29),Z751⟩,⟨Z1057,Z2664,(R Z3981 u23 23),Z1057⟩,⟨(R u123 Z1382 123),(R u127 (R u123 Z3057 123) 127),Z4081,(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1479,Z3317,Z4118⟩,⟨Z512,(R u34 Z1910 34),Z3764,Z512⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2328 u111 111) u125 125),Z3930,(R (R Z829 u96 96) u112 112)⟩,⟨Z1156,Z2781,Z4016,Z1156⟩⟩,⟨⟨(R u1 Z207 1),Z1536,Z3445,(R Z4135 u112 112)⟩,⟨Z590,Z1988,Z3829,Z590⟩,⟨(R u82 Z912 82),(R (R Z2458 u47 47) u64 64),Z3950,(R u82 Z912 82)⟩,⟨Z1218,(R (R Z2907 u119 119) u128 128),(R (R Z4034 u27 27) u29 29),Z1218⟩⟩,⟨⟨Z331,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3620,Z4158⟩,⟨Z658,Z2067,Z3873,Z658⟩,⟨(R u18 Z986 18),Z2594,(R Z3969 u15 15),(R u18 Z986 18)⟩,⟨(R u82 Z1316 82),Z2972,(R Z4054 u29 29),(R u82 Z1316 82)⟩⟩,⟨⟨Z399,Z1852,Z3721,Z399⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2196 u47 47) u59 59),Z3908,(R (R Z774 u95 95) u111 111)⟩,⟨Z1065,Z2697,(R Z3985 u29 29),Z1065⟩,⟨Z1394,(R u123 Z3068 123),Z4093,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1495 u95 95) u125 125),Z3325,Z4122⟩,⟨Z539,Z1929,Z3787,Z539⟩,⟨(R u18 (R u1 Z838 1) 18),Z2332,Z3936,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2801,(R Z4022 u23 23),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u31 Z1614 31) 32),Z3495,(R Z4139 u112 112)⟩,⟨Z625,(R (R Z2010 u111 111) u119 119),Z3835,Z625⟩,⟨(R (R Z938 u23 23) u27 27),Z2488,Z3955,(R (R Z938 u23 23) u27 27)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2920,(R Z4040 u27 27),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z336,Z1754,Z3639,Z4163⟩,⟨Z664,Z2080,Z3878,Z664⟩,⟨(R u82 Z1007 82),(R (R Z2619 u55 55) u59 59),(R Z3973 u15 15),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z3015,(R Z4058 u29 29),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1866,Z3735,(R u1 Z426 1)⟩,⟨(R u32 Z789 32),Z2233,Z3914,(R u32 Z789 32)⟩,⟨Z1072,(R (R Z2726 u55 55) u61 61),Z3996,Z1072⟩,⟨Z1423,(R (R Z3094 u59 59) u64 64),Z4104,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1500,Z3335,Z4126⟩,⟨Z546,(R u98 Z1942 98),Z3803,Z546⟩,⟨(R u82 (R u65 Z864 65) 82),Z2344,(R Z3940 u15 15),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2859,(R Z4026 u23 23),Z1182⟩⟩,⟨⟨Z255,(R u34 (R u1 Z1668 1) 34),Z3517,Z4146⟩,⟨Z647,Z2021,Z3854,Z647⟩,⟨Z960,(R Z2538 u97 97),Z3959,Z960⟩,⟨Z1274,(R (R Z2938 u59 59) u61 61),(R Z4044 u27 27),Z1274⟩⟩,⟨⟨Z343,Z1778,Z3682,Z4167⟩,⟨Z694,(R u34 Z2119 34),(R Z3897 u15 15),Z694⟩,⟨Z1023,Z2647,(R Z3977 u15 15),Z1023⟩,⟨Z1375,(R u127 (R u123 Z3050 123) 127),(R Z4062 u29 29),Z1375⟩⟩,⟨⟨(R u65 Z447 65),Z1892,Z3741,(R u65 Z447 65)⟩,⟨(R u32 Z793 32),(R (R Z2299 u47 47) u61 61),Z3918,(R u32 Z793 32)⟩,⟨(R u18 Z1083 18),(R (R Z2752 u119 119) u125 125),Z4003,(R u18 Z1083 18)⟩,⟨Z1430,(R (R Z3199 u61 61) u64 64),Z4109,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
