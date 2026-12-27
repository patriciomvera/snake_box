import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001486) (lf 90119) (lf 90119)) (lf 1368103) (lf 123709085556881) (lf 3326245)) (node (lf 1171471) (lf 35737416622097) (lf 119311441666201) (lf 3342691)) (node (lf 47830433718279) (lf 35737953542169) (lf 1908965) (lf 10201374744)) (node (lf 103914654638235) (lf 125358554317000) (lf 136905641107641) (lf 16912769148))) (node (node (node (lf 2617434119) (lf 133055269191766) (lf 2617434119) (lf 2617434119)) (lf 3825541129) (lf 1744981) (lf 3326259)) (node (lf 86871083442314) (lf 102816619585683) (lf 6107586635) (lf 3457393)) (node (lf 118209782145171) (lf 1116994424494424216) (lf 128108407095464) (lf 10469720092)) (node (lf 1302559) (lf 7047028745) (lf 8389566525) (lf 102266795671606))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 10994520700901422022666) (lf 1761367) (lf 3227973)) (node (lf 1812127763) (lf 12416622771) (lf 68725987057693) (lf 3383707)) (node (lf 101715631349911) (lf 35738222026781) (lf 1657386792527724592) (lf 10603937822)) (node (lf 88521357598865) (lf 13691871370) (lf 3285391) (lf 12482887738))) (node (node (node (lf 13624254603) (lf 16643981424) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 66526963769431) (lf 3473751)) (node (lf 46731190542357) (lf 101717107957911) (lf 193520556802128) (lf 133050571571216)) (node (lf 50031738724379) (lf 1441187618913452080) (lf 139104933028083) (lf 1335360)) (node (lf 1400995) (lf 44535523139655) (lf 3293461) (lf 827456)))) (node (node (node (node (lf 1204359) (lf 1876046) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 123159329702032) (lf 3195179)) (node (lf 43432789811215) (lf 35737416572945) (lf 136903762026649) (lf 3506535)) (node (lf 47832447049751) (lf 66524816023577) (lf 1612345848116297798) (lf 133051108442136)) (node (lf 103914386186381) (lf 47834057990151) (lf 136904768684216) (lf 548910))) (node (node (node (lf 10134610055) (lf 827482) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 5973385237) (lf 3506487)) (node (lf 10035389090457605750796) (lf 6863008549520194945170) (lf 1810525) (lf 3178869)) (node (lf 118209782145159) (lf 3959840811) (lf 15906660523) (lf 10469900316)) (node (lf 1288046537603203086) (lf 13490512009) (lf 139104664527037) (lf 117659958689846))) (node (node (node (lf 900812294652502150) (lf 1876080) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 1540278906820018198) (lf 3211591)) (node (lf 10403094675) (lf 12685090997) (lf 123709890863261) (lf 10939924496)) (node (lf 119309428072601) (lf 68723839311917) (lf 7718330451) (lf 10604036126)) (node (lf 123705863938201) (lf 5436448781) (lf 3449251) (lf 12483076154))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 66526963769429) (lf 3391835)) (node (lf 117108525703317) (lf 101167352135830) (lf 123709823844560) (lf 86871619387416)) (node (lf 87421711769739) (lf 581699) (lf 139104933028053) (lf 14362632278)) (node (lf 827437) (lf 1504246261309030414) (lf 3391773) (lf 16241279040)))) (node (node (node (node (lf 1335443) (lf 16643981390) (lf 1335443) (lf 1335443)) (lf 100066833784994) (lf 63228026216531) (lf 3359023)) (node (lf 43433863536651) (lf 11879678096) (lf 136903761928345) (lf 3178861)) (node (lf 87421443301511) (lf 136901614297257) (lf 1908841) (lf 10940022812)) (node (lf 121506840682637) (lf 13423403142) (lf 1024059) (lf 15033172014))) (node (node (node (lf 13355901063) (lf 16241279066) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 16443416787) (lf 3375425)) (node (lf 6493974569610265067656) (lf 3825639475) (lf 53332555816989) (lf 3375481)) (node (lf 7896026205551422750854) (lf 103916399583387) (lf 68727060930637) (lf 10603487262)) (node (lf 87421577519247) (lf 14564270217) (lf 139104597409980) (lf 15369420854))) (node (node (node (lf 5033271307) (lf 16644874360) (lf 5033271307) (lf 5033271307)) (lf 4094042157) (lf 972895731106496662) (lf 3359055)) (node (lf 14161207443) (lf 16443220149) (lf 1135030266232471756) (lf 9664200720)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 134706483585203) (lf 138549069316126)) (node (lf 1008894837821505688) (lf 14832738507) (lf 3211529) (lf 133053390143546))) (node (node (lf 24740957921293) (lf 1360113478899417126) (lf 66526963769369) (lf 3440993)) (node (lf 954862087519273109) (lf 1515577) (lf 1859683) (lf 100065759117336)) (node (lf 102815008776339) (lf 696397) (lf 9150688575524852891828) (lf 1335398)) (node (lf 1482915) (lf 53331750412361) (lf 3440927) (lf 14362001475)))) (node (node (node (node (lf 2617319431) (lf 14362124374) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 133604958691475) (lf 3522863)) (node (lf 81605370651179753903570950) (lf 102816619602099) (lf 9150593986187708924056) (lf 3342701)) (node (lf 118207768879239) (lf 833265998702641304) (lf 66528037642313) (lf 10469507100)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 1702428836518117434) (lf 917550))) (node (node (node (lf 9740205152083120300038) (lf 15033221216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749897) (lf 14564368533) (lf 3506497)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 68725987057749) (lf 3187075)) (node (lf 10330573028832560988180) (lf 103366643761306) (lf 16980484269) (lf 10603724830)) (node (lf 87421510402190) (lf 50033081294923) (lf 3162371) (lf 136351656640566))) (node (node (node (lf 2885902347) (lf 16241279078) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 118211594469526) (lf 3539279)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 1135028616360984732) (lf 9664413712)) (node (lf 17044376608779) (lf 139100905906333) (lf 134156727763122) (lf 12215148598)) (node (lf 352291) (lf 14027432077) (lf 3244303) (lf 639040))) (node (node (lf 95118293082253) (lf 1450033) (lf 123709622509769) (lf 3539297)) (node (lf 17044108140551) (lf 35737953558553) (lf 860261) (lf 10201186328)) (node (lf 1286173) (lf 1876169) (lf 1693419988130267224) (lf 16241680498)) (node (lf 1482925) (lf 62128917192781) (lf 3178789) (lf 917571))))) (node (node (node (node (node (lf 155659) (lf 737358) (lf 155659) (lf 155659)) (lf 30239724216359) (lf 123709085524113) (lf 3309863)) (node (lf 25839664226315) (lf 62126769446959) (lf 136903762043033) (lf 3359079)) (node (lf 47832447000599) (lf 66524816023605) (lf 1941733) (lf 15369175064)) (node (lf 121506840682651) (lf 1630279) (lf 136905574121688) (lf 12214255662))) (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 5704933397) (lf 3359031)) (node (lf 86871083442310) (lf 133603213631667) (lf 6107586587) (lf 3482023)) (node (lf 100615985488007) (lf 1531963) (lf 1941731) (lf 123155772080156)) (node (lf 157232243359766) (lf 14027399367) (lf 8389501021) (lf 12214337590))) (node (node (node (lf 92919001391241) (lf 835685) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431499) (lf 1540279456911474758) (lf 3293509)) (node (lf 3422740499) (lf 12685058227) (lf 139103322218709) (lf 83572547584016)) (node (lf 119307817394327) (lf 35738221977629) (lf 1657386792259289136) (lf 123155906297886)) (node (lf 123705863954585) (lf 1679437) (lf 3293443) (lf 117660227125306))) (node (node (node (lf 10403045515) (lf 16912449648) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 53332287348761) (lf 3490135)) (node (lf 10182981059645284720658) (lf 101717107859607) (lf 193520556769360) (lf 136349106503696)) (node (lf 50029859659787) (lf 175926223011896) (lf 136905641320661) (lf 639011)) (node (lf 1466531) (lf 43435743043599) (lf 3424537) (lf 1876032)))) (node (node (node (node (lf 1335431) (lf 835662) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 1728595) (lf 3244331)) (node (lf 43433863553039) (lf 62126769446953) (lf 136904298930377) (lf 3539303)) (node (lf 87421443301523) (lf 101717107974297) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 121506572230797) (lf 56630151012359) (lf 1121530463204868280) (lf 639022))) (node (node (node (lf 11208351879) (lf 1876058) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 7852433429) (lf 3522871)) (node (lf 10035389090457605750792) (lf 8929043885775664726162) (lf 53332555817045) (lf 3309941)) (node (lf 6715326495144419672198) (lf 3959775259) (lf 1859755) (lf 133051376877596)) (node (lf 88521357615255) (lf 14564335817) (lf 139104664395965) (lf 12214550582))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 119311441748167) (lf 3162443)) (node (lf 12013707411) (lf 12416622741) (lf 139103322218653) (lf 9664053264)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 7718330419) (lf 10604118046)) (node (lf 123705863938193) (lf 7315628109) (lf 3482023) (lf 15369453626))) (node (node (lf 13624369291) (lf 15906349229) (lf 53332287332377) (lf 3539291)) (node (lf 117110136316053) (lf 828762948696850582) (lf 123709823844512) (lf 10200834072)) (node (lf 102815008792731) (lf 614467) (lf 139104933028021) (lf 737315)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 3522845) (lf 16643981376)))) (node (node (node (node (lf 89070240874630) (lf 16912449614) (lf 89070240874630) (lf 89070240874630)) (lf 92370185240710) (lf 50033618214931) (lf 3440943)) (node (lf 25840603750407) (lf 11879645328) (lf 9150593986187843240136) (lf 3195245)) (node (lf 100615985504407) (lf 136901614297241) (lf 66528037642343) (lf 10469359644)) (node (lf 121508719763613) (lf 1646665) (lf 942171) (lf 827438))) (node (node (node (lf 13356032135) (lf 16643981402) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 14295916693) (lf 3408193)) (node (lf 7674566190327676371080) (lf 4094074931) (lf 51133398294557) (lf 3424633)) (node (lf 1253401) (lf 102816351084699) (lf 68727060930605) (lf 10603577374)) (node (lf 87971601793174) (lf 15638012041) (lf 139104597278908) (lf 12214648886))) (node (node (node (lf 1812062219) (lf 16912449637) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 118761685926038) (lf 3440975)) (node (lf 12013756563) (lf 16443154581) (lf 1008927826794610844) (lf 9664225296)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 133605898215603) (lf 376867)) (node (lf 1008894837821505680) (lf 13758980237) (lf 3260681) (lf 136351925076026))) (node (node (lf 42333143965709) (lf 1360113478899417102) (lf 123709622509781) (lf 3473761)) (node (lf 1237015) (lf 35737953558581) (lf 13060808269526108487714) (lf 102264782405656)) (node (lf 102815008776331) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 917539)) (node (lf 1417385) (lf 62128917192783) (lf 3473695) (lf 737347)))) (node (node (node (node (lf 1543626759) (lf 15369683030) (lf 1543626759) (lf 1543626759)) (lf 2751782921) (lf 133605092909203) (lf 3162419)) (node (lf 87420906365067) (lf 133602945179827) (lf 6241869907) (lf 3285391)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 108807751456828358694338600) (lf 10469531676)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 2072701) (lf 16241279022))) (node (node (node (lf 9740205152083657170950) (lf 15033303136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8560118009301034123400) (lf 16443482325) (lf 3522881)) (node (lf 7674638256168252833928) (lf 3825639445) (lf 53332555767837) (lf 3219847)) (node (lf 10330573028832560988168) (lf 846779546229620890) (lf 139104127393965) (lf 10603749406)) (node (lf 88521357631641) (lf 50033081278475) (lf 3187075) (lf 138550679928886))) (node (node (node (lf 5033517067) (lf 16643981414) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 1777753) (lf 3342675)) (node (lf 1220629) (lf 1396146674501828630) (lf 1843297) (lf 123154966773776)) (node (lf 32437673631771) (lf 851282596235411612) (lf 133605831098546) (lf 12482723875)) (node (lf 417827) (lf 15906611405) (lf 3457297) (lf 14362001472))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 136904298930391) (lf 3162467)) (node (lf 30238650343447) (lf 66524816023607) (lf 893029) (lf 117657945423896)) (node (lf 10478164980977407000588) (lf 1745101) (lf 1693419988130267192) (lf 16643981347)) (node (lf 1876141) (lf 62128917192777) (lf 3227941) (lf 16241279043))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033172046) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 123159329734856) (lf 3326247)) (node (lf 25839664226311) (lf 62125695688721) (lf 136904298930389) (lf 3424615)) (node (lf 30238650327059) (lf 35737953443865) (lf 2007269) (lf 10201382936)) (node (lf 86322065875085) (lf 47834058006599) (lf 136905574121656) (lf 12482723886))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 7046766601) (lf 6241853525) (lf 3424567)) (node (lf 86871016292486) (lf 133602945163411) (lf 6107521051) (lf 3506545)) (node (lf 118208171532423) (lf 4094124075) (lf 1941675) (lf 10469810204)) (node (lf 157232243359758) (lf 14564270279) (lf 8389500989) (lf 12214362166))) (node (node (node (lf 110511187435657) (lf 1876070) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 1540279456911474710) (lf 3342661)) (node (lf 5570224147) (lf 12148170901) (lf 123709890928797) (lf 85771570872336)) (node (lf 101715094462601) (lf 68723839311925) (lf 1990771) (lf 10604027934)) (node (lf 123705863954577) (lf 6241755211) (lf 3326211) (lf 12482986042))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 66526426882121) (lf 3539287)) (node (lf 86321931657363) (lf 828762948696850582) (lf 123709890961569) (lf 138548129792016)) (node (lf 50031738740763) (lf 175926223011888) (lf 136905641320629) (lf 1335374)) (node (lf 1859747) (lf 1504246261309063238) (lf 3522841) (lf 835648)))) (node (node (node (node (lf 1204363) (lf 917582) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 50033618231379) (lf 3309867)) (node (lf 25840603750411) (lf 62126769446929) (lf 123709622395033) (lf 3228009)) (node (lf 100615582834835) (lf 136901614297269) (lf 1612345848116068390) (lf 138548666662936)) (node (lf 121508719730843) (lf 98531217821732469624815622) (lf 1024115) (lf 14362001454))) (node (node (node (lf 13355835527) (lf 835674) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 14564368595) (lf 3277117)) (node (lf 10035389090457605734408) (lf 8929061900174174208146) (lf 53332555817037) (lf 3342709)) (node (lf 7895918115861830975622) (lf 103916399648939) (lf 129757540335786) (lf 136349911810076)) (node (lf 88521357615247) (lf 15638077641) (lf 139104127525053) (lf 123157516910646))) (node (node (node (lf 1812045835) (lf 16242221170) (lf 1812045835) (lf 1812045835)) (lf 3020251149) (lf 119311441748119) (lf 3244363)) (node (lf 10403111059) (lf 16443187381) (lf 139103053717661) (lf 100065222246416)) (node (lf 7969714099905612644488) (lf 95509714816837451367415836) (lf 134706483716307) (lf 133051511095326)) (node (lf 123705863905425) (lf 7315496973) (lf 3514795) (lf 12483084346))) (node (node (lf 7453250302387237781643) (lf 15906218125) (lf 66526963769417) (lf 3318163)) (node (lf 954862087250813074) (lf 101167352037526) (lf 123709823778976) (lf 10939990040)) (node (lf 102814874558611) (lf 680003) (lf 139104664330421) (lf 1335386)) (node (lf 1384611) (lf 1712209) (lf 3359007) (lf 16912449600)))) (node (node (node (node (lf 1105927) (lf 14362034262) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 102158438020455122562727954) (lf 3457327)) (node (lf 43433863536647) (lf 1466419) (lf 8265118743802991411352) (lf 3244397)) (node (lf 118208171548823) (lf 136901614280857) (lf 62129454243913) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 942139) (lf 1876014))) (node (node (node (lf 7305658333200028598407) (lf 16912449626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 14832836821) (lf 3440961)) (node (lf 7674638247921714299016) (lf 3557187605) (lf 51133398229021) (lf 3449251)) (node (lf 48929945346069) (lf 103366643826858) (lf 13429788191944442740780) (lf 100066161770526)) (node (lf 87971601793166) (lf 8560262142083443769480) (lf 139104060407996) (lf 12214730806))) (node (node (node (lf 2885804043) (lf 16913309820) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 972895731106496662) (lf 3457359)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 1135030266232471708) (lf 9664315408)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 134156727894226) (lf 1335342)) (node (lf 1008894837687255184) (lf 14832771277) (lf 3326217) (lf 138550948364346))) (node (node (lf 9887797121271134789642) (lf 1360113478899384334) (lf 136903762043093) (lf 3490145)) (node (lf 17044108140563) (lf 31339772813337) (lf 133056209641634) (lf 10201071640)) (node (lf 711654513434574986) (lf 1679561) (lf 2039929) (lf 1335408)) (node (lf 1482921) (lf 53331750412305) (lf 3490079) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 14362132566) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 117661972979858) (lf 3277107)) (node (lf 87420906365063) (lf 102816485367955) (lf 6241869899) (lf 3375473)) (node (lf 100615985488019) (lf 1116994424628740248) (lf 108807751488355205353373736) (lf 10469621788)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 8389566573) (lf 16643981358))) (node (node (node (lf 84122371432583) (lf 133055940280416) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 14832803989) (lf 3547567)) (node (lf 1204243) (lf 7852204085) (lf 68725987057741) (lf 3342715)) (node (lf 101715094462613) (lf 102816283967642) (lf 1657386792527921232) (lf 10603839518)) (node (lf 88521357631633) (lf 12175256454401242972170) (lf 3227907) (lf 12482773050))) (node (node (node (lf 9597722763) (lf 16912449638) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 53332287348821) (lf 3359063)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 1585320401323098192) (lf 9664512016)) (node (lf 50029859676187) (lf 1135011022027194524) (lf 2007157) (lf 12483584058)) (node (lf 811043) (lf 14832738445) (lf 3490065) (lf 737344))) (node (node (lf 918828891648401546) (lf 62125695688749) (lf 123709622509721) (lf 3228003)) (node (lf 47830836387863) (lf 31339772715033) (lf 958565) (lf 10201284632)) (node (lf 10478164998020038606868) (lf 1876173) (lf 1693419988130136120) (lf 16644333688)) (node (lf 1876149) (lf 53331750363153) (lf 3260709) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 827470) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 114912656949392) (lf 3162411)) (node (lf 25840603766799) (lf 62126769446957) (lf 123709622493337) (lf 3457383)) (node (lf 30238650327047) (lf 66524816023593) (lf 57731273252903) (lf 10201464856)) (node (lf 121506572230805) (lf 56630687948871) (lf 136905573990584) (lf 524334))) (node (node (node (lf 13355786375) (lf 15033172058) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 7852466261) (lf 3473719)) (node (lf 1187857) (lf 133603213598867) (lf 12765561280206010400794) (lf 3539313)) (node (lf 118209782210711) (lf 4094124059) (lf 15906660555) (lf 10469818396)) (node (lf 157232243326990) (lf 15638012103) (lf 8389369917) (lf 12214452278))) (node (node (node (lf 110512261177481) (lf 917605) (lf 110512261177481) (lf 110512261177481)) (lf 12550758539) (lf 1540279456911376406) (lf 3162439)) (node (lf 3422773267) (lf 16443154611) (lf 139103322218701) (lf 86871082516496)) (node (lf 119307817394325) (lf 35738221912093) (lf 7852679219) (lf 15369224222)) (node (lf 88521223381137) (lf 7315529805) (lf 3350935) (lf 123157785346106))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 66526426882073) (lf 3359067)) (node (lf 99516339658901) (lf 101167352135846) (lf 123709890896033) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 175926222979120) (lf 139104664576213) (lf 14362001443)) (node (lf 434221) (lf 1504246261309063182) (lf 3244315) (lf 917568)))) (node (node (node (node (lf 1335435) (lf 16241279054) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 47834460741651) (lf 3326251)) (node (lf 43432789794827) (lf 11879678120) (lf 136904298930329) (lf 3342697)) (node (lf 118207768879251) (lf 101717107875993) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 103914654638229) (lf 118210990497927) (lf 1024091) (lf 737326))) (node (node (node (lf 11208417415) (lf 917594) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14832804051) (lf 3350935)) (node (lf 79724190736521) (lf 1482805) (lf 68725987057755) (lf 3252619)) (node (lf 7896026202252887867526) (lf 103916399648923) (lf 1941613) (lf 138548935098396)) (node (lf 88521357582479) (lf 15638143177) (lf 139104597410012) (lf 12214640694))) (node (node (node (lf 2885787659) (lf 16643981413) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 118761685926086) (lf 3342667)) (node (lf 12013723795) (lf 12685058197) (lf 139103053652125) (lf 102264245534736)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 134706483716275) (lf 136350046027806)) (node (lf 725166411895472272) (lf 14027432139) (lf 3547567) (lf 12483166266))) (node (node (lf 15944059559947) (lf 8707709976289488486540) (lf 53332287234073) (lf 3375457)) (node (lf 954862087519248530) (lf 100617260679318) (lf 123709555343520) (lf 10200924184)) (node (lf 102814874558603) (lf 811075) (lf 9298276040563618513076) (lf 15033720928)) (node (lf 1417379) (lf 53331750412365) (lf 3408159) (lf 639043)))) (node (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (lf 3288670247) (lf 133605092925651) (lf 3506479)) (node (lf 43433863667727) (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3309933)) (node (lf 100615582834823) (lf 136901614182553) (lf 66527500755017) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 745531) (lf 835630))) (node (node (node (lf 1122313) (lf 15369764960) (lf 1122313) (lf 1122313)) (lf 15637881001) (lf 16443449557) (lf 3473729)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 68725718605853) (lf 3539321)) (node (lf 48929945346057) (lf 103366643826842) (lf 16980484301) (lf 102265185058846)) (node (lf 87971601760398) (lf 1663051) (lf 1139544861982818492) (lf 133053121708086))) (node (node (node (lf 5033287691) (lf 917606) (lf 5033287691) (lf 5033287691)) (lf 4094009357) (lf 118761685827734) (lf 3490127)) (node (lf 14161436819) (lf 1499191) (lf 1135030266232406172) (lf 117657408552976)) (node (lf 1269787) (lf 139100906021021) (lf 134156727894194) (lf 12214255651)) (node (lf 319523) (lf 15906513101) (lf 3293453) (lf 548928))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 119311441764505) (lf 3514795)) (node (lf 30238247673875) (lf 35737953558569) (lf 827491) (lf 10201096216)) (node (lf 837755303000948874) (lf 1745097) (lf 66527500640313) (lf 16241279011)) (node (lf 1876137) (lf 62127843434513) (lf 3522847) (lf 835651)))) (node (node (node (node (lf 4764852231) (lf 14362214486) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 133055135768722) (lf 3309875)) (node (lf 79174434898054) (lf 133603213615283) (lf 6241869851) (lf 3441009)) (node (lf 118208171532435) (lf 1116994424628641944) (lf 136904835670185) (lf 117658213859356)) (node (lf 8117414157133615890572) (lf 5973286921) (lf 8389566557) (lf 16912449582))) (node (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (lf 32438747504683) (lf 16443416725) (lf 3178821)) (node (lf 3422724115) (lf 7852236853) (lf 53332555702301) (lf 3416479)) (node (lf 119307280507029) (lf 1548349) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 123705863954589) (lf 13758980235) (lf 3260675) (lf 12482797626))) (node (node (node (lf 10403029131) (lf 16241279088) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 53332287348809) (lf 3424599)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 193520556802136) (lf 9664593936)) (node (lf 50029725442067) (lf 35738222010417) (lf 112434676543674628493180980) (lf 524323)) (node (lf 1368227) (lf 15906480269) (lf 3522833) (lf 15033172032))) (node (node (lf 918828892453707914) (lf 35737416622121) (lf 136903762043081) (lf 3309923)) (node (lf 30238247673863) (lf 66524279136281) (lf 1876195) (lf 123155503644696)) (node (lf 10478164998020038606860) (lf 1876181) (lf 1693419987324829752) (lf 16912449571)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 3309861) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a435c4fb0a69 0x1b42436c285051a 0x21b643686cb0506 0x142a437c3f307c9) (w 0xe02438c1d703ba 0x21b42a148738756 0x21de360868290eb 0x1b042f648798c62)) (q (w 0x68c43dc6310bdb 0x184a43fc36710fb 0x220e34288818d6a 0x221641c8513107d) (w 0x144c443c4710e09 0x222e36086309113 0x218441d84710e0d 0x223e0b281a2911b))) (q (q (w 0x18ea448c0cd066d 0x224e1b3863b8b9e 0x225634286b50be1 0x221e42d88871071) (w 0x17d41b385cd0c71 0x226635a86b2912f 0x22762bd889b8c6a 0x227e35986b50d3d)) (q (w 0xe02450c28d06cd 0x1b0430848a38902 0x229e35a8670914b 0x22ae27188a98d66) (w 0x19ba456c5130af1 0x22c60d388af8bda 0x22ce41985970fa5 0x22d63a085970e6d)))) (q (q (q (w 0x15f245bc6c10d61 0x19ba45cc5c90d66 0x21dc35848bb8d82 0x144c4568509117b) (w 0x20bc2cb87ce917f 0x20b42cb87cc9183 0x215c1ff86dc9187 0x190c33685fe918b)) (q (w 0x23261b988c783d6 0x232e2be889b06cd 0x1842466c5cb0d0d 0x22dc31146119116) (w 0x22de360869c9117 0x1a52467c5cf0bed 0x14d42fd88d18d5e 0x234432048d383d6))) (q (q (w 0x1772468c3730a6a 0x82413845dd8cee 0x235e15182e891ab 0x23660d281570671) (w 0x1ca246dc28306cd 0x17ca46ec82f0962 0x1f1a46fc6150d46 0x165c41748e18b2e)) (q (w 0x23962cb882691c7 0x21d2473c11908ad 0x15dc2a148758a26 0x19bc34e836709c6) (w 0xa9c00945778c62 0x1ae430d48e983c6 0x23ae09381b88c37 0x15ca476c2fb05b1))))) (q (q (q (q (w 0xeac22b48ef859a 0x22dc34148f18746 0x237c0d248f38a7a 0x23de07d81a691eb) (w 0x162247cc2c10551 0x15842ac48fb8906 0xd9443d81a691fb 0x240624684ee91ff)) (q (w 0x240e3f683570f79 0x4a482c357066d 0x4540a649078ed2 0x19dc33a490988fa) (w 0x1384486c6391217 0x24463518654921f 0x185c489c6770cad 0x17262e48624922b))) (q (q (w 0x199a48bc8af09c1 0x163c3ea46678d82 0x1db400949198f8a 0x1f140b6816f0edb) (w 0x243e48783649237 0x4a48ec7810025 0x1dbc00947618ec2 0x1d763ae80128edf)) (q (w 0x247e26384c30701 0x185223bc4771145 0x18dc13a86158b96 0x24260e189089147) (w 0x140c282835b0b61 0x188a490c1fb03fa 0x226c2be49238d82 0x249e4918630924b)))) (q (q (q (w 0x1734314492985ba 0x24b62fa82dd1257 0x24be28185050b5d 0x17c4498c6b50cbd) (w 0x197249ac4471267 0x24e635889378d82 0x1a9a49dc5c90be1 0xb7a49ec5430b9e)) (q (w 0x4a495c5f51256 0x173c30c493f8eb2 0x1ea417d88228b9f 0x11843dc49418fb6) (w 0x19ba4a1c7ad0f52 0x17342fa4945926e 0x1f7c17d883e928f 0x5cc00949498f5a))) (q (q (w 0x9d42e686169297 0x170430e45cd8bea 0x7fa2e0c5fd052e 0xdca2fac81b0ed2) (w 0x14142d8494d8c7e 0x1e040ff494f8a06 0x171c300478190aa 0xaec46345c783d6)) (q (w 0x42c0d942bb86e6 0x15842c3460182e2 0x1da63b4894a918f 0xcf24a5c5050aad) (w 0x2294337495180ca 0x1804009495384ea 0xd923acc7a10eb2 0x78c1774955921a)))))) (q (q (q (q (q (w 0x5c43b6495783be 0x15842ab495982e6 0x2576451836492b7 0x19bc4afc6c10ca1) (w 0x19a24b1c3e912c3 0x15842c146698d7e 0x259e48885f292cb 0x2204312496987d2)) (q (w 0x1e2c4b481a68c4b 0x24d40d348818e66 0x25ae35a865292d3 0x69a4b6c5130a19) (w 0x1d54009496f912e 0x255e4ab801292e3 0x32421e818701dd 0x1d963b2801292e7))) (q (q (w 0x69a4bac2c501dd 0x84a4bbc27511be 0x14142c2497983be 0xa84174497b8a02) (w 0x172c350497d821a 0x1e724c0c54312ff 0x209a4c1c78d08c2 0x12de3918841096e)) (q (w 0xc7618f81f50639 0x6ca18fc28106cd 0x8424c2c1150376 0x82441649878452) (w 0xcda4c5c7ab1313 0x9da4c6c2c10592 0x1ae42dc46258c4a 0x7ac00285f9131f)))) (q (q (q (w 0x256404e86d89323 0x265621c80ee9327 0xd924cbc63106c9 0x124ccc2730c22) (w 0x15fa2dcc5bb0b72 0xd8a2ddc2dd1116 0xbec385488b867e 0x77c108499b85f2)) (q (w 0x1e0c17d87868423 0x267e17f857c933b 0x13d24d0c2090a1d 0x189a27ac1e509fe) (w 0x249c47649a38b96 0xbec1b349a586ce 0x26a6289857e934f 0x150c45bc8b70ca1))) (q (q (w 0x172e2e586369357 0x1a824d6c55d0b5d 0x26be1b385cb8b96 0x26c62ae833f0b65) (w 0x15c24d9c2fb0e71 0x249c16d49b5886e 0x26b24dcc363136f 0x268c34349ad8a5e)) (q (w 0x268e29785b48d0f 0x16d24ddc20905b1 0x15742be49bd8876 0x27062888508937f) (w 0x1bfa325c6b90c95 0xa0436f49c38206 0x271e14189c58f32 0x1a724e2c86d1389))))) (q (q (q (q (w 0xbfc3f549c9926e 0x27361d283909397 0x1a124e7c45908a6 0xcc22c49d18d6a) (w 0x10d41c049d3805e 0x11cc23c838093ab 0x27660df84ec93af 0xc824edc48b0701)) (q (w 0x13d429649dd83e6 0x277e217838089eb 0xa424f0c4670af9 0x1622148c29303e6) (w 0x1482149c2f10a22 0x278e2c18587046e 0x25e230cc93d0c31 0x2796174893d8452))) (q (q (w 0x6cc06989e785de 0x1bb400949e9823a 0x27ae34f85428ddb 0xdcc002898f0c7d) (w 0x16ac1688572931f 0x7b60f6801293db 0x6d24f7c3ad0701 0x13c42ab49f18136)) (q (w 0x27d615182ee93e7 0x27de27783d509d5 0x13aa4fcc2a30679 0x16ba4fdc4ed0756) (w 0xbe437749fd886e 0x7140da49ff8f06 0x11c1c04a018136 0x255426f404783ee)))) (q (q (q (w 0x13541bd84d692ab 0x135e1ff84e289ab 0x21d4501c6770d49 0x8a40ff46578cae) (w 0xba417782c9048a 0x28161518337067a 0xe0c3ce847b08ad 0x194435083e910ea)) (q (w 0x18c431b86c10d46 0x1e644e283f706ce 0x40c3c6878b0f2e 0x2814040878313fe) (w 0x164c3c2879b0372 0x1bbc3c3878f0b2e 0x6cc0e281c30d96 0x281607987550f2a))) (q (q (w 0x231a473c47711cd 0x27fc17d879d091e 0x1e0c3c389b905e2 0xce414a82a3067e) (w 0x164c3cd8247067a 0x2816502858f0f3e 0x137a503c1c30c01 0x11fc2c14a0988c6)) (q (w 0x8dc2c34a0b8a3e 0x16cc3cf4a0d8b06 0x17062e081ea941f 0x2d22a3c2b70a8e) (w 0x1112508c3d507ba 0x2322499c1a31266 0x22bc26f4a1384b6 0xa8c2ad4a158346))))))) (q (q (q (q (q (q (w 0xee41dd898e942f 0xb6c49d81a69433 0x28761a583629437 0x287e16385510ae1) (w 0x101a492c92506c5 0xddc27484eb0396 0x25142714a2186f6 0x10344c74a23888e)) (q (w 0x121c1c04a258826 0x12144ed4a27891a 0xb1c168833493b7 0x22be45784e29453) (w 0x56c0d14a2b834a 0x11c4455857e945b 0x8c02448ab8a26 0x6da024c0bb016e))) (q (q (w 0x280c33a4a2f8382 0x28c615185569407 0x1e12519c58f0f1d 0x163c3cf4a358b2e) (w 0x137a51cc567146f 0x24ec16d4a3b895e 0x28fe33784e2947b 0x197e32f88a709bd)) (q (w 0x19740d184a30889 0x19bc31e86c10bee 0x22bc0d144a38cf2 0x229e1f9853c8bef) (w 0x24d608489350345 0x138a520c24713f1 0xa8c51a4a4387e2 0x19fc2798508948b)))) (q (q (q (w 0x2926519879e948f 0x1c4a22ac39108a9 0x12bc258879f06ae 0x283e2578a0f1497) (w 0x2936107830f05d9 0x14f2507c4a9141d 0xdca527c4df1406 0xc243c346458c8a)) (q (w 0x294e08d86ee94a3 0x144c28488bd0afd 0x188a52ac7970f32 0x267416d84df1176) (w 0x23cc28446238f06 0x23ce28983f31177 0x23a2331c6770cc5 0x4244404a57848e))) (q (q (w 0xfb436587330112 0x13ac27481cd0386 0x227c29e48818f16 0x1e5c3cc8513115a) (w 0x19e431d8a1c913f 0x18ae31e862a94b3 0x114a440c8810ddd 0x155252dc44f0062)) (q (w 0x28cc3cf85670a46 0x296652c84de94bb 0x227e3cc83f3113d 0x220622d84671101) (w 0x297e52d8391089d 0x28da530c3f30a81 0x29741c08a638a6e 0x11ec4f14a5d8f2a))))) (q (q (q (q (w 0x299e23d84e894cb 0xba4534c02f12f1 0x7d45344a6b85ce 0x1e3a534c2e705d2) (w 0x10c44f14a5d94ba 0x298c1c0842d14db 0x110a537ca5d0f2a 0xfcc1c3853d1392)) (q (w 0x1a8c33984e29393 0x29ce29e8a718d42 0x1e344c189c90f15 0x144c5318381082e) (w 0x1e543cc8a6f0f3a 0x1e5c52e840b0a5e 0x4240d14a638f22 0x298e531878e94df))) (q (q (w 0x29d61ed83d709d1 0x29b253bc5371491 0x298c53b838113b6 0x15fa536c79514ba) (w 0x18fa528c6b114a2 0x18fe1b9867b0d72 0xe04216842f09d1 0x29745318a770f2a)) (q (w 0x13cc232863e94c7 0xf9445d84430772 0x1984328878b070e 0x1a8434e86a30d82) (w 0x1e3453183ed0a7a 0xe0421084170f1e 0x1e243cc851314ee 0x15143ca87930ea6)))) (q (q (q (w 0x1e7452e840b0a5e 0x1aaa210c79714da 0xdcc2af86430cda 0x1a86289850888cb) (w 0x158452448bb89e2 0x1906320837294bb 0xcfc3c389ff06c5 0x19d433b8639148a)) (q (w 0x15642d884a909ba 0x163c3cf85610b5e 0x1e643c583f30842 0x291652f848308b6) (w 0x1e3a531c5610b5d 0x29745324a45948a 0x29163ca8a450f22 0x110a52ec58105d1))) (q (q (w 0x194432e886f0942 0xfcc26e866f0d82 0x1e3c3c8878b070e 0x278c25484c708b6) (w 0x28cc3cf856114c6 0x29143c687950702 0x12863cb84210f32 0x170c28a866d148d)) (q (w 0x104c00d8005144a 0xfa422184470776 0x1a24328865d10de 0x19d433786770d82) (w 0x104e1f9838709ba 0x1bba116c22d0a41 0x137228ac44701fa 0x1262328c447128a)))))) (q (q (q (q (q (w 0x197622784590236 0x21ba1b9c64306e5 0x19bc32984dd093a 0x1a0c34286c10d6a) (w 0x9544f5464387e6 0x1acc29a86b50ca7 0x1ae42bc889f0d22 0x13cc2aa867b0aba)) (q (w 0x1e4c3a9878909e2 0xfcc3cb85130a8a 0x190c28445358f32 0x19d63cc87970a26) (w 0x292c35a867109b9 0x153c2bc83350d66 0xa54311454f8aba 0x14b42a78559141e))) (q (q (w 0xefc2cb8785048e 0x3cc08c810f0026 0x19d41c184590cba 0xfcc22d84990a6a) (w 0x1d543c8878b14be 0x1e541c083c30842 0x1e64250879d0a26 0xd8a2a7ca330f2e)) (q (w 0x1ad431a87870612 0x11f42bc86ef0d66 0x157419f8a5f08b6 0x153c48f85af0b6a) (w 0x1e7428987950842 0x1e7c3cb87990942 0x14d433a454f9466 0x1e5c4c1878b070e)))) (q (q (q (w 0x1e343c7879d0786 0x18d44ce83628a6b 0x1acc27886b5142e 0xcfc2898579117e) (w 0x172c1b246238f0e 0x100432ec86d10ea 0x188c22d84e907da 0xcfc2cb87850f0e)) (q (w 0x16bc2da83870aba 0x14d43c8891f0f16 0x1e7c3c7854f0f1a 0xe043cb84211466) (w 0x1e64250879d0f2a 0x14d612a88d08943 0x14f42a1846d08d2 0x1e4c3c4869d147e))) (q (q (w 0x11ec52f454f8a26 0x114c08786ee8c47 0xf9a33bc45b08e2 0x1a462708683893a) (w 0x195435185f30349 0x1ace04483e90cab 0x28d2360c96309c5 0xb0c50681ff06aa)) (q (w 0x1e7c53185b1086a 0x10843ca87550b1e 0x1e3c25085630ab2 0x1e3c51c84a0913f) (w 0x10d42d78a48917f 0x251645f84a10842 0x130c3c889830ce9 0x1e742c7879f0b5e))))) (q (q (q (q (w 0x1e341c3855509e2 0x297c3c787970f16 0x22fc44f84a10842 0x11cc52f44a1928a) (w 0x1e5c35087988ceb 0x26741848a52913f 0x25ac34248bf8f0e 0x25162638a368d0b)) (q (w 0x29244b1c91f0b5d 0x27ae1c3886e92d7 0x1084250854d12d5 0x8a4109496b8f2a) (w 0x110a109c2e905de 0x22042bf89399272 0x3441098783133a 0x1e7420e85130012))) (q (q (w 0x258c53184310aa2 0xe1c519879f123e 0x10843ca87550f1a 0x1e643cb84a10816) (w 0xc2449242138f16 0xe044a2878e8eab 0x1e542508213082e 0x251604481a49103)) (q (w 0x1e3c2a88963146d 0xe0c1f44a0f8f2a 0x28ce17c8366944b 0xcfc3ce865d0f0d) (w 0x163c3cf85b514c6 0x1e5c27483ed0802 0x1e1a32ec78f0f32 0x1e7c2da833f0eaa)))) (q (q (q (w 0x11f43ce86ef0b1e 0x157432e845b08f6 0xe044408a0f0aae 0x1e543c78213082e) (w 0x84e4b584a10842 0x1976174802f05cd 0x25d23aac06b0781 0x78c15648818196)) (q (w 0x15c62828570855b 0x15ba155c1e30555 0x78c154456f8a0a 0x23be28288ee8553) (w 0x14822b9c5050ae5 0x78c47c45218a02 0x25ae0ef898691f3 0x287a4bac5051369))) (q (q (w 0x10ec4f649878a0a 0x157e27e855e936b 0xef21c6c3690719 0x76412043bd86d6) (w 0x146e27c851a8483 0xa5a28ec4f90a39 0x75c105429783b6 0x10561b684148417)) (q (w 0x13ca106c1d70419 0x45c52644f383ba 0x28160b98a0493db 0x151a507c4c51441) (w 0xdac50c454789fa 0x170e2e180049433 0x122e2c5c50009 0x16fc00245bd8b7a)))))))) (q (q (q (q (q (q (q (w 0x16fe2fc81ea800b 0x7aa2fcc5fb03d5 0x17fc0f545fb8bfa 0x166635e859883d7) (w 0x178a2f4c6bf0bd1 0x1a8c2ed45e38d6a 0x177e31e85de8bb7 0x17aa2f2c63d0bc9)) (q (w 0x1ae433d45eb8c7a 0x17fe35c86468bfb 0x1a4a303c6b90c0d 0x1aec304463d8d76) (w 0x191e357867c8c13 0x16f233dc6af0d19 0x1abc2fc45bd8d5e 0x190635786408bf3))) (q (q (w 0x122e9c69b0ba5 0x1a6c2fd40058d36 0x175e33685d68bf7 0x170a2f0c66d0bc1) (w 0x19b41b945c38cda 0x175631785d486e7 0x183a302c62f0c09 0x18bc310460f8c5e)) (q (w 0x171631785c48c43 0x4a0efc1df0025 0x79400941f183e2 0x7860f0801283cb) (w 0x4a0f1c1e30025 0x1dc400941ef83de 0x19b63bc80128c5f 0x4a33ec7750025)))) (q (q (q (w 0x1df4009468d8e22 0x4e36480128d27 0x7fa005c00b03fd 0x440ff400f801e) (w 0x13dc1b784f28023 0x13ce218898683ff 0x151a34dc5051369 0x24e4456454783b6)) (q (w 0x1abe1af857a8d47 0xbba35ac02512f1 0x2c0f146b98056 0x3444f346bb801e) (w 0x97c1ae46bd8012 0x1b2631d83648d7f 0x156a388c5c30c3d 0xfaa3b8c5570862))) (q (q (w 0x5ac19b46558caa 0xd261a485c68eeb 0x1de6091811d03c9 0x1df61fb897f0a81) (w 0x107249cc0d10839 0x72c276498781ae 0x15fa4dac4c90802 0x28861b38a1f9136)) (q (w 0x3c008800b12e1 0xa542058558946b 0x27ce14a89f2946f 0x28e6152811d05d1) (w 0xd8a51fc22705cd 0x164c3c74a458c76 0x29361098a478f36 0xf92529c87b06c5))))) (q (q (q (q (w 0x21d2536c53d116e 0x68c3994a7792fe 0x29ee1ab85b294f3 0x286253ec0f308ad) (w 0x15f21c4c389070a 0x26c635883631362 0x6da53fc09d036d 0x172c2a14a8181e6)) (q (w 0x35c35e4a8386ce 0x2a1616885708d7b 0x65e0d9813f032d 0x16d2543c02d08b1) (w 0x28d2542c5af150a 0x292c2da4a358f2a 0x7c1c64a898952 0x13342678380803f))) (q (q (w 0x27f621a89fc9517 0x45422b4a8d950a 0xf9c00f83e4951f 0x2a4613c8366803f) (w 0x2a4e2bf82bd0abd 0x2a562b384170aa9 0x115a549ca930af1 0x6c2e24a978236)) (q (w 0x2a661f483e500ae 0x111c06284150cb6 0x15c1de40c58886 0x29e202bc3e907ca) (w 0x14d220ac0f3022a 0x144c29e85430796 0x196e2e3868e8a6b 0xd8c347c90d09bd)))) (q (q (q (w 0x2a6e522867894f3 0x2a6602b8a990c9d 0xd8a54ec3b707cd 0x23bc5344a9f8b42) (w 0xd044aa4a698ae6 0x13744548a929543 0x163c2c9849b081a 0x16dc52584dc881b)) (q (w 0x24c42ae852f0ce2 0x103422186a31392 0x14240ff85fd0d52 0x1e5c1c385130c86) (w 0x165c3c2879907e6 0x1e3c2c7879f0b26 0xf9424e84dc881b 0x198449889110ce2))) (q (q (w 0x10343ce46438886 0x27aa206c9830f1a 0x257c3cb84130772 0x1e641f984dd0cde) (w 0x1e343a987890f26 0x12a43c785931306 0xb0c155440d881a 0x2a4a351c3390827)) (q (w 0x1a64356886b06e2 0x95410e82bd0b8e 0x22642a188ad0afe 0x293c339867112fe) (w 0x68a15ec51309ba 0x1e4c15e4699922e 0x1e643cb83f30ea6 0x1aac44c8a928d53)))))) (q (q (q (q (q (w 0x12ac29a83730d3e 0x1aae28982bd095a 0x29b40ff83b90c7d 0x18fe1f9851311e6) (w 0x2674479c89d06c5 0x16d42ae833f0f0e 0x18fc29789838b5e 0x114c37783830236)) (q (w 0x116c2348471089e 0x1e6428983f30d56 0x1e4c25083930f2e 0x1e7c3c787530f12) (w 0x2a2415e49c98f36 0x1e142c987530f26 0xfcc2c7879f0b2e 0x292e08d898293d7))) (q (q (w 0x227c43589d10ca5 0x115c1c1863f0ca7 0x19fc34b81ff1496 0x11a423883730dde) (w 0x144c4f5845b08da 0x10841c087970786 0x105c3c487930f2a 0x10344e4879907e6)) (q (w 0x1e6c2c7879f0f3a 0x1052210c78f0b26 0x233c48584e1093e 0x14bc29e86a70d4a) (w 0x1e7c22b811b1306 0x1bbc22d878f0b1e 0x1ac19e498388e2 0x91c2a685510a5a)))) (q (q (q (w 0x18fc4b8852f0b5e 0x11a44c18383071e 0xe4c3cb85130d56 0x106c3cc83f30842) (w 0x1d4c3c487931392 0x165c3c2840d0f3a 0x163c3cf85930f36 0x17b420a44218f1e)) (q (w 0x454399854f02ba 0x11c438984570dde 0xaf41e184cf08b6 0x128420b87970702) (w 0x1e743a987930f2a 0x1e64254879b0f3e 0x91c0b78338882b 0x106c47389710a9f))) (q (q (w 0x116c238844f0dde 0x134c3cb8357057a 0x1e5420a837506ee 0x1e3c3ce87530f26) (w 0x1e6c3cf87990952 0x7fc32942bd89b6 0x18fc1b9867f0d2e 0x144c23684690786)) (q (w 0x105c3cb86a90702 0x1e243c987950942 0x164c3cd858f0f3a 0x153a20ac79907e6) (w 0x106c33b463f86ae 0x134c354863f12e2 0x10541ba8377071e 0x1e641f982bd0706))))) (q (q (q (q (w 0x165c3c284db0f3a 0x164c3cd858f0f3e 0x1084254840d0f1e 0x10363188366857b) (w 0x145220ac0d305d1 0xb9a210c45b091a 0x267410085158546 0x21dc1b3850d05e2)) (q (w 0x21b4353869d0c76 0x194e289878710ea 0x1e341b388bf11e1 0x194c35383870c76) (w 0x1e5c3c3887510da 0x1e6410983ed0806 0x40c080820a8ca7 0x111c28686050516))) (q (q (w 0x24dc43b868106ce 0x1adc35881ff0c76 0x144c184857f14aa 0x1e1c080c7990f2e) (w 0x1e343778797070e 0x13bc22d8479091a 0x1e742cb87850ca6 0x291c109878f0a8a)) (q (w 0x402105c2bd0f22 0xd5451a410188ce 0x1bbc08087868c0b 0x195c1f441018386) (w 0xe1c08087330112 0x82c2a2879d0f2e 0x100c36583ed0f32 0xaf43c88a470426)))) (q (q (q (w 0x40615e879109d2 0x1e14502812512e1 0x29dc2f946538b2e 0x194c3998089034e) (w 0x113c079841b0f2e 0x100c1d188f10d96 0x1e34274878f07da 0x1e44109879d0202)) (q (w 0x4063cc8a47057a 0x25fc2be89ad0a81 0xd9c31a86371132 0x1e1c43683f70612) (w 0x2942329c1c50d96 0x144c1c38421126e 0x1e6422d86530e66 0x1e343ce8a490416))) (q (q (w 0x40424686ef08f2 0xaf43c88a470426 0x21d43cb41018f2e 0xfdc1b3863712fe) (w 0x7143658799138a 0x1bbc3ce87870612 0xaf43c8820b0386 0x1e641fb88748843)) (q (w 0x1b2c4a285f312fe 0x1ab2329c797039a 0x109c2af82510b8e 0xd8c1b382050566) (w 0xb7416d857b0afe 0x17b42e488990c62 0xc2407d81a30be2 0x3e40478990840b))))))) (q (q (q (q (q (q (w 0x9441a1828b01ea 0xd8c1b381a3034a 0x21aa047c63b119e 0x150c29e869704aa) (w 0x227c1dc83e106e6 0x155c20584f1094e 0x15fc2ae84270ab2 0x1a2c35386b70af6)) (q (w 0x1e0c151808f0cd6 0x1e243c98309040a 0xe4c2a2859b0ea6 0x57432986ef0952) (w 0x108439984cb0e26 0x1e5c10587990a26 0x1e3c2cb87850426 0x291c15e87910202))) (q (q (w 0x23e3c3879d1492 0x15e02b864b1299 0xab2080c38f08ad 0x81617782ed0582) (w 0x6e422b80811449 0x11fc23a83808417 0x12e422e84dc84ab 0x12442448380855b)) (q (w 0x10d41ea8872857b 0x194e1648a348843 0x195e29c83550b69 0xcd419c80d30555) (w 0x1a5e15082ee8cef 0x161a354c5110a19 0x40c3c146ab861a 0x293428f8a348d97)))) (q (q (q (w 0xfcc3cc47138a72 0x1d4e52e85568e67 0x138a355c5650d55 0x280c2704793921a) (w 0x227e07d81a28f3f 0xcda45fc90b09c5 0xa7c2ac49718546 0x235c4ff49838aca)) (q (w 0x1e143c3836305e2 0x137c33c863b0b2e 0x1e3c22684a9067e 0x14dc2508a630b62) (w 0x1e5412a847f0906 0x23c2b0845b0f22 0x1b2a4ceca471492 0x156424886ef0546))) (q (q (w 0x126c328840b0942 0x116c2cb86430f0a 0x1e443998797070e 0x291c524808f0ac2) (w 0x12863c7899d0f1a 0x24dc16d8a370889 0x190e1b186311246 0x298c2d8835709a5)) (q (w 0x1e7c29e46518ac2 0xdd41bb86510a5e 0x1e3c2cb878513c6 0x160c28887910f2a) (w 0x12843c883f30ac2 0x1b2e0478a49148e 0x1e62302c2c90c09 0x9ac32946cb8d96))))) (q (q (q (q (w 0x1b2c2548a630b66 0x29242b08a0d0b0e 0x12860478a470942 0x194e2aa89870aad) (w 0x14261c3850909e2 0x16fa365c2a314d5 0x148c2ab45fd8bfa 0x18142d887130582)) (q (w 0x28342c385970f0a 0x122c2b085830f1e 0x12840478a470426 0x8cc290408f9492) (w 0xddc2b489e28943 0x18161d685828ad3 0x2a12389ca030a81 0x137a399c3810a6e))) (q (q (w 0xddc26947859152 0xa1c14585c68f2b 0x22a608481a68f3f 0x261e20d812108a5) (w 0x16e24cec41b08a5 0x277a4e4c5bf018e 0x118427149df87a2 0x27fe216841e93d7)) (q (w 0x150a502c3d70701 0xffc26b8a359406 0x10462088444946f 0x150a523c477151d) (w 0x247c3994a498a26 0x23e047878a8e67 0x247a3c5c43b0701 0x292e27784ed0916)))) (q (q (q (w 0x135a526c0fb1435 0x6da389c3ff0e26 0x25242bd4a4f8226 0x295609281b894a3) (w 0x90252ec58f0f55 0x1eea536c5bf0c0e 0x165c3d54a5d94ba 0x91c19c4a778f42)) (q (w 0xf2421482ba950b 0x5fc0be821d04a6 0xaee23e845684a7 0x29621e4c58f0f75) (w 0xc243dc44298982 0x257c512845694b3 0x2a2603481e0944b 0x1e82547c2470679))) (q (q (w 0xc2453c4a938b22 0x18441394a7988e2 0x132426283809547 0x44007893e954b) (w 0x130c2da4aa78f62 0x2a9e0058aa69553 0x2aae21b842d0aa9 0x25a2556c42d0839)) (q (w 0x6fc0da496981fa 0x10b449c4aaf82d6 0x25864b083e69273 0xcda553c7b1154d) (w 0x144c5104ab1854e 0x22f42864a218506 0xecc02448bd8afe 0x155a024c0bb0472)))))) (q (q (q (q (q (w 0xcd2559c29f0aca 0x69255ac33901a6 0x120c37f4ab782ba 0x9d255cc2f91292) (w 0xb1c1554abb8402 0x33c01481e2957b 0x1a1e343850e957f 0xd9a30cc61904e9)) (q (w 0x27fc22b49299252 0x2b0606781e293ff 0x24a2561c24b1321 0x2ae43d6492985f2) (w 0x2b1610482749573 0x1bb2563c11f0365 0x1612564c6fb023e 0xf6c2694acb8a42))) (q (q (w 0x2142566c5b30b62 0x181c2df4acf92f6 0x28ce1418a3295a3 0x115a569c61104e1) (w 0xb6256ac3af074e 0x9d256bc6311246 0xb2418c4ad98116 0x273256dc587141a)) (q (w 0x273622c8453005a 0xcdc29284f30b61 0xcfc4cc4add8672 0x48c08e890695bf) (w 0x1c006812e95c3 0xb9c0918ac0825f 0x82441c4ae385da 0x2b9e100827095cb)))) (q (q (q (w 0x2ba608581110ed9 0x1be03780711321 0x1c60af80dd02f9 0x194a0afc5611461) (w 0xcb4154499184aa 0x16c41e882c30a5a 0x2644196c5370b5e 0x15842ab855501ae)) (q (w 0x11f418c49919556 0x2b3c15486530ca2 0x26440fe81f70a06 0x35c19685751556) (w 0xcb62b085570aaa 0x1aec29c83550b61 0x160c47c82c10a02 0x35c1968587141a))) (q (q (w 0xcb62b085570aaa 0x140e04580970d8d 0x140c39e80870da9 0x11ec24181d09323) (w 0x2d405c807b0ca6 0x2b3e04089911556 0x2bae3ee858f0fd9 0x2104576c58f104d)) (q (w 0x1a742a183f315df 0x2bac1418273114a 0x204c2c7880295e3 0x11ec578caf115e7) (w 0x2bde1c383e895eb 0x2b3c2888af50ca5 0xe0429082390466 0x2b3e2808aab075e))))) (q (q (q (q (w 0x150c1ff83f30da9 0x2be61fb854295eb 0x20ba567cacf011d 0x2b3c57dc8630b1e) (w 0x2bf60928938959f 0x1eb43ef8a330dfd 0x2bd4329847b0906 0x9cc45286310d3a)) (q (w 0x2042888afb10da 0x2aac57e81b9013a 0x295c567808f0aaa 0xaa4196823d0666) (w 0x35c1d7852103ea 0x29ca567c5570aaa 0x2bec5778a7387e6 0x2bfe2978afd95e6))) (q (q (w 0x240c580c58f0fb9 0x2b9657287ac9607 0x257c13a83e707e6 0xa0c1b28631114a) (w 0x23c5798afb1606 0x2c0e0408323067e 0x25861f9896109c5 0x78c01a8b0306b9)) (q (w 0x2bfc29683b7077e 0x194c23d844d0896 0x144422d832d0672 0xaa411c81f3045a) (w 0x155c06b852103ea 0x155455583af0702 0xa0c4b74b038a02 0x1f7c55c8b0581f6)))) (q (q (q (w 0x25843a187ad0dfe 0x2bf4297852d076e 0x6b40478af315f6 0x742583c45b0102) (w 0xd40f681730a9e 0x120c226844b160e 0x2aac196865308f6 0x35c0fa82a9065e)) (q (w 0x25a2583c5570aaa 0x4242224b09870e 0x1f6c51986fa9617 0x2c3e5558652961b) (w 0xf4c1df819f02e9 0x2bf4297852d07a2 0x2bf64b08aee877f 0x2bf41db8aff0a59))) (q (q (w 0x6dc0408af315f6 0x120c22680ed077e 0xcb45838b0f08f6 0x8e4116851108b6) (w 0x7d41548b03065e 0x2b3c290855701ae 0x155455583af0702 0x163c42e40ed8a02)) (q (w 0x26ec04743bf905a 0x2b3e0b581b29377 0x2bec57ec3f309c5 0x18a44858aef15e6) (w 0x1e8a57fc45b1376 0x2bf433c863b11b6 0x1e9c3da87830f5a 0x28cc3f24b0385e2))))))))) (q (q (q (q (q (q (q (q (w 0x1c1457e86790c76 0x202c41c879710ae 0x11ec2418b0315fe 0x3b42c282f10ca6) (w 0x116c2ab8295065a 0x3ec4b740ed9556 0x1d2458287048f2f 0x1f94040809d10ae)) (q (w 0x25ac581803515fe 0x120c22d829505e2 0xbe457f496b88f6 0x1ed442b87070fce) (w 0x8b401a808115e2 0xfc4b585850a22 0x2acc52b82450d76 0x155c06b8295065a))) (q (q (w 0x1554225844d0906 0x14b411e837d0812 0x11ec20283d7079e 0x3b41d58aab0ca6) (w 0x23e40fa8aca8813 0x1024047496b8552 0x35c07683ab12d6 0x286a076c5570aaa)) (q (w 0x21b457a44098212 0x25ba4b5c7e70fbe 0x17cc4bf896b138a 0x163c3a0496b834e) (w 0x26444b58ab38ea2 0x26444b54acb811e 0xbc40f78063016a 0x1eb20f7c08f01e6)))) (q (q (q (w 0x286c3d387b5114e 0x26440d285f312fe 0x23c0f78029016a 0x2acc0ab80f305e2) (w 0x13bc0c184d883df 0xa540f7496b89d2 0x5cc09281e283df 0x9ac19c896b03de)) (q (w 0x2b2a0f7c8f90a5e 0xc6405a8a67022a 0xf041a9806709b2 0xcb40f7852d04de) (w 0xddc1ba851105e2 0x2b5407983ad0766 0x1aec47c824513c6 0x35c50685870582))) (q (q (w 0x160c28085570aaa 0x1d5419c41ef81da 0x91413382630a5a 0x14b403083c08eab) (w 0xdd43aa81ef04da 0x1aec47c824513c6 0x35c50685870582 0x160c28085570aaa)) (q (w 0xfcc1f341ef81da 0xddc0f786528aab 0x3b42c1850113c6 0x1f6404b873881db) (w 0x3c005866c83df 0x2c3ae4755909a 0x19ba47cc7cb001e 0x4447c496b944a))))) (q (q (q (q (w 0x28960b9833891f3 0x15c2565c42f083d 0x23ba578c5b10876 0x6e2477c5570ee2) (w 0x6da57ac10b02e2 0x1e142be4afd8292 0x5c40b9876095ff 0x1f941c387da9607)) (q (w 0x2c1e1648334960b 0xd5429c8af10cad 0x2c3e0e08a7e95e3 0x1072588c3550ced) (w 0x26f42b84b13885e 0x26f61608b068ae3 0x20322b7c5710add 0x1cba2b8c3f507fe))) (q (q (w 0x1dba583c4af0962 0x2c563e3817302e2 0x1bf258bc1c3036d 0x1c5a58cc83308e2) (w 0x67a58dc7c70962 0x2c7626484ed07b2 0x2b1a58fc41b139d 0xcc4ff4ac782e2)) (q (w 0x2744ab49d393a6 0x6e2590c1270136 0x20d2591cac1013e 0x2c1e58387210982) (w 0x5cc0da80650671 0x13ac4fb84d8964b 0x6d455f8336964f 0x2ca62b085b0957f)))) (q (q (q (w 0x1fa32fc65f0821 0x2cae05880b907b2 0x52a55fcb25157d 0x4440208153132a) (w 0x2cb61a88334932b 0x2cbe1ba837709b1 0x4aa25bcb07096d 0xe0252dc45314b6)) (q (w 0x134a598c4010806 0x10ec54583d5123e 0x161c1d7822c9667 0x6401d422d8b0a) (w 0xfcc2704019873e 0x1d1c48f8ab2873f 0x2cd6289853e8e8f 0x164c3a04b378506))) (q (q (w 0x2ccc2da4b398e9a 0xd442d84b338b62 0x9e44494b3b8ad6 0x2cfe12a8aac967b) (w 0x16d25a0c91504e9 0x119c3784b438952 0x119c37f4b458f72 0x118c41f4b4788c2)) (q (w 0x1bea5a3cb470e16 0x1ba25a4c81708e2 0xeb43c54b4b88e2 0x1e2e27789f709d6) (w 0x27de1bb837b080d 0x2d1e5a38b491045 0x2d2637c84631001 0x2d3622783a714bd)))))) (q (q (q (q (q (w 0x1f25a7c3ed09d1 0x67c2da805f07be 0x5c44ab407d8332 0x2d4609388eb02e6) (w 0x2d4e22783a70b11 0x1a7426e85a30a81 0x13725aac95f0cde 0x183c32745a38b46)) (q (w 0x16c5abc3bd0482 0x173c139858f0b22 0x14c429985a30cf2 0x7a412045318a82) (w 0x193432786410c1e 0x137402d84bd077a 0x9cc2c78591055a 0x1a9c35285cf1216))) (q (q (w 0xfa41b583850a62 0x7a61f98b5507ce 0x289a156c9a30a81 0x14dc2da4531963a) (w 0x1ed41f987a68b47 0x19064eb84ee8c1f 0x1e9a326c0e702a9 0xd04487464f812e)) (q (w 0xaf418a864c8d4b 0x268e0e284ec921f 0x2c761ba837b0929 0x2b2a226c44d1271) (w 0x49c570493981aa 0x6610d80189597 0x2c3a10dc0110d75 0x7e457846bb8222)))) (q (q (q (w 0x2bc623f8b5295c3 0x1e2a2b4c37f0ad1 0x25ec116478b8a02 0x25ee0fa8994845b) (w 0x28a487c1fd121d 0x25ea050c0a1000e 0x1f2c47c40a38012 0x1dc42b9855691f3)) (q (w 0x25ee0148a868ae7 0xf024cac3870a19 0xe4422b4a87879e 0x21742898868961f) (w 0x2d5608981b296a7 0x161228dc65b0a35 0xfdc40242d185a2 0x44349465b8db6))) (q (q (w 0x2d66428800b001e 0x15fa20ac11d0829 0xf7c03f47858f0a 0x2d7608d82e896b7) (w 0x275a477c2a311dd 0x440f24b5f8992 0x2d8627f800b001e 0x77a5b1c2990435)) (q (w 0xfdc4074b658022 0x17ec3164b678dc2 0x18b65a287a88bf7 0x1ba5b4c5130af5) (w 0x5fc0be80dd01be 0x37e1db84f480df 0xba20bfc2a30669 0x2dae1518515005e))))) (q (q (q (q (w 0xbc1078b6305d1 0x2dbe099832096db 0x16c25b8c2cd0aad 0xe944ea4b738ade) (w 0xbb24eac45308b2 0x16225bac02b0052 0xcd25bbc3ad0756 0x4841744b798542)) (q (w 0x2df6289850a96f7 0x16ea062c3870189 0x16ee17f84670206 0x2dfe186831116c1) (w 0x2b225c0c351066d 0x782564c441024a 0x1d925c1c0110016 0x2024008800f0016))) (q (q (w 0x202c10487a69013 0x220e4418274970b 0x16120adc15b0e41 0x5940ad4b878ac2) (w 0x2e26045880e82b7 0x2e2e08480fb0df5 0x1a343b784b10ed9 0x5840b2870e8d1b)) (q (w 0x1bc407e87a882c3 0x443aa470f9716 0x2e2e10489768eab 0x2456139891507cd) (w 0x216a2e6c5cd156d 0x22c25c6c7b90412 0xfaa458c39f012e 0x2e3e1c383eb812e)))) (q (q (q (w 0x2cda5c8c10905b9 0x27ca5c9c283135e 0x15ec476850b0aba 0x27ce44c85c913a2) (w 0x5fa4d7c9af15f1 0xa0c1b24b95848a 0x2e660818928972f 0x7825cdc2f906c5)) (q (w 0x4aa08cc10f0232 0x340038315061a 0x2e7e04b8804973b 0x25ba5d0c09712ed) (w 0x1ab25d1c281010e 0x1e2c2c446218c42 0x160a3c5c48f0b0e 0x1f9a280c5050a02))) (q (q (w 0xa3a4e3c9c710da 0x8c41474ba5845e 0x156205bc0b70166 0x26dc5194ba78546) (w 0x33c22949b785f2 0x125e21b84969753 0x2772480c1c31201 0x165c40a49dd83f2)) (q (w 0x2eb6043873e9757 0x20945d7c58f1029 0xd161a283489763 0x5ac1a4cabf0365) (w 0x20842c98814957f 0x1ab63cf86ac9767 0x19123cfc0550481 0x9d225cc4bd0972))))))) (q (q (q (q (q (q (w 0x290a3cfc2710f3e 0xa0c3c64a4388da 0x2eae5d587c2976b 0xd9a5dbc16d120d) (w 0xf2c4684bb99282 0x5a60b489f091a3 0x2cc25ddc48f0b0d 0x2ef627784eb098a)) (q (w 0x2be25dfc9b5144e 0x1dc420e4bc1851a 0x2cc427747718ab6 0x2f1608385b89787) (w 0x1504270852f1685 0x18dc31c897f1216 0x2f1e21b85b29687 0x2cc2352c4b10d49))) (q (q (w 0x2f2627584ed090e 0x22aa5e5c5610b65 0xe5c28e4bcd87e6 0x2f121cbc50b0a1e) (w 0x11b426e451d820a 0x2b661048ad889bb 0x13b427784c913b5 0x24c04685c2978b)) (q (w 0x2f462b385b2979f 0x13aa5e9c70f0e7d 0x237c1394bd5923e 0x229455d82ec97af) (w 0xd9447f863101e6 0xb3416485b09577 0x2f6e1ff8b4297b3 0x12825eec10d120d)))) (q (q (q (w 0x12864638b87075e 0x2e1c5e583af1515 0x109c2af4bdf918e 0x2a6a213c57b0afe) (w 0x1abc59a4a9b85e2 0x276c27546af8a26 0x2f260e68bc897c3 0x2f8e140808b04e5)) (q (w 0x20ca5f2c2fb06c5 0x20c25f3c8690b1e 0x219a5f4c58f0b1a 0x219e5f488350b26) (w 0x20ca388c711052d 0x24925f5c869095e 0xa044d3459f8b3e 0x1b2619f86c8934f))) (q (q (w 0x2fb627183390cf2 0x2fbe372858f0db1 0xcf249dc93b1721 0x59a35fc3370d7e) (w 0x9da0b3c5bd0bce 0x2e9a2f3c1a711be 0x21c4bb4bf18816 0x2b601d80ac97e7)) (q (w 0xa5a5fac87b0349 0xdb42244bf78b1a 0x31c388436d86d2 0xa241b3471183b6) (w 0x28f4537428985ee 0x116c4aa4a3d8212 0xd362fd834c97f3 0x26822fdc49b1265))))) (q (q (q (q (w 0x10c0a84933870e 0x15442a980ec97f7 0x117c1f88a2281db 0x118426f4385870a) (w 0x1b541f986de8aa7 0x57450a45718ae2 0x2ff62308832942b 0x2ffe17c81031371)) (q (w 0x161421a83af0929 0x1ec1c045858b0e 0x300e08189b69803 0x1bc2327c64f0e69) (w 0x1bd252cc99b14b2 0x1ba24cdc99b1396 0x272e220870f0206 0x301637e858f0e19))) (q (q (w 0x69a603c58d0e11 0x302e07e8c09812e 0x2e0a603cc070e19 0xc542c34b83801e) (w 0x164c3f44c0d8ad6 0x30461418954981f 0x304e2c9854f0cd9 0x208260ac58f1049)) (q (w 0x14744a64c178b26 0x172c29f4c19811a 0x303e60787dc8a7f 0x1d5250ac4b11429) (w 0x164c4174755909a 0x164c4074c1b90be 0x164c3ee4c1d9006 0x30862588954983f)))) (q (q (q (w 0x308e140808b1331 0x309637182fb0d99 0x309e1b283630502 0xa0c1f98b4311b5) (w 0x29861418a609853 0x2aea615c1df05cd 0x19e42714abb8506 0x2984501839e985b)) (q (w 0xe7c50188a6985f 0x32421f80ee9407 0xfcc51a839e8193 0x672618c283087f) (w 0xd2c431419d8952 0x18c0ba4c338e52 0x1ca40ae882e986b 0x243648688da986f))) (q (q (w 0x19643414c39873e 0x92c10c834c8d07 0x12ec3224c3b8572 0xd0c2e34c3d897e) (w 0x138261fc3630c8a 0x233c55b4c418d06 0x31161aa8b949887 0x20d2470c8e1104d)) (q (w 0x2464623c5970b22 0x312e2cb86d89893 0x2d061048b4115ed 0x31363de85970fb9) (w 0x13f627e84f90af1 0x804627c2f105d9 0x1eaa628c27506ce 0x16fa629c8150212)))))) (q (q (q (q (q (w 0x2e422dcc5b90442 0x28d42704927924e 0x17ee24f85fa946b 0x167a62ac92706cd) (w 0x17ec26f459f8b4e 0x7943b844a38946 0x2ede0b78bb68bf7 0x5d262bc3ed0165)) (q (w 0x30ca62cc0070012 0x19b2619c36311b6 0x2e0262dc76d0b26 0x59a62ec00f16c6) (w 0xcfc1374c5f80b2 0x1f2c2cb882a98c3 0x1db42cb875c98c7 0x30ae0f18c2a8ebb))) (q (q (w 0x2ca2632c22b05d9 0x2d72633c53906b2 0x2a42634c30b0536 0x189416f4a918c62) (w 0x31ae07988fe8c4b 0x161a26ec3f109b9 0x3122c3c3150aca 0x2652062c95f126e)) (q (w 0x27042c449958412 0x31b61a785f49383 0x2042637c2fb1065 0x2d62638c7a705f6) (w 0x30e2553caa705f6 0x4433e4b5985e2 0x2322639c00f0016 0x31d6414876b0fe6)))) (q (q (q (w 0x1dcc42387f91191 0x1ad611586b49193 0x54a63bc2670161 0x240c38c4c6598ca) (w 0x1dc406a83369207 0xa5416f4c798ab6 0x31f6258871898f7 0x1f4a12ec25d1705)) (q (w 0x31fe3e687cf16d2 0x32062588917156d 0x320e3e080970e6d 0x1c7c40084c11161) (w 0x3cc08d881f104a 0x3202260c11b0e7e 0x4340ef4c8587e6 0x197617482e70cba))) (q (q (w 0x1f422c2c5850b65 0x20c23e8c5930b2e 0x16563e887c50b2a 0x321e37e85970de5) (w 0x322637e85930e11 0x128e07e84630945 0x44007800b0ed9 0x322e07e881c8023)) (q (w 0x22ba639c84918e5 0xe1c42b48af87e6 0x1be42388810991b 0x321604b8c84991f) (w 0x1f4a008c82b0021 0x144c3f24c9188e2 0x1c3423888689927 0x324664886f2992b))))) (q (q (q (q (w 0x204c64bc097156d 0xfcc4464c998e5e 0x136c26f84e1191e 0x200c04586d89937) (w 0x32741428274993b 0x1f7264fc82f0db2 0x86c4ad4ca18946 0x2aac28f84948437)) (q (w 0x27d24adcb87118e 0x25c5844aab8052 0x328e1bd84989613 0x6624b0c09712c1) (w 0x2c5b24ca5867e 0x285438e400f801e 0x2d9646e83f31006 0x329e3938a151059))) (q (q (w 0x32a63e085971005 0x21844198c850e59 0xe9424c4c859022 0x8b2655c45308b2) (w 0x2854395422d8ac2 0x2c6c3e24cad9062 0x53c21988809637 0x53e08d8b5d08a6)) (q (w 0x144c1ff82850a85 0x32be01989789103 0x28da658c69d0a85 0x223c3904cb3850a) (w 0x23d4139488f945a 0x32d62c6882491eb 0x207a0bbc00702ed 0x29fa65bc70708c6)))) (q (q (q (w 0x49c0db4cb98246 0x22c4084b219642 0x2e243704cbb8dc6 0x9b61368b5a9713) (w 0x2b22064c2d30191 0xb5c4e542d3822a 0x5a60de81689397 0x146a448c0cf1121)) (q (w 0x13ec468451b89f2 0x2b260e38bbe91a3 0x7823e8cc130fa1 0x2d425adc123023a) (w 0x274e09381ad13a6 0x27fe4bd802d13fd 0x1b125dfcb35105d 0x28da609c6d90962))) (q (q (w 0x32f61428a378a26 0x1b3a65fc3830769 0xf0427a4c4b9896 0x1cac0438ab69983) (w 0x330e3a686e11062 0x111c20883871059 0x33161fb8af68823 0x1f1a663c36d0fe1)) (q (w 0x1f1a3e1c7c308c2 0x29f23c2c7d30f0a 0x2efc4194a7d8706 0x28fe51f8a6a977f) (w 0x1d3c3a18a370d8d 0x207c230883a946f 0xa845bd4cc990c2 0x156421b8caa96f7)))))))) (q (q (q (q (q (q (q (w 0x106c4c382a50242 0x33361848a209997 0x18bc3b0867d0dda 0x8ae1158978999f) (w 0x226446d8c930afd 0x138c33c86710c76 0xa8c4f289f49927 0x334e0b98a4099a3)) (q (w 0x27e266acccf025a 0x1af40668a170a56 0x23c6688cd519af 0x335643384db168e) (w 0x16462c785910f89 0x279a66accd51891 0x2aca66cc2a10242 0x137c33c88cf0346))) (q (q (w 0x29040ab816f160e 0x163c58c4b07999e 0x49c0478b07192a 0xa8c66589e701e6) (w 0x312466a84db10ce 0x25f449e8696960f 0x704300493d821a 0x335608d895692fb)) (q (w 0x336e0f288ef1855 0x12dc57d8c1115d5 0x5fc19f84db02de 0x118466d8a4100d2) (w 0x336c520816f0982 0x334449e8113011e 0x13066248b0710ce 0x317234bc9e50d2d)))) (q (q (q (w 0x197a4f2c33906aa 0x1fa43ee865f8962 0x1c645208b078fb6 0x474093876102d2) (w 0x1fa266ec0f31606 0x1f7260fcc1f1482 0x337e0b78719142a 0x1bd42388761183e)) (q (w 0x1f6a60fc73901e6 0x1ce460f81211942 0x144c65986d119ba 0x23c37a84710fca) (w 0x32866688c0e983f 0x82c3ec4c1f983e 0x116c230895f0fb6 0xffc4408cb30d3a))) (q (q (w 0x44c5aa81c10da2 0x22063f285131606 0x2904583863f0e31 0x46c086876119be) (w 0x220439c8ca101e6 0xc3c5fd4881811e 0x27941218c5c960f 0x1f6c08d8ca093cb)) (q (w 0x130460f888108c2 0x32cc18486c29103 0x324a5fdc5131442 0x1c144628c1f8612) (w 0x197c37e48c597f6 0xc2437386fb0e12 0x197c4164c5d9442 0x317442c881d0e4e))))) (q (q (q (q (w 0x49c46281691482 0x26c462465f81e6 0x2204047865f0372 0x1d241848ba28cbf) (w 0x31765fd87050dba 0x25c2bb85ed034d 0x1b9a650c28307e6 0x322450a82a3120a)) (q (w 0x288418486e90dfa 0x36c0ce490581e6 0x4e426f835700ee 0x18e42f1890b194e) (w 0x1d2418488db0c6a 0x3cc62e89050e0a 0x67629785b681b7 0x241651083091911))) (q (q (w 0xc2464983f31015 0x36c66889050e0a 0x2204260808f0cbe 0x4745b2873c81b7) (w 0x8d405c411d81e6 0xb940e88ba50642 0xfb41f9811d0372 0x242c13884e30402)) (q (w 0x18c431c8081114a 0x23141b289551332 0x91411e833f06ae 0xa8419e8b81066e) (w 0x130426d80db199e 0x36e04788810506 0x1ba43738a150df9 0x28846538748823b)))) (q (q (q (w 0x216208ec11d0612 0x288432fc82d0b26 0x3cc6688c890612 0x23c0b9816f023a) (w 0x28846458748918b 0x334408e8c890612 0x3364066816d02e2 0x23c06d88c5199e)) (q (w 0x290464440db9102 0xcfc4cb411d88e2 0x68c644817f0bda 0x1ba408e815700d2) (w 0x11c414180f3024e 0x15da08ec4db168e 0x25c462c3e912be 0x11c4644490587e6))) (q (q (w 0x3364376811d19a2 0x136c06d8471168e 0x2afa06dc881011e 0x15c45f6411d86ae) (w 0x8f456f499780ca 0x2d9619e833715bf 0xa843178cbd0025 0x704040899716ca)) (q (w 0xa0c0898b550372 0x164c4014013811e 0x265e59c8ca1195a 0x3cc06d80131482) (w 0x130431f808f1102 0x22b44d68b368027 0x18dc254889912fe 0xcfc1b289550c6a)))))) (q (q (q (q (q (w 0x23c32f8283150a 0x2204260801319a2 0x784560833c8027 0xa8462d463f821a) (w 0x24f434648ad866e 0x22b419f835712aa 0x3344047828309b6 0xa840f0463f8c7e)) (q (w 0x30aa456c339066e 0x26b651082f1127a 0x220426080130c7d 0xfcc39e401381b6) (w 0x17b448581a309c6 0xcfc1b286310c72 0xa0c079899702fe 0x14bc5398c1c8c7f))) (q (q (w 0x1a4035851309ea 0x1a431f8cd10cbe 0x2204047817302de 0x1dc2035c01302ae) (w 0x1db41ab87d10546 0x44c08681e502ea 0x26b432f463f8236 0x1ac047863f19a2)) (q (w 0x36c44084c10026 0x46c5208bb28027 0x18fe1f98c1c80d7 0x18dc289897f0a86) (w 0x2a1419f83650cbe 0x2204141806b19a2 0x4c23080db011e 0x1f4662788da80d7)))) (q (q (q (w 0xc3c6328b0703a5 0x265e08d8bdc83a7 0x18c417288a515cd 0x8f45c18365061e) (w 0x2e0440d833f06aa 0xa8466c88ad067a 0x1304035899712ae 0x36c04788810506)) (q (w 0x2002035c01308c2 0x3cc08d873f1942 0x25e46278b92935b 0x10cc2db81d30a5e) (w 0xcbc20f893909e6 0x197c5d989e708a6 0x5cc0b789ad19a2 0x74e04784db001a))) (q (q (w 0x33444ab8cd91765 0x118403581d3132e 0x2204260801308b6 0x290460d401381b6) (w 0x36e6688c1a80d7 0x29e2035c01300d5 0x2b4c1b241d391ba 0x1c1c08680da8867)) (q (w 0x22b419f835703a6 0x1f9c260806b0cfa 0x46c664406b8026 0x33440798a15111a) (w 0x1d2c394882f1836 0x130626d817302de 0x130433e80cd01b5 0x321a009c01300d6))))) (q (q (q (q (w 0x2c62035ca210612 0x230c0358c910b2e 0x36e009808f189a 0x313445a8ca11951) (w 0x23c07980db0226 0x11c464340db8026 0xc2448644c197f6 0x221c60f870489e7)) (q (w 0x1f42260c4db0982 0x23c43a86a70c76 0x20b435287268cbf 0x13040dd865f0f9a) (w 0x15dc45282750402 0x21b4040808f189a 0x6cc0dc809b0ae2 0x197e53885428983))) (q (q (w 0xa0c32f83f31951 0x241465446a58a26 0x2eac22b8383116a 0xa0c352845b08c2) (w 0x23c62688c30fa3 0x36e00980db0982 0x255a260c0131899 0x11845d58acb130e)) (q (w 0x7045aa488188b6 0x2204659806b1896 0x9d2035c5130b2a 0x19e40f585cf179e) (w 0x1c5c26f8955068e 0x1efc3e484db1636 0x71c0a548818eb6 0x8fc63a490581ca)))) (q (q (q (w 0xd0455084330976 0x241444085970e42 0x43417582010456 0x321c3ae80bd054a) (w 0x23c45a85951896 0xc0c1fc83fb0457 0x197c1788309060e 0x144c1418a211966)) (q (w 0x1d72035c08f00d6 0x11845d58595130e 0x4c461806b08b6 0x2312035c4c101b6) (w 0x32a462585710116 0x115c0db83830382 0x2eac643811b0fa2 0x1a9422d846108e2))) (q (q (w 0x23c03182831186 0x36e009806b189a 0x116c23084531755 0xc0c20a822a847f) (w 0xfec1788309060e 0x32cc32f8a2107f2 0x33406a8513047e 0x23c141875d1186)) (q (w 0x4c0358c4d01b6 0x1ac00988c080d7 0x1c7c258839e8027 0x1ab4213406b902a) (w 0x15ec1b18367057e 0x814176854505e2 0x25b4350820109ee 0x21dc44c851310e2))))))) (q (q (q (q (q (q (w 0x1a9c34e869f0c76 0x36e20b8558819b 0x2dba102ccd50dd9 0x81461581ed03e2) (w 0x8ae63e87dc840b 0x219211fc3571159 0x165c2c987d31482 0x2d1c61042eb9066)) (q (w 0x1e7449e872d0506 0x21a4456823f067e 0x20cc2cb858f0fa6 0x2184175869309b6) (w 0x22ca11fc0130fd6 0x8fc175869319b2 0x5cc349423f8026 0x32143ce42eb82e2))) (q (q (w 0x24f434943fb82de 0x208c251870b07f6 0x20cc11f82eb0e9e 0x336434944158026) (w 0xbac3a7841507f6 0x4c4598013047e 0xddc2168b0e8027 0x12b4322423f883e)) (q (w 0x1056150869687f7 0xe4211fc23f139d 0x290466d43a98752 0x10b658287d8884f) (w 0x2daa238cb3d0cf1 0xcc22b44a391de 0x130600489fe8977 0x13de1ba853712c5)))) (q (q (q (w 0x299206dc56701b5 0x106c2ad45678ac6 0x44c19042a5854a 0x77c0f18c2b05de) (w 0x228a0efc1f103da 0x25420f8c8db0506 0x1a4e5a882a302e6 0x1cca34bc28d1505)) (q (w 0x272c5e9469f88f2 0x1ab62978b928d4b 0x7240a088c7165d 0x1d7610488ec8283) (w 0x1be23cec12514fd 0x1d7442b47d188ce 0x47c4ce475d8f6a 0x996132807e90e3))) (q (q (w 0x1f3a3ccc75d0f31 0x220636787c11782 0x1e9c3668bc10f69 0x24360e184ea918b) (w 0x24e60b881730cf9 0xe0249ec3a3089d 0x44458b48499092 0x265e12381e092a3)) (q (w 0x5340a982cb01dd 0x26764cd87a28597 0x1e8a4d6c0971025 0x1ce40f787e51716) (w 0xb401484569397 0x23ac22b839113ff 0x4945604a15824e 0x2e6c07d887c94e3))))) (q (q (q (q (w 0xdd41bb84d094e7 0xfd448b894494ff 0x240678454922f 0x28540bb839088ab) (w 0x5de0938457165e 0x6fc50ac40309dd 0x7f427f8572950b 0x2b2e64d88049583)) (q (w 0x2f121c5c38b1431 0x286653281bf0c0a 0x278a569c31316b9 0x3ec45849e38a02) (w 0x2c162898bc095cf 0x2c1e48083a3148d 0x2c3e20181cd09dd 0x312a58cc38f11cd))) (q (q (w 0xfb41fb84ef038a 0x144c14183091506 0x20b4417808f0dfa 0x247c4018323160e) (w 0x2c6e62384c71056 0x2c3c2f689451895 0x29cc1b18c870c62 0x321a59ec32305f6)) (q (w 0x15fc6258135161e 0x22644a2888f02fa 0x18cc31a85ed0bd2 0xd0419183630c62) (w 0xe0c359413582b6 0x46c625845707ee 0x4d41848c87161e 0x2cf43d5882f0a26)))) (q (q (q (w 0x2c6c3a0815b105a 0x247c26587210682 0x200c41987dd104e 0xc8c25485971056) (w 0xdd43ca4135988e 0x20bc61c808e8d67 0x1cf41f9874a8f2b 0x2c6e141808e911f)) (q (w 0x20b44178513087e 0x165c40188330fba 0x40209ac1350952 0xf8445d41018252) (w 0xc642918bd89177 0x28b259ec127065a 0x1c843a0834114a6 0x50459e85970fba))) (q (q (w 0xeb456a8a4b01e6 0x28342c18501123e 0xd0646382f10ac2 0x15841a086b313c5) (w 0x20ec32d8a828683 0x291c59e4a2d8fbe 0x18ec1938362948f 0xfcc1cf86990cf2)) (q (w 0x200c3ee882f0e82 0x3cc17888e50b2e 0x2a2c1d38ad5148e 0x12a41a084cb099e) (w 0x160c5068501118e 0x4d662381350ac2 0x1d3c3a586a10e91 0xe9e23c891e8683)))))) (q (q (q (q (q (w 0x2c6c55048e59242 0x209c390882f1243 0x12a447285970fba 0x4d422d8c470646) (w 0xc24455882c948f 0x20bc23b83f30dfa 0x200c41987dd104e 0x132c26785971056)) (q (w 0x2a8609a8c47148e 0x1f8a58dca5906cd 0x212419f808f1822 0x133c5458837129e) (w 0x2a8423d847f148e 0x311c09a845b086a 0xa8c53441358952 0x10bc33a48379462))) (q (q (w 0x27d425d8cd08ceb 0x2fbc18489ae8977 0x291e0e181c50e1a 0x14b425388bb0a85) (w 0x8f433489d112fe 0x23d42f785f10be6 0x1d1c0ae80971932 0x21745a98283148e)) (q (w 0x204c39788690fda 0x297c205858f15f6 0xf4410984a909ca 0x135433a84d907b6) (w 0x33343864747965e 0x23d245dc45b08fa 0x22ec5934a47847a 0x2bec43487ed10ba)))) (q (q (q (w 0x135433a82130b1e 0x1bf23a3c747165e 0x1b642bd81cd0612 0x25fc59a8bc10b3a) (w 0x2e5c31a86371132 0x1bf245dc2830a26 0xbec18487ab029e 0x15e42bd845b05e2)) (q (w 0x22644bf8b350b3a 0x22ec5cb86350c6e 0x20bc28982130506 0x1c843ee834b105a) (w 0x1d1c40188351066 0x227a0a7c4d5165e 0x1cb43a787b902ba 0xa1465847478e16))) (q (q (w 0x327c36c88a507ee 0x255a45dc82f1006 0x23d2349c1270d26 0x8244ae4a6982ba) (w 0x1b7410486cc9543 0xd2c611843316ab 0x5dc09384ba96df 0x1c845b787dc82ef)) (q (w 0x2dbe4e3858f1006 0x28cc451c08b1145 0x1eec38686e50412 0x204c3f6885d10c6) (w 0x7144e3817716de 0x2cbc26a82130386 0x91c0ba86be82ef 0x8f409a81771232))))) (q (q (q (q (w 0x15942a8854d0a5a 0x136459383db13c6 0x188c33a841b13be 0x13540a7847b0a02) (w 0x2ea452d414f965e 0x1a40b681e082ef 0x2e8a109c17f12e2 0x1d4a26ac2f101e6)) (q (w 0x5ac4c244d9889a 0x188e0b681e48acb 0x19d63ef8ab91459 0x1e9c37c868f1465) (w 0x1a3e40287d9101a 0x3022311c16f0c45 0x136450b475381f6 0x242c1cf44d98546))) (q (q (w 0x26160df8abe9233 0xcf24efc16b14a9 0x72c50a4a2d91d2 0x27ce17d89f2942b) (w 0xcfc04b89850ea1 0x18d4309836104ea 0xa0c10482fb13e6 0x21743dd886916a6)) (q (w 0x163c57d88130fda 0x21a60a78c49011e 0x261c0808623084d 0x2b0441b8b5f154a) (w 0x53c26288690546 0x10d452f44279892 0x14ac2b94869885e 0x15ce19b833d069e)))) (q (q (q (w 0x21041418b53087d 0x163c57d88130fda 0x109e04784270952 0x5fa4c2c99104e5) (w 0x20dc2b9852b031a 0xa8c53f814f10d2 0x10bc21d8ba68ae7 0x91c2a8833c906f)) (q (w 0xa41d1809f089e 0x28645e28a850366 0x2a940df816b155e 0x2512227c47b0a02) (w 0x2cc41f38bef094a 0x28cc386494587da 0x18c44a28bc50392 0x185c45289471226))) (q (q (w 0xa0c104809704ea 0x1fb442e87bb0ea2 0x113c2c78afb1026 0x11ec28084c5011e) (w 0x25162138c49029e 0x28664fc8a4103c1 0x4046248213031a 0x14045528945130e)) (q (w 0x2516213814f08f6 0x6e40f081931121 0x64e0b589df036a 0x295642b82090f69) (w 0x15344f14a5b8506 0x246430b4a8594be 0x2a14296823d04e2 0x30e248cc2831026)))))))))) (q (q (w 0x120c48c4ab985f2 0x1eec1048ab90e1a 0x204c3f6885d1082 0x109c254858f15f6) (w 0x134404783d107b6 0x1c364a28a7f10d2 0x14b248cc0fb1251 0x2a144c38129132e)) (q (w 0x6344fc49978976 0x265c26c852b02fe 0xf441ed8a7f029e 0x2514386883709a2) (w 0xc6cc49084e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073959),(8,98967590600794),(9,136351723864161),(12,1188999232510689289),(15,827042477460455760500823244872),(35,954875282531164297),(36,70427603630808318149271692),(43,55497297287835200326191574136708972610),(53,106393368035174585849266255),(55,3166841946425577600608726120151796729356886022),(56,85837127803408787347546131),(62,626464157735231702525732356240),(71,46),(80,10604380303),(81,55616823422433217888854151),(86,45199106610914672441202857689368068102),(91,7674620241769743368332),(98,562165413741641321675455296180960576946210),(100,134700644655253),(102,502287681838259554976394989210187197890625),(109,1139544310817661106),(111,133056746045515),(118,1121529912039489715),(128,972895730502393991),(140,968367938397724810),(142,1139513520800653469),(151,963870386017198219),(154,133605495595067),(160,5050921698178590417467968480026775),(167,1135040711592960156),(173,85765866643483),(175,9335174031210079281335),(176,711654509138894875),(179,1825580289944514897476308764278790),(180,87421711687819),(187,65289927304997659861041304),(191,1094478076094898346),(198,1135040711592960091),(201,547234484026794854348917686410),(203,544759207414955676838149693580),(206,1139544860908814445),(233,47152571581492864467042329),(239,9150409306712719835270),(240,94018043199622),(241,98416089710726),(242,124804368777350),(244,2535581004225035443403865492676622),(245,14905419600110310195234),(246,92918531571846),(247,86865713946639),(248,4169256925423617753102),(255,23757471843),(258,9150553435094935224454),(261,827009236169709322316370542671),(262,10847144912192706764806),(264,12215189671),(265,8965964399369407144070),(269,626472924476817994559859818664),(277,85768417288256),(278,1139547611231355047),(287,1089989317391171718),(288,1342104577746755594),(297,25942769225122153660684405521167855167062856146970),(298,1121521666105204940),(302,1026919682966642856),(306,918831641232777354),(310,130302598029450),(324,1441187618577784849),(328,1450128),(329,136903694032953),(331,11289920815357093109778),(338,1094498968694874259),(340,837769598330101906),(341,1089971177462849682),(342,111230510447942460804562992),(349,1013428126947156118),(350,1121521666105114777),(357,534854175943384603354314457224),(360,1121523863249158325),(361,968361341193633816),(373,9150427321111833264248),(398,136351858475160),(399,1441187618644942865),(406,1139547611231699126),(416,13208985736351622676510),(418,123617277192009961460531234),(420,846779545021571226),(422,2515266397298923014271456770277404),(438,188022327369750),(441,14942313105852063088706),(450,436896997912944662),(452,2028466291749552967052931537059858),(453,17115838912021634537753401075893026834),(454,12027736550504451858438),(459,891425031574052344718489354278),(463,1585329197751697487),(467,9335079445721964552407),(468,13355786374),(478,1486237360156401674),(479,2064486),(484,138550679658550),(501,12322780866295170981919),(509,1010189298781447905145468289090),(516,3209985700644520189966),(518,226503757856816),(520,12618090908758831652886),(521,1089975025887764626),(522,842273745699758214),(528,125359158403281),(532,4612122915974116999197),(534,14361878592),(537,2398346971951317467174),(543,4169432588352093806640),(550,14564352151),(551,616567590109691212519125016733),(554,7969961829224555110547),(562,2515308503280075497729613917339700),(568,194075681103928),(571,1026940026482163865),(587,9150688561780017922200),(592,1139547611231355057),(593,76171477315281164759916679),(603,138553498763357),(604,123315045737123898500644930),(605,8966090515552404955286),(608,1089989317391147143),(618,6825975386553549316113),(619,1585329197751664657),(622,12987052816778924777545),(633,13023946313720624701465),(634,133056746307754),(635,1139544861445988557),(638,206716307021912),(640,16711983320),(641,711647911263723535),(644,7261706826296608980219839304622159),(650,1094477526137757862),(653,297137347494716228791800496162),(654,117570471175457090184601610),(656,15638003880),(664,564568667998220420936436490388),(666,500916249596007452038377671161135122415682),(671,1445717610041507888),(675,4316799350066922192914),(679,103366643654795),(681,1585333595798208599),(682,12322934001327489499150),(687,13724936101522781667380),(690,968376734893449369),(691,75264598415574913496293576),(692,139104932790485),(695,9150688575525389566132),(696,9664471121),(697,623996742166774313207828275383),(699,124523824041332732282282032),(706,626472924513693461712236642456),(707,1121529912375025817),(712,1523837),(714,1982650),(716,1837536825339232314),(719,4612231005115496538168),(721,139102986543292),(732,16616688727486171559200521059907477510),(733,4464580488031405129753),(734,14647012050793696149510),(735,14315123789751604543522),(736,2312442300355490579888528234397714),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,3023169),(742,27504833495353965129474062),(743,3547439),(745,3285257),(746,3350793),(747,3318029),(749,3481873),(750,3514641),(751,3547409),(752,3318037),(753,3449113),(754,3547417),(755,1734183115005848895502),(756,3416349),(757,3547421),(758,3383583),(762,963869287847886934),(763,3579064711049407315990),(764,14647165183078376472610),(765,8966081488009433268358),(766,13097638680886774136866),(767,3187015),(768,842261101920067731),(770,1121530462131069129),(771,3186987),(772,3219755),(775,100062068351030),(776,2629935),(778,3481903),(780,34155991687194967395319822),(781,3186995),(784,3055923),(785,1022419930287661190),(786,16624574905800796888285198),(789,3547447),(790,9150548930945954291766),(791,80273610948710),(797,3547457),(798,3219821),(799,133048491057233),(800,8412728725739174199456),(801,4949509608749678336014362480140310),(802,15052993570294320398402),(803,3252579),(805,3187019),(806,65288783476248604570755208),(807,819741997224288271),(808,626472924476854022259514900667),(809,1099011914909532372),(810,2914918868503522131982),(811,139102986395821),(813,1008885488952279121),(814,828762948696744074),(815,4169432588351825379376),(817,3514711),(819,3383643),(820,3416411),(822,1089951383434608754),(826,554662729758484142786641395760),(827,8929070911221921120426),(829,3252585),(830,80273610948720),(833,15938405764483546472462),(834,2941263),(835,1400676115538296870),(838,8264843986837359870045),(839,67706561197859790861746223),(840,106397794988027802357981198),(841,73450176483814163774324870),(843,4169432579004432842769),(844,3579082725447916797974),(845,136355885326525),(847,626472622208469602207874605268),(848,13208413754460270772294),(849,73146911988722182323912850),(850,7896026205551489114135),(852,1612416766616059942),(853,1121529912375042229),(854,71633319433196003417063471),(855,7627097171416228316220263823319101),(857,123160135016604),(858,1368201),(860,824256598411174023),(861,87421443252359),(862,14161469587),(863,9298001285247925452954),(864,3579064711052628901902),(868,238056951521328),(869,1094477526137757864),(886,684627416971264024),(903,963870386016215063),(904,282270278373146871828672757766),(905,4169450602750334599185),(921,76473708765682324488224968),(931,708176662587380121594640662619),(937,10551893424772149927961),(938,1089970077414260850),(940,450658537199416747288189943862),(942,93698466179973723241988143),(944,80273610948672),(946,80273610948686),(948,64684431147823790921138262),(950,80273610948698),(951,1008886590141939808),(952,1094498968627724434),(954,846779546229530781),(956,1022417731398590602),(958,15680241428789941633041),(960,1135006073687965820),(962,614085966194104255948389826616),(965,1121520014622720153),(969,176478126538832),(970,3579082730948696481848),(971,19647110851798349423779854),(972,11437801047360073637938),(974,968361891486376071),(975,91284893901607603404111910),(993,8265105217604838694970),(1000,684613669787197518),(1028,98967590600782),(1051,1094496219781619895),(1060,116561924391024),(1075,2064626),(1076,121510465020104),(1077,1639378441399271468),(1078,9664602161),(1079,12322934001327489499206),(1080,1094493471136538771),(1081,1026940026280878284),(1082,13577452223124608966736),(1083,3383655),(1084,2941249),(1085,2629919),(1086,176473696845846),(1087,2398328957551734112278),(1088,13577641386952737955898),(1089,1616818657659502606),(1090,1117015860474355808),(1091,1117015863091576921),(1092,5608355196092069716057),(1093,175934544551992),(1094,1117015863091658841),(1095,86867928817694),(1096,103366643605651),(1097,238048629948464),(1098,2941215),(1099,157784281120816),(1100,3449209),(1101,3088705),(1102,1445722008624889912),(1103,1288059732078313497),(1104,1441214007528062993),(1105,11843165506083527901201),(1106,3383599),(1107,13577312604388730871887),(1108,1288077325875011598),(1109,36574175471427284195803161),(1110,6936818045460759527558),(1111,1292595221972582479),(1112,34155733486838173420216342),(1113,16644522104),(1114,12483543070),(1115,3023183),(1116,1896081971361808440),(1117,648575526986178598),(1118,36573843430029008950460454),(1119,235851754438736),(1120,1523824),(1121,1523814),(1122,13577623372554228473910),(1123,1139547611231617208),(1124,33853022344527157685223464),(1125,4464634531777360625712),(1126,3481959),(1127,3547423),(1128,37480722217142522764345388),(1129,307042076661049923723839471650),(1130,11142297321521979711530),(1131,1094477526137757846),(1132,10552384389707555135502),(1133,1441214007528063023),(1134,85769423954013),(1135,2482463),(1136,15033909344),(1137,917563),(1138,76472860120873293688815772),(1139,8412683683694915035271),(1140,1094477525801844870),(1141,968374535870169230),(1142,11437526296992653131814),(1143,76171477315281164759933111),(1144,118211527385238),(1145,4464634540573453680696),(1146,1771099123350428139534),(1147,1288059732078305294),(1148,837768498281513018),(1149,1121523864993988761),(1150,1139547611231568050),(1151,2398346971950243561486),(1152,1013424278857834649),(1153,851248503589388316),(1154,55616380669045303061651592),(1155,963850593868234838),(1156,8302003194510626160776),(1157,3514721),(1158,1013430876934234265),(1159,75263159357832243644145800),(1160,3481935),(1161,3514703),(1162,24181431311148993462222862),(1163,3579082724898160984081),(1164,2398324453952576544793),(1165,707150362641645626),(1166,1134987379708313724),(1167,1139536065151606984),(1168,34155733486843122430730269),(1169,3383607),(1170,4464634531777360658488),(1171,11843201539279130247199),(1172,2398324453952576495638),(1173,1292563332980850710),(1174,1292563883072208918),(1175,16980418780),(1176,3449175),(1177,108202661326189092844003375),(1178,3247018808627060531226),(1179,3383639),(1180,842260551895662704),(1181,10588822942266880737311),(1182,972895731106586825),(1183,819735405792378934),(1184,1117010367546572857),(1185,9150593984536427307062),(1187,3514655),(1188,1117015865104793657),(1189,133606032556210),(1190,14315123807345938333762),(1191,16980418748),(1192,1013397337601589383),(1193,1589797059895279630),(1194,3579082729848245289008),(1195,824241204979908742),(1196,842260551895662682),(1197,5132066197314019215469570044534936),(1198,2398346971951317434382),(1199,3383631),(1200,34155733468823776722804767),(1201,9335151509363786260680),(1202,1139547611231748312),(1203,2744607),(1204,3247018808625449869326),(1205,106695673542787255820214286),(1206,13208413754460270542886),(1207,2398328957551734079502),(1208,1094478076094898330),(1209,121508115734677),(1210,1117027414004408500),(1211,1771099121151404851214),(1212,11275657350),(1213,118211594018951),(1214,842260551761551505),(1215,3481969),(1216,1914091971019407408),(1217,1121529911972421813),(1218,11142545068429752524842),(1219,1094493471136735379),(1220,49481714622503),(1221,100061598310439),(1222,102816753819802),(1223,2028448957264014187361744988487686),(1224,86871082655759),(1225,6899798441129872670736),(1226,108202698242195238399959087),(1228,2398346971951317467150),(1229,136349642858551),(1230,1116992773347082297),(1231,13872496542762075086873),(1232,13208332681418425950255),(1233,1013430876397363345),(1234,36572404372303933834919974),(1235,11806461178466844139537),(1236,13872496541113814548536),(1237,1508768004556062768),(1238,1134975278972657679),(1239,34155991682700714220847121),(1240,1020159315771765876592269074488),(1241,711635265403674654),(1242,123708816728209),(1243,34154552728568326877552662),(1244,2398346976349900914710),(1245,1396172513092231218),(1246,102816753819818),(1247,1693488158186602552),(1248,108208048306936699987705926),(1249,8264825944947636494359),(1250,9664208945),(1251,9664077871),(1252,16616688715106468934918845048620662790),(1253,6715326446758995025942),(1254,118211594076303),(1255,118211594076294),(1256,3449191),(1257,4908875494824631283617992176525458),(1258,8412710711340798935190),(1259,1026944424662982860),(1260,1013430876397363357),(1261,1121521666642092236),(1262,136351858401432),(1263,7932942212247137140871),(1264,13872496542762007986201),(1265,136905573990600),(1266,76472970648196653763477643),(1267,100617260548230),(1268,824246703410536582),(1269,1585333595798167632),(1270,100616656593031),(1271,1049464071731683532),(1272,720663361889640587),(1273,1042418959786412277015595376678),(1274,1094477526070509718),(1275,14295900304),(1276,1094477526070542490),(1277,123709823721632),(1278,139104060383445),(1279,118761685377159),(1280,1013397337668722827),(1281,4169450606599229636687),(1282,1067478470241165512),(1283,1013412731167121555),(1284,1585320401323089945),(1285,1121530462063894697),(1286,136905573990569),(1287,123709555384477),(1288,8154384215269987958920),(1289,18112759891526742782501742838389424141),(1290,1013428676904329361),(1291,1094498968359362743),(1292,8965959893568810270854),(1293,2066283061724846407694),(1294,1441220604597829661),(1295,1445722007819452472),(1296,36574175471422335386845231),(1297,3579064714900986707990),(1298,846779545692659851),(1299,1026944424662892697),(1300,134702725243050),(1301,3579064711049407315982),(1302,8965959886421984624774),(1303,716156463458951310),(1304,1099011914909311159),(1305,11806425149669825175577),(1306,4169432588352093814832),(1307,5030592226601097161536542526013470),(1308,1094475876803010707),(1309,1585335794821455960),(1310,3209985700644520189978),(1311,101167352135857),(1312,1094477526070411403),(1313,1585333595798102089),(1314,238048629981240),(1315,6309002671831384277006),(1316,13577348635934461657136),(1317,9335174022963675136160),(1318,2066283061724846432270),(1319,824246703410585742),(1320,931005871208383140415272714336),(1321,157784281153592),(1322,100063074705447),(1323,1094477525802115206),(1324,1116992773347090489),(1325,819690869598052391),(1326,16912924726),(1327,118761685926088),(1328,111225344855148633803726895),(1329,1139547611231781084),(1330,9187577552375861928136),(1331,1121520017039089872),(1332,27504833495356164152729614),(1333,101167352135848),(1334,247605539200120032794440384522),(1335,1288077325875011610),(1336,968372336846889098),(1337,2398346975798534291481),(1338,130307229155533),(1339,12483739702),(1340,4464548965583463874585),(1341,1139544860908806301),(1342,118761684787223),(1344,87971601694743),(1345,4169432579004432842800),(1347,14027415690),(1348,94018647244934),(1349,1139536064882999453),(1350,9335169527061367455961),(1351,102816283836555),(1352,226511274123320),(1353,102266796220470),(1354,1139544311555875029),(1355,972895730301067417),(1356,55497094438978851718890720393313837074),(1357,194076217974844),(1358,1504313881341321230),(1359,1441220608087564344),(1360,31132238202052500923998222),(1361,1445681871819456526),(1362,1026944424931295389),(1363,74960116241692341310070841),(1364,1139540463198052540),(1365,8965959893569615552647),(1366,119311374639250),(1367,1013412731167154318),(1368,1094478076094660755),(1369,16912728094),(1370,103366643761299),(1371,1288079523287638030),(1372,279803768724178326555627741209),(1373,455617246982524238070261473294),(1374,1103514961828012178),(1377,16616688737389691836617105506075492358),(1378,11142297321521979711502),(1379,968376734960574611),(1380,1026944420635943057),(1381,12987624843754615832654),(1382,9335151502765642449052),(1383,842261101920100502),(1384,11031603344631304355874),(1385,1121514516997619865),(1386,128107534688406),(1387,1445686270402904102),(1388,91277699765998297211592721),(1389,9187577545776375971992),(1390,9335169510015715729562),(1391,6973639411135840378894),(1392,1139547061408456877),(1393,828762947891486858),(1394,1008906378531954727),(1395,279803768724178321057532600345),(1396,716156463526002778),(1397,2064448),(1398,15033409632),(1399,16913268832),(1400,1121514518809747640),(1401,2064462),(1402,842260551761551502),(1403,12322888959833724805134),(1404,13577312602188029493265),(1405,2064496),(1406,8006720181342452236430),(1407,4464634536726975152184),(1408,1024064),(1409,842260551895662656),(1410,111225640025575109828288529),(1411,68917073721253115817353369),(1412,31133086873890275574669337),(1413,12617969311018801094687),(1414,96721961460243153203683375),(1415,1013428676904296593),(1416,76473487157030168680571050),(1417,121510397894802),(1418,8264857502583775559738),(1419,1013397337601654926),(1420,8412683683695116361863),(1421,11807033199947460124720),(1422,1008925627905581208),(1423,1094492917018550406),(1424,7932924198398517723281),(1425,6604650535400831533190),(1426,846779545021571211),(1428,1139547611231781052),(1429,435806883542358030672054009992),(1430,1139513522210095274),(1432,1026944424327389329),(1433,9335115476167445512380),(1434,13577348635934797389872),(1435,111225640025577860217970735),(1436,16241639454),(1437,1139547610761617589),(1438,5132066197313613211434272521650327),(1439,9187505488733570433170),(1440,255041945181199821217651351566),(1441,97025631923314147166126128),(1442,9150404799260976144438),(1443,1117015867252736089),(1444,963853889651286094),(1445,5829855740962542395422),(1446,128107601912018),(1447,123709823844433),(1448,7932942225441410891910),(1449,1135043453861634153),(1450,819734300173066256),(1451,27203635184230221125869578),(1452,55916988558237004380774447),(1453,824252750724522122),(1454,968375087236792473),(1455,8412728729038313152669),(1456,124806650757288),(1457,8412557571359201657000),(1458,56523849801464234482458638),(1459,1089950282312196177),(1460,13872496542763753201720),(1461,1094477526137757831),(1462,68915671629080378624761991),(1464,1094498966681591986),(1465,9335169527061367193780),(1466,101167351849095),(1467,136903225057464),(1468,846779546565165203),(1469,968376736571383955),(1470,13208413754460270772262),(1471,1121521114201645228),(1472,1139513522210095258),(1473,1026919682631098536),(1474,100060793004071),(1475,1139547611231748280),(1476,1089950282311655439),(1477,31131869213123432016953358),(1478,1116992771199459367),(1479,100949106358957323512569887),(1480,11437373169657520111647),(1481,36574175493948579860906031),(1482,1094478076094898349),(1483,1441214007528095791),(1484,3210026233041032364057),(1486,9187311814154826997899),(1487,1008859096243494927),(1488,2914801762269296582678),(1489,2398328957001978265617),(1490,12416589996),(1491,1099011913835569335),(1493,14362820694),(1494,7895918079570966880271),(1495,14362320982),(1496,16913186902),(1498,963832448436150321),(1499,7896048723000072126550),(1500,96723216118101275501404208),(1501,1121530462734844057),(1502,8412728726285708402833),(1503,13577920590338358722608),(1504,13577312602188029632529),(1505,8412728726289198088337),(1506,9187505493131415257245),(1507,1139531666568159420),(1508,1026944424863801489),(1509,1139547611231649980),(1510,36574175471427284128694297),(1511,122406174417886809864421391),(1512,1139544311153205436),(1514,9335079445721628868768),(1515,1292559484488859662),(1516,139104060121269),(1517,97025631923314147165863953),(1519,76473745663674069051441309),(1520,9187505493132220924064),(1521,11142189240628413808657),(1522,1441218405574606903),(1523,16913465464),(1524,1982589),(1525,1135043453593067613),(1527,16912613392),(1528,1099011912292032595),(1529,1771099121151404851217),(1530,176473696845838),(1531,11289970354952994185234),(1532,8006323827735697784880),(1534,1116946039942357079),(1535,3210026235790281293849),(1536,8412670170694258139277),(1537,34155364430346315352104985),(1538,16912678936),(1539,138554706690072),(1540,1288072927291629590),(1541,10551929466763308425241),(1542,1139547609419391129),(1543,1982528),(1545,702640713217318928),(1546,138552827142230),(1547,133055269003350),(1548,136126905203972540194504757103782497804303),(1550,1982542),(1553,2914878330610391531537),(1554,9150404794861318774800),(1555,96723215973965195295293487),(1556,626454483561325359927453483055),(1558,237501021880400),(1559,34156139337732942140547119),(1560,34155991763780352464134191),(1561,11807051200046479900719),(1562,711654513434574991),(1563,85769423413275),(1564,34155733486838174628380719),(1565,2515266397298923036788905084207132),(1566,123314123386407213708361757),(1567,3568255358670103675185909797356260992454246429),(1568,130576975463107039395962894),(1569,1950108668511100942),(1570,1139544308938367149),(1572,2064570),(1573,12483428368),(1574,1523776),(1576,792372905794208187097280798734),(1577,963870381855465495),(1578,26296534905579585715617823),(1579,5903611203607747166289),(1580,86871888846983),(1583,1825580289944846965891783660290054),(1584,8707655931444491026493),(1585,1876154),(1587,1139547611231264925),(1588,1094492919233421465),(1589,5571209477224633982990),(1590,64684505060910222651138134),(1591,1116942189973676087),(1592,1116992768381034553),(1593,98967590600816),(1595,71635238106271946609098888),(1596,8966135550998989988018),(1597,1396214294466838550),(1599,13873068538399537184824),(1600,3579078221848289452046),(1601,837756396002205711),(1602,9150287688079015010335),(1603,12483493912),(1604,16241590296),(1606,61578490273863),(1607,1116976276981882958),(1610,9298275989428407902297),(1611,10551947481161817907229),(1613,1585403418477600860),(1614,79170877382671),(1615,1360166258343272486),(1617,9150593986187239162008),(1618,8117288054694580748349),(1620,1523790),(1621,74961665925842512922214550),(1623,13356040359),(1626,138552827338838),(1627,963853890657984601),(1628,824246703410520199),(1629,1116971880478531599),(1631,8560262142083443261511),(1632,1090000865887338634),(1633,86447125038232174110588975),(1634,100949475365900790123339790),(1635,188030850195478),(1636,1117015867252408409),(1637,74962366942651357987012755),(1638,36574175471422335386771481),(1640,1094477526070378630),(1641,1094477526070452363),(1643,1094477526070386835),(1644,968376736503980166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc2898a151175 0x2a943c7882d0412 0x1eac415814f16be 0x12a43ca4427831a) (w 0x63441387dd1006 0x1eac3ee82fb084e 0x1b62213c18d1066 0x2cc45bb88f109aa)) (q (w 0x28cc37e44d19056 0x18c42688bc50392 0xa0c04b8275114a 0x824227882f0e82) (w 0x1314552882d0f1e 0x1f14401882b029e 0x1f7421387ab026a 0x16944ae4427831a))) (q (q (w 0x15943a08097185e 0x1f741418ab90dfa 0x12a43c78209105e 0x109c413882d0f8a) (w 0x4d441a8803029e 0x1db2213c18d0f56 0x261c080891b1482 0x1f144158b5f154a)) (q (w 0x804305879e889f 0x14cc28a85f90b9e 0xbc418283010cf2 0xa0c61c839f185e) (w 0x15cc56986fd105e 0x1dac41484a90fba 0x200c41382a3106a 0x109c0a7844f0f1e)))) (q (q (q (w 0x53e0c681350f8a 0x6364f9863506cd 0x113e28984278506 0x23c3e682090f9e) (w 0x1ef43d087d305f6 0x2d42f68a90898b 0x27fc0ae889f04da 0x73c39b8b29173a)) (q (w 0x2cf456d83190256 0x292c20d81410de6 0x2b541d983ad169a 0x231c505858305e2) (w 0x1f143de84c50ac2 0x1f2c1d3891f0f42 0x4d40a784cb0e2e 0xcfc17c8a4484db))) (q (q (w 0x137c56686f30cf2 0x12a422d84350906 0x18ec61f44c58f8e 0xa1c145846908da) (w 0xe7c21f87850cf2 0x12a41e187cf0a26 0x1efc3e487c10eb6 0x1f343e387170fa6)) (q (w 0x144c50144d1826a 0xb0c2d8852f0f9e 0x36c21a84550552 0x1344269842f0876) (w 0x53c25486b30f9a 0xbec13687c70f82 0x4d43e987a10f7a 0x31fc15f834c8553))))) (q (q (q (q (w 0xa2c31d889906c6 0x10fc33c8671050e 0x166c3e78513073e 0xbec3e487c10eb6) (w 0x5e43e987a10f7a 0xaa40a784a90f9a 0xa1e09a826d0f8e 0x22c41cf80f312d5)) (q (w 0x13144f1428b87e6 0xaa63de85610d66 0x14442978a030f9d 0x2d84463858317b2) (w 0x2a2c63382551416 0x1f2c25482a9099e 0xcb42b087c70f42 0x4d43e0826d050e))) (q (q (w 0x24b4604426d829e 0x100c0e284ee850f 0xafe14689ae8553 0xb0e044828d12dd) (w 0x263a22ac5e30c69 0x25404880c308d2 0x23b416e851709be 0x248c4f9890b04ea)) (q (w 0x18c431a8639114a 0x24617d820906ce 0x144c3d38b85084d 0x2044638880d1016) (w 0x632213c7d9012b 0xa0c55382090a26 0x7dc0fd884510a2 0x131c48f884903fa)))) (q (q (q (w 0x2b6436f418d8986 0x182432441fb90ae 0x81c1dd838d0482 0xf9c1f48273049e) (w 0xfdc045854104ea 0x144c4f941fd8dba 0x131465d8274898b 0x25fc0fd81fd0412)) (q (w 0x18d431b88a512be 0x266c4e283670c62 0x23c2208b070552 0x7f623c839306f2) (w 0x185458789c503f5 0x2adc07d85f30e0e 0xbec1048097050e 0x218439488570e96))) (q (q (w 0x325c3a441fb811e 0x82426244d18e4e 0x18c431a85ed09a2 0x1732262c2fb11b6) (w 0x1cb43a78b8d012e 0x7f40fd8283098a 0x113a0fdc479011e 0x20b441782fb0412)) (q (w 0x4d40c681fb1066 0x53c0478427098e 0xfdc0458618831b 0x7ee3f386d1138e) (w 0x1ce40fec0fb050d 0x2c3c154899b0dea 0xe9c104851303f6 0x1f943f587e7123e)))))) (q (q (q (q (q (w 0x23c213818d0fc6 0x26bc366418d829e 0x1ec458382a914b2 0x23145878b1a889f) (w 0x17cc2f6897f0c62 0x113c39a8097156e 0x247c1d385130506 0x1c543d987a30f6a)) (q (w 0x6343d587b90f62 0x53c0478427098e 0xd0c23488c8831b 0x19c41b184df09ba) (w 0x27fc50844278c6a 0x113e22b8391004e 0x113c22d85470af9 0x1d7416e80f30186))) (q (q (w 0x9ec21388990b92 0x24413c89c704fe 0x215c41d82fb0412 0x211c3b987f90e52) (w 0x2541e184a910c2 0x18d410489f28123 0x30e446d8839110a 0x454517442785f6)) (q (w 0x113c642874e889f 0x173c13a80811976 0x30e41cf899b0cf2 0xa0c213883f171a) (w 0x1acc09a84a90122 0x144c6184091812a 0x1eb43d987b5098b 0x25404887b909a3)))) (q (q (q (w 0x12a443484d3011e 0x1a52048c18d0d66 0x229c0ff886b0c8e 0x9f443b897f0a16) (w 0xe7c21f866f0ce6 0xf0c10487e70a26 0x12a443484d3011e 0x1acc0a7859b0a8a)) (q (w 0x1f7c3f587e50fb2 0x2460c680910f46 0x64a0c6c513087d 0x153c52b8add12f6) (w 0xd5c0b58339066e 0x7fc343875c8327 0x170c19d867f052a 0xe0c025824702de))) (q (q (w 0x120458c84570cfa 0x4144ea87070836 0xa1c07980fb020e 0x1fe442b874b0412) (w 0x12a417d84270ee6 0x25c4a941078a8a 0x2e343a78283073e 0x134213ec861107e)) (q (w 0x2540c9827d020e 0x132c26784a9011e 0x9b41ab894f1516 0x1bd204ac14f0122) (w 0x7bc573828b0902 0x12a40c987e70e72 0x2a2c26587df0fb2 0x9b4047814f0fc6))))) (q (q (q (q (w 0x24604880950f46 0x128204ac20903f9 0x2d8410d4107845e 0x14a462c833a8327) (w 0x2b6c59e8b290256 0x106c0768a4b0282 0x28345a683ad15aa 0x11ec48f88c70b06)) (q (w 0xcb427f856104da 0x1f9a095c14f0122 0x271c33a8955087e 0x28b20a0c45b0d1e) (w 0x284404d81ad013a 0x8e40a081fd8176 0xf741ea84a90a22 0x1f7c55088388437))) (q (q (w 0x1ba13ec9c70f5a 0x1c6437a86d10bd6 0x255433c875f0fae 0x20400a827d09be) (w 0x55c0b981b703da 0x8542ac833d089a 0x75456389c708b6 0x26ea145c14109f2)) (q (w 0x19e43d187e50c56 0x20413e84df12aa 0xa2c14a832f036a 0xcfc04789c703aa) (w 0xbc411a81fd08b6 0x41c295821b170e 0xf5419f808f0952 0x283424184d307ba)))) (q (q (q (w 0x2b341a8835516c2 0x9b409586b310d2 0x2440a78561065a 0x1444024814083fb) (w 0x1c6462187388093 0x137c4aa86790fba 0x2ec4e3899104fa 0x41c0248b87046a)) (q (w 0x116c24181fd03a2 0xf541ee8b61141a 0x134c19f835106aa 0x4ac3598869159a) (w 0x158413684a9011e 0x1260a78091065a 0x14e429489bd16c1 0x15845ef8a0b065a))) (q (q (w 0x19441ab894f1516 0x12426784cd0996 0x1260a7826d0122 0x25c40bf81011511) (w 0x141434d891f074e 0x2b2a048c2a51462 0x204440686f909e6 0x1a40bf412b8fb2)) (q (w 0xcfc635406992e2 0x22041c180cc8283 0x144c09382a908ae 0xc2437940cd8f9e) (w 0x18c44408367161e 0x6942f985ed12fe 0x33439b8c8302ba 0x1f343e782830a26))))))) (q (q (q (q (q (q (w 0x166c472891f130e 0x1ef43e287cb029e 0x12404787170fa6 0x13143e740cd826a) (w 0x23c06687c70f9a 0x1ef43e987c10952 0x144c3c240cd826a 0x116c37987cf0612)) (q (w 0x4c3e681011632 0x133c2658a8b0f8e 0x1240a784a9019a 0x4d43e987bd0f96) (w 0x7f643d8b96819b 0x1f6439e880d0346 0x30241848a528437 0x9b6430874b0e0e))) (q (q (w 0x144c25383e10a85 0x1d3c3a487410682 0x199c43b897f1812 0x2e5c31886370bda) (w 0xe2a136c26d0506 0x1c425386a101c2 0x17a433489d102fa 0x1bd460485ef0be2)) (q (w 0x1c643f387e50e72 0x1f843af87dd0fd6 0x23c205821b04da 0x1a4c079811b174e) (w 0x12ec19f85ab02ae 0x27e41c989870202 0x14ac48f83a702fe 0x12a404884f109fe)))) (q (q (q (w 0x1c602480cd029e 0xba40158afd0931 0x49c4fa8cd10976 0xcfc47f40918546) (w 0x1d0c0348283012e 0x4c10287df1076 0x4ac25d80f30252 0x2440478ccb0932)) (q (w 0xc3c0058cd08123 0x24408d8c6916ba 0x1c435984d306fa 0x311441b82a30952) (w 0x1c602480cd029e 0x23d43a48a370e95 0x116c0588991138e 0x12ec5d280250056))) (q (q (w 0x2dac11e808f13ea 0x5ac0c1818b0252 0x25c4109817f02ae 0x311403884cb06ae) (w 0x960a78049019a 0xa0c39b8c8312dd 0x2b543e780f3024e 0x247c463858305e2)) (q (w 0x1ef43e5856111ca 0x278c1418bf880e3 0x21a4566833f0f9e 0x12a403887c70d66) (w 0x23c09a87bd0ac2 0x1c60a780250092 0x95450586ab11f1 0x15842678c671516))))) (q (q (q (q (w 0x12409a80710f96 0xba2038c14f004a 0x31145bf88c7089a 0x15840af82a3174e) (w 0x53c024802500e2 0x1c3c3528734804b 0x1c610486248093 0x1cf2048c08b0dc9)) (q (w 0x33640087a70812 0x20743a484090f65 0x1ea45c5881c81c3 0x2eb436b41018e7e) (w 0x4d604481a68257 0x19120a7ca7d07d1 0x15020bec46b08de 0x19bc34e84e10796))) (q (q (w 0xffc055418387f2 0x84e4b38554840b 0x69a136cb4306cd 0xf6c0cf427d97ae) (w 0x12541c0814307be 0xa2e4578c088287 0xa9646d84550271 0x13412b80170b71)) (q (w 0x2a405581a50182 0x13615c8087034e 0x16401082191585 0x69413a82730182) (w 0xae446785cf034e 0x8402c85c48683 0x69413a82730182 0x25c2f688a51812)))) (q (q (q (w 0x2435e89ce8043 0xe2e111851a8183 0x18ec1b3834106c9 0x18ec2e78c508683) (w 0x444085866c8727 0x58e0b18710874f 0x9cc1db823d09e9 0x1b841428b8907ce)) (q (w 0x25cc0a643cb901e 0x5cc54743db89d6 0xf861f9879287bf 0xd921fcc6311361) (w 0x18c413a83671876 0x23d42f985ed0c2a 0x1d341418097034a 0x1ddc425817902d6))) (q (q (w 0x20c2204c32302ae 0x13d411e88f5094a 0x1662213c52f076e 0x9cc0d284a50656) (w 0x1a742e788cf0042 0x1fec21385410d4e 0x1a7a010c3e70eee 0x1b02213c84d08f6)) (q (w 0x11cc213443f87e6 0x298419f819c884f 0x19cc31d897f06ca 0xfcc14184e30cf2) (w 0xfb44d18b66833b 0x25fc60585410e9a 0xd8431886370bda 0x1c24297833f0612)))))) (q (q (q (q (q (w 0x2a342d9882110ca 0x20f44eb8485090e 0xdec22d884d033a 0x10dc21a87e90506) (w 0x157c3108296833b 0xc24510885888ab 0x217c0ce880e88d7 0xd2e1a58b96833b)) (q (w 0xf2e30a89110795 0x217a06fc52f01bd 0xd5c395446f8506 0x12860df8ace8903) (w 0x111225dc6b913cd 0x1a82262c40b126e 0x15745f844d1919a 0x2dac4e982ec89ab))) (q (q (w 0xba226cc12502e2 0x57448144dd8616 0xf441e044f382ca 0x146e4de86768783) (w 0x14ce37a81030f45 0x13b22a3ca591339 0x2f522a7c1c51662 0x13aa2afc1c50552)) (q (w 0x27922b9c4cb037e 0xa0c541458382e6 0x169663887d88b33 0x111623380fd0889) (w 0xcd22d5c28d0a81 0x16d460a45b986ae 0x86403988d28b9b 0x2a42a082b9068e)))) (q (q (q (w 0xd2c46d836504ea 0x18ec2e785df0d3a 0x23a039c65912be 0x16fc303824104e6) (w 0x2ac15c82570442 0x177c1b283670152 0x1d9c40c863b0b9e 0x2eac1fb83230fb6)) (q (w 0xd2c43542578776 0x17e42eb869500ea 0x96c1b382b903d6 0x9d4283881c80eb) (w 0x88c03a80a88697 0x18c41b283670bba 0x1e341a58617114a 0x1a9c1f48af90a82))) (q (q (w 0x1d9c40c82570cb2 0xeec1dc83f70fb6 0xcfc1b087da84af 0x1ea428a817f05e2) (w 0x305c100881d0412 0x18ec2e782751756 0xf9c48a8659047a 0x4ac0d2434b87ee)) (q (w 0x25f4483412b8e7e 0x2eaa0b4c6bb02d2 0x95c1a5451582d6 0x2054400808b050a) (w 0x207c56486d70f1a 0xcfc19c42579036 0xd2e140863b06ca 0xd5c40a84af1049))))) (q (q (q (q (w 0x19e22ebc4a90336 0x175c3ed84e10696 0x174032880107ea 0x6d436b8111120e) (w 0x2eac30081690366 0x95c40b878d0376 0xd5c5d8405d8a2a 0x9e415e8bb884af)) (q (w 0x67c03e80b900f6 0x28ec1f684a9104a 0x14c440b85f709be 0x205440d815508b6) (w 0xa402081f304ae 0x17b43378631176e 0x17439f80f30346 0x1f65d587db02ae))) (q (q (w 0x208c40e828d1669 0x8ea0cfc51f103e 0x1f6c36b819f0522 0x150440f419f8a5e) (w 0x2c4059827907da 0x2edc020852f033e 0x95c40a85cd030a 0x25fc5db8029005e)) (q (w 0x1cfc07981a30be6 0x20920cfc18702ae 0x200448b84af0a6e 0x17341eb80b30dae) (w 0x13ac40b819f0702 0x3a40c28187027e 0x95c40a881b00fa 0x2eac5db80290082)))) (q (q (q (w 0x1f60ab805d0e7e 0x944159858f0699 0x1f6c1b1836705b6 0x1724318807d05e2) (w 0x3cc0d185f10bda 0x1cfc0bc87671032 0x20540ab832300ba 0x1f610a8bab0f52)) (q (w 0x1b5c40f89411141 0x28ec40b8ac9091e 0x18c43ed881b08b6 0x2f1c249413f8cde) (w 0x23a0cfc3a51516 0x6140a6412b8256 0x4ac56480b1033e 0x206c0d28081006a))) (q (q (w 0x17412b81570e7e 0x8bc5d58bb70082 0x207a0cfc3170452 0x17b4318878d11b6) (w 0x1f6c03e82f1033e 0x207a0cfcbaf104a 0x205c3c6880114c2 0x207a1a5c81b1592)) (q (w 0x116c247881709ae 0x208c4a0857c8927 0xd2c36b84938926 0x17b444c897f0cde) (w 0x2040d285f10be6 0x116c3ed81570e7e 0x14bc2d9855d02a6 0x67c0a581870b6a)))))))) (q (q (q (q (q (q (q (w 0x20945db804100fa 0x2eac02e8257175e 0x19bc35884928697 0x17b4095449388b6) (w 0x54c0ab86d70926 0x52c0c385b30aba 0x2edc020807d033e 0x2ebc412805d04ae)) (q (w 0xeac502412b9756 0x16d41a5812b0166 0x54c0748185030e 0x2ebc412819f0296) (w 0x2edc40d804100fa 0x17d203ecbab04ae 0x4ae073818518ee 0x67e2c082cd0635))) (q (q (w 0x99c29d88730175 0x206c07381850bea 0x208c4a088b884cf 0x50c0d184910be2) (w 0x67c133814b01e6 0x55c40d855d086e 0x2504449414388b6 0x2ec15e867904f2)) (q (w 0x10840c584cf09be 0x206c0a185b30952 0x1f6c40b8bb7007a 0x205439f8c1508b6) (w 0x2eac03e805d04ae 0x5320a1c81b1592 0x68c04080f30256 0x207a133c157034a)))) (q (q (q (w 0xd2e3ed831b976a 0x54c0aa80290255 0x18c41a5836705e2 0x1cfc0a182670bda) (w 0x2edc01e807d00ba 0x1a62095c7db1756 0x50e079802918ae 0x694270808118ad)) (q (w 0x18c431c85ed1216 0x50c0a982f106ce 0x61c2da8825095e 0xf440a8157030a) (w 0x3cc43f4143976e 0x50c0aa814d05e2 0x50e5db803d02ae 0x18e4412890b1475))) (q (q (w 0xbc40cf83670b62 0x16d20c2c45b0fb6 0x4fc05988250316 0x68c2fb85ed07da) (w 0x55c39f80f30052 0xf402e8257102a 0x2b2440b8bab176e 0x4fe22d812b1036)) (q (w 0x4fc0a581870b99 0x205439f8143030a 0xf403e805d04ae 0x2b2440b8bab176e) (w 0xc6c09587db1036 0x225c0d2407d8fb6 0x4fe1a98c6c8257 0x1f20a1c81b1591))))) (q (q (q (q (w 0x186c5fb4185838e 0xacc128834d0b7e 0x17b405e863106c6 0x69c50d896f0262) (w 0x53417880f30052 0x1ea43b3881902aa 0x1f6c10a81790646 0x61e040873f1756)) (q (w 0x17b40d2849f1029 0x207c1418c390aee 0x20043c6882307da 0xbc418b822f0176) (w 0x4c40f6815300ee 0x394040873f0fb6 0x50c40b8043030e 0xed4600418b838e))) (q (q (w 0x127c62f419f8176 0x17b460481a5020a 0x15dc4528c3904e6 0x67c1f6881f0506) (w 0xc5c11782371046 0x1e34400815305e2 0x62c00a8029005a 0x1fc43b3818701d2)) (q (w 0x5e419187a91036 0x10c0a18817038e 0x20439f8bab0fb6 0x62e1f9881e830f) (w 0x20641a0867909c6 0x50c40b87f10ece 0x207a0cfc45b0fb6 0x20040cf82378506)))) (q (q (q (w 0x61c04087db0f1a 0xfcc40041878e7e 0x67e0a1881709c6 0xd0412bc0971001) (w 0x1d9c40c819f0cf2 0x9e439f87db0fe2 0x16244a0419f8f1a 0x1444133c7db11b6)) (q (w 0xa0c46d854305e2 0x19e431d808f0fb6 0xfb4271867312fe 0x3a465283628637) (w 0xeac15e83811282 0x19e431d831b0842 0x2c41f6807b09c6 0x71c40d819f0172))) (q (q (w 0x1f6c0218143102e 0x67e40f8187030a 0x7402982b31391 0x18ac0d382db05ba) (w 0x138434c8679119e 0xcfc12881990952 0xfea159c36706c6 0x14c06381670b8a)) (q (w 0xb6c16e84e1003a 0x248c48581a70346 0xacc31886390bda 0x2e4236846907da) (w 0xc5c11780f31046 0x20640aa814d05e2 0xc8c3d487f10ece 0x50c40b81c702f2)))))) (q (q (q (q (q (w 0x2eac3ed8043042a 0x116c0c3873f030a 0xe8c01a401d833e 0x1dc03d81ed0702) (w 0x4f411782290162 0x3940748043038e 0x8ec03d89ee818f 0x17b4604413d8162)) (q (w 0x1e3413388010c62 0x4c4017813d0466 0x207c063815301e6 0x1cfc02181c71036) (w 0x3a40cf845b030e 0xed2017c01d01ca 0x54c0f683810062 0x8bc119807700f6))) (q (q (w 0x39401780b90166 0x67c22d801d01d2 0x10c0e3881b030e 0x2d640a9401d80ba) (w 0x2cc210881f1002 0x1f6c1e88381008a 0x241c098824300da 0x66c07480e50952)) (q (w 0x205c40d8079032a 0x2eac00e813f02d2 0x71c0a1807d0f1a 0x137c23880b8805f) (w 0x176254845b0842 0x17b40d1859302cd 0x25bc318808d0126 0x1564410823706ce)))) (q (q (q (w 0x193407980d1059a 0x243c4a0805d029a 0xc8c40d87f10ece 0x5a439f881702f2) (w 0x2f40cc83dd0f1a 0x1dc483829d0fb6 0x1f42fa80e7032a 0x7409f81c70286)) (q (w 0x362063c02f1756 0x10ec21782d5028a 0xa7406380450702 0x6541ee8077120e) (w 0xbc2fa80e70332 0x2eac00e813f1036 0x17d2017c1c700fa 0x1f40ca8079131a))) (q (q (w 0x2eac00e813f038e 0x1f6c4a0805c808b 0x17d448780450c9a 0x6640ca83dd00f2) (w 0x7409f88171036 0x71c0a1807d1756 0x2002022c02f007a 0x66c254881f1162)) (q (w 0x11407385f500f2 0x5a439f881701e6 0x1e345d5801d027e 0x1160e3814300fa) (w 0x207c4008b590fb5 0x2cc254842102a6 0x39c2fa80790336 0x1f6a03bc1c71036))))) (q (q (q (q (w 0x52c0a682f100ba 0xf402280770332 0x4fc40b881b005e 0x1f43c68bab003a) (w 0xa5a017c1c70286 0xd3430d859b196a 0xb7412882170b7e 0x25041b3836305b6)) (q (w 0x17d4157890f0fb6 0x6541ee8079015e 0x3942e486310332 0x4c42f885ed017a) (w 0x3cc01481a7176e 0xc8c3d487671032 0x5a439f81c702f2 0x2045d5801d027e))) (q (q (w 0x16841a6403d805e 0xd8c2bf8251043e 0x19c431d889906ce 0x1f6c26f8aff0cf2) (w 0x243c22d82f11046 0x17d40a6814b055e 0x12a41ee8079015e 0x1d9c40c8199032a)) (q (w 0x205c0e381790646 0x2eac00e813f0286 0xd0201ec03d005e 0x62c2708679046e) (w 0x1d9c40c878d1002 0x12a43ed80810fe2 0x39c2fa80790336 0x1cfc0178185007a)))) (q (q (q (w 0x205c00e813f02d2 0x765d581c70286 0xb42017c43d01dd 0x7e4147403d8592) (w 0x25c551404583ea 0x2d9202ec28311b6 0xcfc04089b9052a 0x6cc1a481b501e6)) (q (w 0x1e606a841c80ef 0x26203ec2831231 0x16f425885d91872 0x15438f8815014e) (w 0x6dc138816b03aa 0x3fc07b88a50372 0xbe4494863101e6 0x1fc43b386fb1466))) (q (q (w 0xa0c0d084db0102 0x1aec3b481b4815f 0x200205ecaf50382 0x2f4063c6d70116) (w 0x1e343d48209015e 0x2be3ed8bab0102 0x1e7c16c81e7052d 0x236c31888a51246)) (q (w 0x95c39f40e58506 0x2be3c680af01cf 0x396306861f01c9 0x3cc49440e98b86) (w 0x71405e81b70df6 0xa0c06380e7017b 0x20405788170fb6 0x1e343d482091756))))))) (q (q (q (q (q (q (w 0x6940ac851c815f 0x1fc43b3873f0202 0x2c9448340e78f52 0x39c0e086010d76) (w 0x7438f83470b7e 0x185c19f86fb128e 0x257417c82f705e6 0x1f6c14181f104ea)) (q (w 0x8243b388191756 0x2bc00ec78d0f52 0x8941d0803a81cf 0x17741ff82050c32) (w 0x40614282750c2e 0x134098c3f71001 0x1cfc3ed81f112ba 0x17743f887671032))) (q (q (w 0xa1413a8617128e 0x1ea410480e70dae 0x208a026c0af0f1a 0x200424783f710ea) (w 0x18c483802302a6 0x70c5038b170366 0x3cc3c68b0d0dae 0x4042ea8644827b)) (q (w 0x5c1d08137084a 0x81426b861909c2 0x4f440b83ff0306 0x242c2ee87f11032) (w 0x229434e86310c2e 0x82436b828504ea 0x109450940178f1a 0x138405482250742)))) (q (q (q (w 0x81426b86190a82 0x242c2ee83ff0306 0x9d4452869d0c2e 0x2ebc4354101850a) (w 0xf3412d85f90d2a 0x1a743b388190a82 0x8841048275114a 0x185c2ee80ab0152)) (q (w 0x4c4104828504ea 0x5c16e82df0562 0x9d430985c9009a 0x2bc07386d7050a) (w 0x1e343d48bab0412 0xffc2704017903a 0x8240638274809b 0x229414187a9103a))) (q (q (w 0x5c17888db0c62 0x1ac04c40af8f1a 0x16f419a85d906ae 0x15400d82950186) (w 0x9c416e82d9047a 0x1d9c40e8209003a 0x229414187a90fe2 0x18e448586311246)) (q (w 0x1e3400b82f111b6 0x2eac0d080af014e 0x82404e80bc80d7 0x5cc0b8881d120e) (w 0x1ac40b81c500ee 0x1e341418bab0f52 0x1ae057801705e2 0x247c03bc48d161d))))) (q (q (q (q (w 0x164c07240999792 0xb740828815179e 0x1fc43b38209003a 0x248c5d583230f52) (w 0x5c17888db0c62 0x1ac39f881d0f1a 0x207200ec7db015e 0x1ae3c687a90412)) (q (w 0x154061801b01d1 0x7c413882d905ba 0x1634452892300d6 0x1f6c14188db0c62) (w 0x5c178801d104a 0x1ea43f887670f1a 0x1aba00bcbab0646 0x16c200dc55d0a5e))) (q (q (w 0x2dca00ec3511452 0xaf42c5406b97b2 0x2f621a8494815f 0x207a063c5d51879) (w 0x10bc03c4017802e 0x39646287a280f3 0x1e7c17b81d915a1 0x39e104836711aa)) (q (w 0x3a622e845f0c89 0x4c63dc89a90f65 0x110c1b8840f1531 0x165c4af8937018a) (w 0x3161c384e30cde 0x4de2a3804912dd 0x4f60b6816f0cf9 0x4fe185830f18e5)))) (q (q (q (w 0xd8a0a1c46712d1 0x4a433e414590fa 0xbec3de414d8242 0x5943e741558fa6) (w 0xbec46d4159905e 0x5a63db87e910ca 0x6161ef82470d45 0x29820c3c28304e1)) (q (w 0xeac05a418b8b96 0x13d2023c381008e 0x18c411e895f153a 0x16d419f8b971846) (w 0x23d41938998832b 0x67e5fa83648333 0x25c0cc83250656 0x62c5cb41998506))) (q (q (w 0x7b650784048317 0xce2102c1c913f5 0x16540b583570a4a 0xc4410782ec842f) (w 0x87e0f08abd16b6 0x15bc10f80091645 0xce412282c71706 0xcdc10b81bd0a0a)) (q (w 0x16c42ca835702d6 0xd5c0b582170692 0x164c00842178b2a 0xd0433c421f8eaa) (w 0x89604b8283073e 0x257c0d284a50aa9 0xe7c33c866f119e 0x307404b859310be)))))) (q (q (q (q (q (w 0x2de40ba8338846f 0x108c0718a330f6e 0x16c02784a702f6 0x1784120804b0006) (w 0x8642df81eb0c0e 0xd9c19f83430496 0x19ac2f4863106ca 0xd0413a85ef0bda)) (q (w 0x1ddc2ca8323156e 0x11bc11e884b0ff6 0x164c395815d0342 0x38e04b8c1c809f) (w 0x38c55b88df009d 0x132c39584a910be 0x992027c59310ce 0x2e40da80b302e6))) (q (q (w 0xaa40e28aaf0762 0x20404b8b890e9a 0xbe43cb417b86ea 0xe0419f85a283d7) (w 0x219c237819d06ca 0x2d9c1e54243909a 0x302c3a6885f0a9e 0x14dc24785ed1912)) (q (w 0xe0439986310c6e 0x2084607819d0486 0x213448f84e9084e 0x11aa121cc1d10ce) (w 0x3224245886508b6 0x9463cd885f091a 0x2ce44e38a690e55 0x20c427489010996)))) (q (q (q (w 0x8f41ba884d144e 0x219c03b808f1712 0x1504110807484af 0x1a7405480ab06ce) (w 0xee41dd85dd0c62 0x24546118617114a 0x217c4368c0f04e6 0x30745c4825707da)) (q (w 0x1b84418884b0eee 0x886047823d00ee 0x15041dc83bb00e9 0x1ddc5b389150152) (w 0x17743708c231096 0x229434e86310c2e 0xf9a12bcb8904e6 0x212c3bb8b8900e6))) (q (q (w 0xedc3cd8b670dc2 0x54a133cc1d09ea 0x70c5928037074e 0x23c5c48cc30156) (w 0x233c2ef836705e2 0x16b42a086a70c76 0x165460782670a5e 0x1b841ba884d144e)) (q (w 0x217c5b384cb0e56 0x13b203bc86700ee 0x90a147c4cb0392 0x13c47a424384a2) (w 0xc14206404f82ba 0x95e1398257114a 0x18ec51983930f6d 0x150419c86a70356))))) (q (q (q (q (w 0x8f4133852f0b5a 0x1d340e28b6704ae 0x94423784ef009e 0x30740bd885f181e) (w 0x247c39588310b2a 0x33320bdc84d10ce 0x38c027425188ce 0x132c395846f1062)) (q (w 0x13e433824309d2 0x1d34480817b1911 0x13a4265891f009e 0x303c433884d0486) (w 0xc242c48864809f 0x1a9c31d88db05e2 0x8f4133852f0a82 0x3074237883104ae))) (q (q (w 0x88403b417b9712 0x2cc41d6817b0e12 0x130c48f84210e56 0x11bc433884d0996) (w 0x13c1f6885f181e 0x233c0e18cc280ef 0xe0435384eb040a 0x14bc29b8541144e)) (q (w 0x1b844fb8b89032a 0x11bc433884d0132 0x81660e83ed10be 0x1cac1ab84090671) (w 0x2e2412b817b047a 0x16541d583ad0806 0x11bc433883117d2 0x6520bdcc1d07da)))) (q (q (q (w 0x1b845c484070a6e 0x30741f6885f10ce 0xd0432c8020832b 0x212c3fd8777012e) (w 0x6742af874c8043 0x5ec0ca8b310042 0x2fa460e82051912 0x217c2378867109a)) (q (w 0x303c027807707da 0xbec4d240218f36 0x19e436485b4809f 0x3074617839f0a5e) (w 0x219c10b872b0962 0x11bc010883d1062 0x1654123874d011e 0xab4433407790be))) (q (q (w 0x25fc1b2833f0c7e 0x20f433c86730c76 0x217c047846f0042 0x8431f883c82f7) (w 0x5ac19c419590be 0x654270419d86ae 0x1cac258817b040b 0x16543a68077033a)) (q (w 0x8441e883110ce 0x14bc2a0885e80ef 0x12c424085b482f7 0x19e435384e102f6) (w 0x11bc41888670b2a 0x654010883d011e 0x88407183408443 0x1ddc047846f00ee))))))))) (q (q (q (q (q (q (q (w 0x1de607884b0ff6 0x886047846f181d 0x1384339897f02f5 0x1dc2548021107a) (w 0xf0c469417b8442 0x1cac2698343068e 0x1d345a1821706ca 0x307411b8c2f07e6)) (q (w 0x2fa42d8843b10be 0x20c4425877710ce 0x1dc2548021107a 0x1654123808f0442) (w 0x85e6078525042a 0xc240b4865d0e11 0x20f4433826d1686 0x18fc43282210042))) (q (q (w 0x91c0478021107a 0x2f64163885f0b2a 0x219c2928b3b0b62 0x165412282171706) (w 0x8120b4cc0f109a 0x8161b286391216 0x20f40b4833f181e 0x1dc11084a90042)) (q (w 0x20f419f820482d3 0x88403b84a90042 0x964111834c840b 0x5e442f85410a86) (w 0xd941b384d30572 0x18ec4bf83d10876 0x19e433984f50b62 0x8140ca84e102f6)))) (q (q (q (w 0x1654191886717d2 0x8441e884b0eee 0x5a411080770952 0xd5410f4021981e) (w 0x1de433859506a2 0x7c20b4c0d31869 0x303c3d580811312 0x842c9882f011e)) (q (w 0xf042da417b85e2 0x160c122853909ea 0x20ac4338077043e 0x5ec16080210b26) (w 0x144c54141958b2a 0x30741fb882d040b 0x842c9809d0db2 0x85e0478c0f0506))) (q (q (w 0xfdc29786a70a81 0x19c36c84f50726 0x77c40182470136 0x2040478283042e) (w 0x164c4198595181e 0x654188882f0042 0xa8417880210b26 0x6560bd82e10b2a)) (q (w 0x834120824f166d 0x1642e186030c1a 0x17b445281a504e6 0x18c435380f901ea) (w 0x236c0f8839312de 0xc44419882f0506 0xbc43b587f3042a 0x18c1e040f585ae))))) (q (q (q (q (w 0x14e419c85b509ea 0x3d403b821f048a 0x164c19188671912 0x303c040808f0042) (w 0x5ec17085950582 0x87a07cc1951672 0x3e4189830f15c2 0x219c2ca82c102f6)) (q (w 0x18c5ba876c81f3 0xcfc55d882e82f7 0x842c9817b0672 0xa846078081011e) (w 0x5ee59c80f90b2a 0xa841238b7503c1 0x165407c817b032b 0x20bc3be863682f7))) (q (q (w 0xcfc140852f06ca 0x19c19c86d909ea 0x1db440189590136 0x23c01085930b2a) (w 0x6540bd8b75181e 0x19e07c85950542 0x72436c84d7104d 0x5a419c417b838e)) (q (w 0x52c0a8845b02f6 0x7ac1a08c890cf2 0x1dac3f988290b2a 0x164c3d580f90102) (w 0xb142098b390042 0x8c01480670556 0x5a60478c0f0506 0xce20bdc2f91499)))) (q (q (q (w 0x16540b4876d00c6 0x104c0108593105e 0x34052416980ce 0xb620b4c1690012) (w 0xd8c31889231312 0x303c047883305f6 0x164c03387ab052a 0x165455a833f0042)) (q (w 0x11645788390832b 0x32244be809e841b 0x654106881517fe 0x35c0678ab5067e) (w 0xa546078009001a 0x164c03387ab01f2 0x35e2ca81690042 0x52c40a8c031911))) (q (q (w 0x6c441780230982 0xce41628959035a 0x5a406b84130556 0xa54607808f0b2a) (w 0x164c03387ab01f2 0x14403a40d78042 0x2a41448541079a 0x22942ee86310d3a)) (q (w 0x9cc1fb89150c2e 0x1b644e38c1d1332 0x20a40f0809d105e 0x303c040808f0ed6) (w 0x842c980670f56 0x165406b8247047a 0x1b644c4810080a3 0xbcc503897d104e)))))) (q (q (q (q (q (w 0x18c451988db1912 0x20a41418273114a 0x204047876b0fe6 0x8f403387ab181e) (w 0x164c2ca80d700a2 0x842c9882f0042 0x91c00480a480a3 0x1d6028859501ae)) (q (w 0x18c42418c6f11b5 0x9cc13e88a518a6 0x8c41781510506 0xaac0f082c50052) (w 0x2ce40bd8c8900ea 0x35c11e824700a2 0xa5407c80670f56 0x23c01085930b2a))) (q (q (w 0x291a028cc0f0102 0x19e5b2833502ae 0x2ce402880810b2a 0x1d60478c0f0506) (w 0x17b40d2815716c9 0x1d419f8b970c62 0x20404785950506 0x20bc59c8051181e)) (q (w 0x69203ac0210b26 0x19c0ab833f03fa 0x2d9206bc28316ca 0x5c44be86d90502) (w 0x122456640f9811e 0x54c41980770192 0xbc417d80a30296 0x3e43b6802310ce)))) (q (q (q (w 0x164c0408c0f15d2 0x6b402883df0042 0x4062ca807502d6 0x138c1cc80c70031) (w 0x9d41f480ab09c2 0x22944af85db1216 0xfd431886370c72 0x31e17287aa8033)) (q (w 0x641b382f10202 0x4cc3f98829104e 0x5ac3908c1d0056 0x27436c828116ca) (w 0xf7c57480f90eda 0x303c0288081011e 0x842c9859500ea 0x289c26385b28203))) (q (q (w 0x52c0a980770192 0x842c9882b0146 0x28e433859502d6 0xc5c243848d0e65) (w 0xcd44de807707b6 0x18c44528273047a 0x40405182f1063e 0x20ac4338b65035a)) (q (w 0x27436c82810046 0x20457480f90eda 0x1d42ca805107be 0x303c04780210b26) (w 0x28e1ab87748047 0xd9c17882f9018d 0xa0413988a50c62 0x264c0d8823d0056))))) (q (q (q (q (w 0x20419b833512b2 0xf9c06f8540818f 0x257c4bf8c1d07ee 0x18c431b89930662) (w 0x20bc1418b9716ca 0x8c64480c7067e 0x204607805100ea 0x23c01085930b2a)) (q (w 0xf141268b568047 0x1461f380a900b6 0x307402883f7105d 0x257c2f485db00de) (w 0x266431886330c6e 0x20a4191828106ca 0xcfc047876b0fe6 0x1dc10a83570e42))) (q (q (w 0x32244ac801502ae 0x219c0108593181e 0x150441740518b2a 0xf9c1db84f50a5e) (w 0x99202dc0210b26 0x2e405984ed07ba 0x20bc1f98827038a 0x25fc60e805b07da)) (q (w 0xd94318863712be 0xcc41ab833f0046 0x1b6401f8867181e 0x164c4ac807700a2) (w 0x20ba028c5950042 0x116440a405b8506 0xf940d58383070e 0x307464e841f016e)))) (q (q (q (w 0xedc1bd83d3079e 0x150429784f51982 0x1440b883550046 0x18dc4bf863112be) (w 0x23c02d8365105e 0xcc44338c0f067e 0x842c9882d0b2a 0x1d61f9882680df)) (q (w 0xf4460e8c9d0a9e 0x20ac27a8cc106f6 0x2a604780210b26 0x283460e89db00e9) (w 0x2efc01085931056 0x2a429785370b52 0x25fc417882d00de 0xcfc1b280510c6e))) (q (q (w 0x1654607833100b6 0x842c9808f00ee 0xffc417405190ce 0x96c2ea80ac80df) (w 0x150c1ce88d1187a 0x1384212882f0a82 0x176c485806f09c6 0xd9431b863912fe)) (q (w 0x2c5c41386bb0db2 0x16c028813315d2 0x20a45f48959002a 0xcfc011808f0fe6) (w 0x842c983570e42 0x8544338595181e 0x2ba40dc405180ee 0x6e45ad898a80df))))))) (q (q (q (q (q (q (w 0xa0c11e84330b26 0xf7c028833d105e 0x8c04780210b26 0x1462ca8c0f067e) (w 0x112441985491381 0x10441c3845b08ce 0x164c40a882d183a 0x104c17088eb0042)) (q (w 0x8c0dc80f3019e 0x18c443b8937065e 0x16c19f8c8906ca 0x842c9808f00a2) (w 0x61202dc595181e 0x1bc57a81b90226 0x164c028832f00b6 0x1462ca80230042))) (q (q (w 0x30b202dc2471449 0xa0404583f50726 0x303c58b8827183a 0x1aec36c808f15d2) (w 0x8c57a805b0eda 0x165402880210b26 0x144410088ba80eb 0x2a6189858905da)) (q (w 0x32741788019063d 0x118440a84d9183a 0x1d422d80a91066 0x1c8409987f31052) (w 0x2c5c413806f02d6 0x2ba40db8c0f0502 0x1db435d86d9011e 0x8c57a805100b6)))) (q (q (q (w 0x1d601085930b2a 0x9c23084571029 0x116c60681511066 0x2cec4d388328153) (w 0x1c4c33c852f0c76 0x20bc054828109ae 0x1eac155851b058a 0x209c433833500ea)) (q (w 0x23c5748c0f162e 0x16c3b686bb0db2 0x16540118af500a2 0x205203ac0210b26) (w 0x107c419845108c2 0x5442b6856b004e 0x2b32013c45b05aa 0x209c01380c901d6))) (q (q (w 0x32401785b2804f 0x9c10f804102a2 0x116c010859310ce 0xc7c5ed882e804f) (w 0x842c9886705e2 0x9ca017c08f0502 0x18c445280a9993a 0x138c1fe8c3c815b)) (q (w 0x39c30b890b09be 0xbcc1a385c7105a 0x2b41b383650512 0xa043b587f31052) (w 0xbc01340ad8db2 0x5ac3908323015a 0x2ba46078b17104e 0x1db435d86d9011e))))) (q (q (q (q (w 0xccc122823d15ea 0x14402d806f00ea 0x842c980230b2a 0xc3c1858010804f) (w 0xccc01387ab05d2 0x1bc5748075048a 0x16c01180210b26 0x29aa011c59500a2)) (q (w 0x20ac2ca824516c6 0x2562013c0210b26 0xbe19b82e5041e 0x22b4037c20f15c5) (w 0x2d6c013802f0666 0x14402d80210b26 0x1bc3b640278b2a 0x842c9802716f2))) (q (q (w 0xbe2ca805100b6 0x13d466083d10cad 0xbc008806f8a72 0x219c01383350532) (w 0x14402d80210b26 0x2b5c51940278b2a 0x20bc607898905f2 0x16540478335052a)) (q (w 0x1eac0118c8900a2 0xbe0108593004e 0x303c5198611030d 0x23c4168209105e) (w 0x9c3d580231912 0x842c9802f047a 0x303c6148c1c8047 0x23c028802305e2)))) (q (q (q (w 0x842c9882f10ce 0x2cc411e80a8804f 0x15042978aa909ea 0xa0c41583ed150e) (w 0x18c44528027104e 0x20bc46d863712fe 0x1654433805100b6 0x23c60780210b26)) (q (w 0xfa2017c02305e2 0x327c1fb8af90a0e 0x292c0e286d9193a 0x1d6417882b105a) (w 0x1ac2978b351059 0xbc03a406b9066 0x1ac318895f114a 0xbc446d863712fe))) (q (q (w 0x20bc1418027104e 0x144011808f181e 0x307443380210b26 0x9e02286768047) (w 0x26da017c0450555 0x10d4566404581f6 0x544482814b039a 0x20bc14880451912)) (q (w 0x842c988670b66 0x303c0118b39011e 0x314c1458c1c80a3 0x25d40e688fb104e) (w 0x32240a8814b08b6 0x23c4178291008a 0x2ce401085930f56 0x8c40288c0f0046)))))) (q (q (q (q (q (w 0xa74065825d0466 0x20ac14a802f1122 0x9c01085930f56 0x38c033402f8b2a) (w 0x303c0118b39011e 0x2e942ca802f04f2 0x9e2ca8027048a 0x23c04b898912b9)) (q (w 0x842c987ab1672 0x9c19f82790046 0x1b62013cc1d181e 0x23ec0218c5317e6) (w 0xf02017c3170476 0x195c13784f500c2 0x2ba021c2450a72 0xc5459d856b0a6e))) (q (q (w 0x1dc021821e808b 0x20bc03e8c89008a 0x8240118b39004e 0x20ac3d58c0f011e) (w 0x165443380210b26 0x25c44189328087 0xb7c2a58c1d0412 0xc5c47d881518a6)) (q (w 0xa0c03e8c890086 0x303c0118b39105e 0x164c3d5808f0412 0xbe416e40438042) (w 0x69a028c0fb008b 0x152c285868b119e 0x115a030c20905be 0x3cc62980678906)))) (q (q (q (w 0x322460e809700c2 0x2ce4021851100a2 0x23c1048c0f0046 0x10e01085930f56) (w 0x314c07d80671911 0x1eac0118b3901e6 0x3072028c0210b26 0x8c59c808f1812)) (q (w 0x1440218629128e 0x23c46d882e8087 0x18c40108593181e 0x23c10482dd1246) (w 0x164c3d58c0f05f6 0x144c41740518042 0x11a41e38c1880c3 0x2e4c0f88a8308da))) (q (q (w 0x209c41782831442 0x1dac3f988290576 0x18410482fb01e6 0x14462980fb1912) (w 0x2ce404780431066 0x164c3d58c0f0046 0x842c9882d0042 0xcfc071895c8087)) (q (w 0x2ce404782090506 0x1eac607882f0046 0x1ab2028c0210b26 0x19e4198b7305f6) (w 0x19c017868b0d51 0xe4404b80330682 0x20a443381f5183a 0xe0c013876b0fe6))))) (q (q (q (q (w 0x1f464482830086 0x8c59c808f0412 0x1443d58c0f105e 0x9e0108593105a) (w 0x4600882451621 0xbec4b688930d15 0x82414180430706 0x1eac607882f011e)) (q (w 0x23ea017c0210b26 0x4401383170a3e 0x219c2ca8483181a 0x23c104807d1912) (w 0x303c41780231672 0x20b401788330f56 0x3072008c0210b26 0x8240088c531742))) (q (q (w 0x20bc14187ab105a 0x23c60780210b26 0x10fa008c0231672 0x20bc60e8387012e) (w 0x120c4138815105a 0x842c9845b091e 0x9e0118b39011e 0xd04017c6a70a85)) (q (w 0x3074141809707e6 0x20a4413882f0087 0x842c9876b0fe6 0x303c0118b39011e) (w 0xc4c01385890a22 0x26436c40518022 0xa0c1a086a715f2 0x1dac3f988291056)))) (q (q (w 0x30742c48511012e 0xc4c0138051011e 0x8c59c8c0f0022 0x20bc43380210b26) (w 0x3072013c0210b26 0x21c1a086a715f2 0x26441686d90a26 0x1dac3f988291056)) (w 0x9c41980231672 0x164c417828310ce 0x1460478c0f0042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073959),(8,1982646),(9,136351723864161),(11,14362787926),(12,436939176444021644564850537494545839562766),(13,7627097208897392872371151748735037),(14,1139540460647653546),(15,827042477460455760500823244872),(16,1982578),(17,1982623),(18,16309264599),(19,16712089753),(23,1945617168411000880),(30,136904768463029),(33,40211439042300672689913156133603000351),(34,11437274089914821189654),(35,4624926719690226215583152151314572),(36,963870386419859479),(38,1585329197751697425),(39,4464404830053416173606),(40,16242188441),(43,55497297287835200326191574136708972610),(45,103366643671179),(46,34155069282441685553725471),(48,66527500755034),(52,1094478076094898315),(55,9335142475222805201034),(56,31131869222130632009891854),(57,455997149047937053395895111328681188007950),(60,121510397894811),(62,34154552728566677006180377),(71,46),(72,9297807599670978273295),(74,31132754692872166214721561),(76,1139536065151049873),(80,10604380303),(81,1139513522008613021),(94,8265136759850902552728),(96,118209782136979),(98,155185875094005305429377127046689518272535),(102,64684246675837116960096270),(107,56523849616816649693028366),(109,1139544310817661106),(112,64684246675850311099629582),(114,1657424728094998582),(116,123314123386405015691821122),(118,1121529912039489715),(122,251839361039996675145637079108925257883662),(131,1139547611231297705),(140,968367938397724810),(142,1139513520800653469),(149,2398328957551734112270),(151,963870386017198219),(152,113648177448552962854420534),(154,1288072926217814033),(155,5030567475054383056072375521239054),(158,842259452384034928),(159,833266547921461360),(160,6973549339143292837902),(161,4464503917490280275982),(162,2398346976348290105366),(166,968374535333167216),(167,100953275899579284265820174),(170,1116994966062047287),(172,102262097829915),(173,85765866643483),(175,9335174031210079281335),(176,711654509138894875),(177,2312420019852856447709170228224006),(179,1825580289944514897476308764278790),(187,65289927304997659861041304),(189,2398324455051618361358),(190,123314123386405014953541657),(191,1094478076094898346),(193,1855545175393804336),(195,11142342363015744405542),(197,34156139337725794375401519),(198,36574175471427285001297968),(201,76473745663674068514472104),(203,544759207414955676838149693580),(204,4169319980767008645151),(206,1139513521471742109),(207,2398346971950243594254),(233,47152571581492864467042329),(239,9150409306712719835270),(240,94018043199622),(241,98416089710726),(242,124804368777350),(244,2535581004225035443403865492676622),(245,2398324453952106733582),(246,7969952821475813163165),(247,86865713946639),(248,4169256925423617753102),(253,5313130711024602046502),(255,23757471843),(258,36574175471417937340334128),(261,827009236169709322316370542671),(264,12215189671),(265,10588940058398791647246),(269,5829522441051656372246),(274,18777373921610477701906416211834716191),(277,85768417288256),(278,1139547611231355047),(287,1089989317391171718),(288,1342104577746755594),(296,36574175471421785630957593),(297,25942769225122153660684405521167855167062856146970),(298,1121521666105204940),(318,1771099123350428106766),(323,23878351220449002249248790),(327,1139534414742790297),(328,1450128),(329,136903694032953),(331,11289920815357093109778),(338,279801047644856420970621222932),(349,1013428126947156118),(350,1121521666105114777),(351,4169432578454677028881),(353,34155069282441684479819793),(357,534854175943384603354314457224),(361,968361341193633816),(373,9150427321111833264248),(398,136351858475160),(399,1441187618644942865),(406,1139547611231699126),(416,8782530966338704686193726175043598),(418,123617277192009961460531234),(422,2515266397298923014271456770277404),(438,188022327369750),(441,14942313105852063088706),(450,436896997912944662),(452,2028466291749552967052931537059858),(453,297137347494716231541116469282),(454,12027736550504451858438),(457,130872972157190267312922638),(459,891425031574052344718489354278),(463,1585329197751697487),(468,13355786374),(478,1486237360156401674),(479,2064486),(484,138550679658550),(495,102816283877515),(496,1445717609303179343),(501,12322780866295170981919),(508,124528694463666546408955960),(522,842273745699758214),(528,125359158403281),(532,4612122915974116999197),(534,14361878592),(537,2398346971951317467174),(546,12618117929806504124441),(550,14564352151),(551,968361341327909006),(554,307044495029234019142147137554),(562,2515308503280075497729613917339700),(571,1026940026482163865),(587,9150688561780017922200),(592,1013412731167154326),(593,76171477315281164759916679),(603,138553498763357),(604,123315045737123898500644930),(605,100617260548239),(610,1860102650487037974),(616,15680277460337350688838),(618,1094477526070108243),(619,1585329197751664657),(622,824258249557745814),(633,6973427756248078737435),(635,1139544861445988557),(638,206716307021912),(640,16711983320),(641,711647911263723535),(644,7261706826296608980219839304622159),(656,15638003880),(665,819738700904136727),(666,500916249596007452038377671161135122415682),(671,1445717610041507888),(675,136351656902713),(681,1585333595798208599),(682,12322934001327489499150),(687,9335079445721628532881),(690,968376734893449369),(691,75264598415574913496293576),(692,139104932790485),(696,9664471121),(697,1139534415279677597),(699,124523824041332732282282032),(706,626472924513693461712236642456),(707,1121529912375025817),(712,1523837),(714,1982650),(716,4169432579004432842799),(719,4612231005115496538168),(722,136351656296505),(725,13577312604387119996945),(732,1139513522008703133),(733,4464580488031405129753),(734,14647012050793696149510),(735,14315123789751604543522),(736,2312442300355490579888528234397714),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(743,3547439),(745,3285257),(749,3481873),(753,3449113),(754,3547417),(755,1734183115005848895502),(756,3416349),(758,3383583),(763,3579064711049407315990),(764,14647165183078376472610),(765,8966081488009433268358),(766,13097638680886774136866),(767,3187015),(770,1121530462131069129),(771,3186987),(775,100062068351030),(778,3481903),(780,34155991687194967395319822),(785,1022419930287661190),(786,16624574905800796888285198),(789,3547447),(790,9150548930945954291766),(791,80273610948710),(797,3547457),(798,3219821),(800,8412728725739174199456),(801,4949509608749678336014362480140310),(803,3252579),(805,3187019),(807,819741997224288271),(809,1099011914909532372),(810,2914918868503522131982),(811,139102986395821),(813,1008885488952279121),(815,4169432588351825379376),(817,3514711),(819,3383643),(829,3252585),(830,80273610948720),(833,15938405764483546472462),(834,2941263),(838,8264843986837359870045),(839,67706561197859790861746223),(840,106397794988027802357981198),(843,4169432579004432842769),(848,13208413754460270772294),(857,123160135016604),(858,1368201),(861,87421443252359),(863,9298001285247925452954),(869,1094477526137757864),(886,684627416971264024),(904,282270278373146871828672757766),(921,76473708765682324488224968),(931,708176662587380121594640662619),(937,10551893424772149927961),(940,450658537199416747288189943862),(944,80273610948672),(946,80273610948686),(950,80273610948698),(951,1008886590141939808),(952,1094498968627724434),(956,1022417731398590602),(960,1135006073687965820),(965,1121520014622720153),(972,11437801047360073637938),(974,968361891486376071),(993,8265105217604838694970),(1000,684613669787197518),(1028,98967590600782),(1075,2064626),(1077,1639378441399271468),(1079,12322934001327489499206),(1080,1094493471136538771),(1083,3383655),(1084,2941249),(1090,1117015860474355808),(1091,1117015863091576921),(1092,5608355196092069716057),(1093,175934544551992),(1094,1117015863091658841),(1095,86867928817694),(1096,103366643605651),(1098,2941215),(1100,3449209),(1101,3088705),(1102,1445722008624889912),(1105,11843165506083527901201),(1106,3383599),(1107,13577312604388730871887),(1108,1288077325875011598),(1109,36574175471427284195803161),(1112,34155733486838173420216342),(1113,16644522104),(1114,12483543070),(1115,3023183),(1118,36573843430029008950460454),(1119,235851754438736),(1120,1523824),(1121,1523814),(1123,1139547611231617208),(1125,4464634531777360625712),(1127,3547423),(1128,37480722217142522764345388),(1129,307042076661049923723839471650),(1130,11142297321521979711530),(1131,1094477526137757846),(1132,10552384389707555135502),(1133,1441214007528063023),(1134,85769423954013),(1136,15033909344),(1137,917563),(1139,8412683683694915035271),(1140,1094477525801844870),(1142,11437526296992653131814),(1143,76171477315281164759933111),(1144,118211527385238),(1145,4464634540573453680696),(1147,1288059732078305294),(1149,1121523864993988761),(1150,1139547611231568050),(1151,2398346971950243561486),(1156,8302003194510626160776),(1157,3514721),(1158,1013430876934234265),(1160,3481935),(1161,3514703),(1164,2398324453952576544793),(1165,707150362641645626),(1166,1134987379708313724),(1167,1139536065151606984),(1168,34155733486843122430730269),(1169,3383607),(1170,4464634531777360658488),(1171,11843201539279130247199),(1172,2398324453952576495638),(1173,1292563332980850710),(1175,16980418780),(1176,3449175),(1177,108202661326189092844003375),(1178,3247018808627060531226),(1179,3383639),(1180,842260551895662704),(1181,10588822942266880737311),(1182,972895731106586825),(1183,819735405792378934),(1185,9150593984536427307062),(1187,3514655),(1188,1117015865104793657),(1189,133606032556210),(1190,14315123807345938333762),(1191,16980418748),(1192,1013397337601589383),(1193,1589797059895279630),(1194,3579082729848245289008),(1195,824241204979908742),(1197,5132066197314019215469570044534936),(1198,2398346971951317434382),(1199,3383631),(1200,34155733468823776722804767),(1201,9335151509363786260680),(1202,1139547611231748312),(1203,2744607),(1204,3247018808625449869326),(1206,13208413754460270542886),(1207,2398328957551734079502),(1208,1094478076094898330),(1211,1771099121151404851214),(1212,11275657350),(1213,118211594018951),(1214,842260551761551505),(1215,3481969),(1216,1914091971019407408),(1217,1121529911972421813),(1218,11142545068429752524842),(1221,100061598310439),(1222,102816753819802),(1224,86871082655759),(1226,108202698242195238399959087),(1229,136349642858551),(1231,13872496542762075086873),(1232,13208332681418425950255),(1235,11806461178466844139537),(1237,1508768004556062768),(1238,1134975278972657679),(1241,711635265403674654),(1242,123708816728209),(1243,34154552728568326877552662),(1244,2398346976349900914710),(1246,102816753819818),(1247,1693488158186602552),(1249,8264825944947636494359),(1250,9664208945),(1251,9664077871),(1253,6715326446758995025942),(1254,118211594076303),(1255,118211594076294),(1256,3449191),(1259,1026944424662982860),(1260,1013430876397363357),(1261,1121521666642092236),(1262,136351858401432),(1263,7932942212247137140871),(1264,13872496542762007986201),(1265,136905573990600),(1267,100617260548230),(1268,824246703410536582),(1269,1585333595798167632),(1270,100616656593031),(1272,720663361889640587),(1273,1042418959786412277015595376678),(1274,1094477526070509718),(1276,1094477526070542490),(1278,139104060383445),(1279,118761685377159),(1280,1013397337668722827),(1283,1013412731167121555),(1284,1585320401323089945),(1286,136905573990569),(1291,1094498968359362743),(1292,8965959893568810270854),(1293,2066283061724846407694),(1294,1441220604597829661),(1295,1445722007819452472),(1296,36574175471422335386845231),(1297,3579064714900986707990),(1299,1026944424662892697),(1301,3579064711049407315982),(1305,11806425149669825175577),(1306,4169432588352093814832),(1308,1094475876803010707),(1309,1585335794821455960),(1310,3209985700644520189978),(1311,101167352135857),(1312,1094477526070411403),(1313,1585333595798102089),(1316,13577348635934461657136),(1317,9335174022963675136160),(1319,824246703410585742),(1320,931005871208383140415272714336),(1322,100063074705447),(1325,819690869598052391),(1326,16912924726),(1327,118761685926088),(1329,1139547611231781084),(1330,9187577552375861928136),(1331,1121520017039089872),(1333,101167352135848),(1334,247605539200120032794440384522),(1335,1288077325875011610),(1336,968372336846889098),(1337,2398346975798534291481),(1338,130307229155533),(1339,12483739702),(1340,4464548965583463874585),(1341,1139544860908806301),(1344,87971601694743),(1345,4169432579004432842800),(1347,14027415690),(1349,1139536064882999453),(1353,102266796220470),(1354,1139544311555875029),(1355,972895730301067417),(1357,194076217974844),(1359,1441220608087564344),(1360,31132238202052500923998222),(1362,1026944424931295389),(1365,8965959893569615552647),(1366,119311374639250),(1368,1094478076094660755),(1369,16912728094),(1371,1288079523287638030),(1372,279803768724178326555627741209),(1378,11142297321521979711502),(1379,968376734960574611),(1380,1026944420635943057),(1382,9335151502765642449052),(1384,11031603344631304355874),(1385,1121514516997619865),(1387,1445686270402904102),(1391,6973639411135840378894),(1394,1008906378531954727),(1397,2064448),(1398,15033409632),(1399,16913268832),(1401,2064462),(1402,842260551761551502),(1403,12322888959833724805134),(1404,13577312602188029493265),(1405,2064496),(1407,4464634536726975152184),(1408,1024064),(1409,842260551895662656),(1410,111225640025575109828288529),(1412,31133086873890275574669337),(1413,12617969311018801094687),(1417,121510397894802),(1418,8264857502583775559738),(1419,1013397337601654926),(1420,8412683683695116361863),(1421,11807033199947460124720),(1422,1008925627905581208),(1423,1094492917018550406),(1424,7932924198398517723281),(1428,1139547611231781052),(1429,435806883542358030672054009992),(1430,1139513522210095274),(1432,1026944424327389329),(1433,9335115476167445512380),(1434,13577348635934797389872),(1436,16241639454),(1439,9187505488733570433170),(1440,255041945181199821217651351566),(1442,9150404799260976144438),(1443,1117015867252736089),(1444,963853889651286094),(1445,5829855740962542395422),(1447,123709823844433),(1448,7932942225441410891910),(1449,1135043453861634153),(1450,819734300173066256),(1454,968375087236792473),(1456,124806650757288),(1457,8412557571359201657000),(1460,13872496542763753201720),(1461,1094477526137757831),(1462,68915671629080378624761991),(1464,1094498966681591986),(1469,968376736571383955),(1470,13208413754460270772262),(1471,1121521114201645228),(1472,1139513522210095258),(1473,1026919682631098536),(1474,100060793004071),(1475,1139547611231748280),(1478,1116992771199459367),(1479,100949106358957323512569887),(1480,11437373169657520111647),(1481,36574175493948579860906031),(1482,1094478076094898349),(1483,1441214007528095791),(1484,3210026233041032364057),(1487,1008859096243494927),(1488,2914801762269296582678),(1489,2398328957001978265617),(1493,14362820694),(1501,1121530462734844057),(1502,8412728726285708402833),(1504,13577312602188029632529),(1505,8412728726289198088337),(1506,9187505493131415257245),(1509,1139547611231649980),(1510,36574175471427284128694297),(1511,122406174417886809864421391),(1512,1139544311153205436),(1516,139104060121269),(1519,76473745663674069051441309),(1520,9187505493132220924064),(1521,11142189240628413808657),(1522,1441218405574606903),(1523,16913465464),(1524,1982589),(1525,1135043453593067613),(1527,16912613392),(1529,1771099121151404851217),(1534,1116946039942357079),(1535,3210026235790281293849),(1538,16912678936),(1539,138554706690072),(1540,1288072927291629590),(1543,1982528),(1545,702640713217318928),(1550,1982542),(1553,2914878330610391531537),(1554,9150404794861318774800),(1555,96723215973965195295293487),(1559,34156139337732942140547119),(1561,11807051200046479900719),(1563,85769423413275),(1564,34155733486838174628380719),(1568,130576975463107039395962894),(1570,1139544308938367149),(1572,2064570),(1573,12483428368),(1574,1523776),(1578,26296534905579585715617823),(1584,8707655931444491026493),(1585,1876154),(1587,1139547611231264925),(1596,8966135550998989988018),(1597,1396214294466838550),(1600,3579078221848289452046),(1601,837756396002205711),(1603,12483493912),(1604,16241590296),(1606,61578490273863),(1607,1116976276981882958),(1610,9298275989428407902297),(1613,1585403418477600860),(1614,79170877382671),(1615,1360166258343272486),(1617,9150593986187239162008),(1620,1523790),(1621,74961665925842512922214550),(1623,13356040359),(1627,963853890657984601),(1628,824246703410520199),(1629,1116971880478531599),(1631,8560262142083443261511),(1634,100949475365900790123339790),(1635,188030850195478),(1636,1117015867252408409),(1638,36574175471422335386771481),(1640,1094477526070378630),(1641,1094477526070452363),(1643,1094477526070386835),(1644,968376736503980166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209c41685130085 0x1dac3f9882900a2 0x9c41980231672 0x303c0108593105e) (w 0xae45364027811e 0x23fc4b782190496 0x5d2021c27d12ee 0x12c19c834d02f2)) (q (w 0x86419f824b0572 0x23fc4b78043047a 0x10e191827d12ee 0x14610780f505d9) (w 0x1445b1824500dd 0x20ac19188670eda 0x35c150804301e6 0x23c6078283012e))) (q (q (w 0x16545f488290ed6 0x9c64480231672 0x14600880210b26 0x20540288007047d) (w 0xa8402180f301fa 0x20a45f4809701ae 0x4401085930ed6 0x2ce40138c890b2a)) (q (w 0x23c60782830046 0x842c9882f183a 0x2612010c2a30023 0x72c5f04023938e) (w 0x20ea013caa5136a 0xa0c3f64043996e 0x259c1f5405190c6 0x25c3a440679812)))) (q (q (q (w 0x15c432d883a80d7 0x1d614d84dc80df 0x2c8203bc5011785 0xfdc1f440a9838a) (w 0x8a44c68b82815b 0x2ce0818446815f 0xc6019803113e9 0x252a05bc02b1555)) (q (w 0x27e412f80af16c2 0x2be16482290546 0x2e60bf889103c1 0xba417780af12e1) (w 0x335c66840af8546 0x311457940c78012 0x8a429589bd16c2 0x32615182ef05d2))) (q (q (w 0x128c2c084570ee1 0x2c01880c706aa 0x8a42ab82cd0a0a 0x2e5415182ef05d2) (w 0x141417782290016 0xa8c1748557059a 0x33e1aa8af28197 0x32606480cb19a1)) (q (w 0x32e4fc8cd303c1 0x49c06581730bf5 0x32406382a30246 0x3cc10d808e8197) (w 0x3240ab80cb067e 0x111206fc0c71432 0x119c49b892509aa 0xc441b088110c62))))) (q (q (q (q (w 0x1cf437c88010506 0xbc440687d91012 0x4a41648b6b011e 0x32c06f8b6b022e) (w 0x32e064833f019e 0x5fc151852b18f1 0xc842958b70819f 0x2e409480ce81bf)) (q (w 0x32606480cb00d2 0x2ea065c89d11b5 0x25c06b40cf83a2 0x39e56b88da81c7) (w 0xb9a075c0970681 0xbec10240f58042 0x3f61788a8281f3 0x406107831101e9))) (q (q (w 0x336205cc0690171 0xdf427b414b8012 0x54e004841482a3 0x2cca0b4c3751631) (w 0xddc2b34179929e 0x65600489e8830b 0x7b2023c1f7008d 0x22c00c41ab86ee)) (q (w 0x6b62ba80128033 0x6120b4c37902d1 0x484060418586fe 0x6ae1bd81aa8183) (w 0x67e0438281033d 0xadc21580bf08a9 0xbfc4cf813905b6 0x18ac2f284670206)))) (q (q (q (w 0x6c649b86b10cca 0x2d820f6c46115fd 0x69a0fbc35506a2 0x26cc39a41fd8426) (w 0x12d42598372840b 0x84e04586de841b 0x85637e80fb0f55 0x85e37983090fa5)) (q (w 0x1cf440181650f81 0x106c153855a82cb 0x20fc4428a508433 0x8143a7421b9076) (w 0x5560aa87a0840b 0x1ed43f382fb10c1 0x1d245b4874e843f 0x8c618488aa8443))) (q (q (w 0x1fac37a8bcd0fcd 0x8ce3ef87d90fca 0x8de5e5826b14c5 0x8fe1f385550cb5) (w 0x3332121cb9f0e85 0x203437c8811191e 0x12bc409424d9016 0x1d2c04b880c84af)) (q (w 0x8241e4898a84b7 0x95c401425d877e 0xbec49183f884af 0x1a144b6425f91da) (w 0x3234406426587d2 0x9b654987ba84cf 0x9be0fa85210079 0x31344f1845b1241)))))) (q (q (q (q (q (w 0x165c41788270e42 0x318c48f8a8b0952 0x137a144c0110ac2 0x148422d8b871536) (w 0x15840f98c4d13c6 0xa243e3835b0022 0x2a2c254833f04de 0x15a2144cc63123e)) (q (w 0x247c1448acd086a 0x442b08c631516 0xc34291832c8513 0xa2e50681930022) (w 0x1acc29c89db118e 0xde41ba80110ac2 0x40c38242998512 0x4414c8b288537))) (q (q (w 0xde41458bde8533 0xa6429c85610512 0x194a145c0111652 0x2ca4145847f0a46) (w 0xa241bb80110ac2 0x313408186428517 0x64c1888c8714ee 0xbc419f80110ac2)) (q (w 0x134a14cc5ad17b2 0x11fc5d5829906b2 0xdd422d84910916 0xa2c144837906ee) (w 0x32a42848baa8533 0x18c443b8011004a 0x144462688c306c6 0x1584178829912ca)))) (q (q (q (w 0xcfc14483770022 0xebc463428b8516 0xa241458b870533 0xfcc3ec42898022) (w 0xa24624428b8fce 0x35406988fc8513 0x18c426288fc81a7 0x40c5ff8363052a)) (q (w 0xc446438a77189a 0x116c5e5833f05e2 0x283412a8bab057a 0x442b08a630a6e) (w 0xa766248289125e 0x276c14e852312b5 0x24bc50682bd04aa 0x312453185370ac2))) (q (q (w 0x9ba14ec2890022 0x64c164803d0532 0x8dc5e5892f053a 0xf600882891892) (w 0x215a137c4d10cc1 0x2042144c80d1682 0x15041f9880b166a 0xa7601e88b28533)) (q (w 0x137c27183f10971 0x1ba4184874e8543 0xba45ae81270553 0xe6c12942ab85e2) (w 0x2f14201802684a7 0xa7e14f8010804f 0x19044eb81ab1661 0xc4c5dd41ab936a))))) (q (q (q (q (w 0x144c4d58af6855b 0x22c1428b40855f 0x1f9452487ea8567 0x2ca400842c58fce) (w 0xb4659886c2858f 0x1b443ec83f70589 0xdc65f42c58fce 0x2f0405580ad0a22)) (q (w 0xfdc4bf85db1222 0x194c00842d5851a 0xb862ac801085b7 0x5860ae81610e2d) (w 0x1f12172c17f0021 0x28320adc15b02c2 0x119c58441618ac2 0xc562a28010860b))) (q (q (w 0xc6e00881610325 0x1502192c3f70b55 0x119c37443278506 0x9840bf432b8e9e) (w 0x94c26f426184d2 0x9a60048b1e84a7 0x58428082c90325 0x2f420c9cbcb118e)) (q (w 0x2a944ec4333899a 0x173c4e38274868f 0x1f9a1a4c2090cb2 0xe1c0538349015a) (w 0x14dc53143498da2 0x186428987eb167e 0x1f9c4e3820907ee 0x163c05b87ed0f46)))) (q (q (q (w 0x1f943f18081189a 0x23c3ee80090fb2 0x115c012809d0da2 0xd2e4bd802d0052) (w 0xd363d189f51899 0x23c1a587db0692 0xa4040809d0fb2 0x9021a4c02b0fca)) (q (w 0x16fc2e086070006 0x9d4158821d0492 0x172430a82df05ba 0xd2e0d485f10be6) (w 0xb740d482b102c5 0x184c30b85c9128e 0x1c6104827700e2 0x8f40ab84f30671))) (q (q (w 0x824038834b02c7 0x163c05b87a30212 0x15140408c4d0b2e 0x543af87d70fc2) (w 0x1f6c3ee83490e72 0x6a21a5c08f0fca 0x163c4a3807102c6 0xb743148c4d0b2e)) (q (w 0x1f5c104899b01f6 0x23c1a686f50fba 0x1f9400a85450102 0x11ec15d83490e72) (w 0xb41a5802908ae 0xd5c57540158056 0xae3ee815d0e32 0x239c038c5470465))))))) (q (q (q (q (q (q (w 0xd2405087e300f6 0x1ee01680150696 0x1ec0cd81c700e1 0x1c640158aeb1796) (w 0x1f7439c815702ba 0x941a480a1002a 0x28aa015c0b70696 0xd2439c80810516)) (q (w 0x1f7c014845708b6 0xac016834b002a 0x8dc0c94015989a 0xae06480108053) (w 0xb614080870681 0x4203dcccd0dfd 0x9e4630408796d6 0x197a050c36706c6))) (q (q (w 0x287c46d40c98506 0x2ba0aec30908ce 0x285c3b880d501a2 0x32bc22b40d58546) (w 0x19e431d8a9e82c7 0x66e1f088da8327 0x71e1f68a6700dd 0xddc23a841714bd)) (q (w 0x9e649e8a5e846f 0x20fa15dc8b715f1 0xd263d686ff0b76 0x6aa0bfc35702fd) (w 0x254c02641ab8396 0xf1c469404d850a 0xbfe17f82dc8697 0xba2059c4670165)))) (q (q (q (w 0x41de434d8626 0x17fc325838d003e 0x12fc29a894d00ae 0x138c2708a4308d2) (w 0x18e44af897f1216 0x61f986310c6e 0x1d8200fc2bb0159 0x301202bc1290242)) (q (w 0x15740a841218a6e 0xaee35b8579180a 0xd9419f85b51809 0x23c14182bb0c76) (w 0x1c0c4eb845b0242 0x9423d870b0a26 0x301a090c7050dea 0x11e409087030e66))) (q (q (w 0x486383847b08e6 0x2b215dc8710021 0x1be41fb808b00e6 0xa0c38086eb0706) (w 0x48438384570dea 0xb4c0b586e70dde 0x2b609082ba80e7 0x6e405689ff0dd9)) (q (w 0x1ce169812100e6 0x7143ce8ac70dd9 0x31ea039c0730d86 0x9d4309833d0b92) (w 0x1bc43828209015b 0x20403280f3024e 0x1bbc14181b50366 0x1cc0b987070dea))))) (q (q (q (q (w 0x1c1419f8aa08577 0xa0c37886f50672 0x196410542d38dea 0x1be41fb82d30726) (w 0xa0c04081af00ca 0x1be20d7c1730dea 0x91c38382d30116 0x1b0c15d81af16a2)) (q (w 0x1cc00381731402 0x321c38381210dde 0x6be012801080e7 0x3cc06d82c305a1) (w 0x1c1c381845302ee 0x13a403986e90dea 0x6bc01485470df2 0x144c38241778242))) (q (q (w 0x2cc4361828d1506 0x1c0c2a38177082e 0x1c1c27483ed0dea 0x4840d780290e16) (w 0x5fc29285b482ef 0x36c59881cf06ae 0x1cc38181770546 0x48427584e9190e)) (q (w 0x1ce6028011035e 0x486044814f0269 0x1e9a0bbc32d0021 0xfa2105c6cd0112) (w 0xacc40242a38cb2 0x20e43d686db1076 0xd2215dc06f0f22 0x2b9441c883b0a26)))) (q (q (q (w 0x270c3d642c3907e 0x135c60984de85a3 0x2e4410e827485a7 0x18542f885c90406) (w 0x22c144421d8be6 0x1ca144c7b50dbe 0x6e2196c04901f6 0x156c0084349939a)) (q (w 0xd6e20584f106b3 0x298a1b0c8fd0021 0xa244064025804a 0xace1fb82b28513) (w 0x42134c2690021 0x9740f843718ac6 0x76c0eb862486e7 0xe241f3437983b2))) (q (q (w 0x2d540458b8486f7 0x84e109880c86fb 0x421c4cb4b0e9d 0x23a4008438d8aae) (w 0xe6e2a680108733 0x421d0c5610021 0x106400843a3882e 0xeb620d8010874f)) (q (w 0x421d7c5510021 0x290400842a7854e 0xef65318010876b 0x421e0c9f50021) (w 0x28e400843c3952a 0xf1e3658010878b 0x420afc15f0021 0x23bc00843cb9562)))))) (q (q (q (q (q (w 0xf3e5c38010879b 0x421e8c9830021 0x2f2c00843d3972a 0xf86463801087b7) (w 0x421f8c7710021 0x3344008422d845a 0x6160c2801087f3 0x4206dc0db0021)) (q (w 0x319c008406980d2 0xff6622801087f7 0x421ffc9f30021 0x41c00840ed81da) (w 0x100e4fc8010820f 0x42202c9710021 0x2bc00840df81be 0x2e605c8010815f))) (q (q (w 0x42063c0c70021 0xc400840b7816e 0x34e06980108063 0x420b0c1610021) (w 0x235c00842198432 0x98613080108813 0x42199c3330021 0x54008417f82fe)) (q (w 0xa60148010802b 0x4211bc2370021 0x9400840d581aa 0x10362c38010804b) (w 0x1b42008c0750021 0xa0c4304075984a 0x104612788d4881f 0x126422583b10069)))) (q (q (q (w 0xb3c07840359956 0x3640a38439031e 0xa9c1e583ad08a6 0x209a06cc11f158e) (w 0x24ac0d440f197fa 0x63e1ba8ca2828f 0x6a604d809d127d 0x2ef2167c7b1068d)) (q (w 0x29ec52e43478396 0x2b241d584970842 0xd1c0d581cb004e 0x226c09843478f62) (w 0xcfc3d1854706c6 0x1ed41a3826d0666 0x9c564862d1662 0xcce3d881ab0396))) (q (q (w 0xccc27684cb14b9 0x132c1e443338396 0x132c4df8a7a868f 0x29dc31a87bb1132) (w 0x151c3c1831f0b1e 0x116c3dc87ab0f46 0x29721d5c3330d9a 0x5ac53b43cb8ae6)) (q (w 0x132416783d9032e 0xf2c1d58a27091a 0x29720cbc1bf0f62 0x276c21083d7077a) (w 0x1ec40df8197178a 0x65c2b983c8832f 0x257c09041978f56 0xf5c2da41218bda))))) (q (q (q (q (w 0x289c1e48357051e 0x29dc3d887ab09d6 0x13aa0dfc7ab068e 0x6fc3d583ab068e) (w 0x244466287b2851f 0x1e9c09a80890be6 0x13ac23d80170092 0x1cd43da828f068e)) (q (w 0x1eac19986cd032e 0x4843184089837e 0xeac58d8137037f 0x72453b8a7b0742) (w 0x82c04487a3051a 0x1e9c1fb81970e6a 0x4de19986cd0f6a 0x1cd41d581bf1635))) (q (q (w 0x1e8c14681c9032e 0x1ed43d383f70112 0x3920dfc3330d9a 0x18c434e83670526) (w 0x1cd40df847b0242 0xfdc3d1828d032e 0xccc36687b50f4e 0x1eac09b83c881cb)) (q (w 0x139427382d48243 0x4d409085f3154a 0x1e9c10580e50092 0x2240e487a30f6a) (w 0x1cd43d883330d9a 0xa045a04089832e 0x204447987d881cb 0xadc2e041218b4a)))) (q (q (q (w 0x4d616c82dd0186 0x1faa09bcb030805 0x3cc19e89cf01da 0x1f6c0fd80ad0a26) (w 0x1e8c3f282b30412 0x19436889c7026e 0x543b08b030136 0x5604087d90f0e)) (q (w 0x1965cb82830a7d 0x902056cb491009 0xfb429e4137849e 0x141427f82da832f) (w 0x6bc49741bf86fe 0x6fc415858f10aa 0x726254839e837f 0x247204cc1bf0131))) (q (q (w 0x10c44f1420b8b1e 0x344226841d06ee 0xa360df838081a3 0x275a147c1bf08ed) (w 0x6fc5324293837e 0xb560df89da859f 0x258a005c1bf0015 0x6fc12a42db837e)) (q (w 0xcce0df842084ab 0xaf21a3c1bf1495 0x6fc59842bd837e 0xe060df8b3e86ff) (w 0x2db21d5c1bf16c5 0x6fc5c143cb837e 0xf660df855e87af 0x3a209c1bf0c81)))))))) (q (q (q (q (q (q (q (w 0x6fc18d400f837e 0x9e0df80268637 0xbfa0d5c1bf0355 0xd141b141bf8206) (w 0xdee1bd83e885ff 0x7e418683cb01e9 0x1ffc2c787f287d3 0x105e2c787fe882b)) (q (w 0x331a20cc5970f7d 0x106e22781c11502 0x10761b783691341 0x1b4c20d8a330ded) (w 0xfac040808b0e76 0x173c489866304ea 0x107434586890c76 0xda43fb87ef0412))) (q (q (w 0x1e243eb828306d6 0x7dc20b441b8ff2 0x105e20d87a50622 0x7cc116862306b9) (w 0x29ac173808703ea 0x14ac1728403082e 0x1e9401087f301aa 0x2e8439d44178836)) (q (w 0xb9c07981270402 0xa0c015802105d2 0x106c3d287d70f12 0x1fd2173c4170ff2) (w 0x1c6c22d847b0852 0xf4c1a984570ffe 0xcc00782e307fa 0xbc420b87d712f2)))) (q (q (q (w 0x1e94173830d0622 0x19c39d400f8836 0x3c17780f3024e 0xda40158789082e) (w 0x106c3d2802106d6 0x1cec0338788801f 0x1e941b58369024e 0xdb2019c0f30836)) (q (w 0xdbc1b487f704de 0x1fbc01987f10ffa 0xce00787f901e6 0x21bc1f28b4f0fe9) (w 0x1a2445e891308b6 0x6bc3fb86a10a26 0x1ff41b7836b06d2 0xbc41e08201001e))) (q (q (w 0x1e94010803305d2 0xb92007c7f90836 0x3c06a81f70a56 0x841748229082a) (w 0x106c3d280330782 0x3e3f984190fde 0xce1f4810107ad 0x1a3a033c37f14cd)) (q (w 0x404005425784ae 0xc8c105891a8203 0x352105c16f02da 0x83c06f426f8a56) (w 0x84137812905de 0x9140f08033010e 0x27b418583d68067 0x78412280870066))))) (q (q (q (q (w 0x3cc5d18aea8067 0xbc41e0808f17de 0x83c11782350162 0x82c00580b7010e) (w 0x6241a783531566 0xcc172817f0302 0x37e0b5816f02da 0x7820b6c2f9050d)) (q (w 0x5be12382450796 0xa0418f81330031 0x1fb442986e503aa 0x3c420872f1026) (w 0x60604e81b882ff 0xbb2035c06b1709 0x2dec123816f029a 0x14a41e1828c8313))) (q (q (w 0xe3c0f0420b8a6e 0x3cc22d826908ae 0x87c09a82dd0afa 0x4d63b988470f6a) (w 0x4d2019c14b0065 0x9dc30988990b92 0x8f412d8025081e 0x9ec13f8a55062a)) (q (w 0x114c1d681e0826b 0xdd4147811902d2 0x1d2c09a89188233 0x29543f38269023e) (w 0x8640a585290f6a 0x1c1c57d808f0646 0x1f9a09ac2470232 0x1c1c406814b82da)))) (q (q (q (w 0x1ed452a81698e96 0x23c0798129024a 0x91c09a81e10232 0x1d2c07d81688253) (w 0x29543da81190e0e 0x185a0b4c247011e 0x27413b806f117e 0x7520b6c83b0102)) (q (w 0x84403f8227008e 0x5b401a81b713be 0x91411e8a5502d2 0x116c08c8377011e) (w 0x116422b83810526 0x91c0f0838f0252 0x91c0198375026a 0x1ed417881888067))) (q (q (w 0x17b43188be506c6 0x23c3a5825b156e 0x1b7a01ac7290fce 0x4940dc809d1846) (w 0xcc401a80d903c2 0x91c11e833f06ae 0x16d43f3880d011e 0x6bc012882f10c2)) (q (w 0x960198afb0416 0x1192019c0f50079 0xd600784ad0956 0xb82023c3e90201) (w 0xeac596409d86e2 0xc2443040d98016 0x55c57d8145045a 0x1f9c03483b5067e)))))) (q (q (q (q (q (w 0x53407982e31182 0x46c38381270e96 0xbc40ab81448203 0x1a407a83b5067e) (w 0x1d2c0a680f31182 0x1a608087e7024e 0x2bec01283fd01b1 0x841e089e7041e)) (q (w 0xd8a034c8c100d2 0x18c4337836504a6 0x32042f785ed0bd2 0x20ec46e825b156e) (w 0x67c38386df0132 0xd5c3948c3714e6 0x1dcc19d808f067e 0xf7c3a5882f108e))) (q (q (w 0x2f92080c00f0fce 0x17e40ff83970686 0x90430586470cf6 0x9d413b827f04f6) (w 0x17b44e886150c62 0x46655b85f10be6 0x1ca40478a5504b6 0x20bc08087e7027a)) (q (w 0xf7c123874b15f6 0x1ed442387730096 0x40642b832300d2 0x1c1c0478a550295) (w 0x3cc08f810f0e96 0x40433e880d04d2 0x40603487b5062a 0x5d2087c0250679)))) (q (q (q (w 0x24003811b8b72 0x20ea08fcafb0202 0xe04149886103a6 0x15f42ae82da8253) (w 0x14dc1de8861031e 0x18d444c812906ea 0x116c38382f906c6 0x271400c8c268253)) (q (w 0x1aec241883b0dbe 0x4a409980411212 0xd441aa800b01de 0x23c3948459067e) (w 0x5ac0928457066a 0x1a43da8847023e 0x43c40681010012 0x2bec3f380db035e))) (q (q (w 0x8342534019801e 0x14b433f840b076e 0x145c27881ff06b2 0x199c43b83ff0a1e) (w 0xcfc5f286310c6a 0x211c0b583350e52 0x29540ab88570f6a 0x46c0078069011e)) (q (w 0xa3429b83bd10c2 0x1f9c00c8383071e 0x2bec41781af01b6 0x43c0808009000e) (w 0x222c02d4019804a 0xfac25281a48083 0x2034020874b04b6 0x24444a386310fce))))) (q (q (q (q (w 0xb6431386291246 0x295410f808f052a 0xe441d28029011e 0x1a43da8afb105e) (w 0x6415381e3035e 0x1ca2020c383062a 0xce43f383570232 0x1d2c19188470ee6)) (q (w 0x3cc1d789ce81df 0x55c19781470b66 0x1ed43a5825b01de 0xa9c0f1804b052a) (w 0x12e0348a5510ae 0x45438382f91371 0x40603487b501e6 0x3b422d825f10c1))) (q (q (w 0x1f9c08089cf08ae 0x2954025805b067e 0x20bc0f18041011e 0x9403487b515f6) (w 0x641538295035e 0x84c4ae4041862a 0xcbc0c087e7138a 0x137a025c08f067e)) (q (w 0x223441d805b91ba 0x271435d879d038a 0x218403487b5009e 0x6743cc86291216) (w 0x23c52a802515f6 0xf6c3f3886100d2 0x29c40478a550096 0xa540d78afb00d2)))) (q (q (q (w 0x10400383150032 0x18a44a388d88083 0x1a4047879904b6 0x21843a58019052a) (w 0x6bc57d87e707b6 0x12e0208315004a 0x115c16c8483043d 0x3cc2f883830b92)) (q (w 0x51c55b86550e0e 0x1ca461b83bb02f6 0xcbc1ab80ef0fce 0x1d2c52a825b0096) (w 0x2bec41788570082 0xa5440680690f6a 0xc540128019011e 0x25f404f8af48033))) (q (q (w 0x3600680091182 0x16a012c9391181 0x1f3a020c83b0086 0x6fa00cc8e30032) (w 0x131c27640438412 0xadc01a404b8826 0x19bc2be84df1476 0x17c42f683951132)) (q (w 0x29bc49a85f7147a 0x1ed4423821f0212 0x3c2de403590c2 0x16007800480b7) (w 0x1712034c00f0b85 0x3c5e7409f801e 0x40600788d081df 0x1c42087c00f02cd))))))) (q (q (q (q (q (q (w 0x3c1a04119801e 0x47e007817c8237 0x3a2092c00f0449 0x3c06240e9801e) (w 0x3ae00780ea818b 0xb2094c00f0541 0x3c000402d801e 0x3e06f84028003)) (q (w 0xcb209ac1a102b5 0x118c584413d8342 0x51e1888780828b 0x1f541e6852b1379) (w 0x23c04b802a8297 0x18c42f6814d834a 0x1e041e9833f06c6 0x8a417887ed0296))) (q (q (w 0x1f5405781570782 0x1aec0bf81b68297 0x2dc0b582f113ba 0x2bc0b8891d011e) (w 0x143a0adc02107be 0x21dc13b84a707c6 0x19bc40985cf0cce 0xb8426f840b0cf2)) (q (w 0xc2c166823d192a 0x23c0ad8781137a 0x1d440b58835096e 0x13c4010885d0296) (w 0xf041148201079a 0x136c3ea80af02ae 0x204c07188628297 0x23c3ea87ed0042)))) (q (q (q (w 0x71404881f082b7 0xac04781b710c6 0x5c4420891d016e 0xf04057814b0402) (w 0x56c3a883df0ef2 0x1fb43ea8021079a 0x12dc270409185e2 0x2c41f681c51082)) (q (w 0x22c4ae40b1816a 0x80405886e50502 0x204c1e0808f0d6a 0x5c448e80b70246) (w 0x100c3f6802107be 0x5343a840b1801e 0x18e42f6890b0162 0x98c0ab83630c62))) (q (q (w 0x9141e98403067e 0x692058c2610fda 0xd8c31885ed135a 0x23c3f683c705e2) (w 0x7cc1a986bf02ae 0x52e19f802103f2 0x51e04882c9028d 0x8f4028c0510865)) (q (w 0x25e40fa835d001e 0x51c07a80870402 0x23c3f6833f0296 0x2e417441478646) (w 0x1e020a5c021010e 0x244186831107a6 0x51e0a3814b0646 0xc3418880b10f01))))) (q (q (q (q (w 0x24617883230122 0xcf411e8051011d 0x80448e833f02e6 0xf1407a80870296) (w 0x840a387510122 0x22c07240518fda 0x20941fa87ed011e 0x24402887ba8123)) (q (w 0x14462440919892 0xe1c231896880a3 0xb3416082e08163 0x2c544f8876e81cb) (w 0x51e3ce8323158e 0xa4a0a6c98b193d 0x14dc1de415b8802 0xb7c14a835a82cf))) (q (q (w 0x23a0b4c2091266 0x314511416d9812 0x29e42d081ec818b 0x9da0bac3090b3e) (w 0x4820bdc1d903ae 0x48640588110a26 0x1a020bec93b1151 0x1bd204fc1ff013e)) (q (w 0x12f4270417f8166 0x47c094418187de 0x60418085c7023f 0x448589ea8253) (w 0x229a000c3f30c72 0x1dca0c4c4f909f6 0x1b920c7c1d7030e 0x9641a540918122)))) (q (q (q (w 0xc1c1af8b350a86 0x65a0cfc5130606 0x116c2d784e90a5e 0x25fc5b4857f0aba) (w 0xd8c31a86371132 0x6c2d941978a26 0x494047401b8b6a 0x5643ad87c90f82)) (q (w 0x1a9a0dfc7c5093e 0x1f040478bc1005a 0x6ac367875b0f92 0xb6461829d0a26) (w 0xa0c5c780eb0cb1 0x1d6c3e487c1011e 0x6fc3e3802d1756 0x4d43e284a502b2))) (q (q (w 0x664047402d9186 0x165c0b2882f026b 0x154a016c1a1005a 0xcfc00d41598cde) (w 0x18c40cf83648037 0x46c09585ed0d4e 0x23c6418283034a 0x1d6c3e481a10f9e)) (q (w 0x18d208dc7cd0fa6 0x66646d816587fe 0x1b72016c02d0235 0x46e41c87050132) (w 0xb465481351181 0x69a016cc4d0b22 0x257c33c88cf029e 0x95401441358cde)))))) (q (q (q (q (q (w 0xf4016414f82ce 0x6ae3e88810805b 0x46204fc1dd013d 0x24c16f82dd0562) (w 0x69c029c0530412 0x24e467862b0346 0x20b44198b7d105d 0x199431580428233)) (q (w 0x22c1428ac48087 0x1c7439486c50e4e 0x3161c380c4834f 0xb5c0aa81990f79) (w 0x55610487d30a26 0x66603786970db5 0x39a0dfc4610189 0x8240aa88d50652))) (q (q (w 0x236c31888a50506 0xbec460808f1186 0x5fa0aac29d189a 0xcfc0cb417f885a) (w 0x1b3c28982be83a7 0x7563e687cf0f82 0x75e1fd840d0635 0x59a0a7c1af029d)) (q (w 0x75e0eb82bd099e 0x552013c1cb004d 0x7040974155807a 0xf640ad804a825f) (w 0x7241de404b838a 0x62c31c852f1216 0x14bc617415b972e 0xcfc1ed82c70952)))) (q (q (q (w 0x1d2c39e815b82b6 0x2720c5c7390e86 0x55453b409d874e 0x20e45a3807a8393) (w 0x44c1c9407b9076 0x2ab458980288397 0x7940f1838c83bb 0x7e60aa826c83c7)) (q (w 0xa8a016c02d1169 0x66c126420b8726 0xbc40b182ec841b 0x3242cc89ed08b6) (w 0xfcc1188513190e 0x313465488c3053a 0xb40e481270026 0x250a0b1c03d011e))) (q (q (w 0x1ecc06281f902b6 0x1e843ab87a70c1e 0x23c18a81550f46 0x1faa0aac1631756) (w 0x1f6414587e5037e 0x3220dfc7bd0ebe 0x118428986bb00de 0x7e6408824d1016)) (q (w 0x1f0c3e685130191 0x1aec65d42118fa6 0x1dea109c461168e 0x84c06280c90a26) (w 0xa0c09183870416 0xfcc10888c307e6 0xc5400981bf03f2 0x5540b18bab011e))))) (q (q (q (q (w 0x2384460803d005a 0x1f3458286ce818b 0x19a064c7d30f82 0x72a033c185035e) (w 0x1b3c35382170116 0x1f4c3e080c903aa 0x271c0e4802d0f9e 0x94464340c9811e)) (q (w 0x23045d588c3053a 0x77c590809b149e 0x31340e28cb9032a 0x31404781c9005a) (w 0x2f041c986a6818b 0xa746258061193a 0x49c65488c30b2e 0x324047802d138e))) (q (q (w 0x327400f402d8392 0xa7462583870a26 0x2eac65488c30b2e 0x23c4e380c9005a) (w 0xf462680c51182 0xd1c242837e803f 0x60408f402d87b2 0x1860d784e8807b)) (q (w 0x7a048c09110b9 0xa7c00f40c58646 0x47e1a8801e8193 0x7a0aac245003d) (w 0xe6400f4163848e 0x5ce0b9801e8303 0x7a0c2c32f003d 0x5c400f416b82d6)))) (q (q (q (w 0x65619a801e82e3 0x7a0dfc339003d 0xcdc00f41c98676 0x7561ab801e8397) (w 0x9020fcc33d003d 0x31414b420b818a 0x86010801e8423 0x7a109c355003d)) (q (w 0x3143ac421786a6 0x896503801e8433 0x7a113c3c1003d 0x195c00f4229878e) (w 0x57e0af801e845b 0x7a117cb03003d 0xf3400f4231958e 0x906172801e846b))) (q (q (w 0x7a07ac0f5003d 0x2e0400f424587a2 0x9461e9801e848f 0x7a087c0c5021d) (w 0x54c00f425387f2 0x9564be801e82a7 0x7a12cc2eb003d 0x159400f425f8c46)) (q (w 0x9a6201801e84c7 0x7a136c3df003d 0x67400f401d803a 0x9be202801e833b) (w 0x7a015c02b003d 0x2bc00f41f783ee 0x2e605c801e815f 0x7a142c0c50b81))))))))) (q (q (q (q (q (q (q (q (w 0x35c00f40a38146 0x6c606281b081af 0x7a071c0e3003d 0x2dc00f40c7818e) (w 0xc6018801e816f 0x7a146c409003d 0x29ec00f426184c2 0x35606a801e851f)) (q (w 0x7a14bc3fd003d 0x21c00f411d823a 0x4de0628136810f 0x7a14ec4a1003d) (w 0x11c00f4015802a 0x37e06f801e808f 0x7a007c00f003d 0x36400f416f82de))) (q (q (w 0x52e0a5801e81b3 0x14a00fc147003d 0x3140494053818a 0x31610980d88127) (w 0x24642080911025 0x2ca0a3c189100d 0xdfc05a40b38362 0x6260648246816b)) (q (w 0xb3a0d8c2390a41 0xdc44f142398c0a 0x5fe0bf87ea848f 0xd8a14fc2ab0e7d) (w 0xbec0be42a1924e 0xa9e3a388328547 0x61c13988d500d5 0x4dc192406b8506)))) (q (q (q (w 0x1a4000860d0236 0x164087897f1086 0x2e141048207020a 0x7c44b7812b0c6e) (w 0x7642cd82fb11b6 0x6047828303d6 0x1661278ad1026d 0x1d7a034c1690891)) (q (w 0x82a087c1d9031e 0x14a40e4411b8c1a 0x1ee03d883e826f 0x9ec13f812905fd) (w 0x18c43378129807a 0x63e00987de82d3 0xe7a019c3130065 0x7663ec87df0456))) (q (q (w 0x288a0dec1bd0239 0x1bd4299828b08c6 0x7ae22087df085a 0x6d20ecc1d90fcd) (w 0x4be04d81b9025e 0x1be200ac0150fcd 0x1a2022cb85008a 0xacc3f3422b870e)) (q (w 0x1e8c3ec87e50da2 0x12541d88b2a84f7 0x84c0fb831b020e 0x47e1d08acd023e) (w 0x47c0ea81370b61 0x78c0c080a5013a 0x2761d08177029e 0x3343d6815b0f69))))) (q (q (q (q (w 0x60403680811436 0x149c29481c9052a 0x16142d8819105e2 0xe840e881d5051e) (w 0x1240bb808f0316 0x1b60a7801703d6 0xef418d86b30179 0x6fc291821303aa)) (q (w 0x53c04e81630312 0x1612036c06d02ee 0x25bc47f82f1067e 0x62c1d08991138e) (w 0xbc42c2409d811e 0x1041b088db030a 0x17b4318866f03ba 0x55c069825f0346))) (q (q (w 0x23c0c583a100da 0x5c0f5809d02ee 0x1bc2036c14f0092 0x286c07087ad028a) (w 0x58422d868f012e 0x16cc17883190952 0x23c0c583a10b0a 0xa5412280170092)) (q (w 0xccc06740a586c2 0x2c74291807f077a 0x7dc18d8107007e 0x914052821303aa) (w 0x5c0f5809d02ee 0x1b4003814f0092 0x53c036800903ba 0x11c0968252800f)))) (q (q (q (w 0x2614b80c7029e 0x91429480790391 0x7dc18c85b10192 0xe841f081610052) (w 0x24003402982ee 0xfe0a882d4800f 0x240a78029000e 0xa6410d40078742)) (q (w 0x18d431b889912fe 0x14bc119828311b6 0x23c2d985b50aba 0x2212004c0190a8e) (w 0x11e14180650532 0x86c06588891195 0x11c29785af0aba 0x2419f81d5054e))) (q (q (w 0x18c42f68283035e 0x18dc4bf86351132 0x151c00c823311b6 0x5f2004c08f000e) (w 0x1d2c12d87b514aa 0x8cc161824d0336 0x2400b8b470a8e 0x1f92004c007011e)) (q (w 0x1ce43d187d9012a 0x1d4c5c2807c808f 0x5442ae822100cb 0x17b422d82930262) (w 0x236c31a88990c62 0x7540e7406d811e 0xe8c297837f0b6a 0x13ac1f68279064e)))))) (q (q (q (q (q (w 0x18dc4bf806d09d2 0x1cc02381af11b6 0x23c00385470012 0x11c37a40098032) (w 0xa1c52d896e808f 0xcac0d58b45012e 0x193c04b804480db 0xa0c318896f1246)) (q (w 0x2954151404591b6 0x11412d88610f6a 0x1d24510874e80f3 0x11c03680790e96) (w 0x2400b80490a8e 0x21a004c007011e 0x1b60c7823305e2 0x1e63a183890335))) (q (q (w 0x4ac11e815704d1 0xac03c809700ba 0x50202ec08f0506 0xaa4146814b012e) (w 0xa0c02e807985e2 0x215a02ec02b011e 0x20ec383881f0162 0x17400c874b04b6)) (q (w 0x176015808f00da 0x13a4147837f039d 0x15ec22d855d09d6 0x55c057407d8afe) (w 0x23c60481a501e6 0x18c05a407f8056 0x15c0fd826900be 0x28fc100816f0d6a)))) (q (q (q (w 0x1f417880f5051a 0x144c03f85f11132 0x1ce43f581ef0fca 0x36c063802b011e) (w 0x1740d780190042 0x1fa02bc009000e 0x17e015808f012e 0x1d243a7851300f9)) (q (w 0x18d42f6889900be 0x1e404788db0c62 0x640d780570506 0x23c015802101b6) (w 0x15e003800900ba 0x1fac0f781430fb5 0x17639c86f5085a 0x1c1c40f830510ad))) (q (q (w 0x8404b80d710c2 0x2882031c08f0056 0x1cfc195874f0552 0x174031874b0e92) (w 0x23c003800900ae 0x1be417c87a6800f 0x15e04b83728013 0x15c37c80650f4d)) (q (w 0x2acc46d86310bda 0x640478007008e 0x23c12e8ba080af 0x85417c83c880bb) (w 0x23c141805d180a 0x1cd202ec0090032 0x174032c6e905f2 0x15e003805715d6))))) (q (q (q (q (w 0x19bc12485c70079 0x8242f689cb0bce 0x23dc17e82f501f6 0x1fb40f787e5008e) (w 0x1f7c3d187d90dea 0xf639c875f0fc2 0x1c14421812910b9 0x25bc1438ae50412)) (q (w 0x17b43378631012e 0x4a43dd405d9812 0x1743d787ad0de2 0x1854318866f02f6) (w 0x25bc60485f30bda 0x248c0b4405d812e 0x282203cc92905ba 0x24c15086790b4e))) (q (q (w 0x1e9c5c2880b1026 0xc5402e88050df2 0x82403c405d811e 0x1d0c39a87490ea2) (w 0x1cc43a286e90e7a 0x1c1202ec08f00ba 0x172404782f90456 0x1eca03cc9d11262)) (q (w 0x1e43d686f1028a 0x1940478c090be2 0x5c024805d0012 0x1c047803d00ae) (w 0xa14001820a807b 0x17242fc82df0c16 0x272c2f885e70492 0x4f417a87530412)))) (q (q (q (w 0x7bc3f2804705fa 0x1f843d187d90dea 0x23c18a87390ebe 0x22450e87148007) (w 0x295414340478f76 0x1142f68631008e 0x4f452e40459812 0x2bcc0478045008f)) (q (w 0x2acc01e8003000e 0x1cc37d4045800e 0x17c452e82f900f2 0x1c023808f1812) (w 0xf400180450012 0xf4001804500ca 0x1f94021817e8007 0x2c0402840098dea))) (q (q (w 0x5a201ec0070006 0x37c39186e70e4a 0xd8c1b3833f04de 0x5ec2f68631143a) (w 0x25c02f85f30c2a 0x3a021c08f0056 0x8041ae8277047a 0x3d40a581f503e6)) (q (w 0x10a022c08f0452 0x17cc30a804505e2 0xac028809700be 0xc01e8ab3011e) (w 0x9c0314043800e 0xc7c61980190dbe 0x18c402282f111b6 0x17c2f985ed0c2a))))))) (q (q (q (q (q (q (w 0x2acc015808f012e 0xc0218007007a 0xbc410080f48007 0x23c14188db04ea) (w 0x17cc2f686150c62 0xac047805f012e 0x9e0a78aea800f 0x7ac00b403d80e2)) (q (w 0xb4575403d807a 0x9c00b827b038a 0x9e01e8003011e 0xb600a822f0369) (w 0x7ec0e282310f3a 0x23c3f282090a26 0x2400b40438fce 0x1f64001808f0086))) (q (q (w 0x9c3f5803d0f46 0x2dfc3bc828c8013 0x84136829702be 0xc01ecaeb004f) (w 0x1b400440438012 0x8040fd40438086 0x49c06082270152 0x1f9428987d9011e)) (q (w 0x11e01e87eb0fce 0x6dc10081c503f5 0x3543bc82270976 0x1f9c3f28513008e) (w 0x843ec808f04da 0x24021803d0fd6 0x24a452e40098006 0x3cc01ec25d180a)))) (q (q (q (w 0x20456f40438506 0x23c0dc81cb03f2 0x2bbc55c8a5c808f 0x1260b584b7180a) (w 0xa0c1a480ed008d 0xc04780090032 0x2404780430092 0x2bcc001814f0032)) (q (w 0x6742694043829e 0x14ac58e89fd077a 0x15e0bb80290a46 0x2404782830079) (w 0x29745a0829a807b 0x6e404082d107e6 0x23c141803d01e6 0xf657d80090006))) (q (q (w 0x17640280ad04ad 0x17401e804915f5 0xc021801700ae 0x1ee201ec08f0012) (w 0xe7444481010822 0xa645418887084a 0xa0c64d83f30336 0x18dc4bf8631114a)) (q (w 0x10e46d86391216 0x20e441f888507fd 0x12604787ad15ca 0x166c02480430499) (w 0x23c00c88db0c6a 0x9345e68bea80af 0x1241df8c051936 0x18d431c890b00ae))))) (q (q (q (q (w 0x23c004801911b6 0x218202bc03d0a8e 0x1c1c02ec2670166 0xc5412680430f6a) (w 0x2182021c08f0586 0x10c106870702ea 0x15c00b8b470586 0x23c004803d0a8e)) (q (w 0x61c1be8272807b 0x14bc543852d047a 0x3b41cd854104da 0x8e413c88a512fe) (w 0x299c0e386310c6e 0x19c0d78a330506 0x24039847b0032 0x10e001808f007a))) (q (q (w 0xa61d0803f0051 0x97460282831731 0x5c014803f95f6 0x23c01e80090086) (w 0x15e0a78a5c8087 0x10c02b802914b9 0x2d842964029807a 0xdc1db801d0476)) (q (w 0xf9c11e85110a5e 0x2f8c57c83250156 0x8045aa83f70116 0x1b7200ec08f0506) (w 0x22c14a819503a6 0x7c4073823d1976 0x2294141801d04e2 0x176c4bf863112be)))) (q (q (q (w 0x8b404788db0c6e 0x204400d8196803b 0x12c148801d1016 0x18dc4bf86351132) (w 0x6e047801911b6 0x464285858f16a5 0x3dc07f8055013e 0xefc494827103e2)) (q (w 0x229443b801b04ba 0x6414188db0c62 0x1cc18a81af011e 0x151c01e80090006) (w 0xe200dc029063a 0x84409d861d0ba6 0x116c15282b5017e 0x178c18a80a707b2))) (q (q (w 0x7604788db0c6a 0xfdc04580dd06f5 0x13f439381390856 0x745aa80a308ce) (w 0x178c0ae89e10a32 0x80c104895f1132 0x2e141038b8d1316 0x18c431a81db052a)) (q (w 0xa0c46d89b71252 0x23c18a810300ba 0x21e44ca401d8b36 0x1c1c382851311b6) (w 0xfc00e86f90e16 0x2400d8017011e 0xa40018547007a 0x18b41f680608037)))))) (q (q (q (q (q (w 0x144c666859908b6 0x1ed43dc86f1011e 0xa42a3801b0f66 0x61a00dc03d0012) (w 0x18c406c88a5047a 0x89c46d8201041e 0xaac060801912ae 0x9b40d0808f024e)) (q (w 0x7601382970042 0x3942948b130b6d 0xc8406c81f7059a 0x89c1748153041e) (w 0x35403d87790026 0x9b414b8027003a 0x840048003011e 0x30e457640298036))) (q (q (w 0xba40b582f1096e 0x23c0938019015e 0xde028802b0042 0x242c020839f15d9) (w 0xbc425b8c330c72 0x23c05782e902d6 0xdc028802b0042 0xc004801b0052)) (q (w 0xe413687788073 0xc014803701aa 0xa600d80210012 0x89c120820f0189) (w 0x77c06a81230a56 0x841368027003a 0x6c0048003018e 0x7c42c78c9c803b)))) (q (q (q (w 0xba4054820105e2 0x49c00c80c1044e 0x327a013c021011e 0x71431888a50b1e) (w 0x80417881b71866 0x89c14e82e90976 0x9b401380d50ef2 0x74028808f0042)) (q (w 0xa400d80090006 0x25842528a2a8007 0x6e045804c8013 0xc6c0fb8539058d) (w 0x76001840d02c2 0x25da013c377048d 0x2b94121883b0506 0x2e12014c7430fbe))) (q (q (w 0xde62a896f012e 0x215c45488951341 0xe63a5825b04ce 0x17ca01ec3b30361) (w 0xfe0b683f31302 0x7fc12482f30bf9 0x8742f38ba1050e 0x211c01c81091152)) (q (w 0x96c3b9880d14aa 0x23c18a874b0fce 0x1a2c2e480688073 0x22a404985f10cca) (w 0x7bc3ec87e5085a 0x1060848315011e 0x167c26f819303d9 0x92c1c5404388c2))))) (q (q (q (q (w 0xde447f827d1682 0x25c1f98385007e 0xfe17982830212 0x17b4491805314dd) (w 0x12e0848315011e 0x169c1a280e909bd 0x12c3188183172e 0x204c4bb80930cf2)) (q (w 0x2e1440588070ec6 0xa0c01b82f7007e 0x42401c80410052 0x5c2ba808f062a) (w 0xa0c4aa8028806f 0x23c01c80410212 0x4943da4029802e 0x1ebc3d187ad0f4e))) (q (q (w 0xb1c19f80290eae 0x59c29b818b0952 0x7422d8483057a 0xa6001808f02ee) (w 0xfcc07581351881 0x1dfc41a8813012e 0x257201fc28310a6 0x4d412e839f0b4e)) (q (w 0x2bcc141809707e6 0xc241808f007e 0x2acc577801915d6 0xfc01b8a5c807f) (w 0x7f2014c0291566 0x2201bc8b1093a 0xdc079845708b6 0x1f6414582650706)))) (q (q (q (w 0x23c3f2820903de 0x2c2c24d85528013 0x118404986650cf2 0x1f7400480170212) (w 0x1e8c3ef87eb0fca 0x26014808f062a 0xde5c68ba11021 0x25c4918b8505b9)) (q (w 0xbec46d896f0c62 0x23c01bc283006e 0x3ac3418124807f 0x20cc408809707e6) (w 0xa0c427877b107e 0x200c04b80008083 0x127c0924001811e 0xa0c0f8812b170a))) (q (q (w 0x236c31b897f028e 0x234077811a809b 0xa641278001009a 0x1244bf810f00d6) (w 0x18c431a8637114a 0xa0c02082fb11b6 0xa401f8105011e 0x3ac01740018012)) (q (w 0x1d5c14187a70c1e 0x1ecc3dc85130f5e 0x23c00480010f5a 0x144c0b240018052) (w 0x1d3c46d82090013 0x1ce439a82050e92 0x604780290002 0x5f424f804b02b1)))))))) (q (q (q (q (q (q (w 0x215c52a8017006a 0x3324417883b043e 0x1d2c00c87b510c2 0xefa017c08f062a) (w 0xbec46d825d0012 0x2974575808f17ce 0x6014802f0002 0xd3456980d106c1)) (q (w 0x1a42004c0210006 0x1c3ef87dd0516 0x2444015808f012e 0x17c2f6866f0be6) (w 0x4fc04381ac800f 0xa600188611076 0x4c28980fd010d 0x1d243a7888f0506))) (q (q (w 0xa400387390e86 0x23c00082970012 0x7cc007835c800f 0x2e4535816f03ea) (w 0xc4c019810d022e 0x260108003069a 0x94410b80a103b1 0x2d84291852b04c2)) (q (w 0xbc4187830b046a 0x1854318866f008a 0x17c04b85f30bda 0x240158003011e) (w 0x600080071566 0x23ea003c01d02ed 0x7c430c82f10a22 0x19c0d78097038e)))) (q (q (q (w 0x2bec141800315e6 0x73403b400f811e 0x5c0848bf317de 0x9c57d8283001e) (w 0xc247800704ba 0x1c5758a5d011e 0x3e0008003091e 0x42404780370071)) (q (w 0x761fb82ae8027 0x9e3f3851303f5 0xc57587d90132 0x1f94104800f0fd6) (w 0xa604787a30002 0xebc19f80e30241 0x29d40a881790aba 0xdc07988f1080e))) (q (q (w 0x6bc274801904f2 0xc04c808f08fa 0xbc0098016805f 0x4e014800f0002) (w 0x2bcc17d809703e1 0x23c00c825d17ce 0x2bcc04b82a2805f 0xbc00b825d17ce)) (q (w 0xa4007808f0026 0xc7c0cf87b48027 0x18c404c8c270d9a 0x17cc2f687bb12fe) (w 0x193c38a8ab70b1e 0x1eac3dc80890f66 0x23c00987570f5e 0xa400780010006))))) (q (q (q (q (w 0xc2478006801f 0x8440f3820a8027 0x1402d861d0c16 0xb7404280830186) (w 0x2294491827511aa 0x1d3c18f804f0c62 0x1b1c1408013040a 0x1cc400080030132)) (q (w 0xc543a482090e72 0x2acc047800f0e6a 0x23fc1624005801e 0x89c019833f01e6) (w 0x9d411e82010482 0x17cc4bf86150046 0xac281800300be 0xab2007c08f138e))) (q (q (w 0x2a0a011c0030742 0x1d3c28982af053e 0x1d2c36383f70046 0x271c00787390e92) (w 0x8400180990a06 0x23c002802b0002 0x9ac0508aea8003 0x2d84130815504a2)) (q (w 0xbc4187830b046a 0x17b430a8631008a 0xc02f80970be6 0x2acc004808f0056) (w 0xa000c0050002 0x4bc33e400583ae 0x2600686bb004a 0xaea006c1c10175)))) (q (q (q (w 0x344e3827b12aa 0xc5c08383cf007a 0x2b34254833f03ee 0x5c0b383d507ba) (w 0x53c22d82bd0912 0x23c002800702ee 0x161d080010006 0xbec3b2868d1871)) (q (w 0x5404d81a904b2 0x6400f844f0366 0x1aec0e0808f022a 0x1e001800104aa) (w 0x86404083f31681 0x4bc0da862f0eca 0x95435d81c1011e 0xfc2006c0170006))) (q (q (w 0x3e0b9818103ca 0x3c097800d0edd 0x1c004802d0506 0x70435d81bd04aa) (w 0x140008003011e 0x1f641048026800f 0x363d187e50fd6 0xae402c83bb047d)) (q (w 0x9cc14c85a50446 0xd9446d810f029a 0x18ec2e7895f12fe 0x19e4337867309f2) (w 0x1bc4e382d30cbe 0x22140cc401f801a 0x12c400d40239292 0x204439688330dc6)))))) (q (q (q (q (w 0xe7c405401b971a 0x18e428984b11216 0xbec46d8a83034e 0x632012c577114a) (w 0x1e9c38a87b30962 0x15dc452814d004a 0x98c00c80230036 0x1bc4e380010006)) (q (w 0x1eca011c08f001a 0x197c64e8513004a 0x271c00d8461003e 0x5c15d800d00de) (w 0x1c04780050046 0xc0dd811c8037 0x5c00d8288803f 0x1c4e3806f0046))) (q (q (w 0x400f8005011e 0x7e408581e0800b 0x1e0c08003008e 0x2600180190011) (w 0x8dc22b83a90595 0x70408a82630906 0x6e00182550d76 0x6c007812f000d)) (q (w 0xa0c00182550d76 0x1aec12a802d0012 0x23c00080030382 0x6e0028aea800f) (w 0x18ec61982f111f5 0x138451a86790a22 0xc0008263011e 0xc13184b715de)))) (q (q (q (w 0x1400389c70002 0x200a00dc01b011e 0x29744168c9d1682 0x6c00b80910b1e) (w 0x1c037808f138e 0xa2400b401b800a 0x271c037801b0032 0x3e200cc08f000e)) (q (w 0xefc5f38a5d07e6 0xb41418aef15e6 0x70435d82550012 0x1404780010006) (w 0x32740f488028037 0xaec144858f01e2 0x1bc01180170122 0x6400d89c7000a))) (q (w 0x228c4d34005811e 0xa045f38af304ba 0x34047401997de 0x1400180130132) (w 0x11f40d784ea801b 0x1b8006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,158),(1,152),(2,1835190),(3,16711598225),(4,100066229624944),(5,98967590600839),(6,16980033600),(7,963857741834764422),(8,100617461899414),(9,139104932864182),(10,87420973473856),(11,14362787926),(12,76171477040516499325247535),(13,15101255840),(14,299615645461887275585453039630),(16,1499315),(22,720663361352679488),(24,13356163207),(33,4612231007314452684856),(39,4464404830053416173606),(40,16912932988),(58,1116992772810154000),(71,46),(76,139103321661585),(87,12282183830),(91,12282093703),(101,36574286196931570010882095),(166,1360187152688431151),(184,10671579283),(185,10671579275),(215,1810647),(239,9150409306712719835270),(274,123705729687699),(302,138550679298087),(310,11946680459),(324,55011437959209848190402607),(331,16980041901),(345,34155954825249060334985233),(402,13577312604387052888081),(422,1121496924475826326),(441,76169041759506964062527502),(479,2064486),(749,3481873),(798,3219821),(861,87421443252359),(965,1121520014622720153),(1077,1639378441399271468),(1084,2941249),(1106,3383599),(1133,1441214007528063023),(1158,1013430876934234265),(1166,1134987379708313724),(1192,1013397337601589383),(1199,3383631),(1215,3481969),(1235,11806461178466844139537),(1251,9664077871),(1319,824246703410585742),(1322,100063074705447),(1326,16912924726),(1355,972895730301067417),(1397,2064448),(1419,1013397337601654926),(1450,819734300173066256),(1474,100060793004071),(1481,36574175493948579860906031),(1504,13577312602188029632529),(1523,16913465464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x236c1c388790a19 0x2d5436a86dd0a26 0x7e37186df00ea 0x216c43082b31021) (w 0x6d4088800e8047 0xc0e18225162e 0x21ac31e85d0801f 0xf9c05583b90076)) (q (w 0xc941fb8519049e 0x2e1410382031782 0x53413a827314aa 0x22944af897f0bb6) (w 0x8c4d386310c6e 0x8e0018133011e 0x1ed43dc801d0f65 0x271c00f80230f4e))) (q (q (w 0x4c04780990b36 0x3c0408017001a 0x1400181c30036 0x544a8400d8002) (w 0x4e0e18225005a 0x3c144808106e5 0xfb40d789c7002e 0x13bc009800705e2)) (q (w 0x70c247878b121a 0x4002800d0006 0x167448e4007811e 0x32c14a8b9304da) (w 0x2f9c289804f05f6 0xa0c52e83bf04ba 0x89404786bb0012 0x40028013001a)))) (q (q (w 0x6452e40098006 0x23c00180130012 0x4002800d000e 0x20cc0218814800b) (w 0x144575858f104e 0x293c0a48a97052e 0x2c05b8031162e 0x5c4178830f03be)) (w 0xba41a6801102e6 0x140108113015e 0x30002 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h59 h61 h95 h96 h97 h109 h117 h119 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4103 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,Z2052,Z3496⟩,⟨Z300,Z1190,Z2258,Z3774⟩,⟨Z521,Z1406,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨Z700,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3113,Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4121,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z984 18),Z2117,Z3561⟩,⟨(R (R Z350 u87 87) u103 103),Z1273,(R u61 Z2293 61),Z3829⟩,⟨Z554,(R Z1446 u96 96),(R (R Z2696 u115 115) u120 120),(R Z3951 u109 109)⟩,⟨Z724,(R u34 Z1815 34),(R u61 Z3184 61),Z4034⟩⟩,⟨⟨⟨Z175,Z4140,Z175,Z175⟩,(R Z1048 u53 53),Z2170,Z3635⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2345,Z3881⟩,⟨Z597,Z1503,(R (R Z2883 u55 55) u64 64),(R Z3971 u109 109)⟩,⟨Z808,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3324,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4163 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z2229,Z3721⟩,⟨Z472,Z1370,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3915⟩,⟨Z628,(R (R Z1628 u31 31) u64 64),Z2992,(R Z3988 u96 96)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,Z3418,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R (R Z2062 u103 103) u120 120),Z3519⟩,⟨Z309,Z1199,Z2265,Z3791⟩,⟨Z531,Z1413,(R (R Z2615 u55 55) u59 59),Z3937⟩,⟨Z705,Z1764,(R (R Z3122 u123 123) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4125 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u34 Z2132 34),Z3578⟩,⟨(R Z377 u16 16),Z1282,Z2329,Z3842⟩,⟨Z558,(R u61 Z1465 61),(R u117 Z2733 117),(R Z3957 u120 120)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1829 98),Z3221,Z4039⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4146 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),(R (R Z2196 u47 47) u59 59),Z3644⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2370,Z3899⟩,⟨Z610,Z1515,(R u61 Z2929 61),(R Z3975 u115 115)⟩,⟨Z816,(R u34 Z1918 34),Z3333,Z4057⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2235,Z3735⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),(R (R Z2482 u111 111) u128 128),Z3919⟩,⟨Z646,(R u34 (R u1 Z1663 1) 34),Z3003,Z3996⟩,⟨(R u18 Z896 18),(R (R Z1983 u47 47) u55 55),Z3452,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4112 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z965 u87 87) u115 115),Z2076,Z3536⟩,⟨Z316,(R (R (R Z1232 u87 87) u96 96) u120 120),Z2269,Z3810⟩,⟨Z543,Z1429,Z2647,Z3942⟩,⟨Z712,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 (R u61 Z3128 61) 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4130 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z2151 98),Z3614⟩,⟨Z400,(R u18 Z1290 18),Z2333,Z3858⟩,⟨Z564,Z1481,Z2767,Z3961⟩,⟨Z761,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4150,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1087 18),(R Z2218 u111 111),Z3680⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R Z2376 u109 109),(R Z3903 u96 96)⟩,⟨Z615,Z1533,Z2948,Z3980⟩,⟨(R Z826 u96 96),(R u98 Z1936 98),Z3352,Z4062⟩⟩,⟨⟨Z261,(R (R Z1151 u31 31) u55 55),Z2242,Z3760⟩,⟨(R Z511 u66 66),Z1394,Z2488,Z3923⟩,⟨Z656,(R u34 Z1723 34),Z3015,(R Z4006 u115 115)⟩,⟨(R u82 Z903 82),Z2016,Z3463,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),Z2100,Z3543⟩,⟨Z322,Z1262,Z2275,Z3817⟩,⟨Z547,(R Z1441 u96 96),Z2664,(R Z3946 u96 96)⟩,⟨Z720,(R u34 Z1803 34),(R u61 (R Z3149 u53 53) 61),(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4135 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1012 82),(R u98 Z2158 98),Z3618⟩,⟨Z404,(R u18 Z1299 18),Z2341,Z3866⟩,⟨(R Z588 u16 16),(R (R Z1497 u95 95) u125 125),(R u117 Z2788 117),(R Z3966 u96 96)⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,Z3317,Z4048⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4155 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R Z2380 u109 109),(R Z3908 u109 109)⟩,⟨Z620,Z1546,(R (R Z2961 u123 123) u125 125),Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z3385,(R (R Z4067 u96 96) u103 103)⟩⟩,⟨⟨Z287,Z1182,Z2254,Z3764⟩,⟨Z517,Z1400,(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103)⟩,⟨Z671,(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4012⟩,⟨(R u82 Z910 82),Z2025,Z3488,(R Z4095 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4104 u103 103) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,Z922,Z2055,Z3505⟩,⟨Z303,Z1191,Z2259,Z3784⟩,⟨Z522,Z1407,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z701,Z1746,(R (R Z3118 u123 123) u128 128),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),(R u34 Z2126 34),Z3572⟩,⟨(R (R Z351 u87 87) u103 103),Z1274,(R u61 Z2295 61),Z3830⟩,⟨Z555,Z1447,(R u119 (R u117 Z2727 117) 119),Z3952⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1826 98),(R u61 Z3185 61),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z184,(R Z4141 u115 115),Z184,Z184⟩,Z1057,(R (R Z2191 u47 47) u59 59),Z3639⟩,⟨(R u1 Z420 1),(R u82 Z1319 82),Z2367,Z3895⟩,⟨Z598,Z1512,(R (R Z2884 u55 55) u64 64),Z3972⟩,⟨Z810,Z1905,Z3325,Z4054⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4164 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2230,Z3722⟩,⟨(R Z483 u2 2),Z1375,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3916⟩,⟨Z633,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2994,(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1971,Z3434,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4108 u103 103) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,Z2064,Z3521⟩,⟨Z310,Z1200,Z2266,Z3792⟩,⟨Z539,Z1423,(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z706,Z1765,(R Z3123 u128 128),(R (R Z4022 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4126 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u34 Z2137 34),Z3579⟩,⟨(R Z378 u16 16),Z1285,Z2330,Z3848⟩,⟨Z559,(R u61 Z1467 61),(R u119 (R u117 Z2739 117) 119),Z3958⟩,⟨Z751,(R u98 Z1836 98),Z3222,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,(R u18 Z1081 18),Z2198,Z3661⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),Z2371,(R Z3900 u87 87)⟩,⟨Z612,Z1516,(R u61 Z2930 61),(R Z3977 u120 120)⟩,⟨Z818,(R u34 Z1922 34),Z3335,Z4058⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),Z2236,Z3741⟩,⟨Z501,(R Z1391 u123 123),(R (R Z2484 u111 111) u128 128),Z3920⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),Z3004,(R Z3997 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z3458,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4113 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z966 u87 87) u115 115),Z2077,Z3539⟩,⟨Z317,(R (R (R Z1233 u87 87) u96 96) u120 120),Z2270,Z3811⟩,⟨Z544,Z1430,Z2652,(R Z3943 u87 87)⟩,⟨Z713,Z1799,(R u63 (R u61 Z3136 61) 63),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4131 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z2152 98),Z3615⟩,⟨Z401,(R u18 Z1293 18),Z2336,Z3860⟩,⟨Z565,Z1490,Z2768,(R Z3963 u87 87)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4151,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),(R (R Z2219 u111 111) u123 123),Z3683⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R Z2377 u109 109),Z3904⟩,⟨Z616,Z1534,Z2958,(R Z3981 u87 87)⟩,⟨(R Z827 u96 96),(R u98 Z1938 98),Z3355,Z4063⟩⟩,⟨⟨Z262,(R (R Z1153 u31 31) u55 55),Z2250,Z3761⟩,⟨Z512,Z1395,(R Z2513 u53 53),Z3924⟩,⟨Z658,(R u34 (R Z1729 u2 2) 34),Z3017,(R Z4009 u120 120)⟩,⟨(R u82 Z906 82),Z2019,Z3464,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4117,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z973 18),Z2106,Z3553⟩,⟨Z328,Z1265,(R u61 Z2282 61),Z3823⟩,⟨Z548,(R Z1442 u96 96),Z2671,Z3947⟩,⟨Z721,(R u34 Z1810 34),Z3177,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4137 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1021,(R u98 Z2160 98),Z3619⟩,⟨Z405,(R u18 Z1302 18),Z2342,Z3868⟩,⟨(R Z590 u16 16),(R Z1498 u125 125),Z2799,Z3967⟩,⟨Z804,Z1867,Z3318,Z4049⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4156 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),Z2223,Z3706⟩,⟨Z459,(R (R Z1364 u31 31) u59 59),Z2435,Z3909⟩,⟨Z621,(R Z1547 u96 96),(R (R Z2964 u123 123) u125 125),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3395,(R Z4068 u96 96)⟩⟩,⟨⟨Z288,Z1184,Z2255,Z3765⟩,⟨Z518,Z1401,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨(R Z693 u16 16),(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),Z4013⟩,⟨(R u82 Z912 82),Z2028,Z3491,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4105 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,(R (R Z2058 u103 103) u120 120),Z3506⟩,⟨Z306,Z1192,Z2261,Z3787⟩,⟨Z524,Z1411,(R u98 (R u82 Z2587 82) 98),(R Z3934 u115 115)⟩,⟨Z702,Z1751,(R (R Z3119 u123 123) u128 128),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z986 18),(R u34 Z2128 34),Z3575⟩,⟨(R (R Z352 u87 87) u103 103),Z1277,(R u61 Z2296 61),Z3831⟩,⟨Z556,(R u61 Z1456 61),(R u119 (R u117 Z2730 117) 119),Z3953⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1827 98),(R u61 Z3186 61),Z4036⟩⟩,⟨⟨⟨Z185,(R Z4142 u115 115),Z185,Z185⟩,(R u117 Z1058 117),(R (R Z2193 u47 47) u59 59),Z3641⟩,⟨(R u1 Z421 1),(R u82 Z1322 82),Z2368,Z3896⟩,⟨Z599,Z1513,Z2912,Z3973⟩,⟨Z812,(R u34 Z1910 34),Z3327,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2231,Z3724⟩,⟨Z486,(R Z1388 u95 95),Z2474,Z3917⟩,⟨Z634,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2995,(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),Z3439,(R (R Z4073 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4110 u103 103) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,Z2065,Z3524⟩,⟨Z314,Z1202,Z2267,Z3795⟩,⟨Z541,Z1424,(R (R Z2619 u55 55) u59 59),Z3939⟩,⟨Z707,Z1770,(R u63 (R u61 Z3125 61) 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4127 u109 109) u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u98 Z2145 98),Z3602⟩,⟨(R Z379 u16 16),Z1286,Z2331,Z3849⟩,⟨Z560,Z1478,(R (R u117 Z2751 117) u125 125),Z3959⟩,⟨Z752,(R u98 Z1837 98),Z3223,Z4041⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4148,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1082 18),Z2200,Z3665⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),Z2374,Z3901⟩,⟨Z613,Z1525,Z2946,Z3978⟩,⟨Z821,(R u34 Z1924 34),Z3337,(R Z4059 u115 115)⟩⟩,⟨⟨Z244,(R u82 Z1121 82),Z2240,Z3756⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),(R (R Z2485 u111 111) u128 128),Z3921⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),Z3010,(R Z3998 u109 109)⟩,⟨(R u82 Z901 82),Z2011,Z3460,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4114 u109 109),Z88,Z88⟩,Z970,Z2089,Z3540⟩,⟨Z319,Z1235,Z2271,Z3813⟩,⟨Z545,Z1436,Z2653,Z3944⟩,⟨Z718,(R u34 Z1800 34),(R u63 (R u61 Z3137 61) 63),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4132 u109 109),Z139,Z139⟩,(R u82 Z1010 82),(R u98 Z2154 98),Z3616⟩,⟨Z402,(R u18 Z1296 18),Z2338,Z3861⟩,⟨Z569,(R (R Z1495 u95 95) u125 125),(R Z2778 u53 53),Z3964⟩,⟨(R (R Z774 u95 95) u111 111),Z1850,(R (R Z3227 u125 125) u128 128),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4152,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R Z2220 u123 123),Z3684⟩,⟨(R u65 Z450 65),Z1337,(R Z2378 u109 109),(R Z3906 u103 103)⟩,⟨Z617,Z1535,(R (R Z2959 u123 123) u125 125),(R Z3982 u87 87)⟩,⟨(R Z829 u96 96),(R u98 Z1942 98),Z3359,Z4064⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1154 u31 31) u55 55),Z2252,Z3762⟩,⟨Z513,Z1397,(R (R Z2538 u97 97) u115 115),(R Z3925 u96 96)⟩,⟨(R Z666 u109 109),(R u98 Z1735 98),Z3071,(R Z4010 u120 120)⟩,⟨(R u82 Z907 82),Z2020,Z3465,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4118 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R (R Z2112 u97 97) u109 109),Z3559⟩,⟨Z331,Z1267,(R u61 Z2284 61),Z3826⟩,⟨Z550,(R Z1443 u96 96),Z2673,(R Z3949 u103 103)⟩,⟨Z722,(R u34 Z1813 34),(R u61 Z3182 61),(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z172,Z4138,Z172,Z172⟩,Z1023,(R u98 Z2161 98),Z3620⟩,⟨Z406,(R u18 Z1303 18),Z2343,Z3872⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),(R Z3969 u103 103)⟩,⟨Z805,(R Z1877 u53 53),Z3321,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4157 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),Z2224,Z3716⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),(R Z3912 u115 115)⟩,⟨Z622,(R Z1552 u96 96),Z2965,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),Z3397,(R (R Z4069 u96 96) u109 109)⟩⟩,⟨⟨(R Z296 u66 66),Z1186,Z2256,Z3769⟩,⟨Z519,Z1402,(R u34 (R u18 Z2561 18) 34),(R Z3930 u109 109)⟩,⟨(R Z694 u16 16),(R u98 Z1740 98),(R (R Z3094 u59 59) u64 64),Z4014⟩,⟨(R u82 Z914 82),Z2029,Z3493,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,(R (R Z2060 u103 103) u120 120),Z3517⟩,⟨Z308,Z1197,Z2262,Z3789⟩,⟨Z529,Z1412,Z2604,(R Z3936 u120 120)⟩,⟨Z704,Z1763,(R (R Z3120 u123 123) u128 128),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4124 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u34 Z2131 34),Z3577⟩,⟨Z353,Z1280,(R Z2298 u47 47),Z3832⟩,⟨Z557,(R u61 Z1457 61),(R u117 Z2732 117),(R Z3955 u115 115)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1828 98),(R u61 Z3187 61),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z186,(R Z4145 u120 120),Z186,Z186⟩,(R u117 Z1069 117),(R (R Z2195 u47 47) u59 59),Z3642⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2369,Z3897⟩,⟨Z604,Z1514,(R u61 Z2919 61),Z3974⟩,⟨Z814,(R u34 Z1917 34),Z3328,Z4056⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2233,Z3733⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2476,Z3918⟩,⟨Z643,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2997,Z3995⟩,⟨(R u18 Z894 18),(R (R Z1982 u47 47) u55 55),Z3445,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4111 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,Z2068,Z3525⟩,⟨Z315,(R (R (R Z1230 u87 87) u96 96) u120 120),Z2268,Z3800⟩,⟨Z542,Z1428,(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨Z709,Z1781,(R u63 (R u61 Z3127 61) 63),(R (R Z4024 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4129 u109 109) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z2148 98),Z3613⟩,⟨Z380,Z1288,Z2332,Z3854⟩,⟨Z562,Z1479,Z2753,Z3960⟩,⟨Z755,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),Z4042⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4149,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3670⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),Z2375,Z3902⟩,⟨Z614,Z1532,Z2947,Z3979⟩,⟨(R Z824 u96 96),(R u98 Z1932 98),Z3339,(R Z4061 u120 120)⟩⟩,⟨⟨Z249,Z1126,Z2241,Z3758⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),(R (R Z2486 u111 111) u128 128),(R Z3922 u87 87)⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z3013,Z4000⟩,⟨(R u82 Z902 82),Z2013,Z3462,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z971 18),Z2093,Z3542⟩,⟨Z320,Z1260,Z2273,Z3816⟩,⟨Z546,Z1440,Z2655,Z3945⟩,⟨Z719,(R u34 Z1802 34),(R u63 (R u61 Z3140 61) 63),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u82 Z1011 82),(R u98 Z2157 98),Z3617⟩,⟨Z403,(R u18 Z1297 18),Z2339,Z3864⟩,⟨Z574,(R (R Z1496 u95 95) u125 125),(R u117 Z2787 117),Z3965⟩,⟨(R (R Z775 u95 95) u111 111),Z1852,(R Z3228 u125 125),Z4047⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4154 u115 115) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1093 18),(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨(R u65 Z452 65),Z1341,(R Z2379 u109 109),Z3907⟩,⟨Z618,Z1536,(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3378,(R Z4065 u96 96)⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),Z2253,Z3763⟩,⟨Z515,Z1399,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨(R Z669 u109 109),(R u98 Z1736 98),Z3091,Z4011⟩,⟨(R u82 Z909 82),Z2021,Z3467,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4120 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R (R Z2115 u97 97) u109 109),Z3560⟩,⟨(R (R Z349 u87 87) u103 103),Z1268,(R u61 Z2286 61),Z3828⟩,⟨Z551,(R Z1445 u96 96),Z2693,Z3950⟩,⟨Z723,(R u34 Z1814 34),(R u61 Z3183 61),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,Z1025,(R u98 Z2163 98),Z3632⟩,⟨(R u1 Z414 1),(R u18 Z1306 18),Z2344,Z3875⟩,⟨Z595,Z1500,(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨Z807,(R u117 Z1888 117),Z3323,Z4051⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4162 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),Z2228,Z3719⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z625,Z1617,Z2990,(R Z3987 u96 96)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z3399,(R Z4070 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1187,Z2257,Z3773⟩,⟨Z520,Z1404,(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨(R Z695 u16 16),(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4015⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3495,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
