import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 286727) (lf 15772000427) (lf 5436465225) (lf 3211559)) (node (lf 29139004497941) (lf 133053122248883) (lf 729175) (lf 3539291)) (node (lf 102815008792731) (lf 103916399648939) (lf 1941733) (lf 102264245534736)) (node (lf 10805780625) (lf 117661570236615) (lf 134706483716275) (lf 11677491246))) (node (node (lf 110512261243017) (lf 12685025453) (lf 63228026200147) (lf 3359031)) (node (lf 47832446984211) (lf 16443187381) (lf 1558297154224275482) (lf 3506535)) (node (lf 10478020867438799912972) (lf 12685107373) (lf 860263) (lf 10201096216)) (node (lf 56628003282983) (lf 15638143177) (lf 7852597337) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 96768768688294) (lf 5973385299) (lf 3326271)) (node (lf 84628054252200188107210772) (lf 101717107957911) (lf 778331) (lf 3424627)) (node (lf 1302559) (lf 1515697) (lf 130307900334283) (lf 117658213859356)) (node (lf 126456052433063) (lf 129207314800843) (lf 3187075) (lf 15435874371))) (node (node (lf 114910844559497) (lf 11879653521) (lf 12617996333166656897094) (lf 3408207)) (node (lf 7969822190145161576596) (lf 12416639145) (lf 1859683) (lf 3441021)) (node (lf 2214846493) (lf 125358554317000) (lf 130307430383788) (lf 15369224222)) (node (lf 12416524425) (lf 15906611405) (lf 3211543) (lf 14630559834)))) (node (node (node (lf 188423) (lf 15772115115) (lf 663629) (lf 3162411)) (node (lf 116560313385109) (lf 3825639475) (lf 5973385241) (lf 3440993)) (node (lf 120409073885339) (lf 103366643761306) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 417827) (lf 5436416071) (lf 134156727763122) (lf 11677769774))) (node (node (lf 1400973) (lf 15906218125) (lf 50033618214931) (lf 3522871)) (node (lf 84023517546404981246148614) (lf 1499191) (lf 121510733373595) (lf 3457387)) (node (lf 103914654638221) (lf 851282596235411612) (lf 860233) (lf 10201374744)) (node (lf 56628003266567) (lf 1663051) (lf 206715971502168) (lf 113262180548666))) (node (node (lf 5301739527) (lf 1450033) (lf 14564368595) (lf 3195205)) (node (lf 101715094462613) (lf 101167352037526) (lf 6376087639) (lf 3252619)) (node (lf 2214846487) (lf 581699) (lf 129758144315562) (lf 126454307012636)) (node (lf 7046766631) (lf 1679437) (lf 3285391) (lf 119860592590926))) (node (node (lf 936845489248239752) (lf 63225610018867) (lf 12617996332616565440534) (lf 3277139)) (node (lf 1269787) (lf 833265998702641304) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 2214830105) (lf 56630687899719) (lf 7047094321) (lf 11677319203)) (node (lf 1400875) (lf 5436465223) (lf 3522845) (lf 133055537627226)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 114912858316945) (lf 3375405)) (node (lf 30238247673875) (lf 7852204085) (lf 5973286937) (lf 3539297)) (node (lf 14698373275) (lf 4094124085) (lf 128108608413863) (lf 128652524994576)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 958579) (lf 133052584837166))) (node (node (lf 1663147) (lf 3288719403) (lf 120410953392339) (lf 3391803)) (node (lf 118209782210711) (lf 34638441930791) (lf 120960977551514) (lf 3375473)) (node (lf 121508719730837) (lf 4228309039) (lf 1049465172316979368) (lf 133051108442136)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 7852630077) (lf 15369453626))) (node (node (lf 3154370567) (lf 3288702993) (lf 14832836821) (lf 3211591)) (node (lf 119309428007063) (lf 31339772715033) (lf 6376054815) (lf 3449251)) (node (lf 87971601793174) (lf 630857) (lf 7315742797) (lf 95668115193886)) (node (lf 89464347826477860678582280) (lf 5436448781) (lf 3449251) (lf 128656685744206))) (node (node (lf 1543675923) (lf 63225610002451) (lf 118211661586583) (lf 3424599)) (node (lf 50029725442067) (lf 34638710399003) (lf 133056612303075) (lf 3506559)) (node (lf 88521357631633) (lf 56630687883271) (lf 202317119488048) (lf 14362001443)) (node (lf 10994520702001000833058) (lf 114363102478534) (lf 3522847) (lf 15705350250)))) (node (node (node (lf 40133852274697) (lf 11879686315) (lf 114912791167120) (lf 3326257)) (node (lf 30238247673863) (lf 12148170901) (lf 119311240331416) (lf 3359079)) (node (lf 33537051025429) (lf 4094074909) (lf 1044962122311188646) (lf 10200834072)) (node (lf 1876149) (lf 13490512009) (lf 134706483601589) (lf 117659958689846))) (node (node (lf 10537279629) (lf 11142112670088899674150) (lf 119861130461395) (lf 3244349)) (node (lf 117659959279767) (lf 11437260579666835947542) (lf 121510666338508) (lf 3482023)) (node (lf 8117414157133615939732) (lf 1548473) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 127005875364007) (lf 13893214411) (lf 25502253116) (lf 13825065027))) (node (node (lf 3288473613) (lf 97318524526737) (lf 14832803989) (lf 3244363)) (node (lf 119309428007061) (lf 3825541145) (lf 193520355442720) (lf 3219847)) (node (lf 10738720918) (lf 1745097) (lf 892973) (lf 113260301500446)) (node (lf 15637749927) (lf 15906480331) (lf 3383707) (lf 15369683030))) (node (node (lf 3422773267) (lf 133602945179827) (lf 118211594469526) (lf 3391835)) (node (lf 50031738740763) (lf 11584834534455804051498) (lf 893029) (lf 86871082516496)) (node (lf 10805829777) (lf 118211393167559) (lf 1666395641519816786) (lf 15704342563)) (node (lf 11745468587) (lf 13893189830) (lf 3260709) (lf 133056342933606))))) (node (node (node (node (lf 548871) (lf 12550791339) (lf 663631) (lf 3309863)) (node (lf 46731190542357) (lf 133053390684339) (lf 5973401625) (lf 3318163)) (node (lf 120407194837147) (lf 102816351084699) (lf 2007269) (lf 9664225296)) (node (lf 725166411895472272) (lf 126457663258823) (lf 133605898215603) (lf 113261375242286))) (node (node (lf 109962438246537) (lf 15906250925) (lf 50033483997203) (lf 3408183)) (node (lf 30238650327047) (lf 16443220149) (lf 1558297154224209946) (lf 3359083)) (node (lf 86322065875085) (lf 12685107357) (lf 7047274569) (lf 113259898847256)) (node (lf 56628540153895) (lf 14564270217) (lf 7852597305) (lf 128655075131446))) (node (node (lf 112710479126669) (lf 11812593834) (lf 7852433491) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 778327) (lf 3473779)) (node (lf 18144022454295) (lf 1515681) (lf 129207851638955) (lf 119857237147676)) (node (lf 1384489) (lf 14698537163) (lf 3195139) (lf 15704342595))) (node (node (lf 114910844690577) (lf 797232803100295312) (lf 103366625961301253300994070) (lf 3457359)) (node (lf 7969822186296669536392) (lf 12416639129) (lf 63229100089443) (lf 3473789)) (node (lf 2214846489) (lf 1630279) (lf 7315726417) (lf 126454441230366)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 3522841) (lf 15369715802)))) (node (node (node (lf 319495) (lf 1053944579064430763) (lf 663625) (lf 3244331)) (node (lf 116560313417877) (lf 4094074931) (lf 729161) (lf 3473761)) (node (lf 12550660251) (lf 102816283967642) (lf 1612345848116068390) (lf 9664503824)) (node (lf 811043) (lf 5973286983) (lf 1099011914909499570) (lf 15369355310))) (node (node (lf 1663117) (lf 8707709976289488486540) (lf 63228026183699) (lf 3211577)) (node (lf 100615985504407) (lf 34638441930803) (lf 120960977617098) (lf 3506539)) (node (lf 121506840682637) (lf 4228341815) (lf 860201) (lf 15369175064)) (node (lf 56628540137479) (lf 50033081294923) (lf 206715971502136) (lf 117660227125306))) (node (node (lf 3154370577) (lf 3288719405) (lf 14832804051) (lf 3260741)) (node (lf 119307280507029) (lf 100617260679318) (lf 6376087631) (lf 3375481)) (node (lf 2080595991) (lf 614467) (lf 129207784521898) (lf 128653330300956)) (node (lf 3825606697) (lf 5436448843) (lf 3293443) (lf 13825253454))) (node (node (lf 936845490254913676) (lf 63225878454323) (lf 119311441748167) (lf 3342675)) (node (lf 32437673631771) (lf 1531963) (lf 133606435250403) (lf 3408255)) (node (lf 2214830097) (lf 56629748359175) (lf 202317388120144) (lf 12214255651)) (node (lf 32438747504683) (lf 5302214727) (lf 3359007) (lf 15435874405)))) (node (node (node (lf 4765048839) (lf 7315267629) (lf 114912858284177) (lf 3457327)) (node (lf 17044108140551) (lf 7852236853) (lf 119311441764505) (lf 3162467)) (node (lf 981886983952629915) (lf 33539064438813) (lf 127008828350631) (lf 133050571571216)) (node (lf 1876137) (lf 14027399367) (lf 7852679221) (lf 102266795671606))) (node (node (lf 111062084173964) (lf 3288719399) (lf 133605092925651) (lf 3473723)) (node (lf 100066162573463) (lf 31339772698647) (lf 120410617757850) (lf 3408241)) (node (lf 121508719730829) (lf 4228309023) (lf 128108407095464) (lf 86871887822876)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 25502318700) (lf 126456320278586))) (node (node (lf 5301854215) (lf 3288670225) (lf 16443449557) (lf 3342663)) (node (lf 119307817394325) (lf 3825655849) (lf 6375989279) (lf 3473785)) (node (lf 87971601793174) (lf 696393) (lf 7315742797) (lf 100066161770526)) (node (lf 11879653543) (lf 12249124497688531386380) (lf 3482023) (lf 133054732320846))) (node (node (lf 1812127763) (lf 92484965266054652776169490) (lf 118761685926086) (lf 3473751)) (node (lf 50031738724379) (lf 33539064487963) (lf 1876069) (lf 3539327)) (node (lf 10805829789) (lf 98530627489893313900199942) (lf 1657384043480219696) (lf 14630469667)) (node (lf 10994736874783114616866) (lf 114363102478534) (lf 3178789) (lf 16241279077)))) (node (node (node (lf 9740205143287027277830) (lf 12684992683) (lf 114912656949392) (lf 3162419)) (node (lf 47832447000599) (lf 16443154611) (lf 1794139) (lf 3408231)) (node (lf 10477894764999764770828) (lf 4094009373) (lf 127558852591782) (lf 95667712540696)) (node (lf 125356406571176) (lf 14564335817) (lf 134706416615636) (lf 119858981978166))) (node (node (lf 11611021453) (lf 97318524510375) (lf 133055269994707) (lf 3277117)) (node (lf 1253401) (lf 11437260579666835849238) (lf 121510666338460) (lf 3506545)) (node (lf 8117414157133615939724) (lf 12685025441) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 100067236446375) (lf 129207314784459) (lf 778303) (lf 14362001475))) (node (node (lf 26939175837705) (lf 11879702697) (lf 16443416725) (lf 3342667)) (node (lf 119309428007049) (lf 11511025036863824265240) (lf 193520355377184) (lf 3375485)) (node (lf 10671571094) (lf 1745101) (lf 130307900154029) (lf 117658348077086)) (node (lf 12416589993) (lf 14832771277) (lf 3211529) (lf 126458199326806))) (node (node (lf 5570256915) (lf 133603213615283) (lf 1777753) (lf 3440987)) (node (lf 50031738707987) (lf 11584834534455804051482) (lf 958565) (lf 9663963152)) (node (lf 88521223381137) (lf 127007486189767) (lf 1666395641519816754) (lf 16241279011)) (node (lf 129204361732267) (lf 1712209) (lf 3309861) (lf 133056611369066))))) (node (node (node (node (lf 1161964990027153414) (lf 129205167055019) (lf 5436465169) (lf 3326247)) (node (lf 99516339658901) (lf 133053390700723) (lf 5973401625) (lf 3375457)) (node (lf 12550643867) (lf 103366643826858) (lf 1892455) (lf 113259361976336)) (node (lf 319523) (lf 126458200129735) (lf 134156727894226) (lf 117659421818926))) (node (node (lf 109962438312073) (lf 12684992653) (lf 63227623530515) (lf 3424567)) (node (lf 47830836371463) (lf 16443154581) (lf 12765570287405265141786) (lf 3391851)) (node (lf 103914386186389) (lf 12685058205) (lf 7047274569) (lf 117657945423896)) (node (lf 30239724199943) (lf 15638012041) (lf 7852466233) (lf 133053121708086))) (node (node (lf 112711552966797) (lf 11812593830) (lf 7852466261) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 101167352135846) (lf 778319) (lf 3506547)) (node (lf 2214846491) (lf 1450145) (lf 129758144512202) (lf 10469810204)) (node (lf 3288670247) (lf 15772278987) (lf 3227907) (lf 16241279043))) (node (node (lf 792721505079361672) (lf 1466419) (lf 12617996333166656897046) (lf 3490127)) (node (lf 7969822190145161576584) (lf 12416622745) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 2214846481) (lf 47834058006599) (lf 7315726385) (lf 128653464518686)) (node (lf 15637749897) (lf 1695823) (lf 3244315) (lf 126458467762266)))) (node (node (node (lf 581639) (lf 1417261) (lf 5436416017) (lf 3309867)) (node (lf 1237015) (lf 7852171315) (lf 5973286937) (lf 3490145)) (node (lf 14698143899) (lf 1548349) (lf 1612345298024710182) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 133605831098546) (lf 126455514972206))) (node (node (lf 1400987) (lf 1433647) (lf 102158438002440724053245970) (lf 3277113)) (node (lf 118208171548823) (lf 31339772796967) (lf 990912328639266970) (lf 3539307)) (node (lf 103914386137229) (lf 4228341807) (lf 7047028777) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 206715971371064) (lf 119859250413626))) (node (node (lf 5301854225) (lf 3288719401) (lf 16443416787) (lf 3293509)) (node (lf 101715094462601) (lf 1515577) (lf 6376087583) (lf 3408249)) (node (lf 86441664369572614550798358) (lf 680003) (lf 1941613) (lf 133051376877596)) (node (lf 7046832169) (lf 7315497035) (lf 3326211) (lf 15369617486))) (node (node (lf 936845490254913672) (lf 32439284424723) (lf 119311441748119) (lf 3359063)) (node (lf 50029859676187) (lf 34638710399027) (lf 128658297356515) (lf 3441023)) (node (lf 2214797329) (lf 56630687948871) (lf 202317388120112) (lf 12482723875)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 3408159) (lf 15436914790)))) (node (node (node (lf 13745036271623) (lf 7315365933) (lf 114912791199944) (lf 3522863)) (node (lf 30238650343447) (lf 12416622771) (lf 119311441666201) (lf 3309923)) (node (lf 1286173) (lf 4094124077) (lf 127558852821190) (lf 85772107743256)) (node (lf 1482925) (lf 14564270279) (lf 958549) (lf 12214362166))) (node (node (lf 42333143965709) (lf 4228259887) (lf 133605361361107) (lf 3506491)) (node (lf 117658348617879) (lf 30239992635415) (lf 121510733455517) (lf 3441009)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 1925227) (lf 10469269532)) (node (lf 127005338443943) (lf 120410416455883) (lf 208914994790460) (lf 128655343566906))) (node (node (lf 5301985311) (lf 11215841098488869093392) (lf 14564368533) (lf 3424585)) (node (lf 101715094446217) (lf 3825655833) (lf 5973352481) (lf 3506553)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 7315742765) (lf 102265185058846)) (node (lf 12416524455) (lf 14027432139) (lf 3514795) (lf 119861129461846))) (node (node (lf 3422740499) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3490135)) (node (lf 32437673615379) (lf 33539064422427) (lf 827491) (lf 83572547584016)) (node (lf 88521357598865) (lf 98531217785703672605851654) (lf 1990771) (lf 1876003)) (node (lf 10994736881380184383522) (lf 13960339658) (lf 3195173) (lf 16242221170)))) (node (node (node (lf 92919001391241) (lf 11611234445) (lf 1728595) (lf 3277107)) (node (lf 30238650327059) (lf 12685090997) (lf 52232909905995) (lf 3424615)) (node (lf 10478020867438799962132) (lf 11658617006051033448476) (lf 127008761233574) (lf 100065759117336)) (node (lf 1368103) (lf 15638077641) (lf 134706416615604) (lf 12214640694))) (node (node (lf 11611119757) (lf 96768768688294) (lf 133055538430163) (lf 3309885)) (node (lf 31338296188951) (lf 11437260579116744491030) (lf 121510666272924) (lf 3359091)) (node (lf 8117414155484147122316) (lf 1548465) (lf 1630362445917274154) (lf 10469531676)) (node (lf 126455515512999) (lf 14698520779) (lf 25636356158) (lf 14630469699))) (node (node (lf 97316510998665) (lf 11879702673) (lf 1761367) (lf 3457357)) (node (lf 6789122479188201341064) (lf 12416639157) (lf 1585318751787155488) (lf 3391869)) (node (lf 1318945) (lf 1876173) (lf 130307833233612) (lf 119857371365406)) (node (lf 11879653513) (lf 15906513101) (lf 3260685) (lf 128657222615126))) (node (node (lf 5570453523) (lf 133603213631667) (lf 5973401685) (lf 3473755)) (node (lf 10404224882845128286226) (lf 11584834534455803985946) (lf 1876195) (lf 95667175669776)) (node (lf 10805813401) (lf 127008023060679) (lf 1666395641519685682) (lf 100067235512366)) (node (lf 12550774955) (lf 5436465229) (lf 3326245) (lf 12550774955))))) (node (node (node (node (lf 73735) (lf 15772016811) (lf 5436465169) (lf 3424553)) (node (lf 117108525703317) (lf 1482805) (lf 729173) (lf 3408225)) (node (lf 14698127515) (lf 103366643826842) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 352291) (lf 1646665) (lf 134156727894194) (lf 119858445107246))) (node (node (lf 1269901) (lf 15906349229) (lf 63228026216531) (lf 3473719)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 121510733439131) (lf 3441003)) (node (lf 103914386186381) (lf 12684992669) (lf 7047274537) (lf 119856968712216)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 7047159865) (lf 12482797626))) (node (node (lf 918828892453732493) (lf 11745444006) (lf 7852433429) (lf 3178821)) (node (lf 84122774184073) (lf 101167352135830) (lf 778271) (lf 3539315)) (node (lf 34636831121435) (lf 103366442483872) (lf 129758144512170) (lf 15369207836)) (node (lf 3825541159) (lf 15772377291) (lf 3260675) (lf 117661569302606))) (node (node (lf 936836693155217544) (lf 32439284441139) (lf 12617996333166656798742) (lf 3162451)) (node (lf 7969822190145161560200) (lf 12416524441) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 18143888220177) (lf 56630151028807) (lf 7315529777) (lf 133051511095326)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 3490077) (lf 128657491050586)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 663569) (lf 3326251)) (node (lf 17044108140563) (lf 4094107701) (lf 729113) (lf 3514795)) (node (lf 120409073901723) (lf 33539064504349) (lf 128108608643271) (lf 126453501706256)) (node (lf 1417385) (lf 7047028745) (lf 2007157) (lf 128654538260526))) (node (node (lf 1663131) (lf 26941189349415) (lf 102158438020455122562727954) (lf 3359035)) (node (lf 118209782161559) (lf 31339772796951) (lf 120960977617050) (lf 3285391)) (node (lf 121506572181645) (lf 4228341791) (lf 128108541542600) (lf 128653061865496)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 206715166064696) (lf 12483076154))) (node (node (lf 5301985297) (lf 3288719377) (lf 14295916693) (lf 3342661)) (node (lf 119307280507017) (lf 3825655861) (lf 6376054863) (lf 3424633)) (node (lf 88521357615255) (lf 811075) (lf 893035) (lf 10603487262)) (node (lf 7046897705) (lf 7315529805) (lf 3350935) (lf 126457662455886))) (node (node (lf 7674638256168252833928) (lf 63225878470707) (lf 119311441649815) (lf 3408215)) (node (lf 32437539397651) (lf 34638710399019) (lf 133056343867619) (lf 3473791)) (node (lf 88521357631641) (lf 56630151012359) (lf 202317387923504) (lf 13825064995)) (node (lf 58827831894059) (lf 114912858300615) (lf 3490079) (lf 15704342629)))) (node (node (node (lf 22541666230281) (lf 90673421238059478307651596) (lf 114912791199888) (lf 3211569)) (node (lf 47830836387863) (lf 12685058227) (lf 119311374647496) (lf 3342691)) (node (lf 33537319477275) (lf 4094124061) (lf 127558852821158) (lf 86871619387416)) (node (lf 1876141) (lf 15638012103) (lf 958517) (lf 113261912113206))) (node (node (lf 1207006483456327693) (lf 3154468903) (lf 133605361377491) (lf 3522875)) (node (lf 117659959230615) (lf 11437260579666835947558) (lf 121510733389981) (lf 3457393)) (node (lf 8117288054694580748428) (lf 11732412989545260630046) (lf 59930565173323) (lf 95667980976156)) (node (lf 127005875314855) (lf 129206509478091) (lf 25502318652) (lf 133053390143546))) (node (node (lf 1216014783430656006) (lf 11879702701) (lf 16443482325) (lf 3162443)) (node (lf 119307280490633) (lf 3825639449) (lf 193520355442768) (lf 3187075)) (node (lf 10738720922) (lf 1679561) (lf 893005) (lf 10603749406)) (node (lf 11342766217) (lf 14832738507) (lf 3547567) (lf 14362124374))) (node (node (lf 5570224147) (lf 102816619602099) (lf 118761685827734) (lf 3359067)) (node (lf 50029859659795) (lf 32439015923739) (lf 860261) (lf 85771570872336)) (node (lf 10805829785) (lf 98531217821732469624815622) (lf 64329148555347) (lf 15435874339)) (node (lf 102816082665643) (lf 13960339654) (lf 3227941) (lf 128658296356966)))) (node (node (node (lf 110511187435657) (lf 15906218155) (lf 50033618231379) (lf 3309875)) (node (lf 47830836371475) (lf 12416622741) (lf 1558297154224275530) (lf 3457383)) (node (lf 10478020867438799962124) (lf 12685107381) (lf 1908841) (lf 102264782405656)) (node (lf 30239724216359) (lf 14027399305) (lf 134705476960436) (lf 15369420854))) (node (node (lf 13758603405) (lf 96768768688294) (lf 1744981) (lf 3244351)) (node (lf 84628054144109948558278664) (lf 101717107957927) (lf 121510263619740) (lf 3391859)) (node (lf 8117414157133615890572) (lf 1548449) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 126456052383911) (lf 15772262603) (lf 3162371) (lf 1876035))) (node (node (lf 114910844559501) (lf 11879686289) (lf 48934106587159) (lf 3359055)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 193519952724000) (lf 3416479)) (node (lf 18144022470681) (lf 1876181) (lf 130307833233580) (lf 10604027934)) (node (lf 15637815465) (lf 14027432077) (lf 3244303) (lf 133055269191766))) (node (node (lf 15944596496403) (lf 102266796671155) (lf 5973401673) (lf 3490139)) (node (lf 10671595675) (lf 11584834533905444192282) (lf 1908965) (lf 100065222246416)) (node (lf 10805813393) (lf 127008023109831) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 129205167038635) (lf 5436465229) (lf 3162407) (lf 129205167038635))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb23fec43708e5 0x200620187ff898a 0x200e1a4834f0a0d 0x20160c2818b0a11) (w 0xfd2403c39b06c1 0xe4c1fa480987f6 0xd8c239480b87f2 0x203e025870e901b)) (q (w 0x17aa408c6e90d31 0x123c39645eb8dd2 0xfd240ac5211027 0x3a418348178822) (w 0x206e36886ce9033 0x207636786d10d69 0xe6c24c481f8ae2 0x208e27585149043))) (q (q (w 0x1a22412c49506c1 0x20a636788278da2 0x20b62d6882b89ba 0x1eca417c5210b51) (w 0x1a12418c7e501f2 0x1b9c2de45eb8bd6 0x1ba436548338bb2 0x20de3748684906b)) (q (w 0x20e634286e90dcd 0x20f626e883b8b7a 0x141c41fc8110d95 0x18ba420c521105e) (w 0x210e342862f8dd2 0x1be2422c40f0e1d 0x1a0c2fd4847881e 0x21261aa818d0c9a)))) (q (q (q (w 0x16b4425c8330d95 0x213e2e9869e909b 0x212c41748518a1a 0x215641a862090a7) (w 0x16aa42bc3c10955 0xd8c1fc484b9096 0x216e23883f890b3 0x12aa42ec1d90a65)) (q (w 0xf54403485f886e 0x11cc431c3f710c3 0x219e37486b090cb 0x16f42b888698dce) (w 0x21941fc486b8a42 0x1044209836090cb 0xf8e1f1836090db 0xe12437c8290b59))) (q (q (w 0x17c2438c3f91016 0x81412345f18bae 0x21d60d3823890e7 0xb1a40fc81f105d) (w 0xfec1fb487784fa 0x21ee13e830490f3 0x175443ec6f10b79 0xd8c1fb487f8bde)) (q (w 0x1d4410287549103 0x221620983f69107 0x1372443c08d058d 0xfc2444c40f02da) (w 0x130c3ea488b90da 0x218c1fc488d8982 0x223e1e183f890c7 0x224626084c70eb9))))) (q (q (q (q (w 0x224e3ea837f0fc9 0x56a30dc6d70c35 0x114c2c248958162 0x14c244bc43308ea) (w 0x167a288c3970a22 0xc442da45318542 0x14ac2b648998b2e 0xe6c23b489b849a)) (q (w 0x219c34c489d8726 0x15b2450c56b113f 0x153c29085af103a 0x229614a827e9147) (w 0x1d2a453c34302b1 0x22a63a1873f0782 0x66a455c1b90a2d 0x1b7c34348ad85ca))) (q (q (w 0x2b40ac48af8dba 0x1e1405681549163 0x176436d48b38ea2 0x22de347868c916b) (w 0x1992331c6b90cc5 0x174431246658d1e 0x22e62f584da8c4b 0x19da45dc32b0ea9)) (q (w 0x22fe34288bd8dd2 0x18c2460c5d50c69 0x230433f48c38dbe 0x41408387ac9183) (w 0x231e45e86da918b 0xfc2464c5cf0c9d 0x1bb42de48cb86fe 0x22b617388ac919b)))) (q (q (q (w 0x184a412c4931049 0x5dc0ab48cf8ba6 0x234e261878491a3 0x23563ac84d10f8d) (w 0x235426984cf0eb5 0x1886374862091ab 0xbea42ac8550575 0x1b4433848d784ca)) (q (w 0x236e374866c91b3 0x1ae437748dd8d96 0x184e2de861311bf 0x90a30ac5d70c29) (w 0x12043cc48e183f2 0x239646d868491c7 0x1b7c36e48e788ce 0x17562ea85ee91d3))) (q (q (w 0x18722f7c10b02ad 0x17262fc82750b92 0xd5230ec7d90335 0x173c2fe48eb8c8e) (w 0x140c2c345cf831a 0x216c25945fd89fa 0xc1c016830491db 0x23c626187aa91df)) (q (w 0x1522479c10b02b5 0x2c40ac48f5840a 0xbec461862291ef 0x22bc26f48f9857a) (w 0x23f6275854691f7 0x136a47fc1b90489 0x1ba432f49018986 0x19e2482c6851207)))))) (q (q (q (q (q (w 0x241e33786798dbe 0xfda484c37f07ed 0x213c339490b86f2 0x1dfa486c4670a16) (w 0x1d52487c751065e 0x243e4878335065a 0x134e3c184d30ea1 0x146a488c3c30955)) (q (w 0x109c3f249138372 0x142a48bc7f9122b 0x246e3b189198a42 0x148448d889f0ae1) (w 0x131c3ad489f8ec6 0x131c3b1491b8986 0x247e2718764923b 0x248e26389218ece))) (q (q (w 0x1d82492c2990115 0x140c2c24927898e 0x80c121492989fa 0x24b634786f09257) (w 0x24be18f82770609 0xfe41cd83d50835 0x174c35b493187ee 0xbc2a484f09267)) (q (w 0x24de2408784926b 0x24e610d82270a91 0x24ee28083dd0ac1 0x24f61ac835b0835) (w 0x1a8a49fc5910b59 0x20742d749418dd2 0x7bc17e49438ad6 0x6541744945862e)))) (q (q (q (w 0x1b443604947831e 0x252601480648d83 0x1af2433c8670d45 0x5bc0aa494b8dd2) (w 0x175c363416f815a 0x1e6c0d387e48d8f 0x253e4a586b0929b 0x137a35ec8b50d79)) (q (w 0x1b2c2d748b59052 0x15bc433853c92a3 0x16dc2e886e090cf 0xa7418345d18d9e) (w 0x23a43664953852a 0x255e31086da92ab 0x55a4acc1f70485 0x1b5c2df495b821e))) (q (q (w 0x63400285f312bb 0x258624785ac92bf 0x1b2a35fc6df0d7d 0x16d24b1c57b1296) (w 0x11540454965861a 0x259e1d180228117 0x124b4c1770e45 0x55a2dfc5c10b7e)) (q (w 0x1a8c29d45c182e6 0x23a435945d98bb2 0x15f2359c5b90d47 0x112c25f496b8b22) (w 0x25be26287d292db 0x1f224b8c4c50f2d 0xaea4b9c4c1098a 0x175c31b4975834e))))) (q (q (q (q (w 0x18de1e085448baf 0x22d44b0c2d512c1 0x69c28648b5891e 0x13be27e84ee92ef) (w 0xbec4bcc62f0db5 0x174e2e9862692f7 0x152a313c3c507f1 0x25fe016897d805e)) (q (w 0x1f1a4c0c3c107f1 0x22341e089838986 0x20a42d74985898a 0x16ba4c4c4df130f) (w 0x131c3ac498b8a42 0x22441e0898d898a 0x6740f48246931f 0x264e10282429323))) (q (q (w 0x15fa4cac40f0ae1 0xb40ab499784de 0x266e08684b29333 0x1d424c1c4c51305) (w 0x131c3b2499d898e 0x1aa635c86a8933f 0x88610d82210485 0x1a7a4d0c1d30485)) (q (w 0x9bc17d45d38ba6 0x1a9636f86a49347 0x269616a81770e49 0xbe24d3c26100c9) (w 0x13143d449a98bae 0x26b626087ac9357 0x1f9a4d7c4c10fc9 0x13143e749b18982)))) (q (q (q (w 0xb5426289689367 0x199e36b866692d3 0x14844c449b58c8e 0x1b5c32b4989881e) (w 0x26de1e084b28caf 0x1ac24dcc54f0b71 0x10dc25949bb91b6 0x26fe2a7856e937b)) (q (w 0xfe24e0c6d10d39 0x266412149c386fe 0x271e2288360938b 0x138c31486c70afd) (w 0xb412146c7857a 0x197e41a865e9393 0x20d622983a306c1 0x19ba4e5c44b06c1))) (q (q (w 0x12142d649cd8dbe 0x274601783f4939f 0x19a4e9c207048d 0x27560358261004a) (w 0xd54002895d0c8d 0x1fc00c801512bb 0x59c06080c30106 0x99c136895e8183)) (q (w 0x275e151859e82cf 0x276601e83270269 0x161a4edc10d02ad 0x9f418549dd89c2) (w 0x2786190830893bf 0x133e3c184cf0f09 0x1f42276c4fd09d9 0x13143c149e3898a))))))) (q (q (q (q (q (q (w 0x12ec1ad84bc93cb 0x12f620784dc8977 0x1aea4f3c02f07f1 0x10dc23a49e98d1e) (w 0x27b622b858493d7 0x6324f7c3c107e1 0x97412145c98b92 0x27ce2f584d893e3)) (q (w 0x27d625983d7095d 0x13ba4fbc27d0b19 0x164442649f98a26 0x27f641d84d893f7) (w 0x127c4ffc6790dd5 0x280e2608a018b7a 0x281600b82d90185 0x12aa503c3ab12b9))) (q (q (w 0x14e2504c4af005e 0xe640124a0b8a9e 0x283e47284dc941b 0xcbc0a64a1188ce) (w 0x107c4ae4a1381f2 0x3b42514a158852 0xa8c1824a17875e 0x3ac0a64a198536)) (q (w 0x20ac2d74a1b865e 0x11e2415c521091e 0x26841234a1d86fe 0x287e37585bc9343) (w 0x1362510c3a907e9 0x196a511c4a1117e 0x141d985cd0c86 0x289e0ba8158944b)))) (q (q (q (w 0x21c24f4c9e90d19 0x9f42c34a29805e 0x148c205856a9457 0x28be0808156945b) (w 0x40c0ab4a3182e2 0x28ce0568a268207 0x241626e890507d9 0x28d615082950b11)) (q (w 0x19c6338882709b1 0x1cda413c4030ad5 0x58c0b4875101fe 0x277e10489de946f) (w 0x136251cc40109b9 0x5e40a84a3b891e 0x5460bb8150947b 0x28fe34a84e90a0d))) (q (q (w 0x119c2de892d0ce9 0x21fe43f8a12925b 0x29063a8877f121e 0x290e36e86df0dd5) (w 0x291e2d98a458b7a 0x193c1aa4a498b1e 0x574070871a8c9f 0x119c1668a4b817a)) (q (w 0x1a1c33785ad09b2 0x16cc36e86df0d9a 0x29362c7845308b6 0x23436e89cd08cd) (w 0x27362c78a4d0b66 0x2102526c3330ef9 0x29024fbc9f709c2 0x29063a884cd02c6))))) (q (q (q (q (w 0x1c6c247878d13ee 0xd8c04680af0162 0x163c229847308ea 0x19ac2168a2293ef) (w 0x23c00285cd0c86 0x1c6c52081630126 0x1da43c084750926 0x3e4260845d087e)) (q (w 0x1c6a047c77f0ea2 0x23c04680af1482 0xfd40bc841a811f 0xd6c04780b102b2) (w 0x16f446f869e811f 0x1c6a049c5210a0e 0x11ec2478475015e 0x27dc2c4827d011e))) (q (q (w 0xccc524408f8aea 0x258438d80ad0ea2 0x16cc36e86df0d9a 0x163c3be854d0982) (w 0x16ba46fc45308ea 0x1e342908507107e 0xb5423c836313ef 0x293c23783f8949f)) (q (w 0x1df423d84930e36 0x293e46f858509c2 0x1e32528c6ef0b79 0x20242b540938126) (w 0x141c34c86e90d62 0xd8c3c6854d0a42 0x16142708a4f08e6 0x23e3c3808f11be)))) (q (q (q (w 0xfe2450c8a10a0d 0x250a047c08f070a 0x1df416a85210806 0x290246fc71b0a9a) (w 0x1c6c46f827d0162 0x11ec22984930b12 0x1e3423c8473011a 0x1b9c41b84d691bf)) (q (w 0x148420188a09287 0x19d634786749483 0x24b605383331259 0x293e2de8a430b71) (w 0x27342c284e11481 0x27362a684cb06da 0xe0c46f8785126e 0x1e343c3808f0f06))) (q (q (w 0xbfc2eb86f2811f 0x25e42dc48df8b7a 0x1dfc487831705f6 0x3a408682650222) (w 0x115c2c481070e6e 0x153404784b30956 0x11cc1e28382811f 0x29561e2878294a7)) (q (w 0x24dc3c3878d139a 0x114c52983c70f0a 0x23e04785410b0a 0x55a2a0c1550ea1) (w 0x295e3a889cd82ba 0x1bcc314c6450c51 0xfc252cc5bd0572 0x29761b18a5b87f6)))))) (q (q (q (q (q (w 0x1b7436f86cd105d 0x16d252fc58f0b66 0x16e2521c5bd1486 0x2986346868f0dca) (w 0xc5c17d4a6389b2 0x299e1fa878294cb 0x15ac534c9e909ad 0x29b60bc815894d7)) (q (w 0x2002537c21f0ac1 0x16cc36e86df0cc2 0x29bc2a583a90a9a 0x11cc1b1837f0f06) (w 0x114c2c7878b06b6 0x198604784eb0b0a 0x152c28a83c50701 0x29be0c7821f0a66))) (q (q (w 0x18a415e4a7189d6 0x1984538856094e7 0x23e047878b06b6 0x167a330c38308e5) (w 0x29c62c2858d0536 0x11ec2394a758f16 0x14845208a6b06c6 0x1e341fa87830806)) (q (w 0x1e0c1b68a4094ef 0x1e3453b878507ea 0x153453a84e10982 0x23c1b083dd07b2) (w 0x6f41624a758f16 0xccc13e877c94ef 0x6440de4a79921e 0x12ac3c34a7b858a)))) (q (q (q (w 0xd841f083d914ea 0x29aa53ac78b011e 0x29c253ec9370806 0x23c53a8a7f89d6) (w 0x22fc26d408f8f16 0x2a061ee83f494eb 0xccc074815d1165 0x1a2c2de84a109b6)) (q (w 0x1ae438d86ef0cfa 0x29ac22e86b7091e 0x1e0c2018a7d0ad6 0x23c20e854d1502) (w 0x22ce3c685210982 0x1c6c057838308ed 0x29f4535847b091e 0x1df41fa87830806))) (q (q (w 0x13042a683dd1166 0x1182459c78d0a42 0x100c1b6856b1376 0xb340468a4a9377) (w 0x1a2c2d7846509ba 0x1adc35c86d30ce6 0x1e0c1fa83fb0ad6 0x11243c289371376)) (q (w 0x22cc1b08433089e 0x10742a6878b0a42 0x1ade260878d011e 0x3a408b81390e6d) (w 0x2952459c15d061a 0x153449b85211376 0x10cc3c284c1083a 0x23c3c583d906c2))))) (q (q (q (q (w 0x53235bc6b70f1a 0x26ec5334a4b814e 0xf641ee89370a42 0x10d43c283610986) (w 0x1e2c35b8787086e 0x1e34047841d0a9a 0x21a643485bc8d6f 0xd5434986d70c8d)) (q (w 0x136c0a384a08c8f 0x1bac34386770b7a 0x1b7436d86df0dd2 0x1bae2908506828f) (w 0x26ee34488d908c9 0x12c252ac2e10589 0xf641f0854b005a 0x299e275843506c2))) (q (q (w 0x12843bf82f10b79 0x1b9433b82090b72 0x1a1434786e90de2 0x1e0c20184d70d1a) (w 0x126c20e84391196 0xbc6275854b0982 0x11c426d815d01c1 0x14cc36f85150d0e)) (q (w 0xa942d981910dba 0x19de2c785310b3e 0x1b762b586a30b65 0x66c28b82790375) (w 0x82413f4a7d8a66 0x13ac28b81b71503 0xb245404a838322 0x2a0c0ec851d08e2)))) (q (q (q (w 0x161c53e8191115a 0x1c6c3c184030cee 0x11ec49b848f1196 0xf742ad854b05e2) (w 0x15343c5836107b2 0x130435b84eb011e 0xfec34284d685e3 0x118433683f50dd2)) (q (w 0x2a0c0ec851d06c6 0x152c260878b14fa 0xe0428a467789d6 0x29ac540c51f14fb) (w 0x19da541c7830806 0x10742a68a83078a 0x161c49b87850982 0xbc42198a6f089a))) (q (q (w 0x1e2c35b84eb011e 0x145442e851c85e3 0xbc453387868cef 0x23e3c586b7011e) (w 0xbc631886df143d 0xf141fa463185fa 0x1b7e1fd8a208d6f 0x28fa42ec3b707e9)) (q (w 0x28542e585230d06 0x119c2148009000a 0x1ba4350866d08c2 0x135c34686850d1e) (w 0x19b6201836d0986 0x135a51fc0f90945 0x2192533c46711ca 0x1b4434e850706c6)))))))) (q (q (q (q (q (q (q (w 0x1d4419985bd0dda 0x8243bf48658f16 0x2b424c4a6f8656 0x141c1b1847308f2) (w 0x16f437686d10d3a 0x13842a4886514de 0x1e2c1b083b70a8a 0x824487469d811e)) (q (w 0x11e405784988ddb 0x103c37e486588e6 0x11ec24c84d71466 0x16f437680b108ea) (w 0x1ba435c86850dde 0xd8c28386990d3e 0x130434e877d10ca 0x151427085490a42))) (q (q (w 0x23c3c58361076e 0x1e1c01689f48d3b 0x23c1db85490d3a 0xd5234ec78b06c2) (w 0x1a0c1b3864d8c9a 0x63427085fb0a0e 0x16542cb81cb0b0a 0x20bc2d785710b1e)) (q (w 0x1a3c36a86a10d76 0x29ac26b85590d1a 0x11ec376c4030a42 0x1a743c189e50cc2) (w 0x1e343c487690f02 0x1a763c583610792 0x1612377c4cd0b79 0x2324302486589c2)))) (q (q (q (w 0xac40e381ad06aa 0x14242ca836906e2 0x20bc2d785bd0a0e 0x1a3c36a86f10d42) (w 0xfd41fd84d70d1a 0x24dc3768783076e 0xf243c487690f02 0x1e14264878d0a42)) (q (w 0x1e2c53884e106c2 0x24dc37646f18d3a 0xf6c1fa8783099e 0x1bc43c383bb0956) (w 0x1e243b487810d3a 0x1e2c1b083c90f1a 0x133e41485a88777 0xd5234ec9430b79))) (q (q (w 0x1a3c33f46f1936a 0x232608884b28cff 0x3a418188df0efd 0x9942a484b303d2) (w 0x26d605382b89287 0x19b2537ca530a89 0x214c3c6466d8aae 0x200432f882e9507)) (q (w 0x2a162ab8a6a8cbf 0x1a14543c87909ad 0xd8c37386e91513 0x2902373c0930b7a) (w 0x1da43c089370cda 0x29063c2836d0f12 0x1dfa53cca790ea1 0x15d45204a8b8656))))) (q (q (q (q (w 0xd8c3134a418f1a 0x1bf4513871a951b 0x119c20780bd011a 0x1a1433984d709b2) (w 0x1a6434f86e90d72 0x1e3429089f70a0e 0x1b9c53c8a8d017b 0x14d45208783126e)) (q (w 0x1e142c4858509c2 0x151c01885448d3f 0x290605581588dcf 0x1da43c0866d0f05) (w 0x16da336c5350f12 0x1b8426c84a31166 0x20ba33dc6890cf6 0x135a367c6d10d9e))) (q (q (w 0x1b3c344867b0dbe 0x115c49b8a5f0cda 0x15d434f858f08b6 0x19b63c2878d0776) (w 0x29ba178c2f105f5 0x243c04945818b02 0x1bac3c6467b815a 0x1a3434786a10d3f)) (q (w 0x19ec38d848f09ae 0x152410483f507f6 0x11d4239836314a6 0x1614270808f0cc2) (w 0x1bb42018a848cf7 0x28f437e468d8a42 0x1a1426c8889146e 0x1a643be86e90162)))) (q (q (q (w 0x2a344fb869f05aa 0x29e40b189fc8d9f 0x1a343c186cf0ea2 0x1e343c487690f02) (w 0x19ec23d88250e36 0x1e2c2c2858909c2 0x19ee33683bb06b6 0x2bc367ca4d0ea1)) (q (w 0x2104247871b015a 0xd8c270878d0126 0x160423a84730b1a 0x23c33d858f08a6) (w 0x2f22c0c66d0776 0xf044a18a7910b2 0x1da43c0868d0f06 0x16243c6808f0f12))) (q (q (w 0x1e1449b858509c2 0x197a05ec5810f0e 0xea43c1836d126e 0x163c22b84ab10ae) (w 0x1e1c3c683bb017a 0x198205ec7850b02 0xf1c255465f90ae 0x1e1c05e866108a2)) (q (w 0x250a336c3bb0b02 0x12cc181810d121e 0x23c33683c10a92 0x19b62c485810f0e) (w 0x19b422984570cbd 0xeec2c08787017a 0x1e1c1e0899a817b 0x2f44f2899d0982)))))) (q (q (q (q (q (w 0xeee41b8698817b 0x1606377883909b5 0x197e2de89ff0941 0x11ca336c323060d) (w 0xc447e467b86fe 0x23c346c4eb0a8a 0x67428440bd817a 0x166e281859a8d33)) (q (w 0x1672288c4ff0a21 0x140c298459d8a06 0x167e281859e8a63 0x14ca297c4ff0a5d) (w 0x14042b0453389fe 0x1576280855c8ac3 0x20d22afc5010abd 0x115c4eb46e98a06))) (q (q (w 0x7ce0c381f28ddb 0xeca1bbc34906ed 0xd2c1d843b38696 0x7d60c381f48763) (w 0x9ca13ac18904e9 0x6140d642738312 0x10be1a6842e835b 0x7c2216c34d0859)) (q (w 0x6140d841f1830e 0x6be0c281ae8363 0xdca1bac34906e9 0x62c27343738692) (w 0x13960c584e489cf 0x284a274c18b09d1 0x130425146ef899a 0x20de4b4898c906b)))) (q (q (q (w 0x289241cc3331495 0xcac47c48418696 0x22ce2618a1090b3 0x241247cc34b140d) (w 0x13044fe48fd898a 0x250e1a68a14920b 0x288a4b4c4c314cd 0x131c2c0499b8982)) (q (w 0x172e2e580048b03 0x122e6c5cd0009 0x171400245c38b86 0x162e380048b8b) (w 0x6322e3c5f30319 0x17dc0c645f38bea 0x17de2fc818c8beb 0x7420c6c5fb0319))) (q (q (w 0x184410b41d18c0e 0x17e63208336842f 0xd5219bc63f066d 0x192c1aa45fb8c92) (w 0xe4632a839086ab 0x16f21e9c65d07a5 0x1b440e845bd8de6 0xe46368839083a3)) (q (w 0x179a1e9c6b907a5 0x19142f145e78d1e 0x17a632285e88bc7 0x17fa303c6d70d25) (w 0x1b5c30445ff8dae 0x170e36c85c28c13 0x17ea2f9c6d90be5 0x1b242e245fb8db2))))) (q (q (q (q (w 0x17d636485f48b8b 0x122eec6af0bb9 0x1abc2fb40058d5e 0xd5635783548bef) (w 0x19322e5c6830b95 0x190c30246118d06 0x183e321860e8c0b 0x173230cc6430c31)) (q (w 0x190c2fc45cd8c86 0x139e1a784e68bf3 0x13a2272c34f09c9 0x13d427344e9869e) (w 0x139627a84e489cf 0x13c2274c4f509d1 0x76428844f189fa 0x18fe28186ec8a23))) (q (q (w 0x2512320c4d11071 0xb449a4643865a 0x1926268892c8c8b 0x2992325c36307e1) (w 0x1343c1464d81e6 0x1976434856e8cab 0x119230fc5cb0c3d 0x27b2341c5ad11ba)) (q (w 0x11342c6468f8896 0x1aa452846938b0e 0x1ae63c78a0b0d5f 0x3cc2dc88c70945) (w 0x3fc0ab46c9862e 0x1b5e20e88648da3 0x162236cc3d707e9 0x163c51546ed8b3e)))) (q (q (q (w 0x20e648487828de7 0x146a432c41d0b11 0x153c52748c7833a 0x153c32e48dd8f1e) (w 0x21f42ea814c8cbb 0x1a6e474869a925b 0x24d6250890708c9 0x16ca341c09b0d05)) (q (w 0x23a424f85790a6e 0x275e10f8560928b 0x27de2a289ed8a96 0x11cc33d83ef09de) (w 0x27fe04d846487df 0x1a0a443c265110d 0x17442d6468385aa 0x281e08784b08ba3))) (q (q (w 0x284646c888108cd 0x290a509c02f095d 0x155c4244a158a9e 0x21a42b54a238ab2) (w 0x28962a7856a90d3 0x11d24fbc3c113ed 0x3b42504a37883a 0x3a41328306947b)) (q (w 0xd4e1a9842c9487 0x10b2525c78b0335 0xebc50046f18de2 0xdde00683769403) (w 0x147c526c19d0a2d 0x294e201869c949f 0x54a52fc0ad08e9 0x5143a84a6581d2))))))) (q (q (q (q (q (q (w 0x107425184db14be 0x21f45008679116e 0x127a533c3af143e 0x13ac20e85450752) (w 0x16445234a6f817a 0x29e62a6808f0f22 0x14ac2b881cb0b55 0x16ac29084e4950b)) (q (w 0x634145828f0af6 0x155c3088695150a 0x121c2d985b70ab2 0x206c47489330916) (w 0x287c5288a530d82 0x2a362018591119a 0x1cc03c82cf0571 0x7140d688f9031a))) (q (q (w 0x24c284855906de 0x1484274856b0ae2 0x18443c686010d2a 0xeac53784a10bf6) (w 0x19e4499848b090e 0x294c50186291382 0x16f44668a1f14a2 0x2f420e8a790806)) (q (w 0x1e043b48a8d0f22 0x16ca537c78f0f12 0x16445468a798a9e 0x1e043b48a1f11d2) (w 0x10f42394a8f8f12 0x2a4e270857a9523 0x1e34275837d0a29 0x1e3c2b5851f0a42)))) (q (q (q (w 0x100c5288a671266 0x165c16785aa952b 0x15c40e281ad031a 0x24c290836f0a12) (w 0x27043b487890f1a 0x294449988cd1036 0x184427084eb0c02 0x15642ab86e70bf6)) (q (w 0x1e3c5378a950a9a 0x100c3c0878914ce 0x24dc243848b08f6 0x123c38d8a8f0f22) (w 0xdde1bb83ec8127 0x16ca049c09314a5 0x13ac2a24a678b2a 0x2a3e1be851a94df))) (q (q (w 0x11842338077085d 0x2a5e1e384b0952b 0x19a405e838706a9 0x1e242308a95083a) (w 0x66a54ac7910f02 0xd8c23b4a99864a 0x26f408384be9537 0x22be45784d8953b)) (q (w 0xd6405e4a9f8b6e 0x2a72550c78b14fe 0x2f41e3835706b2 0x14d45464a9d886e) (w 0x1e443b487810f12 0x29e62c88a78951b 0x23a43c88a8d0f1e 0x41c4de4a8d943e))))) (q (q (q (q (w 0x5841d487371547 0x297c1b187511002 0x136c546843708e6 0x100c43e8665116e) (w 0x24c3c3893708f6 0x24e529848f0e36 0x79a546c111152d 0x24940714a97803a)) (q (w 0x87c1ab8560954b 0x13ac537854b011e 0x2aa62c78586954f 0x2aae28e83970a2d) (w 0x29ea4ddc9bb09b1 0x167a53dc59f0a62 0xa5c14042a38546 0xc2c557c309155b))) (q (q (w 0x22e645c814c9563 0x824559c1050611 0x2ade52285b6956b 0x12bc2c480e911ad) (w 0x2aee1b684609573 0x2af619081ff0611 0xffc55fc5570ad5 0xd641be8a9087ff)) (q (w 0x28de0468a369583 0xb12561c4e50af1 0x13845544ac584fa 0x12dc25a83609553) (w 0x152c1f089d6958f 0x20ec26d49d78a8a 0x5c60b881569593 0x298618b8a6109b5)))) (q (q (q (w 0xa0a565c1bb0a2d 0xb2e16582c9052a 0x201a430c44910c1 0x12aa403c45107b6) (w 0xa041824acd8876 0x58c04b88b2959f 0x171c30481f095a3 0x2334360857895a7)) (q (w 0x2b5e28f851495ab 0x2b6626c88bf0945 0xc1255dc4271575 0x29aa56dc27d03fe) (w 0x53256ec4030a9e 0xf6c1b04adf812a 0x2b8e2018a2495c3 0x192572c64709d1))) (q (q (w 0x10e42c24ae78082 0x2bae13e8a7695d3 0x171a576c14b0941 0x2bc62748aef8c0e) (w 0x118424f83a90c95 0x2b32325c8db117a 0x2b364fb89d706b6 0x1502579c3c107e9)) (q (w 0x1284046814301d2 0x57433a867f08ca 0x15061bf85148287 0x50e43e814313f9) (w 0xd441ba4af5884e 0x1734420865306a3 0x127c250801100e6 0x141a008c46508c2)))))) (q (q (q (q (q (w 0xfe2039c36309c6 0x195c1d943758752 0x113442b43b391d6 0x120c4ff444d88ae) (w 0x103c0b584da93ff 0x2be65108a0295ef 0x15ba566c3c11599 0x2bf626d8afb93d2)) (q (w 0x20e257fcac70961 0x109c00848398126 0x1e0c1e289c28023 0x1adc3c14b018126) (w 0x1512582c0931607 0xfec2b5854d078a 0x148441986b1160a 0x1e0c580878d09de))) (q (q (w 0x24ec5794b018126 0x2c162a2854b043e 0x1e4457a8af30f0d 0x2bd63c280930f06) (w 0x2bd434ec3fb0d39 0x16da57acb01126e 0xe7433b4b018b22 0x2c2636d8a78960f)) (q (w 0x2c363c78b0b9066 0x2c32414c82909b1 0xfc257ac79115ea 0x17ec3284b0d8786) (w 0x149c0d18508961f 0x149e1e088088347 0x2be2325c4270c95 0xfdc1bc80bd083a)))) (q (q (q (w 0x2f61bc80bc95f3 0x288450586d7093d 0x2c461eb89c69443 0x13ac4118b071071) (w 0x24c3c1837f0f16 0xdfc4198a889073 0x50a544c0930f06 0x2a863c28aa1083a)) (q (w 0x16cc1fd858f1441 0x1b6c33f86a509ae 0x20cc43e8a1f0d0a 0x1e0c550878f0a9e) (w 0xf045534a218126 0x139c1d886b89543 0x165447586070cae 0x135c2d984090816))) (q (q (w 0x153c41986850db6 0x28843c38aa10f1e 0x1e043c485051512 0x2bd42ba80930f06) (w 0x8440e582548caf 0x1e3c46e854f0ada 0x102c3278af90c32 0x16bc1fd840f0812)) (q (w 0x1a1435886cb09ae 0x1e2454188330b2a 0x148404987830f02 0x2a7442b46198f1a) (w 0x163c54146b9886e 0x10dc35c84ed0b0a 0x24c3c186190f0e 0x15b230cc65715ea))))) (q (q (q (q (w 0x28860c685b90422 0x142430881c71446 0x16bc27084090816 0x1b6c4e0858509ae) (w 0x165c34286b10d96 0x233420e841f0b1e 0x1e240a18a831066 0x1e3429087690f02)) (q (w 0xfc41b18a948287 0x19d426b83fb0812 0x20cc43e85950d0a 0x1e0c3c383c11506) (w 0x173a1f8c5750126 0x15b42d782110396 0x1b2c204840b0c9e 0x29ac2cb85950d62))) (q (q (w 0x153c541883311ba 0x1e140a183f10f1e 0x195c3c685210c32 0x2bd43b487810f12) (w 0x21f433f84a28287 0x18661fd86b687e3 0x2be205ec0bd08e5 0x295a32bc78b10da)) (q (w 0x136c32b86fd02ca 0x10cc25080e90c32 0x21f433f80bd083a 0x1e0c3c286b90f0e) (w 0x50c23d8af50126 0x1ac42d0856a817b 0x153c0a388330b66 0x19ec20e88390f1e)))) (q (q (q (w 0x1ff43c3890907f6 0xdfc23b80ad0ea2 0x1c6c23d80930f06 0x2f20a3c937091e) (w 0x2f60a184811076 0x714285800d06e5 0x18442fd818d0ca2 0x16cc20482110b2e)) (q (w 0x1b6c4e0856b0ada 0x20cc46688dd0d62 0x1e2405e878f0a9e 0x120424587690f02) (w 0x1e342908093090e 0x24e57a8143028e 0x55a05ec3b7102d 0x51e1fc8143805e))) (q (q (w 0x1cda32bc29704fd 0x27440ab46b982e6 0x20e61eb89ca902f 0x20ee2b589e909b9) (w 0x137246ec36310f1 0xfd24e5c8b710f2 0x10f252bc3fb0786 0xe8433b4a838892)) (q (w 0x133c26e4a898a2a 0x5600a80be899f 0x15c254ac3dd06c1 0x103c25e8a9d93d2) (w 0x2a9e1bf8b0c9543 0x118257ac42708c9 0x109c3414af9884e 0xde423946838b22))))))))) (q (q (q (q (q (q (q (q (w 0x2c4e13282c4961b 0x12f258aca690ae1 0x2a7a58bc40f15f6 0x148440f4b1982d6) (w 0x10941558272903f 0x186c27285790af6 0x288c2e785c70d2e 0xaae2c885d084e7)) (q (w 0x14ea212c56709ad 0x1654511456783e2 0x14a4139461b8b2e 0xc6c18c83170a56) (w 0x16cc2d685a9105e 0x252c2c885b714f2 0x206c34388e90d0a 0x23a458042738d12))) (q (q (w 0x16ba58ec6871637 0x15c258fc52b05b2 0x1282590c40b0a52 0x13ac33b4b2381e6) (w 0x167c0ca8560964b 0x2ca6121877c964f 0x23b61e188ed02b5 0x130c3cd8799021a)) (q (w 0x1e8a595c9710982 0x2cb62a6854f0a92 0xc2a597c0ad0e39 0x13c3be4b31840a) (w 0x2cd624789049667 0x1e4c19689f10ef9 0xc5c59685b8966f 0x123c5974b2d948a)))) (q (q (q (w 0x2cac5964b2f91c6 0x1e4c07f8739005e 0x2cb6085802d166e 0x1bfa59bc4eb0a95) (w 0xc5c2dc4b2d965a 0x14a42958a229673 0x93c4e4877c9677 0x2cea59ecb2d0492)) (q (w 0x29bc18c87a50842 0x148430d87a10b6e 0x15bc2b8854d0a52 0x1e8c3ce876b0f2a) (w 0x2cf42b8852b137e 0x1a1c474868b1266 0x1e6c25084a30752 0x1a1445e80e9021a))) (q (q (w 0x2cf6596840f09b6 0x2cf659e80ff0e71 0x2cf4260810d0f35 0x3fc0b58738967b) (w 0x1e82596cb2d167a 0x1fc59285cb06d6 0x641c880bf06c6 0x2cec3d1818d070e)) (q (w 0x153c2ac861b0f4a 0x16e42ca85910b2e 0x1dac3ca879f1632 0x1a1c47486890f3a) (w 0x137c34885e3140a 0x1c740b98739081e 0x5e437f808d02ee 0x55c0ae815b165e))))) (q (q (q (q (w 0x93c4df4a05965a 0x80c3d1877d167b 0x281259fc3090412 0xcfc59f8793062e) (w 0x103c26f868b1266 0x5cc39c81790dfe 0x55c0ae815b165e 0xc2a502cb2b165a)) (q (w 0x1543cb4b2b8412 0x2cbe07a85cc965b 0xc2a59fc0f70b95 0x66a5a0c309052e) (w 0x4241844b438f3e 0x2d1e0268752968b 0x161256bc4e115ad 0xc225a4c4530892))) (q (q (w 0x6fc1234b4b840a 0x2d3e1038b4d9342 0x5945a8ca050ea5 0x2d562ba89f896a7) (w 0x127a5abc81b0b51 0xc1245fc4d9117e 0xe443444b5984f6 0x6600c816d09ba)) (q (w 0x19c03581dd1419 0xc9c1928b428723 0x16bc41f850a96b7 0x29bc27589ec907f) (w 0x2d762d085b293db 0x8fa36bc6d71415 0xc7c5a14b5f836a 0xc3458e4b618642)))) (q (q (q (w 0x16442bd8265060a 0x252c27084eb0f4a 0x2d1c3cb4b638d0a 0x20d43cd83c1021e) (w 0x2d1e45e83a901d2 0x16ec5a3868509b5 0x9241278b28968f 0xb941738b429653)) (q (w 0x2d9e1bd836096cb 0x246a5b4c3f51319 0x1cca5b5c98d1386 0x9944bd4b6d82d6) (w 0x15344bdc5890b72 0x9021f7c54907de 0x26fc4ce819d0492 0x204449986430a1a))) (q (q (w 0x1b6c37189230c5e 0x267c27689b90d1e 0xb43aa831707de 0x1ccc48e83630222) (w 0x2b1c0748b6b08e6 0x12ac259845108ae 0xd8421883fb0b76 0x249c48d898d1122)) (q (w 0x104c448898d0786 0x9065b4898d0822 0xc5c32189791371 0x24760ce851c87df) (w 0x224242ac8551315 0x9044bcc98d0786 0x262e4e085088483 0x223e448888f1319)))))) (q (q (q (q (q (w 0x23ee20788fb1371 0x106a4cec4b31121 0x26744e88b6987b6 0x263444783790482) (w 0x22444c689111236 0x223e4c688910786 0x15aa488c26f0af5 0x16442908579129e)) (q (w 0x11ae2358862933b 0x26725b5c31711f5 0x1d9c491840f0a9e 0x267c447841d086e) (w 0x90437c88911236 0x223e1ee86b68483 0x246c493837906c2 0x248e4c7898d0a8a))) (q (q (w 0x87c491893b13dd 0x10c427785450a96 0x22444c6891b086e 0x201c2394923931e) (w 0x25ea4cec85713de 0x1d54277854d062e 0xb4088854b0a92 0x16ec1ed8361089a)) (q (w 0x1ccc4c784b301d2 0x246c4ce8379158e 0x249c448898d10ae 0x263c49184b313a2) (w 0x1414448898d0482 0x11362a6856e8483 0x263412089c30ec5 0x1432120c91b12f2)))) (q (q (q (w 0x131c12048578ba6 0x22461a282448483 0x11da48dc3450485 0x112c57049239506) (w 0xe4c493c4b30962 0x9fa4bcc3f907ea 0x25ee2c685850536 0x246a4c6c02d1699)) (q (w 0x11da4c7c159005a 0x16d2430c3f710c2 0x3fc2e045558aaa 0x267e1bf8b4c933b) (w 0xbc541c02d07f2 0x276c1204ae182ae 0xe0a5b8c97316df 0xe0e23c8475072a))) (q (q (w 0x16325b9c4370b19 0xa6e21b85850536 0x16325bac20f12bd 0x2dde21b829b04fe) (w 0x26e25bcc2031561 0x22445b84b7b8d46 0x25cc08682409123 0x5cc5b5873e96fb)) (q (w 0x24fa5b5c15d098a 0x144c276493f906e 0x2e065bb87fd16ff 0x26e249fc48f127d) (w 0x9bc18b82bd12ae 0x2e040b9896f0e7e 0x16ec3828b6b08f6 0x2dc44b984c30f8e))))) (q (q (q (q (w 0x234448819d0552 0x1ea45be824102b6 0x2622448c9e3098a 0x5e44484957891e) (w 0x11a448c24116e2 0xcc1f082230256 0x81c2a482430962 0x25cc0bc8891078e)) (q (w 0xce1208b7d16e2 0x80c023c33f0611 0xce5b88b7d0066 0xcc4b88b7d1129) (w 0x130c26287c70482 0x4ae0dc82c88067 0xe4c47687d9124d 0x130c1e183f907ea))) (q (q (w 0x90408682410066 0x23b6229859e9123 0x2626120898f02b5 0xfd41bf80311699) (w 0x215c15e4b6b87ee 0x16343f4826f09c6 0x6fc276819104fe 0xd8c449837f08e2)) (q (w 0x81c01887e707f2 0x91412187ad033a 0x2342dd83451256 0x1f544c480b10f36) (w 0xcc26088910986 0x26240588ae10482 0x130401988910faa 0x902019c2410986)))) (q (q (q (w 0x22344b9837f028e 0x14740ec81ba90af 0x23dc12048918a2a 0xd040324989911a) (w 0xb54247885495c3 0x2b439388558b76 0x1e6c0d38159011a 0x1e1c42b89af1312)) (q (w 0x130444680330482 0x26261f0856090af 0x14325b8c37f0a39 0x2dbc42b4b8186c6) (w 0x2dbe1be836090af 0xb1a5c1c37f1121 0x6f40c881d50506 0x93c38442cb8596))) (q (q (w 0x18cc467823902f2 0x1e1c42b82410b76 0x7bc32184c10066 0x13043c380e90fce) (w 0x148445046338066 0x152c2a484e10a9a 0x224c0d386331143 0x27441fc83fb06c6)) (q (w 0x1e1c017802d08ba 0x13043d680ff0e86 0x9040858033021a 0x22861fd88a0970b) (w 0x18cc0ce83430591 0xfe41b188931142 0xbc016845d13a2 0x42c3d680ff0e86))))))) (q (q (q (q (q (q (w 0x53c0868b850f36 0x18ce260824110ae 0x137e4df89e909bd 0x255a449c26f0af9) (w 0x69c42a48a185aa 0x130401987870e4e 0x18cc0ad80ad011a 0x2c3c1b948558482)) (q (w 0xde45b449578692 0x12c40bc83f907ea 0x90431988570786 0x22545028855161f) (w 0x15f242ac2410c66 0x185411c4b858d7e 0x2e262608708970f 0xada5c5c4c10f0d))) (q (q (w 0x15043f64b8d84de 0x2e225c7c4fd09fe 0x215c1208179167a 0x7bc29f89410d62) (w 0xfec1d48047135a 0x1384018885707ee 0x225444883c51362 0xcc1bf82410c66)) (q (w 0x215458789af1386 0x18cc0198b8a8c67 0x218450e4633961e 0x11aa42ac37f1386) (w 0x13d44af446b8892 0xdfc28d4861869e 0x26b626287cc92bf 0x26be1d0839708ed)))) (q (q (q (w 0x56a4d8c1a709c9 0x2c3e319824116fa 0xd8423d837d0ff9 0x16242c784570b5a) (w 0x16ec41b82b904ca 0x2c44b8808d135a 0x18cc4b989f5095e 0x215c1208b0f029e)) (q (w 0x1ab435386291036 0x2ddc27084ed0a7e 0x7bc17583a90162 0xf1c4f1803313ca) (w 0x2c3c42b814f0966 0x1a9e31989730482 0x215a4d6c4c50e45 0xae431086cb127e))) (q (q (w 0x1a9c4b7826f106e 0x2c44b8808d0b76 0x2c3c42b80ad135a 0x26aa310c6330482) (w 0x12cc0188621008e 0x2c3c42b814f12e6 0x1b1a023c6330482 0x26ca310c5bb034e)) (q (w 0x278c27886211122 0xa0414b83090412 0x23401989e504ca 0x2c44b88857029e) (w 0x2c3c238841d0482 0x25cc023843712de 0x2c6c31146218c66 0x25542d546a7861a))))) (q (q (q (q (w 0x146428f85911602 0x20dc35382bb033a 0x146618688570b76 0x146435389751365) (w 0x279442b85bb106e 0xc1c10484f10066 0x53c04686210616 0x904058897110ae)) (q (w 0x10dc4b78b0f08e2 0x14663198973008e 0x188c310c6bf12d5 0x215c2dd88370572) (w 0x26ac137841d011a 0x25c421b896f0a32 0x11c1208b0f0162 0xbe2023c63312e6))) (q (q (w 0x89c2b045198b62 0x18ce23d8a9a8c47 0x14ba353c5910b55 0x227448546c7935e) (w 0x11c01988d2906f 0x234e4c289788067 0x90408787d91306 0x12c249fc047111a)) (q (w 0x25be464843b0896 0xc1c1868b7b137d 0x12c4225843b04fa 0x25c608783c31192) (w 0x2da4b9c33f060d 0x5e4383840f12e2 0x1f744c1885702ee 0x43c0ad84c3127e)))) (q (q (q (w 0x24fe023888d0482 0x25c612781790e0d 0x153c4df83170d65 0xcc4b8893f11e2) (w 0x1c1c20781730e82 0x11c261885702f2 0x234c3ee40338482 0x1f6444689830066)) (q (w 0x223408680470986 0x16d2019c0470482 0x112c21d404792aa 0x10ee0ce82388483) (w 0xcac133831105f1 0x215e2a785b48d67 0xe12446c2970505 0x1fc08e48d3872a))) (q (q (w 0x138c2bd48f181e2 0x151c1ec854a927f 0x13c02a86f887b3 0x1d64025870492ab) (w 0x25d6034897192aa 0x15c2269c4d30125 0x100c41d4983880e 0xcd419887529077)) (q (w 0x26ae0538464930b 0x1d6a4d6c04300dd 0x3ac39f49b382ae 0x134a4f1c7a90eb2) (w 0xc0c4be44d392e2 0x151c31183088607 0x26a42de462387b2 0xc0e181862292fb)))))) (q (q (q (q (q (w 0x26a62dd8a750945 0x66a4f2c25d0e25 0x95c0cd4a758fea 0x1ec40cd4b0f84b6) (w 0x1eb4195879a96f7 0x22ee45d875296fb 0x266a545c3311515 0xcbc3c94b898902)) (q (w 0x26143674b8b8666 0x42c10183088d9f 0x2e460858308930b 0x26164c28a4b03fa) (w 0x2a2c5c9c8e116f5 0x2814198832b130a 0x2e565c588ba930b 0x2e5e3b089590335))) (q (q (w 0x2e5c199895916c9 0xce44c286cf172a 0xb8c17282e70682 0x129c225843c92b3) (w 0x2e663b0819a930b 0x16aa4b1c9630b55 0x11e2a78521008e 0x14c62c386930a61)) (q (w 0x15ec5cdc6bd1601 0x2e7e0ea8244973b 0x20a42d641db83b6 0x88611083089053) (w 0xc125d0caab0701 0x2044284429d853a 0x2e262138b889747 0x8825d2c44b0871)))) (q (q (q (w 0xa5414e422183ee 0x229e05888a6853b 0x2e9e2dd824f162d 0x2ea639b81690e35) (w 0x2eae38f81690e75 0x1c9a5d6c48f0e29 0x103c4154baf891e 0x2d0a5d9c16d1763)) (q (w 0x28125dacb7b0656 0x3025dbc8a70656 0x159c3da4bb98132 0xd41e983a914de) (w 0xf242b085b9063a 0x182c303861109ce 0x17d42e3818d0c76 0x2cec58b82510bee))) (q (q (w 0x16442ca85290f6e 0x25842d78b1f0b2e 0x1a244a088e91036 0x1ecc342868b0d0e) (w 0x123c5d8840f1112 0x1e9c4a382cd0b76 0x256438f876d0f5e 0x229c5db87930662)) (q (w 0x2ec634b84e68acf 0xebc1f64bbb8b9e 0x1c7c0b6856687db 0x27122b3cbb712b2) (w 0x1c045dec17904ba 0x2edc3c98a8b0ace 0x164445a4567914e 0x2ede0878308914f))))) (q (q (q (q (w 0x2efe4a98281060d 0x2f063c383310f35 0x2f0e384804f0f91 0x1fea5e2c5910fa5) (w 0x16443894bc78b22 0x20a62dd88289793 0x159e2b383430bdd 0x1a0e24285bb0d05)) (q (w 0x1e1249ac5bb1269 0x2bd25e5c7990662 0x138c3d046718ce2 0x2f3e0ab86ce979b) (w 0x1bfa5e8c5bb1375 0x2f3a5e9c6fd0662 0x250a5e7c6cf0216 0x2d8c3d04bd58756))) (q (q (w 0x14842a682050a8e 0x26fc2b8856f0f46 0x103c26d868b1266 0x2f5e4958bce96c7) (w 0x151c27582730ecd 0x15343b184871106 0x15bc2908b3b0eca 0x1a2c4998571137e)) (q (w 0xa1c0b5840f09b6 0x97412b86f91732 0x1ccc5eb824904b6 0xbac3a787570ebe) (w 0x2f665e7822d0b76 0x92412e8b630dfd 0x264c5e74b638b76 0x1bfc00e806c97b7)))) (q (q (q (w 0x22dc26d83fb081e 0x2f6c3d189b90dca 0x2d8c1a3830d16c2 0x1ce438e895902c2) (w 0x2f3c2dd8bd90666 0x28bc38b4b618bde 0x2d8e5b0871d0666 0x2f665cc83331685)) (q (w 0x2de45edc10516c1 0x95c12d8bd904f6 0x2f3c4ac8323068e 0xc1a5b1cb6116c6) (w 0x2d841918b6317b6 0x2192517cb61145e 0x101c43348658b1e 0x5a45c44867875e))) (q (q (w 0x2d8e04d88b296c3 0x2e263b2854d11e9 0xc225edc54f0ec9 0x1e8c10288f5168e) (w 0x103c58b854d0a9e 0x97437f8163091e 0x2f3c2dd83470492 0x23ba5eec333145e)) (q (w 0x2f7618f8bdd052a 0x2f3c05d8b9f05d1 0x1e8a5cfcbdd145e 0x1a1c47489b91326) (w 0xc340b1848f09b2 0x2f3c2dd8b9f068e 0x2f625cfc333145e 0x2f745cf825704b6)))))))) (q (q (q (q (q (q (q (w 0x2c5a5cfc5ef179e 0x11d25eec48f02da 0x2c7c30d4bdf8166 0x24cc40d8b210b5a) (w 0x2f74444868b0d12 0x97437c82d5091e 0x28bc5e785bb0492 0x1d7c3ab874f0ea6)) (q (w 0x28be5eb85ef173e 0x2e264df8b890add 0x2f3e1ee839d0829 0x88c0c78195172d) (w 0x105c1ab841897af 0x10664b88750882f 0x15b25f0c40309b5 0x7c06f4be38a42))) (q (q (w 0x287c352853a97cb 0x2fa61d784a297cf 0x21a25f5c109095d 0xe8429948698a9e) (w 0x2fbe0f7853a97db 0xede1db888f14dd 0x8a4113813d0e65 0x1b262a685610d92)) (q (w 0xede1db83c513d9 0x2552447c3c70871 0x223c538495580d2 0x13ac3b0835906fa) (w 0x2f5c13e8aca911f 0x2e6429986c90eaa 0xd84349868f0a8e 0x1b26275876107b2)))) (q (q (q (w 0x116c364818f0ac1 0xe0421985850b32 0xf1c3ae84cb005e 0x151c1ec888f06c2) (w 0x13ac3b083a90062 0x27b222dc3b70eb2 0x14c4163459986b6 0x14cc56582790d93)) (q (w 0x7944aa488f8322 0x9fc0db851703be 0x223c2cf8b990b0e 0xd841ee8a7108e2) (w 0xa41c087510b32 0x1d643b082070412 0x152c537821f076e 0x1a21c0c4eb08b6))) (q (q (w 0x184c11c89710492 0x8240148751121e 0x116c2a581e9040e 0xedc46a83990726) (w 0xe04555819d06fa 0xd5c4f6438189d6 0x14740ec80310a66 0xe4e1c0882309d6)) (q (w 0x167a1dbc4810b51 0x9fa22dc5870d26 0x16660ca81b917ae 0xe4c2a583c512e9) (w 0x161c2cc875109d6 0xd641ce83a50b3e 0x208c28e81d90a66 0x8a411181950702))))) (q (q (q (q (w 0xe4c2a383d90ac2 0x2144528438189d6 0x95c121439389c6 0xcb407983f08b33) (w 0x208e4ac80e087e3 0x2e521cec39d0a65 0x214619582eb140a 0x223e240848f0e49)) (q (w 0x198235ec6bd0b69 0x142246ac473072e 0x14224aac6c3109e 0xa0c162469b8d36) (w 0x2f5e247871692eb 0x223c058898f1129 0x263e428832f17ae 0xcb44c7848f0e35))) (q (q (w 0x2fc60bb8a40931f 0x2fce195898f140a 0x136a5fac1fb0485 0x60437c8bf7881e) (w 0xc9c1a34bf982ba 0xa644928b99161e 0x22dc5fc8823089e 0x1d8c290850b0d42)) (q (w 0xd8c0ce81b30372 0x11d416384770592 0x1d84240875b015e 0x25645f988bb121e) (w 0x11ec2dd832f131e 0xc945cc46a185d6 0x81c1214823864e 0x263e1c087669177)))) (q (q (q (w 0x2b7a5f9c10b1129 0xdb4459415f82be 0x13b40da819a9167 0xe640114adf89fa) (w 0x16ba5fdc47701ca 0x102c2b1861b05a6 0x2ff626b85b70b72 0x2d0a5ffc4030f2d)) (q (w 0x39a5a1c25f04c2 0x2e7c5c54c01810a 0x2d961718b649717 0x26aa51fc4cd147d) (w 0x132457a44d189a2 0x191627e86449357 0x285a266c4cd1479 0x132c55d4a178996))) (q (q (w 0x20ee262883a947b 0x29c2430c18b10c1 0xd343784a719252 0x2aee2418ad08de3) (w 0x22821d9c34b0765 0x131456e48a182da 0x288e27c8a2295a3 0x186a56ec4f71675)) (q (w 0x103400c461b89f2 0x103626189fe8033 0x2f824ffc4c915f1 0x5e44ea4af5898a) (w 0x294e2628a5293ab 0x62500c4cb1401 0x5dc5fc4019891a 0x192e264864a891b)))))) (q (q (q (q (q (w 0x15a008c4c90021 0x167a264c5c50bbe 0x109c4cd4af9863e 0x3bc03f811a9677) (w 0x46e271850881df 0x298a5cfc3c112f1 0x1a8418b8a638b76 0xb8416e819a97c3)) (q (w 0x300e0ce824497f3 0x301627e85010dcd 0x292e17082dd1495 0x162a603c5bb153d) (w 0x21c2604c41d09c2 0x16ec4864c0b8062 0x145c5558532921b 0x22ce20188b2981b))) (q (q (w 0x90c2a781fb0ec9 0x1b4c499856b065e 0x16bc0d982dd1732 0x9140dc87630a42) (w 0x7ee19786a110a2 0x1be4121821d00d5 0x2e640fd83fb1112 0x16ec4ac82dd0e2e)) (q (w 0x16bc36a88b70366 0x6e43b185210d42 0x7ee1978851048a 0x165427483890c8d) (w 0x174415584d71372 0xd1c18685b90aae 0x22dc284850b03f6 0x1b3436a881111d2)))) (q (q (q (w 0x1a842dd85af0d96 0x14843af8757033a 0x214412281b90ec6 0xc41fa41fb865e) (w 0x1d6437c89f10557 0x17461fd8403081e 0x13a40e5829115dd 0x23a428485710b6e)) (q (w 0x153c2ac88111266 0x1a14345868704e6 0x1ccc2e884d714d6 0xb341a3830d1046) (w 0x1d7c3b1852103f6 0xcbc2dd87570e9e 0x6e40d9819d0d42 0x2bc20fdc851048a))) (q (q (w 0x206c4178b1d0522 0x27140fd45d18d12 0x191e018824283f7 0x100c207870507ea) (w 0xfec0fd8179163b 0x202c44a8384981f 0x90c018802d07f2 0xe1642882450372)) (q (w 0x1f6c608c9c91129 0x304e42882450372 0xda460ac1cb0c35 0x20142b8856b0b5e) (w 0x148448c882f1006 0x2c6430d8be0982f 0x1f0435085bb062e 0xd9400c4b198eee))))) (q (q (q (q (w 0x1c3c58f8b190a52 0x206c60b872d0f9e 0x1a2c34488111266 0x1a842dd84dd0d0a) (w 0x5e4607815d033a 0xe140dc81fb02ee 0x214258cc851048a 0x1640774c119822)) (q (w 0x14242b8821310c2 0x17a440889330092 0x1a1434582d905ae 0x137441d882b0d22) (w 0x304439287c70e0e 0x5dc0ce86a10b76 0x5e41c28521181e 0x304c12281fb02ba))) (q (q (w 0xd9c30d40599632 0xb6434288111232 0x20ac26e84cf1076 0x1c543a4873f0a42) (w 0xe1402c873d0e6a 0x16ec0b98177181e 0x9140dc819d0d42 0x1660fd815d10a2)) (q (w 0x15c42d783671829 0x2044499881b1232 0x20ec342868b0d12 0x1a842dd84dd099e) (w 0x1d3c3ab815d033a 0x9140dc87630a42 0x1640fd840310a2 0xcbc02c8759065e)))) (q (q (q (w 0x1b541b189ca81df 0x1a842dd85af107e 0x13721c2c52102ba 0x204445b891911ba) (w 0x1a842dd86cb0daa 0x1a142e88ba2907f 0x2f8426c854f0ab2 0x148435085bb062e)) (q (w 0x604423857091bb 0x72c34587171266 0x20fc46e84d9163e 0x1d3c0ae86a10b76) (w 0xe14290832f0ebe 0x15ac1b4861a907f 0x153c2d885d086d3 0x14242b8856b04a2))) (q (q (w 0x1a1434588111266 0x103c44482d9099e 0x5fc0be86f90e2e 0x1a842dd883f0e66) (w 0xcbc3af874f02ba 0x1d8c0fd819d0a42 0x16442882450372 0x3bc1c280ef065e)) (q (w 0x6e40fd80590ec6 0x21441978245033a 0xfec2018b0280b3 0x1a842dd84d701df) (w 0x14f20fdc32d00b2 0xfd42dc83a905de 0x2b8c2b5878307f6 0x1640fd878f0a9e))))))) (q (q (q (q (q (q (w 0x23a449988b7065a 0x1b3436986d51282 0x1a8429085af0d96 0x20fe0b98102870b) (w 0x1cdc15f8173068d 0xc3418b85170b0e 0x186c3c885b909d6 0x14ac294858f0b22)) (q (w 0x206c2d785ad0a3e 0x7ec343868911d2 0x1e343c087690d42 0x164175890f070a) (w 0x2eea4e5c32d10a2 0x250440d853b163e 0x1aa581c6850d12 0x135c37e83fb0082))) (q (q (w 0x292c38d8b031112 0xbbc18a834712b2 0x29e44dc8899061a 0x1da442886a10b76) (w 0x5cc196854f0f12 0xbbe1758059121e 0x1e0c37e89d102e1 0x135c1fd8403081e)) (q (w 0x16ec17786e5116e 0x164175890f0d42 0x29045d44171865a 0x5c439b8be102ba) (w 0x243c4e5878f0a9e 0x164196838505d6 0x16c090417190a2 0x18040d6405b818a)))) (q (q (q (w 0x17cc00c812186d6 0x301c2ac861b11ba 0xc5c5f082d905ae 0x5e439b871b0dfa) (w 0x16ec0ae817302ee 0x1e243b4832b0d42 0xbac48781710f02 0x6b619680590a42)) (q (w 0x17cc34f81210a11 0xcac350861b0ba2 0x14843c087890ed2 0xa4434288110ab2) (w 0x7ec34388e90b6e 0xd1c186854f0f1e 0x164166878d035a 0x2b92090c171065a))) (q (q (w 0x71c0e585091642 0x2c042db85950242 0x1a1c408893311d2 0x1e3c0fd86850d16) (w 0x1e043c485570a9e 0x6b41a3830d0a42 0xb3402c832d0f1a 0x205c3c1412182e2)) (q (w 0x29ac0fdc3fb0806 0x1e3429081ad0242 0xbac48786a10b76 0x205a090c32d00b2) (w 0x103c3c186fd02f2 0x620d6c3fb0806 0x2c9412a82db06c6 0x1e441c386170c56))))) (q (q (q (q (w 0xa442c8861b0be6 0x1e3c2b885a90396 0xcac535854f0ab2 0x1e043c487690f16) (w 0x1a2440d868b1266 0x16ec09081ad09ae 0xcb4175890f02e2 0xd1a00cc6a100b2)) (q (w 0x16dc18683170d72 0x1a1c47480190b46 0x5c416681ad09ae 0xbac2dd8059121e) (w 0x1e4200cc6a1065a 0x181c272857b0d1a 0x1e3c176828f0b8e 0x1da44df85590b6e))) (q (q (w 0x1534282832d0f12 0x168c00c82490ade 0x1a1c47486851296 0x16ec26b868b1266) (w 0x16b202cc52b0d42 0x14ac29480590c36 0x206c19687810ed2 0x1a2c499856f0d12)) (q (w 0x92435085bb09ae 0xbac48781ad0032 0x6b42b84059865a 0xbac48780190492) (w 0x6b45348059065a 0xbac48786a10b76 0x16ec58a4059865a 0x148400c82490d42)))) (q (q (q (w 0x7ec19680590f1a 0xcb4175890f068a 0x205c38240598032 0xcbc12e83450df2) (w 0x103c20180590032 0x16ec26b412187f6 0x16442bd41718d42 0x244c290876283f7)) (q (w 0x1a2c49985710a3e 0x16ec05787171112 0x1be409082490d42 0xcbc00c805904ba) (w 0x9e427842ed90a2 0x277428442ef93a6 0x119460485088657 0x1d6c35888db1022))) (q (q (w 0xd8c29082ed0ae2 0x6740dc889f0ec6 0x9e416382c5011a 0x48412486a10b76) (w 0x96c12b8b9905ba 0xcbc428801900b2 0x14242bb85a8865b 0x236c408881b08ca)) (q (w 0x15c43ad86b10d6a 0x1d8c1b1852105da 0x16ec0ce81b9113e 0x6412488510d42) (w 0x234197812100b2 0x5c6090817085db 0x1d8c60689d309e1 0x1a2c49985710a42)))))) (q (q (q (q (w 0x48412482ed02e2 0x1d9c02c801904b6 0x148458a4171865e 0x16ec0b8812b0ec6) (w 0xb7409082490d42 0x214412d82571732 0x4ae02c8019065e 0x163c0dc881f0ec5)) (q (w 0x4ac13c832d058a 0xb7409082490d42 0x16412d82571732 0x4ae428832f0032) (w 0x15820b8cb570d69 0x1fe2176c54707b2 0x14843fb432d8a42 0x1a840b88570865f))) (q (q (w 0x5c609080190492 0x21c21b5cba10a39 0xd140ab4385878a 0x11d449e8820870f) (w 0x641a281588ba3 0x222438945f38256 0x13842bb858b0e62 0x97409580ab0a12)) (q (w 0xb0c02c8019033a 0x1aec45b881110a2 0x1ac446d8465083a 0x1a842dd85f3011a) (w 0x1cb20b8c1710b1e 0x5c42bbc70f1112 0x6e412e812b0156 0x22dc42880590032)))) (w 0x1a842dd85f30d76 0x16dc30d85b882e3 0xb17 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(8,471007622648138217126113797768666994458658),(10,693273019548548698589418889223),(12,11811676219),(25,95),(35,522476387559768120),(44,11677458491),(45,386607293587039181402775829885109162639377),(57,13208765036330985783399),(69,119309092487317),(71,8966185102140568354862),(73,95663820357678),(94,129206509478033),(96,381132868086438622484051445136945460723729),(119,129204293869614),(129,120407261962397),(141,13208386729564038815782),(144,5436334139),(149,10603716667),(161,13624410271),(163,113812742340767),(168,87421510426774),(175,708130114515642441191771029529),(179,2028404386284037923462673126932486),(183,968361341596418201),(184,13614449284715863597115),(198,14905419600110310195234),(209,1612345298024587305),(214,95668182589486),(215,10847144907794660253702),(216,10847144912192706764806),(232,127243279689435022388150280),(237,12416573609),(248,1342104577880981547),(249,1342130966160048171),(250,1342130966965354539),(253,203417369460786),(267,124523344187269095199424524),(272,102816082665626),(288,133055739773139),(313,874020428042537562464785285149),(314,11289920815357093109778),(333,1094498968963571893),(334,102816753819818),(337,16443408573),(341,13960339627),(357,8929260061856581927062),(374,129207784276138),(375,8375646067713761468582),(376,3468267142023601340442),(385,1058470169796829354),(405,108207863961089854363459622),(406,133056342933609),(407,128658296356969),(411,14610105065043950682142),(424,12027736546106740891654),(425,12470512451469747757074),(426,14794739153262386675778),(436,61146861105552418620322696314306756642),(437,1040455773099507878),(441,12027664488512367419398),(442,13893156939),(443,6775131975356348764950071230414920),(448,1094503917570736158),(449,1035946125889749142),(450,129208053055695),(451,11879571610),(456,7674741838960152158348),(457,34760565381074805980643366),(462,15638077608),(472,1486237360290627659),(473,32040223946947669793529928),(475,206715971502167),(477,2941281),(489,15680218895398507986956),(492,129207784546474),(497,584376615431939793531317059724),(502,100949253964441708053258310),(503,481917598876016666),(504,3468397754109376454685),(511,202317119479885),(518,1540278906819895321),(523,14027440272),(524,927837191354318878),(530,1585326998527082545),(534,12470512451469814947858),(535,12470512453668838203410),(541,11142585555746422120490),(550,202326044966960),(557,133605830852786),(565,1026940026482221263),(582,1585355589788876830),(605,14832844956),(606,1585318751786762257),(612,23576488659887274332389382),(614,1558295504352436253),(615,4280113051144815247392),(616,12617969311018801094687),(617,927837191354318910),(623,481933544009367584),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(648,15637995687),(652,94904993868788086453190698),(659,129207314800721),(663,15638249672),(664,133605830893746),(665,15638003880),(672,1044962122311327951),(682,1711431637256339501),(686,15906717900),(687,15906717868),(688,15906472108),(691,118209916428351),(699,106393958312987588811276376),(704,409871550716837919),(709,14019849791480340480034),(716,11745468586),(717,16443654356),(718,16443654324),(719,16443408564),(734,28991799358),(735,1751936541212688390),(736,10671595674),(737,1769950939722170374),(738,1787965338231652358),(739,14315123789751604543522),(740,2312442300355490579888528234397714),(741,1823994135250616326),(742,1842008533760098310),(743,15089887040847405711394),(744,7933045822526021877904),(745,2941239),(746,3514655),(747,3547451),(748,1860046026913366058),(750,3285261),(753,3547417),(755,3514653),(756,3547421),(757,2892063),(759,12550668447),(760,3547423),(761,10066845755),(762,14647165183078376472610),(763,14794739135668052885538),(764,15089720410960399024158),(765,14499591248083033849922),(766,16309330098),(767,3186983),(770,3350823),(771,3187043),(772,3186987),(775,3350827),(776,14942313105852063088706),(777,20334755902),(778,3547439),(780,15772278865),(781,4317029045194266574882),(782,963869287847886934),(783,1382641371768307718),(784,229255892582450),(785,1058470169796755610),(786,3449143),(787,15772278982),(788,3547447),(791,3383611),(792,3468267142023601274906),(793,118207567044679),(795,1062978719844098255),(799,16443482301),(800,10551929453568162258970),(801,11585037195888474431514),(802,133056746512539),(803,13624541359),(804,396364600662482975),(805,124829265653053476353802327),(806,11584965139944509423645),(807,15052993570294320398402),(810,927837183837200401),(811,103916332564659),(814,481936842544365616),(815,423388398255325210),(816,8486475169637500305608),(817,3481935),(818,3514703),(819,3187027),(822,102816283861146),(824,34760085711682396609576982),(826,3514711),(827,1040456873416392902),(828,3416411),(829,1040450275608510671),(831,3514715),(833,4243161012352271704089),(838,133606502392039),(839,133605831188693),(841,133605831123122),(844,1612380482799722594),(845,1715928639545819174),(846,114905274056766),(848,5973205051),(849,3121521),(850,3416427),(851,206715904393272),(852,3481963),(855,24361287742),(857,1414162722278776874),(859,15772287183),(862,203967192465468),(863,3416435),(864,3449203),(867,128108541436054),(868,1094498966547349654),(871,100067236364351),(872,10738720925),(875,13356541721272637874250),(876,121509995208909),(878,63778923020368),(879,13892198475),(883,15839617250),(884,134704738697353),(885,196819494387782),(886,1094491271777910962),(887,10551947470165694996502),(888,282280555275775397087943393298),(889,1094498966815826037),(1022,1094495120471548102),(1023,1504246261309063238),(1024,183623744045126),(1025,196819561537603),(1026,196819561537571),(1027,125359158403281),(1028,13893189713),(1029,13893189833),(1030,118761685925959),(1031,1035907085977903135),(1032,3383655),(1033,126454038577241),(1034,126454038601817),(1036,103366643826715),(1037,3449209),(1038,3088753),(1040,119311240405144),(1041,851272699154243614),(1042,1026940026482163865),(1043,202317388120143),(1044,522465939514916896),(1045,3800452661533363929113),(1046,4280068011849469591584),(1047,206715971493976),(1048,8486484160886587252763),(1049,27716730942),(1050,190221619118106),(1051,118211393167510),(1052,1026942225236975816),(1053,486445940266885152),(1054,423386748853665824),(1055,14698143901),(1056,32039412254177977467813894),(1057,2892091),(1058,126453501706321),(1059,86871082934302),(1060,2028448957264014187371642338213922),(1061,522474737688363064),(1062,522469239727571000),(1063,3481959),(1064,12214329403),(1065,522474187932762174),(1066,1040456872678252694),(1067,208914994782268),(1068,18136064257745605194104854),(1069,968389932254576791),(1070,129206576603341),(1071,1094495670428688586),(1072,3652689537967054798854),(1073,1026940026280861894),(1074,133602609111123),(1075,32644945142697761582694417),(1076,481942341042176062),(1077,463922444034883632),(1078,1026937277300465809),(1079,194071587651640),(1080,126458200187082),(1081,129205167055014),(1082,91277699689437103546294314),(1083,1094477526137757846),(1084,13893156945),(1085,1094478076094898346),(1086,28723363902),(1087,28413114347620815381717014),(1088,13960339527),(1089,8670739917045080899614),(1090,113812943978641),(1091,101167351095319),(1092,1585318751786704913),(1093,8412670174545569169553),(1094,133053592060083),(1095,14362542169),(1096,1040455772025569454),(1097,13651113095329265180727),(1098,118209782210714),(1099,1094498968695120022),(1100,208914457518133),(1101,202317387653161),(1102,118211527385238),(1104,56628540022801),(1105,481941790883512368),(1106,102266998014131),(1107,517957941303967769),(1108,7490080713748104462364),(1109,1044962122311065775),(1110,125356742115481),(1111,209463274045472),(1112,118208238706841),(1113,3800425643785433907222),(1114,522461540931338265),(1115,3514721),(1116,28412708519236350297456662),(1117,15772025007),(1118,3383643),(1119,3468397761807501574176),(1120,2842939),(1121,3416379),(1122,86322065391674),(1123,127558852591655),(1124,120410617757883),(1125,1040449725382910154),(1126,28186492990),(1127,3481903),(1128,10671571097),(1129,126458401571015),(1130,8597218685024632193230),(1131,11585361456711785209882),(1132,3449175),(1133,3383639),(1135,3468267141473241481242),(1136,11812593837),(1137,117659958714422),(1138,2892119),(1139,13023824702788266934294),(1140,3416445),(1141,14315123807345938333762),(1142,16443449524),(1143,12617998514),(1144,85837090770293658317168659),(1145,12550660246),(1146,1062978718233223343),(1147,118209782218911),(1148,2028466290842674116885172300431366),(1149,481933542667059217),(1150,3246987288378746650656),(1151,127005875372207),(1152,193519885615136),(1153,3383631),(1154,50033685151776),(1155,2842967),(1156,127008023118031),(1157,118211460325577),(1158,257522661258232982507863982102),(1160,13651113095330338922551),(1162,8486484121853924925523),(1163,8929260079443331440723),(1164,196819494158374),(1165,11745444001),(1166,127008761233447),(1167,8633787858466026315806),(1168,8929278060856559296542),(1169,8929206034605851328662),(1170,116560246309013),(1171,8412701700842472407194),(1172,16309330130),(1173,12550799535),(1174,3468267126628559306774),(1175,102816619602090),(1176,119310904770704),(1177,3481969),(1178,27506309415048038391693334),(1179,117659421843502),(1180,129206173802669),(1181,15906513068),(1182,14295900304),(1183,13651113095330943262770),(1184,3383659),(1185,247615514129579597174357114886),(1186,8458680984928181307452740694925394),(1187,101717040799896),(1188,792727553399988360),(1189,3383667),(1190,8486484158686758821927),(1191,3039601),(1192,226506375364664),(1193,102816753819802),(1194,1670892643272114214),(1195,247614002861602096447494873094),(1196,12416393279),(1197,120409073909919),(1198,247613398103517356855681761286),(1199,1044962121573064870),(1200,206715971100697),(1201,4280162596238945353778),(1202,208919893803116),(1203,119308287082633),(1204,396364601333694486),(1205,203417369329714),(1206,121510196510876),(1207,8929210537655118815386),(1208,113260302041135),(1209,102816283893914),(1210,8929061902373466046630),(1211,13208332681418425950255),(1212,1026941125456904346),(1213,1094498968359354550),(1214,3468267142023601340458),(1215,15772434587),(1216,129207314800838),(1217,1657381842778980369),(1218,133055739748507),(1219,194070782345272),(1220,15906611372),(1221,1896072624640639014),(1222,126456052441243),(1223,1058472916629209118),(1224,11744403495),(1225,129205167063215),(1226,202317119225873),(1227,13651108582383788974135),(1228,11476926623),(1229,409875950105526298),(1230,1302685),(1231,7933032306231595098282),(1232,11745444009),(1233,94904919870141509616984090),(1234,7895931630504640978999),(1235,761196307687768200),(1236,3357667750071486382106),(1237,12618090910408166268950),(1238,62871706577752443885592712),(1239,128107534688406),(1240,13060772240176380764199),(1241,963858291522977822),(1242,93694961032856553415655455),(1243,1058466323049865370),(1244,25502244924),(1245,3468384250458863304726),(1246,1094495120404332698),(1247,202317320814640),(1248,3449191),(1249,127008023109834),(1250,96768768606367),(1251,1026942225639637192),(1252,11812593819),(1254,10671570977),(1255,1693417237404647449),(1256,13960339611),(1258,7674746342010023714956),(1259,129207784677578),(1260,779210707002671252),(1261,14698152095),(1263,1094503914618151066),(1264,102815948423322),(1265,7600896314770914394139),(1266,1089968428347703312),(1267,13893157019),(1268,3023201),(1269,1094495120471548054),(1270,1094503917571113162),(1271,1058466322915647686),(1272,11745443985),(1273,157786227540000),(1274,120410617782426),(1275,1058470171944542412),(1276,133056142303399),(1277,517965640100200504),(1278,51682952593440),(1279,12618090910408166268998),(1280,481935193411280958),(1281,50033282596926),(1282,12215115830),(1283,990912328102273183),(1284,14765744338),(1285,199018786078794),(1286,109412682498185),(1287,1544786355140821024),(1288,127247117292271189629788182),(1289,120960977617099),(1290,522476386955804732),(1291,12765628834200219279389),(1292,134702725243050),(1293,86441664356061815668711446),(1294,1040449725517127830),(1295,27918057534),(1296,8195034425530292109978758507986978),(1297,32946327961798488759795746),(1298,202317321011280),(1299,87421443293329),(1300,126458200187035),(1301,1099011914909311159),(1302,202317388111945),(1303,102816552321087),(1304,102815008792721),(1305,118208171548817),(1306,133604757151925),(1307,118761684885527),(1308,12986931214640310984736),(1309,193520354983961),(1310,103367400792108542938767439),(1311,1558295503815794719),(1312,100616052662425),(1313,103366642786331),(1314,25569247294),(1315,63778922938430),(1316,134697422929982),(1318,127558852821031),(1319,127008760471591),(1320,28454928446),(1321,5906227262),(1322,100617260703910),(1323,14698537041),(1324,3468267139824309649430),(1325,113813011087441),(1326,113813010128967),(1327,972895731106177177),(1328,3984920102270660771869),(1329,486437142495985696),(1330,87971601760283),(1331,25502253141),(1334,10671538321),(1335,1094504467595583690),(1336,133605831114962),(1337,15975159621249294188566),(1338,1089970077414260850),(1339,8486331036855090659496),(1340,25502310507),(1341,9039940540592490430638),(1342,8560329705974331457736),(1343,8966176092744169717970),(1344,8523413693231168815209),(1345,7933032307880862539931),(1346,1693555777816100905),(1347,1585380881576214616),(1348,1040456873416532166),(1349,102266258841655),(1350,129207382007995),(1351,1044962121573015718),(1352,8929206035155875692742),(1353,1666456664482406450),(1354,1067478470241165512),(1355,70124486732194071539032209),(1356,1026924630433398941),(1357,118761685434439),(1358,194070782279728),(1359,522469239727554592),(1360,3837346154078292672529),(1361,1094495120404332701),(1362,534854176828931903333271257224),(1363,1040451924875935951),(1364,133602609111139),(1365,127008761258150),(1366,133053592027315),(1367,8929066404873313271962),(1368,1089973926376063130),(1369,103366643761309),(1370,129205234262173),(1371,63777983152188),(1372,6369280803736156874078513518837819),(1373,391857152744218649),(1374,129205167038618),(1375,202317119488077),(1376,8929264583050610270409),(1377,111838699131638170830815314),(1378,1094477526137757862),(1379,1026942225773822109),(1380,51682415722528),(1381,8560329705972183711912),(1382,8929282601847367581903),(1383,8929070911221921120426),(1384,58830852128847),(1385,247605539200129040543652315170),(1386,4280162592940142247998),(1387,127006881423459),(1388,3468397761806964359194),(1389,8966176069101918019757),(1390,4021863132213474132002),(1391,8634098642579275219111),(1392,833253901725696136),(1393,202317321011279),(1394,282282369181081207639739269186),(1395,6494033124652764766344),(1396,9003105606939157643476),(1397,73450729886136926427529384),(1398,12765570287405264789527),(1399,13097638680886774136866),(1400,282282369181081190045405478946),(1401,129207314809039),(1402,23622967328),(1403,193520354959377),(1404,134704403030203),(1405,194071050715184),(1406,486440442171621408),(1407,8412701696994047139994),(1408,25502310460),(1409,3936236714246719345914342993449292516150231065),(1410,1058470171944542410),(1411,8597223195222067519686),(1412,27649794155),(1413,63229100015678),(1414,972895731106570441),(1415,125356406612143),(1416,1026942225639629000),(1417,101167352037427),(1419,3984920106667969085457),(1421,27985338428),(1422,936845491261538385),(1423,206714091937817),(1425,12765570287405265018909),(1426,8966176092744169619654),(1427,134706080940236),(1428,819748594294071313),(1429,129205167079578),(1430,927841582420713503),(1431,123615100291544634567647238),(1432,1058448728716075162),(1433,819750794995089425),(1434,50031940075545),(1435,1094503917571096746),(1436,208914457518109),(1437,4243161012903637942298),(1438,1657383492113522705),(1439,122407096840658888262115334),(1440,102816485294234),(1441,819754100107386934),(1442,986391685037899933),(1443,39050190168376031592021067585858830353),(1444,133605831155925),(1445,1058449279075868826),(1446,126456052441258),(1447,129208052793519),(1448,12214255646),(1449,100059182276625),(1450,124807925784691),(1452,1094478076094881962),(1453,851280396406726710),(1454,208914457895001),(1455,1040428282691272873),(1456,4243161012349989765145),(1457,26599578125317124093378585),(1458,101716369547318),(1459,8523422699330979070151),(1460,121510062260368),(1461,968388282986971311),(1462,711654505246343185),(1463,8523422700980582056135),(1464,1040455773166624934),(1465,1094498968963571890),(1466,2028404386888390116774549011972102),(1467,8966135553749580988598),(1468,1089973926376104090),(1469,837768498281513018),(1470,981886985562701887),(1471,128658095792295),(1472,1612398074918617126),(1473,8523413693780991590574),(1474,1878064824006098994),(1475,15975159617400802197542),(1476,911184926567800921468027928606),(1477,100066296061983),(1478,93695994050526330485137446),(1479,125908511481958),(1480,103366643761311),(1481,6862999540121648562234),(1482,102266796490815),(1483,56523923687580202316316702),(1484,810742502202261534),(1485,24898330684),(1486,522480785270734898),(1487,1058471271456170138),(1490,121510666354899),(1491,3984893071326242406417),(1493,837755302798901281),(1494,85772108242972),(1495,119856968712281),(1496,224308023312483),(1497,463922442423967761),(1498,6863008549519725232191),(1499,986391685037899935),(1500,3122240455364105195389350213347628507411390471),(1501,282281160255261575416230772770),(1502,11745353873),(1503,8929070911222122463386),(1504,981884786002575423),(1505,981897978128842799),(1506,133054732345422),(1507,133056611393642),(1508,133050571595792),(1509,963870387493060671),(1510,8486321992267675230262),(1511,130307765969102),(1512,3247018815224667176982),(1513,819750799357239312),(1514,2028466291749516073564784185065478),(1515,86871619870750),(1516,6715425585332479049791),(1517,128653464543262),(1518,486440440023949329),(1519,7969961829223346978968),(1521,202317388111920),(1522,65289410570967669760229521),(1523,3984978658963770294314),(1524,12765628835850292420634),(1525,990912328639144093),(1526,15638143144),(1527,13355929156955920621615),(1528,12282224793),(1529,118210050842783),(1530,129204428857517),(1531,193520354983953),(1532,125356742205612),(1533,534855083523247076908274466960),(1534,63145956857334491261792557700666023970),(1535,113261912137782),(1536,65288783476248604570755208),(1537,11812593703),(1538,1925349),(1539,522465939514949664),(1541,126458200187051),(1542,127008760987814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc0b885210aed 0x2ac35085bb0d76 0x640dc825d0256 0x5c642885f300b2) (w 0x107c2a483c70fc9 0x15344df8add0fee 0xa1c29087770f82 0x236c3428888883f)) (q (w 0x1fb4587841f08ca 0x15bc290870f0e5a 0x1a842dd81710ae2 0x2ac04681210492) (w 0x8ec0dc825d0256 0x17cc42880590032 0x1aec45b888882e3 0x1c943ed85210ae2))) (q (q (w 0x16ec0dc81710e0e 0x2ac09082490d42 0x4ac42885f30162 0x48600c805904ba) (w 0xe1a0b8c5910fbd 0x16400c8247005a 0x2b6200cc1210256 0x123c41440598b76)) (q (w 0x4ae1d280248243 0xe1e190831f0335 0x212220fc31f11dd 0x2bc16342d985b2) (w 0x17ce13e85308aef 0x18ae22d81b709d9 0x15e234fc27d158a 0x5fc39946a1884e)))) (q (q (q (w 0x138c34d85b48d73 0x74c562469b8a9e 0x13f45fc481795d6 0x20a62c887f4903f) (w 0x13f40cd48498336 0x227e13b819a90a3 0x14842bd894f0ad9 0x83c56948dd89c6)) (q (w 0x17d431c831c921f 0x1ccc19987388c73 0x1be45eb8b169227 0x5f40bf815d0b76) (w 0x1c724a7cb95145e 0x253c19986ff17ba 0xc6c489817f02fa 0x28bc2dd82110ab2))) (q (q (w 0x16ec26d494f972a 0x272e2078a2f02ba 0x16cc12982930c71 0xa4e00c854f137e) (w 0x2d1c594844d11e9 0xa4c3d182050612 0x1dac186815d0d9e 0x1a2c499840f0f3a)) (q (w 0x1bfc4e5868711d2 0x253c4898a2f02fe 0xea4251444d972a 0x3a40848b890eba) (w 0x8144c983090492 0x24cc47482930eca 0x1a143458687117a 0x57436785bb09b6))))) (q (q (q (q (w 0x1d7c3a7894f061a 0x113419986f9081e 0x2e54517891302fe 0x1d74199879a8527) (w 0x244e2c88766889b 0x1d624a7c02f0611 0x16aa4e5c7970666 0x24ac5ca49d38a42)) (q (w 0x103c57d49dd8d9e 0x9740c186f9091a 0x1b3c2dd89dd0492 0xa4c08a8b95145e) (w 0x1bfc2078afc8527 0x24ac2dd824904ba 0x28bc0ae82930666 0x1e8a149cb950d9e))) (q (q (w 0x23d24eec7650666 0x153c4ee8205129e 0x2e5418682930a9a 0xcec12142938d9e) (w 0x1b3c5ca8205145e 0x277410288f5129e 0x2e54367854d0a9e 0x2e541a28a2e8677)) (q (w 0x292c12186ce9497 0x29a621b85849497 0x136c1d488091395 0x250445b853d15ea) (w 0x16ec4dc86db0dca 0xcec1498a2f02ba 0x292c10289dd03d2 0xcda149c6cf172a)))) (q (q (q (w 0x15bc0e6824f0bea 0xcde00c840f0ad6 0x97c5cc889f083d 0x6041a3833b84c2) (w 0xc6418d83370df2 0x24cc47489b9061a 0xa4c154868b0d0e 0x1d3c3b080190eaa)) (q (w 0xcde2a789590ebe 0x2bda19dc7610675 0x2bc07245f58b76 0x2e64240801d0eb6) (w 0x11ec1a38321063e 0x135c0ae88098676 0x643aa85bb09b6 0x745cc49cb92b2))) (q (q (w 0xd1c190831f00da 0x20224eec15d0676 0x1d5414985bb091a 0x277426c89590032) (w 0x17d437c89cb07f6 0x1d5414985bb066e 0x1ada19bc9590032 0x27e423b48099276)) (q (w 0xbc240854b0eb6 0x643aa847b157a 0xbb40db84ee9397 0x1d6a4eec27d113e) (w 0x272c4ee4a4b8902 0x1d5413e87610412 0x1d9414982c30032 0xb240578a4a9397)))))) (q (q (q (q (q (w 0xcdc4ac82931396 0x15dc52549cb8e2e 0x1c5c4ac82931396 0x109c2c487669397) (w 0xd6c57c49dd883a 0x152449a856113ba 0x444017875d1272 0x824477830b01d2)) (q (w 0x15dc3ad82c7011a 0xcdc3b289590526 0x277600c87550e2e 0x2092525c3c71191) (w 0xb2423a89f907b2 0x1d6c1ecc0af08f2 0x1074525875d084e 0x29ae10487670ec2))) (q (q (w 0x19fc365882f0021 0x1b144a584030cea 0x1644139857d09ae 0x1d7c3a787570b76) (w 0x1d9c1328717066e 0x1d5414989dd04fa 0x27e418140118032 0xb2421e844908ee)) (q (w 0x443ad80af07b2 0x29ac10487610936 0xcdc3b289dd04fa 0x643aa871712b2) (w 0x26242a440118526 0xf1c54683091272 0x824008875d0222 0x1d5438b83370eca)))) (q (q (q (w 0x26fa008c9cb0032 0x1be453c840f0d46 0x9243b2833b0ece 0x23bc1a38ab504fa) (w 0x1d54149832302fa 0x1ccc38b89590032 0x98444f40118022 0x9cc26c430384be)) (q (w 0xf661918ab2866f 0x1d9c2a4802f13bd 0x15342a785910eca 0xa4c5eb8a63180e) (w 0x2ec18680190eaa 0x15f6008873302d2 0x1364139887b0ecd 0x1ccc0b4857d091e))) (q (q (w 0x643aa82930b76 0x443af874f0eae 0xf6600c875507b2 0x16ec24788af14f1) (w 0x13842f987668afb 0x2504474853b14f2 0x1d5414986850d0e 0x1aa351c54f0032)) (q (w 0x1a8c26b88af87f6 0x8640ff821d0eca 0xb741708b99091e 0x5740f482930b76) (w 0x643aa816d0df2 0x87419d8346843b 0x5a437c87330646 0x1d54149815d02da))))) (q (q (q (q (w 0x8243aa421d8032 0x1384379433b8032 0x15f429d85b30ece 0x23a419d87650a9e) (w 0x136434286871282 0x1d5414985bb17ae 0x8740f480bb0032 0x28ea008c01107b2)) (q (w 0xe544e3421d8b76 0x26aa19dc47508f2 0x103c41643d9890a 0x2372242c5bb091e) (w 0x148434d457d8a9e 0x88c2a3469b8b22 0x93c37c46a385da 0x272e0ef8c0c8de7))) (q (q (w 0xb1c16481b7113d 0xdae0db836a93bb 0x20cc29f849d0af1 0x2c0436d89411296) (w 0x10745cd8578893b 0x164424e875d1192 0x1d9434f87671242 0x7a400882090062)) (q (w 0x2c0224ec1b70ec6 0xc3424e4579948a 0xc8418f8b9905c2 0x128443285b6893b) (w 0x20cc33f86db10cb 0x29ae0198a4590fa 0x1422546c30d0022 0x24864908ad98a42)))) (q (q (q (w 0x1d9c57bc0330af1 0xc340088a8d15f3 0xc2c088875d01d2 0x2e6417082c5093a) (w 0x2be224ec321063e 0xc34008849d04fa 0x2a3612d8b5e893b 0x1a1436586db17f9)) (q (w 0x1d7c3a787571066 0x1b6c2c54af98022 0x1d5c57c848b1066 0xc7c5cc81c30e9e) (w 0x4418687530642 0x1d9224ec033093a 0x2a322c5c7670702 0x9bc15c4757840a))) (q (q (w 0x1af635e857a95f3 0x2bee01680311379 0x2bf600c8a2f0e3d 0x66a485c90b06c1) (w 0x1fc40cd4b158e56 0x2c86428845a9633 0x1f340cd4b2985c2 0x1f3c0d38796968f)) (q (w 0x24c00c877e96af 0x2e26075874296bf 0x2e8600c83310f25 0x9125c4c0f91711) (w 0x283c4d54ba3837e 0x1f4a507c09b0906 0x1c925d4c713009e 0x1e8a5f0c0a7012a))))))) (q (q (q (q (q (q (w 0x11d25fcc79303de 0x123c4fe4bfd811a 0x303e019871f1813 0x30260198c090e61) (w 0x30460b581690de9 0x1cca5c6c0191719 0x1cea609c0f301f2 0x25c3cc4c1581da)) (q (w 0x135a5f0cbe10e3a 0x1fb40cd4c17891e 0x306e1d4853c9833 0x1d9a5c3cb870b79) (w 0x12ba60ec7130096 0x307e21b89f50676 0xe5e1cb83a10ff9 0x1ff428783c311a9))) (q (q (w 0xe5c1b08b110d1e 0x10dc25789f5137a 0xe8600c8a50872f 0x8e2287c0a70575) (w 0xb341a348d596ea 0xbc600c82f096eb 0x90a610c2051341 0x308e1028305067a)) (q (w 0x90a612c26d0579 0x15642da4c278d46 0x161c34b858f0b9e 0xbe2614c4e109d2) (w 0x632615c01903e6 0xa4627d81c70522 0x12e2616c4530b35 0x30be09c81350086)))) (q (q (q (w 0x42449c4271125 0x153c5f74c31866a 0xc1415f823e9867 0xc840fe887a986b) (w 0x6451787a8986f 0x8a4111806a9873 0x30f60ce8c0c9877 0x30fe383804b0eb5)) (q (w 0x9f420f869f15d5 0x645e587ab0be6 0xcc4194c41845a 0x31161fa87c69887) (w 0x14842b5882707f6 0x14d46208c430d62 0x1f7c28284e10752 0x15143ee4c4789c6))) (q (q (w 0xea4270854d0a6e 0xfec2018c448a6f 0x1f1c42e89f6988b 0x291a42ec3fb0806) (w 0x165c5784c498a9a 0x16e41098af18b22 0xf043ea42138b6e 0x31361028c269897)) (q (w 0x15e42db85950de1 0x97411c8784989f 0x6045118347038e 0xb34147888f090e) (w 0xc342d885ab10a6 0x20d40f4807b189e 0x1f5438385471406 0x2174207854d0a6e))))) (q (q (q (q (w 0x15c42b6840b0812 0x13843b887d70f76 0x233c49985210fba 0x23a443e867f14a2) (w 0xcc466881b143e 0x16c62048abe8a6f 0x121c245859115c9 0x84a42ec5af0b56)) (q (w 0x72c50f88e90ee2 0x294449985b110ba 0x148401988cd1036 0x84e29b87bb0fae) (w 0x214c243848b0c21 0xa3c108818d15e2 0x16c442e81cb0426 0x2334499881b0a6e))) (q (q (w 0x1dc43eb87bb14a2 0x1b9a109c0330a42 0x2afe2b685378a9a 0x2b962c78a2b02e1) (w 0x2bc64178bf1111d 0x290444784250b65 0x2afc127870702f2 0x1b544748933116e)) (q (w 0x2b9457886cd0da6 0x31343c28bcb1862 0x643d585bb0a42 0x84e27087dd0426) (w 0xb8c0e282b70f31 0x8441328347031a 0x18444dc8587061a 0x121c2c785970302)))) (q (q (q (w 0x1eec2d785ab111e 0x102420587710fae 0xcc434840f0e0e 0x7a460d44258492) (w 0x142a366c24307ea 0x311c29e822f1102 0x15b412486cd0f0a 0x24cc42786a90f8e)) (q (w 0x21a452883fb0806 0x1484109854f0066 0x2bc636687c69103 0x223c1498177145d) (w 0x16ac4518c1b95ca 0x1ad440d80190f56 0x1ad62a785210ada 0x9f422d82031431))) (q (q (w 0x269451748a39456 0x1eac45187990526 0x306c2d748a38032 0x306e00c87ab0b56) (w 0x15ac41383fb15e1 0x1b2c36989411266 0x228c35a82491836 0x31042a787850a42)) (q (w 0x14d427187df1102 0x84e28284e10426 0x312a0fac1f50471 0x7a417646b5906a) (w 0x30ac17c8881841a 0x116c1048a189147 0x28e250cca2b04fa 0x23fc3ed4a398916)))))) (q (q (q (q (q (w 0x1a542734c2b8426 0x16442cb8bba9883 0x22ac0dc89ca988f 0x2c0d848ab91fe) (w 0x3c0d741b18472 0x293e52782389397 0x6e4606825b1855 0x30ae10987db09c2)) (q (w 0x15ce42e84090ae5 0x15ce2b9855710b9 0x173a5aecb5d09ad 0x99c3ef8c29062a) (w 0x67415b8b8d04ca 0x1a5c28f852b0a2e 0x13843b884e50ae6 0x1b6c2de86290fb6))) (q (q (w 0x84c62186b10d96 0x312e01987bb0fae 0x1c1c366c25d0d99 0x100c627c40f0f8e) (w 0x312c2a789bf07f6 0xe843548c2b0f32 0x31460198c430d62 0x7ac2a38c471891)) (q (w 0x14ac30281b103d2 0x13942b98c4b0d2e 0x233c27087710fba 0x310c35886cb0742) (w 0xcc3dd87d70426 0x15b22b9cc510f0a 0x15cc2a781ef149e 0xe844678c510f0a)))) (q (q (q (w 0xcc10987db09c2 0x16e22b9cc430d62 0x173a527c3150ab2 0x2afa624c2d3059e) (w 0x173a625c5170a3e 0x151c2a688991136 0x312c0ce823903d2 0xe8446788ab0f0a)) (q (w 0x1a5c5278c490f32 0x1dc43eb87dd09ca 0xcc10987db09c2 0x15cc62186db0d62) (w 0x293e2d18a46919f 0x15cc467854f0ada 0x15ce0198c430d62 0xc22467c1e9170d))) (q (q (w 0x1e1411c81e913a2 0x1c1c28b819d0d9a 0x103c186851f0f8e 0x26e42b683fb0806) (w 0x1b6c30a86a9137e 0x20cc2de8a510d62 0x84c3ed84e10a9e 0x31462b987ab0066)) (q (w 0x84c3ed84e11895 0x8e444081f498a7 0x1ac4629819d0c26 0x1a5c3c2860f1886) (w 0x31443ee84e5189a 0x84c27085730f56 0x16c442e45738066 0x135c2d08a468c27))))) (q (q (q (q (w 0x1eec30985650ad2 0x1a142b980330fae 0x184e62186cb0d62 0x1f7c1328a490b0d) (w 0x9140ce8b8d056e 0x15cc12484e10f56 0x184c2de86290a9e 0x217661587990066)) (q (w 0x109621281710b55 0xadc1c3826511dd 0x30ac3cc885d036a 0x147c28b819d0fb2) (w 0xcc2de8629084a 0x310c36586db0c26 0x84c3ed84e10ae6 0x92c6238a4690bb))) (q (q (w 0x14ac42e88818f0a 0x153c2de8629084a 0x13843b887d70c26 0x1b2c2b980330426) (w 0x5c2212cc430db6 0x16d4132826f1852 0x312410885591146 0x16f43cc85d7059e)) (q (w 0x8b462688ab0f56 0x1f6c27087710fae 0x72c62186db0066 0x183c3ee8573084a) (w 0x184e10984e50d2e 0xa3c373854d0b69 0x1e141258c470b9e 0x1f7427286970c26)))) (q (q (q (w 0x84c27087710fae 0x10940e58c430db6 0xfec62746138ae6 0x1aa42a7886915c6) (w 0x293c440803314a2 0x1dc43eb86130a9e 0x310c35880330426 0x72e2b984250396)) (q (w 0x2afa212c4e10dcd 0x72c2708c1b103a 0x102424386108ae7 0x24cc40d856f0b5a) (w 0x14a42d986e30dc2 0x2b94212854d0ae6 0x1f5c3dd8c4d1796 0x72c00c87ab09c2))) (q (q (w 0x84c27286950fba 0x16b4520888e8ae7 0x5e42d986e11036 0x30c42b9824f0e0e) (w 0x1e1457284250a9a 0x1eac3ee8c4d1796 0x15ce27081cb0032 0xfec20186b70f8d)) (q (w 0x1b8c499856f0c27 0x2b94212854d0b66 0x1eac3ee8c4d1796 0x109627081cb0032) (w 0xd1c055832113b9 0x1c1c16b81790e4a 0x934125824f0b9e 0x15cc16684250492)))))))) (q (q (q (q (q (q (q (w 0x1a5c3c28bcb1862 0x1f5c3ee84e5189a 0x1f6c27087710fb2 0x72c00c87ab0426) (w 0x1c945ee8706884b 0xa4c517817702f2 0x15ce00c87ab0b76 0x13640b48a310e81)) (q (w 0x1c1c2d986e5116e 0x2fc4392888f17ba 0x22ac57287851862 0x84c3ed84e10ae6) (w 0x72c00c87ab0b76 0x311a2b9c4250a9e 0x1c1c242825304a2 0x26940bb81790e4a))) (q (q (w 0x1e641498a2f02ba 0x643d587710fae 0x135c2b485a8903b 0x1b9437088b71036) (w 0x30c45f8888f0b66 0x20744558ae50f0a 0x1384212854f0ae6 0x1eac2dd82130fb6)) (q (w 0x4d20e5c1cb0032 0x17fc0d844258072 0x5c448845738b8e 0x3a435a45ff8fbe) (w 0xfd41d485430612 0x1b9607488348d6b 0x1e6240ec51307ed 0x1764365485d91fe)))) (q (q (q (w 0x220618683468bb3 0xfec20186cd0f8d 0xe8449986a9137e 0xcc45d87dd0a9e) (w 0x2446354853a9147 0x28c62a781e917cd 0x3134520c7dd0486 0xcc0e588a30f56)) (q (w 0xd8c43c87c69147 0x213c2b886eb0806 0x294429081cb1266 0x22ec3ee48798066) (w 0x228c383840f0cba 0x19743ee48a38066 0x1c1c11d840f0d46 0x228c12d825d181a))) (q (q (w 0x228e01988790fb6 0x287c35f85ff10b9 0x228c27581cb0066 0x2bc242ec9930f56) (w 0x29441fd84030d52 0x21743ee854f0cba 0x121c26b485d8066 0x15c42b78add1147)) (q (w 0x294443e8933116e 0x103c01987710f76 0x1874143825d0e0e 0x217642e825b04ae) (w 0x217642e88790fb5 0x290442e82491175 0x217412480330396 0x1ac0c08a0c90bb))))) (q (q (q (q (w 0x147c383851500d2 0x15bc2b683fb081e 0xbb42a6818f0452 0x67411c81e90a8e) (w 0x24cc2de86151896 0xcc42e878514a2 0xb8c44785ac8453 0x288a43cc2c5059a)) (q (w 0x15bc54285291146 0xfec35a48a38ae2 0x1eec2db88a3061a 0x19e452889330ee2) (w 0x22dc466881b11d2 0x5c42bd826910fa 0x1afc2ff87ab0fbe 0x17fe0e58033143e))) (q (q (w 0x17fc3e384031145 0x24cc3b887bb04d2 0x22dc466881b14a2 0x1afc3ef857b10fa) (w 0x72c0b88033143e 0x16dc14588a28bff 0x1dc43dd881d07f6 0x22dc4748a511266)) (q (w 0x17fc3cc887910fa 0x1afc3ef857b04ca 0x13ac0b881cb143e 0x1ad601988cd1036) (w 0x20760ab802f0a91 0x1c1c3ad854d02f2 0x100c02780550ade 0x8e40f486b50f8e)))) (q (q (q (w 0x17fc3cc8879033a 0x1f7c0b8857b04ca 0x18540e5822909d6 0x1afc52889330b7a) (w 0x1e14466881b143e 0x26ca114c03310ba 0x2b24074815d028a 0xea41e087d5106a)) (q (w 0xcc50f86790a8a 0x15345ae856a9147 0x23a452889331146 0xcc43e88b7143e) (w 0xe9403648a38c32 0x145433b8179160e 0x200402a83630eb6 0xd5c54043a58fb2))) (q (q (w 0x87c2a685610ad6 0xe941d4854b0a8a 0x24cc45187c70806 0x1c1c0198a510cc6) (w 0x21743c28229049e 0x121c2458a22874b 0x15942d585a90512 0x5c42bd8a470a8b)) (q (w 0x9341d284eb0fbe 0x233435f881b0452 0x72c3b887bb143e 0x8a642e87850066) (w 0x214a1d2c3c11609 0x102c30d8957090e 0x14842d885710ada 0x121c24589568acb)))))) (q (q (q (q (q (w 0x99428c8a2c9147 0x2b942c389570f56 0x214c2c781710b2a 0x1eec2b2822f1146) (w 0x16c401987710fae 0x1e640d081a90a42 0x146642e8785034e 0x146420182330ae1)) (q (w 0x24cc42786eb0a12 0x72c2de8a510bae 0x148442e87850066 0x1466624864e8467) (w 0x1592119c2330fb5 0x159629085710806 0x16544ab840b09ad 0xbe2451c8a310a6))) (q (q (w 0x9f451187ab051e 0x16ac43c8545090e 0x209c1b3861b10a6 0x1e642b2822f1146) (w 0x6740d381a90342 0x22dc2d886eb0a12 0x175c499884f1036 0x16f452888cd10fa)) (q (w 0x72c3b887d70f76 0x148442e87850066 0x6a63ed823309de 0x2d7443442298452) (w 0x22dc50583a9188a 0x287c43e86a911d2 0xcc0e5854f14a2 0x8bc30987dc845f)))) (q (q (q (w 0x312c0f4843a8467 0x1f7411482490d46 0x24cc2de8615045e 0xcc42e878514a2) (w 0x7a440e875a86cf 0x21e40ce823900aa 0x1f1c2bd879904ca 0x13ac35a87df0bfe)) (q (w 0x14a42a6861b06ce 0x8cc2b8856f0a56 0x9240e587710f76 0x8bc3ee8229068a) (w 0x294449985bd0c2a 0x233440d8a1f0d7e 0x6a4019885d0f0a 0x8a62998a7c8353))) (q (q (w 0x16c42058a670c21 0x8be36d86b10ad6 0x1b6c117856916b9 0x8bc44c818c845f) (w 0x1aac4a088b70db6 0x8be125854f1866 0x2142119c27d1845 0x264c3ab836784ae)) (q (w 0x28bc497823309de 0x8ce1028c4d1236 0x301a21dc10b13bd 0x4042e0453382d2) (w 0x14cc2b2c7410a8b 0x1c94447843b02e2 0x1e145e58c3117e2 0x6a400c87ab0466))))) (q (q (q (q (w 0x1c1c44788fa8877 0x28bc0ae817902ee 0x14ce00c87ab0526 0xcf41908adf047d) (w 0x9f4497887b08b6 0x250436d85b88bff 0x72c2ff81e90a76 0x14cc2a780190f56)) (q (w 0x17fe0d4843b0fba 0x1a6c40d819d10f1 0x1af43ed86e104ca 0x13c40b888ab0b6a) (w 0x153c0e585ff0fbe 0x6a421d87dd0a66 0x15940b48a628bff 0x30c45f88725111e))) (q (q (w 0x153c29985ff0f0a 0x643d5843b0fba 0x1644581443b8352 0x121418d83191766) (w 0x223c0f4854f1112 0x1f7438387410e4a 0x5cc0bb89a51236 0x28bc119815d02f2)) (q (w 0x1f5c3cc8bcb0526 0x643d585bb0ee2 0x1eaa242c43b0352 0xc340d4801911de) (w 0x7a448845338876 0x2c3c2bd82430d86 0x9f413b87df02e2 0x1f742a7853304ca)))) (q (q (q (w 0x1eac0e587d90466 0x159624281a90032 0xb341818179068d 0x1b2c44485ad0e0e) (w 0x15ec362894b116e 0x99413e87df02e2 0x2fc4392888f0a66 0x12142b287851862)) (q (w 0x16ec3d5843b061a 0x1f640e581a90032 0x153c48883a082e3 0x163434984388397) (w 0x12162028ac88877 0x14ce474867910c9 0x2b222b2c9330741 0x16fa2ffc033081e))) (q (q (w 0xe344ae46138146 0xf4422380710012 0x53426c84db0b6e 0x22dc36d811f023a) (w 0x18d431785e70baa 0x6418b80eb05f6 0x3e445c4071898e 0x268a08ec4c70032)) (q (w 0x2da41fa411f8032 0x6456443d19016 0x179e0258706888f 0x18be169819f056d) (w 0x16d231ac14b0579 0x16fa35acbef1552 0x6940cf85c701ea 0xbe43598635062a))))))) (q (q (q (q (q (q (w 0x16f42eb862911be 0x274309419f8032 0x1ace24584d68c27 0x1b0e00c81ef12f9) (w 0x1392362c24d0c35 0x1b0a370c5c70c0e 0x164c2bd472584ca 0x164e34a818d09ca)) (q (w 0xd1a3b8c0510b95 0x2f843ad47858302 0x1f663b8818c8f33 0x1f6e3e3804f0e0d) (w 0x25e2299c0f90a65 0x14ca40ec54b005a 0x14ce00c80f911ae 0x217610c82230a91))) (q (q (w 0x72a432c1ef05f1 0x221c496487989c6 0x287c352853e9147 0x6441948d789c6) (w 0x25f60678066925f 0x9d24d1c5910e99 0x80c55942758c3e 0x269624084d88c3f)) (q (w 0x26ce1a4834d08d1 0x1e60c4807904e9 0x25da13ac55b0a91 0x1543994a4186da) (w 0x103c20187049493 0x299e21384cc949f 0x1c5a53ec2730be9 0x2cb43a94a8180aa)))) (q (q (q (w 0x2f8404d87169553 0x1543914ab388ba 0x2b7e0258712957f 0x117e33f845f0941) (w 0x11041e5805112b9 0xe3425084a30856 0x287c56489fd0cf2 0x117c496442b81da)) (q (w 0x1fd222fc9fd10fa 0x1545a34ae59252 0x1e4451e878c95e3 0x209a3c1c7870f06) (w 0x2bd251ecaf513d2 0x1f0a54ec403153a 0x2c161a687bd1402 0x1d5222fc0f908bd))) (q (q (w 0xbc2583c7a900aa 0x6dc4ba4b2d84ca 0x13ec27b85a896d3 0x2f9e55a87f69797) (w 0x1f563ea80a70f35 0x2b2433c83cb0945 0x740324c07943e 0x308e07c87929837)) (q (w 0xb22614c01f00cd 0xe40324c2b83ae 0x2a62f080a8988b 0xb7e16f82790aed) (w 0x3722f0c26f05e1 0x179407e4c4b803a 0x6745c340fd8b8a 0x100620086b28bcb))))) (q (q (q (q (w 0x79a359c27b060d 0x153c3e84c4f8382 0x30ae61580e498a3 0x314e1328c4914b1) (w 0x66a592c3571649 0x9844b84c558432 0x31660b0873a98af 0x1d7262dc1a70235)) (q (w 0x12143834c5d80aa 0x317662e87c8890b 0x145a62fc9d30f65 0x1bda630c1df03a6) (w 0x1c02631c16102ca 0x2a942bb4c6582ca 0x6541314aa5815e 0x2db437c4c678322))) (q (q (w 0x2e845af4b6d98c6 0x31a63678177145e 0x286a635c5010335 0x7c20a4c6d82c2) (w 0x31be035806507aa 0x2fba638c1650e19 0x19fc51f4c7389c6 0x31de02586f498eb)) (q (w 0x58c37a825f1629 0x58438a4c7982ca 0x5a43994c7b82c6 0x1c8a63ecc7b0e2e) (w 0x1f8c0cd4c7f891e 0x101424786f49903 0x320e26c84db18fe 0x304438a816d0ded)))) (q (q (q (w 0x2cdc10f8a6e9823 0x29be247871e843f 0x31fa642c04b0e19 0x321e26c84db0806) (w 0x32260b2816d0e2d 0x322437c81630de9 0x323615f8c0c9917 0x323e39181690e7d)) (q (w 0x1f3a648c9fb14e9 0x324e39187051766 0x22264acc510b71 0x325e09a813b08b2) (w 0x20ca4f9c9f30ddd 0xd1a64cc6851862 0x32760bf8c9b84be 0x233264fc32514e9))) (q (q (w 0x2b742b74a119422 0x158c2d44ca18ae2 0x328e466881b148e 0x284641e83fb1421) (w 0x329619383251901 0x27ce3d489f30f91 0x2b6a50cc4eb1431 0xc0c53b4ca78642)) (q (w 0x6dc05a82c89953 0x225c1618b729957 0x24a42758c0d14fe 0x17ac6434a7f886e) (w 0x32b625980e9029a 0x25c40bf8451097d 0x1ba44b8882100ce 0xef401584531412)))))) (q (q (q (q (q (w 0x2342898cad0ffa 0xb1c162858d0b12 0x278a374c4371862 0x2b1c2f8814d00aa) (w 0x146c643837d0d22 0x282460f83970586 0x24a46188cad005e 0x2d245384397886e)) (q (w 0xb244f584790a26 0x10dc3748397011a 0x1ba6201883c872f 0x63c2758afb05d9) (w 0x2341e38cac9043 0x208621b88210706 0x31725a4c93b0a91 0x17c4656cb070dde))) (q (q (w 0x3172657cc870d22 0x321c34288bd15da 0x4745d74aed995e 0x2c945934c5d94de) (w 0x10cc163858708e2 0x27ca592c50109d6 0x27ce046805518fe 0x10745764b27858e)) (q (w 0x32761938c9c95db 0x32be164851308f1 0x32c62c184710a39 0xb840db89f30591) (w 0x27cc57683829967 0x31b45d649f39966 0x114c33d4aed94de 0x104c1b084330b12)))) (q (q (q (w 0xdfc4e183f707aa 0x19ea209c505171e 0xb0c658851b17da 0x11da209c37f0826) (w 0x2e3c2c18bed9512 0x28762828a1d06fe 0x12c38480f90e01 0x11c43764cb1829a)) (q (w 0xf1435b83f9127a 0x6443158a548ddb 0x295616e8b288c57 0x22e403286ed149d) (w 0x75c19f80e9004e 0x205c47789df0322 0x2340d48a1914ee 0x329c52a8ac5058e))) (q (q (w 0x30dc42846ed84fa 0x2ca613e841f08b6 0x107c59482e10d3d 0x2ca607583ee8d3f) (w 0x12b261bc3271531 0x2e3c5f644ad820e 0x20bc3a44bed86fe 0x326426c4cb39346)) (q (w 0xe745538ac09933 0x2e3c2a08a890cee 0x32621cec50506fe 0x2b060b18aa7891e) (w 0x2fb265ac03900cd 0x6445b44bed8a0a 0x1c042a78c7296d3 0x12c639c7110e26))))) (q (q (q (q (w 0x107e13b841e996f 0x2af655e88510c45 0x152c4fc8923195d 0x82455e8111005e) (w 0x248e16382c904ee 0x24b24fcc4ff0a29 0x20bc3f64caf81d2 0x32e613b889f1092)) (q (w 0x2f264228bc9105d 0x227c42488530fd9 0x6f41644cbb84ee 0xc8c0bf8346997b) (w 0x33061bf8476997f 0x152a661c20905d9 0x20cc4a84cc58412 0x11e41ca849892a3))) (q (q (w 0x14844a84cc788ea 0x1ecc5d987009993 0x333612485709997 0x4e2667c37f10c5) (w 0x9846544cd182fe 0x139c1258aee9953 0x33566188a5299a7 0x1d62646cc8d0a61)) (q (w 0x33562478ac119aa 0x26e42d98315188d 0x24cc4748c331136 0x1a1434586871282) (w 0xb1a66bc54f09b2 0x6c2209c413143a 0x1a5c30285cf0496 0x1b6c273889b1132)))) (q (q (q (w 0x20cc0e586150d62 0x1d942a781ef0b7a 0x30c415485750702 0x6c6282875f0e9e) (w 0x21f445b8ca309ad 0x1d9c66cc5910703 0x1d542478c310362 0x9e45cc4cdb9582)) (q (w 0xd8c5434cdd94ee 0x158437384e10dd6 0x1c943154a87817a 0xd1c1868a870eca) (w 0x1d9c64e8cdd04c2 0x164445b89c1059a 0x214c43e88cd12a2 0x1be466d87630a42))) (q (q (w 0x2a9c0ae8c7d1912 0x30c41168cd5091e 0x2a1e56087550176 0x335613e849d11dd) (w 0x336e1a3830311dd 0x31f464483230df2 0x1d8405d8aa702ba 0x1d92553ca871582)) (q (w 0x286443d84e11462 0x30c44fd87670be6 0xb745cc8321059a 0x2a9c2478a8705c2) (w 0x13b42f9487b9582 0x27ec3b385f395b6 0x2e64190848f10f6 0x2a9c16682dd05c2))))))))) (q (q (q (q (q (q (q (q (w 0x21ee5438ac11862 0x28c658a832518f9 0xb1c2c68b250169 0x13ac58a86e704f2) (w 0x1c541328070950f 0x2a1c0ca8c9d08b6 0x1ca4275804b0dea 0x2a9e38f87210e32)) (q (w 0x14145538cd70e5d 0x21ec38f87190e52 0x2dc441089f2954f 0x6dc61884eb1956) (w 0x27ce18686c29043 0x1bd4130817f068e 0x1c54410872f0096 0x6dc162826500e2))) (q (q (w 0x1c8438c8729154e 0x1792553c87b0e3e 0x1cbc12482c503de 0x2c54543834704f2) (w 0x21ec38f8c311462 0x179663e8c9d02ba 0x1b9c0148bcf00d5 0x32ac1768b710a2e)) (q (w 0x1cba560c1b709d6 0x9941868ac10d86 0x6dc13082c5068e 0x31f437a8c9d0bca) (w 0x1c7c553815d02ca 0x30dc1a34aa790f6 0xb7c1144adb82fa 0x15840cd86b706ae)))) (q (q (q (w 0x8a628084eb1276 0xf144b8825f0f09 0x1b9c1148227043e 0x32140cd478589d6) (w 0x2f3e5088970964b 0x321661888af1079 0x8a41138223068d 0x30f2114c4eb0dce)) (q (w 0x7bc0e58b8709c2 0x1c3456d8249187b 0x30c463187110e02 0x32260ae822902ca) (w 0x214153858f0701 0xcf461e8b1904f2 0x1c9422d4cab8492 0x66427e87f1061a))) (q (q (w 0x8a46558adb068e 0xb7c2098af08e4b 0x32743924af182e2 0x19742c78ca28e4b) (w 0x2141928249054e 0x1ed45bd8adb04f2 0x327411487250f62 0x72c1268cd28e4b)) (q (w 0x15d42828287187a 0x99435a4ca383de 0x287c36186db0d4a 0x1ad61a3830d1066) (w 0x153c651819b04be 0x1cec39a87450e8e 0x8a464487250e96 0x30c464c815d02c2))))) (q (q (q (q (w 0x20241b54725954e 0xdae0c784eb0dce 0x3112404cc31179d 0xca41a34bcf82fa) (w 0x9845e781811913 0x63c0c88809003a 0x20260578171011a 0x139c18a831115dd)) (q (w 0x1bec0f781cb0d86 0x2bbe38887010e16 0xd1c03280390651 0x594577801d04c2) (w 0x9941b5880902ba 0x6dc16482c5015e 0x1c940c8818f0386 0x1c962828575154e))) (q (q (w 0x1b9a404ccd90e61 0xc9c553c85118d6 0x33643894aef864a 0x1f4a635cc31179f) (w 0x294c1c0859113a2 0x20cc34284d707f6 0x328e0428039026a 0x2bbc64c816518d6)) (q (w 0x30c443d880902fa 0x1a8a655c72516d2 0x25d4428819d119e 0x9246358c9d1956) (w 0x5f45b48aef068e 0x30c443d87251012 0x2f3a467cc9902ca 0xe025e7cc310096)))) (q (q (q (w 0x233c64c81611346 0x1d32467cc310e4a 0x212450a4c6b8af2 0xc3419283271632) (w 0x1c0461e87109957 0x2c6461e8b7a99a7 0x9246698c9d1946 0x5940be8b69068e)) (q (w 0x20245b48c991956 0x233c618887b0e4a 0x1b6c4b283469947 0x153c61e88330492) (w 0x5843a5873b1346 0x328c5e781811932 0x1c945b48809119e 0x2fea392c87b1862))) (q (q (w 0x230c32148cf815e 0xea463a49658bda 0x29fc35d821f0e4e 0x93c410856f150e) (w 0x1c7c37a8165081e 0x223c43d86e70a9a 0x2b0235dc4eb0e4a 0x32740bf8a8704c2)) (q (w 0x232a35dc87b0d76 0x13546434821878a 0x92465083fb1042 0x2c541438325068e) (w 0x12c37a8c9d02fe 0x121c41986850d62 0x30c435d8b69111e 0x21ec39087190e4a)))))) (q (q (q (q (q (w 0x3ac45180708d77 0x1c7c35d8c7b0e2a 0x30c439487190e42 0x2bc16446bb90f6) (w 0x8a41b5c1b706d6 0x208624081708453 0x15dc07080850505 0x8a4451c821015e)) (q (w 0x1e12114c47b02fa 0x38a1b5c6bb06d6 0xdf414180230532 0x1e16057857708ee) (w 0x1aec23d84810352 0xdac5b48c310e4a 0x384227892486d7 0x2496057857708ea))) (q (q (w 0x8a41b581811042 0x8a6392847b0d76 0xdf40be80231549 0x11dc21981b7119e) (w 0x179c05784750592 0xdae23d848118ee 0x17941cb8279164d 0x32744478413162a)) (q (w 0x1cbc38f8b29175a 0x21ec114872506d6 0xd1c13289f2872f 0x5fc1cb82610c56) (w 0x1c7c3978b29175a 0x21ec392822906d6 0x32742408af0872f 0x179600e89a68827)))) (q (q (q (w 0x104e0c080390826 0x1f743a08b290f55 0x104c35dc9250902 0x21ec1b583970302) (w 0xdae114872508f6 0x31dc24087850bcd 0x1cc21cbcb6908f6 0x104e618872f1616)) (q (w 0x228a2f3c249068d 0x60435d818108f6 0x8a41b583970826 0x8a643d872508f6) (w 0x15c21b5c87b18ed 0xe5e290840f049e 0x32f2165c0af0595 0x31d43844413815e))) (q (q (w 0x66a35dc3a90782 0x2bbc13c834710ba 0x156410b472594ee 0xdc0f583150496) (w 0xb6c31685dd0bee 0x16c435d87250386 0x294c49985970e0a 0xe84419887d10a6)) (q (w 0x1c34380852112a2 0x594387870b0df6 0x21ec61882a913fa 0xdac0be8115045a) (w 0x104c41040378452 0x2bc4104217845a 0xdc23d82171856 0xde114836b02fa))))) (q (q (q (q (w 0xdc6188b6d13f9 0x120420981a8842f 0x10cc0eb8aa48bbb 0x1aee05784750592) (w 0x85c23d85dd1042 0xdac618822d006e 0x86435140378452 0x85e577834704c6)) (q (w 0x2082392c037179d 0xdc39282cb8596 0xde114836b045a 0x2c52392c481187d) (w 0x28b23c2ca7704f2 0x18b42fb83550ab2 0x25442ca859705b6 0x14842d886cb105e))) (q (q (w 0x2a8a16dc8330d62 0x1c9c4478355878e 0xd1c186853305b6 0x5fc3c281c304c2) (w 0x1c6439482a9193a 0x16f42eb8a1f0e42 0x221c636462d8e5a 0x1ca463d871500e2)) (q (w 0x16ca410c7210e32 0x13bc39885910a6e 0x1b6c2ea88210c5a 0x8b438f883310fa) (w 0xdc114887b1862 0x29dc13c8aa68a6f 0x741308c448c5b 0x32740c0862d110f)))) (q (q (q (w 0x14cc45448a3845a 0x32140b0873b14a6 0x24e42de8a1f0bae 0x97c1a3830d044a) (w 0x30c445185350c5a 0x8b411480370302 0x984644462d8a6e 0x31ba454c191031e)) (q (w 0x89611289390782 0x104c0b884810c59 0x8a411688a31152 0x18b601b85370302) (w 0x4d24f9c1bd12e9 0x2141768029005a 0x25241764a7f864a 0x29fc4f9801d04c2))) (q (q (w 0x2a1e2778181193a 0x15458389e305fd 0x7a449d85d70d6e 0xd1c35186e70b7a) (w 0x27cc1328195052e 0x13bc54388a914ee 0x8b429b81810c5a 0xde01b82291862)) (q (w 0xbfe2a782610d69 0xdac64e817f0f0a 0x1cbc38f8c31045a 0xdae114887b006e) (w 0x1c5441080eb12c9 0xdac43c87308a6f 0x1cbc39681ef0a6e 0x8a401b887b0e3e))))))) (q (q (q (q (q (q (w 0x14de2a78be286d7 0x1ad6025862d8e22 0x92440788330d62 0x9e45928327068e) (w 0x1e160be822d14ee 0x12c38086c30e21 0x1ac412486b49043 0xc3441046b59066)) (q (w 0x18ac13286b5068e 0x1e160be8785101e 0x1ac418685e717c5 0x1fb42a788330d86) (w 0x9e40cd8b1916f6 0x20861168a7704ca 0x5f43c28c9d110e 0xdac01b82291862))) (q (q (w 0x1fac03887488f0b 0x1dde3d987770f82 0x1dd43df80710e8d 0x9940cd8b7b09e6) (w 0x17762ee89fc80e3 0x8a46188879845a 0x221e3c28b6d06d6 0x27f423d86bb0e49)) (q (w 0xdac6188b6d110e 0x2ca43a446bb8f0a 0x21e2392c7b30fee 0xdac35d81811152) (w 0x21e61148c310f0a 0x5843a586c30e75 0x97c1a3830d10f2 0x22a453b82651042)))) (q (q (q (w 0x8b43c286bb0302 0xdac01b82291862 0x1fe453c87f68d77 0x2f1a361c8330db6) (w 0xb2c5f1882f0a9e 0xc941a382490d86 0x1ac40be822d13e6 0x203a361c8330d96)) (q (w 0x164442b4785996e 0xb6a410c7f90fee 0x23344e08521100a 0x26cc41986cb1796) (w 0xb1c2bb808d02e2 0xa0c43e86750552 0xd1c18682cb1042 0x6440e1897503a6))) (q (q (w 0x5f441986db0d86 0xdc43d8c31045a 0xa0e35d836b0452 0x30c450f86a50f09) (w 0xb6e35d8229006e 0x17740b084d51965 0x1ac436585210ae2 0xd1c39282491066)) (q (w 0x22a453b89f3052e 0x1aec14182db0302 0xdc618822d06d6 0x6c43aa40378452) (w 0xbdc41a41b1806e 0xea41e08b870eba 0x25d442e857b033a 0x319c131841909c2))))) (q (q (q (q (w 0x19fc2c8822d042e 0x1d9450f86bf10fa 0x9243aa8767187a 0x2da4411817d068e) (w 0x30c40d8887b0e2e 0x26243224229806e 0x29fc01c8135027e 0x8a464e8b99010a)) (q (w 0xd1c1248c3d0eca 0x1c5c618817d1046 0x2da401b875510f6 0xc5c2bc42298362) (w 0x6c43b382290e66 0x6c601b87551862 0x228c66e82ff0ec9 0x1ac41cb86f9193a))) (q (q (w 0x30c4116817d1066 0x1d8c3aa887b0e2e 0x1d72114c0370362 0x9941a3864d044a) (w 0x22a466e8a7704be 0xe5c4dc86f90eca 0x1ac436d85d7091a 0xc5c41985bd0d0a)) (q (w 0x30c411682290e66 0x1d8c3aa887b0e2e 0x214a112c0370362 0x1c5c11685910596) (w 0x30c4112876710f6 0xde01b81b10ec6 0x226c44c822f0ae5 0x250430a86b10db6)))) (q (q (q (w 0x7bc2a78c330d5a 0x323427084eb0e5e 0x1ca461882a90a0a 0x2c5410687210e32) (w 0xb8c38f82e105ba 0x6a0d8c87b006e 0x68412681d1000e 0x18442cb85db031a)) (q (w 0xe5c2d885ab0bf6 0x1ac436584870916 0x148441988cd12a2 0xb3461881b10e5a) (w 0x83439087190e52 0xb8c17082dd162a 0x16ca003c87b006e 0xc442bc401b9446))) (q (q (w 0x1b6c2d5852b0036 0x20cc243848b0d96 0x1c398859113f6 0x1c8438c82cd1862) (w 0x21ec01b82e30e3e 0x6e1278aa0800f 0xde50d86ef0e85 0x32fa0c6c54f148d)) (q (w 0x9f447741a19952 0x2ad40c6872e8363 0x6c40e8c7310b22 0x21ec0038c310646) (w 0x8a650c869e844b 0xa0e003822f84fa 0x1cbc64383c11195 0x1c9c34283fb111e)))))) (q (q (q (q (q (w 0x20cc56489fd031a 0xa0c39885910856 0x1ca461882250e2a 0x89643d87210e32) (w 0x1ac41cb81a10de9 0x1c618822d1066 0x68643d872d0e56 0x120428483bb09b1)) (q (w 0x18ac22d86ed09c2 0x2b14575819d0322 0x18dc643428384fa 0x1c9c342854d0e5e) (w 0x10ac4198a47031a 0xa0c39884ef0b22 0x1cb429081a10e2a 0x1c618822d044a))) (q (q (w 0x21ec39087190e52 0xa0e46283068343 0x17cc39885911095 0xc84112872d0a42) (w 0xb3416e82e1162a 0x21ec0038c310342 0x31ec19181b08343 0xa5e1918cda844b)) (q (w 0x31ec191822503a1 0x1c43d8c310342 0x74608289e08343 0x63458c422583fa) (w 0x77c28b42cb9092 0x8640e842db836e 0x107c19183470596 0xd1c55a84f105b6)))) (q (q (q (w 0x746171832302fa 0x12040c089230e0d 0x27f41a3808d081e 0x89c111892d1592) (w 0xbc2a5854910a2 0x107c1048abd01d2 0x1c0d082e3045e 0x2fb438342199862)) (q (w 0xb6e26c89710902 0xfec0c0825f00d5 0x9c0258ac905b6 0x7f447789e10586) (w 0x303434282cb0642 0x86420f84f11066 0x30c400381a1045e 0x5c42408c988433))) (q (q (w 0x63c0c989dd015e 0x68417180070432 0x29d453c8b188433 0x269424287c68597) (w 0x66a16dc8330d0a 0x103c5e442ff8e8e 0xdae41986cb107a 0xdac24085ff0e0d)) (q (w 0x23465789de8777 0x9f457588770c56 0x7fc131441985c6 0x5f41a342638d46) (w 0x104c1dd442b8646 0x63c661441385c6 0x15ce2778413090b 0x68410c84190825))))) (q (q (q (q (w 0x104e1168c31000e 0x2f9c2bcc845137d 0xc8c21582490d6a 0x15cc41986b105c6) (w 0x30c400382190832 0x38a2b9c1a1045a 0x11d40eb8aa5089e 0xdac057847b0592)) (q (w 0xb8c20985730776 0x1c0d082190832 0x2ad21ddc22d1862 0x249410944138646) (w 0x1fb42bd847b0902 0xc0c53a88491972 0x9940c082e304be 0xc04176421384ee))) (q (q (w 0x104c10983470642 0xc060c084ef05c6 0x212458c893f0fd9 0x32fc64e830314ea) (w 0xd1a2b9c27704ca 0x15cc16582130642 0xb8c53b82770602 0xfec03642138302)) (q (w 0x24940d442cb907a 0x10ac165847b0902 0x6041098261003a 0x1b2c36d86bf0776) (w 0x10641718833143e 0x8b461880070342 0xc8464d41a98432 0x318c01380648427)))) (q (q (q (w 0x13b40eb842b13be 0x8bc22d8aeb102e 0xb8c13e8ac5083e 0x1214131421982ba) (w 0x744277870f0c5a 0x10ac12488330d62 0x5941718c3116da 0x1c0d081a90432)) (q (w 0x147c1db422f845a 0x7405781e702e2 0x66c4ee81b704c2 0x268c419841f0d96) (w 0x58461881d10e8e 0x8bc109822d0432 0x68417181a902ba 0x1ac466641d1800e))) (q (q (w 0x13544198521197e 0x227c65d87ed0e8e 0x5741098c3114ee 0x2852131c22d000e) (w 0xd1c3a589a3061a 0x98c13084850856 0x86411781d109de 0xb8c0d4815d02c2)) (q (w 0x1c618822d0342 0x82432283088343 0x1d942b7854d0dce 0x103c419865d0d62) (w 0x30c437c849d0de6 0x6a60d0800719aa 0xd1c130841f1731 0xb8c0c08213093a)))))))) (q (q (q (q (q (q (w 0x1c0d087170352 0x223c4fe400790f6 0x1a146088c828343 0x153c5ee41a99066) (w 0x86620786f683a3 0x8be1fd83f7149d 0x98e38f84830f55 0x1d2a165cc110341)) (q (w 0x742180c6f7167a 0x1c7c38087b5049e 0x2c8c460864c83a3 0xe5c37a43b7975e) (w 0x29bc53e43bb891e 0x643d387af0eda 0xc0610c83008833 0xbb2242cc1113f9))) (q (q (w 0x5cc10b818f1332 0x15ce4ce8006842f 0x22540cd802f043d 0x9e40db86e70a02) (w 0x13ac05882c70592 0x304400381a1043f 0x24f435b45018ae6 0xe0e0588383198e)) (q (w 0xeda2edc5730909 0xb1c4f5841d04ca 0x29bc44780b10706 0x14042ed847b175a) (w 0x307a1c1c573000e 0x21943f380e90fe2 0xc0418b864d05f6 0x175c163826503a2)))) (q (q (q (w 0x1374348868b1266 0x2c41638a1d149e 0x15cc60880070596 0x210c32643018706) (w 0x99450e8baf1906 0x223c05882c713d6 0xc0423d8bad14de 0xc062b98c11000e)) (q (w 0x7444fe83b71759 0x29c4132841d086e 0x13b40588897058e 0x30441c183010596) (w 0x1eca180c0070ae6 0x6c2a685210d1a 0x29bc0e8816d174e 0xc0400c871f0e02))) (q (q (w 0x293c2a68a608603 0x11dc289837f0dce 0x29bc44780b10592 0x1c4fe847b175a) (w 0x6a21c1c5731822 0x121444780b117da 0x1c2b9838309e2 0x5b440441a98602)) (q (w 0xe0c639870e8707 0x85c47b888f09b2 0x1aa4277800702e6 0x6a4419868514a2) (w 0x204a10bc301045a 0x85c608836b0776 0xc040d48a511266 0x85e4ce873a8353))))) (q (q (q (q (w 0x6438087b70832 0x6a600383010352 0x2742180c1790da1 0x294c64781570d3a) (w 0x10ea1c1c88f0342 0x5640ab82c3021a 0x87e275821f181a 0x157c2ae83dd1875)) (q (w 0x119c1b18146876f 0x1a141d788db0f52 0x1eb40b484d900b2 0x6438f873b0f6a) (w 0x3a40b8888f0706 0x5640ab808d0162 0xc04454821f13b6 0x1660d4800702f2))) (q (q (w 0x87e4fe8a53191d 0x5a44594383911e 0x1c7c39d87b30f52 0x223c43883830032) (w 0xb2404680b102e2 0x22a402c81bd0286 0x6a40bc822d0602 0xc040d44059800e)) (q (w 0x5a463541bd800e 0xe0e447880913fa 0x24ec2b0835713a9 0x1d3453c874a8777) (w 0x68450f816911d2 0xd1c12f83bb0a92 0x5e44048383061a 0x2d843d641a1911e)))) (q (q (q (w 0x6438f87b70e76 0x3a401680270342 0x5c44ed814302ae 0x6f402c88f702f2) (w 0x2fc40d4800702f2 0x13ac6464059800e 0x6a6665871e8343 0x27f20dec34300b1)) (q (w 0x223c0d081d10032 0xb8c2b98c1105c2 0x6f400388f700b2 0x6447b82ca8343) (w 0x15cc0de81a10352 0x16417182cd000e 0x1ac1cf80248343 0x295412f802580ca))) (q (q (w 0x5640ab82c1004e 0x5e402c82e105c6 0x4820d0c0070342 0x6438f87b70b22) (w 0x1b4460889fd0353 0xb3400388f7111e 0x6f40d0805905c6 0x645d581a8837b)) (q (w 0x9412f8c908353 0x5e44478157004e 0xb840de83010352 0xb8c0d0800705ba) (w 0x5e447b8059059a 0x1f6a02cc007037a 0x6865e18ba90ce2 0xa42095c1e50255)))))) (q (q (q (q (w 0x96447041bd830a 0x7961548ab283a3 0xbf212cc01905f5 0x6417c42918032) (w 0xb2e00c85f88583 0x2c3a17cc0190c99 0x132c1f642fb8fda 0xe0e2608b2285fb)) (q (w 0x57a1ddc4c718d9 0x131451c415f8666 0x10662608bf687db 0x243a21dc18715a5) (w 0x5a40904485830e 0x15760c58c468a03 0x22e22b9c01911bd 0x130c50744c7898e))) (q (q (w 0x59e0c481668987 0x19c22edc0190c61 0x63c5d145dd8982 0x18ae00c8ab88bf3) (w 0x14ca318c3350c69 0x5dc45845338982 0x16ee2dd8c688c6b 0x2be2287c3330a1d)) (q (w 0xcc431746378032 0x100626284008c5f 0x2fa2262c3331369 0x13ec2ae44cb8996) (w 0x13062608ab68abb 0x9f4163814f12e5 0xf0c4b746458686 0x8d426f87108c9b)))) (q (w 0xc241868c95009e 0xb6c527896f0062 0x1a1c47480590c8a 0x5e40bb888f09b2) (w 0x11ac00702ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134342),(3,100615917912111),(8,10603716638),(10,693273019548548698589418889223),(12,516155),(13,3837346154078225563665),(18,6494010606654292369548),(25,95),(27,708167594684214036332414230550),(35,522476387559768120),(44,102266863075375),(45,386607293587039181402775829885109162639377),(56,460568102880753210468709171231),(57,13208765036330985783399),(60,34456821090472030252523526),(69,119309092487317),(71,8966185102140568354862),(73,95663820357678),(84,118477903405421912725274630),(94,129206509478033),(96,381132868086438622484051445136945460723729),(119,129204293869614),(126,163425615864568328805763137542),(129,120407261962397),(141,13208386729564038815782),(142,3357667741823068790806),(143,11585073225236054728730),(144,522452195149611033),(149,15637610633),(161,13624410271),(163,113812742340767),(168,87421510426774),(175,86441664338046867269173273),(179,247607957310063223078939590662),(183,968361341596418201),(184,1753174),(198,63778855829566),(207,16617256657240110539194005292897812511),(208,40213568967687903026431175108573003798),(209,1612345298024587305),(212,8929061886978221924408),(214,95668182589486),(215,10847144907794660253702),(216,133603280773303),(222,1819518574713471015),(229,481939042507120682),(232,11745468561),(237,12416573609),(242,711652309847171095),(248,1342104577880981547),(249,1342130966160048171),(250,6126025544605040431963892701560870),(253,203417369460786),(265,842274296999182481),(267,102265252167708),(268,85771571306524),(270,193518274609177),(271,7600761203479397728318),(272,102816082665626),(274,12550774941),(276,1094501715594895538),(279,13288734801),(281,129205167054911),(282,4746626129676830107952344629755951),(288,133055739773139),(300,1414163272303001626),(305,963872585039945786),(313,874020428042537562464785285149),(314,1058458625931321514),(321,6936818042712181391418),(328,1414163272302936090),(329,12215107647),(331,68915671629080377819373713),(333,1094498968963571893),(334,102816753819818),(337,16443408573),(341,13960339627),(352,1414163272303001642),(357,1842006885835063326),(364,16617053857906804222971016431100248089),(365,7896134284242072354848),(367,1094492919233421465),(374,129207784276138),(375,8375646067713761468582),(376,423371354281492506),(380,1414180314733232157),(381,1035926882221416550),(382,12322906976431257542726),(383,810742502202245148),(384,10671595665),(385,8412557571359201697937),(405,108207863961089854363459622),(406,133056342933609),(407,128658296356969),(411,2332724720840802859981884514107421),(413,8412710711340798935190),(424,12027736546106740891654),(425,12470512451469747757074),(426,1094503916765896861),(435,1022416083339305128),(436,61146861105552418620322696314306756642),(437,73148498237529000757411872),(441,12027664488512367419398),(442,13893156939),(443,6775131975356348764950071230414920),(448,63777983365182),(449,1558295504352665629),(450,129208053055695),(451,125357010673832),(456,7674741838960152158348),(457,34760565381074805980643366),(459,202317052108817),(462,8929264587448589607080),(464,28454928443),(466,129207784661199),(472,1486237360290627659),(473,32040223946947669793529928),(475,130307832676497),(477,1288061931101593622),(488,121509928059024),(489,15680218895398507986956),(492,12618090910408098652182),(497,584376615431939793531317059724),(502,193519348686880),(503,481917598876016666),(504,3468397754109376454685),(511,202317119479885),(512,23622967369),(518,1540278906819895321),(521,15772115101),(523,14027440272),(524,193520153657361),(527,12550856885),(530,6936696433977169445009),(533,842274297200484505),(534,12470512451469814947858),(535,12470512453668838203410),(541,30225285546890752019488808),(547,51682415697952),(550,981884784928833599),(557,133605830852786),(559,28413114460212457145368607),(565,1026940026482221263),(578,30225396254380090710122536),(582,1585355589788876830),(590,103916399476766),(598,990912328639266973),(605,14832844956),(606,1585318751786762257),(608,63777781825596),(609,34759975013199155648790553),(610,11437373169657520209951),(611,2951758292564691861526),(612,23576488659887274332389382),(613,1558304301049831450),(614,1558295504352436253),(615,4280113051144815247392),(616,12617969311018801094687),(617,927837191354318910),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(640,522452195149586457),(647,11437373169657520111647),(648,15637995687),(652,2028448957264014187374391855513634),(659,129207314800721),(663,15638249672),(664,133605830893746),(665,126042102344528122318643231),(667,202317321003056),(672,1044962122311327951),(674,12550660253),(682,1711431637256339501),(686,526977238139502632),(687,15906717868),(688,15906472108),(690,24763940923),(691,118209916428351),(697,423370803921633306),(699,968375087236792473),(700,13577839545336543887408),(702,4280162597888548290608),(704,409871550716837919),(709,1040418382992457758),(713,67133518563449852033142546417290903586),(716,11745468586),(717,16443654356),(718,16443654324),(719,16443408564),(728,24696913997),(733,100067236323391),(734,28991799358),(735,1751936541212688390),(736,10671595674),(737,1769950939722170374),(738,1787965338231652358),(739,14315123789751604543522),(740,2312442300355490579888528234397714),(741,1823994135250616326),(742,1842008533760098310),(743,15089887040847405711394),(744,7933045822526021877904),(745,2941239),(746,3514655),(747,3547451),(748,1697916440328028202),(749,423371354281426970),(750,4243161012903637942294),(752,4243174508307478405146),(753,3547417),(754,761196308224680076),(755,103366442352689),(756,3547421),(757,2892063),(759,12550668447),(760,3547423),(761,73450729890642175456633005),(762,193518274584593),(763,14794739135668052885538),(764,1035927981665935533),(765,14499591248083033849922),(766,16309330098),(767,4161011729),(770,3350823),(771,3187043),(772,3186987),(775,3350827),(776,14942313105852063088706),(777,14351864157160289329175),(778,3547439),(780,15772278865),(781,4317029045194266574882),(782,963869287847886934),(783,103366643802269),(784,229255892582450),(785,1058470169796755610),(786,3449143),(787,15772278982),(788,3547447),(789,777500098112323837167787278395),(790,13577857559734784491536),(791,1396146124410445865),(792,93693780387187691532574747),(793,118207567044679),(794,14429708441),(795,11437499272096421175318),(796,247606446115881701997610811420),(799,16443482301),(800,10551929453568162258970),(801,11585037195888474431514),(802,1094477526070468767),(803,13624541359),(804,396364600662482975),(805,124829265653053476353802327),(806,8929210537655454359706),(807,15052993570294320398402),(810,927837183837200401),(811,103916332564659),(814,481936842544365616),(815,423388398255325210),(816,8486475169637500305608),(817,3481935),(818,3514703),(819,3187027),(822,102816283861146),(826,3514711),(827,1040456873416392902),(828,3416411),(829,1040450275608510671),(831,3514715),(833,4243161012352271704089),(838,133606502392039),(839,133605831188693),(841,133605831123122),(844,1612380482799722594),(845,517972787932397606),(848,13651113095330339184727),(849,129207784317098),(850,3416427),(851,206715904393272),(852,3481963),(855,24361287742),(857,1094478076094881946),(859,15772287183),(860,725166411156275228),(862,4280162598437968642098),(863,3416435),(864,3449203),(866,35365101938231432385519650),(867,128108541436054),(868,1094498966547349654),(870,109415461452999943349174379),(871,100067236364351),(872,10738720925),(875,13356541721272637874250),(876,121509995208909),(878,63778923020368),(879,13892198475),(880,262474119626695491017844785186),(882,190225914224714),(883,15839617250),(884,423386748786556960),(885,196819494387782),(887,10551947470165694996502),(888,282280555275775397087943393298),(889,711647909250457630),(939,1058472918575866025),(952,14942159963120948469778),(955,69520097519254217817325599),(961,6937183316949163745137512682283054),(972,7896026205551489368087),(1002,8043744286519219970071),(1004,2028404384168122559704495900844050),(1022,1094495120471548102),(1023,1504246261309063238),(1024,183623744045126),(1025,196819561537603),(1026,196819561537571),(1027,125359158403281),(1029,13893189833),(1030,118761685925959),(1031,1035907085977903135),(1032,3383655),(1033,126454038577241),(1034,126454038601817),(1036,103366643826715),(1037,3449209),(1038,8670996659618042208458),(1039,124806986391724),(1040,14020615495787379212348),(1041,851272699154243614),(1042,1026940026482163865),(1043,202317388120143),(1044,16242221173),(1045,3800452661533363929113),(1046,4280068011849469591584),(1047,206715971493976),(1048,8486484160886587252763),(1049,27716730942),(1050,190221619118106),(1051,118211393167510),(1052,1026942225236975816),(1053,486445940266885152),(1054,423386748853665824),(1055,14698143901),(1056,32039412254177977467813894),(1058,126453501706321),(1059,86871082934302),(1060,1089970077414260853),(1062,522469239727571000),(1063,3481959),(1064,124806650757288),(1065,522474187932762174),(1066,1040456872678252694),(1068,18136064257745605194104854),(1069,968389932254576791),(1070,129206173704365),(1071,1094495670428688586),(1072,3652689537967054798854),(1073,1026940026280861894),(1075,32644945142697761582694417),(1076,481942341042176062),(1077,463922444034883632),(1078,1026937277300465809),(1079,194071587651640),(1080,126458200187082),(1081,129205167055014),(1082,91277699689437103546294314),(1086,28723363902),(1087,28413114347620815381717014),(1088,101166882226237),(1089,8670739917045080899614),(1090,113812943978641),(1092,1585318751786704913),(1093,8412670174545569169553),(1094,133053592060083),(1095,14362542169),(1096,1040455772025569454),(1097,111829918476942290041921591),(1100,208914457518133),(1101,202317387653161),(1102,118211527385238),(1103,8412557571359201657000),(1104,56628540022801),(1106,102266998014131),(1107,517957941303967769),(1109,127008761110703),(1110,125356742115481),(1111,792721505079361617),(1112,118208238706841),(1114,522461540931338265),(1115,3514721),(1117,15772025007),(1118,3383643),(1119,3468397761807501574176),(1121,3416379),(1123,127558852591655),(1124,120410617757883),(1126,28186492990),(1127,534855083523314635301201322128),(1128,10671571097),(1129,126458401571015),(1130,27586958531725566733702461551460960173513735553030),(1131,34760565381074806249078826),(1132,3449175),(1133,3383639),(1134,35063092006408789804073008),(1137,117659958714422),(1138,2892119),(1139,13023824702788266934294),(1140,3416445),(1141,14315123807345938333762),(1142,16443449524),(1143,12617998514),(1144,85837090770293658317168659),(1145,12550660246),(1146,1062978718233223343),(1147,118209782218911),(1148,2028466290842674116885172300431366),(1149,481933542667059217),(1150,3246987288378746650656),(1151,127005875372207),(1152,193519885615136),(1153,3383631),(1154,50033685151776),(1155,2842967),(1156,127008023118031),(1157,8412683688093633077452),(1158,257522661258232982507863982102),(1160,1914089222441812010),(1161,133051511119902),(1162,8486484121853924925523),(1163,8929260079443331440723),(1164,196819494158374),(1165,11745444001),(1166,127008761233447),(1167,8633787858466026315806),(1168,108207790133570167694999582),(1169,4908925025725567396295265016414358),(1170,65289927187904618030137497),(1171,8412701700842472407194),(1172,16309330130),(1173,12550799535),(1174,3468267126628559306774),(1175,27716730939),(1176,119310904770704),(1177,3481969),(1178,27506309415048038391693334),(1179,117659421843502),(1180,129206173802669),(1181,15906513068),(1182,14295900304),(1184,3383659),(1185,247615514129579597174357114886),(1186,8458680984928181307452740694925394),(1187,101717040799896),(1188,792727553399988360),(1189,3383667),(1190,8486484158686758821927),(1191,111613048217770),(1192,468426044199125048),(1193,102816753819802),(1194,1670892643272114214),(1195,247614002861602096447494873094),(1196,12416393279),(1197,120409073909919),(1198,247613398103517356855681761286),(1199,1044962121573064870),(1200,206715971100697),(1201,4280162596238945353778),(1203,119308287082633),(1204,396364601333694486),(1205,203417369329714),(1206,121510196510876),(1207,8929210537655118815386),(1208,113260302041135),(1211,13208332681418425950255),(1212,1026941125456904346),(1213,1094498968359354550),(1214,65591900280288359054712972),(1215,15772434587),(1216,129207314800838),(1217,1657381842778980369),(1218,133055739748507),(1219,194070782345272),(1221,1896072624640639014),(1222,126456052441243),(1223,1058472916629209118),(1224,11744403495),(1225,129205167063215),(1226,202317119225873),(1227,13651108582383788974135),(1229,409875950105526298),(1230,1302685),(1231,7933032306231595098282),(1232,11745444009),(1235,761196307687768200),(1236,3357667750071486382106),(1237,12618090910408166268950),(1238,62871706577752443885592712),(1239,128107534688406),(1240,13060772240176380764199),(1243,1058466323049865370),(1244,25502244924),(1245,3468384250458863304726),(1246,1094495120404332698),(1247,202317320814640),(1248,3449191),(1249,127008023109834),(1250,96768768606367),(1251,1026942225639637192),(1252,11812593819),(1253,10847144907794660253719),(1254,10671570977),(1255,1693417237404647449),(1256,13960339611),(1257,206715971493944),(1259,129207784677578),(1260,779210707002671252),(1261,14698152095),(1263,1094503914618151066),(1264,102815948423322),(1265,7600896314770914394139),(1266,1089968428347703312),(1267,13893157019),(1268,3023201),(1269,1094495120471548054),(1270,1094503917571113162),(1271,1058466322915647686),(1272,11745443985),(1274,120410617782426),(1275,1058470171944542412),(1276,127008962789574),(1277,517965640100200504),(1278,51682952593440),(1279,12618090910408166268998),(1280,481935193411280958),(1281,50033282596926),(1282,12215115830),(1283,990912328102273183),(1284,14765744338),(1285,199018786078794),(1286,109412682498185),(1288,62565379549307517312172054),(1289,120960977617099),(1291,12765628834200219279389),(1293,86441664356061815668711446),(1295,27918057534),(1296,8195034425530292109978758507986978),(1297,32946327961798488759795746),(1298,202317321011280),(1299,87421443293329),(1300,126458200187035),(1301,1099011914909311159),(1302,202317388111945),(1303,102816552321087),(1304,57128091413444193608278040),(1305,118208171548817),(1306,133604757151925),(1307,118761684885527),(1309,193520354983961),(1310,59380607868960),(1311,1558295503815794719),(1312,108202661326189092844003375),(1313,103366642786331),(1314,73448811005867359876907034),(1315,63778922938430),(1316,711654508333490204),(1317,129207314825403),(1318,127558852821031),(1319,13825605713),(1320,28454928446),(1321,5906227262),(1322,1094476426558980268),(1323,14698537041),(1324,3468267139824309649430),(1325,113813011087441),(1326,113813010128967),(1327,972895731106177177),(1328,3984920102270660771869),(1329,486437142495985696),(1330,87971601760283),(1331,12765664862997775114269),(1332,1099011914909573335),(1333,8965919310588454338586),(1334,10671538321),(1335,102264782659642),(1336,133605831114962),(1337,15975159621249294188566),(1338,1089970077414260850),(1340,25502310507),(1341,9039940540592490430638),(1342,284756435428052058141351976977),(1344,711652309310234648),(1345,7933032307880862539931),(1346,1693555777816100905),(1348,1040456873416532166),(1349,102266258841655),(1350,127005338452137),(1351,1044962121573015718),(1352,8929206035155875692742),(1353,1666456664482406450),(1354,1067478470241165512),(1355,70124486732194071539032209),(1356,1026924630433398941),(1357,118761685434439),(1358,57179906637856),(1359,522469239727554592),(1360,3837346154078292672529),(1364,927841589400092719),(1365,127008761258150),(1366,133053592027315),(1367,8929066404873313271962),(1368,1089973926376063130),(1370,129205234262173),(1373,391857152744218649),(1375,927825089276403736),(1377,111838699131638170830815314),(1378,1094477526137757862),(1379,1026942225773822109),(1380,51682415722528),(1381,8560329705972183711912),(1382,8929282601847367581903),(1383,8929070911221921120426),(1384,58830852128847),(1386,4280162592940142247998),(1387,127006881423459),(1388,196819494387750),(1389,8412544056711290527897),(1390,4021863132213474132002),(1391,1089950282311655455),(1392,833253901725696136),(1393,202317321011279),(1394,15369650290),(1395,6494033124652764766344),(1396,9003105606939157643476),(1398,708157923277918347322682761238),(1401,129207314809039),(1402,23622967328),(1403,7718027324),(1405,133605361377451),(1406,819743103312715800),(1407,8412701696994047139994),(1408,25502310460),(1409,3936236714246719345914342993449292516150231065),(1410,1053962164874272830),(1411,927843788423381039),(1412,27649794155),(1414,972895731106570441),(1415,125356406612143),(1416,1026942225639629000),(1417,101167352037427),(1418,810742502202212376),(1419,3984920106667969085457),(1420,1053941280395296874),(1421,27985338428),(1422,936845491261538385),(1423,206714091937817),(1424,1094473677444317352),(1429,129205167079578),(1430,806196014372839450),(1431,123615100291544634567647238),(1432,1058448728716075162),(1433,819750794995089425),(1434,50031940075545),(1435,1094503917571096746),(1436,208914457518109),(1437,4243161012903637942298),(1439,122407096840658888262115334),(1440,102816485294234),(1441,819754100107386934),(1442,986391685037899933),(1443,927840490828922958),(1444,1058460824954568874),(1445,1058449279075868826),(1446,126456052441258),(1447,129208052793519),(1448,12214255646),(1449,100059182276625),(1450,124807925784691),(1451,8486430115490425069607),(1452,1094478076094881962),(1453,851280396406726710),(1454,14021110822468768743504),(1455,102266259095598),(1457,26599578125317124093378585),(1458,101716369547318),(1459,8523422699330979070151),(1461,968388282986971311),(1462,86871888756769),(1463,8523422700980582056135),(1464,1040455773166624934),(1465,1094498968963571890),(1466,103365905481785),(1467,8966135553749580988598),(1468,1089973926376104090),(1469,837768498281513018),(1470,981886985562701887),(1471,128658095792295),(1472,1612398074918617126),(1473,8523413693780991590574),(1474,1878064824006098994),(1475,3468267135425726201894),(1476,981870484633411611),(1477,100066296061983),(1478,11437499272096421175334),(1479,125908511481958),(1480,103366643761311),(1481,6862999540121648562234),(1482,102266796490815),(1483,56523923687580202316316702),(1484,810742502202261534),(1485,24898330684),(1486,522480785270734898),(1487,1058471271456170138),(1488,102266795712559),(1490,121510666354899),(1492,1089984369185931311),(1494,85772108242972),(1495,119856968712281),(1496,224308023312483),(1497,463922442423967761),(1498,6863008549519725232191),(1499,986391685037899935),(1500,3122240455364105195389350213347628507411390471),(1501,282281160255261575416230772770),(1502,11745353873),(1503,8929070911222122463386),(1504,981884786002575423),(1506,133054732345422),(1509,25233760344),(1510,8486321992267675230262),(1512,3247018815224667176982),(1513,819750799357239312),(1514,2028466291749516073564784185065478),(1515,86871619870750),(1516,6715425585332479049791),(1517,128653464543262),(1519,7969961829223346978968),(1520,963870386016215063),(1521,202317388111920),(1522,65289410570967669760229521),(1525,990912328639144093),(1527,13355929156955920621615),(1529,118210050842783),(1530,129204428857517),(1532,8633913996085943459883),(1533,534855083523247076908274466960),(1534,118761685925911),(1535,113261912137782),(1536,65288783476248604570755208),(1537,11812593703),(1538,1925349),(1539,3468397755758845100058),(1540,1089954680358289440),(1541,126458200187051),(1542,127008760987814),(1543,837753097735847968),(1544,85772108693537),(1545,711654509138894875),(1546,6862891406993494630427),(1547,193520355377177),(1548,1035926881885814886),(1549,6494015110253986848908),(1550,1089957980906864687),(1551,8966144560948835467414),(1552,129205167055017),(1553,6863008500583537827867),(1554,93694038682141518159069203),(1555,129207784300714),(1556,7674750846159474008204),(1557,65288783485260751829147798),(1558,16443654361),(1559,539805937133561809179447034001),(1561,1630361895557357615),(1562,56826413437437686773571754),(1563,125357010518173),(1564,927841589534507071),(1568,222109000056931),(1569,3383358),(1572,15089887043596923011106),(1573,55616823422429918951276689),(1574,129207784399023),(1575,574473698252265859756737241224),(1576,128656685768782),(1577,8295948740654211127037842845614102),(1578,1026919682966642856),(1579,927838841360072751),(1580,837755296490463263),(1581,108203104088588605979025455),(1582,539798077787248942869794512918),(1583,13872987473606244515896),(1584,127008761061545),(1586,837748699420696607),(1592,125903745327135),(1596,6641625096038660710431),(1598,86871888822305),(1599,113259898937422),(1600,981883686357368922),(1603,1585380328733392928),(1605,86871620321313),(1609,69520835371025860387258424),(1610,1711496515086303292),(1611,56826155070416369027842188),(1614,101166680875153),(1615,8929075406574271570034),(1618,981888633891168346),(1619,1094503914618151085),(1620,569521333742904006832557506705),(1622,5801308950768048777592174132060182),(1624,47524322875161557932398246693529968662),(1626,936836693960564872),(1631,842274297200484497),(1632,1040450275608486038),(1634,129207784521915),(1636,463922444571754552),(1639,8523422702080295076047),(1640,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14741b188e709b1 0x56c278808d0586 0xcfc18383090412 0x5dc447815d02e2) (w 0x137e00380590c8a 0x68211ac64d0469 0x82411a808d1816 0x5740bc833f0612)) (q (w 0x191426f8177111e 0x1c0ad800700b2 0x68600380590216 0x68402c85ef000d) (w 0x1645f980068343 0x148455040598342 0x1c040b6871e8343 0x1f941cb870882db))) (q (q (w 0x19e435f8944846b 0x14761fd864a89bf 0x1916190831f14e9 0xd1a325c3231689) (w 0x13d45dd464d864a 0x153c619889b1132 0x67458986bc8ce3 0x1a6c2c8854f09c6)) (q (w 0x1fd42be87ec8d37 0x1fc4132889f1052 0x684380457d913e 0x1eaa34ec0190f66) (w 0x6434e869f8902 0xb6e0ae82da8d3b 0x17662a784e30bb1 0xcb64a889fb0659)))) (q (q (q (w 0x1cea356c3171041 0x1e9c3b6870114fa 0x1ad600c87b70f5e 0x1eac240854f14c5) (w 0xbb235dc0190f6a 0x2c0235ec321040a 0x284416d46c3861a 0x18b4290899485b7)) (q (w 0x1bde25e87008ddb 0x99440886990589 0x4c4ab46998d62 0x107c22d40138a12) (w 0x1c3a20fc27d09da 0x14dc58c424f849e 0x1c1e12d824905f6 0x1c1a392c9210ec5))) (q (q (w 0x148460c470784ae 0x1c1a3c2c8490b56 0x95c12d8b7b0aca 0x237434c8be28acb) (w 0x164427185210a9e 0x643db87b50f66 0x1ecc35687488d33 0x1c1e32983728d5b)) (q (w 0x260c2b88a5718a1 0x1eca3d5c52117c6 0x643db87b50d36 0x286c193874a8d37) (w 0x1d2a3e3c7b51632 0x1ed43e38a1b064a 0x6740d987251372 0xb1c162808d0162))))) (q (q (q (q (w 0x1b6c2de85f1111a 0x1a6c46689c11066 0x71421d469b861a 0x24cc284853b17c6) (w 0x1b4c14588111282 0x83462f89630d96 0x14842a784e3008e 0x1ed43d98b7b0b22)) (q (w 0x11e00c87b70f5e 0x285c25183750f51 0xdd63d6873b01da 0x10ee247840f0de9) (w 0x16ac2b886c50ad5 0x128e2908803100a 0x133a362c25717e9 0x1644290848f081e))) (q (q (w 0x1edc3d9871f0e02 0x2dc40ec839c8da7 0x3ac12c439d8a82 0x444294541862e) (w 0x6843d947258ec6 0xc340f482c08343 0x1f6e240861c8f8f 0x10740ce89550afd)) (q (w 0x15dc23a82c904ca 0x138c29080af05c6 0x1edc3d987b50e3e 0x1cc4039872e9007) (w 0x1ce058817708ee 0x138c0468a9b0a0d 0x1c5c398872f1436 0x2462402c47b175a)))) (q (q (q (w 0x11dc1648363033a 0x2b22404c0af05c6 0x2024402817f0876 0x57423d852100e6) (w 0x270443e85d5091e 0x872039c019119a 0x1cdc38d848f04e6 0x103c37e817f0302)) (q (w 0x14842c8854f0dba 0x1e043c687910f1e 0x16404987890ed2 0x8242a3443b82ba) (w 0x164407786dd0a9a 0x1643c687910a42 0x2402077c4ef0876 0x5cc0d6873704e6))) (q (q (w 0x1e043b4878902ba 0x1c6c1b18aba84e7 0x1cdc28f817d0a2a 0x5742078a7d099e) (w 0x1e043b487890126 0x994141443b8b22 0x236c4a5857b07b2 0x10ec04b868509c2)) (q (w 0x5f437e871b097a 0x1d4419b873702fe 0x1e043c8859104e6 0x24dc04987890ed2) (w 0x574175817100b2 0x1952139c0ef067e 0x248a21dc4f1073a 0x60a0dbc2c9036e)))))) (q (q (q (q (q (w 0x10ec0db80af156a 0x1d441a1833f0dfa 0x1c6c24783368307 0x60c0bf81810e6e) (w 0x1da43c0879117e6 0x9cc02c80930f12 0xcfc0d8815d01de 0x1e0c28e878681df)) (q (w 0x236c3c8895b09ae 0x6de0b284bc8307 0x10aa139c161066d 0x58c38d82e31952) (w 0x1bf4139873709b2 0x22dc0c18751036e 0x1e3441786cb0daa 0x1e2449b817101de))) (q (q (w 0x24c3c087690f16 0x60e02c87910b22 0x109c4a584df1585 0x1e1c34b86850d0e) (w 0x6b44ad82cb09ae 0x1e440b882a90282 0x179a0d6c5050126 0x103c4168b17059a)) (q (w 0xf6414141b782ca 0x1b2c04b82bf11b6 0xb842d6871b181a 0x1bf414b82cd05c6) (w 0x13c43c7854f036e 0xc8c2c8878b05d6 0x1e043c882730e6e 0x2ad404987890ed2)))) (q (q (q (w 0x1d4413987370646 0x1e442c88183035a 0x24c3c487690f02 0x3bc0b88059126e) (w 0x30ac1818bfa812f 0xb8c49285770856 0x11ec247871b015e 0x153c55a878e8307)) (q (w 0x1e2c14b86fd036e 0x23dc3a887910b22 0x58c09041ad8646 0x6b416682e30e36) (w 0x1da43c482730e6e 0x1d443c885910f02 0x1e2c0c1809311ee 0x25e077809700b2))) (q (q (w 0x15841ab8059011d 0x8244ef802f0a92 0x8a404b841f194e 0xd1a047c09704fa) (w 0x1645af409784c2 0x80c48d408f811e 0xd1a090c5ef01df 0x1af410281838d46)) (q (w 0x6de19e892a835b 0xc12114c25d1255 0x1e12141c2c50476 0x29d458c8c190bb2) (w 0x264c61a81e903ee 0xb741a082e10672 0xc845904297859a 0x2b140d988ef063e))))) (q (q (q (q (w 0x17cc52a42cb84fa 0xb2e13e82cb0672 0x96c14181ad0af9 0x13bc124834504ae) (w 0x3bc0db83470596 0xb2c14b40ef811e 0x2c3a077c08f01de 0x6e416288ff04ee)) (q (w 0x207c0fb8c34835b 0x13f40d683410672 0x3be04780ef1156 0x1c920d6c2070d45) (w 0x1fda0dbcbd71226 0x294449986ed0af2 0x13bc12481ad0d32 0x6b6047825d01de))) (q (q (w 0x643d987ab0e01 0x19cc33a893310fa 0x107421c848108ca 0x1b24349858d011a) (w 0x3bc0b8856504f2 0x6b4047825d0492 0x5b40d0427789da 0x1fda0d0c70114de)) (q (w 0x294449989bf0dda 0x68400c825d0492 0xb1c2c68471045e 0x9dc2b2827905be) (w 0x97412480ef09da 0x265213bc1ad011e 0x14841d0870d1266 0x9e45bd82fb0336)))) (q (q (q (w 0x96c12e82570492 0x59405580108507 0x6434e87010342 0xa5e013813e8157) (w 0x8bc26b42cb8272 0x19d445b846706c6 0x924055808d10fa 0x6b414182c704ba)) (q (w 0x5c4240808f01de 0xfec35b8a4e8157 0x204c40a85088607 0xcde466883d1382) (w 0x1ada0d0c1a10032 0x6821a1c3c51692 0xbb427083031916 0x15dc162819d0476))) (q (q (w 0x9dc05588f70506 0xd1412b825d035a 0x2ae077808f0492 0x1a7c369817d0d69) (w 0xdaa0d0c15d0032 0x5c40d0815d0902 0x11ec45d88028343 0x103c2c880bb099e)) (q (w 0x1c043db86d30a42 0x5f439640bb8f66 0xdac24780730d5a 0x287c47481a102ba) (w 0x2ec45d80ef0032 0x2ac1a3815d0342 0x1cea039c0ef011e 0x1e9c3b687b704e6))))))) (q (q (q (q (q (q (w 0x27f405dc0190f5e 0x29bc05d41a1911e 0x11ec4fe40bb8032 0x2704285836308ee) (w 0x67416180bb119a 0x1ddc29081a1048a 0x5fc0bc8181036e 0x574047826500e6)) (q (w 0x68607780ab068e 0x6b6240815d05b5 0x175445b8aed09b1 0x6040db80bb10fa) (w 0x234039817f02f2 0x57407781a1058e 0x2e4a039c0ab068e 0x1cc13c82450366))) (q (q (w 0x2ee04780ef0156 0x2b220d0c3fb1639 0xd1c05d801902ba 0x2ee04780ab0342) (w 0x2434267893306d1 0x94c290840f0d16 0x1db43d987010dee 0x120400c869d0f4e)) (q (w 0xd1c0ae80ef035a 0x674163808d0156 0x6b60b880bb058a 0x1a142c788110655) (w 0x29bc2908889099e 0x643d987010e3e 0x13845b98c5c836f 0x6dc41e833717ae)))) (q (q (q (w 0x6b42bb80b10342 0xb1c162808d033a 0x57404780ef0176 0x2c603980ab068e) (w 0x9e40e880711731 0xb1c0c080b480e3 0x5e412281b300e2 0x57403980b102fe)) (q (w 0x23c07780ab068e 0x441ba87b4816b 0x1a1445e88330032 0x163423883f9190e) (w 0x81c57d803109da 0x1c416380b50486 0x5e40c082450366 0x57403980b102fe))) (q (q (w 0x3bc04780ab068e 0x153c45d87b480e3 0x103c34589330ad6 0x1ecc38086f70a42) (w 0x68441e40738032 0x5c424080ef00e6 0x2ae0478071067a 0x6cc4118c710335)) (q (w 0xc9c19282450163 0xcfc4e280ab16da 0x2ae0478071067a 0x2ac19e88bb0d35) (w 0x2d604780ef00e2 0x29bc0578c2b17f5 0x23c00c807308f6 0x1c419f833d01de))))) (q (q (q (q (w 0x2bec12140738156 0x1c9c2c087168177 0x20f423d848f119e 0x68419f88f700e6) (w 0x2d405d82450366 0x23c038833d0156 0x2bc05882c880e7 0x2db46458327064a)) (q (w 0x23c05588f700e6 0x22ba039c071067e 0x2ae121883d0052 0xc3412182070d75) (w 0xcfc24080ab067a 0x1c419e807302e2 0x23a055c08f01de 0x2ac45d80ef0d36))) (q (q (w 0x2be0478071067a 0x2e6464080190b01 0x1ac16f83fb16f6 0x2ec1218029004a) (w 0x9140d980af03a2 0xcfc07780ab11ee 0x1cc0478071067a 0x1cec5c485da8157)) (q (w 0x10541ae8adb124e 0xa400f887100d6 0x7a44a4802d0062 0xc340e88a310486) (w 0x5840b1833f067a 0x294c4388758815f 0x2bc12180110062 0x6cc0b88481067a)))) (q (q (q (w 0xcfc07789c5048a 0x1cc0478071067a 0x22342bb40ab8156 0xcfc1218029004a) (w 0x2be19e82450366 0x2dec64080f90bb5 0xa401282df1732 0x74405d824303d2)) (q (w 0x23dc12281b3015e 0xcf419f80730156 0x3bc0478071061a 0x13f41778b0e804b) (w 0x6e445582c511fe 0x11a012c025011e 0x22ec27640479176 0x1c612282bf0a62))) (q (q (w 0x1a9a023c22d008d 0x204c36587310a42 0x11c1968833091e 0xb7416680ef011e) (w 0x9417082e30682 0xd04038808e808f 0x23c47f8047004a 0x1a2012c0250682)) (q (w 0x24ea023c06d0252 0x90c2a483f50446 0x288a038c207078a 0x288a039c7790f86) (w 0x100c17e40ab851e 0x2c60bd8424815f 0x2d6259841d1375 0x372077c17b0269)))))) (q (q (q (q (q (w 0x12c2094c0e112ce 0x11ec5fe41a18c8e 0x6ce1038c26835b 0x142a0dbc3a914b5) (w 0x132c3ac41d18712 0x1a3c25c42238eca 0x9ce088896e8477 0x1ea213bc9f91511)) (q (w 0xa0e3ac873f0a82 0x1e6215fc41d12d5 0x20e44eb41e583ca 0x1ca161c68f14e2) (w 0x2dbc3fe40738a9e 0x1ce43218792858b 0x80c5a642c78f46 0x1984275897a8593))) (q (q (w 0xb764dc87e685b7 0x1d743ac8a010ec9 0xcc07c84a085bf 0x132c17a89b885c3) (w 0x1aa433f86db0a7a 0x641d0887d1066 0x2912171c0330a9e 0xbbe0198019165a)) (q (w 0xc0e1ab83590971 0x8ea195c41d1401 0x8ee34684eb07c2 0xe3424386f105c1) (w 0x24146038679013a 0x6450f887f0b02 0xb8a196c03301f2 0x3cc17742e3875e)))) (q (q (q (w 0x22941a34337862e 0x5740b2870504ba 0xbac22e8797065a 0x2c3c11f432d8f96) (w 0x7a419682790372 0x13b45f781cb16be 0x10742c2858909c2 0x163c4ce875905c2)) (q (w 0x1f4464a8a47061a 0xbac2ba87cd18a2 0x287c47486a50cf2 0x1cba0dcc0330032) (w 0xb8c2018c170c6a 0xcc00c887d116e 0x15cc02a81f284f3 0x1bc4327807d0c1e))) (q (q (w 0x14cc24383ab062a 0x100407c8a3f05c2 0xb8c3f7876514a6 0x22dc0dc8b0504f2) (w 0x287c43e85d70cf2 0x642ba845d0b7a 0x21a203ec4bb0066 0x100c529818d0b42)) (q (w 0x1f243f381b98066 0x246203ec01900fa 0x3a42e042798356 0x19e4330841d0942) (w 0xb8e0198019143e 0x121c47c836f04f1 0x1d3c3a98a530802 0xb8c3af87630eb2))))) (q (q (q (q (w 0xb84250849f01f6 0x12ec0128661083a 0x22dc50f86790606 0x8ec46689c110fa) (w 0x9e6019801900fa 0x288c2db828f0b55 0x13a428481c50c36 0x15c424388eb0c0e)) (q (w 0x100c52988270802 0x1ac436589c107fe 0x20cc46688e9116e 0x642ba8a1f10fa) (w 0x1dcc3f087bd0a6a 0x8ec3f285210f92 0x1f6019827900fa 0x14e4571836315ad))) (q (q (w 0x240c4a0893305fa 0x153c20186db0dc6 0x14ca0e2c3af1372 0x184c62942799186) (w 0x102c475864f0b12 0x135c2c78595083a 0x22dc18a838105c2 0x287c43e82ef0cf2)) (q (w 0x1dbc3ac879701f2 0x12e41e487cb0f72 0x114424c8635004a 0x6403e847b0606) (w 0x6452942e38066 0xb8e03e847b05c6 0x641718a530f91 0x282a03ec07d08f6)))) (q (q (q (w 0x28ec39742e3875e 0xcc43e8a01116e 0xcb6201875885df 0xda613f88a51801) (w 0x1f34494832b0fe1 0x28ac13e8a7a8657 0x1a942c786d684fb 0xebc50f818d1402)) (q (w 0x69c37f436b8066 0xcc564436f8e1e 0xe0624386f086eb 0x2b8a080c10102dd) (w 0x22dc35886db16ba 0x100c2a786ab1282 0x314429d43898066 0x2e841b5438d8fa2))) (q (q (w 0xcc3d487b516be 0x1a5c30781f086d7 0x282c29e84e7041e 0xebc2a781c50712) (w 0x14142ba87a90f6a 0xc8c30f41f1845a 0xdaa0f8c1f107b3 0xdae0198b5f00b2)) (q (w 0xe3601986af0719 0x107e1738c570855 0xcc367809317be 0x114420f8498884b) (w 0xc8c1838583084a 0x107e01986cf0126 0x128431881a5167d 0x139c33c86250d2a)))))))) (q (q (q (q (q (q (q (w 0x1e5c1c68a1f119a 0xcc3dc876f0eb2 0x5740be82ee834b 0xb9c630842a85df) (w 0x9ec1848029192e 0xbbc1918105060e 0x1a3c538841d034a 0x7a42828575083e)) (q (w 0x41418382650612 0x6c42a286cf0126 0x66a0d2c0330646 0x151436781a50656) (w 0x9ec18481fd0362 0xdac1918105060e 0x12ec03e830303e2 0x1645e081b8834b))) (q (q (w 0x1eb43f383d90f0e 0x12ec03e81a50f92 0x24cc57141a58066 0xebc290849f0cfa) (w 0xcc3d487b50f66 0x7c6173842a8363 0x1545ab86310f2d 0x1284074830704ca)) (q (w 0x287c46686790c4a 0x9f414982df0126 0x6c4191854507b2 0x29c420e84bb00fa) (w 0xcc0d284ed0d1e 0x9f602a87868363 0x163c0808a2b0899 0x100c56886dd175e)))) (q (q (q (w 0x1f942a785210372 0x6c43e487ad0fce 0x69427684bb00fa 0x1c7c07f816e8203) (w 0x5be18087011142 0x17ec2ac861704a9 0xffc2b585710346 0x1ac44e084870916)) (q (w 0x20cc4668a5302ca 0x5bc3aa82930b02 0x8b43d387af0f26 0x9401985210806) (w 0x8ec16187b309c2 0x1ec408084bb0606 0x5be019807d0f52 0x68e225845105b5))) (q (q (w 0x121c0d2c24b0a31 0x100c529886b0946 0x10040d184b90792 0x22dc35886cb1382) (w 0x2e8443e8833119a 0x8ec3d980590f26 0x1e9c0b78b5f0606 0x1f43b687a90f5e)) (q (w 0x23d202cc0330202 0x19820b7c3e107ae 0x4020d1c44b08a2 0x16625d80590826) (w 0x68c25c816f04f9 0x1514181823b0eba 0x1eb43e481010976 0x1ce202cc05900fa))))) (q (q (q (q (w 0xcc649407d834e 0x5be019865e8203 0x11820a6c0330299 0xcc26e41a38066) (w 0x8ee01984d88363 0x127a12ac0330941 0xcc26d427d8066 0xb6e01984d68587)) (q (w 0x11a216fc03308cd 0xcc23242ef8066 0xdae01984a48657 0x27f21c6c03308c5) (w 0xcc25e43d78066 0xffe01989fa87b3 0x20aa209c0331435 0xcc52c441f8066))) (q (q (w 0x10ee019884c884b 0x2332226c0330b79 0xcc50f44618066 0x1196019887c88c7) (w 0xdda233c03314a1 0xcc2b943778066 0x1266019892c88d3 0x24ba24fc03314c1)) (q (w 0xcc04944a18066 0x128e0198b168127 0xfc2252c0331079 0xcc43443f18066) (w 0xe4e01983928977 0x20b225ec03315a9 0xcc5d944cf8066 0x1366019885289af)))) (q (q (q (w 0x12320afc03302bd 0xcc523448d8066 0x13760198b5e89b7 0xe82178c03305e1) (w 0xcc0e543a18066 0x137e019865c8397 0x2d720cfc033033d 0xcc22345198066)) (q (w 0x147601988d6888f 0x117a298c033170d 0xcc603445f8066 0x151601985da8a67) (w 0x17822b2c033190d 0xcc003456b8066 0x6e019801a800f 0x6322b9c0331991))) (q (q (w 0xcc01b418d8066 0x15de0198cb0806f 0x87a2bec03312a1 0xcc012421f8066) (w 0x16060198a9e804b 0x21aa2c1c0330dd1 0xcc04745a18066 0x16f6019887e811f)) (q (w 0x22fa05ac0330169 0x19d416f40338066 0x2f840f287528b83 0x1766122809283cb) (w 0x176e3a483170f65 0x17860a686ef1829 0x4da2f3c0d500c9 0xff416145f38072)))))) (q (q (q (q (q (w 0xee01d822a87fb 0x183e23288b705b5 0x57436846178902 0x1ac1fd86168c3f) (w 0x19561fd82da8c87 0x1fec23286b7116e 0x6452987d307de 0x190c12e87910902)) (q (w 0x42c01387b70032 0x2b43ef815701d2 0x5a40b587310e26 0x19760ae861f0e9a) (w 0x10b42208443105d 0xaf413680050cd2 0x1f4c4e187f9034e 0x18a4365805500a2))) (q (q (w 0x5bc2268c4308ba 0x1f1400387a50172 0x3a43b3808d0ef6 0x27c438940078032) (w 0x32741308a74885b 0x31c064808500ca 0x10b400387908cbf 0xbc01687b70fd2)) (q (w 0x29d2003c105020e 0x294c3e9442d85ca 0x10b6173842c8cc3 0x1d32003c0070e99) (w 0x179453a46738072 0x197c09a8327064a 0x39a32fc74d0ce6 0x197a339c137100e)))) (q (q (q (w 0x5843988713000e 0x19743b3816302ca 0x185c3ef400782ba 0xfec1ed8361113a) (w 0x256422c80d500de 0xc9c64e813b026a 0x19763fa825f0082 0xe6c1b084110cc1)) (q (w 0x394037801908f6 0x9840f8801d0f6e 0x1fd4043808514ea 0x327a208c65d085a) (w 0x104406e8135003a 0x29d2208c65d085a 0x2140968097812e 0x193453a465f885a))) (q (q (w 0x197c06e801d00ba 0x1d3432e842d0822 0x1d9c0b281610e26 0x556003815d02aa) (w 0x48c1a3805d01b9 0x2e2c5294123824e 0x2c441fa808f0fa6 0xd1c09f825d00c2)) (q (w 0x7c23d8a75064a 0x1fd406e80e1003a 0x21404b408f885a 0x10b4091808f024a) (w 0x37c403806e811f 0x11d432187de812f 0x4fc4c2809701b6 0xc9c64e89590bce))))) (q (q (q (q (w 0x1fd4047825f0082 0x5940b087130e9a 0x23e0aa800702ba 0x23c04bc1590ecd) (w 0x25a047c00702ba 0x1c047873102c6 0x17c09f400782ba 0x25e0858b2a811f)) (q (w 0x118a091c3dd0a91 0x34c044415591d2 0x4f409d84550532 0x41418483070052) (w 0x4f60f7846881a7 0xf761cd839513dd 0x1b2c20e88db0655 0x2684110819a8823))) (q (q (w 0x109c0b7442d8406 0xa7614e8ace88ab 0xaf2139c03104e5 0x9cc10545e784de) (w 0xdc2f087ac8417 0x9ce3608460806f 0x24cc23345e18af6 0x19365c284628c87)) (q (w 0x19760c3818b0a7d 0xc220afc0ed02bd 0x7dc2cc465f8646 0x1666354846683ef) (w 0xfd41fb83b516cd 0x103c16143b590da 0x19e620181b08cc3 0x10e233ec66508c9)))) (q (q (q (w 0x8ea21cc44b094e 0x28bc3c944a7930e 0xf2c1d846938032 0x11f423f864e8797) (w 0x11fe01883f888fb 0x1192079c0f31069 0x164426d45c18b82 0x1a6e4a181a28d33)) (q (w 0xfd41fb83951621 0xc6418d85c6872b 0x1a8e33a84648d3b 0x166429f41a38346) (w 0xb7c3ea875c8a7f 0xcfc517459993fe 0x82455746a7804a 0x29cc2264097812e))) (q (q (w 0x1ab613784688d57 0x1f0a357c2d50de9 0x14e61a5834f0a72 0xb7c1778441085d) (w 0x29c42a87de885f 0x152a220c7f5011a 0x4235ac3c5040e 0xf0440e43338666)) (q (w 0x1aee0bd8be48d6f 0x37407083a3138d 0x1af61048b908747 0x23a20fc403083d) (w 0x604037406380c6 0x12c44b684b2811f 0x1b464c584608d93 0x1b4e3b181630e59))))))) (q (q (q (q (q (q (w 0x48e20a83d50245 0xb0a0aac1551371 0xea450543d593d2 0x1b561bf82c8882b) (w 0x1b540b8848316c5 0x28bc0ae81770e4e 0xd8c15480190f5a 0x1b561fa83fb07f2)) (q (w 0x643d8810d12f1 0x43c1ed86c88daf 0x20fc1fa86d7140e 0x5c434f89688d93) (w 0x2340168b4d1386 0xd8c154815702b2 0x641fa83fb07f2 0x120c04d82de8daf))) (q (q (w 0x1b742e881708dbb 0x95420e871f11b6 0xfec1618685117a 0x1b54074814f0032) (w 0x5741fa86c902f2 0xfe41b186d702ee 0x143415881a88ba3 0x643da87b709c6)) (q (w 0x13b43d9881112f6 0x236c36e817106fe 0xfec0b982c30d0a 0x5dc38f815d07ea) (w 0xfe415483630dae 0x11c410380190022 0xdfc2e88b4d02b6 0x1a1446d86dd02e2)))) (q (q (q (w 0x5740bb871f0586 0xd8c15480190dae 0x441fa83fb07f2 0x80c4cf80b68563) (w 0x441548a2f02ee 0xac400883f911e6 0x191c1a281428563 0x26fa158c0110562)) (q (w 0x53c47943d587aa 0x2d1c18f8b4b029f 0x643d4875703ee 0x90c0f48b028ba3) (w 0x29f42cb824904a2 0x1ee43e583d50a9e 0x135c0d8873f0ede 0x57439182d5099e))) (q (q (w 0x1f4463f82a91872 0x293c16a81010ba2 0x1c8c0bc870502e6 0xac41548c3902ee) (w 0x1a9c35e41018022 0x94619880190efe 0x14ac18d84851605 0x642a788a111f6)) (q (w 0x164424784a70662 0x87416a85010b2e 0x16ec38d87890ed2 0x1cdc0bc86fd02ba) (w 0x643bf8a2f02e6 0xcc4128878f0552 0x2812080c0110202 0x4060808011004a))))) (q (q (q (q (w 0x50410ec0250525 0x120411d41018202 0x22e04580e484a3 0x163c2c68411139d) (w 0x23451342a98b0e 0x98417383468563 0x12408043d58302 0x129e19888748823)) (q (w 0x15da26bc8670201 0x5046564335866a 0x16f600c85bc8aef 0x1662216c10b0859) (w 0x45dc459988ba 0x18fc2c440018006 0x17460428c548007 0x18fe4058a9507e9))) (q (q (w 0x13722aac3150aa9 0x1584373464792e2 0x1c9c04a879a8d93 0x44e14b81128dab) (w 0x38c07081810045 0x1f2407c87a881c7 0xe9c1f142978eb2 0xf8e1498374874f)) (q (w 0x16aa36bc00d0b7d 0x118440d843b102a 0x1b9e12d84d28dc7 0x1ba62b288b708c9) (w 0x107a376c0251729 0x44c09c441f85aa 0x12c412084b28227 0x124416b82d88483)))) (q (q (q (w 0x2ac2db42d78912 0x142a055c4870916 0x69c2b483f306c6 0x283216cc3fb094e) (w 0x1a6035806902f6 0x1b21cac8070729 0xa7c06f406d900e 0x304c39d448981ca)) (q (w 0x12465c487ad01da 0x1e6a2b4c1ef0a89 0x290c32646ef9846 0x141a378c42708aa) (w 0x26f402c40138026 0x2860508c248def 0x142237ec41d04f9 0x11d20e3c1cf038e))) (q (q (w 0x1e8a0e7c4330926 0x7bc2534705979a 0x1ace18f86b28e1b 0x224a392c31f16b1) (w 0x190c2b847518b22 0x1fcc35087d68c87 0x1a8627d84f50fc2 0x14de3fc85370ff5)) (q (w 0x4ea3bbc98109e1 0x116022822b07c2 0x1194420867f1069 0x1d2a1f0c1010a66) (w 0x1a8c177477f8976 0x19ac1a9837685df 0x9f403d85cd0ca6 0x2d042164353906a)))))) (q (q (q (q (q (w 0x1d2a1bbc2030216 0x15c451282491176 0x100c1ba442d8806 0x11ec52f8bac8ae3) (w 0x5bc5298171083a 0x3a408687430c2e 0x15c40ae840302ae 0x19ae2438a528ca7)) (q (w 0xd9a329c6531491 0x6cc45d8287151a 0x14643a58add040e 0x100c39e87350372) (w 0x119445b846311d2 0x10b429087490cd6 0x119c49986530e6e 0x1cec1bb873686cf))) (q (q (w 0x1d1c00c821d0662 0xd9e1b380250e72 0x246403ec02500f9 0x1d021bbc467109e) (w 0x1d244e1842d8c2e 0xd8c1fa83fb06ee 0xfec216437787f2 0xd9c080873f07ea)) (q (w 0x1c4290877e885b 0x1cdc216837f0e92 0xfd41fc83fb06ee 0xdde1b3873f0202) (w 0x674123807d0125 0xfec1fb83631232 0x1484233884f0976 0x56c399407d8e92)))) (q (q (q (w 0xb7c34d808d014a 0x1d14204840b0902 0x23643a1802f0e6a 0x1d041fb836308c2) (w 0x1f41e183fb1212 0x40401883c50e96 0x1f61b3873f06ee 0x1f425d854f0a31)) (q (w 0x40462186850db6 0x1cfc1bb83c50e96 0x12042be407d86ce 0x107432640a58a42) (w 0xb6c2b1869886cf 0x9521bbcc430d0a 0x1dc4620442d920e 0x1f62329c1ef094e))) (q (q (w 0x30cc329824b049a 0xe32b80028ca7 0x1a4a0a8c0ad02a1 0x137234dca2f1516) (w 0x13c5e944dd9742 0x1a6c10e810102f2 0x107c3be4735804a 0x1cd42dd871b004a)) (q (w 0x9434d815d0202 0x15d427888908e7b 0xbf4024836306a6 0x22f4481878f075e) (w 0xb0c3b487810d0a 0x4040bc8bd3080a 0x1e3410e869b02ba 0xd4e39a80250e7a))))) (q (q (q (q (w 0x13741a9833f0d79 0xd4e10e80250d36 0x15342a9868d0f1d 0x2f544a1803507a6) (w 0xdb41b287910f1a 0x104436e840d0986 0x1da438d873706a6 0x236c39a877d0f12)) (q (w 0x101416186850d16 0x5740b9817917a6 0x40410e85bb0d36 0x13ac4bf4035804a) (w 0xd9627581b286a7 0x26c5e843d3806a 0x2c6a202c1690906 0x177449a866f022e))) (q (q (w 0x2cea206c4271356 0x289c380816b14ca 0x1c7c0bb840d011a 0x943c98427080a) (w 0x1edc34f821d0032 0xc22206c45d0032 0x1d5c6028387029e 0xf4c2068a2f040a)) (q (w 0x53e01a8025043a 0x245c39282fb1325 0x8140bb872d080a 0x53c3d087b3145e) (w 0x9410e80190936 0x8cc01a414f806a 0x5dc45a871e840b 0x8ce012879302ba)))) (q (q (q (w 0x1e4c57e82d50351 0x100c11986350032 0x45401281010b22 0xd9400c87b7043a) (w 0x53c0b882050f66 0x85a0a7c0350032 0x87400c814f040a 0xd40128b4e829f)) (q (w 0x28f20a7c14f0a0a 0x1b940ab420582ba 0x15b435888bd068a 0x4041d7821d0492) (w 0x640a787b50a9e 0x8144e242178a3e 0x153c0808035043a 0x81600c814f0f6a))) (q (q (w 0x8ca10bc51f042e 0xc3410783470aba 0x1ecc505853d038a 0x148429583890806) (w 0x4041d7821d040a 0x640a787b50a9e 0x91c28a81be838b 0xd8c270825b004a)) (q (w 0x240c4a087ff1416 0x135c4df81e90d62 0x92412e8701080e 0xd42a78217038a) (w 0x640a787b5075e 0xe2417141bf8202 0x1edc3da82a909c2 0x76c17482950d06))))))))) (q (q (q (q (q (q (q (q (w 0x26c13182cd0202 0x159c0b887930e3e 0xd40a78019043a 0x6fe0df802512b2) (w 0x314048808312b9 0x400b852d0186 0xc64242401789ee 0x3403d80fd039a)) (q (w 0x14e429e856f0b72 0xbf4265827d0cba 0x22f44a0893311d2 0x1a1434586871206) (w 0xd411681410032 0xf940bc8a4f029e 0x87401281bf145e 0x153c08083af09ee))) (q (q (w 0x28f2041caf5006b 0x28bc080815d0a9e 0xd4061c025037e 0x5740a7872f0586) (w 0xf940bc8a4f02ee 0x940df8a2f0202 0x26400a4035843a 0x20c08040158b7e)) (q (w 0x940df8a2f02ba 0xcc03d86d68107 0xce08089a911fa 0x13dc22185290c9d) (w 0x3c408c801480f7 0xcc1d5807b1336 0xc640e685c70b9e 0x298c25185b30636)))) (q (q (q (w 0x4041f28a4f02ba 0x1e8c27b8035091e 0x1a442f187c30ef2 0x1d2c2fa868711d2) (w 0x53c04181790e22 0x940df8a2f02e6 0x165c2c04015843a 0x13dc2df85c70d3a)) (q (w 0x108c1c78a228067 0x24412a8319017e 0x57407888f100fe 0x1de43d18035091e) (w 0x1a442f485e30f86 0x1d2c2fa8685117a 0x53c04181790e22 0x940df8a2f02e6))) (q (q (w 0x123c0198015043a 0x1242ac87c30ef2 0x1d2c01a8711002a 0x5e40a781730106) (w 0x28bc0ae821d0202 0x5a019c025037e 0x542ab803305a2 0x1c442fa86910bc6)) (q (w 0x1e8c3bc87c30e96 0x5cc0ae814f0106 0x940df8a2f02f2 0x5601a848f043a) (w 0x171c34e808100b5 0x406080910b7e 0x94c2f185e905aa 0x2a7434885590aae))))) (q (q (q (q (w 0x1d2c38885f51076 0x1e8c3bc87c30fde 0xd424780150186 0x5e40ae814f0202) (w 0x940df8a2f02e6 0x5e40ab4001843a 0x61c0c5853a802b 0xcc45bc8790802f)) (q (w 0x643db80250f4a 0x43c00087e88067 0xcc01287a50666 0x1c4a019c0190f6e) (w 0xcc4ad81790bfe 0x22dc20c4035800e 0x54019871308ca 0x42c00380350fd2))) (q (q (w 0x2540198424806b 0x1d9c01287a505aa 0x3072024c265006a 0x824278405b8302) (w 0x6740d387f9181a 0x92455881e90a62 0x124398805b068e 0xd43d287910066)) (q (w 0xa0414a8191155a 0x1844e84049804a 0x1541a380dd0fa6 0x23404a87310302) (w 0x943d280330932 0x1e4456f800701d2 0xa5455680350ece 0x12401282810532)))) (q (q (q (w 0x17c4019844c8093 0x1ee19e8a9680b7 0x70447786450672 0x2343e988550d8e) (w 0x19040a680550fbe 0x1fd40258713000e 0x943d287910066 0x252202dc05b0092)) (q (w 0xcf40258713003a 0xc1c1858645067e 0x1243c8805b01d2 0x1d9c08588d080b7) (w 0x206424c405b80b6 0x17c40af874d0646 0x2540248033089a 0x1d9c00380250f4a))) (q (q (w 0x1fa402d8731006a 0xcc074849880ff 0xc340aa87fa8103 0x1fc0408307173e) (w 0x25402480330fea 0x1c3e980250f4a 0x1e4401a876700aa 0x19b201ac05b0e62)) (q (w 0x11144ab40498212 0xf842a785b30916 0x1fe40d383d71232 0x24053809d0882) (w 0x126429989c111d2 0x1dec003846108c6 0x943d280330fe6 0x1d9c3c880f90fa6)))))) (q (q (q (q (q (w 0x16e3f480350f6e 0x1fe01984811209 0x1b7415d8363118d 0x1fa2040c09b05aa) (w 0x2cd203fc00700fe 0x18d439880070066 0x16c03f87e90fbe 0xf941808ba880b7)) (q (w 0xfc41f3844680ff 0x1fe003807f0e9a 0x20e3c8805500b5 0x1d9a048c3e90949) (w 0x1fa402d808300fe 0x16e01a87b70f22 0x1fe019800706e9 0xcc2ff40838806))) (q (q (w 0xe741bf87768133 0xcc1eb84810fbe 0x1440b340bf800e 0x7bc125824d033e) (w 0x13bc35b87fb0a6e 0x6044ed8767017e 0x1f143bd80990e26 0x943d287f50fe6)) (q (w 0x16c04187d3000e 0x1e443db83a11266 0xcc0038c09006a 0x126403b836a800f) (w 0xd6232867f01ee 0x16e1b6848105bd 0x279203bc2d50575 0x1f4a041c007081e)))) (q (q (q (w 0x1d9a04cc07f0806 0x19242e087310562 0xdfc3ef84810102 0xd8c28889190ff2) (w 0x1c12283f7033a 0x11844e088d90c4a 0x1e9404183fb0066 0x1e04c807f004a)) (q (w 0x1fc003840f0e25 0xce08b8b00800f 0x2bda03fc4370c55 0x112c2c44081862e) (w 0x19f417e408388ae 0x2fe18b82f08133 0x67a060c86d1215 0x9b432940c383de))) (q (q (w 0x1854354826f04ce 0x31622684670186 0x15ec27086b7157d 0x1c6c39584610d82) (w 0x31e4174834681e3 0x334207ec02502ba 0x2f7a087c2a5020e 0x167c08cc43708a6)) (q (w 0xc04012810f0b3a 0xa8c08c859c821f 0xc04012810f064a 0x6341aa872e821f) (w 0x163c08784b50b36 0x43e0ae802515fa 0x1cac21b80b30675 0x294c3914119804a))))) (q (q (q (q (w 0x2f7a0a7c47b07ba 0x1c7c137815f86ce 0x1cac563814f000e 0x9940af419f8e3a) (w 0x53c0cf8109060e 0x1c2c8818d0e5e 0x941808afd0232 0x46625b872b158e)) (q (w 0x13542438add0a31 0x1a142c883ff0b56 0x53e62186db0d96 0x18ec18e826f01e1) (w 0x136c39782150bee 0x1ca438c818d15ee 0x1644012871d022a 0xb34169834704ba))) (q (q (w 0x2bf43908719029e 0x1c012871d02ba 0x10dc08384ae81e3 0xc0438b811901e2) (w 0x2292078c28702ba 0x16245ef806d17d6 0x145a036c72b086e 0x1b8c36082691526)) (q (w 0x1c2c88461029e 0x7540f181e100da 0x3f41308347059a 0x1c74390871901e2) (w 0xc0438b802515fa 0x1fa036c10f02ba 0x1fe18684370006 0x175c03f8af7000d)))) (q (q (q (w 0xc34191871f089a 0x9457e810f00da 0x20fc645406d82ba 0x276c63e406d80da) (w 0x190a036c15d00da 0x19c03283fb0492 0x9457e851f0256 0x48c04c872e80ff)) (q (w 0xd8c1be839107f6 0x1c8c0128afd0a36 0x67418b88588133 0x1c13789c30132) (w 0x1cba04cc0250e3a 0x2ef438d854b027a 0x3a40a1809909de 0x9bc0ac808d005a))) (q (q (w 0x1c03f810b0e3e 0x55c01380250e3a 0x42c19b871e80ff 0x31f4393807f02ae) (w 0x1fe036815d0e2a 0xfe404cc3631231 0xea44e1872d034e 0x11944e0867f106a)) (q (w 0x9457e871d08c2 0x1b439380f902ba 0xc0438b8a810e46 0x9e400340f180fe) (w 0x3e4087c56b01fb 0x48e0ed871a8233 0x1c0918a351629 0xd1c1668947029e))))))) (q (q (q (q (q (q (w 0x107408c830d0622 0x1c6438d825d02de 0xc0438b80f90e42 0x1fc036872708c6) (w 0x5740128afd0e3a 0x24f41fb40f181e2 0x1bd41cb872c8233 0x1e3419887a08247)) (q (w 0x57e2c680068257 0x67e187826b04b1 0x8a0dfc1bf16f9 0x7160c88c01073e) (w 0x136a0e6c5910979 0x2b1c25641db8aae 0x8dc35541e18786 0x81619886ad04de))) (q (q (w 0x1a10ac575159d 0x9ec0034217886e 0x94e2c380068467 0x1a131c585000d) (w 0x13ac003426b8b12 0x9ee2ba859a84f3 0xa02151c57509e1 0x15d421e42818aea)) (q (w 0xaa62198006854b 0xa12158c435000d 0x26f400342858aea 0xb7e2ba84ee85a3) (w 0x2a42171ca71000d 0x1a3c00342f18aea 0xbf63fe800685f7 0x2b32185cae9000d)))) (q (q (q (w 0x2ddc003430f8aea 0xa6e14d80068623 0x2ac219dc9ed000d 0x15d44c2433f8aea) (w 0xd9e2ba8bbe86cb 0x1a1b6c45b000d 0x15d4414438794d2 0xe3e4bd80068713)) (q (w 0x1a1c8cafb000d 0x27ac003439f94d6 0xebe60f80068757 0x6a21e9cb37000d) (w 0x15d41ce41a98aea 0x2ee05d8006873b 0x1a02cc059000d 0xb1400343dd90be))) (q (q (w 0xcde19b8006858b 0x82a1f0c5751789 0x15d414e420b8aea 0x25e2ba8096853b) (w 0x1a1f4c5751859 0x15d412044058bfa 0x101e37b80068483 0x1a1aac355000d)) (q (w 0x1c94003440d8d66 0xd4e1a980068823 0x1a82001c003000d 0x73c00344238aea) (w 0x1e0418006839f 0xd4a041c0010f35 0x138c48843538ad6 0x1f3c3e8843388ce))))) (q (q (q (q (w 0x43c344358202 0xe4c3d940018126 0x148408d44378f6a 0x1ecc62d87928237) (w 0x5843b2443d8f6a 0x9bc09e44418e96 0xa4e502829288a7 0x116e149847b07ad)) (q (w 0x1d4c38e810b02a1 0x1ce422d816102d2 0x544040879282a3 0x1e6a0a8c2930e72) (w 0x11543c9875312b6 0x2040ae81610066 0x1b6c39c847b07ae 0x5440b882931886))) (q (q (w 0x54635189aa8067 0x11ec2c883770b51 0x116e3498c430d96 0x192241c16316a1) (w 0x3545734485825a 0x28140b087528947 0x11641d144ad8e72 0x2145a144bd86b6)) (q (w 0x12b40ae8cb48987 0x57409683468997 0x185c0b844d7895a 0x1e7c26b80e7104a) (w 0xf7c1fd815d0d26 0xc945a1405f80be 0x1e7c073880700c6 0x19426184ad02ba)))) (q (q (q (w 0x12b40ae84cb00be 0x18e554877c80bf 0x17c256804116c9 0xb945a1806487bf) (w 0x17e1ef805f02ba 0x17c00e8b5b0959 0x54c06380b087bf 0x17c256815d01fe)) (q (w 0x274455440b187be 0x17412e81350efa 0x334063834700c2 0x12b41ef815d0162) (w 0x21bc16d40b180be 0x1ac23a83fb11c6 0x3841668b6504be 0x2c422d83650b22))) (q (q (w 0x5741ef84ad026a 0x9ac08288a482a7 0x1ac1ed836108ae 0x5743cf8b6504be) (w 0x12f424b4365895a 0x1e7c21c836501c6 0x38e0ae84ad026a 0x73c1b0886d0db1)) (q (w 0x740a980e300b2 0x1e7c2568ac707be 0x7e058805f003e 0x10c0208b650745) (w 0x12b40ae879f003e 0x2d0c1a3401f8162 0x12b40ae808501aa 0x1745b283468163)))))) (q (q (q (q (q (w 0x2c400f813f0082 0x12b40ae805f07be 0x7c5a986fe803f 0x176132826a803f) (w 0x7e00f84830e39 0xaec03a828d0b91 0x102416d405f856e 0xae44e582b68163)) (q (w 0x1cec0b5870081c7 0x109c21689aa82a7 0xae60b08742851b 0x15ea1b2c1450409) (w 0x5241b243a39362 0xbec10b82e286cb 0xf7c08884ae87bf 0xf721efc2170622))) (q (q (w 0x172216c2171426 0x160412c805d8b1e 0x44400f8793062e 0x2c4439c840701d2) (w 0x1a442eb8217158e 0x1e5c3cf842d0cf2 0x12fa241c01f08f6 0x120c1ab8451022a)) (q (w 0x150c32f4451885a 0xb441d48a0b0f46 0x138422887390212 0x19e4342894107be) (w 0x114600f847b0f2e 0x1e4c00c801f0dd1 0x11462288483092a 0x1144216879f0729)))) (q (q (q (w 0xfec2638752872b 0x26dc07489d1021a 0xf9433d810109da 0x2341ef8217003e) (w 0x2ce2228c3950756 0x104c2a685ed11d2 0x1e4c3a987390a92 0x292c08683550722)) (q (w 0x234216801f0952 0xd5610b83950756 0xd561aa83c705a1 0xe4402a82470ef9) (w 0x13b42898a050ea6 0xe5417e83df06aa 0xdd21aac4510f2e 0x100c3c98019003e))) (q (q (w 0x5fc20786fe872b 0x11ec252803308b6 0xa02019c293003e 0xa4e18381390532) (w 0x1e5a041c3310105 0x1d421efc01f0b06 0xc0c01144139736 0x66c0428c01026e)) (q (w 0x2da216c02903f2 0x1146479810b11a2 0x1cea213c4270c99 0x1c7c16a8501107e) (w 0x10ca22dc0190b22 0x9fc20244338a9e 0xd8c05744838332 0x1fb45c785150f9a))))) (q (q (q (q (w 0xc72057c4ff09fa 0x3b410886110c7a 0x2e645f18a2d075a 0x4840578a0302de) (w 0x1654572830b083a 0x6340aa8a790b2e 0xd7c28184fd0fc6 0x1ac417587bf09e6)) (q (w 0x119c3318c430db6 0x6640cb81930a9e 0x5744ad8760815f 0x18743ed825109a2) (w 0x29e45728387083a 0x943cf850309fa 0x1a140cc81970326 0x118446c8c430db6))) (q (q (w 0x16c40d282b68617 0x69c5f18a2d04ca 0x30642ca84050a42 0x24c565818d14f2) (w 0x13f42a7830b015e 0x1efc3ba84ff09e6 0x65c0c980250f3e 0x310c36d86b10332)) (q (w 0x1fc2057c44d0c52 0x1e2a057c0af180a 0x1e7c5ec83310242 0x6640cb8193004a) (w 0x128458440af815e 0x9405784830f62 0x16ac16980aa834b 0x136434c86cb0db6)))) (q (q (q (w 0x1dd45c784a10a42 0x2ed43d8879f0f7e 0x9405784830712 0x2ae0cc81970326) (w 0x1f8c05584270c39 0x2ed41ae84fd13ee 0x9bc0c98199032e 0x6943f887b10f3e)) (q (w 0x9405784830712 0x65c5da8a528157 0x9405781930332 0x209a0d2c0ab0f9a) (w 0x1dd416785a71446 0x2ed4335879f0f7e 0x2a140c98199032e 0x1ec425086b10d96))) (q (q (w 0x9405784830712 0x122c05587cd0806 0x29343f640ab834a 0x18a405589d3171a) (w 0xe24250844d0d96 0x2bc3d88bb50906 0x65c0c984fd0332 0x2ae012879f09fe)) (q (w 0x4da057c6a30655 0xfe40c9c02b005e 0x666055888a832f 0xbba0bdc17b0be5) (w 0x12ea0d2c3e50202 0xc2e3b286f9081e 0x1c2218ec0250171 0x5f409b432b82ca)))))))) (q (q (q (q (q (q (w 0xc74238862686bb 0xe2642d831c86bf 0xe221d6c48f0e5d 0x6343b243898786) (w 0x91a202c3e50202 0x69c049824788fe 0x120e13282bd033a 0x94a202c35f0809)) (q (w 0x2341f281010906 0x11c4202858f0ea6 0x1d8c226862909da 0xf94080835f004a) (w 0x69c08d4405863a 0x9bc3aa82c90126 0x1074202891f0afe 0x118436089c10eca))) (q (q (w 0xd7c01287530ec6 0x280a202c3e50202 0xf9408089c30752 0x10141c4875d083a) (w 0x2e0c0e04405863a 0x24f41fc803113e2 0xd7c151802507ee 0xc74236847105e2)) (q (w 0x5ec01b44838712 0x95415c417b866a 0x5ec0ae81970922 0x19fc4f383e50202) (w 0x91c04984650baa 0x2341f281010166 0x112c2278405083a 0xe24236847105e2)))) (q (q (q (w 0x5ee012831d0906 0x65c15c84cd00f9 0x404232867f02ba 0xc419f419787ca) (w 0xf94080849901d2 0x112c0bd819707f2 0x107404682f1089e 0xe24238846d004a)) (q (w 0xdd20bdc405063a 0xfdc1fd83e50202 0x1c420cbc31d08e2 0x1c0c38586fb018a) (w 0x113e02582478e02 0x64c1218085161d 0x64e05583f908fe 0x2db40c9844f0125))) (q (q (w 0xd7c1f2810110da 0x11c40bd82a9080a 0x7c0ae80b3063a 0x64e0558025032e) (w 0xee40158c2906c1 0x64c1fb41998332 0x12e20c9c31d08e2 0xb84384435f8772)) (q (w 0xd7c1fc44058e02 0x5ec15483890326 0x197a0c9c31d08e2 0xd7e5b6810508fe) (w 0x666055886d0331 0x5740cc835f0325 0x11c401280b3032e 0x5ee18e817b0552))))) (q (q (q (q (w 0xe320c9c471028d 0x2ba0cbc1b111ca 0x2341f28101111e 0x48a057c171083a) (w 0x13b4129858f12c2 0x310c35884611036 0xaf413e894c8247 0x119433f812304ca)) (q (w 0x1bfa091c4610c4a 0x22dc091827d8cc2 0x4045a684650126 0xfec1ba412387ca) (w 0x55c0bc81231212 0xf94080802f0062 0xea4012841d011a 0xf0c236847105e2))) (q (q (w 0x462091c17b015e 0x48c017815702f2 0xf14057847102f6 0x2bc01788d0815f) (w 0x9bc4b540af82f6 0x2be05783f88233 0xd8c23882ef02e1 0x2341f28101015e)) (q (w 0x64c05b40af883a 0x5ec057815d004a 0x64e0ae81468247 0x2340c983630349) (w 0x48c0568171083a 0x2fe2057c0af02f6 0x69c21b82390bce 0x48e37987630ea6)))) (q (q (q (w 0x69c02583930e21 0x48c4078335003e 0x118431284650baa 0xaaa091c44d0c2a) (w 0xc241b38281038a 0x414059817d11de 0x2034091417b8646 0x2bc33d808d02f6)) (q (w 0x48e4ce83e50202 0x1d4c00f85bd0f35 0x67421b82c104de 0x10b4186825b048a) (w 0xf4445683630276 0xa401881f908fe 0x2d344c6817d03d2 0x24c4ce817b0166))) (q (q (w 0x40422685d70246 0x2bc33d808d07ca 0x75c56d41238156 0x5f412e824500ca) (w 0x2ac0fc88ad0052 0x64c091838e8327 0xb245a6820709da 0x48e05780250cf6)) (q (w 0x2ac237849310c5 0x202c0f081228327 0x64c33d8b4d0062 0x48e05580af004a) (w 0x6961e181070965 0x11ca0e2c0af1619 0xc09a41e1815e 0xe0be802506ba)))))) (q (q (q (q (q (w 0x69c15e826f18c9 0x17544078335003e 0x8e6230862508ca 0x1d4c3aa81a70bcd) (w 0x118431282390ec6 0x1ecc07c82048473 0xa063b187a10fca 0x1d4a160c1a71231)) (q (w 0x7c3cd87930b7a 0x11844e082810582 0x17440774281804a 0xd9c1a380390612) (w 0xc8c0bd810507aa 0x24c0be808d0502 0x48c1b183e50202 0x2cc05781a50cf6))) (q (q (w 0x5ee05580250172 0x98c17184570275 0x2ad418484ed0052 0x9aa0d2c323020a) (w 0x31c042859f06d2 0xa0609d813508b2 0xb0601e80290685 0x2b6c20d80cd15cd)) (q (w 0xd0c0c7885d04ea 0x2ac0be89d1005a 0x31c0f3819a831f 0xc9449c8339067a) (w 0xb040c782810006 0x14bc0d2838f09da 0x48c33d81c102fa 0x2ac0578025038a)))) (q (q (q (w 0x1e6c08e87928007 0xa08ec753003e 0x2e405981e102f6 0x5ec2394003804a) (w 0xc4017865f071e 0x19ec00183c509da 0x64c01280b9015e 0xe01280b30172)) (q (w 0xf6c1308a990225 0xfc64e806700ca 0x1960558105020e 0x11ec52786ed0c1d) (w 0x5f403281050247 0x48a032c0ab104a 0xfc0be81350646 0x23a091c0ab104a))) (q (q (w 0xc9c0cd812304c2 0x19409a8673064a 0x3440678825007e 0x2cc0be80b90196) (w 0x1960558003004a 0xc37689710bb1 0x740eb81dd0856 0x23e01280b3019a)) (q (w 0xa9a065c0ab186d 0x33e17e828504f6 0x33a068c2a500b1 0x101c1818025067e) (w 0x8c1ac83990056 0xe40be8139026a 0x4d401e80290336 0x2e4066808f0196))))) (w 0xc01280b302fa 0x14c0ab00ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14631157806),(1,113810057961623),(2,1805979736741134342),(3,121510330515570),(8,10603716638),(9,59485062437019639940397353020015870024),(10,10671571089),(11,199018853261347),(12,516155),(13,468422742912532497),(15,12214255649),(18,183),(20,5829878277106245468297),(25,119309226369078),(26,3357640721874572009491),(27,708167595791297905581151739926),(29,8707709976289488486545),(34,507612242114560930430376452250),(35,7674696811760307019912),(36,120409074057373),(44,995415378846400626),(45,1540287703248658454),(46,115456573587507),(47,3456774776863492920556449909553044072513716258),(49,927841590474686518),(50,119307616100503),(52,62871485216827957417484428),(54,986406526094942232),(56,15772278959),(57,8633567165039774171176),(59,11437260579115939078166),(60,34456821090472030252523526),(61,70124671235663605653512337),(62,1277980),(63,7932802596809591758872),(64,63226079830045),(65,119858981756975),(69,455616342022563348727372882056),(72,396360202683138080),(73,11677450286),(75,8670811987840037240947),(76,196825936879654),(80,93694961032858202682998803),(82,56630687809592),(84,118477903405421912725274630),(85,229),(87,14161666199),(88,23623041101),(90,66196141802109452939427862),(93,986406527706718322),(94,129206509478033),(95,32438948700186),(96,8412683688093565943953),(97,2170465435548038798584885272657951),(98,2170465435548149497066474818519071),(101,12684951709),(104,8154442783510117376206),(105,990911227651121309),(113,6288274916705013683695291581448232),(119,56825306493165181198278796),(120,7932784578557020217368),(121,1558295503815794717),(126,15385098017863092363295),(128,639039),(129,120407261962397),(135,126033874272494923528003610),(137,544759510679549847462653173908),(140,1666395089549090871),(141,1612351895698726950),(142,65893320177534708943863830),(143,11585073225236054728730),(144,12550791327),(148,55616786528941771532173456),(149,1035927981531119679),(158,481917599077490714),(161,13624410271),(163,113812742340767),(166,10551816850933027127318),(167,34759052563392285146103841),(168,4243161012903638188054),(169,837755302262030369),(170,7181156412),(175,124258908258418),(179,247607957310063223078939590662),(182,837753103238774817),(183,50033282498586),(184,1753174),(193,8670987631525717426336),(198,7785504830),(201,977399330532171927),(203,26599578134329821912891414),(204,7822351841238105399441),(207,11585073224685896048666),(208,990912326357344410),(209,396364601467912254),(212,6862891440532424745016),(214,118211593576471),(215,10847144907794660253702),(216,193519952724000),(217,15772434607),(219,113812741693515),(220,7181295678),(222,1819518574713471015),(223,119859251167295),(227,1612345298024603689),(229,58830449238058),(230,63228495937598),(231,968391028141899890),(232,13208337187767570735142),(237,7785259070),(242,963870386419859479),(248,842269898684211353),(249,1342130966160048171),(250,6126025544605040431963892701560870),(251,12550791341),(253,203417369460786),(258,4243016879570935824406),(261,70730241085226080816947315),(265,842274296999182481),(266,6936818044912748806259),(267,120410953375858),(268,85771571306524),(270,1294399),(271,927827295346556990),(272,102816082665626),(273,104580717400720310446309402),(274,12550774941),(276,12550791313),(279,13288734801),(281,102816485367922),(282,13577839586020957044783),(284,38219726904678633978910510238402994198),(285,23623041056),(288,986405979695562867),(291,579412158749111595554385944592),(295,1035907085977919535),(296,23623032864),(297,134155586650226),(298,190221619183642),(300,1414163272303001626),(305,134155586912370),(309,134154512908402),(313,3039294),(315,127008761389254),(316,129208120270962),(317,16443408499),(318,1585367134056661024),(321,94908277736063161128828978),(322,102266796662899),(326,4243161012903637893142),(328,1414163272302936090),(329,544750443698991235197847158899),(331,8043708259925788049435),(333,1017933926738862194),(334,6936818046562150465651),(337,15705333875),(338,119860996235379),(340,118211795902578),(341,13960339627),(344,120410819158130),(348,981870486713802783),(351,203423812050994),(353,23622975520),(354,571997215002210520882378014834),(355,777497073694674804761036185626),(356,126456388042927),(357,990895282853224596),(360,986406529451376754),(363,247614909260764848597254815769),(364,7261850416460390495037289012781098),(365,23623041104),(366,1711496515891707964),(367,15436898419),(368,1558295504352665631),(374,129207784276138),(375,391858252256100374),(380,1414180314733232157),(381,124259646742642),(382,986407080079966322),(383,810742502202245148),(384,10671595665),(385,14832845001),(389,8633787874409011724318),(391,8670987648570161225843),(392,8338914727845095194738),(405,981863889644036127),(406,113260301525022),(407,128658296356969),(409,10603716663),(411,62678270173213),(413,1058472919716937842),(415,842273197286178931),(417,129206509207722),(424,12027736546106740891654),(425,71032914996212449377968154),(426,986406528108871734),(430,8117274542246364086412),(434,4243016879570935881759),(437,1558295504352788506),(438,124256894992498),(439,8486322008206566809616),(441,12027664488512367419398),(442,5369217056),(443,63228965748798),(448,282280555386464868729455443986),(449,1558295504352665629),(450,129208053055695),(451,1099002568590942322),(455,1017928976990388338),(456,120410953048178),(457,4243233078742872473638),(458,102266795843638),(459,202317052108817),(462,1040455773166624883),(463,6567554350630060916762),(464,3473467),(465,7505368049962024103468111245991975),(466,129207784661199),(467,321265106610177820609422879338280969666696),(469,986407080079573106),(470,128653061865561),(471,8412701704137785655410),(472,1486237360290627659),(473,32040223946947669793529928),(474,8523422703179605336209),(475,130307832676497),(477,1288061931101593622),(485,1486237360491970635),(488,121509928059024),(489,1058472919582457970),(490,103365435662481),(491,5906087968),(492,193519952330769),(494,990912328974811250),(495,927841584702537782),(496,113257550340174),(497,100066161983520),(500,16443449459),(502,193519348686880),(503,481917598876016666),(504,409868251980750877),(510,193519348719648),(511,63227824685112),(512,23622967369),(514,104580127014830262007881744),(518,102816485163122),(520,102816485294194),(521,4243161012352070410295),(522,199025228603490),(523,14027440272),(524,193520153657361),(527,463914196019707929),(529,1666451723256750181),(530,279253966913945622),(531,4280162589091381624882),(533,842274297200484505),(535,846853145309220564801958363154),(537,517972787932413994),(538,70730646877534465519370282),(539,579425458482892557694504747046),(540,121510397894811),(541,63777580499000),(542,7261682063565781206096727329161263),(544,1053929184693141537),(547,5369192480),(550,3539006),(552,117660295020703),(553,4243233054552609906714),(554,517963990765649946),(557,66195551528852278622019639),(559,3357699268671539773471),(560,3440702),(561,3407934),(562,3506238),(563,3473470),(564,32438948806682),(565,1026940026482221263),(574,15052993573043837698114),(575,13893157035),(578,57128238951367436309504136),(580,7969808679346279465096),(582,193524852269086),(588,279240771163602966),(590,103916399476766),(591,486432744180809757),(592,3383355),(593,458091013654947857162178830481),(594,48383880839200),(595,11142297321521979711530),(606,68916926138282329018409110),(608,63777781825596),(610,11437373169657520209951),(611,2951758292564691861526),(612,23576488659887274332389382),(615,522465940655767584),(616,12617969311018801094687),(617,927837191354318910),(620,63778587344958),(621,7785513022),(622,102266796621887),(623,58829241303088),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(647,11437373169657520111647),(654,4243233078743140909098),(659,129207314800721),(663,15638249672),(664,279249568330498086),(665,409869901449396250),(668,199027308986435),(671,481939041164967978),(672,1414162721943052317),(674,32989308600346),(682,1711431637256331309),(686,526977238139502632),(687,15906717868),(688,15906472108),(690,193527872159776),(692,481918149437284378),(693,517946946456313882),(696,5302108192),(697,56630754918456),(699,708167596529302768272017711126),(700,13577839545336543887408),(702,57180510732344),(705,48383813730336),(709,1040418382992457758),(713,67133518563449852033142546417290903586),(716,846816880043695580120248672326),(719,16443408564),(720,56630218047536),(728,24696913997),(733,100067236323391),(734,409860003831472150),(735,1751936541212688390),(736,396364600662540310),(737,1769950939722170374),(738,1787965338231652358),(739,14315123789751604543522),(741,1823994135250616326),(742,1842008533760098310),(743,15089887040847405711394),(745,2941239),(746,3514655),(747,3547451),(749,1035930179346415677),(752,522480785270751282),(754,761196308224680076),(757,2892063),(759,12550668447),(760,3547423),(764,1035927981665935533),(765,14499591248083033849922),(770,3350823),(771,3187043),(772,3186987),(776,14942313105852063088706),(777,14351864157160289329175),(778,3547439),(779,5839126590),(780,15772278865),(781,4317029045194266574882),(783,10671595553),(784,229255892582450),(785,1058470169796755610),(786,3449143),(788,3547447),(790,13577857559734784491536),(791,1396146124410445865),(792,93693780387187691532574747),(793,118207567044679),(794,14429708441),(795,11437499272096421175318),(796,247606446115881701997610811420),(799,1067478470241149130),(800,10551929453568162258970),(803,927843789497942160),(804,396364600662482975),(805,120409073991837),(806,522480784197009458),(807,15052993570294320398402),(810,23624032344),(811,103916332564659),(814,199018785882147),(815,102815746990234),(816,23622582289),(817,3481935),(818,3514703),(819,3187027),(824,63145794622820694554183815284818018338),(826,3514711),(827,1040456873416392902),(828,193519952715808),(829,1040450275608510671),(830,2744382),(831,3514715),(844,7718404158),(845,100067236380735),(847,117660227149882),(850,3416427),(851,12685107263),(852,3481963),(854,517946396431958042),(855,684626312023171088),(858,129207784562863),(860,725166411156275228),(861,65289410557456870878118033),(862,129205234262175),(863,3416435),(864,3449203),(865,25502916723),(866,15772016813),(867,128108541436054),(868,129207784538284),(870,109415461452999943349174379),(871,100067236364351),(872,468430992672538662),(873,1035914785915191329),(874,8043600154838469697559),(879,13892198475),(880,262474119626695491017844785186),(883,7600855788421716770878),(885,196819494387782),(886,12483543103),(887,8043618185727237677083),(888,56826413126651923384688702),(889,711647909250457630),(894,190229672321098),(898,8634112154473641828406),(899,15052930516600733884422),(902,91277847448039477437923375),(952,14942159963120948469778),(995,1414234198319259698),(1023,1504246261309063238),(1024,183623744045126),(1027,125359158403281),(1029,13893189833),(1033,126454038577241),(1037,3449209),(1041,851272699154243614),(1042,1026940026482163865),(1047,206715971493976),(1048,8486484160886587252763),(1050,190221619118106),(1051,118211393167510),(1056,32039412254177977467813894),(1058,126453501706321),(1059,86871082934302),(1063,3481959),(1064,124806650757288),(1066,1040456872678252694),(1070,129206173704365),(1072,3652689537967054798854),(1078,1026937277300465809),(1080,126458200187082),(1081,129205167055014),(1088,101166882226237),(1089,8670739917045080899614),(1090,113812943978641),(1095,14362542169),(1096,1040455772025569454),(1101,202317387653161),(1102,118211527385238),(1106,102266998014131),(1107,517957941303967769),(1110,125356742115481),(1112,118208238706841),(1115,3514721),(1117,15772025007),(1118,3383643),(1123,127558852591655),(1124,120410617757883),(1128,10671571097),(1129,126458401571015),(1130,27586958531725566733702461551460960173513735553030),(1137,117659958714422),(1140,3416445),(1141,14315123807345938333762),(1142,16443449524),(1143,12617998514),(1146,1062978718233223343),(1152,193519885615136),(1154,50033685151776),(1156,127008023118031),(1162,8486484121853924925523),(1164,196819494158374),(1165,11745444001),(1166,127008761233447),(1167,8633787858466026315806),(1176,119310904770704),(1177,3481969),(1181,15906513068),(1182,14295900304),(1184,3383659),(1187,101717040799896),(1190,8486484158686758821927),(1191,111613048217770),(1193,102816753819802),(1195,247614002861602096447494873094),(1199,1044962121573064870),(1200,206715971100697),(1205,203417369329714),(1208,113260302041135),(1211,13208332681418425950255),(1212,1026941125456904346),(1214,65591900280288359054712972),(1215,15772434587),(1216,129207314800838),(1222,126456052441243),(1223,1058472916629209118),(1224,11744403495),(1225,129205167063215),(1227,13651108582383788974135),(1230,1302685),(1232,11745444009),(1235,761196307687768200),(1238,62871706577752443885592712),(1239,128107534688406),(1244,25502244924),(1247,202317320814640),(1248,3449191),(1249,127008023109834),(1252,11812593819),(1254,10671570977),(1256,13960339611),(1257,206715971493944),(1259,129207784677578),(1260,779210707002671252),(1261,14698152095),(1264,102815948423322),(1265,7600896314770914394139),(1274,120410617782426),(1280,481935193411280958),(1281,50033282596926),(1284,14765744338),(1285,199018786078794),(1296,8195034425530292109978758507986978),(1297,32946327961798488759795746),(1300,126458200187035),(1302,202317388111945),(1303,102816552321087),(1305,118208171548817),(1307,118761684885527),(1312,108202661326189092844003375),(1319,13825605713),(1321,5906227262),(1326,113813010128967),(1331,12765664862997775114269),(1334,10671538321),(1335,102264782659642),(1340,25502310507),(1345,7933032307880862539931),(1351,1044962121573015718),(1364,927841589400092719),(1365,127008761258150),(1370,129205234262173),(1375,927825089276403736),(1379,1026942225773822109),(1388,196819494387750),(1390,4021863132213474132002),(1392,833253901725696136),(1395,6494033124652764766344),(1401,129207314809039),(1402,23622967328),(1403,7718027324),(1407,8412701696994047139994),(1411,927843788423381039),(1415,125356406612143),(1416,1026942225639629000),(1418,810742502202212376),(1420,1053941280395296874),(1423,206714091937817),(1431,123615100291544634567647238),(1432,1058448728716075162),(1433,819750794995089425),(1436,208914457518109),(1440,102816485294234),(1446,126456052441258),(1447,129208052793519),(1448,12214255646),(1450,124807925784691),(1451,8486430115490425069607),(1461,968388282986971311),(1462,86871888756769),(1466,103365905481785),(1469,837768498281513018),(1471,128658095792295),(1472,1612398074918617126),(1473,8523413693780991590574),(1478,11437499272096421175334),(1482,102266796490815),(1483,56523923687580202316316702),(1484,810742502202261534),(1486,522480785270734898),(1487,1058471271456170138),(1490,121510666354899),(1494,85772108242972),(1496,224308023312483),(1499,986391685037899935),(1502,11745353873),(1509,25233760344),(1513,819750799357239312),(1515,86871619870750),(1517,128653464543262),(1519,7969961829223346978968),(1527,13355929156955920621615),(1530,129204428857517),(1532,8633913996085943459883),(1535,113261912137782),(1536,65288783476248604570755208),(1537,11812593703),(1541,126458200187051),(1542,127008760987814),(1543,837753097735847968),(1544,85772108693537),(1545,711654509138894875),(1549,6494015110253986848908),(1552,129205167055017),(1559,539805937133561809179447034001),(1569,3383358),(1572,15089887043596923011106),(1573,55616823422429918951276689),(1574,129207784399023),(1575,574473698252265859756737241224),(1576,128656685768782),(1580,837755296490463263),(1583,13872987473606244515896),(1598,86871888822305),(1600,981883686357368922),(1605,86871620321313),(1614,101166680875153),(1618,981888633891168346),(1631,842274297200484497),(1632,1040450275608486038),(1634,129207784521915),(1639,8523422702080295076047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa407389d91159 0x19401280b302fa 0x1a6c26940298156 0x9412b8c9d011f) (w 0x23a067c17d068e 0x33c0cd83d504b6 0x324001817d068e 0x940598029010a)) (q (w 0xc8c323408f8156 0x9bc1b184368193 0x13b42af836d074e 0x90c05582070062) (w 0xc9c046811d057a 0x7640ce8a4f082e 0x9140da84610c4a 0x21c09680c904b6))) (q (q (w 0xc03280c7010a 0xa409880b30196 0xc8c37680250cae 0x32412d81a1011e) (w 0x23c09880cb0006 0x32c09689a70052 0x5f401480c7011e 0x191a014c0250166)) (q (w 0x740eb81dd047a 0x32c09288ad01ce 0x414016817d064e 0x1b9c1a3408f8156) (w 0x1bb40be82e707aa 0x8c18181128193 0x22b40cd8c01010a 0x2ac0be824304ae)))) (q (q (q (w 0xc04780c90c8e 0xa40838105005a 0x32e01280b300ca 0xa14153845704f5) (w 0x31c0cd811300b2 0x1ac033825f0682 0x23c064802702fa 0x1940148107020a)) (q (w 0x9405c80b30006 0x30040cd40678156 0x5f41a38c9d00c2 0x33457040618156) (w 0x9c0be806700c2 0xa4082808f0192 0x94059800300ca 0x2ac1b040038196))) (q (q (w 0xa60558824804f 0x66a030c0ab0ced 0x2ac40340658156 0x23e0558ac680cf) (w 0x25e2059c0ab10a9 0x2ac58740c78156 0x32e055846a8193 0xeba066c0ab1621)) (q (w 0x2ac66740cf8156 0x48e0558afe823b 0x21b2098c0ab0589 0x2ac31f417b8156) (w 0x66e05583b4831f 0x12f20d0c0ab173d 0x2ac45641a58156 0x2ae05580c0836b))))) (q (q (q (q (w 0x178203bc09b00ed 0xc14270859104ca 0x1d944418c4d0822 0xc7c008822d09be) (w 0x95c4238b990eaa 0x46124825b04ba 0x26e33d80af1981 0x3061a6834f132d)) (q (w 0x7161a6834f0399 0xcca0d1c4810345 0xd244bb41cd8242 0x71413c41d7869e) (w 0x1f0c04d837f04ee 0x1aa40eb8a0b0f82 0xd2c23084671382 0x68a0e2c331069e))) (q (q (w 0x1eec198834d0692 0x20020d1c781038a 0xcc41a583490cfa 0x68e3c081a30f72) (w 0x2e0a060c2730181 0x270437541c584f2 0x75e1a7834908c2 0x7661f281010f82)) (q (w 0x75a060c0190181 0x75e3d387c10032 0x6742b188730a71 0x1aa4283850d0ffe) (w 0x118423389c10cc6 0x68c1a7834b0692 0x75c0ec87b90f82 0x7360e681a283b3)))) (q (q (q (w 0x1e9a0ebc1d703b2 0x11940e6c019039a 0xdac08887bc83b3 0xd341a58b3101d2) (w 0x119c3548a0a83c3 0xd2c0f081e78f86 0x76433f81cd069e 0x9cc2bf41e18346)) (q (w 0xd341a781e104ca 0x3043d341e1839a 0x20043dc40c183c2 0x9e435a81a283c3) (w 0xd240f081d70182 0x79c0ec86650696 0x3060e6834f0696 0x30606080250f29))) (q (q (w 0x5c20d1c3c105a1 0x7361b1837f0c92 0x20dbc1b71069 0xcc438e40018106) (w 0x402041c5bb0e36 0x229c3be404f809e 0x293c0ae8083009e 0x5e45e9810107ca)) (q (w 0x13e01286cf0d36 0x13c0ebc1210439 0x9431a8b94809f 0x6a4180816c83b3) (w 0x29bc2c882d5099e 0x2e540ec871f0806 0x40400c804f0f26 0x116c0df404f804a)))))) (q (q (q (q (q (w 0x640128793043a 0x6408688d08033 0x114410e8025037e 0x66027821d004a) (w 0x123c20f801b0ef9 0x20c0ae812b0a42 0x1b3c0bc810117a6 0x6e0eb8025145e)) (q (w 0x5e40808b3317a5 0x9451781d70d9e 0x1af43c7404f8662 0x7a418d855d0a76) (w 0x1a9c30d8bb70b72 0xb542d785290002 0x1df439b876912c2 0x23a440d8b1f009e))) (q (q (w 0x1a1434386891282 0x6c282848f0362 0x20c0bc8173149e 0x28bc0ae81d70d9e) (w 0x304012810107ca 0xd1405d80b68003 0x2344012815702b6 0x2e5400c84dd021a)) (q (w 0x940df80250002 0x163c12940018002 0x6e00086d08033 0xf5a027c0010949) (w 0x26bc54740838002 0x4060008a028177 0x9da095c0011209 0xbc311416d86fe)))) (q (q (q (w 0x6a610483d304f2 0x24600080910b81 0xaf40de81ab0b95 0x406080a7098a) (w 0x6f60f48b4c8363 0x6fe11f87c7068d 0x1de00081a700ed 0x5320ebc0010875)) (q (w 0x415d414d8002 0x78600082b683b3 0xffa0f3c0010579 0x421242078002) (w 0x8f60008c42843b 0x113211fc00114a5 0x423042738002 0x9de000846284eb))) (q (q (w 0x119a13dc00108c9 0x450042818002 0xaee06085c4856f 0x172a002c0c10009) (w 0x3042e642bd8182 0xb1606086108583 0x193a168c0c111d5 0x3042fd42e38182)) (q (w 0xc7606085be85e3 0x1262198c0c10b85 0x30451143338002 0x24e0008092866b) (w 0x186a1a4c0c115b9 0x304597434b8182 0xd3e0008392869b 0x131a1acc00106e9))))) (q (q (q (q (w 0x426c435f8002 0x7d600081f486c3 0x23521b3c00109b5 0x2bda1b4c0010182) (w 0x41cf436b8002 0xe2600084de86eb 0x184a1c6c0c10ee1 0x3040b343938182)) (q (w 0xe7e000851c82cf 0x13021d3c0010a61 0x429943af8002 0x1e60608078876b) (w 0x6321e9c0010ae5 0x42be418d8002 0x87e000821e87af 0x16821ffc0010b05))) (q (q (w 0x40b744078002 0x6e600081b882df 0x115201bc001006d 0x430b44178002) (w 0x107e00086988837 0x14fa212c0c108f9 0x422f442d8002 0x10ee06084c8886f)) (q (w 0xb5a226c0010c99 0x405042d78182 0x113e0008c0e8143 0xdda228c0010de1) (w 0x401a43778002 0x11560008570806b 0x31606080010189 0x53a0edc00103b5)))) (q (q (q (w 0x30a0a7c0c10002 0x418540c18182 0x8e600082388187 0x292040c0010101) (w 0x421940a58002 0xbbe00082ee8617 0x17a0aac00102a9 0x4071405f8002)) (q (w 0xf7e00083de81c7 0x542123c001048d 0x421341518002 0x75c02e821c8003) (w 0x3460688ba480bb 0xb02213c3c3018d 0xe22219c009013e 0xf0c438438987f6))) (q (q (w 0x941e18a8288b3 0x65a22dc3c3018e 0x125c24481e50902 0x10740b883450192) (w 0xf6c5b680230956 0xd8c405802702f6 0x2e408383f507f6 0x27244d08025021a)) (q (w 0xf0c22d83f9005a 0x65c12e893c832f 0x31c1e189c907ea 0x91c37c40c78786) (w 0x234c03383f2832f 0x1be41cb8762848f 0x1bcc42389be868b 0xd621cbc1650eca))))))) (q (q (q (q (q (q (w 0x65449d43db87f6 0x63c1ee800704fe 0x1524579838505be 0xb401283c3074a) (w 0x28a2003c4270222 0x44400384ed0622 0xec20c7c025084e 0x2fbc216865b0aa2)) (q (w 0x1e8c5fc87930582 0x29c04f876b0e0a 0xb1a04fc2770d4a 0x9cc2eb810701d2) (w 0x1c01284270222 0xd3a163c0c70126 0x69c16085230e0e 0x114c3d9876d087a))) (q (q (w 0x1d2c137854087bb 0xb1c04e83dd0f6a 0x175c4e08009013e 0x63c13982750666) (w 0x41c074849b07ca 0x44400380c70126 0x10ba04fc025084e 0x59c33383710012)) (q (w 0x19d412681710b8e 0xc44145826d0422 0x11a42b4827b074e 0x1d540f781a708a6) (w 0x1d7c3a787650ec6 0xa2e276849b0ea6 0x69c1ee827103cd 0x8143d987b500a2)))) (q (q (q (w 0x9d44e082730c52 0x63c22c845d0292 0x1c145809f003e 0x31c049802507ca) (w 0x109c086811101d2 0x3a41028c58800f 0x31c04981070222 0x270c0b8801f014e)) (q (w 0x9421383c3000e 0x694452826a813f 0x66c1588a0908ae 0x4440838b6d18fa) (w 0x43401289c30172 0x1c21383c302ba 0x1d5413780be831f 0x7c0c7809f0e66))) (q (q (w 0x434088810701d2 0x127a04fc025084e 0x114c3b285490a9a 0xb407480c70126) (w 0x1d4c04f83f507f6 0x41c39983c3004a 0x109c088810d0eaa 0x2fc1f7858a817f)) (q (w 0x31c04987330eaa 0x434088810701d2 0x151205fc427000e 0x2fe439c8793062e) (w 0x29c199410d8126 0x3a4063810d031f 0x2fc04f8111020e 0xf0c00389c302e2))))) (q (q (q (q (w 0xd7a063c025084e 0xfd41fd80e9014e 0x270c0b880bf013e 0x1e00384270786) (w 0x1c39c849f0f25 0x27c06385490a9a 0x41c08883f507f6 0xf0c0128427005a)) (q (w 0xb610b84ae800f 0x74204fc31d05a1 0x18cc48c40bf8a4a 0x174c0ec40c787a6) (w 0xeac1b1808d1232 0x22dc11d410d85fa 0x9e41c7419b82c6 0x7463148272834b))) (q (q (w 0x24a145c145082d 0x3a40b742c79326 0xb44243808285fb 0x1d521b8c39306bf) (w 0x8fc3ac43c398b2 0xfbe0b18bd707bb 0xfd6357848f07ad 0x293a10fcbad043d)) (q (w 0x87c24782db0602 0x8f434283ef02d2 0xc060ae89da843f 0x1d2431481a703b1) (w 0x50c04989c304e6 0x29b416a808d177a 0x5a40ae8c7d1822 0x50e10f8025003e)))) (q (q (q (w 0x2f5c05983d30ec5 0x50c4ce82d502c6 0x5a6012801f043e 0x1b4c0ec819d12bd) (w 0xf5c1e986290a3e 0x2f5c0b4808d04e6 0x50c4ce82d502c6 0x50e012801f043e)) (q (w 0x5a60128365003d 0x87e01289471939 0x1c7c18680fd04ed 0x1c9c1308cbf068e) (w 0x20bc221816e81fb 0x10240068957028a 0x142c05f84d50806 0x1b2c0d38521080e))) (q (q (w 0x2fe13a89c1047a 0x71439783891211 0x2fc3968abf004a 0x924393872908ba) (w 0xc941a3825d0126 0x9400f80fd162a 0x87c0ae806d0e2e 0x3f60a18c7d1916)) (q (w 0x716150829504d5 0x322c078c0f10e3d 0x92c02f43ef8286 0x1cb40d380bf13a6) (w 0x70c0f181d512be 0x1c9c38c872908ba 0xbf205fc2cd00da 0x7144a981e3883a)))))) (q (q (q (q (q (w 0xfbc17580bf05d2 0x8f413986cb0c52 0x9400f87170126 0x50c036872701fa) (w 0x94c5bf847e817f 0xba415082951176 0x974121824503aa 0x3f46458025017e)) (q (w 0x7140f18138817f 0x3a461741c5853e 0x1074154808902de 0x8fc23d81c517be) (w 0x57405f872300b2 0x3f46458c7d004a 0x2260a1806d0e4e 0x50c044832301e1))) (q (q (w 0x15aa044cc8b18fa 0xc8c38f80bf81f2 0xb142c940f1861a 0x9a4245848713a6) (w 0x81c36586c10ab2 0x9d420f814f03b6 0xb342c8818d047a 0x7c04487190e52)) (q (w 0x87c58a81c3004a 0xd1c645814318fa 0x87c0ae8b1504c2 0x1c5c04480f11916) (w 0x50c036872718fa 0x18e207ec025003e 0xdac20f82d30ab2 0x45438c8729029e)))) (q (q (q (w 0x5a4012801f18fa 0x5741a3825d0126 0x31f438b80f11916 0x53a078c025003e) (w 0xa1c07882cd0e32 0x3f403687270112 0x1fc608406d8286 0x1b60a1806d0c3e)) (q (w 0x15ec18e84fb0b8d 0x21840c3826f03d6 0x15140f5816680ff 0x22613985d704b2) (w 0xe409a829911dd 0xcc432840f1864a 0x4561028b0681fb 0xb9c001848501b9))) (q (q (w 0x1b413083d5003a 0x2b9c0da414382ba 0x70e1a3811301aa 0xc9c428836b0621) (w 0x50c012830d064a 0x113423d8a36838b 0x9bc2c881d7043a 0x7c428831116f6)) (q (w 0xb941668143004a 0x1b40ae81c5068e 0x35444e806e83ab 0x41c09d8135011e) (w 0x1b40ea80410006 0x1060ae81c5068e 0x9c0bd804300d1 0x11dc35d844b01a2))))) (q (q (q (q (w 0x26b2034c11308ea 0x1a401480db00ce 0x5ec03740698226 0x11d40e1812f01a2) (w 0x1a404380d901aa 0x5740368003068e 0xdb2034c0410286 0x1be5bd8851017e)) (q (w 0x1b6c08f80190b6d 0xb8434088bd0bae 0x665bd80f910a2 0x208c652865700dd) (w 0x1a41868325064e 0x50c012801f0082 0xb9411280648083 0x50c03680410856))) (q (q (w 0x1a612f80648083 0x574034810501e1 0x162034c0410286 0xa9a037c06713a2) (w 0x41c037828507d2 0xe40708135027e 0x9417280850006 0x7c1b2831080df)) (q (w 0x2fe4288b7b004a 0x1b4034806f00c9 0x10412f814302ba 0x1be20e815e80d3) (w 0x2fc64081690032 0x208c32b8b7b10a2 0x1a41868323064a 0x10412e825f0126)))) (q (q (q (w 0x66012801f0286 0x10617f81611731 0x1a610381ad0c6d 0x2fe0b0801900f9) (w 0xc5c0aa8bf50ec9 0x3463998b970786 0xf4c3ae847b0219 0x7440f040d5866e)) (q (w 0x1d540ff830504ca 0x263c3b181a701aa 0x3c618c836a81b7 0x10544e1410d829e) (w 0x1a5c0d384e70ec6 0x1aa444d85cf00be 0x1ac43ac83170c52 0x55413982810b2e))) (q (q (w 0x2f6c0c6823d0372 0x24c08680db0882 0x1d7c166820d01a2 0x9400f87330e9e) (w 0x57405f825f068e 0x6403683d50082 0x1d8c0d380d48083 0x43418b81550b16)) (q (w 0x2340ec405f8e9e 0x2e7205fc1a7018e 0x151c3b240c78b22 0x9bc063815509c2) (w 0x34632b836c818f 0x85c2c7865704d5 0xcdc36d875d0b6e 0x31c06ac30d047a)))))))) (q (q (q (q (q (q (q (w 0xc8410d82270786 0x1041868025003e 0x313a063c0190e66 0x127419440db8d8e) (w 0x1060208019018e 0x104063c16100f9 0x102c19a40418032 0x165402f840705a6)) (q (w 0x162c2dc85b70ec6 0x8f40aa80810db6 0x97404983170e9e 0x20406a83470492) (w 0x9400f815d0eaa 0x1b402082e5050e 0x1f40b0801900fa 0x8cc477405f8032))) (q (q (w 0xab41d140d5863e 0x171c34b860903ea 0x29e418d82d31892 0x3542c8836b029e) (w 0x9d436d86150d82 0x1d7c3a7823d04e6 0xbac1438025003e 0x974049807d0492)) (q (w 0x17c0ae831f068e 0x64036804105ca 0x18bc370857a8083 0x1f40b0804080bf) (w 0x64c04d40198032 0xc09440418166 0x57404282e50322 0x2ce00c8b6d00da)))) (q (q (q (w 0x35600c800316d9 0x645b6815d0595 0x1d741b58374821b 0x43c3844113861a) (w 0x9dc08981650e02 0xa401f813701d2 0x7c32b81b501c2 0x354191830d004a)) (q (w 0x645b6810d064e 0x2db201fc15d00da 0xac091410d820e 0x374010810d06ba) (w 0x57406a83390252 0xfc00c8b6d00da 0x8408681388043 0x645b6815d007e))) (q (q (w 0x37c1cc84768043 0x574047849501aa 0x8400c8b6d00da 0x43652782da807f) (w 0x33411e868507a2 0x8c17380e108f6 0x64036815d0606 0x43e06a803f0042)) (q (w 0x37c24a80cd07a1 0x6406a810f0042 0xf82066c15d00da 0x33402c81d7047e) (w 0x37c23d82cd007e 0x35408780dd0042 0x9a010c06d02ba 0xef4091403f86fa))))) (q (q (q (q (w 0x3760b28404819b 0x3743b181550b15 0x9d433f89c10dd6 0xa9406884e104f6) (w 0xd1c1868125019a 0x9c01181dd03e2 0x11dc20e83630732 0x9404380b308ea)) (q (w 0x840ae80d501ca 0x8e00c8b6d00da 0x65a068c3bf10b9 0x1ac406880df872e) (w 0x7c5b68225047a 0xd1c12b8093004a 0x2cc0ae8065064e 0x1b4011802916da))) (q (q (w 0x81438040d18032 0x5940a4814504d6 0x25c44af83450196 0x77c0e9823d0d62) (w 0x25c408e80da81cb 0x7c13f80e5045a 0x21c2cf80d5004a 0x35c00c80b316da)) (q (w 0x344010806d0046 0x1c3c0b2834481a3 0xee41e880d281af 0x3441918b6d12e2) (w 0x1b4011802916da 0x19545b540d18032 0x6411e8685021a 0x11ec0688093004a)))) (q (q (q (w 0x2ec06b40238046 0x804115855b004e 0x18a44e080df017e 0x8f413982750d62) (w 0x914049803d044a 0x354012801f010e 0xb9c0328339059a 0x2cc5b6806d0042)) (q (w 0xf601183410032 0x7e41be8045004d 0xf40dd85f91392 0x940ae834108ee) (w 0x36419c80d5010e 0x8401182e700ca 0x640598b6d00da 0x660ae806d1162))) (q (q (w 0x863aa85690ec9 0x8e23b80cb08f1 0x16c41a582c51441 0x102c20d403d8b2a) (w 0xb4c16785a9007a 0xf5c47486b10d96 0xf62408277047a 0xc9c19285e51631)) (q (w 0x104c3f3404582ba 0x9c22484af04d6 0x5c432b80470736 0xc3401287a30032) (w 0x2c6413083230f6a 0x39c4768327064a 0x4cc09681270086 0x2c64173801d008a)))))) (q (q (q (q (q (w 0x10e0ae8325064e 0x1d9412381cd07ed 0x943d1897d14da 0x3fc05c402f805e) (w 0x1f42022c02501c2 0x11ec033802f047e 0x214077813f008a 0x640ae8c9d1632)) (q (w 0xbe01c804307aa 0x2294053863704d5 0x3fc08287650f6a 0x16b42c782cd0f46) (w 0x1a4434486291036 0x10e403583fb05b6 0x940ae80ef027e 0x5c424082cd0072))) (q (q (w 0xb9458c825f0032 0x128c02183d5005e 0xbc1728b1904be 0xbe02183d502ba) (w 0x58c3b280b714d9 0x64012802f0e5e 0x22dc20782da805f 0xbc021c71104f6)) (q (w 0xbe00c81710902 0xb6c058840b0765 0xfc41d788b70886 0x2ef4049827b02de) (w 0x276c3f387ef047e 0x11040b58711062e 0x1ed4017874b02ba 0x5740ab80e90216)))) (q (q (q (w 0x5c4240802f0882 0x28cc3ee402f8032 0x10c01780830902 0x18d424087dc8087) (w 0x28dc0b740438086 0xc23a40458666 0x9dc35f82bf008f 0x943d187b504de)) (q (w 0x183431781f280cf 0xc4c1c982bd0b8e 0x274356856b033e 0x9bc1dd80eb0146) (w 0x1ac033874a80d7 0x1e8c3f787790f6a 0x17c40218765004a 0x19e13985d70c52))) (q (q (w 0x1ae20e862104ed 0x121c1e78af50765 0xd642d981010916 0x1243f385910256) (w 0x11c20e806b04ca 0x1a14021802f0fde 0x10e033823d0db6 0x1cc1a482d30b55)) (q (w 0x20c2d9848b090e 0x1b2c01787790b22 0x1d2c078823d0db6 0x10e01287a30086) (w 0xbc1ce83ff0fa1 0x11e021847b0546 0x11c3fb859106c1 0x20a021c04308f6))))) (q (q (q (q (w 0x2bd40094047805e 0x121c168860709d2 0x1fbc02385b10916 0x1a14197845d005e) (w 0x9d44e0823d0d62 0x1f42021c0430fee 0x10c020802f08aa 0x1f7424080468083)) (q (w 0x14c1a640418082 0x11c02083ac8087 0x11e07b83328083 0x19e005800d069d) (w 0x24a035c26f03cd 0x7dc049406d9842 0x216110809280e7 0x180a043c3eb1415))) (q (q (w 0x79c16981af057a 0x9cc314826f0c6e 0x1ae053806a8163 0x2ce3d6869f0255) (w 0x10ea05dc4810255 0x10cc21240cb8cc2 0x34e205804e81a3 0xf206ac8e307bd)) (q (w 0xe543cb40d78a42 0x120404140d9814e 0xbbc132806e81b7 0x386160869681bf) (w 0x90c04940e589d2 0xd641f3883481cf 0x1e4c1f6837081df 0x9ec45b83fd0f5e)))) (q (q (q (w 0x3fe24382e281e3 0x9442008381056d 0xff411d87af0f6a 0x8ea07bc0f901ee) (w 0x26c34f41018d3e 0x5b404d410d88f6 0x7344428060821f 0x7cc15e860c80c3)) (q (w 0xd341fe84248227 0x8f419980530d0a 0x1204268411d8122 0x121c11d411f883a) (w 0x48e1fe83ed05c6 0x16ac5c681c901c5 0x30409186051892 0x38e13785910aaa))) (q (q (w 0x5c2092c91d00d5 0x10c1994127819e 0x28c04e82c08087 0x36c0b8412d8086) (w 0x19fc07c80ee825f 0x29c09340ef84f6 0x73c0554127811a 0x1c3c04a80bd0e5a)) (q (w 0x2402099c08d0f42 0x11ec02241358a4e 0x13e42da41378256 0x3a405a413989f6) (w 0x6dc20d40b5829a 0xd6420187a8827f 0x5264eb84b08287 0x1de2066c1070199))))))) (q (q (q (q (q (q (w 0x53e0c3818b0396 0xf7c08e83fd01a1 0x1e5c3ce87930ed6 0x48a068c23d0d0a) (w 0x1dcc11e80430d0a 0x16f43e485bd0fc2 0xccc34280f682bf 0xf9c37e40f7847a)) (q (w 0x9ec1ac838f0cfe 0x1ea407b82790f5a 0x3de012815f0f5a 0x1dcc3f0812d0245) (w 0x4b611e868501de 0x4b43e48297026d 0x3c43d4415f8282 0x3dc0af81638eda))) (q (q (w 0x4743e440f7804a 0x4762de87730fc2 0x47434f80910f51 0x3de07b8171014e) (w 0x1e6c3cb80ef0f25 0x3de01280f701df 0x3d43b9800b0161 0xccc2de857703ce)) (q (w 0x9d4312827b0baa 0x3e409b411d84de 0x57c09687c882bf 0x141408e80a702e2) (w 0xc741af40f781ee 0xff402980f1008e 0x1db43d687a907da 0x8f434280f70f5e)))) (q (q (q (w 0x9407740f1804a 0x1c2c07140ef81e2 0x90c305825d03e6 0x61c0f4820f0576) (w 0x28c04e86ad0ad6 0x128436d86cb0d0a 0x52c04982750c4a 0x38e02a804d0a0a)) (q (w 0x1ebc078c2c10245 0x27411e86850eda 0xfa071c0e30146 0xfe23a84770862) (w 0x3d40f381850161 0xccc02a862500a6 0x2c6282826f04ea 0x79c07bc27101e1))) (q (q (w 0x1c0412e8245033a 0x189402680530126 0x8f413a80550d0a 0x38c058876d0f5e) (w 0xa408389f48163 0xa0c4b5841d08ea 0x9d436087a904de 0x1392071c2730bae)) (q (w 0xf84060857b01c2 0x1b04137876f0f96 0x38c39140e184ea 0x234053809502e2) (w 0x38e05880ef0282 0xcc430080e1035d 0x79c07a82d30016 0x18940718333043a))))) (q (q (q (q (w 0x1ea43b7826f04ea 0x20a005c5050162 0x234058c3ab08f6 0x29c0b8800b01de) (w 0x38e00180ce81c3 0x38c0b884810121 0xccc07480eb00fa 0x2c0a180ef0282)) (q (w 0x12d4098409181c2 0x20c01689f508f6 0x278c06d8171042e 0x2440a0833301d2) (w 0x2e077800b01c2 0x20439c84b70961 0xef4012825d1392 0x13401f86ff00c6))) (q (q (w 0x9401987970282 0x1e4c07780d5011a 0x48a016c00b004a 0x8f4342802d0086) (w 0x1dac3c9879d0f2e 0x352016c0250016 0x3bc005802d06aa 0xfec027400b804a)) (q (w 0xdfc23d802d87ee 0x18e09780438136 0x734016400b8016 0x2062f580b4805b) (w 0x197421682c11761 0x24613b86a503de 0xf0409a84810101 0x2d61ab80cc8103)))) (q (q (q (w 0x27a014c029007d 0x27405180290792 0xa63b787cb011a 0x54201fc4810399) (w 0x492066c7ad021a 0x640b882750c4a 0x36e012800b003e 0x36c070c4e103f5)) (q (w 0xfc36080cd04de 0x9400f80a704ea 0x1c005801902e2 0x5040a28114807f) (w 0x5c4012801f014e 0x33601f800b0032 0x6fc12d80e11819 0x175c166806b033a))) (q (q (w 0x9cc10e86250d82 0x29c0ae826f04ea 0x640b88025003e 0x1ea434f823e81b7) (w 0xfc005801901b6 0x109201fc0cd0126 0x2fbc0e684f9079a 0x1a541d484e707f2)) (q (w 0x9b41c682c10122 0x1a94282813d0312 0x1312066c05104ee 0x3e419540db859a) (w 0x21041e4833a81c3 0x37441a84290752 0x37629a801902e2 0x5c401781450199)))))) (q (q (q (q (q (w 0x182066c01f0032 0x372030c2790902 0x18402587090df6 0x19fc066814500a2) (w 0x9400f809304f6 0xfc005801902e2 0x37a030c00707ca 0x11fc0f383630a26)) (q (w 0x9741228243033a 0x8ba066c2750c4a 0x33420d8481039a 0x5c4012801f014e) (w 0xfc030800b0032 0x33613c81b280c3 0x1540a787cb0189 0x7c0498061005e))) (q (q (w 0xcea06ec0250016 0x58439f83c7016a 0x184005809300aa 0x69205ac03f01ba) (w 0x1543e4816f083a 0x1840058025028a 0x2d401f80dd0126 0xb340ce81be816b)) (q (w 0x9d4312821d03ce 0x26fa06ec2730bae 0x37e124825d149e 0xa44071c2cd1101) (w 0x90c0ce81e903b2 0x1894053815d048a 0x5c413985d704ea 0x3be012801f0032)))) (q (q (q (w 0x8f435880df028a 0x2d4030800b005e 0xbe01f80b5019a 0x168c030c41d00b9) (w 0x29c34f803d09a2 0x9ec33a876d0f5e 0x153c1b3801902e2 0x2c00f802f007e)) (q (w 0x2d601787b5004a 0x1342066c2cd0439 0x19d40d2841d0d3e 0x5c4012801f04f6) (w 0x2d4017800b0032 0x2fe40e5400b807e 0x302017c7050f46 0x18c40c281a70fd6))) (q (q (w 0x1894017826f08a6 0x104012800b04ea 0x18c402a8b56805f 0x2d64a68630807f) (w 0xc440b8800701a1 0x2c2768093005e 0x1fac06240c1804a 0xbcc09c816681bf)) (q (w 0x69c126824b03ce 0x1040a780df0e1a 0x9d4312823d0db6 0x190405382730c2a) (w 0x24c13d85d500a2 0x9341258166820f 0x5c408380c0822b 0x13b4049802f0622))))) (q (q (q (q (w 0x762060c00b004a 0x1c340d3824916ea 0x62418680df020f 0x18940a2813d0ad2) (w 0x574139861504ea 0xec208ec025003e 0x1944048842f06a2 0xcc408386690cb2)) (q (w 0x9b418680050576 0x4f42b480510312 0x7c053814500aa 0x189430a80c102ba) (w 0x9ec13a82730cea 0x9424d831102e2 0xbc020800b09da 0x4dc0b840058126))) (q (q (w 0x1bbc017c79b086e 0x30601280050123 0x3e43b987e10189 0x13dc27a8508818b) (w 0x9d44e080df022a 0xad40f783a70312 0x314199813d0146 0x24c020800b0182)) (q (w 0x29c08e4005800a 0x1400c8171003e 0x10400580250126 0x306188812e800b) (w 0x1402081bd0615 0x31600580250f42 0x31418888e30105 0x244005802509da)))) (q (q (q (w 0x153c20f40c5804a 0x13b401280c101bf 0x14f208ec00b0082 0xd6457a82f50796) (w 0x1b6c342865b05ba 0x153c13b86a5047a 0x6ac00689188247 0x1dcc091834d001b)) (q (w 0x10407c811d1062 0x2c06282751382 0x48e09b87e4823b 0x177c57a866100ad) (w 0x15e11e86850576 0x28c04e822d029e 0x314002811d0666 0x99403784d0818b))) (q (q (w 0x97406e8481083e 0x104276870f0a9e 0x29c002816502ba 0x9ec33a801f02e2) (w 0x2c01280c50032 0x7b41d4839e80df 0x61420e81b10966 0x138c035857f0af6)) (q (w 0x7c00c817104de 0x3d607a80e9004a 0x7c0b8811f071d 0x9ec33a80250032) (w 0x9d431286c101ea 0x2c062804109da 0x1f8406b40f580de 0x5c403780f50ee6))))))))) (q (q (q (q (q (q (q (q (w 0x940628019003e 0x974077406f81f2 0x264403540f58e1e 0x1ae13a86250d5a) (w 0x3bc124825d0c59 0x59407a823d0d62 0x2c00280c500de 0x1be57a87ce800b)) (q (w 0x3a416f81490782 0x1ba062c23d0d0a 0x8f4342812f0346 0x20c407480c50016) (w 0x12037c0050016 0x31600582df0366 0x504067800300f9 0x121c0094003825e))) (q (q (w 0x1a5c04184e90916 0x9d44e0812d069a 0x16c407c87e10ee6 0x4e11e86b10a42) (w 0x3613a89c10019 0xd3400984250105 0x1f8429085b1001a 0x3a429a80030ee6)) (q (w 0x1ac403780f901d6 0xe00280c5047a 0xd540b8813501a9 0x8f434280030dde) (w 0xe0028025018a 0x2740c3820f0225 0x4e004856b0d5a 0xb5c24582f10151)))) (q (q (q (w 0x16a44e985b1090e 0x1dac3ce85910a42 0xc3c068406f804a 0x1d418a806f08ba) (w 0xbb40f484690a8a 0x1b2c35882df0d8a 0x4c3d080090942 0x8b4001800b0666)) (q (w 0x2601280050a6a 0x2c40b8813501b1 0x8f41998685011a 0x1400180250012) (w 0x4dc03887c88013 0x240538171025a 0xbc00180050666 0xe0048003004a))) (q (q (w 0x2602a8b5703cd 0x1416f83a5007d 0x24c13a862504de 0x4e012800b0006) (w 0x2e34147862f0b8d 0x1f2c5ab81eb0726 0x1542b586ad0ede 0x941d280090026)) (q (w 0x9d43128093000a 0x9bc00582df0006 0x9407c80b48027 0x2c13a86250126) (w 0x18bc03f402f84de 0x7ac11b8b8d051e 0x15ac356809d0146 0x9bc009802f0666))))) (q (q (q (q (w 0x9d436086250126 0x45425340138006 0x1f3c3e5802f85ee 0x15402881a10012) (w 0x9d431280e9024e 0x5c2004c2730c2a 0xccc320808d0162 0x2613d85d50012)) (q (w 0x52c0f38051005d 0x3e4418894d0fc2 0x185413a8625004a 0x392017c00b04e6) (w 0x2d5c56c403f8316 0x15413a89c10f9e 0x8c0d38b8080df 0x5c401f806f0266))) (q (q (w 0x1904046809d0146 0x24017804b0666 0x1429a80250026 0x270413d85d50126) (w 0x26005800304ea 0x50437783a51551 0x122c06940138126 0xecc01a82c0805f)) (q (w 0x2ac21f802f05c6 0x1e6c1da841702e2 0x1bfc02880bd074a 0x4c02a804b0f2e) (w 0x2c049853505be 0x4e012876b0f3a 0xd611e86850269 0xd541ca81710f2e)))) (q (q (q (w 0x240098091004a 0xe01280050006 0x263e78481047d 0x5c2009c01902e2) (w 0x6400f804b81ae 0x16c5e5876f004a 0x8f436580130902 0x5c4053827b0cea)) (q (w 0x4e012801f0032 0x6400983c110e1 0x16e002800b0006 0x2b62037c1450005) (w 0x1f3c5ab80a1007e 0x9d44e08625004a 0x382038c05100aa 0x24c03580dd04ba))) (q (q (w 0x29c0ae826f02d2 0x6402d801f02e2 0x4fa035c0250006 0x1f94240864906c6) (w 0x640b8827b0cfe 0x76203ac025003e 0x7a40ce854501c6 0x9d43128243048a)) (q (w 0x12e00c804a80ff 0x97438580918df6 0x574009807500fe 0x640b880a702ca) (w 0xda2009c025003e 0x13dc04481670422 0x99c01f801b038e 0x79c0ec80a10312)))))) (q (q (q (q (q (w 0x1c40288075034e 0x1ac03780130126 0x9cc31289c10c2a 0x2c002853504ea) (w 0x7c00c8171014e 0xe001805b004a 0x9d43128c0303cd 0x4e0018142800b)) (q (w 0x1eb402384190875 0x19c00983e5000e 0x1ed43d9876d0296 0xc005823d0d0a) (w 0x28b407f4013845a 0x1ecc3d7854f0256 0xf2400187ad0016 0xb040b18837004e))) (q (q (w 0x2740b8871f039e 0x29c0518095024e 0x1ed43c9876d011a 0xc012823d0d62) (w 0x30200dc01301d2 0x9e00584ed004a 0x16e20c800d0875 0x1eb4023823d0d0a)) (q (w 0x6c0a183e5004e 0x1e4c3d9876d0026 0x8b4001800b004a 0x6e1b180228027) (w 0xccc051809d00ad 0x1e4c3b6822d0026 0xdca009c003004a 0x29c051809d01fa)))) (q (q (q (w 0x270408d87b48047 0x943c981a704ea 0x4da013c00b0f66 0xc443d680578296) (w 0x2c27680a702e2 0x24c01380250f26 0x1e2033c0030026 0x79c0ec80510512)) (q (w 0x9c033833300a3 0x1ecc0098093034e 0x9413a86250f26 0x12a009c0030016) (w 0x9e3d9876d0f5e 0x19e00580250f26 0x1422009c0030026 0xfe13a89c1007e))) (q (q (w 0x274c1eb8445013d 0x14842d8803f0566 0x1ebc051809d005e 0x14d43c987b30eda) (w 0x8f436586b10026 0xfe00580250006 0x32a028c1a700a1 0x1eb40238051001a)) (q (w 0x3a40a183e50342 0x1a14312803f0666 0x1ecc3b6823d04ea 0xc01287930016) (w 0x3600180670026 0x27043d9801b1231 0x29c0b8808d04ea 0x2c01280030f26))))) (q (q (q (q (w 0x6c07887a88037 0x8f4342876d0f5e 0x943c9809d0146 0x164462f401b8006) (w 0x2c11e86cb001a 0xc3c9801b0566 0x1db402d401b804a 0x11c11686850f66)) (q (w 0x4c07481a10f5a 0x2c11e833307ca 0x6c01280030f26 0xb3464e86c8807f) (w 0x69c11c81d9017a 0x68401b803f0126 0x4c3c987b30282 0x9ec2ea800d05be))) (q (q (w 0xccc07482750c4a 0x2c01280030036 0x97407b80048017 0x13402980930e02) (w 0x6c00587a9160e 0x1e4c3b687af0282 0xc11e8685001a 0xe0018067004a)) (q (w 0x17c431480510299 0xc0ab8754800b 0x3630c83588017 0x78410e800f0581) (w 0x169420482f305c6 0x8ec1ac89b90b2a 0x1c3ae818d01f6 0x1d3c017800d0eca)))) (q (q (q (w 0x3a400581570ebe 0x18a413d88b70006 0x2e11e86db04e6 0x3e41a86df06b1) (w 0x19fc00180138eba 0x6e003800b04f6 0xde0808635089d 0xc340f482cd0305)) (q (w 0xb7c2b586ad0c6e 0x11e12e807e807f 0x16da007c00f1299 0xd8c4bb899d0bb6) (w 0x994135858f028e 0x11c049800f03ce 0xdc01f838f09c2 0x9ec45b867f004a))) (q (q (w 0x8f436d82730c52 0x1c00582751382 0x6c53680af011a 0x1eb4086812a801f) (w 0xd1c12f8342807f 0x18dc18681e9059a 0x69401f856b0d5a 0x29b404680af001e)) (q (w 0x18a401280070036 0x5c2007c00b04e6 0x41c18882af014a 0x1854012876309da) (w 0xc3aa82730c52 0xac4270838e8037 0x7a40bd86ad0396 0x9412e82430d9a))))))) (q (q (q (q (q (q (w 0xc3aa82770d4a 0x19c4282801a807f 0x114c09e830d062a 0x2f6c01f80930042) (w 0x1ac4001874f0eaa 0x9dc352823d0db6 0x276c00780410016 0x9ec33f80128037)) (q (w 0x9ec45b80368027 0x270c12881708043 0x1384276842d0752 0x24c22981ef071e) (w 0x2340578021008e 0x10400d801314da 0xc012800b001e 0xdba005c27b116e))) (q (q (w 0x26340ab400f8832 0x55c1ed89d08027 0x1eb420c87008037 0x1d7420c86f88043) (w 0x22dc001801b006f 0x2d44003800b04f6 0xd62005c003004a 0xfe001801b865a)) (q (w 0xf8a023c00b13b6 0x25fc0ab404d865a 0x564056856480a3 0x2c00d827b116e) (w 0x1284342400b8006 0x2c0b880b304a2 0x3124034400b808e 0x10740b884e50d2e)))) (q (q (q (w 0x25ac000857b062a 0x9bc282859106d6 0x9d436082730c52 0x102c21083b28003) (w 0x111c0798383076a 0x19fc3af87331826 0x2f5c1ec404784f6 0x14e0be817f0df2)) (q (w 0x2c13d88b7008e 0x1d743aa853507ca 0x20a023c0070006 0xbe4384405b911e) (w 0x864010826f081e 0x9cc1ac88b70bae 0x26c409402184f6 0x1c010406788f6))) (q (q (w 0x11c010c17302f2 0x14c39940478016 0x22dc36d8bdb1672 0xc3aa827b047a) (w 0x2ce2023c0470016 0x103c1ac40538a9e 0x8402340698e02 0xfe01f80218016)) (q (w 0x5e4023ca4f06b1 0x86010800b007e 0x1c5c3b182d507a5 0x22dc246898f17ae) (w 0xc010800b04f6 0x1bd429083f4807f 0x5e41ac8845081e 0x2c01f806b82ee))))) (q (q (q (q (w 0xd640878a4e807f 0x9e40bb817900b6 0x84005803f131e 0x14c35c40218006) (w 0x8f429086db0186 0x10400587550ec6 0x2c03580210006 0xc031801a807f)) (q (w 0x8f436d805280c7 0x2eb410c804e80d7 0x5e40b9806900d6 0x104005806302ee) (w 0x223a005c03f0042 0x245408c402180ce 0x974049403f8f66 0x18e11681c0809f))) (q (q (w 0x24a033c2030125 0x23d404940699342 0x1be116889080d7 0x24a038c22d1705) (w 0x21cc04940758192 0x1fe366809280f3 0x82a044c91b0125 0x8a4049409d845a)) (q (w 0x2861648092813f 0x24a051cb4f0125 0x4404940a58242 0x4e00980928023) (w 0x12a049c01902e1 0x2a63b1875f0e9e 0xe12055c00b0006 0x12a056c00b0032)))) (q (q (q (w 0x2a058c7cb0ede 0x9405140b38602 0x290427080508147 0x2704055815d0146) (w 0x2b4058809304ea 0x24c05680090016 0x9400940098016 0x4e055800b02ba)) (q (w 0x54a028c24f0af1 0xc3408340a3933a 0x564074808d0ad2 0x9cc314861502ae) (w 0x40c01f838e815b 0x1440128a6d015e 0x14c03e81b90f9e 0x1b6c3608027015a))) (q (q (w 0x4c11e82750d62 0x2ac004804109da 0x26005809302ba 0x4e049848107b9) (w 0x1d3c3aa80010b15 0x19c403f40018ebe 0x1aa41fd88470db6 0x8f42c883151266)) (q (w 0x153c0aa83a10836 0x1c3ae8001031a 0xc3aa874f0026 0x24282800b0126) (w 0x172009c0b30003 0x1040c6803d0b46 0x234057828d034a 0x28c0ab8a6d01d2)))))) (q (q (q (q (q (w 0x4c3d6823f0f52 0x943b687af0d3e 0x2c049801902ba 0x2009c0010012) (w 0x3a41a94027933a 0x9c03e831702ae 0x4004800b02ba 0x1f2000c0410026)) (q (w 0x8f436d802700a6 0x2d42000c0010026 0x600080250006 0xe27d84f50af5) (w 0x2da004c3c10481 0xbac000400b82ea 0x9e04f8b6c8027 0x201fc64b0001))) (q (q (w 0x1d40734027804e 0x14e119800080a3 0x202ec31f0001 0x44400040758412) (w 0x27e084800080ff 0x2051c10b0001 0xc8c00040ab820a 0x2ce1828000815b)) (q (w 0x205ac3090001 0x19c00040bd860e 0x3060fe800080cf 0x2061c8ef0001) (w 0x1ac00040c5956a 0x326464800080d7 0x2065c9e10001 0x214000407980f2)))) (q (q (q (w 0x33e4a78000810b 0x2068ccbf0001 0x331400040d38426 0x35e14e800081ab) (w 0x206cc2150001 0xb1c00040dd8cbe 0x1b6036800081c3 0x2039c0730001)) (q (w 0xcfc0004097812e 0x396228800081c7 0x2075c40d0001 0x28400040ef8822) (w 0x12602480008143 0x2078cb410001 0x29400040f38526 0x3d62f78000814b))) (q (q (w 0x2008c0130021 0x4c00240018352 0x2140348064800b 0x3bc028401381e2) (w 0x167c17d8a0880a3 0x1a614d8387042e 0xd62042c30b0f41 0x19c00940f197fe)) (q (w 0x3de62884348027 0x1d92050c0250141 0x1e8a07cc7630616 0x32c0324085810a) (w 0x5c4240859881f7 0xb0a07ec27b0cea 0x105c3ae40ff949e 0x40e03f80128203))))) (q (q (q (q (w 0x25fc039805d10a1 0x79202ec01300da 0xccc04684790252 0xa9402780890022) (w 0x1ac5aa856106b6 0x33c0ca829900f2 0x38406c80b301ae 0x19c074806d00ba)) (q (w 0x46009810312fe 0x4040c780df0f45 0x3a4050839d02e2 0x40c00882a30026) (w 0x22dc02780fe8023 0x4403380e704f6 0x4405580268023 0x9403380510026))) (q (q (w 0x11ec07680448023 0x9e111875c8027 0xf6a008c0a50021 0x11660582ab0032) (w 0x3da007c00f1299 0x4403a80f900aa 0x312a022c04503d2 0x38a027c2e70302)) (q (w 0x156420f4045808a 0xc312859100be 0x8a001c2750d82 0x25fa011c9190716) (w 0x48a028c04505be 0x1754320817100fe 0x10202ec0e904f6 0x69c140884f0236)))) (q (q (q (w 0x44022805100ba 0x8c41c483f280bb 0x1aa407c8a0b0752 0xd3c1b1891f0502) (w 0x1d8c0d380510eca 0x1d6202fc01100ba 0xa04354805f010e 0x1443b2834f123e)) (q (w 0x4402e8763034e 0xea452e850c80bb 0x282c11b82310ade 0x8f435880850a9e) (w 0x9dc35282751382 0x1e5c3d187a10e0a 0x14402e875300aa 0x2aa400840518022))) (q (q (w 0xb3c157800280bb 0x1b0c05e405f840e 0x874167800280cf 0x534074806704ca) (w 0x9ec2ea876f0a6a 0x1f22001c23d0db6 0x17c09b84870052 0x258439180030296)) (q (w 0x1dbc29a8505005e 0xa602a823d0d96 0xa40b880a70005 0x1541f080510a0a) (w 0x107a001c01b0022 0x44001805518a2 0x11ec01640038036 0x144001812f0136)))))))) (q (q (q (q (q (q (w 0x4ac4c0875c8053 0xb61bf809b08f6 0xc01680350eb5 0x1d72017c02900a2) (w 0xb43ad802f0176 0xe01480510006 0xa400180df0ec9 0x4ba014c05d0007)) (q (w 0x14401480330136 0x15400840038006 0xe01280028053 0x902016c3c501a9) (w 0x23c0ce8aab0a86 0x2b413280f303ce 0x57404f8049007e 0x29c063801f0032))) (q (q (w 0x24c1398629003e 0x299c03e402f8006 0x1f22019c0930572 0x24c02a83e101ca) (w 0x9ec33f8033015a 0x44001802f0067 0xfc060809c805f 0xc0178019018e)) (q (w 0x4400180330022 0xce05887ce805f 0x44001801f00aa 0xa017c025005e) (w 0x640044035818e 0x1ba004c09f0006 0xdec004803f8546 0x27c05680f3011e)))) (q (q (q (w 0xc0ae8011006a 0x31a004c02f004a 0x940048045013e 0x3b420b40098006) (w 0xbe04982b900fa 0xfc01ac0ad0189 0xbc01280fd06c6 0x4400180090032)) (q (w 0x1dcc02587e4805f 0x9d436084230516 0x24c012801f0032 0x260018009005e) (w 0x1d7c3a783770079 0x24c2408025003e 0x55a001c0030012 0xa004c15b0016))) (q (q (w 0x11a005c15d02ae 0xc0518003002a 0xc0128096805f 0xd6416c824e807f) (w 0xc40f4800f074e 0x9ec45b80e304fa 0x9d44e082730c2a 0xc00a80250022)) (q (w 0xa8c0388007005e 0xbc01f80250022 0x540518002802b 0x3d40bb80b6802b) (w 0xc00a802502b6 0x28c00580030146 0x1413940038006 0x5602b86d48017))))) (q (q (q (q (w 0xb2017c1d100ed 0x1f3a016c00304f2 0xc1398055000a 0x123c0cd40318022) (w 0xfe014872304f6 0x8f43428bd70cf1 0x20a01fc03f0eb2 0x11601f85050042)) (q (w 0x7940b88081007d 0x4ac3f24049804a 0x5400240218042 0x4400382730042) (w 0x94022803f0006 0x9cc0028020802b 0x11401f80030022 0x54024802503ca))) (q (q (w 0xc034805a802b 0x56022801509da 0x1b5438c80230255 0x840d38005012a) (w 0x9d413989c1002a 0xfc1f280030022 0x42002c025008a 0x1d6a005c0030016)) (q (w 0xb5431289c1017e 0x1c5c3b18275005e 0x160228011000a 0x1438e848f0105) (w 0x1a142b24005804a 0x360068015847a 0x632010c0c10195 0x56c05782630b1e)))) (q (q (q (w 0x28c00184ed0082 0x3d40bc89308047 0x1400a809b06fe 0xbc0118014805f) (w 0x1602d800d000a 0x19413080cd01a1 0xc061826500a6 0x9400c81e5003e)) (q (w 0x31f4645821f015a 0x28c4e6400d800a 0xc2002c00d000a 0x1f22006c171014e) (w 0x168c0c64015826e 0x12011c093007a 0xc000402f9466 0x19419e8c1a8003))) (q (q (w 0x3ac05a80cb0056 0x85c03f83910192 0xae00281810006 0xc03f80eb00c9) (w 0x13c056808a8063 0xc40da83d5003a 0x2e403f80eb0042 0x140c080250006)) (q (w 0x7600889710056 0x15404180130f91 0x74008807d0027 0x34012804d006a) (w 0x94000804d01e2 0xcc01480a8801b 0x94000800d003e 0x7400980108003)))))) (q (q (q (q (w 0x3600d807d025e 0x140c080390275 0x15400a4013815a 0x4402c801301d2) (w 0x7400d812f0006 0x584013400d801a 0x1044dc807d022e 0x9dc474827b0cfe)) (q (w 0x4e00e8001001a 0x19413280db01a5 0x60400180eb017a 0x95200ac00507aa) (w 0x24c240802300c2 0x1dbc3e5827b0cfe 0x5407480550f92 0x24c0208003014e))) (q (q (w 0x341398629003e 0x740008011004a 0x1d62006c013015a 0x4020800d0372) (w 0x22000c01112e2 0x9401780098146 0x22006c0470002 0x106a004c019004a)) (q (w 0x340498009149e 0x1e00380018002 0x662004c1610151 0x60404d837f0926) (w 0x36000812f000a 0x3ac06e80c100c9 0x6d403d40138156 0x32c05a80fb0a5e)))) (q (q (w 0xfdc4e880ef06f2 0x1403180030556 0xb0a00ac0250022 0x9ec45b801507f6) (w 0x4a006c00d0002 0x4e05683d50006 0xea006c00d025d 0x14c032825f0182)) (w 0xc341ea80c3076e 0xc016804102aa 0xe00281810002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,206),(1,1892497),(2,152),(3,219),(4,1035914779405066269),(5,463901000336662550),(6,1187872),(7,871579308935135705144066629664),(8,46),(9,10537345169),(11,199018853261347),(15,12214255649),(17,3948053623076353753121),(18,183),(22,15772475599),(27,12987489699481373638686),(30,468429342666842146),(32,1917034),(33,127008023109664),(62,1277980),(72,5313126218969242673168),(73,704545),(76,196825936879654),(122,1310879),(149,6107627552),(151,1753120),(184,1753174),(230,8523328116583991533599),(282,13577839586020957044783),(286,413),(313,432),(314,420),(315,416),(317,428),(318,1585367134056661024),(320,424),(418,13577839553035607859230),(428,655392),(525,712784),(647,11437373169657520111647),(788,3547447),(850,3416427),(1037,3449209),(1058,126453501706321),(1059,86871082934302),(1115,3514721),(1123,127558852591655),(1177,3481969),(1248,3449191),(1509,25233760344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xc0128009003d 0x14009800d00fa 0x4bc02180008007 0x5c404c84768013) (w 0x3c005808d014e 0x11ec1ac827d108a 0x1c01b82350256 0x9d44e0827b116e)) (q (w 0x4401282811266 0x231a003c0030012 0x8c423850f039a 0x5c01e851f0836) (w 0x24c240854f1796 0x1a941398629003e 0x10411e86cb04ee 0x940018001005a))) (q (q (w 0x2444224001800e 0x120420d81651796 0x9d440d8093068a 0x7c00082811266) (w 0x940088003000e 0x40bb80f48003 0xa 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h46 h48 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u69 Z1059 69),(R u48 Z2016 48),Z3500⟩,⟨Z471,(R (R Z1285 u73 73) u81 81),(R u60 (R u48 Z2229 48) 60),Z3741⟩,⟨Z647,Z1478,(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨(R u96 Z820 96),(R (R Z1794 u67 67) u97 97),Z2947,Z4020⟩⟩,⟨⟨Z187,(R u82 Z1113 82),Z2070,Z3572⟩,⟨Z528,(R u82 Z1329 82),(R (R Z2299 u46 46) u61 61),Z3791⟩,⟨(R Z697 u46 46),(R u96 Z1528 96),(R u60 (R u56 Z2652 56) 60),Z3926⟩,⟨Z924,(R u98 Z1839 98),(R u60 Z3085 60),Z4044⟩⟩,⟨⟨Z287,(R (R Z1178 u71 71) u119 119),(R u34 Z2119 34),Z3612⟩,⟨Z588,Z1370,(R u63 (R u48 Z2385 48) 63),Z3837⟩,⟨Z724,(R u128 (R u96 Z1650 96) 128),Z2732,Z3950⟩,⟨(R (R Z969 u67 67) u81 81),Z1892,Z3318,Z4091⟩⟩,⟨⟨Z398,(R u96 Z1225 96),(R Z2191 u59 59),Z3682⟩,⟨Z614,(R u96 Z1425 96),Z2488,Z3876⟩,⟨(R u48 Z781 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2805 u120 120) u126 126),Z3974⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z3424,Z4125⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z1069 69),(R u56 (R u48 Z2025 48) 56),Z3517⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1290 18),(R u60 Z2239 60),Z3760⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4026⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1121 82),Z2077,Z3579⟩,⟨Z536,Z1341,Z2311,Z3806⟩,⟨Z711,(R Z1551 u126 126),(R u60 (R u56 Z2664 56) 60),Z3932⟩,⟨Z936,Z1852,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4053⟩⟩,⟨⟨(R u7 Z307 7),Z1182,(R u98 Z2145 98),Z3633⟩,⟨Z594,(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3854⟩,⟨(R u7 Z729 7),(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u18 Z974 18),Z1905,Z3324,Z4104⟩⟩,⟨⟨(R Z402 u71 71),Z1239,(R Z2196 u59 59),Z3703⟩,⟨Z618,(R Z1444 u124 124),Z2513,Z3881⟩,⟨(R u48 Z790 48),Z1754,(R u56 Z2878 56),Z3981⟩,⟨Z1023,(R u7 Z1965 7),Z3458,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),Z2041,Z3527⟩,⟨Z515,(R u18 Z1303 18),(R u60 Z2243 60),Z3764⟩,⟨(R u69 Z664 69),(R u62 Z1507 62),Z2630,Z3913⟩,⟨(R u82 Z907 82),Z1824,(R u62 (R u60 Z2966 60) 62),Z4031⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u7 Z1132 7),Z2091,Z3591⟩,⟨Z557,Z1346,(R (R Z2326 u111 111) u125 125),Z3826⟩,⟨Z716,(R u63 Z1571 63),(R Z2697 u124 124),Z3937⟩,⟨Z941,(R Z1874 u5 5),(R u62 Z3195 62),Z4058⟩⟩,⟨⟨(R u7 Z317 7),(R u56 Z1198 56),(R u98 Z2154 98),Z3644⟩,⟨Z601,Z1402,(R u63 Z2401 63),Z3861⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1719 34),(R u56 Z2756 56),Z3963⟩,⟨Z995,(R u34 Z1918 34),Z3333,Z4109⟩⟩,⟨⟨(R u1 Z408 1),Z1251,Z2211,Z3719⟩,⟨Z625,Z1450,(R (R Z2539 u81 81) u97 97),Z3885⟩,⟨Z805,Z1766,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3995⟩,⟨(R Z1044 u5 5),(R (R Z2005 u111 111) u119 119),Z3467,Z4144⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1103 82),(R (R Z2062 u112 112) u120 120),Z3551⟩,⟨Z520,(R u82 Z1322 82),(R (R Z2275 u112 112) u124 124),Z3784⟩,⟨Z677,(R u62 Z1519 62),(R Z2644 u123 123),Z3920⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z3001,Z4039⟩⟩,⟨⟨(R u69 Z275 69),(R Z1151 u55 55),(R (R Z2112 u73 73) u97 97),Z3601⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1364 u59 59),(R (R Z2376 u112 112) u126 126),Z3830⟩,⟨Z720,(R u128 (R u96 Z1645 96) 128),(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z961,(R u69 Z1882 69),(R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64),Z4079⟩⟩,⟨⟨(R u7 Z356 7),Z1211,(R u98 Z2161 98),Z3665⟩,⟨Z607,(R u60 Z1414 60),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3868⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1736 98),(R u62 (R u56 Z2768 56) 62),Z3969⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3341,Z4117⟩⟩,⟨⟨(R u1 Z423 1),Z1265,(R (R Z2222 u111 111) u123 123),Z3735⟩,⟨Z634,(R Z1469 u61 61),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨(R u96 Z811 96),Z1777,(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨(R u69 Z1052 69),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3493,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z1063 69),(R u56 (R u48 Z2019 48) 56),Z3505⟩,⟨Z472,(R (R Z1286 u73 73) u81 81),(R u48 Z2230 48),Z3756⟩,⟨Z648,Z1490,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨(R Z825 u112 112),(R (R Z1795 u67 67) u97 97),Z2958,Z4022⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1115 82),Z2071,Z3574⟩,⟨Z529,(R u82 Z1332 82),(R (R Z2300 u46 46) u61 61),Z3801⟩,⟨Z702,(R u96 Z1529 96),(R u56 Z2653 56),Z3928⟩,⟨Z926,(R u98 Z1840 98),(R u60 Z3086 60),Z4045⟩⟩,⟨⟨Z288,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2125 34),Z3613⟩,⟨Z590,Z1381,(R u63 (R u48 Z2388 48) 63),Z3839⟩,⟨Z725,(R u128 (R u96 Z1651 96) 128),Z2745,Z3951⟩,⟨Z970,(R u69 Z1893 69),Z3319,Z4093⟩⟩,⟨⟨Z399,(R Z1231 u120 120),Z2192,Z3684⟩,⟨Z615,(R u96 Z1426 96),Z2499,Z3877⟩,⟨(R u48 Z784 48),Z1746,(R u56 Z2871 56),Z3975⟩,⟨(R u82 Z1011 82),Z1955,Z3439,Z4126⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1071 u81 81),(R u56 (R u48 Z2028 48) 56),Z3521⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1293 18),(R u60 (R u48 Z2240 48) 60),Z3761⟩,⟨(R u69 Z658 69),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R Z2962 u123 123),Z4027⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1126,Z2083,Z3582⟩,⟨Z544,Z1342,(R (R Z2323 u111 111) u125 125),Z3808⟩,⟨Z712,(R u63 Z1566 63),(R u60 (R u56 Z2665 56) 60),Z3933⟩,⟨Z937,Z1854,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4054⟩⟩,⟨⟨(R u7 Z308 7),(R u56 Z1186 56),(R u98 Z2148 98),Z3637⟩,⟨Z595,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3858⟩,⟨(R u7 Z735 7),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z3325,Z4106⟩⟩,⟨⟨(R Z403 u71 71),Z1242,Z2198,Z3706⟩,⟨Z621,Z1447,Z2525,Z3882⟩,⟨(R u48 Z792 48),Z1756,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3983⟩,⟨Z1025,(R u7 Z1971 7),Z3460,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1089 18),Z2044,Z3540⟩,⟨Z517,(R u18 Z1306 18),Z2253,Z3765⟩,⟨(R Z667 u73 73),Z1508,Z2636,Z3915⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R u60 Z2969 60),Z4034⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R u7 Z1135 7),Z2093,Z3594⟩,⟨(R (R Z559 u67 67) u73 73),Z1349,(R (R Z2328 u111 111) u125 125),Z3827⟩,⟨Z717,(R u63 Z1572 63),(R (R Z2699 u120 120) u124 124),Z3940⟩,⟨Z948,(R Z1875 u5 5),(R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u7 Z318 7),(R u56 Z1201 56),(R u98 Z2157 98),Z3651⟩,⟨Z604,(R u60 Z1403 60),(R u63 Z2402 63),Z3862⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1720 34),(R u62 Z2761 62),Z3964⟩,⟨(R u82 Z997 82),(R Z1929 u46 46),Z3335,Z4111⟩⟩,⟨⟨(R u1 Z417 1),Z1256,(R (R Z2217 u111 111) u123 123),Z3721⟩,⟨Z628,Z1453,Z2541,Z3886⟩,⟨(R u96 Z806 96),Z1768,(R (R u56 Z2885 56) u64 64),Z3997⟩,⟨(R Z1046 u5 5),(R (R Z2006 u71 71) u111 111),Z3488,Z4147⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u82 Z1107 82),(R (R Z2063 u112 112) u120 120),Z3553⟩,⟨Z522,(R u82 Z1323 82),Z2276,Z3786⟩,⟨(R Z693 u46 46),(R u62 Z1520 62),(R (R Z2645 u119 119) u123 123),Z3922⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),(R (R Z3012 u124 124) u126 126),Z4040⟩⟩,⟨⟨(R u69 Z276 69),Z1156,(R (R Z2114 u73 73) u97 97),Z3602⟩,⟨Z565,(R Z1366 u59 59),(R (R Z2378 u112 112) u126 126),Z3831⟩,⟨Z721,(R u96 Z1646 96),(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,(R u63 Z3246 63),Z4081⟩⟩,⟨⟨Z365,(R u96 Z1213 96),(R u98 Z2163 98),Z3670⟩,⟨Z611,(R Z1415 u32 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3873⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1739 98),Z2789,Z3970⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3352,Z4118⟩⟩,⟨⟨(R u1 Z424 1),Z1268,Z2223,Z3737⟩,⟨Z637,(R Z1470 u61 61),(R u34 (R u18 Z2561 18) 34),Z3898⟩,⟨Z814,Z1778,(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨Z1053,Z2011,Z3495,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1064,(R u48 Z2020 48),Z3506⟩,⟨Z497,(R (R Z1287 u73 73) u81 81),(R u60 Z2233 60),Z3758⟩,⟨(R u69 Z652 69),(R (R Z1495 u95 95) u125 125),Z2594,Z3906⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1119 82),Z2074,Z3575⟩,⟨Z530,(R u82 Z1334 82),(R Z2302 u61 61),Z3803⟩,⟨Z703,(R u96 Z1538 96),(R u60 Z2655 60),Z3929⟩,⟨Z934,(R u98 Z1841 98),(R u60 Z3087 60),Z4047⟩⟩,⟨⟨Z293,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2131 34),Z3620⟩,⟨Z591,(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3840⟩,⟨(R u7 Z726 7),(R u128 (R u96 Z1652 96) 128),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R u18 Z971 18),(R u69 Z1894 69),Z3321,Z4097⟩⟩,⟨⟨(R Z400 u71 71),Z1235,(R Z2193 u59 59),Z3686⟩,⟨Z616,(R u96 Z1432 96),Z2511,Z3878⟩,⟨(R u48 Z786 48),Z1751,(R u56 Z2872 56),Z3976⟩,⟨(R u82 Z1012 82),Z1958,Z3445,Z4127⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1076,(R u48 Z2029 48),Z3524⟩,⟨Z512,(R u18 Z1297 18),(R u48 Z2241 48),Z3762⟩,⟨(R u69 Z659 69),Z1500,(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1129,Z2088,Z3585⟩,⟨Z545,Z1343,(R Z2324 u111 111),Z3809⟩,⟨Z714,(R u63 Z1568 63),(R u56 Z2666 56),Z3934⟩,⟨Z938,Z1860,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4055⟩⟩,⟨⟨(R u7 Z309 7),(R u56 Z1189 56),(R u98 Z2151 98),Z3639⟩,⟨Z599,Z1394,(R u63 Z2398 63),Z3859⟩,⟨Z747,(R u34 (R u1 Z1668 1) 34),Z2753,Z3958⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3327,Z4107⟩⟩,⟨⟨(R Z404 u71 71),Z1247,Z2200,Z3716⟩,⟨Z622,Z1448,(R (R Z2537 u81 81) u97 97),Z3883⟩,⟨(R u48 Z795 48),Z1763,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3985⟩,⟨Z1032,(R Z1979 u55 55),Z3462,Z4142⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1094 18),(R (R Z2058 u112 112) u120 120),Z3543⟩,⟨Z518,(R u82 Z1316 82),Z2258,Z3773⟩,⟨Z671,(R u62 Z1509 62),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R u62 (R u60 Z2977 60) 62),Z4036⟩⟩,⟨⟨Z262,(R u7 Z1137 7),Z2096,Z3595⟩,⟨(R (R Z560 u67 67) u73 73),Z1355,Z2362,Z3828⟩,⟨Z718,(R u63 Z1573 63),Z2700,Z3941⟩,⟨Z950,Z1880,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u7 Z320 7),(R Z1203 u32 32),(R u98 Z2158 98),Z3654⟩,⟨Z605,(R u60 Z1404 60),(R u48 Z2453 48),Z3863⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u62 Z2762 62),Z3965⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z3337,Z4114⟩⟩,⟨⟨(R u1 Z420 1),Z1260,(R (R Z2219 u111 111) u123 123),Z3722⟩,⟨Z630,Z1455,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z808,Z1769,Z2912,Z4002⟩,⟨(R Z1048 u5 5),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3489,Z4148⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1108 82),Z2064,Z3559⟩,⟨Z524,(R u82 Z1325 82),Z2287,Z3787⟩,⟨(R Z694 u46 46),(R Z1521 u32 32),(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z917,(R u98 Z1837 98),(R (R Z3013 u124 124) u126 126),Z4042⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1176 u71 71) u95 95),(R (R Z2115 u73 73) u97 97),Z3603⟩,⟨Z571,(R Z1367 u59 59),(R (R Z2379 u112 112) u126 126),Z3833⟩,⟨Z722,(R u128 (R u96 Z1647 96) 128),(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1887 69),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4083⟩⟩,⟨⟨Z391,(R u96 Z1216 96),Z2170,Z3675⟩,⟨Z612,(R u96 Z1421 96),(R (R u48 Z2460 48) u64 64),Z3874⟩,⟨Z777,(R u98 Z1740 98),(R (R Z2800 u120 120) u126 126),Z3971⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z3376,Z4119⟩⟩,⟨⟨(R u1 Z426 1),Z1274,(R u48 Z2224 48),Z3738⟩,⟨(R Z639 u5 5),(R Z1471 u61 61),(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨(R u96 Z815 96),Z1780,(R (R Z2935 u59 59) u61 61),Z4017⟩,⟨(R u69 Z1057 69),(R u48 Z2013 48),Z3496,(R u69 Z1057 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z1065 69),(R u56 Z2021 56),Z3510⟩,⟨Z498,Z1288,(R u60 (R u48 Z2235 48) 60),Z3759⟩,⟨(R u69 Z653 69),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R (R Z2960 u123 123) u125 125),Z4024⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1120 82),Z2076,Z3577⟩,⟨Z531,Z1337,Z2309,Z3805⟩,⟨Z705,(R u96 Z1540 96),(R u60 Z2656 60),Z3930⟩,⟨Z935,Z1850,(R u60 Z3091 60),Z4051⟩⟩,⟨⟨(R Z299 u66 66),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2137 34),Z3632⟩,⟨Z593,(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3841⟩,⟨Z727,(R u96 (R Z1653 u95 95) 96),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u18 Z972 18),(R u69 Z1898 69),Z3323,Z4103⟩⟩,⟨⟨(R Z401 u71 71),Z1236,(R Z2195 u59 59),Z3697⟩,⟨Z617,(R u96 Z1437 96),Z2512,Z3880⟩,⟨Z788,Z1752,(R u56 Z2875 56),Z3978⟩,⟨Z1021,(R u7 Z1962 7),Z3456,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u56 (R u48 Z2031 48) 56),Z3525⟩,⟨Z513,(R u18 Z1299 18),(R u60 (R u48 Z2242 48) 60),Z3763⟩,⟨Z660,Z1506,Z2623,Z3912⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z2965,Z4029⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1130,Z2089,Z3589⟩,⟨Z548,Z1344,(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z715,(R u63 Z1569 63),(R (R Z2694 u120 120) u124 124),Z3935⟩,⟨Z940,Z1866,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4057⟩⟩,⟨⟨(R u7 Z310 7),(R u56 Z1192 56),(R u98 Z2152 98),Z3641⟩,⟨Z600,(R u60 Z1398 60),(R u63 Z2399 63),Z3860⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R u62 (R u56 Z2755 56) 62),Z3961⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z3328,Z4108⟩⟩,⟨⟨Z405,Z1248,Z2205,Z3718⟩,⟨Z624,Z1449,(R (R Z2538 u81 81) u97 97),Z3884⟩,⟨Z804,Z1765,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3993⟩,⟨Z1038,Z1985,Z3465,Z4143⟩⟩⟩,⟨⟨⟨Z158,Z1100,(R (R Z2061 u112 112) u120 120),Z3546⟩,⟨Z519,(R u82 Z1319 82),(R (R Z2270 u112 112) u124 124),Z3774⟩,⟨Z674,(R u62 Z1510 62),(R (R Z2642 u119 119) u123 123),Z3919⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R u62 (R u60 Z2978 60) 62),Z4038⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u7 Z1141 7),Z2102,Z3596⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1363 u59 59),Z2364,Z3829⟩,⟨Z719,(R Z1574 u32 32),Z2706,Z3943⟩,⟨Z952,Z1881,(R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨(R u7 (R Z323 u5 5) 7),(R u96 Z1210 96),(R u98 Z2160 98),Z3661⟩,⟨Z606,(R u60 Z1410 60),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3866⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1735 98),(R u62 (R u56 Z2767 56) 62),Z3967⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z3339,Z4116⟩⟩,⟨⟨(R u1 Z421 1),Z1262,(R (R Z2221 u111 111) u123 123),Z3733⟩,⟨Z631,Z1464,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R u96 Z809 96),Z1770,Z2920,Z4005⟩,⟨Z1051,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3491,Z4153⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1109 82),Z2065,Z3560⟩,⟨Z525,(R u82 Z1328 82),(R (R Z2297 u46 46) u61 61),Z3789⟩,⟨(R Z695 u46 46),(R u96 Z1527 96),Z2647,Z3924⟩,⟨Z922,(R u98 Z1838 98),(R (R Z3017 u124 124) u126 126),Z4043⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1177 u95 95) u119 119),Z2117,Z3609⟩,⟨Z587,Z1369,(R (R Z2381 u112 112) u126 126),Z3835⟩,⟨Z723,(R u128 (R u96 Z1648 96) 128),(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1888 69),Z3317,Z4088⟩⟩,⟨⟨Z395,(R u96 Z1222 96),Z2174,Z3680⟩,⟨Z613,Z1423,(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3875⟩,⟨Z778,(R u98 Z1742 98),(R (R Z2801 u120 120) u126 126),Z3973⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z3385,Z4121⟩⟩,⟨⟨Z460,(R (R Z1282 u73 73) u81 81),(R u48 Z2228 48),Z3739⟩,⟨(R u69 Z646 69),(R Z1473 u61 61),(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨(R u96 Z817 96),Z1789,(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨Z1058,(R u56 Z2014 56),Z3498,Z1058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
