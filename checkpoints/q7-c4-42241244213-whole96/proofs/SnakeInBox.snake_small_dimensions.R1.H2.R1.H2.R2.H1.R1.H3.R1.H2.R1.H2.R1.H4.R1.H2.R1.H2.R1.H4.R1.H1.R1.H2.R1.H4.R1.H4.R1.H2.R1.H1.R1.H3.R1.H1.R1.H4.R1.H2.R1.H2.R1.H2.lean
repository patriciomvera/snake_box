import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087522846) (lf 90119) (lf 90119)) (lf 819750800968704162) (lf 7047028807) (lf 1657384043480219696)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 97318524510375) (lf 5436465169) (lf 3408159)) (node (lf 119309428007049) (lf 1499191) (lf 119311441666201) (lf 3359055)) (node (lf 2080595991) (lf 12685107373) (lf 1876069) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 50033081294923) (lf 2007157)) (node (node (lf 99516339626131) (lf 16241942642) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 63228026216531) (lf 3309867)) (node (lf 50029859659787) (lf 101717107859607) (lf 120960977551514) (lf 3318163)) (node (lf 2214830105) (lf 1548465) (lf 128108608643271) (lf 13087408144))) (node (node (node (lf 112161729937549) (lf 16241680498) (lf 112161729937549) (lf 112161729937549)) (lf 129205167038635) (lf 1053962173263995074) (lf 7852499005)) (node (node (lf 47830836371475) (lf 126458467762266) (lf 47830836371475) (lf 47830836371475)) (lf 100617462112403) (lf 8929206032956583854226) (lf 3522871)) (node (lf 981871590655615122) (lf 101717107974297) (lf 121510733455517) (lf 3359083)) (node (lf 417827) (lf 696393) (lf 1049465172316979368) (lf 10201096216))) (node (node (node (lf 97316510998665) (lf 113261912113206) (lf 97316510998665) (lf 97316510998665)) (lf 12684992683) (lf 44535523139655) (lf 3350935)) (node (lf 963857191877664914) (lf 3557187605) (lf 9003002018649834406036) (lf 3547567)) (node (lf 121508719730843) (lf 103916399648939) (lf 6241787937) (lf 3506547)) (node (lf 1876149) (lf 56629748359175) (lf 1941613) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 10604027934) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 12101532530700077023240) (lf 63228563054643)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 11812593830) (lf 663569) (lf 3178789)) (node (lf 7969822186296669536392) (lf 34638441930791) (lf 1794139) (lf 3277139)) (node (lf 87971601793174) (lf 12685058205) (lf 958565) (lf 3441023))) (node (node (node (lf 109962438312073) (lf 14362001443) (lf 109962438312073) (lf 109962438312073)) (lf 15637749897) (lf 58829979639883) (lf 958517)) (node (node (lf 954862087250813074) (lf 15369617486) (lf 954862087250813074) (lf 954862087250813074)) (lf 797232803100295312) (lf 102158438020455122562727954) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 101167352135830) (lf 6241869909) (lf 3473761)) (node (lf 10805829789) (lf 1450145) (lf 127558852821158) (lf 9664503824))) (node (node (node (lf 3154370577) (lf 13087653934) (lf 3154370577) (lf 3154370577)) (lf 1053944578930204834) (lf 5436448781) (lf 208914994659388)) (node (node (lf 47832447049751) (lf 15436914790) (lf 47832447049751) (lf 47832447049751)) (lf 133602810945683) (lf 6241820693) (lf 3326265)) (node (lf 33537319477275) (lf 12416524441) (lf 121510666272924) (lf 3506539)) (node (lf 1466531) (lf 1745091) (lf 59930565173291) (lf 119856968712216))) (node (node (node (lf 792721505079361672) (lf 15369420854) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879686285) (lf 12322848423588720623686) (lf 3547567)) (node (lf 31338296188951) (lf 7852236853) (lf 1540282755446358038) (lf 3260741)) (node (lf 121506572181645) (lf 103366643826858) (lf 1585318752055590944) (lf 3424633)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 893005) (lf 119857237147676)))) (node (node (node (node (lf 188423) (lf 133051511095326) (lf 188423) (lf 188423)) (lf 3825606697) (lf 13490512009) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 941365585509941392) (lf 3309861)) (node (lf 32437673631771) (lf 34638307581975) (lf 12765570287955624935450) (lf 3424599)) (node (lf 10671571094) (lf 4228341807) (lf 2007269) (lf 83572547584016))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 99739700883462732043010058) (lf 134705476960436)) (node (node (lf 17044108140563) (lf 119861129461846) (lf 17044108140563) (lf 17044108140563)) (lf 63225878454323) (lf 120410819158163) (lf 3162419)) (node (lf 102814874558611) (lf 3825655861) (lf 6241869909) (lf 3162467)) (node (lf 88521223381137) (lf 614467) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 5301854219) (lf 11677769774) (lf 5301854219) (lf 5301854219)) (lf 4094009387) (lf 15906480331) (lf 3162371)) (node (node (lf 100615985504407) (lf 16242221170) (lf 100615985504407) (lf 100615985504407)) (lf 133603213598867) (lf 16443416787) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 778319) (lf 3408241)) (node (lf 1384611) (lf 1745101) (lf 1630361895557480490) (lf 128653061865496))) (node (node (node (lf 936845490254913672) (lf 12482797626) (lf 936845490254913672) (lf 936845490254913672)) (lf 15906218125) (lf 13960339658) (lf 3244303)) (node (lf 10330428900450345582600) (lf 12148170901) (lf 119311441649815) (lf 3211591)) (node (lf 8117414157133615939732) (lf 1548349) (lf 63229100089443) (lf 3539321)) (node (lf 56628540137479) (lf 127007486189767) (lf 7315726417) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 15638143177) (lf 134156727763122)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 63227757764691) (lf 3309863)) (node (lf 50031738724379) (lf 11437260579666835849238) (lf 120410684874907) (lf 3391835)) (node (lf 18144022437905) (lf 4228243487) (lf 1612345848116297798) (lf 10939924496))) (node (node (node (lf 9887797112474236461066) (lf 15436374118) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 25233883192)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 3408183)) (node (lf 120407194820755) (lf 3825639449) (lf 6241820701) (lf 3408231)) (node (lf 725166411895472272) (lf 1663171) (lf 7047274537) (lf 10939990040))) (node (node (node (lf 9961593097067841011718) (lf 133052584837166) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7315365933) (lf 14027432077) (lf 3260675)) (node (lf 118208171532435) (lf 8929061901273685835922) (lf 14564368533) (lf 3277117)) (node (lf 86322065875085) (lf 11584834534455804051482) (lf 6376087583) (lf 3506545)) (node (lf 1482921) (lf 1630279) (lf 129758144512202) (lf 10940022812))) (node (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 34637904994343) (lf 5436465229) (lf 3244315)) (node (lf 119309428007063) (lf 12685058197) (lf 118761685926038) (lf 3162443)) (node (lf 1302559) (lf 4094074909) (lf 133606435250403) (lf 3391869)) (node (lf 100617059377319) (lf 1035941177416278210) (lf 202317388120144) (lf 95668115193886))))) (node (node (node (node (node (lf 286727) (lf 113260301500446) (lf 286727) (lf 286727)) (lf 8486322024707362447522) (lf 7047094345) (lf 1990771)) (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 96768768688294) (lf 663629) (lf 3440927)) (node (lf 6789122479188201341064) (lf 34638441930803) (lf 119311374647496) (lf 3457359)) (node (lf 86441664369572614550798358) (lf 12685107357) (lf 827491) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 1597603) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 58829174317131) (lf 958579)) (node (node (lf 99516339658901) (lf 117661569302606) (lf 99516339658901) (lf 99516339658901)) (lf 11879702673) (lf 50033618214931) (lf 3326251)) (node (lf 50031738740763) (lf 100617327796375) (lf 990912328639266970) (lf 3375457)) (node (lf 2214830097) (lf 1548449) (lf 128108608413863) (lf 113259361976336))) (node (node (node (lf 112161730035853) (lf 100067235512366) (lf 112161730035853) (lf 112161730035853)) (lf 129205167055019) (lf 1679437) (lf 7315628093)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 133602945179827) (lf 6241820755) (lf 3211577)) (node (lf 981886983818403986) (lf 12416639145) (lf 121510733389981) (lf 3391851)) (node (lf 811043) (lf 11953940565911115726914) (lf 128108407095464) (lf 13087473688))) (node (node (node (lf 114910844559501) (lf 117659958689846) (lf 114910844559501) (lf 114910844559501)) (lf 11611234445) (lf 5436465227) (lf 3449251)) (node (lf 963870386017198226) (lf 7852171315) (lf 1761367) (lf 3178821)) (node (lf 103914654638229) (lf 103916399583387) (lf 193520355475536) (lf 3252619)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 893035) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 15369224222) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 14027399367) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 11745444006) (lf 114912858316945) (lf 3195173)) (node (lf 7969822190145161576584) (lf 34638441930775) (lf 51133398278171) (lf 3342675)) (node (lf 87971601793174) (lf 12684992669) (lf 1876195) (lf 3473791))) (node (node (node (lf 221195) (lf 14362632278) (lf 221195) (lf 221195)) (lf 1400875) (lf 50033081278475) (lf 134706483601589)) (node (node (lf 954862087519248530) (lf 126457662455886) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 120410953392339) (lf 3522863)) (node (lf 87421711769747) (lf 101167352037526) (lf 6241869901) (lf 3490145)) (node (lf 88521357598865) (lf 103366442483872) (lf 1044962122311188646) (lf 15369109520))) (node (node (node (lf 5301854225) (lf 113261375242286) (lf 5301854225) (lf 5301854225)) (lf 1053944579064422562) (lf 100344827939109294114947084) (lf 208914457788476)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 102816619585683) (lf 7852433429) (lf 3359035)) (node (lf 51129505521691) (lf 833265998702641304) (lf 121510263619740) (lf 3539307)) (node (lf 1859747) (lf 1679561) (lf 1630362445917470794) (lf 10201374744))) (node (node (node (lf 936836693155217544) (lf 126456051843126) (lf 936836693155217544) (lf 936836693155217544)) (lf 15906250925) (lf 114912858300615) (lf 3383707)) (node (lf 10330320810210796666888) (lf 7852171285) (lf 1540282755446259734) (lf 3293509)) (node (lf 121508719730829) (lf 103366643826842) (lf 193520355377184) (lf 3449251)) (node (lf 30239724199943) (lf 98531217785703672605851654) (lf 892973) (lf 10469810204)))) (node (node (node (node (lf 319495) (lf 11677319203) (lf 319495) (lf 319495)) (lf 7046832169) (lf 14564335817) (lf 133605898215603)) (node (node (lf 14161436819) (lf 1597541) (lf 14161436819) (lf 14161436819)) (lf 3288719377) (lf 114912656949392) (lf 3326245)) (node (lf 50029859676187) (lf 11437260579666835947558) (lf 12765570287405265141786) (lf 3473751)) (node (lf 1318945) (lf 4228341791) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 1335397) (lf 5033385995) (lf 5033385995)) (lf 58827831894059) (lf 99740291179273090748661770) (lf 7852597305)) (node (node (lf 30238247673875) (lf 14362124374) (lf 30238247673875) (lf 30238247673875)) (lf 32439284424723) (lf 133604958691475) (lf 3277107)) (node (lf 120407060603027) (lf 31339772715033) (lf 6241869901) (lf 3309923)) (node (lf 10805813401) (lf 680003) (lf 860263) (lf 85772107743256))) (node (node (node (lf 3154370567) (lf 15369355310) (lf 3154370567) (lf 3154370567)) (lf 7315234859) (lf 13758980237) (lf 3187075)) (node (node (lf 118208171548823) (lf 128658296356966) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 14295916693) (lf 3506491)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 778271) (lf 3441009)) (node (lf 1417379) (lf 1876173) (lf 130307900334283) (lf 133051108442136))) (node (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 13960339654) (lf 3375385)) (node (lf 84122774184073) (lf 16443154611) (lf 118211661586583) (lf 3260743)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 7315726385) (lf 133051376877596)))) (node (node (node (node (lf 13745036271623) (lf 12482723875) (lf 13745036271623) (lf 13745036271623)) (lf 11342766217) (lf 14564270217) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 15704342595) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 63228026200147) (lf 3326247)) (node (lf 32437673615379) (lf 11437260579116744491030) (lf 120960977617098) (lf 3440987)) (node (lf 2214846489) (lf 11732412989545260630046) (lf 1612345848116297766) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 15704342563) (lf 95118293082253) (lf 95118293082253)) (lf 90068884532266470469812234) (lf 129207314800843) (lf 25233784888)) (node (node (lf 30238247673863) (lf 133055269191766) (lf 30238247673863) (lf 30238247673863)) (lf 92487031301390908245950482) (lf 133605361344659) (lf 3424567)) (node (lf 120409073901723) (lf 3825541145) (lf 761933) (lf 3424615)) (node (lf 1335331) (lf 1728707) (lf 860233) (lf 95667712540696))) (node (node (node (lf 9961593105863934033926) (lf 102266795671606) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 7315234829) (lf 15906611405) (lf 3285391)) (node (lf 118209782145171) (lf 1482805) (lf 16443482325) (lf 3309885)) (node (lf 103914386186389) (lf 11584834534455803985946) (lf 6376054863) (lf 3359091)) (node (lf 1876137) (lf 47834058006599) (lf 129758144512170) (lf 95667980976156))) (node (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 5436465225) (lf 3490077)) (node (lf 119307817394325) (lf 16443220149) (lf 118761685827734) (lf 3244363)) (node (lf 18144022454295) (lf 4094009373) (lf 8634112179769926238370) (lf 3416479)) (node (lf 127005338443943) (lf 1035945575462789314) (lf 202317388120112) (lf 100066161770526))))) (node (node (node (node (node (lf 548871) (lf 117658348077086) (lf 548871) (lf 548871)) (lf 1035923583082487970) (lf 5436416009) (lf 64329148555347)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 96768768688294) (lf 663625) (lf 3490079)) (node (lf 7969714099905612644488) (lf 31339772796967) (lf 119311374549144) (lf 3490127)) (node (lf 88521357615255) (lf 103916399665309) (lf 860261) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 13825064995) (lf 110512261243017) (lf 110512261243017)) (lf 12416524425) (lf 58829979623499) (lf 7852679221)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 102157552558725185994768402) (lf 3457325)) (node (lf 50031738707987) (lf 828762948696850582) (lf 120410617757850) (lf 3408225)) (node (lf 2214797329) (lf 1515697) (lf 127008828350631) (lf 117657408552976))) (node (node (node (lf 5301739531) (lf 102266258800686) (lf 5301739531) (lf 5301739531)) (lf 837765199746654370) (lf 5436448843) (lf 208914994790492)) (node (node (lf 30238650327047) (lf 133055537627226) (lf 30238650327047) (lf 30238650327047)) (lf 102816485367955) (lf 7852433491) (lf 3277113)) (node (lf 981886983952621714) (lf 12416639129) (lf 121510666338508) (lf 3441003)) (node (lf 1368227) (lf 1646787) (lf 1925227) (lf 113259898847256))) (node (node (node (lf 114910844559497) (lf 119858981978166) (lf 114910844559497) (lf 114910844559497)) (lf 15906218155) (lf 5436465223) (lf 3482023)) (node (lf 963870386419851410) (lf 4094107701) (lf 47834326425623) (lf 3195205)) (node (lf 103914654638221) (lf 102816351084699) (lf 1585318752055590944) (lf 3375481)) (node (lf 1368103) (lf 47834057990151) (lf 7315742797) (lf 113260167282716)))) (node (node (node (node (lf 13020446866) (lf 126454441230366) (lf 13020446866) (lf 13020446866)) (lf 3825541159) (lf 14564270279) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 14630469699) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 114912858284177) (lf 3227941)) (node (lf 7969822190145161560200) (lf 31339772698647) (lf 12765570287955625001034) (lf 3359063)) (node (lf 10738720922) (lf 851282596235411612) (lf 1908965) (lf 3506559))) (node (node (node (lf 352267) (lf 14630469667) (lf 352267) (lf 352267)) (lf 32438747504683) (lf 58829174300683) (lf 134706416615636)) (node (node (lf 954862087519273109) (lf 128656685744206) (lf 954862087519273109) (lf 954862087519273109)) (lf 32439284441139) (lf 133605092925651) (lf 3211569)) (node (lf 102815008792731) (lf 100617260679318) (lf 761947) (lf 3514795)) (node (lf 10805829785) (lf 1597507) (lf 127558852591782) (lf 126453501706256))) (node (node (node (lf 5301985297) (lf 117659421818926) (lf 5301985297) (lf 5301985297)) (lf 1417261) (lf 14027432139) (lf 778303)) (node (node (lf 100615582834835) (lf 15705350250) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 14564368595) (lf 3391803)) (node (lf 33537051025429) (lf 1531963) (lf 778331) (lf 3285391)) (node (lf 434221) (lf 1745097) (lf 1630362445917470762) (lf 15369175064))) (node (node (node (lf 936845489248239752) (lf 128655075131446) (lf 936845489248239752) (lf 936845489248239752)) (lf 12684992653) (lf 114363102478534) (lf 3326221)) (node (lf 10330428900450345598996) (lf 12416622771) (lf 12617996332616565440534) (lf 3342661)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 193520221159456) (lf 3473785)) (node (lf 56628540203047) (lf 98531217821732469624815622) (lf 130307900154029) (lf 15369207836)))) (node (node (node (node (lf 581639) (lf 11678277678) (lf 581639) (lf 581639)) (lf 7046897705) (lf 15638077641) (lf 134156727894226)) (node (node (lf 7748434236364146507923) (lf 1876163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288702993) (lf 1728595) (lf 3162407)) (node (lf 50029725442067) (lf 11437260579666835947542) (lf 121510733439131) (lf 3490135)) (node (lf 18144022470681) (lf 4228309039) (lf 57731273482311) (lf 86871082516496))) (node (node (node (lf 5033517067) (lf 1876131) (lf 5033517067) (lf 5033517067)) (lf 58827831861259) (lf 120410416455883) (lf 25233883240)) (node (node (lf 17044108140551) (lf 15369683030) (lf 17044108140551) (lf 17044108140551)) (lf 63225878470707) (lf 133605361377491) (lf 3309875)) (node (lf 120409073885339) (lf 3825655849) (lf 6241869853) (lf 3342691)) (node (lf 10805813393) (lf 811075) (lf 7047274569) (lf 86871619387416))) (node (node (node (lf 5301854215) (lf 126455514972206) (lf 5301854215) (lf 5301854215)) (lf 4094042157) (lf 14832771277) (lf 3195139)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 8929043885775664726162) (lf 14832836821) (lf 3522875)) (node (lf 85837127663781805736230924) (lf 32439015923739) (lf 6376087639) (lf 3457393)) (node (lf 1482915) (lf 1876181) (lf 130307900137643) (lf 86871887822876))) (node (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 26941189349415) (lf 13893189830) (lf 3490073)) (node (lf 101715094462613) (lf 12685090997) (lf 118761685926086) (lf 3342663)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 7315529777) (lf 10603487262)))) (node (node (node (node (lf 22541666230281) (lf 12483584058) (lf 22541666230281) (lf 22541666230281)) (lf 15637749927) (lf 15638012041) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 15705071722) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 50033483997203) (lf 3162411)) (node (lf 50029859659795) (lf 101717107957927) (lf 990912328639266970) (lf 3490139)) (node (lf 2214846481) (lf 1548473) (lf 1612345848116068390) (lf 100065222246416))) (node (node (node (lf 112710479126669) (lf 15704809578) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 981897982156300482) (lf 7852630109)) (node (node (lf 47832447000599) (lf 14630559834) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 8043744303020015894674) (lf 3473719)) (node (lf 120409073868947) (lf 11511025036863824265240) (lf 6241755165) (lf 3457383)) (node (lf 319523) (lf 1859779) (lf 860201) (lf 100065759117336))) (node (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651596) (lf 15906480269) (lf 3293443)) (node (lf 118209782210711) (lf 3825639475) (lf 14832803989) (lf 3326271)) (node (lf 103914386186381) (lf 11584825526706189451290) (lf 6376054815) (lf 3391859)) (node (lf 1482925) (lf 56630151028807) (lf 129758144315562) (lf 100066027552796))) (node (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 3154468903) (lf 663631) (lf 3522845)) (node (lf 101715094446217) (lf 16443154581) (lf 118211594469526) (lf 3342667)) (node (lf 2214846491) (lf 11658617006051033448476) (lf 8929260084949279064226) (lf 3441021)) (node (lf 127005875314855) (lf 1646665) (lf 202317387923504) (lf 102265185058846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1035927981128999074) (lf 7047028745) (lf 64329148424243)) (node (node (lf 14161191059) (lf 13826023502) (lf 14161191059) (lf 14161191059)) (lf 11812593834) (lf 5436416017) (lf 3522847)) (node (lf 7969822190145161576596) (lf 31339772796951) (lf 119311240331416) (lf 3162451)) (node (lf 87971601793174) (lf 103916399599773) (lf 893029) (lf 3408255))) (node (node (node (lf 109962438246537) (lf 13825761358) (lf 109962438246537) (lf 109962438246537)) (lf 15637881001) (lf 58829040082955) (lf 958549)) (node (node (lf 117110136316053) (lf 13825253454) (lf 117110136316053) (lf 117110136316053)) (lf 11879653521) (lf 102158438002440724053245970) (lf 3440943)) (node (lf 85231410240267290920763402) (lf 101167352135846) (lf 1810525) (lf 3440993)) (node (lf 88521357631633) (lf 1515681) (lf 127558852821190) (lf 119856431841296))) (node (node (node (lf 5301739527) (lf 11677491246) (lf 5301739527) (lf 5301739527)) (lf 1053937981860438178) (lf 6241787981) (lf 208914994790460)) (node (node (lf 47830836371463) (lf 15435874405) (lf 47830836371463) (lf 47830836371463)) (lf 133603213615283) (lf 7852499029) (lf 3309881)) (node (lf 1286173) (lf 12416622745) (lf 121510666338460) (lf 3457387)) (node (lf 1400995) (lf 1679555) (lf 59930565173323) (lf 117657945423896))) (node (node (node (lf 114910844690577) (lf 12214640694) (lf 114910844690577) (lf 114910844690577)) (lf 12685025453) (lf 5302214727) (lf 3514795)) (node (lf 1253401) (lf 7852204085) (lf 1540282755446358086) (lf 3227973)) (node (lf 103914386137229) (lf 846779546229620890) (lf 193520355475488) (lf 3408249)) (node (lf 30239724216359) (lf 56630687883271) (lf 7315742765) (lf 117658213859356)))) (node (node (node (node (lf 73735) (lf 128653464518686) (lf 73735) (lf 73735)) (lf 7046766631) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 14631329882) (lf 12013756563) (lf 12013756563)) (lf 3288719405) (lf 114912791199944) (lf 3260709)) (node (lf 1269787) (lf 30239992635415) (lf 12765570287955625000986) (lf 3408215)) (node (lf 10738720918) (lf 4228341815) (lf 1941733) (lf 3539327))) (node (node (node (lf 614411) (lf 14631067738) (lf 614411) (lf 614411)) (lf 58827831877675) (lf 58829979607051) (lf 134706416615604)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 63225610018867) (lf 133605361361107) (lf 3326257)) (node (lf 120407194837147) (lf 1515577) (lf 6241869853) (lf 3539297)) (node (lf 10805829777) (lf 581699) (lf 127008761233574) (lf 128652524994576))) (node (node (node (lf 3154370571) (lf 119858445107246) (lf 3154370571) (lf 3154370571)) (lf 3288703019) (lf 14832738507) (lf 25636356158)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 14832804051) (lf 3440955)) (node (lf 51131384569883) (lf 34638710399003) (lf 778327) (lf 3375473)) (node (lf 10773348927599370633250) (lf 1876169) (lf 1630362445917274154) (lf 126454038577176))) (node (node (node (lf 936845490254913676) (lf 133053121708086) (lf 936845490254913676) (lf 936845490254913676)) (lf 15906349229) (lf 114363102478534) (lf 3211535)) (node (lf 10330428900450345598984) (lf 12685058227) (lf 119311441748167) (lf 3162439)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 1859683) (lf 3506553)) (node (lf 56628003266567) (lf 118211393167559) (lf 130307430383788) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 14027399305) (lf 134156727894194)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 3288670225) (lf 50033618231379) (lf 3211559)) (node (lf 50029725442059) (lf 11437233557518980268054) (lf 121510733373595) (lf 3359067)) (node (lf 2214846493) (lf 4228309023) (lf 57731273252903) (lf 9663963152))) (node (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 90067113590792198824411146) (lf 129206509478091) (lf 206715971502136)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 63225610002451) (lf 120410953375891) (lf 3359031)) (node (lf 102815008776339) (lf 3825655833) (lf 761941) (lf 3359079)) (node (lf 10805780625) (lf 1630403) (lf 7047274569) (lf 10200834072))) (node (node (node (lf 5301985311) (lf 128654538260526) (lf 5301985311) (lf 5301985311)) (lf 7315267629) (lf 15906513101) (lf 3227907)) (node (node (lf 100615985488019) (lf 133056611369066) (lf 100615985488019) (lf 100615985488019)) (lf 8929061900174174208146) (lf 16443449557) (lf 3244349)) (node (lf 121506840682651) (lf 11584834534455804051498) (lf 6376087631) (lf 3482023)) (node (lf 1417385) (lf 1026937276964864194) (lf 129207851638955) (lf 10469269532))) (node (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1712209) (lf 3522841)) (node (lf 101715094462601) (lf 16443187381) (lf 972895731106496662) (lf 3424585)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 106994141370980030466244642) (lf 3375485)) (node (lf 88859811120682653817520134) (lf 963883583378350274) (lf 7047094321) (lf 10940039198)))) (node (node (node (node (lf 40133852274697) (lf 1597475) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 1663051) (lf 133605831098546)) (node (node (lf 117108257235091) (lf 16241279043) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 63227623530515) (lf 3244331)) (node (lf 32437673615371) (lf 101717107957911) (lf 120960977617050) (lf 3539291)) (node (lf 18143888220177) (lf 12685025441) (lf 1612345298024710182) (lf 102264245534736))) (node (node (node (lf 112711552966797) (lf 16241279011) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 1053955576194228418) (lf 7852630077)) (node (node (lf 30238650327059) (lf 15369715802) (lf 30238650327059) (lf 30238650327059)) (lf 102816619602099) (lf 8929188018558074372242) (lf 3506487)) (node (lf 837756402579759250) (lf 12416639157) (lf 761885) (lf 3506535)) (node (lf 352291) (lf 630857) (lf 7047028777) (lf 102264782405656))) (node (node (node (lf 26939175837705) (lf 13087719478) (lf 26939175837705) (lf 26939175837705)) (lf 11879686315) (lf 1695823) (lf 3326211)) (node (lf 819742003801809042) (lf 4094074931) (lf 16443416725) (lf 3350935)) (node (lf 121506572230797) (lf 11584834533905444192282) (lf 6375989279) (lf 3424627)) (node (lf 1876141) (lf 56630687899719) (lf 129207784521898) (lf 102265050841116))) (node (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 11142112670088899674150) (lf 5436465169) (lf 3359007)) (node (lf 119309428007061) (lf 9002857885867424759956) (lf 119311441764505) (lf 3457357)) (node (lf 2214846487) (lf 12685107381) (lf 8929278099347788546210) (lf 3473789)) (node (lf 127005875364007) (lf 5436416071) (lf 202317119488048) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a246cc4b509e9 0x237623e88db8aa2 0x237e1d783b50b31 0x23860de81c30b35) (w 0x11c2471c41307ad 0x102c23848e588ee 0x1243d648e788ea 0x23ae3c2873691d3)) (q (w 0x11c233fc7850cfd 0x1dac3b448ed8916 0x1da43b5875291df 0x141a479c5ff11e3) (w 0x15e42d348f58826 0x23e628083d691ef 0x1da447dc76b0e4d 0x18e447fc56b11fb))) (q (q (w 0x240e2d986349203 0x2416460812310fd 0x193a483c67f0e45 0x1d92484c66b0f06) (w 0x1e14391490b8f0a 0x1c8c3c28782921b 0x24462b5890f8c9e 0x1664489c8eb0ec9)) (q (w 0x1b2a48ac5b31206 0x12243d646cb8f0a 0x24662448794922f 0x73c37587210d21) (w 0x24243b2491b8786 0x1cf248fc639123b 0x248e2cf89218cca 0x1ada492c91d1205)))) (q (q (q (w 0x10ec28d49279216 0x247648e86369253 0x11d2495c3d908e9 0x8742e1492d89e6) (w 0x24c625a851a925f 0x11cc499c44d11c5 0x11ca49bc4f5126b 0x1e143a74939889a)) (q (w 0x17fc49ec7831277 0x11d249fc5b30c9e 0x12341eb4937926e 0xb3c19449418916) (w 0x199c3b74943819a 0x1a1e3348686928b 0x9fa4a3c2430515 0x23cc481494983da))) (q (q (w 0x252e166832891e7 0xda24a6c47708e5 0x1e34327494f859a 0x254e342866712a3) (w 0x11ca4aac54f0c9d 0x2240c6495787b2 0x25524adc18f12b3 0x18e43b2866b0f06)) (q (w 0xb4409b836a92ab 0x1fe412187fc92bb 0x2586246847292bf 0x15aa4b1c0af0651) (w 0x22c24b2c489034a 0x147a4b3c54d0a9e 0x24d423a49698272 0x15342a98806926b))))) (q (q (q (q (w 0x724168800c92d7 0x22c41fa88c092db 0x1ac63b986b092df 0x25c60e782bb0d12) (w 0x18524b9c0dd0321 0x25d625684f909ae 0x168e20785a30b81 0x191a2e0c2f70c61)) (q (w 0x17ea4bbc62906e6 0x13ea4bcc2910b7a 0x1cda4bdc40b0826 0x25fe2fc897d9276) (w 0x16cc31d88f10bf5 0xbb416949818bc6 0x26161d3818e9307 0x1c924c3c1ff0b51))) (q (q (w 0x63a4c4c7790ef6 0x20ac006498b81a6 0x19ac3bb498d9116 0x2646396872a931f) (w 0x1c12381c7570e05 0x198c35d47058e5a 0x265648385689327 0x1ff24cbc555100d)) (q (w 0x4cc0064999871e 0x26763c287169337 0x199c369499f8e46 0x268e3bd86cc9343) (w 0x21e24d0c9a10e39 0x266e439881d1336 0x20be447882f0019 0x266e4cd81350262)))) (q (q (q (w 0x324d2c99d0eed 0x4ac40ec873103a 0x26a633086ec934f 0x193a4d5c3f508d9) (w 0x13fc47c49ad8f12 0x26be33286a891f3 0x21324d8c1ad0319 0x157445149b38a9e)) (q (w 0x2c09f49b59006 0x157c2ad8804936f 0x20d400649b5936a 0x324dcc3d7106b) (w 0xeec28d49bb8272 0x249c18c49bd8772 0x25164a28638937f 0x1c424e0c2ab06b1))) (q (q (w 0x1e1438649c38ed6 0x3924e3c765138b 0x206400649c98112 0x1d5c3c5481990be) (w 0x1aa632786a91397 0x1c52355c6690d55 0x27143914945928a 0x273e3bd8778939b)) (q (w 0x1aca333c6670d09 0x196e34782bd0cb6 0x1a1645a882b03c5 0x1a4a415c6e30785) (w 0x62a330c1cf0cc2 0x274609b86938196 0x274e2c585910c2d 0x6424eac54d105d)))))) (q (q (q (q (q (w 0x72419649d78276 0x4dc41749d9838a 0xeec27e49db8276 0x4dc00649dd876e) (w 0x278612185dc93bf 0x63a4f1c08f0019 0x26242b649e581ba 0x27a62bc85da93cf)) (q (w 0xa224f5c1390315 0x153c2b449ed83fe 0x27c63c2870093df 0x1dec38c49f38e46) (w 0x187a4fbc70f13eb 0xfd423949f98af2 0x27f61f7847293f7 0x13ac2ce89210e25))) (q (q (w 0x28061db83fa93ff 0x280e3fc83931089 0x280c1cc83910ff9 0x265e4cb88049407) (w 0x265c2ae85591161 0x28160ff85ac932f 0x2354503c4a11181 0xedc1de85ae9413)) (q (w 0x28362d9859c9417 0x25f42ff4a0f901a 0x25f640685b3141e 0x283e40a88490019) (w 0x27664ee89d90019 0x209e44388270019 0x28462a785531009 0x203a509c5531019)))) (q (q (q (w 0x285e4088a158ae2 0xbc40554a198aa6 0x28762a9880a9437 0x185250fc5530fed) (w 0x812510c58b0b22 0x1cb43c64205838a 0xdfc15f83689447 0x289e1658328944b)) (q (w 0x11342494a29819a 0x28ae23984750826 0x17ba516c6650ea9 0x124a517c58f08ae) (w 0x1d02518c3cd07a2 0x28d63b28a338f0a 0x17e451bc8f10c75 0xddc119835a9473))) (q (q (w 0x75c0ee834a9477 0x28fe1468288947b 0x1d023afc76b0ebd 0x1e143ad493b9276) (w 0x21940f688c09483 0x291651987769487 0x29043a74a478b96 0x292e3bd86b89493)) (q (w 0x15b23adc98f0eb5 0x1d9431d498f91fa 0x17f449d85ce949b 0x293e36587649277) (w 0x1da432486630ef9 0x294e06c800c94a3 0x295617682f506d5 0xa1a52bc9cf0ecd))))) (q (q (q (q (w 0x4ec0c64a59847a 0x29763b9865094b7 0x297e0e780070d12 0x1d923aec77b0eb9) (w 0x191a530c60d1482 0x106c0134a6386e2 0x194c328800694cb 0x194e2058a008ca3)) (q (w 0x632533c0d70019 0x1d042e64a698352 0x188c30747418cd6 0x11d4329847094d7) (w 0x29b612f82488ca7 0x80a537c4cf0a95 0x4ec28f4203838a 0x15342a888a494e3))) (q (q (w 0x29d629f864894e7 0xd7a53bc3370f69 0x1b5253cc64d056a 0xddc32446698cd2) (w 0x10ec2ec46d58a7e 0x29f619b863894f7 0x29f253fc0d90321 0x2bc0c8498f931e)) (q (w 0x2a0e0f6859e9503 0x15f60e5858b0af9 0x1912542c6cb0eed 0x199435e4a878a7e) (w 0x2a2e21d84749513 0x10ec546c54f1145 0x18ea547c55112ce 0x2a4e2b68a9191fa)))) (q (q (q (w 0x200a54ac5b30c75 0x10ec54bc5510aa6 0x8ac1454a9992d6 0x90c1434a9b83ca) (w 0x2a7e24485fe953b 0x64251bca370bfd 0x154c3da4aa1811a 0x2a962a987fa9547)) (q (w 0x2a32553c9bb0a49 0x12dc2924a8d8aa2 0x2340c54aa9827a 0x342a988009557) (w 0x33c27b4a1f943e 0x1a2227bc00b11f2 0x2ab60e787070ee6 0x147a557c5530ff1))) (q (q (w 0x154c4074ab1827a 0x1d1e3ab87469567 0x99e1308267050d 0x1cf255ac217050d) (w 0x19342cf83131512 0x2ade15a83589513 0x209a3a1c77b0e85 0x6b43e34ab98aa2)) (q (w 0xa9c0344abb866e 0x2afe065800c957b 0xc4a560c66906ad 0x153443c4ac383da) (w 0x2302562c139026e 0xeec2924ac78a9a 0x1dcc3834ac98772 0x16cc54947078dc6))))))) (q (q (q (q (q (q (w 0x1dcc37c4a938912 0xf0c21886e30df3 0x2b3621d85249597 0x192a567c28d0bf9) (w 0x27143a74ad18bc6 0x2b5625a852495a7 0x1cea56bc5e30bf9 0xfd423a4ad98ed6)) (q (w 0x2b7626a83d695b7 0x2b7e22a897b09f2 0x642485c90b0e01 0x17242fd4ae18272) (w 0x1c622e4c27f0b36 0x1dec38747199496 0x28fe51f85fe9497 0x1d3c353873d0b91))) (q (q (w 0x1af433586630cca 0x16cc18c86b70d76 0xa4c0f6864d066e 0x198e523864a8b93) (w 0x16a2332c7470b9d 0xedc23a466b8402 0xca410c82048d4f 0x1ee400646b7865a)) (q (w 0xee435346bb8f86 0x1c52e86e28d4f 0x7c00d86bd8786 0x3b4077809b012e) (w 0xacc52f419f833e 0xbec31847b9855a 0x7460e8800c948f 0x63252ec2cd0659)))) (q (q (q (w 0x189c48d4ae38272 0x293c54a4ae58c52 0x212c2ad884c949f 0x22c408c87e68ab7) (w 0x21342aa884e95cf 0x15ee2c5857a95d3 0x1522575c5511095 0x15aa2a3c54707a2)) (q (w 0x1cb43ac4aed8912 0x2bc625a84f895df 0x147c579c4db0c29 0x10ec2364af5895e) (w 0x210c024879c95ef 0x196e32d81ce95f3 0x18c257dc0db0019 0x2bf630c84f909ae))) (q (q (w 0x147a57fc9070acd 0x60a580c525089e 0x187a581c55d0172 0x16942be4b05859a) (w 0x2c261608328960f 0x159a585c623123d 0x27d43c34b0d921e 0x2c46327850d161f)) (q (w 0xc52589c54d0a5a 0x128415a850f0e32 0x102c2d64719871e 0x10fc28d4b15882a) (w 0x2c6609d836a962f 0xa258dc5e30b95 0x2c7e1128b1d8822 0x2c8627589cd0ad5))))) (q (q (q (q (w 0x2c8e09183930305 0x2c9625184970d79 0x2c9e1c981110305 0x2ca62d988ff0c75) (w 0x13f2595c1a712b5 0x14b42884b2d87ea 0x2ad655a828a965f 0x11c2598c7870c9d)) (q (w 0x267c2b34b33883e 0x1b7c37e4b358a1e 0x2cde00384330cbe 0x1caa0d5c1ab031d) (w 0x2afc0d54aef95de 0x2ce61668616957f 0x2cee2da84850bf1 0x69c59ec12d0319))) (q (q (w 0x2d06097818c967f 0x34c0d54b43834e 0x15ac4f98468968b 0xbdc176861893e7) (w 0x1c4447d8566968f 0x23ee23e85f88e23 0x61a5a4c47b0ad5 0x6b40c34b4b835e)) (q (w 0x2d3e0578186969b 0x2d4639985770b31 0x1c525a9c19b0f75 0x13ac511c64f1446) (w 0x254e4a98b2296ab 0x254a5abc53f1619 0x2d663fc88451406 0x1e1a5adc52d1619)))) (q (q (q (w 0x193c3c3c7790ef6 0x14b45afc64516bb 0x1bb41e14b618c42 0x64c08387ba8ddb) (w 0x13ac1978b6381d2 0x1c9438786390ace 0x19143bc877b0ece 0x188426b84df0a5a)) (q (w 0x1de452584ea96cb 0x14b45b28645015e 0xc442754a4b8c42 0x1e1439f870d0b3e) (w 0xc4639587230e5a 0x210a5b3c7770c8d 0x15bc48a4b69872e 0x66c5ac4b6b960a))) (q (q (w 0x2dac5acc7f90ab2 0x35406e87bb10aa 0x13d427c83d9015e 0x1cf25b5c62109ae) (w 0x16cc2cc864f1396 0x2db6167800c9397 0x212440a8b6b0c32 0x1fe41cb8b6096d7)) (q (w 0x1d9c53e87bb01a6 0x14b432287790ef6 0x188442185e10a9a 0x18ea5b0c4d709f2) (w 0x21542d985991226 0xcdc27e83d916df 0x2dc4278847496e3 0x15bc42184ff0f76)))))) (q (q (q (q (q (w 0x193a5b8cb610c2a 0x272c42a4b738f16 0x1d3c47285f89397 0x16cc2cc87370f0a) (w 0x13d41ec88550bc2 0x2d8430a856f16e2 0x16625b0c84f16d6 0xfec23a497f92fe)) (q (w 0x28e21fdc84916c2 0x210c19b85b308fa 0x2d6251cc7bb0bc2 0x1eec51c82cd01ba) (w 0x2bc26b84ff0c32 0x28e642a84fd09ea 0x24363c1890d0ac5 0x25fe2d9847d12fd))) (q (q (w 0x2d5238ac72d0e29 0x192a5aac0c9072e 0x25fa5acc64f0f0e 0xf8c52586150ade) (w 0x28e442685e10aae 0xfec425884907f2 0x1e3a1fdc855109e 0xd7e327835f0cd2)) (q (w 0x186440a884913c5 0xfec292851b09b6 0x13e4045800c87f7 0x165c272831a9473) (w 0x14344218b65071e 0xb3c04588450c6a 0x25b43b386b90e2e 0x1ddc3bd8785001a)))) (q (q (q (w 0x205429686450ef2 0x188420f85e11092 0x174c30a861f0556 0x2134574884f10aa) (w 0x165e4f1851e89cb 0x135c26d8a3909ca 0x212440a86150c3e 0x1fe21fdc3fb0ba6)) (q (w 0x64c0c644e58316 0x1b0235cc7f90ba7 0xc543c786c18dc2 0x11dc23649e38c9e) (w 0x240a574c3d91497 0x19143bc877b0ece 0x191a5b0c6210a5a 0x192a3c3c64f0f0e))) (q (q (w 0x159c395872d0f02 0x2dae1bb835896cb 0x158a5b8c4711095 0x2dc25bac5f915de) (w 0x6bc0c74b7788fa 0x2dee1b2824496f3 0x170c2d48b6d0401 0xc6a5bec57903ae)) (q (w 0x2df42f74b7f8d82 0x205442983d11092 0xfee1fd85790c3e 0x18c25bec3f909e9) (w 0x2e0630a861f05e6 0x212c23e85b316e9 0x14b42a6885508e2 0xf5c22b84510bc2))))) (q (q (q (q (w 0x2e0e429884907f6 0x210a5c2c205064d 0x2e1e5018397059a 0x11445c1851b109d) (w 0x21241fd83d708b6 0x11f45ba4b8390a6 0x15e45c04b898a5a 0x214c1fd8b831717)) (q (w 0x2e0e4cf856887f7 0x212a5c6c45708e1 0x15342f08b8d1712 0x139a5c4c8550b66) (w 0x11f41f185f915a6 0xcbc0578b6295a7 0x1ca431d84e90ad6 0x1d543ab876d0e26))) (q (q (w 0x212c23884770bf2 0x134c266884d15a6 0x16cc5c483d7095a 0x12542f0884910a6) (w 0x134e2a6885507f6 0x43c0a481710fb5 0x323aac19306e2 0x11441eb84b3102a)) (q (w 0x134c1fd88531092 0x2d8e064818289a7 0x115c2d98ad316e1 0x21341eb854f08a2) (w 0x134c42784b5095e 0x12542f0884910a6 0x193a269c85507f6 0x1dcc371493d927a)))) (q (q (q (w 0x1662371c3c30e62 0x270c2744ad38b66 0xd0c1934b718e4e 0x177c5bd85209713) (w 0xf5c228845b0bda 0xf0a5bdc579095e 0x2ddc2b146e78dce 0x19143bc877b0e4a)) (q (w 0x1de6296854d0c42 0x143c422834f0c9d 0x1e0438b896d0c96 0x1c8c39687850f1a) (w 0x212c23e85630e56 0x185c04984bd1356 0x142424a88490ef2 0x115c29685790a9a))) (q (q (w 0x212442983d708a2 0xd3e26983fb0bc2 0x16c438bc3f70b4d 0xd3c259800c8ef3) (w 0xd3e40a884907f6 0x24be2d3892f0b5d 0x188431a84710ef1 0x115c25a8b7b0c2e)) (q (w 0x15e425783d708a2 0x139c38687850eca 0x213c25a884d0a9e 0x12544248815069e) (w 0x15e449783d907f6 0x2cc21a7c85309a6 0xd6c1fdc6cd0ef6 0x134e23b8b3288af)))))))) (q (q (q (q (q (q (q (w 0x294c0678b530ff1 0x1b364248815001a 0x2d423bdc43708e1 0x2c9432e85b50e42) (w 0x10ac2518011000e 0x1c3446e84e709d6 0x1cb43c2873f0e02 0x153c2b1872b0e46)) (q (w 0x14422dac47d07c6 0x27342b147018246 0xf6449b470d89d6 0x1e243b5873b0b32) (w 0x214c3fc83970c9e 0xbf404a49379092 0x294c006861915fa 0xe3c422896d13be))) (q (q (w 0x26ae4248853102a 0x13d427e80d30a0d 0x1dac39d859907b2 0x24dc4d5864f0f12) (w 0xf5c21b85d90ade 0x1cee1a788531092 0x186457d85c10651 0x141a3c4ca03059a)) (q (w 0x24de27a84fd01aa 0x158c5a284890f35 0x1e2406e84f90a0e 0x1d5c391878b0c9e) (w 0x166439b873d0f0a 0x1cec421893707b2 0x16cc40a854d0a5a 0xf5c21b85d90ade)))) (q (q (q (w 0x1cee1a788531092 0x91430c81dd0c61 0x2c04006813d011e 0x10dc2ee873b109e) (w 0x21241eb834f102a 0x1bac1e1473b90a6 0x166439083dd0dd7 0x18540e7856f0d22)) (q (w 0x188431386290422 0x1d64481863b0bfe 0x1cac396876f0e7e 0x16cc5ba85630bd6) (w 0x10e428d478988fa 0x149c296884f0f17 0x1cec4258aeb0f12 0x21544288813108e))) (q (q (w 0x214c42483d70886 0x26ae2b786148e77 0x7cc1e189a90d35 0xf7c1f38309041a) (w 0x193c2cc859b0c4e 0x1e3439f89030c76 0x158c395872d0ede 0x212c21b847108ee)) (q (w 0x204c423852d0f12 0x21542d9844310a2 0x21241eb884d0aaa 0x1cec4298b810ade) (w 0x212c2ad87888613 0x146c293845508e2 0x1cec184884f0872 0x21544288813108e))))) (q (q (q (q (w 0x214c42483d70886 0x156e47e86348613 0x158a395c1970acd 0x2434327473b8c7a) (w 0x1c1e38383c28f1b 0x211238ec72d0e39 0x8ac087836506be 0x243615585dd0a4a)) (q (w 0x16d24d4c0c90629 0x21522dac52d0bd2 0x242c48149df924a 0x17a45ba490b91ba) (w 0x1c8c4a6856295f7 0x193c1ec87830f0a 0x25fa3c1c52d1396 0x214440988470b6a))) (q (q (w 0x1fe24e5c84d07c6 0xe3c4224afd970e 0x215430189ca96a3 0x210c533818e9397) (w 0x6a459e8845071e 0xf4442488150a92 0x6ac3dd454995fa 0x122407480af0f36)) (q (w 0x1c4c2b1856709d6 0x1cf43c287570e46 0x16cc5b785990e6e 0x21400640e990aa) (w 0x20543c1854909c2 0x212c28483091092 0x18542b785c51396 0x10f42ec44e18c32)))) (q (q (q (w 0x1cde068818e8a93 0x204c42385b51095 0x19222dac5c510a2 0x1df42b38b2f0eaa) (w 0x1cf629687270e36 0x1d563b587691205 0x1c9c39e84d30ac5 0x2d842da87550a5a)) (q (w 0x138431084df09b6 0x213442a83090c06 0x2afc1ec8a2a89c3 0x20543c18afd01d2) (w 0x212c29685051092 0x141642685c51396 0x14121fdc3fb06b1 0x135c30a86190ade))) (q (q (w 0x2152270c30909c2 0x205451c450595a6 0x2bea2dac6191092 0x1cf62d9878908fa) (w 0x2dbc19b8b6d1085 0x13f23aac849102a 0x20543aa83d914a6 0x66c5ad47559092)) (q (w 0x1eec3aa87f915fa 0x18642b785b511f2 0xf4442488530c2a 0x1fe22dac4e10612) (w 0x245442a475596d2 0x13d430f83d90ade 0x16d431084d71472 0x13841848849102a)))))) (q (q (q (q (q (w 0x25fc31e891489c3 0x3a22dac3e30e7a 0x149c4868afd1256 0x16d442589290876) (w 0xd3c4288813108e 0x18542b7861910aa 0x3a6270884f109a 0x107c42583e31215)) (q (w 0x188426d851b1252 0x213c42a830901d2 0x2df2074c84d09c2 0x13542cb45b59252) (w 0x213c074881516fa 0x1864424830909c2 0x26ec501890c8b2f 0x10ec2ee852506ca))) (q (q (w 0xd3c42488150b2e 0x165e30c84e1109e 0x165c26b84db0b69 0x2124270884f01d2) (w 0x10ec55340e98612 0x2054557854d109e 0x3a60748aeb1092 0xc263278b0f0a1d)) (q (w 0x2372270c38306d5 0x170c335459787c6 0x3412282cf03ae 0x2124429881512da) (w 0x19ae1fa84f48b6b 0x15e430f85b513d1 0x166a074c0e9069e 0xef42be45b583ca)))) (q (q (q (w 0x1cf60428a1a8afb 0x15ea3b4c3b7160d 0x72416b457b8396 0x8060e2820085af) (w 0x12f2316c5910c59 0x72c2bf44bd8776 0xfde1db83f68aff 0x130216ac1c905a9)) (q (w 0x71c12244c18776 0x9260e38248848b 0x10f2123c1c7048d 0xeec25f443d8772) (w 0x81e0e28206897f 0x168a16cc1c905b1 0xedc1fc45a38b1a 0x18be2c8862e87f3))) (q (q (w 0x1702169c1c905a5 0x164431845c18b22 0x92e0e3824a8c63 0x10fa220c3b90881) (w 0xee4499443f8772 0x170e2c685c28f07 0x260a2f7c58f0bdd 0x71c53647858392)) (q (w 0x205626d8a468f13 0xfb211cc1bf0471 0xec421943ed875e 0x10c61d884308867) (w 0xaf211dc1bf0475 0x70415d42bd8382 0xae60e082b88577 0x12a20f9c1bd03e5))))) (q (q (q (q (w 0xecc25244a98766 0x129e1d984a6894b 0x7da11bc1bf046d 0x6f40fa41f7837a) (w 0xfae1d783ea83eb 0x15d21f4c3af07d1 0x70c2b945758386 0x15de0e185768ae7)) (q (w 0x2cba485c5591645 0xe5c5b1490d8a9a 0x24ce0e089709257 0x2cda4b8c9dd15bd) (w 0x153c590497f8762 0x26ee2a889f29307 0x2c924e5c54d16b5 0x153c38649f38766))) (q (q (w 0x286e2a68b348e1b 0x1a188c64d0621 0x197c003465d8cba 0x195632a80068cbf) (w 0x1a32bc657000d 0x1a240e740078cb2 0x1a2634581ce8cb3 0x73a345c68d039d)) (q (w 0x1a440e7468d8d1e 0x976352825c839f 0xf0a1cdc6dd0735 0x1ba41e1468f8dca) (w 0x102637b84088787 0x193a225c6ff0895 0x1dac204464f8f1e 0x9763ab825c8813)))) (q (q (q (w 0x19d2225c7570895 0x1cb433d46758e5a 0x19de37086768cf7 0x1cc233ec6e10cf9) (w 0x1dcc37746918ee6 0x1a563b986948d4b 0x195234ec7730d39 0x1dd434446558eea)) (q (w 0x1a3e3ba868e8d13 0x1a2a32bc7630cad 0x1d8c373468b8ec6 0x1b863a686f28dbb) (w 0x1a32003c74d000d 0x1d341e1468d8e9a 0x1976390865c8787 0x19b2372c7210dd5))) (q (q (w 0x1b7c34d466d8dbe 0x1a8e36f86a28d37 0x1b22357c6df0d5d 0x1b7c32f46c98dbe) (w 0xe6e36f839a8cbf 0x320e2c1c50019 0x72c00641d583aa 0x6ee0dd800c8397)) (q (w 0x320e3c1c70019 0x74c00641c98392 0x1b7e410800c83a7 0x32373c8330019) (w 0x20e400646e98fee 0x1bbe420800c8dd7 0x32379c7d90019 0x1e6400646f7907a))))))) (q (q (q (q (q (q (w 0x2600481e2801b 0x15d20f1c82303c5 0xed42b94575876a 0x15de1da85768ae7) (w 0x15ca2bac5830ae9 0x160c2bb45738b06 0x1bfe44a88348aef 0x15fa390c3bd0af5)) (q (w 0x8742d1457f8b16 0x1cb62c888148b47 0x6ea0e5c3bd0395 0xeb436f41bb903e) (w 0x1b9e44986e68dbf 0x1ba20f1c89503c5 0x226437546e99002 0x1bbe45086ee8dd7))) (q (q (w 0x1bda379c7e30de5 0x1e8400646f7913a 0x1cc62ae892a801b 0x2d523a6c3911475) (w 0x155438c47578aba 0x1d8e31e85f88e33 0x13b23b5c3d908d9 0x27d44e185130302)) (q (w 0x2daa3b9cb31135a 0x12c42547758232 0x16dc2dc891a8f1f 0x1e6604686b68b73) (w 0xdbc1b58261048d 0x17f23f1c0910fb3 0x197435a47f7927a 0x18e44e384e88d6b)))) (q (q (q (w 0x2086087818c902b 0x187a411c4cf15e5 0x2dca419c61709a2 0x20d642b8b1b0e8e) (w 0x20e606380c10cbd 0x46432589a50a21 0x1af241ec3770a6a 0x26aa420c3e507b6)) (q (w 0x113c2384895892a 0x26ae04984bc9257 0x283a4e3c9fb1095 0x125430c4a2b8012) (w 0x28ee0f285ac9473 0x291e42b85e316b1 0x294e16780d70651 0x13a23fbc5e30fed))) (q (q (w 0xd42184a67892a 0x125428f4a6d8b9a 0x2afe274810f154f 0x60a56fc4b909f9) (w 0x1922575c9510cce 0x273c39c4af3939e 0x26964d2850e95f7 0x2bf628789f709d1)) (q (w 0x191240ac0bd1029 0x273c286860b0b8e 0x2c3e06b8a0e960f 0x177c590c2650bdd) (w 0x13a2592c5d91647 0x95448d4b2f817a 0x191c4bb85bb0b7a 0x1d3c3bb85f90bfa))))) (q (q (q (q (w 0x2cde057818e966b 0x20524b1c2ab12c5 0x294431c4815866e 0x2d4e21d852094a3) (w 0x15c44818a351635 0x4ec2904a358c46 0x270c4ab84ea96ab 0x2d6e28c847096b3)) (q (w 0x246a3c3c5e30f0d 0x283a5b0c5eb0bd2 0x24f42fc4b638272 0x2da62f185f8927b) (w 0x143a5b5c43b1649 0x1e625b6c1130a6a 0xaac1b547998126 0xf042534b6f821e))) (q (q (w 0x28ae4298a2a8783 0x2c42253c707094d 0x541f647078852 0x16c40f285a887db) (w 0x2dde23e878c9623 0x18da5bdc10f0311 0x2e1e2de85ff0422 0x18325c6c5e30c89)) (q (w 0xfb42344b8f8ae6 0x2e46313864487db 0x2dda5c9c5790bb1 0x4432f4b958a5a) (w 0x12a25cbc469005e 0x12a627384eb00f6 0x1c2407483fd0785 0x214427384a9092a)))) (q (q (q (w 0x191a254c859108e 0x17ac5ccc5fd04aa 0x15cc30682dd039e 0x18d42dd86e50e66) (w 0x1d7c3118b0b170e 0x2cc44e789ad11de 0x18d25cdcb73145a 0x2e7e2fc8b9d8c7a)) (q (w 0x216425483d911ed 0x211c42885c51736 0x21544d689c31026 0xb9412a837c9743) (w 0x188c5858647166a 0x73c4bb8236966b 0x20d42e6842d049e 0x178c2fe8b350aea))) (q (q (w 0x211c4288ba110ae 0x273c3a189091026 0x1ccc5b98a2d1662 0x1b9434f86d70b66) (w 0x16c42de85bb0dba 0x14fc29d8537173e 0x26b4477884710a2 0x10b623e8b73145a)) (q (w 0x21325cfc133141d 0x147a216cb95085a 0x149c25a8ba1973e 0x17f25d1c53f0fb6) (w 0x1b742f186d7166a 0x11f448185bb1736 0x2e8c42c86230c6a 0x214429f853b0a6e)))))) (q (q (q (q (q (w 0x2e544278813108e 0x26b44778909085a 0x2dcc5168b31139e 0x26242b3442d96ee) (w 0x3a24c4c6490dbb 0x2cd64298b8b079a 0x17ba5c6c6231719 0x177c1a782650796)) (q (w 0x185a1a7c5791726 0x103c2d44b958c42 0x2dc42b34b9b8b5e 0x2e8e17d863096e3) (w 0x1f6c3fc853f0e55 0x1522395c1350276 0x2e962bc8b93089e 0xdbc1b682ef05a9))) (q (q (w 0x2ea60cb8568974f 0x12fa4cac9950305 0xca25d5c5210122 0x2d743244bad811e) (w 0x186408789c0975f 0xf8c2734bb18a3e 0x1f8e04987e29767 0x177c2ec82410bdd)) (q (w 0xe04120836c976b 0x2ee62f485f8976f 0x2eee15584950c1d 0x182a5dec41f0a41) (w 0x10fc2904bbf8ae6 0x2f0e16683269783 0x15a25cac56f1729 0x14ec3764bc58a7e)))) (q (q (q (w 0x150c2a083d6978f 0x177c22d8b209793 0x243c2b44b218bb2 0x2f360d3818c9797) (w 0x1ae25e7c26d00dd 0x16a235cc7db025e 0xbb416b4bd18402 0x1e0a5e9c32d0656)) (q (w 0x125428d4bd5899a 0x177c2f6824497af 0x103438b45ed8bb2 0x115447147178b4e) (w 0x2eac28d48e389aa 0x2f66099851e9757 0xb525edca0f096e 0x2f761b4836d011e))) (q (q (w 0x2f7e0cd80b91305 0x2f8632c869d046d 0x2f8e4d6875f0c15 0x2eca5f2c5b10b4d) (w 0x288e5118bb38942 0x2f9e166824106d1 0x2dd25f4c4bb0c3d 0x146a5f5c47d0bc6)) (q (w 0x15d25f6c45b08a2 0x26443a44bef8dc6 0x2fce22a83d697e3 0x15da5b4c47d16d1) (w 0x26ac30b4bf58dc6 0xb345c249ab8c2a 0x2fe60c0850e97ef 0x15dc5fdc6910cb1))))) (q (q (q (q (w 0x1dae20f876a97fb 0x27144ce84e70a1a 0x2c841e88baa97ff 0x10ec2384c0196d6) (w 0x5ec08784e49807 0x1c74274850f015e 0x1fe20bdc1930e2a 0x13960cd81a10d72)) (q (w 0x2b2a35cc3f50b4d 0x5ec5864acb806a 0x3016250817b92a2 0x9121dfc3bf07d5) (w 0x1a243564c0784ca 0x20ac37c84329813 0x302e01d816c8867 0x134626d84d11251))) (q (q (w 0x303624481a30ad1 0x3002607cb331625 0x2bbc2fe4c018876 0x304e5e485209823) (w 0x13ea4e3c42d138d 0x11dc3c646cd8d9a 0x277a4e3c9c7182b 0x305e4e388590c46)) (q (w 0x177c1328a2f1805 0x2d6c2904a2f8bb2 0x213a5adc43b1252 0x212c42c8c051806) (w 0x305c60a884d085a 0x30563118648980b 0x24ba60bc46b0a35 0x1ddc5c64c19882a)))) (q (q (q (w 0x159a60dc8571212 0x301460d48fd91fa 0x23e43664c0590b2 0x214c424846d086a) (w 0x1bc2272c4e50f76 0x10ec472468f8d1e 0x2ffe2508bfe8d9b 0xfbc0748495181d)) (q (w 0x22542864c0f88e6 0xfaa44acb331636 0x113c56e4b33802a 0x306e23b8562889f) (w 0x213459a849502f5 0x11dc3108894966b 0x1c743a185630c8a 0x254459887230eee))) (q (q (w 0x2cd442b85e31212 0xd3a44ac42d1096 0x29b441a434f8876 0x20ac34886f90aea) (w 0x191424184850c4e 0x1c8c3bb87430ac6 0x215c2f189091662 0x271c44a884f069e)) (q (w 0x212c42388510b26 0xd3e6028603085a 0x17ec12a82110531 0x1abc42b8a470bc6) (w 0x120c24286ed181e 0x158c31d84770912 0x189c391874f0eca 0x211c42889df1212))))))))) (q (q (q (q (q (q (q (q (w 0x21542d9842d1096 0xf345cf854a8d5f 0x3a449485250796 0x277a074c4b50876) (w 0x3a42bd86150c42 0x2124357884f096a 0xd3c602842d1096 0x192c12a85fa81d3)) (q (w 0x1b941068b61039e 0x15bc24184850b36 0x2b6430a85630c76 0x1c8c3a787650eee) (w 0x125424b86210c52 0x5ec4ef8909135a 0x16cc409884710a2 0xf64254417b90aa))) (q (q (w 0x158c23b848308da 0x254431387230e2a 0x213c21d89df1212 0x125e301842d1096) (w 0x18ec12a82110cc1 0x120c24286ed0bf6 0x18a4313874f0eca 0x277c4848a4716ea)) (q (w 0x5ec24b88570bc6 0x21542d980e9109a 0x204c4238851069e 0x16c42d640e9980a) (w 0xd3e047851e82f7 0x125e25c80db09f1 0x12a625d813d0a49 0x13e2357c43711d9)))) (q (q (q (w 0xf4428146f98972 0xbbc16948958796 0x271e0d487da91db 0xdba4efc6210c31) (w 0x256c5074a4785a2 0x17e4577856a94db 0x173459d8aca966b 0x2dcc41a8743145a)) (q (w 0x211c42885711662 0x20d642b85e3085a 0x26b44e18b3309d5 0x8d401785ce9597) (w 0x1a9441c8aca9667 0x14dc24286ed1056 0x11dc47f48398a76 0xf644a648ff8c6a))) (q (q (w 0x1f6c2938bda9597 0x3a4296884f0a7e 0x14840488a0e973f 0x2a9a5edc9290876) (w 0xfac42284e70e56 0x20ac0008b330d4a 0x21442b584851072 0x14dc2938813108e)) (q (w 0x3a4296884f0a76 0x242439185e3085a 0x2cc43a189510e2a 0x21345ed8857106a) (w 0x149c216884b173e 0x14b4427853b0a6e 0x2e82352c85901d2 0x1c8c576472b892a))))) (q (q (q (q (w 0x2d3c27448399212 0x25443cd8715034e 0x2134427812f1072 0x4bc28f8495173e) (w 0x1a943fc884f0a4e 0x3a4296853f0fb6 0x26444a6856a8d4b 0x2a9e25d8bd89073)) (q (w 0x1f6c3528b33941e 0x149c296884f0a7e 0x22459646a581d2 0x10644974b4f8122) (w 0x156c2b54b9f8b4e 0x2e8638a87608ab7 0x17fa602c01b01d5 0x12245768c0f95de))) (q (q (w 0x13961fa84e4983b 0x169c1ec872b09cd 0x1c543a785f90b62 0x21342f189511212) (w 0x1f6c352856109ca 0x149c5ad88570a7e 0x212c074852d109e 0x20d442a44e5885a)) (q (w 0x2d6c2bf84e50e57 0x14ec29b85271092 0x212c074852d109e 0x139a272c859085a) (w 0xf64235884d17ae 0x17e42d885a70d72 0x254448487150e9e 0x2f6c42b857f0bc6)))) (q (q (q (w 0x1a942b085271092 0x212c074852d109e 0x2f6c39584e5085a 0x14dc293842d1096) (w 0x3a4296884f0a76 0x14fc3ed8b3310b2 0x3a4296884f0a4e 0x10b625084e881d3)) (q (w 0xdaa272c4a109cd 0x35c0c546a592da 0x188c25088148e57 0x26864d0835a906b) (w 0x1f6a599c6c10631 0x14fc5b24bd7836a 0x12246088aec96cb 0x304629f898897b7))) (q (q (w 0x307e29f81a31311 0xae2479c5b311e5 0x182c306849f0606 0x196439a86b10ae6) (w 0x294215ccb610cc2 0x17d42b1449f8c46 0x173421382368d63 0x106411185c2846f)) (q (w 0x147c5dd836a884f 0x189c5b04bbb826a 0x114c0204c218c52 0x16f42dd82b89847) (w 0x240c1bd837906ee 0x2e3432286390c6a 0x1c8c52086230c92 0x1c9c4778725139e)))))) (q (q (q (q (q (w 0x1a4416e8b8e8573 0x16ec2f1882b16c2 0x240c32385370a76 0x188c32486390c6a) (w 0x1c944e787231482 0x18ea5c7c72711de 0x17fa612c5bd0676 0x143a613c4850b76)) (q (w 0x15e44974c298232 0x18c40ee85ee9857 0x30be04681c4985b 0x2062618c2871085) (w 0x18644374c338256 0x30de17281ce986b 0x210a61cc24306dd 0x4bc4324c3b809a))) (q (q (w 0x15e42ef4c3d8fba 0x31060448818987f 0x192a621c3770c95 0x146423a4c458a7e) (w 0x1e746208b78988f 0x14fc2968c3c9893 0x16ec2de8b60987b 0x313609c88189897)) (q (w 0x20417086071265 0xddc1ae81510c92 0xd7609b881885c3 0xa1c11582e110b6) (w 0xa4c14a82971086 0x19a433e8867051a 0x143c39289cf0e5e 0x26740878c4d10ca)))) (q (q (q (w 0x312424485690e46 0x126c62542e1987a 0x19245c9837910de 0x16ec2d98c2110d6) (w 0x21742fe85ff0bc2 0x2b5c4368867102e 0x28b417085ff0b7a 0x107c39289cf0e52)) (q (w 0x3134432850f0a22 0x15a4391899d021e 0xb8661e8c490912 0xb861708c330fb9) (w 0xb842a68c4d10c9 0x30cc0d187dc85c3 0x30d2170cc4905c2 0xddc60f86210c46))) (q (q (w 0x234045836b10b6 0x1f740d7879d0746 0xb840c8818d0352 0x36440c49339032) (w 0x644499854f10c6 0x15c43042e185c2 0x46c08f865e9267 0x30f609d8524986b)) (q (w 0x31261b682ef06dd 0x2062626c04b0f39 0xdb2627c8690012 0x12c3fd4c51826a) (w 0x31562978a1a98a7 0x185262bc56f17c9 0xdb262cc4d7099a 0x15e462c4c5b8486))))) (q (q (q (q (w 0x2ad4103828a98bb 0x318617087fa98bf 0x1e241454c63833a 0x24428d47898512) (w 0x7ec2d44c658a42 0x31a6477863498cf 0x1432635c44d0881 0xda24cfc567133e)) (q (w 0x114421e4c6d858e 0x1c9a637c5df0bb6 0x7c0d2856b0812 0x1026168836a803f) (w 0x31c61c58389189d 0x244e31d89130b39 0x31ce0b9808302ed 0x2c8e5c985791645))) (q (q (w 0x317438b841907ad 0x25b45f447178af2 0xa125f4c85f1032 0xdfc6274c7583f6) (w 0x23c1b44c778702 0x2e1c5c74c7986da 0x1834155836906e2 0x15bc2bc886f0c46)) (q (w 0x2904433881710ba 0x1d6439388ef0e46 0x314c4304c7b9322 0x2434432843b0276) (w 0x314e4ce841f021e 0x14fc43281350fb9 0x314c39185690a5a 0xa4c6184c538c9a)))) (q (q (q (w 0xd246274c31851a 0xfc41eb4c7d868e 0x32062388a9698ff 0x7940f68789155d) (w 0x22427e83d91512 0x14645088147027e 0x2a64559857112d6 0x287a544c2b5069a)) (q (w 0xcdc54487d50266 0x2a5c21a88f91546 0x200450e8a1112d6 0x2ac450f4a898aa6) (w 0x146428b8a890ffa 0x287a544c55312d6 0x2a24408861f011e 0x146454c85930af6))) (q (q (w 0x2a262a9880112d6 0x2a244068b4f143d 0x2a262a98a971422 0x11c2557c1a30fa9) (w 0x25c460b4c8392e2 0x22450f497189fa 0x12ac4b88525182f 0x2a5c4b5880107ae)) (q (w 0x147a642ca1d1422 0x11ac27a88e3182e 0x12ac54b8971190a 0x28444008a1d07ae) (w 0x2a5c245848d12d6 0x147660b851c88d7 0x24562b886231229 0x25aa4b8c46b1901))))))) (q (q (q (q (q (q (w 0x29142e64c178a36 0x2a145684a4595a2 0x1b52640c3770e9a 0xd6c31086cb0eee) (w 0x17742be822b0c32 0x32160f285ae8dab 0x287a4dfc9bf1529 0x2a94643ca1101b6)) (q (w 0x284427a84fd1512 0x245648a88109513 0x322625b808f0c3e 0xf5c6448af51229) (w 0xfbc509857b143e 0x284450e83d907ea 0x2a5c4b584351002 0x24564b88a991566))) (q (q (w 0x2a5a4b8cad90b35 0x11ac48a8a1388e6 0x24561b587fc88d7 0x147a28ec51d12d5) (w 0x284c471851d1512 0x284427a84fd12d6 0x2b4228ec801143a 0x305a4f3c48913ce)) (q (w 0x147450e84f11906 0x1492509ca971422 0x287c50984f90112 0x124a509ca1112d6) (w 0xddc48a4c1788aa 0x22c2f1866306e2 0x208c3ea84f91432 0x149c28b8bc909aa)))) (q (q (q (w 0x107c2c9857b1566 0x28741f7843507ae 0x25ac5098a1f1002 0x145e54b8a110a3a) (w 0x2acc28b8c890a3d 0x20041ec85930af6 0x284428e896b143e 0x147615a860c8a2f)) (q (w 0x16cc3058a490bf1 0x13bc49a46638c46 0x245629f89e689df 0x286424485e30cc5) (w 0x145c24a84b51022 0x1e544b58a111566 0x12dc50f446b88d6 0x13d228bc96b1422))) (q (q (w 0x198e4948af711c6 0xf5c5f686d50bb1 0x13e43fe84d506ee 0x287c044813d011e) (w 0x198c1f78bc90faa 0x145c4948525021e 0x2874326846b1532 0x20044b58a971422)) (q (w 0x17842fe446b8b26 0x2a642bf8b9e8a2f 0x20341fa8801143a 0x284425a8a9708d6) (w 0x2b6c406466392d6 0x13ea36aca9708d6 0x2cca509c4f5185e 0x18d45528771066e))))) (q (q (q (q (w 0x188c55180af190e 0x284c33188f9165a 0x169c2d785b103ca 0x287432688110afe) (w 0x11ac40683f51002 0x25ac21a8a991422 0x135449a4663952e 0x12d446c8a890a3e)) (q (w 0x20044b58a1d0cc6 0x2a5c235880d07ea 0x11ae50886d51422 0x11aa331c4d50a3d) (w 0x198c1eb446b8aa6 0x1b5606c8ae08cc7 0xa1a3b8c3a90511 0x22c0e448d98752))) (q (q (w 0x14842678bf292d7 0x11c42058a118a4a 0x75c1244a1388ea 0x9263c48c5f040e) (w 0xb4a50cc1a90a95 0x287630f861505e6 0x287e23a8c6b08e5 0x11cc544cbd509f5)) (q (w 0x2a662f38646952f 0x29cc23586d51571 0x27aa551ca8d14e7 0x10341fc49eb81b2) (w 0x187a1fcc4fd09f2 0xbcc30f4aa5896a 0x297a559c4b50c2a 0xb4c30f4ab984a2)))) (q (q (q (w 0x198a599c4b51566 0x7fc19546639602 0x37406b898c97ab 0x11ac0c8854f17db) (w 0x188c244898e97e7 0x6bc3f387a50a7e 0x6340c988bb0352 0x32c3e38bf310c6)) (q (w 0x153c2358191131a 0x2c0426d8a1898d7 0x23463586190a3e 0x6442a7898d0116) (w 0xa2a50cc46b031a 0x1b54635c1c7038a 0x11ac55186a71432 0x286409c8c6a9433))) (q (q (w 0x28662358aa30d4e 0x320e23588d9031d 0x29e2643c9850651 0x1f244628337149e) (w 0x10dc2eb88f90c3e 0x8ac64388650492 0x21e408786a71906 0x2d3c563808f13b6)) (q (w 0x22fc417809109f2 0x22c42358aa30322 0x293e2a7854d1432 0x178451685b30bf1) (w 0x15f453c85d90da2 0x276c43c810f118a 0x135c3184a7988ee 0x76453c86191913)))))) (q (q (q (q (q (w 0x276c4328249040e 0x23c23a83f508e2 0x8ac643882f0122 0x24427c87711906) (w 0x6440c7882f011e 0x293c23a896f1162 0x153450c854f08d6 0x36441742499546)) (q (w 0x286445882490ee3 0x926235854f0a9a 0x259c2358771031d 0x16bc10e820092df) (w 0xcdc4df4a198b4e 0x15344b749bf8c9a 0x293e06c818e92df 0x29e62ef8c070bb1))) (q (q (w 0x16b2551c0d90315 0x249c18a4c078832 0x1934311833714fa 0x320e06c86ba924f) (w 0xfd42d74c878f8e 0x32361ec859e9917 0x1f9a647c18f08d5 0x153c4c64c919682)) (q (w 0x1bbc15a89269927 0x63409d881d1666 0x321c05781cb1032 0x324c06e854f01a6) (w 0x2b8c4b7846b191e 0x2862493c96f08d6 0x10ec2ef496f87ea 0x24842cf85710dee)))) (q (q (q (w 0x19341bb83590da2 0x2b8e0f682b50396 0x1baa623cc4709f9 0x311c1ec83f515c6) (w 0x276440c8b330dde 0x1bcc0e5881d038e 0x4ec097813916c6 0xca2571c9dd021e)) (q (w 0x8140ec821905ae 0x2b8c4ea4b6397a6 0x11ac1248927030a 0x167c57d864897a7) (w 0x187c30c856f0c42 0x100c10a891a988f 0xbac265844904b6 0x15b418986490c96))) (q (q (w 0x1ddc2ce815102a6 0x248433d89911326 0x1b4436986cf0d96 0x311c46282b506b2) (w 0x64c326853f06ee 0x20b445e8927021e 0x153442781ed111a 0x15343f488650492)) (q (w 0x2b1c35b84fd07b2 0x2b14095808f0122 0x9245718bd3169e 0x54e493846b030a) (w 0x96e56b8aef0ad9 0x2a4a175c2b50c1d 0x7b44df4449866e 0x1534124884f0f92))))) (q (q (q (q (w 0x54c0c880d3015e 0x1a3c1f444cb88d6 0xfbc60b43e9875e 0xfbe290847508e2) (w 0x1aec37b85c90019 0x6bc1f7843b141e 0x36405789270492 0x11ac0a9819101a6)) (q (w 0x54c4b982e10996 0x1d7430743ef88d6 0x15b6355827e8997 0x23222e4c2b50625) (w 0x19ee2c5858d0d72 0x1bac1fa81cb1431 0xfbc36a824912e6 0x27520a9c15308d6))) (q (q (w 0x1a3e0a9846b01b2 0x11cc3478a891659 0x54c56383f515b6 0x2cb20a9c3ef0cf6) (w 0xfbe1fa8adb152e 0x297a277c4cd09dd 0x16b2347c3b50b06 0x7b42b946cb87ea)) (q (w 0x54e0a98a728d9f 0x18da368c26f0bdd 0xfcc331491b8c46 0x198e4ee84fd09f2) (w 0x9260a982491365 0x284a4d9c1391541 0xe8c1b549bf951e 0xa4c0d787a493ab)))) (q (q (q (w 0x29ce4d980e294bf 0x147a544c52704b5 0x64c5f98a8914e6 0x12240d68a5f12ce) (w 0x153c49381af0f4a 0x11ac0c8824902a6 0x9244df88b88493 0x222c45a8967151a)) (q (w 0x2632124c1530a9e 0x153c4b382490272 0x2daa0a9c15308d6 0x25ac19342498bda) (w 0x191a2f6c32b08d7 0x133c25f492794ae 0x26fe046861892cf 0xd5a52bc1e504fd))) (q (q (w 0x297e1c782ad06e6 0x191a539c3f1180d 0x25c0a84a898bc6 0x15c43064151822a) (w 0x176c22885de951b 0x13402b879488a3 0x200c02487a2951f 0x11f459a4a8f951e)) (q (w 0xe641ca87fa9527 0x2a8606484e8952f 0x2012562c03d00e5 0x2b0c0744ac7831a) (w 0x200c08887e49587 0x14fc2b34ae390ea 0x176c368836c95df 0x2b0432746d188a2)))))))) (q (q (q (q (q (q (q (w 0x14bc5c185109583 0xa8c3d84b358c9a 0x2f4e09d836e9707 0x2fce40c838f1039) (w 0x301e43c838f10c9 0x1a4a4ccc9990ff5 0xe545a846938272 0x71c0e2828496a3)) (q (w 0xa1a643c1e3188f 0x128450d4c8f86c6 0xe5c1c9885a9927 0x325e004881c992b) (w 0x321a3aaca970ea9 0x27445078287047a 0x32644ad881c9933 0x32661708395071e))) (q (q (w 0x321a64dcc951331 0x202c52c8c9d8012 0xe5c52c8c7c993f 0x32643aa8c9b193e) (w 0xd1c1a483a5074e 0x99c64e4c99868a 0x202c00486e89943 0x298653086369947)) (q (w 0xb344088a170c46 0x249c31b4ca58556 0x188c30b8810994f 0xda41b88ca70c42) (w 0x16cc40785e3194a 0x178c2d98ca6994b 0x185c41985c0994f 0x32ae3ad8c149953)))) (q (q (q (w 0x8641444cad8c1a 0x4dc0c8421f843e 0x2cd2658c0cb195f 0x18e2659c42908fe) (w 0x99c1b648fd91fa 0x32de0498524996b 0x16ba65ccb9b07ed 0xbd41b44cbb8af2)) (q (w 0x32f6048861885eb 0x12f265fc8eb0b35 0x8f465a4cc1899e 0xbd617682f4996b) (w 0x1e7c3ef8cb310f1 0x4dc09c888110ea 0x32cc4ed4cc3821e 0x1bdc41386f3103a))) (q (q (w 0x32ce0878cc3001a 0x1eea661c0dd1309 0x1f7a662c7db0342 0x2ca2663c7bf0342) (w 0x332e0d28cc98912 0x33363dd879b10aa 0x333e40e838f189d 0x21f2668c52f0fbd)) (q (w 0x334e0048c4f071e 0x3356661838f05c1 0x220266bc0bb033d 0x112c20f8b93046e) (w 0x17bc325837d006e 0x1b942ba84430a76 0x73c36c869f0d22 0xa54346868b0cb2))))) (q (q (q (q (w 0x16ec4418c4b17b6 0x309431486230c4e 0x273c4778a7d0c76 0x1ca439287271466) (w 0x12244b2887f0e46 0x28f4197864d1992 0x1efc40d887b10e2 0x335442d83951932)) (q (w 0x1cd42ba42379986 0x11a2664c6611987 0x4ac55144698852 0x1efc0d2823699b3) (w 0x207211bccd51932 0x1e7c0d7818f01b2 0x13d211bccd5046e 0xeec1db83c90a0e))) (q (q (w 0x2a8a66ac1c7078a 0x2c0421f4aa3826e 0x1b540e34cdb8a4a 0x263a36ac13b1592) (w 0x3744ec4cdd8c46 0xe9c5518cd499bf 0xa1a66ac2371932 0xdb266accd5074a)) (q (w 0xe544324ce18276 0xe5440c4ce3909e 0x14fc3f44ce5941e 0x188c4574ce78a5a) (w 0x33ae31188d699d3 0x23f2676c6230f61 0x33c63118cef8c9a 0x2a8c66a8cdf19c9)))) (q (q (q (w 0x20d211bc237074e 0x193457e48358c9a 0x218c1ca884c95fb 0x33ce1f1886099ab) (w 0x21aa388c7110859 0x6343aa4cf58ae2 0x33e63268b7099ef 0x33ee3cd83950f39)) (q (w 0x1d5467b813719c9 0x33f62f18bda99ef 0x33fe215842113e5 0x90c2ed8c7b10d5) (w 0x17f443685b30bc2 0x1ca45168ad70bfe 0x16a263dc4890ad2 0x188c40686350b62))) (q (q (w 0x21c5c08811142e 0x27e2b7880b013e 0x40c0108c0d0f29 0x14fc64c864d013e) (w 0x201c2168810813f 0x33c292861f100a 0x15bc04f80af011a 0x23bc2e785cd083e)) (q (w 0x1df44e28a331322 0x178c56887770f02 0x71c1b18361101e 0xd34142822b12be) (w 0xdc440082730c9a 0x285c3a0409f8a7e 0x178c568861f0eee 0x30e4115880f0af6)))))) (q (q (q (q (q (w 0x224046808b06de 0x20040e8880d1002 0x178c52243618a7e 0x1864115880f142e) (w 0x20c043836f1872 0x1364055873d0c62 0x20341b0810b0206 0x14fc04f81fb0436)) (q (w 0xdc41c0837f1946 0x32643ea8cf70756 0x15e415c8810813f 0x1784406895f0bb6) (w 0x2b5c2fe85b3101e 0x15a43948a2d0bfe 0x1e5429f81a30912 0x1ed404f828d0546))) (q (q (w 0x1fd43ff88090faa 0x33dc139864d069a 0xa8c63d879c813f 0x33da055c64d051a) (w 0x840384361953a 0x11dc244879d0af7 0x2b443c089910ad2 0xdc463b836110da)) (q (w 0x65c29f80ab0756 0xe5c3ee87bd1932 0x27e67b864d013e 0x1a9c0d18bb51965) (w 0x3463583b9078e 0x6340e5834d0546 0xd8464783aa86c3 0x1bcc1b0ccf7031a)))) (q (q (q (w 0x27c35d8c9913a2 0x1ed204fc09f12b6 0x27c3de8397167a 0x20641cb86e88e7b) (w 0x328c1cb8c4e92bf 0x285c162895e942f 0xe0c1d5829b053e 0x27c39e8cf71932)) (q (w 0xdac098895e8e7b 0x2cf404f83830e7a 0x90c637409f813e 0x291612185de8e7b) (w 0x24ea51cc6211471 0x260a49dc4290902 0x8dc0714c6f817a 0x1bcc04f80e706c2))) (q (q (w 0x26141b04c7b967a 0xd8659e86f318f6 0xd861b081370319 0x27824c2caab19b5) (w 0x6846784c7b8bc2 0x21ba647c7d51022 0x323c1cb819b19e2 0x24409e861919ce)) (q (w 0x295417682f70262 0x28f41448219142e 0x39c67b83ab065e 0x2192678c361013e) (w 0x193424a84bb16da 0x18844b68619072e 0x273c60a864910de 0x159c3918725133a))))) (q (q (q (q (w 0x6541b8800b0c9a 0xe5c3ee853f013e 0x18ea0caccf10706 0x273c477864b1896) (w 0x1c9439386270c52 0x14fc0d0856719de 0x1ffc40487d5066e 0xe0c0ca87fb0fea)) (q (w 0x27c3268cf106e2 0x32f4204419586c2 0x31ee63d880e997b 0x2f6c678c5e3101d) (w 0x193463c8243034a 0x285c1bf828d013e 0xa8c3ca829b053e 0x34061b08cf7032a))) (q (q (w 0x4c409e8ce70155 0xe5c3ce819906d6 0x285c1bf82c51a02 0x654151829b053e) (w 0x27e1b0809f19ee 0x27e04f836112bd 0x2f6a055ca9d10d9 0x37c27c4195834a)) (q (w 0x2b5c63d85fc8333 0x75c0ee8c9e86c3 0x166c4064c7b84d6 0x340654787f899ef) (w 0x2fc4681c47d0ad1 0x16cc2fd4bf19636 0x341e01181049a0b 0x1d7c3084d09836e)))) (q (q (q (w 0x2cc43a185cc9a17 0x343e21485109a1b 0x24f2688c1350a3d 0x10642e1493d8bc6) (w 0x345611985cc9a27 0x23da68bc52d100d 0x2e0220cc419081a 0x34662bc8c5d1016)) (q (w 0x19143bb89c509cd 0x265c0ba87d50a6a 0x201425d8091100e 0x188431882fb092a) (w 0x1ba425d80871356 0x178422d845d1702 0x202c1e884371726 0x12cc3744d1b8af2))) (q (q (w 0x9bc0ba87d48967 0x17842f7883d04e2 0x8fc2e18bd0907b 0x88c1444d1d83ae) (w 0x328c12281fb0b52 0x1ff441e89e91a3a 0x1ba44b682cf011e 0x201c4cb8b23083e)) (q (w 0x1854494862b09be 0xf5c41188330966 0x20041fa83f11a36 0x12ce1ec85791016) (w 0x1d940848a770c6d 0x200c2ab89091a32 0x15e430a86210966 0x137c331880689bf))))))) (q (q (q (q (q (q (w 0x16c4113822907ee 0x9140fd85a91736 0x12cc2bc880b1946 0x2f442078d1c89bf) (w 0x266426f81d7047e 0x23c042808b0ff6 0x15e404982c9059e 0x103e400896d0dd2)) (q (w 0x1ba226fc4b90dd1 0xf2c2a4883d8976 0x103c30f84df07ee 0x12cc2bc88010baa) (w 0x2e0441e843c881f 0x1144259880b079a 0xfda2a4c579081e 0x1ba4047808b0cc6))) (q (q (w 0xf5c41984b3095e 0x202c20784510a92 0x114421e85791002 0x103e2598579081e) (w 0xca22a4c3d11645 0x15245c046639952 0x103c2bc880b09be 0x2e021fbc4b307ee)) (q (w 0xca43fd440f8976 0x21c08487b5102a 0x170424a8093185e 0x103c4d586211702) (w 0x2e6c40289b50dd2 0xf3420683f30822 0x15e4405880107ee 0xf2c59143f78966)))) (q (q (q (w 0x24c374440f8b86 0x137e30a86170967 0x16bc10e85d5081d 0x103e1fb88f70af2) (w 0x1c6a2a4c52d0a19 0x201c4cb854918d2 0x1254374883d0972 0x137c310862b1702)) (q (w 0x23dc2d885791016 0x103c5c9841f07ee 0x185c4198630881f 0x15e420784b309bf) (w 0x1ba41678a188967 0x1524259861e8a93 0x8742078ca3047e 0xfdc47b85790b5e))) (q (q (w 0x7fc63d82d2881f 0xfdc2a444b383ba 0x18c430b84b30af2 0x16bc10e85c3079a) (w 0x17bc0ee83f711ee 0x15e420785db08a2 0x2e041e68c2a8967 0x15e41fb880b0126)) (q (w 0x20cc61643f78966 0x176c22883f70c2e 0x10a1fbc579081e 0x1044038806d036a) (w 0x248c5b9440f8796 0xa6c14344b38ae2 0x105620a85c28a93 0xe3c1a682e11935))))) (q (q (q (q (w 0x18ae09c81c48bab 0x17e241ec9d91319 0x1d6c32349238e9e 0x265e57d859a8eb7) (w 0xcac193808b05ad 0x26640fc8ca29333 0x2bee0d68736936b 0x2f12616c23f050d)) (q (w 0x6cc3ca87d50912 0x328a5e2c193036e 0x204268cc38b0712 0x3646354d1b87ee) (w 0x25cc09b883c9a3b 0x1104473497381ba 0x35c5134d1f8796 0x6bc39e8cb2944f))) (q (q (w 0x4ec096818f0326 0x7140e586a70322 0x260a690c34d195e 0x7ec64e4d2387c6) (w 0x209a692c58b0e42 0xdaa693c1c50d4e 0x147c6734d2992d6 0x10440134d2b8a4e)) (q (w 0x308419a863a9a5b 0x192432584850be2 0x11f44304d2f8ac6 0x34ce08887dc9a63) (w 0x313e15282a7189d 0x206269ac0a30219 0xef42bf4d378196 0x30be1dd8c2e8aff)))) (q (q (q (w 0x31f264ac09f1929 0xee42274c7d868a 0x34de0688d36889f 0x722380c5590e01) (w 0x15745504d398012 0x10b62aa842c8abb 0x2db2550ccd3199d 0x155c5d94b6d8ab2)) (q (w 0x2a4e2a88a929767 0x2c5a347c1c30d1d 0x28845c04b17937a 0x129e1d984a69703) (w 0x288a219c3b10865 0x6942244a238aae 0x28465648a108893 0x2612277c3bb09dd))) (q (q (w 0x15445f549858272 0x2d862c38b6097d7 0x3082625c5851895 0x121c00f4c218b0e) (w 0x121e2c285b8803f 0x1dca2dcc1531999 0x10f42ec455f8abe 0x1dce0f18d38887b)) (q (w 0x1392597c54f165d 0x154468144e58aaa 0x32f61688cbc999b 0x1c1a667c55116ed) (w 0x15445f847078aae 0x2f160d68bc497e3 0x16a2aac55517fd 0x325a5ffc6570ce2)))))) (q (q (q (q (q (w 0x188c4a24c9790fa 0x128462a494589ca 0x340e540898299a7 0x327269cc5270a3d) (w 0x1143474d3b85f6 0x34fe08c8c929a7b 0x284a6a0c5710b35 0x19345b24a138876)) (q (w 0x1e4c23f87e496cb 0x35161bb8b649a87 0x351e1a1833f1939 0x2c226a4c3e30b39) (w 0x7941444d4b81ae 0xf4c2c7843c9a9b 0x24c1fc4d4f8b16 0x354611b832913b2))) (q (q (w 0x354e1a1833f1455 0x30426aac2ef0651 0x4ac3954d578c9a 0x12542b7861a9ab3) (w 0x287c68f8a009ab7 0x34ee1338d3a9abb 0x26f269fc52f1a7d 0x27626afc3c70a96)) (q (w 0x358611b8329011e 0x170a4ffc64d13fd 0xcf26b1c5a91736 0x203a6b2c6890d86) (w 0xe4c14385e3047e 0x328c3b68a2d0bf2 0x16cc31d81f9067e 0x175414481ff101a)))) (q (q (q (w 0x98c0374d678726 0x11dc4b28795050e 0xcfc3da8ca31ace 0x26440fc864d1932) (w 0x20342d9863b0ede 0xe4c2ea828903fe 0x15dc1ff86e29acf 0x127c2b18ad10c4e)) (q (w 0x14fc32585e914a2 0xeac1b88d190faa 0x26442cd859d1ace 0x1d9c3b788eb139e) (w 0x794326863b0eca 0x16cc40487ff03f2 0x175414481ff101a 0x114c021449f8726))) (q (q (w 0x1e54133847100de 0x11dc23e84891006 0x8441738bfa8dc7 0x166c2ff86490aee) (w 0x17ac4758a2d139e 0x1ca439282b90bc6 0x1b8c2b18b750e46 0xdc468c87d50a7e)) (q (w 0x16cc24f832f0756 0x1ffc3fa8809101a 0x7e40f283930c9a 0x127e2ea828903fe) (w 0x240c5c782e717f9 0x2384371c72711de 0xa240f2859b11be 0x294639188eb06e2))))) (q (q (q (q (w 0x2e3c46a8a530dd5 0x178c5288897106e 0xdc42ea828903fe 0x17e412b82110b0e) (w 0x28b41d5849f0bfe 0x2eb439545878e52 0x29d43f7472b81ae 0x7fc2c385b30c66)) (q (w 0x17541d583710512 0x31122c3c725139e 0x225c41b87ef16c2 0x16ec2d986270c52) (w 0x161c31d86390b7a 0x1c9439389cf11de 0xeac1b8828903fe 0x18ac0c645878baa))) (q (q (w 0x158c2938ce7137a 0x127c144864d0b0e 0xe241c58c868b0f 0x7e41d5872b0b0e) (w 0x161e24f85d50512 0x161c315c321031d 0x161e24f85d50512 0x18ac395847d1a4d)) (q (w 0x127c2c385d50512 0x4e429787a6893f 0x35c4c881910ace 0xf642ce81c50e7e) (w 0x1e4c2d986a708e6 0x245c23e84890f46 0xa240ff81e50c9a 0x6bc0d481930baa)))) (q (q (q (w 0x352a2c3c477093e 0x8fc315c0091a8e 0x7e450083cf1a3e 0x35c0c88d610272) (w 0x7fc3538287038a 0x18aa39fc5d50512 0x1134249823f079e 0x194c39f8473143e)) (q (w 0x35c0c88d610272 0x7e43538287038a 0x6bc2ea828903fe 0x35c6a843cf893e) (w 0x282409c8d028c57 0x23ac4e284e7141a 0x1cfe326856b0e46 0xddc528c623183d))) (q (q (w 0x2b844604a758c9a 0x175406b88d51a7e 0x1e8c53a88ae95c3 0x6bc39f8ae107c6) (w 0x7942ea81ff079e 0x161c24f81930512 0x1cfc1d38a528e7f 0x34f239fc49f0baa)) (q (w 0x17fc2fc833904ae 0x16cc59480470b36 0x22dc45187a5184a 0x28b4477873f0f8e) (w 0x1c8c394872711d6 0x193403a862b0ad6 0x175414481ff03ca 0x127c0d781ad0326)))))))))) (w 0x315c3cf0b0e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073939),(6,9799073808),(15,3837346145833431801873),(79,102816552321087),(85,6899902035468321898550),(116,95663820357678),(168,703177750965524787600633831443),(169,95),(189,127006881923177),(202,486440440023949329),(204,65289927304997658451706002),(207,381132867843024945416319464148066944294922),(213,87421443293329),(221,1196067),(226,13020487826),(227,13020520594),(228,13020586130),(229,1859730),(231,14905419600110310195234),(232,13020504210),(233,13020536978),(234,13020602514),(241,107214464712872),(249,10846928735012546469894),(250,10847144907794660253702),(251,10847144912192706764806),(256,100067236446375),(257,1035927981531660455),(258,126455515512999),(259,126456052383911),(271,12416573609),(283,118209916428351),(284,10994736874783114616842),(285,10994736881380184383498),(290,102266259734699),(291,128654538801323),(292,71032730817082912136446126),(293,128655344124075),(301,481935743032623136),(302,128452353101016640017219596),(307,12685009069),(348,874020428042555576863294767133),(349,11289920813158069854226),(350,11289920815357093109778),(361,837769598330101906),(362,1089971177462849682),(363,1089973376486105234),(364,1089973376620322962),(368,12215115830),(373,13651113095329265180727),(378,102816753819818),(388,3468402267056396288026),(392,106691504051670805771706423),(423,990912328639078547),(430,842273196547989558),(431,3468267141473241481242),(432,911184926567800921468027928606),(461,15089720410960399024158),(479,12027736546106740891654),(480,12470512451469747757074),(481,14794739153262386675778),(487,7637744776268109832251),(500,247614002861602096447494873094),(501,12027736546106405347334),(502,6775131975356348764950071230414920),(503,1040456872678252694),(507,1094503917570736158),(508,1035946125889749142),(509,3468267142023601340442),(516,1094478076094660755),(519,7674750867601494474897),(522,15638077608),(524,1094503917571219657),(531,15638143153),(534,1540294300586926102),(536,12175256455500821782538),(537,262473514573395310948597170186),(542,8707921672962785788108),(543,128656686547147),(544,128657491853515),(548,463921342845231121),(549,128452353245149422426865676),(551,1026942225639629000),(552,129207784546474),(555,3468267142023601274906),(564,100949253964441708053258310),(565,873799495061913751),(579,259998541189180248672323338274),(587,1094493471136735379),(591,792729752422572091),(594,12470404365078758055954),(595,282280555275775397087943393298),(596,1094495119531794579),(601,34760565381074805980643366),(606,981902380739747986),(607,1089988771796639890),(608,1089990970819895442),(613,1878064824006098994),(616,1103511116020621519),(617,13892198475),(623,133605830852786),(624,102816283861146),(626,1540294300586926150),(631,1026940026482221263),(635,68916704763853643288092819),(642,13208904680354423029806),(651,202326044966960),(654,13651113095330338922551),(675,14832844956),(676,11745468586),(682,124829265653053476420935767),(685,522474737688510496),(686,1540278906819895327),(687,225331384312137681361747558431),(694,15975159617400802197542),(697,194620672491619),(698,194621209362531),(699,194621209395299),(701,7674638261117061898385),(702,16242229475),(703,16242262243),(707,6494042131297162747963),(715,1504258906229694538),(721,15637995687),(730,1612380482799722594),(732,8486285983814104055854),(736,16443408569),(737,15638003880),(740,93695994050526330485137446),(745,10671570977),(746,12214329403),(758,106664977424550),(759,15906472108),(789,53199193139622641115029533),(790,16443654356),(791,16443654324),(792,16443408564),(807,28991799358),(808,14351864145614343323654),(809,126458200187082),(810,14499438098204019736582),(811,14647012050793696149510),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,1094498966547349654),(818,1914089222441615402),(819,3514655),(820,3547451),(821,1040450275608510671),(822,3350797),(826,3514649),(827,3547417),(829,125908511481958),(830,3547421),(831,3383583),(834,963869287847886934),(835,3547423),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,29922832695026112912244742),(840,3187043),(841,986376289995923603),(842,3186983),(845,3350823),(846,3186987),(849,3350827),(850,1094481374696923290),(851,1695939),(852,20334755902),(853,3547439),(855,129206509478033),(856,1585326998527115313),(858,11326598117525976858630),(859,1035928531555958934),(860,1044962122311327951),(861,10201743384),(862,2028448957264014187361744988487686),(864,3547447),(868,3350841),(869,1044962121573064870),(870,129207314800721),(871,13060772240176380764199),(872,1058470169796755610),(874,986406528444883103),(878,209463274078240),(879,1196099),(880,3285319),(881,480496316452645067652929326785870547976226),(882,14942313105852063088706),(883,1196133),(884,10604396574),(885,15436234854),(886,15052993570294320398402),(887,16241541234),(889,10470178844),(891,15704670314),(892,1094493471136465043),(895,1876114),(896,12765561280205473407007),(897,3481935),(898,3514703),(899,3948017612972844769342),(902,414378999843176470),(904,34760085716187645504389142),(906,3514711),(907,4929207435329698817189611755372738),(908,2332704912893443004169322554933270),(910,3514715),(912,15705358563),(917,828762947488833683),(918,16443482301),(920,10551929453568162258970),(923,100616052662425),(925,1585331397580275792),(926,8670987648019868377263),(928,1860046026913366058),(929,3416427),(931,3481963),(934,11585037195888474431514),(938,100067236364351),(939,47833453879327),(941,203967192465468),(942,3416435),(943,3449203),(945,1657388991282651216),(948,133056142303399),(949,114363101438023),(952,981902926938300506),(953,1026919683100868776),(954,11584965139944509423645),(956,69823804974949734934921321),(957,129206576603341),(961,1026940026280878283),(962,837771247731761298),(963,522476386955804732),(964,128655344132262),(965,1058466873409683661),(966,51683221176382),(967,927837183837200401),(972,1035943925054292115),(988,16616688732438838669006218255830958086),(1004,1053945129088696474),(1009,1053958323832209555),(1019,481936842544365616),(1034,4280068011299847987225),(1036,12215009334),(1038,12483444794),(1040,10738720795),(1041,133605831188693),(1043,13825622094),(1045,14315123807345938333762),(1047,14630928474),(1049,133605831123122),(1050,4243161012352271704089),(1052,1932158052883742752),(1054,100615381467222),(1056,16617114724944771795730637837180223498),(1098,14564376781),(1132,11745444001),(1133,1504246261309063238),(1134,183623744045126),(1135,196819561537603),(1136,196819561537571),(1137,1026942225639678146),(1138,13893189713),(1139,13893189833),(1140,1035907085977903135),(1141,3383655),(1142,851282596369686674),(1143,3449209),(1144,3088753),(1145,63778587279408),(1146,119311240405144),(1147,1094503917638443206),(1148,8412692696941886718105),(1149,202317388120143),(1150,522469239995957280),(1151,941316100774936608),(1152,522469239190650912),(1153,25233883239),(1154,8486484160886587252763),(1155,2892063),(1156,27716730942),(1157,10551947470165694996502),(1158,190221619118106),(1159,23690199102),(1160,51682415722528),(1161,468430990793441318),(1162,481918147625197585),(1163,126453501706321),(1164,86871082934302),(1165,206715904393272),(1166,522474737688363064),(1167,63777983152184),(1168,3481959),(1169,226506643931216),(1170,63778587394110),(1171,207265727348796),(1172,1058466873409683663),(1173,121509995208909),(1174,968389932254576791),(1175,1040456873416392902),(1176,1094495670428688586),(1177,927841582420713503),(1178,8412692695292820635842),(1179,7933054830278254051511),(1180,113813212455110),(1181,32644945142697761582694417),(1182,481942341042176062),(1183,463922444034883632),(1184,8412670175645416308881),(1185,1094475876802961555),(1186,517963990765715512),(1187,129205167055014),(1188,91277699689437103546294314),(1189,1094477526137757846),(1190,13893156945),(1191,1094478076094898346),(1192,28723363902),(1193,28413114347620815381717014),(1194,63777513390136),(1195,13960339527),(1196,87971601768595),(1197,10738720915),(1198,1094478076094701715),(1199,100066162524223),(1200,113812943978641),(1201,101167351095319),(1202,193520354926609),(1203,1089992620221554834),(1204,990912328638914707),(1205,13020586135),(1206,133603683426483),(1207,8523413693780991590574),(1208,1896072624640639014),(1209,968376736504078422),(1210,1094498968695120022),(1211,208914457518133),(1212,202317387653161),(1213,118211527385238),(1214,69519064159294926082064414),(1215,262466865186225991416331452422),(1216,58830784757808),(1217,391857152744226838),(1218,8634062628074900676755),(1219,1044962122311065775),(1220,522469239995990048),(1221,118208238706841),(1222,14362493014),(1223,4280059000250490421273),(1224,3514721),(1225,3449143),(1226,232760535631260920716745457686),(1227,1715928639545819174),(1228,8929061902373466046630),(1229,86322065391674),(1230,3383643),(1231,3468402267056396386336),(1232,12802319643320634392602),(1233,3416379),(1234,14056842373115293614106),(1235,837756952402681914),(1236,93694961032856553415655455),(1237,9003105606939157643476),(1238,28186492990),(1239,3481903),(1240,10671571097),(1241,120410684514451),(1242,4908803693395658425405568755941406),(1243,878304192523108507),(1244,954875284611940498),(1245,360331405865566240),(1246,14765744323),(1247,1099011911687790739),(1248,11585361456711785209882),(1249,3449175),(1250,3383639),(1251,783714856519188508),(1252,963870386419884183),(1253,6107414560),(1254,2892119),(1255,3416445),(1256,842261101920067731),(1257,16309330098),(1258,102816283893914),(1259,120409073901718),(1260,118209782136978),(1261,102815008776282),(1262,14430003350),(1263,133604757094517),(1264,1062978718233223343),(1265,3468267139824309649430),(1266,118209782218911),(1267,481935741690314769),(1268,1094504467595583658),(1269,986406526632845459),(1270,127005875372207),(1271,1585317652208418848),(1272,3383631),(1273,2028466291749516060052333485178886),(1274,3416411),(1275,2842967),(1276,1094503917571162290),(1277,127008023118031),(1278,118211460325577),(1279,31435871731111197426368534),(1280,126458200129735),(1281,102266259619903),(1282,1044962120432017583),(1283,8486484121853924925523),(1284,8929260079443331440723),(1285,15503745190),(1286,196819494158374),(1287,11678138414),(1288,8412701700842472407194),(1289,8670996655768946098330),(1290,8633787858466026315806),(1291,6715425585332479049791),(1292,1040455772025569454),(1293,414381199000338458),(1294,8966135548799832473746),(1295,128657491878086),(1296,16309330130),(1297,4243215057748434214974),(1298,102816619602090),(1299,842274297670262931),(1300,842274297670213779),(1301,810743601982406702),(1302,3481969),(1303,1058470171944542410),(1304,14295900304),(1305,3383659),(1306,63229100089418),(1307,57179973812272),(1308,133602609111123),(1309,127558852591655),(1310,101717040799896),(1311,1657420881280696400),(1312,3383667),(1313,8486484158686758821927),(1314,1058470170803527855),(1315,1094477525197996179),(1316,3039601),(1317,113813011087441),(1318,27649703992),(1319,118208238706835),(1320,517965638220881937),(1321,1094475876803010707),(1322,102816753819802),(1323,11142585555746422120490),(1324,102816149790893),(1325,120409073909919),(1326,1094477526070509718),(1327,1414162722278776874),(1328,4280162596238945353778),(1329,208919893803116),(1330,119308287082633),(1331,1540347077346385942),(1332,10671595674),(1333,203417369329714),(1334,95668250337326),(1335,121510196510876),(1336,990912328639144095),(1337,1040450824827379878),(1339,711652307833905182),(1340,1058470170803519662),(1341,1062978719844098255),(1342,206715971100697),(1343,118208171557011),(1344,10671570967),(1345,13208332681418425950255),(1346,3121467),(1347,208914994790429),(1348,208914994782268),(1349,129207314800838),(1350,13651113095330943262770),(1351,113260302041135),(1352,23690281016),(1353,59380607868960),(1354,25233776696),(1355,100066161844271),(1356,1711431637256339501),(1357,11744403495),(1358,129205167063215),(1359,202317119225873),(1360,6863008549519725232191),(1361,968376734960574611),(1362,1094498968963571890),(1363,1094495670428213395),(1364,986406529451647123),(1365,950347492976967827),(1366,12507342870528068485154),(1367,711654505246343185),(1368,990912328639144083),(1369,1094498968963571893),(1370,11745444009),(1371,94904919870141509616984090),(1372,16616688737389691836617105506075492358),(1373,7895931630504640978999),(1374,761196307687768200),(1375,103371275130783227919425558),(1376,3468267142023601340458),(1377,767575416430541658444316205106),(1378,62871706577752443885592712),(1379,963858291522977822),(1380,14698438810),(1381,13892198471),(1382,1058466323049865370),(1383,202322018664528),(1384,208914390679612),(1385,196819494387782),(1386,1094495120404332698),(1387,202317320814640),(1388,3449191),(1389,127008023109834),(1390,8412710712439907877058),(1391,1094492920239800467),(1393,7600896314770914394139),(1394,289708195142498744719622078498),(1395,8043744272225300602907),(1396,113813010128967),(1397,3468267126628559306774),(1398,193520354983953),(1399,193520354983965),(1400,1094495120471548054),(1401,229255959773244),(1402,1094498968963555482),(1403,1058466322915647686),(1404,819750799357165599),(1405,12282224793),(1406,27808651550416137942679574),(1407,157786227572768),(1408,120410617782426),(1409,86441406115155582617075737),(1410,1094498968359362743),(1411,69293514628531661270652851772896010322),(1412,828762948898046099),(1413,63228227338296),(1414,51683221028896),(1415,824254399991963694),(1416,127008760471591),(1417,50033282596926),(1418,127007620407462),(1419,8634067138824709456076),(1420,986391685037965471),(1421,199018786078794),(1422,109412682498185),(1423,109413823348873),(1424,129207784677578),(1425,1094503917571113162),(1426,129207784538314),(1427,86441664356061815668711446),(1428,463922444034834464),(1429,87421711704209),(1430,1040449725517127830),(1431,1540278906819895321),(1432,27918057534),(1433,73450582456316567458594962),(1434,27506014208585616442236954),(1435,10738720791),(1436,1099011914909311159),(1437,202317388111945),(1438,102815075917981),(1439,102815008792721),(1440,120407261962397),(1441,120407194837137),(1442,118208171548817),(1443,133604757151925),(1444,1585318751183118368),(1445,87421510402193),(1446,87421510426774),(1447,1040449725315375251),(1448,102266258841655),(1449,1058466873409659034),(1450,990912328102273183),(1451,51681207517213),(1452,15533095372591697944598),(1453,1058466873409667279),(1454,25569247294),(1455,522476936711864382),(1456,32946327961798488759795746),(1457,73148498426729119146492050),(1458,486423398399082525),(1459,226507180834876),(1460,202317321011279),(1461,1058470171944542412),(1462,1558295504352436253),(1463,103366642786331),(1464,3468402264857372786710),(1465,28454928446),(1466,486445940669644880),(1467,51683221168190),(1468,10671538321),(1469,87971601760283),(1470,69521204589670402503540930),(1471,15975159621249294188566),(1472,133605831114962),(1473,1089968428347703312),(1474,8486331036855090659496),(1475,1693555777816100905),(1476,100617260703910),(1477,8966176092744169717970),(1478,208914927673436),(1480,208914457788501),(1481,1094504467595583690),(1482,133602609111139),(1483,67963555842068352477073370509482319890),(1484,14021182884461054394413),(1485,127008761258150),(1486,206715501740125),(1487,1040456873416532166),(1488,3039575),(1489,16443408573),(1490,601710194387062244390360170690),(1491,8929066404872709161106),(1492,12986931216839401005085),(1493,8929215044004330766538),(1495,522469239996006460),(1496,6369280803736156874078513518837819),(1497,12618090917005437362255),(1498,1058470170937868475),(1499,129205167038618),(1500,202317119488077),(1501,916142128071780891859564265587),(1502,120960977158219),(1503,111838699131638170830815314),(1504,8634067138824441004186),(1505,1094477526137757862),(1506,1585355589788876830),(1507,15052993575242659594306),(1508,8412710713539151020189),(1509,423388947876921376),(1510,87421711761553),(1511,7674696811761380884625),(1512,8560329705972183711912),(1513,986391134678106271),(1514,1040432681274695830),(1515,783714855579664412),(1516,990912328638898323),(1517,486440440024006673),(1518,8929070911221921120426),(1519,391857152744218649),(1520,2028384577127457100133599765872650),(1521,4280162592940142247998),(1522,127008761233513),(1523,8966176069101918019757),(1524,8966135553747701907510),(1525,58830852161615),(1526,100615985487958),(1527,282281160255261593010564563010),(1528,3948044635120163438624),(1529,102266796392511),(1530,282282369181081207639739269186),(1531,73450729886136926427529384),(1532,104575551798932480008118295),(1534,282282369181081190045405478946),(1535,193138595101796551330933850118),(1536,8929282601847367581903),(1537,129207314809039),(1538,84625988077246846295220231),(1539,981886985562701887),(1540,11252964273515818975266),(1541,56825896815999337094086801),(1542,1585318752055173137),(1543,194070782279728),(1544,522469237848277021),(1545,68916852301775236653883546),(1546,208914927550524),(1547,121510062260368),(1548,8597223195222067519686),(1549,193528073011292),(1550,468426041514524689),(1551,522469237848252433),(1552,4317029045194266574882),(1553,111611974123661),(1554,25233268761),(1555,24696660016),(1556,104575551798932480008347677),(1557,8966176092744169619654),(1558,129204428857517),(1559,14161338519),(1560,819748594294071313),(1561,819742553893199926),(1562,123615100291544634567647238),(1563,122105197404643204859756578),(1564,1058448728716075162),(1565,819750794995089425),(1566,986403780672577695),(1567,1094503917571096746),(1568,100065961238582),(1569,1711427238203187229),(1571,106664440488082),(1572,102816485294234),(1573,4021863132213474132002),(1574,819734302320672799),(1575,819754100107386934),(1576,986391685037899933),(1577,39050190168376031592021067585858830353),(1578,409872648215175194),(1579,127006881423459),(1580,133605831155925),(1581,1058449279075868826),(1582,1094503917571219669),(1583,126456052441258),(1584,12214255646),(1585,100059182276625),(1586,120960977551507),(1587,1044962122311000233),(1588,28253782120),(1589,13020553362),(1590,1094478076094881962),(1591,3210093795282249842713),(1592,851280396406726710),(1593,8117414157133615882380),(1594,1040428282691272873),(1595,851283146125410358),(1596,103366643761299),(1597,8744598960287524306974),(1598,101716369547318),(1599,69823878752919380542677186),(1600,3948017595378309505050),(1601,968361341260849176),(1602,127008761233447),(1604,16443449524),(1605,1040455773166624934),(1606,1612398074918617126),(1607,599210737339797347705049825305),(1608,8080637762576642129948),(1609,4243165518152532754458),(1610,100066296061983),(1611,837768498281513018),(1612,12416393279),(1613,102266796490815),(1614,8412526042313250930856),(1615,56523923687580202316316702),(1616,8412566576908987654312),(1617,810742502202261534),(1618,4746643452676282212101607802732574),(1619,522476387559768120),(1620,133605830893746),(1621,203967125225532),(1622,4280162592940007850034),(1623,102815008735379),(1624,102815008759955),(1625,4746593926611233867846533622743072),(1626,102816082665626),(1627,986399381082292371),(1628,8523413693231168807078),(1629,1094503917571063974),(1630,1099011912359174291),(1631,1860043827621675046),(1632,995415378779332754),(1633,224308023312483),(1634,783712107270357025),(1635,837755302798901281),(1636,282281160255261575416230772770),(1637,463922442423967761),(1638,193520221151264),(1639,6174662718),(1640,837755298839748666),(1641,4243161012350191116314),(1642,963870387493060671),(1643,3122240453370060352856836095339397995703648263),(1644,968361891486474387),(1645,1053962723422486682),(1646,4243165512103071318041),(1647,118209782210706),(1648,986391685037899935),(1649,981884786002575423),(1650,100067236266047),(1651,14631010397),(1652,133054732345422),(1653,133056611393642),(1654,133050571595792),(1655,522468138538172448),(1656,128653464543262),(1657,7600878270131204579382),(1658,8486321992267675230262),(1659,108207347069409139836108830),(1660,3394592767814343589910),(1661,819750799357239312),(1662,481936840396636177),(1663,2028466291749516073564784185065478),(1664,927837191354318878),(1666,202317388111920),(1667,65289410570967669760229521),(1668,7969898747490334834833),(1669,1896078671618916402),(1670,3984978658963770294314),(1671,104576031423286146071388186),(1672,990912328639144093),(1673,15638143144),(1674,13355929156955920621615),(1675,119857371389982),(1676,851272699154243614),(1677,1058472916629209118),(1678,968380584257904791),(1680,6899870505322054598719),(1681,3800421136337515839510),(1682,70730536080009972552138919),(1683,11208376398),(1684,873801694353506455),(1685,115459191160925),(1686,109412682432649),(1687,63145956857334491261810572099175505954),(1688,113261912137782),(1689,6715317436811363737627),(1690,65288783476248604570755208),(1691,87421443301430),(1692,120410617364573),(1693,9039931520748382183592),(1696,13208386729564038815782),(1697,927827294809628700),(1698,486423398331973661),(1699,8412548564159745613996),(1700,13208337187767973437478),(1702,11812593703),(1703,129207985979598),(1704,69521167655635011876601919),(1705,833266548055834670),(1706,851281496925184150),(1707,522452195418046493),(1708,824246703410618515),(1709,1099011911687364691),(1710,1053968771273375951),(1711,120410751918236),(1713,127008760987814),(1714,247605237042488134778759692312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c39fc2111841 0x23842ff85f90c76 0x16cc506890311be 0x307c6108d4494eb) (w 0x20dc44b864d06ee 0x16ec1ed801e95c3 0x22ac3d68c2515c2 0x28b44778a750f9e)) (q (w 0x1c8c394872711d6 0x64c0f2864d0ad6 0x127c0d681af0b0e 0x175414483cf03fe) (w 0x26345f68d5094eb 0xa240ff862b14ea 0x3082315c3cf0baa 0x1c8c4758a0d07ba))) (q (q (w 0x15ac2ad8a930676 0x1fbc3f285b31652 0x18ac3f087d70f66 0x6a40d68587079e) (w 0xa240ff81e50c9a 0xf3e24f81930baa 0x17fc31d83dd0e7d 0x23ac51688ef141a)) (q (w 0x2a4c39187290e4e 0x794326856b0ab6 0x16cc3fa87ff0326 0x175414481ff101a) (w 0xe4c1e7849f08fa 0x161e1c983cf1006 0x244c3b783d91071 0x16cc0c9864d0c76)))) (q (q (q (w 0x2834565856a8c57 0x1d943b788eb1322 0x1b8c65f473f8c9a 0x159c2f185eb0e46) (w 0x19341bb853f1a8a 0x24642ff48398b66 0x1ca43da8a2d036e 0x20e42b38c250422)) (q (w 0x64c326873f0a7e 0xe4c40487f50ffe 0x308239fc62b0b66 0x1b8a489c5f907be) (w 0x17e414a85e30c7e 0x23ac516859b0bfe 0xcec2ad87230e52 0x1e543da848912ca))) (q (q (w 0x1cfc3ea81b50366 0x1fd43ff81930c9a 0x7942d983931012 0xa240ff880d093e) (w 0x161c1c983cf0baa 0xf3c40685870c56 0xa240f281ff093e 0x63a1e7c5d50726)) (q (w 0x159c0c9849f961e 0xd3450185d50c9a 0x213a2c3c391079e 0x14fc29687db1686) (w 0x4bc068818a8c57 0x1f6c42785b90352 0x161c29f852d0c56 0x16cc31d876f1322))))) (q (q (q (q (w 0xd3450185d50b26 0x2d022dcc391079e 0x1f6c427862b8352 0xeaa39fc53f0a5a) (w 0x185c3ed831d0352 0x15e41b883770b52 0x188c61088590c96 0x16c42de85bb0c42)) (q (w 0x273c477863b0c72 0x204c2c387250e4e 0x1cfc2dc8855108e 0x17541e7834d1406) (w 0x309466445b98722 0x1c9c51988ef0b9a 0x6a45364a758e46 0xe441e7834d1406))) (q (q (w 0x64c39b8cc49597 0x178c56587db1a8a 0xd3450185b910ae 0x16e62ea83cf0722) (w 0x17e078805f02a9 0x7ca0aac2450bb5 0x7c0f9c3e10d2e 0x17ac61088390d12)) (q (w 0x351419d83391aae 0x1f6c3dd879b06ee 0x64c0d481ad035e 0x2144409838f0c9a) (w 0xd3450185b9108e 0xf861c883cf0b66 0x1a2428281f30b35 0x204c1c78c210dc6)))) (q (q (q (w 0x17ac2d9884710a2 0x1924173872311d6 0x178c2c38725139e 0x21541f083ab06e2) (w 0xd34501832f0e7e 0x7ce2dc8391079e 0x8442cd8c2717e9 0x192431381f3041a)) (q (w 0x23ac51689cf182a 0x161c39187290e4a 0x211c42885e90bc6 0x16cc1a68a030e7e) (w 0x21541f083ab06e2 0x16e419783cf0722 0x574136804283e7 0x11c40c6806f08a6))) (q (q (w 0x11f4244884b0f36 0xeac0f98b7508ee 0x193442a85b307c2 0x280c2dc832f0e7e) (w 0x7ce1c883cf069a 0x12243cd81af14d9 0xcf41ec801e87c3 0x1ab43618c2b0532)) (q (w 0x3084344885907fa 0x18d410882e70c46 0x178c2f588570bfe 0x204c429838f16ea) (w 0x1ca4516884710a2 0xf842b1872711de 0x16e4326873f03e6 0xf3c1c8834d1406)))))) (q (q (q (q (q (w 0xddc4e383aa803f 0x7c319864906e2 0xf842b18725139e 0x280c2dc832f0e7e) (w 0xe441a6864d079e 0x280c1d4849e803f 0x7c2ea8391069a 0x1a9c69385ec83e7)) (q (w 0xea43ca87a30e56 0x17b21c7c2a3074a 0xe4c1c74391838a 0xe3e0f9801f0baa) (w 0xe3a1e7c0d718d5 0x20321c7c48908fa 0x17fc2d88a050b66 0x1ed44b28729145a))) (q (q (w 0xe3c146864d01aa 0x7c0f982a30f2a 0x1ba2229c5d50726 0x328c19f83290582) (w 0x7c0f9829f0536 0x166a24fc5d50726 0x271447584e91ab6 0x114c2ff88050e9e)) (q (w 0x25f440683d90b66 0xc9c05781e503fe 0xa3432682c30652 0xa6c651833f071e) (w 0x175400f81f3053e 0x181431a45058726 0x23ac47784e90b36 0x20143a78753138a)))) (q (q (q (w 0xf642d984530bfe 0x7940ff897d101a 0x7c14685d50c9a 0x2bc1c9838f03e6) (w 0xb041c986e888a7 0x328c19f8453064e 0x7c14f85d50536 0x127c1c9881103e6)) (q (w 0x7fc479880c88a7 0xb0c28283270c42 0xcfc1c7828d08a6 0x7cc14f829b1946) (w 0xe4e2ea8393003e 0x17ba229cc690ea5 0x2352228c5db08a2 0x24635449f8b66))) (q (q (w 0xa6c14f850583c6 0xa3422985fe8b0f 0x1baa2dcc38f003e 0xa7c14d86ad8012) (w 0x7c1468a368dc7 0x32e42d74839871e 0x13e451888f491e7 0x7c1d4818e92fb)) (q (w 0x25943d849c78726 0x15bc302861b0fa6 0xa8c1c980d10b36 0xc8c0f9801f03ca) (w 0x1d644c888eb0baa 0x1d3c4e284e9092a 0x188432689c7015e 0x25943e746058b72))))) (q (q (q (q (w 0x344302861b8f5a 0x7c0ff82a30726 0x1d644c885d503e6 0x186a302c64d138e) (w 0x1d644c886050b66 0xa8c1c980d10c9a 0x271c0f9801f03fe 0x16cc37546058baa)) (q (w 0xe3c14686050bfe 0x7c0ff839301ae 0x18164e385d503e6 0x17fc3ac899112c9) (w 0x1e943e388b70b66 0xa3432681ff0c0a 0x271c06e80d1071e 0x7cc15183930baa))) (q (q (w 0x188c45d40dd803e 0x181631186ee871f 0xe4c2ea89c701ae 0xcbc19382c30b72) (w 0x16e606e85d51072 0x16e430dc1e30721 0xa6c1c989c701ae 0xcbc00f81f3053e)) (q (w 0x1baa2dcc5d51072 0x17541c989c701ae 0x358a2dcc5b90b66 0xa7c06e85b90396) (w 0x17541c989c701ae 0x174200fc1f3003e 0xdfc64e40dd8852 0x2241b541f38702)))) (q (q (q (w 0x7741238a248727 0x175606a83288b73 0x1c823acc2cd1951 0x2f0c41cc4df03fa) (w 0x128430549c7859a 0x2816471851e9407 0x33ba4efc9df19dd 0x265c3234a318a7e)) (q (w 0x2f0a4cbc5e30ae2 0x351a51bcbf7042e 0x188c4684a6d8b16 0x2b2c00486049597) (w 0x162c00481ca95c3 0x2d0e15f8772961f 0x17ea5bac0090389 0x15c42d9860d1492))) (q (q (w 0x2e3e1288be09493 0x1a2e34586d706f9 0x1b5e3ea83970fb9 0x64c3268bdb0f29) (w 0x2eb664d809f036a 0xe5c3ce81950f79 0x1b5c0da81b3175a 0x193412a85eb06f6)) (q (w 0x25925d6cc9b013e 0x149c5c64bf58c9a 0x107c56a852110de 0x90c43685e30b9e) (w 0x2fee09a836d0456 0x191414b82e90d15 0xba600f85e315ae 0x314c618851713c1))))))) (q (q (q (q (q (q (w 0xba4436824306da 0x2fec432852d0a2f 0x205c1b881930eaa 0x1c8c519848910ce) (w 0x1c944e78729145a 0x1e740d987bd17ea 0x2eb436b809f036a 0x173c4364c1f9936)) (q (w 0x148c1158243083e 0x190c432813506da 0x145c1b885270a5a 0x218c05c84e9092a) (w 0x28cc51689cf183e 0x1c8c3948725138a 0x1e743de848917ea 0x19343fd881710ce))) (q (q (w 0x2eb41b881930eaa 0x27c36b81b3036a 0x107c28845179936 0x43c09a8361100e) (w 0x90c54e836d051a 0x28b44e782e9101e 0x1c8c3948725133a 0x64c3aa864d0ad2)) (q (w 0x20243fa8bad06e2 0x145c1cb87950912 0x326c04f86d7036a 0x5d404281c685d3) (w 0x8f429083b91846 0x201c09a836d06d6 0xe5c17485270a5a 0x1d5436b81b50a2e)))) (q (q (q (w 0xba61b88c9b013e 0xd86403839710c9 0x21ba28bc53f05d1 0x188c40846438c46) (w 0x190e321839717eb 0x307e63c814106d9 0x30ae43083971005 0x18da618c3971899)) (q (w 0x32dc1b54c458b66 0x302414c4c4d827a 0x11f447d85fd0426 0xa642f180aa8533) (w 0x219c618805d0546 0x2a5c3aa8397102e 0x28b41748379175a 0x27c0c98ccd0e52))) (q (q (w 0x722055c5171936 0x27841b48c790772 0x17842f1880f0486 0x2ac64d83710eaa) (w 0x2fc421186e48533 0x15d440786270b76 0x1cd42d98a9d0c46 0xa3410981cf0cc2)) (q (w 0xa6447d85fd0c8a 0x2ac3ff87f51012 0x1ca43928a2d139e 0x64c3aa847d199a) (w 0xde45d68c9b013e 0x257a055c51705d2 0x18843218c9b197a 0x1c944e7864506e2))))) (q (q (q (q (w 0x64c32685670a2e 0xa6628b8c9b013e 0x108e407839710d9 0x90c4f0843b183d) (w 0xa642f085e30846 0xba40a380ab1856 0x2ae3aa8c9b06e2 0x90c04f839f050d)) (q (w 0x257a14cc7551936 0x108c121829918f2 0xa6664d87550bc6 0xba664d83a9013d) (w 0xef41dc83c71769 0xba414387548a2f 0x190e25a861485d3 0x107c472c8e51855))) (q (q (w 0x26442e78ccd0ad2 0x2b443bb87811466 0x2ac04f81930c9a 0x90c211822b0532) (w 0x257e3aa8c9b05d2 0x1ddc5198bbd0b9d 0x148c05c8a6693c3 0x173c5fd841f10c6)) (q (w 0x15ac39189c51466 0x1e743de848913c2 0xe0c0da81b3026a 0x14fc29686d706c2) (w 0x64c326895f0a4e 0x108c1158299013e 0x1d5464d82e90486 0x4d4290495f8ff6)))) (q (q (q (w 0x1b5c296836113c3 0x23921b0c5270a7e 0x64c3268569199a 0x173c20f8c9b013e) (w 0x2ac56887771466 0x90c211822b0532 0x23963aa8c9b05d2 0x19340da8aed0f29)) (q (w 0xe5c64d809f0326 0x14fc472495f92be 0xd82472c95f0dae 0x273c2e78ad1083e) (w 0x239439187251466 0x108c11582990156 0x1d5464d82e90486 0xa663268c0c8157))) (q (q (w 0x3264174ca290dd1 0x7c3fe80ab0f6a 0xa941538b4286c3 0x239615c85668847) (w 0xfdc13c856f19ed 0x16ec61382cd0c2e 0x30844758a2d1022 0x1c8c39482b90c42)) (q (w 0x2ac32685671aae 0x1fe440487f50ffe 0x328c10481a106e2 0x178c407838106fe) (w 0xd9a13cc01f0ffa 0x1ff21b3c3830262 0xdba4afc01f18f2 0x328c1a183290112)))))) (q (q (q (q (q (w 0xb2c4af837f0702 0x7c3fe80ab0dd2 0x68413c8b6492bf 0x1ff41b883830faa) (w 0x277c6474279803e 0x6840558329065e 0x4c404880890faa 0x2ac165836106d6)) (q (w 0xd8413c801f0ffa 0xd8623b806e84f3 0x203213cc2790dd1 0xcbc2bf8d63194a) (w 0xe041b4831d129e 0x7c3fe833f1946 0x28b413d85fa93bf 0x178431186370eda))) (q (q (w 0x164c2d9857d0bb6 0x203463d87f91022 0x18342b78d630bb6 0x188c31c87651482) (w 0xda4155831d13be 0xe044a78811065e 0x7c3fe833f1946 0x9e43308bc684f7)) (q (w 0x30942dd86270c52 0x1fd43ff86390c76 0x9343da832f1012 0x326400f87fd047a) (w 0x201c4f087d493bf 0x149c296853f083e 0x1ff42f182790b9e 0x277c3b28a33003e)))) (q (q (q (w 0x8ac11e8241101e 0x1ff419f8ca304f6 0x19342b3427b803e 0x27742068adc93bf) (w 0x9ea533c4f909fa 0x1224480427b8686 0x9ec1d3809e952f 0x2a5a13dc01f0ffa)) (q (w 0x178c5244a978c9a 0x9e66958278975b 0x265e31185b3132d 0x2ef6228826b0bb5) (w 0x358a5e3c2930f29 0x2243744bf18446 0x1ff41b28bfb8652 0x257c055827b003e))) (q (q (w 0x30360fc82889813 0xdaa613c0db0651 0x302600f87fd1812 0x1ba4055879904f1) (w 0xdfc65181f903fa 0x302413083630706 0x257c055801f0ffa 0x257e24a8d3884f3)) (q (w 0x2ac13d8279064d 0x9e416586e884f3 0x9e600f87fd0156 0xca419581fd1685) (w 0x2d765ae8c1484f7 0x272c2eb84a9100d 0x1ed440881a109be 0x91c29f80cd16ba))))) (q (q (q (q (w 0xdc413c81530dd2 0xca40fc83830faa 0xe041bf8ca30686 0x143c51c86489813) (w 0x242438e87771473 0x54c5ae4c2b92a2 0x328c1a18bfa9863 0x30241b7838106fe)) (q (w 0xdfc6518343064e 0x14fc5ae4bfb8702 0xb3440881531813 0x1f541b8827917f6) (w 0xa7c63a4bfb8706 0x31a61f1880298a7 0x1c8c3b287771a5d 0x20243fa87ff1212))) (q (q (w 0x1f5429f87fb04f2 0x54c5fd83710706 0x20441fb880e97f7 0x31ee1218c5298eb) (w 0xc52643cc4b0c69 0x1d6c3064c8f856a 0x11ae235827a8eb7 0x7f42d48a0b044e)) (q (w 0x7c04f87be994b 0x27f64fe83d6996f 0x1aea65cc0d70d75 0x186265ec7cd0012) (w 0x2437b4cbf8fc6 0x240e34cc5919a 0x340e58784de99ef 0x244134d1f8686)))) (q (q (q (w 0x7b44304d2f9152 0x1344134d399156 0x3a400f88449a7b 0x35162b888c09a7f) (w 0x352e00f839510b5 0x2f421689cd0ac9 0x32405b87c68acb 0x216c119886c9aa3)) (q (w 0x35860a98b0c9ab7 0x359e379852f105d 0x68c0064d698012 0x6843c84d6b8de6) (w 0x7c2e44d6d8346 0x46409187d48b93 0x35c608987de9adf 0x1efc3fe80b910ed))) (q (q (w 0x1ef405c88629ae7 0x23243564d519aa2 0x35d600486ee8d5b 0x201a6bbc41f0b9d) (w 0x15b43274d798092 0x35e66bc87a68adb 0x12d45808a670a3d 0x35f600f8b729af7)) (q (w 0x2ae613f802d1571 0xfea6bfc32f0755 0x25ac27c43fb803e 0x360e1218ab49b03) (w 0xe7419f8be71a3d 0xda41d082869b0b 0xacc18d4d878486 0x362e5de82869b13)))))))) (q (q (q (q (q (q (q (w 0x19846c6c5eb0c8d 0x15dc30b87350c42 0xc411c4d8f8ade 0x364600f835706b2) (w 0x364e16789bf0651 0x17ba4dfc96b137d 0xb9c0e7445d88ba 0x7126cac589041a)) (q (w 0x135c3164d978726 0x5b401e85449b33 0x12841754d9b82e2 0x36761cc827885d7) (w 0x34526cfc0cb031d 0xc741424da18bc6 0xf245c04da386d2 0x21d26d2c3bd0776))) (q (q (w 0x13e26d3c01f013e 0x36ae0498da98116 0x1442513ca270721 0x7946b149a19342) (w 0x2bce6108af29b5b 0x1d642dc89c717ed 0x9cc00f8cd510ee 0x36be0a98908938f)) (q (w 0x11dc6d8c4711145 0x1d3c2d985f911f6 0x107c2e289c71b5e 0x15c445d85930ade) (w 0x171c2ec88b89b67 0x171e20f856f0bc2 0x36c623b847d1b61 0x11f4451877b16d5)))) (q (q (q (w 0x17845af477b88ee 0x36de39583909b6b 0x2ff6311862917f9 0x95e324864b04ae) (w 0x22c26dcc5370dc9 0x90c6c54dbb8876 0x36fe514898c9b7b 0x2d743248627094d)) (q (w 0x129c31f8924894f 0x14b4589890d00fe 0x120c3bd85c71162 0x22cc2ff85fb090a) (w 0x28b42d988b90ade 0x273c4a8871d16e6 0x2ee2253c1531662 0x18f449245c78906))) (q (q (w 0x14b4458877b0bf2 0x22e42b7882904ae 0x18ec1088b31139e 0x26b44778b73145a) (w 0x129c45985b302a6 0x9545fe892484af 0x129c31d821104ae 0x20a445989ad11de)) (q (w 0x8ea12bc1530b66 0x2fb40c7423b805a 0x12243d284a7835e 0x2ce41c7463f8bfe) (w 0x3244458477b8c42 0x191259cc52d0a7e 0x1e940d78b390d62 0x28b44c8863f0526))))) (q (q (q (q (w 0x1d9c3b6876f139e 0x33546ce877b1206 0x19342d98dbd109a 0x22e412b801f10ee) (w 0x8ac6bb42578ade 0x2ee614384710d63 0x173c13a89570b39 0xa345dc884d1b66)) (q (w 0x24843a388a30bf6 0x2dcc23b847d145a 0x95c2f18153127a 0x2ee445142758b66) (w 0x2f0c617894a92af 0x2aec04f4bfd960a 0xcbc5fe88630156 0x255a648c01f10ee))) (q (q (w 0x28b42fc88fb08ee 0x18ec3b2876d1466 0x16cc6488981051a 0x9d44e385e3109a) (w 0x95c2e285711176 0x9fa12bc5930ade 0x24346dd423b8476 0x14ec29b86ec84eb)) (q (w 0x93411584509303 0x32466c88357138f 0x22c25fec75917f9 0x14ec6dc4d778a5a) (w 0x95c4f688b69b23 0x36e639985749b67 0x111c263862317dd 0x2b4432385fb0806)))) (q (q (q (w 0x3322263c5e315ae 0x2fc26ddc6230c52 0x261e4f6898703fe 0x7de13f801303ed) (w 0x4c45f8c2c506d5 0x2fbe2428bee9b83 0x4d429086b106d9 0x370e6c88db88d63)) (q (w 0x9fa00bc01703e9 0xa7c6d94b119622 0x22dc2b781ff1ac6 0x36442b14db384ae) (w 0x363c1ba86609b8b 0x172415582ad1176 0x16f42d481e50626 0x15cc31d87350b62))) (q (q (w 0x1b0445b856f1052 0x36bc3b287770c9e 0x371e0a988b304ae 0x1e945dcc2a31771) (w 0x11f46e4c4891146 0x371c2f18ad708ee 0x35f43a38db310c6 0x372e0a98daf0e9e)) (q (w 0x8b42ed8dbb1b69 0x364434d81f70456 0x1ccc39a85bb0b7a 0x22e42b9863b1b8e) (w 0x35f44d7856f1052 0x22cc12b8daf0eca 0x372c42681531112 0x8cc58885fa9b6b)))))) (q (q (q (q (q (w 0x372c4268db50bc6 0x22dc2b78d7d135e 0x36bc3a7815304ae 0x18cc24286009623) (w 0x17ac32586471b22 0xcc4330460186ea 0x25e43304db5866a 0x8ac2ed85e112ee)) (q (w 0x21342f681e504fe 0x218c6be89af130e 0x1ccc39a86011b6a 0x22cc44488b90ae6) (w 0x22dc2b7888b1052 0x1ddc3a7815304ae 0x1806588832f1b5e 0x73c4d7cd9116bd))) (q (q (w 0x12141ba85bd0c66 0x2b5c26389770bf6 0x1ddc58886010bc6 0x22cc4448daf0e9e) (w 0x18060a982571052 0x15b2588c77b0c71 0x75c2288dc78456 0x16a40f28b1117a2)) (q (w 0x36bc3b2863b0b62 0x15bc45c8dbd109a 0x21dc0a98257116e 0x31e44c64b118c02) (w 0x2ee4426827f0456 0x228c3d285a903ca 0x11f424483710b62 0x2b5c26385fb08ee)))) (q (q (q (w 0x1d3c3bb86ab0e8e 0x178c484864f16e6 0x22dc2b788b31112 0x180443b815304ae) (w 0x17ec2f58db4898f 0x16a42f685b110c6 0x15bc44588291166 0x17b61978257116e)) (q (w 0x1aa413f89c70475 0x36bc3a785ed03ca 0x36f439a884d0d46 0x131c45c85731622) (w 0x95c2b7860110ee 0x17dc6e244c782a6 0x1ccc31d85ed8b76 0x95c45988890ae6))) (q (q (w 0x1d9439184c702a6 0x18844d746019b5e 0x18ec39986170b76 0xc4c45d85750556) (w 0x21dc14481e50b92 0x95c2b788b31112 0x1b042f184c7051a 0x218c0a986010c9e)) (q (w 0x18066d787651b66 0x1f9c6738ba91009 0x1a146e08caf027a 0xa1c1b5823d131a) (w 0xc640f982ab015e 0x218c30081fb0626 0x1c8c14688b51b66 0x16c42d481e50bee))))) (q (q (q (q (w 0x54c32786c10c76 0x15bc2638daf0eca 0x247a300c257116e 0x1804426828f1b76) (w 0x20a4459863b0b7a 0x1d94263815304ae 0x363c1c746019b5e 0x324432382ab056a)) (q (w 0xcc46da82550bd6 0x21dc32788630cd2 0x22cc1398dbd130e 0x54c45b856f1052) (w 0x18041088daf0eee 0x1cd435188b9098e 0x18d2351c2570ae6 0x1aa64bb85f38be6))) (q (q (w 0x1f1c3548dbf10ed 0x36ec33088630672 0x1a8c426828f1b6a 0x20a445985730e6a) (w 0x36bc3bb876504ae 0x131c3008211065e 0x2da423b8dc88d47 0x2dcc3a385e3127a)) (q (w 0x95461b46a982a6 0x18cc5af86471b22 0x18d24d7c2110b76 0x1aa4426828f1b76) (w 0x222435185e3135e 0x54c12b88291166 0x36bc3bb87650e9e 0x131e26386010422)))) (q (q (q (w 0x2fb4342833f04f5 0x22d42ed8241194a 0x21dc12b88b70ade 0x21346ce8cd5003e) (w 0x23c431f4601898e 0x21346ce8cd50c76 0x23bc31c46a3898e 0x3644354c6450efa)) (q (w 0x18042f086a30b76 0x22246de8cd50ef6 0x7c43b856f1166 0x15cc39988b9098e) (w 0x2ce435446a384ae 0x1a8c14987a5035e 0x1dec30085e11b3a 0x22e46de8cd5109a))) (q (q (w 0x15bc263801f10ee 0x3674229863e8d47 0x36f466a884d0ef6 0x131c00f88771172) (w 0x1cac4c644538ade 0x1e044c885670326 0x114c2dd8d910c8a 0x1ccc32688b31112)) (q (w 0x17846ce82570ae6 0x3354426877b0c02 0x7c43b88b91b7a 0x1a8c197856f098e) (w 0x3441c0827a88a7 0xce40d787c70756 0xa3c14986610f4a 0xcbc229828d0522))))))) (q (q (q (q (q (q (w 0x213466a8d9d0d46 0x22e42b98dbd0e6a 0x15bc41488b51166 0x7c43b8257116e) (w 0x6543d24453898e 0x27c0d681af0f8e 0x7c43b864d0156 0x68459f87e68c03)) (q (w 0x19143c089910ace 0x6543d281af1672 0x21346ce8afb0f8e 0x15bc30089870ef6) (w 0x21dc3268257116e 0x114c2f184c7003e 0xa5c14a8dba8c03 0x2aec0d787a5152e))) (q (q (w 0x218c055809f0326 0x7c43b88291166 0x158c2fb86348c7f 0x1e043be899111de) (w 0x1e940d78b390c8a 0x1dec4268d9d0526 0x178c300863f130e 0x95c45b856f08a6)) (q (w 0x131c00f88770c9a 0x114e09a8b5284af 0x131e32c869503ed 0x14fc45884530fcd) (w 0x1472229c5270a5a 0x1f9a28ec8bb071e 0x43c13a4601826a 0x11c420f85d706da)))) (q (q (q (w 0x18fe2d2847284eb 0x166a34ac4bb1561 0x1a8e5b989211a9a 0x1f9a354c9ed10c5) (w 0x14b429f88b1154e 0x1e064c6877b8a4e 0x1d924d7c52f1795 0xdc41d547418e82)) (q (w 0x14743ae8b30938f 0x2012588c15304ae 0x43c5738123179a 0x8ac20f88b11342) (w 0x1abc1438b2316d6 0x228a4d0c78102a6 0x2c443c089a1199e 0x1a123c0c98710c6))) (q (q (w 0xbb404780851816 0x1f9c0da83ab1952 0x26343c0837106ee 0x261c4318b1103f6) (w 0x2ee445147818512 0x1d1c56b847708fa 0x22e42f18d7d145a 0x17324d0c1530f02)) (q (w 0x8ac6864ae78e8e 0x22e41438b118bc6 0x268443b8dbd1673 0x228a4d0c15304ae) (w 0x2b4c23e83d9129a 0x95c51689210bfe 0x25360a98b730b66 0x64c0ce895b1009))))) (q (q (q (q (w 0x2ea6296856896a7 0x26343bd8b530ad1 0x25443ae89910a3a 0x54c12b8b539662) (w 0x1e94244898710c6 0x21dc4a688b71342 0x12243fb88b91b7a 0x22dc0a989a10f4a)) (q (w 0x1fdc45c49a1929a 0x1e941408489177a 0x268414f82a31ac6 0x26860a9894d116e) (w 0x2cc43ae851d0d51 0x26842bc825702a6 0x255a354ca9d10ee 0x2dcc23b847d0e8e))) (q (q (w 0x1aa445c85e30fee 0x10ec63246a982a6 0x312c29b856292af 0x26444d0c5ff0bfa) (w 0x22245b98951145a 0x1e9424481531052 0xa6c34282db0546 0x22da354c6a9053e)) (q (w 0x2d4a354c6a9129a 0x1e0443187a50912 0x21dc0a98257130e 0x1e06354828d153a) (w 0xc9c142823f1a8d 0x183443182ab03fe 0xe3c598875d0a3a 0x21dc3c085791176)))) (q (q (q (w 0x54c12b88b5153a 0x26023c0c6a9051a 0x1e0459c494d8cbe 0x1aa4146815304ae) (w 0x16cc0a986a28f03 0xa343c088b704ae 0x308431a46a38d52 0x8242ff85fb090a)) (q (w 0x22242d48d630b62 0x6dc58e46a99052 0x1e942d3806d00de 0x17ec23b84890b62) (w 0x17840eb82710bfa 0x9fc11585db08a2 0x193c35586a903ca 0x26b44778b73145a))) (q (q (w 0x9fe0a986a3109a 0x1e06193832f0c71 0x158c1b8847704e9 0x273c4fa84530c92) (w 0x21dc1c789511322 0x54c598875d0a3a 0x11f44d0427584ae 0x222415782751146)) (q (w 0x26445b98a2d1052 0x1d7445d860d12a2 0x95c1c781531662 0x22c4296856284eb) (w 0x264431f8a8b08ee 0x218c3c085a512a2 0x22ec30682ab04ea 0xe3c12b8b310eba)))))) (q (q (q (q (q (w 0x54c4d688ef0af2 0x1e942538804855f 0xabc451804d00ae 0x9fc2bc827510c6) (w 0x2b1a13fc6a3109a 0x2f2c087819302fa 0x10ec458852d121a 0x2cc44fa85d9083e)) (q (w 0x35dc5af44a782a6 0x198228ec38f1802 0x114c4c0887712ee 0x17842fc85bb0ac6) (w 0x20a44598889094e 0x2cc44e78b73145a 0x114e0a989511322 0x26343bd8ae50c89))) (q (q (w 0x17d424184850a3a 0x20a4459888908a6 0xa440a98b31139e 0x114e351884d051e) (w 0x6bc60c841d00e1 0xf6440285a7125e 0x129e45a88dd00ae 0x17bc2fc83cb0ef1)) (q (w 0x177c2ec82650bc2 0x228c23e84a7083e 0x1c0c516888b08a6 0xa4c3d2815316e6) (w 0x114e351884d04fe 0x14dc16f8aad0949 0x17cc5af86470a5a 0xe3c5f1860d0102)))) (q (q (q (w 0xa3c22985791176 0x273c477827f0522 0x22cc59889ad0eba 0x21340a982571052) (w 0x10ec51740818d46 0x114e610892484ff 0x129e2ff85fb090a 0x2cea28ecdb50dd9)) (q (w 0x189c1f484850e76 0xf7422945f3924a 0x7bc0f485f311f6 0x26442e38ad30b36) (w 0x2dcc4a88a2d1242 0x95c41488b31112 0x16cc351884d02a6 0x20604081e9916e))) (q (q (w 0xe0c568853f0fcd 0x180445841ef86e2 0x158c1eec52d0a7e 0x8ac0f7836d1b62) (w 0x2c6c2e68877083e 0x1d1c4e789911b42 0x178c5b98b3112a2 0x1a8c426815304ae)) (q (w 0x108c1c9832888a7 0x1aa4122898d0402 0xabc15282a7177a 0x11f424488a30f4a) (w 0xe941d0828d116a 0x28b422988b90102 0x1a8c4d688ef16e6 0x8ac52b45f382a6))))) (q (q (q (q (w 0x2041468bbd0d52 0x193c35584531172 0x26b44778b73145a 0x17d60a986a3109a) (w 0xca402b8bed1009 0x228c30688630556 0x15e415788bb04ea 0x16f42dd8c210bea)) (q (w 0x22242f985ff0bfa 0xe9414682571052 0x28b422988b90102 0x2134598875d16e6) (w 0x2060f481530d46 0x12143728d911721 0x1ddc3a785f90b8e 0x25dc0e741e98bda))) (q (q (w 0x28cc4c8877703d2 0xa3c2f18da10e92 0x9d61668d8683d3 0x2a7463d829b161d) (w 0x27c51282750afa 0x9d61218dbd11b2 0xb346c28bed1295 0x114e0d08d56855f)) (q (w 0x1f9c2f6c12d14d1 0xabc1c784530be7 0x33546ce8afb0f8e 0x7c43b8275109a) (w 0x24543f342af8102 0x64c0d781a90f4a 0x7c43b80ab013e 0xe04692828488a7)))) (q (q (q (w 0x28944a784df0742 0xf741b545f5859a 0x28cc3bb81ef0c96 0xb342fa822b0b9a) (w 0x178c00f887704ae 0x20415788b908a6 0x23bc0f2878083df 0x22dc3be82ab132e)) (q (w 0xe3c4c386470eb6 0x95c0f788bb0afe 0xabc45c84530bc6 0x6845b241ef8102) (w 0x367457d87c70be6 0x178c22981ef109a 0x7c43b82af1172 0x188c53a41ef8102))) (q (q (w 0x2a5c1bd83791996 0x1f1c11585e312ca 0x236445c87a50fce 0x6bc0d481ad1576) (w 0x2ac04f82750326 0x20a4459886319aa 0x20400f88770c9a 0xe946a342af83de)) (q (w 0xca4044898c87bb 0xda41b5823d07ba 0x20400f8877116a 0xf7615781ef06e2) (w 0xf74229c2cb0391 0x20400f88771116 0x4dc4c643dd855e 0xdc400f887706d6))))))))) (q (q (q (q (q (q (q (q (w 0xf744268d9d03de 0x6bc1d545f38102 0x18e43d2832f0846 0x29044c8876512ca) (w 0x22ec1c7860d0ec2 0x1f1c2f982ab059a 0xf744268d9d15f6 0x21dc0f78371055e)) (q (w 0x95c040801f0c9a 0x47c32841ef916a 0x178c5738d7c84af 0x273c4fa8a38855f) (w 0x17ce5168d7c87bb 0x19422fac4891751 0x26442b34601818a 0x44429f83590da6))) (q (q (w 0x18fe2a9801f06ee 0x7c091852d1329 0x14bc61445538aa6 0x1aa600f8ab68d47) (w 0x1b4e4738c1708e1 0x228a39dc01f135d 0x79c189475b80ae 0x60418d4761866a)) (q (w 0x34545ca86468ef3 0x196408d82568ef7 0x1de41ba81eb03ce 0x1b041af835714be) (w 0x79e00f864f0cd2 0x2b020f5c0bf0c01 0x308212bc01f0466 0x1a442b946018522)))) (q (q (q (w 0xaac12b46918cb2 0x15cc312860c8f03 0x1972312c733039e 0xb4a3e3c053009e) (w 0x354440242d38126 0x21363e381ce9053 0xf76296812307b9 0xf72431c57911e5)) (q (w 0xf7600f81231382 0x9ae12f826b0bb9 0x17422eec23306ad 0x228e2b88b310e86) (w 0x266245ac01f1211 0x105c08248d983f2 0x239e31187f2882f 0x4a235ac6b50579))) (q (q (w 0x13b2094c6570cf2 0x1ad247dc3af0766 0x192203ec1c100fa 0xa7414346b58a5a) (w 0x122423e87a2922b 0x265e1bf81e2932b 0xa624d0c4a116d9 0x22ba4d7c53f0572)) (q (w 0x11fc45249c180ae 0x28962b3856b0a5a 0x1ed2517c52d175d 0x24cc3fd4a3980ae) (w 0x354405e87b49267 0x15c3e24a5789c6 0x2a5e1508c0c94bf 0x2342556c1e319ed))))) (q (q (q (q (w 0x23446ba4ab79442 0x2b0602b8d2e9577 0x212c42c8bb310a9 0x303c6664ac7909e) (w 0x14b43d34ae588fa 0x14f429c86ec9673 0x14f602487a68a73 0x1ff25a9c0491671)) (q (w 0xfea5b6c87500ae 0x7f44cc4b918556 0x16242c28634972b 0x22c406488649753) (w 0x2ebe08e86bc9163 0x2ece1de83b70b4d 0x2f2c4fa84450a21 0x325e6c52b1662))) (q (q (w 0x48c42d4c0d8012 0x305e0998826981f 0x30661de83b71431 0xd061a082c30ba9) (w 0xfea614c5a50e41 0x8408143fb856a 0x195c33c8126986f 0x19e60f2856c824f)) (q (w 0x3522648c47b0ac5 0xb1c1b54ca583da 0xe1c1c28ca2995f 0x33562f188ac870f) (w 0x230a67bc0090de5 0x3340e54d0d8a5a 0x351e2bc843c9a4b 0x278a291c5270a45)))) (q (q (q (w 0x144a6a4c2ab1b6a 0x2ab26bac121085e 0x65c3ef4d7784be 0x229402b88069b0f) (w 0x36c6622887e9b1f 0x36ce0cb819d0f25 0xe326dfc19d0f3d 0x7741544bcf979e)) (q (w 0x2abc3ca4dc583b2 0xa4c3d14aaf9b66 0x27c6a58d3e9b67 0x2ab26e4c755035a) (w 0x2c9a6e5c4510b1e 0x6743d54dcd832e 0x37461dc81d09b9f 0x1c026e9c5711a29))) (q (q (w 0x1e426eac71d16a6 0x244174dd78092 0x1e441528cbc9bb3 0x1eca6edc19d0336) (w 0x1f526eec19b032e 0x377e6ee87b50342 0x37626f0c08b01c1 0x1eac6064dd9917e)) (q (w 0x1ecc0d28792981b 0x68467b4d6d9ada 0x9945c94de3997a 0x14fc3f24265987e) (w 0x1eaa61fc0571727 0x15c4524de58092 0x6740d287b49bcf 0x1e540cd87909bd3)))))) (q (q (q (q (q (w 0xc746b14deb9bd2 0x37be2968cce9bdb 0x37c63e281a10fc9 0x2ce40d2852d0f91) (w 0x2aea3c6c9950f1a 0x6843f64df39616 0x23126f1cde3197a 0x22343f4882d0572)) (q (w 0x1e8c66588aa9beb 0x33543254df78f8a 0x14b457f890a9bf3 0x37f607083289bf7) (w 0x13c029811b1299 0x20944538aeb090a 0x36744844dff910a 0xa941d54e018e46))) (q (q (w 0x2aea702c1b51c07 0x270c55f4e078712 0x2afe05c89ad15d6 0x2e45accb591359) (w 0x17fc62585fc9c13 0x38362f886349c17 0x383e4d688ef16be 0x2d66488847716b1)) (q (w 0x38461c583891bb1 0x37ee43a8dfb1149 0x343467ec29319f9 0x2b8c5754e139672) (w 0x2afa571cd9d00ae 0x2afe0cd8b0d0a4e 0x2f9a70ac57917f9 0x367455f4e178702)))) (q (q (q (w 0x66c4e58de6957f 0x66c6ce8abf16b2 0x108c5c24abf8172 0xcac6f083269bcf) (w 0x2e542be4de183fa 0xc8c5524e1983b2 0x15e46b18b8b12ea 0x60a70dc4b51442)) (q (w 0x146c087852715fe 0x7141934aff8a4a 0x387e6d28e1d984e 0x387c710c2cf0391) (w 0x2df2711cda51c3f 0x202712c3cd09ae 0x389e55f8d9d1c46 0x1702714cc590a0d))) (q (q (w 0xc7c1fc4e259c4a 0x3694712ce250c32 0x136c58b4e2b896a 0x1862716c5c107a2) (w 0x38ac70d8e2d1c42 0x389c6d28081096a 0x2442713cabf1b3a 0x2afc3ad4e2b88fa)) (q (w 0x38be4b5832a9c5b 0x38c61a181fd1712 0x2bc06d8dd115fd 0x12d46d28e3107f2) (w 0xd0c7118e2c9ba3 0x38bc5c24e279c4e 0x13442e04e2d840a 0x186416781d29c5f))))) (q (q (q (q (w 0x38b419f8b0f1c5e 0x24a470d8b211b4a 0x2e7a70dc4b50876 0xfd433580db0396) (w 0x25ac5524e2d965a 0x25d63908b8112ea 0x288470d8da51c5a 0x13443184e1b896a)) (q (w 0x13446c981ca89a3 0x12d421d89291642 0xd0c6d28e2d12ea 0x12d45108e1b03b2) (w 0x2afc1398e2703de 0x2db44858d8e89a3 0x339c2b3872f0d0e 0x26745fc8d8e92eb))) (q (q (w 0x339c4ba85670e46 0x159c5128b3897f3 0x14b40918a1a944b 0x363e0cd8dd9192e) (w 0x386e19f87731a3d 0x37ee05780571bf5 0x7146b14e278652 0x369471386131c5b)) (q (w 0x134455f875b0972 0x10540374e2f8336 0x13cc54785ad0076 0x12e46d281c5065a) (w 0xcb43098dec865b 0xcfc1d383a51b1e 0x1d6c24a8bf91c5e 0xcb60cd8abf09a2)))) (q (q (q (w 0x13f2702c38b1c09 0x38c61958e2f8b4a 0x25d4719ce05151d 0x38c41f98e2892eb) (w 0x25d405784fd09f2 0x288471382c30ee6 0x123c0388a8e9c4f 0xf341e880291c53)) (q (w 0x38a2718c6190b82 0xfcc58e850707a2 0x38c418f84fd09f2 0xcb471383a7074a) (w 0x2afc268875b01ce 0x38cc6c7432d8336 0x25d21f9c19b17f2 0x28841fc8773015e))) (q (q (w 0x2e1416183f3092a 0x2afc268875b04e6 0x366a1f9c32d0336 0x2fe40548a8f028a) (w 0x39c24a84b9095a 0x66c55f84d10eb6 0xfcc1ce83a7067e 0x369419683f31c4a)) (q (w 0x16ba054cabf0eb6 0x2762196c61309e6 0x37ec19483f3859e 0x1d6c05489758686) (w 0x2a62688abf0336 0x230a3adce130acd 0x15a22a9c8810aa6 0x288633f872316a6))))))) (q (q (q (q (q (q (w 0x14f6510890b0a79 0x1e7c709829304b5 0x105447b85530a7a 0x2e141fa847308ee) (w 0x2bc0cd81c904e6 0x134405481ef01b6 0x19aa20acda5157e 0xf5c256861909ae)) (q (w 0x2b6c239844d091a 0x13462c9867b07ea 0xcb42d68d130cd5 0xcb61fa84d10646) (w 0x105419681c91709 0x7bc13980db1b4a 0x13ea196cabf0152 0x19ec3098415973e))) (q (q (w 0x13462c98b2d07ea 0x81229ec8f508e5 0xcb4194832b09a2 0x2a455f827303de) (w 0x2c7c20d84fa865b 0x74c68f40298052 0x369419f831f01b6 0x198c2bc86b689a3)) (q (w 0x162c1f787208aa7 0x13441f986630aa6 0x3674139832d0102 0x21e2054c0a9157e) (w 0xcb668685dd0a5a 0x1243d381230f3d 0x36c0e843f38306 0x367404080a909a3)))) (q (q (q (w 0x7122a9cda5157e 0x154c194832b059e 0x2a66d280a90686 0x154e0ec88391711) (w 0x72a2eec33f1a3d 0x17740408bfd184e 0x72a41cc2cd1c2e 0x12e441e4a2181b6)) (q (w 0x288452e85a509fa 0x16e404084df0e42 0x9cc05482cd1072 0x3202054cabf1b3a) (w 0x159a41cc53f0222 0x2d4e4878b1f96a6 0x159c2b5847d1725 0x2fe658588ae9713))) (q (q (w 0x10561fa867b0829 0x320647389030fdd 0x344e23e8dff10e9 0x159c2b5847713f6) (w 0x347e0cd8d9d1c02 0x38042b38d130ad5 0x30bc3354d139b3a 0x164c1fa867b173e)) (q (w 0x2bc68f4d8f9ac6 0x92621d82489a3f 0x9246fdc9cb105d 0x15f40cd8d9d1a26) (w 0xf42204dff84e6 0x147c3ad81b500d6 0x11c42798b1d1a56 0x149c087899108e6))))) (q (q (q (q (w 0x2c34575895108ee 0x347c6ff8d131222 0x66c07380af01b6 0x2afc6ce80810152) (w 0x2094442894c8883 0x15ac23e8485114e 0x2d4027890f0ace 0x36740cd8d130162)) (q (w 0x13ec266853c816b 0x39c05a8b2d07ea 0x110455f8d9d0102 0x10562c984148a7b) (w 0x214195839d02e1 0x2d8c35b8205011e 0x149c5a98ce7036a 0x1ada4a6c273161a))) (q (q (w 0x25345b18799069e 0x2a40cd8b0d0a4e 0x9cc29e84411b3a 0x11060ec8b94869f) (w 0x1ec43cf85e31ba5 0xedc0e8453d8f5e 0x25361a780db08e6 0xcb40da837102e1)) (q (w 0x147c69584510eb6 0x23c0428799048a 0x25341948b630556 0x11dc4c886690a4e) (w 0x24444a8864f161a 0x66c6ce8081016a 0x110470c81d7157e 0x9cc054834f0686)))) (q (q (q (w 0xcb61228450816b 0xd3e197805717f1 0x36c28b8a211c59 0x5041dc8afe8eb7) (w 0x38141b58c2f038a 0x358c1918ac10702 0x9cc3ad857f0b72 0x2bc54780db1b3a)) (q (w 0xc845108d628eb7 0x27740e243218eb6 0x1d6e19482cb0656 0x34ba3ccc58d0b4d) (w 0xd3c3ad494d9c56 0x2d46ce80810642 0xc860cd8abf0152 0x2b060408a211b1d))) (q (q (w 0x175c60f83670981 0x29cc2368af7063a 0x1d6c28388f5073a 0x2cb427d857f099a) (w 0x2b0404083f5082a 0x2afc0738d9d0642 0x74a190c0b50152 0x381461f43678a2e)) (q (w 0x25344888b0d132a 0x9cc0cd8b85057e 0x2a405a8d9d069e 0x240c464434f8642) (w 0x11b615f8b4315c2 0x23d648b8ced1205 0x2d0c57089251191 0xedc0e34ac1857e)))))) (q (q (q (q (q (w 0x11dc087847306da 0xe04057891115d6 0x2bfc102832a95ff 0x2d4e5c282cb1582) (w 0x276257fc0db15fd 0x37cc57f86b70596 0x2045a9832f067e 0x36741398321069e)) (q (w 0x2d40548abf0336 0xe0c0da83aa8643 0x1ade4878b88869f 0x367454782a7069e) (w 0x9ec50584d0921f 0xd0c0ed81d703fa 0xc841a1890e89a3 0x34aa487c19b016a))) (q (q (w 0x23d427982a7069e 0x1d94087804908e6 0x2c344848aeb08ee 0x27661a180af1222) (w 0x276419482cb1079 0xd0c04084d1121e 0x2afc0cd8d9d0642 0x13ea040c0b50152)) (q (w 0x78c5ba40a987ea 0xc864848a4c816b 0x13e427e840d0a0d 0x20f62d9832089a3) (w 0x243e43f8ccb0f3d 0x21e24ecc3b91269 0x6d40b84a4d99a2 0x2bfe1538de6957f)))) (q (q (q (w 0x2044018d9d1c55 0xabc2dd8dc296a7 0x8cc23e893d199e 0x36742c983f7101e) (w 0x2d8e30188090ffe 0x333c484863d1245 0x248e23e85b3124a 0x1ff44918b631019)) (q (w 0x32a25b1c0811b3a 0x2b3c1d54b759bda 0x110431a8d191896 0xce429b874f0eca) (w 0x2c2c6678909065e 0x20345b188110c46 0x64c6ef847d1246 0x1ffc0738d9d16a6))) (q (q (w 0x2b3e04088030fea 0x2b4432283751b75 0x28b44e78da112f2 0x1c8c39487251466) (w 0xaba5a9c5e30ace 0x14ec29b891117de 0xfdc407823316a6 0x1fd43ff8d9d0c06)) (q (w 0x73a5b1c5931012 0x36445b0864706ea 0xce424285370eee 0x244458689090676) (w 0x1fd43ff86231616 0xa3c0e74b959012 0x1d3c19d8d051b22 0xc84314863d090a))))) (q (q (q (q (w 0x24944888b0d1212 0x20445b1880d0b66 0x1fd43ff8d9d172a 0xa3c0fb4b639012) (w 0x25dc39a869b0cc2 0x1d3c3bb857512f2 0x193c48482af0d56 0xfdc40785e30466)) (q (w 0x1fd46ce83010c06 0x158a1fbc5931012 0x2e564a889911c1e 0x14dc2b08b610bf9) (w 0x16ec1d5828d172a 0x1d9422086351a32 0xcbc19d83390e9e 0x20443118b0b1212))) (q (q (w 0x1fd43ff8d9d07ee 0x1ff45b181931bbe 0x328a5f7c0e70102 0x306a5fccb850586) (w 0xf6454584731a2e 0x17bc0aa856f15a6 0x1e042a94c1b8d5e 0xeac1b88c1b101e)) (q (w 0x20447028bf9054e 0x188c4c88ad9065e 0x24944a889ad0642 0x1e545f7880d0b66) (w 0x2d8c0c98ddf1bd2 0x39c6ce8273159e 0x71a3c0c0810ffa 0xda41948acf8112)))) (q (q (q (w 0x20041668bfb06d6 0xa3c12881f696c7 0x2d840e786470d32 0x1ddc24285371b22) (w 0x2c3419d83390d56 0x2c2c32789091222 0x1ffc6ce83010c46 0x2d8c40888090fea)) (q (w 0x7de2c980810f02 0x328c1b48dc1038d 0xeac15282a70846 0x377c6f483830f2a) (w 0x202c07381f70326 0x39e3c080811002 0x20340fbc6231249 0x36745b1881101ce))) (q (q (w 0x203a073c0810f02 0x38544a7856f1622 0x367458588110eb2 0xcfc6518381065e) (w 0x20407387810686 0x2f9c39087588677 0xcec58588110d33 0xcfc1a18ca30702)) (q (w 0x2046ce80e7065e 0xe246ef40818f02 0x15e419640e7997a 0x1ecc155863e8677) (w 0xcec0ee8e0509be 0x9cc2bc80490f22 0x388c6fe47598f7e 0x1f2465e8aa70586)))))))) (q (q (q (q (q (q (w 0x1ecc293852d1c0a 0x12441c8b530f22 0x1f2c2c987590fa2 0x1d6604087bf0f6e) (w 0x37846458dd112e9 0x1e060fe8d9d0af2 0x6d41d5837104ad 0x1f440248791054e)) (q (w 0xaac31f87b30f02 0x1efc3ac81fd064e 0x8cc33c47598102 0xb0c3e8828d064e) (w 0x39c65e833b0756 0x2043df8d9d04e6 0x19e66ef8e050326 0xdc419d82570fa1))) (q (q (w 0xa9c19383ab0556 0x1e44702867903fa 0x1d640c9819d1bbe 0xcee04082730f7e) (w 0x2c3c26f8de50ee5 0x36745ac8ae28cf3 0xd861b089108eb3 0xabc2b6856f1b59)) (q (w 0xaac3bd47818466 0x2cc412b87770e86 0x1dee1d583711212 0xe424bac38d0755) (w 0x369419d8ae39286 0x27664ec84748677 0x25dc15885e30c49 0x1b1c0e6c33d039a)))) (q (q (q (w 0x18d42dd85bd1b22 0x2e543b287770eba 0x188c58589091662 0x1edc3e087bf0fa6) (w 0x2bdc58f46c78f96 0x24443918477132a 0x26645de87691212 0x9cc1548dc504be)) (q (w 0x40c0578aea8ed3 0x5dc0b88061021e 0x26640f181c49623 0x149c588809d0146) (w 0xeac3b48e05161a 0x5523b4c1b30882 0xe241c58b0f1b96 0x9cc220876916a7))) (q (q (w 0x2042c9833b0d8e 0x2a3a3b4c3011b3a 0x188c5ca8b390876 0x9cc15487b104d6) (w 0x34940814be79b3a 0x2fbe22e806102aa 0x188c17f82c10ddd 0x2c22160cb950c42)) (q (w 0x149c1604b09819a 0x38140518bef02ee 0xeac3b4819d17ce 0x1b1c0d9827316a6) (w 0xc046ce80810b26 0x2ef2160c33b0882 0x266458781e51b8e 0xa345f38e050582))))) (q (q (q (q (w 0x9cc2208b530756 0x164c19d86c70366 0x6741808d9d0102 0x14fc5ca42c18ed2) (w 0x3674024879319da 0x1c8c6018b888ed3 0x11dc5868ce71212 0x2e261608d9d1222)) (q (w 0x158429b874f1c15 0x33dc5ca82db1212 0x1fb43eb87e111ce 0xa341528b89032e) (w 0x1da40db84410756 0x164c19d86c70582 0x2e261808d9d0102 0x1754057875903dd))) (q (q (w 0xd823acc2ef1aaa 0x36743ac838d04da 0x9b61d08769036e 0x312c6c882b10c49) (w 0x2e1c32385bb0bd6 0x1d943bb875d0c6a 0x14dc4848b310e9e 0x1f844738b5d0ac2)) (q (w 0x1fcc3ef87d70fd6 0x2e241b8826d032e 0x2042c9833b0d8e 0xb042e283011b3a) (w 0x31cc1db81d284db 0x11dc4ca852708e6 0xaa44888b0d04d2 0x325a158c2731b3a)))) (q (q (q (w 0x2c440518cc50466 0x3814586856d0a4e 0x7941d5828d0562 0x1104136857f1ac6) (w 0x164c19d86c70366 0xac61808d9d0102 0xe2c6628ae10f0d 0xac4160c3710712)) (q (w 0x367419d826d0882 0x1e7c3c087ae8563 0x18962f186f686c3 0x2e525c3c5610bfa) (w 0x1d3c5848b870c0a 0x1e0464b46059212 0xd847028605198a 0x6cc22083ab051a))) (q (q (w 0x110415882c1033a 0x2042c9833b0d8e 0xac613683011b3a 0x14fc3f887810fbd) (w 0xeac3ac8bce8583 0x244423b82c1051a 0x1da40db8441161a 0xcec363826d0562)) (q (w 0xc046ce80810b26 0x1ddc53183aa8583 0x178c3c08909051a 0x65c3f887df11ce) (w 0xac43b481b70582 0xcec22086c704da 0x164c0408d9d0602 0x1a044d1874c84db)))))) (q (q (w 0xb066d283908563 0x2c241c8433b9286 0x18160108abc86c3 0x375a340c28d0755) (w 0xa4c2ff47598102 0x2c7a531c5b30912 0x24244ca87230876 0xeac154826b1222)) (w 0x7440d9827316a6 0x1e9a55ec9431b4a 0x2c7e20f843b1baa 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073939),(6,9799073808),(11,10847144907794660253719),(15,516155),(20,7932933209995349246089),(47,386607293668168819817382511580898167783441),(62,282270278373146871828672757766),(64,824245599536013337),(79,102816552321087),(84,1040450275608486038),(85,12215107647),(90,1026919682631073959),(110,13355924648408021327914),(115,57128091413444193608278040),(116,95663820357678),(147,1338782645162543749576811622776838),(148,1825580289944514897476308764278790),(168,703177750965524787600633831443),(169,95),(170,8707921672960638042284),(189,127006881923177),(202,486440440023949329),(204,65289927304997658451706002),(207,381132867843024945416319464148066944294922),(213,87421443293329),(221,1196067),(226,13020487826),(227,13020520594),(228,13020586130),(229,1859730),(230,36907153987862764770594145870674396140674992062488),(231,14905419600110310195234),(232,13020504210),(233,13020536978),(234,13020602514),(241,107214464712872),(243,16617256657240110539194005292897812511),(244,17780452927248274859062248871077150754),(245,117570471175457090184601610),(247,1753174),(249,8412566580757278351528),(250,10847144907794660253702),(251,63228831580222),(256,100067236446375),(257,1035927981531660455),(258,126455515512999),(259,126456052383911),(271,12416573609),(283,118209916428351),(284,10994736874783114616842),(285,6126025544605040431963892701560870),(290,102266259734699),(291,128654538801323),(292,8670987648569691291822),(293,128655344124075),(299,3948026603128125538351),(301,481935743032623136),(302,128452353101016640017219596),(306,1094503917571096749),(307,12685009069),(309,129206173704365),(310,571984519989683831984670236703),(314,129205167054911),(316,10603716638),(317,69823878640316744065187990),(319,129207784661199),(332,1585317650597388305),(343,481939042507120682),(344,10588913015908158644250),(348,874020428042555576863294767133),(349,11289920813158069854226),(350,11289920815357093109778),(352,133603012305042),(361,950361788171845811),(362,1089971177462849682),(363,1089973376486105234),(364,1089973376620322962),(368,12215115830),(372,6899911046514726871070),(373,111829918476942290041921591),(378,102816753819818),(388,3468402267056396288026),(392,106691504051670805771706423),(400,57180913385528),(406,1058470169729679532),(413,133603012305049),(416,1094492919233421465),(423,842274297200484497),(430,842273196547989558),(431,3468267141473241481242),(432,873799495062036633),(435,129205167038610),(451,6973711525362110013470),(455,133055269216342),(456,106664977424530),(457,846779546229465235),(461,15089720410960399024158),(479,12027736546106740891654),(480,12470512451469747757074),(481,14794739153262386675778),(487,873798944769171607),(494,1032536902406387905875705028639),(496,95668182589486),(500,247614002861602096447494873094),(501,12027736546106405347334),(502,6775131975356348764950071230414920),(503,1040456872678252694),(505,47524322875161557932398246693529968662),(507,601708681310997509835640397854),(508,1035946125889749142),(509,4243174508307478405146),(516,1094478076094660755),(519,7674750867601494474897),(522,1040455773166624918),(523,65289705903524282327285908),(524,1094503917571219657),(529,8412557571359201697937),(531,15638143153),(534,1540294300586926102),(536,12175256455500821782538),(537,262473514573395310948597170186),(542,8707921672962785788108),(543,128656686547147),(544,8929264565456276480169),(548,463921342845231121),(549,128452353245149422426865676),(551,1026942225639629000),(552,129207784276138),(553,106665178751155),(555,3468267142023601274906),(558,15906209933),(564,100949253964441708053258310),(565,571997214079742695763330039974),(566,931004058041037199443251003560),(579,259998541189180248672323338274),(587,1094493471136735379),(591,133056342933609),(594,12470404365078758055954),(595,7464184256805294215343989623947298),(596,1094495119531794579),(601,34760565381074805980643366),(606,981902380739747986),(607,1089988771796639890),(608,1089990970819895442),(611,3367551376800435427685103380448792050972033058),(613,1878064824006098994),(616,968390482211307670),(617,13892198475),(623,133605830852786),(624,102816283861146),(626,1540294300586926150),(631,1026940026482221263),(635,68916704763853643288092819),(642,1026919682832433320),(651,15772180667),(654,2028448957264014187374391855513634),(657,986403780672307293),(668,15052993575241854238749),(670,896341737088615979290546528272),(675,14832844956),(676,11745468586),(681,1094503364593860777),(682,124829265653053476420935767),(685,522474737688510496),(686,1540278906819895327),(687,225331384312137681361747558431),(690,2332709864955979300660652827475993),(694,3468267135425726201894),(697,194620672491619),(698,194621209362531),(699,194621209395299),(701,7674638261117061898385),(702,16242229475),(703,16242262243),(707,125356406612143),(715,1504258906229694538),(721,15637995687),(730,1612380482799722594),(732,1053945129424298158),(736,16443408569),(737,15638003880),(739,24696913997),(740,11437499272096421175334),(745,10671570977),(746,968375087236792473),(750,1094476426558980268),(758,12550660253),(759,15906472108),(761,24763940923),(762,1585318751988088849),(768,35365101938231432385519650),(770,761196308224680076),(781,6789226076824514396306),(786,15704670317),(789,14698143901),(790,16443654356),(791,16443654324),(792,16443408564),(799,265739867953291293),(801,1099011914909573335),(807,28991799358),(808,14351864145614343323654),(809,126458200187082),(810,14499438098204019736582),(811,14647012050793696149510),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,1094498966547349654),(818,1914089222441615402),(819,3514655),(820,3547451),(821,1040450275608510671),(822,3350797),(826,3514649),(827,3547417),(828,73448885144166762350501919),(829,125908511481958),(830,3547421),(831,3383583),(832,103366442352689),(834,963869287847886934),(835,3547423),(836,14499591230488700059682),(837,247606446115881701997610811420),(838,14794739135668052885538),(839,29922832695026112912244742),(840,262474119626695491017844785186),(841,986376289995923603),(842,1094495670428459155),(844,73450729890642175456633005),(845,3350823),(846,3186987),(849,12765570287405265018909),(850,1094481374696923290),(851,1695939),(852,11585073225236054728730),(853,3547439),(854,1035926881885814886),(855,129206509478033),(856,896335087443214807461178212459),(858,208914994651196),(859,927827291454029856),(860,1044962122311327951),(861,10201743384),(862,2028448957264014187361744988487686),(864,3547447),(867,599219199673005750558703140888),(868,3350841),(869,1044962121573064870),(870,129207314800721),(871,13060772240176380764199),(872,1058470169796755610),(873,121509928059024),(874,986406528444883103),(875,819742004069523484),(878,209463274078240),(879,1196099),(880,3285319),(881,8486529193589360418918),(882,14942313105852063088706),(883,1196133),(884,10604396574),(885,15436234854),(886,15052993570294320398402),(887,16241541234),(889,10470178844),(891,15704670314),(892,1094493471136465043),(895,1876114),(896,12765561280205473407007),(897,3481935),(898,3514703),(899,3948017612972844769342),(902,414378999843176470),(904,34760085716187645504389142),(906,3514711),(907,4929207435329698817189611755372738),(908,2332704912893443004169322554933270),(910,3514715),(912,15705358563),(917,828762947488833683),(918,16443482301),(920,10551929453568162258970),(923,100616052662425),(925,3468397757407911215133),(926,8670987648019868377263),(927,95668182687790),(928,1697916440328028202),(929,3416427),(931,3481963),(934,11585037195888474431514),(938,100067236364351),(939,47833453879327),(940,55314186103122891467251743),(941,968376736571383958),(942,3416435),(943,3449203),(944,11437260579116744564777),(945,1657388991282651216),(948,73145841960453070303649823),(949,114363101438023),(952,981902926938300506),(953,1026919683100868776),(954,11584965139944509423645),(956,93694038664124370870591515),(957,40379032771137146393028244444331597871),(960,571979076982296105656370200623),(961,1026940026280878283),(962,837771247731761298),(963,522476386955804732),(964,128655344132262),(965,1058466873409683661),(966,65894057912181972863008801),(967,927837183837200401),(972,127008962789574),(988,16616688732438838669006218255830958086),(995,14942159963120948469778),(1004,1053945129088696474),(1009,1053958323832209555),(1019,481936842544365616),(1034,4280068011299847987225),(1036,12215009334),(1038,12483444794),(1040,10738720795),(1041,133605831188693),(1043,13825622094),(1044,7896026205551489368087),(1045,14315123807345938333762),(1047,14630928474),(1049,133605831123122),(1050,4243161012352271704089),(1052,481917598876033053),(1054,56631157571640),(1056,16617114724944771795730637837180223498),(1062,2028404384168122559704495900844050),(1073,8966176092743230144678),(1098,14564376781),(1105,34760565381074806249078826),(1112,8043744286519219970071),(1114,27716730939),(1132,73146875104243433854066857),(1133,1504246261309063238),(1134,183623744045126),(1135,196819561537603),(1136,196819561537571),(1137,1026942225639678146),(1138,2332724720840950433934474190520349),(1139,133051376902172),(1140,1035907085977903135),(1141,3383655),(1142,851282596369686674),(1143,3449209),(1144,3088753),(1145,1040455773099507878),(1146,13873041540992908009488),(1147,1094503917638443206),(1148,8412692696941886718105),(1149,1540282755446235158),(1150,522469239995957280),(1151,941316100774936608),(1152,522469239190650912),(1153,25233883239),(1154,8486484160886587252763),(1155,2892063),(1156,27716730942),(1157,10551947470165694996502),(1158,190221619118106),(1159,69520097465206624779436057),(1160,51682415722528),(1161,61146861105552418620322696314306756642),(1162,96218878656657),(1163,126453501706321),(1164,86871082934302),(1165,206715904393272),(1166,522474737688363064),(1167,63777983152184),(1168,3481959),(1169,56631157710910),(1170,63778587394110),(1171,207265727348796),(1172,1058466873409683663),(1173,121509995208909),(1174,968389932254576791),(1175,1040456873416392902),(1176,1094495670428688586),(1177,927841589400092719),(1178,8412692695292820635842),(1179,7933054830278254051511),(1180,113813212455110),(1181,32644945142697761582694417),(1182,481942341042176062),(1183,463922444034883632),(1184,8412670175645416308881),(1185,1094475876802961555),(1186,517963990765715512),(1187,129205167055014),(1188,91277699689437103546294314),(1189,1094477526137757846),(1190,62266321312731439129149472),(1191,1094478076094898346),(1192,28723363902),(1193,28413114347620815381717014),(1194,63777513390136),(1195,1058466873409659027),(1196,87971601768595),(1197,10738720915),(1198,1094478076094701715),(1199,120406858768467),(1200,113812943978641),(1201,101167351095319),(1202,193520354926609),(1203,1089992620221554834),(1204,990912328638914707),(1205,13020586135),(1206,133603683426483),(1207,8523413693780991590574),(1208,1896072624640639014),(1209,968376736504078422),(1210,56221839824644083232800924),(1211,208914457518133),(1212,202317387653161),(1213,118211527385238),(1214,7933045822526021877904),(1215,262466865186225991416331452422),(1216,1837523629790265410),(1217,391857152744226838),(1218,8634062628074900676755),(1219,127008761110703),(1220,522469239995990048),(1221,118208238706841),(1222,14362493014),(1223,4280059000250490421273),(1224,3514721),(1225,3449143),(1226,13825605713),(1227,878305843736838312),(1228,8929061902373466046630),(1229,86322065391674),(1230,3383643),(1231,3468402267056396386336),(1232,12765664862997775114269),(1233,3416379),(1234,14056842373115293614106),(1235,837756952402681914),(1236,93694961032856553415655455),(1237,9003105606939157643476),(1238,28186492990),(1239,34760306960007542987792401),(1240,10671571097),(1241,120410684514451),(1242,4908803693395658425405568755941406),(1243,878304192523108507),(1244,954875284611940498),(1245,360331405865566240),(1246,14765744323),(1247,1099011912761532563),(1248,1089984367172116511),(1249,3449175),(1250,3383639),(1251,101166882226237),(1252,963870386419884183),(1253,6107414560),(1254,2892119),(1255,3416445),(1256,842261101920067731),(1257,16309330098),(1258,102816283893914),(1259,120409073901718),(1260,1026940026280861894),(1261,102815008776282),(1262,14430003350),(1263,193520221020192),(1264,990912328102273181),(1265,3468267139824309649430),(1266,118209782218911),(1267,481935741690314769),(1268,1094504467595583658),(1269,986406526632845459),(1270,127005875372207),(1271,1585317652208418848),(1272,3383631),(1273,2028466291749516060052333485178886),(1274,3416411),(1275,2842967),(1276,1094503917571162290),(1277,127008023118031),(1278,68916704772863042170486978),(1279,31435871731111197426368534),(1280,126458200129735),(1281,13651113095330339184727),(1282,68916852369334729629515930),(1283,8486484121853924925523),(1284,8929260079443331440723),(1285,15503745190),(1286,196819494158374),(1287,11678138414),(1288,8412701700842472407194),(1289,8670996655768946098330),(1290,8633787858466026315806),(1291,6715425585332479049791),(1292,1040455772025569454),(1293,414381199000338458),(1294,8966135548799832473746),(1295,128657491878086),(1296,124808999657623),(1297,4243215057748434214974),(1298,12987489725869653213216),(1299,873801144396603551),(1300,842274297670213779),(1301,810743601982406702),(1302,3481969),(1303,522469239928897596),(1304,522452195149611037),(1305,3383659),(1306,63229100089418),(1307,73450729886136926427553966),(1308,711652309310234648),(1309,127558852591655),(1310,101717040799896),(1311,1657420881280696400),(1312,3383667),(1313,8486484158686758821927),(1314,1058470170803527855),(1315,1094477525197996179),(1316,35063092006408789804073008),(1317,113813011087441),(1318,981886983817895994),(1319,118208238706835),(1320,517965638220881937),(1321,1094475876803010707),(1322,102816753819802),(1323,6715326495140123959319),(1324,102816149790893),(1325,120409073909919),(1326,1094477526070509718),(1327,927825089276403736),(1328,4280162596238945353778),(1329,202317052108817),(1330,119308287082633),(1331,8412710711340798935190),(1332,10671595674),(1333,203417369329714),(1334,8375655076012326510764),(1335,121510196510876),(1336,990912328639144095),(1337,1040450824827379878),(1338,480497645782070232655559285308555824218137),(1339,711652307833905182),(1340,1058470170803519662),(1341,1062978719844098255),(1342,206715971100697),(1343,118208171557011),(1344,10671570967),(1345,13208332681418425950255),(1346,3121467),(1347,208914994790429),(1348,208914994782268),(1349,129207314800838),(1350,13651113095330943262770),(1351,113260302041135),(1352,23690281016),(1353,59380607868960),(1354,25233776696),(1355,100617059377297),(1356,1711431637256339501),(1357,11744403495),(1358,129205167063215),(1359,202317119225873),(1360,6863008549519725232191),(1361,968376734960574611),(1362,1094498968963571890),(1363,1094495670428213395),(1364,986406529451647123),(1365,950347492976967827),(1366,1026919682631098536),(1367,86871888756769),(1368,990912328639144083),(1369,1094498968963571893),(1370,11745444009),(1371,15369650290),(1372,27586958531725566733702461551460960173513735553030),(1373,1089970077414260850),(1374,22199176707724572363588580612920062949036006834207),(1375,8117414155484147122321),(1376,4908912633025809899075482596130878),(1377,767575416430541658444316205106),(1378,62871706577752443885592712),(1379,846824135369770964982606520366),(1380,14698438810),(1381,16242221173),(1382,1058466323049865370),(1383,106664104779927),(1384,208914390679612),(1385,196819494387782),(1386,1094495120404332698),(1387,202317320814640),(1388,3449191),(1389,127008023109834),(1390,8412710712439907877058),(1391,1094492920239800467),(1392,1089970077414260853),(1393,1094481374428455065),(1394,468424944083402784),(1395,1914089222441812010),(1396,113813010128967),(1397,3468267126628559306774),(1398,193520354983953),(1399,193520354983965),(1400,1094495120471548054),(1401,1032474939387116852934519095330),(1402,1094498968963555482),(1403,1058466322915647686),(1404,819750799357165599),(1405,12282224793),(1406,27808651550416137942679574),(1407,569521333742904006832557506705),(1408,120410617782426),(1409,86441406115155582617075737),(1410,1094498968359362743),(1411,69293514628531661270652851772896010322),(1412,828762948898070675),(1413,63228227338296),(1414,51683221028896),(1415,124806650757288),(1416,20097744033825811472667717183574595084130407677983),(1417,50033282596926),(1418,127007620407462),(1419,8634067138824709456076),(1420,986391685037965471),(1421,199018786078794),(1422,109412682498185),(1423,8701735614354431932304344347828240),(1424,129207784677578),(1425,1094503917571113162),(1426,129207784538314),(1427,86441664356061815668711446),(1428,463922444034834464),(1429,87421711704209),(1430,1040449725517127830),(1431,1540278906819895321),(1432,27918057534),(1433,73450582456316567458594962),(1434,27506014208585616442236954),(1435,10738720791),(1436,119856431865872),(1437,202317388111945),(1438,102815075917981),(1439,102815008792721),(1440,120407261962397),(1441,8412557571359201657000),(1442,118208171548817),(1443,133604757151925),(1444,1585318751183118368),(1445,87421510402193),(1446,87421510426774),(1447,1040449725315375251),(1448,102266258841655),(1449,8670820997239321985181),(1450,990912328102273183),(1451,51681207517213),(1452,7637375432713644015638),(1453,1058466873409667279),(1454,517965640368635964),(1455,522476936711864382),(1456,32946327961798488759795746),(1457,8965959894120512339998),(1458,486423398399082525),(1459,226507180834876),(1460,202317321011279),(1461,1058470171944542412),(1462,927843788423381039),(1463,103366642786331),(1464,3468402264857372786710),(1465,28454928446),(1466,8966158075593995247784),(1467,51683221168190),(1468,10671538321),(1469,87971601760283),(1470,69521204589670402503540930),(1471,15975159621249294188566),(1472,133605831114962),(1473,1089968428347703312),(1474,8486331036855090659496),(1477,8966176092744169717970),(1478,208914927673436),(1479,2028392006581302911773276692037642),(1480,806196014372839450),(1481,113260167405646),(1482,63777983397950),(1483,67963555842068352477073370509482319890),(1484,14021182884461054394413),(1485,127008761258150),(1486,206715501740125),(1487,1040456873416532166),(1488,3039575),(1489,16443408573),(1490,601710194387062244390360170690),(1491,8929066404872709161106),(1492,3080293),(1493,8929215044004330766538),(1494,4280162597888548290608),(1495,136128068440738034159215693611858126782470),(1496,6369280803736156874078513518837819),(1497,15571148995),(1498,1058470170937868475),(1499,129205167038618),(1500,109415461452999943349174379),(1501,916142128071780891859564265587),(1502,129207784317098),(1503,111838699131638170830815314),(1504,8634067138824441004186),(1505,1094477526137757862),(1506,1585355589788876830),(1507,711647909250457630),(1508,8412710713539151020189),(1509,423388947876921376),(1510,3468397755758845100058),(1512,8560329705972183711912),(1513,986391134678106271),(1514,1040432681274695830),(1515,783714855579664412),(1516,990912328638898323),(1517,486440440024006673),(1518,8929070911221921120426),(1519,391857152744218649),(1520,2028384577127457100133599765872650),(1521,4280162592940142247998),(1522,127008761233513),(1524,8966135553747701907510),(1525,58830852161615),(1526,100615985487958),(1528,846779546430816403),(1529,102266796392511),(1530,133051511119902),(1531,73450729886136926427529384),(1533,103916399476766),(1534,133605830910135),(1535,193138595101796551330933850118),(1536,8929282601847367581903),(1538,84625988077246846295220231),(1539,981886985562701887),(1540,517965638355353629),(1541,56825896815999337094086801),(1542,810742502202146832),(1543,6863008500583537827867),(1544,522469237848277021),(1545,68916852301775236653883546),(1546,208914927550524),(1547,986401578629161038),(1548,127006680727726),(1550,468426041514524689),(1551,8043627195683057156252),(1552,4317029045194266574882),(1553,111611974123661),(1554,25233268761),(1555,968375087236792467),(1556,128658095792295),(1557,601692659760069931654302892058),(1558,129204428857517),(1559,14161338519),(1560,63228093120572),(1561,819742553893199926),(1562,123615100291544634567647238),(1563,55616823422429918951276689),(1564,1058448728716075162),(1565,819750794995089425),(1566,986403780672577695),(1568,100065961238582),(1569,1711427238203187229),(1570,206715971493944),(1571,106664440488082),(1572,102816485294234),(1573,4021863132213474132002),(1574,986399381686542483),(1575,819754100107386934),(1576,986391685037899933),(1577,127005338452137),(1578,409872648215175194),(1579,127006881423459),(1580,133605831155925),(1581,1058449279075868826),(1582,1094503917571219669),(1583,126456052441258),(1584,12214255646),(1585,100059182276625),(1586,120960977551507),(1587,1044962122311000233),(1588,7600770183740147687454),(1589,13020553362),(1590,1094478076094881962),(1591,3210093795282249842713),(1592,851280396406726710),(1593,8117414157133615882380),(1594,1040418382992457758),(1595,851283146125410358),(1596,103366643761299),(1597,1058472918575866025),(1598,101716369547318),(1599,69823878752919380542677186),(1600,1693486516234584092),(1601,968361341260849176),(1602,127008761233447),(1603,113643307179338786339717154),(1604,16443449524),(1605,1040455773166624934),(1606,1612398074918617126),(1607,93695994050526330485137430),(1608,1585318752055582793),(1609,4243165518152532754458),(1610,100066296061983),(1611,837768498281513018),(1612,12416393279),(1613,102266796490815),(1614,8412526042313250930856),(1615,56523923687580202316316702),(1616,8412566576908987654312),(1617,810742502202261534),(1618,108202698242195238399959087),(1619,522476387559768120),(1620,133605830893746),(1621,203967125225532),(1622,4280162592940007850034),(1623,1094478076094881946),(1624,102815008759955),(1625,4746593926611233867846533622743072),(1626,102816082665626),(1627,819743103312715800),(1628,824246153184993304),(1629,1094503917571063974),(1630,810742502202212376),(1631,73753441168057331587858579),(1632,995415378779332754),(1633,224308023312483),(1634,1053941280395296874),(1635,837755302798901281),(1636,282281160255261575416230772770),(1637,463922442423967761),(1638,193520221151264),(1639,6174662718),(1641,4243161012350191116314),(1642,128656685768782),(1643,3122240453370060352856836095339397995703648263),(1644,968361891486474387),(1645,1053962723422486682),(1646,4243165512103071318041),(1647,118209782210706),(1648,986391685037899935),(1649,981884786002575423),(1650,100067236266047),(1651,14631010397),(1652,133054732345422),(1653,133056611393642),(1654,133050571595792),(1655,522468138538172448),(1656,128653464543262),(1657,7600878270131204579382),(1658,8486321992267675230262),(1659,8412526040113757782044),(1660,3394592767814343589910),(1661,819750799357239312),(1662,481936840329527313),(1663,2028466291749516073564784185065478),(1664,927837191354318878),(1665,1094473677444317352),(1666,202317388111920),(1667,65289410570967669760229521),(1668,7969898747490334834833),(1669,1896078671618916402),(1670,128657491050589),(1671,104576031423286146071388186),(1672,990912328639144093),(1674,13355929156955920621615),(1675,119857371389982),(1676,851272699154243614),(1677,1058472916629209118),(1678,968380584257904791),(1680,6899870505322054598719),(1681,3800421136337515839510),(1683,11208376398),(1684,873801694353506455),(1685,115459191160925),(1686,109412682432649),(1687,927840490828922958),(1688,113261912137782),(1689,6715317436811363737627),(1690,65288783476248604570755208),(1691,87421443301430),(1692,8486430115490425069607),(1693,9039931520748382183592),(1694,113259495940113),(1695,102266259095598),(1696,13208386729564038815782),(1697,927827294809628700),(1698,8486484121854260568154),(1699,73450951463264433928257740),(1700,8295948740654211127037842845614102),(1701,102266795712559),(1702,11812593703),(1703,129207985979598),(1704,963870386016215063),(1705,833266548055834670),(1707,522452195418046493),(1708,824246703410618515),(1709,8633913996085943459883),(1710,1053968771273375951),(1711,120410751918236),(1712,6174523424),(1713,127008760987814),(1714,247605237042488134778759692312),(1715,119857237606493),(1716,68916815309192502525001821),(1717,85771706040353),(1718,85772108693537),(1719,711654509138894875),(1720,6862891406993494630427),(1721,7896044219949998620695),(1722,104576031423285595711201291),(1723,1026919682966642856),(1724,981871589849776175),(1725,8966144560948835467414),(1726,28454928443),(1727,103365905481785),(1728,972895731106463923),(1729,129205167055017),(1730,8966176068552027988146),(1731,837755296490463263),(1732,93694038682141518159069203),(1733,129207784300714),(1734,208914994397229),(1735,8523413693780991475863),(1736,1824012830908153922),(1737,1099011912090706067),(1738,14905496164052754554914),(1739,7158183480145535623319),(1740,16443654361),(1741,539805937133561809179447034001),(1742,10603716655),(1743,87971601784979),(1744,1630361895557357615),(1745,56826413437437686773571754),(1746,1990851),(1747,927841589534507071),(1748,972895731106341011),(1749,118761685672083),(1751,3383358),(1752,13872987473606244515896),(1753,927820693310414895),(1754,15089887043596923011106),(1755,873799495061864607),(1756,222109000056931),(1757,35364843809933331624427554),(1758,129207784399023),(1759,837748699420696607),(1760,846779546430840979),(1762,99517682008208),(1764,819750799961473087),(1766,10551960980964509982742),(1767,125903745327135),(1772,981883686357368922),(1773,6641625096038660710431),(1774,85772107784223),(1775,86871888822305),(1777,6641602578040793268257),(1781,86871620321313),(1783,6107553854),(1784,927827295346475041),(1786,874058815791048191804841869375),(1787,69520835371025860387258424),(1788,14020579451587936239676),(1789,119856565829664),(1793,846777896626552977),(1794,101166680875153),(1795,8929075406574271570034),(1796,62871779995393430728728601),(1797,111224274817874524841050146),(1798,206715971543121),(1800,981888633891168346),(1802,1094503917570973879),(1805,8966144542254990459048),(1806,968380584862081202),(1807,1094492919971643575),(1808,133603683393715),(1813,51682348613664),(1815,8523418197380820164758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c1d5826b0ee5 0x2c7c0e88b8516a6 0x1e7c4a889230f46 0x2af40ce87ad0f56) (w 0x36941398d9d1286 0x2af613687590366 0x124586853f0f25 0x2af458fcd9d155e)) (q (w 0xaa412f8bbc957b 0xcb25a9cb530756 0x6cc5c3cb5303ae 0x2af42be87590ed2) (w 0x32f23b4c27304da 0x2cea55ecb850586 0x1b1434683c30bd6 0xc843138629067a))) (q (q (w 0x16cc2e387651206 0x8241e1c9090e9e 0x1f2c1808e05157a 0x1b163e787c10f6e) (w 0x1ecc31f89631b99 0x7dc3e9463f9bba 0x2544333863f0d8a 0x367413987bf0f9e)) (q (w 0x1b163b4826d0102 0xa9c4ba49638676 0x26624bac1d903ae 0x38141964205840a) (w 0x9145de432d8afa 0x8140ee82ef0756 0x15f41968975170a 0x9cc36281b712c6)))) (q (q (q (w 0x1dea196c76904da 0x6d455e85e3054e 0x367413987591c0a 0x20419687d10f7e) (w 0x44415846c584da 0xaba158c7b30c7e 0xac436287d30ae2 0x1efc3e887cf0466)) (q (w 0xac6136832d0102 0x1ebc31fc5e31a09 0x1d3c3acc0490d8b 0xeac14688e91212) (w 0x2e1416186790716 0x1eba33cc1b304e6 0x1da6024879f04ae 0x24243a7828d0eb1))) (q (q (w 0xeac1b887688eb3 0x23a42a982ab0eb2 0x341233cc1b30cf2 0x95c3a783710d02) (w 0x325c46485e31212 0xaac1618773198a 0x7443acc273170a 0x19e470289431b4a)) (q (w 0xcb41368d9d0366 0x1da658f86798562 0x21fc46988390fdd 0xf0c31e89788ef7) (w 0x2c345d488e111be 0x20418085b31206 0x2b6448487650e9e 0x367433c877b135a))))) (q (q (q (q (w 0x1f7a3bdc26d065a 0x1dec0cb87f104ae 0x1d6415283ab06e2 0x6dc4ba8b850556) (w 0x367413986790ed2 0x95e158832d04da 0x2b5c29385611621 0x1d3c46a88d3171a)) (q (w 0x19e614689090eee 0x240c3acc5e319d5 0xa3415486791a0a 0x7741c480a30756) (w 0x1d3c0d98273040a 0x2a22102c9090eca 0x19e646a88d30c46 0x2b642d988e10785))) (q (q (w 0x24243b28ba9135a 0x175405781ef11f6 0x254438a83010652 0xc8c04e81028787) (w 0xdc433c83c305ae 0x266410d82170756 0x1ddc10281d90412 0x2046ce81b31212)) (q (w 0x95c158826d065a 0x2c3429f8c80840b 0x3202158c9090eca 0x24243b282b1032e) (w 0x9b46ce8257040a 0x8141fb87fc840b 0x201c1aa890c84af 0x79420f843b0ada)))) (q (q (q (w 0x15bc4cc826b0c1a 0x2d4c6e282a91a02 0x254438e862304e6 0x1e044078b310eba) (w 0xeac14687fd1022 0x1ed42208d190366 0x8146ce82570102 0x38141b08ca284d7)) (q (w 0x200404087b504d6 0x9ae12b8441040a 0x1f5429f837716b9 0x367412b881104d6) (w 0x1ed212bc2050ffa 0x9ae10280810676 0x367413581f71021 0x8161028257101a))) (q (q (w 0x25e44bb81e9098d 0x28cc355874f0eee 0x8cc2f18da10e96 0x2dd42b785790fa2) (w 0x1f2c6ce83010b26 0x32f412687c10f6e 0xd143df8343067e 0x1f3a0f4c081040a)) (q (w 0xcbc6ce81e9107a 0x7a60408205068a 0x7a412bcb0b0fa5 0x8141a2832f1b3a) (w 0xa4c60e41e98102 0x2c9c48587e8840b 0x9b62f18b5e84d7 0x1aea154caff069d)))))) (q (q (q (q (q (w 0xb5e166836b0262 0x9ec65e839303a9 0x1e441a78e050846 0xe0c3e687c30092) (w 0x75c0fe846a8647 0x7a43e687c30646 0x367458643238102 0xcee5ab87b2865b)) (q (w 0xc8e0408d9d0646 0x1d3c53182a90f21 0x7a46ce82731212 0xaa604087cf0f9a) (w 0x2046ce83230676 0x1f2409a87b28647 0xcb41b5852d0a7e 0xd0c65e8381059a))) (q (q (w 0x7a40408323067e 0x90463c86ba865b 0xd864cd836a8677 0x9b46b1852d063a) (w 0xd3419d87d10afe 0x367419682568677 0x95e0408323065e 0x1a643e986231239)) (q (w 0x37741c182d68647 0xcb66cb832685af 0xeac702842304f6 0xcec65e43c38706) (w 0x188c1e1833f0686 0x1f343e182d70fa6 0xe0c0c9819d0f22 0xc8c65e42d79bba)))) (q (q (q (w 0xaa4197833f0686 0xe0c16b87cf0b66 0x2046ce82571bba 0x36940e2425783d2) (w 0x145c1c842a99786 0x7f411185a885af 0x3814024800c83fb 0x7f413985b90c36)) (q (w 0x6cc1d582d70afe 0x7f61a28a290706 0xd14191ca2905ad 0xfde0f482570677) (w 0x2e32220c53f0fd9 0x1bbc37986f70a7e 0xfdc484877708d7 0xd1451482a903fa))) (q (q (w 0xaa66ce81e904ae 0x33143b984411719 0x1b143d643f79576 0x131e0e385de8883) (w 0x23d228bc7ed19ed 0x24243b289110912 0x10e45908baa8bab 0x28a4160474b87a2)) (q (w 0x6cc1d542c1868a 0xb042ea47698706 0x36740f482570552 0x1e0648b8ad68ef7) (w 0x2322236c2a508d9 0x1bbc5708cc5151a 0xaac1a78e050846 0xe041d54423857e))))) (q (q (q (q (w 0xcec21183f708da 0xd145148b85057e 0x11dc038433b836e 0xcec15380211222) (w 0x1ddc3ae877b036e 0xb044848b310eca 0x9cc6ce81e904ae 0xe04701433b8552)) (q (w 0x1eb419186c487ef 0xa34484874f03fa 0xd146ce8aaf0ed2 0x95c19d82c1033a) (w 0x2b045c241fd83d2 0x7a40c983f71b3a 0xdc43c3442384e6 0x1da41d587f111ce))) (q (q (w 0xaa421182a70646 0x64c0cb82c103fa 0x367412b83450676 0xd1417441fd83d2) (w 0x7f40f480810f6a 0x11c41dc83908103 0x7f629f8d4283d3 0x1e4a0cac5e30329)) (q (w 0x11cc4ca42578912 0x1e3448842a988ee 0x2d5c12b42c1932a 0xc8e6b682e99222) (w 0x1e7c44082930329 0x206c4d741958f7e 0xcee00f887110f6 0xe42211c1a9170d)))) (q (q (q (w 0x3694040846d94a6 0x11dc0f489948ef7 0x108a3c3c91103d3 0x6943c3478d8396) (w 0x6a46ac800d0d8e 0x1dec04085930602 0x7a42b547878646 0x69453186c683d3)) (q (w 0x1b1c29e87ac8d8f 0x6a46ac842303d2 0x28b42be80810602 0x24243918b730e8e) (w 0x7a63bd82730f0e 0x1e1c0f48d6d0ba9 0x35643c641e98ef6 0x65419d87df0352))) (q (q (w 0x7a400f879f1106 0x7a604082730ef6 0x1baa19dcda508d9 0x188c492863517ca) (w 0xe441db89ad11de 0x207400f81cb0dde 0x2040f481af1ab2 0x7c60444238ef6)) (q (w 0xddc377881d0de6 0x37c2236c81d0de6 0x11b229ecb0d199e 0x6bc211877b0e56) (w 0x20457d81e90102 0x72c18f8ca883d3 0x62c0978dfa8847 0x20740d2801f0846))))))) (q (q (q (q (q (q (w 0x7a41a286bb001a 0x108e04081a91ab2 0x1efa363c57916e9 0xe9c0f4477b921e) (w 0x65400f82e88f0f 0x108c6b683430d8e 0xc8a0cac1e9068a 0x108c0ca877b003e)) (q (w 0x6560f48345065e 0xd0c6d281d31c35 0x35c0c743238dfe 0x6540d783230847) (w 0x2c2a0cac1e90102 0x1b1e377881d003e 0x220c3ef86231461 0x3564363478d803e))) (q (q (w 0x35b43c682e89073 0xd1419780811072 0x1e1e3c3819503d2 0x1e3600f8cc70f19) (w 0x108a41cc1af1071 0x11b40408787035e 0x65404087871072 0x20ba0cac1e9065e)) (q (w 0x2bc3778bed0e22 0x9c422e41e981ae 0x108e0698c8284e3 0x365222ec0d11971) (w 0xe146e0446d837a 0x1e1e1808a56870b 0xd6a1acc01f06b1 0x7c1ab435b803e)))) (q (q (q (w 0xe6e00f839a86af 0x1b8a3bac01f0ee9 0x138c4b946e39192 0x11a62ab84689073) (w 0x35d2351c54d0d45 0x22c1c945598ab2 0x23d62a88b488727 0x103a2fac54d0be9)) (q (w 0x6fc5f0440f8816 0x24760df8b8e921f 0x36ea4b1c1a11461 0xb346c249738386) (w 0x26661688cbe92eb 0xd7a518cac91825 0x153c2b2435f803e 0x15960e087b88a9f))) (q (q (w 0x1c4222bc01f08ad 0x7c65947118a9a 0x294e00f8bb08f73 0x37d23bcc3990ef1) (w 0x15341ee4a57917a 0x2a262bc861487bb 0x372255ec1ad1315 0x7c647464d8c9a)) (q (w 0x26fe00589be9583 0x32423b0c3950ec1 0xe5c4d445518aa2 0x155e2ab8d0e9353) (w 0x28ba4b9c58912e5 0x2944006454d8a9a 0x2752517c6ef0de6 0xe9c1668329030a))))) (q (q (q (q (w 0x2946564839093ab 0x2b8428b85e3150d 0x35c5284afb998a 0xf445e040d78102) (w 0x12fe66d84bf099e 0x6a406b8ce703d1 0x2040ca89d50326 0x235a06bc0810322)) (q (w 0x286c25087b119fa 0x7bc174856714ae 0x275408781af0326 0x65406b813b19ce) (w 0x4dc16b80810352 0xe9c040819501ae 0x7a639b8d6c81af 0xba64c68c930ddd))) (q (q (w 0x1cde087813713b6 0x12844d249d5831a 0x276c4c686ef08d6 0x339c0c6810f026e) (w 0x6540408b3d14b6 0x339c39b446b81ae 0x65404080d7031a 0x35c52d8b3d03d2)) (q (w 0x1baa0f4c081032a 0x1c6c13d88ef1206 0x12840d0850f08ba 0x1bbc37986ff0c46) (w 0x43c09b89db131a 0xfdc67389d5031a 0x20459e8a5b03d2 0x20419d80d7032a)))) (q (q (q (w 0x62c18f836a83d3 0x1aea13dc12d0706 0x4dc18fc6f30342 0x296c67389d5031a) (w 0x378c09b836688bb 0xd0c67389d5031a 0x11ac0f48345067e 0x20406b819514b6)) (q (w 0x35c0ca808104f6 0x4dc0e3436783d2 0x36941c0818d129e 0x7a41b382cd0bba) (w 0x35e0ca808101ae 0x35c0ca88390101 0x276c6b382e88103 0x16cc60e40d7821e))) (q (q (w 0x253400f8c96832b 0x1e7c0d287be83d3 0x230453187a685d3 0x27d43ae8b0686cf) (w 0x18d42ca860a88d7 0x271452088ef09ca 0x165625087770efa 0x2c9a305cc691019)) (q (w 0x11dc2aa46ff8172 0xe041bf8aba8aab 0x1d761c18c508e6f 0x23024a6c3890755) (w 0x2696275842d07c6 0x25e44bb85831991 0x22224eac5e31b42 0x9bc22848fb91f6)))))) (q (q (q (q (q (w 0x2714216884e9437 0x3414478890294a3 0x249e493890291e3 0x2aec6ec859515f5) (w 0xa6c371868515c2 0x2eb44644595857e 0xaac5a18acb11a2 0x178c31188f094c7)) (q (w 0x2d0c53188cc91e3 0x21fc0ca879e94c7 0x26544884afb803e 0x2241924b078326) (w 0xda41b582810282 0x178c2b887408283 0xc84585849e864b 0x220c478887e893f))) (q (q (w 0xddc33c47419102 0x34143ac892491e3 0x1ddc00f8c8111e2 0x7c484874f0eca) (w 0x300443a47418e82 0x10b4275887907c6 0x188c4818765138a 0x21dc441887f1ae6)) (q (w 0x26bc3ef47598afa 0x21ec438881b0f3e 0x304243bc01f1106 0xdfc1c0851715c2) (w 0x355a478c3710706 0x23c444187df0c46 0x1142478c371003e 0x1ab2586c3810486)))) (q (q (q (w 0x191c3be88ef1206 0xe046628ae10bc6 0x249a3bec37106fe 0x220c43f85e30c46) (w 0x1bfc5fa49279102 0xa5434486c3067a 0x8441c78ced05ce 0x127c4928ba91902)) (q (w 0x254433389090eca 0x26b456c85b311c2 0x24243bb8679003e 0x1df43a08927003e) (w 0xe0451542e786e2 0x17521c7cd3f06fe 0x1a26557867995f6 0x2c1a361c3711829))) (q (q (w 0x16cc54f474196b2 0x1bfc40649278d8a 0x22dc43f87cf0fde 0x22de576879e8dff) (w 0xc9a583c38b192d 0x1d3c15588eb0b6a 0xd4172891c8b6b 0x17343238637041a)) (q (w 0x273c477859b0b96 0x1d443a988eb1466 0x15c431185fb0e9e 0x216442b85b30bc6) (w 0x137a3a8c85110aa 0x1d4e16687210b72 0x24da149c2930f59 0x331249bc3b70792))))) (q (q (q (q (w 0xa7c14686e30c7e 0x16cc3564b118536 0x2c4258fcae10c6e 0xa6c14f8c970be6) (w 0x29242da8d048be7 0x188c2b885b30bc6 0x7c441888110fe 0x18963128d048b6b)) (q (w 0x34141058035121d 0x28b42cd85cb0b9a 0x1db416f88eb1466 0x9346d88a610eca) (w 0x16cc2f18571194e 0x220443f8c970c46 0x1db600f888310f6 0x2d5a487c4891671))) (q (q (w 0x18042fc4a498342 0x237c47086370bfe 0xa6c61645ff8b66 0x16cc244855a8c03) (w 0x21fc3cf8a618c46 0x76446c4b119106 0x105410e8d8e91b3 0xd6220ac6b91916)) (q (w 0xc9a088c3770222 0xd0c46c46b983f2 0x203413c892491b3 0x209c2d98a92964f) (w 0x65443f4b438dd6 0xdc41158356832b 0x1e5470487909693 0x2bb423b89950f4a)))) (q (q (q (w 0x1e964a889911222 0x2f5a5a9c1e50f11 0x12244c8879b15de 0x188c31a855b0ede) (w 0x20442a88590b66 0xb2c6134b598326 0x27ba5baca0f16bb 0x1cfc1f087db0572)) (q (w 0x204c42881930352 0xf645ef49ef908e 0x16c40d985a70f76 0x12244d7855b0fb6) (w 0x204c42880e90326 0x23925c2c623108e 0xaac1b048e58a7e 0x2714520860d085a))) (q (q (w 0x2e1405c87230ade 0x6cc3cd87bb15da 0x1fe447287db036a 0x211c42c862313de) (w 0x20407488511026 0xe8c0c9834d03de 0x10543c749ef96b2 0x36c16b478f8afe)) (q (w 0xe9c3cd878f0eb6 0x23943ed42d78ff2 0x216441c82d7036a 0x3a44288813108e) (w 0x64c5ac89ef0102 0x253c567836a85af 0xb5c1668da51296 0x213a16bc3a3074e)))))))) (q (q (q (q (q (q (q (w 0x296c2b18ac70aaa 0x15564e288590e7e 0x23923adc19d15d9 0x82c48e478f832e) (w 0x166c2e6803505be 0x15c451a86470c1a 0x21443a888570bc6 0x290451988eb0b66)) (q (w 0x240c3b389cf0eca 0x82e42c862310aa 0x14b44258b5b109d 0x159c23b847d0a4e) (w 0x2bfc3b447518ab6 0x1d440cd87bb068a 0x1e6c3c787db0416 0x26442aa87f90eb6))) (q (q (w 0x16cc48187650ede 0x7bc16b834d10aa 0x211c409885310a2 0x20442c862301d2) (w 0x29042358bbe8417 0x1cd439187250942 0x296c1cd8563109e 0xc040bc873f07c2)) (q (w 0x164c074885903de 0x2f6c19786808737 0xf860ce84891202 0xc744e2842d06c1) (w 0x1eec6b187650172 0xcbc1a283430c72 0x178c1f0879b0786 0x21241a6857f10ae)))) (q (q (q (w 0x1f6c1c1862310a6 0x204c42388590f1e 0x312a18ec0e910a2 0x2e419c84e90932) (w 0x11ae514839086c3 0xcbc4e283610f76 0xf84480855b0e46 0x21240ce84890eb6)) (q (w 0xd8631188471026 0x1d9405c813514a1 0x354c31c87bb176e 0x1e6c1e1832f068a) (w 0x1f6c1c1831d06c2 0x82c1cd87f90f1e 0x204c42388590c46 0x3a4428884910a6))) (q (q (w 0x2e616b81ef0102 0x149c2968bbb109d 0x1d940cd8cef1482 0xcbc1a286390f76) (w 0x1e3c3ed838316ea 0x188c423881310a2 0x3a44f287f910b2 0x2e616b80b90102)) (q (w 0x14fc0cb8af316c9 0x166c3ed83df0e72 0x8241b8838313fe 0xeac0578b6303ca) (w 0xcec5e18bf70ade 0x2ff42d98a371296 0x204c3a9885512ea 0x120c2b1420b908e))))) (q (q (q (q (w 0x16ec0e78d910dca 0x18e431d86270c52 0x23bc4c887bb184a 0x1d143a4832f068a) (w 0x8ac12f85cd0756 0x178c4a7856f049a 0x215c1c784df1456 0x82c70a85530b72)) (q (w 0x3a44288813108e 0xb3416b81ef0102 0x28844a5420b8172 0x2e43a9897517fa) (w 0x2b7c0e2425f8416 0x137c5108a5d0b4a 0x82c12f8e150b72 0x2e605c82cd1b4a))) (q (q (w 0x2b4a105c2a70755 0x20469f425f87b2 0x178c5a140b98172 0x289c00586a7113a) (w 0x188c59342d78326 0xe9c1c8431d9022 0x1bcc47285d48677 0xeb440f88931142)) (q (w 0x64c0dc8a290676 0xe9c1d48a9d05ae 0xd861c980e08373 0x1b9c379878f1491) (w 0x1aec37781bb0dbe 0x6dc1b083290596 0xe9c16b831d0372 0x6e61d183a9153a)))) (q (q (q (w 0x22843758a610019 0xd8419482cb0676 0x64c0dc81b50366 0xea41d18a9d05ae) (w 0x35c0c641b9874e 0x2a5c4cb40d794b6 0xa8c1fb83ab1b6e 0x3446b680d685af)) (q (w 0x2cf405c82d70e56 0xd1422e40d7831e 0x9ec05c81b901ae 0x35e05c81b901ae) (w 0x38417382cb0d71 0xeaa13dc30106c2 0x2c3412182d7977a 0x9ee557827a85cf))) (q (q (w 0xcee23583c91abd 0xa7c19d85950281 0xdc451741418756 0x35c13d8a290282) (w 0x2e42be81b905ce 0xa240fc877c81af 0x35c15183ab0546 0x2e42be81b905ce)) (q (w 0xa3414d8a6281af 0xeac1c0861a8283 0x7e416582bf0282 0xb9c06b832b0652) (w 0x35e05c857d0372 0x298c193828106d1 0xeac146829b053e 0x15f417380d70706)))))) (q (q (q (q (q (w 0x2c7a06bc0b90372 0x2aec66286ad064a 0x2a746d1822b047a 0xcfc1d28343073a) (w 0x2e406b8141865e 0xdfc1c08d0281af 0x252c5e181f9065a 0x17720dccda5059a)) (q (w 0xb340dc839d0d32 0xf141dd89368373 0x9ec5ae839084f7 0x35e05c81b901ae) (w 0x2e406b81b90281 0x7fc229832681af 0x29b411e8da28283 0x261c0a083a5073a))) (q (q (w 0x2e406b81ff1416 0x3446b6867881af 0x1d6c22041418d12 0xafe04583908373) (w 0x2dcc4c88a2d0371 0xc742da81b992a2 0xcac140818f08a2 0xa8c14d83a9051a)) (q (w 0xb2e2be80d70172 0x2284375801f03ed 0x22c15f82cd90e6 0xb0215fc0d70596) (w 0x3445a083cf0d4e 0x5042da81b9063a 0xca4193828108a2 0xa6c1d4828d057e)))) (q (q (q (w 0x15f406b80b90546 0x249c3c088d28283 0x189443f41b9945a 0x1c545168951003e) (w 0x125404684e90e26 0xb0c331861f015e 0xa3406b81ef0be6 0xafe39081410172)) (q (w 0x6563cf82e90329 0x28b456b892711a5 0x7c151828d16e6 0x187c27982a9032a) (w 0x17cc16183410652 0xa3406b8721057e 0xafe0a080b90546 0x35f43d58a2d153d))) (q (q (w 0x325c37187730b66 0xa8c14d828d0586 0x34413c42c1853e 0x2bec3cf8195033a) (w 0x22400640d1803e 0x2abc5938171033a 0x24442b18527079e 0x1864154862105fa)) (q (w 0x13a4275849507b2 0x2e44a887151322 0xa3406880af1b4a 0x2c3c19482a30752) (w 0xb04193828108a2 0xa6c15f80d70282 0x3460f780b9053e 0x369406882c11c39))))) (q (q (q (q (w 0x34606b80b90282 0x5060c9801f1621 0x5060a081930ba9 0x656588801f0ba9) (w 0x35c06881410755 0x220c3c787de8283 0x7c43d88711036 0x6d40d7831d0562)) (q (w 0x3441d581930282 0x64c3a0414181ae 0x5046d28e208503 0x156c51689128537) (w 0x16cc244872913fe 0x21fc3cf88b7052e 0x7c57d88711036 0xeac0c980d70502))) (q (q (w 0x79419480af01a2 0x38740f7829b064e 0xa060a08da50536 0x1a1c47789030dfd) (w 0x34ac2b3872f0e4e 0x364c04680890c42 0x388419481b701c2 0x369414081b5035e)) (q (w 0x3441d581930282 0x36947108e1d01ae 0xe2464e40d18282 0x7c478887d0716) (w 0x23641d085d501c3 0x36dc0ce89b48283 0x21cc3cf838b0712 0xa061d1801f10ee)))) (q (q (q (w 0xe2c1c487ab1939 0xa6e18e8aaf033a 0x2284375828103ed 0x50414d8db70e56) (w 0xe841d180d711b2 0xe420a0c0b901a2 0x12242ad86211b26 0x7c43f879f0b66)) (q (w 0x7dc57187a483ef 0x36941d18db701ae 0x32720fbc0d10282 0xa060fc8d191b9e) (w 0x2abc1c583890512 0x5046d28db703ee 0x2e406883a10746 0x65606b81948283))) (q (q (w 0x6520fbc38b1939 0x6560a0827b1c3e 0xe2406a82810655 0x6545578deb0716) (w 0xe8405c814113ca 0x280206ac0d10746 0x5061338473081e 0x1adc1c5838903d1)) (q (w 0x38448884770282 0x3441d080d711b2 0x34ea06ac0d50172 0x7e41c88d930b22) (w 0xe8406a8da50512 0x328206ac0b901a2 0x21f41c88c2705de 0x2b8449286ac81c3))))))) (q (q (q (q (q (q (w 0x309c17782670283 0x7e4070801f0722 0xe8406a827b0512 0x387c06b80b901a2) (w 0x2c1a06ac0d504f6 0x3863df87df1612 0x39e0738b090281 0xe2c47389250fdd)) (q (w 0xe44070801f01ce 0x36dc18e819b032e 0x236406a80d10746 0xb32070c0b901ae) (w 0x38606b80e10016 0x164417d81f71bbd 0xe441d08d931286 0x36946db828903f2))) (q (q (w 0x3441d083a301c2 0x2f52068c0d50172 0x7fc505832712d6 0x1d62068c0d10172) (w 0x7c3b6878d1ab2 0xcbc06b80b904e6 0xd0c1a283a7067e 0x35c363849f01a2)) (q (w 0x1c8206ac0d1065e 0xb3c65485dd185a 0xe9405c80d50646 0x7c40e40d581a2) (w 0x39e2d9891a81c3 0x127a0a0c1c708a1 0x23fc039419581c2 0xec2d986230336)))) (q (q (q (w 0x1efc64b877b0ffa 0x27943c6887f1106 0x36c014849f003e 0xcfc19780d7032a) (w 0xd0c1a283a7074a 0x342014c0d501a2 0x134206bc0290646 0xb3c06d861909ae)) (q (w 0xa406b84b9092e 0x27b4068834501aa 0xa606883a50172 0x346038816500d9) (w 0x35629686dd0d69 0x35e21d8b2118c9 0x16cc46f88e1094d 0x26b456c89090e9e))) (q (q (w 0x59623e846881b7 0x31aa0cac52f0e21 0x123423741e98d4e 0x4dc09686f283ef) (w 0x12542938b7083f3 0x40a133c5250a42 0x5b213dc09d0362 0x299408142818362)) (q (w 0x107c525429b820e 0xafe1ff859c8563 0x187a160c9bd098d 0x372161c08f0122) (w 0x208c2a240dd8ae2 0x243422284868597 0x27d431486270ac6 0x2cc448f83210e46))))) (q (q (q (q (w 0x13d2166c52d1212 0x2e7a167c3bb076e 0x44443a42e78f32 0x29aa088c8030fca) (w 0x1e1c41442e9892a 0xc7669e800c85df 0x2c5a000c00119ad 0x1be2191c3d1095e)) (q (w 0x74c0a0432581b2 0xc9e04581908283 0x72c0e281d11ac5 0xca625d8968838b) (w 0x10a0a0c1cb0281 0x2c50e426984d2 0x502195c3bd0776 0x2b44461432d92b6))) (q (q (w 0x54c091850e8677 0x7c5c88c2a867f 0xf342a2434182a6 0x116c16543438796) (w 0x272a165cba50af2 0x4641a04345803e 0xc94413436186ee 0xeac6d58784864b)) (q (w 0x64c0ce87a30546 0x34fc710834d068a 0x185430c856f1a2a 0xc94401833f092a) (w 0x37e45af83710c42 0x27d41a68cd5115a 0x7c59889cf0e86 0x7c5bb432582a6)))) (q (q (q (w 0x333c192434582a6 0x2292192c527003e 0x149c192838f999e 0x43c5344325803e) (w 0x27d45be84950a1e 0xe460a9801f1662 0xe4440689231005 0x149c5be8495067e)) (q (w 0x2cc44fa83430a8e 0x54c00f83250596 0xe6e2338ad28723 0x2304452801f1245) (w 0x54c1c883250596 0x2da41ec8c56864b 0x28cc51684690b96 0x11f43bb877f13e2))) (q (q (w 0xe462148ad10bc6 0x31aa1d2c9a307b9 0x7ac6a443a792b6 0x121441586ed0c32) (w 0x1884313842f092a 0x2e54380833f0ac6 0xd044fa899106ea 0x21840918b3112a2)) (q (w 0x221441288ad1006 0xa42a28443114e 0xd0c26a8507157a 0x54c293801f064a) (w 0x149c1c78527068a 0x11f44524345803e 0xeac14680da8787 0xdd4166832f066a)))))) (q (q (q (q (q (w 0x221400f834106e2 0x21840a98123104a 0x7c66788031156 0xa40d98abd071e) (w 0xb2c0a9801f0a0e 0x149c2a38343068a 0x2c6a06dc32509aa 0x16345e842cb8852)) (q (w 0x187a166c58b03b6 0xc9627c8a1d0116 0xd0604e80cf0209 0x36a1a2c47d1005) (w 0x7b43ce40db9b4a 0x8f43b9438f8f5a 0x36a40cc43cf858e 0xf7e0a98bca87bb))) (q (q (w 0xf3e1b683cf06d5 0x11f43a489910ac5 0x4c40e543e182a6 0x22b466a85cc881f) (w 0x4c40e383688883 0xe0c229c6a512da 0x11761a4876888b7 0x333a235c1a9074d)) (q (w 0x149c014846b0156 0x54c06d88750a8e 0x11be147851c88d7 0x34fc0408d4b199d) (w 0x36c293887508d6 0x2062a3845b02a6 0xc2206dc1531bed 0x3694040430982a6)))) (q (q (q (w 0xd645428c148103 0x11ae0a988fc88b7 0x139a0c1c1530305 0x54c2b5448782a6) (w 0x12660a98566892f 0x1442253c15312c9 0x54c28744c782a6 0x13d60a9850c89cf)) (q (w 0x158a286c1530ad1 0x54c275450f82a6 0x13b60a984ec89d7 0x144a274c15309d1) (w 0x54c576451182a6 0x14760a98b0a8a27 0x278a2a2c1531651 0x54c48f454782a6))) (q (q (w 0x15560a9864e8aa7 0x2cc22adc1531359 0x54c4a8456382a6 0x15a60a98b728acf) (w 0x20521f6c15307d9 0x54c5cb456b82a6 0xd7e0a9835e8b2b 0x22d22dac15315d5)) (q (w 0x54c07445b982a6 0x17560a98bda81d3 0x2b0a2eec1531221 0x54c49e45f382a6) (w 0x12ce0a984b28c37 0x2402312c15317c5 0x54c665464f82a6 0x19e60a989248cc7))))) (q (q (q (q (w 0x2d7a340c1531789 0x54c69f468982a6 0x1a960a98d7c8d33 0x1fda157c153055d) (w 0x54c0f346b782a6 0x1ae60a9873a83cf 0x15b2363c1531145 0x54c5e6456d82a6)) (q (w 0x115e0a984568dbb 0x8121fdc15307f5 0x54c24f420582a6 0x1be60a9883c893f) (w 0x248a136c15304d9 0x54c4d246ff82a6 0x9ae0a9826a8e03 0x2bba1f9c15307e5))) (q (q (w 0x54c512471182a6 0xc860a983208e27 0x14f2395c15316ad 0x54c47d453d82a6) (w 0xa60a980288e73 0x262206ac15301a9 0x54c715473b82a6 0x1d060a9893e8e7f)) (q (w 0x254a05cc1530171 0x54c133474582a6 0x1d260a9875a84cf 0x159a0a9c153133d) (w 0x12442c47518e3a 0x13aa3a9c7b11022 0xbbc3fd47598e2a 0x15c07442ef9aa2)))) (q (q (q (w 0x1d9e2388a8e8eb7 0x2b223b6c0571001 0x1db4443477b936e 0x60c4858d708edb) (w 0x1dfe1218c1e8efb 0x14323c3c0fd00d1 0x1af223cc4790a56 0x1af23c7c4c300fe)) (q (w 0x2cb2264c4c900ee 0x69c0c54799896e 0x1dc0c141a7825a 0x143a03bc0b101da) (w 0x1e962b380b19322 0x1eae0c989590ddd 0x1bc3fbc4770f49 0x38141538aba8ff3))) (q (q (w 0x3cc07a80a300d2 0x207e1a38aba902b 0x207a414cdef115d 0x224377481f8692) (w 0x5412985649073 0xd6c263864b005e 0x19a44ce89cf06b2 0x1c3439787230e4a)) (q (w 0x2314091852d0a1e 0x11dc437851f1176 0x1c4066808d019e 0x2aec10480210dde) (w 0x220c1b8838902d6 0x227c467834f0756 0x33601d881f015e 0xf5c20689351381))))))))) (q (q (q (q (q (q (q (q (w 0xe2469a8abf09aa 0x18442c8abb0146 0x207c06682a3054e 0x2284468803b007a) (w 0x2aea066c7f31022 0x5b41c583890c0a 0x20e43f980cd102a 0x6740cb87d30f62)) (q (w 0x64c3d588110336 0x3f43fb8072819b 0x5cc0b68c990a4e 0xa9401d838b1c0a) (w 0x122c41488c484a7 0x104c3c183d71422 0x220c0858073003e 0x2aec153845d0042))) (q (q (w 0x228446880a50146 0x381a245c253103e 0x122c081816d0042 0x2aea245c253103e) (w 0x28c0b3820b8416 0x253455d4783903e 0x1e0c081802100c2 0x1fcc129881f0916)) (q (w 0x20440ce81970f62 0x94e06681930316 0x5641d580610205 0x3254667415982ba) (w 0x113c23880b9115e 0x5dc15180650a4e 0x8c55d83890756 0x234408181070042)))) (q (q (q (w 0x28c10540b9903e 0x207c0ac80b902b6 0x41447180728173 0x5dc29387f882b3) (w 0xe2c7028c990f0e 0x2e605c82a50076 0x1fca0adcc371575 0x6740cb87b10172)) (q (w 0x2e612980cd0326 0x2e4105c18f1021 0x82a05cc0cd0326 0x33405c87d30336) (w 0x57c03540b98326 0x57e0318176819b 0xd7a105c9cf0ac5 0x103457b42538466))) (q (q (w 0x2714274448b8826 0x336a3c1c765092a 0x317a3c3c13d011a 0x7fc2d747ab8486) (w 0x1fde250830883ff 0x2f723fcc4a10a21 0xad418d42f585ea 0x20a6167888a902b)) (q (w 0x21e241cc00b0019 0x15a2135c26b0efa 0x14d41b0477d945a 0x20f611f891486c3) (w 0x2eba265c4cb0ac5 0x14cc29885110ab2 0x1c1c1f283db13ea 0xf96214855f0ac6))))) (q (q (q (q (w 0x14c62c485830c49 0x14ce0df81c30ba1 0x157c29883af07c9 0x158c3a185330942) (w 0x19942b443e58852 0x156629684988a63 0x15222afc38306d9 0x1d1c2b44549847a)) (q (w 0x178c6d78b668ccb 0x222e658898c90ef 0x31fa449c52d1999 0x25042388473086a) (w 0x228e04982d49143 0x125a45ac4890a19 0x14bc26348b788fa 0x2366382856691a3))) (q (q (w 0xda2298c4290a61 0x24425e48df848e 0x1c4225ec4cf0a2a 0x27c42d45159522) (w 0x111421848e5803e 0x23c64b58c3891d7 0x23ee24b89cd0859 0x234247ec53f07bd)) (q (w 0x1d642b341198232 0x1772468c3e30eb3 0x188c34448ff803e 0x11cc206844e9203) (w 0xdec32c490988e2 0x1c542b3491186f2 0x174248ac4871227 0x22c440346658cca)))) (q (q (q (w 0x27a272c4e509d6 0xdac48dc0290746 0x248e5bf8554923f 0xd7a492c6230c19) (w 0xcdc3c84927856a 0xed42e5889a8f23 0xe5c13c45cb8762 0x4f43f18cda872f)) (q (w 0x24de0d88d06926b 0x40c083841b15b9 0x24f6098816c8837 0x6422a2c47d0a89) (w 0x250e09b893f8726 0x57a066c1570199 0x149c235406780ce 0x1484537852482af))) (q (q (w 0x252e4b8855a82bf 0x1f3a4a6c475110d 0x200a4a7c80d0336 0x13a24a8c80f16d2) (w 0x156c4e18d6112be 0x256668b83de92a7 0x176a105c20b15a1 0x6e42b449658486)) (q (w 0x25a620f8b1a8373 0x25c61ff84010bf1 0x25d64ed87710321 0x1f244ba8c6f03dd) (w 0x21e404f8193035a 0x11d41ec8301003e 0x20724bac47108ee 0x149461e89878272)))))) (q (q (q (q (q (w 0x11540af4989803e 0x26cc0708b550276 0x262631584711312 0x13aa4cbc6a7074d) (w 0x25f40f7499f817a 0x12543df89c5133e 0x1434391899d09ce 0x43c0c2801f08ee)) (q (w 0x262452681af12ea 0x6b40c984710352 0x7c23a83d9132e 0x25f668e819092eb) (w 0x27144cf81ef12ea 0x29343df850d0e46 0x265c0c981a9035a 0x11d41ec86a7003e))) (q (q (w 0x9e44c4847108ee 0x3644c181ee92eb 0xf6435380af18d6 0x9e4180809f0326) (w 0x64409b8c6a9313 0x11d435389891347 0x25d413c847108ee 0x6143538d2888e3)) (q (w 0x2626693828892eb 0x25d64c4839f12e9 0x27c4ba83a30725 0xe4e35389a30602) (w 0x43c09c8b3510f1 0xea44ad4975803e 0x1b841f5498981c2 0xb8c15e801b0d66)))) (q (q (q (w 0xc5c33180ef0c0e 0xff400f833714fa 0x23bc2268b2f0926 0x11cc33b86c1138a) (w 0xf6439787230e4e 0x3640f78983092e 0x12244ba8191015e 0x6b43cf87df0f7e)) (q (w 0x256c0c981af0352 0xa240f280e100ea 0x11c420f83931312 0x96a00dc279003e) (w 0x34844a3425b9726 0xdfc62d8185830a 0x21d463d85491a5e 0x8ac53a42bd803e))) (q (q (w 0x18a41468295050e 0x229c12d85e3135e 0x125c3f28825110a 0x1f1419b864f0cc6) (w 0x22b41808da70326 0x265419b80db057a 0x1f140d787a30352 0x6c1808da7035a)) (q (w 0x10ec5aa401b84f2 0x36e293852f19c6 0xae442c895d141d 0x204c06d88b51236) (w 0x1e6c0c98851108e 0x27c0d487db035e 0xe54180801f108a 0x247401a8b1a81b7))))) (q (q (q (q (w 0x16f41bd8a7512e6 0x7c2f1844913ce 0x18a43118515072a 0x1c8c519833712c6) (w 0x2144409853f13be 0x1e6c0c9864d0f76 0x27c0d487db035e 0x215c180801f108a)) (q (w 0xe54425839501b6 0xb8200dc2790036 0x6e00d82790052 0x5e406dc0290155) (w 0x24e423a401b8036 0xeec582425b87ae 0x11ca15ec1c70396 0x1e0c31c43179282))) (q (q (w 0xe4e30b86210c3e 0x2a9425a8e2f0e41 0xff605781aa87d7 0x6dc15383490755) (w 0x1136023801a8893 0x222a238c3951291 0x24ec00d4493968a 0x1b86691801a8a2b)) (q (w 0x1d121ccc39907e5 0xecc3c743f3803e 0x139627184e48e8b 0x600280030001) (w 0x1862001c52d0721 0xdd454c40058e5a 0x17740fe8d608723 0x2b240b089bc83fb)))) (q (q (q (w 0x17bc21e41618ef6 0x1dee4e58806887b 0x1e0e3e480b710c9 0x42408381b7004d) (w 0x1f240cd8d608213 0xcdc2a9478f900e 0x12e4168861e8f37 0x211605589588f47)) (q (w 0x2032425c0150ca1 0xa464d488b988a 0x9ee067827a9273 0x15121a0c8f90681) (w 0x5140b84545866e 0x252629688a49277 0x14924acc3e3090d 0x25fa4b3c52112ce))) (q (q (w 0x64222803308c2 0x13d42738a6b00f2 0x27144ce8a4109d2 0x2c7200cc52d0942) (w 0x1b6037806d0362 0x6c643580c91019 0x1f3a222c0bd0e19 0x2564274886b017a)) (q (w 0x2566471890888c3 0x121c2ae8cf30361 0x3414435497589d2 0x121c4ba860a9307) (w 0x125c23d8980890f 0xa84651460b8932 0x238c038429d853a 0x25d65fd84488543))))))) (q (q (q (q (q (q (w 0xcbc28e84531021 0x9e40c98ddf0756 0xa764ba829d1002 0xa724c4c3831bbd) (w 0xe141a5429d83b2 0x64c37480290756 0x377c1518989053a 0xeac1a38c9e853b)) (q (w 0xdfc1c08ca29313 0xa7415189751312 0x27449e429d8326 0x25d604582d8927b) (w 0x115a4c4c7510aad 0x303c43249a38466 0x1fdc5b784ca934b 0xa43ee49ad8942))) (q (q (w 0x2b5404049af866e 0x6a40d78d42936b 0x26be4d787b2936f 0x166a061c0c31b11) (w 0xb0a106c215041a 0x13fc27c49c18af2 0x31646c049df895a 0x12b625683c91066)) (q (w 0x278e440857110fd 0x11c24f2ccf510d9 0x101426449e78466 0x13264b68c38880b) (w 0x31b24f6c37f195d 0x188c17549ef86fe 0x317420c83d685d7 0x27d629687a48833)))) (q (q (q (w 0x12c62588bc917b1 0x22ca4ffc12b1555 0x160c45e88cf1406 0x188c44548b38b12) (w 0x235431f88d69117 0x308c13885d88c7f 0x10de21b8a7884e3 0x2b32500c71509d1)) (q (w 0x1f92501c08d0112 0x244c2764a0b88e6 0x1c2c1e083ec89db 0x13d403f865f0dea) (w 0x14dc66743c1921a 0x16ec5ce897087db 0x2bd45c045518aa2 0xcfa37ac2c30976))) (q (q (w 0x2d343ea855d13ee 0x15ac4f687b30fbe 0xa43ee84df19ce 0x125437a87e90586) (w 0x188425c87e7011a 0x1a222b5c0930c2e 0x1fa467389f51c1a 0x7c310855b11de)) (q (w 0x185437a82d10fbe 0x358a2b5c56b0c3e 0x282a30ac5a9044e 0x1bca385c47708fa) (w 0x8a42e1456b8ad6 0x31946734229883a 0x2ee412b441d8a4e 0x8cc3ed850f08ee))))) (q (q (q (q (w 0x2b441b88c790fbe 0x159c4c885e3083a 0x15a43a38daf0eee 0x173420f86f30456) (w 0x178c2b487471636 0x1d3c51f441d8ade 0x7b43ed870b1b5e 0x2b4c2cd83d903ca)) (q (w 0x1f742b7855b15b2 0x15e43f785b30052 0x15ac3f2841d0fe2 0x15e437f87ee883b) (w 0x2552385c41d0ad6 0x36d433087e70c52 0x173420f824f1262 0x149c67389811636))) (q (q (w 0x333c10985bb0e8e 0x178c35b861b0ad2 0x107423e870b0fe2 0x1f5c3f580290fba) (w 0x93e2b5856f0fc2 0xa404f81ad0dad 0x1bca20ec01f0fbe 0xa448d86d712ba)) (q (w 0x93e127801f0fbe 0x27a2b5c4950995 0x7c3ef81930052 0x239c4db864e8e17) (w 0x26bc014809f0dae 0x117c00f87df049e 0x107620e870b0036 0x26046258b991b69)))) (q (q (q (w 0xcc423e8ccf07da 0x18d42dd87770e9e 0x240236bcdaf0eca 0x36bc391850f0be2) (w 0x145c09e8bf08e17 0x17f412b84490de6 0xdc41ba82550fbe 0x312c6da8647049a)) (q (w 0x1c2c67385371302 0x1d943bb86350b76 0x36bc4d783310e9e 0xa43ee88e70a3a) (w 0x1fac12787f3083a 0x176a127c7e10fae 0x1f1c6dc441d9436 0x21323e3c23308e2))) (q (q (w 0x36843e3828f0522 0x1647680048f8f 0x32069c0d31699 0x69606c8423034a) (w 0x96a211c0b71215 0x2212dc3f50cf6 0x325a3ebc3890716 0x2d44472423f847e)) (q (w 0x352c34c47e7813e 0x6bc0268cfa8d33 0xa43f380db0036 0xa42a288428fd7) (w 0x6c3f5864d0f76 0x213601487e70326 0xf04301857f1431 0x11a408b804707b2)))))) (q (q (q (q (q (w 0x27c442b84290aae 0x204c4238723133a 0x33ec23f850d0fb6 0x6a4673801b035e) (w 0x36c3f381930a12 0x1fac014884d10aa 0x15e43d18ce48783 0x21541e082b910b2)) (q (w 0x11fc28681ef109a 0x339c00d81af19f6 0x214434c81930a12 0x1fac3ed8813108e) (w 0x36c01487e70352 0x17946a388568573 0x110c01b844b0bc2 0x33fc59a811713e6))) (q (q (w 0xf8c1ed885910aa 0x11344cf8b2f0a9e 0x204c3dd87db0572 0x27143f5884310a2) (w 0x11fc28687230e52 0x6a40d78ce719f6 0x142432687e70326 0xa400d845f01b6)) (q (w 0x259411f89e8806f 0x191465d85e103f6 0x267c31082f307b2 0x27144e78a890c3e) (w 0x33e43918725092a 0x7c0d080bd0932 0x23c0c5423f8af2 0x15e430f8a1d0196)))) (q (q (q (w 0x43c61781868573 0xbce15c849509ce 0x13a20a1c9c10285 0x270c0a18187015e) (w 0xbcc15c871b092a 0x7c3df81ad11e6 0x14242bc84e30052 0x1cf20a1c01b08be)) (q (w 0x61e2bc801b08be 0x61c42d823f0285 0xa406d801f0a12 0x50e0a3852d006e) (w 0x8fe0d080bd19f1 0x1c3c0a489cf1829 0x1284216819515fa 0x2dec66941958a5a))) (q (q (w 0x2bc0d5879f0346 0x8fc3df81ad032a 0x14b4014885b0942 0x7c44180db003e) (w 0xae61cf81f2832b 0x353c15c818506d9 0x65404f824318f6 0x117c06d85090286)) (q (w 0x50e01b80290036 0x28244f786e31539 0x90c0d687cf047e 0x50c435887f013e) (w 0xa406d801f0a12 0xda0a1c52d006e 0x263c3df418584ea 0xa442d8193035a))))) (q (q (q (q (w 0x32dc19b878c832b 0x65455e801f10b6 0xa400d862308fa 0x7c44180db028e) (w 0x12e45c542758a5a 0x9d42bc84ad17e6 0x7bc0c2887d10fe 0x50e014801f0286)) (q (w 0x1ecc0c3854f0fe5 0x6b44db87ef0fba 0x142404f81930352 0xa400d845f01b6) (w 0x10b45d08a6a830f 0x9d6250830b0606 0x1d943b780190161 0x188c13a8639128a))) (q (q (w 0x216c40d81ef0a5a 0x220c00cc01f0052 0x25ac4fc40b1803e 0x2fcc09589ff0316) (w 0x1f7c43f81a90162 0x7c0f7818710e6 0xdc2e2802901b6 0x2fca058c1430a5a)) (q (w 0x6143ef81a919b2 0x36c00f81430162 0x2441fc40b18052 0x36400d845f0322) (w 0x2c42c980e101b6 0x3842e2801881c3 0x50e0d7895a8033 0x15dc4f885950e69)))) (q (q (q (w 0x143c188870d0e46 0x1e7c23f801b07c6 0x36c03a80190286 0x21c440d852d0b8a) (w 0x3840f7801f10b6 0x2fcc00d80b10052 0x27bc2be40198052 0x90c54e85871b16)) (q (w 0x164c00c8d4f00eb 0x6c22f85090162 0x14b45f54019806e 0x6444080b18036) (w 0x6162d880e1803e 0x9441d589730329 0x2c6c2e7800306e2 0x14b41f0847d10fe))) (q (q (w 0x36c07085b30b7a 0x22042f1801b0852 0x81a001c01f0032 0xa7c014828b0b4e) (w 0x236c58d83d90ade 0x8ac3a789f11466 0x1e7c240851515ae 0x614001828d0546)) (q (w 0x220421480370bc6 0xe00d801f0032 0x15bc29683e10595 0x20d444188810726) (w 0x6c10f834b05da 0x216c3df80bd065e 0x7c06d823703de 0xa464c80370032)))))))) (q (q (q (q (q (q (w 0x26c35e40038006 0x3bc07880450166 0x1614000801d0b7e 0x84c1bc891c803b) (w 0x54016807f024e 0x172c2e785fd0c96 0x11a42ab84f50a66 0x26745198a2d139e)) (q (w 0x1c8c394872513e2 0xdc1398179003e 0x14240d48ce70032 0x27c22f81af132a) (w 0x161406d80290006 0xde2f1801b0852 0xdc0584045999a 0x64c00c87d10a1a))) (q (q (w 0x14240d48ce7035a 0x6c22f81af132a 0x36c0148003013e 0x194405d8c04806f) (w 0x64c022801a8137 0xc04f81a919ce 0x11628480db0052 0x54c03f81171095)) (q (w 0x1fe00d8b351376 0x161426285bb0dd9 0x4540a6809a8177 0x108421580bb18aa) (w 0x84c32c866100fe 0x1754322837b06f2 0x117c4ca819316ca 0x21b42c280370036)))) (q (q (q (w 0x1cbc33b889b1076 0x1fc414c8725139e 0x6402281af0f5e 0xc04f81a919ce) (w 0x1fe28480db0052 0x1964488862901a9 0x2d8204dc5850ca2 0xde4075849d080e)) (q (w 0x54404b80b309ce 0x21b401b8193022a 0x19f433b889b1076 0xa64391899d0e5e) (w 0x1140d787af0fe2 0x27c0d48ce70032 0x142406d80290006 0x45c59a409780fe))) (q (q (w 0x26a05dc01b0856 0x17ac44d883b012e 0x2ec3d7807f008e 0x640d480450fe2) (w 0x6c22f81af132a 0xc04f819301b6 0xccc00e40478052 0x19dc03f85e9008e)) (q (w 0x1fc43d782990e5e 0x114436883b1136 0x6a467381930032 0x27c00d81af0a12) (w 0xdc06d80290006 0x244404c805e803b 0x67c05986510cb2 0x19dc33e83370002))))) (q (q (q (q (w 0x1cbc2f585e9052e 0xa6454980bb15ca 0x226c46587f10f5e 0x74058886d1076) (w 0x6c22f8995006e 0x339c0d781930032 0xa4001809f0352 0x1774000c50901b6)) (q (w 0x760d7818c8033 0xde0df81c30b99 0x35842ee84851301 0x11e3be8e0a808b) (w 0x31ec39b8c790395 0x17e6de857d0486 0x1fe00f891f1105 0x24c5d386d5097d))) (q (q (w 0xe5442c805f19b6 0x4462802910de 0x6c22f807f01b6 0x231202fc01f1106) (w 0x21bc1cb813b0002 0x7c441805f0052 0x1bbc09b832680bf 0x127a04bc75300ff)) (q (w 0x2edc100857f0c2a 0x17c197881f0692 0xfdc0ad40998052 0x151a04cc1b70132) (w 0x17c2a3409b865e 0x2643e98337016e 0x22c1628085012e 0xaac014886f011e)))) (q (q (q (w 0x1fe377807f1022 0x25e02f80b90e55 0x1fcc27081310ddd 0x138203fc07f012e) (w 0x17c4e54097826a 0xc641ec8a3a8133 0x2c605e8337133e 0x26605c80991189)) (q (w 0x2ce02f80b90bb9 0x1a4c37740bb88fa 0x368421d88d681ab 0x1ccc377857518ca) (w 0x358424285271b22 0x233c44f85930bba 0x1a943a380b900be 0x13c029856481c3))) (q (q (w 0x8cc147829103ce 0x15f412488d70c7e 0x6dc06a881101c2 0x227c41f85130f62) (w 0x2e4014886f119e 0x28b404c80bb115e 0x159c4c888830d4a 0x26602f807f10b2)) (q (w 0x115c12e802b0071 0x19b42fb8661045a 0x1774022832112f2 0x18a431e8641094e) (w 0x29f419b853f0a76 0x23bc04c87d31ac2 0x159c2ad8a2d1322 0x1fc44180b90d4a)))))) (q (q (q (q (q (w 0x227c41f802910de 0xe642c805f119e 0x1774294847b0dd9 0x159c4c884791ac2) (w 0x16d403d851080ff 0x1ee2b3871d023a 0xc6204cc3e309d5 0x11f447e40b9866e)) (q (w 0xe42448b828177 0x2cc23e88ae81ab 0x1f4c1fe881081c3 0x22ec05887570eb2) (w 0x168c50688d507ea 0xa2423981e507b2 0x2b644e189930072 0x35423b805f0ab6))) (q (q (w 0x384059802910de 0xe424487b08073 0x85c2d640398166 0x52460a405f8446) (w 0x43e440b18296 0x35625a8a528167 0xddc61840e18072 0x3c6311887681d7)) (q (w 0x30c41fd850b0995 0x20aa08ac623056a 0x1aea08bc5290a56 0x25044fe412799b2) (w 0x52e11981e68293 0x1aec0998acd14bd 0xacc3e3414d896a 0x1aac3a382b5055a)))) (q (q (q (w 0x5462aa85690296 0x297a0a9caa50071 0x1d7c306856f0492 0xeaa0adc7bb0ab6) (w 0xa40c98ddb0696 0x2afc09986ba830b 0x135c0cc418785fa 0x18c40cac4b5154e)) (q (w 0x49c01481870c5e 0x65431741878326 0xa40c383891746 0x1f420c3c193024e) (w 0xa8c3dd826d029a 0x1cb42e0862d0756 0x18840c385270a82 0x49c3da8029196e))) (q (q (w 0x22c06f414d8326 0x1f3425a8a670c32 0x12dc26840df8052 0x26a0c3c97505b2) (w 0x28453382ff015e 0x26e2a187cd096e 0x2862458ccf0f89 0x61c04d856b0331)) (q (w 0xe42a087bf056a 0x1f343e18bc90142 0xf7204dc7bd0a4e 0x4d41b582ab0ad6) (w 0x9b43e880a10136 0x32dc06f80390c46 0x2f242938029024e 0x26e2a187cd0f86))))) (q (q (q (q (w 0xdf41a682b502b5 0x1f4412c868d0db2 0x1edc1368c310d12 0xa43de81470f96) (w 0x14dc02340a18c46 0xa3415180a10ac2 0x147419783350756 0x64c65b87c10f6e)) (q (w 0x11e01c80290f7a 0x26c0238aa70d75 0x64c0a681270f6a 0x34443c2404785b6) (w 0x18641ee82a1154e 0x26e3e187cd096a 0x89404d851d0071 0x61415383ab065e))) (q (q (w 0x1ed40148cb7008e 0x11e0a68193024e 0x142a1808b14cd 0xdc425a80d50c32) (w 0x183c087895e800b 0x188c15a83fb1862 0x19a43af80050072 0xe0c3df85550ab6)) (q (w 0x1f340a6804706e2 0x64c0148cb70f7a 0x143158dea800b 0x377c4f586ba800b) (w 0x1aea002c193000a 0x11e0c98ddf149e 0x11d404dc3d91419 0x107c56d87cf03da)))) (q (w 0x159c56c871d098e 0xa465b87bd0ab6 0x143e481230326 0x49c3da8a390f8a) (w 0x50c193008e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,745535),(1,12482994239),(2,986406526094942232),(3,14794586003383372562438),(4,1026919682631073939),(6,9799073808),(11,10847144907794660253719),(12,6107562016),(13,639039),(14,10671571089),(15,516155),(20,183),(27,199018853261347),(28,1982578),(34,1837523627978244128),(35,968359691992440856),(47,127006882013353),(51,66498631664601462463430801),(54,62871485216827957417484428),(58,1058472371571613871),(59,708186329566259025597912260627),(61,3357640721874572009491),(62,282270278373146871828672757766),(63,123314123359377918960058400),(64,1094496220117393614),(75,120409074057373),(76,1540287703248658454),(77,196825936879654),(79,102816552321087),(80,64985371028848330309640216),(84,1040450275608486038),(85,12215107647),(88,1711431082534215707),(89,119856968491032),(90,1026919682631073959),(92,11437260579115939078166),(93,43434870308893),(97,93694961032858202682998803),(102,8154397715624180719752),(104,7674696811760307019912),(105,118208171557017),(107,1058470171944542355),(109,1294399),(110,109412029908202684592807978),(112,777500097263769103972054827067),(115,206715904385080),(116,11677450286),(117,517964538843717661),(120,63229099753532),(132,65289373785574159936569492),(136,94908277736063161128828978),(138,4243160998608175063095),(139,14315123812294747291714),(140,1558295503815794717),(147,7932820615057198219288),(148,1825580289944514897476308764278790),(160,15772172434),(161,10671513745),(164,68916704772862492213264529),(165,2170465435548038798584885272657951),(168,2170465435548149497066474818519071),(169,1017933926738837618),(170,8707921672960638042284),(171,121503819956256),(172,310374242490502703344517289643383903584392),(175,986400482137440410),(176,986395533462945950),(178,1504261105521385542),(189,127006881923177),(193,10551816850933027127318),(210,968361341193682977),(211,842260552030011537),(213,87421443293329),(216,8486322015906839584791),(220,1053968766306074672),(221,1196067),(226,15503736978),(227,13020520594),(228,13020586130),(229,1859730),(230,36907153987862764770594145870674396140674992062488),(231,14905419600110310195234),(232,13020504210),(233,13020536978),(234,13020602514),(241,107214464712872),(243,2028404386284037918960722901221407),(244,13892968594),(245,117570471175457090184601610),(247,1753174),(249,8412566580757278351528),(250,10847144907794660253702),(251,932356187030601873),(252,102815008776220),(254,927827294809473056),(255,1040455772025577647),(256,100067236446375),(257,1035927981531660455),(258,57177759023121),(259,126456052383911),(261,58830046609468),(262,1612345298024603689),(271,12416573609),(276,1908873),(284,10994736874783114616842),(285,6126025544605040431963892701560870),(287,27808503953935104232103961),(290,102266259734699),(291,128654538801323),(292,8670987648569691291822),(293,128655344124075),(295,1277980),(297,481917599077490714),(299,85771571306524),(301,69823399137573463825858662),(303,196825936879714),(306,1094503917571096749),(307,8080583716077746520086),(308,112162065580173),(309,708167595791297905581151739926),(310,63778855813182),(312,1058470168789909645),(316,10603716638),(317,64986551913254707258335368),(319,129207784661199),(320,56825306493165181198278796),(329,1035907085977919535),(333,55616786528941771532173456),(334,6899870500373311791134),(340,13288734801),(343,58830449238058),(344,113812741693515),(348,8412566580757211185313),(349,11289920813158069854226),(350,1094477526070550674),(351,13208337187767570735142),(352,8670987649120252543122),(353,133605830647955),(358,127008962429102),(359,14497276099),(361,950361788171845811),(362,1089971177462849682),(363,8670987631525717426336),(368,12215115830),(371,127008761389254),(372,203423812050994),(373,13651108578535833821239),(375,963870386419859479),(378,8929070911222122463402),(388,414381199000584218),(395,8412670174545300701329),(398,113259496734767),(399,85772108709921),(400,6979829816),(401,8966171583096624423118),(402,73450582442805770187129014),(404,1094495670428229779),(405,133603750527158),(406,129205636694175),(413,14020579458185006104636),(415,12765561280206010277919),(416,4624921765511848427887129443590280),(417,14832845001),(418,113260301525022),(423,842274297200484497),(427,1414163272303001642),(428,1414163272303001626),(429,1414163272302936090),(430,842273196547989558),(431,32438948806682),(432,133596770164765),(435,13577839586020957044783),(450,102816485187731),(451,6973711525362110013470),(455,8486322008206566809616),(456,1711431637256331309),(459,10603716663),(460,708167595791243854139286085654),(461,1612345298024783947),(466,15385678982215023157279),(467,106664373256351),(479,12027736546106740891654),(481,119860592590929),(487,73450656103665879947215002),(494,65289927304997659861041304),(495,50582904094752),(498,34760565327027762765479967),(500,247614002861602096447494873094),(501,73450877604221746274427030),(502,5704900670),(503,1040456872678252694),(505,409860003831472150),(508,1035946125889749142),(509,517946946456313882),(514,136128400686889749762659555718424179056646),(516,1094478076094660755),(519,124807120396443),(522,127008761372879),(523,65289705903524282327285908),(524,73450914551760238665105602),(525,4624936620792319960538468557439124),(526,129207784415402),(529,86441553675610017862246425),(531,15638143153),(534,1540294300586926102),(536,12175256455500821782538),(537,262473514573395310948597170186),(539,8670987641972487307438),(542,8670987648019868516524),(543,128656686547147),(544,13356496664934795034666),(546,3394592766715301912601),(548,103365435662481),(551,1026942225639629000),(552,129207784276138),(553,1094481374696923293),(555,32989308600346),(557,4243165501108223623194),(558,842269898684211353),(560,103371643899063401735405647),(565,63777848885280),(566,1819518574713471015),(567,16617053857906804222971018080703340578),(568,11142297321521979711530),(579,103371644007166290231484498),(581,1058466323519627465),(585,842260551761535062),(587,23622975520),(588,23623073824),(591,133056342507576),(594,12470404365078758055954),(596,1094495119531794579),(600,68916852351314832554958995),(601,4243233078742872473638),(606,121510397894811),(607,73148646149317541103878290),(608,1089990970819895442),(611,1558296054712582170),(612,8966176072400452837530),(613,522480784197009458),(616,968390482211307670),(617,13892198475),(623,133605830852786),(624,102816283861146),(626,103371201177208933120139334),(628,188022327492630),(629,188022327394326),(630,391858252256100374),(631,1026940026482221263),(634,1558296054712647754),(635,68916704763853643288092819),(642,1026919682832433320),(647,23623073872),(648,1558295504352788506),(649,23622582289),(651,810742502202245148),(654,7718027320),(657,986403780672307293),(664,3984978655114472964138),(665,199018785882147),(668,15052993575241854238749),(670,927827295346589758),(674,463914196019707929),(675,279253966913945622),(676,12550791341),(678,63777781825596),(679,284754017687187878264692801561),(680,13873609061611803844679),(681,7785136184),(682,3539006),(684,23623065632),(685,3440702),(686,1540278906819895327),(687,102815746990234),(689,3407934),(690,2028404386284037923462673126735878),(691,3506238),(692,3473470),(694,279249568330498086),(697,194620672491619),(698,194621209362531),(699,194621209395299),(701,7674638261117061898385),(702,16242229475),(703,16242262243),(707,125356406612143),(715,1504258906229694538),(730,279240771163602966),(732,3383355),(737,15638003880),(739,24696913997),(740,11437499272096421175334),(741,199027308986435),(745,10671570977),(750,5369217056),(758,12550660253),(759,15906472108),(761,93698170950976262201860146),(762,193520153657361),(767,931042143926343184131169910831),(768,15772016813),(770,761196308224680076),(773,15054128486196712063008),(781,58830852063294),(786,522480785270915134),(789,14698143901),(792,16443408564),(801,1099011914909573335),(806,100067236323391),(807,63777043578912),(808,14351864145614343323654),(809,126458200187082),(810,14499438098204019736582),(811,14647012050793696149510),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,56628607131665),(818,481939041164967978),(819,3514655),(820,3547451),(821,1040450275608510671),(826,3514649),(828,7785472062),(829,125908511481958),(831,3383583),(832,193524852269086),(834,963869287847886934),(835,3547423),(836,63778922922046),(837,247606446115881701997610811420),(839,29922832695026112912244742),(840,262474119626695491017844785186),(841,986376289995923603),(842,1094495670428459155),(845,3350823),(846,3186987),(849,1558295504352665629),(850,3473467),(851,1695939),(852,11585073225236054728730),(853,3547439),(854,1035926881885814886),(855,129206509478033),(856,896335087443214807461178212459),(858,208914994651196),(859,58829241303088),(860,409871550515511325),(864,3547447),(865,208919893794908),(866,13577857559734784491536),(867,4243233078743140909098),(868,3350841),(869,1044962121573064870),(870,129207314800721),(871,13060772240176380764199),(872,1058470169796755610),(873,121509928059024),(874,986406528444883103),(875,287232315174581424816166199330),(878,409869901449396250),(879,1196099),(880,3800421136336442097686),(882,14942313105852063088706),(883,1196133),(884,10604396574),(885,15436234854),(886,15052993570294320398402),(889,10470178844),(890,133605831172243),(891,15704670314),(892,6912720952),(895,6912860222),(896,103371644061172647355605014),(897,3481935),(898,3514703),(899,3948017612972844769342),(901,63228965781566),(904,23622582301),(905,1585386929427447840),(906,3514711),(907,4929207435329698817189611755372738),(908,2332704912893443004169322554933270),(910,3514715),(912,15705358563),(917,4161011741),(918,16443482301),(920,10551929453568162258970),(924,188030850195478),(925,63777848918048),(926,8670987648019868377263),(927,5302108192),(928,56630218047536),(929,3416427),(930,2028471242300489109506482273075206),(931,3481963),(932,23622574097),(933,8929282601847367581901),(934,11585037195888474431514),(936,2842686),(938,100067236364351),(939,47833453879327),(941,95662813724703),(942,120409073991837),(943,3449203),(944,1396146124410445865),(945,1657388991282651216),(947,936859783771848751),(948,842274297200484505),(949,114363101438023),(950,113262785183791),(952,981902926938300506),(953,1026919683100868776),(954,1414180314733232157),(956,93693780387187691532574747),(957,981871584346374174),(959,71032435529555147406688412),(960,13577839545336543887408),(961,8043600154838469697559),(962,837771247731761298),(963,8634062628076712550547),(964,128655344132262),(965,1058466873409683661),(967,8043492068447547506750),(968,684626312023171088),(972,8523382168583599734931),(973,63775835611161),(977,1094498968694907027),(978,6174670910),(981,1058472368820109487),(988,579418203932035384258610061344),(1003,1026924630164873363),(1004,1053945129088696474),(1009,1053958323832209555),(1011,100067236380735),(1019,4243165518152533000218),(1020,12765664862997775466522),(1034,93695994050526330417889302),(1036,12215009334),(1038,12483444794),(1040,10738720795),(1041,133605831188693),(1043,13825622094),(1044,14497112150),(1047,14630928474),(1049,133605831123122),(1052,13087408144),(1054,129204361732241),(1056,16617114724944771795730637837180223498),(1058,8043600158136333500446),(1073,8966176092743230144678),(1083,63778855567420),(1093,13872987458213014601758),(1097,193520154042400),(1098,14564376781),(1104,69823878784447326914625681),(1105,1089987120515678387),(1112,8043744286519219970071),(1113,1666464917665529957),(1114,193520220766225),(1115,23622967328),(1128,463918595677077526),(1132,2744382),(1133,1504246261309063238),(1134,183623744045126),(1135,8633923006042299809964),(1136,196819561537571),(1137,1026942225639678146),(1138,100066296062006),(1140,1035907085977903135),(1141,12175256457150223441930),(1142,851282596369686674),(1143,3449209),(1144,8670843515787281645719),(1145,1040455773099507878),(1146,193519348686880),(1147,1094503917638443206),(1148,8412692696941886718105),(1149,4243161012353412366358),(1150,43984626122781),(1151,5369192480),(1152,63229167108158),(1153,25233883239),(1154,8486484160886587252763),(1155,2892063),(1156,1026942225639669967),(1158,190221619118106),(1159,119856431865937),(1161,2809918),(1162,47834259308606),(1163,126453501706321),(1164,86871082934302),(1165,12685107263),(1168,3481959),(1169,279253416822489110),(1170,203417369460786),(1171,517946396431958042),(1172,1058466873409683663),(1173,121509995208909),(1174,968389932254576791),(1175,1040456873416392902),(1176,1094495670428688586),(1177,927841589400092719),(1178,8634062628076712738963),(1179,65289410557456870878118033),(1180,12483543103),(1181,4462669911486872350414054800654482),(1182,56826413324833400894414988),(1183,846779544954421395),(1184,8412670175645416308881),(1185,103366643671187),(1187,129205167055014),(1188,119860592615502),(1189,468430992672538662),(1190,111063963557966),(1191,1035914785915191329),(1192,13577857593823336398878),(1193,8080367506460315484182),(1195,1058466873409659027),(1196,1026942225639661762),(1197,10738720915),(1198,1094478076094701715),(1200,113812943978641),(1201,522452195149586457),(1202,1062978719843836079),(1203,8929210537655118545042),(1204,199025228603490),(1205,13020586135),(1206,133603683426483),(1207,8523413693780991590574),(1209,526977238139502632),(1211,208914457518133),(1212,202317387653161),(1213,118211527385238),(1214,968380584257904794),(1215,262466865186225991416331452422),(1216,1837523629790265410),(1217,13577839566227331530800),(1218,8634062628074900676755),(1219,986390583647100986),(1220,3948017612972643303450),(1221,118208238706841),(1222,14362493014),(1224,3514721),(1225,3449143),(1226,13825605713),(1227,113811198836895),(1228,9003105611335123452051),(1229,86322065391674),(1230,3383643),(1231,1540278906014588953),(1232,12765664862997775114269),(1233,481918149437284378),(1234,8043618185727237677083),(1235,837756952402681914),(1236,11437373169657520209951),(1237,9003105606939157643476),(1238,465521976333532556917394300990),(1239,85772107980828),(1240,10671571097),(1241,120410684514451),(1242,8966113033551817031834),(1244,954875284611940498),(1246,14765744323),(1247,134156727279763),(1248,1094503917570711699),(1249,3449175),(1250,3383639),(1251,101166882226237),(1252,963870386419884183),(1253,6107414560),(1254,2892119),(1255,3416445),(1256,842261101920067731),(1257,16309330098),(1258,63145794622820694554183815284818018338),(1259,120409073901718),(1260,1026940026280861894),(1261,102815008776282),(1262,14430003350),(1263,1094492921246458006),(1264,990912328102273181),(1265,8634112156672665083962),(1266,8634112154473641828406),(1267,91277847448039477437923375),(1269,986406526632845459),(1270,133603213615258),(1271,133603213615274),(1273,2028466291749516060052333485178886),(1274,6107562046),(1276,1094503917571162290),(1277,127008023118031),(1280,235851083300886),(1281,1058466322848080019),(1282,68916852369334729629515930),(1283,8486484121853924925523),(1286,196819494158374),(1289,8670996655768946098330),(1290,8633787858466026315806),(1291,6715425585332479049791),(1292,1040455772025569454),(1294,8966135548799832473746),(1295,128657491878086),(1297,4243215057748434214974),(1302,3481969),(1304,8412701696994047139994),(1305,3383659),(1310,101717040799896),(1313,8486484158686758821927),(1314,1058470170803527855),(1315,1094477525197996179),(1322,102816753819802),(1323,106696632786993186939289663),(1324,102816149790893),(1325,120409073909919),(1327,927825089276403736),(1333,203417369329714),(1336,990912328639144095),(1337,1040450824827379878),(1339,711652307833905182),(1340,1058470170803519662),(1341,1062978719844098255),(1342,206715971100697),(1343,118208171557011),(1344,10671570967),(1345,13208332681418425950255),(1347,208914994790429),(1349,129207314800838),(1350,13651113095330943262770),(1351,113260302041135),(1354,25233776696),(1357,11744403495),(1358,129205167063215),(1360,6863008549519725232191),(1361,968376734960574611),(1363,1094495670428213395),(1364,986406529451647123),(1366,1026919682631098536),(1367,86871888756769),(1368,990912328639144083),(1369,1094498968963571893),(1370,11745444009),(1371,15369650290),(1372,27586958531725566733702461551460960173513735553030),(1374,14429708441),(1375,8117414155484147122321),(1376,11437499272096421175318),(1378,62871706577752443885592712),(1380,14698438810),(1381,16242221173),(1382,1058466323049865370),(1384,208914390679612),(1385,196819494387782),(1386,1094495120404332698),(1387,202317320814640),(1388,3449191),(1389,127008023109834),(1392,1089970077414260853),(1395,1914089222441812010),(1396,113813010128967),(1400,1094495120471548054),(1402,1094498968963555482),(1403,1058466322915647686),(1404,819750799357165599),(1408,120410617782426),(1409,86441406115155582617075737),(1415,124806650757288),(1417,50033282596926),(1418,127007620407462),(1420,986391685037965471),(1421,199018786078794),(1424,129207784677578),(1425,1094503917571113162),(1426,129207784538314),(1429,87421711704209),(1433,73450582456316567458594962),(1435,10738720791),(1436,119856431865872),(1437,202317388111945),(1439,102815008792721),(1440,120407261962397),(1443,133604757151925),(1444,1414234198319259698),(1445,87421510402193),(1447,1040449725315375251),(1449,128655344132135),(1456,32946327961798488759795746),(1460,202317321011279),(1461,1058470171944542412),(1462,927843788423381039),(1468,10671538321),(1472,133605831114962),(1478,208914927673436),(1481,113260167405646),(1485,127008761258150),(1489,16443408573),(1491,8929066404872709161106),(1492,3080293),(1497,15571148995),(1498,1058470170937868475),(1500,109415461452999943349174379),(1507,711647909250457630),(1508,8412710713539151020189),(1512,8560329705972183711912),(1513,986391134678106271),(1518,8929070911221921120426),(1522,127008761233513),(1524,8966135553747701907510),(1533,103916399476766),(1535,193138595101796551330933850118),(1536,8929282601847367581903),(1539,981886985562701887),(1541,56825896815999337094086801),(1542,810742502202146832),(1546,208914927550524),(1547,986401578629161038),(1548,127006680727726),(1551,8043627195683057156252),(1552,4317029045194266574882),(1553,111611974123661),(1554,25233268761),(1556,128658095792295),(1558,129204428857517),(1559,14161338519),(1560,63228093120572),(1561,819742553893199926),(1562,123615100291544634567647238),(1565,819750794995089425),(1566,986403780672577695),(1568,100065961238582),(1569,1711427238203187229),(1570,206715971493944),(1571,106664440488082),(1572,102816485294234),(1573,4021863132213474132002),(1574,986399381686542483),(1575,819754100107386934),(1576,986391685037899933),(1577,127005338452137),(1582,1094503917571219669),(1583,126456052441258),(1584,12214255646),(1585,100059182276625),(1586,120960977551507),(1587,1044962122311000233),(1589,13020553362),(1592,851280396406726710),(1593,8117414157133615882380),(1594,1040418382992457758),(1595,851283146125410358),(1597,1058472918575866025),(1598,101716369547318),(1602,127008761233447),(1603,113643307179338786339717154),(1604,16443449524),(1605,1040455773166624934),(1606,1612398074918617126),(1611,837768498281513018),(1613,102266796490815),(1614,8412526042313250930856),(1615,56523923687580202316316702),(1617,810742502202261534),(1618,108202698242195238399959087),(1620,133605830893746),(1621,203967125225532),(1622,4280162592940007850034),(1626,102816082665626),(1627,819743103312715800),(1630,810742502202212376),(1632,995415378779332754),(1633,224308023312483),(1634,1053941280395296874),(1638,193520221151264),(1639,6174662718),(1642,128656685768782),(1644,968361891486474387),(1645,1053962723422486682),(1646,4243165512103071318041),(1647,118209782210706),(1648,986391685037899935),(1651,14631010397),(1652,133054732345422),(1656,128653464543262),(1661,819750799357239312),(1666,202317388111920),(1668,7969898747490334834833),(1669,1896078671618916402),(1670,128657491050589),(1672,990912328639144093),(1675,119857371389982),(1676,851272699154243614),(1677,1058472916629209118),(1680,6899870505322054598719),(1683,11208376398),(1685,115459191160925),(1686,109412682432649),(1688,113261912137782),(1689,6715317436811363737627),(1690,65288783476248604570755208),(1691,87421443301430),(1692,8486430115490425069607),(1696,13208386729564038815782),(1698,8486484121854260568154),(1702,11812593703),(1709,8633913996085943459883),(1710,1053968771273375951),(1712,6174523424),(1713,127008760987814),(1714,247605237042488134778759692312),(1715,119857237606493),(1716,68916815309192502525001821),(1717,85771706040353),(1718,85772108693537),(1719,711654509138894875),(1723,1026919682966642856),(1724,981871589849776175),(1725,8966144560948835467414),(1727,103365905481785),(1729,129205167055017),(1731,837755296490463263),(1734,208914994397229),(1736,1824012830908153922),(1740,16443654361),(1741,539805937133561809179447034001),(1743,87971601784979),(1744,1630361895557357615),(1746,1990851),(1749,118761685672083),(1751,3383358),(1752,13872987473606244515896),(1753,927820693310414895),(1754,15089887043596923011106),(1758,129207784399023),(1759,837748699420696607),(1772,981883686357368922),(1775,86871888822305),(1781,86871620321313),(1794,101166680875153),(1800,981888633891168346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec06ac3a50071 0x87c3dd40df8246 0x5345a38cbc829b 0xcbc51e851d0072) (w 0x125406f83710756 0x1eec151852d0612 0x158c09387b50246 0x1ef402380050f92)) (q (w 0x37e0c98029196e 0x1f2406f852d0141 0xee452240a1800a 0x9e42ee40df877a) (w 0x21541ca886a829b 0x61625081ee82b7 0x2f4a0c3c61f0071 0xe2049ccdb0126))) (q (q (w 0x2e8c2044195948e 0xb4416186171066 0xe0018c068333 0x248a0cfc6230c49) (w 0xe5449382b504fa 0x85e3018bdc8427 0x87e1c7804d1a71 0xe20abc62102ad)) (q (w 0xb1c01c4223896a 0x9661648038846f 0xe212ec6170071 0x187401c42758c32) (w 0xa662bc8038852f 0x15fa150c96d0071 0x184c01c42c78c06 0xb2e30182d48593)))) (q (q (q (w 0xe216ac6030981 0x12ec01c42d9895e 0xbf625c803885e7 0xe2168c2d10071) (w 0x2b5401c430392ba 0xc46301857c8617 0xe2193caf50071 0x23dc01c43339702)) (q (w 0xe4e411803886f3 0xe21cfc9ab0071 0x317401c43a58952 0xf6e3018c008783) (w 0xe21f0caa70071 0x2acc01c43f79666 0x101e591803887fb 0xe2210c603174d))) (q (q (w 0x1c5c01c442b97d2 0x102620480388897 0xe2226cca90071 0x190c01c446989be) (w 0x11fe3018aca88f3 0xe2240c60315c1 0x287401c449d9b4a 0x12a65788038894f)) (q (w 0xe2256cd7b0071 0x26fc01c44af9332 0x12de34a8038896b 0xe225cc60314ad) (w 0x180c24f426584ca 0x12ee301874a893f 0xe2161c2c30071 0x114c01c40818102))))) (q (q (q (q (w 0xc96192803888a7 0xe2191c3230071 0xf3c01c44c19262 0xcae1958038879f) (w 0x33a21b0c3610071 0xca401c44df8c06 0x12fe30184be8653 0xe217ac60305e9)) (q (w 0x180c6cc44e793f2 0xaf615e80388a17 0xe21f5c3eb0071 0x180c4b3450d93a6) (w 0x14a64da80388a2b 0xe2295c7a30071 0x27bc01c454393da 0x15ae4e080388aaf))) (q (q (w 0x22ca20cc4190071 0x132401c45798c06 0x15f64ef80388993 0xe22bfc6031145) (w 0x218c01c45958dea 0xe60cc80388b47 0x66609b81cb1b79 0x2c3c63d83110991)) (q (w 0x66462480df0a92 0xdb22dfcdbd0486 0x21921b6c409038e 0xe8c1b645c18002) (w 0x1a9c4be436d893a 0x1b5404984208bab 0x1dc2049c5bf0052 0x339c6b081910002)))) (q (q (q (w 0x6a40c985d50126 0x230a049c18d06da 0x14d44c4436d8002 0x7e408785d58002) (w 0x209c2df86f713b6 0x24e049813703d2 0x13640b182f90159 0xbf427c809501f6)) (q (w 0x36455182d10812 0x2b666f8818812b 0x2b9a07dc2b50a8d 0x22b40b1c5690ae2) (w 0x173217cc01b1156 0x15a43a385311a8a 0x3a4000884e89b3 0x2204259887e8b7f))) (q (q (w 0x17a648c85fc8bcb 0x516639814502e5 0x21d22fbc5b31a81 0x65c40746038e7e) (w 0xad4129460f8fe2 0x18560d0872a8c27 0x358430bc2e10155 0x34a30cc7dd0a7e)) (q (w 0x6843fd87bd06ba 0x34e3ee8619032e 0x216c075c53f01d5 0x34e30b87dd01a6) (w 0x216c3fd8a5b10c9 0x64c0cb80b10fee 0x1f74395853f01d6 0x7bc30b8daf0eee)))))) (q (q (q (q (q (w 0x244c21640b181a6 0x1c2c2938d1081a7 0x188c5358635092a 0x1d9405880970556) (w 0x23942ad875f1b5e 0x188c385863486bb 0x36bc3b288e50a5a 0xd761ae886511ca)) (q (w 0x8541ba83731ac9 0x188c28e8c310c6a 0x1d940cd881710ce 0x149c30ccdaf1ac2) (w 0xd7442d87fb11ca 0x186647286188c3b 0x1bb433083751b19 0x66c19c85dd0806))) (q (q (w 0x1ddc42e881710ce 0x36bc3b28635042a 0x1b9436481cc8673 0xce433c85bb0dda) (w 0x14ec29b8635042a 0x219c30c86230a3a 0x1ddc3b2885d102e 0x23942ad875f1b5e)) (q (w 0x7361ae885b0ff6 0x62210ac19b18c1 0x65c3fd41899a6e 0x106a170c7dd05c2) (w 0x24ca19cc3d109ba 0xa8c206884308e6 0x62408684d507ae 0xf403880cd02d2)))) (q (q (q (w 0x217c0c982e100d6 0x272455f40cd90d2 0x23e469b82a718e2 0x217c434810d0206) (w 0x313a1aec2e10326 0x3341ae83d18146 0x64c0358071007a 0x59c1d5406b85c2)) (q (w 0x2812066c2e10326 0x133443283ab02ba 0x43420983d713ea 0x239442f8869019a) (w 0xb8422c84770326 0xe24627406380c6 0x21a408688e300ce 0xf44170819310be))) (q (q (w 0x64c035806300d2 0xec63e406385c2 0x1a2033c06305c2 0x18c0c98347189e) (w 0x31c4170406380ce 0x622033c0630042 0x1ae17081931866 0xeac0308c4102d9)) (q (w 0x19c0c980f701e6 0x1872066c06305c2 0x1e12035c19300d6 0xe4c13a840f011e) (w 0x1bc22a83d709b6 0x217c4348c7d054a 0x140a079c2e10326 0x12f407981090672))))) (q (q (q (q (w 0xb840b6885f10d2 0x250449540f38326 0x3cc040857d07ae 0x2f24033802100d6) (w 0x18c011886905c2 0x106a035c0cd10be 0x1ac01e803b18fa 0xb840c9885f10d2)) (q (w 0x313c1d5406b819a 0xb840c980a301fa 0x18463e83aa819b 0x33403581770076) (w 0xb840c9806300ce 0x18c631879c80c7 0x19e155827480c7 0x18e03182150f79))) (q (q (w 0xfea035c2991b79 0xb8c32d40cd821e 0x3ce189831900f2 0x5e18a80170625) (w 0x2207bc00b0681 0x2c20d83470692 0x360ce800c8213 0x84a0c4c1970fd1)) (q (w 0x1b3c306421582fa 0x8560bf821485c3 0x54c161808b0959 0x21a4215815387ee) (w 0x24cc3c488428587 0xf5c21a843907d6 0x12a413a840d09ae 0x4e4044808f09fa)))) (q (q (q (w 0x130428f8819096e 0xb8e111886910be 0xd64033c62100cd 0x18c42d83770e76) (w 0xce41d281ca8673 0x113c3ee8529021e 0x149c16182231792 0xb8c45b872f0cd2)) (q (w 0x18c430885f10d2 0x13540a3854a8673 0xce617183390796 0x2c6c43685d70abd) (w 0x1f7409a830b083e 0x28cc161856f0672 0x18c43088b70e46 0x7c0318d608673))) (q (q (w 0xd06171852710b6 0x21a44ac43398672 0xce619c82e310be 0x19ac3908a031031) (w 0xce425482c30446 0xce462084a886bb 0x132449c8d608727 0x149c03180571086)) (q (w 0x1fec1ae886105c6 0xe4c16181cb01b2 0xb0e19c84a910be 0xb0c1a087871031) (w 0xb0e1ae83390952 0x11f442d806311fd 0x21942e089ca85c7 0x1e721a0c0630673))))))) (q (q (q (q (q (q (w 0x2c40e681b50912 0x2c431580630bba 0x2062058c6170682 0x21416541cd8266) (w 0xbc61b5817105e2 0x276c69385d50ded 0x43c4e88dbd03f2 0xd761ca85c08683)) (q (w 0xe4e031873f10c1 0xbaa1d2c3370a39 0x10a441342eb9956 0x4dc4ed87f90dee) (w 0x24fa1e5c751021e 0x7a44ad81370746 0x27c1e581ee8747 0x6340cc818d0052))) (q (q (w 0x34841e581908333 0xe8c1d481988797 0xf2c4a180e28333 0x2a7401481ef0512) (w 0x6b41a0818c8753 0xa2416383a90683 0x153c65e43a9953a 0x6bc4ca8ce71bb2)) (q (w 0xe0c1bf8c770326 0x4dc3c383a9031a 0xf2c0fd834101c6 0xe8c01481ef0512) (w 0x6660cc8a9d058e 0xbd601482f50755 0x12fa1a0c4a10995 0x18ac3ef43a39366)))) (q (q (q (w 0x188c3df833712c6 0x178c0b143a9803e 0x163c2c58a7a82c7 0x14341698ab68797) (w 0xf640b242d383c2 0x232433d85a71152 0x17fa0b2c58d0b16 0xdf21e8c6ed1b6a)) (q (w 0x44c12a86e50db6 0x328c6828b3b084a 0x24c0b28b130612 0x189c55b839f092a) (w 0x9b41058b8d0c52 0x16442c588bf0a5a 0xd34448858107aa 0x1c0c6d787770e9e))) (q (q (w 0x77c0ed85e30ad2 0x296c405416583c2 0x1a1424c855d0326 0x2e3455b8479092a) (w 0xa443485910b16 0x1c8c0f081df03b6 0x156c4e18daf0eee 0x1fb41c186b086fb)) (q (w 0x1d0c1be85270a7e 0xc4a1bec5e30ac6 0x2cec15585c708de 0x14342d981ed1a0a) (w 0x9b45c686ad0c4e 0x59429680e917a2 0x162c2f1837d117e 0x2244418858d0b02))))) (q (q (q (q (w 0x77c0ed802910d2 0x36bc3bb874f03c2 0x143a0b2c5550d82 0x10f4296847308ee) (w 0x77c1e9858b117e 0xfb42a883d08627 0xc4c1e588a908fa 0xa3c2e38a0d07b2)) (q (w 0x1ab423885b303da 0x176c07482cd0456 0x2b640b288cd12ca 0x1c8c3a787650d56) (w 0x162c6d785550ab6 0x2244418858f0b02 0x77c0ed802910d2 0x10fc0af416583c2))) (q (q (w 0x22fc0d489650276 0x404f845f10a6 0x162c00d8a17072a 0xa4434858f07a6) (w 0x5940f081df03b6 0x36d42dd898082bf 0x14745c683910c6a 0x2244418858108fe)) (q (w 0x7840ef8aa110d2 0x16e43bb876503b6 0xa40af82d310fa 0x2a8433c867a82cb) (w 0xa40af82d308fe 0xb360f081df03b6 0x22fc16683410d09 0x2a841e9858b16d6)))) (q (q (q (w 0xad40ed81e103be 0x594466887d10d2 0xa40af82d308fe 0x160436b851c82cb) (w 0x2a8443488911062 0x11fc0ed81e103be 0x22a4014815f05a6 0x244c274415f82ca)) (q (w 0xa404680e482cb 0x76e0ce87a681cb 0x1ba20efc1b302dd 0xeec0a041e1801a) (w 0x66c3df42cd811a 0x24b407242d38ffa 0x1242fb87ae8627 0x2be40f6855b15b2))) (q (q (w 0xa2a1a0c0e911d2 0x117c00d8341038e 0x30bc64583bb011a 0x88c01482cd058e) (w 0x12ac279831701ca 0xc5e0af80e50776 0xad411584210ff9 0x1d7c3a186110ba2)) (q (w 0x20342ad8563142a 0x322c18b87fb101e 0xc4c20f8519185e 0x117c00d8223058e) (w 0x394014808d092a 0x345c1364313859a 0xd062798a1e862f 0x164c6178b1504b5)))))) (q (q (q (q (q (w 0x96e1dd84f308e6 0x15c42ad82b51a15 0xdf637b86eb103a 0xe7e3cf833f0f4d) (w 0x39418982cd0681 0x117c00d816481cb 0x5960f78495015e 0x7a440c87d906f9)) (q (w 0x12ac28c825b12d6 0xeec22f801b0446 0x7a6014808d092a 0x6c12dcb130ee1) (w 0x7a420f849508be 0x96a0f4c16501ca 0x6c0b281e90876 0x107c072849508be))) (q (q (w 0x59615a8a6a81cb 0x7ba072c0e508e9 0x3941ec84f309da 0x1254057845f0036) (w 0x1bdc0f684b281cb 0x27620f4c8190dd6 0x96e0af84f109fe 0x7b418d82b51b7d)) (q (w 0x199c474839900c6 0xb362ad89930ace 0x1fec3fe81ed1029 0x156c4c982cd101a) (w 0xb5616a8080859b 0xc4e01280210921 0xf5a10fc21f0ad9 0x57c47c434182be)))) (q (q (q (w 0xe660af84f686fb 0x221e5c15f125d 0x57c471400982be 0xf4e0af8bc887a3) (w 0x1dca1eac15f07dd 0x57c22543d782be 0xfbe0af84ee87d7 0x32721fbc15f089d)) (q (w 0x57c2c3440382be 0x7ce0af81f2881b 0x12b2207c15f1ad1 0x57c556442b82be) (w 0x10f60af8a30886b 0x5621e7c15f079d 0x57c282415982be 0x112e0af8908887f))) (q (q (w 0x106a227c15f1aed 0x57c4a0441b82be 0x2d60af80b488ab 0x284a237c15f1141) (w 0x57c20c447982be 0xae60af82b88833 0x1d223fc15f0fad 0x57c258407582be)) (q (w 0x3de0af80f68923 0x522084c15f0211 0x57c0a9414982be 0x57e176844c82a7) (w 0x2e2255c0a302d9 0x101407740b9817a 0x2032076c44701da 0x16c42d9856f18ce))))) (q (q (q (q (w 0x203c67889510b9a 0x158c3a18daf0e9e 0x328c143822b04f2 0xf3a202ca9d14b2) (w 0xe1c09a825501e2 0x345c6c887d5039e 0x333c2dd85bd0a7e 0x9e43fa861b0d6e)) (q (w 0x76440787ff1012 0xd14401840505b6 0x2224064873884f3 0x19ac07280a8870f) (w 0x101639682748153 0x12b61e9813302e1 0x67e1d983b5033d 0x1f043f0853f047d))) (q (q (w 0x24c0d681a91112 0x2a0a1cbc3b3072e 0xa62258c3b5075e 0x2a41fa82e7033e) (w 0x12c458d88971136 0x156c2b48ad90e8e 0x67e1ca83b50762 0xe541d983af1229)) (q (w 0x67e423819f1112 0xec41d788d911b9 0x211c0cf8885072a 0xb9e14c896e833f) (w 0xebc2ad8ad915a5 0x6c44b84b1876a 0x7c25844c188be 0x172a258c871112e)))) (q (q (q (w 0x236c0f285f1128e 0x1c0c3a385990b3e 0xebc2ad856915b2 0x225c0cf83b50762) (w 0x130625884c1110a 0x67c1808397013d 0x12c625884c1072f 0xe5e00f839710e1)) (q (w 0x1d1c58d44c18ace 0x2232264c89b0ad2 0x64408781390a22 0xe1c39c87ff015e) (w 0x1c7438a83b30762 0x66c21143878982 0x1f0444688710ffe 0x96c54588f101b2))) (q (q (w 0x199c0cf83ad07aa 0x2d3c1fa80a90982 0x22120cfc4b1070e 0x67c36f438791ba) (w 0x1c141d883af070e 0xed41d884c90982 0xa442e419f872e 0x319409f419f833e)) (q (w 0x31ac3ad413f8a42 0x10fa1c3c8270dd2 0x90c6c18cb51892 0xc2e21d830a872f) (w 0xeb627c84d509a1 0x75c13182870405 0x7ba021c04304d2 0x75e1ec83f50eae)))))))) (q (q (q (q (q (q (q (w 0x35842ee852f0785 0x9a615884c68407 0xac63108495052d 0x1ef21aec35d0b7d) (w 0xebe32687bb072a 0x3372026c04d0035 0x13442187db0a7e 0x26540d48193075e)) (q (w 0x6bc67d801b08be 0x13601487550fce 0xec6026809301b5 0xece0148abd1935) (w 0xcdc3278193074d 0xecc3df847d0c46 0xec442d8c9b10e6 0xa400d801f009a))) (q (q (w 0x36c1d48002874f 0xea600f802910b6 0x26c21d8c01f130d 0x7c00183a9130e) (w 0x336a1d4c0db0052 0x4ec00d845f0746 0xe5c1d380db0752 0x1341d480db0276)) (q (w 0x23ec25c8496809b 0x17040598ce7017a 0x6b40d48995009a 0xea404f8193035e) (w 0x117c1d380db03de 0xf3a026c0290036 0x87406dc2b90f72 0x6c22f85a70b5e)))) (q (q (q (w 0x1ac0d481af0326 0xae6014809f009a 0x6c22f81fb01b5 0x1ac0d481af0326) (w 0x36e014809f009a 0x17040598ce70889 0x246c1648b188167 0x2cc164c13b19b6)) (q (w 0x6b42d485ad07b2 0x6c22f89950352 0x1ac04981ef035e 0x36c014809f009a) (w 0x117c2d088f28747 0xb2415c43a78036 0x1ac06d83a3074e 0x134049801b08be))) (q (q (w 0x1ca45168b6881b7 0x16c406d836d092e 0x64c026806b0746 0x6bc00d845f132a) (w 0x336a035c029013e 0x8fc46084950276 0x1fbc3e780010a7e 0x6c22f83e310d6)) (q (w 0x7bc04f81a9035a 0x603580290126 0x6c24b89cd08c1 0x2cc09d8cdb092a) (w 0x6a40d681930002 0x6bc00d845f132a 0xa404981ef013e 0x2ac035807500d6))))) (q (q (q (q (w 0x81442140018052 0x64c0ad85b30a8a 0x6bc00d8cfb075e 0x4014809f0eaa) (w 0x6c61d8cfa80d7 0x27c0008755035e 0x215a03ac3950052 0xdec4b985cd0282)) (q (w 0x3084670864b0456 0xd7448d83030a7e 0x29f419b863b0b76 0x210c3ed88491026) (w 0x273c4778c2500ea 0x1c8c39287271466 0x26540358593092e 0x1d541d781af0352))) (q (q (w 0x117c04f81930002 0x67c02680290036 0xa642ca881c8003 0x1ae000804d003e) (w 0x7c66d82f31039 0xec4026801b08be 0xa40008c9b00d6 0x40c68c9a80d7)) (q (w 0x265437040758052 0x2f403a8193035e 0x7bc4c389b10f7e 0x6c22f872102a6) (w 0x21fc64d885b009a 0x4014800300d6 0xcdc331401b803e 0x26c40a187bf0f3e)))) (q (q (q (w 0x21cc42d89870282 0x326c00d806b10fe 0x7c00080290006 0xe310825c8003) (w 0x177200dc0011295 0x7ac08b401f8002 0x17746b0847b00a2 0x2102026c001033e)) (q (w 0x44e5406b833e 0x27e483849880eb 0xc6c23681f10cb9 0x40cf80c91352) (w 0x2ce24a855c8157 0xeaa06dc22b18bd 0x35820adc2851692 0x410142058002))) (q (q (w 0x40f680b88407 0xa160008552847f 0xae613a84db0c61 0xc520c1c0010305) (w 0x418c42c98002 0xc56000831a8607 0x147218cc0011605 0x42a3431b8002)) (q (w 0xdb60008dae86bb 0x15521cac001199d 0x42ad43a38002 0xea60008562874f) (w 0x15a21d7c0010acd 0x438343b18002 0xed60cf86568767 0x1972003c19f000d)))))) (q (q (q (q (q (w 0x67c32f43cf833e 0x108e0cf86e487eb 0x1952222c19f0ca1 0x42da4461833e) (w 0x11ee0cf8b6088db 0x3a2258c0011445 0x67c62540e98002 0x13060cf8c208973)) (q (w 0x17ca264c19f1869 0x425944db8002 0xf7e00083de8967 0x8ea277c0010cf1) (w 0x67c643423b8002 0x13ce0cf8d9089e3 0x2ae227bc0010d11 0x30c227fc001033e))) (q (q (w 0x67c4c045038002 0x143600086b68a0b 0x7aa0f3c19f03cd 0x67c2b241eb833e) (w 0x146600086c68a23 0x153228ec0010ad9 0x67c29c45298002 0x4a60cf81288a5f)) (q (w 0x1f229cc0010db9 0x424f407d833e 0x151600086f8893f 0x1bfa136c00104d9) (w 0x419045478002 0x1536000872a8643 0x1cfa29ec0010a79 0x43a0454f8002)))) (q (q (q (w 0xc2600083088aa3 0x1fda135c00104d5 0x43d245538002 0x1de00080768aab) (w 0x23422adc0011201 0x41f245638002 0x1596000887687cb 0x14c22b3c0010cc9)) (q (w 0x447e45318002 0x15b600089528ad3 0x7f22c0c19f17fd 0x426541fd8002) (w 0x6e600081b88997 0x30a2c3c0010f35 0x43bd40c38002 0x1636000878e8b17))) (q (q (w 0x26b22c7c19f0c15 0x438545918002 0xfb600083ec8b43 0x1fe0cf800100fd) (w 0x1b5a2dac00113e9 0x1122dfc001033e 0x1ea022c19f0002 0x405d407b8002)) (q (w 0x67c00081508177 0x456000811482a3 0x3c208bc19f022d 0x67c0a540f18002) (w 0x7a600081e88297 0x87a166c0010599 0x4075421f8002 0x58e000816281d7))))) (q (q (q (q (w 0x185218bc001062d 0x427645c18002 0x3ee00080fa89db 0x82a2e5c0010c05) (w 0x426c420b8002 0x174600085e489b3 0x5a079c00101e5 0x41c940178002)) (q (w 0xe9600083a48727 0x3b205cc0010171 0x41c340ed833e 0x600080d2833f) (w 0x9d436082ab0591 0xd72069c6210e5e 0x3302033c28500ce 0x24c0cc42c985aa))) (q (q (w 0xb5623b850c8333 0x1f521c3c8b50f39 0xddc22b450d8ad2 0x3a46ad87dd10b6) (w 0x1796064846c8bbb 0x31940e589570581 0x17c602883f48583 0xafa2f9c2230a3d)) (q (w 0x14ac0a942bf8b6e 0x350449083b08b6f 0xebc3038a008bff 0xcdc05e858706ba) (w 0x1dc00781288c07 0x3b203bc02b01de 0x126424b800f0242 0x199c4c880ef0306)))) (q (q (q (w 0x3e05b819b0cea 0xe52076c3370f89 0x4863e480ef8a5a 0xa8c6f5862b1ad9) (w 0x182e3e18c468c0f 0xc6c30ac2990899 0xe241d5832f05da 0x256c1448ddf040e)) (q (w 0x182c0c981d90052 0xf141db83ca8c17 0xe2c1c48c0c8c2f 0x32e06581aa8c33) (w 0x2230dc299094d 0x187612c808f1816 0x71a30fc2431431 0x64440046258656))) (q (q (w 0x7ba316c0af0192 0xc54057862d13ba 0x249c1d3810f1326 0x79440e82b50456) (w 0x72c0e383b70b5e 0x18be36083a28c5b 0x7fc318ca790495 0xedc0e5862d10be)) (q (w 0x912316c1c70772 0x18940ff824b04ca 0xee41db81cb0c5a 0x87405a41ff838e) (w 0x28645d985af047a 0x4d42a5421d876e 0xf1c1e48ac9137a 0x61a122c1c703fe))))))) (q (q (q (q (q (q (w 0x2bc18a424b846e 0x26344c9860913ba 0xf941d983a70ace 0x1a9c41384290496) (w 0x8742d786f703ca 0xeec0e5822b0c3e 0x20640ff81c7076e 0x914417852d0052)) (q (w 0xeec125821c848b 0x28640ee81988497 0x92c1228801043a 0x7fc0e383b70396) (w 0x119c4a641ff8052 0x1bdc0f485710ace 0x71c1dc83b70456 0x87607481ff0dd6))) (q (q (w 0xee41e381cb1769 0x71c1dc8631043a 0x359c2a9421d8396 0x2bc0c881a7021e) (w 0x26341f184a109da 0xc7461e80ad105e 0xc0435388270eda 0xeec0e58631043a)) (q (w 0x1bac07481c70772 0x10a42cb40ad83fe 0x124c28382ce834f 0xf241e281a7131a) (w 0xee41dd8c3d105e 0x1db418e83af0e0a 0xee431880e90dee 0x7fc37581cb038e)))) (q (q (q (w 0x1db407441a788be 0x2a0418a421d88be 0x264c14b82ab06ca 0x14b427b83a70c42) (w 0x178410e8c3d105e 0x7b41dd81a70bb2 0xee431882bd1032 0x1bac05681cb038e)) (q (w 0x221a056c0e903fe 0x71c05681a78d4e 0x69e0d381c6815b 0x217a0bfc17f0859) (w 0x48c493821d8052 0x37444e8243103a 0x71c11583b10e8e 0x7fc37581a7015a))) (q (q (w 0xfd403f4245905e 0x1bdc214807b00ff 0x2b437381bb01be 0x1ee41781a7038e) (w 0x1c359804d0575 0xd7c22b807905be 0x1ec40e812307e6 0x69c37381bb0456)) (q (w 0x1540288245105e 0xc042534079834e 0x8740e383bb0396 0x1c142cb407b838e) (w 0x1bdc4c683af0852 0x69c03d80df0126 0x200441781ff0dd6 0x1ee05681c700f2))))) (q (q (q (q (w 0x2a0418a81f100fd 0xad4087802b024a 0x20740148819124e 0x264c06e889d0486) (w 0x1ec1d883a70e8e 0x6ec11580791002 0x7fc37581a70dce 0x1e60e380ad105e)) (q (w 0x4b44d389270655 0x8ac40c85d3021e 0x263203dc079038e 0x69c03d8cdf0ac6) (w 0x1a203dc1ff0dd6 0x10c103806f0626 0x68415187c30512 0x1ec37980291ad6))) (q (q (w 0x117c0ff81c7078e 0x2b403c8193034e 0x10e03c8193166e 0xa24103848f0af5) (w 0x66c01482a30f86 0x1ba40c983c7078a 0x7fc0d3845f00df 0x12c3d081c7015a)) (q (w 0x71c03c80430dd2 0x149c6664043834e 0x12c3d0806f137a 0x2b422f80430dd2) (w 0x69c1d78991038e 0x4bc2a5406f83fe 0xf1c1e48ac9137a 0x10e0e3804300de)))) (q (q (q (w 0x156a037c10f0611 0x361c3fe40798a5a 0xa41d2806280f7 0x253c1e0832280ff) (w 0x2bc26d84d1075a 0x9d403382ab07ba 0xe8c36080630446 0xa3413c87fc815b)) (q (w 0x17f468d80e1015a 0x253c29386411a2e 0x19a431086290972 0x151c1ca83ed0e9e) (w 0xdb41d185870642 0x18c19b87f51006 0xa403f819b068a 0x2b63c8832080ff))) (q (q (w 0x209a06ecce70a79 0x20ba06fccd9072a 0x37406f8cd90a5a 0x1bca06ec07f0326) (w 0x3740c989eb0c56 0x1bca03fc07f0342 0x377c6b68b7901b2 0x3ec03340d98342)) (q (w 0x207405780e5066e 0x37666c8b3f16f2 0x64c06e81a5031d 0x203206ec02900c6) (w 0x66c1ea80df8a8a 0x1fc06c80dd066e 0x1b2a070c02900c6 0x16c44a7830303ca)))))) (q (q (q (q (q (w 0xe8c19085450d82 0x37419b80e1015e 0xa4031807f01b2 0xa410a806280ff) (w 0xa451e8e0481b3 0xdc406a83a881bb 0xa9c1a783ab0f7e 0x131418440d58f92)) (q (w 0x541f4817d1206 0xafc2b0847d0906 0x7b42d985510b3a 0xe9c56c836d0eca) (w 0x1f4416a89fa81c3 0x1f3c52f802905ce 0x1f243e584e301c2 0xeac15180e9051a))) (q (q (w 0x18c06a8cbd0712 0x64c00287b50052 0x1fc6ef8deb01ba 0x3ee24a830881ab) (w 0x49617b82ed04e9 0x1fc6f580a10f7d 0x311414780f28143 0x1b2c3e781ed01c2)) (q (w 0x138c10482270432 0x143e487b70f96 0x125403740e1865e 0x3841a5812514aa) (w 0x1d9436080a1069a 0x1ed4074836d0746 0x14b406a802900c6 0x1be03f80050f92)))) (q (q (q (w 0x182c12e8c29143d 0x8641a582f705da 0xa403782a30512 0x3546f5807f000a) (w 0x28609087c480df 0x1be03f800500de 0x48c15a852d08b5 0x3561b883830f7e)) (q (w 0x1bc070c32f0635 0x64c65e82a70756 0x1bc06a8deb01ba 0x143e48ddf0f6a) (w 0x486014806300fe 0x1e419a85eb0d15 0x1f2c296831b0a06 0x18c6ef81470f6e))) (q (q (w 0xa8c07480d90052 0x3546f581930756 0xa40318ddf0f6a 0x1f2403782db01c2) (w 0x1603f8121000a 0x1fc0028127008d 0x162432c40058326 0x8b4118860d088a)) (q (w 0x11e34781bf056a 0x1512037cac912d5 0x8c4288407f866e 0x19a41ac8457045a) (w 0x84c5b640d58746 0x12742ff889c81c3 0x22642d981ed0bbe 0x109c07482010b56))))) (q (q (q (q (w 0x78c1c483ab0546 0xee41db83bd0052 0x3e4702800b0086 0x4864ee84e31052) (w 0x223c296812308b5 0x21cc0b0832b056a 0xa9c224845d06e2 0x48601488010242)) (q (w 0x841a4827b03a1 0xa403180050242 0x25ec4dc41258326 0x3d40348071007a) (w 0xeac49d80a501fa 0x376401d8c7300d3 0x14b470883ab068e 0xa403180050242))) (q (q (w 0x49e29381250326 0xa0c0b0c0d901d1 0x325c21a80b502a6 0xd1c0148ca3161e) (w 0x48409981d3000a 0x49c092802900c6 0x2d600281930756 0xd0427d840b00e1)) (q (w 0x29407f80fd01ea 0x2d40b98abf007a 0x18c00281210756 0x2d629381930052) (w 0x125415a84810995 0x3d4066851e81eb 0xe2c5878c9702a6 0x49c05a83710712)))) (q (q (q (w 0x49401480630a4e 0x2c3c2818152816b 0xa41b883890716 0x54a066c0b5024a) (w 0x4940148b0f0636 0x3341d58347065e 0x4840e980050326 0x64c0148063000a)) (q (w 0x12b42808d0881eb 0x33407a80cf013a 0xa403180050242 0x40427c40cd8326) (w 0x51414081590122 0x33c04e80090076 0x115401e806c81eb 0x24dc26782c90682))) (q (q (w 0x1b649d84f909f6 0xdf408083d11589 0x1ca036c93b00da 0x1a40b482c908aa) (w 0x29407f80fd09f2 0xeac1a380f500da 0x36407d832480d3 0x72c201812301d2)) (q (w 0x20bc0e9881d0dd2 0xd1c07a806901f2 0x18c00281210756 0x2d409281930052) (w 0xad422d4069819a 0x325c58784690246 0x1aa400186b480db 0x1c7c4ce86690eee))))))))) (q (q (q (q (q (q (q (q (w 0x325c0918b0f067e 0x3844476806c8007 0xe241c58d1908fe 0x2d4066806906e2) (w 0x1a6092802900c6 0x10d41eb82f50899 0x24f40e9406d961e 0xe0c1a3806d0076)) (q (w 0x1409080690ed2 0x4940c9802900c6 0x113c1eb836880d3 0x18c09081d5054a) (w 0x1a409281930052 0xe14004406d800a 0x1a4152812500da 0x142c225808080db))) (q (q (w 0x31cc0b6808f05fe 0x8c0308065095a 0x28c067827b020e 0x1ce28582fe80cb) (w 0x1961a3806503a9 0xa4031821502a5 0x11a2052cb0f192e 0x328c06c83d7161e)) (q (w 0x4840368065192e 0x64c0148063000a 0xa8c07482a5024a 0x12540c3406580d2) (w 0x14b406c800300db 0x325c58780a51bb2 0xe2468c847f11da 0x3a403283710706)))) (q (q (q (w 0x49403482a3054a 0x328a001c02900c6 0x93a032c517032e 0x203a034c1970006) (w 0x1ec1bb820b185a 0x2963ea853f193e 0x2b6a05acd1b01bd 0x7b42ba880d12d2)) (q (w 0x25e433080f30e6a 0x200c1bb86c10e8e 0xe8c1d886290e9e 0x9b41b683950416) (w 0xc6c05a860f19e2 0x93429f80a501d2 0x1f543fa8809065e 0xa941d5802900c6))) (q (q (w 0x1124032819300d2 0x37a032c003000a 0xc6c1bb820b18ea 0x188c65640698a7e) (w 0x15bc2ed880e814b 0x29615a80a50416 0x23b404780cf0855 0x1924111862104ea)) (q (w 0xdb41b08777100e 0x14fc05280b586e2 0xe04130826f00f6 0xdc4002802900c6) (w 0x29600187d500ca 0xc0528bfb0719 0x65c127406580ca 0x1960018065014b))))) (q (q (q (q (w 0x154419a848508f5 0x1924406862700d2 0x3ac3bb8c750c96 0xddc3fa836d0416) (w 0x2d41d5828d0a7e 0x64c3fe853f01d6 0xd1c16d802900c6 0xc127800500ca)) (q (w 0x1a6001824f032e 0x8ac68d84711019 0x77411b855711be 0xb8205ac0e906fe) (w 0x1cd434e823b060a 0xdec19a8db50cb2 0x188c281831b171a 0x1ddc355875f016a))) (q (q (w 0x14fc1b683a3074e 0xa403188090fea 0x93c146834d05b6 0xdfc1d582a301d2) (w 0x1941a380690326 0x1832032c003000a 0x192034c7610d22 0xe001824f032e)) (q (w 0x1961ea825b0151 0x2a6005800d1001 0x76414d80cf03a9 0x140c980a3068e) (w 0x2d600180a9155e 0x40c14f821b0511 0x782066c1930536 0x33e0018005019e)))) (q (q (q (w 0x33c00180cd0009 0xfc1be84f8819b 0x5dc0f080090122 0x3341a4839d02e2) (w 0x2abc0028193019e 0x33605a80030152 0xd2408182210755 0x3dc696839881bf)) (q (w 0x24406f8009007e 0x5c40bb80cf03c2 0xc55780050326 0x11643b3403f816a) (w 0x36fc68b40df9846 0x23c13a850307f6 0x37c0b7810f0122 0xd24083837d1912))) (q (q (w 0x2a4014806308fe 0xe0c1b880cd01d2 0x2abc01f838b019e 0x64c00280b50006) (w 0x78201fc00303c2 0x10f205acaaf0266 0x9405a81df1846 0x33c1ce829b0206)) (q (w 0x2abc00281930716 0x5c2012c03f0006 0x64c01f8025016a 0x13ea012c003155e) (w 0x140406781050822 0x2abc002819307a6 0xfe01280030152 0x1b4c29389950a1d)))))) (q (q (q (q (q (w 0x41c1fb836d0e46 0x64c1a180270692 0xfc0128003000a 0xfdc36940a9819e) (w 0x2a401281050a02 0x64c0028003019e 0xa141ca84de819b 0xfc29380cd0102)) (q (w 0x2a40818025065e 0x960028193019e 0xfe0ce8b39073d 0x14012809d03c1) (w 0x73a001c003155e 0x724234402589e6 0x262c00140818396 0x203a001c193000a))) (q (q (w 0x2f4a002c7fd1346 0x754040406f80de 0x13ec1f784fc8153 0x158412a864a819b) (w 0x108c2fc85fb039e 0x33e31385c70982 0x33c24287630aa9 0x1d9419a83310c6a)) (q (w 0xdb419089cf0e9e 0x181466240cf8752 0x37e0c9838b0712 0x9d44618d0d05d5) (w 0xd0426680eb8a3e 0x227447680d10826 0xa4436800303de 0xa9c1c1888106e2)))) (q (q (q (w 0x3461c58389198a 0x344045808d01d5 0xf408681031912 0x37c0b5816702ba) (w 0x220466283490042 0xdc41c183890716 0x21b400181ef0326 0x29cc45640218052)) (q (w 0x13bc1a0839511a6 0x2afc31084d70a4e 0x22c044820105fe 0x28c08182a30052) (w 0xd1c1d580611a6a 0xec6628193113a 0xee01e80210892 0x1bda01ec4731159))) (q (q (w 0x1c6415c403b8076 0xa4436832f068e 0xa0408784bd0a4e 0x106c44a810680c3) (w 0x203c46180c900c2 0x4ac099808f0112 0x24f463982811102 0x8401d86f7013a)) (q (w 0xc0f78193113a 0x203a010c02910da 0x843e8819b1656 0xec0718b788077) (w 0x843e8819b101e 0x3432010c0030052 0x2644244850f0c56 0x1ebc0ce880f075e))))) (q (q (q (q (w 0x32c37b40218042 0x1ebc0d087d10077 0x843f8860f0346 0x84244801e8043) (w 0x63a01dc03b0f5e 0xcd431b406181ca 0x23e2a788ac811b 0x28e1638021082a)) (q (w 0x234c065c62309dd 0x4d42f940a38146 0x149c68687f102a6 0x1c8401082050a9a) (w 0x23a051c0a30052 0x28c032808f8042 0x28e1ec8a1e80cb 0x156439189c509d6))) (q (q (w 0x22e406488c30042 0x203c014886d00ca 0x11f41ef40d18076 0x8406888ad1a1a) (w 0x27e04f873081a3 0xf3a06fc36d0eed 0x1b040e783150026 0xcc460a872f06ea)) (q (w 0x47c06f8499066a 0x220415a809f0236 0x203c03288b90192 0x84014886d0076) (w 0x126204fc83b1196 0x27c4d486bf1322 0x21b444082b50042 0x22e401d880f0052)))) (q (q (q (w 0x543a2409f80ca 0xf206fc49707fe 0x125c1ec846508ee 0x19fc4e1872309d6) (w 0x13aa01ec0210d06 0x1c544c8855d01be 0xf4398811f075e 0x19445c80c90042)) (q (w 0x232c41d803b101e 0x14ec014886d1102 0x149c24c403d813e 0x6cc1c1813505e2) (w 0x34401e80290042 0x27c38887f0813f 0x84398867f0e46 0x203c014886d1172))) (q (q (w 0x81204fc0650076 0xe0c17840df8042 0x149c29f87f10366 0xf404f810f01be) (w 0xf8437b403d8052 0xf429f87f10a4e 0x43c2b6403d81a2 0x1cbc3438731013f)) (q (w 0xf4010849901a2 0x203c014886d0192 0xee03288b90076 0xc5201ec0550991) (w 0x1961d186c116a6 0x1e642f981570969 0x234c1d286f7169e 0x842a78545115a))))))) (q (q (q (q (q (q (w 0x21b401d87d1066e 0x34c23540d18052 0xf843f840d38932 0xbcc06985270a7e) (w 0xcdc01086030dee 0x1f4406888b9017a 0xee014886d0076 0xec461802100e9)) (q (w 0x2f614480e88077 0x12ca068c11d08d9 0x159a069c013002a 0xc52018c0310066) (w 0x360c0744033856a 0x38e2a480e881bf 0x3a2075c23d01d1 0xe5c07440f3996a))) (q (q (w 0x3de2df831a81eb 0x203440184b1100d 0x149c10240f9900a 0x438088a481f7) (w 0x3fe52280e881fb 0x7d434b805108c1 0xad45608315066a 0xca080c3a30d82)) (q (w 0x1d443c40338192 0x160408b88b48207 0x121400f410d888a 0x47600481e0822f) (w 0x33a090c5130f4d 0xb8c43041258b66 0xaac03641278192 0xfd439a412b89da)))) (q (q (q (w 0x3a20abc577028b 0x118c2634159850e 0x13442d415d87be 0x14b40ae404d90f6) (w 0x243423185b482bb 0x75c4b083ca82cf 0x8e41e786a082d3 0x1ccc02a83ce82d7)) (q (w 0x147c24a86110ae6 0x186a0b7c5c50a4e 0xa6419382d90ad6 0x5ce1f881f682e3) (w 0x18dc2e4820f002d 0x52c2c7869b1b6a 0x5e15a86230722 0x17ca0bbcc850065))) (q (q (w 0x8142368527021e 0x68e21581ee8343 0x32404fc09f08d9 0xf601e846c834b) (w 0xf406280bf07e9 0x6ee0d281ee834f 0xebc38e812302b9 0x8bc2f385cc82bb)) (q (w 0xd44174851e83b3 0x188c2ad86470a4e 0x3240d141df821e 0x15f40a441a3815e) (w 0x1eb405b86af0f9e 0x78605789dd10d6 0x7ba0f1c6cd092d 0x43c13341f78bca))))) (q (q (q (q (w 0x9a42aa41ff8306 0x81e2b783328403 0x20ea104cb210a41 0x83e0df81c3055e) (w 0x84e24b85590785 0xdb401e87230b1d 0x22941f988bd105a 0x69a01ec10307e6)) (q (w 0x20b445e858f00a2 0x69e1b6872302ba 0x8560d380751149 0x206c43c804d10e9) (w 0xf6014803d042a 0x2194430815d10b5 0x5a01ec029007a 0x1a7c15182390f52))) (q (q (w 0x94401683b5050e 0x249c1fd81bf0456 0x1d9439180c5017e 0xe9c4c985b90eee) (w 0x12c2c9818101d2 0x17c42c7401780ae 0x1c8c40d887b009b 0x5c06280bf06da)) (q (w 0xc540de8100802f 0x15c4c980550236 0x164c15a83a708da 0xadc1fa858e8203) (w 0xa240f2831502bb 0x154074879f0546 0x1c8c4c980510096 0x21ec1b683a700ae)))) (q (q (q (w 0x5e00b81011036 0x13e41be8c171601 0x221c0888a6b092a 0xe9c3af8875056a) (w 0x512080c3a30cd2 0x79c30685730462 0x209445384df0296 0x4461d3875f056a)) (q (w 0x2dc0f781010f89 0xf40bc80af0192 0x4440fa4101802e 0xcd400984610d2e) (w 0xd7418a802b0236 0xe9c4c9810108da 0x5c43a8825056a 0x2e4c10240138b26))) (q (q (w 0x10ac2a78c17002f 0x4c05780c903de 0x6840f74101807a 0xf40098101013e) (w 0xf601480b08027 0x4e00980290725 0x75c2398477003d 0x44648381fe8203)) (q (w 0xf4009c1010025 0xf8438887dc807b 0x1c8c24c85271032 0xce20a2c02906da) (w 0xf40a281a18052 0x11b404f89a4807b 0x4c01e414583de 0x7940bd83208027)))))) (q (q (q (q (q (w 0x159c1fa8cc2807b 0xea43a182330a66 0x10ec08881e282f7 0x18741f880268223) (w 0x89430a839d06f2 0x6cc08281070452 0x225420c4027813a 0x3944b58186820b)) (q (w 0x7d61de861683cf 0x4c03181d70b5d 0xb1c01981e50052 0xc0f783a71326) (w 0x7fe014801300c6 0x206c0eb8be5019d 0x4c03181ff10f6 0x21e20ffc2c70052))) (q (q (w 0x75c54540018002 0x7fc009802900c6 0xe9c4c9817683ff 0x4c031800303de) (w 0x21c20b41778052 0x5cc5668af71bd6 0xf4c09983f10916 0x21e501843b0326)) (q (w 0x20f423784dd0211 0x21c6ef8aaf0d5e 0x10ec16081cb1406 0x4260c983bd058e) (w 0x5dc099c56f1249 0x75c3af8001056a 0xa403180c9074e 0x7fc009800303de)))) (q (q (q (w 0x5e40be80e08003 0x7bc01480630192 0x38600080130006 0x56c14f81331ac5) (w 0x19a4197803303ca 0xe8c1ae89930ebe 0x3240c982b5074e 0xc0f7802900c6)) (q (w 0x21d431180f68267 0x18c099887b1036 0x3a400080290026 0xb64237400181c2) (w 0x72c25340e18a3e 0xf3416c849101ef 0xa4000832b08de 0x5ce05280128267))) (q (q (w 0x14942b789690f5d 0xbcc2ca83e1010e 0x4cc05a800d033a 0x5e41d4874302e6) (w 0x4014832b0026 0x107c0eb8474801b 0x164c12982b302f6 0x76a05ac04f00a6)) (q (w 0x110c20341338246 0x2434251841f12fe 0x171400181ef007e 0x840be80b4807f) (w 0xa640b440b580c6 0x1e9c3cb803e82d3 0x14c02781690092 0xebc38e80b502fa))))) (q (q (q (q (w 0x4c014806301d2 0xfe006845f0002 0xc541ec85a50255 0xa8c14481e5143e) (w 0xaa205ac3a71326 0x2d43d385b503ae 0xa403180c9033a 0xfc009800303de)) (q (w 0x972006c00d0002 0x57c12c83ab05f6 0xa2441e81fb0806 0x2aba05ac2990546) (w 0x41405a8deb004e 0xa64195814103ce 0x5e4014803f001a 0x400980030326))) (q (q (w 0x83c4538150801b 0x3a4006802100ae 0x9e014801300c6 0xcbc0c38c2f0215) (w 0x79418a83030556 0xfac1a08b9b0046 0x1f1453c82990872 0x5e402b8a8f0336)) (q (w 0xa6407480c90326 0xc0f783a71326 0x4c0b88c1900c6 0xa40008027001a) (w 0x243420f8a788047 0x22941d7871d0532 0x34009817d00ae 0x8c000802701d2)))) (q (q (q (w 0xcbc0f2815a8047 0xe9c4c9835d062a 0x2b5a013c3a30cd2 0xfe14682a3132a) (w 0xd6c082c32f138d 0xa1c0f2822b0606 0x264c06481930512 0x7bc1d18669074e)) (q (w 0x42e01480630006 0xdb43a7803f02fa 0x8c00680130042 0xaac05984e68047) (w 0xe9c38a8993062a 0x8c2d181e5075e 0x7bc01480630192 0x3400080130006))) (q (q (w 0x3842a0846e801b 0x2db4284899b10e6 0x1e7c0bc807b0002 0x4c074800d033a) (w 0x18cc24a80668047 0x21ec06480cf0aba 0x7bc1d787151036 0x14b427b803f8006)) (q (w 0x18c00680010bc6 0x8c43c80290026 0xd72011c00d1102 0xaac0838067865e) (w 0x186c0c3809d0116 0xebc38a80b30532 0xa403180c90326 0x10dc20c800303de)))))))) (q (q (q (q (q (q (w 0x5e403d82d30532 0x8c00688730026 0x340bc8b6d0002 0x414142402381d2) (w 0x64c440803f0aca 0x4151802900c6 0x340ce879f0046 0x2d440e403f8026)) (q (w 0x6743cf8023007e 0x40098193001a 0x21b46ad82ae8003 0x231c0a5400d93ca) (w 0x184c3bc81bd03da 0xe9c4c9800d056a 0x3601d80290002 0x4e3bc80571a71))) (q (q (w 0x2062011ca430ef1 0xa40e6852505e6 0xfc69985dc807f 0x342f185cf083e) (w 0xec11983a90e86 0x54201fc02901d2 0xa3c288407b918e 0x69401f408b8522)) (q (w 0x3a4006815303de 0xfe00080290e42 0x7b41468d7f0605 0xdc403d809d93ce) (w 0x5f412989a30382 0xe8c35583a71326 0x2d601480630326 0x5ec27583bf0861)))) (q (q (q (w 0x118404e86fb0de2 0x7041598371076a 0x94c4d18053009e 0x18c064817d00ae) (w 0x264c355803f0326 0xebc1d383a30e2a 0xa4284815303de 0x3401d80010e42)) (q (w 0xa419c800d81d2 0x20b445e8150807f 0x160c2cd40e18246 0x2b6403d808b0b0a) (w 0x8cc28e81c1074e 0x94c062830f009e 0x401f80e108da 0x3600680e90076))) (q (q (w 0x7bc03180c90169 0xa4074800d0006 0x148a006c03b0002 0x107c3088ad1092a) (w 0x58c58d835506a6 0xfe087886b13ca 0xfc0a981810289 0x1d7c1b687770076)) (q (w 0x1c841d48743074e 0x58a01fc0290002 0x21ac006803b01b6 0xcf203dc0010052) (w 0x25dc02282110d92 0x7bc18c89830a8a 0x178c01f807b02a6 0x1d3c433886b0076))))) (q (q (q (q (w 0xebc333836d0eee 0xce400080290e42 0x178c0ef403f8052 0xe9c3af836d0eee) (w 0x183426284a480f7 0x54c0dd40b58c22 0xec390802900f6 0x173a03dc001007e)) (q (w 0xf7c666835311d6 0x1c8c37e85050676 0xea43a1836d0eee 0x283206dc5e3117a) (w 0x132400ac1f1002a 0x20b42f18b3b01b6 0x48c08f807b120a 0x2b641b6874f0076))) (q (q (w 0x1ee000803f074e 0x196431185bd0119 0x2d42b888c706e6 0x8d422280070e12) (w 0xad44938251037e 0xa4284815307f6 0xe9c3af836d0eca 0x1d4460400783de)) (q (w 0x333445a805a811b 0xed41fa86710a0a 0xbc01685ce80b7 0x1d459d88bd00b6) (w 0xdb43a787230bc6 0x83c02dc3a90e86 0x31405f82730076 0x314003808d08da)))) (q (q (q (w 0x1ec398846d017e 0x199c006803b0e42 0x1e000803f075e 0x77c155806d0ab9) (w 0x1eb42f182a3004e 0x64c01d87211182 0x7bc064800d033a 0x1c541b6877700c6)) (q (w 0xc1d3875f075e 0x48c0008029000e 0x8bc20f8518807f 0x6f424a80ab0a4a) (w 0x15c401986110c1a 0x18c00181ef056a 0x46c08f810f0052 0x165405984a680db))) (q (q (w 0xa4001806303de 0x1d7c03683af0e2a 0xec39083a71326 0x1b601f8001000e) (w 0x1b441688bd0249 0xa40038063007e 0xa8c085403f8246 0x2a6c019406d8f5a)) (q (w 0xce1d38993124e 0x42c14682a30d89 0x674036836d0e9e 0x40068007007e) (w 0x22ac0b78ccc800f 0xc4415a82090876 0x20dc08d811f021e 0xe9c3af836d0e46)))))) (q (q (q (q (q (w 0xc2c45b88aa801b 0x21ac1b687230376 0x43c00680010052 0x4482802910d6) (w 0x188c31a400d800e 0x1d94006803f8b66 0x3ec2f9406d8b72 0x1324022407b8376)) (q (w 0x11609188bd105a 0x561d38ad90029 0x34087807b008a 0x78c1c9400d80da) (w 0xdb4391800d134a 0x5aa006c0070052 0x2fc0df802d04a2 0xb600883fb124e))) (q (q (w 0x21ac2dc8765007d 0x34000846d005a 0xa400385c504e6 0x149c49483f8805b) (w 0x49a01fc223040a 0x2bc01f81ef03c6 0xb41b6846d0e46 0x1c00680010052)) (q (w 0xbf41038598807f 0x16cc066882f07b2 0x2bc3c188a50afa 0x11b41d38ad900ea) (w 0x3240f781a7011a 0xa4016846d007e 0xa419c800d0002 0x34e418a400d807e)))) (q (q (q (w 0x924009402d80ae 0x264c15a80070622 0x400680e9074e 0x1d8432c40138052) (w 0x8b40f585c905ca 0x20944538d39009e 0x4c02b83fb124e 0x1c0148249005a)) (q (w 0x341d3899301d2 0x4e15a80010622 0x3a401481230045 0xad400083a71326) (w 0xb943b080468047 0x13c116827d0b92 0xfec49380bf018a 0xad4009802308da))) (q (q (w 0xe9c3af899301d2 0x22c2384013801a 0x22ac453802386aa 0x15c0298479005a) (w 0x43c08f8ac90346 0xe8c35583a71326 0x1e2c1be87c4805b 0xef410285271252)) (q (w 0x7bc25481530446 0x11b439880af016e 0xebc333802d00ae 0xc540298022805b) (w 0x241452188bd0302 0x264c0148123023e 0x41d186ab074e 0xfe0e181568047))))) (q (q (w 0x34e4022c5b30b35 0x15c1d38ad91156 0x3340f68c8c808f 0x7bc01f804703c2) (w 0x2bc05f80c5009e 0x8c024846d0e62 0x17140148013005a 0xebc33380e9000e)) (w 0x400683a715b2 0x1b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,1761313),(2,70729023347852956301246490),(3,128655343181855),(4,98967590600851),(6,837701969975181343),(7,1062182780209906294825939099673),(10,6912663559),(11,113260167282720),(12,6107562016),(13,57181517660198),(14,10671571089),(15,655392),(16,15704342561),(18,30226576909051202770370594),(19,53199193144077861693833238),(20,183),(24,58830448975883),(25,52894747751122586455760922),(27,199018853261347),(28,124257364500594),(29,1917034),(30,127006881021991),(31,4206335084793312657414),(33,1400978),(34,196819494387750),(38,871540013717136782886057426950),(45,539774199694336954647313530886),(47,127006882013353),(48,116012369576095),(49,12214255649),(50,8633913992237719896086),(51,101708516966422),(52,33800682136693030283989992985841264343405891518498),(53,2028456387322359838346022978994186),(55,8080516170884261822615),(57,65591162518627196704292979),(58,745504),(59,3189387694595822031315563509762020482002133014),(60,7718404187),(62,34456525915544701768908806),(63,6912663577),(64,106664708685938),(67,39050758160036040993005078378930397217),(70,126458467762208),(71,15705161834),(73,118210050777247),(74,7932942212246935855218),(75,120409074057373),(76,1540287703248658454),(77,196825936879654),(78,51513710589879608631645259159558283286),(79,986336149297684502),(80,119860593098776),(81,128657491877959),(82,10469253151),(84,13020315762),(86,684626315177287696),(88,12214755382),(92,1396163716931960857),(93,5301862429),(94,11812519982),(97,11437373171306787553299),(101,942183),(102,118211393142934),(103,468429340519186465),(104,409845160357314579),(105,63229100089351),(106,247606143921333798935885725702),(107,1058470171944542355),(108,517946395895013407),(110,95118293139601),(111,129205167005742),(113,12550774830),(114,14161666199),(115,206715904385080),(116,1425454),(117,102815948431406),(118,927825091356991543),(119,745551),(120,7718395964),(121,102815948292142),(122,129205166882862),(123,945858188544196722),(124,69521278372140895469199390),(125,1810464),(126,103371644061222677013782550),(127,1058470170803527726),(128,1040445317067309087),(129,119859250151456),(130,96767761162297),(132,571996912770715062834580840481),(134,479134189820521082345635279412354424586246),(136,71032472508556702566834198),(138,517963988953686071),(139,598048),(140,1558295503815794717),(142,6641602578040927420449),(144,1585386925266255904),(146,463925740891815969),(148,222846737750257574251306500102),(153,8043428966921513721883),(159,8117553791813754798236),(160,15772172434),(161,10671513745),(164,7933054828629255012497),(166,86866787565598),(169,8338914727845095194738),(170,8707921672960638042284),(172,11812552750),(174,58488364539252604521251258875150155782),(176,783689561040756767),(177,63229100089386),(178,1666395089549090871),(179,190221619159066),(191,12618090910408098717727),(193,1288047087694594070),(194,117655462436947),(195,124258908258418),(196,981870486713802783),(202,842266599142613106),(204,8523238031402942586995),(207,113262718075026),(208,14630174752),(209,8080367521303252688919),(213,87421443293329),(216,8486322015906839584791),(220,128658296668208),(226,15503736978),(227,13020520594),(228,13020586130),(229,1859730),(231,14905419600110310195234),(232,13020504210),(233,13020536978),(234,13020602514),(236,1630361895557357613),(239,114861604440355864226258971),(241,1585396276149215264),(244,70730646769465117362405423),(247,1753174),(249,851283145722814632),(250,1892547),(251,963800558974787610),(252,102815008776220),(254,113260167823392),(256,12766079252987701321754),(257,119860592115741),(258,753696),(261,7181402172),(262,1612345298024603689),(265,193528677908512),(267,6936818044912748806259),(271,69520835506133846121111594),(273,120410953375858),(283,102816485367922),(287,11437445244293988343833),(291,128654538801323),(295,1277980),(297,481917599077490714),(299,85771571306524),(303,196825936879714),(309,86446239720617418101612566),(310,7785504860),(312,1058470168789909645),(319,129207784661199),(329,1035907085977919535),(332,129208120270962),(334,6899870500373311791134),(336,106665178718322),(343,58830449238058),(344,1017911380173275219),(352,1058466873409659082),(353,986406528108871734),(355,15705333875),(357,819754100241612915),(358,4665494006918778561878724394213398),(360,102816350888050),(363,8670987631525717426336),(364,120410819158130),(369,102266795843638),(375,963870386419859479),(376,544750443698991235197847158899),(377,120410684416114),(380,70730646877534465519370282),(385,1396146674501730326),(388,50583642456090),(392,15436898419),(394,1396146124410372118),(395,981871587970867230),(397,942136),(399,85772108709921),(400,852024),(404,990912325216264306),(406,129205636694175),(417,14832845001),(418,113260301525022),(423,842274297200484497),(427,1414163272303001642),(430,30790016974870),(435,13577839586020957044783),(438,413),(446,977399330331181209),(451,12987327562194717425696),(455,8486322008206566809616),(456,1711431637256331309),(458,753743),(461,1612345298024783947),(465,432),(466,7717969945),(467,420),(468,416),(471,428),(472,424),(489,995415927595483293),(491,98968060395688),(493,8670987648570161225843),(495,6174670880),(496,990912325082046578),(506,1841990940500246534),(509,517946946456313882),(510,1017933926738862194),(514,995410979054829682),(516,846779544618819698),(518,12081045679),(519,8043591158639566749789),(522,127008761372879),(526,129207784415402),(528,6899902032168378056819),(529,1824012830304206920),(533,986406526230118514),(537,262473514573395310948597170186),(538,98967590625448),(543,98967791960232),(544,13356496664934795034666),(548,103365435662481),(552,129207784276138),(553,873801694353530994),(554,954878033860771985),(555,32989308600346),(558,842269898684211353),(560,1769933346462318598),(566,17594266632214),(567,8523382166934332653713),(572,1058466322848432282),(576,810742502201925747),(579,103371644007166290231484498),(584,8080633280969596706963),(588,23623073824),(591,15435980856),(595,8338874179505261527154),(597,56826191963904516446953612),(599,9003065053099081228402),(603,990912327095312498),(605,8670987648570161209459),(607,70730241085243671794827379),(611,1558296054712582170),(617,13892198475),(620,69521277926230652866912298),(623,113257550340174),(624,102816283861146),(626,103371201177208933120139334),(628,188022327492630),(629,188022327394326),(632,13872474020915379077154),(633,222657816272968),(634,1558296054712647754),(635,7785513052),(639,411077715827796721407849408258558233034758),(642,224307083714632),(646,711654508400476190),(648,247605841542286926641138581510),(649,23622582289),(650,8080637785666051260531),(654,26391433527334),(660,7785373756),(661,1017931725836279922),(663,1837523629790265373),(664,486447589735653418),(668,50032946708506),(673,102816485163122),(674,843832),(678,262173),(679,647200),(681,517964540790104090),(682,753744),(683,102816485294194),(684,23623065632),(685,7718404188),(687,102815746990234),(691,58830449360938),(692,5368971293),(694,986372986628210710),(697,194620672491619),(698,194621209362531),(700,1666451723256750181),(703,950359589014364275),(704,23575750736072334194589702),(709,119857370890270),(710,981871590386663514),(712,56826413126651923451830359),(714,124259511984242),(720,7718379612),(730,745552),(731,8338914727844826472562),(736,237593),(737,15638003880),(741,113262180384800),(744,70730646787462470421659686),(745,10671570977),(746,481935193209544730),(754,391843406298734618),(756,13577515286163439878174),(758,12550660253),(759,15906472108),(761,990912328974418034),(762,193520153657361),(763,1612351895698726950),(768,15772016813),(771,986385636918493217),(777,4243233054552609906714),(780,851272699087028240),(789,14698143901),(791,311),(809,126458200187082),(817,56628607131665),(819,3514655),(820,3547451),(832,193524852269086),(835,3547423),(841,986376289995923603),(849,1558295504352665629),(850,3473467),(851,1695939),(853,3547439),(855,129206509478033),(860,409871550515511325),(864,3547447),(865,208919893794908),(870,129207314800721),(872,1058470169796755610),(873,121509928059024),(884,10604396574),(885,15436234854),(898,3514703),(904,23622582301),(905,1585386929427447840),(906,3514711),(910,3514715),(912,15705358563),(920,10551929453568162258970),(926,8670987648019868377263),(929,3416427),(931,3481963),(932,23622574097),(934,11585037195888474431514),(939,47833453879327),(942,120409073991837),(943,3449203),(949,114363101438023),(950,113262785183791),(954,1414180314733232157),(956,93693780387187691532574747),(959,71032435529555147406688412),(960,13577839545336543887408),(961,8043600154838469697559),(964,128655344132262),(981,1058472368820109487),(1004,1053945129088696474),(1009,1053958323832209555),(1020,12765664862997775466522),(1036,12215009334),(1040,10738720795),(1043,13825622094),(1047,14630928474),(1052,13087408144),(1058,8043600158136333500446),(1093,13872987458213014601758),(1097,193520154042400),(1112,8043744286519219970071),(1114,193520220766225),(1133,1504246261309063238),(1135,8633923006042299809964),(1136,196819561537571),(1146,193519348686880),(1153,25233883239),(1158,190221619118106),(1159,119856431865937),(1163,126453501706321),(1164,86871082934302),(1168,3481959),(1170,203417369460786),(1171,517946396431958042),(1172,1058466873409683663),(1177,927841589400092719),(1178,8634062628076712738963),(1188,119860592615502),(1191,1035914785915191329),(1195,1058466873409659027),(1197,10738720915),(1205,13020586135),(1207,8523413693780991590574),(1211,208914457518133),(1218,8634062628074900676755),(1219,986390583647100986),(1224,3514721),(1225,3449143),(1226,13825605713),(1227,113811198836895),(1231,1540278906014588953),(1232,12765664862997775114269),(1233,481918149437284378),(1239,85772107980828),(1258,63145794622820694554183815284818018338),(1259,120409073901718),(1261,102815008776282),(1264,990912328102273181),(1265,8634112156672665083962),(1266,8634112154473641828406),(1273,2028466291749516060052333485178886),(1281,1058466322848080019),(1283,8486484121853924925523),(1286,196819494158374),(1292,1040455772025569454),(1295,128657491878086),(1302,3481969),(1333,203417369329714),(1336,990912328639144095),(1339,711652307833905182),(1340,1058470170803519662),(1343,118208171557011),(1347,208914994790429),(1350,13651113095330943262770),(1351,113260302041135),(1354,25233776696),(1364,986406529451647123),(1367,86871888756769),(1368,990912328639144083),(1370,11745444009),(1375,8117414155484147122321),(1376,11437499272096421175318),(1384,208914390679612),(1388,3449191),(1396,113813010128967),(1415,124806650757288),(1421,199018786078794),(1424,129207784677578),(1426,129207784538314),(1436,119856431865872),(1437,202317388111945),(1440,120407261962397),(1445,87421510402193),(1449,128655344132135),(1462,927843788423381039),(1468,10671538321),(1478,208914927673436),(1481,113260167405646),(1485,127008761258150),(1492,3080293),(1500,109415461452999943349174379),(1507,711647909250457630),(1513,986391134678106271),(1533,103916399476766),(1546,208914927550524),(1551,8043627195683057156252),(1566,986403780672577695),(1569,1711427238203187229),(1572,102816485294234),(1574,986399381686542483),(1576,986391685037899933),(1577,127005338452137),(1584,12214255646),(1589,13020553362),(1594,1040418382992457758),(1618,108202698242195238399959087),(1638,193520221151264),(1642,128656685768782),(1651,14631010397),(1656,128653464543262),(1675,119857371389982),(1677,1058472916629209118),(1685,115459191160925),(1688,113261912137782),(1692,8486430115490425069607),(1696,13208386729564038815782),(1702,11812593703),(1710,1053968771273375951),(1715,119857237606493),(1717,85771706040353),(1719,711654509138894875),(1724,981871589849776175),(1741,539805937133561809179447034001),(1743,87971601784979),(1744,1630361895557357615),(1749,118761685672083),(1752,13872987473606244515896),(1753,927820693310414895),(1754,15089887043596923011106),(1758,129207784399023),(1772,981883686357368922),(1775,86871888822305),(1781,86871620321313),(1794,101166680875153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4e1b6872303c5 0x68401482e310c2 0x12aa006c00d000e 0x2abc30c811d0082) (w 0x64c14f82a30c0e 0xa40318193004e 0x43c01940238c02 0x3240bc84bb0046)) (q (w 0xc440ce800303de 0x5840148063056a 0xacc29d806a8047 0x1d5c27480270986) (w 0x1eb41ca80510546 0x64c46388371156 0x67403181ef0192 0xa400183af0e2a))) (q (q (w 0xa40928062805b 0xb404c8ba9104a 0xebc38a836d0eca 0x18c00181ef0192) (w 0x10ec329402d8052 0x34001802d0083 0x32023c0070002 0xfc022405182fa)) (q (w 0xa44558d390186 0x15c1d38ad91326 0x104022c04f00a6 0x1714011804701d2) (w 0xc0f78001000e 0x8e014800d00c6 0xcc01382a30265 0x64c15a80d901d2)))) (q (q (q (w 0x8c03181ef0192 0x9e014800d0006 0x1d5c29683d90401 0x7bc1d7871d1182) (w 0xce01480630006 0x79422b81050605 0x264c14382890456 0x1e5c0924041874e)) (q (w 0xcc02082a30f52 0x3240ce8193005a 0xa4031800303de 0x144412a84fe805b) (w 0x6c106858501aa 0x30c0e082ad007e 0xcc0f683150606 0x3a40228053009e))) (q (q (w 0x1aac0138051005a 0xe9c1d1899315b2 0x32400080070b8a 0xa4031800303de) (w 0xc52003c00d0046 0x361d389931a9a 0x14ba011c0070b95 0x17446a088b50802)) (q (w 0x7942c083f50252 0x14240328789056e 0xdb4391881b10f6 0xc413983a715b2) (w 0x21fc44080d313c6 0x17d42c0402788be 0x117c013887901a2 0xc40c080d30046))))) (q (q (q (q (w 0x216c43f881b13c6 0xa41b687231102 0x9e13980070002 0x216c0d180070205) (w 0x9c08780070052 0x54c04f81ee805b 0xc600087210052 0xce2fa80150b01)) (q (w 0x21e4068836d0e46 0xac2e5845f0062 0x21fc40d8027005a 0x1c000802910b6) (w 0xf64066402784e6 0x8c5a985d1005b 0x1cc40f7846d015e 0xebc333802710b6))) (q (q (w 0x8e0008029000e 0x7bc011815300b5 0x11b439880c5017e 0x21fc40d8273004e) (w 0x199c440872110b6 0x1c0008029075e 0x2b642fb88808047 0xa442d81ed074e)) (q (w 0x40a013c00110fe 0x1c8406481ef02a6 0x9c014885b0002 0xc6003802301d2) (w 0x13c022c2dd00f9 0x11b418a830300a6 0x3a40f680270062 0x264c42d887f0046)))) (q (q (q (w 0x1c0008029074e 0x10944f983088047 0x178c486852d1676 0xebc38e836d0e9e) (w 0x206c43d8124804f 0x216c023c87f0063 0x8c028c0010052 0x1141814023800e)) (q (w 0x19604d84fc808b 0x2b6403282230205 0xc341904065874e 0x3240f785b300ca) (w 0x1c42d887f015e 0xc52032c0010052 0xac0f68053008a 0x5408b810c808b))) (q (q (w 0x11e443c80d1008a 0x43c2e5802b08be 0x1c8c4c9806508da 0x21ec439836d074e) (w 0x216c000887f1036 0x14401180070052 0xb45064015800e 0x2bc1d38ad910fe)) (q (w 0x1c42d80c903de 0x21d2016c0010052 0x206c43d802d009a 0x2fc062836d0e46) (w 0xb6003802910b6 0x1d9400a86231b61 0xb4186800106da 0xb6014800710b6)))))) (q (q (q (q (q (w 0x1c8c43f881b0065 0x11e443c80d104e6 0x117c011810f10e6 0x41b6846d0056) (w 0xb4014800710b6 0x38142f781548067 0xb3418186af065e 0x9ac01980e903da)) (q (w 0x21fc439817908f2 0x54188802310b6 0xe9c4c983af0cce 0x1c016846d021e) (w 0x32000c0010052 0x3a43cf82a302ba 0x21d45b6804b00aa 0xb4236802b0002))) (q (q (w 0x216c40d887b02f2 0x1c1b68723002a 0x600380510052 0x1a1c36080450305) (w 0x22ac0768a94800f 0x21fc03f87be801b 0x164230866e802b 0x6343fe40238022)) (q (w 0x11e42c5402b8002 0xf84374402d821e 0x126438885270faa 0x1ddc1d7899103be) (w 0xce1d3875f06da 0x33c40198559100d 0x43c015818d005a 0xae1d789910002)))) (q (q (q (w 0x201c48684d30031 0xebc38e8001005b 0xb5a019c0130056 0x2b041b8822b065e) (w 0x11618883fb124e 0x502020c2a30081 0xcc0c68b790112 0x27418385448067)) (q (w 0xe8c36086ab101a 0x129a026c0010ffa 0x143424882d90ade 0x123422a8927055e) (w 0xa1c5dc822b08ee 0xea43a180290546 0x132028c0010ffa 0xdc41ba89d50b26))) (q (q (w 0x3a4002861304a6 0x1fd43fe8cf100a2 0xdb43bb874f0002 0xec01583a90e86) (w 0x1d3407440058066 0x18ac12789870082 0x145bc818d015e 0xec01583a30cd2)) (q (w 0x1c7401640058066 0x184c07b402d875e 0x256c081804101d2 0xb45bc80af01ca) (w 0xac019803b000a 0xf7a002c0010052 0x125449485271232 0x8ac2ef856f0c22))))) (q (q (q (q (w 0xe9c3af82b5124e 0x62a015c43b0ffa 0x184a016c1391406 0x261c0c640339042) (w 0x1462fa838e809b 0xebc4c880750241 0x21e42fa879e80ab 0x19648c814c80b3)) (q (w 0x132016c02d0281 0x1ae01d80338066 0x1ac2ca8061094d 0x265c07480290e42) (w 0x40028065005a 0x265c01980e880c3 0x149c19481c48067 0xec0308033040a))) (q (q (w 0x140008065005a 0xce03a8366805b 0x16016800500a9 0x3182016c6d30581) (w 0x160008029000a 0x402ac54f1005 0x1965a087ee80c3 0x2d04035c54f1725)) (q (w 0xd14422406d8932 0x36d418d407b8052 0x18341ba85730e6a 0xad42c98623022a) (w 0x81203ec3a70ebe 0x18342b9873309e6 0x1d7c40488f50c46 0x22e1d78991074e)))) (q (q (q (w 0x26e45586231519 0x402a806d0425 0x1600283af1322 0x1b61d789910425) (w 0x10c1dc83bd0bbd 0x146c44740ab8016 0x11f41dc83bb0032 0x1a9c4438ccd0a4e)) (q (w 0x1600283af1322 0x4fc08781b50055 0x3ec21d80010a42 0x126c219402b800a) (w 0x249c29c8485006a 0x35bc35c81190d46 0xebc38e88090faa 0x6d42898794806b))) (q (q (w 0xebc4c880350167 0x1ff42e2845f000a 0xae0158001100e 0xac0d7843b0059) (w 0x1dd43d3402d800a 0x95c02c82b50912 0xe8c1ef89910cd2 0x6bc0168ce7075e)) (q (w 0xae002802b0352 0x1f52016c53f1885 0x1ddc678802d0166 0x1ff41d7836d1322) (w 0xac00280358002 0xb62f1802c80b3 0x1e7c3ef84890ad1 0x7c01682568167))))))) (q (q (q (q (q (q (w 0x2ce1b687770166 0x6a40d7802b0076 0x184015c00500b2 0x6a403583de80b3) (w 0x1402c81af132a 0x1fc406402b8056 0x18668d80598f6a 0x1ecc3f789af0cc5)) (q (w 0x1a04030406b8f26 0xac00283af1322 0x16cc05640618002 0x1ac2b489170912) (w 0x1840d681af0352 0x15341274061800a 0x140308d1b0352 0x2ca015c0010056))) (q (q (w 0x1401a81af0352 0x1ed2002c02b0076 0x1b34673402b874a 0xebc4c88499003e) (w 0x543498140806b 0xfc118821e802b 0x329400d83e71b66 0xe9c56c85b3141a)) (q (w 0xe8c36081ed0186 0x21fc50381648037 0x18615180e8807f 0x91a035c24301d1) (w 0xa2c074407f84e6 0x2ce14f80e8815b 0x3a205ac1fb01d1 0x9cc3f140cd956a)))) (q (q (q (w 0x34e1398a7881a3 0x286206acc6b01d1 0x9cc4b740d984e6 0x38639e80e881b7) (w 0x3a207bc40d01d1 0x2ee407440fb83e6 0x41613984ae8207 0x3a2085c2730fb1)) (q (w 0x1dfc074410d887e 0x46613988de822b 0x3a208dc2731269 0x36f4074411d853a) (w 0x24e04980e8823f 0x3a2090c19901d1 0x314c07441238f56 0x42608480e8824f))) (q (q (w 0x3a2094c99701d1 0xc0f740418082 0x20243fa812481d3 0x14000812b901a) (w 0x4e66b384c68267 0x140c986a70659 0x22406a413f8266 0x2260c9818d031e)) (q (w 0x3560a180ab0281 0x1920a2c0ab0111 0x19645583950a7e 0x52e45388250249) (w 0x3be46080ef1155 0x34a06ac0d50265 0xf8c18888db083e 0x540a5801b0e0a))))) (q (q (q (q (w 0x17140748193075e 0x3540a289950156 0x4fc09980050052 0x4cc002819300ca) (w 0x6c0444015827e 0x63c08780af008a 0xa401880d5031a 0x2ac2e281330326)) (q (w 0x1407483a30d82 0x4fc00a80ef027e 0x63c0578040802b 0x35aa00dc18d021e) (w 0x2614026801b1682 0x64c09980150252 0x494460401b800a 0x26542da8031905a))) (q (q (w 0x50c02181588083 0x1d945d4804100c2 0x64c094801b06da 0x1e0200dc133000a) (w 0xdc404e40418526 0x63c08780af1346 0xe8c36086ab031a 0x2d0401f84a6808b)) (q (w 0xa45bc80e512b6 0x149c0978520807f 0x178c29883951182 0x22ac01f8040809b) (w 0x173c127841f009a 0x8cc02285e3005a 0x1ddc3af8743008e 0xdb41d383a90e9e)))) (q (q (q (w 0x5401d87210036 0x1407481930266 0x8b41ba8356802b 0x19a43af833100d2) (w 0xe8c1d3831b0d82 0x188c1ed8109056a 0x164c001803b18ea 0x124200dc8090fea)) (q (w 0x7d4081846f091a 0xa540128554807f 0x1fd43ca89190bd2 0xfc37440259012) (w 0xbc011403f8bc6 0x7941ec80c309d6 0x15bc2e785a90b4e 0x1c542f18da10466))) (q (q (w 0x1b043528747075e 0xfc3ea40238746 0x9402e8023005a 0x16ec2de877712ee) (w 0xdb451687470b62 0x6c2f186a5019e 0x3a440487f508be 0x15cc15a89248037)) (q (w 0x15d2011c59318ea 0x73c0ec83910c46 0x1ccc01185e312ee 0x16f43bb875f09e6) (w 0xdb41d387470b76 0x200c1ca86a5019e 0x8e40487f50b26 0x1fd43fe807d18e9)))))) (q (q (q (q (q (w 0x275408140259012 0x1d1c23b89190eee 0xdb43118375145a 0x178c10586a50b6a) (w 0x201c68b8025062e 0x1ff43fa80230036 0x542c980050002 0x256c0fa81c48037)) (q (w 0x1400d80150326 0xa40008c60800b 0xf6401e4001800a 0x560f280ac800b) (w 0x6e2c485830c19 0x1452011c08712ad 0xbcc0c340258876 0x2e4002899e805b))) (q (q (w 0x1c541d186c1066e 0x11dc3b54005875e 0xebc38a80fc807b 0x1061a68000807f) (w 0x47a022c1230001 0x2c3a023c0010622 0x1ac0718557019a 0x1360238001023e)) (q (w 0x17da02ec0f50001 0x107c4f04015802a 0x178c2ad85cf0a4e 0x19600083b10e8e) (w 0xec0328711049d 0x1f6115836d0e46 0x93c043c1970239 0x1f40108065155e)))) (q (q (q (w 0x159a03ec0010456 0x24842b884410736 0x22aa044c3b10e8e 0x2aba044c0890176) (w 0x31441274087810e 0x188c0788a8706e2 0xdb43bb80010bc6 0x2b63ae8000813b)) (q (w 0xea043c0870001 0x1f6026807d013a 0x204ec0f702b1 0x8dc00040b9858a) (w 0x34e1bf80008187 0x206ac2410001 0xa84000406b80d6 0x3c609e800081df))) (q (q (w 0x207ac1350001 0xd9400040f78276 0x40e096800081fb 0x2084c1370001) (w 0x4c4000411d8706 0x4b61b480008247 0x2097c36b0001 0x3ac000413186de)) (q (w 0x4ce168800081d7 0x209ac3630001 0x344000413793b6 0x4ee558800081a3) (w 0x209ec1950001 0x1024000413f8da2 0x38607080008287 0x2079c0f30001))))) (q (q (q (q (w 0x3ec0004145983e 0x536626800081f7 0x20a8cbfb0001 0x12dc0004105820a) (w 0x5561a7800082a7 0x20abc1f90001 0x1174000415b88a6 0x57e2f6800082bb)) (q (w 0x2085c10b0001 0x4540004161842e 0x5965388000822b 0x20b4c55f0001) (w 0x464000416b89c2 0x37e06f80008233 0x208dc11b0001 0x30f400040e381c6))) (q (q (w 0x5c6210800082df 0x207fc0ff0001 0x164400041738a56 0x5e62a1800082ef) (w 0x20bdc5570001 0x25c000411f823e 0xe601c8000812f 0x20becc490001)) (q (w 0x275c000418197a6 0x63e1788000830f 0x204ac0950001 0x48400040938126) (w 0x65655480008243 0x203bc04100ed 0x104003400180de 0x3cc066810c800f)))) (q (q (q (w 0x3bc016404182fa 0x134390802d838e 0xff4040406f80fa 0x5ec04e40cd8b6e) (w 0x1be037807d013b 0x93a00bc54f002d 0x51c043407d810e 0x3ce24381ee810f)) (q (w 0xdc408e8ce71829 0x243a086c36d0eee 0x7c102832f02aa 0x339c24c401f893e) (w 0x7e1b68723003e 0x7c14680610371 0x7e188811f00de 0x1e20a3cb391719))) (q (q (w 0x21aa03cc8c10bc6 0x28c272419982c6 0xebc38a801f01d2 0x7e188811f00de) (w 0x1d7c04d85e309b1 0xaac097409b874e 0x224127811d0136 0xfa044c311023e)) (q (w 0x3cc25080f91162 0xec044800301d2 0xc4408f83af0e2a 0x226037822b003e) (w 0x47c01d801500f1 0x2241d889210622 0x5cc6ae401580de 0x1ac390806f038e)))))))) (q (q (q (q (q (q (q (w 0x219203cc041002a 0x71a00ccd310032 0x1bc036408982e6 0x574127409b80f2) (w 0x26400640a38166 0x3a4001894f05de 0x28c21a400d80c6 0x21c00680eb02f2)) (q (w 0xebc3b287150136 0x3603c801506da 0x340be813d0101 0x97c50f400d802a) (w 0xec4490808d0ae2 0x1e63118316802b 0x1bc03580150075 0x160c01381b0802b))) (q (q (w 0x17340f788b1085e 0x178c04480370b9e 0x1c84115846d0022 0x162c03583b10e8e) (w 0x54006810f00de 0x3572008c06b0076 0x1bc008800300d6 0x4400f809c8023)) (q (w 0x16cc470805a8023 0x31405f83b11242 0x64046808f08da 0x43c037804d00f6) (w 0x22aa00ac011001a 0xdc09288c102ce 0x1d1c1d7871d0bc6 0x1340108ba90762)))) (q (q (q (w 0x18c087836d0eca 0x340378011002a 0x1c743fc88b0801b 0x460f783af08da) (w 0x31c40b87490b01 0x60c398802f0182 0xe8c34381ef0022 0xbe2008c36d0e46)) (q (w 0xa4006401599aa 0x2bc07b856c801b 0x24c07b81ef0322 0x3407b85d3001a) (w 0x640238d5c8033 0x64036800d0126 0x9e0498d5c803f 0x367c0c581031ad5))) (q (q (w 0xfc05080af0356 0x9c0f78063074a 0x7c04980470326 0x10200cc00d0032) (w 0x3dc02e8721005a 0x9a00cc00d0032 0x1b40068019009a 0x342e980198032)) (q (w 0x4dc2ea8826803f 0x84084810f02ae 0x64c00f8129008a 0x36014800d0032) (w 0x664068163101d 0x67a00fc19910d9 0x3c4375402181e2 0x2d405980bc804f))))) (q (q (q (q (w 0x3ac069802d886a 0x7ba017c12f001a 0xde1d7871509ca 0xb2017c02f0261) (w 0xbc07581c70172 0x38c004402f801a 0x34093817d02e2 0xbe0178040807f)) (q (w 0x10609383a101f5 0x116179840502a5 0x11e40385350aa5 0x3c422f824f0022) (w 0x10540f781c70246 0x43c03582c7001a 0x3c40e34011805e 0x80c127404d805e))) (q (q (w 0x4401781c70246 0x48c03e4011809a 0x460178011038e 0x3c4026cce70409) (w 0xbc09a81c702b6 0x4d40ad405b8022 0x4402d807d005e 0x3c40e580fe8023)) (q (w 0x48c0a0405b8876 0x174020811480bb 0x44017800d00b6 0x86010802e80b7) (w 0x8202fc05f0b85 0x34c587402180b6 0x37c01080e101c6 0x4402e814500b6)))) (q (q (q (w 0x1ba2010c02f0042 0xb1c20a881903ee 0x34078819f00b7 0x1ae010802f021e) (w 0x16e087812300b5 0x21942f185350ab5 0x93c02385e510da 0x3420a81ef00b6)) (q (w 0x84163802f021e 0x184389402180d6 0x712023c3af1322 0x56202dc00d0246) (w 0x840358011008e 0x8402d807c8043 0xf5c0964021805e 0x49c0bd80e30082))) (q (q (w 0x44010802f801a 0x3ac01640118052 0xfc0174021801a 0x4840bc40218042) (w 0x44006802103ba 0xb607281908043 0x3401081090389 0x35e2006c0290022)) (q (w 0x51a008cc150a6a 0x1ddc00c803b0092 0x504085402186da 0x432017c00d0596) (w 0x13d201fc31101ae 0x163420f8dab030a 0x366c2938b2109aa 0x1c7418881b5157e)))))) (q (q (q (q (q (w 0x3540048449075e 0x1262020c12f010a 0x26440208ce71bbe 0x3540048449075e) (w 0xfe18880d7007e 0x1ddc08e8011049d 0x131a008c37106da 0x163420f80510ef2)) (q (w 0x149c590858b070e 0x5b40ba81930366 0x264c1d789910e3a 0x10609782ab074e) (w 0xc440208aaf0065 0x4bc042836d0e9e 0x35c01f82710022 0x2e32008c31101aa))) (q (q (w 0xdb43bb80651a56 0x6d40b640338076 0xcc6738b8c807f 0xfc1b687770076) (w 0x8ac085857f010a 0xfe03f826104c6 0xfc01080d10065 0x8ac006802f0022)) (q (w 0x5440cb80168023 0x15c00a4021849e 0x340a080158032 0x155200cc0110456) (w 0x894293807108ee 0x4740da8155031e 0x2a3c06a8009054e 0x4400c8021005f)))) (q (q (q (w 0x377c00b4021801a 0x3540048449005e 0x340088021151e 0x3400880150032) (w 0xc4409f40098456 0x2b4401d40118012 0x5e1b68777002b 0x1ddc09d85270029)) (q (w 0x341b880d106da 0xdc46738016802b 0x440b48161002a 0x108a004c00902e2) (w 0x1ccc2dd84c3088e 0x15cc2fe85fb0ab6 0x1a4306828f0bd6 0xdb43a7862314d6))) (q (q (w 0xe9c3af801b1326 0x4bc05c81c88023 0x1472004c00901a6 0x29c083401583da) (w 0x5241a381b706fa 0x22ac3d687cf0d5e 0x6619780e6802f 0x244041807309f1)) (q (w 0x77422880fd0086 0x7bc00b801901a6 0x1d941888731016e 0x2bc024805706da) (w 0x43c1d7866708da 0x21aa00bc00d0012 0x203200bc0170196 0x243200bc0170196))))) (q (q (q (q (w 0x1abc4608b25083e 0x6645587ad04fe 0x58402181230069 0x6c09a841c8037) (w 0x137c481401b8622 0x5c18880190036 0xdb43b2871d00ae 0x2408783af0092)) (q (w 0x10740b04019801a 0x112453b888a8037 0x35400a8435178e 0x1d94406822b026a) (w 0x643fd801b06da 0x24188800d002e 0x5e013808c802b 0xec449085f70075))) (q (q (w 0x2400a801703da 0x2ba42cf4017801a 0x9f413b85fd083e 0x1d3c00f85e31636) (w 0x1d0c1d38ad906da 0x21b443589e50752 0x5c3fd805710c2 0x4200ac00d002a)) (q (w 0x5e18d8331060e 0x22c28682ab012d 0x66401807b068a 0x5ac0978b930d85) (w 0xd7419880108037 0x60c087801b0556 0xebc33388250b8a 0x164c00b836d0eee)))) (q (q (q (w 0x5402b88250b8a 0x164c00c4011801a 0x4600880150b8a 0x53c3f281b5031d) (w 0x149c0068a8f021e 0x45c282401786e2 0x5c23680bf07ea 0x20944538053009e)) (q (w 0xdb43bb84df0c8e 0x4402b8cd50ab6 0x3d40c74011801a 0x149c08e81b5002f) (w 0xd14666807b0a1a 0x2a3c1d789911006 0x404008c00d0022 0x4c0084015802a))) (q (q (w 0x1f52008c0150b16 0xac5438681002e 0x9b4293801382a2 0xdb43bb87230c46) (w 0x444078cf100f2 0x32008c0b1002a 0xa4008401580ae 0x175c0a685148023)) (q (w 0xc541e981e51736 0x2b408e82ab031e 0xc0c980f5012e 0x18c06480a500c6) (w 0x4407483a30d82 0x6244d0824e802f 0x25240bb401981d2 0x3a402b84df114a))))))) (q (q (q (q (q (q (w 0xebc38e8019023a 0x3400880170033 0x46c07a84be802f 0x4400b8003014a) (w 0x340088019001a 0x15c0a588aa802f 0x5c006801100c6 0x29400840178052)) (q (w 0xc01180248033 0x36200dc0f50022 0xfc400d801f858e 0x3d408e818f07a6) (w 0x440c9800d0032 0x29200bc0170052 0xa400b800901ea 0x44c2a940098022))) (q (q (w 0x3a40c48ce7049e 0xeac02f85ac802f 0xd7418a832f03ca 0x5ac0c782ab0686) (w 0x47401480630326 0x32402e83a30d82 0x7c074802900c6 0x5c014803707b2)) (q (w 0x3400880090006 0x1c540bf8030802f 0xe9c3af8579075e 0x3a401480630006) (w 0x260088009002e 0x345c29b84f10025 0xc6c2d083310a4e 0x26443b28777019e)))) (q (q (q (w 0x20243fa83af06da 0x24311802900c6 0x71c0b840098022 0x224c413401194fe) (w 0x2ec4134013905e 0x2200bc10902ae 0x42a00cc193031a 0x7f200dc00d12d6)) (q (w 0x5c004801d02be 0x10ec0ca40178012 0x240148010803b 0x6e00d81868023) (w 0x176c24085e109ed 0x7540e98d670396 0x42408181c703a2 0x7e008800901ee))) (q (q (w 0x7a4263803d07bd 0x40c08781371ace 0x3dc1d7871d0212 0x4400f82c701b6) (w 0x5c0148009001a 0x57c01a80168023 0x5e004801b0012 0x5c004815f0099)) (q (w 0x6e2a98136802f 0x40c673810f03de 0x44004801701ee 0x6a00bc0190023) (w 0x40c67380e9021e 0x40c18f401981ee 0x6400b401b8212 0x17ca004c0090022))))) (q (q (q (q (w 0x2008c52701ea 0x3dc04a842b0086 0x5e03a87828003 0x2a200cc62f047d) (w 0x7e00482990072 0x1534339866700ed 0xdb41d7800f08da 0x20943e280ed016e)) (q (w 0xa44998015114e 0x404007c055001a 0x201400887d4802b 0x162c00285c1040a) (w 0x1600480150f6a 0x3d40f782ef0ad9 0x170443287dd0586 0x14008c7bd00ea))) (q (q (w 0x502002c0290012 0x4440074015803a 0x7601482ef03de 0x5e0468017000d) (w 0x2400680150746 0x3e0148005001e 0x341d180070119 0xa417780050012)) (q (w 0x27a003c00f003a 0x2406681ef05de 0xa400280070e42 0x2400683a3002e) (w 0x1402c8029000a 0x1601480090022 0x132003c0af1695 0x14004815f0002)))) (q (q (q (w 0x7f4003856c8003 0x1407b81ef02be 0x339c0b280f7005a 0x57c00082050a4e) (w 0x19c0aa4001800a 0xaac06183d7054e 0x1edc09240058232 0x7c4a780190f96)) (q (w 0xa403180e9001a 0x47406e80050002 0x240068deb1bbe 0x400182ef00c6) (w 0x6c2e940038052 0x2a2000c0030002 0x1140a140038012 0x1600180090266))) (q (q (w 0xe00280f10005 0x3bc0c04005809a 0x6b46cf8009038e 0x264400940078002) (w 0x65c095400f875e 0x2a4091816a8023 0x14009c00901de 0x188408281c4800b)) (q (w 0x3400f803b04da 0x44031400d8012 0x93c673800d0052 0xe0098003000a) (w 0xdc418482b10a51 0x3764096840f021e 0x72c0ea80070262 0x3bc0e981c703a2)))))) (q (q (q (w 0xc0af81ad1b3e 0xeec000c0010012 0x1600580008007 0x10a003c3b90001) (w 0x1db40004009800a 0x56403088388017 0x221c400800b0096 0x2004c0090002)) (q (w 0x5bc007400b8156 0x1c00180050012 0x43c0818138801b 0x10a40068193031a) (w 0x223c443800b113a 0x240b783af0e3a 0x1c0018001000a 0xc35380008007))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  intro h7 h44 h48 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3968,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z964 u67 67),(R u34 Z1802 34),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1156,(R u56 Z2021 56),Z3462⟩,⟨Z611,Z1341,Z2258,Z3680⟩,⟨(R u7 Z735 7),(R u96 Z1528 96),Z2541,Z3878⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,(R u82 Z1008 82),Z1854,Z2965⟩,⟨⟨Z491,Z4098,Z491,Z491⟩,Z1214,Z2076,Z3524⟩,⟨Z633,Z1375,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨(R u48 Z790 48),(R u128 (R u96 Z1647 96) 128),Z2623,Z3905⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4012,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1058,(R Z1903 u69 69),(R u62 Z3196 62)⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,Z1264,Z2115,Z3579⟩,⟨(R Z666 u69 69),Z1423,Z2362,Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1720 34),(R Z2697 u124 124),Z3926⟩⟩,⟨⟨⟨Z391,Z4038,Z391,Z391⟩,(R u82 Z1107 82),Z1959,Z3328⟩,⟨(R Z560 u67 67),(R u18 Z1296 18),Z2166,Z3620⟩,⟨Z707,Z1478,(R u48 Z2450 48),Z3840⟩,⟨(R u82 Z914 82),Z1756,Z2753,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R Z1824 u44 44),Z2932⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u56 (R u48 Z2031 48) 56),Z3488⟩,⟨Z615,Z1346,Z2276,Z3703⟩,⟨(R (R Z772 u71 71) u111 111),(R u96 Z1538 96),(R u34 (R u18 Z2561 18) 34),Z3883⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3995,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1012 82),Z1866,(R u62 (R u60 Z2978 60) 62)⟩,⟨⟨(R Z509 u66 66),Z4107,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1231 u120 120),Z2089,Z3540⟩,⟨Z643,(R (R Z1390 u95 95) u123 123),(R u48 Z2330 48),Z3761⟩,⟨(R u96 Z806 96),(R u128 (R u96 Z1652 96) 128),(R (R Z2642 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4021,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1074 u69 69),(R u34 Z1918 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,Z1271,(R u34 Z2135 34),Z3587⟩,⟨Z674,(R u96 Z1437 96),(R (R Z2379 u112 112) u126 126),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2707,Z3930⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4043,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1114 82),(R Z1979 u55 55),Z3339⟩,⟨Z571,(R u18 Z1306 18),(R (R Z2193 u44 44) u59 59),Z3637⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3860⟩,⟨Z924,Z1768,(R u62 (R u56 Z2767 56) 62),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z981 18),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1189 56),(R Z2059 u112 112),Z3495⟩,⟨Z621,Z1358,(R Z2300 u61 61),Z3719⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z1874,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,Z1242,Z2097,Z3553⟩,⟨Z650,(R u60 Z1398 60),(R u62 Z2335 62),Z3765⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),Z2647,Z3915⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1081 18),(R u98 Z1937 98),Z3317⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,Z1280,(R u98 Z2151 98),Z3594⟩,⟨Z694,Z1453,(R u63 (R u48 Z2390 48) 63),Z3827⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4051,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1121 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3385⟩,⟨(R Z591 u44 44),(R u82 Z1322 82),Z2205,Z3644⟩,⟨Z720,Z1500,Z2499,Z3864⟩,⟨Z937,Z1778,(R u56 Z2871 56),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,(R Z1203 u32 32),Z2067,Z3505⟩,⟨Z628,(R Z1366 u59 59),Z2320,Z3735⟩,⟨Z782,(R u63 Z1573 63),(R (R Z2615 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4006,(R Z269 u2 2),(R Z269 u2 2)⟩,Z1046,Z1886,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1256,Z2106,Z3574⟩,⟨Z657,(R u60 Z1410 60),(R u48 Z2342 48),Z3786⟩,⟨(R Z825 u112 112),(R u98 (R u65 Z1692 65) 98),(R u60 Z2656 60),Z3921⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4031,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u18 Z1094 18),(R u98 Z1944 98),Z3323⟩,⟨Z551,Z1287,(R u98 Z2158 98),Z3602⟩,⟨Z702,(R Z1470 u61 61),(R u63 Z2398 63),Z3831⟩,⟨(R u82 Z907 82),Z1746,(R (R Z2747 u119 119) u125 125),Z3942⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1134,(R u48 Z2013 48),Z3445⟩,⟨Z601,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z724,(R u62 Z1519 62),Z2525,Z3874⟩,⟨Z948,(R Z1795 u67 67),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3969,(R u1 Z10 1),(R u1 Z10 1)⟩,Z965,(R u34 Z1811 34),Z2912⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1176 u71 71) u95 95),(R u56 (R u48 Z2025 48) 56),Z3463⟩,⟨Z612,Z1342,(R (R Z2270 u112 112) u124 124),Z3684⟩,⟨Z747,(R u96 Z1529 96),(R u34 (R u18 Z2551 18) 34),Z3880⟩⟩,⟨⟨⟨Z185,Z3992,Z185,Z185⟩,(R u82 Z1009 82),Z1855,(R u62 (R u60 Z2966 60) 62)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R u96 Z1216 96),Z2077,Z3525⟩,⟨Z634,Z1381,(R Z2327 u125 125),Z3758⟩,⟨(R u48 Z792 48),(R u128 (R u96 Z1648 96) 128),Z2630,Z3906⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4017,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1064,Z1905,(R u62 Z3197 62)⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1265,(R u34 Z2122 34),Z3582⟩,⟨(R Z669 u69 69),(R u96 Z1425 96),Z2364,Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2699 u120 120) u124 124),Z3927⟩⟩,⟨⟨⟨Z395,Z4039,Z395,Z395⟩,(R u82 Z1108 82),(R u7 Z1962 7),Z3333⟩,⟨(R Z562 u67 67),(R u18 Z1297 18),Z2170,Z3632⟩,⟨Z709,Z1481,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3854⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R u62 (R u56 Z2755 56) 62),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z971 18),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4082,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2041,Z3489⟩,⟨Z616,Z1347,Z2283,Z3706⟩,⟨(R (R Z773 u95 95) u111 111),(R u96 Z1540 96),(R u98 (R u82 Z2577 82) 98),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1023,Z1867,Z3001⟩,⟨⟨(R Z510 u66 66),Z4108,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,Z2091,Z3543⟩,⟨Z645,(R (R Z1392 u95 95) u123 123),(R u48 Z2331 48),Z3762⟩,⟨Z808,(R u96 (R Z1653 u95 95) 96),(R Z2644 u123 123),Z3911⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4022,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1075 u69 69),Z1929,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1273,(R u34 Z2137 34),Z3589⟩,⟨Z675,(R Z1444 u124 124),(R (R Z2381 u112 112) u126 126),Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4044,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1115 82),Z1985,Z3341⟩,⟨(R Z587 u44 44),(R u18 Z1308 18),(R (R Z2195 u44 44) u59 59),Z3639⟩,⟨Z717,(R (R Z1496 u95 95) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3861⟩,⟨Z934,Z1769,(R u62 (R u56 Z2768 56) 62),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z983 18),(R u98 Z1836 98),Z2958⟩,⟨⟨(R u65 Z452 65),Z4089,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u56 Z1192 56),(R (R Z2063 u112 112) u120 120),Z3496⟩,⟨Z622,(R Z1363 u59 59),(R Z2302 u61 61),Z3721⟩,⟨Z777,(R u63 Z1569 63),Z2594,Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4003,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1038,Z1875,(R u60 Z3086 60)⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,Z1247,Z2100,Z3559⟩,⟨Z651,Z1402,(R u62 Z2337 62),Z3773⟩,⟨(R u96 Z815 96),(R u34 (R u1 Z1668 1) 34),(R u60 (R u56 Z2652 56) 60),Z3918⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4027,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1083 18),(R u98 Z1938 98),Z3318⟩,⟨⟨Z545,Z4153,Z545,Z545⟩,Z1282,(R u98 Z2152 98),Z3595⟩,⟨Z695,Z1455,(R u63 (R u48 Z2392 48) 63),Z3828⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2732,Z3937⟩⟩,⟨⟨⟨Z405,Z4052,Z405,Z405⟩,Z1129,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3432⟩,⟨Z593,(R u82 Z1323 82),Z2211,Z3647⟩,⟨Z721,(R u62 Z1507 62),Z2511,Z3866⟩,⟨Z938,Z1780,(R u56 Z2872 56),Z3958⟩⟩⟩,⟨⟨⟨⟨Z146,Z3985,Z146,Z146⟩,(R u82 Z999 82),(R u98 Z1840 98),(R Z2962 u123 123)⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,(R u96 Z1210 96),Z2070,Z3506⟩,⟨Z630,(R Z1367 u59 59),(R (R Z2323 u111 111) u125 125),Z3737⟩,⟨(R u48 Z784 48),(R Z1574 u32 32),(R (R Z2616 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z287,Z4007,Z287,Z287⟩,Z1048,Z1892,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z520,Z4121,Z520,Z520⟩,Z1259,Z2109,Z3575⟩,⟨Z660,(R u60 Z1414 60),(R u62 (R u48 Z2343 48) 62),Z3787⟩,⟨Z830,(R u98 (R u65 Z1694 65) 98),(R u60 (R u56 Z2664 56) 60),Z3922⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4034,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u18 Z1095 18),(R u98 Z1948 98),Z3324⟩,⟨Z554,Z1288,(R u98 Z2160 98),Z3603⟩,⟨Z703,(R Z1471 u61 61),(R u63 Z2399 63),Z3833⟩,⟨(R u82 Z909 82),Z1751,(R (R Z2748 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u7 Z1137 7),(R u48 Z2016 48),Z3456⟩,⟨Z604,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨Z725,(R u62 Z1520 62),Z2537,Z3875⟩,⟨Z950,(R Z1796 u67 67),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3970,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z966 u67 67),(R u34 Z1812 34),Z2920⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1177 u95 95) u119 119),(R u56 (R u48 Z2028 48) 56),Z3465⟩,⟨Z613,Z1343,(R (R Z2274 u112 112) u124 124),Z3686⟩,⟨Z751,Z1532,(R u34 (R u18 Z2557 18) 34),Z3881⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,(R u82 Z1010 82),Z1860,(R u60 Z2969 60)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,(R u96 Z1222 96),Z2086,Z3531⟩,⟨Z637,(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨(R u48 Z795 48),(R u128 (R u96 Z1650 96) 128),Z2636,Z3907⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4018,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1070 u69 69),(R u34 Z1906 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,Z1267,(R u34 Z2125 34),Z3585⟩,⟨(R Z670 u69 69),(R u96 Z1426 96),(R (R Z2376 u112 112) u126 126),Z3805⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2700,Z3928⟩⟩,⟨⟨⟨Z398,Z4040,Z398,Z398⟩,(R u82 Z1109 82),(R u7 Z1965 7),Z3335⟩,⟨(R Z564 u67 67),(R u18 Z1299 18),Z2185,Z3633⟩,⟨Z711,Z1490,(R u48 (R Z2457 u44 44) 48),Z3858⟩,⟨Z917,Z1764,(R u62 Z2761 62),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3975,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u18 Z972 18),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1182,Z2044,Z3491⟩,⟨Z617,Z1349,(R Z2297 u61 61),Z3716⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1551 u126 126),(R u98 (R u82 Z2583 82) 98),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3997,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1025,Z1868,(R (R Z3012 u124 124) u126 126)⟩,⟨⟨(R Z511 u66 66),Z4109,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1236,Z2093,Z3546⟩,⟨Z647,(R (R Z1393 u95 95) u123 123),(R u62 (R u48 Z2332 48) 62),Z3763⟩,⟨(R u96 Z809 96),Z1659,(R (R Z2645 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4023,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1076,(R u98 Z1932 98),(R u63 Z3246 63)⟩,⟨⟨Z541,Z4144,Z541,Z541⟩,Z1274,(R u98 Z2145 98),Z3591⟩,⟨Z677,Z1447,(R u63 (R u48 Z2385 48) 63),Z3823⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4045,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z3380⟩,⟨(R Z588 u44 44),(R u82 Z1316 82),(R Z2196 u59 59),Z3641⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3862⟩,⟨Z935,Z1770,Z2789,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z985 18),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R u56 Z1198 56),Z2064,Z3498⟩,⟨Z625,(R Z1364 u59 59),Z2309,Z3722⟩,⟨Z778,(R u63 Z1571 63),Z2597,Z3897⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1043,Z1880,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,Z1248,Z2102,Z3560⟩,⟨Z654,(R u60 Z1403 60),(R u62 Z2339 62),Z3774⟩,⟨(R u96 Z817 96),(R u34 (R u1 Z1669 1) 34),(R u56 Z2653 56),Z3919⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4028,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1087 18),(R u98 Z1942 98),Z3319⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,Z1285,(R u98 Z2154 98),Z3596⟩,⟨Z697,Z1464,(R u63 Z2394 63),Z3829⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2736,Z3940⟩⟩,⟨⟨⟨Z406,Z4053,Z406,Z406⟩,Z1130,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3437⟩,⟨Z594,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨Z722,(R u62 Z1509 62),Z2512,Z3868⟩,⟨Z940,Z1789,(R u56 Z2875 56),Z3961⟩⟩⟩,⟨⟨⟨⟨Z158,Z3986,Z158,Z158⟩,(R u82 Z1000 82),(R u98 Z1841 98),(R Z2963 u125 125)⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1211,Z2071,Z3517⟩,⟨Z631,Z1369,(R Z2324 u111 111),Z3739⟩,⟨(R u48 Z786 48),(R u128 (R u96 Z1645 96) 128),(R (R Z2619 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,Z1051,(R Z1900 u69 69),(R u62 Z3194 62)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,Z1260,Z2112,Z3577⟩,⟨Z663,(R Z1415 u32 32),(R u48 Z2344 48),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),(R u60 (R u56 Z2665 56) 60),Z3923⟩⟩,⟨⟨⟨Z353,Z4036,Z353,Z353⟩,Z1100,(R u98 Z1950 98),Z3325⟩,⟨Z557,(R u18 Z1290 18),(R u98 Z2161 98),Z3612⟩,⟨Z705,(R Z1472 u61 61),(R u63 Z2401 63),Z3835⟩,⟨(R u82 Z910 82),Z1752,(R (R Z2750 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u7 Z1141 7),(R u56 (R u48 Z2019 48) 56),Z3458⟩,⟨Z605,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨(R u7 Z726 7),(R Z1521 u32 32),Z2538,Z3876⟩,⟨Z952,Z1799,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z967 u67 67),(R u34 Z1815 34),Z2922⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2029 48),Z3467⟩,⟨Z614,Z1344,(R (R Z2275 u112 112) u124 124),Z3697⟩,⟨(R (R Z771 u71 71) u95 95),Z1534,(R u34 (R u18 Z2560 18) 34),Z3882⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3994,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1011 82),Z1862,(R u62 (R u60 Z2977 60) 62)⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,(R u96 Z1225 96),Z2088,Z3539⟩,⟨Z639,(R (R Z1389 u95 95) u123 123),Z2329,Z3760⟩,⟨Z805,(R u128 (R u96 Z1651 96) 128),(R (R Z2641 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4020,(R u7 Z307 7),(R u7 Z307 7)⟩,(R Z1072 u69 69),(R u34 Z1916 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z530,Z4141,Z530,Z530⟩,Z1268,(R u34 Z2134 34),Z3586⟩,⟨Z671,(R u96 Z1432 96),(R (R Z2378 u112 112) u126 126),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2706,Z3929⟩⟩,⟨⟨⟨Z399,Z4042,Z399,Z399⟩,(R u82 Z1113 82),(R u7 Z1971 7),Z3337⟩,⟨Z565,(R u18 Z1303 18),(R (R Z2191 u44 44) u59 59),Z3635⟩,⟨Z714,(R Z1494 u95 95),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3859⟩,⟨Z922,Z1766,(R u62 Z2762 62),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z974 18),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u56 Z1186 56),(R (R Z2058 u112 112) u120 120),Z3493⟩,⟨Z618,Z1355,(R Z2299 u61 61),Z3718⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3998,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1032,Z1872,(R (R Z3013 u124 124) u126 126)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,Z1239,Z2096,Z3551⟩,⟨Z648,Z1394,(R u48 Z2333 48),Z3764⟩,⟨(R u96 Z811 96),(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4024,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1077 18),(R u98 Z1936 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,Z1277,(R u98 Z2148 98),Z3593⟩,⟨Z681,Z1450,(R u63 (R u48 Z2388 48) 63),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4047,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1120 82),(R (R Z2006 u71 71) u111 111),Z3384⟩,⟨(R Z590 u44 44),(R u82 Z1319 82),Z2198,Z3642⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2488,Z3863⟩,⟨Z936,Z1777,(R (R Z2805 u120 120) u126 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z460,Z4091,Z460,Z460⟩,(R u56 Z1201 56),Z2065,Z3500⟩,⟨Z627,(R Z1365 u59 59),Z2311,Z3733⟩,⟨(R u48 Z781 48),(R u63 Z1572 63),Z2604,Z3898⟩⟩,⟨⟨⟨Z262,Z4005,Z262,Z262⟩,Z1044,Z1881,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1251,Z2103,Z3572⟩,⟨Z656,(R u60 Z1404 60),(R u62 (R u48 Z2341 48) 62),Z3784⟩,⟨(R u96 Z820 96),(R u98 (R u65 Z1689 65) 98),(R u60 Z2655 60),Z3920⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4029,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z3321⟩,⟨⟨Z550,Z4159,Z550,Z550⟩,Z1286,(R u98 Z2157 98),Z3601⟩,⟨Z701,(R Z1469 u61 61),(R u63 Z2396 63),Z3830⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),Z2745,Z3941⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u7 Z1132 7),Z2011,Z3439⟩,⟨Z599,(R u82 Z1329 82),(R Z2218 u111 111),Z3654⟩,⟨Z723,(R u62 Z1510 62),Z2513,Z3873⟩,⟨Z941,(R Z1794 u67 67),(R u56 Z2878 56),Z3962⟩⟩⟩,⟨⟨⟨⟨Z159,Z3990,Z159,Z159⟩,(R u82 Z1007 82),Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,(R u96 Z1213 96),Z2074,Z3521⟩,⟨Z632,Z1370,(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z788,(R u96 Z1646 96),(R (R Z2620 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,Z1053,(R Z1901 u69 69),(R u62 Z3195 62)⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,Z1262,Z2114,Z3578⟩,⟨(R Z665 u69 69),(R u96 Z1421 96),(R u62 (R u48 Z2345 48) 62),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),(R u56 Z2666 56),Z3924⟩⟩,⟨⟨⟨Z365,Z4037,Z365,Z365⟩,(R u82 Z1103 82),Z1958,Z3327⟩,⟨(R Z559 u67 67),(R u18 Z1293 18),(R u98 Z2163 98),Z3613⟩,⟨Z706,(R Z1473 u61 61),(R u63 Z2402 63),Z3837⟩,⟨(R u82 Z912 82),Z1754,(R (R Z2752 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1151 u55 55),(R u48 Z2020 48),Z3460⟩,⟨Z607,Z1337,Z2253,Z3675⟩,⟨(R u7 Z729 7),(R u96 Z1527 96),Z2539,Z3877⟩,⟨Z961,(R u34 Z1800 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
