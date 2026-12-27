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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 851282596235411612) (lf 3490145) (lf 17314168838)) (node (lf 7969714099905612644488) (lf 1695823) (lf 126456051843126) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 761947) (lf 127005875314855) (lf 127005875314855)) (node (lf 12282405043) (lf 16443408564) (lf 12282405043) (lf 12282405043))) (node (node (lf 3154370577) (lf 1679561) (lf 3449251) (lf 3154370577)) (node (lf 120409073885339) (lf 114912656949392) (lf 120409073885339) (lf 120409073885339)) (node (lf 15637749897) (lf 6376087631) (lf 15637749897) (lf 15637749897)) (node (lf 12685090997) (lf 3482023) (lf 12685090997) (lf 12685090997))) (node (node (lf 1269911) (lf 5436416009) (lf 86871082516496) (lf 1269911)) (node (lf 87971601793174) (lf 14832836821) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094042157) (lf 1892455) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 3309867) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12282175639) (lf 129206509478091) (lf 113260167282716) (lf 12282175639)) (node (lf 10805813393) (lf 119311441666201) (lf 10805813393) (lf 10805813393)) (node (lf 11812593830) (lf 129207784521898) (lf 11812593830) (lf 11812593830)) (node (lf 103916399648939) (lf 3211591) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 92919001391241) (lf 4228309039) (lf 3359079) (lf 92919001391241)) (node (lf 32437673631771) (lf 114363102478534) (lf 1523770) (lf 32437673631771)) (node (lf 126456052383911) (lf 761933) (lf 126456052383911) (lf 126456052383911)) (node (lf 16308936883) (lf 7852630077) (lf 16308936883) (lf 16308936883))) (node (node (lf 5301854219) (lf 1630279) (lf 3391869) (lf 5301854219)) (node (lf 14698373275) (lf 133605092925651) (lf 14698373275) (lf 14698373275)) (node (lf 32438747488267) (lf 193520355475488) (lf 32438747488267) (lf 32438747488267)) (node (lf 9002857885867424759956) (lf 3375385) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1728667) (lf 13490512009) (lf 126453501706256) (lf 1728667)) (node (lf 1318945) (lf 1761367) (lf 1318945) (lf 1318945)) (node (lf 12685025453) (lf 127558852821190) (lf 12685025453) (lf 12685025453)) (node (lf 11511025036863824265240) (lf 3522871) (lf 11511025036863824265240) (lf 11511025036863824265240))) (node (node (lf 118209782161559) (lf 128656686547147) (lf 102265185058846) (lf 118209782161559)) (node (lf 1482921) (lf 12765570287955625001034) (lf 1482921) (lf 1482921)) (node (lf 97318524526737) (lf 63228563054643) (lf 97318524526737) (lf 97318524526737)) (node (lf 102816283967642) (lf 3359055) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 221195) (lf 1548465) (lf 3457387) (lf 221195)) (node (lf 32437673615371) (lf 13893189830) (lf 1687630) (lf 32437673615371)) (node (lf 11879653543) (lf 121510666338508) (lf 11879653543) (lf 11879653543)) (node (lf 1089973376620331187) (lf 3162371) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 97316510998665) (lf 12027736546106405347334) (lf 3383707) (lf 97316510998665)) (node (lf 8117414157133615939724) (lf 14698602707) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 63229100089443) (lf 102816082665643) (lf 102816082665643)) (node (lf 11437260579666835849238) (lf 3408159) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 99516339658901) (lf 15638143177) (lf 100065759117336) (lf 99516339658901)) (node (lf 2214830105) (lf 12617996332616565440534) (lf 2214830105) (lf 2214830105)) (node (lf 15906349229) (lf 127008761233574) (lf 15906349229) (lf 15906349229)) (node (lf 12416622745) (lf 3391803) (lf 12416622745) (lf 12416622745))) (node (node (lf 118209782210711) (lf 14027432139) (lf 126454441230366) (lf 118209782210711)) (node (lf 30239724216359) (lf 121510733439179) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879686289) (lf 134156727894226) (lf 11879686289) (lf 11879686289)) (node (lf 33539064438813) (lf 3490135) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 112710479126669) (lf 1450145) (lf 3424627) (lf 112710479126669)) (node (lf 10671595675) (lf 114912858316945) (lf 1785946) (lf 10671595675)) (node (lf 12416589993) (lf 778331) (lf 12416589993) (lf 12416589993)) (node (lf 7852204085) (lf 3260675) (lf 7852204085) (lf 7852204085))) (node (node (lf 1237141) (lf 127008023109831) (lf 3506559) (lf 1237141)) (node (lf 2214846491) (lf 6241820693) (lf 2214846491) (lf 2214846491)) (node (lf 102266259734699) (lf 133606435250403) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617327796375) (lf 3260709) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 47832447000599) (lf 58829979639883) (lf 126454038577176) (lf 47832447000599)) (node (lf 10805829785) (lf 118761685926038) (lf 10805829785) (lf 10805829785)) (node (lf 11142112670088899674150) (lf 1630362445917274154) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051498) (lf 3547567) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10330428900450345598984) (lf 14832771277) (lf 102266795671606) (lf 10330428900450345598984)) (node (lf 10847144907794660253702) (lf 120410617757850) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 32439284441139) (lf 2007157) (lf 32439284441139) (lf 32439284441139)) (node (lf 12685107373) (lf 3318163) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 73735) (lf 4228341815) (lf 3514795) (lf 73735)) (node (lf 7969822190145161576596) (lf 5436465227) (lf 1490998) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 6241869853) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945179827) (lf 25233883240) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 5301854225) (lf 1745097) (lf 3187075) (lf 5301854225)) (node (lf 12550660251) (lf 1728595) (lf 12550660251) (lf 12550660251)) (node (lf 1400875) (lf 6376087583) (lf 1400875) (lf 1400875)) (node (lf 16443187381) (lf 3514795) (lf 16443187381) (lf 16443187381))) (node (node (lf 1466519) (lf 14027399367) (lf 102264245534736) (lf 1466519)) (node (lf 10738720922) (lf 16443449557) (lf 10738720922) (lf 10738720922)) (node (lf 11879686315) (lf 1612345848116297766) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 3522863) (lf 1515577) (lf 1515577))) (node (node (lf 14429659287) (lf 129207314784459) (lf 1277980) (lf 14429659287)) (node (lf 10805780625) (lf 119311374647496) (lf 10805780625) (lf 10805780625)) (node (lf 11745444006) (lf 130307900154029) (lf 11745444006) (lf 11745444006)) (node (lf 103366643826858) (lf 3342663) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 110511187435657) (lf 4228309023) (lf 3424615) (lf 110511187435657)) (node (lf 50029859676187) (lf 114363102478534) (lf 133053390143546) (lf 50029859676187)) (node (lf 1384489) (lf 761885) (lf 1384489) (lf 1384489)) (node (lf 12550856883) (lf 208914994659388) (lf 12550856883) (lf 12550856883))) (node (node (lf 3154370567) (lf 56630687899719) (lf 3416479) (lf 3154370567)) (node (lf 6936696433977169445004) (lf 133605361361107) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 1585318752055590944) (lf 58827831894059) (lf 58827831894059)) (node (lf 1499191) (lf 3490073) (lf 1499191) (lf 1499191))) (node (node (lf 1728691) (lf 14564335817) (lf 1179664) (lf 1728691)) (node (lf 2214846493) (lf 1540282755446358086) (lf 2214846493) (lf 2214846493)) (node (lf 11879686285) (lf 127558852821158) (lf 11879686285) (lf 11879686285)) (node (lf 12416639157) (lf 3178809) (lf 12416639157) (lf 12416639157))) (node (node (lf 12282224791) (lf 128657491853515) (lf 113260301500446) (lf 12282224791)) (node (lf 1482925) (lf 12765570287955625000986) (lf 1482925) (lf 1482925)) (node (lf 11879702697) (lf 1666395641519816754) (lf 11879702697) (lf 11879702697)) (node (lf 1548349) (lf 3277139) (lf 1548349) (lf 1548349)))) (node (node (node (lf 352267) (lf 1548449) (lf 3285391) (lf 352267)) (node (lf 50029859659787) (lf 1712209) (lf 133054732320846) (lf 50029859659787)) (node (lf 12416524455) (lf 121510666338460) (lf 12416524455) (lf 12416524455)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805))) (node (node (lf 114910844559497) (lf 118211393167559) (lf 3408255) (lf 114910844559497)) (node (lf 8117414155484147122316) (lf 16309215443) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 194620672491619) (lf 129204361732267) (lf 129204361732267)) (node (lf 11437260579116744491030) (lf 3490079) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 1237015) (lf 14564270217) (lf 113259898847256) (lf 1237015)) (node (lf 2214830097) (lf 119311441748167) (lf 2214830097) (lf 2214830097)) (node (lf 15906218125) (lf 1908841) (lf 15906218125) (lf 15906218125)) (node (lf 12416524441) (lf 3506491) (lf 12416524441) (lf 12416524441))) (node (node (lf 963870386419859607) (lf 14832738507) (lf 1294366) (lf 963870386419859607)) (node (lf 30239724199943) (lf 120960977617098) (lf 30239724199943) (lf 30239724199943)) (node (lf 11879653521) (lf 134156727894194) (lf 11879653521) (lf 11879653521)) (node (lf 4094124077) (lf 3359067) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 112711552966797) (lf 103366442483872) (lf 3252619) (lf 112711552966797)) (node (lf 120407194837147) (lf 114912858284177) (lf 1884262) (lf 120407194837147)) (node (lf 11879653513) (lf 778327) (lf 11879653513) (lf 11879653513)) (node (lf 12416622771) (lf 3293443) (lf 12416622771) (lf 12416622771))) (node (node (lf 1269909) (lf 126457663258823) (lf 3539327) (lf 1269909)) (node (lf 2214846487) (lf 14564368595) (lf 2214846487) (lf 2214846487)) (node (lf 128654538801323) (lf 15705358563) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352135846) (lf 3309861) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 30238650327047) (lf 12175256455500821782538) (lf 1245208) (lf 30238650327047)) (node (lf 10805829777) (lf 118761685827734) (lf 10805829777) (lf 10805829777)) (node (lf 97318524510375) (lf 1630361895557480490) (lf 97318524510375) (lf 97318524510375)) (node (lf 11584834534455804051482) (lf 3178821) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 119309428007063) (lf 14027432077) (lf 113261912113206) (lf 119309428007063)) (node (lf 10847144912192706764806) (lf 1810525) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 63225878470707) (lf 958579) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107357) (lf 3375457) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 188423) (lf 4228341807) (lf 3539297) (lf 188423)) (node (lf 7969822190145161560200) (lf 5436465223) (lf 113262180548666) (lf 7969822190145161560200)) (node (lf 100067236446375) (lf 6241869853) (lf 100067236446375) (lf 100067236446375)) (node (lf 12550840499) (lf 25233883192) (lf 12550840499) (lf 12550840499))) (node (node (lf 5301985297) (lf 1745101) (lf 3219847) (lf 5301985297)) (node (lf 14698143899) (lf 63228026216531) (lf 14698143899) (lf 14698143899)) (node (lf 32438747504683) (lf 6376054815) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443220149) (lf 3547567) (lf 16443220149) (lf 16443220149))) (node (node (lf 1728663) (lf 14564270279) (lf 113259361976336) (lf 1728663)) (node (lf 10738720918) (lf 16443482325) (lf 10738720918) (lf 10738720918)) (node (lf 12684992683) (lf 1612345298024710182) (lf 12684992683) (lf 12684992683)) (node (lf 3825655849) (lf 3309875) (lf 3825655849) (lf 3825655849))) (node (node (lf 100615985504407) (lf 129207314800843) (lf 95668115193886) (lf 100615985504407)) (node (lf 160532187676712) (lf 119311240331416) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 15906472108) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 3244363) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 110512261243017) (lf 4228243487) (lf 3457383) (lf 110512261243017)) (node (lf 32437539397643) (lf 13960339658) (lf 119860592590926) (lf 32437539397643)) (node (lf 3825541159) (lf 121510733455517) (lf 3825541159) (lf 3825541159)) (node (lf 16308953267) (lf 778303) (lf 16308953267) (lf 16308953267))) (node (node (lf 5301854215) (lf 56630687948871) (lf 3506557) (lf 5301854215)) (node (lf 8117288054694580748428) (lf 14698586323) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58827831861259) (lf 193520355377184) (lf 58827831861259) (lf 58827831861259)) (node (lf 11437260579666835947558) (lf 3244315) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 945853788618670228) (lf 15638077641) (lf 85772107743256) (lf 945853788618670228)) (node (lf 2214846489) (lf 1540282755446358038) (lf 2214846489) (lf 2214846489)) (node (lf 15906250925) (lf 1044962122311188646) (lf 15906250925) (lf 15906250925)) (node (lf 12416639145) (lf 3277113) (lf 12416639145) (lf 12416639145))) (node (node (lf 14429708439) (lf 1679437) (lf 117658348077086) (lf 14429708439)) (node (lf 12081004712) (lf 12765570287955624935450) (lf 12081004712) (lf 12081004712)) (node (lf 97318524493969) (lf 1666395641519685682) (lf 97318524493969) (lf 97318524493969)) (node (lf 33539064504349) (lf 3359063) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 614411) (lf 1515697) (lf 3482023) (lf 614411)) (node (lf 50031738740763) (lf 5436465225) (lf 1753174) (lf 50031738740763)) (node (lf 11342766217) (lf 121510666272924) (lf 11342766217) (lf 11342766217)) (node (lf 3825639475) (lf 3195139) (lf 3825639475) (lf 3825639475))) (node (node (lf 936845490254913676) (lf 127007486189767) (lf 3441023) (lf 936845490254913676)) (node (lf 8117414157133615890572) (lf 16309248211) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 194621209362531) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107957927) (lf 3522847) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 30238650343447) (lf 15638012041) (lf 117657945423896) (lf 30238650343447)) (node (lf 2214797329) (lf 118761685926086) (lf 2214797329) (lf 2214797329)) (node (lf 1433647) (lf 15638003880) (lf 1433647) (lf 1433647)) (node (lf 833265998702641304) (lf 3522875) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 1253401) (lf 15906480331) (lf 102266258800686) (lf 1253401)) (node (lf 56628540203047) (lf 120960977617050) (lf 56628540203047) (lf 56628540203047)) (node (lf 797232803100295312) (lf 134156727763122) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 4094124061) (lf 3391835) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 112161729937549) (lf 630857) (lf 3375481) (lf 112161729937549)) (node (lf 12550643867) (lf 114912791199888) (lf 1917034) (lf 12550643867)) (node (lf 12416524425) (lf 778271) (lf 12416524425) (lf 12416524425)) (node (lf 12685058227) (lf 3326211) (lf 12685058227) (lf 12685058227))) (node (node (lf 1466517) (lf 126458200129735) (lf 83572547584016) (lf 1466517)) (node (lf 2080595991) (lf 14832804051) (lf 2080595991) (lf 2080595991)) (node (lf 128655344107691) (lf 16242229475) (lf 128655344107691) (lf 128655344107691)) (node (lf 101167352135830) (lf 3162407) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 47832447049751) (lf 12175328513094859710474) (lf 86871887822876) (lf 47832447049751)) (node (lf 88521223381137) (lf 118211594469526) (lf 88521223381137) (lf 88521223381137)) (node (lf 96768768688294) (lf 129758144512202) (lf 96768768688294) (lf 96768768688294)) (node (lf 11584834534455803985946) (lf 3293509) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 119309428007049) (lf 15906611405) (lf 117659958689846) (lf 119309428007049)) (node (lf 100617059377319) (lf 6241869909) (lf 100617059377319) (lf 100617059377319)) (node (lf 1378164162030895155) (lf 134706483601589) (lf 1378164162030895155) (lf 1378164162030895155)) (node (lf 12685058205) (lf 3408225) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 319495) (lf 4228341791) (lf 3342691) (lf 319495)) (node (lf 1269787) (lf 12322848423588720623686) (lf 119859250413626) (lf 1269787)) (node (lf 126455515512999) (lf 761941) (lf 126455515512999) (lf 126455515512999)) (node (lf 133603213615283) (lf 25233784888) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 3154370571) (lf 14228750536) (lf 3375485) (lf 3154370571)) (node (lf 120409073901723) (lf 1522266157846528083) (lf 120409073901723) (lf 120409073901723)) (node (lf 58827831877675) (lf 193520355475536) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443154581) (lf 3383707) (lf 16443154581) (lf 16443154581))) (node (node (lf 1466523) (lf 15638012103) (lf 119856431841296) (lf 1466523)) (node (lf 10671571094) (lf 14832803989) (lf 10671571094) (lf 10671571094)) (node (lf 15906218155) (lf 127008828350631) (lf 15906218155) (lf 15906218155)) (node (lf 3825655833) (lf 3424567) (lf 3825655833) (lf 3825655833))) (node (node (lf 118208171548823) (lf 119860593524939) (lf 100066161770526) (lf 118208171548823)) (node (lf 1417385) (lf 1794139) (lf 1417385) (lf 1417385)) (node (lf 11879702701) (lf 1990771) (lf 11879702701) (lf 11879702701)) (node (lf 103366643761306) (lf 3342667) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 109962438246537) (lf 1548473) (lf 3391851) (lf 109962438246537)) (node (lf 50031738724379) (lf 13960339654) (lf 126457662455886) (lf 50031738724379)) (node (lf 7046897705) (lf 121510733389981) (lf 7046897705) (lf 7046897705)) (node (lf 16308986035) (lf 25636356158) (lf 16308986035) (lf 16308986035))) (node (node (lf 5301985311) (lf 12027664488512367419398) (lf 3359103) (lf 5301985311)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 10994736874783114616842) (lf 1859683) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11437260579666835947542) (lf 3359007) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 10537345173) (lf 14027399305) (lf 86871619387416) (lf 10537345173)) (node (lf 2214846481) (lf 1540282755446259734) (lf 2214846481) (lf 2214846481)) (node (lf 12684992653) (lf 127558852591782) (lf 12684992653) (lf 12684992653)) (node (lf 12416639129) (lf 3309881) (lf 12416639129) (lf 12416639129))) (node (node (lf 14429905047) (lf 6241787981) (lf 119857371365406) (lf 14429905047)) (node (lf 1368103) (lf 12765570287405265141786) (lf 1368103) (lf 1368103)) (node (lf 11879702673) (lf 1666395090623021106) (lf 11879702673) (lf 11879702673)) (node (lf 4094124085) (lf 3424599) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 95118293082253) (lf 1515681) (lf 3391859) (lf 95118293082253)) (node (lf 10404369013426366930954) (lf 5436465169) (lf 126458467762266) (lf 10404369013426366930954)) (node (lf 15637749927) (lf 121510263619740) (lf 15637749927) (lf 15637749927)) (node (lf 4094107701) (lf 3227907) (lf 4094107701) (lf 4094107701))) (node (node (lf 7674638256168252833928) (lf 127008023060679) (lf 3473791) (lf 7674638256168252833928)) (node (lf 1302559) (lf 7852433491) (lf 1302559) (lf 1302559)) (node (lf 129205167055019) (lf 194621209395299) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107859607) (lf 3178789) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 47830836387863) (lf 1663051) (lf 119856968712216) (lf 47830836387863)) (node (lf 10805829789) (lf 972895731106496662) (lf 10805829789) (lf 10805829789)) (node (lf 3154468903) (lf 1925227) (lf 3154468903) (lf 3154468903)) (node (lf 1531963) (lf 3350935) (lf 1531963) (lf 1531963))) (node (node (lf 10330428900450345598996) (lf 13758980237) (lf 1425454) (lf 10330428900450345598996)) (node (lf 56628540137479) (lf 120960977551514) (lf 56628540137479) (lf 56628540137479)) (node (lf 1466419) (lf 133605831098546) (lf 1466419) (lf 1466419)) (node (lf 12685107381) (lf 3490139) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 2080514055) (lf 178126521466952) (lf 3424633) (lf 2080514055)) (node (lf 14698127515) (lf 114912791167120) (lf 1982578) (lf 14698127515)) (node (lf 15637881001) (lf 6376087639) (lf 15637881001) (lf 15637881001)) (node (lf 16443154611) (lf 3449251) (lf 16443154611) (lf 16443154611))) (node (node (lf 1728661) (lf 7047028807) (lf 85771570872336) (lf 1728661)) (node (lf 86441664369572614550798358) (lf 16443416787) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094009387) (lf 16242262243) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 3211559) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10671562903) (lf 120410416455883) (lf 102265050841116) (lf 10671562903)) (node (lf 10805813401) (lf 119311441764505) (lf 10805813401) (lf 10805813401)) (node (lf 11812593834) (lf 129758144512170) (lf 11812593834) (lf 11812593834)) (node (lf 11584834533905444192282) (lf 3342661) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 6789122479188201341064) (lf 15906480269) (lf 119858981978166) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 6241869901) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816619602099) (lf 16443654356) (lf 102816619602099) (lf 102816619602099)) (node (lf 12684992669) (lf 3440993) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 65536 in
private def p2573322 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa32250c24b044d 0x90c14644a38526 0x10c420444a58522 0xebe21883ae8813) (w 0xb92253c2990519 0xce41a444a98496 0x12b617082268957 0x107e20f842107fd)) (q (w 0xe3a257c3af07f5 0x10ba1d3c3a7085e 0x10be1c783fb0862 0xe9c20e44b1865a) (w 0xe8420644b3870a 0xbca206c3450743 0x45c1aa44b584ca 0xa3c13884a0896f))) (q (q (w 0xa6414d82268973 0x1840c681bc8533 0xed61d283b48977 0xa3a25ec0f502b1) (w 0xc0c23144bf8526 0x26406144c18932 0x131621c838e8987 0xa3a263c3b30746)) (q (w 0x10406144c98452 0xa6c14744cb818a 0x133e05282f4899b 0xe0225cc4b90521) (w 0x85c06241a38346 0x10a421583fc89a3 0x19e03380c487fb 0xf1a200c4030801)))) (q (q (q (w 0x10c41f9439f873e 0x10ac1e843c787f6 0xe3a1d8c3b107e7 0xb7c2564435886a) (w 0x134e06c80c2895b 0xfb21f7c42107dd 0xe941e143ed8862 0x135608181c08787)) (q (w 0x10a226bc3ed07f5 0xe8c1d944d98856 0xece1ed821e8747 0x31226dc0a7018d) (w 0x29406044dd80e2 0x1386081816089bf 0xfa2271c31b0655 0x10ac1fa43e98862))) (q (q (w 0x8ce119828e87eb 0x10c6232820708e9 0x10c4106820508d1 0x3f40b581608863) (w 0x10e6201843888cb 0x18423ac18b0379 0x39c07581d489cb 0x756210841881d7)) (q (w 0x106623f80f5092d 0xe421c3c41d070d 0x41db84e78846 0x10ac20b44e981ca) (w 0x13ae129800e882f 0xe461c983910001 0x30a1c9c2430479 0xdec1b644ed81ae))))) (q (q (q (q (w 0xe4e1c9828c89df 0x50c09e44f18522 0xe961d283d4827b 0x31a1eac06d018d) (w 0x3d41a244f380a6 0x13de132829089eb 0x13e6077812302c5 0xbe227dc045018d)) (q (w 0xb5a27ec0a90562 0xbd216bc4ad00c6 0x105420844ff8152 0x5140a4815e8823) (w 0x1056088815e8293 0x762207c42b081d 0x99417c4501874a 0x102e210840a8a07))) (q (q (w 0x31a210c2c1044d 0x94c1134505814a 0x44c08345078586 0xf6a089c1c1037a) (w 0xf6e10f800109ce 0xe02273c17909d1 0x89418a4509834a 0xabc16c43138626)) (q (w 0x142e1628370862b 0xa22155c2ab05ea 0x91416c450d84ca 0x12bc194450f85ba) (w 0xbe413982f48a23 0xc9402b80be8a27 0x145e1a3833c8a2b 0x12ca0c0c1810379)))) (q (q (q (w 0x10bc194451986f6 0x25410380be8a37 0x81c04480be8a3b 0x148611c82dc8a3f) (w 0x58a291c30105d9 0x10cc1c74415882a 0xbac1e383288a4b 0xe741eb83e68a4f)) (q (w 0x30a12ec00104ba 0x10e41f8409b8136 0x14721f3c2cf071e 0xc2c28d4439898e) (w 0x1476180851a898f 0xe3c214842b0865 0xf7e1ef821e8853 0xfc2219c437071d))) (q (q (w 0x82c1f343f18806 0xe9421d43e780ba 0x30a0efc38f03be 0xf641e444378192) (w 0xe3c0d7843b0793 0xa26149828887b3 0xb52294c3c90365 0x67c1c0452b8476)) (q (w 0x6ea0cfc37106ee 0xf1c195452d820e 0x14c602e80be8a5f 0xffe1ff83ef0599) (w 0x12de1a484b706a1 0xf461e8842b0a49 0x254176442b83ba 0xb3c26b83268a67)))))) (q (q (q (q (q (w 0x87e1ee821e89af 0xfda131c26305e5 0x1740d743dd8806 0x99e133835c87ef) (w 0x76a032c0650189 0x7ec0f243d187a2 0xb5611c82d48a6b 0x148a29bc2c50a11)) (q (w 0x82c29845238632 0x147618c851c8a63 0x149a26bc31b09ad 0xe6c00045278632) (w 0xe761ce80008737 0x21cac3950001 0xe640004397872e 0xe661db80e48003))) (q (q (w 0x3921dbc3b901c9 0x10ec1c740e58776 0xeae20183aa871f 0xe521dcc4230779) (w 0x106c1cb4395884a 0x62098000872f 0xe6a1dbc413076d 0xfe410f439b87f2)) (q (w 0xe761eb839c843f 0xf9a1ddc3250a61 0x11408943bd864a 0x7940a2813a87af) (w 0xf9e024814583d2 0xeea1e2c39b0789 0xaf428543f98116 0xdcc15f83768807)))) (q (q (q (w 0x63403581bc857f 0x21c15182f48827 0xe8c05f441b859a 0x51c1b24423898a) (w 0xd74212c361028f 0xfbc26482ce8877 0x10ee132843a8993 0xd721ebc04b07ad)) (q (w 0x141ce450b8672 0xbd200ac287002a 0xff41944287813e 0x91c1a545318716) (w 0xffc194424786a2 0x142c139826687ff 0x12417b42678672 0x14ee02381bc8a73))) (q (q (w 0xf9a165c22d0595 0x4d40f343e78096 0xc34113453d83f2 0x9f40a3430f861e) (w 0xcaa0a3c35d06c2 0xd8c09c453f885e 0x12821b1c35d06c2 0xbca250c2c104f2)) (q (w 0x11c0f342f38a72 0xa94165454183c6 0x150e13c82268597 0xa32179c14705e5) (w 0xaec25a454584ca 0x87610e82308a8f 0xbca118c0170155 0xc3c17b42f384ca))))) (q (q (q (q (w 0x151e16085468a93 0xe2a1fec3fd0715 0x107c194454b86f6 0x128e13284a2883f) (w 0xd3a139c2730841 0x11c17a434f86a6 0x98613084a686a7 0xb8a2a6c2b305b1)) (q (w 0x7a2112c221044a 0x99429c42e3831e 0xad41434539896a 0x12402085208a9f) (w 0xd2412884b68aa3 0x155615282cc8aa7 0x3022abc18f03c9 0xc2c298455980d6))) (q (q (w 0x9de13b801c8a63 0x5822adc13703d1 0xbc23d455d82de 0x1586048839c8abf) (w 0x158e0f3819d03d1 0xdc22b2c3030a4d 0xdc619c82c30576 0x58a269c0a509a5)) (q (w 0x58a084c4150212 0xff209ec161027a 0x9c413543fd86f6 0x7fc0fe80ec84e3) (w 0x2c401d80b48acf 0x142c19c84248077 0x109607f815c8163 0x142e0fc81f701d9)))) (q (q (q (w 0x2b4057814f0039 0x7440e980ec803b 0x15ae11a82268ad3 0xd422b6c0d308b9) (w 0x9e4150456f81de 0xb4e16984b88543 0x11ca25cc2c105e9 0x12e41134571863a)) (q (w 0x15ce03685048973 0xbe417b82bd0a85 0x90e148828d0486 0x9c61488271051d) (w 0x8ea15ec06d09bd 0x8ee16e82d9048a 0xabc1bb44df8562 0x15d609f84e88a87))) (q (q (w 0x6fa25cc5130971 0xb0c1c045778206 0xd4408b81048af3 0x1b406041178692) (w 0xd2611483448183 0x5621b6c41706d9 0x5ec0d6457b8786 0xb4e15d82d28afb)) (q (w 0x15c42b983190931 0x15ce0fa84628ae3 0x12e20a8c15106c9 0x8de16e82d9046e) (w 0x10ea25cc0a509f5 0x10c0dd436386c6 0xc6c24a443b837e 0x1141ba431b8ae2))))))) (q (q (q (q (q (q (w 0x5e40f781d889f7 0x11c06341ef8406 0xcc41b54571837a 0xd7c13a83608aff) (w 0x1244012844a84eb 0x94017844086c3 0x11ac0108444804b 0x1741664025804a)) (q (w 0x11ac0448460888b 0x2242314581890a 0x79a2c1c48908e6 0x54613a835f02a2) (w 0xbb2280c501071d 0x14be1c683030a5e 0x68a293c2a50a4d 0x31a2c2c373057e))) (q (q (w 0xa5c29745878146 0xe122c4c08f04b2 0x5240f34385883e 0xa5c24841e78262) (w 0x134603884d0883f 0x1c4081828d0475 0x80e101848280e3 0xcd2268c48909a2)) (q (w 0x2640604335880e 0x1636159823a8b17 0x9a2060c0a30181 0xf52134c2f90a26) (w 0xdec24943d58146 0x134410b80c08927 0x11cc10584828183 0x30a2c7c4cb09a3)))) (q (q (q (w 0x88414f45918146 0x2c040429d853a 0x164e180846e853f 0x94612882450955) (w 0x1036198840d0865 0x1922cac16702bd 0x4cc0af406581b2 0x88413584a48b2f)) (q (w 0xbb41e384e284d7 0xa4414782570526 0xbd426043c7863e 0x92400744e385f6) (w 0x5c40b980ec8b33 0xc8e19185328b37 0x1552192c3250889 0xc84165431f863e))) (q (q (w 0xc8606985888597 0x1ce06d80e300e5 0x3b2222c2fb05e9 0x23c2934533834a) (w 0x155613282428a4f 0xa5e21f829708c1 0x16260e681cb01d9 0xb2c1a28407066d)) (q (w 0xfa41f68409002a 0xe3419384d707f6 0xb2e0ce81bc802b 0x15621a2c38d0a61) (w 0x9ac11e40998132 0x524299438d84e2 0x1026181852687d3 0xd52060c0c10a75))))) (q (q (q (q (w 0x11ca123c34b048e 0x14ec2ac44d7840e 0x135c101852780d6 0x14c40db80c48a63) (w 0x6de26b820302c2 0x4cc24f85890825 0x125424c826b0812 0x31c06080a5047a)) (q (w 0x107c147815f00d6 0x40c14984630896 0x35c064820302c2 0xe4a11ec1b701b6) (w 0xc0c29783c704ae 0x30405284950932 0x30603580c7010e 0x1c424a822d0029))) (q (q (w 0xc0c29782a304ae 0x3bc190808f0aca 0x5610181030936 0x124400a85050931) (w 0x40c03580c1053a 0x35c231820302c2 0x6dc06480db0896 0x561038473047a)) (q (w 0x26a038c06b0189 0x5423b408f81ae 0x8640384015840a 0x5410181d70862) (w 0xd7c13a83648137 0x59c0b580ec8183 0x8160358570836f 0x81211ec25906b5)))) (q (q (q (w 0x5404d81b70396 0x5610384730406 0x6f204dc04103c9 0x5fc076406980d2) (w 0x80e1bd849e836f 0x108201ac2930069 0x81616c82dd048a 0x536060814d06bd)) (q (w 0x1112103c06f0379 0x10a42a5426b8546 0xff419442758636 0x4dc0b58424853b) (w 0x6be0bd81ae8643 0x1502119c233044d 0x3d423d43938262 0x15422a43c7891e))) (q (q (w 0xc6c28d43fd80ba 0x34c068843c8813 0x104e00a857c81a7 0xff4228805708f9) (w 0x1096010846e87fb 0x111a214c57b071d 0x81417a4425884a 0x10c615782058a26)) (q (w 0x11160ac80130ae9 0xf42228c1c30435 0x10c16c43d1802a 0x11f609b841488ab) (w 0x6f2247c14d02bd 0x13ea26bc18d09f6 0x9fc1b244fb8086 0x4340cc80e484ff)))))) (q (q (q (q (q (w 0xb0e161837e8333 0x2bc05580190621 0x14be106847286ff 0x57202fc05f0189) (w 0x1152062c1e3036a 0xc6c1d341b58096 0x87e183821e88ab 0xf7a247c137091d)) (q (w 0x87a183c309060e 0x1c07d421f8612 0x7ac10d40fb82b2 0xc26048839082b3) (w 0xe421efc0ff02c1 0x1004194453180b6 0x22418581db07a6 0xc7618e801503ea))) (q (q (w 0xe621e9c14b0155 0xa8414641f183e2 0x3c40d642a1894a 0x2f40d941ad838a) (w 0x3c41848398817b 0x7bc05e81f301e6 0xe941e481df03b2 0x14020f7c015071e)) (q (w 0xe6a184c0150256 0x11b2252c02b004e 0x1294072450187fa 0x129612c832281cb) (w 0xcc4292840f06b5 0x14ce00a83a6881f 0x5f2127c24f0101 0xeb404b417d878a)))) (q (q (q (w 0x5a40af4097872e 0xeb6010844a82d3 0x112a0f0c1e102bd 0x157c23343c5883e) (w 0x14ee0178490883f 0xb241fe8059089d 0xfe418185108ab3 0x1446017847287f3)) (q (w 0x12622afc301088d 0x157a045c4630116 0xbc234455f8042 0x40421d4469890a) (w 0xf460bd83d08203 0x10fa0c3c18703c9 0x12422b2c0cb019e 0x33c22145118a22))) (q (q (w 0x1224095849c8887 0x15942b684408ae3 0xfe606583f88acb 0x11322b6c3ad08e5) (w 0x11722bac0cd0196 0x15d62ba844f01a2 0x10fa2bdc22d0935 0x34e069844d01aa)) (q (w 0x123221fc30b08c5 0x354227444d805e 0x33421e40d5819e 0x118a220c0d50882) (w 0x86a2bec45b01a2 0x106a2cec0e102e2 0x15c21a842307de 0x132626484348837))))) (q (q (q (q (w 0x132207dc12501f5 0x1262264c4b10526 0x1604211459f8602 0x106a2c0c52f005e) (w 0x14bc066851b05f6 0x33428e844c8837 0x334297841b0992 0x10c0df441b80ae)) (q (w 0x1686083852d089b 0xb722cec1ff0b39 0x167c19445a3868e 0x106c03784948b4b) (w 0x16a62a982da8b4f 0xca2254c4a9051d 0x10be217855f8abe 0x16a22d5c519093d))) (q (q (w 0x11416a45a98472 0xd8a16ac2390aa6 0xaec254436384ca 0x14ec290823905b6) (w 0x169c20d849500ea 0x6fc10780ae80eb 0x44c0838047007a 0xbec21784c101c2)) (q (w 0x44a083c1550a36 0xbec08383d706a6 0x169c29780cd0a36 0x169203ac15500ea) (w 0x6f402383d705ea 0x146c20082fb00de 0x3342978495098a 0x1d40e681010836)))) (q (q (q (w 0x4e4060407582aa 0x7ec070821a820f 0x4e61d383868227 0x11ca15dc0e1015d) (w 0x7f42ba407580ea 0x1d422d435381da 0x122418e8462870f 0x14bc26485808837)) (q (w 0xd601a84b0885f 0xe1a254c2010435 0x14342af44bb8976 0x12c41fd8293078a) (w 0x10ec0a68517074e 0x50e0aa81750286 0x21c03f80530845 0x13c05a80af0062))) (q (q (w 0x86c0a1851b05f6 0x4042b380df0202 0x14bc03a84bb08b6 0xee407d83b68287) (w 0x43c0e483cb079a 0x12242d582030706 0xe9c20e838f0786 0x186030818081f7)) (q (w 0x59407dc19301f5 0x116c06f85670436 0x6ac29780750682 0x167407684bb0202) (w 0x50c06781010896 0x1d40d580fa8287 0x404076852f0682 0x38c10d817102ca)))))))) (q (q (q (q (q (q (q (w 0x12ec03a845b075a 0x5d6065846281f7 0x1a4029842f0929 0xd20c0c19d0596) (w 0x14bc0c08201029e 0x5d410883ad01c6 0xd603a845b01f6 0x15c421440fb8286)) (q (w 0x91c077821b02ca 0x159c06f8101067e 0x1d425d845b0202 0xd601a80fb0a5e) (w 0x3a407381730951 0xcf42ce810681f7 0x40407d85a08203 0x5541c380e30976))) (q (q (w 0x3b2080c3ad006a 0x80c2bf41078306 0x126c0a1c49f093a 0x6060aa85a0829f) (w 0x87c0ca83cf0391 0x127c2d581430a96 0x14c24a82cf0456 0x109c0d581bd00d2)) (q (w 0x149420b84c507e2 0x13c03f4183874e 0x7ac24d81830372 0x10ec08a81110436) (w 0x14bc06f81810216 0xe1c01a810100ea 0x105c0a1410b8976 0x5dc088c49b0a4a)))) (q (q (q (w 0xeb407180fb0a5a 0x5541c384bb0216 0x11cc01a81010a5e 0x18603080ec806b) (w 0x1d401a81cf08b5 0x1d621f851a806b 0xd41c381cf09c9 0x7ec06f821a806b)) (q (w 0x406185829681f7 0x42e149828f0789 0x262069c0d300e9 0x266069803501ae) (w 0x264069c0150911 0xd406d85268133 0x19601a80650132 0x19603281cf0131))) (q (q (w 0xd403280db00e1 0x1c60a9827e80cb 0x76a04cc1ab0ab1 0x540ee4153802a) (w 0x60e00a81d88303 0xfe204dc0430135 0x540ef419d8632 0x73e065831c8393)) (q (w 0x2f20ecc0150855 0x36403340bd841a 0x6be00a81ae83b7 0xfda0d6c2090359) (w 0x1ac01a41dd8416 0x1940518035018e 0x15c28f4035806a 0x1962cf851a80af))))) (q (q (q (q (w 0x77e06483c50961 0x116c2c1851508e5 0x5426283a3092a 0xdec1a242018912) (w 0x54285848b08be 0x15c231420383d6 0x80202bc45b08e6 0x13240ef42018a16)) (q (w 0x125402b84888417 0x8fc1f1822e80af 0x8c00f85610686 0x112c2448331081a) (w 0x102c24f849d0936 0x16a200fc423086a 0x2240a9420d85aa 0x3f40dd408983ea))) (q (q (w 0x7ac091818283eb 0xd601a84768307 0x11d210fc18b040d 0x84c10b822b8136) (w 0x7d213fc591042f 0x159404d82010316 0x7d601a827f09ca 0x584100c0fd0a15)) (q (w 0x7d40b7821b02de 0x7d623a8035042e 0x6dc0dd815b03c5 0x7ec10d816702d6) (w 0x7d601a821703ea 0x31410bc13101d9 0x72c10a81cd041e 0x87c01a81f5018b)))) (q (q (q (w 0x10f20e6c035018a 0x44206ac0cd01aa 0x56c060811181a6 0x73401a8167037e) (w 0x7d60bb8043067a 0x8a4067810b0961 0x13141f882cf0896 0x87c0358472843f)) (q (w 0x7d40de805301a6 0x73401a816f092a 0x5340ad844c83eb 0x44619e81770222) (w 0x56c06080d3003d 0x14c23980d501de 0x4440de80690376 0xcf40fa82c909ba))) (q (q (w 0x5bc0b38219039a 0x59c083401f806a 0x104057406982d6 0xc9c17d806b0aca) (w 0xdd408581a70962 0xb3416782a30452 0x14c26283f10802 0x6f40b7821901a6)) (q (w 0x73400f806901da 0x125401a816b02ce 0x30403482068183 0x50a00fc035003e) (w 0x77c032849b05e6 0x149420b833d0192 0x7c10d817701a6 0x106c2394065839a)))))) (q (q (q (q (q (w 0x5dc03280e101b6 0x73400f821b0192 0x34c064820a80cb 0x7c10d8207092a) (w 0x1a60de8053039a 0xed402b40c180ca 0x1042718329080a 0x38c1038057808a)) (q (w 0x6f406080e101b6 0x86c06481cd00ca 0x1a40c68065803e 0x6f4071805680d3) (w 0x1a407080db031a 0x7c10d80c900ca 0x1940c68207039a 0x15e2b38202803f))) (q (q (w 0x119402b856700e9 0x135a02bc035003e 0x15c0b080fd07d2 0x15e01a801f0422) (w 0x118a030c06106a5 0x11cc065806103fe 0x15c00f82130a4e 0x15da00fc03508ca)) (q (w 0xd408181bb0086 0x734069401f803e 0x15e00f81c30b56 0x16142c485970675) (w 0x85401a8057031a 0x85401a84e1003e 0x6e40b1401f803e 0x15e14d828a806b)))) (q (q (q (w 0xbdc15182fb07fd 0x37403f406185f2 0x3740554065809e 0x20c275807e80d3) (w 0x30612b828880eb 0x34e023804906ed 0x85a06ac4030621 0x41e0b081630232)) (q (w 0x1212088c06f09bd 0x46623584610112 0x153204cc0990a01 0x10c063414380da) (w 0xc6c04a82ea829b 0x1264252847282b7 0x884111831082c7 0xce413e80d482cf))) (q (q (w 0xa0c19140d584ce 0x50c0b1849c831b 0x5429283f50922 0x13b20a1c2fb0636) (w 0x14ac15182eb010e 0xc6c00a852507ea 0x14ac151815b08e6 0xfd40b3831305f6)) (q (w 0x540a180d50a4a 0x11ca06ac4990636 0x14941fa8491031a 0x542628401064e) (w 0xb940ed84990636 0x35416082fb02ce 0x13c031808081ab 0x56e18d853e8287))))) (q (q (q (q (w 0x155a0b1c16d07bd 0x3ea0b6c1fb013a 0x35424440fb83a6 0x120a06ac31302da) (w 0xe120b6c49b01ea 0xc6c05f418d8636 0x69e18d832c817f 0xbb20dcc31b0651)) (q (w 0xc6c17441cd8636 0x77e18d832a83b7 0xb3a0fac31b064d 0xc6c16842038636) (w 0x82e18d82cc840f 0x1462108c31b05dd 0xc6c28f42158636 0x87e18d83d8842f))) (q (q (w 0xe3a110c31b0965 0xc6c21a42678636 0x9fe18d852484fb 0x10ca144c31b0989) (w 0xc6c0e4428b8636 0xa5e18d84228393 0x12c214dc31b0a65 0xc6c18442c98636)) (q (w 0x7be18d81ee8597 0x762166c31b081d 0xc6c1e841d98636 0x4e618d8138859f) (w 0x7a168c31b098d 0xc6c14e401f8636 0xb5618d8438853b 0x80a030c31b00c1)))) (q (q (q (w 0x26423342e587e2 0xa34012409987fa 0xae615c83da804b 0xba6144840103e9) (w 0x128401b42eb8526 0x4ac0e440378102 0x92c122850c85db 0x77e25f81de8497)) (q (w 0x5a2177c1d504f9 0x17414b41338266 0xc261b6827e82d3 0x1652188c3010371) (w 0x104414543138262 0xa3c12f856a8633 0x78a18dc299051a 0xb94144431d8276))) (q (q (w 0x9ca191c22d05cb 0x916146828f048a 0x6f2146c3310935 0x3f40db80ed0342) (w 0xe4c07641498292 0x52407e822b0396 0x41a0a4c1bf01fb 0x7040a4817f01fa)) (q (w 0x3140dd40fd81fa 0x41e07e80350402 0x3f4083803503c5 0x7dc23280ec806b) (w 0x31411580350262 0x3161f88288806b 0x122207ec31906b5 0x99a083c499012a))))))) (q (q (q (q (q (q (w 0xdec1b541498a52 0x6860bd81c882ff 0xa7a0dbc3b10111 0x94c21040dd81ba) (w 0x31a0ddc07f0106 0x6320dec0a30136 0x33422c418d85f6 0x9ac10541bf88e2)) (q (w 0x70613e83ef0812 0x72e13e81d5029d 0x26a0f1c0590405 0x161c0d5858f0426) (w 0x26e23980150912 0x26c100c01f0905 0x2dc00f84d08137 0x6dc10b409b8136))) (q (q (w 0xabc2d1833a836f 0x74c10d420b8a86 0x12f2071c0e302e6 0x5416a42138412) (w 0x8ae1dd8494802b 0x94e0f2853705e9 0x9ae18580d10539 0x84610883690479)) (q (w 0x40616481010811 0x11fa11ec51d08dd 0x102214ec45700aa 0xa7e2378457019a) (w 0xb56159818f06ed 0x50a185c06300c9 0x18c0264143895a 0xc9e2bd84908633)))) (q (q (q (w 0x6e40d38295060d 0xca609581d8860f 0x436087810d0685 0xb62087c33901a5) (w 0x84a154c2a905be 0x92c11342138256 0x90415c42df8a8e 0x61e0fb81868483)) (q (w 0x9461b88251044d 0xa1a15cc30105d1 0xd72143c2ad061e 0x140a038c27700e2) (w 0x9d2195c0450082 0x314103432d83d6 0xad4155819e868b 0x47c123419f81a6))) (q (q (w 0x4841aa411f8696 0x26c164412184aa 0x36e06d80c284ab 0xb22155c0a10a69) (w 0x8b41014285850a 0xd2e0e381b0845b 0xbf617e82ff0765 0x7ba119c2990465)) (q (w 0x150c24f42998256 0xa96152849485ff 0x127a1a9c377093d 0x163424f42e385c6) (w 0xafc284855686ab 0xafe0c780d306e6 0x6840bd81570291 0xabc24f42098412))))) (q (q (q (q (w 0x6260c4849e855f 0x127a1adc37d093d 0xdd424f435d86e6 0xce619c849e86d3) (w 0xcfa0c7c18f093d 0xad424f433f86ce 0xace159849e856b 0xcf20c8c3670321)) (q (w 0x12ac24f433d86ce 0xdc62a7849e86db 0x127a058c0b1093d 0x161424f43738aae) (w 0xc5618a849e86eb 0x127a1bbc431093d 0xd9c0a7437b89f6 0x34e069849e829f))) (q (q (w 0x124a06ac0d5093d 0xd9c161437d86ce 0x82e105849e8587 0x127a0e5c3670395) (w 0x61c24f42d585aa 0x43e087849e830f 0x127a128c251093d 0x67c24f42a98552)) (q (w 0xafe15f849e833f 0x87a108c2590421 0x5ec176425982f6 0x34606882d085db) (w 0xc7a1b3c12301f9 0x2e410440c5818a 0x10c1bb43838176 0x1472069c2ff01a6)))) (q (q (q (w 0xf405743858136 0x71c10a438783ca 0x86610c8590871f 0x58407f850b0379) (w 0x11da0dec4770432 0x742b242198ada 0x33c223401d8192 0xe9e06f80ac8727)) (q (w 0x7c21d6c19b06e9 0x234165839103da 0x3c407982ed02f6 0x16602c834a811b) (w 0x9bc03b824100f1 0xc3c04f80ae80ef 0x3ce177836e81e3 0x11f40f3856301d9))) (q (q (w 0x144423b41ed826e 0x8e41de849483e3 0xc0c24c42398452 0x3040e642418812) (w 0xa429882fc8183 0x26c1648409052a 0x1504198836684df 0x7c214ac09b06e6)) (q (w 0xd8423b41f18ab6 0x118c0e784728593 0x2a404f848902f6 0x7c0e7c483014a) (w 0x12d413c854485db 0xc541aa833b05be 0x124023804105fe 0x9e40b4849484f3)))))) (q (q (q (q (q (w 0x120c0528473010e 0x5a604d82ed003e 0x118c13cc0cb08e5 0x27c052816905bf) (w 0x10426a81ce82d3 0x12420e7c169008e 0x8c176c4950aa2 0x11cc043829700ba)) (q (w 0x29404f82df02d2 0xbbe04d801f0906 0xbf6288855d08ed 0x17424a85510416) (w 0x11cc0208087052e 0x120c052809f05be 0x43c177844b003e 0x43e04d804702d2))) (q (q (w 0x11dc02e802f05d9 0x120c08781cf052e 0x5a42398087003e 0x26c052809f05be) (w 0xd601a8144821f 0x5a622d81c70319 0x5a40c6c0cd08e5 0x10c22d836906f2)) (q (w 0xbd41bb806d00c6 0xda20b4c2b5021e 0x37404280430346 0x376005804f01c2) (w 0x166c0768017006d 0x3840e881d300f6 0x68e2bc836880f7 0x7141c581f301c9)))) (q (q (q (w 0x11dc13f822109b2 0x6a410d837902de 0x10c0d1819303fa 0x2c06e807b0376) (w 0x26c07082fb009e 0x1740c681c080f7 0x70206ec09b08e6 0x116c03d844b019e)) (q (w 0x144c186830f01ba 0x122415a810f05ea 0x5a424a847300ba 0x12bc0dc407b8136) (w 0x1ec23182df042e 0xad408782f505f6 0x1254239805d0912 0xdec063407b82d2))) (q (q (w 0xbd42898317058a 0x1ec04782b5021e 0xda203dc01f0906 0x43c03d818f04a6) (w 0xa14172407b856a 0xb7c0db40e58136 0x8dc088416988c6 0x43c02182048223)) (q (w 0x3dc1cd41938096 0x1740ee81b30332 0x40c08f40f78136 0x37c0dd41038aee) (w 0x37624a80dd08b6 0x122406e816908e5 0x11cc02e82f50a26 0x31c24a801f0906))))) (q (q (q (q (w 0x5dc00f81910336 0x12c0878043007a 0x150206ec19300f6 0x47e04d813b065a) (w 0x126c03d833f048d 0x39c0fc8105052a 0x140c24e807b023e 0x5ac1ef4105821e)) (q (w 0x47c14a849a823f 0x5ac0f0849d04ae 0xbec082831301da 0xbe412b818b09fe) (w 0x43c28180dd030a 0x53428841058096 0x9a409b811f88ee 0x47a09dc10f0096))) (q (q (w 0xc8419e411f821e 0xd9409d811f06be 0x61403d853d01da 0x43c02582690a26) (w 0xb7a08fc0dd020a 0x43c121413b8556 0x12541518324829b 0x100409d81de82d3)) (q (w 0x8a4101413b85f6 0x1740b484ff0276 0x12540aa81bd08e6 0x51408f83f10906) (w 0x534132810f023e 0x53617882428277 0x62c01a4191821e 0x62e1878572806b)))) (q (q (q (w 0x62c11a82eb051d 0x122408782f505f6 0xe241ac418b8136 0x64418482f704ae) (w 0xa2c208818b0546 0x43c24e85710596 0x11dc03d848902f6 0x62e08785550136)) (q (w 0x3bc126834d0935 0xdbc0d9828f0662 0xd1420b839f0452 0xa8c02e827f04fa) (w 0x31c23982b1092a 0x155419f849d008a 0x64604d807b021e 0x40c24d833101e5))) (q (q (w 0x11415181910906 0x43c2aa833f093a 0xab412f822700f6 0x740d340f38136) (w 0xa3c1f6829307f6 0x126c18d823502d2 0x12240f48123059a 0x3cc00f848302f6)) (q (w 0xac412b825f044e 0x11cc025803f055a 0x12740a68045018e 0x26c03d810f0aaa) (w 0x76087814d05ee 0xf9a025c4b90432 0x3ce00e810f0aaa 0x12c156831b07ad))))))))) (q (q (q (q (q (q (q (q (w 0xa341b7404b803a 0x12c241817b0316 0xa8c24e827f082e 0x1ec0798489003a) (w 0x7608785550136 0x12e244829908e5 0x118c04684f30365 0x120c0bd804b011e)) (q (w 0x11dc13e839f003e 0x74281849d00f6 0x12e04d8489021e 0x14c09e80ef0291) (w 0x43c00e8503018e 0x1ec244817b0096 0x96403d408d8136 0x13c22d80550912))) (q (q (w 0x43c00e80dd009a 0x71c04d808d08e6 0x43c026804f08b6 0x116a047c0dd003a) (w 0x26c19640dd838e 0x52c0b7827681e7 0xbec07980ab0436 0x37406f82f905ea)) (q (w 0x74025807b0386 0x9640478039021e 0x122403d808f00a6 0x48c08440398136) (w 0x1740db408f8392 0xcfc047820d092a 0x12240bd81ab0a06 0xe416f858308c6)))) (q (q (q (w 0x43c00e808d08e6 0xe6100804b00f6 0x12e01c81050555 0x13fc0258513062d) (w 0x23601c810f003a 0x152a047c26b08b5 0xb3424d813b085a 0x140c01a807b093a)) (q (w 0xbe412b84ff05f6 0x7a409181eb003a 0xe4087810503ca 0x18c04740f38136) (w 0x234163804d01e6 0x118c08281e503d6 0x7427f807b0096 0x79200ec039021e))) (q (q (w 0x144201cc10f023e 0x1cc061404b803a 0x1ac03681550592 0x43c00e804b09b6) (w 0x11dc2ad82688097 0x12e087801d0096 0x136087801d03e1 0x112a01cc50b0071)) (q (w 0x1444011847702c6 0xc9c01c84730922 0xd4241805d040e 0x12541518473009a) (w 0xa241f8804b0562 0x12e404d810f003a 0x1272011c11f0096 0x60c10d40358662))))) (q (q (q (q (w 0xbf4225403982ba 0x6cc07780e5019e 0x74248827d073e 0x1ec011848902f6) (w 0x26c239849500ba 0x1bc088404b8402 0x12c158801d021e 0x1540e3821e803b)) (q (w 0x120c0bd847308b6 0x224231404d8136 0x5ec0268319009e 0x9fc1f9801d0906) (w 0x1ec0118489021e 0x12c158811f08e6 0x12e269801d8136 0x13600e806b0a09))) (q (q (w 0x134241804b01b9 0x12c27981ae8097 0x9f41cf8489021e 0x134241807b0046) (w 0x102200ec09b003a 0x36426540238136 0x13606b84c28097 0x15f4035c09b0481)) (q (w 0x74026806d88c6 0x162039c04b00df 0x68a03dc09b01ea 0x19404280450086) (w 0x3a406f804f0012 0xebc1fd8310810b 0x112c06780898776 0x20c1128506811b)))) (q (q (q (w 0xd6c1bf804100ca 0x159c07681890352 0x37c027808d010a 0x7424c819d08c6) (w 0x11cc24a801f0906 0x1041e9406580e6 0x16740ff80750436 0x37c027806501ce)) (q (w 0x7424c819d08c6 0x11cc24a801f0906 0xb141c0406580e6 0x2ac023804906d2) (w 0x33c2258017016a 0x7442b485670112 0x13c06f806503a6 0x7424c819d08c6))) (q (q (w 0x11cc24a801f0906 0x334044406580e6 0x126424a806508b6 0x120c0398473003a) (w 0xe1424c4065803e 0x129a046c01d0113 0x143c01d80d504e6 0x33c2258019003a)) (q (w 0xacc03182d9095a 0x118c066845b00ca 0x32403984730196 0x15a40424019811a) (w 0x118c00c81ff0ace 0x33c065845b0896 0x1cc239808d019a 0x19604d80be8033)))))) (q (q (q (q (q (w 0x6ca039c09b0361 0x26c10a40858136 0x2fe04d821e811f 0x99a06ec09b08a9) (w 0x26c13e40e58136 0x3ce04d828881cf 0xa5a081c09b0515 0x26c0ad41058136)) (q (w 0x44604d84448213 0xb3208fc09b04e9 0x26c09c413b8136 0x4f604d82d08273) (w 0xc8a0a4c09b05d1 0x26c07e414b8136 0x53604d81c081fb 0x72a080c09b0201))) (q (q (w 0x26c11e415b8136 0x58e04d829e82bb 0x3420b4c09b0571 0x26c1a240d18136) (w 0x62e04d838e8307 0x31202cc09b00b1 0x34422d409b8136 0x22e29a808a818b)) (q (w 0x63c020801d0032 0xdda020c3d508e6 0x21c04540a98152 0x104054818f0032) (w 0x22c06384728117 0x21c00c40418082 0xabc17a40198082 0x1e400180968083)))) (q (q (q (w 0x24c03b408b8022 0x1940dc81a70006 0xeac1d1840100f2 0x114a001c055019a) (w 0xce41ba4077838e 0x112c067847280f3 0x11c11880ec8127 0xf2407240978312)) (q (w 0x33605d831e8153 0x634064858b00d9 0x1b406482bc80db 0xe0c241406d831a) (w 0x3ac2ce418d803e 0x1b422d40eb803e 0x49409484e880db 0x49409484e68323))) (q (q (w 0x3941d2815303b2 0x64e1ca83e082a7 0xc2a0ccc20908d1 0x26036800903a6) (w 0xdc024807d05b1 0x3b400b803b00d2 0x86c0e88063009e 0x159c00480c900da)) (q (w 0x91406a40178012 0x2ac02381a90586 0xc401980f10076 0x18c18580830016) (w 0x1b407681d100a2 0x5c0b880090192 0x5e15183528017 0x118c00485670015))))) (q (q (q (q (w 0x1d2004c4730196 0x1440e880e900c6 0x242b2806d0192 0x5ac08a81608017) (w 0xc6064807500fe 0x1b2019c06300d9 0xc601980090062 0x12400d84ad05b1)) (q (w 0x83c05780b501da 0x324019803103a6 0x2c004856500da 0x1fc08d821a8063) (w 0x166416b403783a6 0xdc076801b0286 0x2bc05a80330092 0x242b2806d0192))) (q (q (w 0x9ec012401b8016 0x110c2c9402584ee 0x11c1b4811f059e 0x9405680870092) (w 0x74c04184ad0af2 0x11dc00f84830ace 0xcc0fd81eb0062 0x242b2801b03fe)) (q (w 0x2e064806d0016 0x152200dc09f0ac9 0x3400d83a704ee 0xcc107807500fe) (w 0x159403680c903fe 0x2ba006c00b0012 0x324005800d0036 0xb6a005c0090aca)))) (q (q (q (w 0xb8401980810492 0x159403680c9061e 0x7d2006c00b0012 0xfec15082fb078a) (w 0x74c041827301ba 0x1b40648167001e 0xcc006800b0012 0xb8413982a08037)) (q (w 0xcc00d800b0102 0x96064806d0012 0x34012808f01a9 0x6c03f800b0386) (w 0x13c03680c90066 0x19c004856500da 0xb72004c0c900da 0x532005c2db05a6))) (q (q (w 0xb42b0400d810e 0x960b084768037 0x11da018c17b0109 0x79c23b40338262) (w 0xee0f68476806f 0xc2023c2fb0045 0xe14243403180ba 0x14602e84828093)) (q (w 0x5e0c18177002d 0xcdc031c39d080d 0x42414181cc80cf 0x1b6137847880d3) (w 0x12da034c30100d1 0xf0203ac239099a 0x15a03ec12f0736 0x15bc0184057846a))))))) (q (q (q (q (q (q (w 0x36006810480ff 0x6c082408f80ba 0x6c02d839c8037 0x2be0478494815b) (w 0x3cc1ee809500d1 0x1164154823280d3 0x1204224805504c2 0x128c0d340b580a6)) (q (w 0x194043806081ab 0x125405d814a80c3 0x3040a440bb8012 0x3a60a382f68183) (w 0x37400d83fb060d 0x560248015091a 0xfec18380290159 0xe14246401b81ba))) (q (q (w 0x1b4242401b8036 0x7c00a801b090e 0x11ec0348478802b 0x5600f801508fe) (w 0xa4016839d060d 0x144a00dc0dd07f6 0xa8c16c84ad013e 0x12140bd811909de)) (q (w 0x3941d280e703aa 0xccc09480628053 0xdf414c81ef06d6 0xb607381d502f6) (w 0x15424a802908a5 0x5405b805300ba 0xb407c40298036 0x7140038395077e)))) (q (q (q (w 0x41405f80850022 0x5ec073839f0052 0x1e1a0801b090a 0x8c17d8371087d) (w 0x1e1008007002a 0x8e4147829304a9 0x6e2578060802b 0x1e1008015000d)) (q (w 0xa6077834f0271 0x4ac07e839d0669 0x99400d80d4805b 0x25c11a800e8037) (w 0x47403c820f06da 0x37c04080830242 0x894128400f809e 0x11402183528093))) (q (q (w 0x120c11c8350808b 0xcfc01880ef003e 0x2424a80e7073e 0x122400f80070906) (w 0x18604d8486809f 0x7c241823909ed 0xe7c03f404f809e 0x120c004849501ce)) (q (w 0x93a031c01f000e 0x140c2868441007e 0x27c11a824b00ae 0xcac13280c9061e) (w 0x15e197817e807f 0x754030817b00c6 0x120c02e80e70472 0x1c0048495003e))))) (q (q (q (q (w 0x2e40cc404f809e 0x7c241805d016e 0x13c0038009092a 0x5ac02b8246809f) (w 0x70c01880ef0072 0x2fc1cf81d5074a 0x3240bd80e701ca 0x125400f848300ba)) (q (w 0x11dc00384890012 0x88c143404f809e 0x5d400340578636 0x18402b809280c3) (w 0xa4202bc007016e 0xd0401682570472 0xe4a030c0270056 0x9b40584063812a))) (q (q (w 0xd5c291825704ba 0x120c030849c80d3 0x1b619c807480c3 0x1b40108069088d) (w 0x18405c802b004e 0x120c23b80f307ba 0xa040278007003e 0xd1c00b406180ae)) (q (w 0x3bc13880850452 0x39c1cf816f02c2 0x5a411c810a802f 0x1740678017088e) (w 0x2424a801f0906 0x15c0278061000e 0x86c0d2835c802f 0x3fc07683ad0312)))) (q (q (q (w 0xce40b781610266 0x1104007856480af 0xce4022804900ae 0x32405b8061002e) (w 0x14ec02780070012 0x3bc01c400f88ee 0xe7c05f80850386 0x5e07283a501ce)) (q (w 0x56201cc16f0125 0x48c03981810386 0x3240b0815f01de 0xe94073839f00ba) (w 0x120c004849501ca 0xe405c8045803e 0x12240078007016e 0x3e0e180be800f))) (q (q (w 0x7c241817b0531 0x106405e4039893a 0x125404782008093 0xcec23b803901a6) (w 0x1144039404f800e 0x15e10980f502ca 0x2e419481eb0936 0x3941e180e7073e)) (q (w 0x18600f84830192 0xb4101821d04b5 0xe5402b83e507c2 0xac01381eb072e) (w 0x17405c802f0652 0xf0c02780c90906 0x39c07283f1073e 0xb9c069849501e6)))))) (q (q (q (q (q (w 0x1274003833b003e 0xb604484770072 0x1254241805d00c1 0x7c23b802d0012) (w 0xa9a016c49d000e 0xe61b7836b056e 0x39c0ea817b029d 0x34c057404f800e)) (q (w 0x1c100833b009e 0xa3401c404f820e 0x684096800107d6 0x75417380d302f6) (w 0x125a000c49501ce 0x40444039870a 0x13c1dd810500b6 0x3cc1d1849d0676))) (q (q (w 0x126a000c0070402 0x95c09d404f800e 0xa8c07b82f9024e 0x5ec198836f06d6) (w 0x7c2418009092a 0x7540cf8091010e 0x127419d80e7073e 0x41c02780070002)) (q (w 0x68427c8030809f 0x112a018c0e7073e 0x116067804502de 0x60168001009e) (w 0x99424880ad060d 0x244043800101d2 0x1c14d83fb067a 0x7c2418107005b)))) (q (q (q (w 0x2bc0238040809f 0x120c0278087020e 0x4fc03e4047803e 0x1416781a10026) (w 0x55402381050906 0x1600f800106ae 0x8c17d84b50475 0x14424a4013855e)) (q (w 0x1408280530026 0x40238007003e 0xf1c04240058112 0x6b41cc4013805e) (w 0x4942988413032e 0xb3c0d083c7004e 0xd8c009802d005e 0xe7c23b8001003e))) (q (q (w 0x1c19e800501ce 0x254024401382f6 0x39c1cf8477003e 0x642016c17b000e) (w 0x55c2098197035a 0x41416781a100b6 0x11dc0bd8013005a 0x4e00280e7073e)) (q (w 0x21c01785550921 0x98c2568452805b 0xabc01182fb096a 0x14c02a8495062a) (w 0xb401781050776 0xd22016c0f30746 0x14ec05a800b01ea 0x16c013849500ce))))) (q (q (q (q (w 0x8408283bb00a6 0x7c009802d020e 0xe8c23b800106ae 0x14073840b01e6) (w 0x1242002c201000e 0xfc424d800b845a 0x2424a805d01e6 0x13c2009c01f0906)) (q (w 0x14004801304ca 0x12009c001000e 0x5bc03140218172 0x63423b8031002e) (w 0x125402e80c902f6 0x1400480130906 0x8a40604017803e 0xf7424b83bd0602))) (q (q (w 0x120c004849501e6 0x504088402d803e 0x19c086815309ce 0x3d4042807302f2) (w 0x14ec0158027005a 0x5c010804508ee 0x3941cf840b0786 0x1c000835701ce)) (q (w 0x120c004849500ba 0x60028013003e 0x17402d8193045d 0x1e0ca817c800b) (w 0x1ca000c0010911 0x3d40158085000e 0xed41e480650022 0x60008472800f)))) (q (q (q (w 0x22400080a50185 0x36406284628023 0x46008800101ae 0x1302009c13d08c5) (w 0x10040dc82550946 0x4dc23b401781e6 0xae0b584768043 0x11da016c0ff08ed)) (q (w 0x55408b4031882a 0x11e0aa8144808b 0x11da024c1550639 0x2424a404f891e) (w 0x4406484ca80a3 0x8a401440018002 0xa601f85388023 0x78a01ac0350935))) (q (q (w 0xf240e380590022 0x4607983f101ca 0x3b201fc1d70001 0xec00040318062) (w 0x15e0bb814e8077 0x202cc1850001 0x4d4000405b83ee 0x86010800080bb)) (q (w 0x2030c18f0001 0x29c00040638142 0x19e051800080cb 0x2034c1fb0001) (w 0x794000406d813a 0x1d60f4800080e7 0x2019c0330001 0x544000407985c6)))))))) (q (q (q (q (q (q (w 0xde01b800080fb 0x203fc5410001 0x3ec00040818226 0x11e02380008107) (w 0x2042c5350001 0xb5400040498092 0x2460c38000811f 0x2027c04f0001)) (q (w 0x158c0004093857e 0x25e1c38000812b 0x204dc3d50001 0x13f4000409d837a) (w 0x600c8000813f 0x1a00cc03f0115 0xdc0184007807e 0xcec0cf4031812a))) (q (q (w 0x1a4260854a806f 0xfe06e842703d6 0x39c0ea805700e5 0x7401f833d009e) (w 0x74047838c809f 0xc402780210676 0xac041846280af 0x6fc04c800a8107)) (q (w 0x3b2005c0510012 0x2c01980910106 0x3cc1f8808d04f2 0x13c03c8057009e) (w 0x120c000822a8017 0x841c6404f88e6 0x15e00e808d0012 0x1e6231806900fd)))) (q (q (q (w 0x15e02b808d04f2 0x12440ad82110931 0xf740058087093a 0x74081841101e6) (w 0x76010812300ae 0x7600e813d00f1 0x7407283b5009d 0x1242005c00b010e)) (q (w 0x2c24d84730176 0x532005c01f00ae 0x1254063805300ca 0x10dc005809b00ca) (w 0x76044800b00ca 0x120c0c5805f08b5 0x76005801d0192 0x74032803b006d))) (q (q (w 0x2c21b80890016 0x2e00f800b00ce 0x3b4016802b0049 0x2c019805b003b) (w 0x72010c07500e6 0x2c010803300b2 0x86087801d8062 0x1b4012c06b08c5)) (q (w 0xb7a010c021003a 0x7600e802100da 0x2e00e809d0015 0x762a583050849) (w 0x8619e82f3007d 0x95c0da82a503b5 0xbec0a382c102c6 0xcf407082bb06fe))))) (q (q (q (q (w 0x3b407180f307ba 0xae039803d00ba 0xac26085750371 0x3b407180f30802) (w 0xcf4179802100ba 0x1a400e84628043 0x760f580dd084e 0x95c0b680bd0399)) (q (w 0x51c0ae848302c6 0x2cc06480df05f6 0xe7c07983dd0156 0xae039817701ce) (w 0xcf401585650111 0x1c400e8073007a 0xcf402e82f30042 0x860bb815a803b))) (q (q (w 0x76005801d008e 0x118c23980cb0025 0x2c00e85108027 0x7419e807c803b) (w 0x7600e80750042 0x7402d805900e5 0x1611f8004803b 0x74288806d002d)) (q (w 0x43c01c40218016 0x13d400283428057 0x3d408183a1006a 0x21c0138105005e) (w 0x2c00e80210056 0x2a002c48308e6 0x11cc00280150a22 0xbc00540058906)))) (q (q (q (w 0x1600f80048043 0x12013c53b0015 0xa4002402b82ea 0xa419f80448053) (w 0x1a404b830f046a 0x324005802b00c6 0x9e013801f000a 0x9c00e806302e9)) (q (w 0x126200ec005003e 0x14407983f1019a 0x162398005003a 0x11a00ec0c90186) (w 0x402013c00b0086 0x19c00280db009a 0x99404f4029800a 0x9e01385048057))) (q (q (w 0x1402680170051 0x9200bc005004e 0x19c00b8005009a 0x14033801d000a) (w 0xbec0318040800b 0x761c2829c802f 0x24a012c0a900f5 0x62013c0050672)) (q (w 0xc082813d0752 0x1dc02a80dd01e6 0x7c20f802108a6 0x54001c4730016) (w 0x11b400b845c802b 0x57400880d10046 0x120c0028015089e 0x6c0014011803e)))))) (q (q (q (w 0x5600f8099092a 0x5e01c801d000d 0x14005802b01ca 0xe00f80110006) (w 0x2c07280070071 0x7c04c8011000a 0x32001c003002a 0x1406984950132)) (q (w 0x7c00880030676 0x1400580e5002e 0x11b2001c01f0022 0x113c23880250002) (w 0x44002800b0006 0x133a000c01f0906 0x8c17d84c10972 0x202000c001009a))) (q (q (w 0x6240768173001e 0x116a001c04902ee 0x2c01381bf004a 0x400f848300a2) (w 0x15d403480eb0006 0x120c002800b0882 0x7c00080090132 0x1b4042400180de)) (w 0x12c009800500c2 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573322 : (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) p2573322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h44 h48 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1551 u126 126),Z3762,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z613,Z1958,Z4044,Z613⟩,⟨Z952,(R u62 (R u48 Z2332 48) 62),Z952,Z952⟩,⟨(R u73 Z1264 73),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1735 98),Z3861,(R u7 Z308 7)⟩,⟨Z654,(R (R Z2063 u112 112) u120 120),Z654,Z654⟩,⟨(R u82 Z1012 82),(R u63 Z2396 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),Z3335,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u34 Z1812 34),Z3897,(R u73 (R u65 Z443 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2154 98),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2594,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3524,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z541 73),Z1881,Z3949,(R u73 Z541 73)⟩,⟨(R u96 Z817 96),Z2258,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1478,Z3644,Z1478,Z1478⟩⟩⟩,⟨⟨⟨Z184,(R u63 Z1571 63),Z3784,Z184⟩,⟨Z621,(R (R Z2005 u111 111) u119 119),(R (R Z4061 u56 56) u120 120),Z621⟩,⟨(R (R Z967 u67 67) u81 81),(R u62 (R u48 Z2343 48) 62),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),(R u62 Z3195 62),(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩,⟨⟨(R u7 Z315 7),Z1746,Z3874,(R u7 Z315 7)⟩,⟨(R u73 Z663 73),Z2093,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1037,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z1037,Z1037⟩,⟨Z1337,Z3432,Z1337,Z1337⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1829 98),Z3912,(R u73 (R u65 Z450 65) 73)⟩,⟨Z777,Z2170,Z777,Z777⟩,⟨(R u82 Z1113 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1415 u32 32),Z3579,(R Z1415 u32 32),(R Z1415 u32 32)⟩⟩,⟨⟨Z548,(R (R Z1901 u69 69) u97 97),Z3965,Z548⟩,⟨(R u82 Z907 82),(R Z2297 u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1211,Z2932,Z1211,Z1211⟩,⟨(R (R Z1499 u95 95) u125 125),Z3680,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u128 (R u96 Z1647 96) 128),Z3806,(R u7 (R u1 Z205 1) 7)⟩,⟨Z632,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z4110 u56 56) u120 120),Z632⟩,⟨(R u82 Z997 82),(R (R Z2376 u112 112) u126 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1283 u81 81),Z3317,(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨Z391,(R Z1769 u33 33),Z3881,Z391⟩,⟨Z721,(R u73 Z2103 73),Z721,Z721⟩,⟨Z1051,Z2499,Z1051,Z1051⟩,⟨(R Z1366 u59 59),Z3462,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z497,(R u98 Z1839 98),Z3923,Z497⟩,⟨(R u48 Z790 48),(R Z2196 u59 59),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1120 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1432 96),Z3591,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z557,(R u98 Z1932 98),Z3975,Z557⟩,⟨Z922,Z2307,Z922,Z922⟩,⟨(R u96 Z1222 96),(R (R Z2959 u123 123) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1508,Z3722,Z1508,Z1508⟩⟩⟩,⟨⟨⟨Z288,(R u128 (R u96 Z1652 96) 128),Z3837,Z288⟩,⟨(R u73 Z645 73),Z2041,(R (R Z4129 u56 56) u120 120),(R u73 Z645 73)⟩,⟨(R u82 Z1007 82),(R u63 (R u48 Z2385 48) 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),Z3323,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1789,Z3885,(R u73 (R u65 Z434 65) 73)⟩,⟨(R u7 Z726 7),(R u34 Z2135 34),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2525,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1381,Z3493,Z1381,Z1381⟩⟩,⟨⟨Z522,Z1866,Z3934,Z522⟩,⟨(R u96 Z809 96),(R (R Z2219 u111 111) u123 123),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R Z1151 u55 55),(R (R Z2724 u55 55) u61 61),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1469 u61 61),Z3620,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R Z590 u44 44),(R u98 Z1942 98),Z4034,(R Z590 u44 44)⟩,⟨(R Z940 u17 17),(R (R Z2328 u111 111) u125 125),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1236,Z2965,Z1236,Z1236⟩,⟨(R u96 Z1528 96),Z3756,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z1566 63),Z3763,(R u7 (R u1 Z89 1) 7)⟩,⟨Z614,(R u7 Z1962 7),(R (R Z4046 u56 56) u120 120),Z614⟩,⟨Z961,(R u48 Z2333 48),Z961,Z961⟩,⟨Z1265,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z1265,Z1265⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1736 98),Z3866,(R u7 Z309 7)⟩,⟨(R u73 Z656 73),Z2064,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1023,(R u63 Z2398 63),Z1023,Z1023⟩,⟨(R u82 Z1329 82),Z3337,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1826 98),Z3902,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z2157 98),(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,Z3543,Z1394,Z1394⟩⟩,⟨⟨(R u73 Z542 73),Z1886,(R (R Z3957 u56 56) u120 120),(R u73 Z542 73)⟩,⟨(R u96 Z820 96),(R (R Z2270 u112 112) u124 124),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2789,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3651,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z185,(R u63 Z1572 63),Z3787,Z185⟩,⟨Z622,(R (R Z2006 u71 71) u111 111),Z4062,Z622⟩,⟨Z970,(R u62 (R u48 Z2345 48) 62),Z970,Z970⟩,⟨(R u73 Z1273 73),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨(R u7 Z317 7),Z1754,Z3875,(R u7 Z317 7)⟩,⟨Z718,Z2096,Z718,Z718⟩,⟨Z1038,(R (R u48 Z2459 48) u64 64),Z1038,Z1038⟩,⟨Z1341,Z3437,Z1341,Z1341⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1836 98),(R (R Z3914 u56 56) u120 120),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u48 Z781 48),(R (R Z2191 u44 44) u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1114 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u96 Z1421 96),Z3581,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u73 Z550 73),(R (R Z1903 u69 69) u97 97),Z3969,(R u73 Z550 73)⟩,⟨(R u82 Z910 82),(R Z2299 u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1213 96),(R (R Z2934 u59 59) u61 61),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1500,Z3703,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u128 (R u96 Z1648 96) 128),Z3823,(R u7 (R u1 Z206 1) 7)⟩,⟨Z633,Z2011,Z4111,Z633⟩,⟨(R u82 Z998 82),(R (R Z2378 u112 112) u126 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1288,Z3318,Z1288,Z1288⟩⟩,⟨⟨Z398,Z1777,Z3882,Z398⟩,⟨Z722,(R u73 Z2106 73),Z722,Z722⟩,⟨Z1053,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1053,Z1053⟩,⟨(R Z1367 u59 59),Z3465,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z512,(R u98 Z1840 98),Z3928,Z512⟩,⟨(R u48 Z792 48),Z2198,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1121 82),Z2647,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u96 Z1437 96),Z3595,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R Z563 u67 67),(R u98 Z1936 98),(R (R Z3977 u56 56) u120 120),(R Z563 u67 67)⟩,⟨Z934,(R (R Z2323 u111 111) u125 125),Z934,Z934⟩,⟨(R u96 Z1225 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 Z1509 62),Z3733,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨Z293,(R u96 (R Z1653 u95 95) 96),Z3854,Z293⟩,⟨Z648,Z2044,(R (R Z4154 u56 56) u120 120),Z648⟩,⟨(R u82 Z1008 82),(R u63 (R u48 Z2388 48) 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),Z3325,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1795 u67 67) u97 97),Z3886,(R u73 (R u65 Z437 65) 73)⟩,⟨(R u7 Z729 7),(R u98 Z2145 98),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3495,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R Z1874 u33 33),(R (R Z3936 u56 56) u120 120),Z529⟩,⟨(R u96 Z811 96),(R (R Z2221 u111 111) u123 123),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1156,(R (R Z2726 u55 55) u61 61),Z1156,Z1156⟩,⟨(R Z1470 u61 61),Z3632,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z601,(R u98 Z1944 98),Z4038,Z601⟩,⟨(R Z941 u17 17),Z2329,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1248,(R u62 (R u60 Z2966 60) 62),Z1248,Z1248⟩,⟨(R u96 Z1529 96),Z3758,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z1568 63),Z3764,(R u7 (R u1 Z99 1) 7)⟩,⟨Z617,(R u7 Z1965 7),Z4053,Z617⟩,⟨(R (R Z964 u67 67) u81 81),(R u62 Z2339 62),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1267 73),(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1739 98),Z3868,(R u7 Z310 7)⟩,⟨(R u73 Z657 73),Z2076,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1025,(R u63 Z2401 63),Z1025,Z1025⟩,⟨(R u82 Z1332 82),Z3339,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1827 98),Z3906,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z2160 98),(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 Z1403 60),Z3560,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z544,Z1892,Z3963,Z544⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2275 u112 112) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z3665,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z187,(R u63 Z1573 63),Z3789,Z187⟩,⟨Z626,(R (R (R Z2008 u71 71) u111 111) u119 119),Z4104,Z626⟩,⟨(R u18 Z972 18),Z2362,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u73 Z1277 73),(R u63 Z3246 63),(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨(R u7 Z318 7),Z1763,Z3878,(R u7 Z318 7)⟩,⟨Z719,(R u73 Z2097 73),Z719,Z719⟩,⟨Z1043,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z1043,Z1043⟩,⟨(R Z1363 u59 59),Z3445,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1837 98),Z3918,(R u73 Z455 73)⟩,⟨(R u48 Z784 48),(R (R Z2193 u44 44) u59 59),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1115 82),(R Z2643 u119 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1425 96),Z3585,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u73 Z551 73),Z1905,Z3970,(R u73 Z551 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2300 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1214,(R (R Z2935 u59 59) u61 61),Z1214,Z1214⟩,⟨Z1506,Z3716,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u128 (R u96 Z1650 96) 128),Z3830,(R u7 (R u1 Z207 1) 7)⟩,⟨Z634,(R u48 Z2016 48),(R (R Z4120 u56 56) u120 120),Z634⟩,⟨(R u82 Z999 82),(R (R Z2379 u112 112) u126 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),Z3319,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z403 u71 71),Z1778,Z3883,(R Z403 u71 71)⟩,⟨Z723,(R u73 Z2109 73),Z723,Z723⟩,⟨Z1058,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1058,Z1058⟩,⟨Z1369,Z3467,Z1369,Z1369⟩⟩,⟨⟨Z518,(R u98 Z1841 98),Z3929,Z518⟩,⟨(R u48 Z795 48),(R (R Z2217 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1129,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1129,Z1129⟩,⟨(R Z1444 u124 124),Z3596,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z565,(R u98 Z1937 98),Z4018,Z565⟩,⟨Z935,(R (R Z2325 u111 111) u125 125),Z935,Z935⟩,⟨(R Z1231 u120 120),(R (R Z2961 u123 123) u125 125),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u62 Z1510 62),Z3735,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1719 34),Z3858,(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z650 73),(R (R Z2061 u112 112) u120 120),(R (R Z4158 u56 56) u120 120),(R u73 Z650 73)⟩,⟨(R u82 Z1010 82),(R u63 (R u48 Z2392 48) 63),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z3327,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1796 u67 67) u97 97),Z3895,(R u73 (R u65 Z440 65) 73)⟩,⟨(R u7 Z735 7),(R u98 Z2148 98),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3498,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z531,(R Z1875 u33 33),Z3940,Z531⟩,⟨Z814,(R (R Z2222 u111 111) u123 123),Z814,Z814⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1471 u61 61),Z3639,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z611,(R u98 Z1948 98),Z4039,Z611⟩,⟨Z948,(R u48 Z2330 48),Z948,Z948⟩,⟨(R (R Z1260 u9 9) u17 17),Z3001,(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩,⟨(R u96 Z1538 96),Z3759,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z1569 63),Z3774,(R u7 (R u1 Z100 1) 7)⟩,⟨Z618,(R Z1979 u55 55),Z4055,Z618⟩,⟨(R (R Z966 u67 67) u81 81),(R u62 (R u48 Z2341 48) 62),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1268,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),Z1268,Z1268⟩⟩,⟨⟨(R u7 Z314 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3873,(R u7 Z314 7)⟩,⟨Z660,(R (R Z2086 u9 9) u33 33),Z660,Z660⟩,⟨Z1032,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z1032,Z1032⟩,⟨(R u82 Z1334 82),Z3341,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1828 98),Z3908,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z2161 98),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2636,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 Z1404 60),Z3575,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z545,(R (R Z1900 u69 69) u97 97),Z3964,Z545⟩,⟨(R u82 Z906 82),Z2276,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),Z2912,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3670,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u128 (R u96 Z1645 96) 128),Z3803,(R (R Z190 u66 66) u67 67)⟩,⟨Z628,(R (R (R Z2009 u71 71) u111 111) u119 119),Z4108,Z628⟩,⟨(R u18 Z985 18),Z2364,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u73 Z1280 73),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨(R u7 Z320 7),(R Z1768 u33 33),Z3880,(R u7 Z320 7)⟩,⟨Z720,Z2102,Z720,Z720⟩,⟨(R Z1046 u17 17),Z2488,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1364 u59 59),Z3460,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1838 98),Z3919,(R u73 Z486 73)⟩,⟨(R u48 Z786 48),(R (R Z2195 u44 44) u59 59),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1119 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u96 Z1426 96),Z3586,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u73 Z554 73),(R u34 Z1916 34),Z3971,(R u73 Z554 73)⟩,⟨Z917,(R Z2302 u61 61),Z917,Z917⟩,⟨(R u96 Z1216 96),(R (R Z2938 u59 59) u61 61),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u62 Z1507 62),Z3719,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨Z287,(R u128 (R u96 Z1651 96) 128),Z3835,Z287⟩,⟨(R Z643 u9 9),(R u48 Z2020 48),Z4127,(R Z643 u9 9)⟩,⟨(R u82 Z1000 82),(R (R Z2381 u112 112) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z3321,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z405,Z1780,Z3884,Z405⟩,⟨Z724,(R u34 Z2125 34),Z724,Z724⟩,⟨Z1064,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1064,Z1064⟩,⟨Z1375,Z3488,Z1375,Z1375⟩⟩,⟨⟨Z519,Z1852,Z3930,Z519⟩,⟨(R u96 Z806 96),(R Z2218 u111 111),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u7 Z1141 7),Z2700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1447,Z3613,Z1447,Z1447⟩⟩,⟨⟨(R Z588 u44 44),(R u98 Z1938 98),(R (R Z4030 u56 56) u120 120),(R Z588 u44 44)⟩,⟨Z937,(R (R Z2326 u111 111) u125 125),Z937,Z937⟩,⟨Z1235,(R (R Z2964 u123 123) u125 125),Z1235,Z1235⟩,⟨(R u96 Z1527 96),Z3739,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3860,(R u7 Z305 7)⟩,⟨(R u73 Z651 73),(R (R Z2062 u112 112) u120 120),(R (R Z4162 u56 56) u120 120),(R u73 Z651 73)⟩,⟨(R u82 Z1011 82),(R u63 Z2394 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z3333,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 Z1802 34),Z3896,(R u73 (R u65 Z441 65) 73)⟩,⟨Z747,(R u98 Z2151 98),Z747,Z747⟩,⟨(R u18 Z1081 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3500,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z539 73),Z1880,Z3945,(R u73 Z539 73)⟩,⟨(R u96 Z815 96),Z2253,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R Z1473 u61 61),Z3641,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z612,(R u98 Z1950 98),Z4040,Z612⟩,⟨Z950,(R u48 Z2331 48),Z950,Z950⟩,⟨Z1262,(R (R (R Z3012 u114 114) u124 124) u126 126),Z1262,Z1262⟩,⟨(R u96 Z1540 96),Z3760,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573322 ok2573322)
