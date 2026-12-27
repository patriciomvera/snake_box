import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2466373 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (lf 8560118009301034123428) (lf 5167947843) (lf 61030076801067)) (node (node (lf 270353) (lf 13422362629) (lf 270353) (lf 270353)) (lf 35737416622121) (lf 6241755205) (lf 9372026984762366017710)) (node (node (lf 50031738740763) (lf 12215058456) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297241) (lf 6241820693) (lf 17249067247)) (node (node (lf 123705863938201) (lf 126456722931776) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697948) (lf 8523604047) (lf 3490079))) (node (node (node (lf 73733) (lf 3408231) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 56630151028807) (lf 68727060930667)) (node (node (lf 10403111059) (lf 1105937) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 6375989323) (lf 132507057856689)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 6510256201) (lf 141304224686305)) (node (node (lf 93469629776035) (lf 126458065109076) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 936859236700815496) (lf 139104127639757)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 53331750412361) (lf 2089209)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 14899962058) (lf 3260675)) (node (node (lf 810742502000967812) (lf 138553498501216) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208975238511067168) (lf 7315677221) (lf 3359035))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 129206375243971) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 12885426193) (lf 84122774184073) (lf 84122774184073)) (lf 12819308727) (lf 696403) (lf 208915598639164)) (node (node (lf 10671579287) (lf 17047142526) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 68725987057741) (lf 3326221)) (node (node (lf 8486322024707362447494) (lf 139654889193596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595480224) (lf 136904835915977) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 5704884293) (lf 13355938164155175485482)) (node (node (lf 1319057) (lf 14630469637) (lf 1319057) (lf 1319057)) (lf 62126769446953) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 87421711769747) (lf 119856968712216) (lf 87421711769747) (lf 87421711769747)) (lf 101716973658265) (lf 1745044) (lf 17114587327)) (node (node (lf 8264866511433774596240) (lf 139650862661696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 123710025195679) (lf 3277089))) (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 98531217785703672605851654) (lf 68726792478797)) (node (node (lf 29139004465171) (lf 1490951) (lf 29139004465171) (lf 29139004465171)) (lf 8855234388183685070992) (lf 7449862223) (lf 132506789224625)) (node (node (lf 6241361947) (lf 131952670539816) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051482) (lf 1794139) (lf 141303956250817)) (node (node (lf 3557072931) (lf 138552693194836) (lf 3557072931) (lf 3557072931)) (lf 140200551866551) (lf 140752589668512) (lf 3211569))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685025453) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 7822122132367603810436) (lf 16107044871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538930286629) (lf 62128917192777) (lf 2089143)) (node (node (lf 4228128799) (lf 139650057355316) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 14698496154) (lf 3449251)) (node (node (lf 56628003282983) (lf 16644882534) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421857) (lf 195719646969892) (lf 3277119))) (node (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (lf 7449600047) (lf 129207314800843) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 14630469649) (lf 101715094446217) (lf 101715094446217)) (lf 35737953542185) (lf 745555) (lf 140754468831420)) (node (node (lf 14966841503) (lf 119859250413626) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 31338833174565) (lf 5033730115) (lf 132506789159081) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 117111747289283) (lf 131407411765419)) (node (node (lf 1543675923) (lf 15704563818) (lf 1543675923) (lf 1543675923)) (lf 91882494649641645356941328) (lf 15906480325) (lf 132507192107241)) (node (node (lf 120407060603027) (lf 16644243480) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 6376022087) (lf 141304359002353)) (node (node (lf 2885984291) (lf 126457259802696) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 140202699612319) (lf 3211559))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (lf 3020251173) (lf 5436416071) (lf 7584194605)) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 12215287860) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 51133398212635) (lf 9482770506747171700928)) (node (node (lf 3557138469) (lf 131956025983066) (lf 3557138469) (lf 3557138469)) (lf 9371810785588751483038) (lf 843875) (lf 3227955))) (node (node (node (lf 368645) (lf 3391869) (lf 368645) (lf 368645)) (lf 15906349229) (lf 58829979639883) (lf 1135039063399170220)) (node (node (lf 10256524826167014998022) (lf 16912449543) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464594523139899412) (lf 123709085573321) (lf 17249018041)) (node (node (lf 6375596059) (lf 14228570196) (lf 6375596059) (lf 6375596059)) (lf 35738221977629) (lf 68725987057755) (lf 3178761)) (node (node (lf 100616656707747) (lf 16644915306) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 1053962173398212802) (lf 140203907735787)) (node (node (lf 828746454143238280) (lf 15436226662) (lf 828746454143238280) (lf 828746454143238280)) (lf 1405158271937216536) (lf 6107586579) (lf 2089087)) (node (node (lf 53330676293661) (lf 131953878499386) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 53332690034719) (lf 3195157)) (node (lf 10920724719606218129416) (lf 6644392003) (lf 1080992019110232232) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 954875284410613892) (lf 129758144315562)) (node (node (lf 3422773267) (lf 2031749) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 5436465223) (lf 141303419363561)) (node (node (lf 120409073901723) (lf 12215189544) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594024) (lf 696345) (lf 141304358904001)) (node (node (lf 6644129827) (lf 138551887888456) (lf 6644129827) (lf 6644129827)) (lf 106115691405495) (lf 6510338141) (lf 3457321))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 128107132035269) (lf 8389500973)) (node (node (lf 99516339626131) (lf 14227767303) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 16040714439) (lf 811091)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 12765570287955624935450) (lf 3187075)) (node (node (lf 99517413499043) (lf 126458870415456) (lf 99517413499043) (lf 99517413499043)) (lf 35738356228129) (lf 7181492323) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 3506557) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 12175328519692063703115) (lf 69826572574823)) (node (node (lf 711652314142883974) (lf 12080783412) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366442524836) (lf 132506252353741) (lf 2072701)) (node (node (lf 10805829787) (lf 15704965226) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 51133398294557) (lf 3195149)) (node (node (lf 127005338427555) (lf 138554572243056) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 15638257831) (lf 3424579))) (node (node (node (lf 1695903) (lf 12482723845) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 6241755211) (lf 131407411994799)) (node (node (lf 32437673631771) (lf 2031761) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 51132995625029) (lf 210015244501054)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 8523604059) (lf 3162395)) (node (lf 128105521160357) (lf 13624729795) (lf 61030211084363) (lf 3342673))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 5704818755) (lf 13355938164705535475786)) (node (node (lf 401425) (lf 13422862408) (lf 401425) (lf 401425)) (lf 62125695688745) (lf 7315497029) (lf 9372026984762097385646)) (node (node (lf 50031738707987) (lf 102264782405656) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 5704818709) (lf 17249067231)) (node (node (lf 123708011454621) (lf 131954281152576) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 8523603999) (lf 3522847))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 6912811079) (lf 8389501035)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607917) (lf 7449731147) (lf 141303419347153)) (node (node (lf 2214830107) (lf 123156577386536) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 6510256153) (lf 141304224686273)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 141302345490593) (lf 3260715))) (node (node (node (lf 40134926082057) (lf 3506547) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 1044945627757707400) (lf 139104127639725)) (node (node (lf 117110136316053) (lf 15435874311) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 62128917192783) (lf 2040039)) (node (node (lf 846764701413228692) (lf 131953475846196) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723839311931) (lf 122060489179290) (lf 3293443)) (node (node (lf 810742502202318980) (lf 139653010145376) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208974138999439392) (lf 7315431461) (lf 3391803))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 129207314784459) (lf 61030076833871)) (node (node (lf 101715094462613) (lf 13422362641) (lf 101715094462613) (lf 101715094462613)) (lf 12819292327) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 105565599039546) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 68725987057693) (lf 3162383)) (node (lf 8486322024707295297670) (lf 9445602264933327044768) (lf 128108608430249) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 32438613270563) (lf 97926090784102505085681668) (lf 131407546245323)) (node (node (lf 1450129) (lf 15033475168) (lf 1450129) (lf 1450129)) (lf 91880723694654925561987088) (lf 15906480331) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 123155503644696) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 14295793812) (lf 140203773386943)) (node (node (lf 8265006124671624773776) (lf 116561655005256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 140202833862863) (lf 3178789))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 113812943986883) (lf 68726792478765)) (node (node (lf 46732801122323) (lf 1491079) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 14027448523) (lf 141303419117745)) (node (node (lf 2214830101) (lf 16644374568) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 52233044189211) (lf 141303956119745)) (node (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 1153045214564843680) (lf 3244337))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 50032947060803) (lf 1135039063399415980)) (node (node (lf 7822230220957683957892) (lf 16107233392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 101553310987325458780586000) (lf 1892535)) (node (node (lf 6375612447) (lf 12483739706) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 122060489179290) (lf 3482023)) (node (node (lf 10846892702916925472774) (lf 138553901154406) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 141300197744829) (lf 195720318058532) (lf 3350935))) (node (node (node (lf 9961593105864873607174) (lf 1105925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 129207314768067) (lf 69826438291535)) (node (node (lf 101715631349897) (lf 15033171985) (lf 101715631349897) (lf 101715631349897)) (lf 35737953542169) (lf 680003) (lf 17181941948)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 1826911) (lf 3293455)) (node (lf 31339370061861) (lf 5033746499) (lf 136904835670185) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 117111747322053) (lf 130857723322570)) (node (node (lf 1812111379) (lf 16107044869) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 1062963875027697860) (lf 141303419363565)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 1540282755110715414) (lf 141304359002337)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 1144037465621381278) (lf 3227943))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (lf 7315234859) (lf 5436416069) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 12886007872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187619) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 6241361941) (lf 102266661453876) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 50033349713947) (lf 9482770506747171569856)) (node (node (lf 88253503491431971867082756) (lf 16644784218) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588483047582) (lf 876643) (lf 3277107))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 58829979607107) (lf 1957999)) (node (node (lf 100615582834835) (lf 16912539772) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608667668) (lf 132506252353743) (lf 16712016057)) (node (node (lf 4228112407) (lf 14631223386) (lf 4228112407) (lf 4228112407)) (lf 68723839311925) (lf 53332555816989) (lf 3211529)) (node (node (lf 127004935774371) (lf 138554169589866) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 1612345298024710182) (lf 3522881))) (node (node (node (lf 1433735) (lf 12080685108) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 1679437) (lf 132507192090831)) (node (node (lf 828750302635278472) (lf 16107044881) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288719541) (lf 1744981) (lf 69826438225983)) (node (node (lf 53330676293657) (lf 16644522042) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 8523620447) (lf 3227925)) (node (lf 128104984289447) (lf 97322144410151951708749891) (lf 1117020816129196200) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 954875284611965060) (lf 130857655943338)) (node (node (lf 5570256915) (lf 16912449541) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 6376005711) (lf 132507192074449)) (node (node (lf 120409073868947) (lf 102265856147496) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433495704) (lf 794697) (lf 141304224751857)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 53332690051153) (lf 3522857))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 128106595131529) (lf 139104396091627)) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (lf 11289668610479358230546) (lf 16040845519) (lf 811059)) (node (node (lf 12684861595) (lf 119858847760436) (lf 12684861595) (lf 12684861595)) (lf 103366643761306) (lf 12765561280206010400794) (lf 3195139)) (node (node (lf 99517413531813) (lf 128657893703776) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 6913024067) (lf 3473717))) (node (node (node (lf 1286289) (lf 3539325) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 120410416455883) (lf 62129856897071)) (node (node (lf 819742003734659206) (lf 1490961) (lf 819742003734659206) (lf 819742003734659206)) (lf 103366442524820) (lf 132506252353737) (lf 68726792364093)) (node (node (lf 10805829783) (lf 16107618416) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 68725718605901) (lf 3244301)) (node (node (lf 127005875298467) (lf 139654083887216) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 136905372803303) (lf 3457347))) (node (node (node (lf 1695919) (lf 12483338298) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 7315497035) (lf 140203773485263)) (node (node (lf 50029859676187) (lf 16912449553) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 51132995624981) (lf 1720444884026638398)) (node (node (lf 123705863954585) (lf 116561118134336) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 6376087583) (lf 3195163)) (node (lf 128104447385737) (lf 111063963566275) (lf 61030211084331) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 5167980613) (lf 13355938164705535475754)) (node (node (lf 663569) (lf 14227767301) (lf 663569) (lf 663569)) (lf 62126769446959) (lf 7315628109) (lf 1974385)) (node (node (lf 10404224882845128286226) (lf 109961363914776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 1745092) (lf 141304358756543)) (node (node (lf 123708011454617) (lf 16644571200) (lf 123708011454617) (lf 123708011454617)) (lf 9298010295745849426076) (lf 123710025195727) (lf 3178785))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 6912794691) (lf 7315742797)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6375989319) (lf 141303419314385)) (node (node (lf 1946378261) (lf 126455112319016) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 6510157849) (lf 141304224555201)) (node (node (lf 29139809902627) (lf 131955623329876) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 140752589668560) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218155) (lf 1044949476249747592) (lf 139104396091597)) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 62127843418185) (lf 2039991)) (node (node (lf 1302559) (lf 16644472884) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 14899962010) (lf 3326211)) (node (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 195720318304324) (lf 3440955))) (node (node (node (lf 918828892453732484) (lf 3473791) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 120410416439491) (lf 61030076833839)) (node (node (lf 88520954912905) (lf 14227767313) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552431766) (lf 5704933443) (lf 141304224653501)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 68725718556749) (lf 3211535)) (node (lf 1384489) (lf 9445602263833815416992) (lf 136905372803273) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 112713432342723) (lf 131407546245291)) (node (node (lf 1712273) (lf 15435874309) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 14295793812) (lf 1153061708313116862)) (node (node (lf 1335331) (lf 119860189937736) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 140202833862815) (lf 3227941))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 1035941177349128326) (lf 8389533805)) (node (node (lf 29139004497941) (lf 12482723847) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497287824) (lf 14027448519) (lf 9445818464107210014928)) (node (node (lf 4093911069) (lf 138549740404776) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 51133398278219) (lf 141303419248833)) (node (node (lf 3020234789) (lf 123159932829786) (lf 3020234789) (lf 3020234789)) (lf 9371810785588751548590) (lf 1153045214564843680) (lf 3309873))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 58829040083011) (lf 1080994218401956012)) (node (node (lf 2080579607) (lf 2031623) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782356) (lf 101553901283135817486237712) (lf 139654621610166)) (node (node (lf 2080595991) (lf 12886392896) (lf 2080595991) (lf 2080595991)) (lf 68723570860061) (lf 53332555817045) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 139653412798566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691389105) (lf 1892455) (lf 3375425))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 981897982156300482) (lf 69826438291503)) (node (node (lf 720660063086346376) (lf 15033573472) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339638497305) (lf 679955) (lf 16980476092)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021021) (lf 6510338139) (lf 3326223)) (node (lf 10920688686960707141640) (lf 5570617411) (lf 1117024664621465800) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 918844288368394372) (lf 130857723322538)) (node (node (lf 5570207763) (lf 16107217008) (lf 5570207763) (lf 5570207763)) (lf 106114751783085) (lf 1695823) (lf 132507192107217)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 794709) (lf 141304358969585)) (node (node (lf 3422871587) (lf 131954818023496) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 1144036915530023070) (lf 3309863))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (lf 3288703013) (lf 44535120437257) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 13422362631) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 6241624093) (lf 105565196386356) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 12765570287955625001034) (lf 9482770504547611443392)) (node (node (lf 95119098552483) (lf 138553095848026) (lf 95119098552483) (lf 95119098552483)) (lf 9371806279240076607646) (lf 811075) (lf 3375413))) (node (node (node (lf 630813) (lf 3441021) (lf 630813) (lf 630813)) (lf 1433647) (lf 12175256455500821782594) (lf 62129856929895)) (node (node (lf 100615985504407) (lf 17046757502) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 123709085556937) (lf 141303956185273)) (node (node (lf 6375858207) (lf 15033876576) (lf 6375858207) (lf 6375858207)) (lf 68723839311917) (lf 51133398294605) (lf 3227913)) (node (node (lf 100617059377319) (lf 139653681234026) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744801) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 1695879) (lf 1490949) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 5436448843) (lf 132507192090799)) (node (node (lf 828750302635262088) (lf 16107315312) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107974313) (lf 5704933445) (lf 210015244632158)) (node (node (lf 87045020344130017658339344) (lf 138550948364346) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 69825498701903) (lf 3277077)) (node (lf 128105521160359) (lf 13356277955) (lf 1117024664621220008) (lf 3211601)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 1630279) (lf 1941613)) (node (node (lf 10134659219) (lf 16912523388) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 7449747535) (lf 141303419363537)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 794649) (lf 141304224751841)) (node (node (lf 11476967587) (lf 119860995244116) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 6510338129) (lf 3162411))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 128107132035209) (lf 132507057873101)) (node (node (lf 117110136283283) (lf 14630469639) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 8781650092566125297862) (lf 679987)) (node (node (lf 10805813397) (lf 123157382692916) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 12765570287405265141786) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 131956428636256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779568160) (lf 6913024035) (lf 3522869))) (node (node (node (lf 1417361) (lf 3359103) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 129206509478091) (lf 69826572574799)) (node (node (lf 1253401) (lf 1491089) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 8855378520966094717072) (lf 208915598770268)) (node (node (lf 12819112095) (lf 2031798) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 68725718605853) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 16913465468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 927837191354318982) (lf 12885426181) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 5436448837) (lf 140203773485231)) (node (node (lf 50031738724379) (lf 17046839422) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 123708011454623) (lf 119859653066816) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 69825364451407) (lf 3244315)) (node (lf 101716705222793) (lf 1613893) (lf 59930565173291) (lf 3424599))))) (node (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 5704851525) (lf 13355929156955920744490)) (node (node (lf 1187977) (lf 14228168788) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 14295793812) (lf 17114718399)) (node (node (lf 7084274890716363292816) (lf 138551351017536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 140202833862875) (lf 3211553))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 6912860231) (lf 7315742765)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 7449731143) (lf 141303419314353)) (node (node (lf 4093878299) (lf 128654135607336) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 1549291054011318296) (lf 141303956250849)) (node (node (lf 2751766563) (lf 16644735060) (lf 2751766563) (lf 2751766563)) (lf 105015911309471) (lf 123709957996704) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 1044949476249731208) (lf 139104396091565)) (node (node (lf 6641530511650192507012) (lf 15704580202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 29140480991253) (lf 62128917192781) (lf 2089191)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 122060489179290) (lf 3350935)) (node (node (lf 56627600613411) (lf 131956831289446) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421873) (lf 195720318304292) (lf 3522875))) (node (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (lf 7449468967) (lf 129206509461699) (lf 69826438324303)) (node (node (lf 101715631349909) (lf 14228267092) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 5704933395) (lf 17181941996)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 68725718556701) (lf 3244303)) (node (lf 26940786663461) (lf 1597507) (lf 136905372803241) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 58827026554915) (lf 117111478853827) (lf 130307900137643)) (node (node (lf 1204243) (lf 15436128358) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 778311) (lf 141304359002361)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 140202699612367) (lf 3309861))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 1646665) (lf 7584194637)) (node (node (lf 46732801155093) (lf 12483354682) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827363070096) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 139649252048936) (lf 6241394717) (lf 6241394717)) (lf 11584834533905444192282) (lf 51133398278171) (lf 9482770506747171700960)) (node (node (lf 3557105701) (lf 126458467762266) (lf 3557105701) (lf 3557105701)) (lf 9371810785588751548574) (lf 140752589553824) (lf 3195187))) (node (node (node (lf 237573) (lf 3375485) (lf 237573) (lf 237573)) (lf 15906218149) (lf 58829979623499) (lf 1135037413930401964)) (node (node (lf 2080563219) (lf 2031751) (lf 2080563219) (lf 2080563219)) (lf 11363446580124630417428) (lf 114912858317001) (lf 17249018089)) (node (node (lf 4228112411) (lf 13423263816) (lf 4228112411) (lf 4228112411)) (lf 35738221977645) (lf 53332555817037) (lf 3383707)) (node (node (lf 96218610196643) (lf 131957099724906) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 1695889) (lf 11274616837) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 1053955576194228418) (lf 132507192090855)) (node (node (lf 828750302635278484) (lf 15435874321) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953443865) (lf 6107586627) (lf 140754468831420)) (node (node (lf 53330676293663) (lf 128655343566906) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 69825498701915) (lf 3178773)) (node (lf 10920724715757726105608) (lf 6644359235) (lf 1117024664621465768) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 954873085387358340) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 2031621) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 5436465227) (lf 132507192107185)) (node (node (lf 120407194820755) (lf 98967321215016) (lf 120407194820755) (lf 120407194820755)) (lf 7084382990303170461848) (lf 696393) (lf 141304358904033)) (node (node (lf 3422904355) (lf 16644636744) (lf 3422904355) (lf 3422904355)) (lf 11732417495893935505438) (lf 1843297) (lf 3424553))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (lf 4094042157) (lf 128106595147973) (lf 8389501005)) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 12765570287955625000986) (lf 3162371)) (node (node (lf 99517145063587) (lf 139652607492186) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 811043) (lf 3391797))) (node (node (node (lf 630829) (lf 3473789) (lf 630829) (lf 630829)) (lf 3288719403) (lf 12175328513094859710530) (lf 69826572574827)) (node (node (lf 100615985488019) (lf 12080021521) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 132505178579145) (lf 140754200363192)) (node (node (lf 86441664369572614550798358) (lf 15436529766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311901) (lf 68725718605909) (lf 3178765)) (node (node (lf 100617059360931) (lf 16644964464) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171361) (lf 16040927463) (lf 3391811))) (node (node (node (lf 1433759) (lf 1491077) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 5167996997) (lf 131407411994831)) (node (node (lf 1269787) (lf 2031633) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 5704933397) (lf 210015244632126)) (node (node (lf 87046200935750735069642768) (lf 139650460008506) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472861) (lf 69825498701855) (lf 3277079)) (node (lf 128104984289445) (lf 13624713411) (lf 1925227) (lf 3244369)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 43435608825923) (lf 7584194667)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 5302214727) (lf 141303419347177)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487979) (lf 598041) (lf 141304224751809)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3195179))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 1044949476249747652) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 15033171975) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 1712209) (lf 203416228479026)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 122610245001371) (lf 3227907)) (node (node (lf 774711505958748292) (lf 16644833376) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779502624) (lf 7181459523) (lf 3277113))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 120410282221763) (lf 69826572574767)) (node (node (lf 3825410069) (lf 12482723857) (lf 3825410069) (lf 3825410069)) (lf 103366241058964) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 14966595743) (lf 16912924796) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 68725987057749) (lf 3293453)) (node (node (lf 8486322021408760414342) (lf 17047683198) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933595545760) (lf 132506789404841) (lf 3195205))) (node (node (node (lf 139273) (lf 12885991488) (lf 139273) (lf 139273)) (lf 1450033) (lf 7315529805) (lf 9372026984762366017742)) (node (node (lf 50029859659795) (lf 98966247473176) (lf 50029859659795) (lf 50029859659795)) (lf 101717107875993) (lf 6241820741) (lf 1720444884026638398)) (node (node (lf 106113677893785) (lf 123158187999296) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697964) (lf 69825364451359) (lf 3277083)) (node (lf 6789194545579406164104) (lf 4899512387) (lf 59930564976683) (lf 3227993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4e408e806d00c9 0x26fa4f1c02b013e 0x279e4d389e58a2a 0x3ca4f4c0c30a15) (w 0xfdc30949eb85fe 0x27be3a4885493db 0x1d9403549f18dba 0x1cec426876493e7)) (q (w 0x1b7a4fac00900d6 0x27e631689f786a6 0x11a44fdc58f0a81 0x190c320806493fb) (w 0x28060d185c693ff 0x16439b884b0ead 0x28160588a038012 0x174239bc7370011))) (q (q (w 0x1cf43ac4a078caa 0x1d94505c0591413 0x283e13b81a0941b 0x186c128848b00c9) (w 0xdb44ff4a118c2a 0x206e3a5881a9427 0x151250ac11b0a89 0x209250bc33902d2)) (q (w 0x122c3734a199072 0x209e42f88269437 0x27dc3018a1d909e 0x180a50fc5b30c46) (w 0x1812510c5b30c46 0x1f72511c5b30c3e 0x852512c7e91096 0x16d40044a2784ae)))) (q (q (q (w 0x171a39ec73d0e76 0x217c40f4a298b62 0xac41a482ca9457 0x1e8e41787a2945b) (w 0x109c2dc86630b9d 0x1d9c42387e4945f 0x28c642488628fcb 0x1e4a3e0c74f0f81)) (q (w 0x16c42e44793908e 0x28d642f885c9467 0x172451bc81b0f75 0x19251cc5b1059e) (w 0x1d343de437586ea 0x1d3c42e86f68f7b 0x28f626d85ac9477 0x1be251fc56f0df1))) (q (q (w 0x214c4284a418ad6 0x291620885049487 0x1b823a5c74b0f31 0x20c434447998686) (w 0xce2523c85d0e9e 0xa941f14a4986d2 0x1d3c42e86f89497 0x293e32e86f4949b)) (q (w 0x1dea526ca4d0f69 0x12a437b477b909a 0x212c3bc4a518df2 0x294e20985048ef3) (w 0x19252aca310ded 0x214c40b4a578c8e 0x1ede42987b6902f 0x1f3a52cc49d0de9))))) (q (q (q (q (w 0x10742e74a5b8f6e 0x297e13b807c94bb 0x298637a8a351015 0x1742531c5730df1) (w 0x174a532c5b10cb2 0x16c42e74a678b62 0x1ee2535c65914d3 0x191452b4a6d93de)) (q (w 0x9c0128a3294af 0x29c653686e094df 0x1e5a539ca351029 0x19ac37a47979092) (w 0x1e6e3a6879a94eb 0xcf253bc3730dd5 0x18b436e4a798236 0x29f653986f494f7))) (q (q (w 0x1db253fc3490651 0xb623a3c06b0e8e 0x126c52c476d86ba 0x2a0631686de94b3) (w 0x16e4541c4230b9d 0x1da441787c8950b 0x20521cbc06b072e 0x30c28447c99456)) (q (w 0x2a263628874950f 0x1ff23fdc85f0ff5 0x28dc16947fd9092 0x2a3651a884e9517) (w 0x217437f4a8f8dba 0x9c43564a918e9e 0x194c37a4a938d6e 0x2a5e1b982da952b)))) (q (q (q (w 0x2a66187818501e5 0x191403283770dd5 0x16a2323c6e70c8e 0xddc1ba4a9b8306) (w 0x191e391864686eb 0xdfe1c0805f06fd 0xe061fb84890831 0x1bea3f4c84b0fd1)) (q (w 0x113c50146fb871a 0x14d407e810308a6 0x2a7610682130a6e 0x17144f8c9f11031) (w 0x2a8605782cc953f 0x1b72551c3530dc1 0x1ce439b4aa58c46 0x1ce63ab80588e6f))) (q (q (w 0x11523abc0ad0599 0x2a9e304860508f6 0x1cea506ca0d00d5 0x243c8873b909a) (w 0x2aae30f85c49553 0x188c36f4aad8b66 0x189420485c4955f 0x18743764ab18b66)) (q (w 0x2ad62af86dc9567 0x150255bc6230dc5 0x13ac39b4ab98ad6 0x2af620285c49577) (w 0x174255fc2f307c9 0x27bc40c4ac18cc2 0x2b0e0f3868893df 0x1bd2562c9ef155d)))))) (q (q (q (q (q (w 0x2b2632b8ac78ae6 0x108c565c6610b9d 0x1d3c40a85c6959b 0x1d343e94acf90ba) (w 0x1f4e43483bd0e9b 0x28fa388c7110dcd 0x16cc2e34a3f871a 0x195c56786f495a3)) (q (w 0x2b4e17e88dc959f 0x2b3e2d9861f159d 0x173a56ac6570de9 0xa243444ad78ca6) (w 0x2b6e0d78a3295b3 0x6bc1694add87fa 0x2b8619f86e095bf 0x20ee3a7883b0d7d))) (q (q (w 0x208a571c3410651 0x2b9e4318ae59092 0x17123f2c7e500d5 0x218c37a4ae98c3a) (w 0x1d26411874915d7 0x28a2576c6590de9 0x30c18d4aef835e 0x107456b43198632)) (q (w 0x2bc607b853695af 0x2bce32a85b90b9d 0x203257ac1af0595 0x1e6c0f84af79486) (w 0x2be654686f48f37 0x2a343704afb8dba 0x2bfe341861295fb 0x217642e885f1061)))) (q (q (q (w 0x1b72580c7bd0595 0x1d3e40f874f109e 0x1b8240fc3490dc1 0x29c41654b0390aa) (w 0x287650e860494e3 0x2c1628583fd0b89 0x2042583c0a50a15 0x20942e748119026)) (q (w 0x1d9c03548259072 0x2c2630f8ad08ecf 0x1bda585c42314d1 0x20e441b4b0d871a) (w 0x29ac57386f8906f 0x1bd4518883e961f 0x2b4c1f14a318d7e 0x2b4e04580890712))) (q (q (w 0x1a1a588c6530c29 0x194c5344b138c5a 0x18b43a78a6a962b 0x209641288648e9f) (w 0xb2a40cc8491031 0x20bc3bb4b178562 0x34603580d10ed2 0x14323bbc1410a11)) (q (w 0x295a58cc02b005e 0x171258dc02b0282 0x11ba3e4c5cf0f92 0x28dc1654b1d87ee) (w 0x1d8e4258762963f 0x2c862d885b31389 0x2bba591c8cf00f9 0x252a58fc1af163e))))) (q (q (q (q (w 0xf452f4b258562 0x20f641e86be94bf 0x132432a86210d0d 0x184031837c964f) (w 0x208e52a88229653 0xeb252ac5830df1 0x1921d6c3af00ee 0x1504128813b1436)) (q (w 0x2cae37583af8a8a 0x2cb6030805f0c99 0x1bdc597c38d1299 0x172c2da840a9663) (w 0x18c3254b338b8e 0x4ec50846498c92 0x20ca325c33d066e 0x2cd634486df1486))) (q (q (w 0x1ad259bc5b10ba1 0x267259cc72d09b6 0x18b44d24b3b89d2 0x2cfe3168b34967b) (w 0x288a5a0c4bf0881 0x10745a04b438412 0x9fc0e281fe9683 0x171c34485d10346)) (q (w 0x2d1e0bf80f4968b 0x1bd25a4c35d07bd 0x8a419b4b4b8ad6 0x2d3e33086f4969b) (w 0x2a3436f4b518ade 0x2d56023844696a7 0x3ca5abc5510db9 0x67c19b4b59808e)))) (q (q (q (w 0x2d6e20e8444833f 0x6740e04b5d897e 0x27c09c80ca96bf 0x2d8e2f586d696c3) (w 0x1f7a5b2c3630dd1 0x211c3f047df909a 0x16450487a88fc3 0x1cec0044a098516)) (q (w 0x2d9e1b186ea8e77 0x26725b4c51b1315 0x21445404b6b8aa2 0x20243af485190a6) (w 0x4cc166475f80b2 0x2b41ad82cc96db 0x2dc62bb86f896df 0xd6c1ac856100b1))) (q (q (w 0x1b825b9c6df0dba 0x2dde2b18b7586b6 0x184a5bcc2450459 0x1d8c0354b7b88ba) (w 0x2df611083368ec7 0x2dfe31e863f00c9 0x9f25c0c1650671 0x18a402c4b838432)) (q (w 0x21343ac8b730c56 0x2ddc333806b0eca 0x1d6609b83de8c57 0x1ee23b2c8531051) (w 0x20a616587b99092 0x3d25b9c60f0a91 0x20e44164b85808e 0x2e1e23484bc905b))))))) (q (q (q (q (q (q (w 0x184a5c4c0470889 0x1ad25c5c4690cee 0x184a5c6c4bb095e 0x217437b4b8f88d2) (w 0x2e4e0c285ae9723 0x2e5639485e70dad 0x2e5e0b982eb0779 0xe02155c23f0555)) (q (w 0x122458e4381805e 0x2d860158b60963b 0x6fa0dec02d0379 0xb40e041bf805a) (w 0x106e017841a8383 0x106220ac02f0829 0xf40ee4419805e 0x78e01e81e283bb))) (q (q (w 0x62a0efc03d03bd 0xb40e1418b8112 0x36e01d80da8387 0x3620f0c03d03c1) (w 0x2240c440d98076 0x289e1178a268313 0x122025c0390095 0x2240c340498072)) (q (w 0xabe04582ae830f 0xa9a156c08b0559 0x22c15442a78116 0x32e01580ca8553) (w 0x31a064c02b0191 0x23426e402b8056 0x137604684de818f 0x105a01cc0390099)))) (q (q (q (w 0xfc216402f805e 0x22e04582aa809b 0x2d92155c3070ed9 0x9045af44178e3e) (w 0x133604284cc885b 0x132a010c0210089 0x9c2054045810a 0x10a601b84288817)) (q (w 0x72a0e6c0350399 0x940d941cb806a 0xa2e041828a8367 0x5da059c0230165) (w 0x2040ba41778102 0xa46041829082eb 0xa3a146c0830519 0xc545ac428f8106))) (q (q (w 0x137e18a8b628997 0x1f225acc6551509 0x1cfc00447c98b62 0x1d063a080088e7f) (w 0x223a1c7430011 0x1d7402c40098e8a 0x1d6e3ad80588e8b 0x1aa02cc76100b1)) (q (w 0x1dac035475d8ed2 0x1d863c0815680d7 0xaea0abc78302ad 0x1ebc15d47698f62) (w 0xaee3d982ba8ed7 0xfca3c0c7d907e5 0x1f6c1f947838fae 0x1ebe42086be87e7))))) (q (q (q (q (w 0x1afa3d8c83f0d7d 0x211435f47b39086 0xfce41c83f28d7f 0x1d823ebc8131009) (w 0x1f543e347619026 0x55e3ea81568f8f 0x1f0a3eac85f1001 0x214c40147c390a6)) (q (w 0x1e0e42987828fb3 0x1e023edc8531079 0x21243d847819092 0x1e76425879c8f63) (w 0x1e7a3b8c84d0ee1 0x21343f5479f909a 0x1dae426876a8fd7 0x1dca3aac8470ea9))) (q (q (w 0x211c3c64773908e 0x1ffe42387fe8f1b 0x1da239fc8470e7d 0x20bc3a04769908e) (w 0x1d1641787448e83 0x1fba3aec82f0eb9 0x20243a147ef9012 0x1ae404806a8e87)) (q (w 0x162004c7cb0011 0xec00e40598f96 0x1d603a801c8077 0x723e5c86b0039) (w 0xfc00e403d807a 0x1c6038801c807f 0x72039c0730039 0x22bc00e48019142)))) (q (q (q (w 0x2016451801c9007 0x72404c8c50039 0x22dc00e4813914e 0x20e6463801c905f) (w 0x7241ec8d50039 0x230400e483f919e 0x210e469801c9083 0x72422c8ab0039)) (q (w 0x22ec00e48479166 0x76465801c9093 0x1f2008c01100f9 0x5403e40138026) (w 0x1fc0188020802b 0xc6014804a8043 0xe2024c0290091 0x9ac04540298052))) (q (q (w 0xb6016842c8073 0x200200fc01f0f95 0x21ec401404b90da 0x1fe438880480fb) (w 0x204a045c88f1011 0x220c417442d90e6 0x200644888388f97 0x20fa401c89f1079)) (q (w 0x222c42048059132 0x204e44e88429013 0x211a417c8771089 0x221c424483990fe) (w 0x7644a801c907b 0x25a241fc1ad1451 0x6f2420c96b0aa2 0x91430d41bd8482)))))) (q (q (q (q (q (w 0xba457a48438c26 0x210436e48458562 0x118c20a85049083 0x9340df484788d6) (w 0x2f4424c2dd05b6 0x21360d78a2c9097 0x214e47f83011261 0x4720dec19d0379)) (q (w 0x29b436f485f80c2 0xd24316884d10d7 0x26fc28e891090db 0x212e00b884a90e3) (w 0x24ea439c23f0c29 0x1b7c1a4893d0aa2 0x1b7243fca7b10f7 0x21fa420c84110f6))) (q (q (w 0x21b44a2487b8c5a 0xa243fc92b12e6 0x59c06d4087810e 0x223e20984409107) (w 0x26fc4888525132d 0x22460b380d88a4b 0x227603a80710b25 0x1a0c44fc0770b25)) (q (w 0x188c4e748a18976 0x16cc2e248a38c5a 0x1712455c801114f 0x22ce59088af8c46) (w 0x1b6037806d0b25 0x472037c8a713a9 0x195430148b782ca 0x230631189d49177)))) (q (q (q (w 0x2cbc37c406f80de 0x16e456048c59296 0x232e25b804c918f 0x12d430d88430455) (w 0x2dfc30948cf80f6 0x8a45bf861491a7 0x9d413c81a091ab 0x6260af818891ff)) (q (w 0x15224b4c62312b1 0xdc416d4a7b87ee 0x130c5064ac1818a 0x8a432544c3898e) (w 0x12bc25b844495eb 0x26fc2a889b296bf 0x270c2b689b696cb 0x15cc2bc89ac8adb))) (q (q (w 0xd04422456d8ada 0x26de2db89f4908b 0x21125ccc77b13e5 0x26da526c38d149a) (w 0x1f6c43049b78b6a 0x2e7636289549737 0xe4c0684b9f8a2a 0x1bac1bb89fe81a3)) (q (w 0x1b144a84ba18dce 0x24f25d2cb9f1747 0x2e64082493d8a2a 0x25ac28a89669733) (w 0x2ea65d289e6974f 0x10a25d5c2b10fb5 0xe4c37a84a70fca 0x23745d044a7806e))))) (q (q (q (q (w 0x2e8459047e590ee 0x2cbc3f28958975b 0x2ebe3b9875a8fcb 0x1b0c58c88f11759) (w 0x1b0c49248f18b62 0x40c5014bad8b62 0x2ece36189569763 0x1be437a87e50cc2)) (q (w 0x23c436189808fcb 0x1f9443187b10b62 0x23c61588a4d0d8a 0x23c45dac6c512c1) (w 0x218436287e491e3 0x23c44978bad0fb6 0x24c23f2c4e90562 0x1f963f288f18d8a))) (q (q (w 0x1f945d6c6c512bd 0x2ede36289528fcb 0x27423f2c56d0fca 0x2ee644c88f91742) (w 0x24ac52689850b66 0x275a5ddc56d13be 0x2ef65dc8ad50c8e 0xe344c288f91132)) (q (w 0x13a43ed88610df2 0x28325dfc9df0562 0x26ca5e0c3950726 0x25142b68bbb177e) (w 0x1f965d487e513ba 0x28c25ddc8610de9 0x1df2518c5b90cc2 0x51c08380b30ee6)))) (q (q (q (w 0x2e5c1de81230126 0x1b5a0a3c2cd0652 0xba41dd4bbf8626 0x1d344344bc38512) (w 0x2f1e5318b97178b 0x263a5b4c51516d1 0x263e5b4899f0a2e 0xb2a5b4c7e90e71)) (q (w 0x2f2e1a28bc98356 0x275a5e6c2890775 0x1f6a5e7c92b1786 0x2f4e2df8bd189de) (w 0x7c25eacbb71365 0x195c3434bd7851e 0x29428444c98992 0x2f6e278873e97b3))) (q (q (w 0x167c23a849708ad 0x243c387f102ea 0x29342d985b70e76 0x3f4081810107e2) (w 0x204429185370a6a 0x218443387b10fb2 0x13f42e443f190c6 0xac45e544758d72)) (q (w 0x13f63e38868892f 0x22da5e5c5b508ad 0x286c2a48bdd813e 0x2cac284814100ca) (w 0x1bac37382511632 0x298c27e832897bf 0xdf42a28ad301ee 0xcfc18e805b00da)))))))) (q (q (q (q (q (q (q (w 0x16e37586e704a2 0x2f7a036c4b51639 0x16e158831d00b6 0x26945678ba11345) (w 0x6bc526897b0c8e 0x1b9a27ec88711ce 0x13f21d7c6eb075e 0x16e02d891f0ae6)) (q (w 0x16c47e8bdf1355 0xd040a3405b863a 0x218c3dc82b1071a 0x21a43a688610f86) (w 0x1f9402d8bac828f 0x1ee45ec82cc80b7 0x15245ee850c91fb 0xddc1ba8a1b0922))) (q (q (w 0x1ee40d78b1695a7 0x2f76375833f10c6 0xdf25f0c1af0b95 0x1bac37382510eee) (w 0x2c6447c8bbc97c7 0x2caa5dec31d17c6 0x2f745de856b11f2 0x2cae49586e71632)) (q (w 0x15ac4eb81af159d 0x26145dc83af0c8e 0x24ac59582e911f2 0x15ac1d74b2b9632) (w 0x247c44388e709fa 0x18bc263868689fb 0x277c59584fc910f 0xcb4049810689fb)))) (q (q (q (w 0x239e3bd879f042e 0xf600a80110079 0x1f9402d84fd13b9 0xd1c05882cc80b7) (w 0x1b1448c44fd8562 0x2ef627087b09657 0x2f761a0816f0779 0x27fc5f1c21f0c29)) (q (w 0x2e5c52d82cc97cb 0x16fc3d840af815e 0xa0c2614a5b89ca 0x21da141c6890d0e) (w 0x19644c044c38d8a 0x2fa636288c497cf 0x2fae19480f70a89 0x25325f6c4c30c8d))) (q (q (w 0x296c10b4bef8d8a 0x1df43bf873f0f46 0x1e8e2d989d08efb 0x16a057c341015d) (w 0xe54068405b8a2a 0x296e2b98aec81a3 0x139627284e70e75 0x171c40a84e11075)) (q (w 0x2e8430e89bb0b66 0x222c15881af0dce 0x14640bb488b91da 0x12a409187630f0a) (w 0x1be41de815104c6 0x1f3c19483270dee 0x1ed43db87c1146a 0xba41a0838d0562))))) (q (q (q (q (w 0x22fc445897f108a 0x5de4e1892311d6 0x267a3c2c8fd10c5 0x2704476817717be) (w 0x16e3f2831d00b6 0x24fa0bbc5b70e79 0x283239ec9430cb2 0x2b4c1d7488b8812)) (q (w 0x24e245fc6e70dd6 0x23644a3893d17be 0x16e18e87e500b6 0x21323f2c2170659) (w 0x23b642a88eb8f72 0x1eba47ec6c5165d 0x2e7c4f249239432 0xb340558106927b))) (q (q (w 0xb4227ec2b109fa 0x2bb60d78ad38162 0x41c5cfc0ab05a1 0x180410b80530356) (w 0x1f0419483270332 0x215442787b90f62 0x18e439c4bf18562 0x2fd65ce89be97e7)) (q (w 0x282a5fbc5151385 0x1dfc0834bf98c72 0x125c16687450126 0x845eb4bfb8562) (w 0x282c3a587530f52 0x6bc42686390f76 0xe4c18e851b10fe 0xd2436f8b77071a)))) (q (q (q (w 0x1d4e44b881f0ac2 0x23dc3a980dd10e1 0x1ec4300832c8ea7 0x239c05980950126) (w 0x18063ae89f30eea 0x2fe23a9c8ed0ea5 0x15841a486df16ee 0x1b144544bd7903e)) (q (w 0xe545eb89f297f3 0x17f410b4bd78726 0x18a42df86028bfb 0x1cfc50588e7089a) (w 0x15d4379876713e6 0xe4c1ca82b10692 0x16fe3628bb2889b 0x2a245fc8bd714ea))) (q (q (w 0x2154431881f0b32 0x236a314c75311d6 0x1d4c31488eb8d8a 0x1d4e0d582d08c53) (w 0x29d45d9c6cb1391 0xc04987e497af 0x1ee43e182d10166 0x1e745eb886310c2)) (q (w 0x1d1439c89f30eea 0x6bc55786391416 0x207c5bb86df0ac2 0xe4c1ca82b10692) (w 0x15cc47b88cd112e 0x19844e447e592ba 0x1dd400180b297fb 0xb42300c75d0c02)))))) (q (q (q (q (q (w 0x2f641684bff835e 0x2cca600c1af17b3 0x1ee46004c038c5a 0x1f94603c855180b) (w 0xbb41588349134e 0x1f9602d893d0c52 0x27b42f284630829 0x19644ac895b0c26)) (q (w 0x236c43a86530c56 0x175421389f28c57 0xb440d581e91416 0x1bd443187b915ca) (w 0x141428480a50c56 0x2ddc36f85610c3a 0xe541588349103e 0x15cc46d88750726))) (q (q (w 0x175632c895a83d3 0x253c51a85e50dea 0x7a42b9851b109e 0x1b1436b86c312ae) (w 0xb9c3f28bf91746 0x7a649e805b0c52 0x18a648c86c51255 0x2ebc05941e983d2)) (q (w 0x2ddc5368b6e8c57 0x2ebe5d189a696df 0x1be22ccc599103d 0xac41a485990f0a) (w 0x20122cccbaf11da 0x24c05947858026 0x1d6c3b981af05a2 0x782604c89711ee)))) (q (q (q (w 0x68c2c981a100ee 0x1524168882f096a 0x240405280b70a8a 0x142428286c314f6) (w 0x15841198c090d8a 0xd2440f8b770dbe 0x290c10480f70562 0x1ee43e18329064e)) (q (w 0x15cc37c886310c2 0xd245d7859905da 0x16c0f486290562 0x1d1440341e9927a) (w 0x7a45fa45998ad2 0x29ee0a78bfa83d3 0x25e0a68097020d 0x25845fdc6c513bd))) (q (q (w 0x1be20f4c1e91813 0x15442b7881f151a 0x2dae2af8b6a9817 0x1b0c3d885b112ad) (w 0x207c42a86c509d2 0x16c3f28bb70aa2 0x1f965fa81e90562 0x1f945fa8c0b17a9)) (q (w 0x302431481e900b6 0x54009842c80b7 0x1ec20f4c8d90022 0x40c19184a3136e) (w 0x213c3ea85370a6a 0x18e436f44a390aa 0x251246cc34b0fcb 0x18e441f49b780b6))))) (q (q (q (q (w 0x16c47889b6907f 0xe541c989f280b7 0x1b7c1198326936f 0x1b2c4d04bb78696) (w 0x2ba606c9a50cb2 0xd1c3ab40af8562 0x1e7c10b47578562 0x30462428a0a981f)) (q (w 0x2eca5b6c34716d9 0x261439189d70cb2 0x2db61588b6c9767 0x304e09c809f0055) (w 0x1e260ba875d0f11 0x14f260ac1650a91 0x10a42894c1788ae 0x24605980050122))) (q (q (w 0xe344ee8bb312b9 0x16c2b986f90dea 0x14dc23c853c8853 0x2ece07e853688f3) (w 0x2ace5f0833f1565 0x51a214c429137d 0x2b74282414785d2 0x20643658add9392)) (q (w 0x2574214892b10c6 0xe341a08b968853 0x2ece2a98bb29833 0x26da214c42913cd) (w 0x1b7c31c8a0b17ae 0x301c47b88cd112e 0xd2415885610ac6 0x26fc2b986f912ba)))) (q (q (q (w 0x207a60dc92b0852 0xd241588c1b180e 0x3002603c92b0852 0x300643187b90562) (w 0x10a44958c070692 0x301e27484a28853 0x1502214c42913cd 0x1c7c5d64c15982a)) (q (w 0x12cc2374c1b97d2 0x1964365898088df 0xc742b98c1a983b 0xac41a287529837) (w 0x1bb430e8282868b 0x6bc168833f068e 0x14240528c1d068a 0x2cbc47088b11306))) (q (q (w 0xac438f871b10fa 0x20dc5d6838d072a 0x306c43188650f72 0x2c72141c42900b6) (w 0x17403c807117ca 0x30405b89e3023a 0x141424483f71826 0x15ac2a085450a12)) (q (w 0x253202ecb190df2 0x194c362805d028e 0x1c7c29484f3063a 0xb4202ec05b0852) (w 0x2941fe81af1566 0x20643dc85090a0a 0xac402e86f710c6 0x1762148bad0506))))))) (q (q (q (q (q (q (w 0x2fa20a3c38d0df1 0x1c7c18e897d0ade 0x1be2141c05b0852 0xa0e141838d0ada) (w 0x1e7439b8bd3042d 0x24c0d280b30ede 0xc9c24b81710502 0xeec1668b170652)) (q (w 0xe341a082e9077a 0x26c446488931306 0x2fba3a9c7c30562 0xd045e1476f8e3e) (w 0x1dbc4f1c38d11c3 0x21a43dc874d0ea6 0x1474141886310c2 0x10a402d871f0e36))) (q (q (w 0x10a402e8bad09e6 0xa0e47e86f880bb 0x1df427e47538ae6 0x125c1408093034a) (w 0xb3458b8329064e 0xd041748bdd0776 0x23244498983071a 0xa063dc82b1134a)) (q (w 0xa044f1851512f5 0x218443487c30e9a 0xa06294875310c6 0x26c44c1856f1499) (w 0xfc42b7828289fb 0x22c42b784e30a9a 0xac44bd897d10fa 0x23a447389f28507)))) (q (q (q (w 0x15bc32f8657117a 0x294409281a502a2 0x125c19486f90dee 0x1f0c51a82cd162e) (w 0x1f443e787cd0f72 0xd0417482890776 0xa0427e8283071a 0x2eb4158871f0e36)) (q (w 0x176214805b00ba 0x17602e8b2b0851 0x256a057c2eb015d 0xbb443682818d8a) (w 0x17402d82838e52 0x15845f943f18852 0xd2440f8b770dbe 0x1542db88e689fb))) (q (q (w 0x2ccc2e382d100ae 0x213c40c87b90f82 0x6bc31684fd10aa 0x23bc4db87630fbe) (w 0xac421786c3111a 0xe4c1ca84f30692 0xd2442a8a8089fb 0x171c35c80908ea7)) (q (w 0x146c0d7862d05a2 0x26dc3a387710fce 0xe5427983490562 0x146c47140918726) (w 0x146c0d78c028edf 0x2443ef804f00aa 0x13f4279876f136e 0x1ff43dc88190a52))))) (q (q (q (q (w 0x1bd432e86590ea6 0x1ca414086f915aa 0x1561a48a80809f 0x24619681a5042d) (w 0xac4095812305a2 0x2fe4027412380a6 0x1741a483f11802 0x21ea027c42900b6)) (q (w 0x1bd2095c8611486 0xe4c4278a35180e 0x1544605881f072a 0x232444988f31362) (w 0x10a402e804f0e52 0x23a45e043f180b6 0x15842a886351112 0xc7440f8b771082))) (q (q (w 0x13f428d898c8ea7 0x144a3b7c55109fb 0x1be41ca84a701a2 0x214040859e894f) (w 0x1ec45e585348103 0x1df62cf84c709d2 0x1fac3be81230f11 0x204091c9b70f3e)) (q (w 0x1f54408876f09fa 0x213c42c87b90f82 0xd24158875310aa 0x13c02d8283076e) (w 0xe5456a842900ba 0x196432e86f90726 0x144a141c3f10dea 0x207c27488550ffa)))) (q (q (q (w 0xdc01988bd0aa2 0x4ac02e804f0506 0x13e02e804f07e2 0x4ae011802505a1) (w 0x29d2027c573009d 0xa0e3358421104a 0x23f437c8c0510c5 0x13c2b983490562)) (q (w 0x242027c05d0852 0x1ee43e18a2d14f6 0x1e9437a886310c2 0x18d45e0875f0cba) (w 0x239445c89a50c42 0x15842af8551110a 0xe4c1a4881f0dbe 0x23b415882ed16de))) (q (q (w 0x157c59e409185da 0xfc61a4881f0dbe 0x157c5e0865d1349 0x157c04044218ac2) (w 0x158c210408191ca 0x13f660689508843 0x12742cf47538dea 0x5dc3c389b702ea)) (q (w 0xb4405584f70f62 0x4ac1c68395035e 0x1bd415883490f72 0x4ac210875315da) (w 0xac41a488550f72 0x2044278a350dea 0x5d61f888591022 0x271a210c55f09f9)))))) (q (q (q (q (q (w 0x1974335895b0d96 0x82c0e681ec893b 0x13341968659050e 0x1e4c2cf81070042) (w 0x1e243bd87f90eaa 0x12744db87470ece 0x108427e80ab0a42 0x14c02b81ab068a)) (q (w 0xe541a482b102ea 0x1ee43cb838d0726 0x28d437a87c110aa 0x21644088081109e) (w 0x140c5f0417587e2 0x232431681af05a2 0x1ee440c81751172 0xfc4158834910aa))) (q (q (w 0x2b5432e812282eb 0xe4c1ca82b1134a 0x48e37a87b9071a 0xe5409184e30945) (w 0x20443ea87c10726 0x21543dc812b10b2 0x213c51a86f50562 0x22e427185128247)) (q (w 0x154409180370066 0x1ff4408808102ea 0x2441f8885510b2 0x29b416640818692) (w 0x48e2af8ba28123 0x11340cc84f70f61 0x1ee40958857105a 0x2ac083832d10aa)))) (q (q (q (w 0x15d44db877b0ade 0x1f041a483950162 0x5d6158881f109e 0x18d4143859d0d15) (w 0x20dc3798bff02ea 0x207c42a87b910ae 0x2fe414082b10692 0x2040918ba311d6)) (q (w 0xbb455040818e52 0x20604088fc8247 0x2b4a0baca6d103d 0x139c2728107034a) (w 0x27cc3d2877f17e2 0x1ee4095806b0eba 0xc9c131832910aa 0x23ac158884f0f82))) (q (q (w 0x294437b815117f2 0x1f0451a83290df2 0x2e8c2af881f109e 0x16c02780811816) (w 0x1741a484290562 0x16e4288860809f 0x13e214804f1655 0x303a02ec4890a91)) (q (w 0x54413189f30cae 0x20652886f7034a 0x6ae0d78b9f02ed 0xb32105c05b0df1) (w 0x6642fe42638f72 0x13c5ce8428868b 0x131c2418686809f 0x108657b859e87e3))))) (q (q (q (q (w 0x2514027c04f1811 0x113624484148853 0x71c2e8448387ee 0x23c421441c78b7a) (w 0xd2c36f404f809e 0x28a2214c28f0472 0x1276532862d1586 0xd2c263c6350dbd)) (q (w 0x158c1a686e08697 0x139e39289dc869b 0x13f64c28341179d 0x2f32290c193042d) (w 0x204193459d8682 0x28d424b8b170652 0x1f3c3e687b90f86 0xe344c240818fa2))) (q (q (w 0x16f64228984892f 0x13f22fec2e91309 0x125c2de87b70f9e 0x139e02784e7092f) (w 0xe342ce8bc50df1 0x17f44eb898509fb 0x269445f89b08b7b 0x225447a84e109d2)) (q (w 0x10243178be08c6b 0xac41a38ad28d17 0x1d562dc87da8ea7 0x7c40f78259051d) (w 0x1d7632b86f6851f 0x226044808d0b5d 0x2360d78acf1771 0x1dbe0c282fb07bd)))) (q (q (q (w 0x1bda3bdc4071559 0x1e1e1c9877d8cbe 0x1e2604280830d19 0x187c3d788370d0d) (w 0x2e844e886570b66 0x269c27085a5097e 0x15ac2bc89b3117e 0x1eba3e6c8f91132)) (q (w 0x1f3404647e79036 0x2774158804f063a 0x1672046c4e713ae 0x23424b40818102) (w 0x125e5398ad4811b 0x23449544e7955a 0x28c436189c6811b 0x273c158831d0c6a))) (q (q (w 0x1cac44a88f51742 0x19644e2459d93b2 0x256231ac6f515aa 0x218c40c85c70c3e) (w 0x21dc5d086351642 0x1b0c04486c5035e 0x6bc58447cd8e56 0x16743e68bac904b)) (q (w 0x260a2cec08d009e 0xba427e47cd949a 0x2342ce87cd17de 0x1694247837489fb) (w 0x22443b86e70dd6 0x2eb439586c50ad6 0x4fc128837c8b3b 0xc742d486e70dd6))))))))) (q (q (q (q (q (q (q (q (w 0x2023e6c71d0ad6 0x261c1c6834105d2 0x1f3446888fb13b2 0xac402784fd0b3a) (w 0xbac5504081811a 0x16760c285a889fb 0x20604680811655 0x23608180fd0165)) (q (w 0x216a3e6c31d10fd 0x1f5429a48418f8e 0xac45ff4851909e 0x10bc29348778692) (w 0x21dc05280f50052 0x1bd432e87670ffe 0x13cc02d8393072a 0x23e417383490b2e))) (q (q (w 0xbb448888f7119a 0x15945e0405b90da 0x149e40f834b0ace 0x1ec428983ef094d) (w 0x10bc29388550ffa 0x2ac07a80d10052 0x196432e8877014a 0x34627082b10dea)) (q (w 0xcb424c80970a25 0x6940f582170d1a 0x14042ab82d10562 0x1d143af877f0f4a) (w 0x159c2b286210cba 0x207c36f834b0a4e 0x1ff452187c3106e 0x344431886110ca)))) (q (q (q (w 0xac402d89a709c2 0x23e444b82e70692 0xbb448888f7119a 0x2a0202dc39310da) (w 0xd2402d87bd10b6 0xbb448881850416 0x2044eb834910da 0x275a02dc5bd009e)) (q (w 0x12fc58940978f9a 0x614379856b0b4e 0x215c41b838d130a 0x275c176891100aa) (w 0x21a43c34097812e 0xca450587c713e6 0xd2c295855b0aba 0x15f41a482b1103e))) (q (q (w 0x1f045f540d18afe 0xac44d98055109e 0x15e44eb856b0692 0x204027805b012e) (w 0x1a3c21a81ec80b7 0x180402b82870816 0x5dc3c980a9039a 0x1e5c4f987670fbe)) (q (w 0x1ee415882d10256 0x171c2da85b717c2 0x305a04bc819035e 0x1fac251808d0902) (w 0x20dc4f980970ee2 0x213c3ea87c110ae 0x1ee415882d10256 0x171c2da86b917c2))))) (q (q (q (q (w 0x23642a8819035e 0x23404280830d1d 0xe541a4862d17f2 0x20dc43682ed0726) (w 0x197432c8ad510ae 0x2364278a350dea 0x6bc31681ab0b8d 0x20641c9839513e6)) (q (w 0xd2442a87b90256 0x28d437a865d0562 0x23602a808d109e 0x18b42e386b90a25) (w 0x23401b8033035e 0x15442a87fd1032 0x18b434740338502 0x20dc01980850106))) (q (q (w 0x82c140805510ae 0x5da019c3490502 0x11f44db8a0b0152 0x4ac168868714b2) (w 0x20dc51a85c717c2 0x213c14388190f72 0x1b7c59a885510ae 0xd2415881af0c5a)) (q (w 0xcc4758bf90de6 0x2e443c440838502 0x4a42cc40858cb2 0x3441948633011b) (w 0x1f0c40f86df0696 0x25e1a482b11486 0x16d40a8809313e9 0xb4419383290332)))) (q (q (q (w 0x20643dc87c10b8e 0x18b436f8855109e 0x21843c38a51035e 0xd241588597012e) (w 0x2142df409797f2 0xb42042ca89012e 0x20643dc85cb0a06 0x6bc31686df10aa)) (q (w 0x21604283490562 0x21204bca3b109d 0x16c01982810106 0x85a019c081009e) (w 0x18a202dc1910462 0x1c8437540818066 0x21615186b28107 0x23e44ee86471309))) (q (q (w 0x2a61c680811132 0x3d2068c4e30a6d 0x16ba095c18505f6 0x136c014419989b2) (w 0xe140a085af01ea 0x61417d83e30492 0x23e444c86468053 0x2245f641a5930a)) (q (w 0x14120d5c8fd0e4e 0x6ac5d641cd87fa 0x2a6040804f0152 0x6ae4ae876f1221) (w 0x2b720f5c2ed1099 0x194c30e86ad0bba 0x28d442d86f50dbe 0x1eec3da87bd1036)))))) (q (q (q (q (q (w 0xd242d2856b03d6 0xcb20f5c4db0e5a 0x1e7450581290a42 0x7c421487a70f52) (w 0x6bc557863903de 0x225c47b89970086 0x216c40f86df090a 0x1ed43de874b0f82)) (q (w 0xbb41a482b10f76 0x269c0f5884d0087 0xe341c9868505da 0x7ae02780810152) (w 0x13c39683890356 0x7b61c689850102 0x6ae4c2872d0355 0x16945e0856b17ad))) (q (q (w 0x1b7c2b285670c72 0x28d442d84db103e 0x1ed43de80430e5a 0x233447b895d130a) (w 0x1a141588123112e 0x10e1a4838d0726 0xe24040804f0356 0x48e0f680a9071a)) (q (w 0x3d20d5c57d14e9 0xa448841ed830a 0x13c02181ea8053 0x1b64091837f0102) (w 0x257401480a9063a 0xdfc39683890112 0xc7405486d90246 0xea014c081009e)))) (q (q (q (w 0x281a021c013002a 0xad416640898b72 0x5544f940a9814e 0xc143b64123894a) (w 0xa2c4fb81b283d7 0x282c3af87a90f1e 0x63c2408259026a 0x1b7c3c486890476)) (q (w 0x29bc532849d0dba 0x290c41b8a290b8a 0x2184432881915ca 0x19642d8862d10c6) (w 0x7bc28786f483df 0x10cc022420b8cb2 0x16452c859b0ff2 0x1e2434381350476))) (q (q (w 0x290c41a8a290dbe 0x2b940138481102e 0x173c3e4874f1042 0x19640f786f50416) (w 0x1f6a0f7c62d0b62 0x1f92105c5b70566 0xacc3d8423186b2 0x1f9c2e242878b6e)) (q (w 0xdfe23b840a8697 0x2b621c9c15f030d 0x15221f7c6fb10ba 0x10a62848c13108e) (w 0x171c219c6bb0595 0x209221ac8190f72 0x20ca23ec5b30fce 0x127656c8499902e))))) (q (q (q (q (w 0x128e2d986570b8a 0xd4c17481af0869 0xcec1398b78894f 0x64c10a45218672) (w 0x5642d3452784be 0xce4121833c8a57 0xcf412183868b37 0x91419d45bd8672)) (q (w 0x270c28a89aa8c03 0x1a3e40c85c48c67 0x132379c4db0b5d 0x136c222474f87ea) (w 0x1dbe08985488edb 0xdac1b6849100c9 0x1dc65ef86eb0dce 0x1e1e1bc837b00c9))) (q (q (w 0x1e3e212842713e9 0x193a3e3c5e5088d 0xb6a327c06100be 0x1f7e18687cd8186) (w 0x15223f2c1b115a1 0x20ec42747e7896a 0x21762018a028fff 0x215436f486d8812)) (q (w 0x21ae43582cc90ef 0x1cda43dc1af1471 0x18522dac5b50b6e 0xe84172487d844e) (w 0x1c94375487f83aa 0x225614c827c9113 0x4b61e0812d0775 0xcda1e0c39516e1)))) (q (q (q (w 0x2b8419c489986c6 0x22e61f484549163 0x14dc1c480f70671 0x131a45ec56f0df2) (w 0x179436b44c786b2 0x56c06d48bf8e52 0x23a61a983ba91cf 0x173a476c27b0765)) (q (w 0x89c19e48f5894a 0x26362af881e91fb 0x1b821a7c34f1791 0xda416f49e38aae) (w 0x28e608c8544940f 0x28ee13282590775 0x1be2536c155072d 0x184a0a5c1490296))) (q (q (w 0x1be2537c5410976 0xe445064a7b8af2 0x2a2633086f69503 0xf7c1ed86a70e5d) (w 0x2a860f7801c8e5f 0x55a559c58114e9 0x16aa0abc1010716 0x15e456a438b8d2a)) (q (w 0x18e41aa86de9587 0x2b3e33c887c86ab 0x20120bac1751459 0x3c006800b0986) (w 0x6a415982ce8017 0x6b40d38a02801b 0x130e3928ba0801f 0x1bf2516c7130dcd))))))) (q (q (q (q (q (q (w 0x130a568c5830722 0x1b1441744c38016 0xb7c18581be95a7 0x2b4c4024add85b6) (w 0x2bb609e83e095c3 0x201257bc2410455 0x1b9a584ca770e3e 0x4ec08e4b138e42)) (q (w 0x2cae244846c9633 0x1052599c5790de9 0x2c5094b3d8922 0x27fe00589fe9427) (w 0x192508c00b1421 0x2c32340658016 0xdd600583748c8f 0x2dfa52bc00b14ad))) (q (q (w 0x2c3254b6f8016 0xfe005803e8c97 0xea03ac00b00e9 0x2c038403b8016) (w 0x234e00588d280e3 0x1ca44ec00b1139 0x2c57a40738016 0x235600588d495eb)) (q (w 0xf25b8c00b1741 0x2c1d7403d8016 0x10e0058042875f 0x1dc23c3c00b0f0d) (w 0x1f9c2a2400b8016 0x9c01285ca8ee3 0x136c39685ae8fcf 0x52c12e89f296f3)))) (q (q (q (w 0x20ba5bfc6f714a2 0x23740098011002a 0x2af631b8abc973f 0x17225d0c4db0b49) (w 0x10ce40c87b90866 0x2f0e4ff837b0dd5 0x1bac373836d14ad 0x2f262778bda978b)) (q (w 0x1225e5c7d710cd 0x1df25e6c30b061a 0x283c325477d84b6 0x192325c60b049e) (w 0xb64507c36506ce 0x2f4e1148618979f 0x180a226c9ed0899 0xda419b4bd78c3e))) (q (q (w 0x2f763ca81ca97b7 0x2f7e222874f088d 0x2f962e486bb059d 0x3d4079809d01b5) (w 0xaee3a082ba97d3 0x1d062748b9b14f5 0x27e25cdc11b0a91 0x1d225f6c81b10ae)) (q (w 0x155c36e4bef8ae6 0x2fce3fa84cc97e3 0x171a5ffc6370db9 0x1c4c3754c018c46) (w 0x301623585409807 0x126e24d84a90d0d 0x1b7a603c0c905bd 0x129c42a4c0b8686))))) (q (q (q (q (w 0x159c37044a793ee 0x1b9a607c357181b 0x66c0e04c178c76 0x2b6260dc207040a) (w 0xb625c8c6571722 0x2abc2e3833f0346 0x237260ec6230b66 0x70c0d048dd8d8a)) (q (w 0x237646e88f8983f 0x15dc47cc3910df1 0x308e1fa84189843 0x19b437b8265166d) (w 0x16dc0c785c6984b 0x309e2078504831f 0xa320e6c1cd0b89 0x30a61de83c304b6))) (q (q (w 0x1852615c6c110e1 0x29742204c2d8452 0x30be1b486ec94bb 0x1b7a618c19d037d) (w 0x15d453a4c338692 0x21ae1a4886a986b 0x26a261bc0170055 0x4c01e4c398a2a)) (q (w 0x297e46e8a5e807b 0x20e261dc0b70145 0x23740098011002a 0x4400a808a987b) (w 0x111a61fc8dd0026 0x2bda221c443095a 0x8cc1a244ad833a 0xd163608bb48467)))) (q (q (q (w 0x21fa1bfc3e906fd 0xdc091487f85f2 0x2b2e2dc8aca8247 0xd3a467c4bb119d) (w 0x16cc5eb434f85d2 0x20615e808095ef 0x3a3c7c0370f1d 0x1bc4019400f804a)) (q (w 0xa60f280288067 0x19fe33f807b0d01 0x1a0646e813900c9 0x22ca3f2c6270fc9) (w 0x1bc404048b38bee 0x128e30f84a28103 0xa2019c1e50065 0x237401e4029857a))) (q (q (w 0x81213cc279007b 0x444094bd7808e 0x310646e8013002a 0x2bca621c141070d) (w 0xe042a049239246 0x12ac24384dc988b 0x71413f8200890f 0x155c4d64c478346)) (q (w 0x10a5b5cb6b133e 0x472021c8dd0022 0x1ffc36e40a18142 0x312e21187c89893) (w 0x145c49b4407880e 0x22be2d988ae926f 0x302c626ca8d028d 0x1943258072989f)))))) (q (q (q (q (q (w 0x11ac23181130236 0x19843e4464b91ba 0x1be40a9851298a3 0x65c10b41538b06) (w 0x31562248a2098a7 0x1bfa57ccaf91549 0x302a62bc7db10c2 0x41262ccb0d151a)) (q (w 0x8fc1534c5b8132 0x317e0f7894298bb 0x318646e81fd0091 0x1ada631c0470881) (w 0x136c2d34c658bd2 0x2f5e2f48bd698cf 0xcea634c6611281 0x58c2a24c6b8226))) (q (q (w 0x15dc2bf856898db 0x1d14505880713e6 0x171c55e81350476 0x2abc3118aa50cd2) (w 0x5a463645698b66 0x31b609e8186900f 0x1a8e2d486a30b4d 0x8b2050c1610141)) (q (w 0x2e52637c01b08ce 0x219452d4b958622 0x1c7c5b84a5b9432 0x2f0c3734b7191ba) (w 0x9cc1154bc391ba 0x4400a807c98e3 0x8aa03ec8dd0026 0x31ce30c861304ea)))) (q (q (q (w 0x31d637e8ae7166d 0xe2a5c0c1691701 0x27fc30a438b8d26 0x23745074c7791ba) (w 0x282c159834e941f 0x1644591434f8e76 0x1e12591c8dd0b1e 0xb7a3c2c8dd002a)) (q (w 0xbac0544c79849e 0x70612681c08153 0x1d9a600c5b31801 0x284a07cc75b01f2) (w 0x23744ff4a1391ba 0x284646e8a1093ff 0xc2032c8dd00c9 0x2374024403191ba))) (q (q (w 0x191e46e86468093 0x295a1bac8dd06e9 0x237458d4a5791ba 0x2dbe46e8b6e9637) (w 0x4200ac8dd0029 0x2374009401191ba 0x234e46e88d28027 0x235257ac8dd15e9)) (q (w 0x23741d748d591ba 0x1e1e46e8786875f 0x130a005c8dd0015 0x23745e244c391ba) (w 0x2f3e46e8bce978b 0x4246ec8dd1799 0xcda5e6c6730cea 0x188c50e4c7b843a))))) (q (q (q (q (w 0x2f1250ec5b3155e 0xc6416f4c7d8e42 0xdac0324c7f85b2 0x192641c36d1903) (w 0x47a642c36106be 0x16a2643c33b02c6 0x8940094c898d4a 0x323602484409917)) (q (w 0x1b9c647c6450f0d 0x6dc16c4c918dd6 0x19843a488c69927 0x28de51b884c8e93) (w 0xe4e2d783930b49 0x304264ac36b16f9 0x2a8c11c8b7f025e 0x218c47483bd13ee))) (q (q (w 0x4be1a987d110aa 0x1504089846300c9 0xdbc03242398a8a 0x29842cf436f86e2) (w 0x29860c280ee8fa3 0x115a154c2470551 0xa2459a4b7f87ce 0x1e363c6875a966b)) (q (w 0x1ad4356824b054d 0x187c24e85c69823 0x4400a8802992f 0x1b9c64780829933) (w 0x31e06385ae8107 0x3b2647c3990671 0xef264dc2ff010e 0x11ac3094c9d86a6)))) (q (q (q (w 0x32860ea82e4993f 0x328e39c87790209 0xd2461988410651 0x209430f849c9083) (w 0x2ec607e8bb0893b 0x11364698b6f0899 0x32963b88b1d0a91 0xa6614c83a107c5)) (q (w 0x662491c5b91245 0x4c64c41998e5a 0x199633285d09933 0x18c1c24ca78392) (w 0x16cc1a54ca980c2 0x283c6354cab8c3e 0x19423188d298d7 0x142463685a6995b))) (q (q (w 0x31b65d084db0e5a 0x131409a82370b31 0x1a2434386df0dba 0x13161b68064846f) (w 0xcc437686cf0e61 0x7cc0d04caf8a8a 0x1940f9c1b504a6 0x1dc420983350226)) (q (w 0x1b1c2f785ed188a 0xcc43b84cb18b1e 0x320c3764cb19962 0x145428c890a9967) (w 0x241c28e899e9217 0x1b04658490b9216 0x268c27389a49963 0x139c4e94cb59356)))))))) (q (q (q (q (q (q (q (w 0x26f265bc9d913c2 0x16144f34cb98a2a 0x172a65ec5411977 0xd8c39a4cbf9146) (w 0x32f2660c6ed0dce 0x1d744ef4cbd8702 0x32fc40a8a3513a2 0x6840d189dd13ae)) (q (w 0x1d762f685f503a6 0x1be465fca730b89 0xf4c44180f29987 0x94c0ed82ad079a) (w 0x172a441c0170342 0x1be42e5c8631032 0x220c0d189df198b 0x15ac1c485e310e2))) (q (q (w 0x7cc2f748839146 0xe243ae888303e7 0x10ec2098065196e 0x15042b585850eba) (w 0x1ec1c483fd17a6 0x1bb408983351962 0x1d7665e87710662 0xf341e981db17d1)) (q (w 0x1e412981a1055a 0x15cc4df41db80f6 0x76c0d18cc51107 0xe24451887113be) (w 0xff40f985e313ba 0x19421d84690dda 0x6c22d84150226 0x1dc419a83310eba)))) (q (q (q (w 0xf5465741db9962 0x12ac0ed85a50b4e 0x32c43b8875d0a7e 0x2f4c33f84bc83b7) (w 0x176419a81a083e7 0x18d431943d58a92 0x68417181e08ebb 0x331431942e380f6)) (q (w 0x30bc362895f1146 0xcd417181a30386 0x15ac5e983890a92 0x29cc56442e38b0a) (w 0x270430f85c5195f 0x33164ec89e113a6 0x17842f582e303e5 0xbc031848d086e))) (q (q (w 0x6c1fe84190702 0x6820f9c1db1962 0x108c4ca41e183c2 0x296c5ac42e3938e) (w 0x27844e989c11396 0xaac5f4802a998f 0xab41e683d30732 0xab603d807904a6)) (q (w 0xf364ed85731379 0xf4e0f785731371 0x15cc4e04cc992c2 0x33261e68cc913c2) (w 0x228c4b085cb0c69 0x167466485cb92b6 0x1b1436783b312be 0xab40d181b90056))))) (q (q (q (q (w 0x19421d85eb0a12 0x150422d8469082a 0x1e400d801707fa 0x44c19a8cb100f6) (w 0x1b0c3b883310dda 0x3142015c1db03e6 0x276c4e389cf05c6 0x126459342e39146)) (q (w 0x266c4ea89cd00de 0xc2c16c44999386 0x126465f8634964f 0x18d659088a305c6) (w 0x31464cc8cc713b1 0x3142663c30b1925 0x172c4af4cc98c6a 0x19415681a30d8a))) (q (q (w 0x10ec2f584130a12 0x12d42c28bd31992 0x5c1fe802b0ad6 0x1bb408983351962) (w 0x7cc36187710662 0x1ccc359402b83b6 0x20642e441db854e 0x32f42f2802e83e7)) (q (w 0x2f3a156c02b0036 0xc645f48c130372 0x1941cf818b0a12 0x1c5c2d243198752) (w 0x10ec2f483190b97 0x27ec22d84ab082a 0x44c03c801b0b1e 0x2ff44e843198ee2)))) (q (q (q (w 0x2a2453988b28957 0x277c4e889c913ba 0x1bb4658c38917fb 0x10542ee83fd197b) (w 0x6c2a0845b08d2 0xab43b883310632 0x29cc5314ccb8056 0x27444ee89bf1802)) (q (w 0xc1618287cc999b 0x2f4c1fe83d51979 0x274445789dc87ab 0xf540d18ccc915f) (w 0xc642c289df0712 0x332c25a8bd30056 0xab43b883310dda 0x266c28d89c2855b))) (q (q (w 0x25040d789268633 0x2c841eac5c91166 0x274c56689ca924f 0x206457289271332) (w 0xb6418c86f910c6 0xe2415386b30daa 0x2c842f385e500f6 0x206449349418bb6)) (q (w 0x2b3643186f8924f 0x257c18c8cbd924e 0xe244a083990556 0x17943b883310dda) (w 0x16142b58bd30bce 0x25062a085db0976 0x2b340f9cb2103e5 0x68c3628acd92c2)))))) (q (q (q (q (q (w 0x27ec2a0856b1282 0x18c244848d17a6 0xab42f285db082a 0xac00d838907fa) (w 0xab608e85488057 0x5c20c838100c2 0x250601580790036 0xb62665c4e112cd)) (q (w 0x1bb2666c36f05e6 0x13844d24ccf86ea 0x26f4057890e99a3 0x2be4b889831286) (w 0x228c6198be11235 0x2ab655689d297c3 0x171253fc2b114fd 0x2ab44ec4cd39146))) (q (q (w 0x4e42844aad99a6 0x5c3b88cd3823a 0xae4a0802b00f2 0x26fa4a0ca351511) (w 0x25d266ac9970a36 0x4e408e4cd7809e 0x3140dc806499b3 0x1cb45d04ccd999a)) (q (w 0x33760f7897099b7 0x337e027897712da 0x5c1564cd799ae 0x5a40b18542855b) (w 0x277a156c2ad19c3 0x338e40a8a350df2 0x3396590856b0b92 0x2cfa673c72d0d65)))) (q (q (q (w 0x276c14486550686 0x27344bb89d51312 0xab259fc92f13c2 0x6c20c838100c2) (w 0x33a60198944855b 0x33ae13d82730c29 0x2602676c04f12e5 0x33be4e389c50946)) (q (w 0x33c60f78a89139d 0x33c4677ccef1249 0x33c62e48815146a 0x20544e989411395) (w 0x250659085c919e2 0x24ac4e884a31309 0x17842f189df13ae 0x2f4c6584cf18bba))) (q (q (w 0x33ce28c89109963 0x17a406d80f1196a 0x32c0d081c303f2 0x2f4c00b8cb1185e) (w 0xeac1118a5f0ad6 0x7e60b48013074a 0x228c4e9861f13b1 0x218c40c8aac9963)) (q (w 0x2ab659089610df2 0x30bc60f4cb58ad6 0x7e42f585e5196a 0xe6c1d583a519e2) (w 0x5a40098a5f0446 0x18c5e9843b0a82 0x10641c0802f00c2 0xac00d838907fa))))) (q (q (q (q (w 0x88c0d041f9855a 0x329213bc277055b 0x1dc0fc801719a6 0x6145f44a5f99d6) (w 0x265c28f8910983f 0x201c52f801299a7 0x29cc6004a5f8056 0x27744ef89d10df2)) (q (w 0x15040d1856b0712 0x329419886ed163a 0x201c00982770756 0x1052539ca5f0056) (w 0x33c62f286b3091a 0x19467ac1b904a5 0x33c466385f10826 0x33de361801b0d9e))) (q (q (w 0x32f64af8cbd12c1 0x276c4c48bed00dd 0x2fb64518cc31292 0x276437c861f197d) (w 0x179c5f689e113a6 0x33dc5f6cb21197a 0xe241fe8a730d86 0xe6c137827304f6)) (q (w 0x15042b58113074a 0x329419886ed163a 0x7e440380130756 0x4c6758a5f0056) (w 0xba015c02b100e 0xe0a0fcc43707ea 0x1aca52fc06100c6 0x123420d4a73891a)))) (q (q (q (w 0x6442f4cbf8872 0x278267bc02f0836 0x7bc4eb4cf980de 0x33f6291890299f7) (w 0x2762451c8a30dbd 0x16ba67fc9d31556 0x17945fe43cf879e 0xff435987050bba)) (q (w 0x9bc13d8cbf0712 0x3c2680c07719ee 0x474050809f05c2 0x164c2d78137030e) (w 0x10ec2a08cbf0e62 0xeb41c0854919ee 0x340c36283ac9a07 0x1504384807700f6))) (q (q (w 0x27c66c4d038702 0xf3e1e883ce99b3 0x20645218be11289 0x258437c886310c2) (w 0xe8466c83891092 0x33dc2f183fd196e 0x164c1e78bfd00ee 0x1ec65f838907fa)) (q (w 0x2ab21e7c0770ad6 0x340c1d083cf0bc2 0xe241fe8d010e12 0x152467b85410ad6) (w 0xf3e03b83810056 0x164a382c7050dcd 0x275a5f0c6b30e42 0x218c40c89d11556))))))) (q (q (q (q (q (q (w 0x2c84555c9df0df2 0xff45f086cb1a03 0x9ec03d8cbf0712 0x1c141d6856b04de) (w 0x1dc1c083cf0a82 0xf3c38283ad0d8a 0x1aca382c3810a82 0xf2c3764be18e46)) (q (w 0xf261e485ae8797 0x1b9a681c7250dde 0xf2e1e787050796 0xf3e4e985b31989) (w 0x1062382c04f12cd 0x217e00a801110be 0x341e4fd8d058a92 0xe042a44d098702))) (q (q (w 0xf3c4248cde9a17 0xbf42f285e10bd6 0x217c2a085851976 0xec46858cf719b2) (w 0x33841fe8d09076a 0x338468343cf8702 0xf1c3774cdf8702 0x1bba1e3c72317c2)) (q (w 0x25c21e2c3d1078a 0x1ae435d896f1956 0xf461c48aab009e 0xe241e885e31a01) (w 0x1ae638f86e687a3 0xf1c1e28a9707a2 0x340c2a0856b0976 0x342c67b8cd910be)))) (q (q (q (w 0xf2c1e78cdf0762 0x338465f802b07fa 0x338c45743b18702 0x15ac35986cf078b) (w 0xf2e3d18aaa878f 0x266c40a8a2b16b1 0x27544ed8cf9139a 0x218c0d181f2879f)) (q (w 0x17c45f686f9164e 0xf1c1e586c3079e 0x177467241f38ad6 0x15ac1e543c78bca) (w 0xf2c2f08cb48797 0x19412981a3078e 0x32fc1fe81f3081a 0xcc408980730dda))) (q (q (w 0xe942a485410236 0xe6c1d5827304de 0xe04015838904f6 0x27ec5cf41f38762) (w 0xeae1c08ce10752 0x32ec1e3c0110f09 0xf2e1c08ce1188a 0xa9c1cc82ab1979)) (q (w 0x6fc2b586cf0d66 0x5403185410976 0x179c2ed802f0836 0x32fc1c483fd0bca) (w 0xf2c1d5838119c2 0xf3e01583b103e6 0x2ab21e8c6c50795 0x31142b583d10d86))))) (q (q (q (q (w 0xff41d583cb079e 0x7ce0f983b10712 0x7cc37683310a91 0x14220f9c3810762) (w 0x32940b183ab99b2 0xc2416d43b183e6 0xf3e33089ca8797 0x27321e8c3ab1949)) (q (w 0x27844cd88c11896 0x1c8e2418540881b 0x20042d986231985 0x31a449f48af9882) (w 0x278424c89da9183 0x2c741fb80748933 0x2aae2078cd493f7 0x2c9e3628aad913a))) (q (q (w 0x161464c8015115d 0xe941d48b27115f 0x2c9e2b5838907fa 0xf125acc7090a81) (w 0x68c56643c58ad6 0x19412983c50d86 0xecc13780730822 0xe241fe8b2716b2)) (q (w 0x1bb40898335100e 0x27ec2a0856b0662 0xec40158ca50236 0x22bc55643c583e6) (w 0x3322457c56b07fa 0x19436186cf010a 0x12ec257840f0822 0x15ac1fe8593113a)))) (q (q (q (w 0x20543308a90955b 0x200436188b3187e 0x161464c80151882 0xe6c1cf88af155a) (w 0x27ec2a0856b078a 0x46c19881130dda 0x7cc40383b1194a 0x7ce015838907fa)) (q (w 0x241a1cfc2b115c5 0xf164c583b18a3e 0x22be4ea862113b5 0x25cc4a282b10651) (w 0x277c674892a9523 0x12d45cd4aad92e6 0x27ec2a04acd8022 0x2b9c54449fb942a))) (q (q (w 0x2c9e13d861295c7 0x15025acc3811a09 0x33845938b59119e 0x33ec4e448cf8702) (w 0x218a593c9df13ba 0x25140a382b104c6 0x98e4b989df130a 0x7ca1e4c72b0791)) (q (w 0xeac2a24b5999d6 0x233c403870917c3 0x31ca384c02b03e6 0x120c2a4811d00be) (w 0x1d4362878497db 0x1c241da8bed081e 0xac0f988cf100e 0xeac3b843b596b2)))))) (q (q (q (q (q (w 0x233c40383b50022 0xed65ac802b03e6 0x9ee13d89ed00e5 0x1c262f285e10d05) (w 0x540178075100a 0x9ec309870b0976 0xe046708b9b0a82 0x9ee1da81f30056)) (q (w 0x8e411087070c29 0x1e12383c1f3076a 0x185403980750e12 0x150411084830e0e) (w 0xac6028a150472 0x1c1e40383b503e6 0x2d641d4858f173d 0xea640383b50e0e))) (q (q (w 0x120c2a483350c31 0x233e03a87848e17 0x178400e81ef187d 0x200c40988cf0bca) (w 0xac385840f00ea 0x1c1c5ac8acd03e6 0xea413d8807076a 0xcc402e80648057)) (q (w 0xac376836b06da 0x32c454f402b876a 0xd241a1893480bb 0x9ee17b82dc83e7) (w 0x1ca198ccf3134d 0x20449c43a98342 0x25121dac9671356 0x152a383c973103e)))) (q (q (q (w 0x19ec5c34335866a 0x17a420a458f8b1e 0x1c2e11086188cf7 0x12f2467c5e50829) (w 0x19844e744bd8b0a 0x195c4e24a9f938e 0x335254fca9f0cb2 0x2d6624185410b0e)) (q (w 0x15045c3c58713cd 0x1e458e4bed8702 0x32ae2a08be118d3 0xf444f34cb5988a) (w 0x172a1e8ccb50b22 0x4408e45cb8b0e 0x330e14e86b2997b 0x2d6421c85cb07a1))) (q (q (w 0x337e0d7894687a3 0x25cc4c2838d17f9 0x3396543887099c7 0x2a1c2a08c6918d9) (w 0x25644b488a698d3 0x33a621c85a498db 0x3d442588e701e1 0xb941798cec91cf)) (q (w 0x1ec25d81dd03b6 0x2840b280170b26 0x15240308063116e 0x32920eec4190702) (w 0x66c16e80c5116e 0x212c44e889105ca 0xbcc027484b99da 0x33b2448c97319c6))))) (q (q (q (q (w 0x277c448884b150e 0x17a44ae83fd03ba 0xac66a84390bba 0x15220eeccb507a2) (w 0x161458e85890756 0x77665a81dd005e 0x29f2425c18516f1 0x27744e488b30cc2)) (q (w 0xff44ef856b13a2 0x29f640c8c6c9123 0x32d40ee85dd1121 0x59466c41dd87a2) (w 0x2246652850907a3 0x2c4c636ccb513ce 0x2c9449841dd83ba 0x33e65f18070964b))) (q (q (w 0x15145f08681013e 0x1acc1358c5c99f7 0xe042848cfb0e06 0x19c4309861508c6) (w 0x2d642f4843903ba 0x1854009822a9a03 0x2143598591053a 0x10e468087190e1a)) (q (w 0x19c401589fd16b2 0x5c639470d83ba 0x27f62a488b70e33 0xe0403080630a82) (w 0x19bc3094b598832 0x1522680c4830be6 0x2012681c54107a2 0x31405e806517c6)))) (q (q (q (w 0x8ac05d80729a0b 0x86c1e34d0780ca 0x342630a8c8b1a0e 0x342433a8bcd0f09) (w 0x142468184690826 0x2f360ee8d0116b2 0x33ec2c48d0519d9 0x34266728cec9a0b)) (q (w 0x16246844d0b99d2 0x2f3468286991a16 0x34045ac84130a12 0x192386c70d03ba) (w 0x45e086811719f2 0x18c24489fd0e45 0x1c3433d85e900c2 0x59c05141dd83ba))) (q (q (w 0x1c3664586148cf7 0x14225e6c3490659 0x5f45bc4cf99a06 0x341605b88709a03) (w 0x3294284859119b1 0x1b2c4ae4d099956 0x32aa686c5ef1a17 0x7746864cab9122)) (q (w 0x34266848bec9a1b 0x1cc41c982ff05c9 0x32f4366887f03aa 0x305405089e70b0a) (w 0x1842f185410a92 0x10640178cbf0702 0x7bc4c1487f9a12 0x256a684c981130e)))))))))) (q (q (q (q (w 0x6ec16c4d0f83de 0x3434655887e9a23 0x30ca43fc1dd0056 0x56408e4d0d93de) (w 0x31ca2a3c5470b4e 0x18c30c8c151916 0x344e5c584190702 0x104c28485d719f5)) (q (w 0x7742fa85ef1a26 0x2f8c0324d1590fe 0x2f406285d7113a 0x34543638aad0a12) (w 0x17d42f78d130826 0x32f268ac87f03ba 0x1524030867902ca 0x120c20a87230c26))) (q (q (w 0x21c265ec5e31716 0x6d40d081f501e6 0x5640b0861100e2 0x2f8467d8681013e) (w 0x3114209843b0a12 0x345465e81dd0bda 0x58643f85450a82 0x1a0a0fac21b0c29)) (q (w 0x14245f08cfb00ee 0x21c2622c54108d2 0x30cc4a24d178182 0x206c05e88571a33) (w 0x1c342e28509100a 0x275c33e85b10c5a 0x25cc59189dd1392 0x163c1fe89e70b22)))) (w 0x17b421b81610872 0x21fc68a8cbd03ba 0x86f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1153060607526346949),(6,1387139475112747028),(7,188186834760201105790816354310),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,106663500726277),(16,145140366901257),(20,76775939702581303783628841),(21,1062977619862528191),(22,12080996517),(23,116561655931074),(24,13423018121),(25,8855247873136459685929),(28,131954281685163),(29,106663500767378),(30,113261375971486),(31,109414427410578),(33,113261375897751),(34,12396644407632502292552),(36,11275534473),(37,106663500726289),(38,126457663250626),(39,1144037462735388731),(42,1711436585461309493),(44,15089778950057228369924),(45,1342130966160039973),(46,76171182126788057450119236),(50,13691617436),(53,14942214005766452543494),(54,128657827389637),(55,13135225823437870047300),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,927843789497942074),(63,873790697559441448),(64,1080956278068961333),(65,1153060609002840245),(66,77380144857966262831554733),(67,13423149193),(68,1612350796187099174),(69,1035934577795940454),(70,1947341606001797778061369744162820),(72,14056689230934203318292),(75,209465488818238),(80,102265051635863),(84,11363487116369768685587),(87,4868332960049303093139618782683198),(89,10182981046451145187346),(99,77380107905914827313840288),(100,954848893111279762),(101,954862087519248530),(104,12765570287955625025562),(108,86871620378770),(109,100066162565266),(124,65798368007487139863547262943834980356),(139,589330793994154389098380648603),(145,14462675234789779685392),(149,8301904128512963543176),(150,11806208975238511067165),(151,69787045954232404243156014271750520836),(163,1720444882952659003),(165,210015244001311),(169,14094852773211150008351),(171,1072084487135500449676905406486),(176,41875712489184682347568367767863705786),(186,4612100382032457539620),(187,1769969080590188548),(195,864779649745649816),(196,1008928922883293336),(197,1008911880453079196),(199,195720317820963),(204,1085491219013312672),(207,855787295844130979),(210,139104865886272),(213,1720444883556851791),(217,10773132750418941878306),(222,98967523492005),(223,94569275629730),(224,103915929772194),(225,98967590600869),(227,1612349146650714147),(229,1324083581899038754),(230,195727364816994),(237,2832537686050201964323873003097296572324872360),(238,614091105974093059671572627642),(239,1035927981128999074),(240,69519950026403812748853411),(241,1035927981531652258),(244,927840490963058740),(245,869297544567750809),(246,8301904129062719357064),(247,69827377897575),(249,864790092890742843),(250,1071986469458272429),(252,128107333345477),(261,229253677752355),(280,208915598319661),(281,1342132618984276011),(283,4237642504136405637113980894198707373828341764),(284,1058467972921122988),(305,5152346115622312177296186131546132),(315,860290344910356643),(316,131405465313438),(317,824258248618221716),(320,16712073328),(321,4685936919366223913033),(323,231452701007907),(325,11215908654132681343016),(326,11216124826914795126824),(327,6166585413865649138679527527186440),(328,11216124835161333661736),(332,77378373727311667563667616),(339,864788446912544936),(340,1080961229026295973),(341,1121502422638174372),(342,842269348727128227),(343,1080969475564863656),(349,163425616528745694349412581380),(369,628946084140262221769155149892),(386,959372836119945369),(396,139653010751614),(408,16644735128),(410,8191340768108928786603),(418,2039934),(421,486442641329258546),(422,1711436584387567645),(423,4382515672016318803437522207894360869488869380),(426,208915598417965),(439,112163139592373),(442,139101912703165),(447,1459212463790161989),(448,14228742341),(453,8892407134146174632096),(457,9445746390017544257688),(459,193137991266184144307630505990),(463,11584848046354197815322),(468,7158124924003725639826),(469,117110471901339),(470,1144019871287689398),(471,140754468716763),(472,116558433779785),(474,76775644937549720843518036),(480,1720444883153936415),(482,116561655562324),(483,136353267695774),(484,9187491972985677930685),(485,846776247090618516),(486,1144046261780742239),(487,9298194910891220000875),(488,122608030015637),(489,8486511150050302632031),(490,881484038617951225741583335492),(503,314470926191660839755829436457),(504,13577312605487772573765),(505,128451984265228652957433923),(515,495455339551563849),(517,11953868503918762827842),(518,628949710917721065656746360900),(522,112163609419970),(523,1139547610761666747),(524,116561924366530),(525,116561924391109),(528,14056855885013754445856),(532,8670956120073295003800),(534,873797294629208116),(537,15532464787827211018276),(538,15532644931812305838116),(539,42374254146953908375853229299960660154),(545,1044948926493917320),(550,8892402629445357707420),(567,1053954476615459010),(570,1603328202158407701),(572,12765570287405265166362),(574,4169446090902021226537),(577,13624737989),(579,131956429430987),(587,1607854893543809118),(588,5152356033651507408396470558113860),(589,1657386792527847503),(590,4169459615445604016169),(593,4685981960308554997801),(595,563009331411722281),(597,1117021365884412015),(598,102266259726501),(606,71939388288306286689861830),(609,139103993340097),(610,1139522868595876012),(611,1711436585461260333),(612,111225861386506745001287753),(613,9187383865151929393302),(614,12396716465226540220488),(622,1080987069898670284),(623,1153058407294771353),(626,14499523693536048365572),(627,572019282264440900),(638,93090424349585941761245209),(656,8744810636617775857818),(658,136354475868312),(659,1342104577746755623),(661,1013431975908991131),(675,557140121142020499694236696722),(692,34714633592138496593140000773602784295535186591748),(694,139653010899039),(716,1947341606001797778061369811271684),(717,104466155413658),(718,1153045214564720793),(730,1751954682080706564),(734,76169411041232688092774554),(735,2039910),(741,1148550411231912144),(746,1080963974650781799),(766,1116998264529788969),(768,1067456478330593434),(788,1376296),(789,1703910586891928834940339568640004),(793,139653010849918),(794,5152326321277028228860542603477060),(803,16980517057),(804,138554573168874),(805,586854611093760847591421329563),(807,138554371817629),(818,13208350698567593484326),(829,1004390138414006419),(831,1144046262788374758),(832,112161730027669),(837,13134590733973505613865),(839,231454446207044),(849,1085497817425494176),(860,139104932954305),(863,237501088940082),(889,1153054010859135136),(893,14093884489946221781051),(898,76775054641739362137866324),(899,14020642490993509113948),(900,76775977100566077822804142),(901,1062978718233223341),(902,8781713157804248031390),(904,140204713058540),(908,8707921659766498492563),(913,122060489162949),(919,42208100647479886865194521586801508512),(923,14351864145614343290884),(924,14315015698961427202052),(925,14499438098204019703812),(926,8855473082259450224692),(927,14647012050793696116740),(928,572011034853228594),(929,14942159955973048942596),(930,14794631044877875544068),(931,15089787958356128956422),(932,572015983461122086),(933,3481897),(934,3547457),(935,126457663250629),(937,11363577187812560371741),(938,1878059875398467634),(939,11363460092572981239833),(940,77378373754336014710841499),(941,14610163604140780027908),(942,945862965437688236545420435550),(943,14942204997467551956996),(944,129660762420795607546544150),(945,14351918195407746891782),(946,3416427),(947,14610172612439680614406),(948,14646976031894496624658),(949,14499402079304820211730),(950,8892375602350102462600),(951,120410080764061),(952,14698537114),(953,3252501),(955,14295736477),(956,3186971),(957,1603343596932210761),(958,1720444884227596335),(960,127243058445614023782727747),(961,126034132625999394608021571),(962,1117005968963780754),(963,139101912670389),(964,202317723713553),(966,10810134324956612395012),(967,255037108223340089959562477572),(969,3252519),(971,3449129),(972,1711436584052072507),(973,15975132595802635272200),(974,3186987),(975,3219755),(977,16644915299),(983,233103042428978),(984,231453774987314),(985,235302065684530),(987,3416373),(988,3449141),(990,3547445),(992,3383611),(993,3416379),(995,9187564030580252770440),(996,495455339551440964),(997,900826588974825544),(998,959370087072440473),(1000,38387453493361539474391072),(1001,14130498728526183071776),(1002,3383643),(1003,3514715),(1004,3416411),(1005,229254751731762),(1007,1121513417821560985),(1008,3252549),(1010,195720250826797),(1011,23891640325),(1012,3187019),(1013,3219787),(1015,3318091),(1021,3383639),(1022,3449175),(1023,209463542431794),(1024,1053948976305422442),(1025,1144020968852832382),(1026,136352462291090),(1027,14698406047),(1028,1008912980031717472),(1032,3514721),(1033,1135013769598091388),(1035,3416421),(1036,3449189),(1037,3481957),(1039,1711436584052023349),(1041,197370860912702),(1042,1603343596931948585),(1043,3383659),(1044,15532428756830967447588),(1046,3481963),(1047,106664843034770),(1051,3481969),(1052,873803891698974784),(1053,227055728476210),(1054,954869784503271508),(1055,1603350193733214249),(1056,37782916638932699019886618),(1057,130857655943341),(1058,1387144423317872681),(1059,1058466323251159240),(1060,828761848514101396),(1061,1085491218744877209),(1062,11363757331797856657449),(1064,14056842373115293614154),(1065,1121498024120844312),(1070,14124589089193633536458116562071633924),(1071,64080669385445107446300827),(1077,37782916625420250870333460),(1078,1724175665335251888982071854546948),(1080,16644833432),(1081,1071986469458288813),(1083,230905831325756),(1085,31132348864501445294366740),(1086,1071986469458370735),(1087,5111781309714963978399797590114490),(1089,136354475270239),(1091,1657386792662081613),(1092,139103321989308),(1093,14124629654013445671652665942165471236),(1095,7859249836836194402440),(1096,8634080649623792820410),(1098,71938207566063035659657382),(1100,1139516821349032106),(1102,9371954918369550155922),(1103,1144037465621381295),(1104,9372026984762097533151),(1105,1711499815500619836),(1107,195720318378052),(1109,107603031895715890569510980),(1111,9372026982006338330733),(1112,14020381282763132608604),(1113,1603407919570575428),(1115,1004404981955256466),(1116,12175256455500821782597),(1117,109411956125732189210689610),(1118,7748737179928536761279703933476946),(1119,1121528811856863416),(1120,8634112153374935605300),(1122,14094177265709348806750),(1123,1612358492768493606),(1125,126458804101314),(1127,9187564044324349452482),(1129,1085498367852232860),(1130,8892402629444485013660),(1132,208915598368813),(1134,136901614280841),(1136,96718234826099056934559785),(1139,527418074038704356781139853448),(1140,96718677547956825762471984),(1141,2039825),(1142,9372022455321329320094),(1144,16711581748),(1146,13208364209366475989071),(1148,1720444882952658975),(1150,1058450378587496602),(1151,131403384914083),(1157,15034122392),(1169,4169446102448839639090),(1171,127248076626593098325008452),(1179,109963243069492),(1182,1835093),(1184,41875550224955185101863878434893578276),(1204,128655075287149),(1222,14020088499304699224117),(1223,15034122440),(1243,118479416146543790858043398),(1265,1711436583985127484),(1266,16644833365),(1267,16644833492),(1268,117111143178393),(1269,6752269527285920612488),(1270,1071986469458452675),(1271,3121509),(1272,196271215050844),(1273,14462598659850004201478),(1274,1582191371073917402547305542893572),(1275,1711436585125814325),(1276,1711436585461358645),(1277,8634076146023091626146),(1278,584378731162836105472412844188),(1279,139104127639708),(1280,195724143591522),(1281,1541626551262151142884897198227460),(1282,115708633757849303062952939926953771712516),(1283,1139513522209980564),(1284,1541621601013594069809542570573828),(1285,14499483139698522718212),(1286,1582216129875072045039775274549252),(1287,112162871140533),(1288,1071985916615409820),(1289,1139541013624758459),(1290,122060489056403),(1291,986391685037809818),(1292,3481959),(1293,140754468577483),(1294,563010433741979690),(1295,4612181473215237333045),(1296,1630371791967707210),(1297,1630365194897940522),(1298,2711877),(1299,1342104578082299938),(1300,195720318345252),(1301,3383655),(1302,140204713017569),(1303,196819762864207),(1304,4685954936513512489010),(1305,195719982514212),(1306,3383679),(1307,13171538251021392715817),(1308,122060489056415),(1309,11806208974138999431207),(1310,9445818456959444656288),(1311,14093884482799194873915),(1312,210021687222334),(1313,3416445),(1314,14295867587),(1315,1724940787072729136),(1316,1139515171880214682),(1317,77380144655278989221634208),(1318,4685896368825286697001),(1319,1720444884227965007),(1320,210015244378174),(1321,14295867593),(1322,210015244238879),(1323,139104396091548),(1324,210015244394575),(1325,1616862092798517345),(1326,886427939687426135477235540066),(1327,1135019818925662394),(1328,8301904129062719373460),(1329,210015244525630),(1330,1612358493171146790),(1331,196819494158374),(1332,196819964190790),(1333,1612358493171146822),(1334,235232183879171737600011665414),(1335,1062978719374237898),(1336,37782326334113491792052260),(1337,77380144857966262630260912),(1338,1720444883556876367),(1339,140754468479157),(1340,986392784549527699),(1341,210015244476478),(1342,1896144098198265924),(1343,11585118262331840045082),(1344,172876403910419723494068121908872589918212),(1345,1612349146651181129),(1346,1612349146919657545),(1347,14295670937),(1348,1720444883825385534),(1349,13171245515396144726036),(1350,3137917),(1351,210564866211932),(1352,94909827262577441050689562),(1353,9445818463007429755055),(1354,210022760964190),(1355,1139516820946329748),(1356,8301904120816382165128),(1357,1153045214564720797),(1358,470968576149796767899684002923542193684484),(1359,1080992568865448047),(1360,72542707243241762295095399),(1361,1711436584052072501),(1362,208915598762076),(1363,7343049350197241128486661276581930),(1364,10883876259756947587076),(1365,1117015867185995971),(1366,9372063014105919160488),(1367,208915598762044),(1368,195720251088973),(1369,210015244574799),(1370,1711436585126076501),(1371,1711436585058926652),(1372,14698496095),(1373,14351940706808008589316),(1374,1603350193397932105),(1375,77378373745326066475860128),(1376,959372835851509917),(1377,1720444884228071515),(1378,196271215042620),(1379,210015244632161),(1380,1720444884228071521),(1381,1612358492768493638),(1382,8228234248008869593235),(1383,1062978720179380399),(1384,1720444884026400799),(1385,136902218104978),(1386,1720444884228071518),(1387,1612420071593664610),(1388,13577312605488510672937),(1389,1603338096756564009),(1390,9187325324954648723604),(1391,11363464596172608708628),(1392,13020446866),(1393,1616862092395864126),(1394,3449191),(1395,3137895),(1396,195728975347780),(1397,230905965559902),(1398,77378373754336014173970581),(1399,1603340847884443689),(1400,12765845008632473411666),(1401,1612350796187099206),(1402,1071985916682657955),(1403,1630365194897940554),(1404,4686036005155968368732),(1405,4686036005156035477596),(1406,210564866080828),(1407,628946084214071732560241180846),(1408,15975150614599996686372),(1409,230905831194684),(1410,1603398575265251426),(1411,14295793685),(1412,9334926305739763105938),(1413,196819964190793),(1414,1720444884026400827),(1415,4685981958111276613694),(1416,129758144053359),(1417,139104396083425),(1418,196828621234246),(1419,11363464597822077575204),(1420,851282594758877330),(1421,1139543212782231701),(1422,128656686538949),(1423,32644797429120939409686569),(1424,15705358435),(1426,102266796671027),(1427,1144052860462170342),(1428,923343489412317364),(1429,981897982089142466),(1430,131957302050973),(1431,864791192536604731),(1432,14094177263506634424379),(1433,210015244632155),(1434,37783101322573157069455401),(1435,196819964190758),(1436,72846562326919315621159088),(1437,119860995194963),(1438,130305551278274),(1439,5152356033651507408378877432889470),(1440,905331286368460871),(1441,1630397080936497259),(1442,500955134281426225119985460445264598589538),(1443,7121271961105254744200),(1444,77378373754335464955224224),(1445,210021687222382),(1446,1058450378654703779),(1447,1720444883825385566),(1448,14093884488297558581339),(1449,210564866211900),(1450,8560226109437798326425),(1451,1711436585126076507),(1452,71335294313382644645642426),(1453,1044949476249239623),(1454,1044945623596015687),(1455,1044957722989633672),(1456,116560313409685),(1457,1153058407294894249),(1458,1117015867520950365),(1459,140754468479163),(1460,12212086874558538317828),(1461,1008926177526521949),(1462,11363613216609780801565),(1463,132507057873052),(1464,139104932946113),(1465,1067482319001313434),(1466,1711436584051974173),(1467,1711436584387518493),(1468,1085491218744877216),(1469,1071986469458534605),(1470,1058450378654703789),(1471,12175729348854992699467),(1472,122608164495519),(1473,71938096872088344611627174),(1474,7416419872882147139732),(1475,1148554259388391636),(1476,8560226109437932544153),(1477,1062978720179642575),(1478,9445818460807802511536),(1479,1071986469458632911),(1480,38387564223372722646269993),(1481,1153045213625196697),(1482,136905372475561),(1483,96717644530288698296016921),(1484,1582171564033141253508066162376710),(1485,120410080764051),(1486,16711942240),(1487,113261912899742),(1488,1153054010859307209),(1489,16711843924),(1490,16711942356),(1491,123159530913850),(1492,1835220),(1493,1878054926186668085),(1494,16913473660),(1495,1736788),(1496,15121510078609214046209153087049875460),(1497,104575662488404121520398365),(1498,17047691390),(1499,114859537981652103437107245),(1500,1153060609472340074),(1501,228706942304350),(1502,231453775011890),(1503,1153058409375342745),(1504,21103076649220553042591711637287256068),(1505,140754468823221),(1506,140754468872379),(1507,38386973733882840616443929),(1508,14647124667723489001476),(1509,3137883),(1510,94905288791508336031121434),(1511,918837140670292132),(1512,1878054926790713394),(1513,1062978718233223331),(1514,1785946),(1515,72845197051658138817970329),(1516,11364153649114619723812),(1517,1139515171880214698),(1518,1819479540909793314),(1519,8560325192478562525320),(1520,999919528095203486),(1521,1071986469458256035),(1522,107605761446326966176481300),(1523,8486367034861421453376),(1524,6789221562228831101064),(1525,94908868180439524536967218),(1526,1148554259119898821),(1527,197370860912737),(1528,1711436585126027349),(1529,14462751801482010001480),(1530,1835104),(1531,139653010145365),(1532,2039815),(1533,17047150718),(1534,76776087821563468091785278),(1535,208915598639181),(1536,195721459228708),(1537,140204712927420),(1538,129207516225731),(1539,64080005230588764028600466),(1540,2080894),(1541,1711436585125814331),(1542,1711436583582269469),(1543,1711436583582310429),(1544,633898146676441610717519790248),(1545,98966449619093),(1546,14698496159),(1547,140754468872427),(1548,96718751479049958145302553),(1549,70124486750212318741995656),(1550,14021128878653820608619),(1551,68009198625297740562899080),(1552,1720444883153985567),(1553,116561924382917),(1554,1720571878760570927),(1555,14295834819),(1556,6491123774564741343056225133461536),(1557,17114595480),(1558,1071986469458370723),(1559,139104060137653),(1560,94569476980901),(1561,1711436585125765173),(1562,1720444883556900943),(1563,810737553594581141),(1564,138552693194849),(1565,959351393294139539),(1566,927847088032825408),(1567,1035941175671111782),(1568,1135020367473262716),(1569,9298023808193998979221),(1570,345766766418777594156660032758573465878714),(1571,8560118005444689322021),(1572,4612172461069388365874),(1573,495455339551465540),(1574,1715941283325288507),(1575,4686036004055584088123),(1576,628949711139100025439022284924),(1577,10994736877532027912235),(1578,1630414673927848043),(1579,38387453497865138430525490),(1580,4686036005156035239995),(1581,10404224894390134603803),(1582,864788446912536744),(1583,8855247873140889280564),(1584,101716705083529),(1585,7674750867053080813721),(1586,77380144848943669944123561),(1587,1085491220154228896),(1588,4888640138428706824236988341199029),(1589,8080592741425252483229),(1590,9150639026032743063738),(1591,7637866384454172639403),(1592,860289794953273506),(1593,8707921659766498492578),(1594,4685968447312394436646),(1595,1139541563380416668),(1596,1067456477927940244),(1597,855787295844180131),(1598,139104395993275),(1599,614082641869839596455638401188),(1600,1139522868595875996),(1601,139101912670395),(1602,112163139592379),(1603,65893504672012992762839186),(1604,8892380105951139209376),(1605,1058459173606678686),(1606,7674750867053080805528),(1607,869298094726373530),(1608,140754468872373),(1609,846777897163497635),(1610,1139539911093215405),(1611,34156213169748530847621156),(1612,1144027566728003710),(1613,60453117100285434277314708),(1614,96718677547956825762471968),(1615,1071986469458632899),(1616,7010591510958125162646),(1617,1541606744221375002852857072451588),(1618,128657558904986),(1619,13208350698567593484329),(1620,1135019818724311220),(1621,1053962723623739578),(1622,8892402629446632571036),(1623,1607854893543809121),(1624,138554573144173),(1625,139104060276923),(1626,1053964373293834426),(1627,76776087785534663959494724),(1628,131956428636245),(1629,1117015317832958159),(1630,4787230568708710723491590441484457),(1631,128107333427397),(1632,76776124715054914449703099),(1633,77380144857966262831554735),(1634,628949711139100022133775679556),(1635,1121499673456353443),(1636,5152356033651507408396470557851716),(1637,116560715472954),(1638,64382827035356422594650261),(1639,139104060276929),(1640,131955623329875),(1641,16644636824),(1642,16644833480),(1643,628949711139082007739427618984),(1644,102265185853589),(1645,1085491220154228929),(1646,8855274894738653503546),(1647,1135006070465699877),(1648,120410080796831),(1649,5152356036069359047608135781965892),(1650,136354475974837),(1651,72846562344933714600403120),(1652,9445782428162425692357),(1653,129758144225455),(1654,9372063005309826138280),(1655,594281949503797045160649211972),(1656,5192913425520954092845508001808560),(1657,16644243541),(1658,71333560148283137287602339),(1659,7822320315492702863515),(1660,120410819084474),(1661,39549320105166630940858935885048529045),(1662,837753100084879418),(1663,107603696185707707914534980),(1664,1085491218744877215),(1665,120410080755861),(1666,1117015867185602707),(1667,527424119110546807894410805397),(1668,9298240003516906070080),(1669,2031847),(1670,1607853793696243765),(1671,1080963974650896487),(1672,846777897163530409),(1673,584378731457984016150062186682),(1674,41875712489184682347554844874152296616),(1675,1117015867185668245),(1676,14020642487691283103803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466373,get4 s2466373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe04030806313f9 0x2a8464c458f8832 0x446208c3f0026 0x17562ea89568cfb) (w 0x10dc4508b8f0b25 0x21fc68a8cbd02c2 0x345c28449fd83ba 0x2a862098be300ca)) (q (w 0x2a8444e8d050a11 0x27f403c80770d06 0x17b40b084370b1e 0x21fc0ee8d15197a) (w 0x169c0ac8be082c3 0x15042a284390702 0xe0221bc5870e46 0x14222c7c54117c2))) (q (q (w 0x1c3430a821b1a0e 0x1b2c417421b8cf2 0x104c10d80110026 0x7746898cbd0bea) (w 0x21fc0b0858f0b0a 0x184c13a86188b1f 0x10dc2c78b26905f 0x14aa2c7c1dd02c2)) (q (w 0x162439185450872 0x151a0b0c1610b1e 0xc6c424458f8b12 0x1c942d1837d01da) (w 0x5c37386ed0d96 0x10ec2f1811d0142 0x1064017806100c6 0xdf417a8ca08637)))) (q (q (q (w 0x1b9c37687250d9a 0x18403185ef0142 0x224420c885f0636 0x161458e85491a06) (w 0xac65a8c6d0b0e 0x164a050c16103ba 0x2e2c6898be10d8e 0x27401d431b8142)) (q (w 0x333c3818734813b 0x2d6420986e717c2 0x5840ee831b0bda 0x1c6408e431b8142) (w 0xe0403080630a92 0xf1a08ec0a10832 0x340c23185850436 0x28418d8be10a12))) (q (q (w 0xb9c131421b823a 0x17bc63b827903fe 0x92412682430436 0x120c03287870876) (w 0x294681814108c6 0xcfc2b585850a12 0x4743768be10986 0x774050831b086e)) (q (w 0x1c0467d40a182c2 0x1e458e84630b22 0x30541c085090dce 0x151208ec1610142) (w 0x47439a85890a56 0x1bb41ba84390dce 0x305458e84630906 0x5840ee80a100f2))))) (q (q (q (q (w 0x4763c681b28143 0x1d620b0c14115d9 0xd3c4f9413b8276 0xca4130821683bb) (w 0xea43414217865a 0x150210dc61504f2 0xe12131c4690b0a 0xbd416c431b8492)) (q (w 0x1f40a38c98865b 0x2f9c4c1434f987a 0x86e645821a8753 0x29ba21bc29504a5) (w 0x304284452b88d2 0x1a6434d85aa8b23 0x16242a2811702b2 0x16ae2ea86f48b47))) (q (q (w 0x277a2eac4e11355 0xe344c047019106 0x157c4b3470392da 0x24fa38cc97512d6) (w 0xea437a47599866 0x2a3458643a9828e 0x31343cc478d8f32 0xb6418680c890bf)) (q (w 0x157c4de487f85be 0x211449f49fd93b2 0x282537c9251302 0x340c16f4aa18d82) (w 0x20bc2958afe95db 0x2c8e040893095ff 0x2c745acc07919b1 0x25325c7cd03194a)))) (q (q (q (w 0x23864ad891911c2 0x19fc2c2827d0cf9 0x5c30c858f0a8e 0x2bb40df819d0336) (w 0x18c0308a5f055e 0x22da2a3c3810832 0x340c2a48849002e 0x17ac183872b19d2)) (q (w 0x32fc550802b0a8e 0x179420c80610702 0x28401785e10bd6 0x17459787188a8f) (w 0x2c8459f895f1282 0x68c0df819d0c32 0x18c52f86c515da 0x1b7c53e885480bb))) (q (q (w 0xcfc57f8cb112be 0x163c68182da8b1f 0xe0402e86c5060e 0x1064550854707fa) (w 0xbc2f085eb0bca 0x2c8c4a5405d8142 0x2a842a3c6c512c2 0x28401785eb0bca)) (q (w 0x1b3c1c9405d80ba 0x31454384390b1f 0x10e6050805d0a12 0x1cac1ee824705b1) (w 0x19421c830706de 0x284284802b018a 0x17ac2a3805d0826 0x340a21cc0a11542)))))) (q (q (q (q (q (w 0x142421c85478906 0x17942a3443980ba 0x28402e85090872 0x22744508be28873) (w 0x2f421c8aa1188a 0x104c28480c500ca 0x1742848b8f00ba 0x17ac550843919ae)) (q (w 0x1c433e44398142 0x33e22a3c07300ea 0xf4c31a47198906 0xb8e24c8c5105c6) (w 0xf4e02e84390e31 0x227a21cc5e50e31 0x10e41e9449980f6 0x28436180a100ba))) (q (q (w 0xf4e36786e680bb 0x1a0a02ec0a100ba 0x32b2050c613105e 0x7ac60344398ce2) (w 0xab400941eb86ba 0x18d632b895a855b 0x275445786551669 0x27344ed892f1312)) (q (w 0x161c2a0471993c2 0xab40e7867c9093 0x4642c48542913f 0x19fc25e889e9143) (w 0x21242a38bd3036e 0x7e465f8b9b0bde 0x1741c088a1185e 0x227e5e988049093)))) (q (q (q (w 0x4c15681d712b9 0x2e6c2a08585100a 0x22be02e83811142 0x27443308aaf1395) (w 0x215c2a0856b0dea 0x172440a881b146a 0x67419b833f13be 0x22bc59081a3037e)) (q (w 0x21242f485cb113e 0xac1c08b9b07fa 0x1746178cbf005e 0x172e4f3841900c6) (w 0x212600981d70559 0xab447f826d0d65 0x2b14459426d8026 0xe045cd889e915f))) (q (q (w 0x175c13e489f80ba 0x4c0ec8223125f 0x7425188389283 0x16144a0807f1002) (w 0xabc39889df19d2 0x1cc62f185dd07fa 0xcdc5cd819d03d5 0x1cc11641eb86ba)) (q (w 0x1cc41ae833703d6 0x2e6c450889f17da 0x174617802b0702 0x172c20c806300c2) (w 0x228a0f5c9e7005e 0x17444af88211486 0x33bc13e81c503ae 0xd7438c82af153e))))) (q (q (q (q (w 0x19f41118337067e 0x2f4c590867f097a 0x30bc36088a10a8e 0x145440441d79736) (w 0x67443f42af907a 0x195456c45cb866e 0x27644e989870e33 0x20cc451892d1396)) (q (w 0x171440d881710ae 0xcfc1ae8b211962 0x75c1578bd30b96 0x7ac2f285eb0bc2) (w 0x32fc0fc806100c6 0x30bc1fe8419005e 0x17401583811736 0x151c2c389fa83af))) (q (q (w 0x19419b8221043a 0x3142f68413141e 0x87440241eb817a 0x7e65078065066e) (w 0x142405e80c50826 0xcdc16a81fe855f 0x4c11181cf0536 0x161440282d5836e)) (q (w 0x17cc0188723182a 0x2a1c0f582af0906 0xab20f5c509017a 0x161440281b703a6) (w 0x120c2fa8723182a 0x7ac28480bd055e 0xac02e81d7185e 0x1a9c14e8392855f)))) (q (q (q (w 0x20142c289410026 0x10543918c15091a 0x7ac15785dd0906 0x2a1c02e8c2f0056) (w 0x75c28480bd018a 0x7e4209852483d7 0x142406280bd03d6 0x1740eb802b150e)) (q (w 0x19463d854683d7 0x7e620985e5141e 0x88c19b835d0b1d 0xaac1c942af8026) (w 0x151c2f38727037e 0x18c2468585055e 0x120c20a8723182a 0x2a1c02e8c2f03f2))) (q (q (w 0x2f4062802b0d82 0x1b0c0eb81eb0a12 0x1b040fc41bf83d6 0xa9a0fcc0bd018a) (w 0x1b3c3698cf11692 0x164c03d84bb0bce 0x62420a8063182a 0x1b045e98cc9018a)) (q (w 0x7e4391856b0906 0x6fc543802b0a12 0xff402e81d7185e 0x1c8c360889d03d6) (w 0x7ac617802b03f2 0x142405e81bf00ba 0x6260f586c303ae 0x18120dfc2290679))))))) (q (q (q (q (q (q (w 0x27f44d241d78eca 0x7e60fb827c83d7 0x2baa157ccdf1259 0x6bc2fe86610866) (w 0x172e2f0802e8b1f 0x1cc64ad88251231 0x200a404c21d0341 0x20e600e880109ce)) (q (w 0x76615681d90025 0x15ac36388391976 0x2e6c60a85410386 0xbc1c080630bc6) (w 0x1740c483fd0832 0x27ec2b58838805f 0x1764404483987fa 0x19410e8337049a))) (q (q (w 0x329408985f50826 0x88c0fb892e8bb3 0x74c2c2801303b2 0x2b5432b8a4683a7) (w 0x1c8c0e98cd483ef 0x1b1c41c85d90bc6 0xbc65281190236 0x3352017c05d0056)) (q (w 0x70c0ec81d38b0a 0x2e6c402841500c6 0x120c60a81890bbe 0x17401785dd0e46) (w 0x17665cd8804805f 0xce22f1ca151009 0x88403285090282 0x185424483810a7e)))) (q (q (q (w 0xac2f185d70bb2 0x1bb22ebc02f00ba 0x46419e45e386d6 0x175c11480130beb) (w 0xac0178b8b159e 0x44c032402f80ba 0x175e2a085450912 0x1744fd806d0bb1)) (q (w 0x20e6364895c8d8f 0x21fe4e888af13b9 0x2c9a44ec33f07fa 0x175c10e833706d6) (w 0x228654f86f4913f 0x213c40c8a3500de 0x104c65d406f90aa 0x88c0328013125f))) (q (q (w 0x228c19f8337043a 0x15ac1fe8cb700de 0x73c0fc88489283 0x33042c280130d9a) (w 0x250433f85ef0666 0x1b460a85490226 0x1b1c41c85ed113e 0x1bb4015805d005e)) (q (w 0x152460a81131282 0x1b1c015889f00da 0xbc2f6883900ba 0x27243308a1e83f3) (w 0x25144e889dd130a 0xcdc1b5835f13be 0x15042eb8449043a 0x17436381890056))))) (q (q (q (q (w 0x21fa424c02f1072 0x24bc032489f867e 0x67c0de821d055a 0xac2f9889d066e) (w 0x44c60a802f0d8e 0x174424806d0a92 0x22bc4f041bd8312 0xbc44e42ad93aa)) (q (w 0x88c0e98012913b 0x6f42f4889d066e 0x30540fc86c70056 0x6f602e884900da) (w 0x2744495858f1391 0xcfc1b189df128a 0x624376856b07fa 0x174424802f1072))) (q (q (w 0x73c13e402f837a 0x17a463e8cd4839f 0x7e402e81bd005e 0x2bd447f8012805f) (w 0xcdc50a824d100a 0x4642a084690056 0x17411c82210a8a 0xccc30c41bd805e)) (q (w 0x19ec56641d38a92 0x89c0328141100a 0x14fc0df833d0442 0x60c5bc41f983a6) (w 0x19ee29f83388b1f 0x6f402e802b0bb2 0x32b454a8c988bb3 0x2d342ec44398872)))) (q (q (q (w 0x1766017805d0056 0x17640e9848903f1 0xbc02e802b037a 0x18c0308438805f) (w 0x1c8c2b58c15119e 0x205451a807500e6 0x62421681af1466 0x1fc2ed808b07fa)) (q (w 0x17942418b9b0bce 0x1745a6802f00ba 0x1b0c2a340758056 0x2d34017867b1736) (w 0x1b0403a802b00ba 0x1c242414075805e 0x1d45be823880ff 0x1d602e802b0dda))) (q (q (w 0x321428481410b79 0x624244853f0702 0x1740e9802b00ba 0x22e01783d300ea) (w 0x11a4039807f0c29 0x1cc0ec821a80e7 0x1224467846900ba 0x464199824d0d82)) (q (w 0x28542a085450472 0xbc02e80750116 0x1d65cd8ad280e7 0x1fe37a866112b1) (w 0x255c18c892710c6 0x4c362858512be 0x176c03a83370446 0x15ac1fe85e50bce)))))) (q (q (q (q (q (w 0x8da045c06d182a 0x13cc42b88330992 0x172c40d88170f96 0x18842a388ab0bc2) (w 0x204c00e88030cae 0x14a4400801f0096 0x760368b9b07fa 0xf5440a8a350eb9)) (q (w 0x331403786dd03d6 0xb8c59085eb0826 0x4c2c286c31962 0xcdc10e822300ca) (w 0x15ac1fe808b003a 0x1b42a48113182a 0x31ec2eb401d8d82 0xac376801d13f6))) (q (q (w 0x1cc017805d0312 0x7e0368074803b 0x782025c72904d9 0x12c03d806f8d8a) (w 0x18c24683870386 0x30542f385db119e 0x1b42a483330226 0x624017801d003e)) (q (w 0x33fa00fc07300ba 0x218440c8a431146 0xab454f86f510c6 0x15ac1fe801f1642) (w 0x74039833f0d86 0xf4c01786c1005e 0x17ac037401f805e 0x1b0c126807b0e46)))) (q (q (q (w 0x27ec2eb8b1d0666 0x7400f85410a8a 0x76017805d00e6 0x3054295882f0029) (w 0x9d45398064803f 0x12ec359402f8432 0x8fc19b404b895e 0x9ac017404b8096)) (q (w 0x1760d7892a805f 0x2602037c8af079d 0x230433089cb06a6 0x2054413860480e7) (w 0x272445986230cc2 0x2c841fe89dd13a2 0xac4ef83370412 0x22e0ea827c80eb))) (q (q (w 0x342c1fe889f00e9 0x1d600e83f7003e 0x6261af8219086d 0x27444eb8497114d) (w 0x70e55589e6837b 0x1d600e80750b0e 0x44c03a85e300c9 0x76600e83f70a92)) (q (w 0x104465d8c7d0b25 0xfdc03a8c1503b2 0x104464041d9803a 0x187c0de41e18dda) (w 0x247a0dec9d113ae 0x279a0f5c939035e 0x15ac0de41f998fa 0x7640dec3fd13be))))) (q (q (q (q (w 0x2e1c00e83f7003e 0x1524089807503c2 0x257203ac01d07ee 0x17cc15283db05f2) (w 0xf8414e801483b3 0x251210dc72d0b0a 0x188c17988a7146e 0x27744e8892b12ba)) (q (w 0xb9c0ec85df12e6 0xbcc4ae41d98e5e 0x1cbc0ec85e919da 0xd0c4c441d98436) (w 0x86e4bb89e1055a 0x22dc0308cab0835 0xfdc00f85490032 0x86a111c01d00ea))) (q (q (w 0x76411185dd19c6 0x4dc60a8b1907fa 0x7c2a48019116e 0xac00e807507ee) (w 0x741fb801f037a 0x161c0e1801c837b 0x2c6437641bd837a 0x1d40de8549182a)) (q (w 0x1d600e83f70032 0x15020decc890b4d 0x1d600e83f700ea 0x77c354869b1705) (w 0x104436285af00ca 0x1c9c2ed85e70036 0x70c65f85ae8387 0x16242c280150e4e)))) (q (q (q (w 0x70e1fb85490226 0x2baa0eccc85066d 0x2a1c4af840d124e 0x1acc32981d9030e) (w 0x1b1403282970432 0x76639383fd0822 0x145c4c988af1331 0x1b1419b833f12a2)) (q (w 0xff40e185a103b2 0x176c2f385e50ad6 0xbc01586c1105e 0x1c9c1fb85490226) (w 0x16242c2801500ea 0x1464482402f803a 0xfdc67c41c38a2e 0x76467b854883b3))) (q (q (w 0xbc2c485e507ee 0x1c9c373801d00ea 0x1b4c1ee402f80ea 0x1943948c850546) (w 0x2564039806e83b3 0x257c49388630dea 0x283c367804a80df 0x179c2b5859300de)) (q (w 0x7644b086f10bb6 0x7c017802b07fa 0x1d43628c150d82 0x1524089841100ca) (w 0x17944c7801d07ee 0x1b9a015c02f00ea 0x1d4015802f8e36 0x12e09d88b68057)))))))) (q (q (q (q (q (q (q (w 0x106c03088b70a91 0x7c0158caa80df 0x64037801d07ee 0xfdc01580750bca) (w 0x9ac1ee402b803a 0x343c4af406f866e 0xd74183806e80e7 0x32c459085c48277)) (q (w 0xff445088631032 0x15ac36286c312c2 0x25542af895083b3 0x7c0ec807483bf) (w 0xae00e83f70056 0xaa0ecc5eb131d 0xf4c2a080750d82 0x7600e83f700ea))) (q (q (w 0x27744b9834910fd 0x1b844ee402b928a 0x866597896080eb 0x86e4c283531289) (w 0x2b6c4a2422390fe 0x152a11bc9c91256 0x2742136c0150232 0x19213ec9c91596)) (q (w 0x119400a4297810a 0x11a43398612855b 0xc6633a887c85c7 0x67e1af819f1011) (w 0x1504089845f00c9 0x2a3c37b43338a8a 0x33ac0b483c686bf 0xf4e54f86f6879f)))) (q (q (q (w 0xf6e2a4860f0675 0x3214647440d990a 0x106e3f589b68823 0x10b61a482b1064d) (w 0xc9c37b82091621 0x143221bc7c510c6 0x2b945654439818a 0x119624d84a5106a)) (q (w 0xea244c5bb0b9d 0x20b4432448d81a6 0x126e2c48544892f 0x13264b6866112dd) (w 0x141a295cc550a81 0x740c3844101ca 0x6f434f8159026e 0x14fe2a284db1742))) (q (q (w 0xcda295c7650a55 0xb0c18f89330732 0x181427c82090fb6 0x2a9455781eb067e) (w 0x290c3b283d51802 0x102a18fc623102e 0x189c29343d58fc6 0x1422a86030c12)) (q (w 0x7428240058ed6 0x2e822a5c69f09f3 0x4dc0c345bd8e42 0x61451e45cb82b2) (w 0x176e63485048bb3 0x163f5879f0009 0x177640b8a431839 0x22e22f0c50f1595))))) (q (q (q (q (w 0x8ec09a849f16d2 0x22cc5578a210902 0x218c40c8af91802 0x1bd443087651486) (w 0x19ee25088b88c43 0x1712041c7210105 0x2a02354c4090c6e 0x90461846c7981e)) (q (w 0xff4574801c8e13 0x1d762b08bfe8e5f 0x30323b5c72f0a09 0x118c249480186b6) (w 0xdc01a85d29007 0xde31e8802806b 0x192404c22100c9 0x18fc04248139536))) (q (q (w 0x21626d872d1026 0x2cda424c4850b89 0x282a0e4c1c90cda 0x7401b487d8d52) (w 0x44c40440378c7a 0x283c404c339066e 0x22765b7829690ff 0x76c359826b0c2d)) (q (w 0x227e3f984cc83b7 0x1be21a6c34d1781 0x305a451ca751782 0x1e1c37648ab8e42) (w 0x202464a84c4915f 0x118c26b8492898b 0x2dc01f48b78c76 0x14fc0c3870d0a0e)))) (q (q (q (w 0x1cb409b8159003a 0x98c602869f0d32 0xfe2a28ba1037a 0x124a0c3c3891011) (w 0x233e26b82638826 0x192404cc851011 0x4f428444398872 0x2416062850891ff)) (q (w 0x33d2206c1130819 0x4643c2421f843e 0x11a411483190676 0x28546028541100a) (w 0x100c3c04319941e 0xadc22c873b0f1e 0x27cc41d87eb0572 0x2064354858309c2))) (q (q (w 0x215442784a90cda 0x225c29486e10f1a 0x17dc2d888f7119a 0xca23c2c9730686) (w 0x27cc0a8832b18a6 0x20fc3af8a0b0f4a 0xd52493c8170f86 0x27ca497c83f13de)) (q (w 0x294437b866d0b06 0x25061c688f7119a 0x2b940e48581124d 0x282c4a0886310c2) (w 0xd0c3c285670aca 0x225c18c8973071a 0x24bc2fb88f7119a 0x27bc55a49278ad6)))))) (q (q (q (q (q (w 0x262631b86a912df 0x249e4ee8927134d 0x249e49384d7006d 0x21fc18c8585079d) (w 0x167a18cc4db006e 0xf3e4f984cd02de 0x25741d383a5078d 0x282c3fc83cf092a)) (q (w 0x20440e48c0f00b2 0x21844338ae51486 0x225c1c486f910c6 0xf3e2af88f7119a) (w 0x22c20edc73303b5 0xf1c43081191486 0x194c33986750dea 0x18c23184d703b6))) (q (q (w 0x157c4c483cf10fe 0x10bc3428319137e 0x27744c2892f0b62 0x10943c041db9256) (w 0xae415b873f0806 0xc662d884e10fb6 0x116424f866b0b9d 0x1643ad87f10632)) (q (w 0x218c430856715ca 0x313c0a3885f0c6e 0x24bc49381db12e6 0x233444b8529130a) (w 0x27742d8892b11ee 0x25720edc9a70bee 0xf1c0be8319957e 0x21415186730cea)))) (q (q (q (w 0xdc1b7872d1026 0x19d466143cf89b6 0xf3c2c48585078e 0x25ba1e7c4db0e5a) (w 0x279226bc83f0c72 0x17cc4d381db079e 0x109c2e741db9392 0x14140ed43cf8cd6)) (q (w 0xe3c36341db803a 0x204e42a812f0d8f 0x100c15a80b103b9 0x10cc3d882d30392) (w 0x16c440987b915ca 0x1d2058c92f035e 0x1d62b286a913de 0x16042c184e10162))) (q (q (w 0x225c4c2821b0bfa 0x27742d888f7119a 0x16b2058c9a7128a 0x19cc33a83c702fa) (w 0xdc058872d010a 0x1c042b5892b09b6 0x100c15a8a048163 0x10cc14387b105a6)) (q (w 0x29d440941dd8f72 0x1d42d881dd10c6 0x23dc466889709c2 0x24bc4d389dd0b62) (w 0x1d64c2821b0bfa 0x25140d789dd1392 0x61c37c41dd9256 0x61e26d8037190a))))) (q (q (q (q (w 0x8dc15a880110b9 0x206414387b11486 0x233444b886310c2 0x25144e485b111ee) (w 0x61c0148972846f 0x1aa411b41878df2 0x61c4318819107e 0x27742d8892b09c2)) (q (w 0x2c40ee89a7128a 0x2c60ed85f31392 0x279a0c3c14b0b3d 0xcd430b40b18162) (w 0xe941e384690ce6 0x327c40241db874e 0x28e41e341dd95ea 0x28540ee86730cea))) (q (q (w 0x13e405841dd83b6 0x8de20e827c8163 0x329c0e3800513e5 0x2b943d88765118e) (w 0x2a24204886310c2 0x16c447b88cd17fa 0x164e489d10cc2 0x20ac1ab881910f9)) (q (w 0xcd63118605143a 0x71c0cb87551041 0x27cc3cf8335042a 0x160c2708005071e) (w 0x23dc46688970b02 0x19844ee892f0b62 0x14a418e89c913a2 0x65e4f789f6800b)))) (q (q (q (w 0x31644b9800515de 0x274431189c90cc2 0x1294536400593ba 0x218413e8ca71512) (w 0x272447b88cd1042 0xbcc2ee433593a2 0x16c418e8335063e 0x24ac4e8895d0cc2)) (q (w 0x288218fc9851392 0x1ec4204867b1056 0x1fac3c782b90696 0x2a2409184e502aa) (w 0x218413e8ca7038e 0x14a417985dd1042 0x257431186610b62 0x233447b89c913a2))) (q (q (w 0x34345774123912e 0xc7c4b98123128a 0x24ac4e48005130a 0x269c4ee89d10c46) (w 0x1bd4573827c800b 0x198447b88970c42 0x14fa091c9c913a2 0x208413e8883083a)) (q (w 0x27444e486610a56 0xc7e29481230ad6 0x16c418e852b0669 0x15ac4e489d10cc2) (w 0x1c0219ac5290246 0x13a1a5c56b0bb6 0xcd44b9834b19b6 0x15ac002831f076e))))))) (q (q (q (q (q (q (w 0x14a44ee80b10246 0x1c02058c92b0be6 0x13121a5c56b0b7a 0x7445b895d03b6) (w 0xf1a0edc0b10be6 0x13140b483a505c6 0x7445b81db12ba 0x25120edc5f30162)) (q (w 0x76c4b98a4d115e 0x7445b892b130a 0x191c2f980b10696 0x7e405841db8162) (w 0x1c020fcc01d0a0a 0x1ee442289450106 0x27443308b0d10c6 0x25cc49581a51392))) (q (q (w 0x251404189e68697 0x24ac4b981a5149a 0x76c0fc834b0a0a 0x8e2058c01d0162) (w 0x283c1ed41db8ad6 0x6bc03a89dc83f3 0x44c0fc840d128a 0x1d64e4892b03b6)) (q (w 0x26120a4c1490b3d 0x25142068aef032e 0x2dbc31e8075120a 0x187449589c90c7e) (w 0xcd203ac9dd0162 0x48c002831f076e 0x24ac2f9852900ea 0x282c4a0400593ba)))) (q (q (q (w 0x1e144278565146a 0x2144c2892f1816 0x15ac4b988f7112e 0x1d64ee89a71106) (w 0x1d4482803f009d 0x4844b9892b0ad6 0x1d61b88318807f 0x25cc627858f1309)) (q (w 0x167c53a84cc810b 0x282c51a88110fea 0x262426b884f10b2 0x65e2d88ab50abe) (w 0x5ac0cb8905134d 0x2144df804f00ea 0x48401f8c4f130a 0x10bc3428b6f0c7a))) (q (q (w 0x272447b88970be6 0x1a8434f861d1256 0x25cc4ee80b10d22 0x2e843804005800a) (w 0x277400281230ad6 0x2c434f85f30a52 0x1a7c5e2834a800b 0xfe00280b10c76)) (q (w 0x251403ac7870dd5 0x1bd4431881915de 0x19144e88661007e 0x187434f80050c76) (w 0x164e4892b0162 0xa8411081bb04a5 0x31ac032403f86ca 0xc3c0c283e4810b))))) (q (q (q (q (w 0x30142d183aa8163 0x14920b5c0630a8a 0x2b5c469419793d2 0x1c320edc46b07f6) (w 0x7e617180130cea 0x2642129c2310e71 0x199c47788c30ad2 0x188c29587e70cc2)) (q (w 0x290c40b84f30ad6 0xc7e1b28d108633 0x142f487230a09 0xfe31f803e866b) (w 0x17a41a5c517132d 0x8e21b8c9a7000a 0x740cb403f807e 0xfc2f4863f02d6))) (q (q (w 0xfe002856b06e2 0x150439184630871 0x15ac00285e9007e 0x7744ae403f86e2) (w 0x65e2b582390c7e 0x15ac31f816b1105 0xe2430e884082d7 0xa6c11281cf03f2)) (q (w 0x4441e388050cea 0x118c2348065021a 0x1514602854101ee 0x65c4b982b102d6) (w 0x141b8803f128a 0x101a01fc9dd0ad6 0x274433089dd0c46 0xcb44ae410d9392)))) (q (q (q (w 0xb520b5c3650376 0x27a4340803108b6 0x15042868119100a 0x5ac2a283330bae) (w 0x218437b8389142a 0x19844ee856b0632 0x2084542416b9392 0x31644c283030bba)) (q (w 0x188c4cb816b12e6 0x5ae4e4866113ba 0x20ac39c88191579 0x149c50e860506b6) (w 0x27bc11841978c46 0x1e940cb41cf8fca 0x9940aa806b0ec6 0x9f446386f7094a))) (q (q (w 0xc7418c882110c2 0x265c47b88cd112e 0x73c4e486610b62 0x106c22a415593a2) (w 0x9f430186f7094a 0x213c572882d146a 0x10141ff885510ae 0x5544b9802b1866)) (q (w 0x4344d3816b128a 0xfc4e886230cc2 0x27244cb89dd0b62 0x17a429488cd11ee) (w 0x136401b402b800a 0xfe46c834c806f 0x269a086c1a9042d 0x75401e41558696)))))) (q (q (q (q (q (w 0xc412684d303fe 0x5f40c28065113a 0x1cb41f183dd0306 0xbe415285e9006e) (w 0x218c40c876a806f 0x120c3b78b6e807b 0x142f48505003a 0xdc4ae416b86e2)) (q (w 0x51c3298389130a 0x25cc01e86f50df2 0x27242d8837102d6 0x17a466a80050056) (w 0x48c4ee4005800a 0x16294802b000a 0x201408881f500c9 0x1a6408b81f9078e))) (q (q (w 0x15042318469182e 0x15ac31d8c050a8a 0x18ec659402b800a 0x200c35286e6806f) (w 0xde31d801d006e 0xdc4b981470349 0x45e1588bbc807b 0x22bc5e186a51005)) (q (w 0x30ea091c63b003a 0x2f8c4028911013a 0x26fc03281db1832 0x1a64390814101ee) (w 0x1b9c286838d073e 0x191c37689851652 0x48c4a28117134e 0x21a457287c30e9a)))) (q (q (q (w 0x25cc01e886310c2 0xac4e485b1006e 0xae002863b003a 0xdc201bc54b1789) (w 0x2244282403d866a 0xac1b8803d006e 0x5c0644005800a 0x32141cd83e08057)) (q (w 0xf60c28c8c806f 0xce204ec2b11075 0x10943c1411784e6 0x1600289de8247) (w 0x1b9a0b5c0950165 0x7bc4d441979636 0x13542d241a5934a 0x7760028b2683b7))) (q (q (w 0x26f20fac2290341 0x290c4fb41f983de 0xf2c05f89fe844b 0x1354401427d8dda) (w 0x2f0c3c386e505ab 0x2fc0c08b848633 0xc6437643338612 0x13218cc9ff003a)) (q (w 0x2d1a19ac45b08be 0x11c37689ff017e 0x2121a5c30306e6 0x2c22042c11316e6) (w 0x21405c8d0308d6 0x1bb432089ff0c86 0xc0c0db8a9706e6 0x2141b982d8810b))))) (q (q (q (q (w 0xccc18c40858606 0x110205ccbc30e6a 0x13542488a2b046e 0x6ec2e38065102a) (w 0x8de4e485b10346 0x1bb439a8b2d05b2 0x187c02383090dd6 0x2d12199c9d713a2)) (q (w 0x219440c8ae5106e 0xda44b98b0d10c6 0x2e44e8861f0666 0x19642d881dd130a) (w 0x11c18489c913ae 0x2e600285ed0bde 0x122c51a8ab91141 0x6ec2e38065102a))) (q (q (w 0x18744e485b10346 0xd3659682d90667 0x2e41b9834b0dda 0x7742f685ef0612) (w 0x241419840b9800a 0x17b45e187350632 0x2e605c800503ba 0xc664d38523137d)) (q (w 0x17b42f781fb046d 0x2cb44eb89d10c3e 0xcb400281dd0dda 0xb720fdc0050bde) (w 0x68c22482379a06 0x20643b285c70c06 0x25cc586886310c2 0x19642d881fb06d2)))) (q (q (q (w 0x274430f89851392 0x2e44ae82f503ba 0x7ee00285ef13ae 0xdec2458333046d) (w 0x1bac37383690f0e 0x257417a81fb0e6a 0x140ee85ef0172 0x1bb4042834c8173)) (q (w 0x17bc05c83730606 0x10da042c1dd000a 0x2e61c683410562 0x29720fdc9ff0dd9) (w 0x12fc2d886590e5e 0x1cd437542378d0e 0x1cd437381dc85bb 0xcce37681dc8607))) (q (q (w 0x16241e382270675 0xd2e08982390b0a 0x20645728837046d 0x2c3411bc86310ca) (w 0x27fc321834b12e6 0x11c0ee83330c3a 0x272432c85ed0bde 0x77416e800513ae)) (q (w 0x218a16ec005130a 0xd2e5868333977a 0x320c4d389730562 0x16c400e82d50a0a) (w 0xbfc4ae434d8cb2 0x27fc0c0814101ea 0x2f721a6c047069a 0x26c0c9825f0e86))))))))) (q (q (q (q (q (q (q (q (w 0x29ac1f68a91064e 0x2b943d887c314ca 0xac4586886310c2 0x233444b8973071a) (w 0xd9632c85b1128a 0x1cd41b28a130dcd 0x261416e833f069a 0x17b44e489d7128a)) (q (w 0x77400285ef03ca 0x7440ff42dd810a 0xdc657288c6869b 0x288c0ff882b038a) (w 0xeae1048039005a 0x7424983350881 0x320c26a81db0dca 0x257417f83ab066e))) (q (q (w 0x2a244b9856b0712 0x77411b8b0d169e 0x17b42f78047010a 0x187c4c289c9153e) (w 0x144eb82dd13a2 0x8dc3808b4e8757 0x2a7c2f685ef008e 0xb744e8861f1392)) (q (w 0xb761d5800513ae 0x16245f482990085 0x61454c85a90b0a 0xa6618780470e4a) (w 0x7414c850513cd 0xf2e5d58bba8757 0x17bc2f683ab03b9 0x8dc37a43ab800a)))) (q (q (q (w 0x220c4eb8659008e 0x142f785ed0532 0x7744e483ab0c3a 0x304c652429985ba) (w 0x261216ec5090a0a 0x130c19f8c8306ca 0x17b400e82d50dda 0x275c04285ef03ca)) (q (w 0xb560ee89c9000a 0x1bf44b98389037d 0x201411b856b161a 0x10ec20789850a8a) (w 0x14142618c130176 0x18744ff83310a12 0xa640ee85ed05aa 0x144eb8659010a))) (q (q (w 0x13841e542d59392 0xb5400283028757 0x244416a83188607 0x118c68143198532) (w 0xc642868cc1199e 0x774002801d0606 0x284c37541dd85aa 0x8dc5a585448607)) (q (w 0x1414284843b1826 0x187429189a70cb2 0x17b416a89bf03ba 0x275c14c8911010a) (w 0x2a22002c9c9000a 0xa6419841dd8fa6 0x1414c808505ba 0x964344400593be))))) (q (q (q (q (w 0x286441b865b166e 0x7e235801e810b 0x120f9c1f30dbd 0x124428240059072) (w 0x5660ac8cd8846f 0x90e50882430705 0x22ea12cc4691085 0x6042d342998b72)) (q (w 0xc662d8893e85ab 0xeba1c1c4811091 0x5742d643db8e26 0x268c33089aa87c3) (w 0x264c330899a87db 0x1036460894887f7 0x142220dc5171321 0x5662a281bd02b2))) (q (q (w 0xec20dec51712c9 0x25421d8c94f0a2e 0x1b144a784378a2e 0x10ee00285e50873) (w 0x2a1c22ac51f1201 0x1b042f3804f0d8a 0x116e002843b02b2 0x56422d851b12d5)) (q (w 0x1b144a741598876 0x56600285e502b2 0x10ee061830d11cd 0x32e222dc6c512ad) (w 0x265222fc1a503de 0x14544b544818a2e 0x1b146878960894b 0x14360800502b2)))) (q (q (q (w 0x13160f7896082b3 0x1226bc6c50009 0x267a0acc159175a 0x19544ea44e58a36) (w 0x146448a44f9953e 0x19644f045239356 0x7bc2ea452b93b2 0x160c3b1453f99a2)) (q (w 0x1a2c5e087390dfe 0x20540e483cf0ea6 0x20ec41088610f7a 0x16c42708bab0d7e) (w 0x2784157852b0562 0x23ec4ec89a9125a 0xabe4ba889b11a2 0x14ae4d085151371))) (q (q (w 0x5660ac84d712ad 0x25422a5c71b1921 0x163e4aa85698a2a 0x2b622d1c61f1721) (w 0x1c7c53b45bd8c3e 0x1bac0ed87868bab 0x17c426b858f0e3a 0x175e00281590a96)) (q (w 0x15022edca5b1615 0x1bac37387870916 0x7642eb45ed8e3a 0x7660ac80050bda) (w 0x163a2ebccaf1049 0x286c2a044d789ae 0x16a22c7c6eb06ea 0x9442c7837d027e)))))) (q (q (q (q (q (w 0x135c38e86eb0dce 0x766002815903b2 0x2e3a057c0af1349 0x141409c801d13fe) (w 0x5640ec85090a8a 0x56418386d682b3 0x1c140278cfc89af 0x17b60ac86d68b1f)) (q (w 0x26ac4bd857310bd 0x3222f8c9671352 0x135a064c09f0272 0x1ca42f644d78e52) (w 0xc4c2c789548bdb 0x135c2f6831105fa 0x135c28a85f089af 0x135c36281de89af))) (q (q (w 0x2eac43041df9872 0x163e270814709af 0x18ca0efc1df1739 0x117e61c81df08be) (w 0x117e22f85151341 0x27044dc81f91385 0x77e36081df08be 0x2365db808d0651)) (q (w 0x2e820fcc2fd12a1 0x145c4a7445f8e4e 0x77c5d1845f0bdb 0x17c636089cc83bf) (w 0x77a310c5191205 0x146448641df8d8a 0xfe4259804c8c67 0x1312345c381087e)))) (q (q (q (w 0x1b140ef895b0d82 0x1cac5df41df8b7e 0x1a460d289aa898b 0x18620efc1df1759) (w 0x1b5a256c82f095a 0xc3436b469f862a 0x1a962768aba8d43 0x1c160ef871b075d)) (q (w 0x77a386c71b182d 0xe3405743af875e 0x122c32640af9306 0x1504243868a8917) (w 0x1c141d7871d131e 0xeaa0acc15903be 0xac41a5897f0ae6 0x24e049821683bf))) (q (q (w 0x1bf21a5c573169d 0x17421d5c38f0cda 0x207a1d7c65b1476 0x121e158855f0ffe) (w 0x22e21fbc3f71655 0x1ec637455f88ee 0x196e23b867a8ba3 0x2f321edc58707b5)) (q (w 0x173427c467b8562 0x1a2e158886a89f3 0x4ea077cc9b01dd 0xaf4019413b8736) (w 0x1c163948ba08067 0x19f2325c60f0c95 0xe6c037467d802a 0xf62d0803c80df))))) (q (q (q (q (w 0x13e2014c6f10051 0x190c38544f98d0a 0x18c40d88a288e17 0x1cbe0ac89e68e47) (w 0x275c2e984db16b5 0x11c10181c50c5a 0xb9c17481a31256 0x145c16682d1132e)) (q (w 0x244436f87990a02 0x213c3da8a1909fa 0x27240ec883b0f5e 0x1cbc15889a709c2) (w 0x25cc4ee89850682 0x136c5c441d982b2 0x27242d881d88ea7 0x2e844cb41d982b2))) (q (q (w 0xd923aac7210a2e 0x25cc1a082bd0066 0xf6c4ef403393ae 0x269c4e487550066) (w 0x1cbc0ec8159130a 0x265c2ec83308067 0x7664d3872d0a2e 0x18b42e284ff0dc5)) (q (w 0x205442781d913ae 0x13844ee83491076 0x1eba0ecc2b1134e 0x16746794365905a) (w 0x25cc4d381d90e4a 0xce019872f02b2 0xca0ecc3d90d6d 0xce0ac89c90b62)))) (q (q (q (w 0x12d408381450b25 0x3dc39c85490ef2 0x1f0c2768a7f176e 0x218c43087b11486) (w 0x313c1c684850ac6 0x267c442885f028e 0x14a44bd89ab11ca 0x270a1ecc2b10ad6)) (q (w 0x121c431897f028e 0x1b041ec84e10f62 0xf665d3856b0562 0x262c38683ed1615) (w 0x1c6c15e804f09be 0xf6c573814687b7 0x15ac360890b1356 0xf661ec89a912f6))) (q (q (w 0x1b144b083331189 0x163c4f043338562 0x1b0419943db930e 0x2e9c01983d90ad6) (w 0xf66009883c8667 0x1f2a1f6c2eb1201 0x4e00880150026 0x2fdc057865903bd)) (q (w 0x135c1d440af857a 0x59c0af84ca83bf 0x11c2f58b5f0b26 0x2bc26bc98f090f) (w 0x2e8c15e86c1009e 0x2be5d380330666 0x46008801507b1 0x263c00ac313117d))))))) (q (q (q (q (q (q (w 0xc4462343339216 0x171c53281f70bd6 0x1ae44d1861d076a 0x2b9440c82bd16e2) (w 0x269432c86f510c6 0x13944c581a51356 0x1b04199856b1356 0xaf426b804e8667)) (q (w 0xccc25286c11216 0x51a057c033015e 0x2bc295433390c2 0x2bc2d8852a815f) (w 0x290c3e1808c815f 0x313c0a3848510c2 0x26a41a0885f071a 0x25ec47288851356))) (q (q (w 0x51c4cd408d8562 0x136c54943b592f2 0x276a1ecc7270bca 0xed41ec81df0c5a) (w 0x145c0f9834f0c3a 0x20ec3ed884f10c2 0x138415882bd07b6 0x77e2cb8529011a)) (q (w 0x1cac2f281f90dad 0x21c1d08be883f3 0x61418985e707c6 0x1cac0fc83c5098a) (w 0x444d581a5053a 0x2de40ec88be8023 0x228a0d2c72b09b6 0x266c4718881116a)))) (q (q (q (w 0x8c42b2861d034a 0x218440f88011866 0x145c41d87db109e 0x70a0d2c2b109c2) (w 0x5820d2c1a50bca 0x10c065829d0742 0x2fa407a80f301a6 0xc4c00a85e7010e)) (q (w 0x10e39584c5030a 0x2e54065c04917bd 0x10c0d240d389b6 0x58615e81df0022) (w 0x224c47988a313b5 0x8c42b2862d1192 0x218440f88011866 0x14fc41d87db109e))) (q (q (w 0x77c00881610562 0x16242c285870ad6 0x10c2f280d282c3 0x17ac39182ae834b) (w 0x27644af82fd0dae 0x205428b8999034a 0x440b084e11076 0x15ac15e81df0e56)) (q (w 0x2bc2c385850b12 0x1bea008c2b10066 0x145c4bc899b07f6 0x1bcc27087db10c2) (w 0x4fc158863b1746 0xaf4373825106fa 0x1bfa0b0c71d0dd6 0x1b1418b41c38cb2))))) (q (q (q (q (w 0x70c4ad41d98dae 0x21845da86c50432 0x2e8c27082b10fb6 0x64025416182c2) (w 0x17ac01e8549009a 0x16bc1e483d70dae 0x71444a404b8b0a 0x299448e82090712)) (q (w 0x4c23e8a230dfe 0x218428b89931336 0x1f6c27c8a19105a 0x12c27084810f5e) (w 0x122c248848f1746 0x2dc432383750cfe 0x1b9c375825102c2 0x15ac15880110e3a))) (q (q (w 0x2bc2c385850b12 0xc0431040118066 0x27dc42a87b1164a 0xf642f2861d0dae) (w 0x258c4ba82bd0e4e 0x4e0de897519ba 0x1c8c1e78ad11115 0x20645728a350b8a)) (q (w 0x196434388351062 0x1bcc2d78971097e 0x25dc46f8879115a 0x4fc0de861d0e3a) (w 0x1bac128837d0242 0x258c009871d0dce 0x9544bb8967057a 0xaf40d28cdc8027)))) (q (q (q (w 0x1364b381bd12ea 0x1244247804b12c9 0x9441ba84070916 0x191c44484c90c3a) (w 0x1cac0268b710d72 0x259c4bb807d0026 0x16142c480111996 0x4601980af0b0e)) (q (w 0x2602009c5e70d3d 0x19745e0404d828e 0x200426386f9090a 0x271c61983cb0dc2) (w 0x2184477888d1186 0xac441d884f1756 0x1f64b68349139a 0xaf403e80430c65))) (q (q (w 0x2642021c9a109c2 0x122c248848f0096 0x271c12883750ef6 0x1ae43238889138a) (w 0x1cac02189cb16e2 0x20ec4308815009a 0x273427082b11756 0x15ac00889a112da)) (q (w 0x2bc2c385850b12 0x1e9411940118066 0x1f0c5db842d0ebe 0x15942b388611486) (w 0x1c0c42f8c4f0df2 0x27344c089cb04aa 0x16c444688ef187e 0x165c2b58529011a)))))) (q (q (q (q (q (w 0x1aec2c385850b12 0x12e60b8b208087 0x13f448684df018d 0xea404088630f72) (w 0x16c44d089cd1302 0x2ca41be813f0096 0x1bac373833f04a2 0x15ac15e80430e3a)) (q (w 0x10e35d85870b0a 0x204025c31116c5 0x273439582bd034a 0x10c2d889a10836) (w 0x10e2c385850b12 0x4402185b112d9 0x1ec2008c033015e 0xce43186c5164a))) (q (q (w 0x18744a183d9126d 0x10e49a8c4f03de 0x25242068c170e79 0x13401986fe809b) (w 0x15ac02189470e3a 0x16242c281e9127e 0x25241c6893909c2 0xc6449a81590b0e)) (q (w 0x18741ec894e8067 0x2e7c4af8c4f0a2e 0x15ac3628961129a 0x5642c385850b12) (w 0x7bc4af40439746 0x1f64ad8961009b 0x206346862f0089 0x161c02186c500f9)))) (q (q (q (w 0x318c1c9404382b2 0x2c3c1f7841d1232 0x145c10c894d129e 0x2ed454f86c512b6) (w 0x2cb43c38491091e 0x1b9c3758bc30c3a 0x2e8c021854b0e3a 0xcc0ac85870ad6)) (q (w 0x23745ef403388b6 0x10e39384db0dae 0x1b144a5408d8bca 0x17b2019c033015f) (w 0x2e8c0ac8585011a 0x175403e408d8d8a 0x1b142c3808d12ae 0x2a34557407d82b2))) (q (q (w 0xe243298af4811b 0x9b2063c6f90dea 0x1094244415988d6 0x6962cd822c82c3) (w 0x21820dec6911341 0x1c7c5b341c38bba 0x24604886e083bf 0xe1a0f4c3030dcd)) (q (w 0x1fc4ab41f984a2 0x256430f895a80ff 0x256c24e891884db 0xabe4988959129a) (w 0xbf64e385bd1249 0x2b2a181ca9f055d 0xbf44e2431795c6 0x2b9441b8a691302))))) (q (q (q (q (w 0x2a7c03f886310ca 0xbf627b82cc80ff 0x1adc3568271054d 0x45e08b833a84e3) (w 0x75410243198226 0x317c4a3434f8536 0x5621c3c93f1292 0x1c20acc07700f2)) (q (w 0x56408c8a15037e 0x2584039895680e3 0x6fe08c849a82b3 0x243a0a5c14b0779) (w 0x29821d4c90d03de 0x1cac2ce43b58626 0xf263628158878b 0x307a1ebc71d03d1))) (q (q (w 0xa5401b43d98626 0xcc03e88f0806f 0x9bc35a40118022 0x193c0fc83368067) (w 0x7e65a986f880fb 0x1624038426f867e 0x320c26a839280e3 0xa5638e86eb06da)) (q (w 0x134421582ad0979 0x137c1818960855b 0x2e9421c871d03d2 0x7a636281590d8a) (w 0x10e40f4829502b1 0x18120f4c6c5174a 0xda437542958b72 0x1b140ac871d0607)))) (q (q (q (w 0x1ad20f4cba503d2 0x17940fe8b9f0cea 0x76407586f287b7 0x16145ef83db07df) (w 0x1b5c26d807108be 0x7a42f287270d8a 0xeca1edcba50872 0x1624019c8ed0066)) (q (w 0x1b1426d83db08be 0x10e40f485e50e4e 0x9d403e43db974a 0x7f45cf86b50d6e) (w 0x16245ef83ef0bca 0x31f426d845f0b0a 0x179439386c50dae 0xf6c5d2843903d2))) (q (q (w 0xcc2c483e080fb 0x10c2c2845e8067 0x136c362803300fa 0x10e40f487270bca) (w 0x76c4044033974a 0x2e9421c80330e56 0x14641d489128087 0xcf45b083b50a46)) (q (w 0x19f41138a7901b6 0x1b1403880430b0a 0xcc5d281df037a 0x151c156867c8087) (w 0xb4032819f0312 0x151419b81190226 0x19fc50a81db190a 0x10e40ef80430c92)))))))) (q (q (q (q (q (q (w 0x1c60198ba50e56 0x321401b831900c9 0x32a01bc4d50b42 0x1f6395804b098a) (w 0x124c2d783350079 0x74369806f190a 0x162433e803700fa 0x10c32480710b0a)) (q (w 0x1cac21c804b03be 0x169201bcba50066 0xe6c33e858509a2 0x2d9c21c8037073a) (w 0xde5d280330e56 0x1c240c280c90675 0x4ec15483e505b6 0xdc155835d060e))) (q (q (w 0xcc39584390096 0x16143824037974a 0xdc00a85e501a6 0x445d284390066) (w 0x1c9c0094011974a 0xde64283de8067 0x1bda01ec6c10021 0xaba021c603092e)) (q (w 0x87419d404b8c6a 0x88431f861480df 0x1f6075804880e3 0xcf2065c6c30079) (w 0x2bf437a40d3834a 0x2e005850481b7 0x186a09dca6f12d9 0x146c4a741898906)))) (q (q (q (w 0x2fa447f818a833f 0x6f60b883bc834b 0x76e4e8862313b9 0x7a61ef831b07c5) (w 0x8e20fec6430bc5 0x294c641423980e2 0x1e1c63c42758dda 0x28942af42a9915e)) (q (w 0x1d9414a42ab86fe 0xabe3608838855b 0x22a18cc04717bd 0x11c1a7408b8536) (w 0x88c4ee429b85fe 0x8fe11f86168447 0xdbc128813f0709 0xc6e1ee83e3190a))) (q (q (w 0x181a19ac34317d5 0x66c0f1435d842a 0x78e02286868337 0x1aba1c2c4d116a9) (w 0x2bda1d4c63f10e6 0x1a2c4a243b58cae 0x93c03243db92e6 0xf8616d8bcf018a)) (q (w 0x2b021f7c71d0dcd 0x12ec2d643fb860e 0x2f242cc440d8962 0xb0c1ad87db0eb6) (w 0x16cc5528aaf0706 0x30040d487e51486 0x744101441b902e 0x2244e8442b836e))))) (q (q (q (q (w 0x2e12044c9d71392 0xabc2c9417f82fe 0x26a222dc1670873 0x2dac4da89c10a9a) (w 0x8d40f3811c88bf 0x63e5148689031e 0x79e0d7862d0869 0x24044a68c191295)) (q (w 0x27a211ac9551262 0x310c19c44818826 0x138459d44898b36 0x12964b4895e8937) (w 0xcdc25dc2191295 0x58c47644bd8712 0x36a263c33b066e 0x10d443b44c9867e))) (q (q (w 0x13965f78a8289af 0x176a291c16701e5 0xabc4b0452b8cb2 0x198c301453f8ae6) (w 0x2d7c2d2454788a2 0xe40ff454b97be 0x66c103402d805a 0x1dc5ef86ab17ae)) (q (w 0x137c18a81a500f2 0x88463b4039808e 0x1354447419b80be 0x137e2f2876c834b) (w 0xf1e1e386c5173d 0xe223ec4e908f9 0x2ce22c3c5e50d86 0x11122c7c2a50bd2)))) (q (q (q (w 0x2f6a2c9c4db0bd2 0xce22cec369190e 0x168608f81170766 0x118430986c30d05) (w 0x2b8403280790e36 0x168403b822d13fe 0x90438f870f0d8a 0x2d42ce82d9033a)) (q (w 0xb6c05f87cd0196 0xda43758369061a 0x18c36883e0833b 0x8b6617830306d2) (w 0x141428484910d01 0xf8648289fe8483 0x1c6c1f082370c99 0x242c1168303185e))) (q (q (w 0x676181871d033a 0x8b603282370dd9 0x219441b868712b5 0x2d742e688c5153e) (w 0x190c2b6896100fe 0x1bb43b886d50c3a 0xb6418385cd0dd6 0x2b8466380490372)) (q (w 0x2f43ef819d184e 0x1fe28480c5045a 0x137446e86d317bd 0x1424062822d00c6) (w 0x1b3c5ef41b98b9a 0x344412780490dd2 0x1f7c26e81b905b2 0x1424062822d00c6)))))) (q (q (q (q (q (w 0x336403f41b98b9a 0x67428481b900f2 0x2114490407f8d82 0x2ccc4b041b992fa) (w 0x8de1878a4a845b 0x9a637a82690df1 0x3416581310c55 0x164a006c1a90006)) (q (w 0x13643564131808e 0x124428643038c7a 0x137632b89d687c3 0x14364a9854d12a9) (w 0x9cc2a6c39d078d 0xe7419b427398e2 0x56e0ad85a68b27 0x277c4c2878d12e5))) (q (q (w 0x16ec5e8459d93ba 0x16ee114833a8b43 0x2b822e6cc850671 0x15bc57d40bb8176) (w 0x176632c8b328bab 0xcec19b81630765 0xb041d781ca8767 0x63a1d7c195023a)) (q (w 0xeba0c7c7230c62 0x1e4c2e4811d0586 0x15640c7875b10da 0x4760ca85b10aaa) (w 0x7dc5118a9d144d 0x1e843f684570c3e 0x1e2404c849f0e7e 0x1d9441b80d10a6a)))) (q (q (q (w 0x65443088650fb2 0x29ac3d880350dea 0x2b942718a650cb2 0x16c42018409004e) (w 0x6565298786806b 0xe9447e407f80fe 0x28d437b8960875f 0x1b7c4af4409909e)) (q (w 0x102619f83890812 0x213c51a86f713bd 0x176c36f89dc8bb7 0xe2419f84090d8a) (w 0x2772204c6530c3a 0x3145b545db8d8a 0xd7c0a18ce10716 0x58c329861d0712))) (q (q (w 0x7ca2f1c15d02d2 0xe242f186f7151a 0x2fec1d186530c3a 0x89443041f38bb6) (w 0x25dc2f186f71266 0x194c30e838912c6 0x176c0f983a70746 0x89619d83ac83e7)) (q (w 0xeb64b6861d0eb1 0x25c1d683071391 0xe24112839d07ca 0x58c34b86930ca6) (w 0x31422f43ad82ba 0x58c0a18ce10716 0xe241af815d02d2 0x2c7a0a1c6530c3a))))) (q (q (w 0x245a1c5c9310692 0x18741c5861d1866 0xe2c1888d188717 0x252c04b82e70c3a) (w 0xe741f28143164a 0x1a5c34986530712 0x18341d6822502ba 0xf1c20481f302c6)) (q (w 0x2dbc30586750ce6 0x2584338866f0c76 0x19cc1e3840903e6 0x18ec5b7860b0cea) (w 0x10240f9895f0ce2 0x19cc3058671078e 0x25e5b7863b0cea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,136355080093915),(4,15089733908562725355524),(5,140754468692181),(6,419241834482153723785581903619685368332292),(7,188186834760201105790816354310),(8,1144051209986597076),(9,1153058409979125913),(10,1121528811856863385),(14,129758010237125),(15,129758144454851),(16,145140366901257),(20,9150157052351189786665),(21,954852741670437013),(22,594269254085536595229594140808),(23,139104932995308),(24,13423018121),(25,1121528813467279513),(26,8539208914063286591853024137355333),(27,77378779596217534916264096),(28,338961285152716278373156266195672464957593),(29,106663500767378),(30,136904634491092),(31,517250301749800934404749589343792422502404),(33,38387453542908282603651134),(34,12396644407632502292552),(36,11275534473),(37,594281948101799466162271019115),(38,1135007170179244135),(39,1144037462735388731),(42,1711436585461309493),(44,15089778950057228369924),(45,1342130966160039973),(46,136350716567589),(50,13691617436),(53,14942214005766452543494),(54,128657827389637),(55,846779545894019226),(56,1085498367852109997),(57,1135039059707551847),(58,140754468569269),(62,101716101177481),(63,5132066196407251014235560464523367),(64,7464758664006427670311952148135984),(65,139104395993269),(66,1914091971288031279),(67,13423149193),(68,13208985781440727531558),(69,72846562137745039782396073),(70,210564866203708),(72,37782326334113491792052244),(73,52178243255081260601996605983754985491),(75,1085498917742534847),(78,1860040527677186101),(80,76775645045663053291045066),(84,11363487116369768685587),(87,16711630906),(88,77379554359467530467483801),(89,10182981046451145187346),(92,126945918981154590035501109),(93,959373384130732181),(99,14094370921041806483550),(100,116558635663509),(101,16711901396),(104,12765570287955625025562),(105,8633932013241286017178),(108,86871620378770),(109,4686036005155095937084),(119,7379521876186828554388),(124,65798368007487139863547262943834980356),(134,52178243255081260602010120081843200026),(139,103366643802266),(142,1240304837225957099735718418676115935017029676816275539306768972693508),(145,126034317165502124056412227),(149,8301904128512963543176),(150,11806208975238511067165),(151,69787045954232404243156014271750520836),(152,8892344063958369771673),(157,93095774477393747963609190),(163,1720444882952659003),(164,106389051217826614904086559),(165,945882908765365463143800045599),(169,14094852773211150008351),(170,16644735176),(171,1072084487135500449676905406486),(172,1144052859925217462),(173,1013431975908991127),(176,196819964190787),(181,10182981076687983411221),(186,4612100382032457539620),(187,1769969080590188548),(191,60755643707602818621972628),(195,945892580172066512959607275551),(196,1071985917353828522),(197,1008911880453079196),(199,500954797045618510128357145979593173368836),(202,1139527817203523765),(203,1153060609002545301),(204,1085491219013312672),(205,1139541563380555949),(206,139104932552885),(207,13423263841),(210,8301994212603360493704),(213,1720444883556851791),(217,10773132750418941878306),(220,93095331755526077289029685),(222,96717644530288698296041501),(223,123709756498079),(224,103915929772194),(225,1724979824500383851),(227,1612349146650714147),(228,1612358492499599401),(229,1324083581899038754),(230,195727364816994),(231,68726657818669),(233,8707921669113421209787),(235,15385080012813586153514),(236,77380439978825653285093528),(237,138555110015085),(238,314469112544483328403635109920),(239,139104932602043),(240,76473265913203121821540508),(241,7464758664006427665808352520798280),(243,127244054709397895025958953),(244,5192920838652308857113610638590108),(245,954862088324022309),(246,8301904129062719357064),(247,69827377897575),(250,1058448727910678691),(251,4685981960860928294960),(252,4686036004055584063548),(253,139103993036956),(254,139103993028781),(261,229253677752355),(267,6369414459848786694579663816376346),(268,1144019870682701883),(269,1116998272784769085),(271,71335294173754012357468323),(273,76171477274750967472357444),(278,1720514707846971483),(280,208915598319661),(281,1342132618984276011),(282,792349332072929289072020750463),(283,77380144655278988214927513),(284,8892402629446834282683),(287,8781713157803979710637),(288,130306423488667),(289,76171108344352201986490524),(297,960756323050346804231322861572),(300,1071985918628978861),(305,8707822583874506539209),(308,210015244501039),(310,131957100298349),(311,6973441285741611827262),(312,633898146602654634422681567400),(313,7600927858111322349730),(314,1139540462392647867),(315,860290344910356643),(316,131405465313438),(317,824258248618221716),(318,9335110950575706284185),(320,16712073328),(321,4685936919366223913033),(323,231452701007907),(325,11215908654132681343016),(326,11216124826914795126824),(327,6166585413865649138679527527186440),(328,11216124835161333661736),(330,13355938164705535516714),(331,633898146676459625116834734236),(332,13355951675504417628234),(333,72846340826355751168843929),(339,864788446912544936),(340,1139522868058890388),(341,3320792278522405650501),(342,15385080012813586194474),(343,255),(349,163425616528745694349412581380),(362,1013431975908974745),(366,1053962723623600280),(369,1085497268340744399),(382,93090424430650735255265330),(385,77380144857965714686615757),(386,959372836119945369),(395,572015983460925502),(396,70126183976784384207691929),(397,633901471185425953764293410992),(399,842274297536159913),(406,846777347407683748),(408,16644735128),(409,1873567270283255867),(410,777493448134444314532340260914),(418,2039934),(421,1720444883825385569),(422,55617340003330373889319048),(423,72846340749794557503545480),(426,208915598417965),(430,60153611234756722313895573175625154594),(431,4686036005156035461182),(434,199567937781810),(439,112163139592373),(440,1896085269292834854),(442,139101912703165),(447,1459212463790161989),(448,14228742341),(449,195719647174733),(450,70125999504837298370191513),(451,9372081028507381432372),(457,9445746390017544257688),(459,193137991266184144307630505990),(463,11584848046354197815322),(468,9445818464107142906029),(469,14093884486097931083823),(471,1058448729051619482),(472,116561655808152),(473,76773873942032803559751850),(474,1630372891680661578),(480,1720444883153936415),(482,1121520017173127321),(483,13825851550),(484,1144052860529279206),(485,38387453497865138430500917),(486,1144046261780742239),(487,1612358492500017231),(488,122608030015637),(489,14094393464882962882622),(490,15052921508301967499330),(491,1139547610694820027),(492,75263934175138629668774024),(493,74960263815619088436625428),(496,130306423758996),(502,819738699427684405),(503,139104932954337),(504,13577312605487772573765),(505,128451984265228652957433923),(507,119860593516741),(509,1121513418157105309),(515,495455339551563849),(517,11953868503918762827842),(518,1153052911347556512),(520,918840439406518426),(522,112163609419970),(523,1139547610761666747),(524,116561924366530),(525,8458074322074875739739718055673860),(528,14056855885013754445856),(532,8670956120073295003800),(533,70124486763725866201800840),(534,11585118262331840045098),(537,15532464787827211018276),(538,15532644931812305838116),(539,14228570185),(540,123160269275294),(541,75263491403740715653734536),(545,1044948926493917320),(550,8892402629445357707420),(554,12215058505),(557,123160269275287),(559,1135030266031145053),(562,38387564223372725196677199),(567,1053954476615459010),(570,1603328202158407701),(572,12765570287405265166362),(574,4169446095849823551529),(576,959379434062127257),(577,13624737989),(579,76775977033006585518301337),(580,76169411041232688092758165),(581,1080994218401947820),(582,873798943896707223),(587,3137899),(588,139653010940079),(589,14631469139),(590,4169459615445604016169),(593,4685981960308554997801),(594,138554170065005),(595,563009331411722281),(597,1117021365884412015),(598,1062978718233215141),(605,1144019870952112191),(606,9371810783939215573055),(609,139103993340097),(610,1121523865665151129),(611,76775607953990680858509482),(612,6973441285741746045020),(613,9187383865151929393302),(614,12396716465226540220488),(619,4612172440176251281444),(622,1117024657506951275),(623,9187564039926101622920),(626,4685968447312663158857),(627,572019282264440900),(636,1144042955796766823),(638,93090424349585941761245209),(646,1008926175512993877),(656,8744810636617775857818),(657,8228076607177497976968),(658,136354475868312),(659,1342104577746755623),(661,572019281996030025),(671,12214607967),(675,109411771653785653128945743),(677,77379812780538091726774408),(678,927847638929727662),(687,1486237360290619461),(692,14228570209),(694,139653010899039),(707,5050916746115906605579091433562265),(711,8892402623947866644649),(712,14295474329),(713,869298094726267039),(716,1947341606001797778061369811271684),(717,104466155413658),(718,76776087821540375395156060),(720,1878057675569782834),(721,4685981960308353646633),(725,14094393462680718401630),(730,1751954682080706564),(733,1058449279075770522),(734,13577312605488443564073),(735,2039910),(741,105563922063512),(742,918840439607877786),(744,932356736383549611),(746,38388006954238242833793115),(747,4685981960310501056553),(748,1720444884228038747),(750,1878102211830980715),(752,1612358492768493663),(760,136904633729126),(762,986392784549527711),(766,1116998264529788969),(768,1067456478330593434),(788,1376296),(803,16980517057),(804,138554573168874),(805,71637525768281353465749659),(813,1486240109874995269),(818,13208350698567593484326),(829,11585118260682169860122),(832,112161730027669),(839,231454446207044),(848,1153058409375244441),(849,1085497817425494176),(850,1751945887061426180),(852,1603350193397997645),(863,237501088940082),(867,4237314471934125865728464889664266245305843716),(889,1153054010859135136),(896,139654621560927),(899,14020642490993509113948),(900,11476992165),(901,1139539911898521773),(904,140204713058540),(908,111225344855154132972478505),(913,1603343596663513133),(920,13135162744458602962997),(923,14351864145614343290884),(924,14315015698961427202052),(925,14499438098204019703812),(927,14647012050793696116740),(928,572011034853228594),(929,14942159955973048942596),(930,14794631044877875544068),(931,15089787958356128956422),(932,572015983461122086),(933,3481897),(934,3547457),(935,126457663250629),(937,72846340934452039373889689),(939,11363460092572981239833),(941,14610163604140780027908),(942,208915598680141),(943,14942204997467551956996),(944,129660762420795607546544150),(945,14351918195407746891782),(946,3416427),(947,14610172612439680614406),(948,14646976031894496624658),(952,14698537114),(953,3252501),(955,14295736477),(956,3186971),(958,1720444884227596335),(960,127243058445614023782727747),(961,126034132625999394608021571),(963,139101912670389),(967,255037108223340089959562477572),(969,3252519),(971,3449129),(972,1711436584052072507),(973,15975132595802635272200),(974,3186987),(975,3219755),(977,16644915299),(983,233103042428978),(984,231453774987314),(985,235302065684530),(987,3416373),(988,3449141),(992,3383611),(993,3416379),(995,9187564030580252770440),(996,495455339551440964),(998,959370087072440473),(1000,38387453493361539474391072),(1002,3383643),(1003,3514715),(1004,3416411),(1005,229254751731762),(1008,3252549),(1011,23891640325),(1012,3187019),(1013,3219787),(1015,3318091),(1021,3383639),(1022,3449175),(1023,209463542431794),(1024,1711436583582212125),(1027,14698406047),(1032,3514721),(1033,38365834247411616387556796457662162761443849584644),(1035,3416421),(1036,3449189),(1037,3481957),(1039,1711436584052023349),(1041,197370860912702),(1042,1603343596931948585),(1043,3383659),(1044,15532428756830967447588),(1046,3481963),(1051,3481969),(1053,227055728476210),(1057,130857655943341),(1058,1387144423317872681),(1059,1058466323251159240),(1061,1085491218744877209),(1062,11363757331797856657449),(1064,14056842373115293614154),(1065,1121498024120844312),(1071,4686035996358868475963),(1078,1724175665335251888982071854546948),(1080,16644833432),(1085,31132348864501445294366740),(1091,1657386792662081613),(1092,139103321989308),(1100,1139516821349032106),(1103,14315177848892333588552),(1104,14094393464882962882654),(1107,195720318378052),(1109,139104396075233),(1113,1603407919570575428),(1118,7748737179928536761279703933476946),(1123,1612358492768493606),(1125,126458804101314),(1127,8892393610151810646217),(1129,1085498367852232860),(1130,8892402629444485013660),(1136,792354167776189725485709090869),(1140,96718677547956825762471984),(1141,2039825),(1146,13208364209366475989071),(1148,1720444882952658975),(1154,14295670941),(1169,4169446102448839639090),(1175,563006582632587305),(1182,1835093),(1222,14020088499304699224117),(1243,118479416146543790858043398),(1265,1711436583985127484),(1269,6752269527285920612488),(1270,1071986469458452675),(1272,196271215050844),(1273,14462598659850004201478),(1274,1582191371073917402547305542893572),(1275,1711436585125814325),(1276,1711436585461358645),(1279,139104127639708),(1280,195724143591522),(1281,1541626551262151142884897198227460),(1283,1139513522209980564),(1284,1541621601013594069809542570573828),(1285,14499483139698522718212),(1286,1582216129875072045039775274549252),(1287,112162871140533),(1289,1139541013624758459),(1291,986391685037809818),(1292,3481959),(1294,563010433741979690),(1295,4612181473215237333045),(1296,1630371791967707210),(1297,1630365194897940522),(1299,1342104578082299938),(1300,195720318345252),(1301,3383655),(1302,140204713017569),(1303,196819762864207),(1304,4685954936513512489010),(1305,195719982514212),(1306,3383679),(1309,11806208974138999431207),(1311,14093884482799194873915),(1312,210021687222334),(1313,3416445),(1314,14295867587),(1316,1139515171880214682),(1319,1720444884227965007),(1321,14295867593),(1322,210015244238879),(1323,139104396091548),(1324,210015244394575),(1329,210015244525630),(1330,1612358493171146790),(1331,196819494158374),(1332,196819964190790),(1333,1612358493171146822),(1336,37782326334113491792052260),(1338,1720444883556876367),(1339,140754468479157),(1341,210015244476478),(1343,11585118262331840045082),(1345,1612349146651181129),(1346,1612349146919657545),(1347,14295670937),(1348,1720444883825385534),(1349,13171245515396144726036),(1352,94909827262577441050689562),(1358,470968576149796767899684002923542193684484),(1359,1080992568865448047),(1361,1711436584052072501),(1363,7343049350197241128486661276581930),(1364,10883876259756947587076),(1366,9372063014105919160488),(1367,208915598762044),(1368,195720251088973),(1369,210015244574799),(1371,1711436585058926652),(1374,1603350193397932105),(1376,959372835851509917),(1377,1720444884228071515),(1379,210015244632161),(1380,1720444884228071521),(1381,1612358492768493638),(1384,1720444884026400799),(1386,1720444884228071518),(1388,13577312605488510672937),(1390,9187325324954648723604),(1391,11363464596172608708628),(1392,13020446866),(1394,3449191),(1395,3137895),(1399,1603340847884443689),(1400,12765845008632473411666),(1401,1612350796187099206),(1402,1071985916682657955),(1403,1630365194897940554),(1404,4686036005155968368732),(1407,76775645045663053291151562),(1408,15975150614599996686372),(1409,230905831194684),(1410,1603398575265251426),(1411,14295793685),(1413,196819964190793),(1414,1720444884026400827),(1417,139104396083425),(1418,196828621234246),(1419,11363464597822077575204),(1421,1139543212782231701),(1422,128656686538949),(1423,32644797429120939409686569),(1424,15705358435),(1425,8855256909480088035387),(1426,102266796671027),(1427,1144052860462170342),(1430,131957302050973),(1432,14094177263506634424379),(1433,210015244632155),(1435,196819964190758),(1438,130305551278274),(1440,905331286368460871),(1441,1630397080936497259),(1446,1058450378654703779),(1447,1720444883825385566),(1448,14093884488297558581339),(1451,1711436585126076507),(1452,113811936993429),(1455,1044957722989633672),(1458,1117015867520950365),(1459,140754468479163),(1462,11363613216609780801565),(1463,132507057873052),(1464,139104932946113),(1466,1711436584051974173),(1467,1711436584387518493),(1468,1085491218744877216),(1469,1071986469458534605),(1471,12175729348854992699467),(1472,122608164495519),(1477,1062978720179642575),(1478,9445818460807802511536),(1481,1153045213625196697),(1482,136905372475561),(1483,96717644530288698296016921),(1484,1582171564033141253508066162376710),(1488,1153054010859307209),(1492,1835220),(1493,1878054926186668085),(1495,1736788),(1496,15121510078609214046209153087049875460),(1497,104575662488404121520398365),(1499,114859537981652103437107245),(1500,1153060609472340074),(1502,231453775011890),(1504,21103076649220553042591711637287256068),(1505,140754468823221),(1506,140754468872379),(1507,38386973733882840616443929),(1508,14647124667723489001476),(1509,3137883),(1513,1062978718233223331),(1514,1785946),(1516,11364153649114619723812),(1517,1139515171880214698),(1518,1819479540909793314),(1519,8560325192478562525320),(1521,1071986469458256035),(1522,107605761446326966176481300),(1524,6789221562228831101064),(1528,1711436585126027349),(1529,14462751801482010001480),(1530,1835104),(1532,2039815),(1536,195721459228708),(1537,140204712927420),(1540,2080894),(1541,1711436585125814331),(1543,1711436583582310429),(1544,633898146676441610717519790248),(1545,98966449619093),(1546,14698496159),(1549,70124486750212318741995656),(1552,1720444883153985567),(1553,116561924382917),(1554,1720571878760570927),(1555,14295834819),(1556,6491123774564741343056225133461536),(1557,17114595480),(1558,1071986469458370723),(1559,139104060137653),(1561,1711436585125765173),(1562,1720444883556900943),(1563,810737553594581141),(1572,4612172461069388365874),(1573,495455339551465540),(1575,4686036004055584088123),(1579,38387453497865138430525490),(1580,4686036005156035239995),(1581,10404224894390134603803),(1582,864788446912536744),(1584,101716705083529),(1586,77380144848943669944123561),(1587,1085491220154228896),(1593,8707921659766498492578),(1594,4685968447312394436646),(1598,139104395993275),(1599,614082641869839596455638401188),(1601,139101912670395),(1602,112163139592379),(1607,869298094726373530),(1608,140754468872373),(1609,846777897163497635),(1610,1139539911093215405),(1611,34156213169748530847621156),(1614,96718677547956825762471968),(1617,1541606744221375002852857072451588),(1618,128657558904986),(1620,1135019818724311220),(1621,1053962723623739578),(1625,139104060276923),(1638,64382827035356422594650261),(1641,16644636824),(1642,16644833480),(1650,136354475974837),(1651,72846562344933714600403120),(1660,120410819084474),(1664,1085491218744877215),(1668,9298240003516906070080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e39d84011415 0xf1a0aec8510db9 0xf1a0b1c6730cea 0xb6a0f9c58b0b1a) (w 0x14d205fc0bf05ee 0x1c9437742259796 0xe2e2d98c968623 0x1fbc035857f0cb5)) (q (w 0xe7625082150f4a 0x8521d6c5050195 0x1e7c1c581ad034e 0x288c57b845113e6) (w 0x187c56c88330eca 0xe3c1c888a511ae 0x128a0d6c49d0b46 0x6b449d83ad07fa))) (q (q (w 0x16fa0d6c49d128a 0x1b1437f89590cc2 0xea1c5c6c10ada 0x8d44b0403b81ae) (w 0x28e0518ae081af 0x1bac58d85090761 0x4c017871b0d8a 0x1bcc1c543ad8e36)) (q (w 0x1ec443183ad068a 0x2c8428480110936 0x2c9436086c30976 0x32445e2863b0d8a) (w 0x1bac09f8b1b06ee 0xeb60178a570e36 0x253c2e3851703d5 0x206c4b0838b0de6)))) (q (q (q (w 0x126c3d887af10c6 0x2c8436084bb0022 0x14243628b250d86 0x32445e2863b0c3a) (w 0x1bac09f8b1b06ee 0xeb40178a570e36 0x1bac0cb85088023 0x65e2748952805f)) (q (w 0xdde49084e3123d 0xcf21c5c04f1235 0x79c42a43ad8216 0x79e17489f906a6) (w 0x2fa2174c00b0195 0x77c089818b0d8a 0x38c174871d0232 0x14146528c1301c2))) (q (q (w 0x139a070c509033a 0x132c24185410ad6 0x62c07086c50096 0x329408981191826) (w 0x44282850907fa 0xba438e81df033a 0x121c2a0404b868a 0x2bbc30189290892)) (q (w 0x294c64186ed0c3a 0x2b943b28b0b132a 0x2a7c43188611032 0xf3436188a1138e) (w 0x6744a182e90e3a 0x442d982af13b6 0x12e0ce82dd0096 0x17144c9861d04e9))))) (q (q (q (q (w 0x2714431852b1032 0x15cc3618b211142 0xabc4ea8011139e 0xff4174871d1376) (w 0x12e655804b0a0a 0x50412682d706f9 0x32c025850481c3 0x38e24783928097)) (q (w 0xf220c5c53f12a9 0x9d602582af0d86 0x32c18a830b05b9 0x9d42f387270dae) (w 0x15c42788bb284eb 0x1d8c39b8059144e 0xb5e3ee87e30f3a 0x4be09783531051))) (q (q (w 0x12c28480c103f5 0xba636089da85bb 0x280a1d8ca870079 0x14dc29a812507d2) (w 0xf360808a0c8793 0x9ea200c5510ba9 0x21c21d427b8186 0xf6429183c48813)) (q (w 0x115a1e2c313030a 0x9ba1ecc53d08f2 0x183c19e833b0712 0x444570426f8c3a) (w 0x25f4271897a8223 0x10ee02389ea867b 0x11e64908557123d 0x241c48489e31225)))) (q (q (q (w 0x36600b80d8890f 0x47a00bc017023d 0x23c57040198032 0x27e04f8ae0811f) (w 0x2b8208dc11b15c1 0x2dc57040b5816a 0x45608a8ae0816f 0x2b82084c10915c1)) (q (w 0x2f4570410f821e 0x47e5b8804a817b 0x2bfa24dc5b90a8d 0xcc2c3449d855e) (w 0xe600a80388943 0xf2202bc057031d 0x424051418f8046 0x6a40a1403b8076))) (q (q (w 0x4260bb85c70b8a 0x50e32f838f0ded 0x2e820bbc39114a9 0x9743b143c98ad6) (w 0xbec1f144a38952 0x11c24144a9830a 0xdf400e8249040e 0x142467c89ff01c2)) (q (w 0xc5402582dd0a0a 0x1c9c36b401d8b22 0xb7638e8a7681c3 0x2e5400a80870789) (w 0x132e2c08a4e86fb 0x8da291c79b1039 0x23e211bc1850e5a 0x6a42e4453f8afe)))))) (q (q (q (q (q (w 0x29d433588f48a8f 0x60c15180648adb 0x1cb41b783df07ba 0x129436281da86df) (w 0xe841d183c6894b 0x15c60b385ac8743 0x31922b9c55d16e9 0x15fe39682a509b6)) (q (w 0x1f322c3c0b701e1 0xe440a5458b85ee 0x174c13385ce8297 0x2d424680f084cf) (w 0x136c3a9844707ea 0x2e8205ac0470856 0x9fc35940f183e6 0x31842a541f38786))) (q (q (w 0x179426d86b70dae 0x163636c84a48857 0x25844aa866109c9 0xdf6360837d09cb) (w 0x102448c84a71261 0xdf44a6858d0026 0x16cc4a786c312ae 0x13921bec6c512b2)) (q (w 0x255c1be87150e4e 0x253c4ac85b30d86 0x129c429437d8d8a 0x1b5c204c919061a) (w 0x1022009c0dd0026 0xd2a18ac0dd062a 0x17742df840990c2 0x128448c84a71262)))) (q (q (q (w 0x4c3938955062a 0x544a686c112c2 0x1b144ac837d0bca 0x70c56340138b1a) (w 0x1c9c330893112aa 0x258436b8957094e 0x25342f286c10d86 0xc5628f894e8387)) (q (w 0x240448c89590386 0x17744fb89308387 0x25841a588611486 0x255c07089550d82) (w 0x16340e185e70d86 0x3864a689590026 0x4241f4875706b9 0x1ea412d879d0e6e))) (q (q (w 0x2e5c61483c30f4e 0x1d342e280a90352 0x20643dc8435105a 0x27dc42a885710b6) (w 0xd4c2d98173039e 0x106c430822c8153 0x255c4a986c10cc2 0x25543618275068a)) (q (w 0x79418589310152 0x256434284f30b1a 0x2404454887511b6 0x384173894d0026) (w 0x107426f894e8153 0x3863308acb150a 0x2a240d382610739 0x17143018295169e))))) (q (q (q (q (w 0x205c3b288651802 0x316407088211432 0x1b044b08661125e 0x255c2d988a911b6) (w 0x205c0e640e18d86 0x124070894c82e7 0x16cc0b940e19232 0x25840b98408834f)) (q (w 0x255436189570d82 0x4c2c680a901c2 0x2582054c9590b66 0x25540d386c10812) (w 0x2e5448c40e192ae 0x38636180e082e7 0x1f1c20e83fd0f91 0x11544a784db09be))) (q (q (w 0x12436089610cc2 0x3843618957172a 0x4c2c689590152 0xeec14489188027) (w 0xd0c42d874d12b6 0x206439889588153 0x7bc0f3892481c3 0x17645738a64834f)) (q (w 0x2cc00180928387 0x73660984888127 0xf1a0f3c119142d 0x45c2a28549096a) (w 0x19bc30a41e783ce 0x986060850684b7 0x13e213aca9f05d1 0x2a7c2f842e98d82)))) (q (q (q (w 0x9d6361827505d2 0x32720abc0cd02ad 0x2402174c39102da 0x12443c3430b8a3a) (w 0x1c7428286eb07de 0x124361854a8687 0xd7626d87270bca 0x1d3c03d84b91821)) (q (w 0x1ec03b859486fb 0x137c07485088777 0xd7436b84db06fa 0xdf639385e50d86) (w 0xdf428580e90f8d 0x179439386d709b6 0x3ac2d740e986ba 0x179436b835d0f8e))) (q (q (w 0x137a1bec72709b6 0x1b5c37980eb1846 0x3a41ae85e50e4e 0x124413840e986fa) (w 0x136c1be80e900c6 0x2f7a074c5e50e4e 0x2ba075cb5f0d86 0x1f407542719646)) (q (w 0x1f636b85a50b5e 0xf1a075c1a71a11 0xcdc0d3c3a7074a 0x34240548c0a86bb) (w 0x2a6057896112be 0x1dc04f864b0031 0xecc19d82771086 0x12f40548337098e))))))) (q (q (q (q (q (q (w 0x93c122825105be 0x1874324865100be 0x1b0c0ec86c500ea 0x1b5c17380e90d82) (w 0xf200cc07d09aa 0x384431400b8016 0x24c412284bd07a6 0x9c41eb8c830c9a)) (q (w 0x3ac1c340758d82 0x1b0c1a2807512be 0x1a8403e84d50d82 0x6414086d70602) (w 0x1b040ac401981d2 0xfbc36286c301d2 0x10f404340198032 0x1940a085af03da))) (q (q (w 0xf8c1ef8ca90492 0x1d62628313030a 0x217a03ec57912a5 0x1aa204fc5570af2) (w 0x208a054c63713e2 0x3860e4866d071e 0x74a03ec07d0de9 0x20ea075c4630c82)) (q (w 0x15020acc5b7056e 0x85a0e4cc150872 0x177c00241d3868e 0x7b629787da83b3) (w 0x23da124ca4300a9 0x27e4140427191d6 0xcc24342779486 0xd2436c81b9135a)))) (q (q (q (w 0xf20dcc7b71486 0x13f44f181b904b6 0xd2415884f3131a 0x6e61db87b71486) (w 0x141212dc3ed0599 0x1864339830187ee 0x82413b858d0c2a 0x18743e1838d085a)) (q (w 0x96a189ca4313ee 0x142442380a50072 0x1b1430a81630b12 0x1edc2f383490562) (w 0x10b410482770d86 0x29fc07b85490c3a 0x163418982b1066a 0xe343e18a4313ee))) (q (q (w 0x16642cb838a8073 0xc4c294803910de 0x1bc413882bd063a 0x29fc0948485176e) (w 0x16340dc87b7108a 0xe34216820904ee 0x2a8c4fb861d0f86 0x267201cc2b11486)) (q (w 0x268401e85b103da 0x16340dc86c30072 0x10b453f820904ee 0x27dc1c68aa30c3a) (w 0xe63e18a430562 0x1d458b82ed120d 0x2e541c481eb08f2 0xc7422f852f0652))))) (q (q (q (q (w 0xd2436c82b1057a 0x1ca427187c30f6e 0x290c27189a5103e 0x6bc23a82d080eb) (w 0xdda0dcc7b7102e 0x26744d881b9172a 0x16c43ed833d00ea 0xe41a482b103de)) (q (w 0x26844f189ae80eb 0x1b0c521834900ea 0x19c08340758196 0x290c02a82808197) (w 0x5ce0b9894c80ab 0x2f6401c81af0d8a 0x15403a87b70562 0xf3201cc3450692))) (q (q (w 0x10b453f821101fa 0x225c46682710f86 0xe44ae40558072 0x233444b89f480eb) (w 0xf74654831a8373 0x1d6364807483d7 0x8ca0f6c05b0859 0x53c2168a7f0196)) (q (w 0x13ec05587db020e 0x1b8461987c30562 0x155c52188010692 0x1dd43d28093042e) (w 0x82c3a2875f0efe 0x9c43e182b10462 0x4cc61984850046 0xb4452183490dc2)))) (q (q (q (w 0x16342fb87b70692 0x24e1588a431866 0x29c46685b504a5 0xe413887db0126) (w 0x4cc61984850046 0xd241688a430dc2 0x1d12049c7b70562 0x121413887750462)) (q (w 0x290c1a486e11866 0x15143b884388157 0x41c4d98597028a 0x1dfc07b852f0b32) (w 0x37c05940cb8e8a 0x24c27d80950156 0x1b840998023162e 0xac41a482d11486))) (q (q (w 0xc41a740238f6e 0x7ac0be857f078e 0x24e15283a107c6 0x187435686730b19) (w 0x134c3968a431866 0x145c5858c812b 0xa9449540058c3a 0x27440b181af0d66)) (q (w 0x26cc2ae8bc100aa 0x1874242823d000a 0x290c1a48c330dc2 0x1e4011802504e2) (w 0x25401c88cd092a 0x172002c72d09a6 0x6bc011405583b2 0x85c2ae8ab680bb)))))) (q (q (q (q (q (w 0x2f245d887a10eb6 0x16842d887db157a 0x265c4e481b10352 0x17449585e90bbe) (w 0xac446680551366 0x1f0c52188170692 0x8c012803904e2 0x1cb417c809280bb)) (q (w 0xaf418e892b12ba 0xe402e80050db2 0x32a002c023035e 0x2abc00f8217011e) (w 0x8040e881db0352 0xa943ed895d05f2 0x1e940d7892b0b82 0x1544c68b770ebe))) (q (q (w 0x1f0c1588b65137e 0x187401281a304e2 0x1b842428023047a 0x1b640028c330692) (w 0xe44eb8a430072 0x53c0f640058492 0x85c04d810700ce 0x1dfc3e182b1155e)) (q (w 0x943af87a50e8a 0xd24370848504e2 0x8c5218c33047a 0x6141c481e880ab) (w 0x26fc19482e70e5a 0x4842b1812916da 0x1b6415882bd063a 0x275c3e187b70692)))) (q (q (q (w 0x5aa02ec0390492 0xbc416687db09f6 0x1edc15881af0b82 0x1efc3ba80dd076e) (w 0x9c4002805d0e8a 0xd243708485047a 0x8c0128a431866 0x1f6c2978054800b)) (q (w 0x29fc0c881290b82 0xac44c2838d085a 0xd2437080230f86 0x290c01c80051866) (w 0x1601c807513be 0x79a011ca5300c9 0x18dc3af40258226 0x15637086dd06ae))) (q (q (w 0x1542ae855b0ebd 0x17605e850880ab 0x2f0a03ac77d0515 0x914120408f8e3a) (w 0x25608780648127 0x2e342d2409b8672 0xd741d940ab89a6 0x19203bc07700f2)) (q (w 0x88408a810b08c2 0xfac02140cb8452 0x28a06fc661062e 0x1c7400541078222) (w 0x4ce5fc88cc8017 0x10fa0ecc67315e9 0x4cc15d41db8bd2 0x3cc34d857083cf))))) (q (q (q (q (w 0x5ec393830d0d42 0x253c585813a83d3 0x1bfc43187b915ca 0x59407684890976) (w 0xd142b5816902ce 0x1b3404383c502f6 0x194c0bd81e90b52 0x21c39380110d82)) (q (w 0x10342ca85a881db 0x2b1c0df89548277 0x1b1421b41bf80fa 0xcc00a801883d3) (w 0x14644aa89010e4e 0x3a200cc5e50a2a 0x254200ac033002a 0x1b140f4894f0032))) (q (q (w 0x1b6436285bf00e6 0x1341a24019868a 0xce36c86c50b7e 0x2404361842b0629) (w 0x4c5b78727150e 0xcc4ad8019120a 0x1134282404d8d8a 0x1b0c076816280e7)) (q (w 0x164403940e98d8a 0x4c4a7845501d2 0x256c00c85e70bca 0x16a2039c6c50066) (w 0x31cc19c813b02d2 0x4f400d801f13da 0x105424181410272 0x18402f85050a12)))) (q (q (q (w 0x6fc057401f8d82 0x208450c800510ca 0xd14329816314d2 0x4c211804d1262) (w 0x1b1400c803312b6 0xea403240e98b7e 0x4c00f80e90606 0xcc4ad87270032)) (q (w 0x7e362894f00e6 0x1b0c00f80150855 0x1b14019895b0e4e 0xeec5c0822a802b) (w 0x10a42ca81890036 0x1bcc2698695167a 0x50409e86a30b5e 0x18fc28285090182))) (q (q (w 0x64360801316de 0x1b14019895b0e4e 0x26a00ac015009a 0xcfc057807103b2) (w 0x298c3708389007e 0x1f5c31b886110b2 0x117429a815d0fb2 0x62c43a844908ce)) (q (w 0x4c3398495068a 0x65c00c803312b6 0x544aa89530aa2 0x6e09982710d8a) (w 0xc8c04c814f1731 0x1f5453182690a6e 0x1b74624884f146a 0x234c30981210c3a)))))))) (q (q (q (q (q (q (q (w 0x254c0cb85510036 0xd1400a89550316 0x19cc24a85bf0b62 0x64019895b0026) (w 0x6e13881330d8a 0x96423482410a91 0x4c339801b05c6 0x1b1400c803312b6)) (q (w 0x2e541fd804e8037 0x256c00c8c4f129a 0xd1400a818b0066 0x9ba00fc6c50d82) (w 0x72400f80af0226 0x540c5861d16de 0xcc4ad8013068a 0xfe00d86c50032))) (q (q (w 0x8a422d80bb020d 0x12642a2404d8472 0x1ce02f822b0222 0x1ec40f280b902e5) (w 0x3144988b25009e 0x1cc0c686a50a12 0x7c31b86390e72 0x21d4090804d015e)) (q (w 0x16c43608345002a 0x11ac30a801b0b7e 0x256c009803f0c26 0x4cc36280190066) (w 0x1f3c11a401f84e2 0x24c40278039172a 0x2bc1a280bd016e 0x1945f182210a12)))) (q (q (q (w 0x184c231846b003e 0x4c36080150c2a 0x1b1400c803312b6 0xec4185401f807e) (w 0x218436180051262 0x544aa8345158e 0xe6362801f0ca6 0x201c01c85f5015d)) (q (w 0x256c00981630c22 0x64362801f0066 0x7e00d80150392 0x234c16c86530991) (w 0x13c38483fb060e 0x186201cc6c1068a 0x13c01c83fb16de 0x62c42f894d172a))) (q (q (w 0x256c00986c1068a 0x254c2a880190066 0x1b1400a8955003e 0x25c1d681628073) (w 0xfe30c861b16de 0x28d43ea87771179 0x65c1a28019109e 0x255400f89530aa2)) (q (w 0x2b72026c6c5002a 0x25341a98931018a 0x1b8419f833904e6 0x254c2a8810b009a) (w 0x88400a8955003e 0xfc11383c70452 0x256c0098039015e 0x6c36280190066))))) (q (q (q (q (w 0x2640938ca2809b 0x1f645ab85370c72 0x218c43087b11486 0x194c2398ac701b6) (w 0x51402688d300ca 0xfc1108227078e 0x62c43a8039015e 0xcc4ad8013068a)) (q (w 0x6c2df85b10032 0x7c4a98551032e 0x9c4362801512aa 0x6400d801f0602) (w 0x15e411285d88027 0x19200ac953032e 0x54025846303fa 0x256c2df83450892))) (q (q (w 0x1b14009895f0022 0x12c4ff849c8033 0x254200dc0110d86 0x12c44a7851504c6) (w 0x184c05080650a36 0xf5c4ff870b12aa 0x6436080110d86 0x7e362801312be)) (q (w 0x187414a8a2703ed 0x72a019c95b0cb2 0x9b40e181ad010a 0x256c2ec88650cb2) (w 0x105c4a6803992b2 0x1cec3d087910066 0x114c15a82b30e7e 0x1d9400f89591462)))) (q (q (q (w 0x542bc85d910c2 0x6400d8953032e 0x256c43a85bf068a 0x674498831d0022) (w 0x4cc362801312be 0xe40b08aa8802b 0x1ec457282b50566 0x65c03e85b910c6)) (q (w 0x21d4025895912a6 0xd14008895b0cb2 0x674498831d0b7e 0x4c4af81df129a) (w 0x67a00cc1330d8a 0x14344a885050826 0x7ec4aa8c8301d6 0x257c00a801907ae))) (q (q (w 0x193200ac6c50026 0x6600883ef07ae 0x58415a88871405 0x1ec414388370e46) (w 0x218c432881915ca 0x4cc2d886590bb2 0xdb4012401b84e2 0x256c43a801a803f)) (q (w 0x644aa81970037 0x24c4090806100be 0x5400f8953033a 0x1b14009895f0022) (w 0x16fa00ac3450b7e 0x4c4af801100fe 0x24c42b480198d8a 0x146c5d9894f0036)))))) (q (q (q (q (q (w 0x1f640cb85bf0b2e 0x5405785ab10c2 0xd144a985790d86 0x1b14009895f0022) (w 0xd415c811c8037 0x86451884e70b46 0xb744ac8951129a 0x196443a808f0686)) (q (w 0x218c5728819032e 0x21a43a68865106e 0x15e400a80af0b56 0x70c361801b12aa) (w 0x16fc360834512a6 0x4c4af801112b6 0x6e13881330d8a 0x16c400d8bab1261))) (q (q (w 0x16ac43081970b7e 0x15e43618015015e 0x257c008834512a6 0x238200dc6c50026) (w 0x4449880d7003a 0x76057811f0432 0x1d3400e8019108d 0x2c598886919f2)) (q (w 0x6c01e811f0096 0x256c32c8015015e 0x16fc009895f0022 0x1b041a286c50d86) (w 0x218c5728b0a8017 0x4cc1388a9c8023 0x5613887388027 0x1d6a00cc2711415)))) (q (q (q (w 0x9c402c401b84e2 0x7e138875e803b 0x1aa012c2710e89 0x1d1a019c13304e2) (w 0x1d8a01ac13304e2 0x1d9a01cc2710266 0x27ca01ec13304e2 0x1cda01fc13304e2)) (q (w 0x4cc39f404b8266 0x166099873a809b 0x1d0a004c1330011 0x9c42cc40618266) (w 0x9c40998bc080d7 0x4cc13889b680e7 0x1fe138878e80fb 0x3e0998271001d))) (q (q (w 0x3e2047c1331791 0x2ec204bc2710266 0x1b1a04dc13304e2 0x204a05cc13304e2) (w 0x282206bc13304e2 0x4cc20d40db84e2 0x9c443640e984e2 0x9c400640eb8266)) (q (w 0x15e1388056801b 0x3b609982710739 0x3e61388133025d 0x41e0998271031d) (w 0x42e0998271072d 0x44613881330945 0x42613881330211 0x476099827105ad))))) (q (q (q (q (w 0x15208fc2710371 0xe400a405584e2 0x4be0258014824f 0x6a099c3510379) (w 0x14f429c808f0aa6 0x4ee15787008273 0x274209ecaaf13b9 0x163436e414589ba)) (q (w 0x34e1d380d282d3 0xf1a0b9ca0f022d 0x9d40a240d381a6 0x173c24f8298828b) (w 0x218c4308ae50eca 0x16e432c84650dea 0x62e32288ce8313 0x18620c7c3731111))) (q (q (w 0x27fa0cbc3270412 0x1e4c0e5419d8b22 0x17a405a419f807a 0x10e40af80f2816b) (w 0x8a0dccb5f08b6 0x6f60ea82050526 0x6fe20984cf088d 0x72610182470409)) (q (w 0x7240e8848d0b0d 0x6fc0328443081e 0x10ea0dfc04705fe 0x6f41e341c981aa) (w 0x6f602382ff037e 0x7440da802d0341 0x1a2408e837e8343 0x195414c8295110e)))) (q (q (q (w 0x5fe187817e836b 0xf520eac50f14d1 0xacc15a85c90012 0x3040bf40098d76) (w 0x130c5b88cd482ff 0x11400e87f883b3 0x296401c889e83bf 0x7ae0e881f483d3)) (q (w 0x7b629f8269007d 0x114c227820d025d 0x7f607b8c8e83df 0x30d429b814f0215) (w 0x28d43ea86f904d2 0x35407942058ade 0x317435940f382f6 0xe440ee42198c2a))) (q (q (w 0xad408241dd82da 0x8a615280b0844b 0x136426983a106dd 0x155429a422b85e6) (w 0xa6c1e34233889e 0x2c4e44235837e 0x1f5408382d28473 0xacc15a87b90866)) (q (w 0xff40208b40847b 0x17240f88a6b0d1a 0x20643cb8ae5106e 0x16c432c886310ca) (w 0x299c133819e8083 0x2ec03241f18b62 0x2ee28285090826 0xa320adc16702b5))))))) (q (q (q (q (q (q (w 0xfc406d41678f4e 0xb2436f40db8d12 0x5e40e442418b8e 0x7262f4823482f3) (w 0x5e60bf81790379 0x620bfca4500b9 0xe6c2a641bd8c6e 0x11742e88094846b)) (q (w 0x89c11080cb078e 0x13b43ed40958c26 0x176613805c8197 0x13205dcc270175) (w 0x1c5534221856a 0x32a122c1cb0326 0x2fca065c07f056a 0x113c09742478032))) (q (q (w 0x2bc4b9412f88a6 0x5bc1c883bc815f 0x94e0d581ec8493 0x5212ccb7b00c9) (w 0x2804196425b8ef2 0x4e42a7853884c7 0x99e00283328273 0x4ba136c09b0271)) (q (w 0x25cc4e8810301fa 0x22a081c00b112e 0x1852045c227074a 0xad40974095812a) (w 0x277450e89d0825f 0x2c11142278016 0x17a402381b88447 0x2c0aa41b985fe)))) (q (q (q (w 0x9be0058cd282ab 0xc62138c00b12b9 0x96c08242738bd2 0x96e0058ce4820b) (w 0x14d429d815118b5 0x3084134803882a3 0x9de00585f284eb 0x1b32140c00b0bdd)) (q (w 0x2c488428b8016 0xa5600589448527 0x277214cc00b132d 0x2c39942bb8016) (w 0xb5e00589d68593 0x1cd216ec00b13a1 0x2c4c242e38016 0xbce005889685e3))) (q (q (w 0x21c2180c00b1771 0x2c29243038016 0xa60058028860f 0x3352185c00b0bf9) (w 0x2c556430d8016 0xc560058c7e8627 0xcc218bc00b0e0d 0x2c54843198016)) (q (w 0xc8e0058b268637 0xf6a10dc00b0435 0x2c044432d8016 0xcc6005859c8113) (w 0x47a199c00b0f45 0x2c09e411f8016 0x4ee005813a827b 0x288a005c00b0955))))) (q (q (q (q (w 0x8e416e8b4f092e 0x3c219aca9f05ae 0x3c62f4829b0e2e 0x2f7219bc54317a9) (w 0x96c5d4433d80c2 0xa6e2f4829a84b7 0x2d2013c02701d5 0x164c03b40b585ee)) (q (w 0x3ae271823280ef 0xba2017c721005d 0x15ec0ab423385d6 0x6b632b81ac82af) (w 0x32084c7e70211 0x14402b40018002 0x146117811c801b 0x2f5202bc46317a9))) (q (q (w 0x11a45ea411d88d6 0xbde2c28bd485d3 0x2f521a1c58917a9 0x44c5ea41198232) (w 0x46e08d8bd48227 0x2f521a2c54517a9 0x15245ea43478a82 0xd462948470869f)) (q (w 0x5a1a9c52908d9 0x14a42ca40178a52 0x256616809486af 0x55a031c0630551) (w 0x1af40a8415782da 0x6159800082a3 0xa42006c0530019 0x95c028405380ea)))) (q (q (q (w 0xb4641835c80a3 0x11c22084d509a2 0x29ac57385d880eb 0x1a2423f868c84af) (w 0x138c3ff89e28523 0xdfc0c880508553 0x126c443868908a6 0x20d42e386031446)) (q (w 0x2b9440b87d90eca 0x14657987c91042 0xdbe2dc8a3b0cc9 0xdde16e861f05ad) (w 0x1f6c06882b70135 0x114c29a437d8fb2 0x40a1bec7d906fa 0x1c42081c0af056e))) (q (q (w 0xe1e1bb84a50c3a 0x4c10984ef0135 0x1f0c3ec8327073e 0x218451f40138562) (w 0x4e1c680130717 0xbc4057838b17e9 0x14bc62b43979812 0x1f0c193839f0bf6)) (q (w 0xa541588013072e 0x18942d98bf505e6 0xbc4057838d0c4e 0x107c3c040139812) (w 0x26c047803f07fe 0x17fc10882130202 0x642d983270652 0xc9e31286270036)))))) (q (q (q (q (q (w 0x14e408080fd024d 0x3f633386690bf2 0x14d410984ef04d9 0x14cc19743298c12) (w 0x40c62b43978d7a 0x1af419741038a6e 0x6401f81010a7a 0x17ec2fc80fd0aa6)) (q (w 0x1f0c2b786670cd2 0xd440c540fd8fb2 0xc9c24a87870532 0xc94190803f0026) (w 0x1bb400c83e70202 0x84c2a9826d0272 0x187430483290422 0xc7425283770b66))) (q (q (w 0x218c3b287d90f86 0x189431380fd0dfa 0x2fd42b782f305ba 0xe1c60482f1071a) (w 0x1bb419f832a8027 0x17fc1cb81030a62 0x1f0c3ec80fd0026 0x18942d982f30c3a)) (q (w 0x15bc25282dd0c4e 0xbc41c6831d17ea 0xbc41c583871812 0x4e5fa83871812) (w 0x2c07ec6cb04e1 0x14da080c3871812 0xa3207dc0fb09d2 0x5bc12483bf0616)))) (q (q (q (w 0xa543d6803f0722 0x30bc00f8019067e 0xbc417985530dda 0x62e2188a688207) (w 0x13343f980fb0071 0xbcc3e8818b048e 0x21843ec886315ca 0x49a07dc56f169e)) (q (w 0x3ec093c17102de 0x21a43a6810305e6 0x187407e8239169e 0xb7431386250c3e) (w 0x30242b782f1094a 0x4c0578bf5070e 0xcea07dc101175e 0x3dc1048a531906))) (q (q (w 0x1d9414c85390c12 0x1f4443084c10fb2 0xb74228856f0dea 0x13c40b881048207) (w 0xbcc29a85390206 0x1f642288069015e 0xb742b786f510c2 0xb4417580b280d3)) (q (w 0xc15981910596 0xa543ba87a5042a 0x30bc012801f067e 0x182403485530dda) (w 0x218c43087b90eca 0x187407d84510dea 0x189c31285b305e6 0x30242b782f105ba))))) (q (q (q (q (w 0x4c0578bf5070e 0xe08084a5175e 0x23c09c82250f61 0x19e0338609041e) (w 0xa1c034c12f0f61 0x154c2d980670a5a 0x9400d82950efe 0xb741798553185e)) (q (w 0x1d943ec8863015e 0x15bc1c786fd10c2 0x37418140fb9812 0x4161b4858a8207) (w 0x1dfc047806900cd 0x409980250036 0x1bb2000c7b90b66 0x2c2c14c81c906da))) (q (q (w 0xc2c31486cb0472 0x9c408282950002 0xbcc03c81030526 0x218c57280af175e) (w 0x1f64434874d0eca 0xbc41c786fd10c2 0x19e5fa8c090ade 0x7442748af101a5)) (q (w 0xb9c18582e50c52 0x41406a82950002 0x2ebc16e82f3034e 0x9541e380af05e2) (w 0x1d9443182710526 0x1f6407d88690e9a 0xbc41c786fd10c2 0x19c0818c090ade)))) (q (q (q (w 0x187400981010006 0xddc313862517ea 0x12945d782dd070e 0x2c008834a8003) (w 0xa6407e82dd0472 0x30245fa8c8314a6 0x2d641a240038dda 0xd3a008c06d163a)) (q (w 0x1412009c34707a2 0x4628480130022 0xe1c30e80010006 0x129432384a5175e) (w 0x1c22000c93d06ee 0x32416d82df05ea 0xe1b48bdb1492 0xdda033c449068d))) (q (q (w 0x430e84a51626 0x1a62b583448003 0xa62036c3f908dd 0x2e4c13740d38a2e) (w 0x1f64075837c81f7 0x138c1c686ff10c2 0x40663e80ae81d7 0x1fda081c11b0689)) (q (w 0x1c942d74105809a 0x4ce3298612825f 0xd1a09cc057068d 0x2c20b7c2e905ee) (w 0x4ba058c29f04a2 0x1c94058864d091e 0x205c52182408163 0x6140588648825f))))))))) (q (q (q (q (q (q (q (q (w 0x306c12782068163 0x1920b8c0470bd2 0x10820c5c61300ae 0x8d20c8cb770ac6) (w 0x13541ba41a785d2 0x72639283111726 0x46a103c11d0c25 0x46e089820711aa)) (q (w 0xc205ecc930179 0xc60ff82010bd2 0x30220ffc2e9068d 0x662100cbf516a2) (w 0x834156420f830a 0xe3437f80eb10c2 0x180c0f7860481d7 0x7be2fb800105e6))) (q (q (w 0x19428481410dd9 0x1a04208420d8c9a 0x12a409581990546 0x8e2095c399030a) (w 0x1920ccc00b1616 0xda418f80bd148a 0x5fc03240bd818a 0x5fe52b82e2818b)) (q (w 0x654376890514ad 0x20641314215860e 0x1baa112c8630c52 0x65410a8c2b05c6) (w 0x20c10aca87060e 0xbd405e82da846b 0x1d945a18bda817b 0x168c120c8330712)))) (q (q (q (w 0xb5c05e86290b7a 0x300c604814505ba 0x2c342d18224817b 0xb7405e80af071a) (w 0x30240a282d70002 0x66205ec3331806 0x2c344318ae50d96 0x8961788c09028a)) (q (w 0x89438980e31459 0x2bc1bd87870532 0x85411a80bd06d2 0xdec01182f104e2) (w 0xbc411a80bd06f2 0x2f6543821504e2 0x38e05e890503f5 0x30c28384830959))) (q (q (w 0x1b940ca826f04f6 0x2f45e180e306d2 0x15ac03340bd84e2 0x1bc03b80168187) (w 0x5fc3764017843a 0x17c05d406f8dd6 0x2ea02fc1fb0b76 0x17c0a0836b186e)) (q (w 0x1804376405f9826 0x2da03bcc83041a 0x38e02b850917a6 0x506529819d1965) (w 0x24e376809306b9 0x1bb40f080e31905 0x108c30e800104ae 0xff411c86591896))))) (q (q (q (q (w 0x142428280c10d96 0xb5c604829904de 0x1f0c4ff819681c7 0x29ec3a088610666) (w 0x141406084830026 0xd04158826f0a12 0x2bc1c680bd052a 0x302413880e305e2)) (q (w 0x17c609807681c7 0xa0202fc5050826 0x39c0728445069a 0xbdc1a385a700da) (w 0x5c127824b09a2 0x1b2c03b820d0126 0x17c0a080c1016e 0x104c2848c830dda))) (q (q (w 0x1be200bc505081e 0x1ed451a8a7b00d2 0xa4c60982eb059a 0x8a02fc295014a) (w 0x2dc02382ff0342 0xd041c6805f0182 0xbc460482950562 0x103c00b80af0626)) (q (w 0x38c05e85090a0a 0x9c4364802f04e2 0x46c08c8162802f 0x17e02b834f005f) (w 0x1ba034c0170619 0x294c2848c830182 0x325405d406d8606 0x5c036806880df)))) (q (q (q (w 0x57c21d827080db 0xd14174843908b6 0x8e2008c011069e 0x1d042d8807781fa) (w 0x1f0c18d80f70022 0x51c5e388610526 0x2fd4034813b009e 0xd041c682b1002e)) (q (w 0xa54178806d015e 0x2c52008cc09017a 0x74c00d4017883a 0xac4047809b0f42) (w 0x46157801080d3 0x52036c2b30441 0x32429040938f3a 0x15ac1a3402b8056))) (q (q (w 0x40c08985ba8137 0x15c08e8c8300ca 0x27fc0c540a5868e 0xf1c08c8344817b) (w 0x38e33c86770193 0x396071819b0149 0x14f2073c1df0d19 0xce407b810f16fe)) (q (w 0x40e2fb89ff1426 0xf1a087c343078d 0x43c071411b875e 0x7ea071c6790cee) (w 0xe1b48003017e 0xf1c1b68113022d 0xd0c17b819b017a 0x55205ec0e501c6)))))) (q (q (q (q (q (w 0xc2401540bf8022 0x38e503802b85b2 0xda4127802b00c5 0x18e1b480e28057) (w 0x28d44508b330135 0x18c0d18a29102a 0xae596802b0916 0x18e2d182410e31)) (q (w 0x18c314802b185d 0x302416b81450472 0x3f4178800105ba 0x100c036402b8022) (w 0x18e40b87db114e 0x67c12282871055 0x1e5403188210112 0xfc019803d0fd6))) (q (q (w 0xbcc5998ad10286 0xb5c0a282390312 0x78a04dc2dd09c2 0x18c41b8ab10fee) (w 0x218c43088651032 0x6b40c484e10136 0x2ebc0a28239052a 0xbc416e8c0905ae)) (q (w 0x10bc07e8b2105e6 0x165c05f8001063a 0xcf2015c02b0022 0x21404482b70572) (w 0x218c4328ae5177a 0xe3458685a301be 0xb5c5d78239015e 0xbcc178800105ba)))) (q (q (q (w 0x4407e8b21153e 0xf1a015cc090056 0x29408b8b8105ee 0x30bc0fd86430226) (w 0xc116406386d2 0xe03186f70712 0x18e16b865900ed 0x2b64314827d0631)) (q (w 0xbc40088c2f0c3a 0xf6204dc36905ae 0x1fc01f80990fd6 0x219441b809a814b) (w 0x18c008802b0006 0x171423d84588007 0x32c03684030f06 0x138440b820b0fb6))) (q (q (w 0xfc3f5803d0b62 0x26c41081d48137 0x2ccc37a81430996 0xa44073409b95a2) (w 0xbcc2fb809a8197 0xac59980bd0472 0x445d782d705e2 0x18c4065409b852a)) (q (w 0xe3c142812d0d12 0x171430e8618817b 0x1d401683fd0702 0xc2c1498629008e) (w 0xbc400882e705d6 0x6bc020402d852a 0x1643c881cb0512 0x2f41058bbd056a))))) (q (q (q (q (w 0x10740e28271005a 0x29a45328161079e 0x1d3407e82390b62 0x21a440c8ae5106e) (w 0x26c431886110ca 0x13840318003052a 0xbcc17882d7175e 0x2fc21785970022)) (q (w 0xa1404040038056 0x1e540d981cb1452 0x12c030878b0fe6 0x1f6c5d582b70572) (w 0x29940b0800d079e 0x79436582390b62 0x206443082f3085e 0x219441b886315ca))) (q (q (w 0x412015c2d7161a 0xf3c3ed80450572 0x8e42d88161038e 0xa2434682910d96) (w 0x20dc138802b0c52 0x218c430886515ca 0x2bc2708063161a 0xbcc17882d7175e)) (q (w 0x10bc2cb80110006 0x14d2001cc09017e 0xd12015c57d093e 0xa016c1190686) (w 0xbf43ed404198fa 0x112419b40458f6e 0xe7c301856b01ee 0x13843e2882b18ae)))) (q (q (q (w 0x8e42dc838d177a 0x404182950562 0x7ba030c2dd0016 0xadc15c88610eca) (w 0x3ac62b86ff0ab2 0x16e41c6800105e6 0x402031c4e305ba 0x445d782f100c2)) (q (w 0x2bc2bc806280c3 0x8e400580610082 0x3024178800301fa 0xc4558011175e) (w 0xc0088ba88007 0x4601d84388007 0xe13886c90005 0x9ca01dc5230b8d))) (q (q (w 0xd94302404189b6 0xdd400983e080c3 0x1b9c37582510916 0xc3928b670986) (w 0x18e0c780028027 0xed203ac4c30005 0x2c2040cad50186 0x20e00181c90986)) (q (w 0x226204dc1ff0191 0xed2058c0030732 0xe8c1f140bd8eca 0x191c00140bf82fa) (w 0x3260ec80028187 0x101c14c80830631 0x1d603a8ba88107 0x20a044c19f0111))))))) (q (q (q (q (q (q (w 0x8e432c80750002 0x2ea45d782d701fa 0x7d408186ec80eb 0x68c3f683630732) (w 0xac4004806d015e 0x2627982f30006 0xa541b98ac103f5 0x130c09d82f90012)) (q (w 0x221c3ed84e90006 0x109440c87d9106e 0x218443281c5084e 0x17640e1825710c6) (w 0x196413885b109d2 0x32421782d70472 0x1d42618bf501fa 0x12bc05040098006))) (q (q (w 0x15c09c84130926 0x20e00186ed06ea 0x16c400680db0b89 0x18744ff80850242) (w 0x2b9441b8b370106 0x1bd443188651032 0x130c5fa813b0012 0x79400183b70192)) (q (w 0x8e432c86f105e6 0x2603a82d701fa 0x62443082ab0179 0x4ec2958ac909ce) (w 0x13cc16b801317ea 0x1d9441b81b4801b 0x97c11784250fb2 0x7dc43088650326)))) (q (q (q (w 0xcd402884e70312 0x2fd4100852b0e92 0x196437885b105e6 0xb7400082d70472) (w 0xe5404440518af2 0x208421382130422 0x2eac491806118ae 0xb5c11c86590562)) (q (w 0xa52030c2dd0002 0x2d9c057806100c6 0x13a42bc80510e4a 0x8e42d881e5001a) (w 0x1d4279800301fa 0x2600482dd0002 0x9c400486c91811 0x2d3403740098186))) (q (q (w 0x2ea400183630732 0x3606480090626 0xb5c00685d705b9 0x30245fa80090c52) (w 0xc14181400d852a 0x3400183731752 0x3613880c30d92 0x27413880b1015d)) (q (w 0x243148825102a 0x514511820909c2 0xb744128815104e 0x14616b80090c52) (w 0xccc02882af1811 0x130c0618baf052a 0x4a028c003001a 0xac406182d708fa))))) (q (q (q (q (w 0x18a414a8301015e 0x1c94004805116ce 0x340318003001a 0x44c5b7802e8007) (w 0xd640d884d68013 0x4e2b280a8801b 0x146152830f02e1 0x2c0a030c38504e5)) (q (w 0x140416382c50866 0x35a031c0030576 0x71424a85d315ca 0xbfc1018273083a) (w 0x18a42f480470262 0xaec17981a3035e 0x136c60482390b62 0x2a2c2e4406f8006))) (q (q (w 0x212c178821b00de 0xaec31c86370632 0x8e42d8806304e2 0x18e0018295175e) (w 0xbc4037c84b0631 0x171440d885713ee 0x8e42d882bb00c6 0xc62031c003052a)) (q (w 0x18a4147802101ba 0x215455182f10afe 0xb4c3dd87b90e96 0x18e42e1802706b6) (w 0x10bc15d86850c3a 0x1b43d584ff0a06 0x2ebc201804b0ea2 0xc15982b505e6)))) (q (q (q (w 0x9fc0d7803a804f 0xe6411b84a90c52 0x9c415880af0e5a 0x18a42f480608077) (w 0x8401d82f1094e 0x1d44013831901ba 0x18c1fe84030096 0x16c45d782bb05e6)) (q (w 0xacc26d842f0472 0x3f40018295056a 0x205427b883a8043 0x16c40d78a3310f6) (w 0xee028857e804f 0x208424881330b9d 0xfd411180450832 0x111c20e821b0702))) (q (q (w 0x17a402381310076 0xaec18c80270c52 0x8e42d88baf052a 0xc01084db01fa) (w 0x163c00b81da804f 0xb3c17881af0c52 0x208442787b51546 0x140c27f87db1076)) (q (w 0xaec01383fd09ea 0x8e42d88baf052a 0xc01084db01fa 0x5e1578baf01a6) (w 0x18a41768b930525 0xc62010c72d09b6 0xa5400b80210076 0x5bc42b89e28043)))))) (q (q (q (q (q (w 0xaec11185c91036 0xff400182390b62 0x17a40238273088e 0xc2c17586290526) (w 0xb0415f802105e2 0x5c07e8baf052a 0x2e418d402789b6 0x159430e80f7005e)) (q (w 0x2a8c4fb833705ba 0x12cc154813d0462 0x1f1442a849516be 0x4c45de82731812) (w 0xa4c2f480f1008e 0x86c18582eb0c52 0x136c013802105e2 0x2ebc14a82bb05e6))) (q (q (w 0x9c407e82390b62 0x2ebc0698003002e 0xabc19140179752 0x5e001801701fa) (w 0x1aa010c29d078d 0x4d42e383830476 0xbe05b8506804f 0xea4357826b054d)) (q (w 0x1f4520403b8c2a 0x13ac27680591742 0x1abc2698020808b 0x8639681630d5a) (w 0x1cb4114820f1909 0x14627780688097 0x81202cc1630115 0x18f402f40618aa2)))) (q (q (q (w 0x18e00485cd00bf 0x13bc2a884570a71 0x17c004841080d3 0x18c0d3834e80eb) (w 0x2b4048407d8012 0x20e1a482b10ac6 0x422042c6390379 0x215405381b11032)) (q (w 0x21436f832d09ae 0x2bc1a482f30106 0x20e00182bb052a 0x29c43e081250219) (w 0x2ddc2b1884f0122 0xd241588639010a 0x19ec092816a8113 0x213c02d87b10f82))) (q (q (w 0x1b7c19684d710aa 0x1dcc3d280830112 0xf0401e8033007e 0x2084430856d184a) (w 0x2bc15880050692 0x16c414a82bb05e6 0xdfc5f2405b8006 0x205c0a882c50586)) (q (w 0x23a041c7d90f6e 0x16843ed840b0a8e 0x1f842d888170106 0x91c0a4803e8107) (w 0x15b461280898df2 0x20c406882110c2 0x1dfc00d856f0b62 0x1a41024025804a))))) (q (q (q (q (w 0x2143f8803f029e 0x18dc31c8551003a 0x15bc51a86f90faa 0xf040d4819e80d3) (w 0x135c2b688c7184a 0xd2458f882110c2 0x20e2d882b1000a 0x1d24430852703ad)) (q (w 0xdc4415408b969e 0x11240218a2104ca 0x15d42bb8347007e 0x643d2808b0ad6) (w 0x16c43ae8b77003e 0xaea021c401039e 0xc164409d8006 0x29e00183228143))) (q (q (w 0x1222054c0030485 0xc19840ad8006 0x2de00181cc8163 0x88a05ec003044d) (w 0x1b43d840038006 0x6c0d483ff011e 0x206455e85c70b8a 0x30d41348088811f)) (q (w 0x61a044c80f10c6 0x91c034803f1016 0x18dc31c8c3504d2 0x1a6042856f0aa2) (w 0x2bc02d86230105 0x1a202dc295013a 0x1a141db80630a36 0x1b82034c623063a)))) (q (q (q (w 0x1d42a8851b004a 0x18e418e868509e6 0x9c45bb80850c6e 0x9604e800105e6) (w 0x158c041c4e90409 0x1be41c4806900c6 0x4012884f146a 0xc741db809d05e6)) (q (w 0x1a65ab807c804b 0xe2403185510105 0x1a44278a350df2 0x10a031c31d076e) (w 0x2c1a588611486 0xc74012806305ba 0xbcc279823900b6 0x5c07e8295013a))) (q (q (w 0x9609d8c0917ea 0x94021c0fd014d 0x1d745bb8018804b 0x1d340f9405b8462) (w 0x16c0c8885b097e 0x49c01f8653002a 0x30d41d586f504ea 0x18dc31c861d1842)) (q (w 0x20e0768b4e80d3 0x1b427685611891 0xf0c212807f024e 0xa34572874d03e2) (w 0x215442d81b10352 0x129c4fb84d70f4e 0x9a40348275007a 0x16c43428c351842)))))))) (q (q (q (q (q (q (w 0x19b451d8c7480d3 0x16c124803f071e 0x2b94521874d079e 0x1a4431886110d2) (w 0xbcc09d80770b62 0xbc46048bf5052a 0x94050809d0436 0x4741748010804b)) (q (w 0x166c032809b069e 0x4602f8009015a 0x9615780250085 0x6a43d887c100a1) (w 0xac40ba8855109e 0x27417980af062e 0xe5408f4051852a 0xc6c27584ed0326))) (q (q (w 0x1ed43e0883b0cf6 0xbcc0358b6d0252 0xa5405783490562 0x2c1c0484069813a) (w 0x339c26c841500d2 0x108c32985d3040e 0xa942bf82991616 0x18e430e859709e6)) (q (w 0xf3c1a482b10c6e 0x20844308c250b62 0x9403e80af000a 0x1ae04e8295002e) (w 0x1a441d85110ba5 0xa40ba87b50df2 0x1ac31481af109a 0x208443083cf184a)))) (q (q (q (w 0x1f405782b1000a 0x165c14a801709e6 0x18dc31c85b1004a 0x19ac0394029813a) (w 0xac41e5855d0e82 0x27417980af00a2 0x13a42bc85b1052a 0x12c2bf826e80a3)) (q (w 0x1240d282968097 0x212c465818302c6 0x2e8426d8b791a02 0x4ac13740698e5a) (w 0x1cb41f38069010e 0x1b458086be80d3 0x18a40d7827100d2 0x1b6c2ae801b0096))) (q (q (w 0x187411c85b105e6 0x13a404e86370c72 0x12e025802480d7 0x10cc3ea810715bd) (w 0x15cc42a884f0f72 0x1a4036801b06b6 0xbcc15982b504e2 0x6bc2748579013a)) (q (w 0x7f429b40698c52 0x29c43eb8271067e 0x18a40d780690f66 0x13a4028806b0096) (w 0x18e431b80290af2 0xa5404e80170c3a 0x8e42d885f7004a 0x1e8404b82168053))))) (q (q (q (q (w 0x13b414c8405009a 0x1f0402285c509d6 0x30940d488190f62 0x135c42a884f079e) (w 0xd24619882110c2 0x16c417982b1000a 0x9c2022c09d001a 0x60c1b083e505f2)) (q (w 0x2bc152804b16de 0x1cb411c8029008a 0x12e01282950bee 0x1b4085842502a5) (w 0x6c53d8ab3184a 0x28d451587fb1076 0x2bbc26b881506b6 0xbcc0258629035e))) (q (q (w 0x27400685b1076e 0x114057807d09d2 0x17dc39682390052 0x1a3a025c025052a) (w 0x1b740ae885508ee 0x15e4274804b0ab6 0xa402280af00fa 0xa5404e82390b62)) (q (w 0x3f4012872d0bee 0xa62014cc090086 0x8e40cc8b4f0792 0x218441080fd05ba) (w 0x165c04e82dd01d2 0x5c279829505e6 0x202022c0250e5a 0x14c4128815104e)))) (q (q (q (w 0x160c3be80390f4e 0x2b0c56a84cb0d12 0x218402282d7028a 0xb7400680e91066) (w 0x5c27980290002 0x165c14a809d05e6 0xa61db8c09004a 0xf7405f80d90381)) (q (w 0xe84254803105ca 0xda01cc2a505f2 0xe640c2820f05f6 0x6bc0d88166806f) (w 0x3e40a5811104ba 0x218437c88e90dee 0xac4002838d0f9e 0x240b7811a808b))) (q (q (w 0xdbc041404b805a 0x6a43e7882110c2 0x135c0748a1f017a 0xb740058003001a) (w 0xbcc00b84f30002 0xbc40128597052a 0xe11c809d0436 0x4c45d084b704e5)) (q (w 0x12d4469404d89b6 0x134c2d785a50302 0x2b2028c163078e 0x5ec07785a902ca) (w 0x142029c3a701aa 0x136026805300b2 0xe24356861d03f1 0x4fc0af833902c6)))))) (q (q (q (w 0x2e841c985af026e 0x13413784db0bd2 0x12c2bc809d0436 0x8fc153404d9812) (w 0xd5c359807b096a 0x2e842d7817b02c6 0x58c01d405189b6 0x12c028827700a6)) (q (w 0xebc0b182188077 0xe4c2d7813702be 0xec13784db1742 0x13431484a70c3a) (w 0x1a1402280af0006 0x941798c090436 0xa414a809d05e2 0x215411e884e8077))) (q (q (w 0xb52028c6e114e2 0x11c13981bf16be 0x962029c4db0bd2 0x120c130406980e2) (w 0x1641e3861300d2 0x1a742d3405982c6 0x3bc0568165012a 0x1641d380d502f6)) (w 0x59802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917037),(1,70730646814519806138990648),(2,229256563482677),(4,1085496715363180634),(5,128658296529007),(6,563009330807742509),(7,2804202359321729925138),(8,328071252327896038306395770122518547152986),(9,68726054101069),(10,1747438439814627332),(11,1736884),(12,1769956437951479812),(13,1783467236833591300),(14,1842014031989407748),(15,1823999633479925764),(16,72846488553457669566374046),(17,117111478648988),(18,15033860152),(19,7220805243570705087369415689216004),(20,139650930212920),(21,104576769284041344838918215),(22,123707608784986),(23,959374485789884569),(24,72844569826326987182211224),(25,222656339492894),(26,224855362748446),(27,77380144799395826766373017),(28,5192893613643441462999602597011622),(29,77380624486819677949296696),(30,217708537167902),(31,215509513912350),(32,72846267147478493516079257),(33,2081008),(34,2576175538525904785097641821642756),(36,11275534473),(37,8892389113148044927066),(38,348491351604549773485513522253076616347817),(39,1144037462735388731),(40,170156803755626717902081019107890616959012),(41,596756620472175344082052522137),(42,122417759324477208761040900),(43,129206375243866),(44,2865973829429889657411465938162667775918940313),(45,14500852278520095088644),(46,117111478722722),(47,1085496716571402330),(48,8376949640860850700815582173331514),(49,40047760217178825946036589376165388382),(50,13691617436),(51,14898905163),(54,1787965339506991108),(55,1085491219483140289),(58,8892389095555858882650),(63,31132459499919444575141892),(66,1769983380348436484),(67,13423149193),(68,38368789098877167282088574078093543825408105086980),(69,49516318981387233615791066179722231852),(70,210564866203708),(71,69953158846806324796224751074602614788),(73,1346618072978653188),(77,1058467970773532762),(78,124),(79,4686035994709131272251),(81,873787398487720084),(82,258917621653407770013373442329747923039856083926761476),(83,17047617766),(84,8781708630563980001436),(85,9445818460807936729264),(87,1523770),(88,1144019870951522396),(89,10182981046451145187346),(90,72846082571938719637774489),(91,7084405511050086252693),(92,63140905975313870098120941067699585028),(93,117111478648994),(95,77379554359465331914047647),(98,959366237976281244),(99,14094370921041806483550),(104,12765570287955625025562),(105,1638485),(112,572013781887344681),(116,126035128862781461175377924),(121,8301863596116719902856),(125,1153045213625254081),(126,231),(138,873801142920011931),(142,129206240960602),(143,2877989338365145890834),(145,126034317165502124056412227),(151,15385147566807392395317),(157,1835103),(163,1720444882952659003),(171,15975290231136649994265),(172,227054654545955),(173,123709018071191),(176,196819964190787),(177,132507192090782),(180,208922913775708),(183,129207717453914),(185,918837140468916378),(187,210015244263455),(188,70125556755953532657803417),(204,1612417324895166537),(207,2877899263074399174686),(213,1720444883556851791),(220,72846045777539659759689881),(227,1612349146650714147),(238,314469112544483327303854841881),(243,19949416080169152142262276),(244,945824577541238800366258470942),(245,8670811988390464225443),(246,118488824206714809048744001),(248,108202661236107751830339614),(252,4686036004055584063548),(269,105565196886077),(271,71335294173754012357468323),(277,8892344068356080853173),(281,96718751605150747308843033),(283,8892344059559786389657),(284,1884262),(297,118488824206719757052502081),(301,1835189),(307,4686035996357056487477),(311,1638552),(312,182),(315,128108541313192),(316,131405465313438),(317,959367338091905177),(321,4685936919366223913033),(323,231452701007907),(325,17047535798),(329,1245208),(330,1474612),(332,1638472),(333,8892235967670164725913),(343,255),(366,1917034),(376,1572928),(377,5),(379,123710025097306),(385,1835160),(389,105556941905961),(390,1835208),(394,64382384290980105672786084),(396,1736856),(418,14899429466),(419,14899822682),(421,1720444883825385569),(423,13557252186),(425,927853687049044059),(426,208915598417965),(431,4686036005156035461182),(448,14228742341),(457,9445746390017544257688),(464,113262651236535),(469,14093884486097931083823),(483,13825851550),(487,1612358492500017231),(505,128451984265228652957433923),(515,495455339551563849),(516,1873567271155982433),(576,959379434062127257),(577,13624737989),(595,563009331411722281),(687,1486237360290619461),(709,959370087005331609),(711,8892402623947866644649),(733,1058449279075770522),(741,105563922063512),(750,1878102211830980715),(752,1612358492768493663),(788,1376296),(900,11476992165),(928,572011034853228594),(934,3547457),(944,129660762420795607546544150),(946,3416427),(948,14646976031894496624658),(953,3252501),(972,1711436584052072507),(984,231453774987314),(988,3449141),(1002,3383643),(1004,3416411),(1012,3187019),(1013,3219787),(1022,3449175),(1032,3514721),(1036,3449189),(1046,3481963),(1061,1085491218744877209),(1071,4686035996358868475963),(1113,1603407919570575428),(1154,14295670941),(1175,563006582632587305),(1275,1711436585125814325),(1287,112162871140533),(1303,196819762864207),(1305,195719982514212),(1306,3383679),(1313,3416445),(1331,196819494158374),(1338,1720444883556876367),(1341,210015244476478),(1345,1612349146651181129),(1347,14295670937),(1361,1711436584052072501),(1391,11363464596172608708628),(1394,3449191),(1404,4686036005155968368732),(1410,1603398575265251426),(1413,196819964190793),(1433,210015244632155),(1447,1720444883825385566),(1463,132507057873052),(1467,1711436584387518493),(1492,1835220),(1495,1736788),(1502,231453775011890),(1513,1062978718233223331),(1519,8560325192478562525320),(1528,1711436585126027349),(1530,1835104),(1540,2080894),(1543,1711436583582310429),(1552,1720444883153985567),(1558,1071986469458370723),(1575,4686036004055584088123),(1580,4686036005156035239995),(1587,1085491220154228896),(1638,64382827035356422594650261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x34090808f10a9 0x16430e8b6f13ee 0x8e42d880530532 0x11405780030096) (w 0xa54178821b0d0a 0x5c01282f3013a 0x1ac415080ba801b 0x136c30e8163185a)) (q (w 0x45405140698bd2 0x103c209835317a6 0xe9c0ad80b70a0e 0x12c30e806900f2) (w 0x2dc582406989b6 0x7e442a83891032 0x1a4137406b93ee 0x8e42d8800d00d6))) (q (q (w 0x2bc001804b0af2 0xbc410d8685008a 0x94179809d052a 0x8cc01f400d802e) (w 0x2b7c1e782b50166 0x1ee457287b10e9a 0x94c3b9886310d2 0x1442ae80850036)) (q (w 0x129c070892f0c6e 0xec0068629035e 0x13cc025857909d2 0x16c40578025002e) (w 0x1a1402280030472 0x27414a82f10436 0x9c4604802905e6 0xe02182710d96)))) (q (q (q (w 0xa006c2790071 0x19c3014003855e 0x17a40bc401b8eca 0x22415f87b0804b) (w 0x213c5bb805b0dc2 0x13a403086370c72 0x1a1403a80630aa2 0x1022014c3b70b62)) (q (w 0xa400082dd025e 0x9c4012804f015e 0xa54179809d0006 0x16c400b8bf51812) (w 0x112c0f44025885e 0x204403685350b3e 0x213c42c87b10faa 0x16c2a884e910aa))) (q (q (w 0xf41c483b90022 0x1be453a80c7007e 0x9c43428c210756 0x26a008c5b10006) (w 0x21845218aa30aa2 0x2341a540118022 0x99c057801105ba 0x86c314829b0372)) (q (w 0x10bc012830b05e2 0xbcc04e800304e2 0x4ec5fa8c09052a 0x461818239061a) (w 0x6141d084d30b5d 0x963968271046e 0x3d401080c116dd 0x21c13b819901e6))))) (q (q (q (q (w 0x14410884b0532 0xb9c00b8037015e 0xa5404e800304e2 0x614012872d1812) (w 0x63401740218022 0xd1c0f88483023a 0x20842b585830b02 0xac400282670e82)) (q (w 0x299a002c5b1071a 0xe3c1c88287033e 0x4bc0fc88551042 0xa0c02c861d13ee) (w 0x13402584e90af2 0xbc46048005015e 0x108c2d8809d0436 0x18a400b80530532))) (q (q (w 0x4414a80210616 0x1611c800304e2 0xb740cc80e91041 0x13cc0298299000a) (w 0x442cb8271002e 0x18a460482f3013a 0xa5400180210616 0xa9405f800c800b)) (q (w 0xc173872d04e2 0xa942c785e90156 0xbc439682ed0c52 0xa54001829305d6) (w 0x1b24008800504de 0xf1a001c0fd04e2 0x29a002c02d02de 0x1b2c13886c90006)))) (q (q (q (w 0x3615e800384e2 0x312008ca870005 0x5e00181bb036e 0x2a2010c05d0005) (w 0x87c1c98bdf0d32 0x2a1c01084db0046 0x120403240258006 0x241400140298006)) (q (w 0x14242098ccc805b 0xbe00180210a0a 0x5c0e882a10061 0x2a1c016805d0046) (w 0x96c00140178006 0xc0db81ea8047 0x1402b81728063 0x160018009069e))) (q (q (w 0x162c12683670051 0xa014c00304f6 0xb64001403785ea 0xee00687688073) (w 0xa021ca0f0005 0x17740014045862a 0x13605a80028097 0xa006c00d03cd)) (q (w 0xb8401c40038456 0xcec19c8709008a 0x2602f80090086 0x1cb4001802f01f5) (w 0x2be2001c0230516 0x27460482dd0016 0x145c0378298805f 0xe0118003175e)))))) (q (q (q (q (q (w 0x316201cc0110605 0x27460480010016 0xa2c01b80168087 0xd1a022c01104de) (w 0x17a402384470702 0x134069404789b6 0x1145d7802304e2 0x48a022c0450632)) (q (w 0xf3c15c800f08b2 0x20645728bbd1466 0x51c431886109fe 0x1fa427080430bee) (w 0x4c4978567002a 0x27411c85b11812 0x160401f400f85e6 0x6400780158b06))) (q (q (w 0x4c070892f0ace 0xbcc11c85b11812 0x100c1f9400f813a 0xae403f811f08b2) (w 0xd45de81590fe2 0x160c42a8857109e 0x2c442f87990cd6 0x2bc02185f7001e)) (q (w 0x302400982f101c2 0xbcc27082390b62 0x2ebc04f800f813a 0xc1788c090022) (w 0x2740228629015e 0xe4c3538024806b 0x136c5ef802d16de 0x3c5d7826f02de)))) (q (q (q (w 0xc17880af0086 0xd402486290046 0xf3c01f400f808a 0x157457281570032) (w 0x217c43188690c6e 0x3c2bc8a7b189e 0x24bc07080350526 0x2bc1c680450c52)) (q (w 0xbc411c85b11812 0x3e04e82f30006 0x1e9401f85750115 0x158c2b0801f0032) (w 0x157a011c09d05e6 0xfc45986030fd6 0x215c2ba8819105a 0x8c0b4802f10aa))) (q (q (w 0x416e82390b62 0x8e04e8c090016 0x4d404585610125 0xe440ee857706be) (w 0xb74000800b0046 0xbcc11c85b11812 0xac2e74023813a 0x218c4308ae50fb2)) (q (w 0x2082012c1ab0cd6 0x5c14c8b0b0096 0x2c138809d006e 0x302401c800505ba) (w 0xca00bc00f0472 0x218c3d28ae5145e 0xa62015cb4f0116 0x20842e5819918ce))))) (q (q (q (q (w 0x8e42d8801b068a 0x6e005800105ba 0x77440c8027005d 0x15ac5a7802b10c6) (w 0x2c0118bf50036 0x38417782dd0002 0x5c3148009125e 0x302427980110526)) (q (w 0xc17882390b62 0x274179800f063a 0x160028ba88013 0x2ea402082f7008d) (w 0x302400584070532 0x240028001175e 0x6200bc239001e 0x27417985650ace))) (q (q (w 0x2400b83188037 0x1e9400a808a802f 0xbcc2b3801b003e 0x2b942f04015813a) (w 0x54017816910aa 0x18a449780e10026 0xb74000800b002e 0x30240048baf000a)) (q (w 0xc17882390b62 0x1604e800f063a 0x30b4004c02104dd 0x16ec01040158c3a) (w 0x1d84137833f01ee 0x5b4066886703f2 0x15e401f81ed0722 0x2200bc09d0526)))) (q (q (q (w 0x15e44278a35018e 0x5400c80168013 0x274179855d0ab6 0x5c00a86dc802f) (w 0xd54329866b0cda 0x9c2004c09d0012 0x2c2c14c80210062 0x24599886315ca)) (q (w 0x561788c090022 0x302417880110011 0xa4c0b687608013 0xa407f80cf0722) (w 0xf3c14c800d014a 0x2a0c0e381610b9e 0x9c457287b10fb2 0x2ccc431886110ce))) (q (q (w 0x5431480e10012 0xc7417885b10bee 0xbcc604857909d2 0x1543d2808a8013) (w 0x2d3c4308a4306aa 0x2416e80010016 0xc17882390b62 0x142bc800f063a)) (q (w 0x604e82f31812 0x26422b80070075 0x2ef43ea80d10a6a 0x2e43f58855109e) (w 0x5dc53d8253007a 0x155c2bc84e90472 0x144a003c09d05e6 0x1fc40a68457084a))))))) (q (q (w 0x14d4042801d007e 0x1f645f88c0f01a2 0x218c43087fd1486 0x3840098025000e) (w 0x17dc0228629125e 0x45d78557005e 0xc7400284e90af2 0x16c400182f1001e)) (q (w 0x2741798c090472 0x29c13886cb055e 0x7e82710d92 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h60 h61 h64 h107 h110 h114 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466373 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,Z999,(R u50 Z1699 50),Z2713⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3915,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1168,(R u6 Z1923 6),Z2854⟩,⟨⟨Z596,(R Z4017 u27 27),Z596,Z596⟩,Z1411,(R u44 Z2130 44),(R u123 Z3242 123)⟩,⟨⟨Z778,Z4096,Z778,Z778⟩,Z1530,(R u43 Z2399 43),Z3465⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1752,Z2755⟩,⟨⟨(R u65 Z405 65),Z3941,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u7 Z1973 7),Z2898⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1436,(R u44 Z2234 44),Z3304⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4117,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2470,Z3521⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,(R u70 Z1089 70),(R Z1847 u108 108),Z2787⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,Z1271,Z2016,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3323⟩,⟨⟨(R Z896 u114 114),Z4145,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1612 u64 64),(R u50 Z2548 50),Z3589⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1884,Z2817⟩,⟨⟨Z555,Z3989,Z555,Z555⟩,(R u123 Z1355 123),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4076 u27 27),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2343,Z3380⟩,⟨⟨Z949,Z4167,Z949,Z949⟩,Z1637,Z2681,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1004,(R u50 Z1710 50),(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3921,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1181,(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z607,Z4023,Z607,Z607⟩,Z1415,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u123 Z3256 123)⟩,⟨⟨Z787,Z4101,Z787,Z787⟩,Z1534,Z2412,Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1769,Z2761⟩,⟨⟨Z427,(R Z3949 u27 27),Z427,Z427⟩,Z1212,(R u7 Z1978 7),Z2904⟩,⟨⟨(R u6 Z642 6),Z4044,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u61 61),Z2276,Z3308⟩,⟨⟨(R u50 Z854 50),Z4121,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1573,(R (R Z2484 u108 108) u110 110),Z3546⟩⟩,⟨⟨⟨Z188,Z3861,Z188,Z188⟩,(R u70 Z1097 70),Z1852,(R Z2800 u114 114)⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,Z1280,Z2028,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3333⟩,⟨⟨Z905,(R Z4155 u60 60),Z905,Z905⟩,Z1616,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3610⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3886,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),Z1892,Z2821⟩,⟨⟨Z567,Z3997,Z567,Z567⟩,Z1386,(R u57 (R u43 Z2076 43) 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4081,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2351,Z3386⟩,⟨Z953,(R u1 Z1647 1),Z2692,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1724,Z2742⟩,⟨⟨(R u1 Z370 1),Z3930,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1189,(R u70 Z1950 70),Z2886⟩,⟨⟨Z613,(R Z4029 u60 60),Z613,Z613⟩,Z1419,(R u43 Z2181 43),Z3292⟩,⟨⟨(R u1 Z798 1),Z4107,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,Z2424,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R u44 Z1804 44),(R u50 Z2766 50)⟩,⟨⟨Z440,Z3953,Z440,Z440⟩,(R u57 Z1223 57),(R u71 Z1994 71),Z2908⟩,⟨⟨(R u6 Z650 6),(R Z4048 u27 27),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2285,Z3312⟩,⟨⟨(R u50 Z863 50),Z4136,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1584,(R u57 (R u50 Z2490 50) 57),Z3557⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3874,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1103 70),Z1866,(R Z2805 u114 114)⟩,⟨⟨(R Z495 u27 27),Z3975,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1294 u58 58),Z2042,(R u123 Z3085 123)⟩,⟨⟨(R u7 Z701 7),(R Z4066 u27 27),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1493,Z2332,Z3351⟩,⟨⟨Z926,(R Z4159 u60 60),Z926,Z926⟩,Z1620,(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1146 71),(R Z1904 u69 69),Z2834⟩,⟨⟨(R Z577 u108 108),Z4004,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1400 u27 27) u60 60),(R u57 Z2083 57),Z3211⟩,⟨⟨Z755,Z4086,Z755,Z755⟩,Z1519,Z2386,Z3413⟩,⟨(R Z977 u52 52),(R u1 Z1659 1),(R Z2696 u114 114),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R Z1744 u114 114),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z385 1),(R Z3934 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1194,(R u7 Z1965 7),Z2890⟩,⟨⟨Z622,(R Z4033 u27 27),Z622,Z622⟩,Z1423,(R u44 (R u43 Z2227 43) 44),Z3299⟩,⟨⟨(R u1 Z811 1),Z4111,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1561,(R u44 Z2436 44),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),Z1837,(R u50 Z2771 50)⟩,⟨⟨Z453,Z3957,Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z2003 71),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R Z2300 u61 61),Z3318⟩,⟨⟨Z876,Z4141,Z876,Z876⟩,Z1593,(R u57 Z2499 57),Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3878,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R Z1876 u5 5),Z2811⟩,⟨⟨(R Z522 u107 107),Z3984,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1317 u89 89) u122 122),Z2051,Z3158⟩,⟨⟨(R u71 Z714 71),(R Z4072 u27 27),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,Z2336,Z3373⟩,⟨⟨Z937,Z4163,Z937,Z937⟩,Z1630,(R u123 Z2629 123),Z3625⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3911,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u6 Z1914 6),Z2845⟩,⟨⟨Z583,(R Z4010 u60 60),Z583,Z583⟩,Z1406,Z2122,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1525,(R u43 Z2394 43),Z3441⟩,⟨Z992,(R u65 Z1679 65),Z2703,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R u50 Z1701 50),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3916,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1170,(R u6 Z1924 6),Z2857⟩,⟨⟨Z599,Z4018,Z599,Z599⟩,Z1412,(R u44 Z2132 44),(R u123 Z3243 123)⟩,⟨⟨Z781,Z4098,Z781,Z781⟩,Z1531,(R u43 Z2401 43),Z3467⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,(R u43 Z1754 43),(R u50 Z2758 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1204,(R u7 Z1974 7),Z2899⟩,⟨⟨(R u6 Z635 6),Z4040,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,(R u44 Z2236 44),Z3305⟩,⟨⟨Z845,Z4118,Z845,Z845⟩,Z1566,Z2471,Z3522⟩⟩,⟨⟨⟨Z161,Z3840,Z161,Z161⟩,(R u70 Z1091 70),(R Z1849 u108 108),Z2788⟩,⟨⟨Z463,Z3967,Z463,Z463⟩,Z1274,Z2019,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z682 u110 110),Z4059,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1485,(R (R Z2324 u105 105) u110 110),Z3325⟩,⟨⟨(R Z897 u114 114),Z4146,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1613 u64 64),(R u50 Z2560 50),Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z1886,Z2818⟩,⟨⟨Z556,Z3991,Z556,Z556⟩,(R u123 Z1366 123),(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4077,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2345,Z3382⟩,⟨Z950,Z1638,Z2683,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1009,Z1715,Z2729⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3924,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1184,(R u70 Z1941 70),(R Z2883 u64 64)⟩,⟨⟨Z609,Z4024,Z609,Z609⟩,Z1416,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3257⟩,⟨⟨Z789,Z4102,Z789,Z789⟩,Z1537,Z2416,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1773,Z2762⟩,⟨⟨Z431,(R Z3950 u27 27),Z431,Z431⟩,Z1213,(R u71 Z1988 71),Z2905⟩,⟨⟨(R u6 Z644 6),(R Z4045 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1452 u61 61),Z2280,Z3309⟩,⟨⟨Z856,Z4122,Z856,Z856⟩,Z1575,(R Z2485 u110 110),Z3547⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,(R u70 Z1099 70),Z1857,(R Z2801 u114 114)⟩,⟨⟨Z472,Z3972,Z472,Z472⟩,(R Z1291 u58 58),Z2033,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z695 7),(R Z4063 u27 27),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨⟨(R Z919 u27 27),Z4156,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1617,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3896,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),Z1895,Z2823⟩,⟨⟨Z570,Z3999,Z570,Z570⟩,Z1387,(R u57 (R u43 Z2078 43) 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1516,Z2382,Z3388⟩,⟨Z962,(R u1 Z1653 1),Z2693,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1730,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3931,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R Z1952 u110 110),Z2887⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,Z1420,(R (R u43 Z2196 43) u59 59),Z3293⟩,⟨⟨(R u1 Z804 1),Z4108,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R Z2433 u107 107),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1067 6),(R u44 Z1810 44),Z2767⟩,⟨⟨Z443,Z3954,Z443,Z443⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z2909⟩,⟨⟨(R u6 Z651 6),Z4049,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2294,Z3313⟩,⟨⟨Z866,(R Z4137 u60 60),Z866,Z866⟩,Z1585,(R u57 (R u50 Z2493 50) 57),Z3559⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3875,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,Z1869,Z2806⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R Z1295 u58 58),Z2045,(R u123 Z3087 123)⟩,⟨⟨(R u7 Z703 7),(R Z4068 u27 27),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1494,Z2333,Z3352⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,Z1621,(R (R Z2618 u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3908,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z1905,Z2835⟩,⟨⟨(R Z578 u108 108),Z4007,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1402,Z2117,Z3231⟩,⟨⟨Z758,(R Z4087 u60 60),Z758,Z758⟩,Z1520,(R u43 Z2388 43),Z3415⟩,⟨Z984,Z1661,(R Z2697 u114 114),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,(R Z1745 u114 114),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3935,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1196,(R u7 Z1967 7),Z2891⟩,⟨⟨Z625,Z4034,Z625,Z625⟩,Z1426,(R u44 (R u43 Z2228 43) 44),Z3301⟩,⟨⟨(R u65 Z821 65),Z4112,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2437,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),Z1841,Z2781⟩,⟨⟨Z454,Z3958,Z454,Z454⟩,(R Z1237 u27 27),(R u71 Z2004 71),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z667 70),Z4054,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1479 u89 89) u125 125),(R Z2301 u61 61),Z3319⟩,⟨⟨Z882,Z4142,Z882,Z882⟩,(R Z1609 u64 64),(R u57 Z2502 57),Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3879,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),Z1880,Z2813⟩,⟨⟨(R Z526 u107 107),(R Z3985 u27 27),(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R Z1318 u89 89) u122 122),Z2054,Z3178⟩,⟨⟨(R u71 Z717 71),(R Z4073 u27 27),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,Z2337,Z3375⟩,⟨⟨Z939,Z4164,Z939,Z939⟩,Z1634,Z2678,Z3627⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3912,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2846⟩,⟨⟨Z584,Z4011,Z584,Z584⟩,Z1407,Z2124,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z772,Z4091,Z772,Z772⟩,Z1526,(R u43 Z2395 43),Z3443⟩,⟨Z993,(R (R Z1687 u105 105) u113 113),Z2704,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,(R u50 Z1705 50),(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3917,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1172,(R u6 Z1925 6),Z2859⟩,⟨⟨(R Z601 u5 5),Z4020,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3247⟩,⟨⟨Z784,(R Z4099 u60 60),Z784,Z784⟩,Z1532,Z2410,Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3789,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,(R u43 Z1760 43),(R u50 Z2759 50)⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,Z1207,(R u7 Z1976 7),Z2902⟩,⟨⟨(R u6 Z638 6),Z4042,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,(R u44 Z2241 44),Z3306⟩,⟨⟨Z847,Z4119,Z847,Z847⟩,Z1571,(R (R Z2482 u108 108) u110 110),Z3524⟩⟩,⟨⟨⟨Z163,Z3841,Z163,Z163⟩,(R u70 Z1093 70),(R Z1850 u108 108),Z2793⟩,⟨⟨Z466,Z3968,Z466,Z466⟩,Z1275,Z2023,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z686,(R Z4060 u60 60),Z686,Z686⟩,Z1486,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3327⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,Z1614,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),Z1889,Z2819⟩,⟨⟨Z564,Z3993,Z564,Z564⟩,(R Z1369 u89 89),(R u57 Z2072 57),Z3199⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2346,Z3384⟩,⟨Z951,Z1639,Z2690,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,Z1720,Z2730⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3927,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z610,Z4026,Z610,Z610⟩,Z1417,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z3261 u125 125)⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,Z1538,Z2418,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R Z1798 u107 107),(R u50 Z2764 50)⟩,⟨⟨Z433,Z3951,Z433,Z433⟩,Z1214,(R u71 Z1991 71),Z2906⟩,⟨⟨(R u6 Z647 6),Z4046,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),Z2281,Z3310⟩,⟨⟨(R u50 Z858 50),Z4132,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1582,(R Z2486 u108 108),Z3550⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,(R u70 Z1100 70),Z1858,(R Z2802 u114 114)⟩,⟨⟨(R u43 Z481 43),(R Z3973 u60 60),(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1292 u58 58),Z2034,(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R u7 Z697 7),(R Z4064 u27 27),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1491,Z2330,Z3339⟩,⟨⟨(R Z924 u27 27),Z4157,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1618,Z2594,Z3614⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2824⟩,⟨⟨(R Z575 u108 108),Z4000,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1389,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z745,Z4084,Z745,Z745⟩,Z1517,(R u43 Z2383 43),Z3390⟩,⟨(R Z974 u52 52),(R u1 Z1655 1),(R Z2694 u114 114),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),(R Z1742 u114 114),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3932,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1191,Z1958,Z2888⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,Z1421,(R u44 (R u43 Z2224 43) 44),Z3295⟩,⟨⟨(R u1 Z806 1),Z4109,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R Z2434 u107 107),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),Z1812,Z2768⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2910⟩,⟨⟨(R u6 Z653 6),Z4050,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R Z2297 u61 61),Z3315⟩,⟨⟨Z872,Z4138,Z872,Z872⟩,Z1586,(R u57 (R u50 Z2496 50) 57),Z3563⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3876,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,(R Z1874 u5 5),Z2807⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,Z1307,Z2048,Z3096⟩,⟨⟨(R u7 Z706 7),(R Z4069 u27 27),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1496,Z2334,Z3353⟩,⟨⟨Z929,Z4161,Z929,Z929⟩,Z1623,(R (R Z2619 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3909 u27 27),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u6 Z1909 6),Z2836⟩,⟨⟨(R Z579 u108 108),Z4008,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1403,(R u44 Z2119 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z760,Z4088,Z760,Z760⟩,Z1522,Z2390,Z3417⟩,⟨Z986,(R u65 Z1670 65),(R Z2699 u114 114),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1746,Z2753⟩,⟨⟨(R u65 Z396 65),Z3936,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1198,(R u7 Z1968 7),Z2893⟩,⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R u44 (R u43 Z2230 43) 44),Z3302⟩,⟨⟨(R u65 Z824 65),Z4114,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,(R u44 Z2440 44),Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),Z1844,Z2782⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,Z1269,Z2005,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z670 70),Z4055,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2302 u61 61),Z3320⟩,⟨⟨Z892,Z4143,Z892,Z892⟩,(R Z1610 u64 64),(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3880,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),Z1881,Z2814⟩,⟨⟨Z527,(R Z3986 u27 27),Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),Z2060,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),(R (R Z4074 u27 27) u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2339,Z3376⟩,⟨⟨Z947,(R Z4165 u60 60),Z947,Z947⟩,Z1635,Z2679,Z3632⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3913,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u6 Z1918 6),Z2847⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,Z1408,Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z775,Z4093,Z775,Z775⟩,Z1528,Z2396,Z3445⟩,⟨Z994,Z1693,Z2707,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,(R u50 Z1707 50),(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3918,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R (R (R Z2165 u105 105) u108 108) u110 110),(R u123 Z3255 123)⟩,⟨⟨Z786,Z4100,Z786,Z786⟩,Z1533,Z2411,Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R u43 Z1763 43),(R u50 Z2760 50)⟩,⟨⟨Z424,Z3948,Z424,Z424⟩,Z1210,(R u7 Z1977 7),Z2903⟩,⟨⟨(R u6 Z641 6),Z4043,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R (R u44 Z2249 44) u60 60),Z3307⟩,⟨⟨(R u50 Z849 50),(R Z4120 u60 60),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1572,(R (R Z2483 u108 108) u110 110),Z3545⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,(R u70 Z1095 70),(R Z1851 u108 108),Z2794⟩,⟨⟨Z468,Z3970,Z468,Z468⟩,Z1277,Z2025,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R (R Z2326 u110 110) u125 125),Z3328⟩,⟨⟨Z902,Z4154,Z902,Z902⟩,Z1615,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3885,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z1890,Z2820⟩,⟨⟨Z565,Z3994,Z565,Z565⟩,Z1375,(R u57 Z2074 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4079,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2348,Z3385⟩,⟨Z952,Z1640,Z2691,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,Z1721,Z2736⟩,⟨⟨Z368,Z3928,Z368,Z368⟩,Z1187,(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,Z1418,(R u44 (R u43 Z2175 43) 44),Z3291⟩,⟨⟨(R u1 Z795 1),Z4105,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2422,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z1799,(R u50 Z2765 50)⟩,⟨⟨Z437,Z3952,Z437,Z437⟩,Z1215,(R u71 Z1993 71),Z2907⟩,⟨⟨(R u6 Z648 6),Z4047,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u61 61),Z2283,Z3311⟩,⟨⟨(R u50 Z860 50),Z4134,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1583,(R (R Z2487 u108 108) u110 110),Z3555⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3873,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1102 70),Z1860,(R Z2804 u114 114)⟩,⟨⟨(R u43 Z487 43),(R Z3974 u60 60),(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1293 u58 58),Z2038,(R u123 Z3083 123)⟩,⟨⟨(R u7 Z700 7),(R Z4065 u27 27),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1492,Z2331,Z3341⟩,⟨⟨Z925,Z4158,Z925,Z925⟩,Z1619,(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3905,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2833⟩,⟨⟨(R Z576 u108 108),Z4003,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1392,(R u57 Z2081 57),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z749,Z4085,Z749,Z749⟩,Z1518,Z2385,Z3412⟩,⟨(R Z975 u52 52),(R u1 Z1656 1),(R Z2695 u114 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),(R Z1743 u114 114),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3933 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u7 Z1962 7),Z2889⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,Z1422,(R u44 (R u43 Z2225 43) 44),Z3298⟩,⟨⟨(R u1 Z809 1),(R Z4110 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1555 u27 27),Z2435,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),Z1828,(R u50 Z2770 50)⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,(R u57 Z1234 57),(R u71 Z2002 71),Z2911⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),Z3317⟩,⟨⟨Z873,Z4139,Z873,Z873⟩,Z1587,(R u57 (R u50 Z2497 50) 57),Z3564⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3877,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2808⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1312,Z2049,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z709,(R Z4071 u27 27),Z709,Z709⟩,Z1497,Z2335,Z3372⟩,⟨⟨Z935,(R Z4162 u60 60),Z935,Z935⟩,Z1625,(R u123 Z2625 123),Z3623⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3910 u27 27),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2844⟩,⟨⟨Z580,(R Z4009 u60 60),Z580,Z580⟩,Z1404,(R u44 Z2121 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1523,Z2392,Z3427⟩,⟨Z990,(R u65 Z1673 65),Z2700,Z3691⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z1037,Z1747,(R u50 Z2754 50)⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1200,(R u7 Z1971 7),Z2896⟩,⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1433,(R u44 (R u43 Z2232 43) 44),Z3303⟩,⟨⟨(R u65 Z830 65),Z4115,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,(R Z2459 u64 64),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),(R Z1846 u108 108),Z2783⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,Z1270,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2317,Z3321⟩,⟨⟨(R Z894 u114 114),(R Z4144 u60 60),(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1611 u64 64),(R u57 Z2505 57),Z3585⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1883,Z2815⟩,⟨⟨(R u44 Z543 44),Z3987,(R u44 Z543 44),(R u44 Z543 44)⟩,(R (R Z1320 u89 89) u122 122),Z2061,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z4075 u27 27),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2341,Z3378⟩,⟨⟨Z948,(R Z4166 u60 60),Z948,Z948⟩,Z1636,Z2680,Z3633⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3914,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,(R u6 Z1921 6),Z2853⟩,⟨⟨Z593,Z4016,Z593,Z593⟩,Z1409,(R u44 Z2128 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z777,Z4094,Z777,Z777⟩,Z1529,Z2398,Z3446⟩,⟨Z998,(R u50 Z1696 50),Z2710,Z3727⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
