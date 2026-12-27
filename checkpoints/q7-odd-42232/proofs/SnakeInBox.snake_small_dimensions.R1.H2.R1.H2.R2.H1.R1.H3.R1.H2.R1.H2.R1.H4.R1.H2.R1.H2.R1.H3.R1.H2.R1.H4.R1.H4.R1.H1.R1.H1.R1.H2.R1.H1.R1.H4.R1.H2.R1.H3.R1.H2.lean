import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 138554169589866) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389089) (lf 136905372803273)) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 1044949476249747652) (lf 69826438324271)) (node (node (lf 84626873552489231146975240) (lf 13422878792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4228177943) (lf 14027448521) (lf 208915598770236)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 2072789) (lf 3260687))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (lf 8560118005452542083208) (lf 6644342851) (lf 13355938164155175485482)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 120410416439491) (lf 131407411994799)) (node (node (lf 10404368998033204142098) (lf 17046757502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 6107586579) (lf 17114587327)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 17114587355) (lf 3359011))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 112713432342723) (lf 7584194637)) (node (node (lf 46732801122323) (lf 12885426181) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 1712333) (lf 132507191877809)) (node (node (lf 4093911069) (lf 14630920282) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 5570617367) (lf 17249018097)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 843875) (lf 3162411))) (node (node (node (lf 1286289) (lf 3309933) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 127007083520195) (lf 1080994218401956012)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14027448523) (lf 203416228479026)) (node (node (lf 2080595991) (lf 105563317338136) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 3154452519) (lf 136353669906516) (lf 3154452519) (lf 3154452519)) (lf 140200686117023) (lf 1892455) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3457347) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 139654083887216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728441) (lf 1117024664621465800)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 1044949476249747592) (lf 110621361578709332567638062)) (node (node (lf 828750302635278484) (lf 14630838362) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396149973103722518) (lf 132505178579145) (lf 2089087)) (node (node (lf 35736342732825) (lf 138549740404776) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 16980287693) (lf 3391763))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 13356277955) (lf 130857723322538)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 981897982156300482) (lf 9372026984762366017710)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 46734814781461) (lf 17249067261)) (node (node (lf 3422871587) (lf 119859250413626) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 140202699612367) (lf 3195173))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 918844288368394372) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 14227767301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 1941709) (lf 141303419314385)) (node (node (lf 12684861595) (lf 15704662122) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 696345) (lf 9482770506747171700928)) (node (node (lf 88253503491431971867082756) (lf 116561655005256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956063) (lf 7181492323) (lf 3309867))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 1035941177349128326) (lf 62129856929895)) (node (node (lf 2080563219) (lf 1187975) (lf 2080563219) (lf 2080563219)) (lf 11363464596172608782372) (lf 14966972619) (lf 17047683302)) (node (node (lf 6375596055) (lf 126454038577176) (lf 6375596055) (lf 6375596055)) (lf 103366643761306) (lf 14698504347) (lf 3178761)) (node (node (lf 6912598055) (lf 128657491050586) (lf 6912598055) (lf 6912598055)) (lf 1144019871287689390) (lf 1612345298024710182) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 9445602264933595545776) (lf 1925227)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 11745452199) (lf 58829979639883) (lf 132507192090799)) (node (node (lf 1269787) (lf 15704580202) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 696403) (lf 210015244501054)) (node (node (lf 106113677910169) (lf 109963242962996) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 6376087631) (lf 3490073))) (node (node (node (lf 188423) (lf 3473751) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 1613893) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 1187973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494649641645491191824) (lf 7315497035) (lf 1974385)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 14295793812) (lf 141304358904001)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 2105567) (lf 3162407))) (node (node (node (lf 237585) (lf 3457383) (lf 237585) (lf 237585)) (lf 3288703013) (lf 56629748359235) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 15435874309) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 16644186232) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 8120868937) (lf 3219847)) (node (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 7315677221) (lf 3309873))) (node (node (node (lf 385041) (lf 3457393) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 44535120437257) (lf 62129856897103)) (node (node (lf 83573018345606) (lf 11275395112) (lf 83573018345606) (lf 83573018345606)) (lf 11363464596172608667668) (lf 16040845519) (lf 17249018041)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 2072795) (lf 3195149)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 15503777959) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (lf 128104984289417) (lf 9445602263833815416992) (lf 61030076801099)) (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 12175328519692063703115) (lf 140203907735759)) (node (node (lf 32437673615379) (lf 16644104312) (lf 32437673615379) (lf 32437673615379)) (lf 4362543129) (lf 745555) (lf 17249067199)) (node (node (lf 10805813401) (lf 128654940913716) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 69825364451359) (lf 3277083))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 5167980613) (lf 8389501035)) (node (node (lf 84672462880915) (lf 12080021509) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 13758980293) (lf 1657386792527724592)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 136902151184565) (lf 778263) (lf 141304224751809)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 2105553) (lf 3408169))) (node (node (node (lf 368669) (lf 3391851) (lf 368669) (lf 368669)) (lf 7315234853) (lf 6912794691) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 16107044869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 7449731147) (lf 9445818463007429755056)) (node (node (lf 2214846491) (lf 17046839422) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 1794139) (lf 3326211)) (node (node (lf 810742502000967812) (lf 119860995244116) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405487) (lf 195720318304292) (lf 3473717))) (node (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (lf 4228259887) (lf 128107132035271) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 12483354682) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 62127843434569) (lf 25502392428)) (node (node (lf 14966579355) (lf 105564391079976) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 14698586269) (lf 3326221)) (node (node (lf 1035923583015338118) (lf 138553901154406) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238779568160) (lf 132506789404841) (lf 3277119))))) (node (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 139653681234026) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744825) (lf 136905372803241)) (node (node (lf 1433735) (lf 3375481) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 936859236700815496) (lf 69826438291535)) (node (node (lf 101715094446217) (lf 14227767303) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973103820838) (lf 132505178595529) (lf 17249050861)) (node (node (lf 1318945) (lf 128654135607336) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 1745053) (lf 3293455))) (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (lf 8560118009301034123400) (lf 5033746499) (lf 131407546245323)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 129206509461699) (lf 140203773485263)) (node (node (lf 10404369013426501156891) (lf 10200743953) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953542185) (lf 1744981) (lf 1153061708313116862)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 14967070879) (lf 3391779))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167022243) (lf 117111478853827) (lf 7584194605)) (node (node (lf 29139004497941) (lf 12885991488) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 15906513101) (lf 132507057856721)) (node (node (lf 4093878293) (lf 15435874321) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 1540282755110715414) (lf 141303956250817)) (node (node (lf 3020234789) (lf 136352327729216) (lf 3020234789) (lf 3020234789)) (lf 4362592287) (lf 876643) (lf 3195179))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 127007486189767) (lf 1135037413930401964)) (node (node (lf 1677910035) (lf 16912523388) (lf 1677910035) (lf 1677910035)) (lf 33538930286643) (lf 14966989007) (lf 2089209)) (node (node (lf 4228112411) (lf 109961363914776) (lf 4228112411) (lf 4228112411)) (lf 104466222637226) (lf 12765570287405265141786) (lf 3514795)) (node (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 61029808365607) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3490115) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 138555109113976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728433) (lf 1117024664621465768)) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 1044949476249731208) (lf 132507192090855)) (node (node (lf 828746454143238280) (lf 15435874311) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149972701069334) (lf 16174948557) (lf 69826438225983)) (node (node (lf 10625473221738958618640) (lf 139649252048936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 95507501207548606221221916) (lf 16980287645) (lf 3522835))) (node (node (node (lf 1351813) (lf 3359063) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 13624713411) (lf 1071986469458493610)) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 1053955576194228418) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 12080021521) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 5704818709) (lf 141304359002305)) (node (node (lf 6644097059) (lf 126456320278586) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703019) (lf 954875284410613892) (lf 8389500973)) (node (node (lf 99516071190675) (lf 14228168788) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 1695823) (lf 132506789224625)) (node (node (lf 1286299) (lf 16107044881) (lf 1286299) (lf 1286299)) (lf 1116998273120764072) (lf 991305) (lf 3162371)) (node (node (lf 95119098552483) (lf 119860189937736) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 6913024067) (lf 3178801))) (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1646665) (lf 69826572574827)) (node (node (lf 188435) (lf 10200743943) (lf 188435) (lf 188435)) (lf 11363464596172608782356) (lf 16040714443) (lf 2039929)) (node (node (lf 6375858207) (lf 128653061865496) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 122060489179290) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 131956025983066) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287689374) (lf 1612349146650951718) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 9445602264933595545760) (lf 61030211084363)) (node (node (lf 401425) (lf 3375485) (lf 401425) (lf 401425)) (lf 12819226795) (lf 58829979607107) (lf 140203907735783)) (node (node (lf 32437673631771) (lf 16107044871) (lf 32437673631771) (lf 32437673631771)) (lf 3825639449) (lf 6107603027) (lf 1720444884026638398)) (node (node (lf 10805829785) (lf 116560312827956) (lf 10805829785) (lf 10805829785)) (lf 106115557187757) (lf 8523604059) (lf 3162395))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (lf 10994736881380318609451) (lf 4899512387) (lf 7584194667)) (node (node (lf 10134659219) (lf 10200743941) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645356941328) (lf 5436448837) (lf 1657386792662171728)) (node (node (lf 837756402579759250) (lf 12885426193) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 778323) (lf 17249067201)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 1826977) (lf 3227943))) (node (node (node (lf 368657) (lf 3506535) (lf 368657) (lf 368657)) (lf 4094042157) (lf 56630151028807) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 15436128358) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 1286293) (lf 16912449553) (lf 1286293) (lf 1286293)) (lf 94902964506261946789871642) (lf 5704851481) (lf 3227907)) (node (node (lf 6641602578041397330052) (lf 136352864600136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 6644342821) (lf 3375413))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (lf 1433647) (lf 4899512329) (lf 62129856897071)) (node (node (lf 86871620378758) (lf 12080021511) (lf 86871620378758) (lf 86871620378758)) (lf 103366442524836) (lf 8781650092566125297862) (lf 16712016057)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 1794205) (lf 3244301)) (node (node (lf 783718705347707014) (lf 128658296356966) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260913) (lf 1071984270166769830) (lf 3178813)))) (node (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 4765294659) (lf 61030076801067)) (node (node (lf 1450129) (lf 3473789) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 129206509478091) (lf 140203907735727)) (node (node (lf 50031738740763) (lf 16912449543) (lf 50031738740763) (lf 50031738740763)) (lf 8120705081) (lf 680003) (lf 141304358756543)) (node (node (lf 12953329821) (lf 131953475846196) (lf 12953329821) (lf 12953329821)) (lf 103916399665309) (lf 8523604047) (lf 3178785))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 5704851525) (lf 7315742797)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 1679563) (lf 132507192107241)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 581655) (lf 17249050865)) (node (node (lf 29139809902627) (lf 119859653066816) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 1712289) (lf 3424553))) (node (node (node (lf 630813) (lf 3441003) (lf 630813) (lf 630813)) (lf 7315365933) (lf 6912860231) (lf 139104396091565)) (node (node (lf 7822122132367603810436) (lf 16107217008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 6375989319) (lf 811091)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 52232909905947) (lf 3350935)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 195719646969892) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3473779) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 128107132035269) (lf 61030076833871)) (node (node (lf 2214797335) (lf 12885426183) (lf 2214797335) (lf 2214797335)) (lf 846777897163456660) (lf 62127843418185) (lf 208915598770236)) (node (node (lf 12819095703) (lf 109962437656616) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 16980336845) (lf 3162383)) (node (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 136904835915977) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 136355548954736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 132506789159081)) (node (node (lf 1695879) (lf 3408249) (lf 1695879) (lf 1695879)) (lf 7449468967) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 101715631349897) (lf 14228185172) (lf 101715631349897) (lf 101715631349897)) (lf 1396149973103820822) (lf 16174948559) (lf 16980484285)) (node (node (lf 35736342749213) (lf 131952670539816) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311901) (lf 2072781) (lf 3326223))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (lf 8560118009301034107016) (lf 6644392003) (lf 130307900137643)) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 129207314800843) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 10201735192) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 5704933445) (lf 141304359002361)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 17114587343) (lf 3522851))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 837765199746654370) (lf 117111747289283) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 13422362629) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 1679557) (lf 141303419347121)) (node (node (lf 10805813403) (lf 15436226662) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 696393) (lf 17249018049)) (node (node (lf 3557105701) (lf 138551351017536) (lf 3557105701) (lf 3557105701)) (lf 8523358271) (lf 811075) (lf 3244331))) (node (node (node (lf 1679505) (lf 3162479) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 1035937878814244998) (lf 1135039063399170220)) (node (node (lf 2080579607) (lf 17046683653) (lf 2080579607) (lf 2080579607)) (lf 33538930286629) (lf 16040730831) (lf 2040039)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 14967070923) (lf 3547567)) (node (node (lf 6912548903) (lf 139652204838996) (lf 6912548903) (lf 6912548903)) (lf 140200551866527) (lf 1612349146651181126) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 1080992019110232232)) (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 1663051) (lf 140203907735787)) (node (node (lf 828750302635278472) (lf 15436144742) (lf 828750302635278472) (lf 828750302635278472)) (lf 1515577) (lf 16174948553) (lf 210015244632158)) (node (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 1135026967093543068) (lf 3195157))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (lf 58827831861283) (lf 13624729795) (lf 129758144315562)) (node (node (lf 3422773267) (lf 1089543) (lf 3422773267) (lf 3422773267)) (lf 91880723694654925561987088) (lf 1679437) (lf 9372026984762097385646)) (node (node (lf 120407194820755) (lf 12080783412) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 1531270608053633044) (lf 17249067257)) (node (node (lf 6644129827) (lf 128655343566906) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 1144036915530023070) (lf 3309861))) (node (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020251173) (lf 954875284611965060) (lf 110016824881924623630434348)) (node (node (lf 117108257235091) (lf 14630469637) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 5436465227) (lf 141303419117745)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 598041) (lf 3187075)) (node (node (lf 99517145063587) (lf 126457259802696) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 6913024035) (lf 3211569))) (node (node (node (lf 918828892453732484) (lf 3408241) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 5436416071) (lf 62129856929871)) (node (node (lf 253975) (lf 10201653272) (lf 253975) (lf 253975)) (lf 11363446580124630417428) (lf 14966972615) (lf 25233924152)) (node (node (lf 10805829787) (lf 131951596797976) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 1794261) (lf 3227913)) (node (node (lf 96218610196643) (lf 136354072559706) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287591070) (lf 16040927463) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (lf 101716705222793) (lf 9445602264933595480224) (lf 61030211084331)) (node (node (lf 663569) (lf 3391869) (lf 663569) (lf 663569)) (lf 16040452267) (lf 12175256455500821782594) (lf 132507192058063)) (node (node (lf 50029859676187) (lf 16107233392) (lf 50029859676187) (lf 50029859676187)) (lf 8120639541) (lf 5704933443) (lf 1720444884026638398)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (lf 106115557187741) (lf 6376087583) (lf 3195163))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 5167947843) (lf 68727060930667)) (node (node (lf 10403094675) (lf 10201636888) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 7315529805) (lf 1657386792662171696)) (node (node (lf 981871590655615122) (lf 12886089792) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 680007) (lf 141304224751857)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 14966988961) (lf 3309863))) (node (node (node (lf 630801) (lf 3539303) (lf 630801) (lf 630801)) (lf 7315267629) (lf 6912811079) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 15704342533) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5302214727) (lf 9445818464107209818288)) (node (node (lf 1548445) (lf 16912621692) (lf 1548445) (lf 1548445)) (lf 11584834534455804051498) (lf 8120868889) (lf 3260675)) (node (node (lf 774711505958748292) (lf 138551887888456) (lf 774711505958748292) (lf 774711505958748292)) (lf 8523341855) (lf 7315431461) (lf 3391797))) (node (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (lf 3288719403) (lf 12101424440460528091144) (lf 69826572574799)) (node (node (lf 86871553228934) (lf 12080701492) (lf 86871553228934) (lf 86871553228934)) (lf 103366442524820) (lf 1712209) (lf 140754200363192)) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 14698586317) (lf 3260685)) (node (node (lf 1035920284480454790) (lf 131956831289446) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 96716463925156082222497824) (lf 136905372803303) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 5033730115) (lf 13355938164705535475786)) (node (node (lf 1712273) (lf 3506557) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 129206375243971) (lf 140203773485287)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 679955) (lf 17114718431)) (node (node (lf 12953329817) (lf 136351522422836) (lf 12953329817) (lf 12953329817)) (lf 139100906021045) (lf 8523603999) (lf 3211553))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 5704884293) (lf 7315742765)) (node (node (lf 29138736029715) (lf 12482723845) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 15906480331) (lf 132507192107185)) (node (node (lf 4093878299) (lf 14228267092) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 6376022087) (lf 141304224686273)) (node (node (lf 2751766563) (lf 126456722931776) (lf 2751766563) (lf 2751766563)) (lf 35738356244511) (lf 17248690337) (lf 3457321))) (node (node (node (lf 630829) (lf 3457387) (lf 630829) (lf 630829)) (lf 11879686315) (lf 98531217785703672605851654) (lf 1135039063399416012)) (node (node (lf 7822230220957683957892) (lf 16643981317) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 7449731143) (lf 811059)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 1558297154224275530) (lf 3416479)) (node (node (lf 2751782947) (lf 128657088397396) (lf 2751782947) (lf 2751782947)) (lf 140200686117051) (lf 1603340847549022244) (lf 3522869))) (node (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 128106595131529) (lf 61030076833839)) (node (node (lf 18143619751945) (lf 12886007872) (lf 18143619751945) (lf 18143619751945)) (lf 3825623063) (lf 12396576851988690042896) (lf 25502392380)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 16980336797) (lf 3211535)) (node (node (lf 26940786663461) (lf 131957099724906) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 136904835915945) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724715757726105608) (lf 138554572243056) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557171377) (lf 136904835670185)) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1044945627757707400) (lf 110620845065368920025317422)) (node (node (lf 720660063086346376) (lf 14630469639) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396146674166186006) (lf 14027432137) (lf 140754468831420)) (node (node (lf 35736342749209) (lf 136350717116456) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 2072733) (lf 3358995))) (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 97322144410151951708749891) (lf 130857723322570)) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 129207314768067) (lf 9372026984762366017742)) (node (node (lf 102814874558611) (lf 11274616849) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 5704933397) (lf 141304359002353)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 17114587295) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 117111747322053) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 13422862408) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 15906480325) (lf 132507057660081)) (node (node (lf 10537361557) (lf 15704342545) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 991317) (lf 17248952513)) (node (node (lf 3557138469) (lf 139650862661696) (lf 3557138469) (lf 3557138469)) (lf 69823350956079) (lf 811043) (lf 3260715))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 1035941177416278150) (lf 1957999)) (node (node (lf 204823) (lf 17046741118) (lf 204823) (lf 204823)) (lf 33538661720085) (lf 13893198023) (lf 2089191)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 14967070875) (lf 3383707)) (node (node (lf 6912532515) (lf 126458467762266) (lf 6912532515) (lf 6912532515)) (lf 864796144299262110) (lf 1612349146651181094) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 1117020816129196200)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 16040468655) (lf 58829979623499) (lf 132507192090831)) (node (node (lf 828750302635262088) (lf 15704342535) (lf 828750302635262088) (lf 828750302635262088)) (lf 4362543157) (lf 8855378520966094717072) (lf 210015244632126)) (node (node (lf 10805829789) (lf 105565196386356) (lf 10805829789) (lf 10805829789)) (lf 95509714816837451367415836) (lf 1826911) (lf 3227925))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 111063963566275) (lf 130857655943338)) (node (node (lf 5570256915) (lf 1089553) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 5167996997) (lf 9372022478413690945710)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 14295802005) (lf 17249067249)) (node (node (lf 87650737709102135901454371) (lf 131953878499386) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 1827025) (lf 3326245))) (node (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234859) (lf 1630279) (lf 139104396091627)) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 1319069) (lf 16643981329) (lf 1319069) (lf 1319069)) (lf 1531963) (lf 991257) (lf 3195139)) (node (node (lf 99517413499043) (lf 128656283091016) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 7181459523) (lf 3244337))) (node (node (node (lf 253969) (lf 3441009) (lf 253969) (lf 253969)) (lf 15906349229) (lf 5436416069) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 11274616839) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 16040714439) (lf 17249018089)) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 1794253) (lf 3178765)) (node (node (lf 127004935774371) (lf 138553095848026) (lf 127004935774371) (lf 127004935774371)) (lf 1144019321196232862) (lf 131407143297191) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (lf 128105521225897) (lf 9445602264933327044768) (lf 59930565173323)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 12175328513094859710530) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (lf 4362543145) (lf 5704933395) (lf 17249067247)) (node (node (lf 106113677893785) (lf 126455917625396) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 69825364451407) (lf 3244315))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 5704818755) (lf 62129722712109)) (node (node (lf 10403111059) (lf 11275378728) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 7315497029) (lf 1657386792661942320)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 778311) (lf 17249050873)) (node (node (lf 93469629776035) (lf 109964048269376) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 17248805025) (lf 3375401))) (node (node (node (lf 368645) (lf 3359083) (lf 368645) (lf 368645)) (lf 4094009381) (lf 56630151012419) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 15704563818) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 6375989323) (lf 9445818464106941382832)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 8120770585) (lf 3293443)) (node (node (lf 810740302977712260) (lf 139651399532616) (lf 810740302977712260) (lf 810740302977712260)) (lf 96114251527134608856825886) (lf 195720318304324) (lf 3424565))) (node (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (lf 3288719399) (lf 128106595147973) (lf 69826572574767)) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 62127843434573) (lf 2072701)) (node (node (lf 12819095707) (lf 102265856147496) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 16980336853) (lf 3293453)) (node (node (lf 1035923583082487942) (lf 136354877866086) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779568176) (lf 132506789404873) (lf 3309885)))) (node (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (lf 8560081976655523119240) (lf 5570601027) (lf 13355938164705535475754)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 129207314784459) (lf 131407411994831)) (node (node (lf 10404224882845128286226) (lf 17046683655) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 6107586627) (lf 17114718399)) (node (node (lf 7084274890716363292816) (lf 138550545711156) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 14967070927) (lf 3277089))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 97926090784102505085681668) (lf 8389533805)) (node (node (lf 29139004465171) (lf 12483338298) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766697) (lf 14027432133) (lf 132507192074449)) (node (node (lf 2214830101) (lf 14630469649) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 6376022039) (lf 17249050817)) (node (node (lf 3557072931) (lf 128655746220096) (lf 3557072931) (lf 3557072931)) (lf 69823350956091) (lf 140752388227232) (lf 3522857))) (node (node (node (lf 9887797121271134814212) (lf 3178861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 113812943986883) (lf 1135039063399415980)) (node (node (lf 7822230220957885309060) (lf 16644087928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 7449862223) (lf 679987)) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 1558297154224275482) (lf 3449251)) (node (node (lf 56627600613411) (lf 131955623329876) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 195720318058532) (lf 3359031))) (node (node (node (lf 1695889) (lf 3539315) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 128107132035209) (lf 69826438324303)) (node (node (lf 2214797333) (lf 13422362631) (lf 2214797333) (lf 2214797333)) (lf 3422871575) (lf 14027448525) (lf 208915598770236)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 1745101) (lf 3244303)) (node (node (lf 31338833174565) (lf 136355146301546) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421857) (lf 128108608430249) (lf 3408193))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x284618a831b131d 0xbda509c0d50a61 0x33c2984a15839a 0x28662158626942f) (w 0x1bb443a88a31105 0x1d7c44c4a1b8dc2 0x1ea50fc6f9143b 0x22443be4a218efa)) (q (w 0x288e003807b0e9e 0x1bea512c1e703d2 0x28a631f8a278702 0xd92515c3cd0e1d) (w 0x19540364a2d8722 0x228c3ef46558cae 0xc0c518c883145f 0x1d2c447876e9467))) (q (q (w 0x28de0038a3580be 0x129c3164a39818e 0x1d2e3a580069477 0x179a51ec74d0182) (w 0x1d443b84a3f8cd2 0x1df63be877180be 0x1b2520c297036d 0x18a4317826f097a)) (q (w 0x29162bd806c9487 0x28d600381c71469 0x291e3ae87d505d5 0xc12524c1e50605) (w 0x1d844234a4b81ce 0x222c526c5d7108f 0x29461ed8364949f 0x1f94529c87310a1)))) (q (q (q (w 0x295e44b888494ab 0x228c3db4a599086 0x12f4131806c94b7 0x18862e18620897b) (w 0x224c42bc8a310ad 0x18e4513861d14bb 0x18e430e4a5f8b86 0x6e417c4a618b86)) (q (w 0x170c319861e94c7 0x299e121862e94cb 0x1a534c275045d 0x1d463a8874f0b8a) (w 0x1b2535c5130dc1 0x17042ec4a6d8746 0x29c621d85da94df 0xba2539c8a31095))) (q (q (w 0x1f1a53ac2d106ee 0x17923e3c79910ce 0x29de22d85c90cf6 0x1f5253cc5131191) (w 0x22244534a5794ae 0x8c01082ec94f7 0x1fae3b387ea94fb 0x222a3d9c8810f65)) (q (w 0x17042ed4a7f90e6 0x221c444886e9503 0x2a1653988829507 0x220c543c8a31141) (w 0x1f62545c70f1513 0x2a3e2ed8a8d908e 0x2092548c5c105da 0x1d8c4144825912e))))) (q (q (q (q (w 0x225c3ea82ec9053 0xea40364a93910a 0x1f763b287dc952b 0x16fa53fca7f0f79) (w 0x1d744264a978a1a 0x2a6e42185e71533 0x1f4a516c3dd1459 0x1edc1034a9d945e)) (q (w 0x225254fc7df0ece 0x228c43a4aa1912e 0x1ef2551c6e10fa6 0xdc437e47618ec2) (w 0x222c52985e68f7b 0x2a9e28286d4954b 0x22843b3886b0d69 0x2aae16284169553))) (q (q (w 0x2ab63b388a10e21 0x1c42557c6750e19 0x2ab43e94ab19512 0x2ad631f8a6e9567) (w 0x1c3a3cac8910f29 0x1bb255bc71109be 0x200255cc75f110e 0x1bb255dc8871112)) (q (w 0x2afe3b38abd9106 0x2b0e3878ac19142 0x1c423c9c88f0f25 0x1d7c4434ac59582) (w 0x1f7c45187fc958f 0x2b2e337870e9593 0x2a2a566ca7b0e1d 0x1e42545c6ed0cde)))) (q (q (q (w 0x196c0364791907e 0x2b4644b8842959f 0x1f52569cac10e19 0x2a4c3764ad5912e) (w 0x2b5e3f9838c9527 0x1ffa56cc4d30e19 0xa5c0464adb95aa 0x2b7e56887b895bb)) (q (w 0x2b862e0866f0bcd 0x1792571c5c10bd1 0x2b9e3378ae58b82 0x28743eb4ae988aa) (w 0x2b3e32c8ace95d7 0x2bb601280231501 0x2102577caeb0df9 0x22243dd4af1950e))) (q (q (w 0x2bce341870c8f77 0x2b8a3dfc7650f7d 0x2bd655e87671096 0x1be257bc2cf05d9) (w 0x2bb44684af98c7e 0x1ec3ad878495f7 0x1e161c882f28eb7 0xbe257ec3351555)) (q (w 0x134456c4aff8a5e 0x2c0631f86fa95b3 0x11542f24b0386e2 0x1fe2583c5c9160b) (w 0x2bea3fcc78110ce 0x29cc4204b098bea 0x2c36155820a9617 0x20ba415c8a31055)))))) (q (q (q (q (q (w 0xf143884b0f9112 0x1d7c44c8a289623 0x2a1c4494b138fae 0x1bb258bc6f9162b) (w 0x2c6e3ae8b19910a 0x235258ec3c50e1d 0x2c6c3ea4b1f8c72 0x2c6e3338ad28fab)) (q (w 0x2322409c8731025 0xa3c3674b218a8e 0x6740864b238db2 0x2912593c341164b) (w 0x1c1c1d48a458afa 0x2ca432d8a449653 0x27433186d89653 0x112a595c06300ca))) (q (q (w 0x161c3314b2d898a 0x2a52597c4c900da 0x228451543ab8756 0x2a5637e88930ece) (w 0x2cc6383858b159d 0x1cf459885890755 0x10ac25c844a9667 0x20564478814966b)) (q (w 0x474249848f146d 0x8b42af855d022e 0x20f44344b378452 0x2ce603d86870f06) (w 0x175c59dca1f1089 0x2cfe1c086fc967b 0x22545a0c6390df1 0x2d164428b438eba)))) (q (q (q (w 0x2d1e1dc836d0829 0xd8a3a5c74d0e95 0xb543a5474d8772 0x2d2e21d85d69693) (w 0x29c250fca1f110d 0x1dbc02f4b4d838a 0xb441b782e88edf 0xdbc1fc4b4f864a)) (q (w 0x2d4e33c8b1c96a3 0xc1a5aac2cf0609 0x1df403d4b5781ce 0x1d3e448874e8efb) (w 0x170c5acc6330bad 0xc0c56687e296b7 0x2d7e16b86e096bb 0x175a5b0c6390df5))) (q (q (w 0x2d8e2e1863b087a 0xc125b2c1e50bd1 0x2da60738b678776 0x175a5b5c51b0e95) (w 0x19e42f34b6d8872 0x2dc622a85e896df 0x1bfc50eca1d1089 0x2dd616b830496e7)) (q (w 0x17925bbca1d16c1 0x21042ec4b798cf2 0x2df6450876716f7 0x1c1a3b2c7651005) (w 0x12ac2b548038e4e 0x2e062e185d896ff 0x22143ae88430bb1 0x19ac5be870c9707))))) (q (q (q (q (w 0x1c325bec5c30c66 0xaac35a4b858cd6 0x2e262a38950970f 0x24e25c5c5491249) (w 0x2cc07a4b8d8a8a 0x2e4603e88e9171f 0x2544079833f021d 0x1f44748b910a8e)) (q (w 0x25125c8c099012e 0x2e4e18381e50dca 0x113c49c844b0905 0x1d8c41985430a8a) (w 0xd1c4948b930fce 0x5c059810f061a 0x19445880f5059e 0x26404b807d11d2))) (q (q (w 0x38449e8511013a 0x163c5c88b8b125a 0x1d8e49e8b89127a 0x2a025c8c33f1715) (w 0x7141784b93838a 0x17ec2348482972b 0x22c422585451272 0x25c03f88e900ca)) (q (w 0x2e32474c93d013a 0x194458844b0916 0x23a449e809d012e 0x249408380dd002e) (w 0x1844588b910a92 0x1d8c49e8099012e 0x23a61b686fc9163 0x264458810d1715)))) (q (q (q (w 0x2e2449e80970ec6 0x21d43704763927a 0x2e2e16788b18ece 0x179a5c6c36f06ad) (w 0x25225c8c5c103ce 0x18645cbc6670c4e 0x1574370870d091a 0x186641a88751142)) (q (w 0x2e66176852b0bb5 0x7141748a8d14e1 0x2e76444884e9737 0x22243f14b9f914e) (w 0xc0c5d0c8a70fc7 0x2e961e28b111747 0x179c54cca9910ed 0x179a5d3c1e50dc2))) (q (q (w 0x229c3864ba983ca 0x24c23afc84f0ebe 0x714537493186ca 0x2eb621885309757) (w 0xd2e1a580d50699 0x157a5d6c0bb1759 0xb3c1744baf8222 0x19a42e485e49763)) (q (w 0x2ed60e282e89767 0x2ede3ae889515f1 0x1bf45dccab91131 0x2ef650f86ec9777) (w 0x1be45dfcb150e19 0x2f0e58a86fc9783 0x22845e2c8a310d5 0x227c3ee82e8978f))))))) (q (q (q (q (q (q (w 0x224a5e4c6fd038a 0xe045e14bcb94e6 0x2f3e2e08b64979b 0x2f46376863f143d) (w 0x15b42d64bd3929a 0x1f63b1807f00fa 0x1b841038a5b10e9 0x296e2c0876280ff)) (q (w 0x2f563ae88950df1 0x24a25ebc6e312a1 0x152c18f89390c0a 0x224c37c4bd98dda) (w 0x1d9e425876717b7 0x2f62595c09b1655 0x1a344a48b2b168a 0x18c450f494992aa))) (q (q (w 0x1b5c36a8bd91657 0x26c37189511292 0x1f452d8955013a 0x1d7444a8b3e9293) (w 0x25262d889488ebb 0x25345ecc31b17a1 0x2f7652d89551292 0x24b25efc3250dd9)) (q (w 0xddc37e4be1862a 0x2f844a48bd297c7 0x10524a4ca5b12aa 0xcdc08748e991d2) (w 0x25c2a7892501aa 0x2f7449a89490132 0x1f603e8bd70ec6 0x1ad23b1caef05d1)))) (q (q (q (w 0x2ee459f49498c7e 0x2f4e52e861e94b7 0x2f5e00b813116fd 0x17925eec6350df1) (w 0x1ea5f0c87310a2 0x18cc5c0477f8efe 0x2f9e22a8ae497cb 0x18b25f4c3bf0e1d)) (q (w 0x1cdc2df4beb8952 0x2fbe439887097db 0x24c25f8c8a90d6e 0x1c4408883b906a2) (w 0x20dc45386190abe 0x220c44b88891146 0x164c28c8885110e 0x2e142468b9686a3))) (q (q (w 0x20d4450855d0e1a 0x164c37c88931146 0x253433289590c7e 0x18c03287410e5a) (w 0xd42031c51912aa 0x1be437e863106da 0x225c397889512b2 0x1bb45e88885129a)) (q (w 0x25044aa806312a2 0x1f404e80990b7e 0x24d418d895086a3 0x256230cc7470e82) (w 0x150c49a85930e66 0x120c496844f064a 0x43c070852f01aa 0x153c49c8925021a))))) (q (q (q (q (w 0xc3404b85190a96 0x1be444c8889105e 0x25344aa89410c7e 0x2642df83510c32) (w 0x25421a8c07d013a 0x2642df835100c6 0x18e4a0807d013a 0xd465738b9f0e21)) (q (w 0x1b843868a7b10f1 0x18e2c080628c33 0x24f42c68bed1711 0x264030806500c6) (w 0xd92030c07d013a 0x2edc4264063816e 0x20be333862880cb 0x221e2e0863f1695))) (q (q (w 0x1aca450cb470e1d 0x1cbc2df49318c7e 0x1fa640287e894f7 0x2d1e44c87e30609) (w 0x2b923efcabf0fbd 0x1d9c5734abf8cce 0xc3c5a347678c7e 0xf145a5c2cf167e)) (q (w 0x2e5e5f088a89713 0x21b25f0c8891089 0x2fb63598bd597aa 0x16fa413c889104d) (w 0x1d9a5f9c09d0132 0x25144ac894d08aa 0x21142eb4bf58dca 0x226424188890862)))) (q (q (q (w 0x18fc3b386f9089e 0x25345fa89390b82 0x25c396874112b2 0x16fc3728945013a) (w 0x255403e809d0132 0x251615586b8908b 0x211603085711089 0x25560868b8f021d)) (q (w 0x21925c7c2d105d1 0x151c49e4865911e 0x21144a880610ada 0x179458585d680c3) (w 0x2fd621584aa908b 0x21ea546ca8d05d1 0x223c3bd4a4d949a 0x1b8454c85e48ef7))) (q (q (w 0x170c4f94a9988aa 0x2a345d54bf78b82 0x29345354a8d838a 0xb42984a4d8876) (w 0x1a6c36b4a6b8052 0xec56e4bf98576 0x228c43a8b5e95bb 0x21de43b86e090eb)) (q (w 0x2d7e16b83bb0605 0xdc44df4bfb862e 0x161c0364bfd935a 0x16240364bff8b0a) (w 0x2b344274c018b16 0x1c3a601c5eb159b 0x1c425cbc6dd172e 0x301e1ea8c058b3a)))))) (q (q (q (q (q (w 0xfa61f5808707d1 0xfae03480670cc1 0x302616b83cd06ad 0x302e444884f0bcd) (w 0x17642ef85c5087d 0x1974035865e981b 0x264c1c8840e8cbb 0x290a32fc30d062a)) (q (w 0x303e1b583630292 0x1ad437d8aa110d9 0x304e2e085e69823 0x1b4a60ac6510c4d) (w 0x143436b45098a12 0x14644ec4c178e8e 0x306e31f89de9833 0x30761c8839501b9))) (q (q (w 0x30425e2cbc51095 0xdb437d4c1f8c7e 0x308e27a84829843 0x2992612c74713bd) (w 0x153c4b24c27844e 0x30ae2a589c89853 0x2594616c049164d 0x308a617c9e10a9e)) (q (w 0x76c10d4c23889e 0x1ad42f381b9053e 0x210c43888510bb2 0x2214445889710e6) (w 0xdb420848438b82 0x18fc35a86fb053e 0x90c1b148518cde 0x30c633c870c90e3)))) (q (q (q (w 0x19cc03d87f907ad 0x197c37643d78ce2 0x30a4024819d1086 0x278439f89e30c7e) (w 0x197e612866f0e8a 0x30723fcc25f06c5 0x43c20788438166 0x232c6148049033a)) (q (w 0x197c4ed86e513c2 0xd9232fc73313ca 0x102c03180f502ea 0x1bea031c9050cbe) (w 0x39c4b2465f962a 0x3096024810c983b 0x3082619c1b506c5 0x18c6174c218c7e))) (q (q (w 0x6cc0ec40638e8a 0x2d40a380dc986b 0x43c4218412986f 0x18cc4ee4843833a) (w 0x30ee2a789e09873 0x1c1a61ec6070de9 0x210c6174c3f872e 0x18c61e80491196)) (q (w 0x30ec0318c3c9087 0xd8a031c84312ca 0x9041b1484386da 0x9e413b8302985f) (w 0x2036440880c9877 0x10523a7c74f000d 0x30a44f04c418336 0x18e03183430682))))) (q (q (q (q (w 0x9a4264814f00d9 0xe5c38384110826 0x225443588509887 0x213442588971146) (w 0x115437189e515ce 0x17f430189db13be 0x310c4f180631392 0x232c49e83430e8a)) (q (w 0x212e1a187450dea 0x130e36884c30dad 0x1dda428c6350df5 0x30aa3bbc05f107a) (w 0x18e42589e100c6 0x212e14382850605 0x91a44ac3890df9 0x1dec03d4c4384c6))) (q (q (w 0x311611e83628ef7 0x311e328865300d9 0x2162624c17906c9 0x164c4ec4859912e) (w 0x1f5e44487d69897 0x1240874c4d85d2 0x2176439885c989f 0x13ca628c3131495)) (q (w 0x1242444c53894a 0x129434f862698ab 0x1b4427286d898af 0x13c427186d698b3) (w 0x3176252862698b7 0x1c3a62fc64f0e0d 0x2ba44e44c61978e 0x229c444884f187a)))) (q (q (q (w 0x19bc1a183b90e1e 0x18c1ee89e513be 0x213e3a286e513b6 0x2ba63a186030de9) (w 0x18b2427c343109e 0x1244aa4c63894a 0x152c2a789c912ca 0x6744b24955920a)) (q (w 0x18c1ed854f12aa 0x30a2031c84f13c2 0x213c4f080630682 0x213e12e82ca80c7) (w 0x1b7416c81c90bb1 0x2cd60168b3492ab 0x30da5fac4b917e9 0xac0e94c378052))) (q (q (w 0x75e01581d683a7 0x7620eac02b03a9 0xb422641d98056 0x11260168448889b) (w 0x7e2225c02d0895 0xec0fa41f98076 0xb2e04d82ca83eb 0x3d206fc02901bd)) (q (w 0xec0f940f58072 0x7de01d81f683e7 0x3ca078c03901e1 0x92c53440f38072) (w 0x13601b804c8497 0x67a025c0370095 0x26c16640998132 0xb1e04d82c6833f)))))))) (q (q (q (q (q (q (q (w 0x372164c09b0591 0xa406d40dd8052 0x36601480d881b7 0x13a04ec09d0a1d) (w 0xf4233404f806e 0x119601e8464859b 0x2cb2233c03d08d1 0x26c4274469805a)) (q (w 0x143e19c87848137 0x30d2427c739187d 0x7c0234a6984be 0x10e00f8042808f) (w 0x13f200fc01f0089 0x9421f4045812a 0x117601a845c887f 0x7220f5c03303d5))) (q (q (w 0x24c15641c98046 0x32601080c8855b 0xaca0c5c0910315 0x24c15742b38126) (w 0xac604982b0855f 0x2c1a27ec3471879 0x1cf45944b078cd2 0x28960198a249653)) (q (w 0xf5a422c5c11089 0x170c52643d78cde 0x1d4e3a98006965b 0x1a3aac755000d) (w 0x1d6400347578eae 0x1d663ba805e800f 0x17a3b9c77300bd 0x1e0403d405f8ef2)))) (q (q (q (w 0x1ee3c1807a8eeb 0x2c23bcc7870161 0x1e2405847818f16 0x1e0e3d081ae8163) (w 0x6ba3c3c7a5035d 0x202c21341af8f46 0x1e2e40384268f13 0x1b82213c809084d)) (q (w 0x21e437047a190f6 0x1e9643e86e08f47 0x109a370c87f0dc1 0x20fc419442790e6) (w 0x202641f883a900f 0x1fc23c4c83f0f11 0x20143c047f1900a 0x1e1e40287868f03))) (q (q (w 0x1de2402c8a31069 0x228c3c147799146 0x1fb644b87ec8f07 0x2c2405c897106d) (w 0x225c0d740b1912e 0x20ce44b8876835f 0x1e8a3c5c8890f15 0x223c3d847a39112)) (q (w 0x1f0644787c08f63 0x1ea23c6c8910f19 0x22443e147a99122 0x205e44888168f87) (w 0x1e3a3b6c8810ed9 0x22043d5478f9102 0x1d4e44087528f57 0x1d623aac8670ea9))))) (q (q (q (q (w 0x219c3ba475990ce 0x206e41e881a8eeb 0x1ea3abc83d0ead 0x1fec3d7407b907a) (w 0x1e3fd80068f5f 0x6a02fc7fb00bd 0x21400d40398072 0xde01b801a810b)) (q (w 0x6a01dc03b0035 0x20400d403d807a 0x20e041801a8103 0x6a3fdc9090035) (w 0x23c400d483591f2 0x20ee486801a906f 0x6a41ec8ed0035 0x240400d483f91ea))) (q (q (w 0x21ce488801a90cf 0x6a43bc9210035 0x247400d48799232 0x21f647e801a90f7) (w 0x6a43fc9050035 0x3c046401b922a 0x46008808c801f 0x11a009c0130119)) (q (w 0xbc0214047805e 0x7e017801e8087 0x10a023c08f008d 0x23c00f4043811e) (w 0x136013804c803f 0x13a025c0270095 0xa2404d404f804e 0x26e0158a68811b)))) (q (q (q (w 0x1fea01bc027006d 0x22fc41a47fb919e 0x20de45b8836906b 0x20f241dc8d31075) (w 0x22ec41f483d916a 0x219e4638866907f 0x21da439c8d710e5 0x237c43c487791ce)) (q (w 0x21ee471887a90f3 0x21fa43ec8c310f9 0x236c00d487f9196 0x220616789548037) (w 0xfda444c1c314dd 0xc5c0f283031592 0x74a447c2d70776 0x98c31741d384be))) (q (q (w 0x129c21748918c4e 0xeec18b83f6912f 0xb441918bb49147 0xbd413581d491af) (w 0x23b606788e385ee 0x74a478c1c514e9 0x224433241d38366 0x150418348f58c4e)) (q (w 0x79447cc8330bd2 0x2bac37d48fd8b82 0xddc31f88f11203 0x23b600a88ec920b) (w 0x9a4484c25d0c51 0x54c298490d8592 0x245607389669223 0x246618b831912b5)))))) (q (q (q (q (q (w 0xbda027c097009d 0x27ea04bc02b0052 0x1c4248ec98b179e 0x18e44fe4921879a) (w 0x170c2eb49558c7e 0x2ed658889a294d3 0x2fdc5e7c6390bad 0x30fe5348a02986b)) (q (w 0x280a632c6690c39 0x31a661f8c678c72 0x2dba5dac9211769 0x22441224b6f8b92) (w 0x31ae04584e90c5e 0x18a2636cc470c4d 0x2832637c243188e 0x82a638c9b11242))) (q (q (w 0x256a639c3330082 0xbd263ac321063e 0x303a63bc0d7074a 0xdc41fb4c798486) (w 0x13b42444c7b8776 0x8dc3154c7d89c6 0x320616b830298ff 0x25d246bc36f11ad)) (q (w 0x1bb4641c31f062a 0x25e4194898e990b 0xcbc1928974990f 0x2acc46b4c87990e) (w 0x17044194ab3877e 0x322e3a988189913 0x20cc646c5c113b5 0x11740038810991f)))) (q (q (q (w 0x229222ec03509aa 0x324649088119066 0x27a2649c2d11065 0x17042e189e70d3a) (w 0x223e155888e8d3b 0x4c00780110ff5 0xeac38349419282 0x162c2c48c958caa)) (q (w 0x32663c78772992f 0x28da64dc6e51301 0xb5c4084c9d823a 0x32862e18832993f) (w 0x237c4a88c9713fd 0x329619486ec9947 0x329e1e883cf0ef9 0x273c4638939192d))) (q (q (w 0x24e6452870c918f 0x18662e486790c31 0x1bd2654c3cd0609 0xc8c1fb4cab868a) (w 0x2e846404cad8556 0x24841e6831103ca 0x32c63b288aa995f 0x205624b88150edd)) (q (w 0x148428f811b1445 0x32d60f28b6e9967 0xdcc65bc1c105d1 0x32e615583f686e7) (w 0x32b64c38cad1409 0x32ee0f181df1445 0x173c65ec51f1065 0x176c5d682ec997f))))) (q (q (q (q (w 0x714660cad115aa 0x250c485877c9987 0x331e64386ec998b 0x3326326805f10c5) (w 0x26fc383858b0ca9 0x2b1249ac8c3126a 0x33361df8ccb865e 0x235a667c5210ea5)) (q (w 0x14a42ed4a9d953a 0x334617685298db6 0xca41b9c2d106e5 0x335632a870699a7) (w 0x32562bd857d1929 0x335e3728caf13f1 0x2e3a66cc1c50bbd 0x4823eac1c50faa))) (q (q (w 0x1f0c11883590146 0x3c01d4cdb8f2a 0x5cc20a4cdd8026 0x337e06382ea82e7) (w 0x1e8a670c2d106ea 0x8ec3144ce38a22 0x4843e3823099cb 0x339e33789bc8f8f)) (q (w 0x234a674c43b0bbd 0x10844194ceb8dca 0x9ec14282048843 0x33be2e189fe99db) (w 0x33c604780930415 0x9125bdc8b116f5 0x145c3a74cf3836a 0x171c3a845158a2a)))) (q (q (q (w 0x266c33789968ea3 0x33de2e1899899eb 0x2f8c44c87d711e1 0x33ee2e08b9a99f3) (w 0xbba67eca530f41 0x186c1184cff818e 0x340e19487d49a03 0x27da682caa117c5)) (q (w 0xb0c36c4d078cf2 0x326664c80c89a13 0x20da685c01110f1 0x1e540904d0d8022) (w 0x344613c82089a1f 0x2a60b080a90241 0x2f8a0b0cb150e21 0x20fa689c7dd113e))) (q (q (w 0x24b400780130022 0x79451986ec925b 0x345632586fa9467 0xb5c6544d1786f2) (w 0x346632588889953 0x346e1e883cf1441 0x8c268ec1bb05d9 0x34865108d1f8f86)) (q (w 0x7943768a311901 0x51c05a80d89a47 0x34960e2820681b3 0x1122693cca51415) (w 0x1c4223bc42908ee 0x17043d14d29877e 0x34b628c88329a57 0x2292697c3771601))))))) (q (q (q (q (q (q (w 0x2bac1754d31976e 0x28843358d1e95d7 0x1c3c0dd81650502 0x1f5c46b4d33956e) (w 0x27ea69acbe31132 0xdbc3ea4d378b82 0x34ee1bb8d029a73 0x34f621584b90891)) (q (w 0x77e2e681df0bcd 0x8225f8cbf10e1d 0x1bea69fc27b050a 0x1bf21bcc3790c8e) (w 0xa8c5f84d4186f6 0x2a843de4d438cee 0xefc38888a51a8b 0x270c1b78cac9a8f))) (q (q (w 0x349c39f8ca5195b 0x229c4558ac70eca 0x278a6a4c3cd0e22 0x27bc6a5c5470ada) (w 0x1cfc5058d4d8b26 0xca469c89c09a9f 0x15dc4dc4d39940a 0x354e46b89ba9aa3)) (q (w 0xd526aac36f1971 0xdcc5c783571a66 0x1ff43eb87ed150e 0xdbc699c8010ffe) (w 0x35444dd4d57995a 0x35461df85930a8e 0x26e26acc3bf1386 0x32b46aa8d5b8a8e)))) (q (q (q (w 0x270a6aec88d0eca 0x15dc6ae86ed11ae 0x164c69c8d591aa6 0x32b63768cac9a73) (w 0x354e19483231385 0x2b5444687ff1959 0x354c69c8cad8fba 0x35246a787491ab2)) (q (w 0x27542a58a0a9a93 0x333666689c09a9f 0x32c43884d5d940a 0x2ed26afc3bf1aaa) (w 0x270c3768883150e 0x354c1a78d5d1abe 0x8c465f81209abb 0x28843a787c90f32))) (q (q (w 0x4ec140807b0eea 0x1c3c0dd81650146 0xbac1ab8355156e 0x1fb45438373169e) (w 0x1bb4442888315aa 0x252c4e083bf06de 0xb44502891311b2 0x152c4db4cbf9aa6)) (q (w 0x22343b28d511aaa 0xefc6ab4d518dda 0x354448b894f1386 0x27aa65fcd5d197e) (w 0x14644ef8d518aee 0x65420a4d578a22 0x35861d48bfe9abb 0x2b1619483cd1589))))) (q (q (q (q (w 0x14646504d63940a 0x3596651857713da 0x359e4418a871241 0x328c6b288a51709) (w 0x10f43208cd89acb 0x28f651e876e9ad3 0xb441b98ce105da 0xb441ba8cfe9ad7)) (q (w 0x35a41888d6a99ff 0x23740e285c50b8e 0x2b54419894f122e 0x35944f0851115a2) (w 0x16fa6b2cac505a2 0x35944524d6d8a02 0x2b161a78ac518e2 0x358c5628d671a4d))) (q (q (w 0x151c4ef4ac59a92 0x164c4f5857718e3 0x35962e488329ac7 0x82c10382770561) (w 0x281a6b7c01f1acf 0x7a6b1ca051ac6 0x35c63bd87698ed2 0x27726b9c66b0e1d)) (q (w 0x232c2c38cd517ca 0x1f541b68581127a 0x1bb44428ad1038a 0x358466a493d8652) (w 0x81c0198d6a9ac3 0x20cc00f85c50b8e 0x1dc406285290ed6 0x7146b48cf105da)))) (q (q (q (w 0x2b44235893d19c2 0xb4453e888b0ec2 0x1bb44428ad519a6 0x2dea294cd4d0652) (w 0x35844ff85c30c66 0x27b42c089e10a26 0x282c2c381c50ae2 0x358c29488df12a2)) (q (w 0x14a66a482d1158a 0x24d46538d691371 0x19d43ea836d06ea 0x334c388870d170a) (w 0x220c5688ad5150e 0x230449988fb110a 0x354c6668d5f0dda 0x28146af89c28fab))) (q (q (w 0x32b23eacd530faa 0x354c3ea8d391ab2 0xefc55d8d548fab 0x230650389c51a4e) (w 0x35242948d530faa 0x16042a889de8a53 0x1f565028a0713a2 0x2fca49ac5811195)) (q (w 0x152c463407d80fa 0x24f62a38c2a918f 0x220c5438b85118e 0x2782463c3290dda) (w 0x231c4e98ca30a8a 0x2722463c1c516fa 0x164c4e585770a8e 0x29f60e28cf092a3)))))) (q (q (q (q (q (w 0x1c3a4a8c54b12a1 0xf3e1e78ac58cee 0x2df604a80930d6d 0x2fce2c9857113d9) (w 0x1d44615c8470f41 0xbb43b880c11ad2 0x714168837319c2 0x67427a85be9947)) (q (w 0x25445f94cad9a86 0x35243ea8d4f118e 0x34cc6aa47d58a52 0x354c1688cbe918f) (w 0x14a43ea8d531182 0x1f562e187a28a53 0x260c28c8b85114e 0x24a42bb8c9712fe))) (q (q (w 0x25f2460c73f116e 0xb4446089518a8e 0x2d6c5788b849183 0x2fce2c38d6095e3) (w 0x2542460c8c11309 0x26242c9897f0aee 0x14a44c489871182 0x71c0b28d209183)) (q (w 0x2d3c1aa8357037e 0x1bb44428ad50fda 0x2adc335836f05a2 0x2b0438883cf0e1e) (w 0x23044bc8c87077e 0x249c4778987130a 0x1b944fa45298a52 0x27f41688d570c32)))) (q (q (q (w 0x1d1446d894d17e6 0x19bc4f948c1940e 0x234a65fc70d170a 0x32bc4f948d3995e) (w 0x229c5f085d90c66 0x234c5f98cbf17ee 0x1d14372807d038a 0x2f960e28be491a7)) (q (w 0x14a446088d319ad 0x234e55989c09183 0x3352559c3231abd 0x2e3c4df836d0b0e) (w 0xc445f087d717ca 0x1f40e28bb5114e 0x2acc4618737069e 0x2acc4e248d391a6))) (q (q (w 0x14a446088d3140e 0x355c408870e9183 0x170c37289f50cf2 0x2fcc4fe82d1079a) (w 0x234e3a288db129a 0x233e5f98571119d 0x233e467857113d1 0x14fc07587511161)) (q (w 0x19ac467494d9442 0x233a559c5931456 0xc1429f87a30b86 0xf3455988a70fc6) (w 0x1d1403e82d10b26 0x288203ec8d30622 0x3146518971195a 0xbb42b689e30a22))))) (q (q (q (q (w 0x23844a9891b05a2 0xf3c4a648cf838a 0x1f4c5178a87060a 0xb441e68311119e) (w 0x23844a9891b0b1e 0x27bc2cd859d0e8a 0x15144ea48cf8b26 0x1f44678a0691a7)) (q (w 0x186c0d68d1e80fb 0xa0415388b11442 0xd5c38783f70ab6 0x1fac54387ff06aa) (w 0x166446b87d315aa 0xb442b889eb0b2e 0xdbc1df894b1226 0x336a30dc9c10646))) (q (q (w 0x6ec09d8a210cd6 0xdcc1ab83cf0e1e 0x1fb45438b8f05d6 0x20043ff87fd0fae) (w 0xefc1b783231aaa 0x164c4dd8907127e 0x15c4168859d0b36 0xc8c46341bb8c36)) (q (w 0x281c4e283bf06de 0x1f40dd891b12a6 0x1f629482d11182 0x14644be857712fd) (w 0x1b944c086190a22 0x22dc4948bf31306 0x2e920ddc2d10e6e 0x17043cd87b103d6)))) (q (q (q (w 0x144406287a30316 0x564152858112fa 0xfe41fb813b034a 0x229c3eb82eb171e) (w 0xd5c1aa88ab0eca 0xb4438888a50fda 0x6ec4bc836f077e 0x6ec4bc830f130a)) (q (w 0x164c2b8897e8377 0x14a403e89890376 0x6ee3f8889e80fb 0x14a644988050ab9) (w 0x33e230cc3111209 0x321230dc07d0622 0x8c23d8cd05110a 0x326a45bc1a5049a))) (q (q (w 0x3414452870f0cde 0xbaa3d8c7b1130e 0xf343d848c194ae 0x1f603e861b130a) (w 0x1ec62c0856d13dd 0x1b52463c19d0825 0x144c2af48cf8586 0x99c0aa83b4920b)) (q (w 0x24a62cb870c876b 0x43a4a6c59715e5 0x4c01c4a57833a 0x172451f4ab38022) (w 0x29b663b8a6c947f 0x326e1828283060d 0x328e26d816b1441 0x1ad2656c3370f09))))))))) (q (q (q (q (q (q (q (q (w 0xa0c13c8ae1178a 0x328a657c66f0c7e 0x18fc5ea4cbf8ee2 0x333423686b2999b) (w 0x112666c66f0c7e 0x207c59e84db0966 0x18fc5be86b30ef6 0x1c3c657816b0b82)) (q (w 0x1c3426d8ccd006a 0x32fa657c66f1a62 0x2f546574cbf806a 0x20ca3b3c7670c7e) (w 0x34525eac5c705a6 0x6fc51a4caf870e 0x171c16987a2946b 0x165c2588814999b))) (q (q (w 0x157c2b084250c2e 0x175a30bc80b1066 0x1b7417448159856 0x1f5c66dc5d919af) (w 0xf0c3bd4ce197c2 0xff267cc3051936 0x21b268ac3850312 0x175c68fcb8715a2)) (q (w 0x289a690c5c30cd6 0x349e1e282cf168e 0xd941b482931885 0x9f40d3822e9a67) (w 0x2f940f28a9a834f 0xcfc1a389a11316 0x1bb213ec6690b86 0x34e63598a9b9506)))) (q (q (q (w 0xeec51480e7168d 0xd0c1a389c712e6 0xc341bb8a8d1316 0x2d1e16b86e513f6) (w 0x271c4c58371111d 0x268419c833d1a87 0x2d1e37289fb168e 0xc1c181816707ad)) (q (w 0xe045398a2f0bce 0x2eac54681e51082 0x27921ebc2cf0b82 0x352605d80c50a62) (w 0x10c46a48b1305d5 0x25cc1c08b730bae 0x262c1a18347138e 0x255c48f8b4707ae))) (q (q (w 0x1b944fd85c1061a 0x9841b54b13859e 0x3646008b4786ca 0x121c4eb4d4d8a62) (w 0xfe2278455007e 0x271c1a181c51315 0xc3417682eb0702 0x9841db4d4f859e)) (q (w 0x26d26aac36506d6 0x35546abc9c70776 0xee406c898b0686 0xc14298891103ca) (w 0x152451789e5060e 0xc345078d4f0fa6 0xb3c17086e513f6 0x353e4b98d4901ce))))) (q (q (q (q (w 0xc14523ca470fc1 0x356616783bb06de 0x300406c826306d1 0x15244f240d98a62) (w 0xdb438380d91abf 0x25644738ad505d6 0x35864b98d4905c2 0xc141dc8d4d1abd)) (q (w 0x35644da8d610fc2 0x239c4b980e71a92 0x352616782e112b2 0x2eaa6a6c14b06d1) (w 0x27ec4c585c11856 0x35663188511059e 0xd0c1a38d49138d 0x280a6a4c6f1061a))) (q (q (w 0x36466a8a0904fa 0x35644f289111662 0x27ec378895911ce 0x3666a482e10dca) (w 0x18c406c836d1519 0xb3c37289fb061a 0x2ffa06ccd491316 0x239c06c8707073e)) (q (w 0x247206cc6f112b2 0x1d845298207007e 0x1c1c1b682e90fb2 0x7144fd81e5059e) (w 0x39c4b9403f9316 0x271c5178345060e 0x2a345d5836f1082 0x3644da803f0c62)))) (q (q (q (w 0xc346a4898b03ca 0x1b944fd86f30de2 0x199c368403f859e 0x8142f38a09053e) (w 0x170454686310c7e 0xba43ec876114a6 0x271c0f281c50702 0x353c1a383451316)) (q (w 0x1bc4186803f141e 0xb3c37289fb0de6 0x3b40738d70807f 0x81c22a845b1096) (w 0x1efc48e85e7060e 0x21044248a73145e 0x262c0f281c51502 0x17041678957123e))) (q (q (w 0xabc1fe40d993f6 0x1db43b887cf0312 0x40213ec3810ed6 0x1222080c0c30312) (w 0x110c36c8467042a 0x24462a489e50a1a 0xb3c1868a8f05d1 0xe044fd85c10862)) (q (w 0x1f82547ca0f138e 0x135c67c8d499066 0x146c22c85430f12 0x19243b9876f0ea6) (w 0x1e8a3c4c8070b82 0x2f842eb4d4f8a32 0x1c046b0c8991ab3 0x255c48f88e50f12)))))) (q (q (q (q (q (w 0x150a3c4c0e70b82 0x136426f84271062 0x288428d84590bca 0xf0c3b987710ea6) (w 0x1c0464d83050c92 0x1e2444e87e710a6 0x247c47280c3017a 0xe042e082cf12ae)) (q (w 0x30e0e381bf01ce 0x3641a18a27138d 0xc34372803f0862 0x24442658a20884f) (w 0x18fc3248a090ee2 0x239408084270c62 0x1bcc3788957123e 0x1f5c44c87db0f22))) (q (q (w 0x28bc18283c31936 0xb3c1c082eb0fa6 0x271c1a3897301ce 0xfc21880d90686) (w 0x119a080c30d0dca 0x18fc58944278852 0x11ac02381008f13 0xfc21880d903f6)) (q (w 0x275a023c30d0dca 0x192413e80470a9a 0x71c0fd895711ca 0x28bc64d8ad50ffe) (w 0x2a3c06182eb0fa6 0x39c167838113f6 0xd0c4e3834712e6 0x1b9401f843101b2)))) (q (q (q (w 0x11e5078789061a 0x175a080c50d0911 0xbac3ec8847008e 0x25cc1c08a8f0186) (w 0x3641a18347138e 0x1b944fd830d0b82 0x283c01f8431059e 0xc341a180d8808f)) (q (w 0x30e01f84310dca 0x9f61dd8d490609 0x30fa3c4c39f1801 0x18c460086571856) (w 0x9f44da87890e0e 0x239c2bb89f10a32 0x357c2e0843112b2 0x30c4e380e7059e))) (q (q (w 0x1b944fd86f1061a 0x362023c047007e 0x11c4b983470862 0xfe372830d007e) (w 0x11e1d683af00d9 0x30e22c845b1445 0x198a06cc6010915 0xbd23c4c06900ce)) (q (w 0x3ac3a9479181aa 0x1f6e0f285cb060e 0x1c023f3c1c71701 0x224a380c64b0706) (w 0x18fc00d489d9162 0x256621b8a369223 0x2c42547c1c5106d 0xaac4514b138b26))))) (q (q (q (q (w 0x2e0644c86fa9147 0x812480c90105d5 0x7145484c2b8556 0x17142e3874a9523) (w 0x29ae535887e987f 0x7145c1cb830dd9 0x358e0ce84169abf 0xc0a6b5c6ed10f1)) (q (w 0x41c45a4d75878a 0x384014802701f6 0x90431440fb8306 0x35e6298887e9aef) (w 0x20ec1e98cbf15c9 0x199c345870f0e1a 0x34005801d0012 0x212c3874cbf915e))) (q (q (w 0xdf41744d7b87a6 0x295c45a4d7d838e 0x9c18683211aff 0xae414e4d818052) (w 0xf545104d8383e2 0x361e5438b109b0b 0x5061fd814107ed 0x2e9a07dc0fb07f1)) (q (w 0xd8a6c4c6690b92 0xce417b4d8b8722 0xac1d382f89b1b 0x2a943764d8f8052) (w 0x220a552c1e5063e 0xac6c64d919162 0x151c6bc4d8d8052 0xa4006800b0012)))) (q (q (q (w 0x1b8c6c9c879005a 0x3656006800b0012 0xe2e3ac87f50715 0xc1a6cbc5551195) (w 0x107424a4d998fd2 0xc341898d7e9b37 0x295a6bfc029004e 0x24826cec029004e)) (q (w 0x2a1c6cfc3050a72 0x2f8c44c88930fc6 0x239c6bf83cd05ae 0x2a1c5178d9e9b43) (w 0x360455e83cd05ae 0x237a6c0cd9511ce 0x368445d8d811b1a 0x24d26c0c8bf1b2a))) (q (q (w 0xd146ce4d8d8a22 0x367e2e08cea9b3b 0x368641987e11495 0x35fc6ce883d1b3e) (w 0x240068d8f107e 0xf3416b8d8d0016 0x21ec6ca88e7117e 0x24005800d1b02)) (q (w 0x2c0068d92907f 0x3d241fc83f0012 0xc141dc836502ea 0xc54167800901c2) (w 0x220c517883f072e 0xd0401480270216 0x365a45fc3150dda 0x1d643fa4d7f8b02))))))) (q (q (q (q (q (q (w 0x21ea6c0c38d0feb 0x24005800d1afe 0x2443d88bf107a 0x8ca45fc00d0016) (w 0x79c3c1830304fe 0xb9c2ed84330e96 0xb3c456801d014e 0xb9e2e087c1145e)) (q (w 0x2ac1828c9b1b09 0x7422984510e96 0x10a055c8af115a 0x175405584750aae) (w 0x20cc17382ed037e 0x13d42fc883b0b82 0x1db465f86d50da2 0x1dbc3b9877110e6))) (q (q (w 0xe2431886490c72 0x28bc37e86f9195e 0x2b544098a53150e 0x222c4418ad11542) (w 0x7400486ed110a 0xb3c457800d0016 0x6a021c1fb062a 0x34005800917a2)) (q (w 0x17bc0fc40ab862a 0x87c60b84850532 0x10c43386050a1a 0xac05582c50e8e) (w 0x9c006800b0012 0xd3c6ca88e7005a 0xc12021c8bf107e 0x1e02055c3d501ca)))) (q (q (q (w 0x17143a580e3017a 0x22b400e883317aa 0x15b43fd40e3859e 0x21fc06480a70c2e) (w 0x34005801d0012 0x1e3c1768547115e 0x22bc37c86490ee6 0xb3c56a82e90712)) (q (w 0x22145508caf003a 0x47a072c3150dda 0x1e4c07282e78146 0xba41c482ed069e) (w 0xb3c376888515aa 0x1be2072c315038a 0x5a438844518c92 0xac20b4c3d5060a))) (q (q (w 0x107c21f8c731876 0x1b6c6af85db0c7e 0x31405e811f01c6 0x1e4c406816901ca) (w 0x1dc43b787730f9a 0xbb4174838908a2 0x1d845438a2f195e 0x22345688aa115aa)) (q (w 0x1bb4442888b1106 0xd3c1f888af003a 0x38e0e28315059e 0x190446d873d0e0d) (w 0x96c1c687f70eee 0xfc4457801d0c62 0x24005800d10f6 0x30449a40e58286))))) (q (q (q (q (w 0x357c2e385c50e96 0x2b5417682e901ca 0x22b400e86ed110a 0x21ec0e28315059e) (w 0x396004800b001a 0x1ae456c84710089 0x2439f8c5f0036 0x1f9c439800d0016)) (q (w 0x94c12d820b19b2 0xba40a1838d00ba 0x2fbc3b08a8705da 0x222c4418ad115aa) (w 0xb3c1f886ed110a 0x3443d81c5062a 0x207c3f980090016 0x38c43d839701ca))) (q (q (w 0xd3c006800b0012 0x39633f877a81c7 0x2402180e3106d 0x3654473800d0016) (w 0xe4417c4043907e 0xa401580431176 0x180437a4043907e 0x367445a40e38e86)) (q (w 0x29ac02188df0a92 0x10e0058009001a 0xb401485491af1 0xb6004800b001a) (w 0x43c0b7c16f01e9 0xa401380090216 0xba41a38a8e804f 0x2452d88df15de)))) (q (q (q (w 0xb3c187800d0016 0x9c02188c30702 0x24d443d802d116a 0x3400580090a46) (w 0xc3c1dd8b50872f 0x11c61bf8cde88a7 0xc3c1e180ed0609 0x151c43c4475859e)) (q (w 0x232c006800b0012 0xe041fb45d5872e 0x1d0e0f28cea8c2f 0xc0c3c0cc890fc1) (w 0xc3c372883b03ca 0xe5c4658511059e 0x17540138347106e 0x2c004802d116a))) (q (q (w 0x10c46183c5001a 0xb60fe8616804f 0x1f8c3b282e90606 0xc3c45388ab0fae) (w 0xe5e1c083c5059e 0x1e0e12083e306d5 0x9c3fdc6e311cd 0xa6c1f640278baa)) (q (w 0x204e07081068bab 0xfda41fc4db0bc9 0x22d61be82e904a2 0x20da45fc37d196d) (w 0xac17b833d0e86 0xa4006800b0012 0x3ea3a1c0271176 0xa401582f906da)))))) (q (q (q (q (q (w 0x9c45d80431186 0x39c41e48cb860a 0x2401582f7067e 0x22ec014800d0016) (w 0x2b1c6b58305004e 0x2c00488cb1002 0x3fc29648cb801a 0x10f454081bd0a2a)) (q (w 0x179c26e8a210ee2 0x22bc456801d0bd2 0x1b9441d85c114d6 0xa9c0c381890e86) (w 0x20f41fc83f70542 0xcf419f836d106e 0x1bb446f82f705f2 0x20945298801111a))) (q (q (w 0x1f943f187e915a2 0x2401588cb0fc2 0x230c014800d0016 0x7601388bb0086) (w 0x9c45d830d012d 0x1fea00ec01d012f 0x3fe02188c3078a 0x2c004801d1b26)) (q (w 0xdb417c401d801a 0x3ec18441878dfa 0x3fc17c874306da 0x2b1c3b286ed11be) (w 0xac44c889f0fc6 0x22ec02188c30052 0xac0c38097004e 0x10e01388bb0052)))) (q (q (q (w 0xa4015839d05f1 0xa4021887a8053 0x22ec00e82d7106a 0x24005800d004e) (w 0xb6c28b88328013 0xa0c13b83f68017 0x7633486b4801b 0x1ffa013c2d51065)) (q (w 0xfdc37d80299542 0x5740af87108057 0x25e2c987108087 0x1b3a07dc3c90ef9) (w 0x17142ed40ff8a0a 0xa7c369415d8866 0x61e33c870e82bf 0x1c42150c7670035))) (q (q (w 0xe1437e47438b32 0xdbc1688a8c8ff7 0xdf40e382f0915b 0x22ee2c98b84915f) (w 0x29d2461c6a11aed 0xb4c17648cb9a26 0x6f451b48db837e 0x2fca473c1c311bf)) (q (w 0x33b42f349358e7e 0x9543b84a3783c6 0x296e65d8a21040a 0x237e537888911bd) (w 0x239c46f8a3714b5 0x1a2c2f948e78b82 0x10f421b8a3494b7 0x24d60048934946b))))) (q (q (q (q (w 0x752535c15305e9 0x2a3617a82f9067a 0x52c09a4a8f82a6 0x2d4632d870695df) (w 0x1324330826d05e5 0x12e42544bf38e0e 0x30ee2c9870c8973 0xf5a62fc54b10cd)) (q (w 0x170445843d78622 0x1956004865498e7 0x1b2521c0091485 0x2425e406d8012) (w 0x29160048a44897b 0xeaa594c0091651 0x2459943ab8012 0x2b3e0048ace9667))) (q (q (w 0x2cc2597c009165d 0x246234b318012 0x303e0048c0e988f 0x30025ffc00917fd) (w 0x2401e4c018012 0xee004803a807b 0xe2042c0090109 0x2404040398012)) (q (w 0x31b60048c6c8103 0x31e2041c0090105 0x246374c798012 0x32260048cdc98df) (w 0x325a64ac0091929 0x2466a4c978012 0x2ace0048ab29937 0x29b2023c009008d)))) (q (q (q (w 0x19a44cc40098012 0xb3c187830294db 0x4c007883c996f 0x4d241ec9250022) (w 0x2d6a492c0cf01ae 0x335a65fc6ed14b2 0xb643a94cd58ba2 0x8c2ef4cdd8016)) (q (w 0x9ec5104cdf804a 0x33ae3878ab70086 0x176a5b6c64916d9 0x335e5f087d719ae) (w 0x2ffc567839f0e0d 0x147c6674d138b0e 0x13240aa806c999f 0x1bb454186b49ad7))) (q (q (w 0xcfc0254d778556 0x9840364d79867a 0x35fe1b2836b02aa 0x1bf4322837b0edd) (w 0x9e45624d858df2 0x9043528628958b 0x9b45208c0e9b1b 0xe6c03646238c46)) (q (w 0x2906179839b8732 0x36a6c7c2430c59 0x32d44d64d93802e 0x18cc30e4d95936a) (w 0x36761ce83629b2f 0x189a6cfc2c50da1 0x122a6d1c467085a 0xbb26d2c489084e)))))))) (q (q (q (q (q (q (q (w 0x3d26d3c5db0dba 0x36a6087810d0166 0x25a68ec2d31a39 0xfe26d5c5191022) (w 0x18fc59e4dad8052 0x1574309870c9b5f 0x36c631c85d88c27 0xfda6d9c13106d1)) (q (w 0xf145254db584aa 0x134426f86b29b6f 0x36e61b886fa89a3 0x2c36020832d1619) (w 0xf1c6ddc6850e1d 0x19dc1e9870e9b7b 0xb3c5238db69b7f 0x370618c80c50702))) (q (q (w 0x1ad2409c0bb1025 0xc22323c6470552 0x2ee45134dc38636 0x371e16782ea9b8b) (w 0x2b0e1e2831b1585 0x89411181b103b1 0x302e0f28c0a9b93 0x31863358c61170d)) (q (w 0x17040f28acd0bcd 0x190c3b74dcb878a 0x373e19786ec9b9b 0xdb46e8c1b905e5) (w 0x18e42e18b610bb2 0x37561e487109ba7 0x95612a825b07f9 0x375e06c84270911)))) (q (q (q (w 0x31426eccbc30e1d 0x2a7c1834c51859e 0x1c3c1418c12953f 0x68c2ec4ddb8d0a) (w 0xb3c1834ddd8b8e 0xff413c82ae9bbf 0x18fc1eb4de187f2 0x2b4456a8cda87af)) (q (w 0xcec06a8c4e99b7 0x2dd61dd8b749bc7 0xe3a6f2c2430c51 0xe74179438f8fea) (w 0x6cc0ea47f58372 0x36e401488a29bcf 0x366442a402986e2 0x37a61e28cb69b33))) (q (q (w 0xbda6f5c3770df5 0x228a6f6c0d50676 0xc3c5d848a386e2 0x32026f7c3811763) (w 0xb5c1834df1879a 0x32260088c889be7 0x21f256ec06115b9 0x184008800f0026)) (q (w 0x3c009883a90fb 0x33ca41dc0610022 0x1b8c01f4cf38522 0x328e01a8ca2807f) (w 0x31aa5bcc5c916f1 0x108c22e4c6b89e2 0x22fe19188be88bb 0x365a456c3231159))))) (q (q (q (q (w 0x23446624d978b86 0x357e1948d5e998b 0x32ea693c30f1a4d 0xb8403e4cbb8066) (w 0x30e01a80c280fb 0x186a51ac0231469 0x1b7466e461b8e12 0x1a9c04586a899bb)) (q (w 0x1840a3806c8d4f 0x1f9e31e87e68d53 0x36da61ac6111869 0x1c2403e4db78632) (w 0x34863198d2080fb 0x322230dc1fb0c35 0x37d614c8c8980c2 0x8926fbc0490445))) (q (q (w 0x12fc2254df98092 0x119c6fdc4870912 0x4c007887a9bfb 0x25c26ffc0610022) (w 0x291c5254e018a92 0x380e67e8bb2948f 0x29b64cd8a6d132d 0x2aca702c5c10bad)) (q (w 0x2642559c061001e 0x266c4c98997110e 0x382605b81329c0f 0x4ca705c63f135d) (w 0x25da706c56b0296 0x23dc1eb4e0f838a 0x26bc4bb89ab125e 0x384644e86f891ef)))) (q (q (q (w 0xc3c5b34e138a22 0x12ae25d84aa96cf 0x384270ac2d71319 0x18042404e1785ae) (w 0x10ec22a88449c33 0x122421484689c37 0xd141a1804b01b2 0x184300850d01c6)) (q (w 0x387e2a289909c3b 0x2ce25e7c5c3179d 0x1c342ae828709b2 0x388654388050e22) (w 0x388e6dc8b151a51 0x4c403686230105 0x184253849f0252 0x211633c88449c4b))) (q (q (w 0x167438881670a85 0x38a62768adc9c4f 0x1c525dfcbbf1681 0xf34715c833114a) (w 0x38be0f782209c5b 0x38c65f48b151b71 0x265a719c2270c3d 0x311c36a4e358ece)) (q (w 0x16d603085b50336 0x1b4471bc25d058d 0x38ee3b3899a9c73 0x38f637c8b151621) (w 0xc2a71fc0ef0101 0x313a720c3cd05ae 0x15144c94e43868e 0x18410a804a9c8b)))))) (q (q (q (q (q (w 0x2ffa6ebcdd7042b 0x391e03086d10586 0x1062724c55512b9 0xf7c4964e4b8586) (w 0x1242414e4d87c2 0x394630286d89c9f 0x15842ae816505cd 0x394e6a2888485cf)) (q (w 0x1eb272ac19d0b7d 0x152c4c84e578eae 0x1bb42e18d909cb3 0x396e3a38d9e9b23) (w 0x26626fbc6051bed 0x4a41b44e5d8cf2 0x38260ba8e089cbf 0x18424f857300d9))) (q (q (w 0x6425182469cc3 0x139c21684a89cc7 0x2ba61a18ae89ccb 0x399e03087391929) (w 0x4400780131069 0xf14389483580c2 0x39ae5cf8c129cd3 0x160c0364e6d8e26)) (q (w 0x2b5a737c0610afe 0x94c1f981430ef6 0xba417684dd02ce 0xc0c1838a37040a) (w 0x1efc3ee8c130bd2 0x21044248a73145e 0x7942e081c50bb6 0x5fc62442538622)))) (q (q (q (w 0x1840098d0c87e7 0x18432a862895af 0x1e363c6879c9893 0x3436068833705e9) (w 0x39c613581550765 0x1843c882f70012 0xe6e030839a8013 0x272729ce530dd9)) (q (w 0x394a04ec5bf0982 0xf144e04e738636 0xb4c45f4e759412 0x342a73bc74f0ee2) (w 0xbe2685c0610026 0x11c3838e7984da 0x9ac0ec4e7b80c2 0x36c62e18db09cfb))) (q (q (w 0x286a004c0d50011 0x1b273fc2d1064a 0x3a0603085790aea 0x3a0e4f78097141d) (w 0x17dc34a84630be5 0x3a1612d82e88be7 0x2bba743c1c714de 0x2bbe1b4836302ee)) (q (w 0x1952744c25b0715 0x184521465580c2 0x1b6030806c9487 0x12a026c0610099) (w 0x18425e404b80c2 0x29160308a44897b 0xeaa594c0611651 0x18459943ab80c2))))) (q (q (q (q (w 0x2b3e0308ace9667 0x2cc2597c061165d 0x1846234b3180c2 0x303e0308c0e988f) (w 0x30025ffc06117fd 0x1840094c0180c2 0x3e030800e8027 0x31b2008c0610021)) (q (w 0x18463c4c6d80c2 0x31be0308c6e98f3 0x325a64ac0611929 0x18464d4c9780c2) (w 0x11e03080469937 0x344a49ac0611269 0x1845204d1380c2 0x35fe0308d7e9483))) (q (q (w 0x35aa6bcc0611af1 0x1843114d6b80c2 0x188e12d8db480c3 0x2ce63878ab71671) (w 0x36d622a85931395 0x170c5b0863917a5 0x344e39d8d1296c3 0xd2e179834b05f1)) (q (w 0x2cc4745c39f1801 0x1b2747c7271d1b 0x1b21d0c3a1073e 0x4d2748c3950726) (w 0x286a749c36902ee 0x12c2414e958b92 0x3a663bd8d849d2f 0xde43888ab70b32)))) (q (q (q (w 0x2a1c1e788851542 0xde474c4e9b9106 0x19d44944e9987a2 0x2a1c1e78e9b1d32) (w 0x3a6644288831542 0x2a8e46b85c11545 0xbca32cc659008d 0x160c6234e9b839a)) (q (w 0x19e43af8b6e9d3b 0x3a86735870c9d3f 0xe9c5f94ea38cce 0x2f365e6870e97e7) (w 0x16263838589008d 0x258232ccb310cb2 0xba2752c3210636 0x2cfa56dc3f715b6))) (q (q (w 0x178c5e64ea79132 0xe8c03645e3878a 0x19741384bcd874a 0x3aae06882f49d53) (w 0x1b2072c68101c9 0x104c756c2bf029e 0xd92757c3430822 0x1324134806d0296)) (q (w 0x3ace13183629d63 0x3ac420a814f00da 0x422758c4c90e72 0xaec3694eb5833a) (w 0x3440ea82fa9d6f 0x3aee13282c89d73 0x88c11082650595 0x3af61558c108597))))))) (q (q (q (q (q (q (w 0x3afe34987310e45 0xb1a3d5c7ab0ee5 0x3b0636b86cf04d2 0x3b0e007801310ed) (w 0xfe2762c28d0da9 0x6ec1ab4ec78702 0x3b2e1bb8deb1d93 0x3b364428ad117c9)) (q (w 0x327265cc32f1971 0x74417d4c9d822e 0x131460080471d9f 0x2f32768ca1301aa) (w 0x7347174ed3898a 0x1b45e68eaa9c5f 0x2d461d68b509d57 0x3b5616285f90445))) (q (q (w 0x3b0a701c5c91c05 0x19f42f34ec38022 0x304c54286ec9daf 0x3b663a38e54950b) (w 0x3b6e31985c31029 0x2de0ba80b701e9 0x397a0bac29707d9 0x19446238e5f8736)) (q (w 0x13243134edd8c52 0x3b8651283029dbf 0x3b8e094815106d1 0x266c4cc8a11197d) (w 0x2bc44ef4ee5933a 0x2802773c9e513ba 0x3ba65038a0f15e2 0xbcc17c833b01b5)))) (q (q (q (w 0x280474f89f89dd7 0x15344b94eed941e 0x2742778c9d71ddf 0x27f2779c9f508aa) (w 0x3bd650489f51d3e 0x262c4fd83d71341 0x94a1ebc957123e 0x27e44c4899f059e)) (q (w 0x2112129c91b12a6 0x28244fa89fd1de6 0xcf4179484592aa 0x3a6e19e8e9a9def) (w 0x357a683cd0713fd 0xcdc3c84ef98c72 0x27fc5e78a0a9df7 0x26640e28982979f))) (q (q (w 0x3bf65fb85db186a 0x14444d34eff97c2 0x3c0e28889de9e03 0x372782c5c90bcd) (w 0x536085810d029a 0x2802783c1f7036d 0x25542eb4b5b96b6 0x3c245ad8a069e13)) (q (w 0x27ec5b889d696b7 0x3c260a3813296e3 0x2832785c767135d 0x2a1c44587110dda) (w 0x2792786c841108e 0x2a1c3888f0f8a8e 0x3c462c785db1082 0xaac3348371183d))))) (q (q (q (q (w 0x26d450189c71412 0x3c4e4c58a0f13f6 0x18a278ac61b1339 0x28fa78bc29b0526) (w 0x31a40f2884114e6 0x283c4fd8a031412 0x34844de4f199316 0x34864c089f513e6)) (q (w 0x25ba78dcea50dd9 0x18cc5034f1d8a92 0x2d6a78fc9551402 0x3c6438888a717c2) (w 0x3c862c78b5b97ee 0x36a2791c54b13ad 0x15344b74f25833a 0x152c4ea4f2793a6))) (q (q (w 0x2b0618d8ac09e53 0x3cae034806b0765 0x278a796c54713b9 0x12fc2264f2f8a8e) (w 0x31a45074f3188f6 0x273c2a889dc9e67 0x3cde3b38a049e6b 0x281a79cca1d1b71)) (q (w 0x36225acca0116b2 0x3cf616b8f3b8a22 0x2832784c0b51e11 0x1cf436a4f3f8a8e) (w 0x2b1c3768bce9e83 0x3c347998711114e 0x151c18d89b8979f 0x21045398b069e1b)))) (q (q (q (w 0x282479989fb13ae 0xc3c4e14f439406 0x79451f4f459422 0x3d1e007801a947f) (w 0xbd27a4c1d704e1 0x19e44fc4f4b8676 0xc544d04f4d9402 0x397672e89969e9f)) (q (w 0x1c52707ce0f1319 0x22c1f34f518cf2 0x26fc0c389bc9ea7 0x2e361688b8c9eab) (w 0x26dc4de8b071381 0x3d662a7895e9eaf 0x27247adc54d12c9 0x280c31a8a089ebb))) (q (q (w 0x11545cf8b789ebf 0x15144eb4f61830e 0x3d965e682f89ec7 0x283c4c4861b133d) (w 0x3d8c4f24f679366 0x283478a89869ed3 0x151c43f4f159362 0x26ac6ca89769ed7)) (q (w 0x3db61688eca9b2b 0x264c4ba8f3d132d 0x3cf64cd898d1332 0x26ac4bb8d89135d) (w 0xb3c03e89ad1e02 0xb4479d4f6f9e7a 0x28244c589a113f6 0x3cee4da8a0313ca)))))) (q (q (q (q (q (w 0x28044fc8cb51311 0x3dce5cf81869ee3 0x27da7bac29b0c4d 0x3cde5068a0b1e6e) (w 0x3dde30085fb0d59 0x25ca7bcc31b0dd9 0xf5c5044f7b8a9e 0x27041cb899a9efb)) (q (w 0xe6c17c4f7f930a 0x52c0bb81329f03 0x2a8437c8b589f07 0x16842b54b5995a2) (w 0x282a7c2c0171f06 0x2cf27c3c9e30a8e 0x18e47964b3d97ee 0x3e2e7c1856a9f13))) (q (q (w 0x3e3659a8469002e 0x3b9c37c81611e7d 0xee42d886d51e3e 0x586146829b0b1e) (w 0x3a7c5e781ff1e21 0x17dc30289f91312 0x283c5058ee90b86 0x163c1dc81611402)) (q (w 0x2f3e16b881482c3 0x180430385fb16b5 0x2d6e2c783b902c2 0x5fc5ad859f0025) (w 0x2cd42188f851f1a 0x131422684691e62 0x3ba61618f4096b7 0x28125adc57116b5)))) (q (q (q (w 0x15aa788ca0b1b5e 0x2fd6044817717ea 0xfba5accf1f16b1 0x2f3417a4f418116) (w 0x3b1614d8ec49f0b 0x26225adc56d16b5 0x26cc4fc8a0b1a46 0xddc1b8898e9a47)) (q (w 0x8ec63180109f1f 0x27dc2e08f1098c7 0x3e362b68f8c9f23 0x11a400c8c6b0025) (w 0x15947ba817f0ada 0x4a5adcb5b1f1a 0x3c744f04f7589e2 0x3e3616b8d889e3b))) (q (q (w 0x16fa72ac7331ca9 0x257a201c4010806 0x2247a04f9381ce 0x54c0aa82f89e83) (w 0x3e5e0c389da9f2b 0x3e664cd8bdd1331 0x3e5e4ee8f9713c9 0x269c4f2807d1325)) (q (w 0x3e762b9806c9f37 0x3e2e00b84a71f15 0x2672519c31f1465 0x1ab27cfc9b117c6) (w 0x8f4314862d094a 0x293c3764fa19e2e 0x5fc5fa4a4f9e3e 0x3e8e2b6846897eb))))) (q (q (q (q (w 0x4c2d4869909e5 0x4a7d2c3e307ca 0x5860bf859f02c2 0x10a47988fa50dd1) (w 0x17dc5ad8fa30856 0x18b27d2c4c5089a 0x15b47d24fa7847a 0xf8c2d480129f4b)) (q (w 0x2d044fe416182c2 0x226c43686b5140e 0x16a62eb884715a2 0xf8c009871f09e5) (w 0x226c37c8f2e9f53 0x3eae78f85df108e 0x3c464ff85c31e21 0xa3413881b91f55))) (q (q (w 0x13ca7d5cf1107da 0x3eac1ec80130bda 0x3ea42b5835f06c2 0x283c4528aca86bf) (w 0x2cf45ac89f9140e 0x1b47d4835f17ee 0x10c478f81610ae6 0x3e94214842b0772)) (q (w 0x2fd4262844d1e62 0x5862b88b5b1f46 0xd842b5817f1ee9 0x10ac3168f171432) (w 0xd7c2b6816086bf 0x9c20b0cb5b1f46 0x15aa1b0c293051a 0x291403681291e42)))) (q (q (q (w 0x1bbc38345ed8772 0x21347b84a19873e 0x3c7c5fb8b3d16b2 0x167c2794b3d9e32) (w 0x17b450c8b3c97eb 0x180430385fb0dc6 0x5842628431089a 0x2d6c7d1835f0856)) (q (w 0xd7e19c82f482c3 0x27f20b0c56d02c1 0x27ca2f6c9f50cf2 0x17b62f6866f0cd6) (w 0x286637e8b4117f9 0x271418f83bb1a45 0x2cf64d98a0b1312 0x267a5adc2bd0da9))) (q (q (w 0xefc4e24d23838a 0x19e45154f199366 0x3c864d989f91402 0x283c7998a1d1681) (w 0x5bc0854f339406 0x26ca0b7c10f11da 0x152c4b148ed879a 0x3e967878a0c9eeb)) (q (w 0x38527d4c3370219 0x1a2c3134e15859e 0x2b4a69ecd3d0c1e 0x7945424fab990e) (w 0x3ebe11d862c9f5b 0x3e6a7d8c3c51345 0x3c5678a8f9b8a8e 0x2702772cf451dc9)))))))))) (q (q (q (q (q (q (w 0x26f44e28fb38ece 0x3ede0e882f29f6b 0x6da7dcca1d1bd5 0x7b611b808303da) (w 0x20ec00882a11d85 0x26aa11bc00f1bfe 0x229449042a19242 0x189c14a862c9f77)) (q (w 0x3efe2a7895c9f7b 0x26e2471c34d11c5 0x2cc01c4fc18776 0x230646086ec9f87) (w 0x27027e2c2d71065 0x1eac0e44fc78776 0x3f2622a8b648f57 0x1c8a73bce771441))) (q (q (w 0x9fc1184fcb8d1a 0x30a21acc35906ae 0x3c7678e8c298a8e 0x3b0a7e6c54d12d9) (w 0x3f3e43e88351a52 0x9c2673cce71381 0x2e144d74fd1856a 0x3f5628889e49fa7)) (q (w 0x3f5e4e186351b71 0x266a5b8ca5316e1 0x26b27ecc9af00fa 0xbca7e9c9211fa6) (w 0xbe27edcbcd066a 0x1ad2203c2f7080e 0x153c7ba4fdd8c6a 0x3f7e36584169eeb)))) (q (q (q (w 0x7942e48b710f41 0x27ec4c58fd505ae 0x28aa5b8c9b51406 0x2e7c7904fe1973e) (w 0x339c3864f219ee2 0xc340864f719a52 0x1bb418f89509fc7 0x27027f2c899158e)) (q (w 0x2ff431a89af0f7a 0x268a5fec6fd0df2 0x1bf47c7898d167e 0x2fee0f28bfa9fcf) (w 0x3fa6376832f12a1 0x2fa27f5c547134d 0x2c545f44fed8cde 0xcfc06d4b158f7a))) (q (q (w 0x22b27f7c2f905e6 0x235c4cb48ad8c7e 0x26327f8c981137a 0x350c50448f791ee) (w 0x263a6a1c9b513f6 0x223e4cb8975111e 0x27427f9cba912e9 0x1bcc17b4fcd9f9a)) (q (w 0xf345d18a2a9feb 0x25740f2866f063a 0x1f44cd899712ea 0x28ac1888ba29fef) (w 0x267c47681e50cde 0x26cc4fc8a071312 0x2f2c5ee4ba39c2a 0x2a1c5158d949ff3))))) (q (q (q (q (w 0x3fee44c8893173a 0x38545d18ff711ed 0x268445689c691ef 0x2f8453448ad9316) (w 0x350e6a18a0e9ffb 0x1bcc7fa826b05e9 0x40063378dca9fff 0x27e45038989138a)) (q (w 0x2140408236a007 0x3ef435650058106 0xcbc56950078c4e 0x402e2a589cca013) (w 0x1df2806c54713b5 0x19e4804500f9bb6 0x282c4c489f9138a 0x2dde5bb8c34a013))) (q (q (w 0x3bea61ac639137d 0x1fe47c050118722 0x90c1b547f98736 0x40561e289bca027) (w 0x2142691cd231311 0x36225e9c63517a6 0x405e504898b059e 0x2aa280cc239036d)) (q (w 0x2a7a80dcb850cd6 0x2a7e188804101ce 0x34f62fb85f91a79 0x282a80ec3c5137d) (w 0x2d6a80fc9ff16ee 0x293a5adc69b0e62 0x17b43864a4f9dca 0x138c27886d49dcb)))) (q (q (q (w 0x408611a836289c7 0x408e18d831f12f1 0x3f42812c3c51385 0x409e1c98fd1846a) (w 0x25f25cdc3811735 0x4a814c993038a 0x1d1c2cf8415057a 0x2d5e5ab8964a057)) (q (w 0x2802816c6391359 0x3a441b1502f8b86 0x40ce2a48962a063 0xaf420a50358a8a) (w 0x3a447e8806ca06f 0xd8c14484109fa3 0x40ee3b38e74a073 0x40f61c883392071))) (q (q (w 0x40fe4ef854912d9 0x2f8478f8bf70bad 0x3f42820cee5114e 0x640eb860d0882) (w 0x3d5e7ab89be9fa3 0x410e2cf85a30025 0x2622822c33905e5 0x159c6bf5047970e)) (q (w 0x15947de9042a093 0x5845a3504b9f46 0x13142b9806d0ace 0x1bf41b6902a8acf) (w 0x1c344528aa11432 0x168c2c78f871e66 0x1b5433385670b42 0x412c0b08431056e)))))) (q (q (q (q (w 0x16c47d190430ada 0x15cc03685b30b5e 0x151c7884567898a 0x10c42d085671dce) (w 0x15c42b6904b0b1e 0x27345fd89b68acf 0x11322d7c9a512f6 0x159c26286010ada)) (q (w 0x17ec8208f328b63 0x15b4821844d1f7a 0x163c26284311f46 0x15c42d885670aca) (w 0x3bd22b2c5670dc6 0x159e4c289f503ca 0x26d451f8a5517f5 0x27ec4c58a03138e))) (q (q (w 0x3b9e300844c8b63 0x1a6439186c909e5 0x3ef62828bf48d93 0x26fa815cf2d13fd) (w 0x25f2820c999167e 0x16ec20a504383ca 0x41361cd8feea097 0x3e1a827c25d0821)) (q (w 0xf346ab50518dfa 0x276377809ca0a7 0x41564e183811339 0x1a6c3915057a03e) (w 0x1b26364872f0026 0x3baa527ca4f1e21 0x1b4527839b03a2 0x395478e4a4f97ee)))) (q (w 0x1b243058a4f20b3 0x3cc4218812f1f4e 0x1b459a856b002e 0x159423b86e90ae6) (w 0x584262856d0896 0xd93 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,76170185867533629189955737),(5,229254751756307),(6,11806208974138999431207),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,13577312604388932247600),(15,145140366901257),(19,1878054926186618899),(20,4612194984563271229481),(21,37782916652445147639250992),(22,6490680577825688097965428208623653),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(31,136901613830197),(33,210015244001311),(34,1513254010252525640),(35,139101912670389),(37,11275534473),(38,13423018121),(39,13423149193),(47,15089778950057228369924),(48,586854610503392973041473765539),(49,954869236425367636),(50,24093106289),(54,13691617436),(61,14942214005766452543494),(62,1080956278068961333),(63,242661032745497172557686931464),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,131954281685163),(75,210015244476478),(76,864779649745649816),(77,12080996517),(78,75264487757626819504308384),(84,1270064574820999191),(85,11437553313642279329817),(88,126033542186047456325828627),(91,1269911),(97,255037108223340089959562477572),(100,10182981046451145187346),(108,9187564030580252770440),(109,954848893111279762),(110,954862087519248530),(111,954862087519273109),(113,1121528811856863416),(114,117572721930475793989894150),(120,10201784466),(121,10604445847),(122,10604437650),(125,172876403910419723494068121908872589918212),(127,9445818464107210014927),(128,1085495067035615368),(160,11806208975238511067165),(166,64079857652126527008161928),(174,195717969240100),(175,8892402629997261094961),(176,1062977619862528191),(180,14094708658021329158175),(183,64382089111542030467760264),(185,77379480572492335946268831),(186,1144019871287533726),(195,1720444883825385534),(197,1297054836638056472),(207,1080969475564880040),(211,1342104577746755623),(215,126034132481866612198375459),(221,3121467),(228,10773132750418941878306),(233,98967523492005),(234,94569275629730),(235,98967322140834),(236,98967590576290),(239,1612349146650714147),(245,10847144907794660253730),(246,71031550027285117208395922),(249,95668787273890),(250,126455112851618),(251,126455515512999),(252,126455515504802),(266,101716705083529),(283,628949711139081997844359790750),(293,1342104578082299938),(297,76170812948735844625711162),(298,11806407135271382786080),(318,29621708139352918277373974),(336,14094348402491497693278),(342,11215908654132681343016),(343,11216124826914795126824),(344,11216124835161333678124),(345,11216124835161333661736),(355,864788446912544936),(356,1080961229026328744),(357,594281343638898662748470952072),(358,126457663258823),(371,856739739813442738857416294421),(421,74961259993876903796998308),(424,4685981958111276613694),(428,6369414459848786694579663816376346),(431,1121502422705283220),(432,8707723493685574607012),(441,11363460092572981370921),(444,1711436585461309485),(453,1541621604640814286542195166150660),(455,2515206976177037316018260806860804),(459,14130777986338031837225),(461,112162871140533),(464,139101912670395),(469,139101912703165),(474,1135011022429913265),(487,1720444884227678255),(491,628943059833185561376759619642),(500,139650863194298),(501,131957302050973),(505,122608164495519),(513,999913479439114425),(515,869294245764432020),(528,1878046129221296178),(531,126457663250629),(543,11953868503918762827842),(548,112163609419970),(549,116561924366530),(550,116561924391109),(552,25502392397),(553,1441187618846318624),(558,30830375736082308503060484),(562,126457260597442),(563,126457663250626),(564,14228693186),(568,93090424349583742737989661),(570,170428664815647),(571,128106796474565),(597,128656686538946),(604,981897982089142466),(606,130305752391836),(609,9445818464106941358256),(616,1657386792527847503),(625,9445818463006825767088),(638,1153058407294771353),(644,72846562344937562689839280),(647,1121502422638174372),(650,14499523693536048365572),(660,1715923141182242890),(690,1062977620131143877),(691,76775645036653101095714910),(708,1153060608667197621),(724,623994323982580218134927015984),(727,93700237423233158507462728),(728,628944270603787702756181000305),(730,633898146676455129762806235297),(746,1144045709878091934),(753,38388006922708095492071463),(758,1080992568865448047),(761,1085494517682479270),(777,945890766783391141358333550674),(779,96718677547956825762471984),(780,563012079788138537),(781,8855247873136459685929),(784,1630363545428901930),(785,11806407135271785529389),(803,13577366650333440778285),(810,139104127639708),(812,1153060609002741941),(814,138554573168874),(815,210564866211900),(846,1148549311249539162),(851,1144046262788374758),(852,112161730027669),(868,623996741908560433520611729595),(880,237501088940082),(896,208915598417965),(929,1720444882751307807),(933,14351864145614343290884),(934,103366643761215),(935,14499438098204019703812),(936,1769969080590188548),(937,14647012050793696116740),(938,14794586003383372529668),(939,14942159955973048942596),(940,14794631044877875544068),(941,15089787958356128956422),(942,229256563531829),(943,197370860912734),(944,3481897),(945,4611956265194912890916),(946,3547457),(947,69827377897575),(948,213310087823369),(950,3252489),(951,14315015698961427202052),(952,14499483139698522718212),(953,14610163604140780027908),(954,14794640053176776130566),(955,14942204997467551956996),(956,124824616366432827151122451),(957,14351918195407746891782),(958,1582216129875072045039775274549252),(959,14610172612439680614406),(960,170980971003954),(961,1148547110146531482),(962,869297544769216676),(963,130869835760325128897200163),(964,138554371817629),(965,127243058445614023782727747),(966,2367765),(967,3252501),(968,959370087072440473),(969,3186971),(970,3219739),(976,233103042428978),(977,231453774987314),(978,235302065684530),(980,3219749),(981,1541591888941272553707278082113540),(983,3350821),(984,14295203930),(985,3252519),(989,3449129),(990,208915598417979),(991,3547433),(992,3186987),(993,3219755),(995,17614096474918247351157474233877225490),(1002,231454378967090),(1003,3449141),(1005,65969227092849153283767186494712758276),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,195720250826797),(1012,3547447),(1013,3383611),(1014,3416379),(1016,3547451),(1018,1139513522411446309),(1020,7527127368819182772372),(1021,208915598417949),(1025,1148557009375559868),(1026,3383643),(1027,3514711),(1028,3514715),(1029,3416411),(1030,3252549),(1032,210563054059570),(1033,720660062145798165),(1034,486442641329258546),(1035,3219787),(1037,3318091),(1042,3416405),(1043,3449173),(1044,3514709),(1045,3383639),(1047,129758144053359),(1049,229254751731762),(1050,927843789497942074),(1051,873790697559441448),(1053,1035941175671111782),(1054,927837191354384408),(1055,13208364209366475989071),(1057,104466155388989),(1058,628946084140262221769155149892),(1059,3481957),(1061,1396176911138701359),(1063,1139547610761666747),(1064,1711436585461702716),(1067,3383659),(1068,3416427),(1070,3481963),(1074,3187055),(1075,900826588974825544),(1080,1058450378654703779),(1081,1053948976305422442),(1082,227055728476219),(1083,1144020968852832382),(1084,1116999371088609400),(1085,1135013769598091388),(1086,927847088032825408),(1087,954869784503271508),(1088,107605171330657843182632964),(1091,13134644792563941941321),(1092,1603340847884378153),(1095,569510453152200962053253849140),(1096,130857655943341),(1098,208915598319645),(1099,1058466322244468931),(1102,209463542431794),(1104,945863568387721800245870182461),(1105,11806479219254303875113),(1110,5152207462710470429897522471034939),(1111,11363487114170745593876),(1112,227055728476210),(1114,792374714829109685930913316909),(1115,1342130966160039973),(1117,1720444884228071515),(1119,11363487112521276825641),(1120,4464382312605236477972),(1121,1062978720179380399),(1123,9445602264933595545753),(1125,562982392772861988),(1127,77380144857966262831554733),(1129,138551887888469),(1131,1387144423317872681),(1133,1387139475112747028),(1135,484580037162635844347011856612615077806084),(1137,74960485181075215703277716),(1139,2194800032385321308686015562851482927395126465505192361988),(1140,114857398465654704387129469),(1142,1135009369202589759),(1144,11363757331797856657449),(1146,9298240007917838893258),(1147,623994323835348578704047669375),(1148,1032550203062307908918375235622),(1150,126043725959754380594266153),(1152,37782916629923850497703956),(1154,1558297154224300058),(1156,1071986469458288813),(1158,8855509141296394911912),(1160,8855310942778535420013),(1162,119856968712215),(1164,92369177813049),(1166,13209012797536503578694),(1168,210015244501051),(1170,8043739782374401204373),(1172,1720444884026613839),(1174,927840490963058740),(1176,1657393389933281360),(1178,16980467905),(1180,228706942304350),(1182,14228717689),(1184,981897980142665818),(1186,13577312604387119996969),(1188,1657393389933281328),(1190,1720444883556851791),(1192,116559507824680),(1194,131957099831405),(1196,14124589089193633536458116562071633924),(1288,105565196853305),(1289,117111143178393),(1290,828761848581218452),(1291,117111143178387),(1292,1711496514147663997),(1293,544989436484976690),(1294,3121509),(1295,25301065836),(1296,14462598659850004201478),(1297,1582191371073917402547305542893572),(1298,255039224581416696507137130500),(1299,1711436585125814325),(1300,1711436585461358645),(1301,210015244632123),(1302,1148524020402397338),(1303,3383607),(1304,3088695),(1305,544992183921819689),(1306,210470662604424519479910858758),(1307,886454532439454422123831173156),(1308,115708633757849303062952939926953771712516),(1309,1062978719374139562),(1310,115708633757849303062952971453800430747652),(1311,1612350796187099177),(1312,918837140670292132),(1313,1071985916615409820),(1314,16980336812),(1315,18740564065546316900671508),(1316,11437445230550160130089),(1317,1396149973103820825),(1318,3984938122718229372978),(1320,869298094726176922),(1321,3481959),(1322,2941239),(1323,869295893421129864),(1324,3088741),(1325,8892389116999288537254),(1326,3121515),(1327,4612181473215237333045),(1328,1630371791967707210),(1329,103366240927781),(1330,1630365194897940522),(1331,1071985917487964323),(1332,195720318378052),(1333,103366442524829),(1334,8855491124149307170868),(1335,195720318345252),(1336,1603335349118509092),(1337,3383655),(1338,11363757331797856657444),(1339,196819762864207),(1340,116554340130821),(1341,1148550411030495392),(1342,1333096279584350225),(1343,3088681),(1344,195719982514212),(1345,3088753),(1346,544996034964029478),(1347,3383679),(1348,3137913),(1349,4686017992406457630776),(1350,9187325324954648723604),(1351,9187325324954648723613),(1352,31132348864501445294366740),(1353,4464364296557258113044),(1354,572025879535255611),(1355,1153054010657808544),(1356,4058747620859293802546),(1357,24764162104),(1358,1400655222199984169),(1359,22064851788041319558184985),(1360,3416445),(1361,31132865413871204544430121),(1362,544996034964373545),(1363,9445818464107209810096),(1364,1724940787072729136),(1365,77380144655278989221634208),(1366,227057674731582),(1367,1720444884227965007),(1368,207266465431614),(1369,113261375897751),(1370,1603350194404778020),(1371,210015244378174),(1372,28253823032),(1373,3088705),(1374,27649843256),(1375,196828621234246),(1376,25703686209),(1377,69827109437505),(1378,1720444884227596335),(1379,3449209),(1380,2629943),(1381,1720444884228038718),(1382,197370860912702),(1383,139104396091548),(1384,3416421),(1385,572023680512278584),(1386,3416373),(1387,7600842277073078861864),(1388,210015244394575),(1389,160950945671164982053787009060),(1390,113262516822174),(1391,2924841),(1392,1612358493171146790),(1393,196819494158374),(1394,196819964190790),(1395,1612358493171146822),(1396,136905372475561),(1397,14056689230934203318292),(1398,23891599365),(1399,981888085410529426),(1400,572019282264440900),(1401,1720444883556876367),(1402,544992184458739750),(1403,1387139475112755220),(1404,25502392433),(1405,23892639749),(1406,77380144655278989020307616),(1407,959375035143200932),(1408,208915598811196),(1409,1711436585461358651),(1410,1612349146651181129),(1411,1612350796187099209),(1412,1603418372716699653),(1413,2941285),(1414,89464679944441726964629529),(1415,3449175),(1416,210015244501057),(1417,210015244476481),(1418,572025879535296571),(1419,25703719020),(1420,27918278712),(1421,1076430138050854968),(1422,210015244632129),(1423,128651249950725),(1424,14228070405),(1425,9445818463007429755055),(1426,869295893421146248),(1427,869287647083937928),(1428,139104395944129),(1429,25301983357),(1430,3984978655114875707442),(1431,15906717868),(1432,1153060609002741948),(1433,139104395894977),(1434,14228742341),(1435,57491281268285435705404506314727538692),(1436,63473212942080005790860637184259653638),(1437,23958888556),(1438,76171477256715677839196284),(1439,208915598417973),(1440,25502392427),(1441,27985420395),(1442,25301065835),(1443,104466155413658),(1444,117570471166459236979884036),(1445,562985691710398486),(1446,13134523179978826620969),(1447,11363739320698083385380),(1448,1153060609002479789),(1449,1720444883825385537),(1450,1396149973103845398),(1451,93699573124214340496801830),(1452,15385719596536963022916),(1453,9408924974858399916207),(1454,4685968424769855832102),(1455,1396151622572638246),(1456,563010433741979690),(1457,195720251088973),(1458,1612345298024710185),(1459,11437274092114851282966),(1460,11437274092115052609561),(1461,14351940706808008589316),(1462,1603350193397932105),(1463,1612358492768493606),(1464,628944270603877782446518108286),(1465,196271215050812),(1466,1396151622572638230),(1467,1035896640953155644),(1468,1612358492768493638),(1469,486442641329111076),(1470,202317723713553),(1471,70730351788226115544826010),(1472,230905831325756),(1473,544994935116857380),(1474,1720444884228071518),(1475,13577312605488510672937),(1476,572025876515299350),(1477,227055728476213),(1478,11584848046354197815322),(1479,11363464597822077575204),(1480,196819964190755),(1481,1603338096756564009),(1482,11363464596172608708628),(1483,4685968447310783823923),(1484,881506398875245757379910189092),(1485,2535543862396525921737683857981481),(1486,3449191),(1487,3137895),(1488,3137847),(1489,623994323835348578704047464572),(1490,4685896368825085345830),(1491,4058747620859293614121),(1492,1612349146651181097),(1493,1603340847884443689),(1494,14294753301),(1495,1558330689530323026),(1496,1387144423384981540),(1497,1612350796187099206),(1498,1720480623255085150),(1499,27985420401),(1500,25569468472),(1501,68727597400120),(1502,68727597793336),(1503,572025879535640670),(1504,572025879535648862),(1505,25703718972),(1506,3023207),(1507,3137905),(1508,4611956265194912890921),(1509,3121511),(1510,112163139592373),(1511,486442641329258555),(1512,68727597834296),(1513,37783101322572609528234026),(1514,229253677752355),(1515,70730351788226115544768659),(1516,68727597834305),(1517,27649876076),(1518,208915598811243),(1519,206716306726965),(1520,3449189),(1521,208915598368821),(1522,1603343596931948585),(1523,196819964190793),(1524,1720444884026400827),(1525,71335294308875746953150634),(1526,563012083211141200),(1527,3481969),(1528,4685981961958627721264),(1529,77380587588830130597200053),(1530,8781636581767243186374),(1531,15705358435),(1532,77380661380308926557708457),(1533,1396172513696243753),(1534,14020606488585575022717),(1535,2072748),(1536,16980287660),(1537,4685968447310783823910),(1538,210015244238879),(1539,25636626463),(1540,1414200106009714714),(1541,1896075923175522345),(1542,881511234947454604767563907076),(1543,1071985916682657962),(1544,4612194985665668546608),(1545,196819964190758),(1546,1085498367852257482),(1547,8892402627796157341872),(1548,119860995194963),(1549,1080980467190964308),(1550,116558433779735),(1551,563012083210747952),(1552,208919893876849),(1553,905331286368460871),(1554,7416419872882147139734),(1555,1630397080936497259),(1556,14228324473),(1557,89464679908407982143356964),(1558,905329639316201622),(1559,1058450378654703791),(1560,1720444883825385566),(1561,855787295844130979),(1562,1053947874310463552),(1563,116560313409685),(1564,1053958868621434964),(1565,210015244632155),(1566,1153058407294894249),(1567,1751954682080706564),(1568,9445602264933595480221),(1569,1067481766225600674),(1570,1058450378654703789),(1571,132507057873052),(1572,1139541563380416668),(1573,981901275522916436),(1574,15532428756830967447588),(1575,7416419872882147139732),(1576,170428463489049),(1577,71939757236704607144108230),(1578,8560226109437932544153),(1579,1062978720179642575),(1580,9445818463007429746864),(1581,9445818460807802511536),(1582,1071986469458632911),(1583,900826588974825593),(1584,38387564223372722646269993),(1585,71335294313361752313847966),(1586,109411956125732189210689610),(1587,1144042956669296749),(1588,13135225823437870047300),(1589,1058468521871622306),(1590,1085498367852232860),(1591,8892402629444485013660),(1592,131955623403632),(1593,227056064020530),(1594,92369178271801),(1595,959372835851509917),(1596,1071985916682657955),(1597,11806479192865622130736),(1598,1044957722989633672),(1599,8781713157803979694253),(1600,1396149973305196582),(1601,98967321780281),(1602,206720266993785),(1603,864790095776915513),(1604,113261375971486),(1605,12212041833064035303428),(1606,126458065084500),(1607,15385620501941931622450),(1608,4685914399168258334770),(1609,1878054926186668085),(1610,1153060608600137921),(1611,1153060608600088769),(1612,1703910586891928834940339568640004),(1613,1153060608599883932),(1614,15121510078609214046209153087049875460),(1615,210563054059579),(1616,229255355711538),(1617,14462675234789779685392),(1618,206716306628649),(1619,21103076649220553042591711637287256068),(1620,1396185707433099286),(1621,1153058409375342745),(1622,869297544567750809),(1623,208915598319661),(1624,3137857),(1625,15121652085187000624538223610226065412),(1626,1612358492768493609),(1627,1396151622773940262),(1628,96718530190178667869995049),(1629,2089281327771039405301756061679620),(1630,1878054926790713394),(1631,544997684500004920),(1632,126038375449184045097173028),(1633,126038375449184045097173033),(1634,569483248557709473859642834972),(1635,1693459025088544889),(1636,2515296122368746694291070814126084),(1637,4686017981958547030057),(1638,231452701007907),(1639,14647124667723489001476),(1640,881506398395621404264207106084),(1641,11363739317399145783337),(1642,11363685296194319745077),(1643,15532464787827211018276),(1644,1603340845535633449),(1645,15385070979222629425188),(1646,126045163792461872479911940),(1647,23891640325),(1648,15532644931812305838116),(1649,231453775011890),(1650,1071986469458256035),(1651,8855473088856519991360),(1652,1603340846676647972),(1653,970660447901263577446470516742),(1654,10920972421984172711972),(1655,136355146301539),(1656,1333096278779002897),(1657,102266125508775),(1658,8855473082259450224692),(1659,128654940856372),(1660,7890624882221308542129837755727878),(1661,255041340459950029028301619241),(1662,197368914526258),(1663,11363577187812560371741),(1664,90069069184355891866329122),(1665,544968544220520489),(1666,229256563482677),(1667,9150639029325103300719),(1668,77380144848956864553558189),(1669,9150512897751291936888),(1670,869298094323507353),(1671,14499546182396724600850),(1672,89462835193463266739535880),(1673,16980517051),(1674,96718677547953526690521113),(1675,208915598368813),(1676,1603350193733214249),(1677,118479416146543790858043398),(1678,11363446580124026429460),(1679,13171484235866900537385),(1680,594281949503797045160649211972),(1681,1135006073419169829),(1682,10920724722354997215240),(1683,4686036004053637832726),(1684,1720444882952659003),(1685,231454110531634),(1686,229254751805490),(1687,1711436585461309493),(1688,25703719025),(1689,8744810636617775857818),(1690,562985691509071913),(1691,139653412798563),(1692,4464621033075992297528),(1693,563016477834649641),(1694,74962293209729257149620421),(1695,10920972421984172711944),(1696,208915598368797),(1697,628949711139081990147241476222),(1698,229256563531835),(1699,572025878461554747),(1700,170980635459634),(1701,138553162956921),(1702,103366643761309),(1703,231453775061042),(1704,1139542661415174234),(1705,1116998264529788969),(1706,76169411041232688092774554),(1707,1144019870951653439),(1708,231454446207044),(1709,116561118437440),(1710,9445602264933595480223),(1711,544994935116832809),(1712,209464213651524),(1713,9445602264933327044761),(1714,1878059875398467634),(1715,6166585413865649138679527527186440),(1716,13134590733973505613865),(1717,15906349228),(1718,1153043564290711712),(1719,413832544966538669154628069132443368849432),(1720,193140408490507962174721302534),(1721,1720444884228071486),(1722,11437553318590484463654),(1723,36574175502958527894716457),(1724,136901614280841),(1725,14094708658021329158191),(1726,11363487114170745634861),(1727,112162938249370),(1728,2515206977083842388215272709423108),(1729,71939609532131683140452521),(1730,960756323050513440717144195076),(1731,227057674731585),(1732,4169446102448839475241),(1733,869299194237984938),(1734,1148547663123669167),(1735,1062978718233223331),(1736,544994384287301682),(1737,954870333856481429),(1738,108208232855467524713939002),(1739,1630365194897940554),(1740,1616823055907340310),(1741,12175256455500821782597),(1742,1139515171880214698),(1743,77380144857966264442167465),(1744,3615931167705135464473),(1745,8781713157805858996423),(1746,8560325192478562525320),(1747,107605761446326966176481300),(1748,828750302970847368),(1749,572011034853228594),(1750,14056711752231344865312),(1751,68727060840516),(1752,195721459228708),(1753,986391685037899923),(1754,8043681205888739958855),(1755,1396185707835703321),(1756,1711436585125814331),(1757,1720444883556614191),(1758,1720444883556638767),(1759,210015244656687),(1760,4686035991409254113305),(1761,11437526296993122795542),(1762,4612231013360290168885),(1763,1387141674337476628),(1764,70124486750212318741995656),(1765,572017632728326185),(1766,117269973957713831009583108),(1767,206716306726953),(1768,103366442524709),(1769,14021128878653820608619),(1770,1720444882952658975),(1771,41377110003993685734520841469271875736),(1772,572025879535271996),(1773,1720571878760570927),(1774,195720317820963),(1775,1396146674367512598),(1776,6491123774564741343056225133461536),(1777,7859218298442515480729),(1778,1071986469458370723),(1779,94569476980901),(1780,1396185707835727910),(1781,1711436585125765173),(1782,959366237774971033),(1783,1387177409069359140),(1784,1396185707433099302),(1785,1396148323836280854),(1786,131405465313438),(1787,72845197051658138817970329),(1788,70125113957525223174865049),(1789,8560244123836442230920),(1790,70126183994798782717378696),(1791,1135020367473262716),(1792,138548666662997),(1793,4169446102448839639090),(1794,195720318345284),(1795,881485852006824780469298503732),(1796,102265051635863),(1797,1080966173539803194),(1798,8191340768108593004690),(1799,837768498012176421),(1800,563009333626552370),(1801,563009333626576946),(1802,12483723315),(1803,563009333626552379),(1804,9187564030580252786884),(1805,495455339551563849),(1806,1121528812595126465),(1807,109963243069492),(1808,562167573919715776909369585446283225726982),(1809,4686036004055584088123),(1810,586854611093760847591421329563),(1811,14094852773211150008351),(1812,1004412131129745566),(1813,38387453497865138430525490),(1814,38387453497865138430500914),(1815,70126220762172394527023240),(1816,4686036005156035239995),(1817,13356212885382383886434),(1818,8486312991666698330164),(1819,864788446912536744),(1820,5192893617573557357036902855041192),(1821,8855247873140889280564),(1822,572025879401316417),(1823,873787398823288983),(1824,1396185707432951830),(1825,9187383865151929393300),(1826,116560312737844),(1827,77380587593335932133900481),(1828,810731503931269172),(1829,77380144655277889710039200),(1830,9408767325230800994356),(1831,7674750867053080813721),(1832,77380144848943669944123561),(1833,563016478237351992),(1834,1148539964730384537),(1835,10810089283462109380612),(1836,109963243364404),(1837,8892402629997260972201),(1838,8634112153374935605300),(1839,8080592741425252483229),(1840,129207314768044),(1841,7637866384454172639403),(1842,119860459299015),(1843,1139547610694770881),(1844,1720444884026638401),(1845,210563859537958),(1846,4685968447312394436646),(1847,1745068),(1848,1135012671898730661),(1849,68727597441083),(1850,1144046259633258559),(1851,230480087868534217630857880840609300917074402677407748),(1852,1067456477927940244),(1853,9445872488607349317780),(1854,103915929772194),(1855,4464553463685533098037),(1856,14698586284),(1857,14094456525172545388606),(1858,93091309752765234681323556),(1859,107605761603952953134563373),(1860,2210970833029067331860461986643972),(1861,139102516650171),(1862,1153060609002741947),(1863,1148557009375371451),(1864,112163139592379),(1865,65893504672012992762839186),(1866,4464594007628192350258),(1867,7674750867053080805528),(1868,7646782895129759473395760938139652),(1869,1121499673456353443),(1870,132507057873109),(1871,572015983461122086),(1872,572017632728563750),(1873,1076430136842895398),(1874,105563317805113),(1875,230905830973493),(1876,623994323982931536294291259556),(1877,7527140877968797434009),(1878,918840438735315105),(1879,77380439852725414145786025),(1880,76473745636633229967982779),(1881,1067457577909444781),(1882,869295893421146260),(1883,72846562344937562890952873),(1884,465521072037501322492722258073),(1885,1080961229026295973),(1886,37783101322573157069455401),(1887,9408924972110560370878),(1888,633898146676441610717519790248),(1889,1144027566728003710),(1890,9445818463005819003055),(1891,96718677547956825762471968),(1892,14056698240332883968026),(1893,37782916638932699019886618),(1894,1697919189106729001),(1895,6936804533563641110676),(1896,9335011869184880877721),(1897,108314848895157),(1898,72846303896839356083912840),(1899,13208350698567593484326),(1900,1085489569947197593),(1901,508965587268436018),(1902,72846562340426815028764842),(1903,130857655967946),(1904,421967250374600801396880577554948905107460),(1905,986391134141128853),(1906,14094393464882962882654),(1907,9187564044324886380741),(1908,76473450493255290950525101),(1909,64080005230591513344573586),(1910,76776087758510867172016166),(1911,139648178307145),(1912,139651399745662),(1913,1080990367828803655),(1914,76775645036653097337471014),(1915,1121499673456353444),(1916,4612231012812748922921),(1917,959372836119945369),(1918,107603032057855374236033092),(1919,127248076626593098325008452),(1920,116560715472954),(1921,131955623329875),(1922,1612349146919657510),(1923,8486285993711320203427),(1924,102265185853589),(1925,8855274894738653503546),(1926,116561118437433),(1927,139652204839033),(1928,9298276037814301687876),(1929,5152356033651507408378877432889470),(1930,76775940211569983816630440),(1931,129758144225455),(1932,9298023806541174374463),(1933,206721072169081),(1934,16644735128),(1935,138554573144173),(1936,76170960747878314228572284),(1937,139651399532665),(1938,869295893756715144),(1939,136352864862328),(1940,138551887888505),(1941,1135019818925662394),(1942,128657088520298),(1943,138552693194873),(1944,128107333427397),(1945,1144052859521712196),(1946,1053958874460004458),(1947,9372081032906099441784),(1948,1607853793696292923),(1949,5152326321277028174809654185230462),(1950,594281949503887127052358582324),(1951,139654620758101),(1952,139651869827258),(1953,628949711139100025437411065924),(1954,1116998272784212021),(1955,72543150109230114912059504),(1956,584364524697841972512619298978),(1957,846776247090618516),(1958,9298212981914779746415),(1959,1144013269855313977),(1960,14093884488297558556734),(1961,932350688801276062),(1962,115461049885357058189426750),(1963,108207716346633461786214464),(1964,102264782921786),(1965,116558433779785),(1966,116561655562324),(1967,9372026982006338330733),(1968,572015983460950078),(1969,139651399532629),(1970,918840439003709588),(1971,76776087785508279439130748),(1972,139652205445246),(1973,954869784503271545),(1974,4612172441275964235802),(1975,594281949503887127052358582399),(1976,115461271246285942704291899),(1977,1616862092395864126),(1978,13423018105),(1979,76775977100566077822804142),(1980,25233924161),(1981,139648178307193),(1982,628946083992463071605991383098),(1983,948334612726138632928106618992),(1984,918837140468826260),(1985,105015843971218),(1986,918840439205175444),(1987,138555109834876),(1988,1053958869426839661),(1989,8670969634170376544442),(1990,4169446102448839548969),(1991,864790092890742843),(1992,9298276037814033252420),(1993,102264782405655),(1994,12148048029),(1995,115461787773155301506318398),(1996,14020606488584769216564),(1997,76775644937549720843518073),(1998,14698512556),(1999,14020642490993509113976),(2000,5152326321881675633140641840980141),(2001,14698455234),(2002,139654621462654),(2003,1062978718233223341),(2004,7121258451955640090760),(2005,58035080926043300332159070),(2006,544996034964029481),(2007,1062978718233108643),(2008,864793391559860282),(2009,8855301916336417726528),(2010,9298240003516906070080),(2011,846777897163530409),(2012,1607853793696243765),(2013,228706942173243),(2014,8892402620649734488262),(2015,98966248038452),(2016,954868679756472379),(2017,106663500767381),(2018,229254751731771),(2019,1080969471201894459),(2020,1612345298024734761),(2021,9445881516151193452734),(2022,131954818351216),(2023,945862964404499410738574770270),(2024,2676410689096478962145628034299633500889088156),(2025,14094393464880010092638),(2026,139652204838995),(2027,940909390341817856168337170491),(2028,8855274923878597517424),(2029,918840439003750564),(2030,13577366650333441122352),(2031,633898146491870578942523408544),(2032,197370860912699),(2033,720660063086247993),(2034,209471193546873),(2035,1711473424000778365),(2036,1693470019399131201),(2037,116560715784250),(2038,14093884491596093202491),(2039,75263454537274165730443410),(2040,93095774477390448622878779),(2041,108205502440041064025571380),(2042,1121524412467937428),(2043,594280738733194927973369077810),(2044,197370726719595),(2045,943387085359117455101948584046),(2046,231454446280772),(2047,1121524412468011156),(2048,572019281995767849),(2049,76171182108810497278075004),(2050,76776087785532469634416786),(2051,76775645045663053291045066),(2052,5111781307900025429691104012099678),(2053,126457259958374),(2054,126458065264742),(2055,4259929638372363518329334689455885696635027460),(2056,959372836052836505),(2057,1058450378587398298),(2058,1035933475935141951),(2059,628946081704823578549480472629),(2060,842268249215500451),(2061,4685981960860928294960),(2062,1053947874444656703),(2063,76171477274750962639601724),(2064,855787295844196525),(2065,105564391546937),(2066,1116998269227958335),(2067,8707732500335073534116),(2068,954862088324022309),(2069,136355147055210),(2070,1053944575775580218),(2071,138554169589859),(2072,918840439607877802),(2073,109961364021320),(2074,13423018069),(2075,77380144655278989490118816),(2076,77378373754336014912389295),(2077,76775644847445289011568703),(2078,77380439803184168775884975),(2079,131955623657584),(2080,14020579443897260810346),(2081,954855486892179495),(2082,1121502422705283236),(2083,911200037439340121213755031617),(2084,1004423127118627003),(2085,9445674324177035165872),(2086,616558220159672806966648078482),(2087,77378373754336014710972587),(2088,1711506413510623292),(2089,1144019870951137339),(2090,9150449850652828827709),(2091,5111781309110353309970863294971972),(2092,9408956492359478673601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1c3768fe31e39 0x3fac6ad87bd1132 0x1cbc3998f871f22 0x3824099816d0b7e) (w 0x15ac2b986e90d92 0x3cc459a85650862 0x112c00b844d08fa 0x16a2364c56d098a)) (q (w 0x179c0ed829d053e 0x2d642f68d21109a 0x1a9c78f8bf71e66 0x1d1481e8fd08b53) (w 0x13cc00982350b52 0x4bc0368fa70d4e 0x584218856b0ae6 0x3cc459a84770aca))) (q (q (w 0x1b243038ee70896 0x11de2b684c5089a 0x3c842f68ffb1431 0x401c2df87451e66) (w 0x15cc099808902da 0x2cd42b284310ad6 0x3b9c22580171e62 0x131422686c90c0e)) (q (w 0x1b2437184770ada 0x261c5c9899c88ef 0x15c423b44f393ee 0x1be47fe889888ef) (w 0x1b47d3902b1e3e 0x11342fb8f870ae6 0x131423b8431166a 0x3ea478e45a98ada)))) (q (q (q (w 0x16fc78887491f36 0x113423e85f70bfe 0x5b42b684311e62 0x52c70480170266) (w 0x11f6262842b0ad6 0x1d2420783371e39 0x11342ff85bf1e2a 0x98412e856d1e62)) (q (w 0x5b423e8a3b1a7a 0x15ac0a5813300da 0x16a47d180170856 0x11dc2b284c502c2) (w 0x4bc2b541618ae2 0x1b9c0b0447d8026 0x58623b86e508ee 0x280223bc26b076d))) (q (q (w 0x3a9c4fc45659d4e 0x1c3c72e8565030e 0x1d4c3e245659eaa 0x2b1c54385648b53) (w 0x4a2b2ccc71106 0x1f2c15846c98942 0x1a3c31347498ef6 0x15bc7ce4a4f894a)) (q (w 0x2e4e78b8c2e96b3 0x44009800f18bd 0x317e0078d0a985f 0x4062685c3371d55) (w 0x2d62619c3931866 0x38260988d3d968e 0x401a755cb170e1d 0x129c217862709de))))) (q (q (q (q (w 0xb3c52a8d749dcf 0x1b5278ac1e5196a 0x11544ea4f218d32 0x1a6c15e829c9e67) (w 0x26447e489749eab 0x40945064f87859e 0x3e761c98eb29f37 0x40527d4c5ed0e1d)) (q (w 0x1c443868e750cde 0x3f8e256806c9fa3 0xd52688c1e31a21 0x20ba7fdc37705a2) (w 0x229c1aa870f044e 0xc544c950258fde 0x416e18a8990a057 0x15aa812c6312049))) (q (q (w 0x172c2f2505d8296 0x3af61b88ebca0bf 0x41864d38be91371 0x418e197833112b5) (w 0x2a848208b45198d 0x1882832ccc7110a 0x205c20d81a7092a 0x328c2ed863b0f86)) (q (w 0x1f9c6af84db034f 0x2de4691834f078e 0x40247a6899f16de 0x280478c89c51312) (w 0x294c832895313f2 0x22144458ad110b2 0x2fdc2ac8565198e 0x15960e28db08837)))) (q (q (q (w 0x163c310c50d1db1 0x2d0c452870d1e3a 0x3be44cb50098cf2 0x3cb45fb90091302) (w 0x10fe407843e9df3 0x106c307856d1df1 0x267c1948fac8837 0x106c4fc89891e9a)) (q (w 0x357c0e281a68837 0xa0c26d8a7d079a 0xf144bc41a78fce 0x32d44ba41a7834e) (w 0x321c5fb8559034e 0x1d84442885915a2 0x61c33c8fab16f2 0x294c5b78883150e))) (q (q (w 0x106c5948cc71116 0x5b40a28098834f 0x69c2bb900c828b 0x1454013416d8836) (w 0x136c0b58ca31976 0x2a1c4428ad30e1e 0x77c2f285e71106 0xca4376888b14a6)) (q (w 0x222c5298761146e 0x221456885db086e 0x9e0e283290dda 0x1ddc021837f07f1) (w 0x193442f88610ef6 0xb5447341a78c46 0x217c32680591d0e 0x69a28ac3290ef6)))))) (q (q (q (q (q (w 0x9c34185150792 0x1d944418a8715aa 0x294c3b08a37111a 0x10dc6af84b71116) (w 0x1bb44428ad10bb6 0xbb2013c1c50652 0x1ddc0638d1d1692 0xca4326885f10c2)) (q (w 0x69c1248a44834f 0x15dc25b89dd086e 0x22145688ad50bb6 0x357c0e283290dda) (w 0x243c46a89991306 0x106c37b816d128e 0x2a5a0b6cbf70d62 0x19e47d641a7833a))) (q (q (w 0x2b445508dd28837 0x203e29b8b788a2b 0x217e5508b411a95 0x217c407c84d101d) (w 0x10c45098f2e90bf 0x2f846d885db12e2 0x1c3474f88a703fe 0x203a430c3330cf2)) (q (w 0x217c430480f8a2a 0x15b44dc485f97ee 0xcbc42f8b290a8e 0xc34407441b8836) (w 0x203e4c48b450dda 0x2a1c5f48d1312ed 0x3fa242fc6791106 0x25e442f88618aee)))) (q (q (q (w 0x25e2407c80f1652 0x2efc4c48b2910c2 0x203c38688a7158e 0x5b60b686790836) (w 0x403220dc4d71b35 0x5b60b6880f8ada 0x217e21e86490bad 0x3ea430c6231111)) (q (w 0x97c6f340fb8ff6 0x28de2b68f2c91cf 0x194c5ac416d82da 0x1d1c4678b589693) (w 0xcc2f44bbf9372 0x2a842284ca3806a 0x294c3858ba89a3b 0x1fea6d8c5c11116))) (q (q (w 0x2efc6e9c8851542 0x28843b88137188e 0x294c651850d0b3a 0x199c55b893b1116) (w 0x36c44418a870e1e 0x2b4468c8aed0b82 0x2a1c4458a531bb6 0x2efe4428d1d1106)) (q (w 0x36c61b1823d16b1 0x233a6f3c23d00d9 0x14343a38b590ca6 0x3a7e0f282089d0f) (w 0x2efa77cc093011e 0x2b444304bbf8a8e 0x21864468765110a 0x8f40ea86a905f1))))) (q (q (q (q (w 0xe6c1b1887106ca 0x304a78cc3b91e32 0x3cba0f1c1e30d0a 0x2efe307816d177e) (w 0x1a3c34881951079 0x1d1c7438ed90b7e 0x1bb41998d5b0a1a 0x5b43078bbf1b9e)) (q (w 0x8125dfc9510b1e 0x33b438782790506 0x15c45df900c8507 0x2a8468e80fa977f) (w 0x3c64013899e81f7 0x2bcc38880fb004f 0x2bb44418a870c22 0x1704651888515a2))) (q (q (w 0xfc44458a5303c6 0x3ee376856f0d62 0x3ec68c802710c1 0x2bb42b786110d62) (w 0x294c651888515a2 0xfc42e086ed1116 0x4c451d887e804f 0x1b46728b47047a)) (q (w 0x28843b88137188e 0x1c4433383b90792 0x347468c8ad315e6 0x15bc01389e3134e) (w 0x328c4428ad115da 0x222c52981e30b82 0x1bb44418a871a52 0xd8c0948de6804f)))) (q (q (q (w 0x21861cd80fb86ca 0x151c4dc8b1b1d0d 0x183c5df8ef9004e 0x1bb4445876102da) (w 0x5b62a3893a804f 0x2d6258dcbcd0825 0x67420c8bbf8586 0x264c4b28747179a)) (q (w 0xca419985471372 0x15bc013830d065e 0x133c2f2402792a2 0x2b5e0078ad699cb) (w 0x9e8068571004d 0x3ea78cc23d0c51 0x24c1fd4fab8772 0xb7c06150098122))) (q (q (w 0x9e2b68026a0cb 0x363a833ce9101f5 0x36cc1b488790ad2 0xe6c5ac823d1476) (w 0x30c21b878aa0d3 0xb7c16e84990e9e 0x144451088b1102e 0x1a145f0885f0b3a)) (q (w 0x2c5444c889309be 0x245c46e85590dfa 0xdc430885c1129e 0x287438042df9362) (w 0x41a416f44999a32 0x192459d885e85bf 0x282c16f89e08f17 0x15bc83442df8ade))))))) (q (q (q (q (q (q (w 0x2c546a389b0962b 0xb7e50589c305be 0x3a1c3338fe11751 0x183c16f8b151362) (w 0x9c4fb85c1130e 0x1a0c22d85e485bf 0xb7e2b682de962b 0x39da7f0c7d71d4d)) (q (w 0x78c21b82d5018e 0x2e7466b87a305e2 0x7142e08ea70fae 0x217c50e90509cef) (w 0x16742888e77143b 0x270c82a8d530b36 0x17044a7891711ba 0x39de4f0899d1416))) (q (q (w 0x1a4462f81950b7d 0x39dc3a38e870d1e 0x39de2c789870a1a 0xbc421b82d51471) (w 0x1f5c66b8ccd0f46 0x144450e85c11d4e 0x17044a7891711ba 0x354c24c89e11416)) (q (w 0x282c4fb89c320aa 0x9c4c3899d038a 0x3a447d58710943b 0x22544ac4a398ade) (w 0x1e8c55084f305aa 0x229c4528be1199a 0x17044a7891711ba 0x26c2279c99d13ee)))) (q (q (q (w 0x25663888a39079a 0x2f8468c885f09e5 0x261c2888959114e 0x28744f08a0b0b82) (w 0x183c01389f71cee 0x213216fc56d05be 0x261c4ff8cb51686 0x3ee45d544f393ee)) (q (w 0x13ce2798a0a90bf 0xbb216fc02705be 0x15c416f49598a56 0x9c2798b4905bf) (w 0x9c32d8a44804f 0x744138402785be 0xb7e1cc82c1047a 0x363a279ce5f00d9))) (q (q (w 0x181449e4a1d893e 0x2242666c0271473 0x67420c4cd7894e 0x15b46664d538682) (w 0x397e1cc8fb6999b 0x274a16fc65305bd 0x9c3028e778a8a 0x2782013cccd13c2)) (q (w 0x15b40134ccd9cee 0x7e400a80da804f 0x33444194e8785f6 0x31fa668cad115aa) (w 0xc0a63fcc470d22 0x1a442da4fab8fc2 0x98452145b5857a 0x414616888b09f73))))) (q (q (q (q (w 0x2132834c29306c9 0x7141888cb519a2 0x5ca835c2cf0b82 0x194450e417382fe) (w 0x3e962b68fa4943b 0x3e92836c56d1e1d 0x29c0644027804e 0x277c3b389e2814f)) (q (w 0x3bac77182f8a0df 0x41c62a38f369dc7 0x26ca839c02720de 0x3fb650389c51fda) (w 0x9c79b90732019 0x90c0db50738ada 0x41de18a8b54a0eb 0x3b4e5098ed31df5))) (q (q (w 0x41cc836507993be 0x313a013c0271e6e 0x41ce19d80d10332 0x1aca013c571004d) (w 0x29cc43685e51846 0x19bc537884115a2 0x2c744d14c238b82 0x151c4c9507b9456)) (q (w 0x41f45ef8d5aa0fb 0x9ac133821aa0ff 0x42062be86548437 0x24e2841c1310109) (w 0x229c38949399926 0xa440da81f8a10b 0x15ec1d08706836b 0x421e11e8db28523)))) (q (q (q (w 0x2772724ce491325 0x175a844c96b0aaa 0x28d62e08a6f146a 0x366c845c81b0fa1) (w 0x56e0ad818aa11b 0x19cc60982770d69 0x24f213bca5317de 0x2d6412e86d50a1a)) (q (w 0x2d24397868d0c52 0x16ac391508f804e 0xf7c7aa509187c2 0x423e2b6908e9eab) (w 0x1bea849c72f004d 0x31e404150959f1e 0xd0420b509787c6 0x426e2b6893ca133))) (q (q (w 0x22645638fe91ab5 0x426c3028b3d1432 0x1c8a50cd08f0ada 0x224045869907ce) (w 0x264428890509fd3 0x15c450c509d9392 0x26643ae89be9433 0xbfc458509f9402)) (q (w 0xb3c47e42ff8bd2 0x2d044fc899f1312 0x294c4428c871542 0x331c4418a2f1116) (w 0x196c1cf8802990f 0x428e01390a1948a 0x22148518c87213d 0x423c84d8605198e)))))) (q (q (q (q (q (w 0x3b40614a199432 0x29165a88a44990f 0x423e2b6908f1e59 0x2d0251cc56d1471) (w 0x15b451c8f2f1fca 0x423c8498a19148a 0x79416b88f89433 0x222c5298885063e)) (q (w 0x416247cc883145e 0x16842b6893d0a1a 0x261a50cc0271432 0x179c4e981e50c0a) (w 0x28e63918667160a 0x3f963d188990f79 0x2d0c4ff508f85ae 0x1c8c51c868d109a))) (q (q (w 0x2784288908e9473 0x27dc2e089c30ada 0x423e50c8a0b1362 0x28e2527cc47149d) (w 0x424e2d08a398b82 0x38444ff863118b9 0x282c3d188991682 0xf7c62f82d70d32)) (q (w 0x144484989b107c2 0x423c398856d13c2 0x27dc2e080271416 0x293a62ec5711432) (w 0xc22527c4a520ba 0xc5c0f285e90a76 0x1f8c5ce8605130e 0x2d042a2889913a6)))) (q (q (q (w 0x293c4ff89f70b82 0xf9462f856d13c2 0x317450583b907c6 0x293e50c89c3004e) (w 0x27dc527872f1471 0x293e50c80271416 0x293c39883dd1471 0x282c62e89f7004e)) (q (w 0x428401385a11432 0x2d5a50cc02718ba 0x20251cc9db2086 0x2d92527c3e51c12) (w 0x11545a0cbfb14aa 0x1a6c1ef872296af 0x41765fd89f698bb 0x21d2847c54913c5))) (q (q (w 0x21d64d989e30a22 0x103a727ce4f1e39 0x127c76f5093857e 0x426e7818fc49dbf) (w 0xbea7c2c3351f09 0x244284fc335039a 0x3592488c00f0022 0x422c15650a19c2a)) (q (w 0x18fc1b889c0a117 0x428e37c86fd1c16 0x432852c8851542 0x36a4853c17102f6) (w 0x290c13083b2a153 0x42ae0e88b588767 0x284483983b305e6 0x42943768f1b061a))))) (q (q (q (q (w 0x1ccc50c86090c16 0x3de443e43b3804e 0x42be7bc8d5aa15b 0xece01387170765) (w 0x42bc4428aa117f9 0x1ccc2b68a190766 0x23d21d9cd4b004e 0x41641f34bfd894a)) (q (w 0x15b4044808b0a02 0xecc3918a190c12 0x244437c43e7804e 0x429484883df0026) (w 0xbca488c8851542 0x1b483f81d10436 0x429c0cc819d15ba 0xc342b780492152))) (q (q (w 0xf9c48886ed1e3a 0xecc2b6860b0e46 0xf9e0138a190c12 0x13bc32e81611c9d) (w 0x24462b686a309ca 0x21fc16b851118e5 0x20ec0098011001e 0xa6c1f08add906a)) (q (w 0x393e78f86f898e7 0x6545ac82bf11d1 0x31cc72786a515ba 0x22144418aa1214a) (w 0x74475448e98ada 0x1a9414a828f0436 0x66483f90ad00da 0xc346fa8da9033a)))) (q (q (q (w 0x2f2c609421b8dda 0x6dc1b681db0dfa 0x3740e5823b1dd6 0x11e405988970072) (w 0x43c086806708f6 0x64c3558b590b7e 0x15bc024821b010e 0x1bb48068f1d061a)) (q (w 0xf9c333891111d2 0x18241d9856d0c16 0x15b479780271432 0x2ce25288908073) (w 0x269210dc5c918c9 0x21c35543b38a96 0x10bc04243e78112 0x265a23dc4ef09d6))) (q (q (w 0x1cac64a46ab8b82 0x9d40ac87c691d3 0xe23e3c3f707f2 0x52403640398ae2) (w 0x4cc2b5414984d6 0x128604480170942 0xab2488c0891ea5 0x13341158adda11a)) (q (w 0x27045fd89849797 0x307a639c9f518cb 0x278264ac2a50ce6 0x2674168856d19c6) (w 0x18fc37c88990b82 0x282c4fb8a19140a 0x107c05785a89c9f 0xd543d181a5116e)))))))) (q (q (q (q (q (q (q (w 0x237416b83bb06ae 0xdc464a80af922e 0x26c430885c11386 0x27dc5028be1156a) (w 0x2f341794ea99416 0x393c75483351dbe 0x2f843f58ab50372 0x1be47c888991126)) (q (w 0x18fc4d8860b13ee 0xe450c8a051416 0x36e41dd8ec89c9f 0x317a754c2d706e2) (w 0x393a764c3df07c2 0x1fbc1ab4e4f8ae2 0x44c16a8eca9dbf 0x1d6c00381c9077a))) (q (q (w 0x366c40e87af00be 0x86c259841d099a 0x21741168ab50d66 0x32541548be117de) (w 0x226444d901f17a6 0x282c6dc8371183e 0x17044a7891711ba 0x27fc31989f70cd2)) (q (w 0x393c4e181138ae2 0x28144d8860b03f6 0x2f4e01c85591432 0x86c53282511795) (w 0x226c5f0885d156a 0x3c445ee84b31132 0x18cc35a86b31416 0x21b450289ff0cd2)))) (q (q (q (w 0x26c40fd85591686 0x2f2e50583f113fe 0x393c5e9857113ee 0x2f4e01c8a190c16) (w 0x1fac55a80af0bad 0x22644498c9517c2 0x282c31f8db906e2 0x170450c89b1140a)) (q (w 0xe430889c313ee 0x7ec4e181130ae2 0x286450289b10c16 0x30a057c5590072) (w 0x384413b85e50a3a 0x27dc2e0894f11ba 0x1be444c8b9d1136 0x55c16881bf0c7e))) (q (q (w 0x27dc44c8be1156a 0x2864502863f0df2 0x6e42ba8fda8227 0x1be444c8be1156a) (w 0x27dc50c8a050c7e 0x179416e9064983f 0x307c4f08ce304ee 0x226c5ce8113133a)) (q (w 0x253c46e86f91132 0x199c4fb85c10c16 0x1a9462f8157015e 0x26c45e980270d46) (w 0x28645028a0b0c7e 0x2bc01388e90072 0x86c1288adc8227 0x9dc21e8a6f0d6a))))) (q (q (q (q (w 0x2104435885b08b6 0x1e8c70187a1102a 0x278416b85111162 0x182c0fd85590aee) (w 0x2f4c33389f70b82 0x18cc4d880af07e2 0x2864502811313fe 0x2bc0898bcb0072)) (q (w 0xe44fb8a190c16 0x39c18e83068073 0x44e67e8b64815f 0x4242435c3111339) (w 0x2d5c4be48e987ce 0x16fa56ec9b91392 0x151443f4bcb82e2 0x44007801310ce))) (q (q (w 0x26245ab89c497a7 0xe25abc9b313aa 0x19e44f24c1f8dc6 0x19e44eb4cfd93ba) (w 0x39744d04e03939e 0x3e5c21d8c689c9f 0x294c56888a90e1e 0x2c165fb8b05109a)) (q (w 0x269a634c5451399 0x18e442f4ecb879a 0x269c4ee897d1326 0x3bf621d8efc9dd7) (w 0x279467e86391c61 0x278c4dc89a713ba 0x3d4e2a289a49e23 0x5ec2094f91934e)))) (q (q (q (w 0x3e5e0ce810d1b52 0x39027adc5451eb5 0x144416b81e51a92 0x258c4bd89c901ce) (w 0xce45e68f971eb6 0x3f6e2e08741009e 0x407e458884114e1 0x16fc6d4817b1fbd)) (q (w 0x13c1a2819d021a 0x3f7e3a086010c06 0x264c8148a9f12c9 0x3d6a54fc97d2086) (w 0x224c5f14f5b9fbe 0x3f6c7ad909d1322 0xe4300856f0c06 0xe43008f910b82))) (q (q (w 0x17042a28adc9eb7 0x14447e287e0a0b3 0x170482c89c90b5e 0xe430186011eb6) (w 0x3d6e01c86011f22 0x25f44c98d351371 0x41662a6895a9a6b 0xc22660ccc11099)) (q (w 0x15b47ad50659742 0x35419f816e9eb7 0x348c168901e82df 0x3f6c5ab501f933e) (w 0x180c2b78511203e 0x170430089d51366 0x15b47ad89e30072 0x2d5c3008f6896af)))))) (q (q (q (q (q (w 0x2d5e2b680390dc6 0x3d6e40a87a32049 0x3f6e4e6854513b5 0x2d5e01c8b570c02) (w 0x26ac4de8fe11fe1 0x15b45ab4fe1932e 0x407e2a289d096af 0x426c4e087e117f5)) (q (w 0x3ce4443508d930a 0x12940ca800e910f 0x104420c90050536 0x99451d86290c5a) (w 0xbcc0e7825f04da 0xce42b78b59179a 0x1d9c8464f398e8a 0x42b62e08d43213b))) (q (q (w 0x42b4858cf0b1369 0x42ce01c8b571e72 0x2ea25f6c63f17d9 0x42ca85acb87178a) (w 0x277a859c0390dc6 0x10ec5e750b7a03e 0x1d9c4f28fd513ae 0x181c2e090b70c7e)) (q (w 0x2d5c85880392166 0x275c44389c6979f 0x221e31f876713ca 0x2f3e01c86e3179d) (w 0x36c784801716fd 0x10647a0819d032a 0x3ffc17982650822 0x15bc5ac8bcd00ce)))) (q (q (q (w 0x3c4a5bfc7450672 0x2fdc01c8b7f213a 0x3c265ab90b1179e 0x27944eb843b1e85) (w 0x274421d88449e27 0x181c789876720de 0x2f3c5ab80391e12 0x3ce48014bcf983e)) (q (w 0x3c265ab8a0f0072 0x26247848f8d1401 0xe42a289d50c0e 0x14445ab8a071366) (w 0xe45e789e30dc6 0x99413382f8979f 0x279421d89d69e13 0x3d1e0088f469e87))) (q (q (w 0x3e362f686691405 0xb325e7c56d179d 0x1042250c8970942 0xa2c14c82971486) (w 0x427611d81b703ee 0x18b47a08261209d 0xa6c1f75007a00e 0x401c134826f0822)) (q (w 0x4b62b588f5025a 0x18a40ca82610831 0x18347bb890d046e 0x16ec74b490d8e8a) (w 0x3c5c20b4e97833a 0xad63a2890d056a 0xad4134826f0831 0x4b425284671d2e))))) (q (q (q (q (w 0x2d645ab860d200a 0xad601c87450ade 0x3b9c134826f0821 0x1d1484e82b51f16) (w 0x15cc5ac803916ae 0x3f643b38ba2856b 0xa6c7bb490d9a86 0x18a47d7841109d6)) (q (w 0x26c136826504d6 0x24343a282b503ae 0x18345e7803916b2 0x348c61142b596ae) (w 0x1bcc15a490d941e 0x15244b942b58072 0x4ca611c9e51747 0x217a099cf831aba))) (q (q (w 0x1324332485f8c7e 0x3a5e84789709abb 0x1e8c7818acb1fa9 0x2f845438e0705a2) (w 0x42c47f388991126 0x381e46989e29597 0x401c099c26f0265 0x15bc5ac856b025a)) (q (w 0x72c0f6412d8ae6 0x3cc06f80b9200a 0x2740ca819d046e 0xafc09684a50ad2) (w 0x181c5ac8b570e8a 0x282205cc5730072 0x224c5438a2b110e 0x37e70390b11fce)))) (q (q (q (w 0x3ce503866f141d 0x42c44438e751595 0x37e06f85c101e6 0x2e2096c29703f1) (w 0x181c06f85730942 0xad45ab8bcf0072 0xad430380df0686 0x2e65e78b570072)) (q (w 0x2f3c5ab8f6f1e75 0x3c0c3b38fd481bf 0x381c5fb8e1103db 0x3c7c70a80df0c0e) (w 0x2f3c5ab80390172 0x37e7ec8a088173 0x3d9c85887671159 0x18644d040df81be))) (q (q (w 0x205214bc8f71316 0x27944eb8fd50876 0x42dc2e087670c7e 0x2f3c5ab8e071c2a) (w 0x1c542ce877a856b 0x33fc6b48ca70ede 0x1f7442081e3162a 0x1b84458884d114a)) (q (w 0xb442e085111926 0x26245078d2301e6 0x246c4a98a0713c6 0x4ca250c9b311c2) (w 0x58400b856b04d2 0x19c05c8469166a 0x2f3c06f874516b2 0x42c205cc03916ae))))))) (q (q (q (q (q (q (w 0x181c15a4133852e 0xe437180390172 0x3fdc4d040b98ada 0x53214bce15131a) (w 0x31a20a6cab3001e 0xa44de42b58c0e 0x27d431f89811e72 0x2d5c4d582b513f2)) (q (w 0xa605c89db0072 0x260475e8b7f1379 0xa44f985ed0c6a 0x2d5c4fa89fb13f2) (w 0x186601c80b91356 0x181c4e6843b1b5d 0xa44ed8bf70c32 0x2e45ab89f513f2))) (q (q (w 0xad403e40298072 0x2e44d58b570072 0xa44cb80b913f6 0x15b460f80b913b6) (w 0xe639a8a448053 0x2e64bb90011345 0x2e1a15ac63318c1 0xce45f946198c66)) (q (w 0xe601c88ad8e72 0x263a014c5710051 0x2662522c975170e 0x2a746324acb8c66) (w 0x26bc4fa899b1382 0x387c4c94b57930a 0x29ae1d28a6a96ff 0x1bd25e7c4c10db1)))) (q (q (q (w 0x13245e74c1f8052 0x269c2e08adc979f 0x2d40a380da95bb 0xbdc795814898c3) (w 0x22920a4cc6105ea 0x33fe6948c659926 0x10ec5bb4ebd8a22 0x3cae3d18ea69dcf)) (q (w 0x3ce616b8d4917f5 0x1f8279dc54912c1 0xb5c18c8a4b1a8a 0x35164dc89651f82) (w 0x3dbe187831312c1 0x2c545718c071449 0x294c453851b0a3a 0x1f843f287e31066))) (q (q (w 0x1d0460f4f778b82 0x3e0e37189e4983f 0x269c19f83471a69 0x272269ac9a71a8a) (w 0xd1470a8a9f953e 0x34d470e83390686 0x194c3574d3593b6 0x375c6a2c6d90dae)) (q (w 0x2d6404c8089010e 0x1d0428685bf029e 0xa437190351baf 0x12242148fa29f17) (w 0x2a5c08280d91f5f 0x16ba7e0c7410a1a 0x20cc3f08fc10a8a 0x3e2c19f83471c2a))))) (q (q (q (q (w 0x170469a80290a22 0x409437d4f8b983e 0x20cc5fb86e313f6 0xdc43f087e31542) (w 0x3fde37189fa9fb3 0x25a419f83471fc1 0xb5c2888fd91496 0xc347c589bd0776)) (q (w 0x257a7c5cc1f1a6a 0x2e6c4d24fd98a92 0x3f044c68e1512ee 0x17047ec833f068e) (w 0xa47c589ab1346 0x2e6e60f8d35061a 0x2e6c70e83452069 0x3e0a5cdcc1f1a6a))) (q (q (w 0x307e5cd89db20de 0x27044b68dc11335 0x226484a863f1412 0x34d62888e150f46) (w 0x120421684e708cd 0x5242b585b9166a 0x1bd43968d350052 0x52660f8b9b0052)) (q (w 0x350a69ac6e31a69 0xcf484686e30ece 0x170460f8b9b1a6a 0x2da20a4c5c10292) (w 0x1f8c5b4c2d70632 0x18fc1b886fb1132 0x5244fa89bd12d2 0x1b8c06f41499736)))) (q (q (q (w 0x37e37a8347067e 0x34d60a48b9b0052 0x16e62dc8faf0915 0x34d439690ad0092) (w 0x34d60a48b9b0052 0xd1c02485b90de9 0x1d9445189810b73 0x26f431f8db9113e)) (q (w 0xa40a48d3513ea 0x1b8c77841499736 0xa406f8fcd0ece 0x211206fc1491736) (w 0xdc416b843b1eb6 0x28244e08fc713a2 0x37c396888703da 0x17040a48c1f1736))) (q (q (w 0x37e60f814918d2 0x5264d586e32161 0x261206fcb9b01be 0x1b8409987dd11e2) (w 0x385437181ed052e 0xc3419c8343068a 0x1d145cd80290dea 0x23da099c5c101be)) (q (w 0x27ec19c8343068a 0x1d1401486e30dea 0xa5e3a28caa83db 0x37c5cd813303d9) (w 0x279206fcb9b0292 0x3f046eb4133a0de 0x234c0a4c7410dea 0x7b464f8fec83db)))))) (q (q (q (q (q (w 0x26cc01486e3141e 0x278c28889f90b82 0x1f4c1b941ed81be 0x21d44cf84a11312) (w 0x1bd418683390686 0x1d142e089b31c3a 0xa40f686e311a6 0x37e06f89e313f2)) (q (w 0x25720f6c0cb05e9 0x1bd21b9cf6f0632 0xcfc37a44a1868e 0x3141898a468e5b) (w 0x21d628e8b6a908b 0x1f4a443c545136d 0x269a451c2eb20a2 0x35245b448f79fb2))) (q (q (w 0x25cc4e38fd505ae 0x426c4524a47936a 0x2e6e5fb883296d7 0x37a60fc2d7114a) (w 0x7a478240df8ae2 0x24c1fe4cab8cfa 0xd046fc4d358122 0xb4444e8be29baf)) (q (w 0x35ae1378d6a97c7 0x366a215c42b0971 0x22c73144b9895e 0x37e61708f449b37) (w 0x317220dc4af0835 0xfc41b94c5d8e62 0x398e1a7905286e7 0x3ba270cc50d1c31)))) (q (q (q (w 0x17847c64ee98cb6 0x3d1635290969de3 0x2d9a63fc06718fd 0x1d1c7234b67859e) (w 0x1fe603587f89c8f 0x3fa27adc3d92079 0x16dc2da4f838e4e 0x16de170861a8b6b)) (q (w 0x39ea030c24300c1 0x1894712461b80d6 0x1c163828eb09c4b 0x40e211bc013046d) (w 0xc8c78a4e7b87b2 0x1d2604987489d63 0x220278acfdf052d 0x1b747c3488199be))) (q (q (w 0x303666f8c0c9f0f 0x237a675c09319d5 0x3ac77048df99be 0x2ffa770c30501da) (w 0x3bc25a8c73b16a2 0x144c2b04ef18d62 0x3b4619d8ed09f17 0x213a1d2c3a51a19)) (q (w 0xb3c42247058e0a 0x213e1978d76908b 0x1f6a1bcc3791b09 0x71c53745cd8b9a) (w 0x19bc49c47db8c86 0x343644987bc9273 0xb444f085111fc9 0x37c4d88a0b1386))))) (q (q (q (q (w 0x31562868c549aef 0x37c4fb85c11aed 0x69c78e4d778ae2 0x27843a3854513a6) (w 0x36145808a049b0b 0x282c1bb88b11126 0x2c0616889e10a22 0x2c026c2c85d0f41)) (q (w 0x35dc06f89b10ae2 0x2c0606f89f70b82 0x2f8a6bbc6030da1 0x3af45074f8d8a22) (w 0x4443f4ebd938a 0x4c00888669f5f 0x31947b84867801e 0x3c0098fae98cb))) (q (q (w 0x3ebe1a280e29ee3 0x278a7e0d0b11365 0x3f1e4dc89e51a8e 0x275a6bbc2bb1aed) (w 0x2c8a7e6c9b71a52 0x2c8e3a086010a1a 0x31947ecc63f1411 0x3f3c3188fcd1646)) (q (w 0x224c4528545212a 0xb8475e88b11066 0x1bd2632c51105a2 0x31947e34ebd807e) (w 0x2ba43488eea98cb 0x3bae15e8601182e 0x3f1e301804f1b51 0x3d7414b819d068a)))) (q (q (q (w 0x278c4f2906f1dd6 0x3ebc7e34eeb9ee2 0x3f1e14b819d068a 0x2ba47e6c04b1b49) (w 0x3e347754fcf8a1a 0x16842c782e118ca 0x3f3a7c6c5a30b3e 0x1c527e7cfc70c02)) (q (w 0x27547e780f311da 0x144441988a50a8a 0x31947758f8d141e 0x167c2d1858f05c2) (w 0x23b61688b010b42 0x23b21a4c3490de9 0x38543d148ed8ae2 0x2c8c3188a271132))) (q (q (w 0x3c2c4d189b305c2 0x269c2b88f531366 0x3f3c7854c65936a 0x15c44d38f531366) (w 0x3c044da883518ca 0x16842cf85a311da 0x180c25048359602 0x14445f189aa91db)) (q (w 0x15c44fc4be393b6 0x20d641a8be318cb 0x27e22f1c5e31ae9 0x17044fd89bd1a8e) (w 0x2f8e2b885a10b1e 0x1f461ec3431879 0x31a44fd87451f9e 0x168c5f185c113b6))))))))) (q (q (q (q (q (q (q (q (w 0x26aa5f1c5a10b3e 0x2c0441a8be30b82 0x283467f89c2906b 0x14444fb858f0b82) (w 0x2c042d089b113c2 0x18c437f4be3906a 0x1d1c15e850d0db2 0x31a61bb854513a6)) (q (w 0x282c63489391409 0x167c62f85110b1e 0x24e62d08a0d0b46 0x12566cb8b630929) (w 0x205c24a893513fd 0x2c5438a84591a36 0x2ca4502866f15ce 0x216c44c88411272))) (q (q (w 0x338c458884d114a 0x253c2c785591926 0xb4428889f7122e 0x17042d08a0d004e) (w 0x27844fb89b117c6 0x3f4249ccb01106a 0x25e2580ca0916d6 0x399c01c4b29947e)) (q (w 0x15062a085e88073 0x2d8e4d58c9f0541 0x894110828b03f1 0x2f8e16b8c9096d7) (w 0x18c44cd8b231c3d 0x31a64c78e230ece 0x163c6348571133d 0x168c2cf892d132e)))) (q (q (q (w 0x37c2d089a11326 0x35dc5918adc98d3 0x388c3a086910c62 0x163c4f18f1120de) (w 0x3dc42d089e51372 0x15c406f85a30b3e 0x1f845fd898a95bb 0xb5c39688330c06)) (q (w 0x291e3a089c7148e 0x291c648c51117c5 0x37c2d0858f0a22 0x227437d4a4795ba) (w 0xdc431f82d7193f 0x2c045f189c7141e 0x37c2d0858f148e 0x15c42e08add0a22))) (q (q (w 0x163c6a34a4798d2 0x319406f85a113f6 0x3692523ca47137a 0x1d0428686f51af2) (w 0x42c47a98add8c02 0x167c2b889ab1366 0x263406f85a1134e 0x3f3c81a4a47948e)) (q (w 0x3cf2580c9931f8e 0x267c4c88e67187a 0x2c044cd87670a8a 0x291c3a2859f0b46) (w 0x16844d08993132e 0x2ba48214b0181be 0x24844538b9d15c6 0x27244f2858f08aa))))) (q (q (q (q (w 0x17046484c6595ba 0x16842c78f6918d3 0x338e06f859f15ba 0x16d420c856f1799) (w 0x338c6324cff857a 0x319606f859f0b42 0x144467f8bf716c5 0x31944ed883b13f6)) (q (w 0x168419c87450b1e 0x2d8e06f85a30b3e 0x290c065823f10ed 0x225c1d28ff505e6) (w 0x25cc22786670372 0x24745d48ab51406 0x21042188d890a92 0x205437a898b109a))) (q (q (w 0x18fc61e88331162 0x28247b485c105ae 0xce43a28fd5141e 0x38aa11fc0390266) (w 0x31a409948778b82 0x104a11fc039047e 0xdb40ce8419051a 0x2a842a486fb12d2)) (q (w 0x27d431f82a1114a 0x8fc4ed89fb13f2 0x16842c78b63046e 0x167c01c83390e8a) (w 0x2c1211fc0df0b46 0x26e467e89c9078a 0xb3c70842a193b6 0x2d8e1678f2a960b)))) (q (q (q (w 0x1c341dc866718f1 0x129c3174c658e22 0x31a635282411e8a 0x293c23ec4a708f9) (w 0x4bc80980870b56 0x31a409887828b57 0x16ae1f285aa8f07 0xb3c1e2830f1dc1)) (q (w 0x31a668f8baa949f 0x1e8a2d4c5a9045d 0x178c5b14ce3859e 0xdaa2f1c2cf061e) (w 0x116482f4cfd8252 0xf0415283fa99ff 0x347e5a382469a37 0x3bc451f8bc5170d))) (q (q (w 0x2824501898b1ebe 0xbca5e2c9c7141e 0x400c50746f18de2 0x4ce09989da9c3f) (w 0x239c0ea826b1b65 0xcf430382ca9c47 0x1a441208edc9ccf 0xda450e839a9dd7)) (q (w 0x3b743478011025e 0x27ea50ec2431dd6 0x411c5034bc5978a 0xb6c3a94edd938a) (w 0x3c2e66e88189e03 0x794736c3b91cd9 0x3cae47383629e23 0xa42575caeb0df9)))))) (q (q (q (q (q (w 0x9bc1db4291a102 0x3cf61478222876f 0x2d527a2cbc31fa1 0x2b2c4cd4b55861e) (w 0x25e483589be9597 0x25d27afc9bd131e 0x260a7c6c30f062e 0x26027e3c9f31b96)) (q (w 0x2de230cc9f50c32 0x12ac2b54f739ee6 0x3f3e64482ca8957 0x3ec27efc52705d5) (w 0x26ba7f0c3051952 0x18e48204c7398e6 0x2c2c5b750018df2 0x2c2e4ea8a0114e2))) (q (q (w 0x94a5b7c6391331 0x401e4f189d50876 0x25ea67dc2cf19f5 0x380e4e68e031b96) (w 0x1b64367828f058d 0x40e68348368a04b 0x26cc4e28bfb1311 0x41060f28978a07b)) (q (w 0x26c0d88e7d06c5 0x6c60248dd70446 0x235448789470ef9 0x26240f28eec8efb) (w 0x38ec4cf48d593f2 0x247271dc9971342 0x11f2032ca0900ca 0x20223ec0870112)))) (q (q (q (w 0x11f40978e092026 0xb3c1878aea9ddb 0x2c762f68b1ca08f 0x224c5ce8a871eae) (w 0x35ac1b44f579132 0x1be2827cfa1047a 0x3d5e78f8f131eae 0x35fc09988d3209e)) (q (w 0x15c4097856f16b2 0x417e02183f8a0a7 0x275a7d9cfb31379 0xb3270dc9fb1c36) (w 0x113447a889708f6 0x113680284a70ade 0x3e9a23dd03b2029 0x40ee2538b591ad6))) (q (q (w 0x35fc6b585690c59 0x389447a40fb81f6 0x17541f68fa1209e 0x15bc5ac823d01f6) (w 0x414c09988d31eae 0x1d9c4b645698ae2 0x3d5e2a48e2592d2 0x2d6484388710899)) (q (w 0x199c7558e1a889b 0x4cc7d08bfd0c62 0xf6c1ec82370772 0x15bc5ac8e91089a) (w 0x15a42b8813311a6 0x280c80b89a0889b 0x3ad61a28eb497fb 0x3abc30682972069))))) (q (q (q (q (w 0x224c5438fa90772 0x234c2b78e910df2 0x11340998f1f1e26 0x11362b885690e8a) (w 0x15a64ee8545139d 0x3e5a148c7370521 0x3c92469c745068a 0x3f044d54eaf868a)) (q (w 0x2c0411f80391e27 0x1bac2268835148e 0x20f46e0892c889b 0x21f46ff8f711d86) (w 0x219c2a6883c9b83 0x3f0614686d69f2f 0x3c40c0818f1aa9 0x128468980f19c12))) (q (q (w 0x63e09787410c06 0x278c4cf884512e1 0x264c60e8b889aab 0x405e6aa90351372) (w 0x405c01fc03f1341 0x8f41b4836d0dea 0x180c2508d1316b2 0x63c1dc812f0e82)) (q (w 0xedc1b4418f889a 0x2d6416086d104c6 0x180c68987410ae6 0x2240c786af025e) (w 0xedc1b1418f889a 0x2d641608c5904c6 0x63c1f68dc10ae6 0x1d0430184a11a26)))) (q (q (q (w 0xcf437a418f889a 0x1d04301818f1b83 0x4a423b418f889a 0x37d41b58363043e) (w 0x405e043808b052a 0x4a403683b72041 0x405c6bb84c31afe 0x344c80bc2bb0c06)) (q (w 0x1d0430184a1009a 0x2d62827c44d031e 0x35dc10f905384da 0x13482785d502ea) (w 0x21c3a086030942 0x413e226818f0576 0x413c19e90ab0449 0x1284026818f0576))) (q (q (w 0x63e22687410c06 0x405a827d0351ee1 0x349a80bcd130e82 0x26e44f18993183a) (w 0x35dc3188c23206a 0x413c02690170baa 0x12840c7859f0b46 0x113468987410c06)) (q (w 0x11343a086031b82 0x311c7588872831f 0x4441d8ec3125a 0x4a456b887d0026) (w 0x1b442828d7f025e 0x1aba611cec10986 0x20ea693c0891dda 0x35de56b887d1b96))))))) (q (q (q (q (q (q (w 0x31645ac8d6b1d65 0x3acc6bb8ec29d67 0x382461186671a4e 0x97413383629847) (w 0x308e61182c7858e 0x1b443338dd9007d 0x421c623836d04ce 0x15cc5ac80dd17ae)) (q (w 0x64c0bd81070ade 0x308c1dc83ed0112 0xd3c3a086f5200e 0x63c027844d1a26) (w 0x63c22687410692 0x1e241368fee9847 0x1b441cd88610cc6 0x36c3fc4eb38986))) (q (q (w 0x3164347878916b2 0xb1c7598d271f2e 0x1cb40c78d131c12 0x36e22687411846) (w 0xda471c826316b1 0x38e6760850b0736 0x15bc5ac839b210d 0x1abc23e8a1d0102)) (q (w 0xfb4044812f1c72 0x11343a08c2301b6 0x168c5e940db831e 0x380c4db447d8b3e) (w 0x34f60978d3c9847 0x6400884651f79 0xd8c232cc43097a 0x1b545a48789076e)))) (q (q (q (w 0x14145e944bd8e82 0x3e3467d44bd897a 0x271c4d0898b0702 0x2f4e4fd89e513ae) (w 0x12f2621c6392039 0x344c0c78d3d058e 0x151415044bd889a 0x35dc3478cfb9846)) (q (w 0x199c693900717a6 0x63c23e834f097a 0x40d225ec44d1a26 0x2f5c15080dd020e) (w 0x1b0c2b98b591e32 0x5ec044804f0a16 0x2f4c25e83ed02e2 0x344c23e80db200e))) (q (q (w 0x16fc1a7818f089a 0x11f43a083ed02e2 0xfb2693c4bd089a 0x12f469386bf1796) (w 0x113423e80db0e82 0x1d045e58d3c897b 0x2f2e136904c8d7f 0x1b542b7857316b2)) (q (w 0x1afc1f68e09058e 0x2f5c7f746bf8e82 0x15cc5ac88e7047a 0x2f5e1cd812f06d2) (w 0x21841e28f6110e5 0x44433883b1d86 0xfb4007887d0026 0x1afc285850517ae))))) (q (q (q (q (w 0x11340c784bd08fa 0x2048438b588d7f 0x28742b788970736 0x58404482cd0d5e) (w 0x3cac82641618d76 0x38242b785730736 0x1afc0b083ed10e7 0x113423e80db097a)) (q (w 0x4a41db40db831e 0x1b5c15b8b5882c3 0x225c04143b78e82 0x41c1a4447d98f2) (w 0x3d42b985bb01ba 0xedc04387411c12 0x289c727870e81bb 0x3bfc7af88a71132))) (q (q (w 0x308c15083b78876 0x1b4425ec6311692 0x2f4c06e83b9051a 0x344c1a78741200e) (w 0x36c0c7804f089a 0x1b546b5836281bb 0x1d045ac8235056e 0xade5f08efc846b)) (q (w 0xa8415b88992001 0x16ee8038bd31846 0x382411a8f3108fa 0x63c2268d13069e) (w 0x37406d808b059a 0xee425e8ec4846b 0x3a9c4cc42cd97a6 0xadc1db8f5f0c72)))) (q (q (q (w 0x1b0c3148c230542 0xa4c8038bd3059a 0x1d0406e82350772 0x63c2268d13069e) (w 0x33f462340dd81b6 0x303a11ac2410c52 0x197c38842b78482 0x37434885ba859b)) (q (w 0x63c2268d13069e 0x239c7f740dd81b6 0xd941b181290262 0x10ec5bb8568876f) (w 0x280a150cc230542 0xa844f289d71dce 0xdb411a82a19c0e 0x19c5e54235876e))) (q (q (w 0x1b441cd84f31b66 0x414c7f743b78986 0x1e241498d6b1b66 0x1d0411a8eeb1d8a) (w 0x344c06d80dd031e 0x794585447d889a 0x278c4fc8a0f1312 0x33ec7b444bd97ee)) (q (w 0x13cc1b081b9097a 0x11f428586c30736 0xa3414983b71dd6 0x37406d8d13046a) (w 0x3762268741031e 0xa6c1b1836d0541 0x36c06e8691052a 0x36e2268d13031e)))))) (q (q (q (q (q (w 0x3762828bbf0dad 0x3aba0c7c56f20cd 0x276a11acf150b46 0x15bc81842a1953e) (w 0x264c16782a086c3 0xa76113829c8543 0x13c11a90350541 0x8d606d844d15d2)) (q (w 0xa5c4698603009d 0xda457488e68543 0xce417a82a118c2 0x36c11a850f0722) (w 0x8fc7c840db889a 0x36c41a8a471602 0x33f423b40db8dd6 0x168c77641d383a6))) (q (q (w 0xa8630385b8846b 0x9c43878631162d 0x40ec5ac8667047a 0x40140eb845f18a6) (w 0x6da0ebc5010b3e 0x75c438824303a6 0x67c11a82371c12 0x2fbc1678a44833f)) (q (w 0x229c4548f7f0f46 0x2fdc78f85ed1f52 0x11ec288819f03a7 0xa840fb8e1f1efa) (w 0xd3c06d85710266 0x75e81d8db0833f 0x21c480981611b1d 0x129470481d7200a)))) (q (q (q (w 0x5862b88235046e 0x15c42d1812f01e1 0x117c3648bf481e3 0xf146aa41d78a02) (w 0x11ec6ec4235938a 0x2682150c5ed046a 0xa847ea8a0f160a 0xa8678f8bf706da)) (q (w 0xa841b1823916b1 0x8dc70481d7200a 0x15c40b086a701e2 0x36a2078c0db033e) (w 0x12841a38da50b7a 0x3ea0b0c6070092 0x265a07dc2410ade 0x1d9c16689bd0702))) (q (q (w 0x11ec7e88f7f0c7e 0x3ec0e9419f9c3e 0x387c7be847b0a22 0x36c2b8813302c2) (w 0x3c4043808b069e 0x74e71a899a81f7 0x8d4712847b108a 0x90442182358266)) (q (w 0x2e8c07d857101e2 0x3c607d85710266 0x2c7411cc2cf1021 0x2fdc7ab89c5133e) (w 0x4cc5d1851101e2 0x2622078c0fb0ae2 0x281c4e2899f18d2 0x29144cd40fb93f2))))) (q (q (q (q (w 0x2fbc37d8fb30702 0x1c3c45288a91542 0x3c7c2f680fb0543 0xfb4045816081f7) (w 0x5860248347214e 0x26844b983811089 0x2d721dbc9e5138e 0x3e34167844d83ca)) (q (w 0x27144cf898901e6 0x74a22fc9f9141e 0xedc11a8fb30702 0x3c41dc85711d2e) (w 0x8d6318862883a7 0x33d467385391711 0x2d6411e82350542 0xee41f680890d5a))) (q (q (w 0x3c5a11ac34f1efa 0x7144c043b78c62 0x1f5c3d18bb10b82 0x289c16783811132) (w 0xedc1508cf519ce 0x3df4288819f046a 0xd3c148813308be 0x3c40e981610772)) (q (w 0x3ec7be419f81b6 0x5840cf857108be 0x36c07883b903a6 0x15bc43040f1869e) (w 0x2164785849481f7 0x116422d8be10f46 0x3ea47b988a7114a 0x17041e280fb1402)))) (q (q (q (w 0x281c4e2851101e6 0x27e44708a0f1236 0xcf437a87370ab2 0x2c5c7d4419f8c0e) (w 0x1bd439b8f1f08f6 0x3ff20e9c607067a 0x1be424088990862 0x2ecc359844f09ea)) (q (w 0x3bc428a884d10da 0x74c4fd8a091406 0x4cc0cf80fb1e3e 0x181c19e86f50e6e) (w 0x2d6207dc0f101b6 0x3d5c5d1419f9f42 0x3ec0b081d39c02 0xcf437a87370266))) (q (q (w 0x3ee07880db0c0e 0x280458e8b9f147d 0x283c50389c51312 0x172430f416193f2) (w 0xa862b7839a846b 0xede07d887301e1 0x199403390871795 0xa440cf856f0736)) (q (w 0x1d9c6e58984833f 0x22a47e38bef0c32 0x2f142f68fa91f66 0xee40cf857102c2) (w 0x3c607880fb076e 0x18040a4856f2091 0xfb207dc0db01e2 0x5242d185d51f82)))))))) (q (q (q (q (q (q (w 0x18043a0850d01f6 0x2432078c0db01e2 0x27e450382530862 0x3ec7ab8f7c81f7) (w 0x3c207dc1330096 0x38944b84149831e 0x40140eb823682c3 0x26c0368c33204e)) (q (w 0x35fc1b1812f0252 0x1a9c704856f1d22 0x36c38281490cba 0xa5c7e6414981e2) (w 0x3a420c7c745187a 0x3e8478f419f8ade 0x2d640ce80fb0c62 0x8dc2cf85010b7e))) (q (q (w 0xd3c0a483db07b2 0x1d142b880db187a 0x31841b440fb81e2 0x106417a88e7033a) (w 0xe4419c8f5b1d76 0x36c61e80fb0a1e 0x3c470e80f10e8a 0x8fc78940f181b6)) (q (w 0x2c042cf803915ba 0x3c441a80df148e 0x23b201cc6eb01b6 0x1b8c01c40db8e82) (w 0x37e79d89b88073 0x25ca078c66b13b9 0x3ee4f289d70aa6 0x52611e86530c51)))) (q (q (q (w 0x8fe5048b871315 0x1d142448c3d0095 0x10ec8194253852e 0x3c607889de8523) (w 0xe21dbc1050095 0x347c1b544778dca 0x12561e289c488fb 0x2d52250cbc30e19)) (q (w 0x36645b244bd8fc6 0x11540f2831d01ce 0x154e7f889aa89e7 0x25844db84f312f1) (w 0x2b2476345b9937a 0xcf472f45bb860a 0x18665298ae28b7b 0x197e6b5826d15fd))) (q (q (w 0x3cf235fc0cd0a61 0x2732361cfcf1bea 0x2eb448046c98a9a 0x2d940e28cc08e0b) (w 0x411a408c5c1059e 0x97c1b448358702 0x282a421cf810732 0x9c2422c9ff0c72)) (q (w 0x83e15f840f041e 0x21864cf8d5f1311 0x27cc4e78fc91305 0x225e026821e90e7) (w 0x234e16081d10449 0x26aa476c3c31449 0x24064de89f91d52 0x317a486cbe71349))))) (q (q (q (q (w 0x1a943914a1d8b56 0x11842174a4587be 0x266c1bb89ae948f 0xf8c8104a9f940e) (w 0x2bfe1a08c2495bb 0x2c0618a832112b9 0x2c166fc8a111339 0x2c2e04484a51c19)) (q (w 0x39e258ecae513f1 0x1246d24b499ad6 0x24ac53e892696ef 0x2e7e82b8a0a94fb) (w 0x2e8e0f88049043d 0x2eb636282890c51 0x277c4e48b0713b5 0xa7614f829c977f))) (q (q (w 0x3b825e1c6b50c3e 0x147436f831b11da 0x2f161b78d0291db 0x26e25e5c6731825) (w 0x10ec4e94bd39ef2 0x2f5e065834c8877 0x1ad25fac1e91825 0x91a31bc2a90c6e)) (q (w 0x1cc47e54c0f84be 0x2fd63398bf49847 0x18bc58580150489 0x12aa059c4a50166) (w 0xdbc1a942458032 0x3e547f7435385a2 0x916122847c8957 0x2ef223ec1912131)))) (q (q (q (w 0x277c31a8b0b8636 0x151c4f189dd1372 0x1cbc3998729184b 0x76c5e14c338ada) (w 0x21b444d8f0510ba 0x17245a18bdd109a 0x19a43948a0b0c6a 0x27dc4ff872f140a)) (q (w 0x30cc38b83e30dce 0xb5c44e8db88e2f 0x172431a87171362 0x282c50289c30a22) (w 0x30cc4f089ff13ee 0x15b439487330e5e 0x39cc4d347178dce 0x15c46a58a0a9787))) (q (q (w 0x2b1c150907e98a7 0xdb42b688511132 0xa541b1856d1e5a 0x31c42d083e30e46) (w 0x1c8c34d8c530ada 0x67c38b85a107c6 0xf8c391829506c6 0x26720cfc7170b42)) (q (w 0x224c45882cf0542 0x27dc28888510b92 0x67c4f089ff140a 0x1a6c14a836306da) (w 0x1c5c37383e30e46 0x67e2b68c530b42 0x264c8158bb91bd5 0x18d42a38295934e)))))) (q (q (q (q (q (w 0x88c0248f1c8543 0x2a944e4897d066a 0xa842e486670a96 0xa480685470ada) (w 0xf7c3918299051e 0x15b40cf86b1184a 0x16843738c530dee 0xa862b68f2d0e2e)) (q (w 0x152c36b850d1391 0x277c34d8723051a 0x1b9c01482a10a8e 0x15b42d08717033e) (w 0xcd41ef84108543 0x261c1b689c30572 0x18d46c488511b72 0x1ef44e14bb985ae))) (q (q (w 0x224c5dc8a0518ba 0x17244ce82d71162 0x27dc49c89b10a22 0x67c15089e113fe) (w 0x1c5c373856d18a6 0xb6472b419f8b42 0x151c7b842a19102 0x2ee61f28d3c8e2f)) (q (w 0x1c5a629c5711a95 0x191437c4c698ada 0x25e419989608c8b 0x1ac437b8c249983) (w 0xd8c42e8c2699f7 0x15bc5ee8e911136 0x33ec1ee87230cce 0x2d62613c5a10ada)))) (q (q (q (w 0x1a6436786d704d2 0x31a46388a190a0a 0x30cc61386e71772 0x28dc0cf8c530ada) (w 0x64c54b89c89433 0x151c7b88c290a96 0x168437b83f1184a 0x314c619819f0ada)) (q (w 0x152c0d389c8984f 0x15b47b888e91852 0x15b46ad85470b42 0x1b9c0cf8c33184e) (w 0x1bdc7f48c24984f 0x30cc6138c530ada 0x872612ca190b42 0xafc0e88d531d0e))) (q (q (w 0x25f419a857300da 0x19a414a8aa5179a 0x15bc2b689df0c6a 0x17242d086e70052) (w 0x28640cf880f0a8e 0x309461986e718a6 0x87434c80dc843b 0x309c3738029184a)) (q (w 0x28dc50c85a11866 0x4bc2d08244843b 0x67c10e8c5f07ca 0x144416b87d4848b) (w 0x15b46dc889913c2 0x27fc3978a050c6a 0x1ccc4e187291416 0x87412289b1043a))))) (q (q (q (q (w 0x28144748fd6848b 0x17243d188991416 0x14444ff86e713ee 0xb5c2b8856d13c2) (w 0x317c1228bb91362 0x39da14ac21d033e 0x2da44b78193152e 0x27dc6b287e10b42)) (q (w 0x278428889ff0dce 0x2ee44d882d70ada 0x8740cf8c5f048a 0x2ea44c347d5852a) (w 0x6548488afd0cce 0xa543ea89c31d92 0x17246b2899d109a 0x144437389f71272))) (q (q (w 0xb5c2b689ff13c2 0x317c1228bb91362 0x3842122c21d033e 0xa562e485110c6a) (w 0x21bc11a824b1fb9 0x2ecc4268b9d10b2 0x1d2c22c86690c6a 0x1fec1c1876f0f82)) (q (w 0x245c1c1c8510c8a 0xa5416b82d905b6 0x1ca450586e713ee 0x1cbc50287331386) (w 0x253c2b689e113fe 0x12e23eac21d11ba 0x203e7028cff1916 0x33fc65586470b51)))) (q (q (q (w 0x8d45f78899173a 0x18d4334889b10ba 0x15b46d98ee28b53 0x2174407821a8c8f) (w 0x226444d8be1173a 0x132c48b85590faa 0xb6416d86690c6a 0x282c37389f7052a)) (q (w 0x9143978a050e52 0x23742b689e113fe 0x89c11a47d5843a 0x245c46e8382901f) (w 0x1b9c1a789f7129e 0x15c410e89ff1416 0xb6c1a789170b52 0x1b9c4fb829505b2))) (w 0x27844ff85711416 0xa5610e88dd0ada 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,76170185867533629189955737),(5,229254751756307),(6,11806208974138999431207),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,13577312604388932247600),(15,145140366901257),(19,1144050660432199899),(20,1049465171914481850),(21,37782916652445147639250992),(22,6490680577825688097965428208623653),(27,106663500726409),(28,136904634491092),(29,106663836401810),(30,109414427410578),(31,1144051206966378622),(33,210015244001311),(34,1513254010252525640),(35,139101912670389),(37,11275534473),(38,13423018121),(39,13423149193),(47,15089778950057228369924),(48,71637525696214962529476771),(49,954869236425367636),(50,76775645018604614907306054),(54,13691617436),(61,14942214005766452543494),(62,1080956278068961333),(63,242661032745497172557686931464),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,131954281685163),(75,210015244476478),(76,864779649745649816),(77,12080996517),(78,75264487757626819504308384),(83,10182981076687983411221),(84,1270064574820999191),(85,11437553313642279329817),(87,1396143375027322905),(88,126033542186047456325828627),(89,71939757236704607076827310),(91,1269911),(92,58035302286972184309850170),(97,255037108223340089959562477572),(100,10182981046451145187346),(108,9187564030580252770440),(109,136905372278937),(110,77380144857964064546611393),(111,116561118691392),(113,1121528811856863416),(114,117572721930475793989894150),(120,8855491114250145751124),(121,9372081028500267327591),(122,10604437650),(125,1144030867007668350),(127,9445818464107210014927),(128,1085495067035615368),(137,3800470677032324710441),(150,126456656355490),(153,9372081028507381694548),(160,11806208975238511067165),(162,105563922063512),(164,1085498367852109997),(166,524948843125923952685883793544),(173,1297054836503805975),(174,195717969240100),(175,8892402629997261094961),(176,9298240003514221715480),(180,14094708658021329158175),(182,14228070417),(183,9187437914945064476808),(185,9445737374571684036767),(186,1144019871287533726),(195,1720444883825385534),(197,1297054836638056472),(199,75264192596203144687984833),(207,1148554260126589103),(211,9445818455308767862937),(215,126034132481866612198375459),(216,38551689119995180340465144009166495897),(218,15436439719),(221,3121467),(228,10773132750418941878306),(233,9372081028507381203029),(234,94569275629730),(235,71939166873330357550563486),(236,98967590576290),(239,1612349146650714147),(241,1612358492499599401),(245,10847144907794660253730),(246,846777897163366547),(249,95668787273890),(250,126455112851618),(251,126455515512999),(252,126455515504802),(263,4787126568747871563520468321624224),(266,101716705083529),(269,13355951675504417628234),(270,1148554260126589049),(282,13355938164705535516714),(283,76776087785532470439821470),(284,210563054059573),(287,911200644558779240672947699777),(290,1148554260126589134),(293,1342104578082299938),(297,9187523498183606452417),(298,11806407135271382786080),(315,1914091971288031279),(318,29621708139352918277373974),(321,115463336817676664395079716),(328,109961364021317),(330,77078171639455891703341121),(331,136904768495769),(334,8781505959233354866731),(336,7220805233897638102781874470436868),(342,11215908654132681343016),(343,11216124826914795126824),(344,11216124835161333678124),(345,11216124835161333661736),(346,4685981960308353646633),(347,1071985916682657967),(355,7084405511049885106344),(356,1080961229026328744),(357,594281343638898662748470952072),(358,4686036004055584063548),(367,8892389092256921264297),(371,856739739813442738857416294421),(383,124834799207891881519792151),(420,77380439978825653285093528),(421,74961259993876903796998308),(424,4685981958111276613694),(425,94903075195733588503248922),(428,6369414459848786694579663816376346),(431,1121502422705283220),(432,986394434018435242),(441,98966247579705),(444,117279824591127128993562628),(453,1541621604640814286542195166150660),(455,2515206976177037316018260806860804),(459,14130777986338031837225),(461,112162871140533),(464,139101912670395),(466,106115020071065),(469,139101912703165),(473,109963646017594),(474,1135011022429913265),(475,101716101177481),(487,1720444884227678255),(491,628943059833185561376759619642),(499,1080995317913796767),(500,139650863194298),(501,131957302050973),(505,122608164495519),(513,999913479439114425),(515,869294245764432020),(525,1486240109874995269),(528,1878046129221296178),(531,126457663250629),(533,119860593516741),(541,1117002666804420677),(543,15052921508301967499330),(548,112163609419970),(549,116561924366530),(550,38387453520365542636404777),(552,25502392397),(553,1441187618846318624),(558,30830375736082308503060484),(559,5152356033651359663282903638310974),(562,328071751052169781551058660829476032856220),(563,126457663250626),(564,14228693186),(568,93090424349583742737989661),(570,170428664815647),(571,16711901396),(573,76775645018617809113948223),(574,77378373754329416634458265),(586,1135012667737473087),(588,563006582632587305),(592,572025879535534140),(597,9187433415194600308882),(604,1486237360290619461),(606,1896051181412065302),(609,9445818464106941358256),(616,1657386792527847503),(625,9445818463006825767088),(633,3800470672083180134425),(638,1153058407294771353),(644,72846562344937562689839280),(647,1121502422638174372),(650,1878102211830980715),(660,1715923141182242890),(672,13208332681419298226199),(681,93095774477393747963609190),(690,1603350194001715241),(691,76775645036653101095714910),(692,128657089167466),(708,1153060608667197621),(725,9408897943914652590239),(727,93700237423233158507462728),(728,628944270603787702756181000305),(730,8892389112048935887009),(731,1080933733517140009),(732,569512871446562070523659419698),(733,309504657153562302308401020950),(734,1121499123700572329),(742,8052884166607562656709861632425988),(746,1144045709878091934),(753,93696437056135067039440949),(758,1080992568865448047),(761,1085494517682479270),(777,945890766783391141358333550674),(779,96718677547956825762471984),(780,233653133688870),(781,1153060604975882388),(784,1085489569477435545),(785,11806407135271785529389),(795,13577312605488443564077),(802,208915598811213),(803,66195625441945309637058724),(810,139104127639708),(812,1153060609002741941),(814,138554573168874),(815,1067470222897094829),(846,1148549311249539162),(851,1144046262788374758),(852,112161730027669),(853,126455917600820),(863,117111142949011),(865,4868370110340477774517897425830024),(868,126457259802649),(880,237501088940082),(888,1157562006049824932),(896,208915598417965),(898,527400239652242455553395564594),(907,954876382378442873),(918,1153058409375244441),(929,1720444882751307807),(932,277322145214811609954594832390),(933,14351864145614343290884),(934,103366643761215),(935,14499438098204019703812),(936,1769969080590188548),(937,14647012050793696116740),(938,14794586003383372529668),(939,14942159955973048942596),(940,14794631044877875544068),(941,15089787958356128956422),(942,229256563531829),(943,197370860912734),(944,3481897),(945,4611956265194912890916),(946,3547457),(947,69827377897575),(948,213310087823369),(950,3252489),(951,14315015698961427202052),(952,14499483139698522718212),(953,14610163604140780027908),(954,14794640053176776130566),(955,14942204997467551956996),(956,124824616366432827151122451),(957,14351918195407746891782),(958,579387977797812130688010534940),(959,14610172612439680614406),(960,170980971003954),(961,1148547112294113455),(962,869297544769216676),(963,130869835760325128897200163),(964,138554371817629),(965,68726054101069),(966,2367765),(967,3252501),(968,959370087072440473),(969,3186971),(970,3219739),(976,233103042428978),(977,231453774987314),(978,235302065684530),(980,3219749),(981,1541591888941272553707278082113540),(983,3350821),(984,14295203930),(985,3252519),(989,3449129),(990,208915598417979),(991,3547433),(992,3186987),(993,3219755),(995,29231214808626033813761762493379106538569716686866),(1002,1157565308611674331),(1003,3449141),(1005,1603343596663513133),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,195720250826797),(1012,3547447),(1013,3383611),(1014,3416379),(1016,3547451),(1018,1139513522411446309),(1020,855786745685713044),(1021,208915598417949),(1025,1148557009375559868),(1026,3383643),(1027,3514711),(1028,3514715),(1029,3416411),(1030,3252549),(1031,13356212885382383886439),(1032,7858776884648553652265),(1033,720660062145798165),(1034,486442641329258546),(1035,3219787),(1037,3318091),(1042,3416405),(1043,3449173),(1044,3514709),(1045,3383639),(1047,129758144053359),(1049,229254751731762),(1050,68723839246356),(1051,873790697559441448),(1053,1035941175671111782),(1054,927837191354384408),(1055,13208364209366475989071),(1057,7527113854721228750996),(1058,1135043461243666541),(1059,3481957),(1061,1396176911138701359),(1063,4464621033075992174633),(1067,3383659),(1068,3416427),(1070,3481963),(1071,4612194981814089457705),(1072,76168968220261088685293666),(1074,3187055),(1075,927851486079336520),(1077,1116991671687913513),(1080,1058450378654703779),(1081,108207494967673683939508322),(1082,1751945887061426180),(1083,38387453520383136567377970),(1084,1116999371088609400),(1085,1135013769598091388),(1086,927847088032825408),(1087,954869784503271508),(1088,13135396890949443747880),(1091,109964048375872),(1092,1603340847884378153),(1095,569510453152200962053253849140),(1096,130857655943341),(1098,208915598319645),(1099,70125077028004430244774040),(1102,209463542431794),(1104,945863568387721800245870182461),(1105,242661032893111665791353634836),(1110,9335174029561348759733),(1111,11363487114170745593876),(1112,227055728476210),(1114,792374714829109685930913316909),(1115,1342130966160039973),(1117,1720444884228071515),(1119,11363487112521276825641),(1120,4464382312605236477972),(1121,1062978720179380399),(1123,9445602264933595545753),(1125,562982392772861988),(1127,77380144857966262831554733),(1129,72846340749793457857699976),(1130,76776087758510870125051998),(1131,1387144423317872681),(1133,1387139475112747028),(1135,59152836567704570843141095777907113990),(1137,74960485181075215703277716),(1139,11476992165),(1142,51510039263268268108678510198705487876),(1144,11363757331797856657449),(1146,9298240007917838893258),(1147,116560716038202),(1148,13909390023763339730985),(1150,126043725959754380594266153),(1152,76170813002788934685343770),(1154,1558297154224300058),(1156,1071986469458288813),(1158,13208769578963477258298),(1160,113812339941562),(1162,119856968712215),(1164,92369177813049),(1166,13209012797536503578694),(1168,210015244501051),(1170,8043739782374401204373),(1172,1720444884026613839),(1174,927840490963058740),(1176,1657393389933281360),(1178,16980467905),(1180,8486488678785503658037),(1182,14228717689),(1184,981897980142665818),(1186,13577312604387119996969),(1188,1657393389933281328),(1190,1720444883556851791),(1192,116559507824680),(1194,131957099831405),(1196,93090424367598141247471652),(1288,105565196853305),(1289,117111143178393),(1290,828761848581218452),(1291,117111143178387),(1293,544989436484976690),(1294,631424382107316163431516979320),(1295,25301065836),(1296,14462598659850004201478),(1297,1582191371073917402547305542893572),(1298,255039224581416696507137130500),(1299,1711436585125814325),(1300,1711436585461358645),(1301,210015244632123),(1302,1148524020402397338),(1303,3383607),(1304,3088695),(1305,544992183921819689),(1306,7220805245081456353340006162628614),(1308,767592345413739787173772066866),(1309,1062978719374139562),(1310,115708633757849303062952971453800430747652),(1311,1612350796187099177),(1312,918837140670292132),(1313,1071985916615409820),(1314,9445881512851785916591),(1315,1040442578087477443),(1316,11437445230550160130089),(1317,1396149973103820825),(1318,3984938122718229372978),(1319,6287861445034714162438985306210308),(1320,869298094726176922),(1321,3481959),(1322,2941239),(1323,869295893421129864),(1324,3088741),(1325,8892389116999288537254),(1326,3121515),(1327,4612181473215237333045),(1328,1630371791967707210),(1329,103366240927781),(1330,1630365194897940522),(1331,1071985917487964323),(1332,195720318378052),(1333,106115221594269),(1334,8855491124149307170868),(1335,195720318345252),(1336,1603335349118509092),(1337,3383655),(1338,11363757331797856657444),(1339,196819762864207),(1340,116554340130821),(1341,1148550411030495392),(1342,1333164457022914577),(1343,3088681),(1344,195719982514212),(1345,3088753),(1346,544996034964029478),(1347,3383679),(1348,3137913),(1349,4686017992406457630776),(1350,9187325324954648723604),(1351,9187325324954648723613),(1352,31132348864501445294366740),(1353,4464364296557258113044),(1354,572025879535255611),(1355,1153054010657808544),(1356,4058747620859293802546),(1357,24764162104),(1358,1400655222199984169),(1359,9298239979326844829757),(1360,3416445),(1361,31132865413871204544430121),(1362,544996034964373545),(1363,9445818464107209810096),(1364,1724940787072729136),(1365,77380144655278989221634208),(1366,227057674731582),(1367,1720444884227965007),(1368,207266465431614),(1369,113261375897751),(1370,1603350194404778020),(1371,210015244378174),(1372,28253823032),(1373,3088705),(1374,27649843256),(1375,196828621234246),(1376,25703686209),(1377,69827109437505),(1378,1720444884227596335),(1379,3449209),(1380,2629943),(1381,1080992565509857332),(1382,197370860912702),(1383,139104396091548),(1384,3416421),(1385,572023680512278584),(1386,3416373),(1387,927837192025522216),(1388,210015244394575),(1389,160950945671164982053787009060),(1390,1148521271623278765),(1391,2924841),(1392,1612358493171146790),(1393,196819494158374),(1394,196819964190790),(1395,1612358493171146822),(1396,136905372475561),(1397,4611956265194912890900),(1398,23891599365),(1399,981888085410529426),(1400,572019282264440900),(1401,1720444883556876367),(1402,544992184458739750),(1403,1387139475112755220),(1404,25502392433),(1405,23892639749),(1407,7416460405278793474198),(1408,98966248038457),(1409,1711436585461358651),(1410,136352328220729),(1411,1612350796187099209),(1412,1603418372716699653),(1413,68727597793345),(1414,89464679944441726964629529),(1415,3449175),(1416,210015244501057),(1417,210015244476481),(1418,1612358492500017231),(1419,25703719020),(1420,27918278712),(1421,77378779596217534714912928),(1422,13209003790334295916614),(1423,128651249950725),(1424,14228070405),(1425,1121528814205739183),(1426,869295893421146248),(1427,869287647083937928),(1428,108205945161900482590728256),(1429,25301983357),(1430,3984978655114875707442),(1431,15906717868),(1432,1153060609002741948),(1433,139104395894977),(1434,14228742341),(1435,57491281268285435705404506314727538692),(1436,63473212942080005790860637184259653638),(1437,23958888556),(1438,76171477256715677839196284),(1439,208915598417973),(1440,3800470670434919473193),(1441,27985420395),(1442,25301065835),(1443,104466155413658),(1444,130304276013204),(1445,562985691710398486),(1446,13134523179978826620969),(1447,11363739320698083385380),(1448,16980517045),(1449,1720444883825385537),(1450,1396151622773940246),(1451,72544035543945051993604208),(1452,1794220),(1453,9408924974858399916207),(1454,4685968424769855832102),(1455,1396151622572638246),(1456,563010433741979690),(1457,563003834994532405),(1458,1612345298024710185),(1459,1396151622572613654),(1460,170428664864793),(1461,70126183868677649702600840),(1462,1603350193397932105),(1463,1053941277240696884),(1464,628944270603877782446518108286),(1465,196271215050812),(1466,1396151622572638230),(1467,70126183976784384207691929),(1468,1612358492768493638),(1469,486442641329111076),(1470,202317723713553),(1471,116561655791668),(1472,230905831325756),(1473,544994935116857380),(1474,1720444884228071518),(1475,13577312605488510672937),(1476,572025876515299350),(1477,227055728476213),(1478,11584848046354197815322),(1479,11363464597822077575204),(1480,196819964190755),(1481,1062978717293699247),(1482,11363464596172608708628),(1483,4685968447310783823923),(1484,881506398875245757379910189092),(1485,1878129702909657138),(1486,3449191),(1487,623996741834759925533552607300),(1488,3137847),(1489,574474001110883039772300050585),(1490,4685896368825085345830),(1491,4058747620859293614121),(1492,1612349146651181097),(1493,1603340847884443689),(1494,9482711952254561558703),(1495,1558330689530323026),(1496,1387144423384981540),(1497,1612350796187099206),(1498,1720480623255085150),(1499,27985420401),(1501,68727597400120),(1502,68727597793336),(1503,108207716328609167671386196),(1504,572025879535648862),(1505,7822257225511138394177),(1506,544971292999589929),(1507,3137905),(1508,4611956265194912890921),(1509,1612350795918204966),(1510,112163139592373),(1511,1153054011328929968),(1512,68727597834296),(1513,1693470021009743956),(1514,229253677752355),(1515,74960485199096761440968851),(1516,68727597834305),(1517,27649876076),(1518,208915598811243),(1519,206716306726965),(1520,3449189),(1521,572011035054719035),(1522,1603343596931948585),(1523,196819964190793),(1524,1720444884026400827),(1525,71335294308875746953150634),(1526,68727060938832),(1527,3481969),(1528,4685981961958627721264),(1529,77380587588830130597200053),(1530,196820165517359),(1531,15705358435),(1532,77380661380308926557708457),(1533,1396172513696243753),(1534,628946084140037024195667615826),(1535,2072748),(1536,16980287660),(1537,4685968447310783823910),(1538,210015244238879),(1539,25636626463),(1540,1414200106009714714),(1541,1896075923175522345),(1542,107606351922296704683540516),(1543,1053937981793280162),(1544,4612194985665668546608),(1545,196819964190758),(1546,1085498367852257482),(1547,8892402627796157341872),(1548,119860995194963),(1549,1080980467190964308),(1550,116558433779735),(1551,1725007315579060283),(1552,208919893876849),(1553,9408924974309583626430),(1557,89464679908407982143356964),(1558,905329639316201622),(1559,927851486079336569),(1560,1720444883825385566),(1562,1053947874310463552),(1563,116560313409685),(1564,1053958868621434964),(1565,210015244632155),(1566,1153058407294967977),(1567,1751954682080706564),(1568,9445602264933595480221),(1569,8633940987451903156287),(1570,1058450378654703789),(1571,132507057873052),(1572,1139541563380416668),(1573,981901275522916436),(1574,15532428756830967447588),(1575,7416419872882147139732),(1576,170428463489049),(1577,14697857145),(1578,8892375589155761365145),(1579,1062978720179642575),(1580,9445818463007429746864),(1581,9445818460807802511536),(1582,1148550411030372527),(1583,1117005968963780728),(1584,116558635663509),(1585,71335294313361752313847966),(1586,14094370921041806483550),(1587,1144042956669296749),(1589,1058468521871622306),(1590,1085498367852232860),(1591,8892402629444485013660),(1592,131955623403632),(1593,93700606493222621519609968),(1594,92369178271801),(1595,959372835851509917),(1596,1071985916682657955),(1597,11806479192865622130736),(1598,1044957722989633672),(1599,1085496716369977517),(1600,1396149973305196582),(1601,98967321780281),(1602,206720266993785),(1603,255037108223340086111271780356),(1604,113261375971486),(1606,126458065084500),(1607,15385620501941931622450),(1608,572011035054743611),(1609,1878054926186668085),(1610,4612194981814492168239),(1611,1153060608600088769),(1612,1703910586891928834940339568640004),(1613,1153060608599883932),(1614,15121510078609214046209153087049875460),(1615,4612172461068717097010),(1616,229255355711538),(1617,196819494387719),(1618,206716306628649),(1619,21103076649220553042591711637287256068),(1620,1396185707433099286),(1621,196819762864175),(1622,869297544567750809),(1623,208915598319661),(1624,3137857),(1625,15121652085187000624538223610226065412),(1626,1612358492768493609),(1627,1396151622773940262),(1628,96718530190178667869995049),(1629,2089281327771039405301756061679620),(1630,1878054926790713394),(1631,544997684500004920),(1632,7084306412612870471737),(1633,126038375449184045097173033),(1634,569483248557709473859642834972),(1635,1693459025088544889),(1636,2515296122368746694291070814126084),(1637,4686017981958547030057),(1638,136353670561912),(1639,14647124667723489001476),(1640,126034132639500296744484900),(1641,11363739317399145783337),(1642,11363685296194319745077),(1643,1071985918628880557),(1644,1603340845535633449),(1645,15385070979222629425188),(1646,126045163792461872479911940),(1647,23891640325),(1648,15532644931812305838116),(1649,231453774987317),(1650,13208364209366475874383),(1651,8855473088856519991360),(1652,1603340846676647972),(1653,118488824206697214043758598),(1654,10920972421984172711972),(1655,136355146301539),(1656,1333096278779002897),(1657,102266125508775),(1658,8855473082259450224692),(1659,128654940856372),(1660,7890624882221308542129837755727878),(1663,196819964190787),(1664,90069069184355891866329122),(1665,544968544220520489),(1666,229256563482677),(1667,9150639029325103300719),(1668,77380144848956864553558189),(1669,918840439003775129),(1670,226507784462395),(1671,14499546182396724600850),(1672,89464310964519309100261384),(1673,16980517051),(1674,96718677547953526690521113),(1675,208915598368813),(1676,1603350193733214249),(1677,11806425149669892284448),(1678,27985420365),(1680,594281949503797045160649211972),(1681,1135006073419169829),(1682,10920724722354997215240),(1684,1720444882952659003),(1685,231454110531634),(1686,229254751805490),(1687,1711436585461309493),(1688,25703719025),(1689,8744810636617775857818),(1690,1441187618913452049),(1691,139653412798563),(1692,4464621033075992297528),(1693,563016477834649641),(1695,10920972421984172711944),(1696,208915598368797),(1697,628949711139081990147241476222),(1698,42540448193913860576739585414705561773),(1699,572025878461554747),(1700,170980635459634),(1702,103366643761309),(1703,231453775061042),(1704,1139542661415174234),(1705,9445602263833278488729),(1707,1144019870951653439),(1708,231454446207044),(1709,116561118437440),(1710,138554573168812),(1711,544994935116832809),(1712,209464213651524),(1713,9445602264933327044761),(1714,1878059875398467634),(1715,6166585413865649138679527527186440),(1716,13134590733973505613865),(1717,1941693),(1718,1153043564290711712),(1719,413832544966538669154628069132443368849432),(1720,193140408490507962174721302534),(1721,1720444884228071486),(1722,11437553318590484463654),(1724,136901614280841),(1725,14094708658021329158191),(1726,11363487114170745634861),(1727,112162938249370),(1728,2515206977083842388215272709423108),(1729,71939609532131683140452521),(1730,199567937781810),(1731,227057674731585),(1732,4169446102448839475241),(1733,869299194237984938),(1734,1148547663123669167),(1736,544994384287301682),(1737,954870333856481429),(1738,108208232855467524713939002),(1739,1630365194897940554),(1741,932356736383549611),(1742,1139515171880214698),(1743,77380144857966264442167465),(1744,3615931167705135464473),(1745,8781713157805858996423),(1746,8560325192478562525320),(1747,107605761446326966176481300),(1748,828750302970847368),(1749,572011034853228594),(1750,14056711752231344865312),(1751,68727060840516),(1754,8043681205888739958855),(1755,1396185707835703321),(1756,1711436585125814331),(1757,1720444883556614191),(1758,1720444883556638767),(1759,210015244656687),(1760,1153058409375244457),(1761,11437526296993122795542),(1762,4612231013360290168885),(1763,1387141674337476628),(1764,70124486750212318741995656),(1765,572017632728326185),(1766,117269973957713831009583108),(1767,206716306726953),(1768,103366442524709),(1769,207266330976285),(1770,1720444882952658975),(1771,70125113998057619821199513),(1772,572025879535271996),(1773,1720571878760570927),(1774,195720317820963),(1775,1396146674367512598),(1776,6491123774564741343056225133461536),(1777,7859218298442515480729),(1778,1071986469458370723),(1779,1058458075168858268),(1780,1396185707835727910),(1781,1711436585125765173),(1782,959366237774971033),(1783,1387177409069359140),(1784,1396185707433099302),(1785,1396148323836280854),(1787,72845197051658138817970329),(1788,136352327213109),(1789,8560244123836442230920),(1790,70126183994798782717378696),(1791,1135020367473262716),(1794,195720318345284),(1795,138552693817468),(1797,1080966173539803194),(1799,837768498012176421),(1800,563009333626552370),(1801,563009333626576946),(1802,12483723315),(1803,563009333626552379),(1804,1121528811856904388),(1805,76775275948592061077094485),(1806,1121528812595126465),(1808,562167573919715776909369585446283225726982),(1809,8080516169785152913555),(1810,8855473066866287550488),(1811,14094852773211150008351),(1812,1004412131129745566),(1813,38387453497865138430525490),(1814,38387453497865138430500914),(1815,70126220762172394527023240),(1816,4686036005156035239995),(1817,13356212885382383886434),(1819,864788446912536744),(1821,9372081028507381432372),(1822,572025879401316417),(1823,873787398823288983),(1824,1396185707432951830),(1825,9187383865151929393300),(1826,116560312737844),(1827,9335137999664952705217),(1828,954862087250583604),(1829,77380144655277889710039200),(1830,9408767325230800994356),(1832,77380144848943669944123561),(1833,563016478237351992),(1834,1148539964730384537),(1835,10810089283462109380612),(1836,109963243364404),(1837,8892402629997260972201),(1838,8634112153374935605300),(1839,842274297536159913),(1840,129207314768044),(1841,139650862145595),(1842,119860459299015),(1843,5050914263283729718701439055085704),(1844,1720444884026638401),(1845,210563859537958),(1846,7047228253789777281062),(1847,1745068),(1848,1135012671898730661),(1850,1144046259633258559),(1853,9445602263834016809135),(1854,103915929772194),(1855,4464553463685533098037),(1856,14698586284),(1857,14094456525172545388606),(1858,93091309752765234681323556),(1860,2210970833029067331860461986643972),(1861,139102516650171),(1862,1153060609002741947),(1863,1148557009375371451),(1864,112163139592379),(1865,65893504672012992762839186),(1866,4464594007628192350258),(1867,138552693424252),(1868,7646782895129759473395760938139652),(1869,1121499673456353443),(1870,132507057873109),(1871,10920936393187220856840),(1872,572017632728563750),(1873,1076430136842895398),(1874,105563317805113),(1875,230905830973493),(1876,563009331411771418),(1877,572025879535648830),(1878,918840438735315105),(1879,1121502420691787912),(1880,4685954936511566094377),(1882,1121502420356219028),(1883,72846562344937562890952873),(1884,465521072037501322492722258073),(1885,1080961229026295973),(1886,1153058409374793781),(1887,9408924972110560370878),(1888,633898146676441610717519790248),(1889,1144027566728003710),(1890,9445818463005819003055),(1891,96718677547956825762471968),(1892,9408956483562110443640),(1893,954865384107442239),(1894,1697919189106729001),(1895,6936804533563641110676),(1896,1139527815861182617),(1897,117110941851801),(1898,72846303896839356083912840),(1899,13208350698567593484326),(1900,1085489569947197593),(1901,508965587268436018),(1902,911200040095977542840100962412),(1903,15495544278082228994074),(1904,6287802016356599351717242263961604),(1906,14094393464882962882654),(1908,9335137999663073337517),(1911,139648178307145),(1912,1144042955796766823),(1913,1080990367828803655),(1914,76775645036653097337471014),(1915,1121499673456353444),(1916,1333122118308929553),(1917,959372836119945369),(1920,14647012060140618694660),(1921,131955623329875),(1923,8486285993711320203427),(1924,99517682000020),(1926,116561118437433),(1927,139652204839033),(1928,7047228253789777281065),(1930,1121528813266149529),(1931,129758144225455),(1933,206721072169081),(1934,16644735128),(1935,138554573144173),(1936,77380661380311125581226160),(1937,139651399532665),(1938,869295893756715144),(1939,136352864862328),(1940,138551887888505),(1942,128657088520298),(1943,138552693194873),(1945,1135017065582485575),(1946,1053958874460004458),(1947,9372081032906099441784),(1948,3800470677031989239849),(1951,139654620758101),(1952,139651869827258),(1953,1144030867007455301),(1954,628946083992517092261464096828),(1955,8855365003568129228912),(1956,584364524697841972512619298978),(1957,846776247090618516),(1958,9298212981914779746415),(1959,1144013269855313977),(1960,14093884488297558556734),(1961,109963645722682),(1962,9408924951216685138086),(1964,102264782921786),(1965,9445854468161928601775),(1966,116561655562324),(1969,139651399532629),(1970,918840439003709588),(1971,76776087785508279439130748),(1972,139652205445246),(1973,954869784503271545),(1974,4612172441275964235802),(1975,105563317280821),(1976,954876382378442836),(1978,13423018105),(1979,93998668411941388441223172),(1980,25233924161),(1981,139648178307193),(1982,628946083992463071605991383098),(1984,918837140468826260),(1985,77078356138423476800716986),(1986,918840439003750548),(1987,13208769575668834689075),(1988,1053958869426839661),(1989,1558295504554115098),(1990,98967321321529),(1991,864790092890742843),(1993,102264782405655),(1996,14020606488584769216564),(1997,1144050657679835199),(1998,1067459227311104173),(1999,14020642490993509113976),(2001,14698455234),(2002,139654621519998),(2003,1062978718233223341),(2004,14094393464882962882622),(2005,1873531533605093414),(2006,544996034964029481),(2007,1121528811856863385),(2008,864793391559860282),(2009,8855473088856520106048),(2010,9298240003516906070080),(2011,846777897163530409),(2012,1071985916615434396),(2013,228706942173243),(2015,98966248038452),(2017,106663500767381),(2018,229254751731771),(2024,115461787800176897928716382),(2025,14094393464880010092638),(2026,139652204838995),(2028,1144046255204180077),(2029,126458065911910),(2031,93090424430650735255265330),(2032,93698835407597418945331222),(2033,11544002637),(2034,4612127416275209510962),(2035,1711473424000778365),(2036,77380661380303428932599994),(2037,116560715784250),(2038,945862361195968200433082531943),(2041,108205502440041064025571380),(2042,1121524412467937428),(2043,136904633729126),(2044,197370726719595),(2045,11585118262331840045098),(2047,1121524412468011156),(2049,76171182108810497278075004),(2052,1441187619047669777),(2053,126457259958374),(2055,4259929638372363518329334689455885696635027460),(2056,959372836052836505),(2058,1035933475935141951),(2060,842268249215500451),(2061,4685981960860928294960),(2062,1053947874444656703),(2063,131954818023509),(2065,105564391546937),(2066,633898146602654634422681567400),(2068,954862088324022309),(2069,954862085169905721),(2070,1053944575775580218),(2071,138554169589859),(2074,13423018069),(2075,77380144655278989490118816),(2076,103366643802266),(2078,93701049043940304965566567),(2079,131955623657584),(2080,864783494344605735),(2081,954855486892179495),(2082,1121502422705283236),(2083,562985691576180756),(2085,9445674324177035165872),(2088,1860040527677186101),(2090,9150449850652828827709),(2092,92369177878568),(2093,900818889641361465),(2094,93700901641088210332770345),(2095,945882908765365463143800045599),(2096,115460238057477730594570324),(2097,756688308402659385),(2098,1724912745901768726),(2102,139652674601081),(2103,9298239993616939147348),(2104,9372081032906099441749),(2105,905323042246467737),(2106,1058448727910678691),(2107,1396182409099517974),(2108,8855306449624738168916),(2109,1720480623255085166),(2110,116560313131060),(2113,8080606256072827879579),(2114,1891581669866717246),(2116,1053958871238778986),(2117,12212032834112997130280),(2120,9445881514500852031647),(2121,58337681405931763935813792),(2125,15385665537940084506683),(2127,7121289988698977624212),(2128,15385422325967684952146),(2129,1711499812682547325),(2130,1697989013800435837),(2131,860288694569083016),(2132,860288694636191880),(2135,206722414674041),(2136,9372026955617991974970),(2138,34156213174254881468850217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c5ee8a5d0469 0xa544e183dd06c2 0x282c31a89f70cd2 0x87437389ff0ae2) (w 0xa5470b89b0852b 0x282c31a89f70b92 0x144437389ff0ae2 0xa562b6821d13c2)) (q (w 0x191c40a82cf1339 0x1194136826f0876 0xb0436b86d50c0a 0x27dc2e48089033e) (w 0x15b44f085110dce 0x15c4422806713fe 0x91434c850516b2 0x8743ea8295140a))) (q (q (w 0xe0e6b28faa86c3 0x3e045208bd710f1 0x21e2232c06b2032 0x267423281cf1c46) (w 0xc5c0eb8383059e 0x261c760860f03ca 0x2d644e1836103ee 0x2244ff819f07ba)) (q (w 0x144428286e713ee 0x1c8c1dc856d13c2 0x87414a8a050d32 0x67e3ea85a1048a) (w 0x67c01480dd1221 0xa5450286990e46 0x87412287d50dce 0x16ac38b40dd8b42)))) (q (q (q (w 0x2f0a0cfc56d0f06 0x75e7978d5b0a8e 0x15b43998729033e 0x4c7a341f781ba) (w 0x15ac66b9082843b 0x1a8c2d08a6716b2 0x1a8c0594245894a 0x7dc12285a10116)) (q (w 0x424438b41f781ba 0x67c2b881d7148a 0x314a14ac5a10ada 0x2c6c815436197a2) (w 0x3dc40ca8361061a 0x67c0eb8a450ade 0x15c414a871f0b42 0x75e06e81f70ada))) (q (q (w 0x28ec7e18c610301 0x9a420383371e0e 0x104c15f826504ba 0x1b9c2b68bcd082a) (w 0x16845ac8195148a 0x75e2a381d68303 0xa56134826f0829 0xd8632989090da1)) (q (w 0x15b4638868d16b2 0x1684373819f0052 0xa606e81f703ae 0x22c35182450165) (w 0x3742d080290167 0x3743c18a1c8053 0xc644b7419f8052 0x170431f8c9e83af))))) (q (q (q (q (w 0x1b9c4fb851105ae 0x282c0cf89b106e2 0x1ccc3948a051386 0x15b401489e10e5e) (w 0x270c2e08fe483ef 0x282c4f0851113ee 0x15c40cf89b105ae 0x91601486e70ada)) (q (w 0x3b24522818118bd 0x67c49c899d0ade 0x3740fb86e70ada 0x2cc12280290b42) (w 0xa637185a101ba 0x2e12059c1c512f1 0x282c50089c51582 0xa42bb80dd941e))) (q (q (w 0x15dc50341818b1e 0x10ec4f041818302 0x7de0148f0e833f 0xc3450887f50bb1) (w 0x19ac4538ad317c2 0x170c31981f7170a 0x9160c08f2d0b1e 0xa8218cce571101)) (q (w 0x20cc21b82a917c2 0x406c45388a50016 0x2e1457882b50a22 0x3e6c4e185c30c66) (w 0x245c4f089ff141a 0x163c014824511ba 0x1ebc411400b8302 0x11bc26680450392)))) (q (q (q (w 0x80c12884af034a 0x176430e861f0d66 0x2f8442c8bef1bf2 0x229c45288a915a6) (w 0x3f4c3358af12036 0x163c2e1863303ee 0x170c64841f79e5a 0x27844ff8a0d1362)) (q (w 0x163c0c0800b03ee 0x163c01480dd0052 0x2c6388a048017 0x9d4845400b8302) (w 0x80c12884cd0972 0x17646cb8a650d66 0x406c5f0885917de 0x2b4c45388a51152))) (q (q (w 0x2e1457885c30c66 0x283c5008a070cd6 0x163c01485590ae2 0x282a005c00b07e2) (w 0x365a005c00b0ae2 0x1f8c75340dd8cd6 0x35d20fbcdb70303 0x1f8c3b282e9005a)) (q (w 0x2cfc753889f0fae 0x1b2016c381078a 0xbd452080d704da 0x80e19e803e81af) (w 0x1c1c122c585008d 0x27c2154c7370543 0x13c42df43838a26 0x2f4176440789ca)))))) (q (q (q (q (q (w 0x313a21dc32b05aa 0x1b2232c341033a 0x12fc237cbcd1d9e 0x313c2448487032e) (w 0x88a266c3410092 0x1b20f8c1f10572 0x12fc272cbcd2126 0x11840688489090e)) (q (w 0x5ec0c88081189e 0xd040248e2f01de 0x32c07a40ef8bfe 0x2acc23184cd01eb) (w 0x1242ff81f101de 0x3d423240ef8682 0x744260806c81eb 0x1240448da516d6))) (q (q (w 0x64462780d101de 0x37f2232c34101ea 0x6446f184650032 0x3bc02480f50112) (w 0x141c234848281eb 0x11960bd84e50032 0x3f0c22085070905 0x11060bd84e508ca)) (q (w 0x2ffc72a90710265 0x1394035844108f2 0x6440be8c4f01a2 0x3bc1a0804902f6) (w 0x3be07a86070c0a 0x3c92013c029004d 0x3be1a0804901de 0x35429884c51f09)))) (q (q (q (w 0x313a077c0ef01eb 0x1d9c4f54441832e 0x3be0778c2c88cb 0x3b546eb81ef03b1) (w 0x12407782c50682 0x9ac853820e88f3 0x64423c826d04be 0xb1476a8dd71912)) (q (w 0x7c6024834103e2 0x88c11082bf03b1 0x1e446b5858883b3 0x1c1c1cf8bfe841f) (w 0x9440fe87aa873f 0x7f653786b51bba 0x9460e2863f19c1 0x373223cc65717fd))) (q (q (w 0x353c4f844bf8c82 0x13367db806c8983 0x2c441e284bd114d 0x12c409e8e88897b) (w 0x284a272c6f90dfa 0x32022c4c39b088e 0x144460c45a19cc6 0x16ae1e289ba8b53)) (q (w 0x191e4f7863913d1 0x3ec232bcc67141d 0xd8c38bcd571cc6 0x5dc2ea47838772) (w 0x16a23d7c36906c6 0x2e023eacfd50052 0x5f408647f599c2 0x241426b849690a3))))) (q (q (q (q (w 0x1600280a31f16 0x21e649f802912ad 0x1872474c7451879 0x1eaa248c4910cf6) (w 0xb3c16c830903c2 0x19ee3b78cf90782 0x2662df814f0131 0x24266d2808918fa)) (q (w 0x3c5475780890139 0x28f204ec297033a 0xdfc6b482ed0b8a 0x2f843eb87a306fa) (w 0x2e944538adb03ba 0x7141e28b11059e 0x163249cc3230556 0x173c4194a1182aa))) (q (q (w 0x8f462445cf8a36 0x17dc2444a1980ce 0xf401b8c2f0a1a 0x28760088013001e) (w 0x2b444968a631501 0x2eec442836d0702 0x674186887d0dda 0x14bc6ff81070216)) (q (w 0x3c01b8ab30b02 0x20ec21880110026 0x28dc2a7883c946f 0x30bc2868482946f) (w 0x3c01e8037146e 0x287462f80110026 0x4c0078f6b18be 0x20f250ecc5f0022)))) (q (q (q (w 0xdc5598333164a 0xc340088013001e 0x153c593883c946f 0x4400780371566) (w 0x3c51b88370026 0x3daa41bc0110026 0x24b441e810b01aa 0x20dc43e83250662)) (q (w 0x3c01b8ab3061a 0x21ea41bc0110026 0x2f446ff487b8b02 0x6c2a3887f0b02) (w 0x440078013143a 0x41a41bcc5f106e 0x40250ec0d30332 0x37ec43341018c02))) (q (q (w 0x21fc01b803d0a8a 0x28de0088013001e 0x17041028cd10f71 0x17ec41d81c503ca) (w 0x2b5c16782ab146e 0xcfc1a3887d125a 0x152441e830d068a 0x151443381010036)) (q (w 0xdc01e883710fe 0x28de008800f0026 0xf145888cb107f5 0x250476183170b26) (w 0xe43718ad70556 0x67473386e510fa 0x28dc086814d0306 0x219c41e81010036))))))) (q (q (q (q (q (q (w 0x322443f85450a92 0x3c01e80371566 0x6e41b80110026 0x1b943718581046d) (w 0x436358801b106e 0x35405d88351259 0x3c01b8ab30216 0x42e00d80130022)) (q (w 0xdc2a6810110cd 0x440098837007a 0xf6086821d001e 0x44007810b10f5) (w 0xf441e801b0026 0x3a9c43d410b90fa 0x20ec0f283030fc6 0x44009801b0dca))) (q (q (w 0xc3443e83c5001e 0x24b4167834715ae 0x42c01e883d067e 0xdc757401b906e) (w 0x3c0088013106e 0x3b0a007c03d107a 0x20dc007801b0dc6 0x4616781f6801f)) (q (w 0x302a009c2d11545 0x1c3c5ae88a70dba 0x17e452d401b83ca 0xb143028c16806f) (w 0x14343028488807b 0x43623c839e8217 0x30c3a587691a21 0x1d842a580e701d6)))) (q (q (q (w 0x59c2e585eb03be 0x179c36e83070606 0x79418f888b14a6 0xa820a6c883145e) (w 0x136c2f541678e52 0x37c20fbcaf30d06 0x360210ec31f03ca 0xbb4174814304b6)) (q (w 0xa861d68706846f 0xd1e1ce8e931b39 0x2140418081001d 0x40e41f683648103) (w 0x1b943564083826a 0x22439a849d0c4e 0x91c32a808100da 0x1ce43928083010e))) (q (q (w 0xd1c17981b304be 0x3443c884770196 0x20e1ce833f05ea 0x1b404184c90e0d) (w 0x344065834704be 0x1e4417982f508ee 0x2a32041c39d067e 0x1b425581530366)) (q (w 0x132457782631802 0x2a3a042c39d0e0e 0x2d430d424780ce 0x91c64d806d1a66) (w 0xe7438384c9002a 0xd1e2bb847684bf 0x21639b825f010a 0x282212fc08b07d9))))) (q (q (q (q (w 0x161c64d43ad8b62 0x25b427e898488f3 0x3ffc73744ab93a2 0x1bd226dc72d01aa) (w 0x2a622f3c3390e8a 0xd0455545eb8a32 0x1c3414387108c37 0xc40198dde8ed3)) (q (w 0xba40a18c98906f 0xe0df800311b6 0x87665a8a550439 0x384241dcd2b114d) (w 0x124085483d8a26 0x248429f8ca88217 0x184a433ca87145e 0x220c54388851016))) (q (q (w 0x21ee2e08a1a8c27 0x21f64fa8fad1309 0x283243fc25d0591 0x3272250ca0b0942) (w 0x6b421284b1049e 0xd5c1aa855d0dfe 0x6b63f788391132 0x2a8451084510ee1)) (q (w 0x1cfc1d58412849f 0x320c0f28af4884b 0x153c4b8492d92ea 0x286e2c989ee9283) (w 0x1a5634b8695001d 0x105234bce611cc9 0x25ca51bce9107b6 0x14347914a3b9bda)))) (q (q (q (w 0x1a2c50686d7147b 0x2b242d04a458bf2 0x142c36745a198f6 0x39bc4f24a5b8ca2) (w 0xb045068a5d8a8e 0x49c6bf4a45948a 0x399425180370076 0x1a43458c790c4e)) (q (w 0xaec0078c5707da 0x76c2f98f228077 0x3c01d89b50b42 0xa7c4e3831b141e) (w 0x1a5c01b403b8576 0x10ac2428f22806f 0xdc10885f11cc2 0x1a401d80890c4e))) (q (q (w 0xde16085f90d16 0xdc03684bb0c4d 0x1b3436282c10d16 0x297201bc7470e76) (w 0x17e434586d30ca6 0x28f45068a45006e 0x1be45074037941a 0x13602682208077)) (q (w 0x2a8454386f91d05 0x1332108c8851106 0xaee19a8c77179a 0x19ac50244858992) (w 0x1686190896c899b 0x354a2f8c32112e5 0x3a34bc06d057e 0xf6c1b146c587b6)))))) (q (q (q (q (q (w 0x28f613681d48d9b 0x3c9a522c6331a71 0x285c0404a5d9eea 0x153c4b644498892) (w 0x11842218480942f 0xb2c04386c294c7 0xf841ef800e8597 0x172e2e58cbc8d87)) (q (w 0x14c2294c5290df1 0x3bec06a8bcd088e 0x2a36121836894cf 0x2b8a547c3811f65) (w 0x1b2551c7671de6 0x2aae1b28f9d0296 0x2ace1f283e3001d 0xfb21f5c3eb0e0d))) (q (q (w 0xfb61b4836302ee 0x27444ea87671399 0x1f6c32181fc9593 0x3814320849683fb) (w 0x2cdc1254ad795e2 0x125c319901b14ca 0x13543a987c51032 0x24142ae8b7d015a)) (q (w 0x22a4405885917de 0x328c38681a9114a 0x2b843378ae70f46 0x10f40128b9d0a26) (w 0x266a056c5c1086e 0x1cdc75e41a9859e 0xcf439b86f48497 0x92c4d044d58c0e)))) (q (q (q (w 0x14c226ac60709aa 0x2b7c6154adb898a 0x8e45884ae1956a 0x18a4275862c95df) (w 0xb5c6a48c8095e3 0x1d3c21a877095fb 0x226044825e886b 0x8fc4c584d31289)) (q (w 0x171c0f5423f8d62 0x3394359425f8b82 0x1a4400746b38ce2 0x1d0475e468f8d1e) (w 0x13b40be800e8d23 0x2c462d3800e8e9f 0xb22535c33914d5 0x2c6e2098419051a))) (q (q (w 0xaa2588c5a51621 0x326a592c4791ad6 0x29ae39c83a714d6 0x392a1d7c3af07d5) (w 0x26021f5cbff0752 0x35ac5554b278ece 0x18e44c14aab8992 0xaf41ef84169703)) (q (w 0x9b46238662974b 0x1d1c20c4bb98992 0x166420d4bc3833a 0x8bc3e4881b00f6) (w 0x15b423b441b89ae 0xa6414586d089af 0x1abc00c8bea8517 0x225a145c28b03f2))))) (q (q (q (q (w 0x34ac2a9429981b6 0x279a2a9ce150fae 0x2f9c2d7481b8b26 0x1b8441987e9109a) (w 0x229c38a881b0b82 0xfc14582990aa6 0x15c428685a90dea 0x1b4462c86670b02)) (q (w 0x99c38b8e150db2 0xeac1d0826104d6 0x1c1c0aa806d008e 0x161437286e30e6a) (w 0x99e1e68f50808f 0x9ae37282cf132d 0x1052145c38313c9 0x193c597429987c2))) (q (q (w 0x11e02383838cb6 0x16be4dd83bf1351 0xe244bc7351d19 0x11c2fa8bd78aee) (w 0x264c00989b897d7 0x30064d3897d13b6 0x25ec4db80131399 0x27ea605c991134a)) (q (w 0x26d44e3898b0026 0x15146004c199342 0x2fac2d486011816 0x344c02386030bea) (w 0x186630c88309803 0x2792418c5811801 0x2d344ed4c019d96 0x21cc13389cd1302)))) (q (q (q (w 0x213445288471b2a 0x2fdc5b88b9b0f42 0x18043018d13126a 0x17d437182cf1062) (w 0x99e4188b33008e 0x279a439c51913e1 0x272c4bf896709e6 0x2d3636f86db0a32)) (q (w 0x11c30085f50c06 0xc444084b7197d6 0x20c60b788309023 0x180c0278b3316e2) (w 0x276a5b8c0470c02 0x16a2612c9e70a26 0x302a5b8cbeb16e2 0x2dc43018d1316a2))) (q (q (w 0x11c30085450bea 0x309e1dd8afc9817 0xfaa614c5850755 0x302c39a819d068a) (w 0x302e0238601206a 0x794615c04100fd 0x4c59985b8985f 0x7141888c2f12be)) (q (w 0x170470a8b710c06 0x4e02385f50c02 0x385400984f312b9 0x352418340138b82) (w 0x26444b180e70622 0x38545b881e50026 0x4e02386010b82 0x4c2dcd05912f5)))))))) (q (q (q (q (q (q (q (w 0x4e02386010c06 0x40a482183271855 0x27244be89651326 0x180430185c10026) (w 0x38546058b71008e 0x99c40d8ff68027 0x11c2fa8013132e 0x1fa009cb7117d6)) (q (w 0x17041938041059e 0x25944c990292086 0x225c4e4897d13b6 0x18042fa86030026) (w 0x4e6058b71008e 0x269c2e082d709e5 0x180c4e4897d12ca 0x21460580470c02))) (q (q (w 0x4c39a86590026 0x302c32c89da80ff 0x11c2fa87350026 0x13c418401380fe) (w 0x4e00986010c06 0x302c02385f513b6 0x11c2fa89db1666 0x38545cd407f9816)) (q (w 0x2134689893516a2 0x25f42e0845516ca 0x17d43018b331392 0x302c5b880470c02) (w 0x344c4d3426780fe 0x26e42e084551682 0x180430189c912fa 0x99c03f8c0b008e)))) (q (q (q (w 0x25fc2c9898a80ff 0x1fc0098046864f 0x15344ae401384ce 0xdcc7b7898e808f) (w 0x27746c489da80ff 0x3a133c9df12fa 0x258a1b9c6a30d4a 0x25ca279c967149a)) (q (w 0x3fb44fc416182c2 0xe0412888988beb 0xb2128c3231452 0x6a016c2cf0646) (w 0x25d44d08cf5078a 0x26fa00dc5e1131e 0x263c16789791b12 0x1a8e19e8a148cb3))) (q (q (w 0x1a965048f431db5 0x1cd64c783c51341 0xb32418cb730bbd 0x313223dc47b151e) (w 0x2f2244bcea70702 0x2dea50ac381059e 0x1a1a526c2cf038a 0x354203ac07500ee)) (q (w 0x1c945048e751b56 0xb3c37289f50b82 0x3a2c2c58c9a80ef 0x1c963718a088b17) (w 0x2d5c2c589fd1d62 0x3dc03b84fd0956 0x270423586e513ea 0x14ec571407785c2))))) (q (q (q (q (w 0x1f84426858b860e 0x2d5a547c30f059e 0x2a3c6b289fd021a 0xb3c27e84ab03ca) (w 0xb8403b8f030e6e 0x11ac37289f501ee 0x83c84d40779382 0xcfc27e8c730fc2)) (q (w 0x27d42e08083135e 0x266c041c7370dca 0x285203bca0700ee 0x321c571420f862e) (w 0xb6c3f18b9d0612 0x25c6d588a705b2 0x15b401c49fd8b82 0xc5c4fe89eb142b))) (q (q (w 0x27d46e5868503ca 0x26145048e750dca 0x2a3e46c894b1382 0x32da2c4c5890f21) (w 0x1b8c54741818302 0x60c3e78de0951f 0x1e8c3b28e43199e 0x227c05d81c7037e)) (q (w 0x2cfc82387631132 0x23641c082cf061e 0x2a3c0fd89c11226 0x170403b84d713d6) (w 0x399a3b1c6e513ea 0xdb45c98e9b03f2 0x3d14858863112aa 0x36ac2c982d71c7a)))) (q (q (q (w 0x266c3718a091cea 0x1b944fa85c10ec6 0x2a3c02480771382 0x277a03bc4d713d6) (w 0x26bc06a8be30a26 0x4d20fcccad05ee 0xbde1c883690d9a 0x1d8e5f1851320f1)) (q (w 0x7e447381ed05ed 0x42c41c883a50ab2 0x3bd45358a070ec6 0x3bc4c281e50b82) (w 0x164c37289f51336 0x1dc1a286e31412 0x3d6c75d841883db 0x2fca0fcc3910f0a))) (q (q (w 0xc4469242f794d6 0x1d1403b43a583ca 0x78c0fb87488ec7 0x2134452820502d2) (w 0x1d260f287b90fc2 0x20cc52687dd1d0a 0x17040e285190dc2 0x28243b184ab0622)) (q (w 0x244c0f682cf0dc6 0x11ac37289f501ee 0x35c20f6c07707e2 0xe940f181f702d2) (w 0x1f843dc81e50622 0x26120fbc8a5109a 0x252c48981f711d2 0x282423589f501ee)))))) (q (q (q (q (q (w 0x1b940f689eb0052 0xe8c17a41f780ee 0x1d8e1a28e8101aa 0x1d8c4cd82cf03ed) (w 0x7b44f586e50072 0xc4466141f780ee 0x1dca535c2cf0b82 0x375c3a982bf1fc6)) (q (w 0x6c2547c1b9037e 0x2dac0968a9f041a 0x3240d082ef03b2 0x244c46c878f0ea6) (w 0x686024899b01ee 0x2a3c0d084510ee5 0x225428d851d195e 0x12ac3038739140e))) (q (q (w 0x2b544198a6b130a 0x236416781f71542 0x11ac07b894b1226 0x266c4fa85c10a46) (w 0xe42bc83450ec6 0x1dc0f689eb0dca 0x150c1808aa280ef 0x36ac419882d109a)) (q (w 0x15b44f585930a32 0x27444cd82cf08aa 0x1b944fa85c100ee 0x68650386e31412) (w 0x68406a8adb08dd 0x1dc372860d068a 0x27ac0d485ea8343 0x325c2bb85ed17e6)))) (q (q (q (w 0x170403b89d10e72 0x28241a286e513ea 0x1bbc20c41a98dc6 0x65c08781550432) (w 0xa5c30681a101a6 0x1dc37283450352 0x5be027816e832f 0x5c35f84c50891)) (q (w 0x55403641a1802a 0x1a8c0e88081088a 0x35419f8ded0f22 0x14c403b816f0342) (w 0x214404e41a181aa 0x2761a2819d1d5e 0x6a628c883b012d 0xf144cd82cf13ea))) (q (q (w 0x65c0d086e51382 0x15b44f541978e4a 0x1dc80f4197832e 0x3aea03bc19713be) (w 0xa8c5544197851a 0x2e842fa41a1879e 0x40fa0d8c9f9207a 0x65c20941d980ee)) (q (w 0xc744bc41978832 0x283a0f6c91912c2 0x1dc4b641f7892a 0x3cc0fb870e841b) (w 0x5409a4219941e 0x5e00b8134802b 0x20204fc09f0101 0x4c404040b5816a))))) (q (q (q (q (w 0x32e06580808263 0x202066c0cd0101 0x49c040412b8256 0x2060678080824f) (w 0x31b2067c0290d39 0xa3c5d641358d16 0xa3e2e48490851b 0x1aca151c5c12169)) (q (w 0x1b742e643018b82 0x11263848fd0888b 0xbda237c2cf0b75 0x146c47642f78026) (w 0x7f602e81fc8923 0x6ee6f581bb1ff5 0x17642eb81bf0869 0x1ed40f544358ea2))) (q (q (w 0xb5406082ec892b 0x15de1e3870e8957 0xf2460245bb8cee 0x17d668e900e8b9b) (w 0x1dea34ec56d1351 0x11e226fc4df04f6 0x1a342c38bff1f72 0x1ace2c08fea8d47)) (q (w 0x26c235fc60517f1 0x1afa359c6e30d66 0xf1422646ef8a1a 0x42c2226c323059e) (w 0x2e74486476381b6 0x1cdc83d84fd114e 0x26d433787631366 0x26ac06d89af0dc6)))) (q (q (q (w 0x38545d389768ec7 0x26cc39c82f709fa 0x3ebc4d790b10cde 0x3d4c4da85c1068a) (w 0x1bd239cc9a90a26 0x42c4300883b8e82 0x1d8c05c808290a3 0xcfc42889b30026)) (q (w 0x144c2e08aef131a 0x26942c987391346 0x26a437189b50a8a 0x23dc4d589a70072) (w 0x42c44d985810107 0xc5c83240b99356 0x26d44d18717176a 0x385239cc9ab03ca))) (q (q (w 0x26943d180e30672 0x14ec22a85350e72 0x17045ce8ae30a6e 0x377a29ac9ab03ca) (w 0x113c4c68e151eee 0x3ebc12985e71f26 0x14340f288bd125e 0x1d0430086f5061a)) (q (w 0x1c5c04b869c8a77 0x20c4da89ab0a76 0x11cc2ed453b8172 0x1efc4c68e0f074a) (w 0x213442a816f15a2 0x11542a68b6512be 0x14d4453853b134a 0x25dc04180b90b82))))))) (q (q (q (q (q (q (w 0x444c640839356 0x1bd44d1895f067a 0x20c3018ae901b6 0x4c4d989b50e82) (w 0x13c04e40838172 0xe9657480b99f5e 0x1132041c6e30105 0x1b745d4444d8cde)) (q (w 0x166c55745359492 0x20e37280828a77 0x186a34ec58f0b7d 0x375239cc19d0e8e) (w 0xe245dd47638b32 0x5a2476c31510a3 0x20fa47bc315059e 0x177a341caf30d06))) (q (q (w 0x20fe3b784bf038e 0x2c42486c2c11ca1 0xa6248cced916b6 0x31444b44299832a) (w 0x2d44538eb50fc6 0x2dc00b80150e22 0x3e741b486cd0772 0x206c033826f04c6)) (q (w 0x135c40d847b1aba 0x27e44cb86310e12 0x17dc28186ce92bf 0x26be588872292db) (w 0x10440cd82c300d9 0x2a3e3a38bcd0826 0xc744b5c63912d5 0xc744b84a9f9702)))) (q (q (q (w 0x26fa54fca9f1312 0x2a8e5c08639062e 0x2a8c4c483171389 0x2aa62a588449547) (w 0x21147d7816f1c0d 0x2a8c54f8f1f063e 0xc444cf4aaf9312 0x273a557c989155e)) (q (w 0x18e44ee49cf8c72 0x2e041888b6e95b7 0x2e478f4b41955e 0x27ca05ccaa3153e) (w 0x18e432589470bea 0x2dae1d18e6e96af 0x2a7c1868f890f22 0x2abc05c88451546))) (q (q (w 0x152c4e740b99682 0x18e4325877c953f 0x3c15e86d09547 0xf8475f4aaf8d2a) (w 0x1a5407f8aae9683 0x15344e740ff8e8e 0x2dc605c8bba955f 0x1aba5b9c63913e5)) (q (w 0x3c825cdc6d118b2 0x140c2444ba18e62 0x2eb62ab896a8a07 0x2f264aa85f7153d) (w 0x1044b590111e69 0x9ec167820916de 0x1a044e78d7b03c2 0xf4c16b870f205a))))) (q (q (q (q (w 0x2f2407f4beb9af6 0x2d025f9c9550c62 0x4941b24b418b4e 0xee41e6902d1d22) (w 0x2d0432b8beb1672 0x220c3b08a87145e 0x243c4a386ed1116 0x142c161863900da)) (q (w 0x1b445c080b90a1a 0x18c43a38d9f0d9e 0x1bdc2f089550d62 0x2d065f981571792) (w 0x1d1c360850b146d 0x163c2df86c1832a 0x2a1c515870d205a 0x25543a386671106))) (q (q (w 0x2e43764a37832a 0x1a4c32b8a3717d7 0x1bdc5f98b4112aa 0x1b642868a9e946f) (w 0x18c43a38a37058a 0x191a51bc9551792 0x151c04b8adb0ada 0x2a7e51b8c430dee)) (q (w 0x2a7a5a0c2af07f5 0x28de51b8c351582 0x1bdc51b86e70cad 0x28dc3728844946f) (w 0x38c5574a378dee 0x2e8254fcb6f0672 0x183c3684aaf8a0a 0x2f265ad869b0a1a)))) (q (q (q (w 0x2f345f9c31516dd 0x3b14563850b0dda 0x5fc388800f114e 0x186c2718d530772) (w 0x1d1c0ce858f058a 0x1bdc32b863112aa 0x3c0be8a1c89c7 0x1b4416182bd00da)) (q (w 0x1434282860f009e 0x39ba0bec7470a16 0x2b4c333817d119e 0x1bdc32b84e30172) (w 0x163c2a38adb0dd6 0x18c44aa8a370e8e 0xf7c30d8bc882fb 0x18c40be8b11057a))) (q (q (w 0x25543a386eb146e 0xdb45b8417d833a 0x3c1f082990c36 0x39bc161819d18ba) (w 0x1d1c0be8ed90a0a 0x1bdc2a38adb12aa 0xdb414d841489c7 0x183c5dd86d11736)) (q (w 0x255431886f70172 0x2eea14dca370dd6 0x354c1b68bcd17e6 0x1ac16184e30536) (w 0x2b6c0be81a71cde 0x25543a3819d0a8e 0xa6e2ab89ce82fb 0x181414d44e38a1a)))))) (q (q (q (q (q (w 0x25ac3a386310db2 0xa6e4aa82c502fa 0xa6a30dca3716e5 0x25540be896b09c6) (w 0x138e0be8bac8537 0x2d5a5b8c50d1ca1 0x2fdc30d8ca3163e 0x155456d4b57946e)) (q (w 0x5f60be896b1cde 0x5f446786671751 0x294c27189cf0a1a 0x2e0405c86ed1116) (w 0x2fdc31886f70536 0x25543a3861b146e 0x1d1c1628b7082fb 0x5f437188448537))) (q (q (w 0x29ac3a444e38dee 0x2a7c467c2cf038a 0x243c4b58b810172 0x18e432583a515d2) (w 0x21141f8861b0d62 0x138c32b895502fa 0x15144e744e38dee 0x21142718adb1c3a)) (q (w 0x138e4aa86f702fa 0x25aa487c6e30cad 0x29ac3f04a9f8a9a 0x2dce0f28a6b9bbe) (w 0x2e6e2718c43012d 0x2a7e4aa80db153d 0x294c4548b9b121d 0x2fdc54f8b8116ca)))) (q (q (q (w 0x1bdc30d8455146e 0x191c51b8a14921f 0x1bf2487c6f7121e 0x243c5544a9f9b5a) (w 0xf2482f490f8dee 0x17a414285e49553 0x138c18d8c34850b 0x2eea5d6c6ed1737)) (q (w 0xf245518bc9870a 0x186c3418dbd0c92 0x222c5298a3717ee 0x220c54384e3186a) (w 0x10c5a04bf3975a 0x188c3b88aa30f9a 0x255435890091ba6 0x22343b28b1f0c92))) (q (q (w 0x2eb44418a871b7a 0x2fcc30d84e3186a 0x294c51b8bf70d06 0x2eb44418a871116) (w 0x2a8e5cd81fb0c36 0x2a8427187fb1869 0x57a58fcbad110a 0x10c38783fb0cce)) (q (w 0x2c7c3418b570792 0x18c437b8aa30172 0x30d430d8a3717ee 0x222c529888509c6) (w 0x22343b28883150e 0x273c4aa850d175a 0x1fec5ab4043921e 0x9c34186470ec6))))) (q (q (q (q (w 0x2a845298a870086 0x2eb4442888b1106 0x186c51b8bf70dee 0x10e2718c350dd6) (w 0x15542df819312d5 0x1cbc48789cf0a1a 0x1bdc021865712aa 0x1a64737800f15b6)) (q (w 0x2fe448686cf1622 0x195c318850d0e5e 0x273c30286f70086 0x1b520afc955121e) (w 0x7943338205053e 0xdb417c81b91752 0x186c5fb86311776 0x294c3b080b91702))) (q (q (w 0x28dc0af8beb1116 0x1cbc48789cf0a1a 0x1bdc021865712aa 0x2cfc5b740b981aa) (w 0x2fac4428aa10172 0x1bdc2718c3502be 0x2e62a7896b1f12 0x1bd40afc2151211)) (q (w 0x856300850d0db2 0x3dc2718a370c62 0x21144aa890f139e 0x1d041e4c6f70172) (w 0x1bdc05c884512aa 0x180419f883a8c37 0x25ac48789cf12aa 0x1bdc05c88450c36)))) (q (q (q (w 0x83c06d8b808c8f 0x30d44aa864716de 0x211430d896b09c6 0x30ea271c6f70172) (w 0x794613461b978e 0xc4418e895c8c8f 0x1bde5df89dc8caf 0xaac4ad82d71495)) (q (w 0x1f8c3b28c7307ee 0x243e1b88899113e 0x26424aac5191b41 0x410480a4047808e) (w 0x1f8c1838305078a 0x223a4b5cfd1114e 0x350c7b3807d1f1e 0x7dc22f488f8106))) (q (q (w 0x265c7c6801a88bf 0x9444c5401b931e 0x260c18b8534939f 0x1f8c5ce89bf13e6) (w 0x3ea475588a70c6a 0x3fe459449838bda 0x260c80a83c5203a 0x271c4e78a089307)) (q (w 0x9444c049bf941e 0x78c4fe42518ece 0x1c2400d49cf83ca 0x28de52a8a488037) (w 0x304c227810119e9 0xc243f28a5315c6 0x1b8c4d0873501ce 0x25744c78f8d008e))))))))) (q (q (q (q (q (q (q (q (w 0x25d44cb81e50096 0x22346e747e58dca 0x165c5694aa38fd2 0x16543bf4adb8cea) (w 0x3944944b1f8b22 0xbca494c7630ef6 0x176a0cbc3a7032e 0x1cdc0864b29886e)) (q (w 0x2d5e10789bc9683 0x1c92079c0f313f1 0x1b8c77847258bda 0x2dbc2f68ff696df) (w 0x27a2392c6e50e4a 0x17b25b7c9eb0cd6 0xd1c50745ed8dca 0xb3c3524b818052))) (q (q (w 0x2e6e2b684c08d4b 0x2eb65018bdd1411 0x262c2f38a4d1341 0x26825dfc5c311d2) (w 0x18cc4c58a4d115a 0x22b650185c31412 0x22b42fe86071c35 0x280c50487250c66)) (q (w 0x18cc5df80fa8bfb 0x280c50485fd052e 0x2141d640fb8a46 0x1b9412584d51342) (w 0x148c14580fb1ec6 0x17ec30385b08497 0xeb6042854513ae 0x17ec3038bfd13f5)))) (q (q (q (w 0x1a9450480fb075a 0x280c50483ad1342 0xa2c12580fb0a46 0x148c5d68b81141e) (w 0x92e042808281f7 0x3ee07d858113c9 0x3ee07d8bad141d 0x9340d282db0631)) (q (w 0x2ad44f884c10926 0x3c7c26b8a61046a 0x275c4c584d5141e 0x27ec2e48b07147e) (w 0x280c50487250dca 0x2e745f088e5123e 0x3ec44d885d1132 0x28245c389c681f7))) (q (q (w 0xc6622e855c849b 0x1d0459182c70db1 0x1b9448443ad8a1a 0x1d04300845d8096) (w 0x13bc76045b18a1a 0x18b2213c4270116 0x351435786bd04ba 0x17ee76084070952)) (q (w 0x17f604580870b59 0x15b473785bf0bf6 0x111c2138101020a 0x1bd428686e30886) (w 0x1d0430086e50b62 0x14c408180d8884f 0x1d0437a850d084e 0x4212081c5b10c02))))) (q (q (q (q (w 0x35fa213c7170aa6 0x1abc21383ad0ca2 0x5fc0bc8ec10cce 0xfc2d485ad010e) (w 0x1cb437186e50072 0x16fc276858f0206 0x1bd42d880d9020a 0x38643a0850d0c02)) (q (w 0x3064333842681b3 0x16b404383f31d82 0xb1a0bcc58f0b52 0x31ac0458c5b0112) (w 0x112c3c481790032 0x6642df8067204a 0x1b9401c8a110b1a 0x1cb428680130dc6))) (q (q (w 0x40c30087410b62 0x131c812410381b2 0x143406c810300d6 0x369206cc6010e82) (w 0x5e663e81038dca 0xdb45c983f3001d 0x2a847f386fd1306 0x1bd401f8fd1114a)) (q (w 0x260a0ccc45f0b1e 0x101c163c03f0c4e 0x1bd422f819909d2 0x66606c86e300ee) (w 0x20c1d6c07d0035 0xe7c223c03f07e7 0x36437a86e30332 0x12c6bc81050dca)))) (q (q (q (w 0x117a0bcc6f502f2 0x16042344199858e 0x1cb403b8199058f 0x40c27384ef1212) (w 0x122c24484290dca 0x1b8c0bc85bf076e 0x206a0bcc6f501b2 0x109c57e832703ca)) (q (w 0x16fa0cccbf70106 0x21c08185ad020a 0x1e0c0cc83ed0116 0x326c13185a90e4a) (w 0x2ffc2b885810b0e 0x3640bc830d1ad6 0x1b8c37a872d007e 0x5e61288fb4820b))) (q (q (w 0x38ec447834f07ae 0x1cb4371810508be 0x117437280d900ee 0x3e8c2548890820b) (w 0x1404283865d1aba 0x364c17c4199858e 0x642218247147a 0x197c6ae42519ad6)) (q (w 0x66435384790896 0x35ac28386e304a2 0x243c6dc41998dca 0x20c6a181b11f6a) (w 0x160432e88910f5e 0xbe41318d930f06 0x1b8c1238a3d00da 0x10b400c8d6b0c62)))))) (q (q (q (q (q (w 0xd240cc848708ce 0x1bd418680d90dca 0x12c08285010a0e 0x1e0c11c8fa88333) (w 0x160400d82630b52 0x2d041d08bf70cc2 0x6c63718bd707e6 0x6c422f81791c75)) (q (w 0x141c37186e5007e 0x1dc37a872d020a 0x1ada0ccc0d90332 0x1b940bc41b18c36) (w 0x3814690417981b2 0x10c42158fa709c6 0x150c041844f090e 0x25ac5f08b0f05ae))) (q (q (w 0x30ec28c80e7114e 0x160c712806d0b26 0x4ca11cc0d90dc6 0x1b8c19f8e250a92) (w 0xcfc6bc823901b2 0x1bd418681790036 0x66408285010a0e 0x6c20bcc0d90dca)) (q (w 0x5e44e289890556 0x2fc20bcc10509ea 0x26ec4bf85ab0556 0x5e608284f502f2) (w 0x121c1cb8d791c75 0x40544c0842b012e 0x19bc6d1862713ce 0x199c2f680f319ce)))) (q (q (q (w 0x41428086f502f2 0x36437186e50332 0x25c0f2906482f3 0x26144fa89eb01ce) (w 0xc340bc820d1cea 0x36437186e50dea 0x189c215848682f3 0x35e45c986ad1b46)) (q (w 0x3ec6a1803f0736 0x1bd406c86e302f2 0x66408285010a0e 0xfe3728a150dca) (w 0xfc1cf82a9088d 0x1b8c37a81990dca 0xa2c60c403f81b2 0x26fa0bcc3ad020b))) (q (q (w 0x26840ccc6e30b02 0x12a211cc0d90dc6 0x91e314862d09d6 0x67420b83b50825) (w 0x18043484251868a 0x262c42f8a09058f 0x66408243498106 0x4c5eb80fb126a)) (q (w 0x17841708349141e 0x4c5a080fa820b 0x283c1708f7c8333 0xd3c0cc82c70693) (w 0x179c4d085e1020a 0xfe37289fb007e 0x262c507885f0691 0x24d450486e513f6))))) (q (q (q (q (w 0x41601f860101f6 0x2d04041823902f1 0xb8408289bf17ae 0xfc30080fb0dca) (w 0x1d9468a88de820b 0x10f421b82db17c2 0x36bc7088899113e 0x255c48f828b0076)) (q (w 0xaac507863f0b82 0x10ba01dc9e5062e 0x32c218844f093a 0xec4b98daf00ca) (w 0x27ec4c585c10072 0x15fc50780fb1412 0xbcc0a88a430486 0x6e43798ff51482))) (q (q (w 0xc5c1518ae10cce 0x27ec0f289c71a86 0x283c31f898b0dca 0x4144d080fb164a) (w 0xee01f86011412 0x674630856d1249 0x239c1af83690d9a 0xce4287839103f2)) (q (w 0x20cc2b6887282f3 0x136c4b980af0fc2 0xdb46e88ab4815f 0x22c444c86ff1082) (w 0x2bc01c828b0982 0xce40bc808305ae 0x2c94507863f0076 0x3ec08289a103ca)))) (q (q (q (w 0x170401f86011412 0xee37289fb1316 0x6141c2831707f9 0x207c410877b0ee2) (w 0x8fc33984b3008a 0x2fbc3b2824d0d72 0x239448f889b113e 0x283c31f89fb12ae)) (q (w 0x262c50489c70556 0x1bec1b686f0807f 0x34642eb81b9007e 0x282431f85c1156a) (w 0x26844c5846b141e 0x1d0439b8745137e 0x2cec37289fb0076 0x282439b8a0f0c7e))) (q (q (w 0x19201dc03b0e82 0x275c37289fb08aa 0xd4a01fc6b10076 0x56c12481390462) (w 0x5443cd87c90762 0x60c083874b0eae 0x7841fa80e101d6 0x25cc38b8b6703ba)) (q (w 0x1ffc0ae8b0d040a 0x211c3b08a2f0fd6 0x235c3ec87d315aa 0x268415581c50646) (w 0x2c9404189c706da 0x1cdc5a0893508f2 0x239448f803f141e 0xec4eb898b009e))))))) (q (q (q (q (q (q (w 0xfe35880fb0c22 0x37ba032c03b1ed1 0x24744e3884d15aa 0x11542a68973013a) (w 0x283c02789a1038a 0x282437289fb0026 0xec4eb898b007e 0xfc0b78eee807f)) (q (w 0xee01d89d700ca 0x351a01fc5930b55 0x28c3a840658b26 0x125a057cdaf0a5a) (w 0x205c05784af086e 0x1da433a81631442 0x2264413870d0e22 0x18fc37c8893150e))) (q (q (w 0x224c40280af8abe 0x152410641058a52 0x54669889208273 0x5444fc80f310ed) (w 0xb5c01d83cd0272 0x58e23289ee82a3 0x5440c2c81b0b26 0x16a40bc81330106)) (q (w 0x1d14372803905ee 0x27ba0a8c03b0672 0xe440d85930ece 0xe1454f41e18076) (w 0xf1c56641898312 0x6220fcc1e30d0a 0x7e43bd876f1cea 0xcb42cc85970f16)))) (q (q (q (w 0x281c4fa84990b82 0x252c4c2820d13d6 0xe40f0891311b2 0x4cc01d81511f6a) (w 0x18fc0828af88313 0x279c46889431216 0x19ac079866f184a 0x45448241058266)) (q (w 0x207c410877b0ee2 0x190432184cf008a 0xaac5c381f90d6e 0x26244f789f9163a) (w 0x2be4470891b12a6 0x2e74550880b17de 0x1c3445388a51152 0x4cc0c481d9020a))) (q (q (w 0x11ac01d80391f6a 0xfc387403982a2 0x1b9401c403f8e1a 0x41600c82468073) (w 0x25fc4ca85b71351 0x171c16e88b0822b 0x7862c480088313 0xd6211cca830d71)) (q (w 0x4bc528423f86ea 0x80e101803a848f 0x93603580670b19 0x2f0c20b8d6b1d89) (w 0xb1e15e8747033a 0x108217bc73f192d 0x17e46cf4323883e 0xd262a58936865b))))) (q (q (q (q (w 0x34ba1a9c76712ad 0x1b8c4ab43599542 0x195c189895a872f 0xd0452e43a185c2) (w 0x245c46e8a22875b 0xed65d28b108763 0x13021dbc4e10855 0x271c5138899059e)) (q (w 0x170439b8745141e 0x28a46a989c687af 0x25cc507826907e7 0x15342c08e6f1ad6) (w 0xec1eb8b8b1126 0xfd64fd85c10c62 0x17642a681b91475 0x3572210c8b11082))) (q (q (w 0xb5c4da81990b7a 0x1704318803b0842 0x6e41b68ef68333 0x210444985d90df6) (w 0x26840cc89fa884f 0x15b4504887307ea 0x1bd20ccc6e513ae 0xec3a086030406)) (q (w 0x26d42de8e6e8407 0x283c31f842105ae 0x21cc0cc803b0552 0x80c50489d70ada) (w 0xaa637289fb0b82 0x283c130825d07e5 0x15344b985811cde 0x224c54c86670c52)))) (q (q (q (w 0xaa44d08b8b059e 0x1b9443989fb0b82 0x66450489d70076 0x6662b6820301f6) (w 0xaa431f83d71341 0x1cdc50786e513f6 0x15b41018a090332 0x11dc14541999ed2)) (q (w 0xc0424b852884bb 0x1d4c5f78819163e 0xb6421e84371136 0x36bc37c8bf505b6) (w 0x27c42138a731162 0x255c4f2847704ba 0x18fc2e088e5123e 0x27ec50484d5141e))) (q (q (w 0x1d0407d86110dca 0x181c4d0833d0dea 0x2da207dc03b0332 0x37b42138973145e) (w 0x39bc72f81d1136a 0x1704504863f01f6 0x1b9437a89fb0e82 0x271c30389a1067a)) (q (w 0x66426a8a0f11d2 0x2e6c44c40fb8076 0x271c07d82cf144e 0x283c504863f11d2) (w 0x1b944fd85c109aa 0x80e0cc803b0406 0x224c3728d371715 0xe04101825d0dfa)))))) (q (q (q (q (q (w 0x13544e38a0f01f6 0xee01d819911d2 0x1dda07dc9e51e7e 0x1bf437c83850c92) (w 0x129c7d38b588333 0x97601d8fa48407 0x2c72145c3371785 0xab2154ca0f1e9a)) (q (w 0x35449143d7958a 0xfce2a3854f1276 0xfea130c26117fd 0x22343b283f5878a) (w 0xcbc04980910dda 0x109e372894e8843 0x10b63768a7f19e1 0xca46528a7f14f9))) (q (q (w 0x24ac0fd86e5129e 0x10843738956885f 0x108649986e5129e 0xfcc49d857f1ec9) (w 0xc7c21681b90a8e 0x10bc21086e5129e 0x10862718bbc87e7 0x33121d3c3a72089)) (q (w 0x14402a83f31df2 0x1bc038805300e6 0xe5a216c8010f76 0xc5c2169009078a) (w 0x10be19c80e2885b 0x13c04e854d1245 0x24cc0fd842f126e 0xe94491442f885a)))) (q (q (q (w 0x24ea223c9370a9a 0x248c2a480e714d6 0xc440f284471f5e 0x14402a83f3198a) (w 0x1bc038805300e6 0x10b4499842f1256 0x33143718352885b 0x1cc028805507e6)) (q (w 0x252c037807100a6 0x2540d84353885a 0x2ea20d8c66f0126 0x2df44378b9d0b82) (w 0x254c009894b0cde 0x1541f98cc506a6 0x1c4029807300a2 0x3a7a1a9c39700de))) (q (q (w 0x23c376888b0ec2 0x1541f98cc50126 0x1c4029807300a2 0xc7c1a9894f00de) (w 0x2df2047c353129e 0x24aa1a9c66f1536 0x248c49b80ef062a 0x23c493854f0a96)) (q (w 0xfce2bf82ba872f 0x37b4216c1d11cdd 0x24ac2a3893b085f 0x24cc19883251246) (w 0xe5e0478927072e 0x254376863f0471 0x254a11cc3970126 0x151c49d82390b02))))) (q (q (q (q (w 0x111e555839e8473 0xd04463445d8e7e 0x49e093806c88bf 0x10bc49582cf10f5) (w 0x151c28c89231276 0x21e43738cc50a9e 0x154028805312ae 0x249c039807100de)) (q (w 0x248a233c397011e 0x249c2a780b7185a 0x15fc7488365011e 0xd2423383c51266) (w 0x2aec804416d82da 0x14e46c344899ef2 0x24ac763846f0ffa 0x1ce421789531266))) (q (q (w 0x151c491893b1a26 0x23c49380910a9e 0x1b9c4ab816d072e 0x25c31f87b088df) (w 0x220c5f78a870d72 0x151c49d86ed1116 0x2561cb8093012a 0x1b9c4ab846f1296)) (q (w 0xe5c1a9446f82da 0x12661cb8ab886a7 0x24cc38786670079 0x126440088a707f6) (w 0x331423383531296 0x14c0b6834908de 0x1bc02a809100a2 0x249c049807300e2)))) (q (q (q (w 0x37da0b6c397011e 0x1266491846f8682 0x5b437583dd0dd1 0x12261cb84888983) (w 0xee426084cf9266 0x7c426744c182da 0x17fc04a894b0be6 0x152c2a789371246)) (q (w 0x249c26086e712ae 0x5b60b683b9011e 0x248c4a585f303e1 0x255c1e6854f012a) (w 0x17fc0b6892f0dce 0x34a204ac08f124e 0x1f8c5438ca90a72 0x24cc80488010ffa))) (q (q (w 0x255c1e68397012a 0xd240b6892f0dce 0x39bc15f847c812b 0x6746168da902f6) (w 0x142223ec0490682 0x199c4a382bb0ca2 0x341451581871256 0xb145998a8712a6)) (q (w 0x1bb449988851106 0x252c30283970912 0x23c49383cd06a6 0xb142aa8498830f) (w 0xd4c4a5808f124e 0x152c49b81871276 0x14402a8095198a 0x1bc038805300e6)))))))) (q (q (q (q (q (q (w 0xf34267816d125e 0x21ea0c3c16d125e 0x24bc28c82d7072e 0x33140c3835390f2) (w 0x144029816d012a 0x1cc038806f00aa 0x5b6162846e812b 0x1a640078d6b0531)) (q (w 0x2fe401e829b058a 0xfd20c3c6050a1a 0x24e1cb80930122 0x1bea1fac505001d) (w 0x220c5508a871142 0xf41a4446f910a 0x1b9c4ab80931266 0x1d94345808f124e))) (q (q (w 0x252c1cb86ed111a 0xdb43a643498472 0x2d7c69a8489125e 0x22343b28883145e) (w 0x76c1a481b50dda 0xd8a244c397012a 0x126604a8349036a 0x6d424c83951485)) (q (w 0x2a1433384891266 0x2540ed8349198a 0x1c40398051072e 0x1266029805500de) (w 0x24ac1b48147213d 0xc0c63782cf072a 0x249c24c83b9025a 0x1bb44418a2f011e)))) (q (q (q (w 0x199c0da82391296 0x76c1a48cc5150a 0x1cc0288397012a 0x14c02a806f00e2) (w 0xd4a096c4891266 0x3314096892f1be2 0x28bc04a81db0692 0x1cc02886ed1106)) (q (w 0x14c02a806f00e2 0x146443c412d872e 0x24bc16b8df11066 0x170c04a81db072e) (w 0x1c403980510efa 0x51e029805500de 0x105436b819507e9 0x1ce449143498e8e))) (q (q (w 0x252c04789270a9e 0x1d9404989330472 0xe5c3768467111a 0x39c145892286a7) (w 0xc24167892b0722 0x51c1a983b90606 0xb144428883145e 0x22343b280931266)) (q (w 0x4b423382391296 0x249c0ed83970dda 0x1a5a049c095011e 0x24c21340958b0e) (w 0x4b43b38cc4825b 0x14c039805100aa 0x252a0a3c06f00e2 0x6c466242398ece))))) (q (q (q (q (w 0x1cc0288055025a 0x6c6037807100a6 0xd4e04986e3129d 0x252c1a981b112ad) (w 0xe5e049894f0026 0x24fa0d8c1b11295 0x24c4a78397068e 0xc3c1e28a9e872f)) (q (w 0xe5c4a983810122 0xe5c0a389528123 0x246048892a828f 0xd4c4ab80db0471) (w 0x253c04789271246 0x1540968cc50126 0x1c4029807300a2 0xc3e1cb895300de))) (q (q (w 0x23c49386030361 0x255a0d8c093129e 0x24c4a786e3028e 0x24cc19e8090828f) (w 0x252c048cae91076 0x6c40478927028e 0x24c4a786e312ae 0x23c0488926828f)) (q (w 0x24c4a786e312ae 0x153418740918472 0x24dc30380908363 0x254c0a388790362) (w 0x253c0968cc5072e 0x1cc04789270126 0x14402a806f00e2 0x17bc165405180a6)))) (q (q (q (w 0xfe23b803e80a7 0x39f202ac8871371 0x102c111822503de 0x64471f8afe80df) (w 0x27ac00989ec80e3 0x21e04383ec80e7 0x4ac092849d00d9 0x125a047c243047a)) (q (w 0x24620e88170c72 0x23ea049c2d91e01 0x23bc2868ed91b9e 0x150c2c7842f0c16) (w 0x214c52988071116 0x23fc48188eb15c6 0xd42a585470a9e 0x241c28c80330062))) (q (q (w 0x4962f086eb004e 0x23ec096c73308f9 0x1bac2f0860b17be 0x181476c8cc6828f) (w 0x164c48f81470a1a 0x201c44585430b1e 0x23ac571885314a6 0x151c2a788ff1206)) (q (w 0x146409288f30a96 0xd43758027120e 0x9e2f080330062 0x241c28c85930a85) (w 0x247c3b3891b068e 0x9c48b80310dc6 0xcc5718853100e 0x1b8c01d4125806a)))))) (q (q (q (w 0x14642a181478b26 0x2b8c42988070062 0x9c48b80350066 0x6c42b689068363) (w 0x180447f85451206 0x9c48b81251226 0x4962f08a14804f 0x245c2b685471205)) (q (w 0xd45714125824a 0x1cbc36741b18066 0x2e4489868d0a1a 0x246a05cc6310c7e) (w 0x23ca05cc0b90b02 0x20cc1b682e30f22 0x2a84376830d0df6 0x170405c85811236))) (q (q (w 0x222c2a18593123e 0x21344298a53100e 0x153c47f88eb0362 0xd42a389030a96) (w 0x241c28c80270062 0x18642a14027824a 0xd40138917028e 0x241c28c80330062)) (w 0x57c36b4027824a 0x1b9448540358dea 0xb9804e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419241834482153723785581903619685368332292),(2,856754247476720975063967506451),(3,15089733908562725355524),(4,76170185867533629189955737),(5,9150666053128334041212),(6,11806208974138999431207),(7,13825851550),(8,572025876515299353),(9,16980582641),(10,981874339568910491),(11,981891931754954907),(13,72544035543941752653078580),(14,13577312604388932247600),(15,145140366901257),(19,843783),(20,2089179),(21,37782916652445147639250992),(22,572025876515299369),(26,42540346781867655781002944210041045144),(27,76775940216086230847529086),(28,628949711471168430466410127528),(29,17047691390),(30,1085498365570457769),(31,14094433985182431174766),(33,1053912140182659181),(34,1513254010252525640),(35,109963243618356),(37,11275534473),(38,70125077064033227263738008),(39,13423149193),(40,17),(41,39881687943916750231799607849148293256),(42,116561655889984),(47,15089778950057228369924),(48,71637525696214962529476771),(49,954869236425367636),(50,572025878260228155),(54,13691617436),(55,5213153742139295092640780224110728),(56,60755680641623363023003801),(57,1139530560546144346),(58,13503521126143666995231),(59,136905305038960),(61,14942214005766452543494),(62,1080956278068961333),(63,105565197107257),(64,959373385405841557),(65,16711630906),(66,139104932552885),(67,9371810783939551117471),(68,139651869835455),(70,131954281685163),(71,8670884048183659585691),(72,118781573954090989240541253),(73,1787965339372404740),(74,77380587426678003687825561),(75,210015244476478),(76,9445732879218662162584),(77,12080996517),(78,1121506271331295368),(79,13020446739),(83,10182981076687983411221),(84,1270064574820999191),(85,11437553313642279329817),(86,1042383900642491039044491452485),(87,31606389174760843256802043914653431953461960818692),(88,126033542186047456325828627),(89,864783491727269925),(90,106663500800149),(91,1269911),(92,2039815),(97,255037108223340089959562477572),(100,10182981046451145187346),(101,873797844385079445),(102,959373384130699413),(103,140203772371034),(107,71636714043979869497786549),(108,1121528811856855208),(109,136905372278937),(110,1630372891680661578),(111,116561118691392),(113,1121528811856863416),(114,117572721930475793989894150),(119,905329640121639065),(120,8855491114250145751124),(121,9372081028507380973679),(122,959372835650085017),(125,17047388286),(127,8892393620598915866782),(128,1121528811856904328),(129,9187523498183942021256),(130,8707921668563799457955),(133,1085478024403820697),(134,140754468823227),(137,3800470677032324710441),(138,72543592795062385859616858),(147,7527145383217088184475),(149,873801142920011931),(150,9408798854826373226649),(152,986394983572717723),(153,9372081028507381694548),(154,1085496718316355740),(156,136905304703061),(160,11806208975238511067165),(162,105563922063512),(164,1085498367852109997),(166,933443363685967659325257203716),(168,76775977105058131705503912),(173,1297054836503805975),(174,195717969240100),(176,9372081028507381202968),(177,9298239996915474030682),(179,140204713017525),(180,14094708658021329158175),(182,8892235973167320187033),(183,9187437925391297478809),(185,9445737374571684036767),(186,1144019871287533726),(188,77380440014855000529739944),(190,1053948424066375789),(192,562985691710398502),(194,9298240003518650900575),(195,9445881516148911513769),(196,227054654545955),(197,1297054836638056472),(199,75264192596203144687984833),(203,633901773527511777319536885920),(204,122417759324462913700364292),(207,1117009269243183173),(208,38387564232380471254048809),(211,9445818455308767862937),(212,572013783632298034),(214,38365811911278547342337491973506324064248415698948),(215,126034132481866612198375459),(218,15436439719),(221,4612172441275964235818),(228,10773132750418941878306),(233,9372081028507381203029),(234,94569275629730),(235,1116976278525190201),(236,136905305522288),(239,1612349146650714147),(240,76170185867541875527164057),(241,1612358492499599401),(245,10847144907794660253730),(246,105564391800889),(248,596757225156414555084433989785),(249,95668787273890),(250,126455112851618),(251,1144052856703123519),(252,572013781887344681),(254,61151708623732728287013357033615392772),(257,1062978719374139579),(262,136905304703000),(263,68723839246377),(264,13909989084435449741374),(266,633900564638779330911868027032),(268,115461787854225591015276647),(269,13355951675504417628234),(270,4686017989107922722857),(282,13355938164705535516714),(283,3434483558739981813447591262246866852419600388),(287,52178243255080958149180773441946755098),(290,16980091061),(291,986394433884217503),(293,139104932503610),(294,138553096569005),(295,69288544774621746732807429412794449924),(296,633901471628098270287885664409),(297,9187523498183606452417),(298,11806407135271382786080),(302,17047445630),(303,1324112719359836199),(304,16980091051),(307,594281949503887117150310776882),(309,136901278089267),(315,1914091971288031279),(318,29621708139352918277373974),(321,115463336817676664395079716),(322,1612345298024710191),(325,8892199941622327541913),(326,1157557611157397679),(327,13355929156956256428111),(328,109961364021317),(330,9445800424966601416864),(331,136904768495769),(332,9445881489759759892639),(333,1085497266058829993),(334,8781505959233354866731),(336,1153060608666935469),(337,4169459615997910065193),(340,108208232936534519982293062),(342,11215908654132681343016),(343,11216124826914795126824),(344,11216124835161333678124),(345,11216124835161333661736),(346,4685981960308353646633),(347,1071985916682657967),(349,959378883769442473),(355,8892267498365718487193),(356,1080961229026328744),(358,4686036004055584063548),(367,8892389092256921264297),(371,856739739813442738857416294421),(379,139103993241793),(383,124834799207891881519792151),(384,13578415989046484197455),(396,57491179856237417447110948767997771780),(401,229252805451826),(403,1144034163394601000),(406,77380144857966264375058601),(420,596759038581978912332809896110),(421,74961259993876903796998308),(424,4685981958111276613694),(428,1878069771674017845),(431,1121502422705283220),(432,9445818464107142906029),(441,140203773485214),(444,117279824591127128993562628),(449,16980517101),(453,1541621604640814286542195166150660),(455,2515206976177037316018260806860804),(461,112162871140533),(463,140754468831419),(464,92369177747509),(466,136905372475545),(467,1139547607875887268),(469,139101912703165),(470,1117002671704187049),(471,9445872508402115453085),(472,5030334710891531416292169246457872),(473,109963646017594),(474,77380661380303977748824224),(475,119860794843333),(484,1153050155856797721),(487,1720444884227678255),(491,945878073062303178507988336680),(499,1080995317913796767),(500,139650863194298),(501,9445872508949119828128),(502,9371810783939551150250),(505,117110941851817),(513,999913479439114425),(515,140753529069728),(525,172879228499638258845803380607088704225286),(528,128651250049080),(530,9334971341736640970912),(533,119860593516741),(534,117110136447141),(535,117110136447129),(538,65305546098163960627262069445190795268),(541,11363739314099469885459),(543,15052921508301967499330),(544,60755643707602818621972628),(546,983018086744087238367298764804),(547,1153060605781328059),(548,14094393462681389490270),(549,116561924366530),(550,4685981958109330317353),(552,25502392397),(553,1441187618846318624),(558,139101174481083),(559,9445602264933595422873),(562,8855419009926729359450),(564,14228693186),(567,7647102304213958635494433285324908),(568,93090424349583742737989661),(570,170428664815647),(572,140754468823228),(573,5152326320066700019805914821017653),(574,9445692342973792329881),(578,1067470222628659369),(584,6287846589754427259359618201157636),(586,14905428604010761609250),(592,76776087821500787876151356),(597,11363577186163292930067),(604,1486237360290619461),(606,572008834085068822),(607,14315182367881767813124),(609,9445818464106941358256),(614,9150665994297548857451),(616,1657386792527847503),(619,2040027),(621,1153058408100176025),(623,117572131562575955409108998),(625,15704498285),(626,7707625157067176668421779619971076),(633,539802309027703172363987599384),(638,1153058407294771353),(641,8892375592454497812616),(650,1878102211830980715),(660,4612172458870298001482),(666,108210298332287599078998057),(669,210015244656719),(672,13208332681419298226199),(690,1603350194001715241),(691,76775645036653101095714910),(692,128657089167466),(699,1720444884026400815),(709,13209264929289131147302),(720,1080947481573720121),(724,14631469139),(725,981890280406597695),(727,8043645209528924586047),(730,8892389112048935887009),(732,109962438311976),(733,1720444884227727407),(734,1121499123700572329),(741,1878057675569782834),(742,210015244263455),(743,229255355588658),(746,1144045709878091934),(753,93696437056135067039440949),(755,136904768495797),(757,4058747620859897782322),(760,1143997876692525113),(761,1085494517682479270),(762,38094646352575030115476774174121510233378448785412),(766,139652943790255),(777,113945944462624711506616402),(779,96718677547956825762471984),(784,1085489569477435545),(785,11806407135271785529389),(795,13577312605488443564077),(802,208915598811213),(803,31133455786246055852965929),(810,139104127639708),(812,579413973466484004255332712512),(814,138554573168874),(829,28317464055805627391861276328959411305702026690564),(833,14094924830806597451855),(839,132507192090782),(842,132507192058014),(843,77378779596216434196447385),(846,140751448309855),(849,1153061709319905515),(852,112161730027669),(853,126455917600820),(857,140204712607802),(863,77380661380295731948413097),(864,8892407118750864072863),(865,140201558548671),(866,927847638929727662),(868,126457259802649),(870,869298094726267039),(880,237501088940082),(887,9445881516148911366313),(891,108207716346633462591586388),(896,208915598417965),(898,527400239652242455553395564594),(907,139650863153215),(914,136905305702511),(922,1144019870548484148),(924,1085473625820438681),(929,1720444882751307807),(932,566250962322759599344496944896761259130886),(933,14351864145614343290884),(934,103366643761215),(935,122608902586519),(936,1769969080590188548),(937,14647012050793696116740),(938,14794586003383372529668),(939,14942159955973048942596),(940,14794631044877875544068),(941,15089787958356128956422),(942,229256563531829),(943,197370860912734),(944,3481897),(945,1720444882751332383),(946,3547457),(947,69827377897575),(948,210015244501039),(950,3252489),(951,14315015698961427202052),(952,14499483139698522718212),(953,14610163604140780027908),(954,14794640053176776130566),(955,14942204997467551956996),(956,124824616366432827151122451),(957,14351918195407746891782),(959,14610172612439680614406),(960,170980971003954),(962,869297544769216676),(963,130869835760325128897200163),(966,2367765),(967,3252501),(969,3186971),(970,3219739),(976,233103042428978),(977,231453774987314),(978,235302065684530),(980,3219749),(981,1541591888941272553707278082113540),(984,14295203930),(985,3252519),(989,3449129),(990,208915598417979),(991,3547433),(992,3186987),(993,3219755),(995,29231214808626033813761762493379106538569716686866),(1002,14228111443),(1003,3449141),(1005,1603343596663513133),(1006,3547445),(1007,20871847992),(1009,3449143),(1010,9187343338803133874228),(1011,195720250826797),(1012,3547447),(1013,3383611),(1014,3416379),(1016,3547451),(1018,4612172440176251281444),(1020,855786745685713044),(1021,208915598417949),(1025,1148557009375559868),(1026,3383643),(1027,3514711),(1028,3514715),(1029,3416411),(1030,3252549),(1031,13356212885382383886439),(1032,959323350176800809),(1033,720660062145798165),(1034,486442641329258546),(1035,3219787),(1037,1035947769586303071),(1042,3416405),(1043,3449173),(1044,3514709),(1045,3383639),(1047,129758144053359),(1048,563009331613106212),(1049,229254751731762),(1050,68723839246356),(1051,170428060835847),(1053,136905372795064),(1054,4612172461069321281586),(1055,7870456373679777930733653311225860),(1057,7527113854721228750996),(1058,1135043461243666541),(1059,3481957),(1061,1396176911138701359),(1063,4464621033075992174633),(1064,563016477633323037),(1067,3383659),(1068,3416427),(1070,3481963),(1072,76168968220261088685293666),(1074,3187055),(1075,1860056470662897720),(1077,1116991671687913513),(1080,1058450378654703779),(1082,1751945887061426180),(1083,38387453520383136567377970),(1085,544992185264046130),(1086,72544035435822922244931640),(1087,1080961229026320552),(1088,13135396890949443747880),(1092,1603340847884378153),(1096,130857655943341),(1098,208915598319645),(1099,4611978783193049743396),(1102,209463542431794),(1105,242661032893111665791353634836),(1111,11363487114170745593876),(1112,227055728476210),(1114,792374714829109685930913316909),(1115,1342130966160039973),(1117,1720444884228071515),(1119,11363487112521276825641),(1120,4464382312605236477972),(1121,1062978720179380399),(1125,562982392772861988),(1127,35393271531122749879423434713496625158),(1129,72846340749793457857699976),(1130,76776087758510870125051998),(1133,1387139475112747028),(1137,74960485181075215703277716),(1139,11476992165),(1140,136902688121001),(1142,68727597342749),(1144,11363757331797856657449),(1146,9298240007917838893258),(1147,14094708658025691258911),(1148,13909390023763339730985),(1150,126043725959754380594266153),(1152,76170813002788934685343770),(1154,1558297154224300058),(1158,77380144848943669944098985),(1160,113812339941562),(1162,119856968712215),(1164,9408924974858399916185),(1168,210015244501051),(1170,8043739782374401204373),(1172,7890803160397856611305057127890950),(1174,6641584537800203092020),(1176,1657393389933281360),(1178,16980467905),(1180,172882219648034178711412218890640819273732),(1182,14228717689),(1184,138548666663033),(1186,13577312604387119996969),(1188,1657393389933281328),(1190,1720444883556851791),(1192,116559507824680),(1194,3615971700101781798937),(1196,93090424367598141247471652),(1199,5111783786804079035711026610823270),(1206,77380144857966264375173321),(1239,1153061708312854702),(1255,7261417106010473940115022699167748),(1278,2576121062817204976902754292334596),(1289,117111143178393),(1291,131951596871792),(1292,1139541563380555949),(1293,1135026961388634207),(1294,959353042561581192),(1295,25301065836),(1296,14462598659850004201478),(1298,255039224581416696507137130500),(1299,1711436585125814325),(1300,1711436585461358645),(1301,210015244632123),(1302,1148524020402397338),(1303,3383607),(1304,3088695),(1305,544992183921819689),(1306,7220805245081456353340006162628614),(1307,13245226149773696188457),(1308,767592345413739787173772066866),(1311,1612350796187099177),(1312,918837140670292132),(1313,1071985916615409820),(1314,4464621033075925188664),(1315,1040442578087477443),(1316,11437445230550160130089),(1317,1396149973103820825),(1318,486442641329135657),(1319,6287861445034714162438985306210308),(1321,3481959),(1322,2941239),(1323,869295893421129864),(1324,3088741),(1325,9445818464107142906061),(1326,16644636824),(1327,4612181473215237333045),(1329,8560329698827103183043),(1330,1630365194897940522),(1331,959377234502000793),(1332,195720318378052),(1334,8855491124149307170868),(1335,195720318345252),(1336,1603335349118509092),(1337,3383655),(1338,11363757331797856657444),(1339,196819762864207),(1340,116554340130821),(1341,1148550411030495392),(1344,195719982514212),(1346,544996034964029478),(1347,3383679),(1348,3137913),(1349,4686017992406457630776),(1350,1058449279075770522),(1351,8892249483967611732149),(1352,31132348864501445294366740),(1353,4464364296557258113044),(1354,572025879535255611),(1355,1153054010657808544),(1358,1400655222199984169),(1359,4611978786492054437920),(1360,3416445),(1361,170982178824233),(1362,544996034964373545),(1363,9445818464107209810096),(1364,115464222261397151128420383),(1365,130305081458875),(1366,227057674731582),(1367,9408924974858332807344),(1368,207266465431614),(1369,140201558532283),(1370,1603350194404778020),(1371,210015244378174),(1374,27649843256),(1375,196828621234246),(1376,25703686209),(1377,69827109437505),(1378,1720444884227596335),(1379,3449209),(1380,9298240003517442941000),(1381,1080992565509857332),(1383,139104396091548),(1384,3416421),(1385,572023680512278584),(1386,3416373),(1387,59157339322068887328802680309090385986),(1388,210015244394575),(1389,4686017992405652463672),(1390,1148521271623278765),(1391,2924841),(1393,196819494158374),(1394,196819964190790),(1395,1612358493171146822),(1396,136905372475561),(1397,4611956265194912890900),(1398,23891599365),(1399,4685914399168258383925),(1400,129758144356522),(1401,1720444883556876367),(1402,544992184458739750),(1403,1387139475112755220),(1404,25502392433),(1405,23892639749),(1406,3615931167705336840230),(1408,98966248038457),(1409,1711436585461358651),(1410,136352328220729),(1411,1612350796187099209),(1412,1603418372716699653),(1413,68727597793345),(1415,3449175),(1416,17114587310),(1417,210015244476481),(1418,1612358492500017231),(1419,25703719020),(1420,27918278712),(1421,633897842784581568847280406688),(1422,13209003790334295916614),(1424,14228070405),(1426,1153060609539793077),(1427,8486258948471169884200),(1428,1603335349118459940),(1429,25301983357),(1430,3984978655114875707442),(1431,15906717868),(1432,1153060609002741948),(1433,139104395894977),(1434,14228742341),(1435,57491281268285435705404506314727538692),(1436,63473212942080005790860637184259653638),(1438,76171477256715677839196284),(1439,208915598417973),(1440,139104932946107),(1441,27985420395),(1442,25301065835),(1443,104466155413658),(1444,130304276013204),(1445,562985691710398486),(1446,8486484168587598823507),(1447,11363739320698083385380),(1448,16980517045),(1449,1720444883825385537),(1450,1396151622773940246),(1451,8486367033761171152937),(1452,1794220),(1453,9408924974858399916207),(1454,4685968424769855832102),(1455,1396151622572638246),(1456,563010433741979690),(1457,563003834994532405),(1458,1612345298024710185),(1460,170428664864793),(1461,117110941917365),(1462,1603350193397932105),(1463,8855491117548680634458),(1464,9445818463005349118121),(1465,7858776876951770832918),(1466,1396151622572638230),(1467,70126183976784384207691929),(1468,1612358492768493638),(1469,486442641329111076),(1471,116561655791668),(1473,544994935116857380),(1474,1720444884228071518),(1475,13577312605488510672937),(1476,572025876515299350),(1478,11584848046354197815322),(1479,11363464597822077575204),(1480,196819964190755),(1481,1062978717293699247),(1482,11363464596172608708628),(1483,4685968447310783823923),(1484,881506398875245757379910189092),(1486,3449191),(1487,623996741834759925533552607300),(1488,77077913394040013053239472),(1489,574474001110883039772300050585),(1490,77380661380287484470354080),(1491,4058747620859293614121),(1492,1612349146651181097),(1493,1603340847884443689),(1495,1558330689530323026),(1496,1387144423384981540),(1497,1612350796187099206),(1498,1720480623255085150),(1499,27985420401),(1500,1135039613154664604),(1501,68727597400120),(1502,68727597793336),(1504,572025879535648862),(1505,8892199941622528868505),(1506,544971292999589929),(1508,563016478237327389),(1509,1612350795918204966),(1510,112163139592373),(1511,1153054011328929968),(1512,68727597834296),(1513,1693470021009743956),(1514,229253677752355),(1516,68727597834305),(1517,27649876076),(1519,206716306726965),(1520,3449189),(1521,572011035054719035),(1522,1603343596931948585),(1523,196819964190793),(1524,1720444884026400827),(1526,68727060938832),(1527,3481969),(1530,196820165517359),(1531,15705358435),(1532,77380661380308926557708457),(1533,1396172513696243753),(1535,2072748),(1536,1144030866067587135),(1537,4685968447310783823910),(1539,25636626463),(1540,1414200106009714714),(1542,107606351922296704683540516),(1543,1053937981793280162),(1544,4612194985665668546608),(1546,1085498367852257482),(1547,8892402627796157341872),(1549,1080980467190964308),(1550,116558433779735),(1551,1725007315579060283),(1552,208919893876849),(1553,9408924974309583626430),(1556,16980123837),(1558,905329639316201622),(1560,1720444883825385566),(1563,116560313409685),(1564,1053958868621434964),(1565,210015244632155),(1566,1153058407294967977),(1567,1751954682080706564),(1568,9445602264933595480221),(1570,1058450378654703789),(1571,132507057873052),(1572,1139541563380416668),(1573,981901275522916436),(1575,7416419872882147139732),(1576,170428463489049),(1578,8892375589155761365145),(1584,116558635663509),(1585,71335294313361752313847966),(1586,14094370921041806483550),(1590,1085498367852232860),(1591,8892402629444485013660),(1592,131955623403632),(1594,92369178271801),(1597,11806479192865622130736),(1599,1085496716369977517),(1601,98967321780281),(1602,206720266993785),(1606,126458065084500),(1607,15385620501941931622450),(1609,1878054926186668085),(1610,4612194981814492168239),(1613,1153060608599883932),(1614,15121510078609214046209153087049875460),(1616,229255355711538),(1618,206716306628649),(1619,21103076649220553042591711637287256068),(1620,1396185707433099286),(1621,196819762864175),(1623,208915598319661),(1625,15121652085187000624538223610226065412),(1627,1396151622773940262),(1628,96718530190178667869995049),(1629,2089281327771039405301756061679620),(1631,544997684500004920),(1632,7084306412612870471737),(1636,2515296122368746694291070814126084),(1637,4686017981958547030057),(1638,136353670561912),(1639,14647124667723489001476),(1641,11363739317399145783337),(1642,11363685296194319745077),(1644,1603340845535633449),(1645,15385070979222629425188),(1646,126045163792461872479911940),(1647,23891640325),(1648,15532644931812305838116),(1649,231453774987317),(1651,8855473088856519991360),(1652,1603340846676647972),(1653,118488824206697214043758598),(1654,10920972421984172711972),(1655,136355146301539),(1657,102266125508775),(1658,8855473082259450224692),(1659,128654940856372),(1663,196819964190787),(1664,90069069184355891866329122),(1665,544968544220520489),(1666,229256563482677),(1667,9150639029325103300719),(1668,77380144848956864553558189),(1669,918840439003775129),(1670,226507784462395),(1671,14499546182396724600850),(1673,16980517051),(1675,208915598368813),(1676,1603350193733214249),(1677,11806425149669892284448),(1678,27985420365),(1681,1135006073419169829),(1684,1720444882952659003),(1685,231454110531634),(1686,229254751805490),(1688,25703719025),(1693,563016477834649641),(1695,10920972421984172711944),(1696,208915598368797),(1700,170980635459634),(1702,103366643761309),(1703,231453775061042),(1705,9445602263833278488729),(1708,231454446207044),(1709,116561118437440),(1710,138554573168812),(1711,544994935116832809),(1712,209464213651524),(1713,9445602264933327044761),(1714,1878059875398467634),(1715,6166585413865649138679527527186440),(1717,1941693),(1718,1153043564290711712),(1719,413832544966538669154628069132443368849432),(1721,1720444884228071486),(1725,14094708658021329158191),(1726,11363487114170745634861),(1727,112162938249370),(1729,71939609532131683140452521),(1730,199567937781810),(1731,227057674731585),(1732,4169446102448839475241),(1733,869299194237984938),(1734,1148547663123669167),(1736,544994384287301682),(1739,1630365194897940554),(1741,932356736383549611),(1742,1139515171880214698),(1744,3615931167705135464473),(1747,107605761446326966176481300),(1748,828750302970847368),(1749,572011034853228594),(1751,68727060840516),(1754,8043681205888739958855),(1755,1396185707835703321),(1756,1711436585125814331),(1757,1720444883556614191),(1759,210015244656687),(1760,1153058409375244457),(1761,11437526296993122795542),(1762,4612231013360290168885),(1763,1387141674337476628),(1764,70124486750212318741995656),(1767,206716306726953),(1769,207266330976285),(1772,572025879535271996),(1773,1720571878760570927),(1775,1396146674367512598),(1778,1071986469458370723),(1779,1058458075168858268),(1780,1396185707835727910),(1781,1711436585125765173),(1782,959366237774971033),(1784,1396185707433099302),(1785,1396148323836280854),(1788,136352327213109),(1794,195720318345284),(1795,138552693817468),(1797,1080966173539803194),(1800,563009333626552370),(1801,563009333626576946),(1802,12483723315),(1808,562167573919715776909369585446283225726982),(1811,14094852773211150008351),(1812,1004412131129745566),(1813,38387453497865138430525490),(1814,38387453497865138430500914),(1815,70126220762172394527023240),(1816,4686036005156035239995),(1817,13356212885382383886434),(1819,864788446912536744),(1821,9372081028507381432372),(1822,572025879401316417),(1823,873787398823288983),(1824,1396185707432951830),(1826,116560312737844),(1827,9335137999664952705217),(1828,954862087250583604),(1830,9408767325230800994356),(1833,563016478237351992),(1834,1148539964730384537),(1836,109963243364404),(1837,8892402629997260972201),(1838,8634112153374935605300),(1844,1720444884026638401),(1845,210563859537958),(1846,7047228253789777281062),(1847,1745068),(1848,1135012671898730661),(1853,9445602263834016809135),(1855,4464553463685533098037),(1863,1148557009375371451),(1864,112163139592379),(1866,4464594007628192350258),(1867,138552693424252),(1868,7646782895129759473395760938139652),(1870,132507057873109),(1872,572017632728563750),(1873,1076430136842895398),(1874,105563317805113),(1875,230905830973493),(1876,563009331411771418),(1877,572025879535648830),(1878,918840438735315105),(1879,1121502420691787912),(1883,72846562344937562890952873),(1884,465521072037501322492722258073),(1890,9445818463005819003055),(1891,96718677547956825762471968),(1892,9408956483562110443640),(1894,1697919189106729001),(1895,6936804533563641110676),(1896,1139527815861182617),(1897,117110941851801),(1899,13208350698567593484326),(1900,1085489569947197593),(1902,911200040095977542840100962412),(1903,15495544278082228994074),(1904,6287802016356599351717242263961604),(1906,14094393464882962882654),(1908,9335137999663073337517),(1915,1121499673456353444),(1917,959372836119945369),(1924,99517682000020),(1926,116561118437433),(1927,139652204839033),(1928,7047228253789777281065),(1931,129758144225455),(1933,206721072169081),(1934,16644735128),(1935,138554573144173),(1937,139651399532665),(1940,138551887888505),(1942,128657088520298),(1943,138552693194873),(1945,1135017065582485575),(1947,9372081032906099441784),(1948,3800470677031989239849),(1952,139651869827258),(1956,584364524697841972512619298978),(1957,846776247090618516),(1958,9298212981914779746415),(1959,1144013269855313977),(1962,9408924951216685138086),(1964,102264782921786),(1966,116561655562324),(1970,918840439003709588),(1974,4612172441275964235802),(1978,13423018105),(1980,25233924161),(1981,139648178307193),(1984,918837140468826260),(1985,77078356138423476800716986),(1987,13208769575668834689075),(1989,1558295504554115098),(1990,98967321321529),(1996,14020606488584769216564),(1997,1144050657679835199),(1999,14020642490993509113976),(2003,1062978718233223341),(2007,1121528811856863385),(2010,9298240003516906070080),(2012,1071985916615434396),(2013,228706942173243),(2015,98966248038452),(2018,229254751731771),(2024,115461787800176897928716382),(2028,1144046255204180077),(2029,126458065911910),(2031,93090424430650735255265330),(2032,93698835407597418945331222),(2036,77380661380303428932599994),(2037,116560715784250),(2041,108205502440041064025571380),(2049,76171182108810497278075004),(2053,126457259958374),(2056,959372836052836505),(2058,1035933475935141951),(2065,105564391546937),(2068,954862088324022309),(2069,954862085169905721),(2071,138554169589859),(2074,13423018069),(2075,77380144655278989490118816),(2076,103366643802266),(2085,9445674324177035165872),(2088,1860040527677186101),(2090,9150449850652828827709),(2093,900818889641361465),(2094,93700901641088210332770345),(2096,115460238057477730594570324),(2097,756688308402659385),(2102,139652674601081),(2103,9298239993616939147348),(2105,905323042246467737),(2106,1058448727910678691),(2107,1396182409099517974),(2109,1720480623255085166),(2110,116560313131060),(2116,1053958871238778986),(2117,12212032834112997130280),(2121,58337681405931763935813792),(2128,15385422325967684952146),(2129,1711499812682547325),(2130,1697989013800435837),(2131,860288694569083016),(2132,860288694636191880),(2135,206722414674041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240c05c8547122d 0x51e3ef8836824b 0x57e05c89170636 0x4940af842f11e5) (w 0x1fa44468f1a82bf 0x6c605c891707e2 0x370c1e286e7123d 0xcc01881b10473)) (q (w 0x245c0af80271216 0xc411c415f8172 0x245c013890b0066 0x57c47740318172) (w 0x245c551803082bf 0x492018c15f0172 0x152c48b41258b02 0x245a0afc8ff0172))) (q (q (w 0x245a0a3c0b9028e 0x16fa0d8c0b90dda 0x153c475417382e6 0x245c0a388f301de) (w 0x57c01888fb0172 0x49437c891a828f 0x8e60d888851542 0x244c2fb868b182d)) (q (w 0x9c485817d0c7e 0xc447d80b9122e 0x8e40af81251236 0xcc0178209053e) (w 0x23bc0d8888b0ec2 0xc7c4774027828e 0x57c01888fb01de 0x245c2a788eb004e)))) (q (q (q (w 0xc54479402f8172 0x9c05c8917005e 0x1cfc1f58196804f 0xbe0ce80ef066e) (w 0xc6318848d0c55 0xce0778a6712a1 0x3d0405cc17f0b59 0x3b6416384131622)) (q (w 0x2c6a092c19d0e8e 0x69a0a3c41904d2 0x57e399819d076a 0x2ba019c31f0065) (w 0x224c5438805170a 0x144c31f85290df2 0xb1a057c051004e 0xa2420741a78a1a))) (q (q (w 0x3fac0d8c3d906c6 0xe4470586fa8413 0x2a1c490820906da 0x1bb444288831542) (w 0x163c2b6803320da 0x168c00781a7033a 0x3cba104c3370b3e 0x69c104800b126a)) (q (w 0x1bac2cf85a3001e 0x2a2005c56d066e 0x34041aa835b027a 0x22c403681ab0492) (w 0x219c06887990f92 0x2adc084877500f6 0x28ac0b4810981c2 0xb5c6548df1079a))))) (q (q (q (q (w 0x22143f685591fd6 0x1bb44418a2f150e 0xcdc5e681b104e6 0x15b47878051004e) (w 0x6c6019819d0ade 0xf346f881091455 0xb5c7878ca91af6 0x2a1c3f68559066e)) (q (w 0x3fac0288027145e 0x4263768883110a 0x8265e68157048e 0x318c10181310ad5) (w 0x1be4318817d094a 0x2a847978b59001e 0x15c410486ed110a 0x6c4019856d0ade))) (q (q (w 0x972005c19d0016 0x2a1c0058109180e 0x15b401986ed1106 0x2822005c19d0ade) (w 0x2762084ca0f17a2 0x4242a38c01012e 0x277a084c883150e 0x5f62a389e317a2)) (q (w 0x3bec005824d1a15 0x25b437441b1979a 0x104c1ed800f09e2 0x16fc26486eb0722) (w 0xbc0d88507033a 0x3cba0d3c337034e 0x69c092836d1776 0x15fc0058033066e)))) (q (q (q (w 0x49601781b10a0e 0x2c6c37683910211 0x3bc19b857f024a 0x1ac005819d0066) (w 0x5f2005c02f0362 0xbc0d880330afe 0x2c6a005c00b0e8e 0x3cba084c029049a)) (q (w 0x22141b68aa10dfa 0x1ccc0af86ed0212 0x299c0778337033a 0x496144887e8213) (w 0xbc01981090015 0xbe75c806c8017 0x1202019c7311749 0xb5c4d841098c0a))) (q (q (w 0x270c79c898682bf 0x153410641a79362 0x69e0d389f68363 0x27e20a7c14f0b7d) (w 0x80e4cb898116ae 0x27544bd802d136d 0x3ebc06c402d9322 0x524737420981b6)) (q (w 0x229c5ce8be68473 0x1d9c4c242478e1a 0x144512425d9302 0x9c0288b368513) (w 0xb8e0288cba8597 0x1dc2187c0510edd 0x1443b9434780a2 0x17e028805e86a7)))))) (q (q (q (q (q (w 0x1d621cbc0510eed 0x14403d43b580a2 0x1443ba407b804e 0x1443ad43db804e) (w 0x9c3bd43eb804e 0x1443bf43f580a2 0x144510440b804e 0x9c3a54427804e)) (q (w 0x11de013875288cf 0x120601380511965 0x1a244c0270ea9 0x9c3ab4007804e) (w 0x1440138ca68933 0x133e01387508983 0x1112061c0510185 0x9c6754445804e))) (q (q (w 0x139e0138cdc89ab 0xe3a275c027199d 0x144710438f80a2 0x9c74c4509804e) (w 0x144072450f80a2 0x9c61f40e5804e 0x9c0288c9c8aa7 0x1440138b388ad7)) (q (w 0xe2e028838a8b13 0x167e02880271469 0x33222d1c051149d 0x9c43a45b180a2) (w 0x17b60288ee08b6f 0x12421bcc05106f1 0x1443d5449180a2 0x14401389388bdf)))) (q (q (q (w 0x8de02882368bf7 0x19ea272c05109c9 0x532305c02700a2 0x93a0a6c02700a2) (w 0x6b2127c02700a2 0xa0d6c02700a2 0x14425f400380a2 0x7f602881fc897f)) (q (w 0x106e01380510835 0x17d230cc05113f9 0x1d222fac051004e 0x9c26f461b804e) (w 0x9c21a44df80a2 0x9c467443580a2 0x9c02889288c57 0x197e02889ce8caf))) (q (q (w 0xec2330c051107d 0x1440cc43b180a2 0x9e013809280a3 0x24e073831d0611) (w 0x3cc799875f1639 0x2b220ccc9f91436 0x1d1461e8581048e 0x91e371803b0dca)) (q (w 0x2b24123866f0361 0x1b943a28c3d0b02 0x22420d8c6e30076 0x6147378529091a) (w 0x1b8c28c803b09ae 0x199c5e042478dca 0x279c31f82470ce7 0x6640c281b113ea))))) (q (q (q (q (w 0x160401d86e5187a 0x91e3a286e309ae 0x19ee4c28b271311 0x1b8c01d86e5048e) (w 0x123429442478b02 0x1a4433988f48d23 0x27e44f3863f0a32 0x135c2c0818513ea)) (q (w 0x15fc37286e30076 0xec0c28ea28ce7 0x61475046a583ca 0x1b8c0f2803b09ae) (w 0x38ea353c5810dca 0x192c041862b02f2 0x1704348831d17c6 0x1a9c079866f041a))) (q (q (w 0x7ec3a283f10a32 0xec26b8581030a 0x23d40b186e50dc6 0x1b942bf86730d4a) (w 0x160426b86e30076 0x2d0c4f94163848e 0x229430681990362 0x1b9401d81851dca)) (q (w 0x1d1437a86e309ae 0x38ea0bcc1630b02 0x2ea44f985150aca 0x23a446a8567164e) (w 0x22945f08b9d02f2 0x2fdc3928ee5114e 0x135c2c0818502c6 0x58e37286e30076)))) (q (q (q (w 0xbb41a980bd08ed 0x7145508ad508a2 0x94c1db8626817b 0x113c33389cd090e) (w 0x22942a18c3b0a9a 0xe1c4af80bd105a 0x2fdc2e385c50712 0x71428c8a4d0fea)) (q (w 0x27d44fc89e70c7e 0x12c3798b7311a2 0x20c16784d7030a 0xd140b080e700fa) (w 0xec3728e3b061a 0xd0c2c083390dc6 0xec372867b02c6 0x58c1a185810dc6))) (q (q (w 0x11ec70289f8817b 0x3f444538be11c76 0x38f480141638076 0x5e601d8fb51dee) (w 0x8344fc83010b45 0x314423d80250646 0x5e471d8163059e 0x18c4737826d04de)) (q (w 0x1f8c4528fb5078a 0x22a45f788a7173a 0xec26b81851fa2 0x2f437185810dca) (w 0x27e40d489ee82c7 0xf1471d82cf167e 0x8f45c983ec82f3 0x400c71e84e30333))))))) (q (q (q (q (q (q (w 0x2da404185bd0732 0x39bc0bc80d502c2 0x229c3f18fb50a62 0x6147e888a51542) (w 0x1604372803b09ae 0x6c60b180bd0dc6 0x138c044842b1f4d 0xec8518e3d0ff2)) (q (w 0x5ba123c4d70dc6 0x15fc217833f03c2 0x91c2de900282df 0x5bc0b08b690106) (w 0x1f8c7da8e6f0a5e 0x3f444528aa1114e 0x1b9401d84d7030a 0x58c05e86e30b02))) (q (q (w 0x229455081790362 0x16040c28fb51fa2 0x1b8c01d86e5017a 0x146467140bd89ae) (w 0x27e44f7899f0b82 0xb3c6a48b5482c3 0x27bc4cf85c10a32 0x2dcc4bf416393f2)) (q (w 0xe9457483a1122a 0x1b944f389bb132a 0x58a0b7c0bd09ae 0x24520b1c3c51712) (w 0xf1416781631b56 0x15345b8899082c7 0x164c1608e3d0c62 0x26544cf895d0fca)))) (q (q (q (w 0x58e009874102c6 0x1c5c41c8baf168d 0xb3c6d087a30772 0x263c4b085930a32) (w 0xec372816302de 0x39bc05e86e309ae 0x40a03fc5c100fe 0x14340808c1709de)) (q (w 0x7944bd41038c02 0x1b843f483070a9a 0x58e16780e70b82 0x5e622a85c10225) (w 0xe840b1896312b6 0x40c0238163859e 0xb0c0b7804b0a32 0x2f403f83f115d2))) (q (q (w 0x40c364407f9cde 0x26f457482c30096 0x27e44cb89690022 0x1b8c01d86e500fe) (w 0x4673780bd0026 0x25fc193851915dd 0x1b8c01d881112f2 0x1fe22a85c109ae)) (q (w 0x3e340fc81e50c31 0x22e439a898f12ea 0xb4101807f132a 0x4406d83a50412) (w 0x2f4009803b0dca 0x1862008c6e309ae 0x259c016c3c503f2 0x2b44576854d12c2))))) (q (q (q (q (w 0x7b422a8b65109a 0xb203fc5c103ca 0x1fc4db89cb118a 0x7b437184d70076) (w 0x3643a0801109b6 0x3642dc81e5017a 0x2f43a0801109b6 0x180c19e883a805b)) (q (w 0x1d0426d85b880ff 0x1fc01685e70c02 0x81a0b7c0bd0022 0xbf40dc8a8108e6) (w 0x1efc04185430f0a 0x215416b8ad1100e 0x2b8c089884d10a6 0x15344b385930b82))) (q (q (w 0xec3728b4d08aa 0x79419c86e309ae 0x179c300874109b6 0x4403f802d02de) (w 0x1d340494113817a 0x1edc7e28a2f0106 0xda404140938f72 0xee40b88afd124a)) (q (w 0x81414f84110832 0x2d342e0831d0126 0x6e4473811312c6 0x7945b5835f05e6) (w 0x179c19c860102de 0x136c26b86e5005a 0x2f4008807f0e82 0x179c30086c8805b)))) (q (q (q (w 0xb43a084db12d2 0x24e37280bd0022 0x25a404980d90d91 0x4426d807f005a) (w 0x4605e87410dca 0x25e44db82cf02f1 0x29c2016c3c50e6a 0x1c446258b630166)) (q (w 0x20cc45888a51082 0x391416785a90b82 0x26dc5b1899080ff 0x80c01685c100fe) (w 0xec37280131c0e 0x135c00885a90dc6 0x25ec2a2897c805b 0x26da049c44d00ff))) (q (q (w 0xb3c04989bb0bd6 0x2602049c5c10cde 0x206c4ed89bd0bf6 0x24c059c5a911a2) (w 0x1b9401680770036 0x4426b86e30076 0x1f8c5ce85348037 0x300c6da8e69114e)) (q (w 0x1fc33781e5062e 0x1dc7ed8055078a 0x2e74584865e805b 0x24e04b88a717c2) (w 0x24c4e5854513b1 0xec26b807f062e 0x15203fc0550dc6 0x1b8c01d807f078a)))))) (q (q (q (q (q (w 0xb43a086f51fb6 0xec372801b067e 0x6e00884d70dc6 0xb600886e51fb5) (w 0x2bbc7e2824b1321 0x30ec4528ac90b82 0x15144db89cb0b26 0x135c00885a90dca)) (q (w 0x1b8c01d802d0cde 0x15600d80db00ee 0xf1422a8b970351 0x1544dc89d91392) (w 0xb433784d70022 0x36c03b86e30076 0x40d47ae401b8036 0x27e200dc01b0022))) (q (q (w 0x25c4528aa115f2 0x276c2a4896900ee 0xec37284d713ce 0x2c944f9402d8dc6) (w 0x260405982b5132e 0x1dc016873709fa 0x40542a489690412 0xec37289db137a)) (q (w 0x6c26b80110dc6 0xb5c2c98e2a805b 0x2c94041872517ee 0x442d486e5010a) (w 0x4c371803b09ae 0x164c05640558e6e 0x1e8c1678acb1c0a 0x229c5f085a917ee)))) (q (q (q (w 0x34aa03bc66f0e1e 0x229c03b810d1c2a 0x16a4372866f0e1e 0xec01684d70022) (w 0x15439b80130dc6 0xc3a03bc0130272 0x82410a407f88ce 0x18c41c08e3b0e82)) (q (w 0x24e01d8eab1bb2 0x180428682090069 0x199c33781d90e82 0x1b8c01d86e50126) (w 0x1dc016801b0022 0x8244538218806b 0x1b9401a8e9702c2 0xb400d801109ae))) (q (q (w 0x2b5a01ac0770dc6 0x139c2ae84311032 0x116c5f0880b090e 0x181c024844f08b2) (w 0x36ac45388a51d2e 0x281c10c803906a2 0x238401d8a1b0b52 0x370406c40938b82)) (q (w 0x762056c7410c02 0xd405680930ece 0x6c00884d700ee 0xd6371803b005a) (w 0x15244b082091f69 0xd400d86e500ef 0x21da049c6e30076 0x154673898f059e))))) (q (q (q (q (w 0xd42c980930026 0x135c00885a90dca 0xd6371803b005a 0x270432c84fd01bd) (w 0x4c39b80851682 0x1c5c03b83c50b52 0xec3728035078a 0x6c00884d70dc6)) (q (w 0x1f8c2f14035805a 0x2b423240779d4e 0x16a44f78077132a 0x26ec016801b0022) (w 0x24e371803b09ae 0x2c940418c1f20f5 0x442d486e5010a 0x1cc016866f0e6e))) (q (q (w 0xec26b86eb0126 0x229c01f40858dc6 0x13f44b38db70fc6 0x2654167844d12fe) (w 0x1cdc039866f010a 0x1bac01a89bb0126 0x4426b86e30076 0x307201ac02d0036)) (q (w 0x113425e897d09fa 0x1cdc02a89df1326 0x312c016801b0026 0xd44ec89b9078a) (w 0x1b8c01d801109ae 0x264c056906e807f 0x26e401f89e300ee 0xec00d802d006a)))) (q (q (q (w 0x135c00885a90dc6 0x23a407180388037 0x2747ae402d8672 0xd6008801b009e) (w 0x1b9401a8ae90265 0x1b8c008801b005a 0x2ba42a28ac88073 0x6c016803b0dca)) (q (w 0xfe01c86e30022 0x157c2ae892109c9 0x15641c8899114e 0x40d4039c09d0035) (w 0xb401c803f009e 0xb600d80110dc6 0x273407180af03b1 0x27e440d88d10a8a))) (q (q (w 0x276c2a48969068a 0x4437289e70076 0xe637184d70036 0x15244b180db1591) (w 0xec372854512f6 0x2c9c0ec403f8dc6 0x26242a4895b1f5e 0xec372803f11d2)) (q (w 0xfe00d80110dc6 0x20c03bcd051f75 0x278c4c9897d00c6 0x1b8c01d803f1896) (w 0xb400d84d70022 0x18e7d7906e807f 0xc4403187811471 0x1b944c98035059e)))))))) (q (q (q (q (q (q (q (w 0x6c00885a90076 0xe401686e309ae 0x16fa01ac03f03f6 0x40c0c784ed081a) (w 0x180428680e30202 0x1b9402581d30e8a 0xfc0fd801b0dc6 0x4941b54035806a)) (q (w 0x429c61b8251082e 0x1d140088eaf14ae 0xd1401f81fb005a 0x6c01a8faf033a) (w 0xb24736841680c7 0x11fc2df824d0bfa 0x8340c2866f00c6 0xd1414b819d1f5e))) (q (q (w 0xec372803501ee 0x135c00d87450022 0xfc0f281fb0dc6 0x16a40b140358072) (w 0x7ec02780730022 0x135c01c803f006a 0xd40278073008e 0xb6016803f03f6)) (q (w 0xd140ce8d53028d 0x31429640358e8a 0x1bdc01a84f30522 0x1e943d0882914a6) (w 0x9a41d38b7f059e 0xea4383863104da 0x135c00885a917fe 0x24d45fb80130e8a)))) (q (q (q (w 0xd6372801b005a 0x25d422e85931e21 0xb3c1358e15132a 0x24d439284d70076) (w 0xd447486e302a2 0xb400980110036 0xf3422e80828073 0x6c371803b0772)) (q (w 0x2ea4193403f805a 0x294c01f8e2b1036 0xd447480390f42 0x4c49a872517ee) (w 0x442d4801b005a 0x135c371803b0dca 0x4e23b840a8023 0x102a00dc4bb18d9))) (q (q (w 0xc7c0a684451096 0xb636e8883145e 0xd639583dd088d 0xe6641886b130d) (w 0x27fa01fc15f1161 0x138c37c4047899a 0x27fc18a899880c7 0x11e392804680e7)) (q (w 0xd4a042ca891455 0x205c21340938f1e 0x2b619d8ece813b 0x125a059ca37147d) (w 0x5fc714409d813a 0x64c71f8106817b 0x3661228c9a818b 0x1c3a06dc3dd06c5))))) (q (q (q (q (w 0x19d421340df9cd6 0x18fc155802a81c7 0x8f40828f488057 0x682080c06b0586) (w 0xadc4d741038cee 0x44e2a389d8820b 0x88a09cc5511395 0x2a4a0a3c22104ca)) (q (w 0x118c2814151838a 0x1bb452c85de82c3 0x5be1a0844082c7 0x35ba0a8c32902a1) (w 0xe5c1a387d10ed6 0x176c003843e82f3 0x61636e82d305aa 0x17b2069c0d302dd))) (q (q (w 0x221444185cb145e 0x63e24c849482df 0x3aa444c855b0f45 0x31c03f41a19b72) (w 0x1f0c21341a98182 0x11402f88228363 0x62c1ed879e80bf 0x4ae095836483a7)) (q (w 0x109a0ecc4770f89 0x38dc36a41e18f2a 0x28418241ed8c52 0x7e658b80968143) (w 0x80e3b1894d07e9 0x354a0c0c3c50301 0x3ba45ff4207858a 0x1572106c50d0413)))) (q (q (q (w 0x2abc0074215891e 0x39bc2df82c3032a 0x8662868b5b1622 0x21244d587dd14e9) (w 0x98c4f9856501b6 0x36e0e2865304de 0x29ea122c07b0fa1 0xf8400785051622)) (q (w 0x155c4e6424787be 0x36c4c0803d0497 0x2ee459782f3132e 0x25a4190840107fe) (w 0x1a6462389f7033a 0x2e8456789f90dc6 0xf840078505080a 0x36e123819b07be))) (q (q (w 0x2652123c01113ed 0x93644283590a1e 0x7943768a311b85 0x15544ec4251865e) (w 0xc0a129c01113da 0x13aa132c1e90782 0x418c660426b94f2 0x27842898d648523)) (q (w 0xad654e905c852f 0x157437f82270061 0x1fc4404889906aa 0xc637087a50f46) (w 0x7bc00780cd0189 0x87e024821f1746 0x2eea164c68b0da5 0xdc400889ed065e)))))) (q (q (q (q (q (w 0x259c217811285fb 0x1bb41928331132a 0x27b2181c01113da 0x259a183c0110a8e) (w 0x12243cf43118aaa 0x68c075813f02b6 0x2d7c5ba845316d2 0x1cec35189e90b9e)) (q (w 0x2a1c4668d2913e2 0x22343b28883145e 0xdbc56a82eb169e 0x444f6832505a2) (w 0x26a44428d0513de 0x172429f90508647 0x1a8c4f389e916ea 0x444f683250dce))) (q (q (w 0x27bc39d8883145e 0xc9e4d488851a0a 0x4fc26a80a31a1d 0x16741fb83f9171a) (w 0x1fb41f889f10b5e 0x22343b28883150e 0xdbc4428ad505d6 0x27b419289a905a2)) (q (w 0x1f2c15743398022 0xc8c1938338867b 0x445ef89ec8647 0x27ac1a78323064f) (w 0x13dc3368a448647 0x4843cc83b507b6 0x56405182750f8e 0x23341aa8b8d034a)))) (q (q (q (w 0xfdc45a8b4f0fda 0x2b54175813f0646 0x1d941fc82d1110a 0x27b41928327111a) (w 0x4861dd836f0022 0x5660088bd913d9 0x30a13ac6e713e1 0xb145e1432381d6)) (q (w 0x15fc0a3806c864f 0xce602485ff01a6 0x1bea19fc54b1395 0x27b21a1c5d905ca) (w 0xd164ca8011062a 0xd462e086830be9 0xd661e783f506f1 0xcc44bf842f12cd))) (q (q (w 0xcc600889ed065e 0x259c19983f312fd 0x26ec00889ed1da6 0xd1418389d90662) (w 0x4437689ec8663 0x27b41988bd08667 0x153c4b3435f8022 0x444f6800b06d7)) (q (w 0xe86324834686f3 0xe96008854b13d9 0xde61bc83a79396 0x444f683310841) (w 0xf6e34e8710876f 0x35cc1ffc47913d1 0x22141994401950e 0xde44ca89ef1a0a))))) (q (q (q (q (w 0x10662828208881b 0x15241d4809512cd 0x16045ff858513b2 0x27ac059897f0e66) (w 0x1b9c4f489e70832 0x26a4007840d126a 0xf741f083df059e 0x2561dc8379132a)) (q (w 0xbdc059c55113b1 0x220c5438d7313d2 0x14044f589cb0dda 0xbde00889ed0a0a) (w 0x29121f0c73f07fd 0x27b427a83e10cd6 0xf6436243e18022 0x27b4286813887ff))) (q (q (w 0x27ac59989d90022 0x784054413987c2 0xf3c55b90770276 0x2a1c5178c0902d2) (w 0x1bb444288830fda 0xeac28589eb1182 0xffc4d4813906da 0xde44ca82f7059e)) (q (w 0x27c41dc801113da 0x1cfc20040a9812a 0x30a400889ed157a 0x4e604a89f10772) (w 0x2a409c820913d5 0x24540ce83da8153 0x220c5438a2f20ee 0x27b41dc8379132a)))) (q (q (q (w 0x133c41941398022 0x41dc21380eb0a7e 0x2adc33b82cf02d2 0x2a1c517870f0e22) (w 0x27ac19988851106 0xde44ca88cd0e8e 0x27b404a89f10772 0x4e419941e18022)) (q (w 0x4e60f0809513e2 0x2dbc27084ff11e9 0x2a1c4d4870f07fe 0x1ac41998883049a) (w 0x27bc1dc8379119a 0x4e404a89f10152 0x27ac286833e812b 0x444f68139012a))) (q (q (w 0x16141d48696812b 0x2a639f858717fe 0x25209cc97f12ce 0x104204ac379068a) (w 0x1cfc1d584251d5a 0x936198833283c3 0x49a129c25312cd 0x23c007849b1b36)) (q (w 0x27ba047c241047a 0x782093c35f126a 0xd7c4f780950b0a 0x7841a0836a83c3) (w 0x1bb20f0c01113da 0x26540f0897f1d9a 0x27a400889ed06f2 0xcac09c4127824e))))))) (q (q (q (q (q (q (w 0x444f681398652 0xd7c4f78379132a 0x1b2c8254127824e 0x31020f0c7471c8e) (w 0x8240f08acf0d8e 0x49c4f58c290e8e 0x2eec4f64127812a 0x49c4f783310022)) (q (w 0x2cac12641e186da 0xd9217bc12713de 0xd8c4388627011e 0x34144d481e105ee) (w 0x27bc04a824d110a 0xedc1bc8995024e 0x35ea047c12713de 0x1a2c1db4095859e))) (q (q (w 0x222c5298be713ce 0x23c33383310dda 0x2ca093c01113da 0x5fc1f740b38b02) (w 0x49c05989ee83c3 0x44a059c01113da 0x44e00889ed0b02 0x272c14d8ca512fd)) (q (w 0x27b41bc89950166 0x2b4c4f841278022 0x199c31089190b1e 0x25fc194850d011e) (w 0x265405989cb0536 0xbde00889ed06f2 0xe4c37c810109c5 0x26a417b82531cde)))) (q (q (q (w 0x49c4428aa11a0a 0x272c14d8379132a 0x2ce08989ef0166 0x4060088bbd13d9) (w 0x27bc19880b30c62 0x402059c0b30706 0xee46b941018662 0x2ffc32a829513d2)) (q (w 0x1cfc05989eb0b0e 0x4044f78883150e 0x9141eb41278c62 0x1ad4268816b04f2) (w 0x2f945c28d730fce 0x2a1c0cd865513d2 0x220c0938ad117de 0x26541f888851116))) (q (q (w 0x27ac047866706f2 0x18c408089ef0166 0x49c09c8332824f 0x2654318810113de) (w 0x40600889ed06f2 0x1604054831113b1 0x452093c01113da 0x2cc1bc8127073e)) (q (w 0x27ba080c73f0202 0x2cc4f5810106be 0xf9a08ac2750203 0x422c25c4127926a) (w 0x187435a830104ee 0x21645f28633197e 0x1f6c4458a5317de 0x4e6376888515a2))))) (q (q (q (q (w 0xa24122c51d1065 0x55c67f845b059e 0x2b9409c89e906e6 0x222c52980cf150a) (w 0xfc446686ed110a 0x23c3338379132a 0x4544f3810113e2 0x2cc4f5801113da)) (q (w 0x265400889ed062a 0x2b1c126408f86f2 0x16ac38980b3914e 0x33e04786670b1e) (w 0x33e067871d13e1 0x27c42c78ab10605 0x25fa080c08f1376 0x2c444f881011996))) (q (q (w 0x23c4dd801113da 0x2e2080c3b90b1e 0x279a05cc1010116 0x1afc373897f1466) (w 0xb5c1d289cb0a1a 0x2e438d83e31352 0x4041dc801113da 0x45608989ee8173)) (q (w 0x4e604789bb05fa 0x10bc4f485a91941 0x2da44b3907301b2 0x27bc4428883145e) (w 0xb5c18d81590dda 0x26ec4d48121132a 0xcfc00889ed011e 0xf8c4d4813912fe)))) (q (q (q (w 0x2e44f581010e36 0x1c4205cc01113da 0x2e42d640b38166 0x22e0bf81010116) (w 0x31ec1aa81db0539 0x2e616b837116be 0x27ac089815913dd 0x2e2080c08f1376)) (q (w 0x28bc44287ed0776 0x2e644687651106 0x15fc737839b15b9 0xc1c4ec8b111352) (w 0x48605c86ec8227 0x33c5a889ef0226 0xc6c0808b110116 0x444f6808f1376))) (q (q (w 0x17242a088b08227 0x377c4d482b713d2 0x220c5298a2f16be 0x279c0f2824d1116) (w 0x143435f86e712fe 0x1cbc588808b019e 0x23c4dd831b0202 0x2654167801113da)) (q (w 0x444f6833f0226 0x1c043fd824e8117 0x1da44428aa1119a 0x220c5438af30b9a) (w 0x26ec04589f1049a 0x33e2c78115011e 0x27c4089cd871105 0x23c4dd858f0116)))))) (q (q (q (q (q (w 0x4d402182cc8273 0xe0450e842b0b56 0x2654276874f0916 0x25fc2178c550092) (w 0x153c6e789d912ce 0x279c2fb81390a8e 0x4541d3850d019e 0x40404589f10bfa)) (q (w 0x26ec00889ed0b1e 0x2d2c4ca4043811e 0x153c29c8967085e 0x4404789ed1376) (w 0x22e04785ab0166 0x1cbc3498bf9135d 0x5644f5808b13e2 0x22e3d8808f1376))) (q (q (w 0x27ac059c1590f61 0x26ec045850d019f 0x16ac108408b811e 0x26ec18d86ed13e2) (w 0x40600889ed011e 0xfec0c580f90c15 0xa7c3cf8ced1a7e 0x18e436983b50b12)) (q (w 0x199c08086310c92 0x1c3c3808dd3156e 0x1b9c4f885ab180e 0x1d845438a2f0eca) (w 0x220c446850d1542 0x1bb44f588851116 0x25fc2c089ef02b2 0x27642f088cd0116)))) (q (q (q (w 0x27b404789bb0636 0x199c11c408b8022 0x2a1c080870f09c6 0x1bb44f883e91106) (w 0x27b44dd831b0dce 0x27642c089ef0772 0x22e0458011011e 0x2ce04780b31375)) (q (w 0x22e4ec808b13d6 0x26ec04585f7019d 0x1b52045c9d9011e 0x265406a8f091692) (w 0x5c454f80990702 0x23c4dd87230772 0x10c39785bf0306 0x259c1e48bbc819f))) (q (q (w 0x1a64346800f0326 0x39bc2df80cf0d36 0x4428689ed0e5e 0x10e021858113de) (w 0x39bc3de81491351 0x2d4c38789e90cce 0x22144418aa1150e 0x10c4f885ab049a)) (q (w 0x2cc4f5858113de 0x27b404589e70636 0x276404789bb0022 0xc1c00889ed067e) (w 0x22e0728a2a8087 0xbe417a833503a9 0xf4c6dd408f8722 0x33e16a84768167))))) (q (q (q (q (w 0x28207cc0d51e95 0x12dc2d840a1814a 0x30c16a82448203 0xba40a184be822b) (w 0x4d60e28d5f02a2 0x1fa09cc3251af9 0x283203fc493091e 0x20c4d8403b8076)) (q (w 0x46c3d18ede8107 0x11b42a1415785a2 0x35e1cd80d682b3 0x133a0c1c3730ba9) (w 0x6c4117419381d6 0x6ce0d98c0e8363 0x2c0a108cbf71c55 0x10a122c5c1113a))) (q (q (w 0xb5c13e424d8052 0x270c2a78960849f 0xe6c73842538022 0x131407c8ded1da2) (w 0x1cbc08240f99426 0x9d639989ae820b 0x445058b6113fd 0x9f60088b9e84f3)) (q (w 0x1b4428683ad0c1d 0x4415e872f16b6 0xd040c38a5c8513 0x12a47aa801903ea) (w 0xa414486510c4a 0x16d401985a50dce 0x1cbc34689af1846 0x35ac31340198022)))) (q (q (q (w 0x16d415e84150032 0x1cbc3468c23135e 0x311c0cd85be8033 0x1cbc39082c5155e) (w 0xce00c86c30a0a 0x16fa0cdc0111999 0x1c8430786d7080a 0x1b0c282868d0e5e)) (q (w 0x4401980190dce 0xcc3108f1c8067 0x6600880190e42 0xcc00c8e9d0431) (w 0x6c2c640198e5e 0x39bc0a7868d0052 0x3fa40a48d130a0a 0x1a3400c872f0b4a))) (q (q (w 0xce0088a5c8037 0x4475281d71385 0x26947e28b18829f 0x45c18741d78a96) (w 0x1bfc1ab83f50c96 0x16442ca828516da 0x213442088930fde 0x20cc45887a30062)) (q (w 0x146422a83710b82 0x274c4e189b11416 0xc600888dd02be 0x22c44ea8d0d136d) (w 0x146416b85c10a96 0xc6c2e081d683eb 0xc40fa89a30a32 0x2dda018c0290086))))))))) (q (q (q (q (q (q (q (q (w 0x26244b881f58c0a 0x394c2e086471b42 0xb5c28685e10636 0x408c5248978850b) (w 0x20cc3f0825303ea 0x178416b82850b82 0xa402185190a1a 0x6c55986a30062)) (q (w 0x1a3439780190772 0x25dc17f825084a7 0x1b3c233860508b2 0x1c043188649061e) (w 0x294c16c82db0df2 0x222c4418aa11066 0x17047bc8dd3110a 0x22f44d989a30a32))) (q (q (w 0x1434014804304a6 0x6c55986a30062 0x1a3439780190772 0x2da40fa896e84a3) (w 0x170441981a70fc2 0x57c4e189b10a32 0x1a8c018850d04a2 0x10c2f0801b1566)) (q (w 0x64346872f0052 0x1a4200dc0110772 0x27e478b862f0c62 0x10c00d868d0a32) (w 0x94637382930052 0x24040d0811d099d 0x16542138f170c62 0x10c13982510b22)))) (q (q (q (w 0xb5c4fc88d10052 0x6c00c86e71356 0x27dc54b900a823b 0x2c4400781710022) (w 0x6448886e7023a 0x1b9c4de801b0e5e 0x20ca08ec01b0032 0x221418782cf0aa6)) (q (w 0xbcc7bc8137132e 0x85c109809f00da 0x1b3c1ae84a30936 0x18a431386d503da) (w 0x18c432586491bca 0x26f44fc88d107c6 0x2acc282801913ee 0x47437385190292))) (q (q (w 0x10c00d868d0e5e 0x27e20b8c0110052 0x39bc5e941a1943e 0x68400889f70a8e) (w 0x474373814902e2 0x6e00d80190d1a 0x48208ec72f0d45 0x27e44de89ab0636)) (q (w 0x4439789af13ee 0x1a2402888688243 0x2ea468c8af509ba 0x143435f897703ca) (w 0x22f428c85c103ae 0x2e45688aa114a6 0xc6c7bc88851116 0xa402187090d62))))) (q (q (q (q (w 0x2e639789af04e6 0x2e20b8c42f2045 0x41437381210c22 0x1a3400c811d0036) (w 0xc437781a68173 0x26c428c83bb0b82 0x4844d780290086 0x47400d81050dce)) (q (w 0x44346872f0032 0x262205cc0b90343 0xc4323850d0d7e 0xeec28c831b0b82) (w 0x10c0d080b91366 0x1b9c09089af0052 0x6408e801b020a 0x162a018c68d0e5e))) (q (q (w 0x1afc811897903ca 0x1f8442689b70a1a 0x170428c88330a96 0xc44e189a305ae) (w 0x4144d786e70242 0x1cbc00c811d0036 0x4434680290086 0xa428c80428033)) (q (w 0xa628c8e108037 0x282c4d98bc51311 0x4430440318022 0x41600886e88173) (w 0x267208ec01112dd 0x444f041218022 0x69e00889d28343 0x28120ebc0111415)))) (q (q (q (w 0x444ff41ed8022 0x85e00889c28427 0x261a128c01111b9 0x441a642538022) (w 0xa16008834a84e7 0x3c72144c0111f3d 0x4459e42938022 0xa760088f36852b)) (q (w 0x415217ac0111bf1 0x447cd42f78022 0xbfe0088ec885fb 0x67a181c0111089) (w 0x44250419f8022 0xde0088036860f 0xec2188c01119dd 0x440af43258022))) (q (q (w 0xcc600888e282bf 0xe201fc011007d 0x4458240398022 0x1ce00880728667) (w 0xad214bc011052d 0x4468342b58022 0xcfe64182528023 0x6821a2cf4f0075)) (q (w 0x416c0d3434ba056 0xd7679781d6869b 0xda1afcd5b042d 0x2c8412840378032) (w 0xa66399829886d7 0x5820c3c731030d 0x1ac42141618bee 0xe9601185ee86f3)))))) (q (q (q (q (q (w 0x21a0f8c5ff03e1 0x12dc04840878d9a 0x6a601081a88123 0x75a10ac5130429) (w 0x24b409043a790c2 0xc8e07683228753 0x1ba1d6ccdf0869 0x21f40f6406f8812)) (q (w 0x25618a80948763 0x7f2000c0010005 0x127c021400380ae 0x7f6253804280af) (w 0x10a1dbc4a50085 0x15bc02143c98ada 0xf6e2b88042879f 0x10a1f0c5730085))) (q (q (w 0x4bc02143e38af6 0x4a60948042825f 0x10a1f3c57d0085 0x15d402143e98af2) (w 0x10e098804287df 0x5a098c5590951 0x156400a40178ab2 0x10062ac858c802b)) (q (w 0xa000c2d30001 0xf5c159400380b2 0x6b636e81ac8567 0x1b4c06680c50d29) (w 0xb0410f826d0396 0x118c024850d14c6 0x153c4b08e6f0216 0x1ada066c21706be)))) (q (q (q (w 0x228a0e5c6b5096a 0xc5c129421f85a2 0x358c58042c18636 0x6747df4317861a) (w 0xf7c3998121082e 0xd047df43d79622 0x2c4409082b907ae 0x1174850899887af)) (q (w 0x1ccc391812706e6 0x93428c86e7132e 0x23e4076802c824f 0x19c415b898d1be6) (w 0x7940a689990cce 0x294c09088b9147e 0xb64418a2f1116 0xb415bc6e7132d))) (q (q (w 0xb64ba80391622 0x1c8c333814d056d 0x48445c8975005a 0x2a847cc402d8e66) (w 0x1016358899f110a 0x267c14c829f1291 0x199c20283731842 0x1ccc01683d70e46)) (q (w 0x222c5f788851542 0x24d4536402d933e 0x1aac1eb89971fe6 0x1ac401681270dce) (w 0xb64458a53110a 0xc5a093ccf71a59 0xe439983df0572 0xae637681208533))))) (q (q (q (q (w 0x61c4c8854b0241 0xf5e2ab895c86e7 0x3854265816f056d 0xb41dc83dd1c9a) (w 0x93445c899b0572 0x93400c8126805b 0x26bc5558b5a824f 0x5347c386670a1a)) (q (w 0x385437383dd132e 0x22144458a53024e 0x22e41b989750572 0xb601687330242) (w 0x393472c85011ca9 0xafc7378992824f 0xe439983170a8e 0x2c04093802d0242))) (q (q (w 0x48401682991622 0x2c0439c8038805b 0x5360168332824f 0x5be2e4800d1dad) (w 0xb6c05080e90161 0x8bc08d83bd0a42 0x1e9c3e083f508ce 0xa3c5c381c90926)) (q (w 0x28bc0018d9714ca 0x2b4442c8bef04ee 0x221444588830346 0x2b2c3768a851706) (w 0x1aac45c899b14da 0xe4cc8121132e 0x2632058c34f1c29 0x263c00180b11a26)))) (q (q (q (w 0x26641268d65005a 0x265c0a686ed110a 0x1f3c15740b18242 0xd541fb84eb0452) (w 0xeec5fd8b5f03ce 0x2cc44c6836d02de 0x1b7c28989931d1e 0x294c51787650162)) (q (w 0x222c441888d0fda 0x265c45c86ed110a 0x1c9c35889990242 0xb44c7814d0006) (w 0x10844cf4003849a 0xe090814d0006 0x644cd8bd1133d 0xb60a681210006))) (q (q (w 0xb4394810d0005 0x385400d88328007 0x1bb444286ab0006 0xe3738121029a) (w 0x6e109863503d9 0x7b2016cc3913bd 0x15aa058c2130c66 0x202c419890505ba)) (q (w 0x3a4249855c81d3 0xccc6e340e99016 0x57c716414d8242 0x6fc0f387868347) (w 0xeaa14cc5c3045a 0x32a157c70707c6 0x1b215bc017002a 0x6c215cc3e707c6))))))) (q (q (q (q (q (q (w 0x89c6c541b184fe 0xb762c0830284ff 0xc3c38a859707e9 0x46c08b86150456) (w 0x2c208bc35706aa 0x45a115c30316a2 0x1fbc5d882590c76 0x41443d188a50fa6)) (q (w 0x1b9c01d83111926 0xeec0af821304a2 0x85c115812106de 0xb740d085130106) (w 0x179422b83f4822f 0x185431d81a9061e 0x79c5d8835504b2 0x1f4c06387ef03d2))) (q (q (w 0x87c3d18afd109a 0x172414b803f02ae 0x9442898117048e 0x57c16e81a10426) (w 0x4841b783330776 0xf6c04182170456 0x185451541178606 0x24620abc7a3114e)) (q (w 0x31440d3811d0a1a 0x1b9c090824717ce 0x18540ab803b16a2 0x1fa43d08a530c62) (w 0x22c01d41578dc2 0x46c1b6830f1006 0x55c1ad8355027a 0x18f431d82510c62)))) (q (q (q (w 0x1e8c45386e10fe2 0xec61488028117 0x144c045411b879a 0xc4415786310236) (w 0xb740d082130c62 0x2c43a3815f0106 0xc4c08e408b822e 0x22e0458302822f)) (q (w 0x75a08dc545034d 0x2c404584e31a26 0x2c609783648117 0x1b205ac0170169) (w 0x1c8a0abc3cf07c2 0x19c20041a98e5e 0x4441b4406780d6 0x202c07489050106))) (q (q (w 0x3a2035c51304a2 0x1c54452880b042a 0x3a62c98513077e 0x4461708329067d) (w 0x188408580bd02d9 0x2c0401c8333024e 0x11840388da8824f 0x1c60ce804903de)) (q (w 0x189a10fc5470695 0x152c1a6422b8cce 0xb761db862684b3 0xc0e15f826f1aa5) (w 0xccc189c73f17fe 0x424c6ae43178072 0x6746d490a71ad6 0x96418b83298092))))) (q (q (q (q (w 0xcfe1998039061a 0xd0e5688aa10685 0x37456281bf0835 0x28ac2ec87e70c3e) (w 0x210442e86b5170a 0x1e8440a886d114a 0x37616788331162 0xca2189c3130cb9)) (q (w 0xccc1868313126a 0x15141a543138072 0x1ccc1818e6f0653 0xc4c0d380390666) (w 0x12b404e4303867e 0x123454388f5180e 0x199c33b86750b8a 0x2f0470885291126))) (q (q (w 0x18440eb81ed0df2 0xb3c04ec5930a32 0xd5e1248d5c8697 0xfd419280bf061d) (w 0x176417785c704a2 0x1bec44c8be10fae 0xfd4128830f0712 0x18c421c843306ae)) (q (w 0x1ae205fc1d7034e 0xacc1a3886d09f6 0x177c1c3838915a2 0x94431880bf1062) (w 0x1f2c21381d7034e 0x2fe0f6853b07ea 0x3ac185870b02b1 0xc920acc6db099e)))) (q (q (q (w 0x5643d1851b0a3a 0x226c6088bef0d72 0x1bec0f582b31132 0x2fc17281bf038e) (w 0x102c21387cb0f66 0x301c29d8dbf07ea 0x2f6c5438a2f1056 0x94431881d70ece)) (q (w 0xc5c0d382cf03da 0xe40fd81210626 0xcfc181834507e2 0x3ac19240bf8666) (w 0x45c09040ed81da 0x9b411241179602 0x56602486051b92 0xccc1628d6b1785))) (q (q (w 0xc3401c8117017e 0x49e0938258817f 0x26341dc8393081d 0xafc7378a951bb2) (w 0x67400189a11cde 0x267c08b8333061a 0x87c2c08039062a 0x33d42ff82588567)) (q (w 0xc5401c80031342 0x3ee403642bf8566 0xc345e1857f02aa 0x397419982c50cce) (w 0xc4d082bf0bf2 0x45c1598039062a 0x1bc8494155843e 0x5ec2bf806d08fa)))))) (q (q (q (q (q (w 0x34c037cc2d1b52 0x396c67a82590092 0x45c199830d033a 0xc5400189a1017e) (w 0xacc333821f0072 0x15c036415582aa 0x38ea0bdc6270292 0xc5400181270b02)) (q (w 0x76c19c4127843e 0xd3461680e10616 0xf34093830d0a96 0xb5c01c80031342) (w 0x1f8c08b83150666 0x25c1e442b3914e 0xc4d083cd0566 0x42a2159c21f062a))) (q (q (w 0x110c10f42bf8092 0x7bc0388e3f090e 0x2dc1b3809b0442 0x67461682bf1b52) (w 0xccc18680490bfe 0x49c0aa836d022e 0xc54159898d0072 0x1a7c16e407184b2)) (q (w 0x2de33b80e28137 0xffc0078e910255 0x189c1db81fd00ae 0x7b2071c8c31bca) (w 0x49e03881d717da 0x9243308e6f033d 0x1ad43e882ad00b2 0x2f845f7807b07ea)))) (q (q (q (w 0x226444d83d307aa 0x13ec31f86f91d56 0xccc1f8812709f2 0x484128803903f6) (w 0x1c40eb81a703da 0xf340dd4127868a 0x89c1a580e30106 0x75c0f6863f0c52)) (q (w 0x199c023866f048e 0x2fc1998345024e 0x49e03881ed0242 0xf2c7b6412b8dce) (w 0x10cc2908481064a 0x29bc702803f037e 0x91c5fa83010b82 0x22644498be10256))) (q (q (w 0x7b4128863f1bd6 0x2134093824d034e 0x4840418d0510da 0x9d2095c07103ae) (w 0x91a0aacd8d07ba 0xd0c42686e7160e 0x69c09080730622 0x75c0f6863f024e)) (q (w 0x199c608407380e2 0x104c14f836d02aa 0x1cc0ce8733082e 0xc3409583dd0c7e) (w 0x7b405f81170666 0x1ce093807103ae 0x45c19980a90071 0x20a039c073024f))))) (q (q (q (q (w 0x199c54380e31242 0x1be404e8bc11126 0x2fc199829d0c7e 0x7b43848121059e) (w 0x4ae038812703ae 0x3904177813d0245 0x133c12f85d30ef2 0xb3c2888e110a5a)) (q (w 0x1f8c3eb88271126 0x48e3ca86f91132 0x1ecc09183c90341 0x36fc05d84270816) (w 0x30b45438c4f01c2 0x164c2cd859d033a 0xc3431f86f91126 0x45c01c81fb0666))) (q (q (w 0x7b4039812104a2 0x4ac038812703ae 0x4841678e128247 0x48c188808b03ae) (w 0x1ba091c071024e 0x34c2ff8049033a 0xa7409181a100df 0xe4199830d0e12)) (q (w 0x1c40938073022e 0xe4096833281a7 0x34c01d8073022e 0x141c72a412380e2) (w 0x36a40a984010b4e 0x934024819d189e 0x1c4069803b0246 0xccc01c811700e6)))) (q (q (q (w 0x37a039c127061a 0x34e1e9868503d2 0x1ce206fc1fd0c4d 0x48e1628aaf05fe) (w 0x48c1a2859300ed 0x45c05f812100e6 0x48e03883330072 0x684093c57f1d21)) (q (w 0xa6c0d38545064e 0x45c05f8073061a 0x48c04183330072 0x30a4193412380e2) (w 0x45c186812303ae 0xe4199807300e2 0x69c1e48328822f 0x2fc01c83330536))) (q (q (w 0xe608b807100e6 0x4a406f8c6f0085 0xffc058800e80e3 0x1ce1c8809b1186) (w 0x31bc12183951a99 0x2c62a281a08137 0x48205fc443148d 0x37e04182d10542)) (q (w 0x196c39d839f17fe 0x22c0d38b2d17fe 0xf6c2c081a10c22 0x2d445d58120822f) (w 0x184404588b11082 0xf6c2c081a10a26 0x143448682530b92 0x45c5ff865b0e76)))))))) (q (q (q (q (q (q (w 0x8bc21181d88247 0x78c5bc861d046a 0x2eac4208a7310ae 0x2d4409082d305aa) (w 0x18440458251069e 0x48c06f86790b92 0x45c286890d04a6 0x2ffc32d82490e76)) (q (w 0x1604286819a81bf 0x85c12880e8822f 0x1b6436782c30cce 0x16040d083db0e76) (w 0x20c5ff865b0492 0x45c30883111a26 0x3a42fb819a81d3 0x37e2c080df048e))) (q (q (w 0x85a074c1a30105 0x158208bc2c12046 0x25c4b941238dbe 0x4b60d88a648257) (w 0x26420a9c735012d 0x4bc347415587ae 0x2f5408a407180e2 0x2fe0fe80be825f)) (q (w 0x68e5fa8a5504c9 0x63a006c00d031d 0x113c55f41b18b8a 0x1f1411f83528377) (w 0x76616884eb0ad6 0x277a067c2d3019d 0x4b20f1c9dd1176 0x35cc33584d102d6)))) (q (q (q (w 0x9c205412d970a 0x2fbc543812c83d3 0x220c0e381bf10b2 0x1bb45c188851116) (w 0x30e44c985c30666 0x87e2c0893c825b 0x66a02fc05f0d6d 0x2ffa10fc21f0b02)) (q (w 0x31c2110c39d0332 0x3c4561423f8b02 0x3c4427897c8487 0xbcc19d829281e3) (w 0x9661ce858103a2 0x8fc2a38c3901e1 0x16041af82590b02 0x1aa078c5811e1e))) (q (q (w 0x216410a8a65044e 0x22ec2c988a51016 0x7b40d080470622 0x92407882130076) (w 0xe742c083db17fe 0x151c09689dc80d7 0x7b2078cf0f18e2 0x4840d0851101ba)) (q (w 0x84c01d80470622 0x22a06ec34f01e2 0x160406e802d0a8e 0x151c121402d80d6) (w 0x1e8a035c58106be 0x14445f488a702be 0x68402383110106 0xb42c0806b042e))))) (q (q (q (q (w 0x882016c58101f6 0x1ae016810d0e06 0xf6c37685930225 0x4ba06ec06b0666) (w 0x30ec1ed40f18a7a 0x160406e835e8227 0x133c594832481bb 0x2b4456a8bd50956)) (q (w 0xbf404b412d84a2 0x199c50c8bfe825f 0x10f47024215805a 0x109c1fa8347097e) (w 0x17e0e5805e8443 0x1ed40e281eb1bd1 0x85c213807b025a 0x17a03dcbd50bc2))) (q (q (w 0xa940a086b50c86 0x144403d405f878e 0x229c3f188a50342 0x2fbc455876500be) (w 0x94410b81ed1152 0x1f8c10b847508d6 0x3ac0d8405f914e 0x2d5465b85fb15de)) (q (w 0x144410b825105fa 0x1f8c0f6805f00f2 0xbd42c985e1114e 0x68428888a517aa) (w 0x4842c0821f07b6 0x37410a806b0226 0x33fc58a85a280bf 0x2e7402f82470b82)))) (q (q (q (w 0x48408988a70fc6 0x94410b821500d6 0x64c419405f81ba 0x28bc16b886716ea) (w 0xdac37688851106 0x2dc2c089a70636 0x160463885470b9a 0x16041af805f1582)) (q (w 0x1e62a3906080d7 0x1e44538ac7215d 0x1ae02f806b0b02 0xb0203cc5c501d9) (w 0xf6a03dc14f20e6 0x20c1df80dd812e 0x171c03c4113842e 0x1f8c0af87a31fc2))) (q (q (w 0x1e62c081a10a22 0x3b411181db1c81 0x31242e385c5011a 0x1ec3d180490bfe) (w 0x85c0af814f0582 0x16040d085110106 0xbd4090830d0fc6 0x91c08988a700f2)) (q (w 0x199c33786750cee 0x7b402f802d043e 0x5040ad407980d6 0x82a089c2a51a36) (w 0x63c1558b870ba2 0x1dac3ce801f0226 0x17042e280eb099e 0x1e8c7f08db70356)))))) (q (w 0xefc128815f16ba 0x2fbc45387e30f76 0x2fa445587651152 0x87c23582170106) (w 0x1e42c081a10a22 0x44e03581ed00be 0x88c11281d119e5 0x8d811a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,17114234932),(2,856754247476720975063967506451),(3,1842008533760098308),(4,76170185867533629189955737),(5,905329640121507961),(6,435578378654547475092569878190058299867140),(7,13825851550),(8,1053968765165699183),(9,23576488659887275137712132),(10,734173611150237787),(11,878288799226093659),(12,17114734827),(13,1080992561818959981),(14,13577312604388932247600),(15,145140366901257),(19,218257487716356),(20,563009333626626098),(21,37783101119885884734767145),(22,1144053409681064128),(23,505136362331174104956998533273),(24,9297996775047603691573),(25,1638552),(26,140204712665275),(27,1085496718316085374),(28,1474617),(29,17046683768),(30,1085498365570457769),(31,1860088908739264594),(33,873801142919979098),(34,1513254010252525640),(35,1080992561953177711),(37,11275534473),(38,70125077064033227263738008),(39,13423149193),(40,14943574136286976770052),(41,39881687943916750231799607849148293256),(42,8518926508086080325363339385798660),(43,129206375243866),(47,9372085532104458723455),(48,71637525696214962529476771),(49,25503285373),(50,572025878260228155),(51,138552693596251),(53,9372085532104458231929),(54,13691617436),(55,571992680866200579533421486233),(56,8892393622245230207066),(57,71335294367415394142429274),(58,13503521126143666995231),(59,572025878461505589),(60,9372085532104458231919),(61,7416455908276033822777),(62,1080956278068961333),(63,264946674236677399775751061508),(64,959373385405841557),(65,12483231802),(66,207266465562683),(67,1144017671995867295),(68,139651869835455),(69,15704457325),(70,4868352767089931677254362556866696),(71,7121285485099551572116),(72,14499703851817747701829),(73,1247538881176502276),(74,14094708658025691258927),(75,210015244476478),(76,9445732879218662162584),(77,8892402629444887863459),(78,623994324019550274073752461362),(79,13020446739),(80,1396149973103583251),(83,10182981076687983411221),(84,139101174309017),(85,11437553313642279329817),(86,6936791018366443921556),(87,38388006967741344731799556),(88,14228062281),(89,210015244574767),(90,5977456734395329323099),(91,1765480880501809182),(92,131957033582792),(94,122608902725799),(95,8671010163268890681434),(97,31132459499919444575141892),(98,7158066371160383324296),(100,10182981046451145187346),(101,873797844385079445),(102,72846340961473636735459392),(103,1787965339506991108),(105,8523669551),(107,8744716069821694279861),(108,1153060608599826588),(109,9408924971558858383462),(110,210023700488254),(111,1139543205399691371),(113,71939794188746145781997658),(114,1751970081485447198),(116,56219736625567413851373650),(118,4427569894748198289431),(119,905329640121639065),(120,8458019849993027136839766289661956),(121,9372081028507380973679),(122,959372835650085017),(124,959372285894271129),(125,17047388286),(127,8892393620598915866782),(128,307042983687591145357162283012),(129,4685981960857706684457),(130,2080998),(132,8892267502764704694441),(133,1085478024403820697),(134,140754468823227),(136,92367097372725),(137,9372085532104458231864),(138,8458019849992141612055585842511876),(139,12886278201),(141,13422755925),(142,10201530392),(144,12080578612),(145,1558295503815729178),(146,131953275003048),(147,117110941917371),(148,102814874558554),(149,14094456470188440666136),(151,14094456492181089615963),(152,927853687049044059),(153,9372081028507381694548),(154,64473805077341989827605427143385096196),(156,11363739320697680707629),(160,11806208975238511067165),(162,105563922063512),(163,8560118007651766681736),(164,1085498367852109997),(166,11364059139497638985748),(167,12886147129),(168,544964695325745172),(169,115461787583976623661867060),(170,900818891722137652),(171,1409114),(172,596758735206785338210514182297),(174,195717969240100),(175,12483231795),(176,1085494517682479240),(177,544994933103591460),(179,140204713017525),(180,14094708658021329158175),(182,8892235973167320187033),(183,886461786141968585435367538735),(184,7859177766044795084857),(185,77378927170169024342655135),(186,1144019871287533726),(188,3300662748512039257300333222534204069584764932),(189,72846562344939210748952666),(190,1135039061720768568),(192,572025876515299366),(193,1076489516444278942),(194,7220745815798841815902688892977156),(195,1148550409621086377),(196,227054654545955),(197,1297054836638056472),(203,633901773527511777319536885920),(204,76775497467183221668536493),(205,14228717688),(207,116561655300165),(208,14228062292),(209,4169428067157864235055),(211,13422755912),(212,1148550412104351934),(214,69787005325049080679195852960231284740),(215,126034132481866612198375459),(217,128654538793125),(218,15436439719),(221,196828622020711),(228,10773132750418941878306),(233,2877899259225504448536),(234,94569275629730),(235,16912449656),(236,427412266969547655196163672719884716097540),(239,1612349146650714147),(240,1144036913717919918),(241,115461271264311336330027092),(244,2877989341114730266628),(246,16107110512),(248,72846303955395498699202713),(249,95668787273890),(250,72846267070917299850780825),(251,1144052856703123519),(252,572025879401291838),(254,129206240960602),(257,117582129842008784969932846),(259,9445818439364976648345),(260,1139543212849496257),(262,1139543212849438913),(263,68723839246377),(264,579425456306154252194122547250),(265,15704457322),(267,12885884992),(268,77380661380311125916721345),(269,13355951675504417628234),(270,4686017989107922722857),(271,2072776),(272,59152937979755309627331732993871151108),(277,129758144315503),(282,13355938164705535516714),(283,419248481291501686211864167754744488820740),(284,1085498367852323003),(290,37783101291033666026692658),(291,15436021862),(293,1035937873578999833),(294,2089050),(295,3615931169354604281878),(296,983045),(297,11275272232),(298,11806407135271382786080),(302,8855473075662380572712),(304,16980091051),(306,11437445232199427571759),(307,594281949503887117150310776882),(309,1788045606406217762),(313,105565532782744),(315,1914091971288031279),(316,9298212921440498843690),(318,76170960747881613568704580),(319,869299194237984811),(321,115463336817676664395079716),(322,7859177769894965215396),(324,1711470125062791288),(325,8892199941622327541913),(326,1157557611157397679),(327,13355929156956256428111),(328,864783497633407033),(329,1736856),(330,9298194946629509120124),(331,126038338654803130382508082),(332,130870168040418582775349283),(333,1085497266058829993),(334,1144052859925217400),(337,4169459615997910065193),(340,108208232936534519982293062),(343,1153060608667033690),(344,11216124835161333678124),(346,8486042741599765962793),(347,54709723211336026663592027),(348,16979951706),(349,959378883769442473),(352,11274821689),(355,8892267498365718487193),(356,72846488553457669969150128),(357,856686849419555600068040286212),(358,4686036004055584063548),(367,8892389092256921264297),(369,255039224581425708654999519236),(371,856739739813442738857416294421),(379,864790092891226173),(382,139650862612543),(384,13578415989046484197455),(387,9372080962528629997628),(391,1747438439814627332),(392,15704457315),(396,57491179856237417447110948767997771780),(401,3800349060048760266756),(402,36270652577777240387076114),(403,8892199941622528811161),(406,77380144857966264375058601),(408,7084364968206871494804),(409,12886376505),(414,14315177831297999798312),(419,1769956437951479812),(420,596759038581978912332809896110),(424,69293758047160790948467845551450456068),(425,1783467236833591300),(428,7748821341412801958689319816511492),(430,16913170556),(431,14228652096),(432,9445818464107142906029),(444,842272647731691668),(449,16980517101),(453,188186231035255650212670308356),(455,307032101584111000490510352388),(459,1823999633479925764),(461,112162871140533),(464,14499703851815465615364),(466,22971509232241996432949276),(467,9297969753449839820898),(468,810740298816208948),(470,118790096345335697382801426),(471,9445872508402115453085),(472,8855473075661373816888),(473,109963646017594),(474,1805985234970443780),(475,129206509461594),(484,1744986),(487,1679450),(493,2072666),(496,1286234),(500,14295474266),(501,224855362748446),(502,9371810783939551150250),(503,14295867482),(505,117110941851817),(506,213860246470686),(511,113262651236539),(512,1135023668021395547),(513,999913479439114425),(515,140753529069728),(517,217708537167902),(525,2576101250941131395784070798860322),(528,128651250049080),(531,215509513912350),(534,117110136447141),(535,117110136447129),(541,11363739314099469885459),(548,14094393462681389490270),(549,116561924366530),(552,25502392397),(559,9445602264933595422873),(563,1751936541212688388),(564,14228693186),(567,7647102304213958635494433285324908),(568,93090424349583742737989661),(570,170428664815647),(571,1787965338231652356),(572,140754468823228),(576,225330175238654026754770034692),(578,1067470222628659369),(584,767559398163382233808547143684),(588,1823994135250616324),(607,1747458785141817348),(608,314460346836157933512206548996),(609,9445818464106941358256),(615,216060678782980),(623,1751961284318208030),(625,15704498285),(629,1787979085415464964),(644,8376949636931952490052127621267486),(647,113945944534685603877838852),(660,4612172458870298001482),(669,210015244656719),(690,1603350194001715241),(692,128657089167466),(699,1720444884026400815),(708,945824577541351404649922805790),(719,107598382906339412232339474),(720,1080947481573720121),(728,307042983687591149205452980228),(731,213860581916676),(733,1720444884227727407),(742,210015244263455),(760,1143997876692525113),(761,1085494517682479270),(762,567654465922341199449848743887566182514692),(777,113945944462624711506616402),(779,96718677547956825762471984),(781,69122431924164990154357537218842927140),(784,1085489569477435545),(785,11806407135271785529389),(795,13577312605488443564077),(802,208915598811213),(810,139104127639708),(811,117582129842010983993188398),(814,138554573168874),(833,14094924830806597451855),(839,132507192090782),(842,132507192058014),(852,112161730027669),(853,126455917600820),(857,140204712607802),(864,8892407118750864072863),(865,140201558548671),(880,237501088940082),(896,208915598417965),(898,527400239652242455553395564594),(907,139650863153215),(922,1144019870548484148),(924,1085473625820438681),(929,1720444882751307807),(942,229256563531829),(944,3481897),(945,1720444882751332383),(946,3547457),(948,210015244501039),(950,3252489),(966,2367765),(969,3186971),(976,233103042428978),(977,231453774987314),(978,235302065684530),(980,3219749),(992,3186987),(1002,14228111443),(1003,3449141),(1009,3449143),(1012,3547447),(1013,3383611),(1014,3416379),(1018,4612172440176251281444),(1020,855786745685713044),(1026,3383643),(1028,3514715),(1029,3416411),(1030,3252549),(1031,13356212885382383886439),(1033,720660062145798165),(1034,486442641329258546),(1035,3219787),(1042,3416405),(1043,3449173),(1045,3383639),(1047,129758144053359),(1049,229254751731762),(1050,68723839246356),(1054,4612172461069321281586),(1059,3481957),(1064,563016477633323037),(1068,3416427),(1070,3481963),(1074,3187055),(1080,1058450378654703779),(1085,544992185264046130),(1088,13135396890949443747880),(1092,1603340847884378153),(1096,130857655943341),(1098,208915598319645),(1099,4611978783193049743396),(1111,11363487114170745593876),(1112,227055728476210),(1115,1342130966160039973),(1117,1720444884228071515),(1119,11363487112521276825641),(1121,1062978720179380399),(1125,562982392772861988),(1129,72846340749793457857699976),(1133,1387139475112747028),(1139,11476992165),(1142,68727597342749),(1144,11363757331797856657449),(1147,14094708658025691258911),(1150,126043725959754380594266153),(1164,9408924974858399916185),(1168,210015244501051),(1176,1657393389933281360),(1178,16980467905),(1182,14228717689),(1184,138548666663033),(1186,13577312604387119996969),(1190,1720444883556851791),(1192,116559507824680),(1194,3615971700101781798937),(1196,93090424367598141247471652),(1289,117111143178393),(1291,131951596871792),(1299,1711436585125814325),(1300,1711436585461358645),(1302,1148524020402397338),(1303,3383607),(1312,918837140670292132),(1313,1071985916615409820),(1317,1396149973103820825),(1318,486442641329135657),(1321,3481959),(1325,9445818464107142906061),(1327,4612181473215237333045),(1329,8560329698827103183043),(1330,1630365194897940522),(1332,195720318378052),(1335,195720318345252),(1339,196819762864207),(1344,195719982514212),(1347,3383679),(1349,4686017992406457630776),(1350,1058449279075770522),(1351,8892249483967611732149),(1352,31132348864501445294366740),(1360,3416445),(1362,544996034964373545),(1363,9445818464107209810096),(1364,115464222261397151128420383),(1365,130305081458875),(1366,227057674731582),(1369,140201558532283),(1370,1603350194404778020),(1371,210015244378174),(1379,3449209),(1383,139104396091548),(1384,3416421),(1385,572023680512278584),(1386,3416373),(1388,210015244394575),(1389,4686017992405652463672),(1390,1148521271623278765),(1391,2924841),(1393,196819494158374),(1395,1612358493171146822),(1397,4611956265194912890900),(1400,129758144356522),(1402,544992184458739750),(1403,1387139475112755220),(1405,23892639749),(1409,1711436585461358651),(1413,68727597793345),(1415,3449175),(1416,17114587310),(1417,210015244476481),(1420,27918278712),(1430,3984978655114875707442),(1431,15906717868),(1434,14228742341),(1439,208915598417973),(1441,27985420395),(1442,25301065835),(1443,104466155413658),(1444,130304276013204),(1448,16980517045),(1457,563003834994532405),(1469,486442641329111076),(1479,11363464597822077575204),(1480,196819964190755),(1482,11363464596172608708628),(1484,881506398875245757379910189092),(1486,3449191),(1491,4058747620859293614121),(1492,1612349146651181097),(1493,1603340847884443689),(1496,1387144423384981540),(1497,1612350796187099206),(1498,1720480623255085150),(1499,27985420401),(1501,68727597400120),(1502,68727597793336),(1508,563016478237327389),(1509,1612350795918204966),(1510,112163139592373),(1511,1153054011328929968),(1512,68727597834296),(1514,229253677752355),(1520,3449189),(1522,1603343596931948585),(1524,1720444884026400827),(1527,3481969),(1531,15705358435),(1535,2072748),(1536,1144030866067587135),(1539,25636626463),(1542,107606351922296704683540516),(1546,1085498367852257482),(1547,8892402627796157341872),(1549,1080980467190964308),(1556,16980123837),(1560,1720444883825385566),(1565,210015244632155),(1570,1058450378654703789),(1571,132507057873052),(1576,170428463489049),(1584,116558635663509),(1586,14094370921041806483550),(1590,1085498367852232860),(1592,131955623403632),(1594,92369178271801),(1599,1085496716369977517),(1602,206720266993785),(1606,126458065084500),(1607,15385620501941931622450),(1610,4612194981814492168239),(1618,206716306628649),(1620,1396185707433099286),(1621,196819762864175),(1623,208915598319661),(1628,96718530190178667869995049),(1641,11363739317399145783337),(1642,11363685296194319745077),(1644,1603340845535633449),(1645,15385070979222629425188),(1647,23891640325),(1648,15532644931812305838116),(1652,1603340846676647972),(1665,544968544220520489),(1666,229256563482677),(1668,77380144848956864553558189),(1673,16980517051),(1675,208915598368813),(1678,27985420365),(1681,1135006073419169829),(1686,229254751805490),(1688,25703719025),(1693,563016477834649641),(1695,10920972421984172711944),(1696,208915598368797),(1700,170980635459634),(1703,231453775061042),(1705,9445602263833278488729),(1708,231454446207044),(1711,544994935116832809),(1712,209464213651524),(1715,6166585413865649138679527527186440),(1717,1941693),(1718,1153043564290711712),(1721,1720444884228071486),(1725,14094708658021329158191),(1727,112162938249370),(1729,71939609532131683140452521),(1730,199567937781810),(1732,4169446102448839475241),(1733,869299194237984938),(1736,544994384287301682),(1742,1139515171880214698),(1747,107605761446326966176481300),(1751,68727060840516),(1755,1396185707835703321),(1756,1711436585125814331),(1759,210015244656687),(1762,4612231013360290168885),(1769,207266330976285),(1773,1720571878760570927),(1775,1396146674367512598),(1778,1071986469458370723),(1779,1058458075168858268),(1781,1711436585125765173),(1784,1396185707433099302),(1785,1396148323836280854),(1794,195720318345284),(1800,563009333626552370),(1802,12483723315),(1811,14094852773211150008351),(1815,70126220762172394527023240),(1816,4686036005156035239995),(1817,13356212885382383886434),(1819,864788446912536744),(1821,9372081028507381432372),(1822,572025879401316417),(1824,1396185707432951830),(1828,954862087250583604),(1833,563016478237351992),(1836,109963243364404),(1837,8892402629997260972201),(1847,1745068),(1853,9445602263834016809135),(1855,4464553463685533098037),(1864,112163139592379),(1866,4464594007628192350258),(1875,230905830973493),(1876,563009331411771418),(1877,572025879535648830),(1883,72846562344937562890952873),(1890,9445818463005819003055),(1891,96718677547956825762471968),(1897,117110941851801),(1902,911200040095977542840100962412),(1924,99517682000020),(1926,116561118437433),(1927,139652204839033),(1935,138554573144173),(1937,139651399532665),(1940,138551887888505),(1942,128657088520298),(1948,3800470677031989239849),(1958,9298212981914779746415),(1964,102264782921786),(1970,918840439003709588),(1978,13423018105),(1981,139648178307193),(1984,918837140468826260),(1985,77078356138423476800716986),(1989,1558295504554115098),(2010,9298240003516906070080),(2028,1144046255204180077),(2031,93090424430650735255265330),(2037,116560715784250),(2056,959372836052836505),(2058,1035933475935141951),(2065,105564391546937),(2068,954862088324022309),(2071,138554169589859),(2075,77380144655278989490118816),(2076,103366643802266),(2105,905323042246467737),(2106,1058448727910678691),(2110,116560313131060),(2116,1053958871238778986),(2129,1711499812682547325),(2130,1697989013800435837),(2131,860288694569083016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474032 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd42438af100a5 0x17fc04686290c5a 0x1242e08655048e 0x53c16087a300f6) (w 0x85c2c0815f0072 0x2fa44538113061a 0x684041851100f2 0x160402f806b042e)) (q (w 0x160407d802d043e 0x2772029cd13005b 0x2a1c06e405f8b86 0x14c78787171106) (w 0x2d4401c85810dda 0x35ec2c44053805a 0x1cec130847880d7 0x1e6327868b0c52))) (q (q (w 0x84c01d80df0059 0x1814367407b80a6 0x1c540d386670a1a 0x1e8c45385930a8a) (w 0xad412983db0a26 0x91c2e08d130106 0x68410b873b00f2 0x484167864f0b02)) (q (w 0xec17e807b16a2 0x3c3a016c02d00a6 0x3f7c41940538b02 0x1f4c5cc407995aa) (w 0x369c45c407b9082 0x8601280210046 0x170c31e81c30bb1 0xf9400a80b48047)))) (q (q (q (w 0x98c5a48d9d06d2 0x59c126839d17fe 0x962c380d8802b 0xb5c2a38d9113b9) (w 0xc6c1d780150d66 0xd7c3ea872916a2 0x23601687090b02 0x234012c7290049)) (q (w 0x1b9c016408d805a 0x2d441d78014816b 0xb2a00ac02d0e52 0x19a45d98a650a6e) (w 0x20c1288b5103da 0x20241238297109a 0x57c3d0885d0f4a 0x2d41888213002a))) (q (q (w 0x160404681a10a26 0xb4012802d049a 0x276c1678e94802b 0x1ca4086402593ba) (w 0x1f542a38024811b 0xb42d28f82804b 0x1c242c0802481b3 0x5401680030666)) (q (w 0x39fc4d34025816a 0xd7c3ea8547191a 0x160405a8025011a 0xb400a80030e12) (w 0x71c1be8bb0804b 0x36428681f481bb 0x11d411081ed1a26 0xb400a80030526))))) (q (q (q (q (w 0x16040d0821704a2 0x3741478253048e 0x21741328bab08e2 0x1f840d388410fa6) (w 0xa5c59688b10f42 0x84c18880b5048e 0x68428982170116 0xb3c01c824d0b02)) (q (w 0xb400a8003004a 0x167c3e084be816b 0xd5423880c1116e 0x1f4c3f782eb171e) (w 0x1e8c1dd836f1082 0x20c0d185c11162 0x1b9c04681ed048e 0xb3c05a86110032))) (q (q (w 0x94400a80030072 0x940d08513042e 0x56016824d0b02 0x960f38233035d) (w 0x76045801d0425 0x187a016c11f0ac5 0x24d400a408d9b0a 0x540548292816b)) (q (w 0x151c0f140a98b02 0x32144418a8707b6 0x160449e82930016 0x6740cb40d9802a) (w 0x1cfc06ec293066e 0x22c403d40df802a 0x24d405480d880f7 0x175a029c053002a)))) (q (q (q (w 0x9fc53240d9899e 0x3ee6b9866b0772 0x4364b2832b1325 0x1f54167854704cd) (w 0x2a400187090b02 0x44e02986e7016a 0x44c054858101b9 0x14e00a80530e56)) (q (w 0x1cf4157865b0571 0x170c03d40dd802a 0x259203dc513038a 0x392403d8c0112aa) (w 0x385401c87090b86 0x3422089d0891a26 0x14342fb8bff0706 0xbb208fc0150e7e))) (q (q (w 0x1f843e98ca91026 0x29a096c8331162 0xbb421c83750126 0x2b5401185db171e) (w 0x24e0e285c315a2 0x8c2ed84731acd 0x2ec57b87d9108e 0x38413581070f9e)) (q (w 0x1f846f88ca903ba 0x272409680930f72 0x8744ed811f009e 0x71403d88c9134e) (w 0x2a41f885c320fa 0x67407b80390d62 0x8e70a80150226 0x47c2c786670421)))))) (q (q (q (q (q (w 0xf342b48621041a 0x8c4ee89ad0a26 0x344c00a81131c2a 0x3c0ca84128047) (w 0x3b1420a409387fe 0x2b3c16184070d5e 0x30a42c38bff0412 0x15544ad819d023e)) (q (w 0x25f42a8897b0a1a 0x1cfc05487090046 0xc4d04023802a 0x17a433e8322814f) (w 0x2e9c3f0884d1bbe 0x323c37081e50532 0x1b9c3ea86b313b6 0x1ec4f288c9006a))) (q (q (w 0x2a408880150b86 0x8c0538f2d059e 0x8e06e80a912a2 0x2a401aca4d04a5) (w 0x684090851300f7 0x8c18880dd0116 0x144403d4023816a 0x48418880530116)) (q (w 0x24d401180530342 0x2d4400ac581002a 0x5405480de8047 0x55a00ac5810046) (w 0x1d1c34585f706c2 0x2d8c29982cc8047 0x7c41af8381078a 0x357c4be804902c2)))) (q (q (q (w 0x24f44f1805f09c6 0x3a9c0bc4053802a 0x1d84657845111da 0x22144458ac71542) (w 0x1ac44be9029194a 0x11ac4f189931192 0x3054225405f802a 0x42c2458461166a)) (q (w 0x1a2c02f807b8092 0x24f42fb850d00a6 0xe44f2829301ee 0x14e37385471326) (w 0x177202fc20f042d 0x94c0e280a792b2 0x1d1c37f836d040e 0x85c42088930fa6))) (q (q (w 0x22c1888b631162 0x2a600a82cf03ae 0x22c442087d3014d 0xf343eb81ac814f) (w 0x35fa05ac37711e2 0x2a340f985f307fe 0x52c05380b50106 0xaf420086311ad6)) (q (w 0x305c52d86cf0b1e 0x9443a386210046 0x14342fb81a103ae 0x94c0e2868b059e) (w 0x83c1af4023802a 0xec0eb82530046 0x6842a281a70a22 0x2a4345807b002a))))) (q (q (q (q (w 0x69c2fb850d0072 0x48414985110a8a 0x75a011c0530342 0x8a029c01500be) (w 0x63423740238dce 0x18c462386670d1e 0x1d1c14d82c5007a 0x1ee00a835c80bf)) (q (w 0x42c0b680bd0e71 0x29e19981110c42 0x1c60948c4700e1 0x29e4c980a70219) (w 0x157423384231c4d 0x164c44a830f0bea 0x2a846578d1d1016 0xb3c41940a997aa))) (q (q (w 0x16da05ac6ed110a 0x2144187854f0002 0x2b5468e8caf016a 0x232437688851542) (w 0x3234053801513c6 0x24f42a389930046 0xe1c0e387f4814f 0xe240638aea816b)) (q (w 0xb141a081588177 0x29c1678120817b 0x210429388b0818f 0x17040e28a811522) (w 0x2f605e829a81bb 0x2134263822b0bc9 0x10a413e80790896 0x122c22782f7166a)))) (q (q (q (w 0x1814024810b017a 0x75c14980dd04a6 0x91c2e081a10242 0x31c2868023014e) (w 0x6ec0844079802a 0x85c0e28253007a 0x224c3e98b3f05da 0x14ac41988b1109a)) (q (w 0x75c03c84310a4a 0x91c2e081a10242 0x31c28680a70046 0x29c0d0811b002a) (w 0x2f4463840238072 0x54011817c80f3 0x2dc35a40a78072 0x8c5db81ec818f))) (q (q (w 0x37600a80a703ae 0x109c05b8ad91261 0x32bc3228346816f 0xe1c0e38ce081bf) (w 0x5a46df80b681c3 0x94444a80df059e 0x37e00a803b03ae 0x10f428b80c10a59)) (q (w 0x2ec05b8347075a 0x38416781691b7e 0x37c44c8be1104e 0x18fc0d0812104a2) (w 0xec0eb802303da 0x229443687e1014e 0x2da05dc01501ba 0x2ea060c5bb1552))))))) (q (q (q (q (q (q (w 0x20f205dc0390dce 0x48400a81d7059e 0x93412385c10c7e 0x7b400a81d70342) (w 0x8c05380bb053a 0x17dc3674023802a 0x153c00f40a78a1a 0x1d1c0538e588177)) (q (w 0x138c4cd868b0c62 0x267c5de8015133e 0x2a1c4d08153002a 0x1aa06ec6ed1106) (w 0x263470a83cd02d2 0x138c31c868b01c6 0x2a1c4cf85e10c62 0x2ef400a899b145e))) (q (q (w 0x1bb444189a1133e 0x5ea035c01501ba 0x1a1c6bd8e1507d2 0x18e4324830f10ca) (w 0x2a1c2f0863109c6 0x2ef43338023145e 0x1c043878ab71ba6 0x374035898f0e6a)) (q (w 0x268445c899f1336 0x220c54388851542 0x267c5e880150dda 0x1a2c72d406b802a) (w 0x39ba06ec63109c6 0x1d1c2fb850d1a12 0x281c3188f2901bf 0x165c28440e1802a)))) (q (q (q (w 0x23dc0ee842709d6 0x222c3b081c5040a 0x18e44418a2f150e 0x1f441588353068e) (w 0x2a8444a8649072e 0x38e32586ed110a 0x261406f854b12f5 0x84070809501c6)) (q (w 0x2b4456a8a87145e 0xfc437688851106 0x18c403585e10046 0x3942bb865681c3) (w 0x1d8c47085b1061e 0x165c00940e5802a 0xfe42af841d078e 0x4fc36f82d30246))) (q (q (w 0xba42ed80a50276 0x3941bf8cd5172a 0x202c56a8ad111c2 0x1d8c4468765110a) (w 0x543768883150e 0x1e5c05184768027 0x171c2e282e70ac2 0x12c42ed8da70db6)) (q (w 0x188a02dc05b096e 0x4c00a89c503ee 0x2b54405876500b6 0x2214446834f15a2) (w 0x348c4e286ed0062 0x38403588e11312 0x2540714013802a 0x220c5178a8712f2))))) (q (q (q (q (w 0x2b540108ea70dda 0x1bb44428ac715a2 0x1ac07080130bc2 0x1c3c14082308027) (w 0xe3405183cd06b6 0xc3c3e487f708ce 0x540a188e1072e 0x8c1248e6e8063)) (q (w 0x2562c9855c80b7 0x16c01840a3895e 0x2a1c44287ed07e2 0x303202dc6ed1106) (w 0x4e41a9880d0a96 0x50c051805b138a 0x2b4456a880b19b6 0x171c2e2888502a2))) (q (q (w 0x58c36d86dd0b86 0x262469183a70dda 0x1ac011852311c2 0x4c5de80150026) (w 0x54427582e68027 0x57402080cf0002 0x202c56a8d3b038a 0x22541da879906a6)) (q (w 0x2b445508451195e 0x275a000c6ed110a 0xfc46b3800101be 0x222c3b081c50a46) (w 0x239444a83970fa2 0x12345508451195e 0x282434586310c4e 0x221456885651406)))) (q (q (q (w 0x54507898b0dda 0x10659f89c68003 0x1bb44428aa10002 0x283c5de8015141e) (w 0x5403580230026 0x62c3c680c88003 0x22fc17883fd05aa 0x4e02c81c1054e)) (q (w 0x1b0437680851365 0x396c36c86670d2a 0x5416285f90e8e 0x164c309850880b3) (w 0x34b202dc8830a32 0x1647378653205e 0x5444282cf140e 0x1bb4000806b0046))) (q (q (w 0x2160fb809680b3 0x1bb44418015150e 0x17e406e405980b2 0x2966a980328147) (w 0x1ba051c0a30df1 0x274450b806f8682 0x2a8405180230a96 0x28e02c8001110a)) (q (w 0x146404f84d90059 0x2ed463280750d0e 0x1e642c9870d0ed2 0x19241cb83b510d2) (w 0x332016c5e109c6 0x1434531802d144e 0x17e46578895150e 0x152c75389b6805b)))))) (q (q (q (q (q (w 0x8c0108b43005a 0x202c56a8aa115a2 0x3a9c4e040219a0a 0x220c56380a30042) (w 0x164000806b110a 0xb603780228043 0x1bb2010c0210dd9 0xdc5018a0f168a)) (q (w 0x40108a09002a 0x861e480228003 0x601180010791 0x18ba01bc0151e51) (w 0xa3471b405983fa 0x17dc28680a70da6 0x252037c68b0c52 0x1b7c0c285db083a))) (q (q (w 0x11ac32082370dba 0xb9a03ac01511c2 0xc43f984af0f26 0x50c7378249071a) (w 0x1b742e385c502a2 0xe9c66c8cdb0db6 0x1f4011852300ea 0x202c3f68ad50d62)) (q (w 0x2f946918883150e 0x2214568806b1312 0xc600a80010dda 0x10ec26782cf0269) (w 0xfd4213876d003e 0xaac3b1840b0416 0x262469180310b76 0x2b6c235806b11c2)))) (q (q (q (w 0x222c3b0888515aa 0x43768883150e 0xc60008bd1002a 0x54018802d1281) (w 0xc600a8084805b 0x1bb44418a87005a 0x54794800117a2 0xb45e88000805b)) (q (w 0x283a016c0230792 0x54000802d17a2 0xb61ba8d028003 0x5ca000c6e70001) (w 0x9a436b8695032a 0x143406f8e6f04de 0x5ac08a406b8bee 0xaa4569870f03be))) (q (q (w 0x283c6ed88e11e9a 0x1d600a89f90b82 0x23840168cd30b61 0xb3c11b402d802a) (w 0x1ac401688e107e2 0x348c54084b70c22 0x544cf898913f2 0x4c07e820a805b)) (q (w 0xdf41538255115e 0x17341f588630c9a 0x148c358802d138a 0x17043418ddb133e) (w 0x26246918a81096e 0x4e00a861113f2 0x1d400980f31549 0x1d845298a870eca))))) (q (q (q (q (w 0x220c4468ad115aa 0x1bb41d388851116 0x283c4c4899f0046 0x5400089f90b82) (w 0xb628c83c88027 0x301c16d82d90185 0xf2428c88330752 0x220c54388851172)) (q (w 0x294c4418a871bb6 0x1d64d086ed1116 0x2a1c1018bc9061d 0x265a03ec6ed1106) (w 0x401186ab00ea 0xf240718bbc80eb 0x1ac44c081c50506 0xb54054408587e2))) (q (q (w 0x2562e085191066 0x222c529809f8792 0x2bec441882b150e 0x294c341888515a2) (w 0x2b4457d80850b82 0x222c3b08883150e 0x27a042c6ed110a 0x26f2051c5c10d06)) (q (w 0x8c04280a3167e 0x20ac543888b14a6 0x2a845688afb1106 0x21600086ed110a) (w 0x27a051cbd113e9 0x17043418ad115f6 0x20ac543888b14a6 0x214051809f9106)))) (q (q (q (w 0x4c03a86ed110a 0x359a042c0230002 0x1dac3e684330176 0x20cc1a38353019e) (w 0x11446578519112a 0x2a0455a85c11542 0xfc41e48ad1038a 0x262c57d888b0ec2)) (q (w 0x1bb44428ad113f6 0x221455080850082 0x4c00080230dda 0x2e4408a401380ea) (w 0xaa4569870f02d6 0x294c44288e11e9a 0x1bb44418a871116 0x1d600a89f9141e))) (q (q (w 0x199c39c803d0065 0xf2404b8c3b0772 0xf63768883150e 0x2a2c569816b01e1) (w 0xf450380f315ce 0x294c6ed888511c2 0x220c5438a0f1116 0x544fc85c10dda)) (q (w 0xb3c2488832807b 0x22142e0811515ea 0x2163768883145e 0x29bc2ed81430201) (w 0x6fc46d813905d2 0x542e088e105a6 0x376c2e680848153 0x2a1c4458a530d06)))))))) (q (q (q (q (q (q (q (w 0x2a42e086ed1106 0x2b444cf88e10d62 0x1844376888515aa 0x2a2a042c015138a) (w 0x27140428a07078a 0x2a1c6ed8075007a 0x1bb4445888314a6 0x283c4cf80130046)) (q (w 0x5400089f90b82 0x81a03ac421007b 0x2f44eb4085824e 0x2a62a7854b12e6) (w 0x92a042c7470109 0x2144b486ed00be 0x4c0118d051356 0x44fd899700ea))) (q (q (w 0x2ee3768885007a 0x34742fa84c10e85 0x2a8468b85c10d06 0x2f41bd8bba817b) (w 0x2a1c4458a53110a 0x176205ec6ed1106 0x32632586fb04ae 0x17c4c6808502a9)) (q (w 0x20ac04a80bd0dda 0x2a1c4458a530d06 0x170437688851106 0x22145688afb0792) (w 0xf400080230dda 0x17e05d80750026 0x4a03ac51f03b1 0x26f2009c05f0152)))) (q (q (q (w 0x2c6400089970eba 0x263a02fc013007a 0x324415807d012a 0x221468e8ad11542) (w 0x294c2e086831bb6 0x1bb44418a871116 0x1044d0407d8792 0x2b445508afb00fa)) (q (w 0x4c02f86ed110a 0x4e01e80010046 0x28c376809f1109 0x4c71d8bd11412) (w 0x540008023007a 0x260428c8a4c8027 0x27e42718bf7049a 0x25a201ec0150032))) (q (q (w 0x61c39c89cd0aae 0x26f201ec0db007a 0x64271803d1b8a 0x27e4051801513f2) (w 0x146443d403d802a 0xf400182cf049a 0x600980010006 0x13ac3e481bf0049)) (q (w 0xb3c2e08353072e 0x4e32583a08007 0x2622012c0151365 0x5432e403d802a) (w 0x17e00a86648083 0x283a03ec0150cc5 0x544fc4095802a 0x28e00a8a06813f))))) (q (q (q (q (w 0x2712054c01512e1 0x540eb40bb802a 0x32600a8a00817b 0x22067c01511c1) (w 0x5414a4009802a 0x37600a8f1e81b7 0x4ca06fc0150539 0x5476e40e1802a)) (q (w 0x39600a830681c7 0x7da078c0151f69 0x5413c40f3802a 0x40600a827c81fb) (w 0x19a04ec0150139 0x1dc05e4015802a 0x106c61840678242 0x41e0b2855c80ef))) (q (q (w 0x2294055868307e9 0x20cc3f48a530157 0x1d2084c6e10f42 0x224c0df87a30fd6) (w 0xa2416888cb1132 0x48405e82510106 0x1f8442680aa80eb 0xb3c2e081090006)) (q (w 0x1d2001c30f01a6 0xa6c01940758b82 0x186a055c023010a 0x94c0e282cf1066) (w 0x8428c80750156 0x2f4318864b0c92 0x1ac430883f10242 0x1d600082470b82)))) (q (q (q (w 0x37ac44c802d0f45 0xb605e85c105a2 0x47462381370005 0x2d412880850156) (w 0xb404183c9017a 0x484308824700ea 0x170401a80010046 0x91c03a83c90a32)) (q (w 0xe00080230242 0x14a444c84af1ab1 0x164c28c80030df2 0x91c2e080750792) (w 0xe00080bd0046 0x164c03382390105 0x8c001868b0042 0xb3c04e40038002))) (q (q (w 0xf2405e81ed0c7e 0xec09080230006 0x360c1a440038002 0x314474882630772) (w 0xcb408e84c300fa 0x8c04282c50bf2 0xb63a380010242 0xb54402807f0ab9)) (q (w 0x2dec420838905a6 0x94c0e285650fea 0x440338083005a 0x164c28c8c3b0cce) (w 0x22c05a83110042 0x84c5a188a50fc2 0x40908251017a 0x7b445d83c88043)))))) (q (q (q (q (q (w 0x84c5a188a50042 0xec05e80230006 0x71c19e40038002 0x2aa426f827b038a) (w 0x1c4430b870f112e 0x34141df87ff114a 0x5bc03b402185a2 0x6fc3ff884d114a)) (q (w 0x1fd45a18a5f01fa 0x84c0088101016a 0xbdc10b81210116 0x460008247017a) (w 0x394329823d105d 0x164c05e82f71cde 0x20c00883c90076 0x85c17b86b10042))) (q (q (w 0x2f4090803b0006 0x8e2008c0010046 0x107c006402d8d16 0x175c5a18b630ffe) (w 0xb404582130622 0x2f843f181bf0142 0x60441a8ea7112e 0x178417e8053059e)) (q (w 0x1ac401080830022 0xec09082510046 0x405e82f7042e 0x4fc1d6400d8006) (w 0xbf40a680a11d8e 0x2fbc54387650182 0x227c5f087d70fc6 0x2d444c889b1126)))) (q (q (q (w 0x340f6863f1452 0x2f4001821705ee 0xe000803b0242 0x932006c0e71165) (w 0x48418882cf1a9e 0x4600080030032 0x226437d836d0149 0x2f40c382c50022)) (q (w 0xc00c808b0e5e 0x14645bd40118002 0x86167824d038a 0x484010801104a5) (w 0xc00c808b0622 0x1c1440a40118002 0xb3c12680230a32 0x6404583110242))) (q (q (w 0x2f400882f70006 0xfbc03640118002 0x1b0c81b402187d2 0x24646b585a51622) (w 0x674398850d0c42 0x4601c80108047 0x1d0a01ac23d02ad 0xe4000405387a2)) (q (w 0x2f431f8e108003 0x17041268519059e 0x40f680030242 0x600082470022) (w 0x2008c3931889 0x601c80030dce 0x8d46558b91045d 0x2001c6690c6a))))) (q (q (q (q (w 0x10b4000403985c2 0x41400c842080cf 0x1de0c3803280eb 0x1bfa03fc0011da6) (w 0x1aec0d4408586f6 0x1054286848b0b66 0xe8c398821904d2 0xbca050c0011cde)) (q (w 0x2841ef8b110806 0x1cc410c826d0a1a 0x2860008e6f0746 0x1ea052c00b0001) (w 0x2a2055c0011da6 0x1d405580b58a9e 0x234c73784688157 0x42c024848b0852))) (q (q (w 0x419d850d0c0a 0x2d403a80370183 0x146479c40d380ea 0x3242e48025049a) (w 0x2ac05d81050032 0x1d404f80d3007a 0x40058a1700eb 0x152c4e840ab97a2)) (q (w 0x43c217804e8193 0x406a8337033a 0x1d45e880c8809f 0x429437640ab8156) (w 0x1d603a80ab0193 0x36a055c0a5006d 0x1d40558001085e 0x2f2a055c07500f6)))) (q (q (q (w 0x34e22c80c305c6 0x1d603a80ab0169 0xa4a055c4850535 0x1d4005874700d6) (w 0x8ec73740db8002 0x40f781cd036e 0x3c245a482c881cb 0x298c07280811cde)) (q (w 0x396000850d0bee 0x3e34a8eb7001d 0x2a847ac8db90199 0x36c03a85f7114a) (w 0x3342a7812a819b 0x10bc07284e30792 0x403a80db0e2e 0x160c623806e819b))) (q (q (w 0x1d406d80cd0842 0x3c06580c4819b 0x42c717816108c2 0x14342fb833b0092) (w 0x131c03e400f8002 0xcec02488d30916 0x3faa03ec0010a1a 0x36c066835f1ca6)) (q (w 0xa4a062c0750dce 0x36e05280cd8792 0x32a207ec3f30001 0x285c7ac850f001a) (w 0x1bb44418a2f1ef6 0x1b9c06d80a5018a 0x3606280c900ea 0x31600683c91279))))))) (q (q (q (q (q (q (w 0x32600083ef0575 0x40068ed30065 0x337a06dc00d127a 0x16c5de41018c7e) (w 0x1bb44418a8700a6 0x1ac403a85e10766 0x34791800d018a 0x36c851400d8032)) (q (w 0x3437688851542 0x1d1c035400d8842 0x248429c8ca880a7 0x28bc5438095004a) (w 0x1b9c00686ed1106 0x3d4000400d80ea 0x16e769893c804b 0x16a035c00101de))) (q (q (w 0x2ac00040758016 0x3160358f748157 0xa4a06dc32112d1 0x1ae03580c50156) (w 0x55c5e682c30515 0x2ae0668001079e 0x34035807518e9 0x3e4000406b8002)) (q (w 0x2ec197803c80eb 0xd7c197897c818b 0xc6c05d40cd8a8e 0x3e6217800081eb) (w 0x4260008171029d 0x4260848f0d0019 0x2a2035c00d00d6 0x2f3c5e640a98642)))) (q (q (q (w 0x1d1c16285f9064e 0x311c03e410b8002 0x42fc9073001e 0x1f6217893c801f) (w 0xf34190812b0191 0x3407c85f11eb2 0x18fc37c8893150e 0x3e4054806b0b42)) (q (w 0x3bc49e406b801a 0x1ac149800100d6 0x436769800080d7 0xc3450984c50011) (w 0x3463a8001001a 0x151c070400980d6 0x1a7c1db889080d7 0x24005893c81c3))) (q (q (w 0x2600482930002 0x25ea087c31f12f9 0x2403a4111863e 0x340048f0c80eb) (w 0x34004814f00ea 0x3c4197825c80eb 0xcbc4c240f1818a 0x1d481141139382)) (q (w 0x1fc004c00d0012 0x93416b802880eb 0x16842e0863f0012 0x9406d80a91eb2) (w 0x24373800d00ea 0x4077893d0013 0x940048292804b 0x4005804e8013))))) (q (q (q (q (w 0x43c2a881108017 0x24006800b014a 0x424006800918ea 0x16c0004009801a) (w 0x40446c400b814a 0x3440c882b6801b 0x239c09282fb081e 0x93451683dd1b16)) (q (w 0x9600083370722 0xa6060807d0001 0x3e040e7804306f1 0xfa41f7844300da) (w 0x13e00080d50a62 0xdb4038803506d1 0x221455086fd00c6 0x2c06680090dda))) (q (q (w 0x16e004804f0052 0x1c6318806f09c5 0x5c0984075977a 0x21c1b4808918fe) (w 0xe6411e836307da 0x39bc2c1857f00c6 0x2437688851542 0x2c02d80012046)) (q (w 0x24421340178052 0x4f42cc852d0ac2 0x2cc4a680550286 0x26e44de838b0a26) (w 0xe412d8009069e 0x7c69f870e80ab 0x1dac80a89810b12 0x1d8c1c2801306a2)))) (q (q (q (w 0x209407b864900aa 0x408c5dd825b1016 0x138c57d86110016 0x2b443b08a53150e) (w 0x222c4418ac7177a 0x2c81186ed110a 0x408c23586b100ea 0x16c00b8f0f0016)) (q (w 0x2d240cc40138052 0x473780630732 0x2214550800901aa 0x2c01490230dda) (w 0x4c49e40178002 0xc40274013802e 0x220c54380950012 0x4c01480c50dda))) (q (q (w 0x1ec00980370016 0x408c5de40138026 0x2acc38f8aa6802f 0x39bc5a487f91e12) (w 0x7e000872f01aa 0x2c01490230841 0x7c03d80130032 0x2009c0090026)) (q (w 0xcec0004029866e 0xde19a80008063 0x2027c1cd0001 0xe6400040558722) (w 0x1d617c800080b7 0x203ec0390391 0x354000407f85e6 0x2265208000810f)))))) (q (q (q (q (q (w 0xe3a048c39b0001 0x38bc00040a58072 0x2ce14280008153 0x2062cf810001) (w 0x3d9400040cda022 0x3563fc800081a3 0x206dc2df0001 0xde40004101a0e6)) (q (w 0x43e5a480008213 0x201cc0390749 0x3bc00040d781ae 0x32e065800081df) (w 0x2040c0810001 0x2a3c0004111945a 0xbe0178000822b 0x208fc3310001))) (q (q (w 0x2b400041219b16 0x23e0478000815b 0x2039c0730001 0x424010400181f6) (w 0x5e00580168043 0x3540bb81830c51 0x239c00b80dd0212 0x39bc2bf810f018a)) (q (w 0x2c004808701f2 0x151c60d40878026 0x4c63840c58026 0x31607c80c481ab) (w 0x4c12683c900d5 0x220c543844880d7 0x3f642c980f10dda 0x1ac06280130016)))) (q (q (q (w 0xa1c0a0835280d7 0x1164344802704f6 0x79443485e909ba 0x192402888fd0b82) (w 0x26144fa83b10c96 0x2a8406e86111382 0x1d9431f8ad1001a 0x220c4468a53145e)) (q (w 0x408c37688851116 0x1c24062800b0026 0x3c345de400d80d6 0x3400580f9004f) (w 0x1ac006801680d7 0x4c1e48c70801b 0x2c2c4dc40178c7e 0x151c00b83c90016))) (q (q (w 0x2c4c3738a08802f 0x44c3768883150e 0x4c4e080d501f2 0x18fc00b800d0016) (w 0x340438026801b 0x3e403d400d8016 0x5040524017801a 0x33c004834f1972)) (q (w 0x2ec00980a30556 0x23f2013c00b001a 0x2b8c338845903d2 0x27c2e081e51752) (w 0x3cc1e083c30dce 0x33c3208643004e 0x294c44280a30176 0x1d944418a2f1116))))) (q (q (q (q (w 0x4c07a86ed111a 0x3400b803d0016 0x3814259802680d7 0x74c1fd40279112) (w 0x3cc2dd85cd0282 0x34a03dc0bb012a 0x2b8c0de83c305b6 0x794537802711fa)) (q (w 0x134c5178a53019e 0x222c5f7894501c6 0xf403580a30176 0x220c4468765002e) (w 0x3d4376888515a2 0x9e006800b0026 0x1ec01386e7013d 0x134c07b8a870556))) (q (q (w 0x2fbc03580e3128a 0x22343b288831116 0x5c01e80f50dda 0x34051800b0176) (w 0xf54388400b8026 0x36c737400d8b32 0x2c50b84e30012 0x53c5de40138c7e)) (q (w 0x3f400980178016 0xf6412081208027 0x4c0058292804f 0x1ae32880d6807b) (w 0x1ee0058c751779 0x41400c84e3007a 0x23c2bf86a8810f 0x4441ee88710022)))) (q (q (q (w 0x285a04ac00900aa 0x254148800b17a2 0xf404381050016 0x44438808e812b) (w 0x15408883dd18c2 0x27e004800b011f 0x25404f829100f1 0x21c082803d0016)) (q (w 0x1e4271807a80f3 0x239c03a403d807a 0xca03acc610242 0xf4005805380a6) (w 0xca03cc00b0526 0x1ee01e800b01ca 0x754040849d0111 0x243138de5023e))) (q (q (w 0x9cc035800b04e6 0x52403c800b00f6 0xa4c004803d0d16 0x1e400b40098016) (w 0x2f42004c00909c6 0x2c50b800b18ea 0x41d2004c0130012 0xa4a009c04f03de)) (q (w 0x2c05a800b0012 0x55c07083fe8013 0x379a005c0731556 0x2441b283630252) (w 0xf600480bc802f 0xc3a027c00904a1 0xf40278d411a2e 0x31b4034802e80d7))))))))) (q (q (q (q (q (q (q (w 0x5427884e90136 0x1d1c01486210126 0x472013c02700aa 0x2174719402f8a92) (w 0x1ce03b810480d3 0x39bc136852f01a1 0x69c10c80a10992 0x474039804b0a9a)) (q (w 0x240828731021a 0x57c6a48df280e7 0x1d203bc0090106 0x1dc02a811107ba) (w 0x94c07381e5063a 0x66c0118187023a 0x1724126851900e6 0x91c08280190426))) (q (q (w 0x224c6dc40238012 0x22c00f803f0106 0x91c00c82130b92 0x93428c8023042e) (w 0x7e004803d020a 0x16fc1f28145168d 0x24456e8b110132 0x8c286857f1cde)) (q (w 0x20c01981050e5e 0x4740a780e7049e 0x6410985c9003e 0x14640118217048e) (w 0x7e0048105049a 0xc22039c6f90079 0x10dc07680c30786 0x29dc2f482db05b2)))) (q (q (q (w 0x2e743d18a691956 0x1cc44c8be10fc6 0x22c129811703ca 0x85c12382130b92) (w 0x13c12681a10a32 0x30414940738012 0x6400f819b00e6 0x6600481050046)) (q (w 0xec10b80650105 0x2401e83c9021a 0x7c0168018803f 0x2c4c4528aa100c6) (w 0x43410b803b0792 0x643738009007a 0x8e3738018803f 0xb600f80530031))) (q (q (w 0x150c16d82d90631 0x1f8c587880b1b6e 0x2c4c45388a50a9a 0x17842c9851901ce) (w 0xec00f811d0032 0x13c01683c9042e 0x311a00fc0230012 0x64007806f07c2)) (q (w 0xc446b080628047 0x7a2016c009007a 0x3844340867f0b3a 0xb421b8eab1c7a) (w 0x68428882170076 0x13c188821305fa 0x1c40118009007a 0x9340558019001e))))) (q (q (q (q (w 0x68408d803d003e 0x7c1498009003e 0x296c0f081148047 0x1d1c011868b004e) (w 0x1b9c31085f70216 0x15140d3850d058e 0x6414980290342 0x3a2013c009003e)) (q (w 0x5fc333841300aa 0xc4459780ff014e 0x542c7803b004e 0x69c2fb86210dce) (w 0xa4c2a28029033a 0x68401185130032 0x560048747003e 0x1c2013c6dd0bad))) (q (q (w 0x15140fc81a7001e 0x8c0d0803b05fa 0x7c00c8293002a 0x643738009007a) (w 0x3c00481ec801f 0x3bc07e8292802b 0x68407c80328033 0x2400c81a70a8a)) (q (w 0x1dc1ee8010803f 0x1b408e831d01ce 0x14642bf8583021a 0x94c0f28009049a) (w 0xdb403f40238012 0x2dec44981b90dfe 0x94014815f007e 0x7c2e085190c7e)))) (q (q (q (w 0xf4082824d048e 0x9600a800f0012 0xc74073808f00ed 0x14640118025023a) (w 0x794082824d0b82 0x24123801f04a6 0x86c2478038803f 0x216c1168229010a)) (q (w 0x1e8c0468b7b1126 0x6c041815f007e 0x7c10986690b92 0x4141268519048e) (w 0x3c004803d002a 0x48442c880e8047 0x2ea40af884d07ba 0x2433485c91b12))) (q (q (w 0x6cc0264025802a 0x39ec05c845f036a 0x6402a83dd0242 0x941298023006e) (w 0x41412685190e66 0x91c00f82130036 0x6601e8009001e 0xf400a819f1b5d)) (q (w 0x694240401b8012 0x1fac537830106aa 0x32545f08b9d17de 0x91444c889b1126) (w 0x2c0c1b883bb1d52 0x85c123808302be 0x37c126863f0032 0x2401e8015009e)))))) (q (q (q (q (q (w 0x1c646b6401f801e 0xd8c58881451566 0x8f402d8add06d2 0x37c00c80f91cde) (w 0xcc0078009003e 0x2b7c102402381f2 0xf400a863f0bb2 0x2cc2bf8090804b)) (q (w 0xaac0f280250372 0x85c0118253022e 0x7c12385c10032 0x226a011c0150012) (w 0xa7c37c827100d2 0x1042e0886d003a 0x91c01182130cd2 0xf400f805b0c7e))) (q (q (w 0x760078009002a 0x20cc44080510f59 0x92400e8ad11542 0x14642e080671cde) (w 0xa8c12980df049a 0x91c01182130cd2 0x13c31f8019042e 0x3c00a8009007a)) (q (w 0x144c0838f8a803b 0x19a431b80028047 0xc041928023092e 0x9dc40287c9103a) (w 0x1c5ce8bef10ba 0x226444d88930932 0xb6c16c8437087a 0x68441e8daf0df2)))) (q (q (q (w 0x93400f834f003a 0x91c06f863f0b82 0xf400a8019042e 0xe007804f0012) (w 0x1e00a863f0079 0x22644538c0706b1 0x6600a803d009e 0x7607780c90525)) (q (w 0x15c06580ad00bd 0x16452186290152 0x12401881010c5e 0x36dc1aa811d044e) (w 0x224c33387e30fd6 0x2c0c1b88e311132 0x17fc003808302be 0xc007801d042e))) (q (q (w 0x7e00a803d0012 0x2fc04080430041 0x1c37c40218006 0x429c0ba4023807a) (w 0xf3c0ab8017028e 0xc2ff80490062 0x7c00980210526 0x2401d801d05fa)) (q (w 0xf2405840138006 0x4e0048013034e 0x3f400ece3d042d 0x2401e8593000e) (w 0x7e004803b0026 0x8600480ef005d 0x2a1c0108b13042d 0x7c0d086f91126))))) (q (q (q (q (w 0x2401d8013000e 0x1740024021807a 0x1ea440b80d900fa 0x6c05b852d0b8e) (w 0x840d3819f19d2 0x2a1c4028dbf001a 0x224c5f0882717de 0x144c37c88991136)) (q (w 0x1844009801f0342 0xf401d800703f6 0x1b9c0048015009e 0x57c04e40058006) (w 0xf41e4803b0c7e 0x3600a800f0012 0x1ae42ef843d0089 0x3904182820103fe))) (q (q (w 0x2fbc0c485c501da 0x224c5f087e30f46 0xd6400c881f1136 0x1444603853b07ea) (w 0x1431f82530206 0x13c0048015079a 0x8040634013807a 0xd6c72083050232)) (q (w 0x119c1a3823101d6 0x1ac6a08d170f82 0x2fbc2e285c70c8a 0x1f8c3d18aa10fda) (w 0x4c45388a51152 0x1444081815f079a 0x18fc00282530c22 0x340d080830076)))) (q (q (q (w 0xf4027801508d6 0x340d0811b0012 0xc005800d8012 0x4e1e780168017) (w 0x10c02b806100bd 0x90481c80590c5e 0x1a84001800f1186 0xd41f640178006)) (q (w 0x45c015836d002e 0x2c10b80130772 0xf4006800504a6 0x39ba005c009002a) (w 0x9c52540118022 0x210424187e30862 0x2ab42318501114e 0x441dc83ff012e))) (q (q (w 0x33408e804b063a 0x164c31f800504a6 0xc01d800b001a 0x1601e80150012) (w 0xec0028d31025d 0x5401e80090016 0x462c980ae800b 0x140d0800b0076)) (q (w 0x54027803d0012 0x140668032800b 0x18fc2c9801d001a 0x5401e800b0076) (w 0x440d040058012 0x5401d800b000a 0x1b9c0278009007a 0x2410940058006))))))) (q (q (w 0xf34755400b800a 0x24007803b008e 0x36002803d000e 0x224c42e8a870001) (w 0x20c01d80231136 0x240058015001a 0x417e8eaa8003 0xf4003803b008e)) (w 0x60048005001e 0x86e70005 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h112 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z4160,Z956,Z956⟩,Z1619,Z2690⟩,⟨⟨(R u71 Z308 71),Z3854,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1126 7),(R Z1846 u108 108),Z2821⟩,⟨⟨Z548,Z3956,Z548,Z548⟩,(R u27 Z1339 27),(R u112 Z2042 112),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,Z1494,(R u112 (R u110 Z2367 110) 112),Z3386⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1001,(R u1 Z1650 1),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3880,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,Z1889,Z2845⟩,⟨⟨(R Z602 u5 5),Z3978,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),(R u57 Z2083 57),(R u123 Z3256 123)⟩,⟨⟨Z792,Z4062,Z792,Z792⟩,Z1517,(R u112 Z2411 112),Z3477⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,Z1045,Z1720,(R u50 Z2765 50)⟩,⟨⟨Z431,Z3913,Z431,Z431⟩,Z1202,(R u110 (R u70 Z1946 70) 110),Z2895⟩,⟨⟨(R u6 Z647 6),Z3998,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R u43 Z2185 43),(R u112 Z3307 112)⟩,⟨⟨Z856,Z4098,Z856,Z856⟩,(R u27 Z1539 27),(R u57 (R u50 Z2490 50) 57),Z3517⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3816,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),Z1775,(R Z2802 u114 114)⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,Z1269,(R u71 Z1988 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z697 7),Z4019,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R (R Z2301 u46 46) u61 61),Z3335⟩,⟨⟨(R u27 Z903 27),Z4120,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1570,Z2594,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z976 u52 52),Z4164,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1626,(R Z2694 u114 114)⟩,⟨⟨(R u71 Z312 71),Z3861,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R Z1850 u108 108),Z2830⟩,⟨⟨(R Z576 u108 108),Z3962,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R u27 Z1347 27) u59 59),Z2049,Z3211⟩,⟨⟨Z751,Z4046,Z751,Z751⟩,Z1500,(R u110 Z2372 110),Z3403⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,(R u65 Z1670 65),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3884,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,(R Z1900 u69 69),Z2854⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,Z1390,Z2126,(R u112 Z3293 112)⟩,⟨⟨(R u1 Z806 1),Z4081,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2422,Z3489⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,Z1057,(R Z1742 u114 114),(R u50 Z2770 50)⟩,⟨⟨Z443,Z3917,Z443,Z443⟩,Z1212,(R u110 (R u70 Z1951 70) 110),Z2902⟩,⟨⟨(R u70 Z667 70),Z4006,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u91 91),(R u44 (R u43 Z2227 43) 44),Z3312⟩,⟨⟨Z866,Z4102,Z866,Z866⟩,Z1544,(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R Z1798 u107 107),Z2807⟩,⟨⟨(R u27 Z486 27),Z3942,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1291 u58 58),(R u71 Z1999 71),(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨⟨(R u7 Z704 7),Z4026,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2311 110),Z3351⟩,⟨⟨(R u27 Z916 27),Z4135,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1582 u91 91),(R (R Z2618 u52 52) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,Z1635,Z2700⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),Z1866,Z2836⟩,⟨⟨Z580,Z3970,Z580,Z580⟩,(R u27 Z1377 27),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,Z4051,Z771,Z771⟩,Z1508,(R u43 Z2393 43),Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3721,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1693,Z2753⟩,⟨⟨Z391,Z3902,Z391,Z391⟩,Z1187,(R u6 Z1915 6),Z2859⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,Z1394,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3299⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,(R u112 (R u110 Z2464 110) 112),Z3498⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3789,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),Z1749,Z2782⟩,⟨⟨Z459,Z3927,Z459,Z459⟩,(R u57 Z1223 57),(R u7 Z1967 7),Z2907⟩,⟨⟨(R u70 Z676 70),Z4010,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R u44 Z2237 44),Z3320⟩,⟨⟨Z882,Z4109,Z882,Z882⟩,Z1550,(R u50 Z2548 50),Z3550⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3829,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,Z1812,Z2812⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3946,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1295 u58 58),(R u71 Z2004 71),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z720 71),Z4030,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,(R u112 (R u110 Z2358 110) 112),Z3373⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,Z1587,(R u123 Z2640 123),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,Z996,Z1639,Z2712⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3876,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R Z1876 u5 5),Z2840⟩,⟨⟨Z592,Z3974,Z592,Z592⟩,(R u27 Z1381 27),(R u57 (R u43 Z2076 43) 57),(R u123 Z3244 123)⟩,⟨⟨(R u112 Z778 112),Z4058,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1512,Z2398,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R u50 Z1705 50),(R u50 Z2758 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3907,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1194,(R u70 Z1938 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1414,(R u44 (R u43 Z2177 43) 44),Z3303⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1534,(R u112 (R u110 Z2475 110) 112),Z3509⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3803,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u43 Z1760 43),Z2793⟩,⟨⟨Z468,Z3931,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1974 7),Z2911⟩,⟨⟨(R u7 Z688 7),Z4014,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2276,Z3327⟩,⟨⟨(R Z896 u114 114),Z4114,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1562,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3837,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),Z1831,Z2817⟩,⟨⟨Z532,Z3952,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),Z2017,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4035,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R u110 Z2362 110),Z3380⟩,⟨⟨(R Z950 u91 91),Z4156,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1610 u64 64),Z2680,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z4161,Z962,Z962⟩,Z1620,Z2691⟩,⟨⟨(R u71 Z309 71),Z3858,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),(R Z1847 u108 108),Z2823⟩,⟨⟨Z567,Z3957,Z567,Z567⟩,(R (R u27 Z1344 27) u59 59),Z2043,(R u110 Z3198 110)⟩,⟨⟨Z739,Z4043,Z739,Z739⟩,Z1496,(R u112 (R u110 Z2368 110) 112),Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3696,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1002,(R u1 Z1653 1),Z2729⟩,⟨⟨(R u1 Z373 1),Z3881,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,Z1890,Z2846⟩,⟨⟨(R Z604 u5 5),Z3979,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1386,Z2117,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z795 1),Z4077,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,(R u112 Z2412 112),Z3479⟩⟩,⟨⟨⟨Z162,Z3776,Z162,Z162⟩,Z1048,Z1721,(R u50 Z2766 50)⟩,⟨⟨Z433,Z3914,Z433,Z433⟩,Z1204,(R u70 Z1947 70),Z2897⟩,⟨⟨(R u6 Z650 6),Z4003,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R (R u43 Z2196 43) u59 59),Z3308⟩,⟨⟨(R u50 Z858 50),Z4099,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u27 Z1540 27),(R u57 (R u50 Z2493 50) 57),Z3519⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),Z1778,(R Z2804 u114 114)⟩,⟨⟨(R u27 Z477 27),Z3936,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1270,(R u71 Z1993 71),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4020,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2302 u61 61),Z3337⟩,⟨⟨Z905,Z4121,Z905,Z905⟩,Z1575,Z2607,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3629,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z977 u52 52),Z4165,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1628,(R Z2695 u114 114)⟩,⟨⟨(R u71 Z313 71),Z3862,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R Z1851 u108 108),Z2833⟩,⟨⟨(R Z577 u108 108),Z3967,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R u27 Z1348 27) u59 59),(R u112 Z2051 112),Z3231⟩,⟨⟨(R Z761 u48 48),Z4047,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1502,(R u110 Z2374 110),Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,(R u65 Z1673 65),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3886,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1181,(R Z1901 u69 69),Z2855⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,Z1391,(R u44 Z2132 44),Z3294⟩,⟨⟨(R u1 Z808 1),Z4084,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1523,Z2424,Z3491⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,(R u6 Z1060 6),(R Z1744 u114 114),(R u50 Z2771 50)⟩,⟨⟨Z450,Z3918,Z450,Z450⟩,Z1213,Z1958,Z2904⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4007,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1423 u91 91),(R u44 (R u43 Z2231 43) 44),Z3317⟩,⟨⟨Z872,Z4104,Z872,Z872⟩,(R u27 Z1546 27),(R u57 Z2502 57),Z3545⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1799,Z2808⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3943,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z3052⟩,⟨⟨(R u7 Z706 7),Z4027,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3352⟩,⟨⟨Z921,Z4136,Z921,Z921⟩,(R Z1583 u91 91),(R (R Z2619 u52 52) u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1636,Z2703⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3873,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),Z1869,Z2837⟩,⟨⟨Z583,Z3971,Z583,Z583⟩,(R u27 Z1378 27),(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u112 Z772 112),Z4052,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1509,(R u43 Z2394 43),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1028 u5 5),(R u50 Z1696 50),(R u50 Z2754 50)⟩,⟨⟨(R u65 Z396 65),Z3903,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1189,(R u6 Z1918 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3989,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u44 (R u43 Z2171 43) 44),(R u112 Z3300 112)⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,(R u112 (R u110 Z2465 110) 112),Z3501⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3791,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),Z1752,Z2783⟩,⟨⟨Z460,Z3928,Z460,Z460⟩,(R u57 Z1225 57),(R u7 Z1968 7),Z2908⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4011,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1449,(R u44 Z2238 44),Z3321⟩,⟨⟨Z892,Z4110,Z892,Z892⟩,(R u27 Z1552 27),(R u50 Z2551 50),Z3563⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3830,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u44 Z1814 44),Z2813⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3947,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R Z1317 u89 89) u122 122),Z2005,(R u123 Z3087 123)⟩,⟨⟨(R u71 Z721 71),Z4031,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,(R u112 (R u110 Z2359 110) 112),Z3375⟩,⟨⟨(R Z945 u91 91),Z4153,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1589,(R Z2643 u113 113),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,(R u1 Z1644 1),Z2713⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3877,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),Z1881,Z2841⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,(R u27 Z1382 27),(R u57 (R u43 Z2078 43) 57),Z3247⟩,⟨⟨(R u112 Z781 112),Z4059,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1513,(R u43 Z2399 43),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R u50 Z1707 50),(R u50 Z2759 50)⟩,⟨⟨Z421,Z3908,Z421,Z421⟩,Z1196,(R u110 (R u70 Z1940 70) 110),Z2886⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R u44 (R u43 Z2179 43) 44),(R u112 Z3304 112)⟩,⟨⟨Z847,Z4093,Z847,Z847⟩,(R u27 Z1535 27),(R u112 (R u110 Z2476 110) 112),Z3510⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3805,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R u43 Z1763 43),Z2794⟩,⟨⟨Z469,Z3932,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1976 7),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2289,Z3328⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1563,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),Z1837,Z2818⟩,⟨⟨(R u44 Z534 44),Z3953,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1321 u122 122),Z2023,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4036,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R u110 Z2363 110),Z3382⟩,⟨⟨Z951,Z4157,Z951,Z951⟩,(R Z1612 u64 64),Z2681,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u52 52),Z4162,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,Z2692⟩,⟨⟨(R u71 Z310 71),Z3859,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1129 7),Z1848,Z2824⟩,⟨⟨Z570,Z3958,Z570,Z570⟩,(R (R u27 Z1345 27) u59 59),(R u112 Z2045 112),(R u110 Z3204 110)⟩,⟨⟨Z742,Z4044,Z742,Z742⟩,Z1497,(R u112 (R u110 Z2369 110) 112),Z3390⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1003,(R u1 Z1659 1),Z2736⟩,⟨⟨(R u1 Z376 1),Z3882,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1172,Z1892,Z2847⟩,⟨⟨Z609,Z3980,Z609,Z609⟩,Z1388,(R u44 Z2119 44),Z3291⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,(R u112 Z2416 112),Z3486⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,(R Z1051 u69 69),Z1724,Z2767⟩,⟨⟨Z437,Z3915,Z437,Z437⟩,Z1207,(R u110 (R u70 Z1949 70) 110),Z2900⟩,⟨⟨(R u70 Z661 70),Z4004,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u44 (R u43 Z2225 43) 44),(R u112 Z3309 112)⟩,⟨⟨(R u50 Z860 50),Z4100,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u27 Z1541 27),(R u57 (R u50 Z2496 50) 57),Z3521⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3818,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R Z1796 u107 107),(R Z2805 u114 114)⟩,⟨⟨(R u27 Z480 27),Z3937,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1280,(R u71 Z1994 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2304 110),Z3339⟩,⟨⟨(R u27 Z907 27),Z4122,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1576,(R (R Z2615 u52 52) u59 59),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z4166,Z978,Z978⟩,Z1630,(R Z2696 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),Z1852,Z2834⟩,⟨⟨(R Z578 u108 108),Z3968,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1375,(R u112 Z2054 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z768,Z4049,Z768,Z768⟩,Z1505,(R u110 Z2380 110),Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1022,(R u65 Z1679 65),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3897,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1184,Z1905,Z2857⟩,⟨⟨Z619,Z3984,Z619,Z619⟩,Z1392,(R (R Z2142 u46 46) u58 58),(R u112 Z3296 112)⟩,⟨⟨(R u1 Z811 1),Z4085,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R Z2434 u107 107),Z3495⟩⟩,⟨⟨⟨Z189,Z3786,Z189,Z189⟩,(R u6 Z1063 6),(R Z1745 u114 114),Z2777⟩,⟨⟨Z451,Z3921,Z451,Z451⟩,Z1214,(R u7 Z1962 7),Z2905⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),(R u44 (R u43 Z2232 43) 44),Z3318⟩,⟨⟨Z873,Z4107,Z873,Z873⟩,(R u27 Z1547 27),(R u57 Z2503 57),Z3546⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3827,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u44 Z1804 44),Z2809⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3944,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4028,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u112 (R u110 Z2356 110) 112),Z3353⟩,⟨⟨Z925,Z4137,Z925,Z925⟩,(R Z1585 u91 91),(R u123 Z2625 123),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,Z994,Z1637,Z2704⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3874,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2838⟩,⟨⟨Z584,Z3972,Z584,Z584⟩,(R u27 Z1379 27),(R u57 Z2072 57),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u112 Z775 112),Z4054,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1510,(R u43 Z2395 43),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u50 Z1699 50),Z2755⟩,⟨⟨(R u65 Z399 65),Z3904,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1191,(R u6 Z1921 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3990,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R u44 (R u43 Z2172 43) 44),Z3301⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,(R u112 Z2470 112),Z3505⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3792,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R u43 Z1754 43),Z2787⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1971 7),Z2909⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4012,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1450 u61 61),(R u44 Z2239 44),Z3323⟩,⟨⟨(R Z894 u114 114),Z4111,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u27 Z1553 27),(R u50 Z2560 50),Z3564⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3833,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1113 7),(R Z1822 u52 52),Z2814⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3948,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R Z1318 u89 89) u122 122),Z2011,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u71 Z723 71),Z4032,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R u110 Z2360 110),Z3376⟩,⟨⟨(R Z948 u91 91),Z4154,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1608,Z2678,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z999,(R u1 Z1647 1),(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3878,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,Z1884,Z2843⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,(R u27 Z1383 27),(R u57 (R u43 Z2080 43) 57),(R u123 Z3254 123)⟩,⟨⟨(R u112 Z784 112),Z4060,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1514,(R u43 Z2401 43),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R u50 Z1710 50),(R u50 Z2760 50)⟩,⟨⟨Z424,Z3911,Z424,Z424⟩,Z1198,(R u70 Z1941 70),Z2889⟩,⟨⟨(R u6 Z641 6),Z3994,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R u43 Z2181 43),Z3305⟩,⟨⟨(R u50 Z849 50),Z4096,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1537,(R u112 Z2481 112),Z3512⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3806,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),Z1769,(R Z2800 u114 114)⟩,⟨⟨Z472,Z3933,Z472,Z472⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R (R Z2297 u46 46) u61 61),Z3331⟩,⟨⟨(R u27 Z900 27),Z4118,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1564,(R (R u50 Z2566 50) u58 58),Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3840,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),Z1841,Z2819⟩,⟨⟨Z538,Z3954,Z538,Z538⟩,(R u27 Z1325 27),(R Z2033 u48 48),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4037,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u110 Z2365 110),Z3384⟩,⟨⟨Z952,Z4158,Z952,Z952⟩,(R Z1613 u64 64),Z2682,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3625,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z975 u52 52),Z4163,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1624,Z2693⟩,⟨⟨(R u71 Z311 71),Z3860,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R Z1849 u108 108),Z2829⟩,⟨⟨(R Z575 u108 108),Z3961,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R u27 Z1346 27) u59 59),(R u112 Z2048 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z745,Z4045,Z745,Z745⟩,Z1499,(R u112 (R u110 Z2371 110) 112),Z3401⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,Z1661,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3883,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1174,Z1895,Z2853⟩,⟨⟨Z612,Z3981,Z612,Z612⟩,Z1389,(R u44 Z2121 44),Z3292⟩,⟨⟨(R u1 Z804 1),Z4079,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,(R u112 Z2418 112),Z3488⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,(R Z1053 u69 69),Z1730,Z2768⟩,⟨⟨Z440,Z3916,Z440,Z440⟩,Z1210,(R u70 Z1950 70),Z2901⟩,⟨⟨(R u70 Z664 70),Z4005,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u44 (R u43 Z2226 43) 44),(R u112 Z3310 112)⟩,⟨⟨(R u50 Z863 50),Z4101,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1543,(R u57 (R u50 Z2497 50) 57),Z3522⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R Z1797 u107 107),Z2806⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3938,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1286,(R u71 Z1997 71),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R u110 Z2306 110),Z3341⟩,⟨⟨(R u27 Z913 27),Z4134,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1581 u91 91),(R (R Z2616 u52 52) u59 59),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z4167,Z979,Z979⟩,Z1634,(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),Z1860,Z2835⟩,⟨⟨(R Z579 u108 108),Z3969,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1376 27),Z2060,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4050,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1506,Z2382,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),(R (R Z1687 u105 105) u113 113),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3901,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1186,(R u6 Z1912 6),Z2858⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1393,(R u110 Z2161 110),(R u112 Z3298 112)⟩,⟨⟨Z814,Z4086,Z814,Z814⟩,Z1526,(R u112 (R u110 Z2463 110) 112),Z3496⟩⟩,⟨⟨⟨Z190,Z3787,Z190,Z190⟩,(R u6 Z1067 6),Z1746,Z2781⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1965 7),Z2906⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4009,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1428,(R u44 (R u43 Z2233 43) 44),Z3319⟩,⟨⟨Z876,Z4108,Z876,Z876⟩,Z1549,(R u57 Z2505 57),Z3547⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3828,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u44 Z1810 44),Z2811⟩,⟨⟨Z501,Z3945,Z501,Z501⟩,(R Z1294 u58 58),(R u71 Z2003 71),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z717 71),Z4029,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,(R u112 (R u110 Z2357 110) 112),Z3372⟩,⟨⟨Z928,Z4138,Z928,Z928⟩,(R Z1586 u91 91),Z2639,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,Z1638,Z2706⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z2839⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,(R u27 Z1380 27),(R u57 Z2074 57),(R u123 Z3242 123)⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,Z1511,Z2396,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u50 Z1701 50),Z2757⟩,⟨⟨(R u65 Z405 65),Z3906,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u6 Z1924 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1413,(R u44 (R u43 Z2175 43) 44),(R u112 Z3302 112)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4090,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,(R u112 Z2471 112),Z3508⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3801,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),Z1758,Z2788⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1973 7),Z2910⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,(R Z1451 u61 61),(R u44 Z2243 44),Z3325⟩,⟨⟨(R Z895 u114 114),Z4112,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1558,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3835,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1116 7),Z1828,Z2815⟩,⟨⟨Z527,Z3951,Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),Z2014,Z3158⟩,⟨⟨(R u71 Z726 71),Z4034,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R u110 Z2361 110),Z3378⟩,⟨⟨(R Z949 u91 91),Z4155,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1609 u64 64),Z2679,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1000,(R u1 Z1649 1),(R Z2722 u61 61)⟩,⟨⟨Z368,Z3879,Z368,Z368⟩,Z1163,Z1886,Z2844⟩,⟨⟨(R Z601 u5 5),Z3977,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),(R u57 Z2081 57),(R u123 Z3255 123)⟩,⟨⟨Z786,Z4061,Z786,Z786⟩,Z1516,(R u112 Z2410 112),Z3472⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z1043,Z1715,(R u50 Z2764 50)⟩,⟨⟨Z427,Z3912,Z427,Z427⟩,Z1200,(R u70 Z1944 70),Z2891⟩,⟨⟨(R u6 Z644 6),Z3997,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u43 Z2183 43),(R u112 Z3306 112)⟩,⟨⟨(R u50 Z854 50),Z4097,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1538,(R u112 (R Z2486 u108 108) 112),Z3515⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3810,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),Z1773,(R Z2801 u114 114)⟩,⟨⟨Z473,Z3934,Z473,Z473⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z695 7),Z4018,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R (R Z2299 u46 46) u61 61),Z3333⟩,⟨⟨Z902,Z4119,Z902,Z902⟩,Z1569,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3841,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1124 7),Z1844,Z2820⟩,⟨⟨(R u44 Z540 44),Z3955,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1336 27),(R u112 Z2039 112),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4039,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u112 (R u110 Z2366 110) 112),Z3385⟩,⟨⟨Z953,Z4159,Z953,Z953⟩,Z1616,Z2683,Z3615⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
