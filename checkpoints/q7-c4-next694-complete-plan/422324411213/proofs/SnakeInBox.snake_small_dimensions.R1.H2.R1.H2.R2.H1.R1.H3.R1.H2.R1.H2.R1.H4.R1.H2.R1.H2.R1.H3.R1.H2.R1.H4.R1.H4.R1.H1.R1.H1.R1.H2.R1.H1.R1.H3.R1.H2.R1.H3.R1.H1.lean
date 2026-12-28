import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2442162 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (lf 16040468655) (lf 5302214727) (lf 131407411994799)) (node (lf 118208171548823) (lf 105015642841239) (lf 999917328870719638) (lf 210015244501054)) (node (lf 12819112095) (lf 11658900734477227884572) (lf 14966988961) (lf 3309873)) (node (lf 1035923583082487970) (lf 118211393167559) (lf 13355938164705535475754) (lf 3424627))) (node (node (node (lf 1417373) (lf 139650460008506) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 1712209) (lf 132507192107217)) (node (lf 88520954912905) (lf 66524279119897) (lf 999920078253867210) (lf 17249067249)) (node (lf 2885984291) (lf 69823216705567) (lf 7181459523) (lf 3277117)) (node (lf 8560081976655523119240) (lf 114912455614661) (lf 1941613) (lf 3359103))) (node (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 6107586579) (lf 811091)) (node (lf 120407194820755) (lf 1116994424494424216) (lf 1810637) (lf 3383707)) (node (lf 3557105701) (lf 1144019320927797406) (lf 1612345298024710182) (lf 3359063)) (node (lf 129205167022243) (lf 12175328513094859710530) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 10537312403) (lf 138553901154406) (lf 10537312403) (lf 10537312403)) (lf 103916265447589) (lf 14094467220) (lf 68726792364093)) (node (lf 10805813397) (lf 105015911211163) (lf 14967070879) (lf 3227927)) (node (lf 56628540153895) (lf 5167980613) (lf 136904835915945) (lf 3408231)) (node (lf 12684992677) (lf 6241755205) (lf 69826438324327) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 7449731143) (lf 140203773452463)) (node (lf 118209782210711) (lf 828762948696850582) (lf 8120770585) (lf 141304358756543)) (node (lf 14966579355) (lf 139100906021037) (lf 122060556337312) (lf 3424565)) (node (lf 1384489) (lf 127007486173379) (lf 131407546245323) (lf 3408249))) (node (node (node (lf 385055) (lf 1884262) (lf 385055) (lf 385055)) (lf 1466419) (lf 14027448521) (lf 132507191877809)) (node (lf 828746454143238280) (lf 136901614297269) (lf 999919527894007962) (lf 17249018097)) (node (lf 11208532131) (lf 11732696719070832476190) (lf 15504007331) (lf 3547567)) (node (lf 1400875) (lf 114912455614601) (lf 7315742765) (lf 3473791))) (node (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 1728659) (lf 1859795)) (node (lf 981871590655615122) (lf 34638576115739) (lf 16980353181) (lf 3244301)) (node (lf 99517145063587) (lf 5570617411) (lf 131407143526599) (lf 3391835)) (node (lf 3020251173) (lf 129206509461699) (lf 1135039063399415980) (lf 139648178307096))) (node (node (node (lf 12147990677) (lf 138554169589866) (lf 12147990677) (lf 12147990677)) (lf 846777897163571364) (lf 6376054867) (lf 1711436585126035516)) (node (lf 14832345237) (lf 855787295844155546) (lf 17114587343) (lf 3227941)) (node (lf 10847144912193109418018) (lf 13758931139) (lf 132506789159081) (lf 3359083)) (node (lf 1433647) (lf 14832738507) (lf 110621361574202983892762670) (lf 109963242962996)))) (node (node (node (node (lf 40134926082057) (lf 1523770) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 14966989007) (lf 9372026984762365821102)) (node (lf 963870386419859607) (lf 31339772813353) (lf 51133398278171) (lf 140754602934462)) (node (lf 8191210140627843104918) (lf 851282596235411612) (lf 140752254009504) (lf 3408183)) (node (lf 10920724715757726105608) (lf 1035941177416278210) (lf 131407411962027) (lf 3539321))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 16174948557) (lf 141303419314353)) (node (lf 50031738740763) (lf 101716973658265) (lf 1567303803656044572) (lf 3195139)) (node (lf 12013854883) (lf 140200551866543) (lf 7315677221) (lf 3211591)) (node (lf 102816082665643) (lf 1044949476249747652) (lf 68727060930637) (lf 98966247473176))) (node (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 14698569923) (lf 2039929)) (node (lf 6241361947) (lf 11584834533905444192282) (lf 69825364451415) (lf 3162383)) (node (lf 94569275629730) (lf 15235326147) (lf 1071984270166999206) (lf 3514795)) (node (lf 7315234853) (lf 1053955576194228418) (lf 1957999) (lf 1376296))) (node (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 47834326425623) (lf 140754468831420)) (node (lf 4228128799) (lf 33539064504365) (lf 140202699612367) (lf 3408169)) (node (lf 100617059377319) (lf 56629748359235) (lf 1080992019110232232) (lf 3309935)) (node (lf 3154468903) (lf 15906513101) (lf 132507192090799) (lf 128654940913716)))) (node (node (node (node (lf 13423018121) (lf 128655343566906) (lf 13423018121) (lf 13423018121)) (lf 1369155862660481064) (lf 16040714443) (lf 1657386792662171696)) (node (lf 84626873552489231146975240) (lf 66524279136297) (lf 12765570287405265141786) (lf 141304359002353)) (node (lf 10805813401) (lf 1135011022027194524) (lf 811075) (lf 3359035)) (node (lf 128105521160359) (lf 40136939708425) (lf 1071986469458690218) (lf 3391869))) (node (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 92484965266054652776169490) (lf 6107619411) (lf 8892402629997261095088)) (node (lf 120407194837147) (lf 833265998702641304) (lf 14832853149) (lf 3416479)) (node (lf 1351717) (lf 860289795624386718) (lf 195720318058532) (lf 3293515)) (node (lf 129205167038635) (lf 1044949476249731208) (lf 139104396091627) (lf 109961363914776))) (node (node (node (lf 29139004497941) (lf 138553095848026) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 14832672917) (lf 140754200363192)) (node (lf 10805813403) (lf 103916399648923) (lf 69825364418591) (lf 3293455)) (node (lf 1368103) (lf 15235375299) (lf 136905372803303) (lf 3457381)) (node (lf 15906218155) (lf 5167996997) (lf 62129856897103) (lf 128654135607336))) (node (node (lf 87421443301523) (lf 11437233557518980268054) (lf 122060220809414) (lf 2089087)) (node (lf 6375596055) (lf 68723570860061) (lf 9371950412022486253726) (lf 3195179)) (node (lf 127005338427555) (lf 12027664488512367419458) (lf 61030211084363) (lf 3457393)) (node (lf 7449600047) (lf 8707854109071898132676) (lf 140203907735759) (lf 139650057355316))))) (node (node (node (node (node (lf 548883) (lf 119858981978166) (lf 548883) (lf 548883)) (lf 11745452199) (lf 6375989323) (lf 140203773485263)) (node (lf 118209782161559) (lf 105015642742935) (lf 8120885321) (lf 1720444884026638398)) (node (lf 14966595743) (lf 103916399665325) (lf 17248805025) (lf 3227955)) (node (lf 1035927981128999074) (lf 127007486189767) (lf 13355929156955920744490) (lf 3473779))) (node (node (node (lf 1679517) (lf 1638472) (lf 1679517) (lf 1679517)) (lf 97318457409704) (lf 62127843418185) (lf 141303419363561)) (node (lf 101715631349909) (lf 66524279021593) (lf 999920078253867162) (lf 141304224751857)) (node (lf 3422855203) (lf 69823216672815) (lf 7181459491) (lf 3277119)) (node (lf 8560118005452542083208) (lf 128106595147973) (lf 7584194667) (lf 3383707))) (node (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 1761491) (lf 811059)) (node (lf 120409073901723) (lf 1531963) (lf 2072797) (lf 3227913)) (node (lf 3557138469) (lf 4765294659) (lf 1612349146650951718) (lf 3408215)) (node (lf 837765199746654370) (lf 120410416455883) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 12147925139) (lf 139653412798566) (lf 12147925139) (lf 12147925139)) (lf 103916265447573) (lf 120960373522580) (lf 208915598770268)) (node (lf 12684894365) (lf 102816351084699) (lf 14967038159) (lf 3490073)) (node (lf 56628540137507) (lf 1459208065542299714) (lf 128108608430249) (lf 3424615)) (node (lf 15906218149) (lf 7315628109) (lf 69826438291535) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 7449862223) (lf 9372026984762366017742)) (node (lf 819742003801809042) (lf 855785096552431766) (lf 1794139) (lf 140203773386943)) (node (lf 12819095703) (lf 139100906021021) (lf 140752388325536) (lf 3473717)) (node (lf 26940786663461) (lf 127008023044291) (lf 131407546245291) (lf 3424633))) (node (node (node (lf 148439304618014) (lf 1917034) (lf 148439304618014) (lf 148439304618014)) (lf 3691421747) (lf 132505178595529) (lf 141303419347177)) (node (lf 828750302635278472) (lf 101717107875993) (lf 1810525) (lf 1157564759124410608)) (node (lf 11476967587) (lf 105015911309487) (lf 15772442819) (lf 3178821)) (node (lf 10994520702001000833058) (lf 128107132035269) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 14698602707) (lf 1859763)) (node (lf 981886983952629915) (lf 11584834534455804051498) (lf 16980353229) (lf 3260685)) (node (lf 99517413499043) (lf 13356277955) (lf 131407143526567) (lf 3490139)) (node (lf 4094009387) (lf 129207314800843) (lf 1080994218401956012) (lf 98967321215016))) (node (node (node (lf 810733705035423890) (lf 139653681234026) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571348) (lf 5839151175) (lf 141304224653533)) (node (lf 14832607389) (lf 846779546229620890) (lf 17114587295) (lf 3211559)) (node (lf 96218610196643) (lf 13758963909) (lf 136904835670185) (lf 3391851)) (node (lf 3288719399) (lf 15906480331) (lf 132507192090855) (lf 117659824472116)))) (node (node (node (node (lf 145140366901257) (lf 109963645616186) (lf 145140366901257) (lf 145140366901257)) (lf 62125695672361) (lf 16040730831) (lf 9372026984762097385646)) (node (lf 963870386419851410) (lf 31339772813337) (lf 52232909905995) (lf 1153061708313116862)) (node (lf 88521357631641) (lf 1135011022429913260) (lf 1859683) (lf 3424567)) (node (lf 10920724719606218129416) (lf 1035945575865442498) (lf 131407411765419) (lf 3187075))) (node (node (node (lf 13825851550) (lf 2080894) (lf 13825851550) (lf 13825851550)) (lf 3959873587) (lf 16174948553) (lf 132506789224625)) (node (lf 50031738707987) (lf 136901614280873) (lf 1810651) (lf 3219847)) (node (lf 15235080355) (lf 140200551866527) (lf 195720318304324) (lf 3227975)) (node (lf 129204361732267) (lf 936859236700815496) (lf 68727060930605) (lf 100065759117336))) (node (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 14698569875) (lf 25233924152)) (node (lf 4093878293) (lf 105016045559979) (lf 69825364451407) (lf 3211535)) (node (lf 98967322140834) (lf 13624729795) (lf 1044962122311188646) (lf 3375461)) (node (lf 11879686315) (lf 1053962173398221003) (lf 62129856929895) (lf 117659019165736))) (node (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 12617996332616565440534) (lf 140754468700348)) (node (lf 4228112411) (lf 33539064504349) (lf 140202699612319) (lf 3424553)) (node (lf 127005338443943) (lf 56630151028807) (lf 1117020816129196200) (lf 3375473)) (node (lf 4228243499) (lf 14832738501) (lf 140203907735783) (lf 131953475846196)))) (node (node (node (node (lf 13423149193) (lf 131953878499386) (lf 13423149193) (lf 13423149193)) (lf 97318524526761) (lf 14966972615) (lf 1657386792661942320)) (node (lf 88520954929301) (lf 66524279136281) (lf 122610379350219) (lf 17249067261)) (node (lf 88521290514584) (lf 1564735) (lf 811043) (lf 3391803)) (node (lf 128105521160357) (lf 5436416071) (lf 1071986469458493610) (lf 3416479))) (node (node (node (lf 1812127763) (lf 128656283091016) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 5839151171) (lf 9445818464107209818288)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 14832853197) (lf 3449251)) (node (lf 3557072931) (lf 1144019321196298414) (lf 1892455) (lf 3178833)) (node (lf 102816082649251) (lf 1663051) (lf 132507057873101) (lf 117657945423896))) (node (node (node (lf 1243008891927830546) (lf 128658296356966) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11363464596172608667668) (lf 14765670596) (lf 17181909176)) (node (lf 10537361557) (lf 103916399583387) (lf 14967070935) (lf 3195157)) (node (lf 30239321546787) (lf 8338874188302428700867) (lf 132506789404873) (lf 3506533)) (node (lf 11879686309) (lf 7315497035) (lf 62129856897071) (lf 131952670539816))) (node (node (lf 100615582834835) (lf 101717107957911) (lf 122060220809366) (lf 69826438225983)) (node (lf 6375858207) (lf 68723570810925) (lf 14967087313) (lf 3309867)) (node (lf 127005875298467) (lf 113812943986883) (lf 59930565173291) (lf 3482023)) (node (lf 11879702699) (lf 5436465223) (lf 140203907735727) (lf 102266795671606))))) (node (node (node (node (node (lf 548899) (lf 126456051843126) (lf 548899) (lf 548899)) (lf 12819226795) (lf 7449731147) (lf 140203773485231)) (node (lf 118208171532435) (lf 855785096552530086) (lf 5839069209) (lf 141304358887647)) (node (lf 10671579287) (lf 103916399665309) (lf 17248788641) (lf 3375413)) (node (lf 1035927981531660455) (lf 127008023060679) (lf 13355938164155175485482) (lf 3252619))) (node (node (node (lf 1679533) (lf 1753174) (lf 1679533) (lf 1679533)) (lf 131953275027628) (lf 1513254010252525640) (lf 132507192074449)) (node (lf 101715631349897) (lf 101717107974313) (lf 999920078253801626) (lf 17249050873)) (node (lf 2886000675) (lf 69823216672799) (lf 15772475619) (lf 3309887)) (node (lf 8560118009301034123400) (lf 110514274869385) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 1794259) (lf 679987)) (node (lf 120409073868947) (lf 34638710399019) (lf 1810589) (lf 3178765)) (node (lf 10773132750418941878306) (lf 5033730115) (lf 128108608643271) (lf 3424599)) (node (lf 1053937981860438178) (lf 129206375243971) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 10537345173) (lf 131957099724906) (lf 10537345173) (lf 10537345173)) (lf 101716973625493) (lf 14765555860) (lf 208915598770236)) (node (lf 14832378013) (lf 855787295844221098) (lf 17114587351) (lf 3195163)) (node (lf 10846928735012546469922) (lf 112713432342723) (lf 136905372803273) (lf 3457383)) (node (lf 15906349229) (lf 14027432139) (lf 69826438291503) (lf 102266661453876)))) (node (node (node (node (lf 1597603) (lf 138550679928886) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 14027448523) (lf 9372026984762366017710)) (node (lf 963857191877664914) (lf 855784546461073558) (lf 52233044189211) (lf 140754603065566)) (node (lf 14966579351) (lf 139100905971885) (lf 1153043565163184288) (lf 3522869)) (node (lf 10920724719606218145828) (lf 127008023109831) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 1433759) (lf 1966192) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 16174948559) (lf 132507057856721)) (node (lf 828750302635262088) (lf 136901614297257) (lf 68725718605901) (lf 3162371)) (node (lf 15235063971) (lf 105015911309471) (lf 15772442787) (lf 3195205)) (node (lf 10994736874783114616866) (lf 114912455598217) (lf 8389533805) (lf 3539327))) (node (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 14430134467) (lf 1728691)) (node (lf 981886983818403986) (lf 11584834534455804051482) (lf 16980353181) (lf 3293453)) (node (lf 99517413531813) (lf 13624713411) (lf 131407143297191) (lf 3277149)) (node (lf 4094042157) (lf 129207314768067) (lf 1135037413930401964) (lf 100066832859176))) (node (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 6376054855) (lf 141304224653501)) (node (lf 8117414157133615939732) (lf 855786745484361882) (lf 122610245099727) (lf 3227943)) (node (lf 100616656707747) (lf 112163609419970) (lf 1117024664621465800) (lf 3457387)) (node (lf 4228259887) (lf 14027432133) (lf 140203907735787) (lf 119858847760436)))) (node (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 1369121227842879528) (lf 13893198023) (lf 1974385)) (node (lf 1253401) (lf 66524279136309) (lf 12765570287955625001034) (lf 140203706269886)) (node (lf 10805829789) (lf 1135011022429913244) (lf 843875) (lf 3473719)) (node (lf 128104447402149) (lf 1646665) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 1080978823360118984) (lf 9445818464107210014928)) (node (lf 10404224882845128286226) (lf 136901614280857) (lf 14832853197) (lf 3227907)) (node (lf 15235113123) (lf 140200551833775) (lf 195720318304292) (lf 3162443)) (node (lf 102815948431523) (lf 1044945627757707400) (lf 8389501005) (lf 102264782405656))) (node (node (node (lf 29138736029715) (lf 128657491050586) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 14832787653) (lf 141303956185273)) (node (lf 6241361941) (lf 105016045559963) (lf 69825364451359) (lf 3244303)) (node (lf 98967590576290) (lf 14161600707) (lf 1071984270166769830) (lf 3391845)) (node (lf 11611234469) (lf 1053962173398212802) (lf 69826572574827) (lf 119858042454056))) (node (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 122609976631447) (lf 1153060608667254972)) (node (lf 6375596059) (lf 68723570860085) (lf 140202699579599) (lf 3457321)) (node (lf 127005875314855) (lf 56630687899719) (lf 1117024664621220008) (lf 3408241)) (node (lf 4228243495) (lf 15906480325) (lf 132507192058063) (lf 136351522422836)))) (node (node (node (node (lf 630829) (lf 136351925076026) (lf 630829) (lf 630829)) (lf 132503030849709) (lf 16040714439) (lf 1657386792527724592)) (node (lf 101715094462613) (lf 31339638497305) (lf 122610245066907) (lf 141304358969585)) (node (lf 1335331) (lf 69823216705591) (lf 7181492323) (lf 3522875)) (node (lf 6789194545579406164104) (lf 5436416069) (lf 1062978719843958954) (lf 3441021))) (node (node (node (lf 5570224147) (lf 131954818023496) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 120409073885339) (lf 1116994424628740248) (lf 16980353243) (lf 3482023)) (node (lf 29140078370853) (lf 1144019321196298398) (lf 1612349146651181126) (lf 3211601)) (node (lf 129204361715875) (lf 58829979623499) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 99516071190675) (lf 131956831289446) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740181) (lf 120960373522580) (lf 16712007864)) (node (lf 12684861595) (lf 105015911276715) (lf 14967070927) (lf 3227925)) (node (lf 56627600613411) (lf 1613893) (lf 132506789404841) (lf 3539301)) (node (lf 12685025453) (lf 5436448837) (lf 69826572574799) (lf 136350717116456))) (node (node (lf 118207768879251) (lf 105015777091735) (lf 118211594469526) (lf 210015244632158)) (node (lf 10805829787) (lf 68723570810909) (lf 17248805085) (lf 3178801)) (node (lf 127005875364007) (lf 118210990497987) (lf 61030076801067) (lf 3359091)) (node (lf 11879702695) (lf 6376005711) (lf 140203773485287) (lf 1490998))))) (node (node (node (node (node (lf 141841429446674) (lf 128655075131446) (lf 141841429446674) (lf 141841429446674)) (lf 16040452267) (lf 6375989319) (lf 140203773452495)) (node (lf 118209782145171) (lf 855785096552530070) (lf 8120885273) (lf 141304358887615)) (node (lf 12819095707) (lf 139100906021045) (lf 140752388325584) (lf 3391797)) (node (lf 1035927981531652258) (lf 118211393151171) (lf 131407546245347) (lf 3375481))) (node (node (node (lf 13691617436) (lf 1785946) (lf 13691617436) (lf 13691617436)) (lf 131953275027624) (lf 114912858317001) (lf 141303419363505)) (node (lf 720660063086346376) (lf 101717107974297) (lf 990912328639266970) (lf 17249050865)) (node (lf 6644129827) (lf 11732412989545260630046) (lf 15504007363) (lf 3350935)) (node (lf 8560118009301034107016) (lf 128107132035271) (lf 8389501035) (lf 3441023))) (node (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 1728707) (lf 203416228479026)) (node (lf 837756402579759250) (lf 34638576115755) (lf 16980353229) (lf 3195149)) (node (lf 95119098552483) (lf 5033746499) (lf 128108608413863) (lf 3359067)) (node (lf 3288703019) (lf 129207314784459) (lf 1135039063399416012) (lf 138548666662936))) (node (node (node (lf 12147957909) (lf 136355146301546) (lf 12147957909) (lf 12147957909)) (lf 103915996881045) (lf 1761367) (lf 208915598639164)) (node (lf 12684861589) (lf 855787295844221082) (lf 14967038111) (lf 3277083)) (node (lf 10847144907794660253730) (lf 13490495683) (lf 136905372803241) (lf 3539303)) (node (lf 8707709976289488486564) (lf 13758980293) (lf 110620845065368920025317422) (lf 1474612)))) (node (node (node (node (lf 13020446866) (lf 139650191573046) (lf 13020446866) (lf 13020446866)) (lf 8781505959783715651750) (lf 14027448519) (lf 8855513644349823500462)) (node (lf 963870386017198226) (lf 1515577) (lf 51133398278219) (lf 140754603065534)) (node (lf 14966841503) (lf 139100905971869) (lf 140752388227232) (lf 3359031)) (node (lf 10920688686960707141640) (lf 963883583378350274) (lf 131407411962059) (lf 3473785))) (node (node (node (lf 1695903) (lf 2031736) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 14027432137) (lf 141303419314385)) (node (lf 50031738724379) (lf 136901614297241) (lf 68725718605853) (lf 3187075)) (node (lf 11476983971) (lf 140200551866551) (lf 1053968771877191842) (lf 3227973)) (node (lf 96218878664867) (lf 128106595131529) (lf 7584194637) (lf 92369177608216))) (node (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 33538930286643) (lf 14430134419) (lf 15168323762)) (node (lf 1286173) (lf 11584825526706189451290) (lf 1826911) (lf 3326221)) (node (lf 810742502202319010) (lf 14161584323) (lf 1071984270166999238) (lf 3318163)) (node (lf 4094009381) (lf 981897982156300482) (lf 1135039063399170220) (lf 102265856147496))) (node (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 846776247694688404) (lf 52232641470535) (lf 140754468831452)) (node (lf 1302559) (lf 1548349) (lf 122610245099679) (lf 3309863)) (node (lf 127004935774371) (lf 1630279) (lf 1117024664621465768) (lf 3285391)) (node (lf 7449485359) (lf 14832771277) (lf 132507192090831) (lf 126455917625396)))) (node (node (node (node (lf 11275534473) (lf 126456320278586) (lf 11275534473) (lf 11275534473)) (lf 1369155862660497452) (lf 14966972619) (lf 1657386792662171728)) (node (lf 3825410069) (lf 31339772715033) (lf 12765570287955625000986) (lf 141304359002361)) (node (lf 10805829785) (lf 1135011022429847708) (lf 876643) (lf 3522871)) (node (lf 101716168335497) (lf 44535120453701) (lf 1071986469458690250) (lf 3375485))) (node (node (node (lf 1812111379) (lf 119860189937736) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 1728595) (lf 9445818464107210014896)) (node (lf 10404368998033204142098) (lf 136901614182553) (lf 16980353243) (lf 3293443)) (node (lf 8338730055520019054755) (lf 140200551833759) (lf 195719646969892) (lf 3195211)) (node (lf 129204227498147) (lf 1044949476249747592) (lf 8389500973) (lf 1245208))) (node (node (node (lf 29139004465171) (lf 131956025983066) (lf 29139004465171) (lf 29139004465171)) (lf 11363446580124630417428) (lf 14161584277) (lf 17181909224)) (node (lf 6241624093) (lf 103916399648939) (lf 69825364418639) (lf 3260687)) (node (lf 98967590600869) (lf 15235342531) (lf 1071983720075411622) (lf 3424613)) (node (lf 12684992683) (lf 1679437) (lf 69826572574823) (lf 126455112319016))) (node (node (node (lf 10256777031044749778962) (lf 139654889193596) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11437260579666835947542) (lf 122609976533143) (lf 139104060407996)) (node (lf 4228112407) (lf 68723570860077) (lf 140202699579551) (lf 3522857)) (node (lf 100617059360931) (lf 56630687883331) (lf 1925227) (lf 3441009)) (node (lf 7449468967) (lf 15906611405) (lf 132507192058031) (lf 138550545711156)))) (node (node (node (node (lf 147339658756124) (lf 138550948364346) (lf 147339658756124) (lf 147339658756124)) (lf 132503030849705) (lf 16040845519) (lf 141303419363565)) (node (lf 88520954929289) (lf 66524279119913) (lf 122610245001371) (lf 17249067257)) (node (lf 2617548835) (lf 69823216705583) (lf 6913024035) (lf 3178813)) (node (lf 8560118009301034123428) (lf 44535120437257) (lf 1071985919098699946) (lf 3473789))) (node (node (node (lf 5570256915) (lf 136352864600136) (lf 5570256915) (lf 5570256915)) (lf 12148170915) (lf 6107586627) (lf 9445818463007429755056)) (node (lf 102815008776339) (lf 1116994424628641944) (lf 14832853149) (lf 3547567)) (node (lf 3020234789) (lf 1144019321196232862) (lf 1612349146651181094) (lf 3342673)) (node (lf 129205167055019) (lf 12175256455500821782594) (lf 139104127639757) (lf 126454038577176))) (node (node (node (lf 10268876947) (lf 136354877866086) (lf 10268876947) (lf 10268876947)) (lf 103915996995733) (lf 14765670548) (lf 2072701)) (node (lf 14832345243) (lf 105015911276699) (lf 17114587355) (lf 3277077)) (node (lf 56628003282983) (lf 4899512387) (lf 136904835915977) (lf 3359079)) (node (lf 15906250925) (lf 6241787981) (lf 69826572574767) (lf 138549740404776))) (node (node (lf 100615985504407) (lf 101717107859607) (lf 122060220711062) (lf 210015244632126)) (node (lf 10805829783) (lf 11658617006051033448476) (lf 17248805073) (lf 3211569)) (node (lf 819750800968704162) (lf 127007083520195) (lf 13355938164705535475786) (lf 3391859)) (node (lf 12819243183) (lf 7449747535) (lf 131407411994831) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff443cc2950fcd 0x1ffc241880090f7 0x21fe0ba855290fb 0x154a440c08308f9) (w 0xd342cb488382de 0x1e8c3c3488586a2 0x221e32386530efa 0x198c444c6bb0f39)) (q (w 0x191c2d687811117 0x223e369802a911b 0xac35887950da5 0xe1423c4891800e) (w 0x225618e867e9127 0x128243fc64b10fd 0x9a44bc3cb09e2 0x14d244cc5c10b7e))) (q (q (w 0x1e8c387489b8272 0x1b1244ec7870e1f 0x1c00f86ad0f26 0x14ac1e6859c913f) (w 0x1ab635680069143 0x1b1a451c5d30a7d 0x229600f86c78d66 0xfac01346d38da6)) (q (w 0x229e2cc859f03ca 0x193a454c30b1131 0x58413a48ab8a4a 0x22be0388276915b) (w 0x128a3acc6bd0eb1 0x43c25148b1818a 0x13dc34a48b385ce 0x1dec3b248b58666)))) (q (q (q (w 0x22e63cd8788916f 0x1a6434648bb8eaa 0xb6425148bd8bf2 0xfac33748bf8c9a) (w 0x230e0dd82ec9183 0x23161f581d9004d 0x1a32463c5170b09 0x83401948c98d3a)) (q (w 0x1da63d187689197 0x169c2bf48cd8f2e 0x168c2c048cf8a2e 0x7042cf48d18a2e) (w 0x182420e803291a7 0x235e20e88ca91ab 0x1cae39a87930e55 0x1a46cc44308f5))) (q (q (w 0x1ac635986b10a32 0x117a359c3e91181 0x1a7c32d48c180c6 0x237628a853491b7) (w 0x94a46fc7a30ebd 0x195a470c22d05ea 0xaa414448e38d52 0x22e438348e58476)) (q (w 0x239e221847c9173 0x154a399c7850e65 0x1e343d348e9870a 0x23b61c288e691d7) (w 0x1bb238cc6c10e31 0x145429b46ed8f0a 0xdce1b9853c91df 0x1e82478c8df0f0d))))) (q (q (q (q (w 0x23d63c388f38f46 0x1c2a47bc4c308b5 0xacc32e470b8eb2 0x1e6c383825691f3) (w 0x1afc38648fb8f12 0x111425984a28e1b 0x23fe272847a91fb 0x133c23d49018886)) (q (w 0x241635c87609207 0xe42483c4e708f5 0x11342078657074e 0x1394287847b08fe) (w 0x1e6c3cc49098d3e 0x24361c584809217 0x19f2487c5f30d1d 0x244638286c10f42))) (q (q (w 0x1bd2489c36908b5 0x22dc2a046bd8d7a 0x1b043d086808deb 0x245e47a8680922b) (w 0x1b9248cc5ad11b9 0x102c33f46e58f2a 0x15ac47c491b8d02 0x1aec3c58652923b)) (q (w 0x1b043c38652923f 0x248e34089218f42 0x116a492c6bb0f15 0xe1423f492786d6) (w 0x24ae2b286569253 0x1b8a496c8eb0cfd 0x171401346e38ea2 0x24be3cd87548b8b)))) (q (q (q (w 0x1c1a498c9210cf9 0x23ec32949338f36 0xc0638f830091f7 0x196a38fc3ff0cf9) (w 0xdbc29e49358552 0x24e62ac8656926f 0x153a49dc2090065 0x181c346493d870a)) (q (w 0xb9a4a0c4f5127f 0x15424a1c243065e 0x175c29f494582ea 0x145429e49478a2a) (w 0x1c224a5c5d71293 0x170c2e2494d9112 0x1b043a985368b8b 0x139434847a18f42))) (q (q (w 0x25464798752929f 0x19f2379c78d0de5 0x1afc37b49538bc6 0x1bde11582568d7f) (w 0x16624aac34b0721 0x254433e49578c96 0x256e17a82cc92b3 0x199238fc3fd0e3d)) (q (w 0xdd429e495d8b5a 0x1dbc391495f8a3a 0xac19387238dae 0x258e46f875292c3) (w 0x196a4b2c2b50cb9 0x1e8c3a04967856a 0x1d163c687448e83 0x1e5a464c5ed1191)))))) (q (q (q (q (q (w 0x25ae331896991e6 0x194a4b6c5250a9d 0x25c635c896f8f12 0xa224b9c5030155) (w 0x25c4383497582f6 0x25c62fa854e8e0f 0x25de271838108fd 0x153a4bcc16d0511)) (q (w 0x17dc31e497b8706 0x9c26485cc92fb 0xe344b8497f87ee 0x17dc0bc855092e3) (w 0x260e0ba81a49303 0x1712024c0490115 0x26163398671099a 0xc4a4c3c4450945))) (q (q (w 0x1cd2189c3150042 0x1d3c3b843158f26 0x179e01585e70db2 0x1cd6299888b0ead) (w 0x1ab24c4c5a70cc5 0x222c3c546ad8d5e 0x1b16362801e8d5f 0x23723c5c5630a9d)) (q (w 0xf6c1df488b8b42 0xaa1edc5850b02 0x168c29945858da6 0x1c4a4c5c5170da7) (w 0x1992496c275125a 0x5842a0498d8b4e 0x26462f0853e931f 0x1862444c8890ead)))) (q (q (q (w 0x22244c6418b8316 0x26562f0853c9327 0x193a4cbc7530a69 0x145c29a49998a5e) (w 0x1ae43aa85349337 0x5ec2ab46b98f12 0x26762ea867c8eab 0x3224cfc5d10a79)) (q (w 0x50412b49a1809e 0x1b043be86469347 0x14540b1853e8efb 0x269e2928596934b) (w 0x1e9c4d4c78d0ec5 0x1c4e3c687129357 0x26be13a89ad8f4e 0x191c29f89050efd))) (q (q (w 0x58429f490582c2 0xe142af83b69363 0x26d62d085329367 0x1aec4dbc7a70cf9) (w 0x164417646bb8ec6 0x1d8e0a088dc8b23 0xafa4dcc35d08c1 0x26e24ddc2bb00ce)) (q (w 0xdbc4cf49bd80a6 0x234e29688d2933f 0x26fe2e9851d0a79 0x1e724e0c4fd0cb5) (w 0x270e333891f923e 0x19f24e2c6af0ca5 0x272633189c792d2 0x2b24e5c9690ccd))))) (q (q (q (q (w 0x8f417349cd80ce 0x27463d18772939f 0x1aba4e9c8df0f2d 0x198a357c6530b5a) (w 0x1b063af86c10f2e 0x14ca4eac2f50ccd 0x1b413b49d78b5a 0x2336466858093b3)) (q (w 0x9da4edc4431125 0x1d9429e49dd935a 0x1b5401547658ef6 0x277e2d1899a8dab) (w 0x11e24a4c3751291 0x1dec3bc49e18886 0x278e1c584788ef3 0x15424f2c31b0509))) (q (q (w 0x23ac3c049e782de 0x11ea475c6470cfa 0xdbc4f049d993b2 0x13602680c693d3) (w 0x185a4f5c59505d9 0x1ca438b49ed8b5a 0x27be031826a8e2f 0x1b062d686c11295)) (q (w 0x1ea24f8c23b0c9d 0x1e343ab47658eca 0x27ce121864e8eaf 0x94a4fac5fd0d19) (w 0x39c22f49f7845a 0x27ee07385c493f3 0x27f629e89630a65 0x94a4ffc34d07a1)))) (q (q (q (w 0x1e4c3684a018e16 0x145428b885a8da3 0x280e08584808f27 0x28060a08a010ec5) (w 0x281619b84f70d21 0x1fea503c44308bd 0x1a32504c22d0456 0x283634e8a0b89ca)) (q (w 0x1a44080810b1211 0x17ec2f9803309ee 0x242634e8a0d0bf2 0x283610f85fb0c79) (w 0x283e2fd83310d1d 0xcfa3bfc77f0c8d 0x941884a11821e 0x13240134a138046))) (q (q (w 0x22e41294a15898e 0xbac19689a0942f 0x2686121864f05ca 0x286632187650cfd) (w 0xcee19e802d0675 0xcf6085810f11b1 0x79406e86b3004d 0x19cc50dc9870942)) (q (w 0x172a50ec445097a 0xa3250fc0230042 0x22543fe4a2182f6 0x8cc18e82cc9447) (w 0x289e0ba8284944b 0x14d429c851906c5 0x171c01285c89453 0xb9406e88a68b8f))))))) (q (q (q (q (q (q (w 0x242c3ba45c985da 0x14fa515c6190cca 0x27443af4a2d8a2a 0x23460d488d08ebf) (w 0xb924e8c37d08f1 0x178433e4a2f8382 0xac39183289463 0x1422194c5d90bb6)) (q (w 0x7541724723885e 0x25a64b486649467 0x28d6098812f05c9 0x5521ffc3ff0c39) (w 0x1e543964a378256 0x28e60df82e48e5b 0x28ee0f681eb04e9 0x1cba4b6c38512d9))) (q (q (w 0x255c172472f8f0a 0x7c36386fe92af 0x1e644ae46c7842a 0x1d3c36647998f36) (w 0x35412a46cd803e 0x7e40fb8274947b 0x290617e8666947f 0xaa521c1d90389)) (q (w 0x6e417246d18da2 0x16ec2de8026948b 0x29260d8820e948f 0x1c223b5c79b0ed5) (w 0x5405647098f1a 0x1db63bd876c9497 0x11e23bdc293115d 0x17fc2cb4a4d8896)))) (q (q (q (w 0x185a527c3cb0a4a 0xe342ab4397872e 0x294e012831894a3 0x27fa52ac1d30449) (w 0x75451b49ff87ce 0x26062948980946f 0x257a510c2451441 0x14544fe495f8ba6)) (q (w 0xca62eb832893fb 0x1a35ac6b5000d 0x1b2c00f40078d6e 0x1b26364801e8d6f) (w 0xaa00fc6cf003d 0x1b6401546cb8dae 0x8e638182388057 0x191a367c7830c8d))) (q (q (w 0x1d443a546478f02 0x1b66394871c8daf 0x1c6a381c7a30e8d 0x1e6c3a4471b8f36) (w 0x1ca63cd877e8e3b 0x1b6a323c78d0c8d 0x1e5437c46db8f2a 0x1cde3ca87368df3)) (q (w 0x1b72361c7850d85 0x1e1437046dd8f0a 0x1ba63c286e88dc3 0x8e235ac7850d69) (w 0x1dbc35b42398f0a 0x1b2e3b786ca8d6f 0x1a39cc74f0e71 0x1d3c01540078e9e))))) (q (q (q (q (w 0x7e393801e8057 0x2372393c1fb14a9 0x7540a74747827e 0x165c0ec859e829f) (w 0x1d2e2af865c8e93 0xf1c24d836d08b5 0x54224dc445079a 0x1d3e136826b03c2)) (q (w 0x144c299475180c6 0x1dfe0a088e08edf 0x173a0a7c12b029d 0x9e23c0c5970e92) (w 0x2534332447188e2 0xbd42d6877f0f07 0x2412087508f0b 0xd341b487808ea3))) (q (q (w 0x1e5604382868f1b 0x1e6e12084490c9d 0x1e8e23080e908b5 0x9a252ac77f0fc5) (w 0x295e11f864f025a 0xeca52cc5270a9d 0xdac1d94a5b86ce 0x297e086808c94bb)) (q (w 0x2986223852b0c9d 0x298e296823f0c9d 0x2192532c31d0d01 0x14ca533c5ad0b4e) (w 0x169c2994a698a2e 0x21aa536c79314d7 0x4240634a6f94d2 0x29ce2d3886a94e3)))) (q (q (q (w 0x29943fe4a6f94de 0x29de18e87fc94eb 0x264253cca751021 0x106c1c949918a3a) (w 0x106c20b835a94f7 0x29fe2ad854e94fb 0x2a062cf87490385 0x1662541ca470b2d)) (q (w 0x155a542c1c1148e 0x82c09b4a8782f2 0x440c94a89840e 0x169c4034a8b8546) (w 0xa6c14c87ae951b 0x1f3415187b2951f 0x7042e44a8f951e 0x2a4627b80328b93))) (q (q (w 0x6cc2cd4a9389ea 0x2a5e1198274952b 0x2a663e582950f99 0x2a6414c829f0fc5) (w 0x1f4414f87e69533 0x2a7628d88909537 0x2a7254fc6e5111d 0x1ca43d24a9d8a32)) (q (w 0x2a8e12281809543 0x2d2370c6e10da9 0x8b439440b5953e 0x2a962af8656953f) (w 0x1b22553c03b0931 0x2cc44f46dd8dba 0x2aa6157865a913f 0x2aae32d82af0f6d)))))) (q (q (q (q (q (w 0x1612556c29f0ca5 0xe3a557c321063e 0x1e9433e4ab1883a 0x14742f088ea9567) (w 0x2ad618e827691d7 0x224255bc3150d89 0x2c6220843f0162 0x94a55cc1611321)) (q (w 0xa1a09ec2f1027a 0x57444842f18106 0x10fc3944abb82be 0x20c23d45218a42) (w 0x14da55fc443157b 0x26f412b49b99372 0x26f649789330a6e 0xc843404ac18282))) (q (q (w 0x2b1654d86529587 0x133633984cd1131 0x2b264158ac78ce2 0x252a220c4410d69) (w 0x8b409e46b586de 0x175444a413d853e 0x2b362f5854e9597 0x2b3e22284bd08bd)) (q (w 0x1acc253804314e1 0x287456780e7004e 0x19cc33781e5088a 0x105c4ff4a1d897a) (w 0x2b4644c867094e3 0x286e3398a1b0cdd 0x27da569c1410a71 0x2da383c1410e0e)))) (q (q (q (w 0x1be40d682cf006e 0x1c43d746e58dca 0x14b40db85988f5f 0x2b5e28b884895ab) (w 0x2b6641585d51059 0x2b6256dc5d71051 0x1ff256ec5c51132 0x1b8403b4adf9556)) (q (w 0x63203bc277147e 0x219a0f7c1ef03ee 0xe3401941f78a2e 0x2b861c2847c8dc3) (w 0x2b8e1228247001d 0x240a4cbc77d132d 0x1e9413b868100da 0x4bc0e149038e22))) (q (q (w 0x2b9e28d816895cb 0x1fc2358c51b0d61 0x22dc3674ae98a2e 0x2bb62be81ac95d7) (w 0xdc323857d059d 0x1b7c372805b0072 0x3a2bec6cb111e 0x914123845b0696)) (q (w 0x1b96041828711ce 0x15f436f800100b5 0x2224332457d8d96 0x1b7636e805a8d97) (w 0x12c625886b70e99 0x191a3a6c44308c1 0x2cc1648405153a 0x1e5c3818497092a))))) (q (q (q (q (w 0x16dc33242c98f3a 0x2ad2577c2f7092f 0xc7c4474ab58466 0xbcc51e4af18642) (w 0x226433b4a3d845a 0xbc17783d115e7 0x31c1a683e704aa 0x128402980db0086)) (q (w 0x12f422d845f130e 0x36c2314af5888a 0x36c021806a95ef 0x2bee0bb828495f3) (w 0x129a57ec17d0aad 0xf0424c4aff8212 0x2c0e296864e9603 0x169430b4b05848a))) (q (q (w 0xc7445744238846 0x2bfe57f84a08b4b 0xdb2583c41507a1 0x191a584c34b0746) (w 0x168c4154b0b8a2a 0x2c3e54b87fc961b 0x18624aec2f512b9 0x1182588c2130b66)) (q (w 0x2752589c053086e 0x1e643d2494d929a 0x1c2412a47998d02 0x2c5e28a8862962b) (w 0x118a58cc44308b5 0x4fc5144b1b95f2 0xdb258ec72d114a 0x2c861a68b1f87ce)))) (q (q (q (w 0x57429f4b2388b6 0x58454b451f8a3e 0x16b40c588dc964b 0x16cc332418b928e) (w 0x2bea17bc2f70b67 0x1543584afb848a 0x5042d782570a6a 0x14d45738190964f)) (q (w 0x2abc59385af0026 0x4f40a0870705e6 0x1bb449789330d7a 0x1b543c4878f0d86) (w 0x175c2ee865315e2 0x19f44178a9b105a 0xc741908395045a 0x2b144174013863e))) (q (q (w 0x4e00987a7124a 0x1e9c4928aad105d 0x20a2009c0130d02 0x20944ed89e10d6a) (w 0x194c3c788b7090e 0x4f614e84cf105e 0x2092179caf5104d 0x20ba2d7c82913b6)) (q (w 0x4f441646b58ca6 0xb0c26882f2827b 0x24cc179c4cf045a 0x2ab632987890d87) (w 0xe14573c5431051 0xa3423f815906de 0x209455e80830c9a 0x194c3c788b7155a)))))))) (q (q (q (q (q (q (q (w 0x29dc41787b7053e 0x2ab6267831b0cf6 0x19fc3d389250d69 0x5640418b0e95eb) (w 0x14941c2855708fe 0x1edc4158829104a 0x175c35a87870e1e 0xbcc57a85d10baa)) (q (w 0x20b409e8aad099e 0xbce14f882e827b 0x4f438687910d69 0x4c35582f3027b) (w 0x1ad62ba854e8027 0x1ad23c8c4891045 0x139c37046b58a4a 0xa34227817d08f6))) (q (q (w 0xe2c5108ae3001e 0x1ad424188250106 0x17442eb882b1052 0x19f44ce8a790636) (w 0x1e1c3db88f30d02 0x20bc41186530f22 0x1ad617982c3105a 0x2b9a3c8c791105d)) (q (w 0xa34007815902f6 0x1934227844d06de 0x20940418abd08fe 0x19ec53b87b70d86) (w 0x1ff2361c4cf0636 0x209455f844313b2 0x1b0c41187b70906 0x1e3c3c388b70e1e)))) (q (q (q (w 0x133c11686530f12 0xbcc35a8791105e 0x4e00986ab0d6b 0x1cfa361c7a51339) (w 0x19ca3c8c425003e 0xbbc56449d98986 0x23cc4ce8707155b 0xbcc41686530f0e)) (q (w 0x20c4179813d105e 0x130c50340138026 0xbce0708510827b 0xc7c383c5df0cfd) (w 0x2bd63ac86ce95cf 0x4e00986b51061 0x262c35ac9511339 0x139c2718032961f))) (q (q (w 0x4e00987d0964f 0xdb24efc14113bd 0x104421a4b298982 0x2b74071850b0a22) (w 0x130c564866f1426 0x26742eb8829154a 0x27da564c6a50cfa 0x1d5c38489df155a)) (q (w 0xa7456487a7155b 0x20b40a086a50586 0x1e9c1488aac9593 0x2b245558a790ffa) (w 0x20b435282c30282 0xd4c20a838e955b 0x4c55688309593 0x1114259845e955b))))) (q (q (q (q (w 0x2cae1a5836c95bb 0x281c23084c11611 0x2cbe0f28310965b 0x142c337867301c6) (w 0x13444134b31896e 0x104070806a9667 0x130c09e88d90a16 0x26c2854b358d4a)) (q (w 0x130c09e88d9166a 0x2cc459988250d4a 0x20c435284cf0586 0x10d2009c013155a) (w 0x10441f686570756 0x130c23285110a16 0x4c3e84aad8d4a 0x2cc057805a8027))) (q (q (w 0x1e5c38184948167 0x12b42578aae9663 0x2cd62558a069667 0x1b6444787ad15cd) (w 0x12b425782cd114a 0x8b44ea82f7091a 0x123626a84d305ea 0xd8c30e839f031d)) (q (w 0x5a42be801d0426 0x1cb435886ed00ae 0x964379888f0daa 0x146c5698709045a) (w 0x1d5c0a085350a32 0x2cc1f08b00803b 0x7436d87370592 0x1c643cf8779111e)))) (q (q (q (w 0x8b412c87970e06 0x14643208ad30e12 0x1e743ab81410a6a 0xc7419082f50b5a) (w 0x26743c2829d063e 0x23cc33e85dd0bae 0x1e64416895d0f2e 0x1ac200ec2f5105a)) (q (w 0xf7457888a500ae 0x2b4c12c86170e3e 0x1c243bc88f30a6a 0x1e7c3cb82130eae) (w 0x16b43328a2b0f3a 0x19ec17a822d0282 0x12c202bc82d003a 0x123416685b101a2))) (q (q (w 0x1c6c4ea866505ee 0x2ce17a822d1216 0x146407a80371121 0x96416582cd024e) (w 0x1d5c38487190a6a 0x16b4332879d0f2e 0x1e94573891b0282 0x15c17a822d0166)) (q (w 0x4e009801d105a 0x6b200ec5ad0fb5 0x95202bc1210392 0x4c3e840b39172) (w 0x49e353867281eb 0x19f20c7c04100d5 0xd7422d42c989a6 0x1224242884c891b)))))) (q (q (q (q (q (w 0x11f420d89548afb 0x1b6e2f585508db3 0x2a02379c36b1631 0x147445147858c96) (w 0x5d415681a28f33 0x224607d888e8f5b 0x14a400748a3880e 0x41404548b98a4e)) (q (w 0x251c3af861893ab 0x175c2d681f503da 0xd742558b188ebf 0x2a0648585330cc6) (w 0x35c3af88a51145 0x199433f81cf06c2 0x23cc46e85330cc6 0x1dd43b987571216))) (q (q (w 0x175c28a85ad0eee 0xd841cd861686c3 0x14ca1b0c5d70b5a 0x1ea43ab8779072e) (w 0x16b41b0867d0f4e 0x1b1a1b0c5d70a2a 0x73c1f081eb01ae 0x62c33186650c32)) (q (w 0x1de446e8533128e 0x1ea43ab89a91216 0x14542d687a70f4a 0xf74212418b8bae) (w 0xf7c21241eb880e 0x14cc3ac879f0cc6 0x185c368873b03d6 0x1d7c07d85150b5a)))) (q (q (q (w 0x19f420383610cfe 0xa120f5c5d70316 0x1cb41b143978552 0x11b41bc439b87c2) (w 0x198c1a1839b0e62 0x1dd43ab890b0a66 0xd8420381eb0eee 0x62c33e85150b5a)) (q (w 0xe7421241eb8bae 0x73c00f871f0e7e 0x2374332861701ae 0xf84497890b0eee) (w 0x27f436087611352 0x175c0c581eb0a7a 0x1ca200fc5ad0a2a 0x125a0c5c51b045e))) (q (q (w 0x149456641eb85f6 0xd860ac89e48687 0xd8a1cdcaf50a65 0xcbc172439d87b2) (w 0x38c0738aac892f 0x1444081811a8d83 0x1cc61f8872d8a0e 0x19cc0f286c1004e)) (q (w 0x129a360c4c30cde 0x12cc57c84a30936 0x94a24dc44515ba 0x1d5c38485350c86) (w 0x109458e873c8e77 0x145c57a89de8e7f 0x192424685328ebf 0x81452147738a26))))) (q (q (q (q (w 0x6aa3bbc9cf05d6 0x14220f8c1f1024a 0x3dc194494781fa 0x1c3c29f827904ea) (w 0x1d8c0b0875311be 0xbb2194c22b0a2a 0xbaa4e7c2e703ae 0x1ca438849e583b2)) (q (w 0x1e743ab85329487 0x2b362198510955b 0xeda578c34b0725 0x2f42534af58866) (w 0x2c761fa80269603 0x19cc33783090616 0x287650e84bd166f 0x285401383f50cdd))) (q (q (w 0x9a59cc3090616 0xe4a59dc30d061e 0x17321c9c355081e 0x9aa59ec0230042) (w 0x2d0615a8b3f80ce 0x129a4cdc1431335 0x1e743324b43882e 0x1e0e3c18254968b)) (q (w 0x1ab25a3c2b70cb5 0x22f25a4c5190a36 0x1ae432948bd89d2 0xee25a5c1410d73) (w 0x6fc2cc4b4d8866 0xc8c51f867e969f 0x2d4e26f869096a3 0x24125aac69b0d19)))) (q (q (q (w 0xbfa482c5d30a3a 0x9e217fc6b70e42 0xd141df47178e2e 0x1c862228462877f) (w 0x198a2d9c2fb0b65 0x16d45698b5787c2 0x9dc07c868096b3 0x101424c40f9864a)) (q (w 0x2d6e0bf8556864b 0x19725aec5670571 0x3fc0494b5f8ac2 0x6fc19882ec96c3) (w 0x2d96106834096c7 0xbb25b3c4070a79 0x1aa449c4b69837e 0x2dae274868c9273))) (q (q (w 0x1a425b6c2090301 0x8925b7c6950c46 0x13c434a4b7183fe 0x107c2cb4b738c06) (w 0x2dc40ce4b758942 0x1eb25bbc175144e 0x1a6434847ad8ac2 0x2dee268868096f3)) (q (w 0x14da5bec32f0d1d 0x19fa5bfc35f0a32 0x135c4a94b818bc2 0xbf402c825a9707) (w 0x2e16044828c80b3 0x25125c3c4d50d01 0x188428649458aba 0x2e26268899c8c43))))))) (q (q (q (q (q (q (w 0x1a3a5c5c1050119 0x18045a74b8d8d32 0x25344704b8f8a4a 0x238e2b388e291c3) (w 0x95a4a6c089050d 0x14fa5c8c13b045e 0x19ba5c9c15f03de 0x14942ab4b958d36)) (q (w 0x9bc1598150972f 0x1a6c3394b9984d6 0xff61fe88909737 0xa541158a170ca5) (w 0x285e06f80c89123 0x19ba5cec1d50385 0x2e862618b9f8d4e 0x31a5d1c5d10aad))) (q (q (w 0x7741124ba581ba 0x2e9e1f383ce844b 0xdb25d4c4d10cf9 0xa441944bab87ea) (w 0x3ac06f82e88653 0x211c5928814975b 0x58403887be964b 0x9de592827504ee)) (q (w 0xed2592c0e700d5 0x297a1c9c3b90726 0x2d0c4c34a5f8096 0x22ec4c54b43888a) (w 0x15742e74baf8ca6 0xd4c2a7855702fe 0x8ec11e878507d6 0x904292823f001e)))) (q (q (q (w 0x2ec60b985508f0b 0x10cc2834bb38aba 0x22641878672976b 0x19bc18585c4976f) (w 0x34405a4bb98ce6 0x2d624c849501e6 0x28542e283090ce1 0x1102264cbb90992)) (q (w 0x3ac013443f887e 0x1b5c3d5444187ee 0x1eae29887288daf 0x2eee15982b5002d) (w 0x199c2d882f90d89 0x158447c4bbd8cc6 0x1c1e0f68706977f 0x9245e0c24b001d))) (q (q (w 0x2f160f280269787 0x2f1e1818305004d 0x2f125e4c23d04d2 0x2f16136826901ce) (w 0xa1a5e5c1c10b39 0x2c7a5b6c28916da 0x19142384b1f910a 0x2f362d1857e88e3)) (q (w 0x19662b382ad0cb1 0xee25e7c6ef02c9 0x117a578c3b715e2 0x2a845bd4bd180ce) (w 0xd445d54aa18872 0x2f561a8836c97a7 0x96a5ebc0c5094d 0x16b439a4bd985de))))) (q (q (q (q (w 0x12542bc867c8e6b 0x2f6e2d385348af3 0x27f25eec8bb0a6d 0x6641434bdf8b46) (w 0xd5c1c84199851a 0x2f861e684a086af 0x19fa458c4531161 0x193a5f1c5df0646)) (q (w 0x2a8c1454be588a2 0xabc32e4aa3850e 0x12bc25688a497cf 0x2fae11e864e97d3) (w 0x23e25f6c0450c9d 0x16e433748f98ace 0x2fc61a9839097df 0x9a25f9c12902a1))) (q (q (w 0x263429a82ef0272 0xe5a5fac5a70a2e 0x272c33f43978476 0x2fde005806a9397) (w 0xdb23bdc22b0ef5 0x24bc2994bf9888e 0x2ff63c4851517f7 0x179433f81f51459)) (q (w 0x146c08f853497ff 0x30061b3845a823f 0x292a194c5ad0651 0xa12601c2b100ce) (w 0x19c1374c0582da 0x30260338a06980f 0xeca605c1c10b31 0xc1c33b4937926e)))) (q (q (q (w 0x303e0958150981b 0x5fa38bc7170ecd 0xbd433241318262 0x19c158826c8ecf) (w 0x1e0e17a87829823 0x1aa1fec8a507f9 0xa9c1444c138012 0xd6a60ac23b0106)) (q (w 0xcbc14243d387a6 0x110c3274c178486 0x306e18e8a969833 0xca5c5c0471715) (w 0x103c1dc497b92f6 0x11c4ea43b5876a 0x2e760958b9c93ab 0x2b925f8c41517e1))) (q (q (w 0x90c24b4ae58406 0xd161a2839c892f 0x2f2a1cec5fd172d 0x14a45434bcb8a5a) (w 0x2ece2fb8bb2950f 0x1b924cac51d1329 0x145c5e646e58886 0x1e361a8878c979b)) (q (w 0x3d25a5c29f1695 0x19e400940f5849a 0x182c018860c8027 0x183606d80268c17) (w 0x266a3cac2470f29 0x15dc536499b8b52 0x3d633c80f494db 0x11ea009c1890025)))))) (q (q (q (q (q (w 0x82c0194c1d8112 0x308608588d6983f 0x1a3a611c20d0c1d 0x180c3464c258c0a) (w 0x3092614c4f5184f 0x39c18c4c25866a 0x30b60b882849857 0x14ca575caeb137d)) (q (w 0x30843464c2f8a2a 0x11c0634c318d22 0x30d62d6882c9867 0x1f3261bc10b0671) (w 0xca43fd4a5594aa 0x30e640d87cf102e 0x30ee3f282330fc5 0x29aa61ec37513f9))) (q (q (w 0x10142f34a6b8a2e 0x1a0433e849503f2 0x27f20fcc8f30e06 0x1c0e1ba84058bc2) (w 0x136434080f708e5 0x31061dd88ce987f 0x1542621c9c71311 0x74c1114c4582fa)) (q (w 0x312600f87f2988f 0x141a625c69f0d21 0x1e40074c4d886a 0x2e425c84a280f3) (w 0x216042800e989f 0x13a4628c5f90d19 0x315643c865298a7 0x315e3f484830fd5)))) (q (q (q (w 0x1fc262cc8f316f5 0xe044f04c5b8bc2 0x46a62fc4e318bb 0x4e40f34c6181c2) (w 0x30ce0828c3298c7 0x232632c6090d29 0x31a61c78c678016 0xa32635c249001d)) (q (w 0x158c4744c6d810e 0xf1c627802691d3 0x10541a983ce989f 0x2ede5db866e98df) (w 0x166c29682050385 0x12ec25341c38b2e 0x1304262802698e3 0x34c368830098e7))) (q (q (w 0x95c20480f7039a 0x9e45c9818d04a6 0x1c34516854104ea 0x1d7446f870f0d7e) (w 0x14540a085370ea6 0x22a12bc29102c2 0x102646c83018082 0xa242a98c210aa1)) (q (w 0x188630f86209727 0x9c2610c8990b31 0xc5a63ac1e503c6 0x24aa63bc1e101d6) (w 0xe9c2874c798d52 0xce461b810108fe 0x13944a7868d041a 0x143c1f78434874f))))) (q (q (q (q (w 0x190c13c43ef8a16 0x30de46f870f131e 0x19241fa83f708c5 0x1a3c60f828c98f7) (w 0x31fe0f1826e98fb 0x253a640cb3b0ce2 0xaac1784c838d42 0x321e0f08154990b)) (q (w 0x117a5edc51717b5 0x38c0728b3f0c9a 0x5240074c8980ce 0x1934223844904da) (w 0x12fc25d80269917 0x12fe1c185548977 0x285a646c55b0bea 0x285e17582e5020e))) (q (q (w 0xca647c05f08bd 0x165c2ce82070bde 0x324e296800e9923 0xca648cc910a56) (w 0x325e2f78c958be2 0xc2464cc1b505c9 0x326e0648027020e 0x179e33f891b0bcd)) (q (w 0x155a64ec4431049 0x192430386950836 0x26342d388cc993f 0x1a9c26448cd8a2e) (w 0x9a44dd826e8993 0x328e1848a149943 0xc2c652c309004d 0x1934034826e994f)))) (q (q (q (w 0x18be317850a9953 0x9ba655c6090d1d 0x32b6326814b061a 0xca657c4c31729) (w 0x247c3324cb1837a 0x223c5f48bbc923f 0x1a0448d84d50da2 0x2b9c3c4890b05ee)) (q (w 0x2ef25f4c78711e6 0xc8417b8b330da2 0x2ccc2ee82c89667 0x242c4798ae717d2) (w 0x154a164c7890f0e 0x2cea558c5511562 0x19cc3378ae78b86 0x2ef60a482689667))) (q (q (w 0x1aee2f086bb1321 0x1dfa5f4c33518c9 0x2cea385c9df0e16 0x19c43378cb38996) (w 0x2b9e4c28ae7196b 0x32de3db829b0ff9 0x32e6152823b1789 0x32ee2b582ad0cb9)) (q (w 0x29125cdc4c31735 0xab400b4a458612 0x1d245724cbd855e 0x9a65fc6490b3e) (w 0x261c25080bd078e 0x330e03280269983 0x281c58c80e71639 0x18c431581e6963b))))))))) (q (q (q (q (q (q (q (q (w 0x89c2e381e6998b 0x9c06483cb198a 0xa22113c031005e 0x87c31c4cc782ea) (w 0x13846274cc98be2 0x332e1978694989f 0x3336549844d0901 0x333e30386090065)) (q (w 0x117a668c3350509 0x10d42844cd398e6 0x8ec1528c2c99ab 0x8ec1528cc699af) (w 0x336e071811a99b3 0x14a4019860714a1 0xa945134a5182f6 0x1ba43644cdd8476))) (q (q (w 0x18d40ef82228dd3 0x17dc0194cdf8c7a 0x17fc0194ce18bea 0x11340074ce38c02) (w 0x113c2404ce5889e 0x43c465444f810e 0x7fc31d48cb883e 0x23b404388b899cf)) (q (w 0x33ae1c5855699d3 0x3a5c2c3371709 0x333c45c8ced99d6 0x333a677cb8518da) (w 0xe2c0074ccf8112 0x12fe30384be99e3 0x33ce01983871999 0x116a67ac4e916a9)))) (q (q (q (w 0xdfc43f4cf789fa 0x5c4145487f8ac6 0x11843d1806a99f3 0x33f619b803299f7) (w 0x5c41464cff866a 0x2e362fd8b8c9a03 0xcdc66788d708fd 0x155a23fc6910d1a)) (q (w 0x3c2938cf30506 0xcdc3438a510dc2 0x33340074cf3866a 0x31946678a2119e2) (w 0x31b2666ccf30d2a 0x113c12386950a9a 0xcd419b86e08a9b 0x11fa227c44f0a9a))) (q (q (w 0x2a42227c44f199a 0x11fe22784f50c12 0x153634783350065 0x113c27a84f708fe) (w 0xcc0be8c6c88ff 0x11dc5434c6d848e 0x2a1e0be828d19de 0x2a1c325824519d9)) (q (w 0x13dc27a8c6d02fa 0x11fc34486851522 0x1a52227c44f09ea 0xb0223fc33709d6) (w 0x8240bf44f780f6 0x2be057889e8d0b 0xca344c0670e99 0x534138489f8102))))) (q (q (q (q (w 0x2a1e2fe869484e3 0x11145a189ff094d 0x2bae28e8aea9523 0x31b61f683f30a21) (w 0x194a5f0c45117c1 0xd02478ca2d11e2 0x4141764ccd8412 0xf7c2584ccf8216)) (q (w 0x193c096822687bf 0x2f433b86ab0ad6 0x111425182e105aa 0x33b61e182490012) (w 0x1fcc3f88879175d 0xa543fe4cef8fc6 0x1dca679c78f0ca6 0x20c45338cf30eb2))) (q (q (w 0x3184033882f19de 0x111456e864f0a12 0xbc1ae83cb081a 0x33ce278832f0492) (w 0x33cc681c4450941 0x33bc3fa4cf389e2 0x34161d5850699df 0x341e25282d50ced)) (q (w 0xf0c684cca70ced 0x15ac1134d079a0e 0x10640968bd50d1a 0x2f4250864f0786) (w 0x2d0c22282e105aa 0x341c67982490012 0x262c4244cf389e2 0x2c3c4344d079096)))) (q (q (q (w 0x1282685c86f10ee 0x25442994d0d89ba 0x193a688c6811a1f 0x11146864d138a52) (w 0xdb467685069a2b 0x34541e1849f081a 0x33b6679800d1686 0x4da679c2490c9d)) (q (w 0xdd441e4d17830a 0xca44074d1990ba 0xca63f088630ff2 0x20343fb822b04ad) (w 0x101212bc8610fbe 0x2174432884b1a32 0x2ef2202ca6710e2 0x2d2c3fc4bbd8566))) (q (q (w 0x346643a87e114e6 0x21da68dc4f11a05 0x1d5c29b4d199a32 0x103435085069a3b) (w 0x194a68dc4f11a36 0x25445364bdd97ba 0x219c42f88731702 0x2a6c3c98bdc9a3f)) (q (w 0x2f763c98d191a3e 0x141c11381390296 0xdb4013855b0ad2 0x12841e183cb081a) (w 0x34004831b06ba 0x346c05e82e1088a 0x33b45a182d50cee 0xf0e2948cf2844f)))))) (q (q (q (q (q (w 0x33ce4338a6b10e5 0x1f62113c4dd044d 0x14dc53687f10282 0x346e3ab87931a33) (w 0x346c690c7a70d01 0xa5c61b87529a47 0xdd4536816100e2 0x2144431880f0f92)) (q (w 0x210c3f0886b10ee 0x34843c98d1c986f 0xf9c68a4c37986e 0x34113856506da) (w 0x147429f422799da 0x1fc44af87e88a7f 0x21a2676c7ef0fd6 0x8b44ad4d159316))) (q (q (w 0x3476533853292b7 0x345668e8d1510dd 0xdb401180c71685 0xbc113800d0012) (w 0x348606d80c69a3b 0x31c06c84dd0a11 0xeac01780091686 0x21d2113c2271a3a)) (q (w 0x23cc3c786810ca6 0x21d268ec7530eb2 0x1e843404d1f9a3e 0x349600987f48f43) (w 0x349e10682050b31 0x1e62694c6ab0a0d 0x29bc0b0875311be 0x218c4358871101e)))) (q (q (q (w 0x194a3ccc7e110ee 0x168c4374d2b996e 0x3452696ca6710d2 0x1e6434087a70eae) (w 0xccc01947998f26 0x4da697c3311a2b 0x137c2504d318376 0x349a69ac9ff1a67)) (q (w 0x120c4284d378a5a 0x1e4c3d08d399086 0x2a44690845e8f43 0x34dc01684450012) (w 0x43c08389869a77 0x213424287c49a7b 0x12143e347c5907e 0xca69fc841109e))) (q (q (w 0x34ee1138d3d1a76 0x219c340895117b5 0x245c6954d4190ea 0x35066a08833122f) (w 0x350e4208483109d 0x351669d84450785 0x34743c3891514dd 0x21da48accb71a56)) (q (w 0x315248ac915122e 0x1a043d3887d124a 0x347c26784db1a72 0x318c5ee491786ba) (w 0xd741b58569004e 0x51c0f34917922e 0x1e642b6836b004e 0x347c48a8bd1122e))))) (q (q (q (q (w 0x81418d835d1a8a 0xcc195833103fe 0x128426780bd1a7a 0x19dc222822713fe) (w 0x1e6669d8a9105aa 0xdb248bc65514ad 0x295e2b2863b07da 0x9c5eec14b03cd)) (q (w 0x295c5de857106d6 0x245e689800d122e 0x295e12b8d231065 0x2ef65338d111065) (w 0x21bc34085a31a1d 0x159c5de887710d2 0x245c52bc79314ae 0xc6c1ae87991a26))) (q (q (w 0xcac0ff8205041a 0x133c05e82490586 0x19dc22289ff0942 0xcc1988a9105aa) (w 0x34dc69d82271a7a 0x89e1138d3d0066 0x1e660118025062d 0x21da48bc3ed0c75)) (q (w 0x7c4364bbd94de 0x299e533866498ab 0x1b4e43486d310dd 0x21c2631c0431a41) (w 0x33ca4c5c86b1316 0x1a043d389250ca6 0x257a679cd1d177a 0x218c421875311be)))) (q (q (q (w 0x21ac4388bbd10a2 0x343e43d882e92bf 0x2d6a688c4dd0065 0x111422f4b5b8ac2) (w 0x3476548810718c6 0x21a4690c5e110c1 0x34de023808c9a47 0x117a69dc34b071d)) (q (w 0x120c4114d4598c6 0x34ea6a4c8251a8f 0xe1c0074d3b8746 0x11ec4f08033010e) (w 0x29cc61e88629a97 0x30f643b88511086 0x213442f85a70e05 0x1c0e4338873107e))) (q (q (w 0x340a41fcc5b0fdd 0x8ec136484d9642 0x210c241887484db 0xda40134c5b90a2) (w 0x353e1a6800e9a9b 0x34ca6a8c32b1a21 0x35044394d33888a 0x4e40a98bd1122a)) (q (w 0x1e863d08d1e922b 0x2456267855d1229 0x15d40a68d0f19e5 0x4e426787a1122a) (w 0x54c5a08c368f43 0x295a48ac1390ace 0x155c48a8571029a 0x9c0f384db0f42))))))) (q (q (q (q (q (q (w 0xd2c1b3836906a2 0x2d9466681ff001e 0xd746a88d330682 0xb841618d3d0636) (w 0xb5433b82df017a 0x3146a784a1099e 0x111468e82271522 0x245601883388f43)) (q (w 0x295e40a84870f69 0x9a61bc9ab1329 0x18c030831303ce 0x1f7c00987f69a3b) (w 0x206a009c81f10ee 0x1f72699c8170bae 0x349640e88751a4a 0x105c5ebc45317ad))) (q (q (w 0x353c2504d418066 0x26ac5c04d4f9162 0x83454a81c29aa3 0x34740cd82c08387) (w 0x7fc10282090512 0x217a6a9c04100c6 0x315643a887318aa 0x2ca6a9cd530675)) (q (w 0x20843fc8653045a 0x1e9a491c9231aab 0x248c4174b15962a 0xbbc19d8289051e) (w 0x82418d8d530cee 0x117c020806300a6 0x1a9468e4d53888a 0x354c2b581530e5a)))) (q (q (q (w 0x1844c384cf09be 0x323c22f8c6300c6 0x192c1e3800f0756 0x349c0e18885163e) (w 0x1114106820503fe 0x70e11387a11a7a 0x2c7e2228d450945 0x34f419f8d3d09be)) (q (w 0x114c25141c38386 0x3a68ec107001e 0x129a6a9c20d110a 0x165c2cd864905c2) (w 0x22c45f0800e9aaf 0x89c3d081c31ab3 0x3576458800e9ab7 0x357e42884870f91))) (q (q (w 0x34ac3c388f30d02 0xca44384d61905e 0x242c61a86648653 0x95c19486810f4a) (w 0xc246b085650ad6 0xc0403088e7004e 0x323c1778bc708be 0xf1c59082eb0746)) (q (w 0x354c6ab864b018a 0x8141958d27171e 0xc6c1ae820d0662 0x70c16187a1044e) (w 0x356c2678d3d088a 0x2c844658d568653 0x354c1b3800e9aa7 0xca46a087a1044e))))) (q (q (q (q (w 0x70e69e81c31ab6 0x339a113cbc704dd 0xbd43f34329841a 0x339e531800e8f43) (w 0x41c007824700a1 0xa9c1364d538216 0x241611989049aaf 0x1fca6adc137001d)) (q (w 0xa941364ced99da 0x906120800e9ac3 0x298c1204d63847e 0x42c01942418c9e) (w 0x89e11e82269acb 0x193a6b3c24902a5 0x15a41b64d699786 0x21c44eb88769ad7))) (q (q (w 0x258e4b18ab893af 0xdb255cc1b90b39 0x8f46b34d6d8aca 0x35be3c98aac9acf) (w 0x21920e1c4b30385 0x216a432c85d0bc2 0x219643285d70baa 0x27fa6b8c9891055)) (q (w 0x35ce2508b1f005e 0x2dba6bac1410fed 0x347a5b7c1c309be 0x347e40e880b063a) (w 0x2c841b683f30941 0x35e62598d729aef 0x2a364038a8d14d1 0x2622535ca6b1031)))) (q (q (q (w 0x21ac43b8bbd1112 0x1d445b080a89af7 0xc745354b61815a 0xc744064a6b951a) (w 0xa643ec4d7d903e 0xa32546ca8d14da 0x30cc026803302fa 0x34040194d7f894e)) (q (w 0x15cc2538c33009a 0x13744ff84e11afe 0x1e244978a6a809b 0x29ae67986531afa) (w 0x29ac5478bd11531 0x29944a88a689533 0x219c439880b0b4e 0x133c62d8a99103a))) (q (q (w 0x120c3dc495189b6 0x2f4443c47b98f76 0x29ac43e829b0f72 0x25442ae8c5b1a3e) (w 0xd741b68023009a 0x136c25984cf0386 0x19f2026cb6f1af2 0x24bc4798a6d1a42)) (q (w 0x194c41587890f0e 0x2f4404682868537 0xa3c54d87510476 0x20cc267835d0536) (w 0xa6e25984e109b6 0x217c53685e112b1 0x133c14d886710e6 0x150214dc35d1066)))))) (q (q (q (q (q (w 0xe6c46f870f08e2 0x8cc3a981610532 0x29cc43187e1101e 0x21d44288877177a) (w 0x2a32238c7931042 0x29e441887a70eae 0x29b22a0c47114d6 0x21cc405885f12c6)) (q (w 0x11c42a088670fba 0x1342ad85690536 0xd746bc84cf09b6 0x318a026cb6f0386) (w 0x2a44567829b8212 0x15060a087cc88e3 0x1d4625e84711ae5 0x5dc019404d809a))) (q (q (w 0x297a3ddc285001e 0x19341468285054e 0x136222804c90f3 0x1eea43eca091875) (w 0x19403480610582 0x18400747bb88be 0x3a4acc45f12a3 0x1834021896395aa)) (q (w 0x17ac4d34a098946 0x129a535cb210ae6 0x324a539c4a10536 0x2a3623e864f010e) (w 0x18c4b1c963004d 0x25440134a9980d2 0x2dbc0d9803296df 0x2a8a5dec5991962)))) (q (q (q (w 0x1cb410e809b0146 0x9c66281e70a22 0x14b42ca87bb02a6 0x325454c8bbd0626) (w 0x29cc1e5836b0756 0x156c57181c308be 0x282204dc04d14d6 0x2a6c49847bb89c2)) (q (w 0x188c2708d049413 0xdac22f809b0f76 0x83a04dc04d14d6 0xcc0c18027043a) (w 0x2ef4296859512b2 0xdac22f8a730796 0x29ac2ad809b0386 0x25660268c97009a))) (q (q (w 0x29ac1b587bb08bd 0x1aa3ddc959009a 0x30cc07e80ab0482 0x138425180db0086) (w 0x2bfc2c7845f1376 0xebc04d89590f76 0x3a04dc04d14d6 0x906146828509ee)) (q (w 0x2e605c80c112c5 0x2e4060c4e1130d 0x117a27bcaff078e 0x26c6b583e714e6) (w 0x32c42cc409b8966 0x10400747bb8a5a 0xb3a4b1c47d12b3 0x111404d49bb85ea))))) (q (q (q (q (w 0x12f43538bee8137 0x27fa026c04d0136 0xa6c22f409b8832 0x12cc535cd731522) (w 0x2a8e00f882c9533 0x27825dec8291062 0x5341344c3b89b6 0x1a5404d84a0992b)) (q (w 0xaac69b409b89be 0x33ce0b88285051a 0x2a62682c8890ecd 0x25743f74a99888a) (w 0x184a68fc81710ba 0x184c05c4d21805a 0x51c09b4d37805a 0x35e63dd800e9ae7))) (q (q (w 0x20243f9829504a9 0x275e58b89d69aff 0x1e1c49788f30cfa 0x29944024b178f12) (w 0x299440d4d81902e 0x275c6c085d71012 0x1e1c58b892f11e6 0x3f458f49d78f12)) (q (w 0x128c1d585091b03 0x360e25984df1aee 0x1ece14a82a10f65 0x155a6c2c4b3163d) (w 0x18042cc8d878406 0x137469d80330a4a 0x362654c8d8509b6 0x362e2cb82070b39)))) (q (q (q (w 0x1eec2cc81b316dd 0x14420d9cd8b078e 0x3a6c6c0e10d56 0x9c0a38bed97da) (w 0x194c147819d1b1a 0x17441058201162e 0xf1c62a845f0366 0x12cc1ae80331b16)) (q (w 0x1fac24387b08367 0x5c44eb86530f66 0x1654013821b041e 0x29cc03180610b1e) (w 0x3c1b5845f191e 0xebc1d581b30a5a 0x15b42b78c550066 0x133c26e84db1b12))) (q (q (w 0x12cc0e1835d1b0a 0x6ce0268a991b06 0x35dc25183ab128d 0x111425981b309c2) (w 0x163e15f874e8367 0x35523a8c7510365 0xa3c41787b39262 0x275e2e88c1f033a)) (q (w 0x248c6aa8a771a65 0x3c6478cb70f66 0x29d46878b148f67 0x1ecc40e88750fea) (w 0x2564325819910fa 0x15bc4eb87bb1842 0x7740f081d71b12 0x2c840138b3b075e)))))))) (q (q (q (q (q (q (q (w 0x14c53980e7078e 0xbbc26784dd15ba 0x1d446c18677163e 0x6cc25e804d0386) (w 0x2ce0598652809b 0xeac27089470945 0x12f40268aff1642 0x512026c4450366)) (q (w 0x5dc14641458dd2 0x7cc0d641998c9a 0x356a0d6c2cf059a 0x34320d9c599183e) (w 0x34dc25141f38796 0x9a21d7c1f309c2 0x20b2374c23b054a 0x32c40d9475195b6))) (q (q (w 0x21d61e58b748f67 0x117a491c06519a5 0x1894286494780ca 0x261c05c80fd0c46) (w 0x41425240b989c2 0x11c00749d7821a 0x2b6e630850a9533 0x20a258ac41b0721)) (q (w 0x20d258bc82b0bc2 0x15f63dc857d090e 0x1ee6142809d0519 0x193a58fc7510cf9) (w 0x136c2504b7595c6 0x1e844084c558896 0x2d4a699c6671a1b 0x4b43a74b538d3e)))) (q (q (q (w 0x8ec154826d0c9e 0x30e661c87e484db 0x34de0e18b530099 0x355632a82af0e59) (w 0x318a6adc0f50fcd 0x2a444ff8d83805e 0x1f8a6c2c44514e6 0x22526c4c7cb1362)) (q (w 0x175c14b831d135e 0x1f2c3d887e302c2 0x363607a87f30fde 0x175c44a8291135d) (w 0x1fdc4068d7d02c2 0x207c430886f0fbe 0x363461c49af90fa 0x36126bec87d135e))) (q (q (w 0x18c22284b319ce 0x25645b64d8d95ba 0x35545ba8afb0c96 0x26bc6ad8c389aab) (w 0xebc0f980331aaa 0x2b7425984450386 0x3634419836b0756 0x361469b804d0ad6)) (q (w 0x35f21d7cadd0966 0x1384019800f15f6 0x1444284865509ba 0xebc032806101c2) (w 0x12cc69b81c31066 0x1342b583ab15ba 0x2c8453940619b1a 0x12cc2228061075f))))) (q (q (q (q (w 0x15941d7406195ba 0x2b74259844500c2 0x5f41424061809a 0x29ce3ab8a68935f) (w 0x2b74030855f075d 0x18602684450966 0x19ba4ebc9d70119 0x18425e8c398d4a)) (q (w 0x362c309404d809a 0x120c42340618b2e 0x34c401946139072 0x34de5ff85849a63) (w 0x193a4c9c99314d9 0xcc0dd82ed093a 0x14e224ec23d0a52 0x242c5334d558272))) (q (q (w 0xb940da800e9afb 0x36361b58bc7004e 0x18c034823d0ada 0x363611e8d8c9b1f) (w 0x111422f806300d2 0xb94131819c9b23 0xcc0dd816b043e 0x1374007823d0292)) (q (w 0x15cc00c8d7715fe 0x2f446c78d911642 0x5ae222845f00c6 0x14a40a4816f1a61) (w 0x2bfc26e800f047a 0x364459085751aee 0x5ac222845f00c6 0x12726c7c1c3009a)))) (q (q (q (w 0x35dc57f800f09ba 0x5ac6c7855b1642 0x117c031804d0386 0x169c415416b888a) (w 0x257c4328a2a893b 0x4cc0ce84050422 0x193c2b88d3f1a5a 0x99c131872d0d52)) (q (w 0xcc0dd82e505de 0x64606823d1796 0x31541f684dd001e 0x2c841b68d7715fe) (w 0x2f44026835d1b1a 0x1a40e18b53088a 0x5ae0b58add00c6 0x18c0b58d13001d))) (q (q (w 0x134222823d15ba 0x2f1c519822682d7 0x5ac1f984590976 0x5ae02681c3047a) (w 0x1f7a202c1c105d9 0x654107495f9aea 0x28ce0da81369457 0x14a469881790065)) (q (w 0x107c2ab41798492 0xf0c0074c0d8836 0x11140268a91018a 0x3c125864e9aeb) (w 0x13429284451b1b 0x2f5c0074d8f9aea 0xcc06182ec9b23 0x2e3c6c782490382)))))) (q (q (q (q (q (w 0x1340e18d75149e 0xf9c05e8026949f 0x36426bac4a10946 0x1346a78d8f94e2) (w 0x264c4394d93888a 0x70c04d4d9590ce 0xc24694409b888a 0x9246ba81b505ca)) (q (w 0x19f2694c56d0756 0x23cc5378d9790ca 0x36663ce87970eae 0x366e17281bb1a21) (w 0x342c6cc8a6705de 0x3666267824906ba 0x3664184836b004d 0x129c05e856d15fe))) (q (q (w 0x364c04d8d2914e2 0x13422281c3149e 0x367e26e8d309b3b 0x2bfc6cc8d9d0ced) (w 0x11140e18d2914e2 0x293c04d804d1b26 0x34644af85368137 0x2b143c4892f0f26)) (q (w 0xb94184882f12bf 0x35dc6ba8569036a 0x11140b581c306ba 0x293c0268d930492) (w 0x257c6ca4d198136 0x36661ae8d2985de 0x28d40a781351b3d 0x9240e18d9905ca)))) (q (q (q (w 0x29c457f8a4f1b26 0x5ac02684451a32 0x21ac4c98876829f 0x129c05e83189b33) (w 0x1342228d1914e2 0x53c6b5802502d6 0x9240e18d9b0136 0x34645388aff1b26)) (q (w 0x19d20a7c445009a 0x13240a746758d4e 0x6ca04dc09b009a 0x22c445f81e11926) (w 0xb920a7c1b90186 0xf2c0dc814f1786 0x70c25084a31982 0x53e04d8445009a))) (q (q (w 0x10120d9c10d00a1 0xb6c2ce44058492 0x2bfc6484c93894e 0x2f0c1734c9197ae) (w 0x3502030c061093e 0x9c073800f0366 0x2f0417681b9037e 0x6ce649849f080a)) (q (w 0x346624f8bc105cd 0x111402681c31922 0x28ba648c14f0136 0x70c6488a2f8492) (w 0x3502648c09b009a 0x6fc2c9800f09ee 0x324c24f8bc105da 0x192c24f89ea89ef))))) (q (q (q (q (w 0x13dc4f5cd910b27 0x2f2c24f840489ef 0x127c22284f6893f 0x70c026809b029e) (w 0x137c03044f79922 0x13dc0e1804d029e 0x26c2228875149e 0x26c0a7849f13d6)) (q (w 0x6ca030c1c3009a 0x1844f58c9307ce 0x1340e1814f093e 0x3642030c09b088a) (w 0x70c0268a2f1a32 0x53e171859c8137 0x70c517809b1ab9 0x164c6c6409b809a))) (q (q (w 0x70c026849f088a 0x70c026849f1b22 0x3c29687b28367 0x22fc06181e10796) (w 0x22c425084a31982 0x1114026809b0366 0x36441248d9a8137 0x32620d9ca7115fe)) (q (w 0x6cc6a78d750492 0x26c222804d0386 0x127e4f98d168367 0x129c05e8a531ad9) (w 0x111403081b314e2 0x13de04d804d02d6 0x1d5c4858a670da5 0x219433e87a70f4a)))) (q (q (q (w 0x13dc369c7931b32 0x363c68984cf06ba 0x29c425382d905de 0x13422281b30136) (w 0x1ece34e8a0e89ef 0x299a4f5ca5306d9 0x2c943dc8257155a 0xd744f5856b08be)) (q (w 0xb0c3c98d2d05de 0xcc32781330f66 0x363c68984f709e2 0x2f5c030816b0386) (w 0x129c16c80bd15fe 0x6cc222809b14e2 0x13de0308c39009a 0x1ee412b8d6f14cd))) (q (q (w 0x117c24f8b250266 0xc46bb8d2d0ad6 0x344c18481e11ada 0x22fc1f389ff05b6) (w 0x12842518d4f1aea 0x6cc17784f71162 0x5ac0e1835d0136 0x184222804d0586)) (q (w 0x21d46c58032809b 0x24c2030c45115fe 0x1744417809b9a1e 0x1c0a0b5c195041e) (w 0xfb431d85d10136 0x316c0b581e7004e 0xd7416c824305c6 0x9a04dc573043e))))))) (q (q (q (q (q (q (w 0x5ae0d88207122e 0x343c0cacb171261 0x14420d9cd991b2a 0xa2c0ce89d7013e) (w 0x17443128931051e 0x6cc10f8171041e 0xbbc6438d951b32 0x87c04d816b05ca)) (q (w 0x2c0e1835d0ae6 0x114425380bd001a 0x1341a6835100c2 0x87469481e68137) (w 0x15a401381530362 0x136c019809b06ca 0x133c006835d09ba 0x2bfc1a88061017a))) (q (q (w 0x1341a68451094e 0x104420f863a8137 0x127e1b48bc6813f 0xcc10f816b05ca) (w 0x8f40e1857309ba 0x74c04f803289ef 0x9c5e382e50362 0x26c11e84f706ca)) (q (w 0x129c57f80bd0386 0x26e026834d08a2 0xb9412181311819 0x4c6019809f03a6) (w 0x4c410e816b03cd 0x5fc60644f786a2 0x21d60fe85568e07 0x35322fbc5f70c76)))) (q (q (q (w 0x13de006815309ee 0x70c27b82d90c9d 0x129c05e83510aba 0x134228834d15fe) (w 0x4c40e244f78136 0x7ec0b54131801a 0x4c61a882e50262 0x27e0198223013d)) (q (w 0x1f420b5c4831049 0x27a0fdc7fd0532 0x2f1c18183ed0bee 0x157427b823d0262) (w 0x2bfc1a581c30136 0x18422884a7017a 0x26e026834d06a2 0x331404fc1b11a21))) (q (q (w 0x15cc0a98365004e 0x28ac0f34131801a 0xcc6a682998362 0x188c0e1813109ba) (w 0x27c01341318c62 0x8f4172836906cb 0x83a098c1c30262 0x137401984f782e2)) (q (w 0x3654267895f0366 0xbbc31886230386 0x4c416d849f06ba 0x27c0f34131817a) (w 0xda40068153004e 0x946c381c4813f 0x27c11e82e506ca 0xd441a5800d0386))))) (q (q (q (q (w 0x15743188623017a 0xd44327409f8262 0xd3422884a705b2 0x2bfc253809b013e) (w 0xd341a8806108a2 0xd9c2b6409b809a 0x20b204fc09b009a 0x343a098c82b133a)) (q (w 0x17441218931047a 0x6c410d820f05ca 0x133c26e803302e6 0x21b435a8a6882a7) (w 0x20cc267815310ce 0x15d41ae8d2d0386 0x2f41b4802706ce 0x1e5c479813082a7))) (q (q (w 0x54c17786651066 0xd742678d0b1a5a 0x6ce5e382e482a7 0x2bfc04d8153013d) (w 0xd440308451094e 0x26e26f804d069a 0x27e33b83691949 0x114425380bd0136)) (q (w 0x155a04dc04d069a 0x19f20a9c203040e 0x1845354365962e 0x127e228834d06a2) (w 0x142204dc04d0136 0x26c25045f78c5e 0x26e026834d08a2 0x2922317c51710d1)))) (q (q (q (w 0x9c0c186330c4a 0x341b489f30a22 0x1aa42ac856706a2 0x2f427084dd0066) (w 0x18c61a68451094e 0x95c61e8d1b136d 0x18ec2e8811b17a2 0xda44f98027043a)) (q (w 0xb0c354835106ba 0x159426786310a02 0x362c2ac84db0ace 0x2f40e18b5306a2) (w 0x26c1a68451094e 0x13427084dd0066 0x8742288a6a843b 0x138426e80331b16))) (q (q (w 0x19bc026834d06a2 0x1f6210ec09b0d52 0x21d2280ca6915a6 0xb646b381e70402) (w 0x6c60d885710c9e 0x182c14c82ef0da5 0x9c0d885610436 0xd2c1ae836706d2)) (q (w 0x29a43f841b186a2 0x1e9c3ab821b8a02 0x133c0d842999a5a 0x2d4c25380bd043a) (w 0xd4403081c30136 0xd3457f84dd0066 0x184204dc04d08a2 0x127c02641b1883e)))))) (q (q (q (q (q (w 0xb645d2409b8136 0x19dc2538aff0c9e 0x70c04d84a08387 0x2c228834d06a2) (w 0x2382026c4b3009a 0x1fcc3e18141053a 0x26e3ed886f1036 0x6ca0e1c1d70b39)) (q (w 0x6ce113823d03aa 0x212440081610a7d 0x20ca10ec7d3108e 0x29cc3ce449f94ee) (w 0xcc06184a88a03 0x2654433453f88a2 0x1bf410b463190be 0x273c25d46338da2))) (q (q (w 0x1114259845a8da7 0xf2c2f785968fb7 0x22fe6938a3890eb 0x22c2470c5f1169d) (w 0x19fa369c0c50da6 0xcac019491792d6 0x12ec4c3495f865a 0x26de432867e92d7)) (q (w 0x1294326858d05d5 0x12cc5e844a59982 0x8b416549d7888a 0x12e461949eb85ea) (w 0x11ec5f884a10952 0x12a626d844b149a 0x1ea203dc07b001d 0x1e643744a2b8eda)))) (q (q (q (w 0x31042504a399972 0x1dac48589890956 0x178450484cf088a 0x20ac56287891052) (w 0x5045ed4a499062 0x293e25d8506949b 0x116a533c4b31769 0x286c535c62b009a)) (q (w 0x28242678445097a 0x2ed2504c5e11492 0x36408d4a738d4e 0x14c5ec4a7781fa) (w 0x24cc25e87210cee 0x1684329804d0f12 0x2ab65a58141053e 0x1e4c50487d70fde))) (q (q (w 0x2ab43ec4a099492 0x1e4c5248a090fe2 0x2aec1a388c69413 0xde211bc237058e) (w 0xb1e203846f0692 0xc9c16382370e51 0xac36a87250e66 0x101c3b5816102be)) (q (w 0x26545c085e101f6 0x1e3c3c388b711e6 0x194c47889310f12 0x242c5fa42378bc2) (w 0x35c25842c7925e 0xa8c4eb87b6864f 0x8de3c98395046e 0x35c2008ab7077d))))) (q (q (q (q (w 0x263446783e1039e 0x1d5c6218bdb14da 0x1e943b5890b0f4e 0x8dc3e843498cfa) (w 0xefa11bca090ae6 0x8dc41443798806 0x10060ea8c0e846f 0x11be1ae89b50099)) (q (w 0x15ce3c4892f0fb6 0xfe211bc2371055 0x2d5c6174725878e 0x1cce485892f0b6a) (w 0x28b2463c3e30a65 0x6322f2c15f0bca 0x7bc33f81ed03ea 0x7be02687da83db))) (q (q (w 0x12ec28880e115b9 0x16f4315862d148e 0x2f7211bc23703de 0x92c36949b5836e) (w 0x14b412485c88da7 0x26441b08b808b93 0x18c21b0c7610f4a 0x17841a4867d1356)) (q (w 0x20ba318c85f10ce 0x5340f34237846e 0x282618182210372 0x292629688e10065) (w 0xf3443a88e10a7d 0xc6c17648758a56 0x30c524800e94db 0x12cc47e81f31162)))) (q (q (q (w 0x21d622284cf10ea 0x12ec25280e30a19 0x18b42de8a47017a 0x129626788750c56) (w 0x14360a381b703cd 0x23f45f080b91a89 0x2e622280250966 0x2e243ac44508b5)) (q (w 0x1b1205cc4a5099e 0x183422e44a583d6 0x12ec4b584a1078e 0x2e402684cf088a) (w 0x18ac2678a4e8173 0x2e605c85bd0c5a 0x1e7c33184ab1a05 0x11bc59085a10eb2))) (q (q (w 0x8dc2b487db009a 0x117605c8793099e 0x7c42d481c90a69 0xf6c0928165063a) (w 0x1b5437c87370dda 0x101c451837101f6 0x26444ca8b8103ea 0x24bc3b588b711e6)) (q (w 0x4963c4878f0f0e 0x1f1c4eb8abf1a1d 0x194c2418489109e 0x21a44208d23024a) (w 0x624245845d10c2 0x1e4c26782370ad2 0x16f450440b98172 0x2e605c882e824b)))))))))) (q (q (q (q (q (w 0x5964cd888903d5 0x208a0e4c5730ca5 0x291a0f8c2370ad2 0x21d40268b211602) (w 0x8dc2b484450966 0x120c254882483eb 0x2c843ed43db8ad2 0x12a62598c5508bb)) (q (w 0x7d40f883db046d 0x91460241f1905e 0x8dc2b484a883eb 0x19f41a48c3687b7) (w 0x12a641d83498bc2 0x12a424183491091 0x7c41ed8d430c26 0x122c11b85690172))) (q (q (w 0xd2431888728693 0x2e624580b903e2 0xd2640a822d0fd5 0x2ee21edcb230941) (w 0x12a622284bd14d6 0x111411b856907b5 0x21d211bc0b9097a 0x8dc254847188e2)) (q (w 0x2e605c81f1097a 0x7c652385f11529 0x37411bca910e41 0x2fbc33785c513f6) (w 0x1df2254c4bd130a 0x8141734573845a 0x18ae12482ea8c27 0x23c2316c2491465)))) (q (q (q (w 0x2e4419463182b2 0x1be64fd866e8173 0x1c86425801f109d 0x9aa434c9d11ac5) (w 0x1cb243ac0e101c6 0x2b7422d80690756 0x2226259844513ae 0x4da451c0b91779)) (q (w 0x70409b48b18a5a 0x1efc243884692d7 0x228e45188329323 0x2cec336842f0e49) (w 0x13433b84b7176e 0x34aa392c4b71132 0x11bc37487590f1e 0x19b42e58793029a))) (q (q (w 0x1a4026836b0e4a 0x275c4448add0fb6 0x228c05c856d0ade 0x19407646e9905e) (w 0x1c96511881081db 0x14542eb846f126d 0x1de445b86170842 0x175c3c4878f125e)) (q (w 0x22260328adc88df 0x226249bc3c7194d 0x222645181ef1112 0x27460f081dd0339) (w 0x77c4ebc16d0339 0x343c2e5800f03c6 0x194c1b58367051e 0x11bc2228c8f0fb6))))) (w 0x1ba4444882d002a 0x15b445184b70ade 0x20a40f785a10172 0x46f905e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222655534088210),(9,76776087785508279439130748),(14,1080956277935153192),(15,69827377897575),(21,222656339492894),(36,819753549076562071),(38,129758010237125),(43,1342130966160039973),(44,93091900048575592447320089),(48,71335294344912241560207555),(59,421968579764885573702909716409178833223698),(60,873787398823288983),(61,873798943896707223),(66,968380583385489559),(77,623994322212008072021699067996),(79,76473265944728319213133980),(87,27505866598602031528951835),(88,27506124907062259125338139),(89,4464382312605236477972),(90,57491017589530227767376192838092308498),(92,9372063014658829500635),(96,120960977199258),(118,8117414157133615939737),(122,1080956278068961333),(124,115463853326510728799469599),(143,195720317820963),(146,8892389092256921264297),(147,139104395952316),(152,1720507014755377246),(158,16980304020),(162,22971509232241996432949276),(167,71335294344902343807885467),(169,1040455772025512107),(178,68726657818669),(181,14362288201),(188,8523323606392395554974),(197,229253677752355),(199,810733705035440277),(202,8634112124237474676792),(204,7785381783651690504342),(214,6369414459848786694579663816376346),(216,9372026984762365960366),(217,7527127368819182772372),(225,8707921672961711906989),(228,1049459117821542456),(245,208915598319661),(246,115463336817676664395079716),(247,15839600859),(248,8892389100502855819420),(249,1058466873409683663),(250,855785096552456355),(251,136355146301539),(252,68623971425746554798507030023783464990),(253,100066833408057),(269,13135135721761327120452),(270,886435798775245876927977603158),(274,131954080358574),(275,918837140468826260),(283,1053963273781854356),(284,119988027662287466500734994),(288,5030517959871585743457243410776226),(299,623991299749885082857206480954),(310,9187424405246566531220),(312,6936804533563641110676),(315,51512250320768887432064321741725777961),(332,115763945468106458602471492),(333,122608030015637),(355,15385413319322950934635),(356,13909417057456738754619),(376,7932955736791659724953),(377,1153042464845832341),(379,1711436585461309485),(383,2804179850670448672796),(384,819742003801809045),(393,138551150198964),(394,3187019),(402,104576178997238185388007450),(403,418884248469479468),(404,9445818463005819003055),(413,139650796044470),(414,14429970591),(417,1085496718383702214),(418,178125917454405),(420,963872586918969395),(427,1035952722691031239),(432,125735074465997156151812199),(434,1720503715952058462),(441,13208364209366475857993),(444,12175278980096028401733),(457,70126184003808730751205512),(459,1121500773102297254),(461,486442641329258546),(462,1148547113099509926),(467,77380661344270783220236470),(471,66499000698574775524999317),(474,1044948926493917320),(479,12175256455500821782597),(481,127007687401635),(489,4746643462046453600449845951758531),(493,999920078253867208),(495,418884248804884508),(503,9445813951709476094112),(510,28714976930695593230434332),(511,13577312606038266601520),(512,11476992165),(514,1058450378587398298),(516,8191322742713088147605),(529,13577312605488443662409),(543,218259165700130),(544,130306960498860),(551,140203236450487),(558,14698504392),(567,76775940180054684244058239),(568,9335106466220150055098),(575,140203705950367),(582,14765670469),(587,1148521271623344298),(589,1058466322378555544),(590,15704498285),(591,139650191056955),(594,14316384837781590286364),(596,140754468872411),(600,418884248469340188),(605,14832853164),(607,9408884439712907468966),(612,16980517051),(614,1153060608734486716),(635,71938096854073946102120617),(640,209464213725252),(646,71335294173751263377039523),(655,1612349146650714147),(656,1878059874593038386),(671,67103463590368790980288686),(672,819747494782476325),(678,9445881514499979534494),(697,1860040527677186101),(700,7748737161489540230007468514304082),(702,1117010368755073145),(706,2878034374362090684444),(711,614073272288864169763793993876),(712,72241988714110318246510746),(713,71032767728592055201939643),(722,767561210961707746907247755289),(727,122059280400470),(729,1711436585461260333),(738,139104396091548),(739,138554573168874),(740,1071985916682657955),(754,1612358492499599401),(755,945824577541351404649922805790),(763,1085495618200895648),(773,1144046262788374758),(774,112161730027669),(777,6936818042713390014618),(784,8892407134145973289120),(789,846779545692692634),(790,8338770589565932830883),(791,138554169589859),(792,752167665607172152),(793,4132421980222996709406),(803,231453774987314),(812,1153058409979240617),(826,1139543212715376828),(834,860287595661549730),(836,118210654806169),(854,213859441066002),(855,563016481458847800),(856,26374594578),(857,140754468577483),(858,1607854893543809118),(859,220457182003228),(860,544994935116857380),(861,572015983461122086),(862,3481897),(863,3547433),(864,1153060609539834008),(865,1873567271558668382),(866,213310356422684),(867,2804125800877313556508),(868,217708402933788),(869,196271215050812),(870,222656205258780),(871,233103042428978),(872,213860246470686),(873,999919526551707795),(874,217708537167902),(875,3137883),(876,69521462844087434034585750),(877,8892389116999288766630),(878,2804103272982229721106),(880,1040449724778659998),(881,3514649),(882,8117535770818041536665),(884,9372063010260581572789),(886,3252519),(889,120960709140681),(890,1914086473058533414),(891,11363446581224343371796),(892,9445872508950931808405),(897,571996610686834115616328450210),(899,1720444884227596335),(900,3449141),(901,37783101309035419548426281),(902,3547445),(903,3383607),(905,3449143),(907,13245014476742516326422),(908,3383611),(909,3416379),(910,3416411),(911,210015244394575),(912,9298239994716450775126),(913,999920077314269344),(914,1720477324451766382),(915,16107577515),(916,229254751731762),(917,2711877),(918,1153042464845824152),(919,3252549),(920,9445800439811014885528),(921,229256563843149),(922,563012082405703748),(923,3219787),(924,3318091),(925,15532644931812305838116),(927,881445951957044213214049804316),(928,3383639),(930,3449175),(931,1603340847884378153),(932,1071985919098699949),(933,136904701452472),(934,14430011540),(935,6789217068525479542932),(936,131956831412335),(938,8781690634857772146851),(939,3449189),(940,3481957),(943,4169446090902021226537),(945,1603340847884443689),(946,1724939137335443526),(947,1711436585125765173),(948,3383659),(949,3416427),(950,3481963),(951,195728304341060),(953,195728305258604),(955,586854307718535750471763902618),(956,3481969),(957,11437373172956055117849),(958,227055728476210),(959,11363757331797856657449),(960,76171182144862937689981130),(961,37782916625420250870333460),(962,5111756551216446610158013136617644),(965,8781690634857973596329),(966,9298240007917838835907),(968,2988723862498156314652),(969,15705358435),(970,968378385838825619),(972,138552223965370),(973,15168086163),(976,98964435607611),(977,14094467229),(981,1878060973500547109),(982,9187518980837935972488),(983,6198790603742216781847),(985,1148554810351902895),(988,7010587004609114611861),(989,8781713157804248031390),(994,1117010368755073144),(1005,1794244),(1055,8634112153374935605300),(1062,999920078253785285),(1074,1080992568865448047),(1076,8191322758109136855219),(1082,828761849185181853),(1084,67405510600343111440179366),(1085,100067638714425),(1086,102266796671027),(1087,8523301092793580413097),(1088,968389381894627481),(1089,8560329705973257412771),(1090,1071986469458452675),(1091,544989436484976690),(1093,195728975388708),(1094,4612194979067525218354),(1095,215509513912350),(1096,544968543952085028),(1097,1040453574143393993),(1098,1720444884026351671),(1099,9408897944465281007823),(1100,139104127639708),(1101,195724143591522),(1102,3088695),(1103,968387181260513431),(1104,1062978719374139562),(1105,9372081032905629679835),(1106,216059135492124),(1107,8781708649255677542556),(1108,1139541013624758459),(1109,129208120131762),(1110,93695551328666912121307177),(1111,93694961032856553415655449),(1112,8670771448846790983843),(1113,544759813722670512407171031194),(1114,1148548761293119647),(1115,3481959),(1116,15504007314),(1117,3088741),(1118,140204713058511),(1119,71335294344894647226482863),(1120,120960373399699),(1121,7010605019008228155546),(1122,130305752391836),(1123,1603335349655412804),(1124,1148554810352296158),(1125,16040845503),(1126,563010433741979690),(1127,1630371791967707210),(1128,1630397080936497259),(1129,1071985917487964323),(1130,1148549312122773662),(1131,131404995747998),(1132,14899929238),(1133,17114800312),(1134,195720318345252),(1135,3383655),(1136,8892393622247847714991),(1137,16712081577),(1138,1121496924677259414),(1139,14430027926),(1140,8523413693780588830886),(1141,4685954936513512489010),(1142,127008023060630),(1143,195719982514212),(1144,544996034964029478),(1145,3383679),(1146,3137913),(1147,16980263108),(1148,136905372377257),(1149,4464364296557258113044),(1150,14899962010),(1151,140202162667670),(1152,17114521750),(1153,1030031100196445177233518551090),(1154,34156102471260893585268777),(1155,118211594150038),(1156,140204444623063),(1157,3416445),(1158,8523395679382683541654),(1159,1153061708514517182),(1160,169883070218334),(1161,120960373596355),(1162,932350138709885086),(1163,4686036005156035461182),(1164,1603350194404778020),(1165,210015244378174),(1166,136902688022697),(1167,563016481123041336),(1168,25703686200),(1169,115460264927385),(1170,3449209),(1171,120960373596361),(1172,1040453574143320214),(1173,140754200436937),(1174,38387453335714659312222246),(1175,3416421),(1176,572023680512278584),(1177,3416373),(1178,140754199961781),(1179,9335110967619613073595),(1180,16712081639),(1181,113262516822174),(1182,8781695141208057897161),(1183,1153061707843354831),(1184,1153061707843297487),(1185,1148521271623344282),(1186,8892402627248079167657),(1187,120960373203097),(1188,1612349146651091017),(1189,1612358493171146822),(1190,7932955736791659724959),(1191,140754602877118),(1192,106663500816533),(1193,1720444883556876367),(1194,1035941177416278213),(1195,71939794188723605458084010),(1196,106663500767381),(1197,11585118262331840045082),(1198,1711436585461309493),(1199,113262516986039),(1200,2877975834164675854366),(1201,7933045816481526595733),(1202,136904768397465),(1203,140754199945369),(1204,210564866211900),(1205,71032730672951778725888163),(1206,8781708652557031366857),(1207,27918278712),(1208,8892375605650315206863),(1209,9482630857768951791752),(1210,8523224525002509672598),(1211,118211393167510),(1212,6789226075724801400982),(1213,71939646596776409353797790),(1214,77380144830941916288123055),(1215,130307833176236),(1216,1085495069048692899),(1217,70126220762173494508462216),(1218,140754468872380),(1219,122060556427418),(1220,208915598762076),(1221,13135225826743652696132),(1222,208915598762044),(1223,13208332681418425950249),(1224,1035945572240924774),(1225,1035896640953155644),(1226,1612358492768493638),(1227,486442641329111076),(1228,8634112169872106864802),(1229,195720250826797),(1230,1720444884228071518),(1231,1612420071593664610),(1232,68312352435422232300568732),(1233,11363446580124630458388),(1234,1612349146650828835),(1235,1071986469458731210),(1236,3449191),(1237,3137895),(1238,3137847),(1239,8523251547150365376687),(1240,13208364209366475661353),(1241,9187518998432739565704),(1242,71335294173754012357468323),(1243,14094393464882962882622),(1244,1603396925997727780),(1245,94905288791508336031121434),(1246,126038264768719602839863332),(1247,1612350796187099206),(1248,136904164745400),(1249,563016480049299512),(1250,563016481123303480),(1251,209465488818270),(1252,4686036005156035477596),(1253,4686036005154961473596),(1254,828761847977156744),(1255,855786745484386458),(1256,6973698017312745242760),(1257,3121511),(1258,100065961246871),(1259,55617340003330373889319048),(1260,17181941948),(1261,127008492937417),(1262,14130485214428430483478),(1263,1603343596931948585),(1264,14899929286),(1265,1040453574143393987),(1266,8744603470484557111450),(1267,8781695141208057520291),(1268,14899929159),(1269,11585118262331840045098),(1270,1657393389933281360),(1271,846777897163571347),(1272,124258908299445),(1273,124258908332215),(1274,1153061708111864030),(1275,11363464597822077575204),(1276,120960373465245),(1277,1139543212782231701),(1278,495455339551440964),(1279,128656686538949),(1280,32644797429120939409686569),(1281,8191322758108935610527),(1282,1153061706769293471),(1283,14765711508),(1285,140754603065559),(1286,77380661380308926557708457),(1287,1153061708514156719),(1288,1144036913717919918),(1289,112712626946228),(1290,16980353196),(1291,66801195160903945496641682),(1292,4685968447310783823923),(1293,9445872498505571590354),(1294,140754468692165),(1295,131957302050973),(1296,1040435979809480854),(1298,11585127268431583174682),(1299,8523251547150365376681),(1300,13135541006139197554724),(1301,3137899),(1302,196819964190758),(1303,1058450378654703779),(1304,1720444883825385566),(1306,855787295844130979),(1307,12080996517),(1308,76171071230182724486897828),(1309,11437233557518980358191),(1310,11363613216609780801565),(1311,11437481256048577101871),(1312,1711436584051974173),(1313,170980635459634),(1314,9335110951675620638893),(1315,132507057873052),(1317,7416419872882147139732),(1318,1603350194001715241),(1320,77077544364569200577241246),(1321,1135019818724262044),(1322,762626076966171254961583095862),(1323,963872585040207930),(1324,1071984270166769859),(1325,936859236700807304),(1326,936861435925414024),(1327,1004420378809008279),(1328,15772180658),(1329,129206710608035),(1330,1720444882952609847),(1331,1153054010657956041),(1332,195720318378052),(1334,842270998262923327),(1335,13135225823437870047300),(1336,128657827389637),(1337,1139543211775852745),(1338,1720475121737252923),(1339,10805797016),(1340,1720477324451766366),(1341,1035950524204638402),(1342,8338932739496235008195),(1343,8892402627248079315142),(1344,15386187957146999423074),(1345,8892402629447102578844),(1346,72846562340430663319314588),(1347,1148547113099706558),(1348,8818561578617231671459),(1349,89464975092337560468619289),(1350,71032324948175945540755634),(1351,819747501359702073),(1352,1053963273782206618),(1353,140202699579566),(1355,11437260581316170539046),(1356,106663500800151),(1357,98967321780281),(1358,445899247150415890),(1359,1878054926186668085),(1360,4685914397519326462002),(1361,131949919182951),(1362,140754200355017),(1363,104575551794423932041486355),(1364,140754199961753),(1365,140754199961624),(1367,38386272807148185243189276),(1368,70126220951341722899071142),(1369,228706942304350),(1370,11437553315291949621270),(1372,8707921672961711890605),(1374,999917328870596761),(1376,126038264768719602839863337),(1377,1720444882952609823),(1378,206720266993785),(1379,140754468823228),(1380,117661368910023),(1381,14093884491596361588791),(1382,1153054010523590816),(1383,16980336788),(1384,1153060608599883932),(1385,1603340845535633449),(1386,1071986469458256035),(1387,128657222557782),(1388,131957099847791),(1389,9445732885813450178709),(1390,1794196),(1391,140754198904856),(1392,1040449725517078678),(1393,13020618931),(1394,102266125508775),(1395,140754468872373),(1396,128654940856372),(1397,4169446102448839639090),(1398,90069069184355891866329122),(1399,208915598368813),(1400,70126184003807081819349128),(1401,1139539913106489500),(1402,1085495067035615368),(1403,990907379897049243),(1404,98966449619093),(1405,855785096552505507),(1406,8781690634857772146863),(1408,8117553796212875288733),(1409,129206710583459),(1410,129206710624419),(1411,1053954476615459010),(1412,128106796474565),(1413,231454110531634),(1414,15704399981),(1415,572019282264440900),(1416,13577366650333440614441),(1417,13154017301),(1418,1035950523265114306),(1420,14765711556),(1421,8117513256118170902680),(1422,1067474072395817132),(1423,1720507014486941790),(1424,13624737989),(1425,120960373579976),(1427,14967038126),(1428,121509458256066),(1429,112163609436357),(1430,1049456924771803284),(1431,1067457028019355804),(1432,14056842373115293614154),(1433,1153060609002799285),(1434,14429618269),(1435,1153060607593324731),(1436,1153060606049755323),(1437,139101912670389),(1438,138554371817629),(1439,846777897163571353),(1440,1121499673456427161),(1441,120960977592474),(1442,230905831325756),(1443,140754199847065),(1444,26106159122),(1445,544994935116832809),(1446,1085495067035598984),(1448,115463853326510728799469615),(1450,140204713033950),(1452,14021128846211247677481),(1453,5050909321196418182810300444950690),(1454,75264524651094624347521176),(1455,136904701313193),(1456,529893954117275117330938101896),(1457,9408897926320587399322),(1458,1144045709810909342),(1459,13208364209366475989071),(1460,8670825501388973662362),(1461,140754603065551),(1462,69520023853916902279889046),(1463,918840988155527317),(1464,131954214576300),(1465,1148547112294277310),(1466,124258908389559),(1467,4868350288791890759773566451089544),(1468,1148557009375445182),(1469,1720444882751512638),(1470,1153061708312830135),(1471,195717969240100),(1473,1720444883556819023),(1474,9408807852129016660127),(1475,1720444882751307807),(1476,14093884491596361850967),(1477,117658147291287),(1478,1148557009375183023),(1479,1062978720179380399),(1480,1387139475112747028),(1481,574474002033287802400930152614),(1482,140204713017564),(1483,1071985919434211494),(1484,75262569062031781549850772),(1485,17114833084),(1486,102266259726501),(1487,139104396083420),(1488,16980517100),(1489,1040455772025438319),(1491,981897982089142466),(1492,1720444884026613847),(1493,130305551278274),(1494,995399983804268701),(1495,544997684500004920),(1496,8781695141208057569449),(1497,1085494518957334697),(1498,1153054010657964233),(1499,1153060608600146101),(1500,1153060609002799291),(1501,136901614280841),(1502,138554573111423),(1503,136904701288617),(1505,13020651699),(1506,8744675526429528965284),(1507,112162871140533),(1508,918837140670292132),(1509,1062978718233223331),(1510,1630365194897940554),(1511,14905212431228647825442),(1512,120960373399705),(1513,130307363242181),(1514,124808261599429),(1517,195721459228708),(1519,4169459615448154292292),(1520,1058467972988494019),(1521,1720444884227645487),(1522,124259512377522),(1523,136904768413849),(1524,1148544913472151727),(1525,124258908332213),(1526,1017928977527095445),(1527,1153060609002922204),(1529,94569275646117),(1531,878300893853974677),(1532,116012168577221),(1533,229255422951492),(1534,207265190436932),(1535,1720571878760570927),(1536,120960373563587),(1537,905323042246492313),(1539,846776247694688409),(1540,120960708944025),(1541,8781713157805590405283),(1544,815249400431673497),(1545,810737553594581141),(1546,968374537346662553),(1547,1148520721666203814),(1548,15168364722),(1549,11437553315291949621286),(1550,999917328870596767),(1551,131405465313438),(1552,9335124487216131555484),(1553,8855513644349823500479),(1554,1153061708111470767),(1555,1153061708111790287),(1556,1153061708111732943),(1557,1135011022027194517),(1558,7010591510958326538409),(1559,195720318345284),(1560,1153061707239186583),(1562,16107151469),(1565,14698602694),(1567,115465033918148490453106719),(1570,8781695141208057634991),(1571,97318457401512),(1572,8855247873140889280564),(1573,140204444467390),(1574,77380107892411725147373768),(1575,8670956118424228823199),(1576,1153061708514443471),(1577,140754603090127),(1579,963880283500650548),(1580,1860056471199998014),(1582,122060220784841),(1583,14430101705),(1584,88521290481813),(1585,102265185853589),(1586,1148544913472209071),(1587,963877533245440151),(1588,64685132308770366667554967),(1589,106665178718354),(1590,140751247286432),(1591,119860459299015),(1592,986403780874027162),(1593,1810604),(1594,1067454278904684692),(1595,1135028614817333413),(1596,16712081609),(1597,130307363283092),(1598,633902376736029476273035395222),(1599,8744603467186022228116),(1600,77380587426671405947003028),(1601,140203907539134),(1602,7932955736241568293017),(1603,103915929772194),(1604,828761848044298393),(1605,950360688593019028),(1606,1085494517682479270),(1610,6936804533563976687785),(1611,132507192090782),(1613,5131989433243117727418520215707794),(1614,1728598),(1615,9408879925118163730598),(1616,74960337611633373553688740),(1617,139103053521083),(1619,139101912670395),(1620,950362887616233629),(1621,1153061707843092655),(1622,9335002860335821774996),(1623,17114833132),(1624,1058459173606678686),(1625,139103053521077),(1626,140754468831413),(1627,100065759666233),(1629,136902688039081),(1630,136901614297225),(1631,8781708641010212880551),(1633,112161730011285),(1635,8523224525002509721750),(1636,72846488553457668425375913),(1637,1148548761762881719),(1638,1144019320927740062),(1639,842270998262964375),(1640,9408668240540568248486),(1641,14094270612),(1642,72543740522151658934304928),(1643,855784546662473897),(1644,1040432131384615062),(1645,103914654646424),(1646,1040435979809628329),(1647,77380144857964063808143528),(1648,132507192058014),(1649,131407411994782),(1650,14430134434),(1651,1058461374173585554),(1652,1040456322922389687),(1653,8781690634858913095846),(1654,886437612311621326649788104756),(1655,74962256307204769859534900),(1656,1040449724778561682),(1657,529895767542884520472601673883),(1658,140204713033935),(1659,141302211166404),(1660,7010591510958125162646),(1661,945863685968167058),(1662,1148531167496429742),(1663,140201558532279),(1664,7010587004609718722710),(1666,1607853793696243765),(1667,13135162773048992120900),(1668,1139540462862434491),(1670,102266662002749),(1671,136351657132089),(1673,127007687327907),(1674,1148531167496462510),(1678,67103500542399335240056991),(1679,114856808336475333139079270),(1680,9372026984762097385631),(1682,76775940211555689762717816),(1683,1062978719843868847),(1685,206720401080441),(1686,138554573144173),(1687,140201558532283),(1688,559611164336586053228418064542),(1689,1711470125062791260),(1690,77077655067571434596974789),(1691,7748766872050261587590893558546460),(1692,1144031966519083129),(1693,1049456374747553989),(1694,120960977461407),(1695,1135024767264555132),(1697,1135024767264325753),(1699,13422764119),(1700,14362935417),(1701,67103316034420153043402910),(1703,67103500542408131735937186),(1704,1616862092395864126),(1705,63475763726756775992746132),(1706,195724143591492),(1707,824258248618221716),(1708,8670969634721742938274),(1709,1080962877890748475),(1711,1144031963297857657),(1712,824258248953856148),(1713,13020602547),(1714,113262516879511),(1716,124258908389563),(1720,208922913775708),(1721,68310876628332994337489059),(1724,71939794188732401953521810),(1725,9372081025201866506308),(1726,1878133001713328188),(1727,6247576424156337638436999453360148),(1728,8191345281054069235867),(1729,113811936993429),(1730,8634067138823836876949),(1732,886420080894709274208111444020),(1733,1062978719843958959),(1739,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442162,get4 s2442162 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442162 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aca444c0c5001d 0xfec3c84a09953e 0x1f0c15081c887f7 0xf741fd41c98a2a) (w 0x30bc30b894b0286 0x24bc3bc88b711ba 0x50e2eb87890f1e 0x50c32982a10f6d)) (q (w 0x33c3f383950392 0x11bc0f785a11132 0x2e42b688a30dd2 0x50e57c8a908173) (w 0x12dc05c8add0fb6 0x20a445186e908de 0x3a05cc833105e 0x137c34641c980fa))) (q (q (w 0x14ac1e6806087bb 0xfee3d0866480c3 0x11be19885c9001d 0x1a4a374c3350d1d) (w 0xbc01885f90672 0x1e8618d86928f23 0x3a451c5fb0065 0x1a52369c3330da6)) (q (w 0x227c23d4a23820e 0x28ce61a8662913f 0x14224e9c9d31459 0x313c2504a2d8232) (w 0x120c40a4a498976 0xb43074a4f9026 0xf844634a6b805e 0x2a5619a8694918f)))) (q (q (q (w 0x286a48ac02f1229 0x143a50dc445097a 0x2c0454aad8202 0x2ade09c8bda9567) (w 0x2aee03382b516c1 0x2afe0858d27067d 0x2bfe0ed81dd04dd 0x21aa58bc9590e9d)) (q (w 0x34822e9c8650ba6 0x360447e4b25805e 0x12cc3ed83ab0a12 0x2d4e08083ee969f) (w 0x12cc3ed8b4f1099 0x19725a7c657109b 0xaa432e4b57856e 0xa4e14987b696c3))) (q (q (w 0x16725c0c0ff0235 0x1c125cecd8b173a 0x195a5d2c2550ae6 0x1e4c3944bc18d46) (w 0x2f66352865697af 0x223a5eec0370359 0x79422045d98bb2 0x2e9e1a68ba68883)) (q (w 0xefa23ac47514bd 0x19442be43bf87b2 0x297e1268d0e8afb 0x2a121bcc3d906f1) (w 0x5f437043d98a5a 0x2fc62228c70950b 0x2c723aac5290ea9 0x8b44dd4b1d83ca))))) (q (q (q (q (w 0x174e29d85d29377 0x7c2237c60508dd 0x193443441f18042 0x1e0e116878290d3) (w 0x34725fac2491a61 0x11646c24c05821e 0x6ce01281b2981b 0x32023bbc23d0eed)) (q (w 0x110c6a54c0f804a 0x30de0168cf29867 0x31ba61ccc9b0199 0x8142cf8d2707d6) (w 0x43c49d85570066 0x137c29284e90d1e 0x30f62fe869f0d1a 0x2c72573c6a715cd))) (q (q (w 0x18542e94b1d8882 0x11c625e84708ba7 0x1b024f1c44d13c5 0x2461c46c18d4a) (w 0x310608b850a9873 0x91467f81990c9d 0xaac67c41998066 0x68c0fe81869887)) (q (w 0x14ac5f24187834e 0xc6c2e885c883fb 0x167a5f2c6810cfa 0x11bc2958c4f879a) (w 0x14fa237c605037e 0x15ac5ab453f879a 0x13cc29f86d298ab 0x13ce0618405005a)))) (q (q (q (w 0x11bc12580c516c5 0x92e19984f2818b 0x712237c3330d21 0x13cc019453f939e) (w 0xa22279c0c516e6 0x20c4bc46d39276 0xc660f2831892f3 0x55a5b1c1e302ad)) (q (w 0x8ac3d84b7383c2 0x31c61a082e498b7 0x202640385a31011 0x30b2640cd511329) (w 0x20aa616c2430656 0x2042647c8290d76 0x9245814c91956a 0x324e03e847c9607))) (q (q (w 0x692309c61305d5 0xbc264cc21f02e2 0x1b4e04182af0da6 0x167a64dc1571511) (w 0x842e74ca58416 0x31243fb4cb98046 0x20a23fbc7ef0ff2 0x7c3e14aa39546)) (q (w 0x1c844234c498f7e 0x2d1c2b886568e43 0x331603887b69983 0x1a02679cb8b05d9) (w 0x340e177896992d2 0x24b2685c4290a11 0x14742c0492d82c2 0x312662487c69a23)))))) (q (q (q (q (q (w 0x142a4e5c5d11395 0xad446d4d1794ee 0x154420e855291b7 0x106420a854e9a33) (w 0x154c60f854e9a37 0x153c10586109a3b 0xe3423c4d218aa6 0x15fc515867e9a47)) (q (w 0x15fe2ea85a30a2e 0x1542515c20d0c21 0x34a668e893b11ae 0x11462288453001d) (w 0x1d52229c1b505d5 0x294a698c419082a 0xe842844a538046 0x6e42de85988743))) (q (q (w 0xedc0cb865c9a83 0x203c3bd87c8832f 0x15423bdc8510ff2 0xbb26a2c203040e) (w 0x107c2a7453f8a7e 0x26040194d4b8836 0x31961988c649a9b 0x167a6a8c3311955)) (q (w 0x10a40cb4d5d8c02 0x289a0cbcd190706 0x359e0ba82ad1726 0x263a5d8c6011761) (w 0x58414b80710e2e 0x15ac32b471786ea 0x287650e87da9ad7 0x11142598d350fb5)))) (q (q (q (w 0x1f4438b87fc9a6b 0x20a43db88251046 0x106425984a08e2f 0x111469a84f10d1a) (w 0x2c845e9859e89e3 0x35b6590859b1a6b 0x34ba5a7c4df169d 0x2d3c27983dd0c06)) (q (w 0x121441c43dd89e2 0x2622278c7bf108e 0x24bc48587730956 0xf7634f83dc89e7) (w 0xa323b9c5a1185d 0x91468947bf9716 0xc0c0ea82ea908f 0x15525a7c23d044e))) (q (q (w 0x1a7c32b4d6f82e6 0x35de0a087f49aeb 0x360643385a710e5 0xf6a50dc69b1435) (w 0xf6e25984df088a 0x2cba6c2ca9b0165 0x78c31c4b2f943e 0x19da6c3c221034e)) (q (w 0x288a16dc2db118a 0x160c42448c594d6 0x288e1bf835a8b07 0xefa68fcd1f10c1) (w 0x206a1a2c3450e56 0xefe43787f305ea 0x36408d80a115b9 0x10a420a8509076e))))) (q (q (q (q (w 0x1f6c4ff804d005e 0x23f450d84a10b8e 0xf6c22284b309be 0x173c1e68d7881b3) (w 0x1cae01180210f02 0x31601680c5018d 0x30ba063c44118fd 0x2074439885f1a0a)) (q (w 0x1dcc56a47f38fea 0x21cc2d687f28ee7 0x743ef47f390da 0x1f7e00a8af0803b) (w 0x314007852d0e55 0x35fa062c02d0c0a 0x1434108861b077e 0x347c3b985d10b12))) (q (q (w 0x24bc48589330ef2 0x194c15d87890f1e 0x2be443e887b0156 0x128422f8b0500a6) (w 0xf743f981051492 0x3f418985090842 0x12cc44b824b11fa 0x137c50d844501b2)) (q (w 0x3f45438509075a 0xd74019800f1a7a 0x225c5f080c50fb6 0xf6c50d84450966) (w 0x31606c84df11fa 0x312108cbfd1a55 0x137c2598be119ce 0x2b72062c0d9088a)))) (q (q (q (w 0x137c47e80c50086 0x36610f84f6818b 0xcd40bb82450519 0x5cc00a81a08497) (w 0xc4e0e284968577 0x167a1dfc175097d 0x1a8453343dd9962 0x3161ed80c509be)) (q (w 0xf6e3398b2f0cdd 0x1e1a210c5631add 0xa3440244bf8ae6 0x2a6a26fc2290456) (w 0x2ec227bc28f19f2 0x712286c5250ac2 0x14a43a741d583aa 0x5fe097817e8c37))) (q (q (w 0x1cae05b8121059d 0xe3a3b9c41d08f1 0x17ec374438f86a6 0x194c6be87888fe7) (w 0x2016304868c8feb 0xa8e3e882a30f6d 0x2a5240dc32f0d21 0x2cdc3ed481d8c0a)) (q (w 0x286e56c8832912f 0xd744198b0f1055 0x111426780c519ee 0x20b441884b3112e) (w 0x225c2388830912f 0x225e2ea8bcc88e3 0x329c63582db18e1 0x36c021802f0062))))))) (q (q (q (q (q (q (w 0x27fc1f38367181a 0x12f406287db159e 0x12f44c384a108ba 0xb6e418844508e2) (w 0x117647f8c3108f1 0x2f2403481e3004d 0x32d2238c23d04d6 0x322405649878d4a)) (q (w 0x143a524c069056a 0x1442533c413083e 0x12c254ac66f07e2 0xbf439486c9087e) (w 0x26244c688c704a2 0x4ec4cd890b0a2e 0x24a4c4c92f17b6 0x1c844284acf8016))) (q (q (w 0x2e606280b88e43 0xd6e325864d06b5 0x359a56acae51949 0xdac2324b2f8ac2) (w 0x19c4651866e97fb 0x31ae64e845a9863 0x2c46c8b1508f9 0x110c2308cfb0082)) (q (w 0x2c265836c8083 0x22e180808b08be 0xbc086895513c1 0x110c36c88d8962b) (w 0x114e12484528db3 0x55258acb150601 0x8c012806b0012 0x11e4086808a80d7)))) (q (q (q (w 0x2cda045c44308fa 0x30ac1734c718986 0xbc1804c2b939e 0x141a63fc6d912aa) (w 0x127c54b4c8989ca 0x127e24f88109947 0xbac172810716c9 0x32d62d08664994b)) (q (w 0xca599c6a31665 0x1e6c0074ce7991a 0x14942e4879b94c2 0x20ac18d85d1047a) (w 0x33e6340867d14f2 0x9a39dc73b1689 0x14ac1f9834d0386 0x117a0e1c44101d6))) (q (q (w 0x39408d4b45993a 0x3416283850f19f7 0x352c68e810d08f9 0x11dc0868d1c9a3f) (w 0x1714034813c9a7b 0x1c8e26087229acf 0x28de51b87270339 0x43404684751181)) (q (w 0x11841f98a069183 0x35e62418c6a9adf 0x29726bec4c308bd 0x7945ca4a5d885e) (w 0x29a6bfcb9b0986 0x2fba6c5c0650232 0x22a42664bef8986 0x10cc2b483b6899b))))) (q (q (q (q (w 0x74e0e981a09b1b 0x19c2266c4cd1861 0x363e34d8b951966 0x254c2f184070a85) (w 0x150e2d1883a880f 0xd5655883550aa5 0x8f450b81d91429 0x154e18386710ce6)) (q (w 0x3a601080e91731 0x9c3bb8043181d 0x8f400480e915a2 0xc1c338867307ee) (w 0x3a425e855281d3 0x1832074c3070ce6 0x154e22d845f07ea 0xd02074c6a501d1))) (q (q (w 0x107c34846718062 0xf3a339c9150d1e 0x16642cd84c70a56 0x10b41e74777972a) (w 0x166c453863b06b2 0x2b463528bee942f 0x33e2607caa10fd5 0x309a67cc4d11712)) (q (w 0x167a613c03309d2 0xefc0194ae595ca 0x1b721dfc335066e 0x45c8825301a6) (w 0x2c2c3d340d38276 0x2c2e0338d7c8dbb 0x1cb25c8ccfb0a0d 0x546c642f385e6)))) (q (q (q (w 0x11e44cf869299f7 0x1a4a4cfc6a109ca 0x15e26c6c6a109ca 0x1e1c47987890e3a) (w 0x364615382f08af3 0x29fa36dc5250db5 0x121c3e34a7f8706 0x5d42ae86da9b27)) (q (w 0x3666326845a9b2b 0x280a6cdc5d510d9 0x34643084a03821e 0x280c49d4d198aa2) (w 0xe72501ccf10aae 0x2b9629285fd15ca 0x172a381c7030065 0x141c5db866f07e2))) (q (q (w 0x17543e04d9d942a 0x1dcc3084d9f8f92 0x117a0d8ca890362 0x1dce0348611898a) (w 0x1f12544c0ff0a11 0x34f423c47c58afa 0x347c23c4d3d88fa 0x212a68fc5270716)) (q (w 0xec23e1c7c3090e 0x35ca1d8c37f06ce 0x314a0e9c14703a6 0x7043154c538d42) (w 0x175e2eb8ba88c57 0xd026d0c2b716bd 0x368e17582e5020e 0x20f4420801f1071)))))) (q (q (q (q (q (w 0xbc018833e803f 0x1a8c2658bb89b4b 0x3ac22f4bb9994e 0xcac5b440eb80ca) (w 0x369e1f9846096d3 0x19245e3826308be 0x167c1f583ce9b53 0x149460c4dab8b32)) (q (w 0x166420c859c9b5b 0x18826d8c6491b5f 0x168418d89170956 0x1886080810f0ba2) (w 0x290e1198a43152d 0x17c42f786210065 0x17bc2f688328bdf 0x17c611e82ea8bdf))) (q (q (w 0x16e62dc85ef1061 0x59a2f7c02f0ce1 0x198a310c5150a36 0x3fc14646639662) (w 0x1a9455446718202 0x14440818506952f 0x2ac2311c6250c46 0xca558c00d0a52)) (q (w 0xca598c41b021a 0x2e526d9c4e909d6 0x1b5c24a4db5942a 0x30945028032892b) (w 0x130c33a46d79852 0x8c0728c4c8ceb 0x31b458440e587de 0xac26a8378940b)))) (q (q (q (w 0x100c0d586fb0e72 0x224c20f8d3c8357 0x1fe21bcc55f070a 0x1a32201c821045a) (w 0x2de239cc68f021e 0x3a410cb8d1b66 0x1fcc67e405180a2 0x2612410c8bd1042)) (q (w 0x35f245ec6a31772 0x1be64c284c30df2 0x159c15c86a30cb5 0x1a8c2544b799782) (w 0x145443e86ce8953 0x10e44134b8d916e 0x263c3e84b8d971a 0x22f45c683750a2a))) (q (q (w 0x1ff45e085670952 0x20945e085591052 0x12a65e085651046 0xa440c8839911dd) (w 0x1ff40b0898f0282 0x1c4449785150fa2 0x208c38a88b70d7a 0xe665e085670aca)) (q (w 0x1fe46c48ad1107d 0x159c38a88b70732 0x2f042ac84a91212 0x22f440843998a2a) (w 0x1ff40b082911946 0x24241cc87e70fa2 0x20a45e085670952 0x200a1cccbc10ab2))))) (q (q (q (q (w 0x1182254c8010872 0x11f4045810d0602 0x130c599408b88f2 0x1a8c4b383989007) (w 0x193c5098bd48733 0x242636c827b130a 0xe661cc880316f1 0x200e5e085651045)) (q (w 0x1a8c1cc84851555 0x102401c803104a 0x1564221865b1212 0x200c5548bc10aca) (w 0x24d445e86a30732 0x1faa1ccc3990d46 0x1b022acc7b1090a 0xe3c6ae46a38732))) (q (q (w 0x1b06292820515fa 0x1f9a401c16f11d1 0x181401942938526 0x13d462848bd8c06) (w 0x195c5ae865a91d3 0x103c0178d049213 0x39408d43918722 0xa743e840e587de)) (q (w 0x1f224c2c7b70fce 0x1924597498f9892 0x2d4c0724ad18c9a 0x299c2098b9081cb) (w 0x2cce1048184965f 0xbb418580470191 0x183c63e8207092e 0x206c347841f14d6)))) (q (q (q (w 0x3302023c243065e 0x201468a430b98aa 0x287224bc691127e 0x99c18848058d4a) (w 0x2d7a49fc0e703c2 0x76c0aa4a1d855a 0x24f23d6c7ad1306 0x12cc0a1437986f2)) (q (w 0x36840a1cadd0fb6 0xa4c3fe4b5d977e 0x158415687ac8527 0x192c4f788b88f5b) (w 0x1b2e365853893df 0x50a5bcc4cf13d1 0x50e32e82b70566 0xade5188b791329))) (q (q (w 0x20142e381ef0285 0xdac306414391c6 0x12ec22d845f1522 0x43c694460d888a) (w 0x33c423b8a209523 0x9141238a0296f3 0x2af408786d311ae 0x2de2123c881071a)) (q (w 0x192c36947958f2a 0xe343ca810f048e 0x91e1578abd1102 0x91c326897519c9) (w 0x324a123c2af0106 0x2732369c8b90a8a 0x1e5615a8bd10a0a 0x2b841bc807d1171)))))))) (q (q (q (q (q (q (q (w 0x5044cb407d8abe 0x19c6ab48b98456 0x13ac2748c1e92eb 0xcbc34f86910d1e) (w 0x101c3194997982e 0x1e940c680f90bca 0x58437887110ec2 0x14541488ac0880f)) (q (w 0x2eac2cb4a038456 0x259a560cb210f1a 0x6c55d84430f2a 0x10e436e8b7a8f2b) (w 0x144427484348dbb 0x110c22e4abb8a16 0x14943a48ae488bb 0xcc2ff897a95c3))) (q (q (w 0x2b9618d8d0292f7 0x20924bdcbb112f5 0x18146d94b7989a2 0x2e3634f86910d1e) (w 0x2e341998331184d 0xcdc6134b918d3e 0x11bc0194337984a 0x2d525dcca9308df)) (q (w 0x24a5aac69b165e 0x2404740938012 0x236004808c811f 0x3325e0c0090191) (w 0x2c06440098012 0xd601a800e8017 0x3a025c04b001d 0x112400740438086)))) (q (q (q (w 0x13e027800e8193 0x3a022c045001d 0x17c007405d80ba 0x21e043800e80bf) (w 0x3a05fc0bf001d 0x18c00740bb8176 0x18e22380c8801f 0x269a064c87f15c5)) (q (w 0x8ec6c840cd8bfa 0x21fe1218b688893 0x347a4d3c4c314e5 0x11446a74a73889a) (w 0x258e672896296d3 0x21ea4bcc24512f1 0x8cc2d244f789ee 0x21ee2fe8ae08b4b))) (q (q (w 0x2312570cd63162d 0x2b8c54648c58212 0x2c5e1268d84951b 0x11a120cae30481) (w 0x18c3274047818a 0x103c27189e0984f 0x15141ab440f886a 0x149c294895886af)) (q (w 0x31266d986909853 0x313634d8337184a 0x133c23b8ba30cf9 0x31463998d369747) (w 0x26cc1c284ff13c1 0x315600b89b3954a 0x36d40eb8cf50eed 0xf6a3bbcac7018a))))) (q (q (q (q (w 0x15a45064c938986 0x328e34f8d6a941b 0x10d4017841115b5 0x10d634f8cc08823) (w 0x2b6e5638cb3176d 0x1a7c22ec4e508b9 0x32ce19b8b8c976f 0x103a660c34d08b5)) (q (w 0x1dcc3968cf187da 0x3a67ec4431632 0x111456e8d0394c6 0x42c0464be197c2) (w 0x239614288e51a2b 0x211c3278527001d 0x5ec4724d1f8476 0x1e62472c2a90476))) (q (q (w 0x78452480270d4a 0x2aa44ba8b410036 0xaa43a5823b1b42 0x2d063528aa49493) (w 0x1eea69bc4cf13b5 0x94433247bb9116 0x242c394891904a3 0x11926a7c515125e)) (q (w 0x178c1b94d5780a6 0xa5411580f886e7 0x36165c982849ad7 0x2d9a5f7c6a717dd) (w 0x2a2f1c9530bc6 0x2f024a9ca99020a 0x18d24a9c953020a 0x1a4a54cc55b0856)))) (q (q (q (w 0x220c6724b679b66 0x130450348838c92 0x10841d486389b13 0xcc67081ff1932) (w 0x156c5138cc70216 0xea60ba8c8d0192 0x1552215c42b076d 0x12822aacce11276)) (q (w 0x1a3220dc41b082a 0x36463508a0f1b66 0x290237ac6f50e29 0x31cc5da4715895e) (w 0x36d602f80a89483 0x101c39484371405 0x24d2501c22b0282 0xfcc3964db78d52))) (q (q (w 0x193a6dcc0230862 0x23a45dc427b84f6 0x2cfa34ec69d0f66 0xfcc5ea4b3f854e) (w 0x30762738c1c87e7 0x227e5498c5d113d 0x2882540c92f1501 0x34c44af8033199e)) (q (w 0x2e3c0318bcb0382 0x36ee292824313e6 0x36ca6decd5b1021 0x125e34f84971aa2) (w 0x3122655ccab1891 0x32aa3d9c69f0f66 0x33cc63e4d518d3e 0x13c4cc4cf38486)))))) (q (q (q (q (q (w 0x2d042e0860e809f 0x36cc34680e51b3a 0x19cc4c3839911b6 0x1706074869f126a) (w 0x329c23280a31529 0x1a8c32d8c710c1f 0x261e261869f13b2 0x36cc274820719e5)) (q (w 0x1a3c4a782af09d6 0x1a7c19789971036 0x215c38588549037 0x145c415485990b2) (w 0x216421c88b9129f 0x30f406289391a5a 0x324a4cbc4971022 0x30f434f89970732))) (q (q (w 0x1f9a4cbc7e7092e 0x282a4cbc9970522 0x265e4cb88250d3e 0x26666ba85610fa1) (w 0x20c24cbc7fd132e 0x20443f3882d0e16 0xa3c49c8999092e 0x153224bc69f0cb6)) (q (w 0x20aa2a6ccf50e72 0x1a7c4cb854d092e 0x8b43f34497987a 0x1a343748db28e73) (w 0xcc46d946e98d3e 0x21f2198c68f0d1a 0x265e34f83310dd2 0x1df43a987630fa1)))) (q (q (q (w 0x218438587d69333 0x1c2e416899910b6 0x1c2c21c88590fa9 0x1c2e69687930fce) (w 0x20a242cc5ad1061 0x216441882f51402 0x216e34f83311022 0x7428a84391331)) (q (w 0x216c3eb87d50fa6 0x1a34272882d0fce 0xa3c4cb8497018a 0x35d42b2869f0cb6) (w 0xeac232401d9946 0x110408c80e70a22 0x35d456387771132 0x328c374801d0572))) (q (q (w 0x74649869f0cb6 0x1a7c6ba83310aca 0x1c143bf87d0803b 0xe6441888110efa) (w 0x1182346c5150ae2 0x11e43c8809d12aa 0x10e441284e511fe 0xcc4413865b086e)) (q (w 0xae434680c50d3e 0x265c24b83310ae2 0x196c1478d750dd2 0x392346c01d0d3e) (w 0x2092349c693122a 0x208c3db8777890a 0xc2c34984e50fab 0x125c198868d0ace))))) (q (q (q (q (w 0x7434f8d750dd2 0x7624b88290fce 0x58421c85151485 0x209c41487fd104a) (w 0x10e4482430b8fa2 0x209c3fe88251056 0x20a44168b8d0fa2 0x314408830b0636)) (q (w 0x1a7c19883a68617 0x125e09b8062874f 0x119422d825d0c92 0xc2a12ec4fb0756) (w 0x24ac2af83a7051e 0x24d46ba865b0566 0xe9e00e869f0662 0x8cc29d85150e2d))) (q (q (w 0x236c3ea44fb9022 0x1a7c50583a7003a 0xe9e1068d64803b 0x20942b3c7390e15) (w 0x1a3449a89148d1b 0xc2a349c8111846 0x2edc06286931966 0x2a94495801d1896)) (q (w 0x1a7c32d828f1946 0xd7439a82568d27 0x12ac4b3882d0766 0x10742838d05014a) (w 0xccc3c9842914ce 0xb0c5c8832f1a5e 0x196c625801d0d26 0x328c34f8aa51256)))) (q (q (q (w 0x2d5212bc987014b 0x308c53589151552 0x130c62046938d3e 0x1a4c65983390572) (w 0x328c05285c104ae 0x1a7c32d892b154a 0x29600e8c4b041a 0x12a421c89b110a5)) (q (w 0x12a665187d084af 0x34b22e0c8b90ff9 0x206c2e085a11862 0x181430487930bf6) (w 0x1a7c00e80a51b66 0x324c2b345c18952 0x17ec06285c11022 0x2946d986050c12))) (q (q (w 0x196c1478ca3003a 0x2edc412824d0d3e 0x1706649868c8acf 0x181430485fb1022) (w 0x328c00e80a51b66 0x93434f865b051e 0x872346c0c5176e 0x1d84346881b04ae)) (q (w 0x159c21b8645137a 0x174406284a90282 0x18143048793176e 0x328c00e80a51b66) (w 0x87634f865b051e 0xc14639825d0e59 0x8f4172830304c2 0x1a7c32d8d7511b6))))))) (q (q (q (q (q (q (w 0x81c105868b0fce 0x87400e80a51b66 0x95e3518830843b 0x17ec5db89350615) (w 0x740528db30c12 0x1a7c32d828f1946 0x87440885c1043a 0x182432d8ca3051e)) (q (w 0x2946d986050bf6 0x2edc00e869f018a 0x1ffc4a48800814b 0x95210ec22b09be) (w 0xd7410e86471626 0x1c244d4853319da 0xbbc334879d0eae 0x171c69f8c7303ce))) (q (q (w 0x174425586a31a5a 0x804105868b051e 0x66c3028793040e 0x35d42b882ad0122) (w 0x2edc275869f0cb6 0x746d985fb086a 0x31b455d41e7814a 0x10dc22f845b18c2)) (q (w 0x1d4c46f821c8403 0x125a10ec5330736 0xd7422d86490c9a 0x17443518d2d043a) (w 0x10d43c98bb7003a 0x2942b8819b055a 0x66e34f865b1aea 0x8040cd85590fd1)))) (q (q (q (w 0x15c4156809103ce 0x17ec1058207086a 0x13ac6d9868b0c0a 0x35d40528bb7003a) (w 0x2cba048c69f0cb6 0x7421a80e5005e 0xca0cdc69f014a 0x66c2fc8625155a)) (q (w 0x35d40488691041a 0x2d4a048c01d0d3e 0x35446d98033005e 0x2442f986090c0e) (w 0x246052801d0d3e 0x1ecc3fe84fb09e1 0x36cc019850f0202 0x15c42fd85f90c4a))) (q (q (w 0x236c0528bb7003a 0x196c1598d75126a 0x1a420cdc0910d3e 0x18243038db301ca) (w 0x24446d819b1272 0x7634f801d014a 0x11ea048c5db0bb1 0x240c41940a592e6)) (q (w 0x1e74485870914aa 0x3942d683fa81cb 0x204443e849f0026 0x35a2009c28f105a) (w 0x66e53980e58a4a 0x185c211832307f9 0x23cc3ba89030262 0x79e17e8753125e))))) (q (q (q (q (w 0x20ac39d8bdb02ca 0x1f440cd814115b2 0x1f9c42c822b177a 0xa3c41987fd1046) (w 0x2f9c4168b570026 0x742218bd90cba 0x1d32009cbd91062 0x338c0a98b8f1a6a)) (q (w 0x11f42738703013a 0x35a4581838b08f2 0x79c39d419b848e 0x504115816513be) (w 0x1f443f38ad91056 0x66c696882302cb 0x15c43698831105a 0x66e14784430026))) (q (q (w 0x1ff20f3c01d1065 0x15c412381e70336 0x36c4a9419b8026 0x54c66680ad05d2) (w 0x2d6c2ab84db0a06 0xbbc581838b13c6 0x59439d8d6919c6 0x1f9c2d681410522)) (q (w 0x2043fe88230fa2 0x79c0cd865b014a 0x1b4c00d882d1062 0x4c2b882470886) (w 0x356c419401b803a 0x7400d80819022 0x2965de88328037 0x4c00d80ad8ac2)))) (q (q (q (w 0x33c458c4013803a 0x4f426180a30a22 0x4c352865b0d4a 0x130458489e08027) (w 0x110c5e8868909fa 0x4e009896712ca 0x1dcc46c8b810a11 0xd5c327401b8886)) (q (w 0xfb46b1801b09c6 0x4c584834b0982 0x358c327401b8886 0x110c0cdc38b02cb) (w 0x10240178357014a 0x30ca0f3c6a5003a 0x32544e8817102da 0x347c2b842018476))) (q (q (w 0x31cc0f38c1d0402 0x6c67b846108b6 0x110c00980190caa 0x79e689800e8037) (w 0x110c260836d08c2 0x281a100ca731ac6 0x29cc6b1820103ce 0x20ca00dc01b0886)) (q (w 0x6c05241e79546 0x21a00dc6a5003a 0x5340a4802706d2 0x5c466b81ff033a) (w 0x30a41d38556814b 0x2942b8817d135e 0xc04154823b16c2 0x13f467b8033140e)))))) (q (q (q (q (q (w 0x11e423e84e309ce 0x1dcc00980190036 0xdb4230401b8886 0x11f427383011566) (w 0x66a052c44308f2 0x13042b880a50a8a 0x196c67e89350566 0x110c009801b0cae)) (q (w 0x66e3c187e68037 0xe2c100cc1317d9 0x4c02087a30a8a 0x10632b801b0886) (w 0x31fc01185450401 0x4c020834b1612 0x10632b801b0886 0x66a100c4431659))) (q (q (w 0x130c418809b0b5a 0x281458c409b8956 0xa3419588110136 0xfbc0198ae308ee) (w 0x31841c6838b0a8e 0x1041568c1d0ae2 0x110c009820100a6 0x196c14786570036)) (q (w 0x1444636840e8083 0x4c58c8a0718c2 0x2fdc60989628137 0xa645d18d7a8403) (w 0xd745ea8afd0c02 0x1314261820108c2 0x15c404d84ab0982 0x4c00e82ad04fe)))) (q (q (q (w 0x11f432b865b0036 0x11e427384e30066 0x362204dc4430082 0x139c04d80a50602) (w 0x4c020847908fa 0x66c40840418886 0x28ac17488311a5a 0x15c457e81530c02)) (q (w 0x2b457c8053130a 0x26c13d865c8137 0x39c019830117aa 0x80427184e70046) (w 0x110c00e847908fa 0x281c58c80410d4a 0x1e0a04dc0130036 0x20c4408859b093a))) (q (q (w 0xa3419588d7040a 0x35a2056c6a5150a 0x19742a28dbd0886 0x281c02980ad0572) (w 0x110c4838b190696 0x2c8441987e7130a 0x10400e80451756 0x1b6422189070dc2)) (q (w 0xdb40118c1312b2 0xd2c50380130036 0x1fe2022cb190136 0x20c2056c8770f06) (w 0x4c43d2890b07f6 0x1c9c1748811015a 0xa4c69681a116e2 0x158450e850d02e6))))) (q (q (q (q (w 0x241c26786e1008a 0x304c4ac88d90db2 0x8c012806b14a6 0x2be404d834b06da) (w 0x7458c8a0700a6 0x1a9422180130032 0x1182022c01b0082 0x23644f0818f1656)) (q (w 0x11427e84c1098a 0x110c009801b0082 0x1064928d2a8037 0x36cc23740458f4e) (w 0x26e119892c80d7 0x2b66a28c470c71 0x24c20a9c3751045 0x4c20cdc5dd09a6))) (q (q (w 0x2dec268849f17ca 0x1114327421d8cf2 0x16c0008bdc84ab 0x98657c8c2a84bb) (w 0x260a13dc49d14d1 0x30c459427f8ac6 0x129c20b80328533 0xa6614c86130946)) (q (w 0x11e423e84e71565 0x1a9426642b3889a 0xcc60285928617 0x222443f84a71686) (w 0x11144f98b051ab2 0x9b20fec24303fa 0x7bc32e426d9a3e 0x7be2e381ee8647)))) (q (q (q (w 0x21521abc01d1435 0x1a8a1c6c8570baa 0x130c63889d90c1e 0x3a1f7c6a50cb6) (w 0x2b741fdc5270a52 0x13f4503425584aa 0x24f447689db1852 0x103e594846087fb)) (q (w 0x110c50383f308c1 0x149c007861a87e7 0x9aa211c64b0a52 0xefc66e4435801e) (w 0x11364af82e4877f 0x32946d182090aa1 0x10641e7446f85ca 0x18aa23bc5990b3a))) (q (q (w 0x8f43cd81c1114e 0x36a4007826e892f 0x2f02254c23d0a5a 0x130439644df820e) (w 0x13ee02f845e89e3 0x1b62218c43109e1 0x226404f44f1813a 0x111c22f845b00ca)) (q (w 0x2b60568598813f 0xde62af844306f1 0x1ff441487510135 0x2de4413409b8fa2) (w 0xa62286c67d0a07 0x114444484a7126e 0x3429684768a1f 0x151e02f84608a8b))))))))) (q (q (q (q (q (q (q (q (w 0x30625980c30181 0x11445b48a71094d 0x1566530800e8aaf 0x159e1b38bf708c1) (w 0x270a2b8c4ab1389 0xa4456f4593895e 0x238c3e8877f053a 0x20b214ec6a91266)) (q (w 0xa742e0c90b12ba 0x17566a58a90853b 0x26ea057c0af059d 0xb3e248843f0242) (w 0x1c6c290857b015d 0x10b407f88a2815f 0xc6c644850b1b1a 0x209416684e51202))) (q (q (w 0x8b441384390922 0x12ac35080c50e36 0x3fe48582f50cce 0x14862f685f317ad) (w 0x27ac693857b1055 0x15ee28985a10636 0x2be29185ab015d 0x1ca46d9857b0d1d)) (q (w 0x242c3b380ff0a42 0x148e116871b0d42 0x6a429187a10595 0x1484057882b0b32) (w 0x8b441387290a26 0x168435080c50e36 0xbd4333876707c6 0x2be2e080ff1216)))) (q (q (q (w 0x1eaa02bc05713d5 0x1d9c38d822d059e 0x3fe48582f50cce 0x1b3436f86fb04b9) (w 0x1c6c11681eb0d6e 0x199c06a876707c6 0xbd412c890b05ea 0x1d9c24e85771266)) (q (w 0x129212ec22d1216 0x1ca412e80551692 0x199c06a876707c6 0x8b417a82591216) (w 0x7ac35b425d9266 0x199c3b383e30dbe 0x16a165c90b05ea 0x97401c82cb012e))) (q (q (w 0x242c33380d513ee 0x24cc11682f504b2 0x345d584648073 0x25e0318cd280b7) (w 0xf8c25780ff0d91 0x1d9c0e882f50cce 0x1a07fc0391216 0x1ca437d843d0876)) (q (w 0x242c4c68531035a 0x15a12cc1d10e36 0xfc05b802901e6 0x1c6c116898d035a) (w 0x1b3437d86b70dce 0x74417a866707c6 0xa601c890b0ece 0xa201fca850aa1))))) (q (q (q (q (w 0xa7441740578922 0x256c0908056816f 0x199c01c871b13d6 0x1caa02bc90b05ea) (w 0xc8407f80290002 0x14c4373872900ae 0x74438d822d0d6e 0xbd433383e30072)) (q (w 0x2092014c90b0ece 0x4843db86e504b2 0xa3c1508a5f0636 0x34451e82cd1376) (w 0x1c6c499822d0052 0x199c25587670072 0x2dc48582f5053a 0x2f0a014c0af1066))) (q (q (w 0x31cc4934039879a 0x2ae425d4057804e 0x2de29583cd00c2 0x128a068c00f08bd) (w 0x1c1c10a40f389c2 0x135c269884481ff 0x7461b38460835b 0x366212cc08919c5)) (q (w 0x334a12ecae306ce 0xb2e0338c11029a 0xb36608814900c5 0x2c9c61942cb8596) (w 0x154a17ac171059f 0x329c5cd43e383b2 0x283c2fc806a8877 0xd52035c6a11b22)))) (q (q (q (w 0x10b401943558c92 0x10f66378780885b 0xb4017844d1b45 0x2e4c614826a8923) (w 0x5d466e82a519b2 0x83436044a58476 0x243a26bcda5067e 0x14862ad897d03fe)) (q (w 0x358c11d8acf0151 0xb2c00a82b1022e 0x2b8a054c0671806 0xaac4bc452386fa) (w 0x15ee2718abc8a63 0xe142b188831125 0x33940448a508b57 0x1394449892917d2))) (q (q (w 0x3ac59c83108b83 0x130c5cd8b0b08b6 0x742075c69b1afe 0x7466b1864d00ce) (w 0x289416881cb15d9 0xf401d86fb0e52 0x3e420580770056 0x299418e8ab516a2)) (q (w 0xae38d8233112a 0x25ea01dc95308f9 0x36aa01ec5630a4a 0x20aa0e5c59f082e) (w 0x33fc14242d197b6 0x17666dc836c8817 0x2d9a2edcc73140d 0xcde2f68c25066e)))))) (q (q (q (q (q (w 0xa122ecc5d908b5 0x3632302c2891a2a 0xfa42a245fb8bf6 0x2f6c433460f9796) (w 0x18960f18bc48c2f 0x19163f584390fd9 0x2db214cc4450531 0x52c0a682a700f6)) (q (w 0x704458464795c6 0x128420685088cab 0x1502206c44509ba 0x366c43345418456) (w 0x1a2e04e84608cfb 0x184a346c8651261 0xd5c33e4693978e 0x155e44485568cfb))) (q (q (w 0x12234fc52d0b39 0x31140194049821a 0x2ac235bc97119c2 0x1b4e03186c182de) (w 0x18c221817b06a9 0xb3632682cc86ab 0x2f4236fc5271445 0x1b9603382b11916)) (q (w 0x1b9e3d68cbb0031 0x19ae33589471131 0x9b613688e500c5 0x250a374cc2908bd) (w 0x9c237dc32f0f7e 0x8ec59f42718562 0x8fe11f8d128563 0x119227ac4f518b9)))) (q (q (q (w 0x2c9419f47038f72 0x8f40e08c268e13 0x91612286048e17 0x1816384860319fd) (w 0x1b622acca630ab1 0xb2c3ca46d9962a 0x1c5e6b386748e13 0xa5c2d289ad1595)) (q (w 0xa5e14b88ac8e37 0x29e08b8079014d 0x1b1a393c35b1785 0x211c373472b9476) (w 0x1b6450346e795a2 0x177444746d99632 0x1d3652487948e73 0x280449985b7080d))) (q (q (w 0x504115829104a6 0x17cc2908cde84a7 0xaac52544078ab6 0xdac21383b88f07) (w 0x68c0ed81a4884f 0x5b403d8db483b7 0x9c1da836703b6 0x109e00a82ab084e)) (q (w 0x10aa3d0c14111f5 0x22ec29c442b8706 0x117a3d5c1390ca6 0xa7c3d047ad8c92) (w 0x1e8624387c0853f 0x1ece3e18baf1092 0x14cc10d816f0f25 0x1efc0d0821a8f7f))))) (q (q (q (q (w 0xeb43298789125e 0xeda1d5c35d0756 0x12840508d310172 0x113426e841b081a) (w 0x114c5e18c3905b6 0x17c261865f0ca2 0x143410e838c85b7 0x1efc3b7813715c6)) (q (w 0x24bc4798d071316 0x303432987890f0e 0x78c0ec83ab05b6 0x172c585805f03be) (w 0x16845cd8a1f0f66 0x115c1ae89d90d4e 0x36aa10ec36707ea 0x23f408884291962))) (q (q (w 0x1c9426785d10a12 0xcec047877b14f2 0x23cc3878b75093e 0x14b431586530f0e) (w 0x1944a880db01c2 0xd9c10e88990ee6 0x23e5cd84c308ae 0x121c44c80650f6d)) (q (w 0x367c268893081c3 0x121c3e187bd0f92 0x5ec18d87b8843b 0x2f341a28a6885b7) (w 0x6b4268838d10aa 0x24bc3b588f30262 0x20b432987890f0e 0xaac51b41ad872a)))) (q (q (q (w 0x100c40789a102da 0x1f8439480150456 0x145c3298b4b0f12 0x19c0d6886b0ff2) (w 0x18c0708a1f043a 0x116c3248437193a 0x2764353808f0fb6 0x23e5cd84c30b42)) (q (w 0x3864358baf10e1 0x20f20d6c4c30ced 0x341c241883b175e 0x210c5c4883c843b) (w 0x35e441b88351076 0x23cc10e835d0fb6 0x194c3c48787125e 0x1f140328af30b8a))) (q (q (w 0x19445cd81ad011e 0x235453d408f8986 0x2841888a5d0662 0x40c073802700ce) (w 0x116c2238cdb0a0e 0xfc4283810307ea 0x39c0f28027152a 0xa62081c66d0986)) (q (w 0x2bcc05e8b010072 0x254a01cc445097a 0x80c0bf41ad81ba 0x8761e7859a82ff) (w 0x193a14cc10f1275 0xc8c3ed833b97a6 0xd8c29b4323888a 0xe360b68654868b))))))) (q (q (q (q (q (q (w 0xe6407a83ef1021 0x259c3f3801d1066 0x1a945ec856b04ae 0x1cc54e40f59062) (w 0x32442ef85dd00ea 0x23cc387877d0d06 0x204424f89f70e0a 0x20ac563830b05de)) (q (w 0x50421c84d10ebe 0x1f443f388250456 0xa3c40288270ffa 0x2a5c4168b470cb6) (w 0x1a941cc89670026 0x4e351801d1066 0x133c03689dd0d05 0x74419847908fa))) (q (q (w 0x20c407a801280e7 0xbcc1f684108027 0x3d65fb8baa80eb 0x95e1ab89c71ae1) (w 0x1722179ca310f81 0x60c0c28b330416 0x61635489088307 0x2ae08b807f0155)) (q (w 0x82e01984e31a09 0xba2185c1bf14d9 0x186a1d5cd291a8a 0x100e294852700ba) (w 0xeba1c7cd1b071d 0x1f6c56e844503fa 0x325c50b43af8966 0xbb4175832d03ba)))) (q (q (q (w 0x291c0dc846115f2 0x13042628c7317aa 0x1aa455489f30bb2 0xebe1218a61075e) (w 0x20cc32f88e31779 0x294c2a2440d803a 0x79a208c1c1145e 0xbec501441b803a)) (q (w 0x106c30a851504a6 0x1ff420687d10522 0x94e00e88331052 0x1ab41de81c70d89) (w 0x20ac02a88cf1a22 0x3c41d788270132 0x25844088c3b01ee 0x164412836f06e2))) (q (q (w 0x14f42f281930efe 0x1c344a483730a3e 0x237c3b486e30d7e 0x1d8c3a9875b0eba) (w 0x9cc00e8833049a 0x196c14781410a2a 0x208c3e88aab0022 0x156354865918f2)) (q (w 0x1d840c983730c65 0xa7418f83210de2 0x12742db83af1022 0x185400e8833049a) (w 0x196c14781410a2a 0x208c3e88aab0022 0x166354865918f2 0x1cec41583af1a19))))) (q (q (q (q (w 0x93402c80550bc2 0x50463c801d1066 0x196c14786590fa2 0x110c3bb40558d52) (w 0x208c555805500b3 0x256a02ac6a918f2 0x1c643be815d0162 0x1c140c883730bca)) (q (w 0x8b43bf86f10ec2 0xebc4138811053a 0x74419824d0936 0x50428a8aa918f2) (w 0x266354865b051e 0x265426789e91049 0x23cc46f86831292 0x20ac16885e10ea6))) (q (q (w 0x4402a80590132 0x2aac3e888230282 0x20a4354865918f2 0x2ef4129801d1066) (w 0x4632f801d1066 0x1563b087a5056d 0x339202ccbe506c9 0x283c5dc40998a62)) (q (w 0x8ec45540b191d2 0x23b427e86e881e3 0x3de221837913b6 0x12f401c866d00c1) (w 0x1861fd864e8073 0x117a0c8c255104d 0x358c3cd41c79a06 0xe45e1850e84a7)))) (q (q (q (w 0x29a01cc4cd097a 0xaec0b7803300be 0x34212ac0150342 0xdac5b740d180c6) (w 0xade031845b08be 0x18e2168c10d1511 0x106460f42fb8bd6 0xc7e2ce8599164a)) (q (w 0x712141c2831725 0x25aa1b2c2e91a8a 0x1a6441043718492 0x1a443048db286e7) (w 0x1a6c6268331008e 0xcc60d682e4808f 0x47e08f823504e9 0x8d628a85e318a1))) (q (q (w 0x99c1d7c06308bd 0x244c06843bd8292 0x139c180440d80c6 0xc064ed88ed140e) (w 0x106e0e788c70961 0x2d42223cb59064d 0x6b417644bd8456 0x139e121844d035b)) (q (w 0x143e31b84ff0c71 0x17a28fc21f0b42 0x3004068453d813e 0x287c188456b80c6) (w 0x10cc35084068bcb 0x18c60082b6880f 0x119404f836c856f 0x2af2304c02300ca)))))) (q (q (q (q (q (w 0x174431840998132 0x18ce06e8bc08c37 0x18de51784050212 0x194644c866d1951) (w 0x195622d835d185d 0x8cc015800100ed 0x14b460540019236 0x368c20c844c8057)) (q (w 0x1de45f859d0b32 0xada29ec53d1689 0x8ac5504659942a 0x20ac27986c28d23) (w 0x16b412189f31156 0x1a6635a8a4c89e7 0x28bc3158cb909bd 0x18c34c882b1b76))) (q (q (w 0x134439d82ef09e6 0x20b400d88250b5a 0x440a08939154a 0xa3c15687e70fa2) (w 0x209c419865b126a 0x2d8c1b842ad8cbe 0x93434c882b1b76 0x2cfa34cc17b0fa2)) (q (w 0x1f9c136839715ca 0x1924031817b0d32 0x90c41284d109e6 0x9b650e85ad1066) (w 0x9b400d824718a9 0x1aa44168aa3143a 0x91e4198827055a 0x9b649c83790035)))) (q (q (q (w 0x14202aca8100a9 0x2f1c23842ad85aa 0x2984581808686f3 0xdc21cbc4430486) (w 0x277c41543718a5a 0x55c0108af288e3 0x4a0abc37116e6 0x36843734247848e)) (q (w 0x13ee03184fa89e7 0x6b609781ad1469 0x1042123c01d048d 0x37418944118632) (w 0x90c19143138042 0x15940f74323848e 0x91c40283230cba 0x2d0c22c83b483df))) (q (q (w 0xcac13e803300a2 0x14bc444855f139e 0x32f4121864f0182 0x111430680210ace) (w 0x7bc15482af048e 0xc8c6098adc8647 0xaa4157860d0042 0x2d0a191c24703de)) (q (w 0x2be456e43b58966 0x3041958033076a 0x7bc1548247055e 0x22241a88460876b) (w 0xfcc5c5828d0266 0xabc15483b504c2 0x1114327832303de 0xc8e12388050486))))) (q (q (q (q (w 0xc8c4e784bb046d 0xaa415783b504c2 0x91c121880503de 0x7bc25981fc83df) (w 0x6143fb41ef848e 0x35a427d85250022 0x7bc25984a7079a 0x2c0c01c8831018a)) (q (w 0xf1c5f84039888a 0xe410285f1178e 0x7bc06280c10682 0xfa41f384628073) (w 0x7f62ca85f1178e 0x2f1a11bc8bd16c9 0x91e2f8859b18f6 0x91c0dc82d31731))) (q (q (w 0x14408581fd046e 0x7bc5818beb1a06 0x20c20fec23d14c2 0xf942844247996a) (w 0x242c123860f1796 0xccc419867f0f4a 0x174446582370202 0xbbc5e38305092e)) (q (w 0x1924031870b0c56 0x3a418d81ef03fa 0x2ca42a341fd8072 0x1fdc0c28c7909f6) (w 0x91e41880630022 0x18c6b4852503fa 0x1a5c26642af83de 0xfbc00e82ae85a7)))) (q (q (q (w 0x10e42688662855f 0x24e441688250b5a 0x2dea191c3bb0022 0x1fac32284d1092a) (w 0x12ac1dd88270646 0xf2469788331b32 0x7f401c831b069a 0xed641882af14c2)) (q (w 0x116c1b3836919a9 0xccc41989170956 0x16e40178101021e 0x16742e882370b42) (w 0x7bc41883b50b3e 0xb7429580630636 0xed61f782af14c2 0x80427e809d0cb5))) (q (q (w 0x1e8c23089e108fa 0x167c1a683531632 0xb741da833d046e 0x18c1578a610a56) (w 0x183a04ec1fd03de 0x32e2100c1c10882 0x742f78dab0b72 0x704296800d03de)) (q (w 0x22a40fe83190072 0x14220fec09d0c56 0xf9446580330202 0x2f2c0158d271b62) (w 0x18ac10081fd0a8a 0x274581852d0382 0xb4c65c40398072 0x36ac0e585ef1192)))))))) (q (q (q (q (q (q (q (w 0x11dc08381ef046e 0x298429684df0046 0xb84581844505be 0xfa4231409d8072) (w 0x91a0e5c3cf174e 0x31ec01381e304de 0xb5469781cb0b36 0x41c11b8c270a4a)) (q (w 0x18c44480430176 0xb8416f8a61013a 0x17ba0e5c1ef0072 0x72e0f781cb003a) (w 0x226426585ef0439 0x8dc3d681cb05a6 0x22240218c270176 0xb840838a61013a))) (q (q (w 0xe60f7803905be 0x1494522801d048d 0x17240f7864b0a56 0x27601c80270366) (w 0x30846a0878d08c1 0x18c013809d1ad2 0xeba04ec0390b92 0x272083c0390b92)) (q (w 0x27601c8107175a 0x72e1fb83e90b35 0x30aa04ec107013a 0x329c325852b0086) (w 0x17244ab8599178e 0x20cc19187e6820f 0x742cf843d11ce 0x20c4325823d12a6)))) (q (q (q (w 0x226452382e505d2 0x72c013810703ca 0x209c01c84ab175a 0x33042cf4107813a) (w 0x1724031864b1786 0xbb2083c1070072 0x41c0e5ca610086 0x27601c85c9013a)) (q (w 0x41e530888905d9 0x41c3258c4f1785 0x27601c85c9013a 0x2984083c0430f59) (w 0x369c01c85c9184e 0x6e405d8043004e 0xe42e4806314c2 0x6e463941fd813a))) (q (q (w 0xfbc529421d813a 0x34422d82b717aa 0x309c0fe82e7043a 0x2740dc806314c2) (w 0x6120fec0390b92 0x8de3258a8300ca 0x1c9c34a838903cd 0x20c411b878d14fa)) (q (w 0xe42e4806303de 0x7f45e1823d0c96 0x8de1f7809d0b1a 0xe42e481b9012d) (w 0x3b204bc237013a 0x2b0463981850226 0xd9c1b4802707de 0x192c0dc81ef06b6))))) (q (q (q (q (w 0xb8c16b8bc3047a 0x25c019858d03fa 0x116a04bc09d037e 0xe42e48063043a) (w 0x7f45e180970696 0xf143d18026812f 0x18c04b8597110a 0x192c01c85c90372)) (q (w 0x25e04e81fd1786 0x2760108bad0aa5 0x6a089c3670035 0x291c089872706fa) (w 0x309c6b482e9013a 0x161c2c58589163a 0x110c58180970072 0x22841a9803a8227))) (q (q (w 0xba43258bc31572 0x91a01dc1b905ca 0x298407280bf117a 0x2c0c04b81ef05b2) (w 0x44c01d83090606 0x27020c2c0390886 0x11f423c82b30d16 0x2f0c55c81c306a6)) (q (w 0x7bc0c289cf0c96 0xe422181130076 0x2f0c1a68ab88077 0x281c0e581858c96) (w 0xe40dc803b08b6 0xee08984431606 0x298429583c5029d 0x31cc58c414f8086)))) (q (q (q (w 0x72e01d802706d2 0x7f65e185911ad1 0x9c6b7814f0396 0x2c0c04b80390076) (w 0x29201dc1130886 0x8c1b3834b1246 0x44e22187a30042 0xec08980bb03f9)) (q (w 0xe40f784431606 0x104c284403b812e 0x331441240bb883e 0xd9c3ea411384f2) (w 0xec30880650f46 0x53e01c809703fa 0x36843e882911345 0x7bc3fe87e70022))) (q (q (w 0x2444009823d0452 0x209c00e883309a2 0x2dc10ec8250397 0x298401d80970ba2) (w 0x8f405bc05317ee 0x25c0fe814f14c2 0x61401342378072 0x53c11b846106d2)) (q (w 0xe404b81fd14c2 0xda44fc8026829f 0xba40f2844108b6 0xe40fe814f0b16) (w 0xe404e414f812e 0x2a8a04ec14f05c6 0x3040f980330c02 0x7441988250396)))))) (q (q (q (q (q (w 0x20c401d80970ba2 0x291c22f805317ee 0x298411e809d1132 0x11643ed821c813b) (w 0x25c2e8805317ee 0x2745d6823d0076 0xe40a78a6105c6 0x20cc28189c88183)) (q (w 0x20c4255801d15ba 0x2745d688990182 0x25c2e880390b42 0x53c53082e30076) (w 0x8f405b84608077 0x14ac01d859d069a 0x2760a78a6105c6 0xd3404e8bad15ed))) (q (q (w 0x14ac171803b0b3a 0xee0a7803914c2 0x53c01d81071ad1 0x6cc123409d9606) (w 0x22f404e83ef18e6 0x35a402180bf0a4a 0x7bc581814f0076 0x104201dc0970072)) (q (w 0x25e2028a2f01ba 0x2f1c1f883e51795 0x18dc1f78509012e 0x3745e080fd0402) (w 0x18c2028445145e 0x2d7401cc0390076 0xd94012836c8077 0xcc1a0816f032e)))) (q (q (q (w 0x158401c81ef1a32 0xeaa04bc939003a 0x25e2b080970062 0x11cc089807118b5) (w 0x348468c836f02b2 0x3472038c02f005a 0x25c1a58a590176 0x10e4268807118c2)) (q (w 0x117c22d8af9104a 0x368414985610ffa 0x1e9c3a28713104e 0x19941778d710956) (w 0x242c1f78831093a 0xd5c01d850d0f4a 0x7441980391272 0x6ec68c407183de))) (q (q (w 0x1934031846f02de 0x1994177856100e2 0x242c1f78831093a 0xd5c01d850d0f4a) (w 0x7441980391272 0x16043f8407183de 0xbac18d81a90d22 0x1eb457c8c2b104a)) (q (w 0xbbc03885130c96 0x12746b886650956 0xfbc4188da10ffa 0x1e943b5890b104e) (w 0x24e41ab803b0a1a 0x7bc00e88330072 0x1c649c801a8077 0x158401d865701ee))))) (q (q (q (q (w 0x1c4412403b977e 0x14ec26784d10b5e 0xbfa038c01d1066 0x12bc3e8882d1622) (w 0xb0c12b8665095a 0xec1ab8831049a 0x1ea43bc87a51216 0x7441980710262)) (q (w 0x64401c80e91272 0x3a411e8831093a 0x13469040718072 0x171c26e85270696) (w 0x1f6c1e18b690aae 0x7401c84450966 0x1f42026c93907de 0x1e9c3ab87e708e2))) (q (q (w 0x1c401d850d105a 0x20cc01c893906ae 0x9b4026c04d003a 0x1d2c03e82b8812f) (w 0x192402689390036 0x25c0f7803b00e2 0x740f380128077 0xec414404d8076)) (q (w 0x1c402a882a80e3 0x1a74419803b0f26 0x1341cc8831093a 0x4ac0ea404d8072) (w 0x1c624287b680ab 0x2ef43548c790bb1 0x12cc3ed864f06a2 0x74419803b088a)))) (q (q (q (w 0x4c3f3823d0cbe 0x209c2688c8e80fb 0x1ff43e8816100fa 0x7441981ef0072) (w 0xec414804d104a 0xec47c8bbc8073 0x1f9c32f801d1066 0x15945de404d8026)) (q (w 0xe438482b50cba 0x197c3f3823d009a 0x7bc00e80131066 0x4400940398076) (w 0x1b6201cc0390076 0x110c22f8b1909e2 0x58437a82968077 0x8cc3db87d10a2a))) (q (q (w 0xdbc41480391022 0x13046998795014a 0x240c01d890b0956 0x20cc1398233063a) (w 0xe44088013003a 0x238c63c89390886 0x1fda01dc6a90cb6 0x4c32f801d0022)) (q (w 0x7401c8080809b 0x20cc4d98bbc80fb 0x2eec009865f003a 0x133c5f0408180fa) (w 0x33e453a84ab104e 0x1c4c48587a71466 0x1c6c2d2882b0e22 0x20943e887b70136))))))) (q (q (q (q (q (w 0x1ff424f882d0102 0x7441982a9056a 0x1f401c88110026 0x2063a58bbc80fb) (w 0x197c00e883300fa 0xa3c040407d8026 0x197c00e883300fa 0x1d34038407d8026)) (q (w 0x20944118aa31ab6 0x4c01c88110036 0x1c603e801d1066 0x1c4c14e88af0f61) (w 0x209c5bd87a70f4a 0x126c079803c80fb 0x2b74259814315f2 0xa3c03e8da1088a))) (q (q (w 0x36843fe849f10fa 0x204402684f316be 0x7441980130072 0x2efc5de403d80e2) (w 0x744198071007a 0x1c8201ec0130cbe 0x745df891d0036 0x1ca03ec0130cbe)) (q (w 0x6c1c283fd0ba2 0xa3c32b8c9d104a 0x15843fe849f10fa 0x7402684f316be) (w 0x1c401e807d0072 0x24e400887e68037 0x2092008c01b0026 0x8cc13b8ab50f5e)))) (q (q (q (w 0x4e01c88110ffa 0x29d4267884d0a05 0xec00987130f4e 0x36dc15a87fd093e) (w 0x195c32d828f0022 0x6c49c86a911c6 0xe4408801d1066 0x4e32584028023)) (q (w 0x21a41be804911cd 0x314413401b9ac6 0xe62a1883c803b 0xee00886ab00e9) (w 0x90c099895f0519 0x446d482c0807b 0xa346808203089a 0x2fc019832b050e))) (q (q (w 0x27cc121803d00a2 0x121c3db403d8886 0x136008882f0093 0x5340e48087057d) (w 0x9ac1378351025a 0x1c6008844308c2 0x1ce26781951065 0x1d60df832b01b1)) (q (w 0x1a5203ec0b30ff1 0xa3c31840819b66 0x17444398287051a 0xd745fd40978022) (w 0xb9431982ec8137 0x254a052cccf013b 0x2de29f81c50042 0x3061978a2100c5))))) (w 0x274176806b1189 0x3140608181025e 0x276121832f051a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(3,222655534088210),(4,981886984288174235),(5,981891931754954907),(7,106664775925909),(8,249),(9,8523418180336443785369),(13,7933005275287914963096),(14,2089050),(15,9298240003517442941000),(20,229256563482677),(21,1071986469458370723),(26,13020446739),(28,1080992566852034632),(29,628949711139036958549752348821),(30,532376483730602645954260811924),(31,589329584920792353124570816670),(32,231459412705401),(33,106663500800149),(34,210568691777657),(35,9408979020251743609015),(36,10201538647),(37,116011497177239),(38,1245271),(39,8634112161074939969691),(40,63475763668198435427893396),(42,128654538793125),(43,115462211207324),(44,14094348403043669631070),(45,1067474071388971156),(46,873797844385079445),(47,106663500783765),(48,1040446974791663765),(49,1728674),(53,17114734779),(56,562089764535157952237834264724),(57,9371999958216060379192),(58,72846562340409222574235817),(59,628944875251318074295981588650),(60,873787398823288983),(61,873798943896707223),(62,628927946267980313080443060244),(64,140203706007726),(66,968380583385489559),(67,968380584794800279),(69,76472491136442876606988440),(70,963859941059395735),(71,9335016374981383626808),(72,1765473183786131486),(73,963870386755453079),(75,623994020128140637250387935335),(76,999917327058542745),(77,229261395722338),(78,631420149981359668858014990486),(79,9335110968168832000153),(82,65893467774016297914097815),(83,7158066371160383324296),(84,963880833323966617),(85,828762947421675656),(86,4888650045274046785122026651254952),(87,1878141240735129653),(88,1153061708514386107),(89,4464382312605236477972),(90,57491017589530227767376192838092308498),(91,4746623646542495620718368650444951),(92,136355080093915),(93,131406405165216),(95,873801142920011931),(98,2089179),(99,8744752085973725454484),(100,1040442027123564713),(102,1148547663124029642),(104,120959299657890),(105,762594035856640981818644127768),(112,76775645036595923336593464),(114,1058472920119525563),(117,140204712804505),(118,8117414157133615939737),(120,1058472920119435445),(122,71636234397104355530702997),(124,115463853326510728799469599),(127,115463631965613179963539496),(129,77078356120404679842046101),(143,107605835413450544845873187),(146,8892389092256921264297),(147,139104395952316),(152,1720507014755377246),(158,16980304020),(162,22971509232241996432949276),(169,109958075703367),(171,626468692387714443092813988003),(178,124258908389557),(181,14362288201),(188,8523323606392395554974),(191,100067035119783),(193,8671005645374336860327),(195,574473698252265855907775398024),(197,229253677752355),(199,810733705035440277),(204,77077359856596066097152150),(205,4686017992405652463672),(213,2576101250941131395784070798860322),(214,65893467774016297712771223),(216,42207857236282024643353559409980899491),(225,1058467421688979645),(227,1058466872805572789),(232,110513066762393),(233,574472489105044779997573963912),(237,8560118007651766681736),(245,208915598319661),(246,115463336817676664395079716),(248,1085496716369977517),(250,855785096552456355),(251,136355146301539),(252,68623971425746554798507030023783464990),(253,100066833408057),(261,9445701354020062609560),(264,6715299456501339185220),(269,13135135721761327120452),(274,131954080358574),(275,918837140468826260),(282,8458710699116307488826641302667292),(284,119988027662287466500734994),(287,127007687352483),(288,614076899398386931573699428514),(290,7896035226495579611288),(293,1148518522038804630),(296,14020088505349865627685),(297,1058470170266607778),(298,4706091018612433559108895506727065),(300,8818602140153620652183),(302,120959769436339),(304,76169337240741745947508885),(312,6936791018366443921556),(317,1603410118593830980),(319,69822882502625414641688712),(321,574474002033287802400930152599),(332,122609372487847),(333,122608030015637),(335,544964695325745172),(337,92369178271801),(342,4259786395235275114704986659012756),(344,103366375415961),(349,574474001110883039772300050585),(355,15385413319322950934635),(356,13909417057456738754619),(357,99517749076121),(358,116010624819353),(359,968374536876867742),(360,120960239001751),(365,69822218392806166673662015),(376,7932955736791659724953),(377,115461049534040551516258328),(378,7932924203346857050270),(379,1711436585461309485),(381,72846488553457669969150128),(383,2804179850670448672796),(384,8523386672182824714392),(389,8670811985642087727167),(393,631420149095897933972839309467),(394,3187019),(399,628946084214071732561583095975),(402,104576178997238185388007450),(403,418884248469479468),(404,9445818463005819003055),(408,65893467774016297914032279),(411,1153061708514549943),(413,1067468573831110834),(417,1085496718383702214),(418,107606351877256310094839844),(420,963872586918969395),(426,1044962121304572087),(432,125735074465997156151812199),(440,1058448727910678691),(441,140204713058487),(444,1067465274423705781),(454,71031291808899631072706723),(455,70126220951341723100446919),(456,77379738957519255370219672),(457,70126184003808730751205512),(459,1058464122482909335),(461,486442641329258546),(462,1148547113099509926),(464,8191345271159337296032),(467,131405465510039),(468,72846488535426225875116201),(472,1044962121103253699),(478,990895834018422949),(479,77077581330124838243049641),(489,4746643462046453600449845951758531),(492,8892402629444485013660),(493,77380587588830132409155764),(494,71939757254711858424995998),(495,418884248804884508),(497,1067474072060125339),(509,127008828203157),(511,13577312606038266601520),(512,11476992165),(515,1148550411634417832),(516,8191322742713088147605),(517,9408767320282461782182),(518,120960037855394),(519,995410979793158292),(525,107598013926424691083616284),(528,8781690621113876734121),(529,1040456320841851048),(531,70125335395019149645414553),(533,8892375605649040023688),(534,132505178325150),(536,1153054009516589208),(538,7158183478496469598370),(541,140204712755387),(543,218259165700130),(547,7708197100477969314568060476424233),(548,968378385771700377),(550,7600905337914900496554),(551,140203236450487),(552,14698569890),(553,846779545894019226),(558,17181958359),(567,5152306513329557561975853075021994),(570,122609707712663),(575,140203705950367),(582,14765670469),(584,9371792768990681841823),(587,71939757254701411655188634),(590,15704498285),(591,139650460467263),(594,8560329685081529950377),(596,71032767597970072614117540),(600,418884248469340188),(606,115463853326510728799494191),(607,1697910941091848245),(612,16980517051),(614,140754468823227),(619,5152313940969350606445128260706462),(627,65894058083342404176658583),(634,140202162643145),(635,7010573492159891054649),(640,209464213725252),(647,8892402629997261217968),(655,72846562326918214364504173),(656,77380661380308376802107567),(657,968384434159411379),(664,968374536541331609),(670,76473229051234672021020758),(671,70729171052474814881349786),(672,819747494715351077),(675,945863686907773081),(678,1153061709319880887),(682,72846340961476385917362334),(684,1058461373301145749),(693,120959769419938),(696,995364245246672952),(697,1860040527677186101),(700,933445177037821636662268747858),(701,968389382498607257),(702,117661167190137),(703,572019282264277054),(705,896339318498755681022972084266),(706,2878034374362090684444),(711,614073272288864169763793993876),(713,4612231004014105788445),(725,1040453574143320233),(729,1711436585461260333),(736,1148544913002537143),(738,139104396091548),(740,1071985916682657955),(745,1144042955796766823),(746,1044962122311393471),(747,14093884491596093415511),(748,77380144776887175350861976),(749,14429814932),(753,14094924830806597451855),(754,72544293987514917947080876),(755,945824577541351404649922805790),(759,139651869827254),(760,846779546430947482),(763,1085495618200895648),(765,1148550410560585903),(770,594283460845710153618396995758),(772,76473229051241820524355737),(773,1144046262788374758),(777,846779546229661850),(779,13135198801840038674468),(781,1076452128283484216),(784,1324112719359836199),(785,1085498917473976479),(786,8744675526429528965293),(789,1058449279075770522),(790,8338770589565932830883),(791,138554169589859),(803,69520392788800026073931929),(808,77682819030223539972513956),(810,1603402427716698215),(812,139101711204514),(821,9482765994900334461081),(824,824256599485063327),(825,1153061706232447158),(826,139104396083388),(830,1080992561953177711),(834,860287595661549730),(836,118210654806169),(837,945863686303719575),(838,72544183289001987957047352),(841,7527113854721564467354),(847,1062978718233084067),(854,213859441066002),(855,563016481458847800),(856,26374594578),(857,140754468577483),(859,72846340961487382174425246),(860,544994935116857380),(861,572015983461122086),(862,3481897),(864,8560329699376321863843),(866,213310356422684),(867,2804125800877313556508),(868,217708402933788),(869,563009331613106212),(870,222656205258780),(871,233103042428978),(872,213860246470686),(873,8560329699377060315305),(874,217708537167902),(875,1153061708111732919),(877,1085496718383702182),(878,4685936915517463314482),(879,8523341629039725543619),(880,1040449724778659998),(882,120958427144345),(886,3252519),(889,120960709140681),(891,11363446581224343371796),(892,140754468872402),(893,631414104503711368321770504344),(897,66498152058266045214146713),(899,1720444884227596335),(903,3383607),(906,1711436583984865309),(907,1139543211305828533),(910,3416411),(911,210015244394575),(912,9372081028507381710934),(913,122059549647008),(914,1720477324451766382),(916,229254751731762),(917,6287735160944980050885271418634268),(918,1153042464845824152),(919,3252549),(920,9445800439811014885528),(921,229256563843149),(922,563012082405703748),(923,3219787),(924,14462819373070820950046),(927,881445951957044213214049804316),(928,3383639),(931,1603340847884378153),(932,1071985919098699949),(935,6789217068525479542932),(936,131956831412335),(938,1071983718196240547),(939,3449189),(940,3481957),(945,1603340847884443689),(946,1724939137335443526),(947,1711436585125765173),(949,3416427),(950,3481963),(953,14094344349),(956,3481969),(958,227055728476210),(960,76171182144862937689981130),(961,7416415369282519769236),(962,5111756551216446610158013136617644),(965,8781690634857973596329),(968,77380661380303428932550838),(969,15705358435),(972,138552223965370),(973,1058470169394167970),(976,1053925883809448023),(981,743160466217926712),(982,15235514516),(985,72544183216958137814253624),(988,7010587004609114611861),(989,881485247728355371951600754724),(993,1080981568514629744),(1002,14362935448),(1007,574473699359187614264108327065),(1017,1153061708514123951),(1018,8855491066420986871864),(1019,9372081028507381432372),(1025,8523413693780588830883),(1028,1080992565644075062),(1038,1148547112495407279),(1055,8634112153374935605300),(1074,1080992568865448047),(1082,828761849185181853),(1084,67405510600343111440179366),(1085,9408897950511454011578),(1086,102266796671027),(1088,968389381894627481),(1091,544989436484976690),(1092,986394983572717723),(1093,195728975388708),(1094,4612194979067525218354),(1095,215509513912350),(1096,544968543952085028),(1097,1040453574143393993),(1098,1720444884026351671),(1099,1630372891680661578),(1100,139104127639708),(1101,195724143591522),(1102,3088695),(1103,9408807866973967204505),(1106,216059135492124),(1109,129208120131762),(1110,93695551328666912121307177),(1114,1148548761293119647),(1115,3481959),(1118,140203773485214),(1119,71335294344894647226482863),(1120,8228238766452373651607),(1121,7010605019008228155546),(1122,9408920470160737034395),(1123,195719647174733),(1125,16040845503),(1126,563010433741979690),(1127,1630371791967707210),(1128,1630397080936497259),(1129,1071985917487964323),(1132,14899929238),(1134,195720318345252),(1136,8892393622247847714991),(1139,14430027926),(1140,1153061708514386127),(1141,4685954936513512489010),(1142,127008023060630),(1143,195719982514212),(1144,544996034964029478),(1145,3383679),(1146,3137913),(1147,16980263108),(1152,17114521750),(1157,3416445),(1158,8523395679382683541654),(1159,1153061708514517182),(1162,113812272791734),(1164,1603350194404778020),(1167,563016481123041336),(1168,25703686200),(1170,3449209),(1171,120960373596361),(1172,1040453574143320214),(1175,3416421),(1176,572023680512278584),(1177,3416373),(1181,113262516822174),(1183,103916332425365),(1184,1153061707843297487),(1185,1148521271623344282),(1186,8892402627248079167657),(1189,1612358493171146822),(1190,7932955736791659724959),(1191,1917027),(1193,119857237680279),(1194,1035941177416278213),(1200,2877975834164675854366),(1204,4686036004055584063548),(1206,8781708652557031366857),(1207,27918278712),(1210,100617461989529),(1211,118211393167510),(1214,77380144830941916288123055),(1215,130307833176236),(1216,1085495069048692899),(1220,229256563875893),(1222,208915598762044),(1223,9372081028507381202968),(1224,1035945572240924774),(1225,1035896640953155644),(1229,195720250826797),(1230,1720444884228071518),(1231,886442146041631742347021443170),(1234,1612349146650828835),(1235,139104395968713),(1237,3137895),(1242,71335294173754012357468323),(1243,14094393464882962882622),(1244,1603396925997727780),(1247,1612350796187099206),(1249,563016480049299512),(1250,563016481123303480),(1253,8818115693111492984892),(1254,828761847977156744),(1257,209464347910182),(1258,100065961246871),(1259,55617340003330373889319048),(1261,127008492937417),(1264,14899929286),(1266,8744603470484557111450),(1267,8781695141208057520291),(1270,1657393389933281360),(1271,1040456321110311093),(1272,124258908299445),(1273,124258908332215),(1274,1153061708111864030),(1277,1139543212782231701),(1278,495455339551440964),(1279,128656686538949),(1283,14765711508),(1284,38387453497865138430500917),(1285,140754603065559),(1286,77380661380295731948413097),(1288,1144036913717919918),(1289,112712626946228),(1290,16980353196),(1292,4685968447310783823923),(1295,131957302050973),(1296,1040435979809480854),(1299,8523251547150365376681),(1300,13135541006139197554724),(1301,9372026984762365821119),(1302,999920077515235481),(1304,1720444883825385566),(1305,208923316428892),(1307,72542338389438828110987400),(1308,76171071230182724486897828),(1311,11437481256048577101871),(1312,1153054010657808556),(1315,132507057873052),(1319,963880283903303738),(1323,963872585040207930),(1324,1071984270166769859),(1325,936859236700807304),(1326,112713432350856),(1328,15772180658),(1329,129206710608035),(1332,195720318378052),(1333,1080995317913796767),(1335,13135225823437870047300),(1336,128657827389637),(1337,127558852731075),(1339,10805797016),(1340,1720477324451766366),(1341,1035950524204638402),(1343,8892402627248079364297),(1346,8523364145387386757278),(1347,1148547113099706558),(1349,89464975092337560468619289),(1350,8670938104025383977143),(1351,819747501359702073),(1353,140202699579566),(1354,1153060607593390240),(1356,77380144857966264375173321),(1357,98967321780281),(1359,1878054926186668085),(1361,131956831412349),(1363,104575551794423932041486355),(1367,38386272807148185243189276),(1369,878301993499820183),(1370,11437553315291949621270),(1371,195724143730795),(1373,77380661375798729592340640),(1374,999917328870596761),(1375,76775497467201913567527063),(1376,76171182144862937689948357),(1377,1720444882952609823),(1378,206720266993785),(1380,117661368910023),(1382,1153054010523590816),(1385,1603340845535633449),(1386,71032730740510171787002023),(1387,128657222557782),(1388,131957099847791),(1389,140754468823221),(1392,7158165462447820128407),(1393,13020618931),(1395,16980517045),(1396,128654940856372),(1397,4169446102448839639090),(1399,208915598368813),(1400,70126184003807081819349128),(1401,1139539913106489500),(1402,1085495067035615368),(1404,98966449619093),(1405,855785096552505507),(1406,8781690634857772146863),(1407,815249400968618132),(1409,129206710657187),(1410,129206710624419),(1411,1053954476615459010),(1413,139102315258009),(1414,15704399981),(1415,572019282264440900),(1419,6198650977310227185684),(1420,14765711556),(1421,8117513256118170902680),(1423,1720507014486941790),(1424,13624737989),(1425,120960373579976),(1426,1144046262788341919),(1427,14967038126),(1432,122608902586519),(1434,14429618269),(1435,1153060607593324731),(1436,1153060606049755323),(1437,139101912670389),(1438,138554371817629),(1442,14765162582),(1444,26106159122),(1445,544994935116832809),(1446,1085495067035598984),(1447,7527113854721228750996),(1448,115463853326510728799469615),(1459,1153061708312854702),(1461,140754603065551),(1464,131954214576300),(1466,124258908389559),(1467,4868350288791890759773566451089544),(1469,1720444882751512638),(1470,1153061708312830135),(1471,195717969240100),(1473,1720444883556819023),(1474,9408807852129016660127),(1475,1720444882751307807),(1476,14093884491596361850967),(1479,1062978720179380399),(1481,574474002033287802400930152614),(1482,140204713017564),(1483,1071985919434211494),(1485,17114833084),(1486,8707921672961711882405),(1487,139104396083420),(1488,16980517100),(1489,945856013819046017100032434303),(1490,242661032893111665791353634836),(1492,1720444884026613847),(1493,130305551278274),(1495,544997684500004920),(1496,8671014676765800259753),(1497,1085494518957334697),(1498,1153054010657964233),(1502,138554573111423),(1504,981874339568910491),(1505,13020651699),(1507,112162871140533),(1508,918837140670292132),(1509,1062978718233223331),(1511,14905212431228647825442),(1512,120960373399705),(1514,124808261599429),(1517,195721459228708),(1519,4169459615448154292292),(1521,1720444884227645487),(1522,14094370921041806483550),(1527,16980517099),(1529,94569275646117),(1530,68311909709049317496742046),(1531,878300893853974677),(1532,116012168577221),(1534,120960038019220),(1535,1720571878760570927),(1539,846776247694688409),(1540,120960708944025),(1543,529892743161939813487335604274),(1545,810737553594581141),(1546,968374537346662553),(1547,1148520721666203814),(1548,15168364722),(1549,11437553315291949621286),(1550,118211594346655),(1554,1153061708111470767),(1556,127008827957397),(1557,76169337240741745947525269),(1558,842274297670394025),(1559,195720318345284),(1562,16107151469),(1563,64684541936387270565503131),(1567,115465033918148490453106719),(1569,7010587002960048496790),(1572,140754602672302),(1574,140204713009335),(1576,69293758047160790948467864244087668764),(1577,17114734799),(1579,963880283500650548),(1580,1860056471199998014),(1583,14430101705),(1584,88521290481813),(1585,102265185853589),(1586,1148544913472184495),(1587,963877533245440151),(1588,64685132308770366667554967),(1589,14765555798),(1592,140754468511931),(1593,1810604),(1594,1067454278904684692),(1595,1135028614817333413),(1598,633902376736029476273035395222),(1600,572015983460925502),(1601,140203907539134),(1602,7932955736241568293017),(1603,103915929772194),(1606,1085494517682479270),(1611,132507192090782),(1612,72846340749794557503545480),(1613,591803649728849601438074339491),(1614,1728598),(1615,9408879925118163730598),(1616,74960337611633373553688740),(1619,139101912670395),(1621,140754603008190),(1622,9335002860335821774996),(1623,17114833132),(1627,100065759666233),(1628,138554573168797),(1631,8781708641010212880551),(1633,112161730011285),(1635,8523224525002509721750),(1636,72846488553457668425375913),(1637,1148548761762881719),(1640,9408668240540568248486),(1641,14094270612),(1643,855784546662473897),(1644,1040432131384615062),(1646,1040435979809628329),(1648,132507192058014),(1649,131407411994782),(1650,14430134434),(1651,8892371085554523357342),(1652,1040456322922389687),(1653,8781690634858913095846),(1655,74962256307204769859534900),(1656,1080982122096296133),(1658,140204713033935),(1659,141302211166404),(1661,1085478024403820697),(1663,140201558532279),(1665,1058461374173585557),(1667,13135162773048992120900),(1668,1139540462862434491),(1669,999920077448487072),(1670,102266662002749),(1671,136351657132089),(1675,1153043565162750104),(1676,628946084140271246017618624678),(1681,1040453574143393999),(1682,76775940211555689762717816),(1683,1062978719843868847),(1684,8560329705973794463902),(1685,206720401080441),(1686,138554573144173),(1687,140201558532283),(1688,1040445327000658083),(1691,127008023060575),(1692,1144031966519083129),(1693,1049456374747553989),(1694,70126220951342273326072006),(1696,8892402629447102455981),(1697,1135024767264325753),(1699,13422764119),(1700,14362935417),(1702,8892375605648972603550),(1703,126035128889809657284673589),(1705,63475763726756775992746132),(1706,195724143591492),(1707,14765555733),(1710,8671010170415783207082),(1711,1144031963297857657),(1712,824258248953856148),(1713,13020602547),(1717,115463853326546462927396895),(1718,1071985917353828522),(1720,208922913775708),(1721,68310876628332994337489059),(1723,1116991671687782437),(1724,120959433384009),(1726,16980263060),(1727,17114833069),(1728,1135043461243666541),(1729,113811936993429),(1730,70126220951325229083672742),(1731,596759038582046463027678879880),(1733,86321931665544),(1735,140204713017525),(1737,1134990677303566423),(1738,1085496718316200105),(1739,14094393464882962882654),(1740,14765555891),(1745,76773726363573865208463530),(1746,139651869827258),(1749,71939757254718455763452074),(1750,129208120172722),(1751,1062978719843999914),(1752,1062978718837366954),(1753,17114587310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442162 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c060cdb31995 0x27432781330302 0x276121832f051a 0x2a04bc09710c1) (w 0x1ac462804f0626 0x2740ba816d0a7e 0xcbc12180c5051a 0x14fc05b8330813b)) (q (w 0x37c05d8bf4816f 0x4d4095810514ee 0x90c06281ad014a 0x7d415584751996) (w 0x233443340bb865e 0x1f0206cc01110e6 0x32746c98487119a 0x6a417780d901bf))) (q (q (w 0x174412180c5014a 0x7d415584751996 0x2ec4a940e9865e 0x2ee06280e91286) (w 0x16043ec8b4b0fe1 0x1e4c32987890ed6 0x17e4696882f01d3 0x304079c0110ba2)) (q (w 0x8c06d8c9f044e 0x4ac082895317ea 0x4d432780bb0352 0x6b460b828f014a) (w 0x314197809d016e 0x3cc04040c18486 0xb0403f8bf5193e 0x193c05d81a90256)))) (q (q (q (w 0x305c14780a5026a 0xcbc04e80b7035a 0x1fe0088243018a 0x11d466585d101bd) (w 0x193c0d4807f054e 0xb9c17780a5026a 0x2dc0d68c170182 0x90c062832f013a)) (q (w 0x185c43c8d7680ff 0x1e7466587571526 0x1f7406c86650ba2 0x6b403f88731b02) (w 0x4d432780bb0352 0x27406280b7014a 0xcbc06082e705de 0x139a03fc0110486))) (q (q (w 0x3145be8c7d040e 0xb4018832f0486 0x139c0dd80628103 0x2760628031065e) (w 0x90416083510d15 0x139c1018c170376 0x193c0628031065e 0x44121807f013a)) (q (w 0x30dc615845e814b 0x20427e8243014a 0xcbc27382071996 0x1fc04e80c50062) (w 0x27415388c0813b 0x20427e8203182e 0xcbc27382071996 0x139403f80c50062))))) (q (q (q (q (w 0x31427382071996 0x20603f8031065e 0xbb402780dd0015 0x92c101817d05ca) (w 0x1fc0168081051a 0x13e1978243018a 0x1fe12187b904c1 0x2daa040c6a1066d)) (q (w 0x20ba04ec5ed0d42 0x20ba052c011196e 0x282c6a480b78022 0x3062b487de8177) (w 0x3040fd88ad0fa1 0x14543948711009a 0x10cc29d87fd0466 0x282c06288270872))) (q (q (w 0x1a8418d809d0176 0x282c41285ed0102 0x34bc40885ed0d42 0x136008882f013a) (w 0xe746ae83531b55 0x43c6d9893b040a 0x20a4062852513ea 0x1a8404085ed122a)) (q (w 0x1a84347806b009a 0xe3c2a7404d8bda 0x3c20780d08103 0x442b7409d80c6) (w 0x30600885748177 0x217a068c0110ad9 0x4443640d98022 0x376008880a81b7)))) (q (q (q (w 0x219a06fc0110579 0x4435540f38022 0x3f600882c081ef 0x33ba082c011057d) (w 0x4469241078022 0x44e0088ca0821f 0x360205cc0110171 0x440fb412b8022)) (q (w 0x4ce008858e825b 0x310a008c0111a1d 0xaac14441358106 0xd4c2cf41438106) (w 0x814106864b15c6 0x2c9c0b88c430286 0x14c46728abd1102 0x2dc4513414f8106))) (q (q (w 0x5d4064827f03b6 0x33ac46584808193 0xa2c3258ae30716 0x339a0b0c175198e) (w 0x5f62b180c91932 0x60664282990285 0x32600a85630191 0x20c2988ce502c1)) (q (w 0x5d400a817c82c3 0x1edc0b0816a82fb 0x4454d87e70542 0x2ac0be4185851e) (w 0x614411417d802a 0x2a6c008828f02fa 0x6163f382a10f6e 0x19341b38a5d07a5)))))) (q (q (q (q (q (w 0xa2c142807b0c96 0x54062833515f6 0x2f3a0c8c1710062 0x23ac118822f000e) (w 0x1e1bb846b08da 0x6562988ce51101 0x20cc23680070d75 0x624139828f0322)) (q (w 0x20ac0f481851052 0xa843db8195104a 0x1e0088a9b0fce 0x3ec2348a9f12c1) (w 0x20cc6408a311706 0x22dc3d4819101f7 0x209400389bf0ec2 0x44139828f032a))) (q (q (w 0x1f9c15087b71536 0x20a4415851d03d2 0x9cc07d4007830a 0x20ac28e87e70022) (w 0x2baa07dc1851052 0xcd414284390452 0xa3c07d80c5104e 0x2a6c008817103d2)) (q (w 0x26fc45b87a90ec2 0x3ee0c288291056 0x3ec41285230285 0xa843db800706de) (w 0x2a6c00881710fce 0x36642618bbc800f 0x2e436e882681f7 0xc6c0ff8a19034a)))) (q (q (q (w 0x33444198751050a 0x540c28829051e 0x1c0a7882502e2 0x1f9c15087b7105a) (w 0x3ea05cc0111536 0x11ca07dcae306ce 0x133c03680af0e86 0x207421c828b1062)) (q (w 0x3144138335189a 0x90c40880fb1066 0x5c40c2828f0172 0x20b4003814f104a) (w 0x2a6c3f382a10f6e 0x296c57140af8022 0x309440e8cd109fe 0x1edc0b88015051e))) (q (q (w 0x4454d87e70542 0x31602688328173 0x153207dc5291005 0x264406c41438d36) (w 0x64626586f281b3 0x2ec20b0c2ab02c1 0x17d453f41978a4a 0x6b62fa8a988353)) (q (w 0x227a0d9c4431a45 0x90c22641bb8886 0x7262938cea838b 0x10aa0e5c563077d) (w 0x110c36941d58ab6 0x11e035804683b7 0x2d3a0f3c2490719 0x158c15d41e9804a))))) (q (q (q (q (w 0x7ce031854683df 0x2a520fbc2810505 0x1a9c37c41fd898e 0x81601184308403) (w 0x1bea103c20d0c09 0x74400d420d8486 0x40e0818b9a8037 0x6c210ec2950979)) (q (w 0x111441341b18a52 0x9062258826846f 0x209a123c451104d 0xf344134249878e) (w 0x95e27688268497 0x209a130c3cb104d 0x12d4413426d8966 0x9fe25b882684ef))) (q (q (w 0x209a140c4b9104d 0x1374413428389b6 0xa3627088268517 0x209a148c4ef104d) (w 0x2f441340c38186 0xa4e4448826817b 0x209a14ac4a3104d 0x129c41342978942)) (q (w 0x32e24580ca8533 0xf3a14ec48b07a9 0x122c00542a98916 0xabe2458bc08017) (w 0x13e2004c48b0011 0x138c0d942b38916 0x11e19780468367 0x12a20fbc27d03ed)))) (q (q (q (w 0x40c65742b58a56 0x34e11780d28207 0x182a045c4430115 0x3fc10c41b18362) (w 0x20c421c888c81ff 0x97426184ab04da 0x65441282290a2a 0x20cc47b8bbc8433)) (q (w 0x10a4019817119a2 0x341b38a5b00c6 0x54055836f0432 0xa843db882d051e) (w 0x2a6c0c288290fce 0x2824408422f8022 0x19dc4198ca70ea2 0x16b441884c3195e))) (q (q (w 0x145441687e70b42 0x8dc33542b79052 0x19dc4ce85d71056 0x10ec6538b371066) (w 0x93c33242b98986 0x204415c88310efa 0x1d64479879f0ae6 0x11b415b8c2f0ea6)) (q (w 0x440ca8825105a 0x2a6c00a836f14ba 0xd743f382a10f6e 0x93e0c288290a2a) (w 0x11943248d731985 0x2ef4261845b03e6 0x1c05c8a371066 0xecc214803302e2))))))) (q (q (q (q (q (q (w 0x8bc52e846b049e 0xdbc0ca88250432 0x2ac0c28829105a 0x1edc1478a9b002a) (w 0x1e00887e70542 0x8dc05cc26d052d 0x22dc3d485d703e7 0x866414882d1296)) (q (w 0x15cc2d687970ecd 0x332c0a188111062 0x145441682191066 0x10e405c422f9052) (w 0x105453d822f086e 0x10a41d9841d06f6 0x98441540b988ce 0x1d444fe85a3052e))) (q (q (w 0x74136828b1066 0x20a441684370872 0x2f7c415424f86ba 0x7413085d3056f) (w 0x252c4d585d68573 0x8b42d6839a8577 0x332c0a188111062 0x105c15c82bb1066)) (q (w 0xada0a1c5150832 0x36cc11785d10c06 0x8be414882d0286 0x20cc10c82bb0515) (w 0x20a44168143045e 0xcc05c835d049e 0x26205cc0150156 0x2e44128143964e)))) (q (q (q (w 0x6141478007015e 0xa843db8a9b0022 0x50c0b540078fce 0x1c6a340af8f6e) (w 0x20ac64088328173 0x4d40a7831b19fe 0x2bc01880b9104a 0xa843db8a9b0022)) (q (w 0x208c0c288290fce 0x65441240af800e 0x208c057836f06ea 0x20a454d8011000e) (w 0x1f9c15087b7030a 0x33ec0a98824800f 0x802057c36f032a 0xa0428440b9846e))) (q (q (w 0x31cc51641358232 0xdec53d8d87084e 0x33ec2198af1083a 0x120c4118569002a) (w 0x1edc003828f08ce 0x2a6c0c287e70542 0x1d9434141538022 0x1474419831b0bc2)) (q (w 0x20ac26784e509ee 0x53c04c80830286 0x1c0578153104a 0x2a6c15088290f6e) (w 0x1e3f381850022 0x26660a82090891 0x18e402f80a719c1 0x88412a81e3028e))))) (q (q (q (q (w 0xe0c00a84330762 0x5540f740a799f6 0x4345988093043e 0x362c03287830a12) (w 0x29c63980270232 0x5405483b906d6 0x121c21987b719f6 0x1292049c825016e)) (q (w 0x31d401385cd061e 0x2be1528d950752 0x436294817b1b09 0xea405785c30f31) (w 0xcc570826b0656 0x7dc08585271852 0x4341448285191a 0x2e92057c55b0476))) (q (q (w 0xe1c0194143845a 0x2a4c044808708f2 0x22d46328032828f 0x94a0a7c4e50366) (w 0x11fc01983c91a62 0x168429285fd019a 0x54c0de879a82a7 0x8ec29285fd0b32)) (q (w 0x34b20a9c5a10fce 0x4a0aac1530d42 0x8ec153807b198e 0xa22009c5290a4e) (w 0x350a025c2450096 0x4ac696849d035a 0x1ee67f89410b42 0x55403d890f1a59)))) (q (q (q (w 0x1a6c655407b82a6 0x3cc2d180da82a7 0x54e0a9807a82ab 0x54c67f860719e9) (w 0x1a845b3407b80f6 0x1a54044809682a7 0x25e5498cff0066 0x320a0b5c6a111d1)) (q (w 0xb3a0b5c16b19fe 0xbc0c2c443160a 0x1f9c11d8d2d012e 0x20b204bc07b02d6) (w 0x16846c74195961a 0x36c478885c835b 0xa1c0ac828f0b5a 0x22f43438b850112))) (q (q (w 0x34b436b823b0ba2 0x11fc0c24089835a 0x25c0d68d2d0112 0x5ac03d87e7035a) (w 0x34b4272881c8113 0x16843f380891b1e 0x10fc364408982d6 0x14a4293805e812f)) (q (w 0x61611b845e82d7 0x360c14a41ad84fe 0xa620deca7113fe 0x116a0f7c2970536) (w 0x6b40dec1ef037a 0x8dc0de41ad846e 0x32e08480ca8413 0x86614882570065)))))) (q (q (q (q (q (w 0x1562f8861300a9 0x552116c1751a31 0x4ae2d0812b1742 0x14220aac353160d) (w 0x1074578422f8516 0xa04013424f876e 0x17ea12bc27704ab 0x338457e427f99fe)) (q (w 0x33fc62442918066 0xa6e3508c530fe6 0x18d40ee85690445 0xa520eec4330c76) (w 0x23451042a18526 0x2034027881e856f 0x98414582968573 0x91c12b82968577))) (q (q (w 0xaf604086c10e92 0x6aa15fc2610b2d 0x160444b87070276 0x267444a85351336) (w 0x1e943a9876d0c32 0x1df4367839b0eea 0x852160c22b0e52 0x73c0a242158bbe)) (q (w 0xb4e29985390a36 0xafe29285ff057d 0x279a16ac5df0e71 0x14ac2cb42d78a52) (w 0xf6414942d98496 0x167216ec0bd05b2 0x14ac21a42df8492 0x62170c64b0a5a)))) (q (q (q (w 0x67e0ce819f0ad2 0xf6446980230551 0x98414b42e3801a 0xba61b386de85cf) (w 0x285422f80e70ced 0x14ca176c5cb004e 0xe46174195832a 0xf9c67b40399072)) (q (w 0x61457c8299052a 0x7ec05b4313846e 0xc641668b0a8633 0x7fc19f4319814a) (w 0x7d4144819d0216 0x1034013419d82da 0x9160b6824483ff 0xc8e2218063059a))) (q (q (w 0x69e00c80d1034d 0x812197c1490819 0x53415142058d4e 0x9ac1348069004e) (w 0x8ec1478b3b0562 0xa8a198c0b70632 0xa3c1588269065e 0xcc405b83190476)) (q (w 0x5c4112432f8986 0x6406881a70346 0xcbc573823b16ee 0xa8c19180570032) (w 0x941478319016e 0xa8c1de83310046 0x5c619784c3016e 0x14dc4198c590ea5))))) (q (q (q (q (w 0x363c06083550f26 0xfd41b58b9d0636 0x8dc142835d07ce 0x2fcc5a287ad08ca) (w 0x19c1658b0b0272 0xcbc183817112ea 0x8ec14784c315ce 0x5c619880250632)) (q (w 0x331c1fd856303ed 0x6720d1c23b144e 0x1c20d3c23b0292 0x9ba038c8ed07f6) (w 0x2020fbca611a06 0x1032066c0cd0bfa 0x2eaa112c44314c6 0x32c23d4319869e))) (q (q (w 0x21c1c0803d00a2 0x8ec5308d03151a 0x110c2ac813c807b 0x19c5fe40518476) (w 0x22e1a5808a8197 0x110c22d86771756 0x1192198cc09065f 0x19c58583358632)) (q (w 0xcc419bc6770faa 0x20945c4882c8663 0xcec58c433d9056 0x8ec33b83370886) (w 0x248409843318662 0x142426780e1066f 0xcc626183308677 0x29dc1578429045d)))) (q (q (q (w 0x6d42298491038a 0x2dc0b8808e845f 0x27544bb89fe867f 0x8241178453052e) (w 0x64401384430506 0xaba104c4c31632 0x8be0da84530922 0xc0424f8045136d)) (q (w 0x130c58c835d01c2 0x1c5c0b880b70662 0x9f4039847a808b 0x1c433b81df041e) (w 0xcc0bb81af026e 0x8bc0228c1d18be 0x358c13481b10412 0x2c642b583670296))) (q (q (w 0x2dc0b884c30e2e 0xcfc0c880270886 0x19da022c0690662 0x32b41b58ae70b96) (w 0x130c2b5845f08ca 0xa64538829480e3 0xcc4022807080e7 0x1140338070808b)) (q (w 0x1eaa022cb9b0662 0x35f4232865106ba 0x168456d80b702e2 0x11457980690cee) (w 0x6e00d8c18808b 0x612022c4c30089 0x97c03040718996 0x1143ea8443027a)))))))) (q (q (q (q (q (q (q (w 0x1e9c3ab8194835f 0x116c1ae8833136e 0x6bc3c987d50886 0xc1c24f8b3b0996) (w 0x46c39141af808a 0xfe414e8417005e 0x8dc396800d0cda 0xdac02b842f081a)) (q (w 0x2cec265830f061a 0xbc10281ae805f 0x1c20d7c0451676 0xc1c11b824903de) (w 0x1f52038cb3b0996 0x6bc59d84cb044a 0x24845bd41b1808a 0x15c64e88330413))) (q (q (w 0x2dc0b880710362 0xc1c24f830f061a 0x363a038c1af008a 0x132c187869b0e62) (w 0x1c402281af9676 0x21c45bd884a80e3 0xfb408d833a8363 0x14422d8c1d06ba)) (q (w 0xc3c05b81710886 0x11459d84cb00e2 0x11459d82050faa 0x5ec097831e80a3) (w 0x2b9c2df82630096 0x1034232864914c2 0x6441b58057005e 0x132c187830d00a2)))) (q (q (q (w 0x1c411d80451676 0x3522017c045035e 0x2dc0178c090196 0xbe0228b3b0996) (w 0x1acc59c8b1b0531 0x8dc2618ca70626 0x1460398462808b 0x29a2038ca1f01e9)) (q (w 0x2cc11588071012 0xd74083867705de 0x4f4029845b00e2 0x1e2449787d50886) (w 0xbc00884c31a56 0x2c5c2a0825a80e3 0x39406881870fce 0x304c1b68c871426))) (q (q (w 0xcbc17780e717ee 0x4469587891266 0x14c00c802f01be 0x1f5409e844308b6) (w 0xb02038c4c300e2 0x4b42bf8b0f0926 0x36c079812b0cfa 0x1c603880b681a3)) (q (w 0x116c353808b0bb1 0x1c43ea84430986 0x35f457c807280e3 0x22e261823708b6) (w 0x1e1c479833d1abd 0x36e017808b1a56 0x1160228bc30c25 0x114072ca791065))))) (q (q (q (q (w 0x984267828d0066 0xd9c57c8299052a 0xbc11b845b1afa 0x23cc06d80710986) (w 0x18ac0108658808b 0x304c32c40f395e6 0x2be407980e70612 0x18c2688be481cf)) (q (w 0x3ce073845f168a 0x3cc24f8b7b1049 0x23cc06d80710986 0xbc6958787008a) (w 0x279433b40459066 0x36e6538bc305da 0x24840988d37136d 0x4407080db093e))) (q (q (w 0xd9c1ae81910886 0x1d42070c02f1632 0x1c9453c84cf13b6 0x39c02087a71066) (w 0x11409e8af901c2 0x2dc038802f0986 0x144407181268083 0x1a9c022c4330e5a)) (q (w 0x10626180710082 0x2c8414b84cf0261 0x130c19e823708b6 0x194c3c388f31066) (w 0x17a038c02f0022 0x9240c280f39796 0x3274581853c81eb 0x17c6be412b8986)))) (q (q (q (w 0x4ac2688be500c6 0x2bcc44c8ca701ea 0x3d62618609013e 0x4b611b8b23052d) (w 0x135440080011029 0x19fc267812d16f6 0x130c07a849f14f2 0x1e240388041012a)) (q (w 0x194c3c3870f11e6 0x6419802f0022 0x444158baf1059 0x458c835d005e) (w 0x2f542ce40718986 0xc440eb80959642 0x226409580f59426 0x2c64032807115e6))) (q (q (w 0xbc0008467140e 0x3d2000c0410986 0x2da038caf31132 0x2ba460740018002) (w 0x4ae17780b281eb 0x14c03285c50cea 0x1324017887d0022 0x119418c8b9e825f)) (q (w 0x130c07a812f08be 0x132443e80b917de 0x127c0208d39005e 0x2ad207ac0010992) (w 0x239c0368653113a 0x4bc1a587e30fca 0x284c58c801106da 0x281c03285c50cea)))))) (q (q (q (q (q (w 0x3d401784c90986 0xbbc03e80010082 0x14c03285c50cea 0x4426180f5140e) (w 0x4264887d0082 0x23a000c0b7005e 0x130c6be8927194e 0x1b601780010022)) (q (w 0x8dc03ec9210679 0x1b6017801100da 0x130c036807d0359 0x1f9a036c02f0022) (w 0x19ac684407d805e 0x2f92047c4cd124e 0x18c64e84d11242 0xbc008808f046e))) (q (q (w 0x1940958af281eb 0x4ae2618d7d00a6 0x4ac11b82091939 0x1f407a887d093e) (w 0xbc00884c300da 0x2dc41980010082 0x17bc1e882968023 0x6d411782e50506)) (q (w 0x1b60138bc3194e 0x1b40d6800901c1 0x17c03281910886 0x281c0008b1906ce) (w 0x2602084c30022 0x276c14a8b2518c5 0x16646d782a90506 0x226429681b70b3a)))) (q (q (q (w 0x6440138443011e 0x2c641b3805f00ca 0x37203ec4c3140e 0x2424f81ad01a2) (w 0x1f4083883300da 0x1941ae836700be 0x110c50381911632 0x104261802f0022)) (q (w 0x171433740098002 0x1a9c21985110232 0x130c02080010012 0xabc69788c28003) (w 0x141c08b84e91b66 0xf6c50f83f103fa 0x35fc00e802f0b96 0x193434d84c3172a))) (q (q (w 0x2aea004c0eb00c6 0x4644c85bf01c6 0x2e6c00880090fa9 0x434d84c3172a) (w 0x13ac45e83dc8013 0x172c15480e30a16 0xdac59c8673004e 0x40c23287ad001a)) (q (w 0x2e6c00e80090cb2 0x1a6c2618b951afe 0xcd407540098002 0x27ec3ea84c3172a) (w 0x2e6c34d845d0012 0x2b342618001172a 0x117400485c501c6 0x45cd8b950d36))))) (q (q (q (q (w 0x2c8414c40018986 0xf8c0e2400988c6 0x5dc3dc40118cee 0x44653836900be) (w 0xa3414580330656 0x2c846be812d0532 0x1f5422d80010486 0x5ac4f940418986)) (q (w 0x1f65d4882480db 0x1d5c68384830071 0x20cc432807d0f4e 0x19ac04f80f28073) (w 0x31c4020806d0072 0x2c841ae8d7d0002 0xe626187d508b6 0x1063ab8d471a0d))) (q (q (w 0x1043d3833d1065 0x2c8401c81ef00e2 0x35f422d806506ba 0xe63ea84c3005e) (w 0x13446cb82db16f5 0xe46a38c9c8083 0x1c618d87028073 0x36a01cc039016d)) (q (w 0xd9c1b580e715f2 0x275c05d407d88b6 0x55405180a1076e 0x10a414582970a12) (w 0x4411781e303be 0x17c03680db05da 0x19dc03e808f00ca 0xdac6be825d194e)))) (q (q (q (w 0x46261845b06ce 0x1e9c49280070ca5 0x22ac267806d963e 0x2be4261808b052a) (w 0x1eca03ecd7d005e 0x1344036408b800e 0x1f404588ab104a 0x130c22d835d005e)) (q (w 0x1d5469d855080db 0x5ec3dc8da51456 0x1e4c0ca407d82d6 0xcf43d3875700fa) (w 0x20cc036805f035a 0x974017801106ba 0x116c1b38d7d0002 0x4da03ec0390986))) (q (q (w 0x14b40db893f063e 0x1f44558af31132 0x1b4032805f00ae 0xd9c6be825d1066) (w 0xe400884c308b6 0x4605b802f0002 0x8b4016832b056d 0x5ec02580fd0ac6)) (q (w 0x2a6a025c00d0c92 0x1a32036c28f048a 0x13445f2806d0096 0x1b4329878711e6) (w 0xe412e802f1066 0x18c11b84c30002 0x1542025c011193a 0x11942e887550746))))))) (q (q (q (q (q (q (w 0x5ec12e80411752 0x2b1414780c88083 0x1043d389250ca6 0x219400389308083) (w 0x322020c4d10082 0x5ec0ab806d8556 0x222c6d8407d805e 0x4e40558c2d0066)) (q (w 0x79c00a82ab1052 0x1d5c492807d158a 0x1045f281c10f4e 0x192400084c309a2) (w 0x32740178063046e 0x4401c804b1066 0x1f60248c9c8097 0xe8c038408b8022))) (q (q (w 0x23cc5cb855116f6 0x2b1449887870ba2 0x9740bd806d1536 0x81c3dd406d89a2) (w 0x7d405581391b4a 0xa3c4148015033a 0x1d5c4928653158a 0x1040368b1f0f4e)) (q (w 0x22c419825d09a2 0x42618c9d0096 0x18c11b86490072 0x4605b802f0022) (w 0x80c45581c915c5 0x17444798d6d163e 0xcdc32989310f0e 0xbc2218833000e)))) (q (q (q (w 0x14242678b27016e 0x3184261845b19e2 0x4409e8443183a 0x23d458f40398002) (w 0x11ec26780418ca6 0x1d52025c44311da 0xe1407d85291936 0x1c61d0847880db)) (q (w 0x21c010806d0081 0x20cc003804b031e 0xcc03884cf016e 0xe462f825d06ce) (w 0x318401784c308b6 0x4f40008443183a 0x5ac69440218022 0x20ca01cc9550182))) (q (q (w 0xbc01c810f0096 0x1ee41958abd0302 0x17c0bb8289051e 0x30742bd8033027a) (w 0x116c440834b15c6 0x8404184c30886 0x2e82008c0010022 0x86261812713f6)) (q (w 0x1f5435384c30089 0x145c0a140398022 0x14c241883b1026 0x1942e2867505de) (w 0x13245f78c571afa 0xe405c8439005e 0xd2405940418022 0xbc62b80070082))))) (q (q (q (q (w 0x19d417780530992 0xe46be80650b8a 0x8402d40418022 0x130c0208063173e) (w 0x772010c011016e 0xacc33a8031083e 0x144408c81170b8a 0x1a9c26189a70866)) (q (w 0x4401c80210172 0x4422182008043 0x31342f240118042 0x2e6c0238d7f172a) (w 0x130c000801106e6 0x1cc22d4001805e 0xb740618c968023 0xbe12482990043))) (q (q (w 0x234a01cc24b05d1 0x91c15040419592 0x336408584d6808b 0xa34019404799ba) (w 0x108459385aa8097 0x2c9c4494053870a 0xe143aa8afd19ca 0x964494405b8a4a)) (q (w 0xe145cb405f80b6 0x17c3008b2680db 0xa3414a405b80b6 0x29dc14a405f8186) (w 0x1ce5a885e680e3 0x14d2045c4bf0ca5 0x23e28b85a9027e 0x2454342800d0551)))) (q (q (q (w 0x28653588b4813f 0xe2051c4831079 0x158c4b64039846e 0xa5406180328157) (w 0x12ac14a40b985ce 0x18622180608187 0x2e612082190171 0x1422064c2ab02f9)) (q (w 0xa0c219807180e2 0x291c01040d18482 0x35405940bd817a 0x30fa059c2fd1386) (w 0x314405a86ad068e 0x134438a8b7b0d8a 0x7ac39980290e3a 0x2d60c58bff1216))) (q (q (w 0x9044e180210185 0x1c5417e8a470506 0x135424c4021819e 0xa7c1e080c3806e) (w 0xb5438f89ec819f 0x156c31a40d5911e 0x106c29a40db8866 0x156c05640dd81ae)) (q (w 0x2b62f585250866 0x18740c9839f0e7d 0x24bc0e782130a72 0x1e3c35e87790f12) (w 0xb2425682ff0ca6 0x242c33280d70336 0x1abc2d686530f12 0xc7407c807281c3)))))) (q (q (q (q (q (w 0x2d4408f816680e7 0x1bac119831d1836 0x1e2449788a505fe 0x194c3c3870f11e6) (w 0x23b40428ce081cf 0x2cc43d68bb281d7 0x9c09a8d8b00ca 0x29c67d83b906d6)) (q (w 0x10cc136855d002a 0x9e433d8aa680cb 0x1bb41e0862104ea 0x35436a87370d62) (w 0x1904321851901f2 0x7345ed86b90c32 0x1c7449785ad039e 0x1c3c3c787790f12))) (q (q (w 0x194c3c388f317c6 0x12b407386af095a 0x242c33280d70336 0x1abc2d686530f12) (w 0x3562ad8b4c814f 0x34c28d8a8b0689 0x85c0c68169000a 0x7e2002c14103da)) (q (w 0x1984447843f09a6 0x6344488d6b02b6 0x24cc4978141000a 0x1c3c479878f0d7a) (w 0x1bbc45285a70f0e 0x1c0410b86c90e5e 0x242c38a85b50d9a 0x34e2db86530f12)))) (q (q (q (w 0x34a073c0011061 0x24bc3e88005043a 0x23cc3c786bd1266 0x1c0437787870e1e) (w 0x1c54364872f0d9a 0x16d432987891216 0x1f9c073853b0b6e 0x134c192893081a7)) (q (w 0x35ac37b888f006e 0x140f686411692 0x1c7449981411696 0x1c3c479878f0d7a) (w 0x1bbc36288a50f0e 0x1b2439786cd0e02 0x24bc256890b03d6 0x271425786530f12))) (q (q (w 0x34c073853b0fa2 0x355c14f40058fce 0x14419403786ba 0x13442bc81f8800b) (w 0x14a069c7870872 0x10cc1d880fb01d6 0x157404940538aba 0x11ea075cd490127)) (q (w 0xb5c3708b27010a 0x29cc2f58343032e 0x262441540858aba 0x3ac221808501e7) (w 0x143f38789105a 0x1e22002c65301ce 0x21ac43b86531312 0x112062c7e7018a))))) (q (q (q (q (w 0xb645c7802b0096 0xda022c5eb057e 0x2cc25840378c86 0x34345ba887d1386) (w 0x14942f5804505b2 0x168424e85b70b6a 0x1f42022c26d046e 0x242c0f58665088e)) (q (w 0x194c4e28789125e 0x1f9c07380450097 0xa0c136812c808b 0x3ae14080b88167) (w 0x11641680050089 0x338416b82930021 0xec411b826d00be 0x466ca855d0866))) (q (q (w 0x3d614686710a11 0x33844a281bd0f59 0x5d46ca8ae301ea 0x10cc1d8826d046e) (w 0x8dc03840f58aba 0x332424e407184da 0xa2c4b480330b42 0x127c03884cf051a)) (q (w 0x1574032843301ea 0x3e624e891e81eb 0xca07dc5250579 0xa3414589690a3e) (w 0x127c04280fb099e 0x3d407c8d950bd6 0x3d62ae82371a1a 0x37c0d283a519ed)))) (q (q (q (w 0x87c210897d0022 0x1c4145803302e6 0x33842ae80650866 0x4611b826d00be) (w 0x3d400880b31a91 0x20b4022800501ce 0x140628870800b 0x50410a40058002)) (q (w 0x109451489ed0c3a 0x1b24380873d0e5e 0x1abc25686cd114a 0x1de4497819b0b5a) (w 0x242c2d987150f1e 0x39c008c6530f12 0x11600287e7072a 0x149460e8ce3007d))) (q (q (w 0x1614061829e807f 0x19043218b490782 0x5045a5835f03da 0x1af438e87d90436) (w 0xc543c388f30f1e 0x242c38a892f0d8a 0x1b42032c6530f12 0x19043218b49019e)) (q (w 0x5045a581ed16fe 0x23cc3c786bd0e3a 0x194c3c4892f0f0e 0x35ac3e640b3862a) (w 0x6cc69e82d5007e 0x2cc07f87d30c32 0x1942928483193a 0x262445286c50dfe))))))))) (q (q (q (q (q (q (q (q (w 0x16b43578011095a 0x23cc3c787790336 0x16cc38a87870e1e 0xfe32987891216) (w 0x1962d884ad1389 0x1143f380c1007d 0xfe07380050c2a 0x6cc0e281bf059d)) (q (w 0x20ac41287fd0b92 0x1354340831b1022 0x174416a80ef1ad6 0xbbc37f80ff0c32) (w 0x19944c48483114a 0x1e3c3bc85ad0022 0xa43c3870f11e6 0x1e2448585b30e2a))) (q (q (w 0x39c03287e70ca6 0x4601f8189000a 0x143f385ad0095 0x1e2201fc0e70022) (w 0x39c3f3865301e6 0xd40bc8d0c808b 0x9843688b4901de 0x4e43c086fd0496)) (q (w 0x17442ef85dd01fe 0xf844f6861d0a72 0xbf419383df07ae 0x23cc2d9866501ba) (w 0x1e1c497890b0ef2 0x1abc32987890f1e 0x1430a87e70b5a 0x149401f818901ce)))) (q (q (q (w 0x160008011008a 0x4656980371695 0x28fc36383ff0bd1 0x186201ac6cd0ee2) (w 0x8ac01ac0350e56 0x160028832806f 0x1a8401fc45d109d 0x10e404540458002)) (q (w 0x74035881f008a 0x116000804d0c5e 0x1ca42b9822b0571 0x21ba025c7890f0e) (w 0x400287e7008a 0x1340358818808b 0x1e240148989105a 0x276a045c7e70ca6))) (q (q (w 0x22c00240b389ca 0x40254045808a 0x305c155820c8097 0xdc3fe408b82ea) (w 0x53c00887d10116 0x14ec41585fd1022 0x1de43c4892f0cf2 0x194c3c3870f0f1e)) (q (w 0x1994255898905de 0x19401485b30e2a 0x242c07385ad0d5e 0x7402286530f12) (w 0x6aa002c0050fce 0x1994467867f058a 0x1dac4798c2f0e8e 0x57c0ae892f1216))))) (q (q (q (q (w 0x24c407487890f0e 0x1f2c41f865311e2 0x143fc87ef0fe2 0x26243ec4011893a) (w 0x1e4c3298b4b0f12 0x39c0028011093a 0x1ca411880b48023 0x116a01bc5150872)) (q (w 0x209401b826d046e 0x24bc0a088ef06ba 0x11628a85e30fa2 0x564195807f08c1) (w 0x85c015818d059e 0x35ac37f8c970ffa 0x8411a88a501de 0x23bc2d0835d1022))) (q (q (w 0xa449781410ec6 0x2ffc30a890b03d6 0x1f4400084430e66 0x22dc35e8829008a) (w 0x1d0438788f30f1e 0x1432987890f0e 0x1f9c00280111546 0x2e1a008c83301ce)) (q (w 0x178c3998c51155e 0x864858aef0a2a 0x1e2401082f90b25 0x1e1c479878f116e) (w 0x73c29a40218ca6 0x20a2022c5b70cca 0x1d41674065800a 0x35ac64b8be50ffa)))) (q (q (q (w 0x209462880ef09aa 0x262401b87151056 0x1c3c01087e71022 0x24bc48580450e82) (w 0x22dc28a85e30f12 0x194c3c388f30f1e 0xcc5e1830a806f 0x133c145824b0d02)) (q (w 0x17c05e82950532 0xa44c488111056 0xdc11b826d0fce 0x194c3c388f30f12) (w 0x39c00880651066 0xa655188628023 0x4ec06b8097064d 0x353c48c8665118e))) (q (q (w 0x7ac49785ad0d5e 0x145432987891216 0xdc5518870806f 0x39c00887f70052) (w 0x2b12008c001000a 0x13428a87e70096 0xa421c803e8053 0xa600086a1003a)) (q (w 0x18f46d982211481 0x15a400a8a0d049e 0x121c42087c70866 0x4350884f0906) (w 0x14414802908ba 0x247a00ac0110d42 0x10e441240299a1a 0x242c46e82510e52)))))) (q (q (q (q (q (w 0x744b78515125e 0x2c4014403f8fce 0x1a8400a849d007e 0x140088829009a) (w 0x39c01b882c8023 0x143f388290022 0x9dc2dd802e800b 0x5600085ce8023)) (q (w 0xc5a014c0010b99 0x407b402f8002 0xfe0008b3c806f 0x1e62025c0010f09) (w 0x451c40658002 0x1fe000872080eb 0x2ef200fc001003d 0x44c7408b8002))) (q (q (w 0x2c60008ac0812f 0x32e205ac00118ed 0x401d40c38002 0x6000804e8077) (w 0x2da027c42d0415 0xcb44a64005800a 0x2dc0038004818b 0x9e40378090800b)) (q (w 0x2b0a003c163134a 0xaec019406f89b2 0x28c425409180be 0x33e1908b868147) (w 0xa5206bc24d0009 0x3761418c1d18c6 0x7cc59080d11545 0x9b422d8bd10506)))) (q (q (q (w 0x2c8206fc0050886 0x16b40f9887101a2 0x24bc06f8863185e 0x2f4414186530f12) (w 0x110c136845b06ba 0x8441440d1800a 0x34640880d11066 0x1abc2d684ab0ca9)) (q (w 0x52463981fe81bf 0x39a074c005029a 0x3745a240d181a2 0x376221846704da) (w 0x122077c56b0009 0xbe44e184ab17a2 0x8dc412806f046a 0x11406888110042))) (q (q (w 0x22dc3c4892f1216 0x1e1c47985150f1e 0x20cc41480050ca6 0x7cc12581c68043) (w 0x1be002823704da 0x2f42010c02101cd 0x34600282cd0ae2 0x2ed2024c0491049)) (q (w 0x10cc5068db30ae2 0x9fc02740f38d42 0xe4408583871566 0x139448089e1133e) (w 0x3cc02486a10886 0x1e4c068878f116e 0x194c010804d093a 0x267c0638328809f))))) (q (q (q (q (w 0x110c60481bb0bb6 0x74421980670d42 0xbbc08940d1800a 0x206446e898d0272) (w 0x14485892f093a 0x3cc11987fc81e7 0x34441284390e52 0x13c3c9801d03a2)) (q (w 0x1e24010804d0536 0x346002878f116e 0x1a244f0879112a9 0x1414d86a109ca) (w 0x194c01080d11a92 0x3ce14d802081a3 0x1ca411482c71055 0x1e4c00e88250872))) (q (q (w 0x4143c48021009a 0x1402780d101e6 0x194c01086a108ba 0x37a027c0e71052) (w 0x1e244978487193a 0x24bc22180de81a3 0x1fd2079c7d50f12 0xbbc00a840b1b62)) (q (w 0x191c15384010252 0xac45e886e50196 0x3bc0068d6312ea 0xa9412240f5800a) (w 0x34432940f7800a 0x3d441687b71052 0x242c51984ab0042 0x34602786530f12)))) (q (q (q (w 0x10fc28a8233110d 0xbdc36488290ffa 0x474068882d1022 0x12bc25684ab01de) (w 0x194c3c4890b1466 0x346010801d009e 0x2f44232806517f1 0x3d600280670562)) (q (w 0x20a207cc04f1059 0x12ac07a80f901e6 0x194c3c4890b1466 0x2d12079c0d1009e) (w 0x3e600280671a8e 0x844242835d18d5 0x3ee40b87b51026 0x1c28a843f110d))) (q (q (w 0x8cc45286c91052 0x1ff407d82f70f6e 0x3cc07c882d0b5a 0x12ac25684af01a2) (w 0x242c45b870f1466 0x194c3c4878f0f0e 0x39c0278021003a 0xa9c086874e800f)) (q (w 0x8ec2ad80c900ce 0xa940574021800a 0xaca027c00502ea 0x2ed43968511022a) (w 0x175451040af8866 0x353433882d10a12 0x156c077852902f6 0x326002823b0866))))))) (q (q (q (q (q (q (w 0x31c32785490c71 0x31cc22a845915fe 0x35457a81d50192 0x10cc2ad8021002e) (w 0x1c002804f0476 0x2bfc06382fa8043 0xb5c077800f18e6 0x156c1d88d630bd6)) (q (w 0x143a068c0050866 0x338409b822103b2 0xfec074805702de 0x117c3b980ef051a) (w 0xb2c11b826d00e2 0x10cc2ad83b11ac6 0x24c0034071800a 0x156c16b80ee8127))) (q (q (w 0x1c029809281e7 0x1dcc52380ac8127 0x32fa07cc005046e 0x1dcc36d81a90552) (w 0x156c1d885bb148e 0x142f585250866 0x3ba07cc0f9015a 0x2bfc63982231302)) (q (w 0x10cc2ad83b11ac6 0x20ca07dc00500ce 0x3b407ec2ef12d2 0x142401384cf0212) (w 0x1408b8c730196 0x133c07e8c0681db 0x1407785090296 0x338408b80ed0ae2)))) (q (q (q (w 0xec46b180fb0c72 0x3b600284330ab6 0x414211807d0c9d 0xec46b1849f01da) (w 0x3e424e84330ab6 0x1400380210126 0x31cc065802680fb 0x79460340fd800a)) (q (w 0x3fe00280fd03c6 0x3541b586250051 0xfc07f8017020a 0x358c04980f900fa) (w 0x10cc003855b0762 0xaca010c0050042 0x142a014c031005a 0x77c19c810112fe))) (q (q (w 0x18f40e58db302a6 0x1a84203852101b6 0x10cc010804d0be6 0x8600280070ab6) (w 0x149411b803902c9 0x295a016c005000e 0xd743d940318592 0x33a460c403988b6)) (q (w 0x94a01fc0050476 0x17f43c582d706fe 0x1f600285630a4a 0xe2049c0f10009) (w 0x12ac5e8809301ba 0x194c3c4890b1466 0x140108007046e 0x129405a83bc8073))))) (q (q (q (q (w 0xa942b181a31ac2 0x2afc14440db800a 0x1411d82a7050a 0x3e62d687c281bb) (w 0x5ec29485a101ba 0x242c51984ab01de 0x16c01086530f12 0xb2442840dd800e)) (q (w 0x1edc52b87c3090e 0x37433282ef0562 0x1e24485803900b6 0x1400380210ca6) (w 0x20cc01f833c80b7 0x194c3c388f300b6 0xe601080070072 0x1400385250036))) (q (q (w 0x6c401888328037 0x84695878711e6 0x20ca018c039093e 0x28cc2558b4516f6) (w 0x1e243c3890b11e6 0x6c01880670ca6 0xe424f8021005a 0x2b64392401b800a)) (q (w 0x34ac3c388f31066 0x24bc55b8c06805b 0x1fd43c482ef1056 0x6c01681d10ca6) (w 0x6e00280210072 0x166454383eb013d 0x1b443d817f09ca 0x741c2844f0156)))) (q (q (q (w 0x662016c5fd0a4a 0xac43aa808d0706 0x8ec2fe85250f36 0x1994177847f000a) (w 0x1ec32987891216 0x1c00d802d0bfa 0xfac00a402d81ae 0x10040a585990b3e)) (q (w 0x30d433282ef0226 0x12ac077800d1ac6 0x194c3c4890b1466 0x17f4292802100fa) (w 0x14016801b000e 0x1c2e08048802b 0x1fd417782b10036 0xb600280150042))) (q (q (w 0x6e00d80b3000d 0x358c09b85d111a1 0x14a40b7814905ae 0x12ac415856b001a) (w 0x242c3b58a33105a 0x158c0548d2b0f12 0xb400a80070042 0x44a006c0050036)) (q (w 0x2f6c1ae81391b32 0x20ac255892f14d2 0x1fd44e2878905de 0x1274010800d0ca6) (w 0x36002802d002a 0x39200ac23300e5 0x8dc049806f099e 0x1e1c4798007003a)))))) (q (q (q (q (q (w 0x1746a9401b8ca6 0x112460a817b1276 0x11c0024021800a 0xc62218084805b) (w 0x1664129817f0391 0x110c292823f01e2 0x1c01885eb000a 0x16f403485da8063)) (q (w 0xc60028031148e 0x1fea00ac0151001 0x35c003853b014e 0x38201cc6530592) (w 0x5440a403f81ae 0x14ec479870f16f6 0x3d43ea4015800e 0x34c41240478956))) (q (q (w 0x1e1c47980cf138a 0x127c00a405b8ca6 0x14ec527805b008e 0x1e1c30a8577000e) (w 0x3400d80310ca6 0x1340068d39009a 0xec22d40158062 0x142218c09140e)) (q (w 0x62401680388063 0x28cc25580310146 0x194c3c4890b0036 0xb60038015001a) (w 0xb24016803f0f9d 0x28cc25580310146 0x6c32987891216 0xb6419800d002a)))) (q (q (q (w 0x14940588d991831 0x1e244858a330956 0x17f400a800d0ca6 0x27c2018c02d000e) (w 0xe600282a50646 0xee0068031149d 0xbdc3fe82330069 0x62401c803b186a)) (q (w 0x1de429285770a76 0x12bc3c3870f0f1e 0x19e400d8a33095a 0x1e24485802d105a) (w 0x6e00a80070ca6 0x1d2456a804b1155 0x154404080cd197e 0x1494006801b0182))) (q (q (w 0xb400385fd002a 0x12003c0050062 0xd746bc401593e2 0x24bc415882314d2) (w 0x194c4e287890956 0x1e0068007093a 0x39a006c7730009 0x69c0434007800e)) (q (w 0x33640b081c90032 0x6e00282a502ea 0x8840cf816d05e9 0x1dcc0748269005e) (w 0xc8c11d82cb183a 0x8840cf402d800a 0x15ac02b80e902da 0x8ec16587d5001a))))) (q (q (q (q (w 0x274a018c0050646 0x18e433381590ba2 0x1d411082ef033e 0x10cc02b84ab04d2) (w 0x3401880e90ad2 0xc8c11d82cb0faa 0x14003828f005a 0x2362016c0e71052)) (q (w 0x1404c8083164e 0x14240148a108063 0x8dc08c8433050a 0x4a4669802701ea) (w 0x1d3c03281e1016a 0x8ec03382b112ea 0xa8c0188029800a 0xb6003828f005a))) (q (q (w 0xbbc0e189931055 0x334c230827106ba 0xb340338d6317a2 0x39c05281fb0596) (w 0xb6003802d000a 0x336400d8da5074d 0xc6002804f19ba 0x3394041890d0041)) (q (w 0x30546d28a1102f6 0xc415182f10132 0x8ec0168007051e 0x4c6344021800a) (w 0x36945c9810b0aaa 0x13c0ba8cdd19b2 0x4e002823b0aba 0x8400980290545)))) (q (q (q (w 0x4e003828f005a 0xd2c17789cb14b1 0x334c23084ab04e2 0x19c1668bd11ac6) (w 0x39c2ae80050596 0x127c41981fb014a 0x4e0038013005a 0x1cd200fc01f1085)) (q (w 0x9c40e1835d129e 0x334c6b184610956 0x19c16682cb17a2 0x140738013105a) (w 0xa604588328043 0x36941d3801b0fa9 0xa466e8cd901b6 0x1c01080a50026))) (q (q (w 0xeb4288401b800a 0xdc14789cd08ca 0x38c05a80670026 0xac44ba81e1005e) (w 0x1c00d81fb0546 0xac405a80f5000a 0x6c15181fb12ea 0x19a2009c005000e)) (q (w 0x12ac1ae82ef0a02 0x334c22f846104e2 0x12744158067059a 0x9c200dc00501ce) (w 0x117c2308d630386 0xb34165801b19a6 0x342a00dc00500ce 0x102c43a80f51b66)))))))) (q (q (q (q (q (w 0x2fcc05a802f19a2 0x25d4158874f0296 0x8ec009828f00ce 0x1400d800703f6) (w 0x335c0a382868037 0x8ec27a8cff03ea 0x122010c0050646 0xa3c00980210036)) (q (w 0x1c00d80a50546 0x208c24487b6800f 0xb7a003c01b000e 0x18ac2968bc70b76) (w 0x5240f340138382 0x2f4009401b800a 0x9243494013800a 0x95c12382990122))) (q (q (w 0x8f409280bd0026 0x8f41654013800a 0x7a2010c005000e 0x9c113814b0526) (w 0x1184140827706ce 0x14033823717a2 0xc1407e402d800e 0x144ba82b103c2)) (q (w 0x162018c007005f 0x1c0778b4509a2 0x7c400582a8806b 0x368c24882eb0bde) (w 0x35c418181b905ca 0x12ac63984c50982 0x1e1c48588f3006a 0x1c11e86530f12)))) (q (q (q (w 0x11ba005c00503f6 0x1eb45e382270802 0x14033823d0196 0x1e418d8110806b) (w 0x141427e80ed017e 0x18fc0a5849d19c2 0x31c11380ad0c72 0xec401a8c730982)) (q (w 0x1c11e855b01f6 0x8401881fb0866 0x20ca01ac00500ce 0xb403380350016) (w 0x2e00280210062 0xfd434f849d0d95 0x31cc232835d1642 0x10040f082ef178e))) (q (q (w 0x25d4158874f0272 0xa9c003823d00ce 0x2c010802d800a 0x2f2c13d882a8063) (w 0xd74590834f1756 0x1c5e8846500c6 0x7c201ac00500ce 0x368c03b809d06b2)) (q (w 0x31c57f81b9136a 0x12ac6398d710606 0x19c01a8005047a 0x1e24485892f000e) (w 0x2c01881fb0ca6 0x2e07380050042 0x2c018c06b000d 0xd615280048017))))) (q (q (q (q (w 0x1201cc1490009 0x99c002403b84ca 0x11e1828004807f 0x12025c3030009) (w 0x9ac0024059847a 0x176137800480b7 0x12032c2690009 0x1a4002406780ce)) (q (w 0x1b606b823880d3 0x12037cbc90009 0x33740024073978e 0x1e666c800480eb) (w 0x1203dc1130009 0x494002407d9ac2 0x20e57080048103 0xbfa042c2c70009))) (q (q (w 0x7a4002408781ae 0x23606b81448117 0x12048c3790009 0x27bc00240938be2) (w 0x3e00780048133 0x1204fc4230009 0xad400240a3892e 0x2a60998004814f)) (q (w 0x12055c23f0009 0x340c00240ad87f6 0x2ce20680048163 0x1205acc070009) (w 0x27400240bf8f36 0x22606b8088813b 0x12060c2e10009 0xf400240c783ee)))) (q (q (q (w 0x15602a8004807b 0x12065c0d705a5 0x8dc327400580c2 0x8dc004406180b2) (w 0x2712004c08b04ae 0xbc016408b83f6 0x2c61a402d800e 0xbbc3d580b48017)) (q (w 0x1e241ae890b0cca 0x7ec255865308ca 0x1c02c802d0116 0x2e03380210016) (w 0x14942fe802b017d 0x2c073402180b2 0x9c30980ea8017 0x20400880bd00e6))) (q (q (w 0x1a016c23700b2 0x2c415640138026 0xe5c29580c1050e 0x16401a801b13e6) (w 0xec063401b8886 0x3a4032800700b2 0xbe4e182ef0bb6 0xee01380690bb5)) (q (w 0x2cc22d8b211795 0x12742d084ab00ae 0x8c01780230886 0x110c04080590076) (w 0x11c007093a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140203437547703),(2,127008022872213),(3,1523833),(4,900822740147273818),(5,1253497),(6,1720477),(7,13020446869),(8,8892389104902915711066),(9,1085496714154942554),(10,15168323767),(13,1058464122482909353),(14,2089050),(15,1144046262184116296),(16,1148547663124029627),(17,72845713492910167506657336),(20,17047617766),(21,1071986469458370723),(22,8892389107650486673498),(24,17114734713),(26,12416639145),(27,17249059056),(28,11342749859),(30,4766898634551057208279276308332635),(31,12684927125),(32,71939757200665364160536739),(33,106663500800149),(34,1711563579859943469),(35,12685107357),(36,14362542201),(37,12685107373),(38,17114734827),(39,1085494517279678633),(40,8634067133873148559450),(41,1085494518219350185),(42,8633923006042299736218),(43,115462211207324),(44,1532083),(45,103366442500244),(46,103366039732372),(47,990907379293085786),(48,15168135258),(49,1728674),(52,1286293),(53,17114734779),(54,14646976032994008252434),(55,112162736898212),(56,1085494517279563866),(57,13691756731),(58,127006345191593),(59,628944875251318074295981588650),(60,127005875314838),(61,846776797450535076),(62,100616656683156),(63,1144046262184230998),(65,873799494055248023),(66,1878102211629654123),(67,342307110677479452),(68,140202162446445),(70,2804103279580172009500),(71,195720250761257),(72,130305819631800),(73,103366643761306),(74,8707921660866949849258),(75,1144046262183723032),(76,127008828260536),(77,229261395722338),(78,13423362210),(79,127008828227752),(80,77077876491556761544122527),(81,8781708649255543210138),(82,12215058489),(83,1058470719552692388),(84,6715416575933798350996),(85,15503868067),(86,15504007317),(87,5192925804920682764767568508158043),(88,129206710714517),(89,14765629602),(91,120),(92,8670960624771561537626),(93,131957033582760),(94,1085496715363180634),(95,129207784325282),(96,129207851516088),(97,16108069021),(98,7932942225992777613471),(99,1058461373770907812),(100,8892371096002031591607),(101,107598382784732876981469212),(104,1085496718316347561),(106,1085494517279785096),(108,126458199736422),(111,107602146141229436019466296),(115,124),(116,11342749852),(119,14765596834),(121,8892402627247676661929),(123,963870936913961112),(124,8855401009272115372141),(130,101717040758936),(152,1720507014755377246),(193,8671005645374336860327),(217,15503909071),(233,574472489105044779997573963912),(234,1085494517682479240),(237,1044962121304572073),(283,1728602),(288,14430134362),(295,72241878047169870420320392),(298,121509726486618),(310,1810522),(315,14832738394),(321,14967038042),(328,72846304045470240361341086),(329,873801142919979098),(330,999920077649428570),(334,1053955576127045723),(337,92369178271801),(343,734173611150237787),(363,1071984270166532259),(369,72846562340419668203036763),(377,115461049534040551516258328),(414,14094393464881889140827),(432,125735074465997156151812199),(440,1058448727910678691),(457,70126184003808730751205512),(472,1044962121103253699),(512,11476992165),(516,8191322742713088147605),(543,218259165700130),(582,14765670469),(590,15704498285),(696,995364245246672952),(702,117661167190137),(705,896339318498755681022972084266),(740,1071985916682657955),(763,1085495618200895648),(777,846779546229661850),(781,1076452128283484216),(785,1085498917473976479),(790,8338770589565932830883),(859,72846340961487382174425246),(868,217708402933788),(916,229254751731762),(919,3252549),(938,1071983718196240547),(949,3416427),(958,227055728476210),(969,15705358435),(976,1053925883809448023),(981,743160466217926712),(993,1080981568514629744),(1002,14362935448),(1018,8855491066420986871864),(1101,195724143591522),(1119,71335294344894647226482863),(1136,8892393622247847714991),(1145,3383679),(1152,17114521750),(1157,3416445),(1175,3416421),(1216,1085495069048692899),(1244,1603396925997727780),(1249,563016480049299512),(1250,563016481123303480),(1273,124258908332215),(1283,14765711508),(1296,1040435979809480854),(1315,132507057873052),(1328,15772180658),(1335,13135225823437870047300),(1337,127558852731075),(1346,8523364145387386757278),(1351,819747501359702073),(1387,128657222557782),(1410,129206710624419),(1427,14967038126),(1434,14429618269),(1489,945856013819046017100032434303),(1548,15168364722),(1550,118211594346655),(1558,842274297670394025),(1559,195720318345284),(1584,88521290481813),(1587,963877533245440151),(1593,1810604),(1611,132507192090782),(1614,1728598),(1675,1153043565162750104),(1683,1062978719843868847),(1685,206720401080441),(1696,8892402629447102455981),(1700,14362935417),(1706,195724143591492),(1745,76773726363573865208463530),(1750,129208120172722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442162 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x362017c00b0091 0x8c017403b8016 0x1c00d80a48047 0x1274011802f0016) (w 0x32a011c5ad105a 0x12ac2218049891a 0x19944e284af095a 0x2943c4892f1216)) (q (w 0x1c00d802d1a56 0xb601181890016 0x12ac3c4809b08b5 0xd82032c9c50ca6) (w 0x20cc4158829010a 0x19e01a800700b2 0x1e4c03380a500c9 0x110c011800b005a))) (q (q (w 0x2cd44e240298052 0x6c29580a50162 0x16460c84430016 0x284204401b800e) (w 0x12ac272806b140e 0x1c00080a5138a 0x8c014801b0016 0x121c03f401b805e)) (q (w 0x10e424785828047 0x23409181210efa 0x12bc2568535008a 0x9c0dc80948053) (w 0x952016c0b301de 0x184c04980b90372 0x16400880bd00e6 0x100403d40678886)))) (q (q (q (w 0xbbc06088bf1b46 0x1644e289c30b42 0x2c08282a3000e 0x298404e406b8036) (w 0x2c02c8b05007a 0x368a01ec443000e 0xdc40e088e1007e 0x281c22d802d0a5a)) (q (w 0xf40c1806b0956 0x110c033800d148e 0xb6003801b00b2 0x1cc0498401018d) (w 0x16411b8011017a 0xac30d83708023 0x30bc29b85a10272 0x1ca4036800306c6))) (q (q (w 0x114364872f087e 0xe540778515023a 0x2c00382c30faa 0x12b4255890b125e) (w 0x188c1274003895e 0x10cc077802b192e 0xec0018788807f 0x4400582a30ca6)) (q (w 0x9cc003802d0036 0x10c09c89b88007 0x14ac29680c1014e 0x1dc17585130c92) (w 0x352401f8c730372 0x27144e185a105de 0x24bc00b80590006 0x2c15186530f12))))) (q (q (q (q (w 0xe003802d0036 0xfc01dc5bb0121 0x41403584ab1a92 0x6c00b802d0006) (w 0x3182001c0070016 0xa0c503850b00be 0x904005800704da 0x25c0118003006e)) (q (w 0x349a016c00b0006 0x368c17280c10122 0x9402581b9020a 0x7c0068057007a) (w 0x25c00380590912 0x6c01684430016 0xc04b80230006 0xa8c03240038016))) (q (q (w 0x1e4c24e801b0016 0xbca00fc2370006 0x1e1c24384d111e6 0x2c0328653193a) (w 0x327406c84870f92 0x2c15180650886 0xc3c9849d0036 0x226c03d4003803e)) (q (w 0xbbc497879300b2 0x194c3c4890b0cca 0x2c0038001151e 0xc026849d0036) (w 0x24040828082803f 0x3064044852b0a5a 0x1c005805901f2 0x110c28980648047)))) (q (q (q (w 0x9600380591832 0x30bc06f835d0725 0x943e187d501b2 0x24bc01180258016) (w 0x5c15186530f12 0x7c05d80030016 0x5c01240238036 0x194c3c4892f0176)) (q (w 0x7c24e800b151e 0x8c00380030002 0xa4c00440038036 0x18400280ab0a4e) (w 0x21a004c44300b2 0x4c008401b811e 0x3443ea4011800e 0x1640018dad0016))) (q (q (w 0x7541714013800e 0x17ac6a08c7301de 0x1043aa401f8a4a 0x1646d68525017e) (w 0x3c1e2806e8047 0x165c01580a902a2 0x2c082800700b2 0x7c01181050076)) (q (w 0x2c0088013002e 0xc29285eb1a82 0x243ea4011800e 0xc005800700e2) (w 0x9c22b83f88013 0x18b430f806900ae 0xbbc057829d00ba 0x17d401c816f0a52)))))) (q (q (q (q (q (w 0x242c07980ef0cca 0xec44e287890956 0x13c21980a51a56 0x2c003805900a6) (w 0x18a428340138aba 0x6845938c730c4e 0x14a416b898103a6 0x3404e80e902de)) (q (w 0x15f42ae81db14e6 0x16400480130032 0x1274001800b000e 0xa4c02840098022) (w 0x5405580ad0a4e 0x1eac03d4013846e 0x3540ea835d0192 0x5c001800700b2))) (q (q (w 0x199417789c50956 0xa8c32987891216 0x4424e800b0012 0x2745d18a20802b) (w 0xe2c54285f70656 0xa4435b80330236 0x6cc0058007183a 0x281c0568443001a)) (q (w 0x346aa807a801b 0x110c22d835d14de 0x12ac001800700b2 0xbbc497878711e6) (w 0x194c3c4890b0cca 0x2c00482a3138a 0x2600a8011093a 0x363e8801b1055)))) (q (q (q (w 0x2c00a80090fa9 0xc6d6802e8013 0x1ca008c00700b2 0x4c4f9809904ee) (w 0xa5200ac237006a 0x8dc09884cf1a2e 0x127405289c50956 0x2c695878711e6)) (q (w 0x1c00a80371066 0x5600180110012 0x2c00982a30ae1 0x4e003849d0006) (w 0x1e2408280851055 0x540098a8f0ca6 0x44005800700b2 0x3140d980328027))) (q (q (w 0x1c02c8035185a 0x24bc02440158006 0x1e2425584af095a 0x29469589c50fea) (w 0x240058443002a 0x6240098011093a 0x16c02380e8802b 0xcb4633800f00fa)) (q (w 0xd403c807501ee 0x3e005800700b2 0xcf443585170051 0x24bc485876b11e6) (w 0x34ac4e287890f0e 0x62400a800f014a 0x127400480030016 0x281a007c0130022))))) (q (q (q (w 0x24bc0064005800a 0x1fd43c484af095a 0xb0c1518653138a 0x1274004800b000e) (w 0x2600780130022 0xccc157400d8062 0x30c2e480a3001f 0x149401085fd017e)) (q (w 0x2b5a008c01d00b2 0x24bc01485170f42 0x1e1c3c4876b1216 0x12ac002801d1a56) (w 0x400580a5138a 0x240068011093a 0x1600380590006 0x1a4172800f00c5))) (q (q (w 0x16c20080550c9e 0x624082807b013e 0x2943fa82ef000a 0x400e800b00b2) (w 0x24001800d0022 0x5b80e7000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h106 h112 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2442162 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4067,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2845⟩,⟨Z507,Z1360,(R Z2222 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R Z1505 u32 32),(R u112 Z2470 112),Z3550⟩,⟨(R Z947 u67 67),Z1777,(R Z2722 u61 61),Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4089,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,Z2011,Z2888⟩,⟨Z564,Z1391,(R Z2323 u125 125),(R u112 Z3298 112)⟩,⟨(R u1 Z798 1),Z1550,(R u57 Z2505 57),Z3602⟩,⟨Z1000,Z1826,Z2753,Z3880⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4111,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨Z619,(R Z1427 u96 96),(R u112 (R u106 Z2366 106) 112),Z3341⟩,⟨(R u50 Z860 50),(R Z1585 u96 96),(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨Z1048,(R Z1875 u5 5),Z2788,Z4027⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4156,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1306,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3178⟩,⟨(R u70 Z670 70),Z1468,(R u112 Z2412 112),Z3425⟩,⟨Z907,(R u50 Z1705 50),Z2682,Z3786⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2817,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2850⟩,⟨Z519,(R Z1372 u123 123),(R u44 Z2243 44),Z3247⟩,⟨(R u71 Z727 71),Z1516,(R u112 (R Z2483 u108 108) 112),Z3566⟩,⟨Z951,Z1784,Z2729,Z3859⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4096 u32 32) u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1216,(R u112 Z2042 112),Z2895⟩,⟨(R Z577 u108 108),Z1405,(R Z2328 u125 125),(R u112 Z3307 112)⟩,⟨(R u65 Z821 65),(R Z1558 u32 32),(R u121 Z2529 121),Z3620⟩,⟨Z1004,Z1832,(R u50 Z2760 50),Z3884⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4127,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z2942 121)⟩,⟨(R Z628 u69 69),Z1440,(R u112 Z2371 112),Z3375⟩,⟨Z873,(R u1 Z1655 1),Z2632,Z3735⟩,⟨(R u6 Z1063 6),Z1890,(R Z2801 u114 114),Z4031⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4160,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1317 u122 122),(R u44 Z2171 44),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z677 70),(R Z1478 u125 125),(R u112 Z2416 112),Z3491⟩,⟨(R Z924 u3 3),(R u106 Z1724 106),Z2692,Z3801⟩,⟨Z1110,(R u70 Z1940 70),Z2832,Z4051⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4077 u32 32) u96 96),Z161,Z161⟩,Z1163,(R u71 Z1993 71),Z2856⟩,⟨(R Z525 u67 67),Z1377,Z2283,(R (R Z3260 u123 123) u125 125)⟩,⟨Z735,(R Z1528 u96 96),(R u112 (R Z2487 u108 108) 112),Z3574⟩,⟨(R Z975 u52 52),(R Z1795 u67 67),Z2739,Z3864⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4100 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),(R u112 Z2051 112),Z2903⟩,⟨Z596,Z1415,(R (R Z2351 u42 42) u48 48),Z3319⟩,⟨(R u65 Z832 65),Z1575,(R u50 Z2548 50),Z3644⟩,⟨Z1032,(R Z1846 u108 108),Z2767,Z4016⟩⟩,⟨⟨⟨Z417,Z4131,Z417,Z417⟩,Z1274,(R u121 Z2107 121),Z3052⟩,⟨(R u6 Z642 6),(R Z1454 u61 61),Z2394,Z3382⟩,⟨(R (R Z894 u66 66) u114 114),(R u65 Z1676 65),(R Z2642 u123 123),Z3763⟩,⟨(R u6 Z1076 6),(R Z1901 u69 69),Z2806,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨Z484,Z4164,Z484,Z484⟩,(R Z1321 u122 122),Z2185,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1486,Z2422,Z3509⟩,⟨Z929,Z1749,(R Z2696 u114 114),Z3824⟩,⟨(R u7 Z1122 7),(R u70 Z1947 70),Z2836,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4085,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64)⟩,⟨Z548,Z1384,(R Z2302 u61 61),Z3292⟩,⟨(R u112 Z778 112),(R Z1533 u96 96),(R u57 (R u50 Z2496 50) 57),Z3589⟩,⟨Z986,Z1803,(R Z2748 u125 125),Z3874⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4107,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1237,(R u57 Z2076 57),Z2908⟩,⟨Z610,(R Z1422 u96 96),(R u112 Z2359 112),Z3331⟩,⟨Z845,(R Z1581 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3668⟩,⟨Z1039,(R Z1851 u108 108),Z2781,Z4020⟩⟩,⟨⟨⟨Z433,Z4138,Z433,Z433⟩,(R Z1294 u58 58),(R u106 Z2161 106),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1460,Z2401,Z3388⟩,⟨Z898,(R u65 Z1685 65),Z2678,Z3780⟩,⟨(R u70 Z1093 70),(R u6 Z1912 6),Z2812,Z4043⟩⟩,⟨⟨Z501,(R Z1346 u59 59),(R (R Z2217 u108 108) u123 123),Z3211⟩,⟨(R u7 Z704 7),Z1491,Z2434,Z3519⟩,⟨Z937,(R Z1768 u3 3),Z2703,Z3829⟩,⟨(R u7 Z1130 7),Z1952,Z2840,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2846⟩,⟨Z510,Z1365,(R u44 Z2231 44),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z721 71),Z1512,(R u112 Z2471 112),Z3557⟩,⟨(R Z948 u67 67),Z1778,(R Z2725 u61 61),Z3839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4090 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u72 72) u96 96),Z2023,Z2890⟩,⟨Z565,Z1395,(R Z2325 u125 125),Z3301⟩,⟨(R u1 Z800 1),Z1552,(R u57 Z2506 57),Z3610⟩,⟨Z1001,Z1828,(R u50 Z2754 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4112,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),(R u121 (R u106 Z2093 106) 121),(R u57 Z2927 57)⟩,⟨Z622,Z1428,(R u112 (R u106 Z2367 106) 112),Z3353⟩,⟨(R u50 Z863 50),(R u1 Z1644 1),(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨(R Z1051 u69 69),Z1880,Z2793,Z4028⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4157,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1307,(R (R u106 Z2168 106) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1471,(R u112 Z2413 112),Z3437⟩,⟨Z913,(R (R Z1715 u2 2) u42 42),Z2683,Z3787⟩,⟨(R u70 Z1102 70),(R u6 Z1925 6),Z2823,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z2853⟩,⟨(R Z521 u67 67),(R Z1373 u123 123),Z2276,Z3257⟩,⟨(R u71 Z729 71),Z1517,(R u112 (R Z2484 u108 108) 112),Z3568⟩,⟨Z952,Z1786,Z2730,Z3860⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4097 u32 32) u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1220 57),Z2043,Z2896⟩,⟨(R Z578 u108 108),Z1409,Z2329,(R Z3312 u96 96)⟩,⟨(R u65 Z824 65),Z1571,(R u121 Z2531 121),Z3632⟩,⟨(R Z1025 u5 5),Z1837,Z2762,Z3885⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4128,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R Z630 u69 69),(R Z1450 u61 61),(R u106 Z2372 106),Z3376⟩,⟨Z876,(R u65 Z1670 65),Z2633,Z3739⟩,⟨(R u6 Z1065 6),Z1892,(R Z2802 u114 114),Z4032⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4161,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1318 u122 122),(R u44 Z2172 44),Z3198⟩,⟨(R u70 Z679 70),(R Z1479 u125 125),(R u112 Z2418 112),Z3500⟩,⟨Z925,(R u106 Z1730 106),Z2693,Z3803⟩,⟨(R u7 Z1116 7),(R u70 Z1941 70),Z2833,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4078,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1176,(R u71 Z1994 71),Z2857⟩,⟨(R Z526 u67 67),Z1378,Z2287,(R Z3262 u123 123)⟩,⟨Z766,(R Z1529 u96 96),Z2488,Z3575⟩,⟨(R Z977 u52 52),(R Z1798 u67 67),Z2742,Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4101 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1229 57),(R u112 Z2054 112),Z2904⟩,⟨Z599,Z1416,(R u112 (R u106 Z2356 106) 112),Z3320⟩,⟨(R u65 Z834 65),Z1576,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3645⟩,⟨Z1034,(R Z1847 u108 108),Z2768,Z4017⟩⟩,⟨⟨⟨Z421,Z4134,Z421,Z421⟩,(R Z1291 u58 58),(R u121 Z2109 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z650 6),Z1456,Z2396,Z3384⟩,⟨(R (R Z895 u66 66) u114 114),(R u65 Z1679 65),(R Z2644 u123 123),Z3775⟩,⟨(R u70 Z1086 70),(R Z1902 u69 69),Z2807,Z4038⟩⟩,⟨⟨⟨Z490,Z4165,Z490,Z490⟩,Z1322,(R Z2196 u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1487,Z2424,Z3510⟩,⟨Z931,Z1752,(R Z2697 u114 114),Z3826⟩,⟨(R u7 Z1124 7),(R u70 Z1949 70),Z2837,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4086,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1190,(R u71 Z2002 71),(R (R Z2884 u52 52) u64 64)⟩,⟨Z554,Z1385,Z2304,(R u112 Z3293 112)⟩,⟨(R (R Z786 u72 72) u96 96),Z1534,(R u57 (R u50 Z2497 50) 57),Z3591⟩,⟨Z992,(R u44 Z1804 44),(R Z2750 u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4108,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1246 121),(R u57 Z2078 57),Z2909⟩,⟨Z612,(R Z1423 u96 96),(R u106 Z2360 106),Z3333⟩,⟨(R u50 Z854 50),(R Z1582 u96 96),Z2594,Z3689⟩,⟨Z1041,Z1852,Z2782,Z4022⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4153,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R Z1295 u58 58),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1462,(R u112 Z2409 112),Z3413⟩,⟨Z900,Z1687,Z2679,Z3782⟩,⟨(R u70 Z1095 70),(R u6 Z1915 6),Z2813,Z4044⟩⟩,⟨⟨Z503,Z1351,(R (R Z2219 u108 108) u123 123),Z3231⟩,⟨(R u7 Z706 7),Z1499,(R u112 Z2463 112),Z3524⟩,⟨Z939,Z1773,Z2707,Z3830⟩,⟨(R u71 Z1139 71),(R u7 Z1965 7),Z2841,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1150 71),(R u7 Z1974 7),Z2847⟩,⟨Z513,(R Z1370 u123 123),(R u44 Z2232 44),Z3245⟩,⟨(R u71 Z723 71),Z1513,(R u112 Z2477 112),Z3563⟩,⟨(R Z949 u67 67),Z1780,(R Z2726 u61 61),Z3854⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4092 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2033 u8 8) u48 48),Z2891⟩,⟨Z570,Z1403,(R Z2326 u125 125),(R u112 Z3302 112)⟩,⟨(R u1 Z804 1),Z1553,(R u121 Z2525 121),Z3611⟩,⟨Z1002,Z1829,Z2756,Z3882⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4123,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),(R u121 (R u106 Z2096 106) 121),(R u57 Z2928 57)⟩,⟨Z625,Z1430,(R u112 (R u106 Z2368 106) 112),Z3372⟩,⟨(R Z866 u2 2),(R u1 Z1647 1),Z2623,Z3719⟩,⟨(R Z1053 u69 69),Z1884,Z2794,Z4029⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4158,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1309,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z674 70),(R Z1476 u125 125),(R u112 Z2414 112),Z3443⟩,⟨(R Z919 u3 3),Z1720,Z2690,Z3789⟩,⟨(R u70 Z1103 70),(R u70 Z1935 70),Z2824,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),(R u71 Z1988 71),Z2854⟩,⟨(R Z522 u67 67),(R Z1374 u123 123),Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z730 71),Z1525,(R u112 Z2485 112),Z3570⟩,⟨(R Z973 u52 52),Z1789,Z2736,Z3861⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4098 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),(R u112 Z2045 112),Z2897⟩,⟨(R Z579 u108 108),Z1410,Z2337,Z3317⟩,⟨(R u65 Z828 65),Z1572,(R u121 Z2532 121),Z3633⟩,⟨(R Z1027 u5 5),Z1838,(R u50 Z2764 50),Z3886⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4129,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u121 Z2104 121),(R u121 Z2944 121)⟩,⟨(R Z631 u69 69),(R Z1451 u61 61),(R u106 Z2374 106),Z3378⟩,⟨Z882,(R u65 Z1673 65),Z2639,Z3746⟩,⟨(R u6 Z1071 6),Z1895,(R Z2804 u114 114),Z4033⟩⟩,⟨⟨⟨Z474,Z4162,Z474,Z474⟩,(R Z1319 u122 122),(R u44 Z2175 44),Z3199⟩,⟨Z682,(R Z1480 u125 125),Z2419,Z3501⟩,⟨Z926,(R (R Z1742 u66 66) u114 114),(R Z2694 u114 114),Z3806⟩,⟨(R u7 Z1118 7),(R u70 Z1944 70),Z2834,Z4054⟩⟩⟩,⟨⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z1997 71),Z2859⟩,⟨Z527,Z1379,(R Z2297 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u112 Z769 112),(R Z1530 u96 96),(R u57 (R u50 Z2490 50) 57),Z3577⟩,⟨Z981,Z1799,Z2745,Z3868⟩⟩,⟨⟨⟨Z368,Z4103,Z368,Z368⟩,(R u57 Z1231 57),(R Z2060 u72 72),Z2906⟩,⟨(R Z601 u5 5),Z1417,(R u112 Z2357 112),Z3321⟩,⟨(R u65 Z837 65),Z1578,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨Z1035,(R Z1849 u108 108),(R u50 Z2770 50),Z4018⟩⟩,⟨⟨⟨Z424,Z4135,Z424,Z424⟩,(R Z1292 u58 58),(R u106 Z2148 106),Z3096⟩,⟨(R u6 Z651 6),Z1457,Z2398,Z3385⟩,⟨(R (R Z896 u66 66) u114 114),(R u65 Z1681 65),(R Z2645 u123 123),Z3776⟩,⟨(R u70 Z1089 70),(R Z1904 u69 69),Z2808,Z4039⟩⟩,⟨⟨⟨Z493,Z4166,Z493,Z493⟩,(R Z1344 u59 59),Z2209,(R Z3208 u125 125)⟩,⟨(R u7 Z701 7),Z1488,Z2425,Z3512⟩,⟨Z933,Z1754,(R Z2699 u114 114),Z3827⟩,⟨(R u7 Z1127 7),(R u70 Z1950 70),Z2838,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4087,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1193,(R u71 Z2003 71),(R (R Z2885 u52 52) u64 64)⟩,⟨Z556,Z1389,Z2315,Z3295⟩,⟨Z792,Z1547,(R u57 Z2499 57),Z3596⟩,⟨Z998,(R u44 Z1810 44),(R Z2751 u125 125),Z3876⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4109,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1249 121),(R u57 Z2080 57),Z2910⟩,⟨Z616,(R Z1424 u96 96),(R u106 Z2361 106),Z3335⟩,⟨Z856,(R Z1583 u96 96),(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨Z1043,Z1860,Z2783,Z4023⟩⟩,⟨⟨⟨Z450,Z4154,Z450,Z450⟩,Z1298,(R (R u106 Z2165 106) u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z667 70),Z1465,(R u112 Z2410 112),Z3415⟩,⟨Z902,Z1693,Z2680,Z3783⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),Z2814,Z4045⟩⟩,⟨⟨Z504,Z1354,(R (R Z2220 u108 108) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1500,(R u112 Z2464 112),Z3545⟩,⟨Z942,Z1774,Z2713,Z3833⟩,⟨(R u71 Z1142 71),(R u7 Z1967 7),Z2843,(R (R Z4064 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4072,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1152 71),(R u7 Z1976 7),Z2849⟩,⟨Z516,(R Z1371 u123 123),(R u44 Z2233 44),Z3246⟩,⟨(R u71 Z726 71),Z1514,(R u112 (R Z2482 u108 108) 112),Z3564⟩,⟨(R Z950 u67 67),Z1783,Z2727,Z3858⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4093 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1214 u72 72) u96 96),Z2038,Z2894⟩,⟨(R Z575 u108 108),Z1404,(R Z2327 u125 125),(R u112 Z3304 112)⟩,⟨(R u1 Z811 1),(R Z1555 u32 32),(R u121 Z2528 121),Z3613⟩,⟨Z1003,Z1831,(R u50 Z2758 50),Z3883⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4126,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R u121 (R u106 Z2098 106) 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z627 u69 69),Z1439,(R u112 Z2369 112),Z3373⟩,⟨Z872,(R u1 Z1653 1),Z2630,Z3733⟩,⟨(R u6 Z1060 6),Z1886,(R Z2800 u114 114),Z4030⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4159,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1312,Z2170,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),(R Z1477 u125 125),(R u112 Z2415 112),Z3446⟩,⟨(R Z921 u3 3),(R u106 Z1721 106),Z2691,Z3792⟩,⟨Z1105,(R u70 Z1938 70),Z2829,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4076,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1158,(R u71 Z1991 71),Z2855⟩,⟨(R Z524 u67 67),Z1375,Z2281,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z732 71),Z1526,(R u112 (R Z2486 u108 108) 112),Z3572⟩,⟨(R Z974 u52 52),(R Z1794 u67 67),Z2738,Z3862⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4099 u32 32) u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),(R u112 Z2048 112),Z2902⟩,⟨Z590,Z1411,Z2339,Z3318⟩,⟨(R u65 Z830 65),Z1573,(R Z2537 u114 114),Z3635⟩,⟨Z1031,Z1841,(R u50 Z2765 50),Z4015⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4130,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1270,(R u121 Z2106 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z633,(R Z1453 u61 61),Z2382,Z3380⟩,⟨(R Z892 u66 66),(R u65 Z1675 65),(R Z2641 u123 123),Z3756⟩,⟨(R u6 Z1074 6),(R Z1900 u69 69),(R Z2805 u114 114),Z4034⟩⟩,⟨⟨⟨Z480,Z4163,Z480,Z480⟩,(R Z1320 u122 122),Z2181,(R (R Z3205 u122 122) u125 125)⟩,⟨Z686,Z1481,Z2421,Z3505⟩,⟨Z928,Z1746,(R Z2695 u114 114),Z3823⟩,⟨(R u7 Z1120 7),(R u70 Z1946 70),Z2835,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4084,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64)⟩,⟨(R u44 Z543 44),Z1383,(R Z2299 u61 61),Z3291⟩,⟨(R u112 Z772 112),(R Z1531 u96 96),(R u57 (R u50 Z2493 50) 57),Z3579⟩,⟨Z985,Z1800,(R Z2747 u125 125),Z3873⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4104,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),Z2064,Z2907⟩,⟨(R Z602 u5 5),Z1421,(R u112 Z2358 112),Z3325⟩,⟨Z840,Z1579,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨Z1037,(R Z1850 u108 108),(R u50 Z2771 50),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z427,Z4136,Z427,Z427⟩,(R Z1293 u58 58),(R u106 Z2152 106),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u6 Z653 6),Z1459,Z2399,Z3386⟩,⟨(R (R Z897 u66 66) u114 114),(R u65 Z1682 65),(R Z2646 u123 123),Z3778⟩,⟨(R u70 Z1091 70),Z1905,Z2811,Z4042⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4167,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1345 u59 59),Z2214,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1490,Z2427,Z3515⟩,⟨Z935,Z1760,Z2700,Z3828⟩,⟨(R u7 Z1129 7),(R u70 Z1951 70),Z2839,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4088,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1196,(R u71 Z2004 71),Z2887⟩,⟨Z558,Z1390,Z2317,(R u112 Z3296 112)⟩,⟨(R u1 Z795 1),Z1549,(R u57 Z2503 57),Z3598⟩,⟨Z999,Z1812,(R Z2752 u125 125),Z3877⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4110,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1251 121),(R u57 Z2081 57),Z2911⟩,⟨Z618,(R Z1426 u96 96),(R u106 Z2362 106),Z3339⟩,⟨(R u50 Z858 50),(R Z1584 u96 96),(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨Z1045,(R Z1874 u5 5),Z2787,Z4026⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4155,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1301,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3158⟩,⟨(R u70 Z668 70),Z1466,(R u112 Z2411 112),Z3417⟩,⟨Z905,(R u50 Z1696 50),Z2681,Z3784⟩,⟨(R u70 Z1099 70),(R u6 Z1920 6),Z2815,Z4046⟩⟩,⟨⟨Z506,Z1356,(R (R Z2221 u108 108) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R Z1502 u32 32),(R u112 Z2469 112),Z3546⟩,⟨(R Z945 u67 67),Z1775,(R Z2721 u61 61),Z3835⟩,⟨(R u71 Z1144 71),(R u7 Z1968 7),Z2844,Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
